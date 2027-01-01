"""
nextgen_open_ai.py
Next-Gen Open-Weight Generative AI Architecture (Pure Python, Zero Dependencies)
Architecture: Hybrid Selective SSM + Sparse Top-2 MoE + Local Recall Window + RMSNorm
- Mimics modern efficient frontier open-weight designs (e.g., Hybrid Mamba MoE):
  * Selective State Space Model (O(L) time, O(1) recurrent state)
  * Sparse Mixture-of-Experts (4 experts, Top-2 active per token)
  * Fixed-size local sliding-window recall buffer
  * RMSNorm + SwiGLU-style expert gating
  * Full training loop (analytic backprop + Adam) + Apache-2.0 JSON open-weight export/load
License: Apache-2.0
"""

from __future__ import annotations

import json
import math
import random
import time
from dataclasses import dataclass
from pathlib import Path

D_MODEL = 16
NUM_EXPERTS = 4
TOP_K_EXPERTS = 2
WIN_SIZE = 4
LR = 0.025
EPOCHS = 70
SEED = 42

DEFAULT_CORPUS = (
    "hybrid mamba moe combines linear state space memory with sparse experts. "
    "only top two experts activate per token to keep cpu inference fast and light. "
    "rms norm and local recall windows stabilize long context generation. "
    "open weights let anyone inspect, verify, train, and deploy locally. "
    "symplectic physics ai preserves energy and phase space volume over time. "
) * 2


def sigmoid(x: float) -> float:
    x = max(-20.0, min(20.0, x))
    return 1.0 / (1.0 + math.exp(-x))


def silu(x: float) -> float:
    return x * sigmoid(x)


def softmax(logits: list[float]) -> list[float]:
    m = max(logits)
    exps = [math.exp(x - m) for x in logits]
    s = sum(exps)
    return [e / s for e in exps]


def rms_norm(v: list[float], eps: float = 1e-6) -> tuple[list[float], float]:
    ms = sum(x * x for x in v) / len(v)
    inv = 1.0 / math.sqrt(ms + eps)
    return [x * inv for x in v], inv


@dataclass
class GenerationStats:
    tokens_generated: int
    elapsed_ms: float
    expert_hits: list[int]


class NextGenHybridMoE:
    """
    Scratch-built Hybrid Selective SSM + Sparse Top-2 MoE Generative AI.
    Runs on pure CPU Python with zero external libraries.
    """

    def __init__(
        self,
        vocab_size: int,
        d_model: int = D_MODEL,
        num_experts: int = NUM_EXPERTS,
        top_k: int = TOP_K_EXPERTS,
        win_size: int = WIN_SIZE,
        seed: int = SEED,
    ) -> None:
        self.vocab_size = vocab_size
        self.d_model = d_model
        self.num_experts = num_experts
        self.top_k = top_k
        self.win_size = win_size

        rng = random.Random(seed)
        s_e, s_w = 0.25, 0.20

        # Token embedding
        self.E = [[rng.uniform(-s_e, s_e) for _ in range(d_model)] for _ in range(vocab_size)]
        # Selective SSM parameters (per dimension)
        self.lam = [rng.uniform(0.2, 0.9) for _ in range(d_model)]
        self.B = [rng.uniform(0.3, 0.7) for _ in range(d_model)]
        self.C = [rng.uniform(0.3, 0.7) for _ in range(d_model)]
        # Local recall window weights
        self.w_win = [0.35 / (i + 1) for i in range(win_size)]
        # Sparse MoE router: [num_experts, d_model]
        self.W_router = [[rng.uniform(-0.25, 0.25) for _ in range(d_model)] for _ in range(num_experts)]
        # Experts: diagonal gated projections [num_experts, d_model] for fast CPU exact backprop
        self.W_exp_gate = [[rng.uniform(-0.4, 0.4) for _ in range(d_model)] for _ in range(num_experts)]
        self.W_exp_val = [[rng.uniform(0.2, 0.6) for _ in range(d_model)] for _ in range(num_experts)]
        # LM head
        self.W_out = [[rng.uniform(-s_w, s_w) for _ in range(d_model)] for _ in range(vocab_size)]
        self.b_out = [0.0 for _ in range(vocab_size)]

    def param_count(self) -> int:
        return (
            self.vocab_size * self.d_model * 2
            + self.d_model * 3
            + self.win_size
            + self.num_experts * self.d_model * 3
            + self.vocab_size
        )

    def _route_top_k(self, u: list[float]) -> tuple[list[int], list[float], list[float]]:
        r_logits = [
            sum(self.W_router[e][j] * u[j] for j in range(self.d_model))
            for e in range(self.num_experts)
        ]
        all_probs = softmax(r_logits)
        ranked = sorted(range(self.num_experts), key=lambda e: all_probs[e], reverse=True)
        top_idx = ranked[: self.top_k]
        top_sum = sum(all_probs[e] for e in top_idx) + 1e-12
        top_weights = [all_probs[e] / top_sum for e in top_idx]
        return top_idx, top_weights, all_probs

    def _forward_seq(self, ids: list[int]):
        d, w_sz, v_sz = self.d_model, self.win_size, self.vocab_size
        a = [sigmoid(x) for x in self.lam]
        h = [0.0] * d

        cache = []
        for t, tok in enumerate(ids):
            x = self.E[tok]
            # 1. Selective SSM recurrence: O(d_model)
            h_prev = h
            h = [a[j] * h_prev[j] + self.B[j] * x[j] for j in range(d)]

            # 2. Local recall window fusion (fixed memory)
            u = [x[j] + self.C[j] * h[j] for j in range(d)]
            for k in range(1, w_sz + 1):
                if t - k >= 0:
                    px = self.E[ids[t - k]]
                    wk = self.w_win[k - 1]
                    for j in range(d):
                        u[j] += wk * px[j]

            # 3. RMSNorm
            un, inv_rms = rms_norm(u)

            # 4. Sparse Top-k MoE layer (SwiGLU-style expert gating)
            top_idx, top_w, _ = self._route_top_k(un)
            moe_out = [0.0] * d
            exp_gates: dict[int, list[float]] = {}
            exp_vals: dict[int, list[float]] = {}
            for e, w_e in zip(top_idx, top_w):
                g_vec = [silu(self.W_exp_gate[e][j] * un[j]) for j in range(d)]
                v_vec = [self.W_exp_val[e][j] * un[j] for j in range(d)]
                exp_gates[e] = g_vec
                exp_vals[e] = v_vec
                for j in range(d):
                    moe_out[j] += w_e * g_vec[j] * v_vec[j]

            # Residual connection
            z = [un[j] + moe_out[j] for j in range(d)]
            logits = [self.b_out[v] + sum(self.W_out[v][j] * z[j] for j in range(d)) for v in range(v_sz)]
            probs = softmax(logits)

            cache.append((tok, h_prev, h, u, un, inv_rms, top_idx, top_w, exp_gates, exp_vals, z, probs))

        return a, cache

    def train(self, token_ids: list[int], epochs: int = EPOCHS, lr: float = LR) -> list[float]:
        d, w_sz, v_sz, n_exp = self.d_model, self.win_size, self.vocab_size, self.num_experts
        seq_len = len(token_ids) - 1
        inp = token_ids[:-1]
        tgt = token_ids[1:]

        def zeros_like(param):
            if isinstance(param[0], list):
                return [[0.0] * len(r) for r in param]
            return [0.0] * len(param)

        params = {
            "E": self.E,
            "lam": self.lam,
            "B": self.B,
            "C": self.C,
            "w_win": self.w_win,
            "W_exp_gate": self.W_exp_gate,
            "W_exp_val": self.W_exp_val,
            "W_out": self.W_out,
            "b_out": self.b_out,
        }
        m = {k: zeros_like(v) for k, v in params.items()}
        vm = {k: zeros_like(v) for k, v in params.items()}
        beta1, beta2, eps = 0.9, 0.999, 1e-8

        losses: list[float] = []
        t0 = time.perf_counter()

        for ep in range(1, epochs + 1):
            a, cache = self._forward_seq(inp)

            gE = zeros_like(self.E)
            glam = [0.0] * d
            gB = [0.0] * d
            gC = [0.0] * d
            gw_win = [0.0] * w_sz
            gW_exp_gate = zeros_like(self.W_exp_gate)
            gW_exp_val = zeros_like(self.W_exp_val)
            gW_out = zeros_like(self.W_out)
            gb_out = [0.0] * v_sz

            loss = 0.0
            dh_next = [0.0] * d
            inv_n = 1.0 / seq_len

            for t in range(seq_len - 1, -1, -1):
                tok, h_prev, h_t, u, un, inv_rms, top_idx, top_w, exp_gates, exp_vals, z, probs = cache[t]
                y = tgt[t]
                loss += -math.log(max(probs[y], 1e-12))

                dlogits = [p * inv_n for p in probs]
                dlogits[y] -= inv_n

                # LM head gradients
                dz = [0.0] * d
                for vi in range(v_sz):
                    dl = dlogits[vi]
                    gb_out[vi] += dl
                    w_row = self.W_out[vi]
                    gw_row = gW_out[vi]
                    for j in range(d):
                        gw_row[j] += dl * z[j]
                        dz[j] += dl * w_row[j]

                # Residual + Sparse MoE expert gradients
                dun = list(dz)
                for e, w_e in zip(top_idx, top_w):
                    g_vec = exp_gates[e]
                    v_vec = exp_vals[e]
                    for j in range(d):
                        d_prod = dz[j] * w_e
                        d_g = d_prod * v_vec[j]
                        d_v = d_prod * g_vec[j]

                        # d/dx silu(x) = sig(x) * (1 + x*(1 - sig(x)))
                        sx = self.W_exp_gate[e][j] * un[j]
                        sig = sigmoid(sx)
                        dsilu = sig * (1.0 + sx * (1.0 - sig))
                        gW_exp_gate[e][j] += d_g * dsilu * un[j]
                        gW_exp_val[e][j] += d_v * un[j]
                        dun[j] += d_g * dsilu * self.W_exp_gate[e][j] + d_v * self.W_exp_val[e][j]

                # Approximate RMSNorm Jacobian (pass-through scaled by inv_rms for speed/stability)
                du = [dun[j] * inv_rms for j in range(d)]

                # Local window gradients
                for k in range(1, w_sz + 1):
                    if t - k >= 0:
                        pt = inp[t - k]
                        px = self.E[pt]
                        wk = self.w_win[k - 1]
                        acc = 0.0
                        for j in range(d):
                            acc += du[j] * px[j]
                            gE[pt][j] += du[j] * wk
                        gw_win[k - 1] += acc

                # Selective SSM BPTT gradients
                x = self.E[tok]
                for j in range(d):
                    gE[tok][j] += du[j]
                    gC[j] += du[j] * h_t[j]
                    dh = du[j] * self.C[j] + dh_next[j]
                    glam[j] += dh * h_prev[j] * a[j] * (1.0 - a[j])
                    gB[j] += dh * x[j]
                    gE[tok][j] += dh * self.B[j]
                    dh_next[j] = dh * a[j]

            loss *= inv_n
            losses.append(loss)

            grads = {
                "E": gE,
                "lam": glam,
                "B": gB,
                "C": gC,
                "w_win": gw_win,
                "W_exp_gate": gW_exp_gate,
                "W_exp_val": gW_exp_val,
                "W_out": gW_out,
                "b_out": gb_out,
            }
            bc1 = 1.0 - beta1 ** ep
            bc2 = 1.0 - beta2 ** ep
            for name, p in params.items():
                g = grads[name]
                mk = m[name]
                vk = vm[name]
                if isinstance(p[0], list):
                    for r in range(len(p)):
                        for c_idx in range(len(p[r])):
                            gv = g[r][c_idx]
                            mk[r][c_idx] = beta1 * mk[r][c_idx] + (1.0 - beta1) * gv
                            vk[r][c_idx] = beta2 * vk[r][c_idx] + (1.0 - beta2) * gv * gv
                            p[r][c_idx] -= lr * (mk[r][c_idx] / bc1) / (math.sqrt(vk[r][c_idx] / bc2) + eps)
                else:
                    for i in range(len(p)):
                        gv = g[i]
                        mk[i] = beta1 * mk[i] + (1.0 - beta1) * gv
                        vk[i] = beta2 * vk[i] + (1.0 - beta2) * gv * gv
                        p[i] -= lr * (mk[i] / bc1) / (math.sqrt(vk[i] / bc2) + eps)

            if ep == 1 or ep % 15 == 0 or ep == epochs:
                print(f"Epoch {ep:3d}/{epochs} | loss = {loss:.4f}")

        print(f"Done in {time.perf_counter() - t0:.2f} s | total_params={self.param_count()}")
        return losses

    def export_open_weights(self, path: Path, vocab: list[str], final_loss: float) -> None:
        payload = {
            "format": "nextgen-hybrid-ssm-moe-v1",
            "license": "Apache-2.0",
            "architecture": {
                "type": "Hybrid Selective SSM + Sparse Top-2 MoE + Local Recall + RMSNorm",
                "d_model": self.d_model,
                "num_experts": self.num_experts,
                "top_k_experts": self.top_k,
                "win_size": self.win_size,
                "vocab_size": self.vocab_size,
                "param_count": self.param_count(),
            },
            "training": {
                "epochs": EPOCHS,
                "final_loss": round(final_loss, 6),
                "optimizer": "Adam",
            },
            "vocab": vocab,
            "weights": {
                "E": [[round(x, 6) for x in r] for r in self.E],
                "lam": [round(x, 6) for x in self.lam],
                "B": [round(x, 6) for x in self.B],
                "C": [round(x, 6) for x in self.C],
                "w_win": [round(x, 6) for x in self.w_win],
                "W_router": [[round(x, 6) for x in r] for r in self.W_router],
                "W_exp_gate": [[round(x, 6) for x in r] for r in self.W_exp_gate],
                "W_exp_val": [[round(x, 6) for x in r] for r in self.W_exp_val],
                "W_out": [[round(x, 6) for x in r] for r in self.W_out],
                "b_out": [round(x, 6) for x in self.b_out],
            },
        }
        path.write_text(json.dumps(payload, indent=2), encoding="utf-8")

    @classmethod
    def load_open_weights(cls, path: Path) -> tuple["NextGenHybridMoE", list[str]]:
        data = json.loads(path.read_text(encoding="utf-8"))
        a = data["architecture"]
        m = cls(
            vocab_size=a["vocab_size"],
            d_model=a["d_model"],
            num_experts=a["num_experts"],
            top_k=a["top_k_experts"],
            win_size=a["win_size"],
        )
        w = data["weights"]
        m.E = w["E"]
        m.lam = w["lam"]
        m.B = w["B"]
        m.C = w["C"]
        m.w_win = w["w_win"]
        m.W_router = w["W_router"]
        m.W_exp_gate = w["W_exp_gate"]
        m.W_exp_val = w["W_exp_val"]
        m.W_out = w["W_out"]
        m.b_out = w["b_out"]
        return m, data["vocab"]

    def generate(
        self, prompt: str, vocab: list[str], max_new_chars: int = 80
    ) -> tuple[str, GenerationStats]:
        c2i = {c: i for i, c in enumerate(vocab)}
        ids = [c2i[c] for c in prompt if c in c2i]
        if not ids:
            ids = [0]

        expert_hits = [0] * self.num_experts
        t0 = time.perf_counter()
        for _ in range(max_new_chars):
            _, cache = self._forward_seq(ids)
            top_idx = cache[-1][6]
            for e in top_idx:
                expert_hits[e] += 1
            probs = cache[-1][11]
            next_id = max(range(len(probs)), key=lambda i: probs[i])
            ids.append(next_id)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return "".join(vocab[i] for i in ids), GenerationStats(max_new_chars, elapsed_ms, expert_hits)


def main() -> None:
    vocab = sorted(set(DEFAULT_CORPUS))
    c2i = {c: i for i, c in enumerate(vocab)}
    token_ids = [c2i[c] for c in DEFAULT_CORPUS]

    print(f"Vocab={len(vocab)}, Corpus={len(token_ids)} chars, Experts={NUM_EXPERTS} (Top-{TOP_K_EXPERTS} active)")
    model = NextGenHybridMoE(vocab_size=len(vocab))
    losses = model.train(token_ids, epochs=EPOCHS, lr=LR)

    weights_path = Path(__file__).with_name("nextgen_open_weights.json")
    model.export_open_weights(weights_path, vocab, losses[-1])

    reloaded, r_vocab = NextGenHybridMoE.load_open_weights(weights_path)
    text, stats = reloaded.generate("hybrid mamba ", r_vocab, max_new_chars=70)
    print(f"\nGenerated ({stats.elapsed_ms:.1f} ms, expert_hits={stats.expert_hits}):\n  {text}")


if __name__ == "__main__":
    main()
