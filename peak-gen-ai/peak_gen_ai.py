"""
peak_gen_ai.py
Non-Transformer Hybrid Generative AI (CPU / zero dependencies)
- Selective State Space Model (Mamba-style, O(L) time, O(1) state memory)
- Fixed-size Local Sliding-Window Recall (ring buffer, fixes SSM exact-recall gap)
- RMSNorm + SiLU gating + Temperature / Top-k sampling
License: Apache 2.0
"""

from __future__ import annotations

import math
import random
import time
from collections import deque
from dataclasses import dataclass

D_MODEL = 8
WIN_SIZE = 4
VOCAB_SIZE = 16


def silu(x: float) -> float:
    if x < -40.0:
        return 0.0
    if x > 40.0:
        return x
    return x / (1.0 + math.exp(-x))


def softplus(x: float) -> float:
    if x > 30.0:
        return x
    if x < -30.0:
        return 0.0
    return math.log1p(math.exp(x))


def rms_norm(v: list[float], eps: float = 1e-6) -> list[float]:
    mean_sq = sum(x * x for x in v) / len(v)
    inv = 1.0 / math.sqrt(mean_sq + eps)
    return [x * inv for x in v]


def softmax(scores: list[float]) -> list[float]:
    m = max(scores)
    exps = [math.exp(s - m) for s in scores]
    total = sum(exps)
    return [e / total for e in exps]


@dataclass
class HybridGenState:
    h: list[float]            # SSM compressed recurrent state: O(D_MODEL)
    ring: deque[list[float]]  # Fixed-size local recall window: O(WIN_SIZE * D_MODEL)


class HybridSelectiveSSM:
    """
    Non-Transformer Hybrid Generative Core:
      y_t = RMSNorm(x_t + alpha * SSM_t(x_t) + beta * LocalRecall_t(x_t))
    Total inference complexity per step: O(D_MODEL + WIN_SIZE * D_MODEL) = O(1) in sequence length L.
    """

    def __init__(self, seed: int = 42) -> None:
        rng = random.Random(seed)
        self.embed = [[rng.uniform(-0.5, 0.5) for _ in range(D_MODEL)] for _ in range(VOCAB_SIZE)]
        self.lam = [rng.uniform(0.15, 0.90) for _ in range(D_MODEL)]  # positive decay rates
        self.w_dt = [rng.uniform(-0.6, 0.6) for _ in range(D_MODEL)]
        self.w_b = [rng.uniform(0.2, 0.7) for _ in range(D_MODEL)]
        self.w_c = [rng.uniform(-0.6, 0.6) for _ in range(D_MODEL)]
        self.w_gate = [rng.uniform(-0.5, 0.5) for _ in range(D_MODEL)]
        self.lm_head = [[rng.uniform(-0.6, 0.6) for _ in range(D_MODEL)] for _ in range(VOCAB_SIZE)]
        self.alpha = 0.7
        self.beta = 0.3

    def init_state(self) -> HybridGenState:
        return HybridGenState(h=[0.0] * D_MODEL, ring=deque(maxlen=WIN_SIZE))

    def step(self, state: HybridGenState, token_id: int) -> tuple[HybridGenState, list[float]]:
        x = self.embed[token_id % VOCAB_SIZE]
        xn = rms_norm(x)

        # 1. Input-dependent Selective SSM step (O(D_MODEL))
        dt_raw = sum(w * xi for w, xi in zip(self.w_dt, xn))
        dt = min(max(softplus(dt_raw), 1e-3), 2.0)

        h_next = [0.0] * D_MODEL
        ssm_out = [0.0] * D_MODEL
        for i in range(D_MODEL):
            a_bar = math.exp(-dt * self.lam[i])  # strictly in (0, 1] -> stable
            b_bar = dt * self.w_b[i]
            h_next[i] = a_bar * state.h[i] + b_bar * xn[i]
            gate = silu(self.w_gate[i] * xn[i])
            ssm_out[i] = self.w_c[i] * h_next[i] * gate

        # 2. Fixed-window Local Recall (O(WIN_SIZE * D_MODEL), exact short-range recall)
        if state.ring:
            scale = 1.0 / math.sqrt(D_MODEL)
            scores = [sum(q * k for q, k in zip(xn, prev)) * scale for prev in state.ring]
            weights = softmax(scores)
            recall = [0.0] * D_MODEL
            for w, prev in zip(weights, state.ring):
                for i in range(D_MODEL):
                    recall[i] += w * prev[i]
        else:
            recall = [0.0] * D_MODEL

        # 3. Residual fusion + RMSNorm
        fused = [xn[i] + self.alpha * ssm_out[i] + self.beta * recall[i] for i in range(D_MODEL)]
        out = rms_norm(fused)

        ring_next = deque(state.ring, maxlen=WIN_SIZE)
        ring_next.append(out)

        logits = [sum(w * oi for w, oi in zip(row, out)) for row in self.lm_head]
        return HybridGenState(h=h_next, ring=ring_next), logits

    def sample_top_k(
        self, logits: list[float], rng: random.Random, temperature: float = 0.8, top_k: int = 4
    ) -> int:
        inv_t = 1.0 / max(temperature, 1e-4)
        scaled = [(l * inv_t, idx) for idx, l in enumerate(logits)]
        scaled.sort(key=lambda pair: pair[0], reverse=True)
        top = scaled[: max(1, min(top_k, len(scaled)))]
        probs = softmax([s for s, _ in top])
        r = rng.random()
        acc = 0.0
        for p, (_, idx) in zip(probs, top):
            acc += p
            if r <= acc:
                return idx
        return top[-1][1]

    def generate(
        self, prompt_tokens: list[int], max_new_tokens: int, seed: int = 7
    ) -> tuple[list[int], float]:
        rng = random.Random(seed)
        state = self.init_state()
        logits: list[float] = [0.0] * VOCAB_SIZE

        t0 = time.perf_counter()
        for tok in prompt_tokens:
            state, logits = self.step(state, tok)

        generated: list[int] = []
        for _ in range(max_new_tokens):
            nxt = self.sample_top_k(logits, rng, temperature=0.8, top_k=4)
            generated.append(nxt)
            state, logits = self.step(state, nxt)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return generated, elapsed_ms


def main() -> None:
    model = HybridSelectiveSSM(seed=42)
    sample_out, sample_ms = model.generate([1, 4, 2, 7], max_new_tokens=16, seed=7)
    print(f"Sample generation (16 tokens, {sample_ms:.3f} ms): {sample_out}")

    bench_len = 10_000
    _, bench_ms = model.generate([1], max_new_tokens=bench_len, seed=7)
    tps = bench_len / (bench_ms / 1000.0)
    print(f"Streaming benchmark: {bench_len} tokens in {bench_ms:.2f} ms ({tps:,.0f} tok/s), state=O(1)")


if __name__ == "__main__":
    main()
