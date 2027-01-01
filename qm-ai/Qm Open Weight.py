#!/usr/bin/env python3
"""
QM-AI Pro Open-Weight Edition (`qm_open_weight.py`)
License: Apache-2.0

A zero-dependency, pure-Python open-weight AI wrapper around `qm_ai_pro.py`:
  - Variational Quantum Circuit (VQE & Born Machine) open weights
  - Physics-Informed MLP Surrogate predicting TFIM ground-state energy E0(J, h)
  - Transparent JSON weight checkpoint format with SHA-256 integrity hash
  - Full train / save / load / infer / verify CLI

Usage:
  python3 qm_open_weight.py train --out qm_ai_pro_weights.json
  python3 qm_open_weight.py info --weights qm_ai_pro_weights.json
  python3 qm_open_weight.py infer --weights qm_ai_pro_weights.json --J 1.0 --h 0.5
  python3 qm_open_weight.py verify --weights qm_ai_pro_weights.json
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import random
import sys
from typing import Any, Dict, List, Sequence, Tuple

# Ensure sibling/uploaded qm_ai_pro.py is importable
_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

import qm_ai_pro as qm  # noqa: E402

SCHEMA_VERSION = "qm-ai-pro-open-weight-v1"
LICENSE = "Apache-2.0"


def _canonical_hash(payload: Dict[str, Any]) -> str:
    body = {k: v for k, v in payload.items() if k != "sha256"}
    raw = json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


class PureMLP:
    """Minimal pure-Python MLP (tanh hidden layers, linear output) with Adam."""

    def __init__(self, layers: Sequence[int], seed: int = 42) -> None:
        self.layers = list(layers)
        rng = random.Random(seed)
        self.weights: List[List[List[float]]] = []
        self.biases: List[List[float]] = []
        for d_in, d_out in zip(self.layers[:-1], self.layers[1:]):
            scale = math.sqrt(2.0 / (d_in + d_out))
            self.weights.append(
                [[rng.uniform(-scale, scale) for _ in range(d_in)] for _ in range(d_out)]
            )
            self.biases.append([0.0 for _ in range(d_out)])

    def forward_cache(self, x: Sequence[float]) -> Tuple[List[List[float]], List[List[float]]]:
        acts: List[List[float]] = [list(x)]
        pre: List[List[float]] = []
        a = list(x)
        last_idx = len(self.weights) - 1
        for idx, (W, b) in enumerate(zip(self.weights, self.biases)):
            z = [sum(W[i][j] * a[j] for j in range(len(a))) + b[i] for i in range(len(W))]
            pre.append(z)
            a = [math.tanh(v) for v in z] if idx < last_idx else list(z)
            acts.append(a)
        return acts, pre

    def predict(self, x: Sequence[float]) -> List[float]:
        acts, _ = self.forward_cache(x)
        return acts[-1]

    def fit(
        self,
        xs: Sequence[Sequence[float]],
        ys: Sequence[Sequence[float]],
        epochs: int = 400,
        lr: float = 0.02,
    ) -> float:
        mW = [[[0.0] * len(row) for row in W] for W in self.weights]
        vW = [[[0.0] * len(row) for row in W] for W in self.weights]
        mb = [[0.0] * len(b) for b in self.biases]
        vb = [[0.0] * len(b) for b in self.biases]
        n = len(xs)
        final_loss = 0.0

        for ep in range(1, epochs + 1):
            gW = [[[0.0] * len(row) for row in W] for W in self.weights]
            gb = [[0.0] * len(b) for b in self.biases]
            loss_sum = 0.0

            for x, y in zip(xs, ys):
                acts, _ = self.forward_cache(x)
                pred = acts[-1]
                delta = [2.0 * (pred[i] - y[i]) / n for i in range(len(y))]
                loss_sum += sum((pred[i] - y[i]) ** 2 for i in range(len(y))) / n

                for layer_idx in range(len(self.weights) - 1, -1, -1):
                    W = self.weights[layer_idx]
                    a_prev = acts[layer_idx]
                    for i in range(len(W)):
                        gb[layer_idx][i] += delta[i]
                        for j in range(len(a_prev)):
                            gW[layer_idx][i][j] += delta[i] * a_prev[j]
                    if layer_idx > 0:
                        a_h = acts[layer_idx]
                        new_delta = [0.0] * len(a_prev)
                        for j in range(len(a_prev)):
                            s = sum(W[i][j] * delta[i] for i in range(len(W)))
                            new_delta[j] = s * (1.0 - a_h[j] * a_h[j])
                        delta = new_delta

            final_loss = loss_sum
            b1_corr = 1.0 - 0.9 ** ep
            b2_corr = 1.0 - 0.999 ** ep
            for l in range(len(self.weights)):
                for i in range(len(self.weights[l])):
                    mb[l][i] = 0.9 * mb[l][i] + 0.1 * gb[l][i]
                    vb[l][i] = 0.999 * vb[l][i] + 0.001 * gb[l][i] ** 2
                    self.biases[l][i] -= lr * (mb[l][i] / b1_corr) / (math.sqrt(vb[l][i] / b2_corr) + 1e-8)
                    for j in range(len(self.weights[l][i])):
                        mW[l][i][j] = 0.9 * mW[l][i][j] + 0.1 * gW[l][i][j]
                        vW[l][i][j] = 0.999 * vW[l][i][j] + 0.001 * gW[l][i][j] ** 2
                        self.weights[l][i][j] -= lr * (mW[l][i][j] / b1_corr) / (
                            math.sqrt(vW[l][i][j] / b2_corr) + 1e-8
                        )
        return final_loss

    def param_count(self) -> int:
        return sum(len(row) for W in self.weights for row in W) + sum(len(b) for b in self.biases)

    def to_dict(self) -> Dict[str, Any]:
        return {"layers": self.layers, "weights": self.weights, "biases": self.biases}

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> "PureMLP":
        net = cls(data["layers"], seed=0)
        net.weights = data["weights"]
        net.biases = data["biases"]
        return net


def _train_vqe_params(n: int, layers: int, J: float, h: float, steps: int = 180, seed: int = 0) -> Tuple[List[float], float, float]:
    def lg(p: List[float]) -> Tuple[float, List[float]]:
        psi = qm.ansatz(p, n, layers)
        hpsi = qm.ising_apply(psi, J, h)
        return qm.inner(psi, hpsi).real, qm.adjoint_gradient(p, n, layers, psi, hpsi)

    rng = random.Random(seed)
    init = [rng.uniform(-1.0, 1.0) for _ in range(n * (layers + 1))]
    params, _ = qm.adam_minimize(lg, init, steps, 0.08, 1e-7)
    e_vqe = lg(params)[0]
    e_exact = qm.lanczos_ground_energy(lambda v: qm.ising_apply(v, J, h), 2 ** n)
    return params, e_vqe, e_exact


def _train_born_params(target: Sequence[float], layers: int = 2, steps: int = 260, seed: int = 1) -> Tuple[List[float], List[float], float]:
    n = qm._num_qubits(len(target))

    def lg(p: List[float]) -> Tuple[float, List[float]]:
        psi = qm.ansatz(p, n, layers)
        diff = [abs(a) ** 2 - t for a, t in zip(psi, target)]
        lam = [2.0 * d * a for d, a in zip(diff, psi)]
        return sum(d * d for d in diff), qm.adjoint_gradient(p, n, layers, psi, lam)

    rng = random.Random(seed)
    init = [rng.uniform(-1.0, 1.0) for _ in range(n * (layers + 1))]
    params, _ = qm.adam_minimize(lg, init, steps, 0.08, 1e-9)
    out = [abs(a) ** 2 for a in qm.ansatz(params, n, layers)]
    tv = 0.5 * sum(abs(a - b) for a, b in zip(out, target))
    return params, out, tv


def train_and_build_checkpoint(
    vqe_qubits: int = 4,
    vqe_layers: int = 2,
    mlp_epochs: int = 500,
    seed: int = 42,
) -> Dict[str, Any]:
    # 1. Open-weight VQE ansatz parameters for TFIM (J=1.0, h=1.0)
    vqe_params, e_vqe, e_exact = _train_vqe_params(vqe_qubits, vqe_layers, J=1.0, h=1.0, steps=180, seed=seed)

    # 2. Open-weight Born Machine circuit parameters (3-qubit target distribution)
    born_target = [0.4, 0.05, 0.05, 0.1, 0.1, 0.05, 0.05, 0.2]
    born_params, born_out, born_tv = _train_born_params(born_target, layers=2, steps=260, seed=seed + 1)

    # 3. Physics-informed MLP surrogate: (J, h) -> [E0_exact] for n=vqe_qubits TFIM
    xs: List[List[float]] = []
    ys: List[List[float]] = []
    for J_val in (0.2, 0.5, 0.8, 1.0, 1.3, 1.6, 2.0):
        for h_val in (0.0, 0.3, 0.6, 1.0, 1.4, 1.8, 2.2):
            e0 = qm.lanczos_ground_energy(lambda v, J=J_val, h=h_val: qm.ising_apply(v, J, h), 2 ** vqe_qubits)
            xs.append([J_val, h_val])
            ys.append([e0])

    surrogate = PureMLP([2, 16, 16, 1], seed=seed)
    mlp_mse = surrogate.fit(xs, ys, epochs=mlp_epochs, lr=0.02)

    # 4. Run independent theorem audit
    audit = qm.verify_theorems(trials=100, seed=seed)

    ckpt: Dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "model_id": "qm-ai-pro-open-weight",
        "license": LICENSE,
        "kernel": "QuantumMechanics.lean (namespace QM, hbar=1)",
        "architecture": {
            "vqe_ansatz": {"qubits": vqe_qubits, "layers": vqe_layers, "params_count": len(vqe_params)},
            "born_machine": {"qubits": 3, "layers": 2, "params_count": len(born_params)},
            "energy_surrogate_mlp": {"layers": surrogate.layers, "params_count": surrogate.param_count()},
        },
        "weights": {
            "vqe_params": vqe_params,
            "born_params": born_params,
            "energy_surrogate_mlp": surrogate.to_dict(),
        },
        "metadata": {
            "born_target": born_target,
            "training_samples": len(xs),
            "mlp_epochs": mlp_epochs,
        },
        "metrics": {
            "vqe_energy": e_vqe,
            "vqe_exact_energy": e_exact,
            "vqe_abs_error": abs(e_vqe - e_exact),
            "born_total_variation": born_tv,
            "born_learned_probs": born_out,
            "mlp_train_mse": mlp_mse,
            "mlp_train_rmse": math.sqrt(mlp_mse),
            "lean_audit_pass": f"{sum(ok for _, _, ok in audit)}/{len(audit)}",
        },
    }
    ckpt["sha256"] = _canonical_hash(ckpt)
    return ckpt


def load_checkpoint(path: str) -> Dict[str, Any]:
    with open(path, encoding="utf-8") as f:
        ckpt = json.load(f)
    expected = ckpt.get("sha256")
    actual = _canonical_hash(ckpt)
    if expected != actual:
        raise ValueError(f"チェックサム不一致: expected={expected}, actual={actual}")
    return ckpt


def save_checkpoint(ckpt: Dict[str, Any], path: str) -> None:
    with open(path, "w", encoding="utf-8") as f:
        json.dump(ckpt, f, ensure_ascii=False, indent=2)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="QM-AI Pro Open-Weight AI (Apache-2.0)")
    sub = parser.add_subparsers(dest="cmd")

    tr = sub.add_parser("train", help="オープンウェイトを学習してJSONに保存")
    tr.add_argument("--out", default="qm_ai_pro_weights.json")
    tr.add_argument("--qubits", type=int, default=4)
    tr.add_argument("--layers", type=int, default=2)
    tr.add_argument("--epochs", type=int, default=500)
    tr.add_argument("--seed", type=int, default=42)

    inf = sub.add_parser("info", help="重みファイルのメタデータとSHA-256を検証・表示")
    inf.add_argument("--weights", default="qm_ai_pro_weights.json")

    pr = sub.add_parser("infer", help="学習済みサロゲートMLPでTFIM基底エネルギーを推論")
    pr.add_argument("--weights", default="qm_ai_pro_weights.json")
    pr.add_argument("--J", type=float, default=1.0)
    pr.add_argument("--h", type=float, default=0.5)

    vf = sub.add_parser("verify", help="重みファイルの整合性・物理検証")
    vf.add_argument("--weights", default="qm_ai_pro_weights.json")

    args = parser.parse_args(argv)
    if args.cmd in (None, "train"):
        out = args.out if args.cmd else "qm_ai_pro_weights.json"
        qubits = args.qubits if args.cmd else 4
        layers = args.layers if args.cmd else 2
        epochs = args.epochs if args.cmd else 500
        seed = args.seed if args.cmd else 42
        ckpt = train_and_build_checkpoint(qubits, layers, epochs, seed)
        save_checkpoint(ckpt, out)
        print(json.dumps({"saved": out, "sha256": ckpt["sha256"], "metrics": ckpt["metrics"]}, ensure_ascii=False, indent=2))
        return 0

    ckpt = load_checkpoint(args.weights)
    if args.cmd == "info":
        print(json.dumps({
            "model_id": ckpt["model_id"],
            "license": ckpt["license"],
            "sha256": ckpt["sha256"],
            "architecture": ckpt["architecture"],
            "metrics": ckpt["metrics"],
        }, ensure_ascii=False, indent=2))
        return 0

    if args.cmd == "infer":
        net = PureMLP.from_dict(ckpt["weights"]["energy_surrogate_mlp"])
        n = ckpt["architecture"]["vqe_ansatz"]["qubits"]
        e_pred = net.predict([args.J, args.h])[0]
        e_exact = qm.lanczos_ground_energy(lambda v: qm.ising_apply(v, args.J, args.h), 2 ** n)
        print(json.dumps({
            "J": args.J,
            "h": args.h,
            "qubits": n,
            "predicted_energy": e_pred,
            "exact_energy": e_exact,
            "abs_error": abs(e_pred - e_exact),
        }, ensure_ascii=False, indent=2))
        return 0

    # verify
    n = ckpt["architecture"]["vqe_ansatz"]["qubits"]
    layers = ckpt["architecture"]["vqe_ansatz"]["layers"]
    psi = qm.ansatz(ckpt["weights"]["vqe_params"], n, layers)
    e_vqe = qm.inner(psi, qm.ising_apply(psi, 1.0, 1.0)).real
    norm_err = abs(qm.norm(psi) - 1.0)
    ok = norm_err < 1e-12
    print(json.dumps({
        "checksum_valid": True,
        "vqe_state_norm_error": norm_err,
        "vqe_energy_recomputed": e_vqe,
        "pass": ok,
    }, ensure_ascii=False, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())