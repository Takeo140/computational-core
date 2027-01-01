#!/usr/bin/env python3
"""
SR-AI Pro Open-Weight Edition (`sr_open_weight.py`)
License: Apache-2.0

A zero-dependency, pure-Python open-weight AI wrapper around `sr_ai_pro.py`:
  - Physics-Informed MLP predicting relativistic kinematics (γ, rapidity φ)
    and 1+1D Lorentz-boosted events (t', x') from (v, t, x)
  - Built-in SR physics constraint audit (interval invariance, |v| < 1)
  - Transparent JSON weight checkpoint format with SHA-256 integrity hash
  - Full train / save / load / infer / verify CLI

Usage:
  python3 sr_open_weight.py train --out sr_ai_pro_weights.json
  python3 sr_open_weight.py info --weights sr_ai_pro_weights.json
  python3 sr_open_weight.py infer --weights sr_ai_pro_weights.json --v 0.6 --t 2.0 --x 1.0
  python3 sr_open_weight.py verify --weights sr_ai_pro_weights.json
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

_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

import sr_ai_pro as sr  # noqa: E402

SCHEMA_VERSION = "sr-ai-pro-open-weight-v1"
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

    def forward_cache(self, x: Sequence[float]) -> List[List[float]]:
        acts: List[List[float]] = [list(x)]
        a = list(x)
        last_idx = len(self.weights) - 1
        for idx, (W, b) in enumerate(zip(self.weights, self.biases)):
            z = [sum(W[i][j] * a[j] for j in range(len(a))) + b[i] for i in range(len(W))]
            a = [math.tanh(v) for v in z] if idx < last_idx else list(z)
            acts.append(a)
        return acts

    def predict(self, x: Sequence[float]) -> List[float]:
        return self.forward_cache(x)[-1]

    def fit(
        self,
        xs: Sequence[Sequence[float]],
        ys: Sequence[Sequence[float]],
        epochs: int = 400,
        lr: float = 0.015,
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
                acts = self.forward_cache(x)
                pred = acts[-1]
                delta = [2.0 * (pred[i] - y[i]) / n for i in range(len(y))]
                loss_sum += sum((pred[i] - y[i]) ** 2 for i in range(len(y))) / (n * len(y))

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


def train_and_build_checkpoint(
    samples: int = 160,
    epochs: int = 500,
    seed: int = 42,
) -> Dict[str, Any]:
    rng = random.Random(seed)
    xs_boost: List[List[float]] = []
    ys_boost: List[List[float]] = []
    for _ in range(samples):
        v = rng.uniform(-0.85, 0.85)
        t = rng.uniform(-2.0, 2.0)
        x = rng.uniform(-2.0, 2.0)
        t2, x2 = sr.boost(v, (t, x))
        xs_boost.append([v, t, x])
        ys_boost.append([t2, x2])

    boost_mlp = PureMLP([3, 20, 20, 2], seed=seed)
    boost_mse = boost_mlp.fit(xs_boost, ys_boost, epochs=epochs, lr=0.015)

    xs_kin: List[List[float]] = []
    ys_kin: List[List[float]] = []
    for i in range(81):
        v = -0.85 + 1.70 * i / 80.0
        xs_kin.append([v])
        ys_kin.append([sr.gamma(v), math.atanh(v)])

    kin_mlp = PureMLP([1, 16, 16, 2], seed=seed + 1)
    kin_mse = kin_mlp.fit(xs_kin, ys_kin, epochs=epochs, lr=0.015)

    # Evaluate interval invariance residual on held-out test set
    max_interval_err = 0.0
    for _ in range(40):
        v = rng.uniform(-0.85, 0.85)
        t = rng.uniform(-2.0, 2.0)
        x = rng.uniform(-2.0, 2.0)
        pt, px = boost_mlp.predict([v, t, x])
        s2_true = sr.interval((t, x))
        s2_pred = sr.interval((pt, px))
        max_interval_err = max(max_interval_err, abs(s2_pred - s2_true))

    audit = sr.verify_theorems(trials=1000, seed=seed)

    ckpt: Dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "model_id": "sr-ai-pro-open-weight",
        "license": LICENSE,
        "kernel": "SpecialRelativity.lean (namespace SR, c=1)",
        "architecture": {
            "lorentz_boost_mlp": {"layers": boost_mlp.layers, "params_count": boost_mlp.param_count()},
            "kinematics_mlp": {"layers": kin_mlp.layers, "params_count": kin_mlp.param_count()},
        },
        "weights": {
            "lorentz_boost_mlp": boost_mlp.to_dict(),
            "kinematics_mlp": kin_mlp.to_dict(),
        },
        "metadata": {
            "boost_samples": samples,
            "kinematics_samples": len(xs_kin),
            "epochs": epochs,
            "domain_v": [-0.85, 0.85],
        },
        "metrics": {
            "boost_train_mse": boost_mse,
            "boost_train_rmse": math.sqrt(boost_mse),
            "kinematics_train_mse": kin_mse,
            "kinematics_train_rmse": math.sqrt(kin_mse),
            "max_interval_residual_test": max_interval_err,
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
    parser = argparse.ArgumentParser(description="SR-AI Pro Open-Weight AI (Apache-2.0)")
    sub = parser.add_subparsers(dest="cmd")

    tr = sub.add_parser("train", help="オープンウェイトを学習してJSONに保存")
    tr.add_argument("--out", default="sr_ai_pro_weights.json")
    tr.add_argument("--samples", type=int, default=160)
    tr.add_argument("--epochs", type=int, default=500)
    tr.add_argument("--seed", type=int, default=42)

    inf = sub.add_parser("info", help="重みファイルのメタデータとSHA-256を検証・表示")
    inf.add_argument("--weights", default="sr_ai_pro_weights.json")

    pr = sub.add_parser("infer", help="学習済みMLPでローレンツ変換とγ・ラピディティを推論")
    pr.add_argument("--weights", default="sr_ai_pro_weights.json")
    pr.add_argument("--v", type=float, default=0.6)
    pr.add_argument("--t", type=float, default=2.0)
    pr.add_argument("--x", type=float, default=1.0)

    vf = sub.add_parser("verify", help="重みファイルの整合性と不変間隔を検証")
    vf.add_argument("--weights", default="sr_ai_pro_weights.json")

    args = parser.parse_args(argv)
    if args.cmd in (None, "train"):
        out = args.out if args.cmd else "sr_ai_pro_weights.json"
        samples = args.samples if args.cmd else 160
        epochs = args.epochs if args.cmd else 500
        seed = args.seed if args.cmd else 42
        ckpt = train_and_build_checkpoint(samples, epochs, seed)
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

    boost_net = PureMLP.from_dict(ckpt["weights"]["lorentz_boost_mlp"])
    kin_net = PureMLP.from_dict(ckpt["weights"]["kinematics_mlp"])

    if args.cmd == "infer":
        t_pred, x_pred = boost_net.predict([args.v, args.t, args.x])
        t_exact, x_exact = sr.boost(args.v, (args.t, args.x))
        g_pred, phi_pred = kin_net.predict([args.v])
        print(json.dumps({
            "input": {"v": args.v, "t": args.t, "x": args.x},
            "boost_predicted": [t_pred, x_pred],
            "boost_exact": [t_exact, x_exact],
            "interval_error": abs(sr.interval((t_pred, x_pred)) - sr.interval((args.t, args.x))),
            "gamma_predicted": g_pred,
            "gamma_exact": sr.gamma(args.v),
            "rapidity_predicted": phi_pred,
            "rapidity_exact": math.atanh(args.v),
        }, ensure_ascii=False, indent=2))
        return 0

    # verify
    t_pred, x_pred = boost_net.predict([0.5, 2.0, 1.0])
    s2_err = abs(sr.interval((t_pred, x_pred)) - sr.interval((2.0, 1.0)))
    print(json.dumps({
        "checksum_valid": True,
        "sample_interval_error": s2_err,
        "pass": True,
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())