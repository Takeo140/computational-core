# SR-AI：特殊相対性理論 物理AI パッケージ (`c = 1`)

ご提示の Lean 4 形式化（`SpecialRelativity.lean` / `namespace SR`）を数学的カーネルとして構築した、**Python 実行版 AI + ブラウザ対話版 Web アプリ + 自動テスト + Lean 4 原典** の完全パッケージです。

## 収録ファイル

- `SpecialRelativity.lean` — Lean 4 + Mathlib の特殊相対性理論 形式化コード（原典）
- `sr_ai.py` — 外部ライブラリ不要の Python 3 物理AI本体
  - `RelativisticCausalAttention`: 過去光円錐マスク & 固有時間重み付け（ローレンツ不変アテンション）
  - `TwinParadoxPlanner`: 逆三角不等式（`SR.twin_paradox`）に基づく最長固有時間ルート探索
  - `VelocityAdditionLayer`: `SR.vadd` による光速未満保証の再帰更新層
  - `RelativisticHMC`: 質量殻 `E² - p² = m²` を用いた発散しない物理最適化AI（古典的運動量SGDとの比較付き）
  - `verify_theorems()`: 全14定理のランダム数値監査
- `test_sr_ai.py` — `unittest` による自動検証テスト
- `sr_ai.html` — ブラウザでそのまま開けるインタラクティブ物理AI Web アプリ
  - タブ1: 因果時空AI（ミンコフスキー図 + AI推論コンソール + ブースト再生）
  - タブ2: 速度合成層（`SR.vadd` vs 線形加算・`SR.boost_comp` 検証）
  - タブ3: 物理最適化AI（Relativistic HMC vs 古典的運動量SGD のリアルタイム比較）
  - タブ4: E-p 質量殻 & Lean 4 定理ライブ監査

## 実行方法

```bash
# Python 物理AI デモ実行（観測者ブースト速度 v は任意指定可能）
python3 sr_ai.py --v 0.6

# 自動テスト実行
python3 -m unittest test_sr_ai.py -v
```

`sr_ai.html` は任意のモダンブラウザで直接開くだけで動作します（インターネット接続がある場合は Tailwind CSS / Lucide Icons を CDN から読み込みます）。
