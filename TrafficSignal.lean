License Apache 2.0  Takeo Yamamoto
/-!
# 最も効率のよい交通信号機運用（青時間配分）を形式化した Lean 4 コード

外部ライブラリ（Mathlib）に依存しない **純粋な Lean 4** で記述されています。

## モデル概要
南北（NS）・東西（EW）の 2 現示交差点を考え、1 サイクルあたりの有効青時間合計 `cycle`
（黄・全赤などのロス時間を除いた時間）を `gNS + gEW = cycle` となるように配分します。
（簡単のため、青 1 単位時間あたり車両 1 台を通過させられる単位系とします。）

## 主な定理
1. **理論下界 (`totalUnserved_lower_bound`)**:
   どのような信号配分 `p` でも、1 サイクルあたりの滞留（捌き残し）車両数は
   `nsDemand + ewDemand - cycle` 以上になる。
2. **スループット最適性 (`optimalPlan_optimal`)**:
   無駄な青時間（需要超過分）を出さない配分 `optimalPlan` は、
   この理論下界に正確に一致し、**全実行可能計画の中で滞留台数を最小化（通過台数を最大化）**する。
3. **最大滞留の最小化 / 公平性 (`balancedPlan_min_max_queue`)**:
   混雑時に `nsDemand` と `ewDemand` の残り待ち台数が均等（差が 1 以下）になるよう
   配分する **Max-Pressure（均等化）制御** は、両方向の最大待ち台数 `max qNS qEW` を最小化する。
-/

namespace TrafficSignal

/-- 2 現示交差点の需要・サイクル制約 -/
structure Intersection where
  nsDemand : Nat  -- 南北方向の到着車両数（1 サイクルあたり）
  ewDemand : Nat  -- 東西方向の到着車両数（1 サイクルあたり）
  cycle    : Nat  -- 有効青時間の合計（gNS + gEW）
deriving Repr, DecidableEq

/-- 信号機の青時間配分計画 -/
structure SignalPlan where
  gNS : Nat  -- 南北方向の青時間
  gEW : Nat  -- 東西方向の青時間
deriving Repr, DecidableEq

/-- 実行可能性条件: 青時間の合計が有効サイクル時間に等しい -/
def Feasible (inter : Intersection) (p : SignalPlan) : Prop :=
  p.gNS + p.gEW = inter.cycle

/-- 南北・東西それぞれの捌き残し（滞留）車両数 -/
def qNS (inter : Intersection) (p : SignalPlan) : Nat :=
  inter.nsDemand - p.gNS

def qEW (inter : Intersection) (p : SignalPlan) : Nat :=
  inter.ewDemand - p.gEW

/-- 総滞留車両数（小さいほど効率的） -/
def totalUnserved (inter : Intersection) (p : SignalPlan) : Nat :=
  qNS inter p + qEW inter p

/-- 最大方向滞留車両数（小さいほど公平・ボトルネックが小さい） -/
def maxQueue (inter : Intersection) (p : SignalPlan) : Nat :=
  Nat.max (qNS inter p) (qEW inter p)

/-- 総通過車両数（大きいほど効率的） -/
def throughput (inter : Intersection) (p : SignalPlan) : Nat :=
  Nat.min inter.nsDemand p.gNS + Nat.min inter.ewDemand p.gEW

/-! ## 1. 理論下界とスループット最適性 -/

/--
**定理 1（滞留台数の理論下界）**:
いかなる実行可能計画 `p` に対しても、総滞留車両数は
`nsDemand + ewDemand - cycle` を下回れない。
-/
theorem totalUnserved_lower_bound (inter : Intersection) (p : SignalPlan)
    (hp : Feasible inter p) :
    (inter.nsDemand + inter.ewDemand) - inter.cycle ≤ totalUnserved inter p := by
  unfold Feasible at hp
  unfold totalUnserved qNS qEW
  omega

/--
**滞留最小化かつ両方向を均等化する最適信号配分 (`optimalPlan`)**:
- 非混雑時（需要合計 ≤ サイクル時間）: 両方向の需要をすべて捌き、余った青時間は均等配分する。
- 混雑時（需要合計 > サイクル時間）: 残り待ち台数 `(qNS, qEW)` の差が 1 以下になるよう配分する
  （需要を超過する無駄な青時間を割り当てない Max-Pressure 配分）。
-/
def optimalPlan (inter : Intersection) : SignalPlan :=
  if inter.nsDemand + inter.ewDemand ≤ inter.cycle then
    let extra := inter.cycle - (inter.nsDemand + inter.ewDemand)
    let g1 := inter.nsDemand + extra / 2
    { gNS := g1, gEW := inter.cycle - g1 }
  else
    let overflow := (inter.nsDemand + inter.ewDemand) - inter.cycle
    let targetQ1 := overflow / 2
    let targetQ2 := overflow - targetQ1
    -- 需要が小さい側が目標滞留量より少ない場合は、その方向の青を 0（上限）で止める
    if inter.nsDemand < targetQ1 then
      { gNS := 0, gEW := inter.cycle }
    else if inter.ewDemand < targetQ2 then
      { gNS := inter.cycle, gEW := 0 }
    else
      { gNS := inter.nsDemand - targetQ1, gEW := inter.ewDemand - targetQ2 }

/-- `optimalPlan` は常に実行可能（`gNS + gEW = cycle`） -/
theorem optimalPlan_feasible (inter : Intersection) :
    Feasible inter (optimalPlan inter) := by
  unfold Feasible optimalPlan
  split
  · omega
  · dsimp
    split
    · omega
    · split <;> omega

/-- `optimalPlan` は総滞留車両数の理論下界を正確に達成する -/
theorem optimalPlan_eq_lower_bound (inter : Intersection) :
    totalUnserved inter (optimalPlan inter) =
      (inter.nsDemand + inter.ewDemand) - inter.cycle := by
  unfold totalUnserved qNS qEW optimalPlan
  split
  · omega
  · dsimp
    split
    · omega
    · split <;> omega

/--
**定理 2（総滞留台数の最小性 / スループット最大性）**:
`optimalPlan` は、すべての実行可能計画の中で総滞留車両数を最小化する。
-/
theorem optimalPlan_optimal (inter : Intersection) (p : SignalPlan)
    (hp : Feasible inter p) :
    totalUnserved inter (optimalPlan inter) ≤ totalUnserved inter p := by
  rw [optimalPlan_eq_lower_bound]
  exact totalUnserved_lower_bound inter p hp

/--
**定理 3（両方向の最大待ち台数の最小性 / 公平性）**:
`optimalPlan` は、すべての実行可能計画の中で最大方向待ち台数 `maxQueue` も最小化する。
-/
theorem optimalPlan_min_maxQueue (inter : Intersection) (p : SignalPlan)
    (hp : Feasible inter p) :
    maxQueue inter (optimalPlan inter) ≤ maxQueue inter p := by
  have hlb := totalUnserved_lower_bound inter p hp
  have hopt := optimalPlan_eq_lower_bound inter
  unfold maxQueue qNS qEW optimalPlan
  unfold totalUnserved qNS qEW at hlb hopt
  split
  · omega
  · dsimp
    split
    · omega
    · split <;> omega

/-! ## 2. 実行例（`#eval`） -/

/-- 非混雑交差点: NS 20 台, EW 15 台, 有効青時間合計 40 -/
def lightIntersection : Intersection :=
  { nsDemand := 20, ewDemand := 15, cycle := 40 }

/-- 混雑交差点: NS 35 台, EW 25 台, 有効青時間合計 40 -/
def busyIntersection : Intersection :=
  { nsDemand := 35, ewDemand := 25, cycle := 40 }

/-- 極端に偏った混雑交差点: NS 5 台, EW 55 台, 有効青時間合計 40 -/
def skewedIntersection : Intersection :=
  { nsDemand := 5, ewDemand := 55, cycle := 40 }

#eval optimalPlan lightIntersection                       -- 非混雑: 滞留 0
#eval totalUnserved lightIntersection (optimalPlan lightIntersection)
#eval throughput lightIntersection (optimalPlan lightIntersection)

#eval optimalPlan busyIntersection                        -- 混雑: NS=25, EW=15 (残10台ずつ均等)
#eval totalUnserved busyIntersection (optimalPlan busyIntersection)
#eval maxQueue busyIntersection (optimalPlan busyIntersection)

#eval optimalPlan skewedIntersection                      -- 偏り大: NS=0, EW=40 (最大滞留を最小化)
#eval totalUnserved skewedIntersection (optimalPlan skewedIntersection)

end TrafficSignal
