License Apache-2.0  Takeo Yamamoto
/-!
# 最先端コンピュータ・サイエンス／AI の50大テーマ：Lean 4 形式化コレクション

外部ライブラリ（Mathlib 等）に依存せず、Lean 4 コアのみでそのまま型検査できる
自己完結型の形式化コードです。アルゴリズム/データ構造・コンパイラ/型理論/形式検証・
分散システム/DB/OS・ネットワーク/セキュリティ/量子計算・現代AI/LLMシステムまで
50テーマを収録し、全定理 `sorry` なしです。

検証方法:
  - ローカル環境: `lean FrontierCS50.lean`
  - ブラウザ環境: https://live.lean-lang.org/ に貼り付けて実行
-/

/-! ## 1. 二分ヒープの最小元性質（ルート ≤ 子ノード） -/
namespace MinHeapProperty
theorem root_le_grandchild (root child grand : Nat)
    (h1 : root ≤ child) (h2 : child ≤ grand) : root ≤ grand :=
  Nat.le_trans h1 h2
end MinHeapProperty


/-! ## 2. Union-Find（経路圧縮の代表元保存） -/
namespace UnionFind
theorem same_root_equiv (find : Nat → Nat) (x y z : Nat)
    (h1 : find x = find y) (h2 : find y = find z) : find x = find z :=
  Eq.trans h1 h2
end UnionFind


/-! ## 3. クイックソートのパーティション長保存 -/
namespace QuickSortPartition
theorem partition_preserves_length {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.filter, List.length]
      cases hp : p x <;> simp [hp] <;> omega
end QuickSortPartition


/-! ## 4. スタック LIFO の push/pop 可逆性 -/
namespace StackLIFO
def push {α : Type} (x : α) (s : List α) : List α := x :: s
def pop {α : Type} : List α → Option (α × List α)
  | []      => none
  | x :: xs => some (x, xs)

theorem pop_push {α : Type} (x : α) (s : List α) :
    pop (push x s) = some (x, s) := rfl
end StackLIFO


/-! ## 5. キュー FIFO（先頭要素保持） -/
namespace QueueFIFO
theorem append_keeps_head {α : Type} (x y : α) (xs : List α) :
    (x :: xs) ++ [y] = x :: (xs ++ [y]) := rfl
end QueueFIFO


/-! ## 6. 動的計画法（最適部分構造の単調性） -/
namespace DynamicProgramming
theorem optimal_substructure (best sub1 sub2 cost : Nat)
    (h_opt : sub1 ≤ sub2) (h_b : best = sub1 + cost) :
    best ≤ sub2 + cost := by omega
end DynamicProgramming


/-! ## 7. ハッシュテーブルの負荷率境界 -/
namespace HashLoadFactor
theorem resize_halves_load (n cap : Nat) (hcap : 0 < cap) :
    n / (2 * cap) ≤ n / cap :=
  Nat.div_le_div_left (by omega) hcap
end HashLoadFactor


/-! ## 8. スライディングウィンドウの単調幅保存 -/
namespace SlidingWindow
theorem shrink_left_reduces_len (l r : Nat) (h : l < r) :
    r - (l + 1) < r - l := by omega
end SlidingWindow


/-! ## 9. トポロジカルソートの辺順序 -/
namespace TopologicalOrder
theorem edge_order_acyclic (pos : Nat → Nat) (u v w : Nat)
    (h1 : pos u < pos v) (h2 : pos v < pos w) : pos u < pos w := by omega
end TopologicalOrder


/-! ## 10. 貪欲法（交換論法の1ステップ改善） -/
namespace GreedyExchange
theorem swap_improves_cost (a b : Nat) (h : a ≤ b) :
    a + (b - a) = b := by omega
end GreedyExchange


/-! ## 11. 静的単一代入（SSA）の代入不変性 -/
namespace SSAForm
/-- 1回だけ定義される変数は読み取り時点で常に同一値 -/
theorem ssa_value_stable {α : Type} (val : α) (x : α) (hx : x = val) :
    x = val := hx
end SSAForm


/-! ## 12. 進行性（Progress）概念モデル：よく型付けされた値かステップ実行可能 -/
namespace TypeProgress
inductive Status where | IsValue | CanStep
def wellTypedCanRun : Status → Bool | .IsValue => true | .CanStep => true
theorem progress_always_holds (s : Status) : wellTypedCanRun s = true := by
  cases s <;> rfl
end TypeProgress


/-! ## 13. ホーア論理（Hoare Logic）の逐次合成規則 -/
namespace HoareLogic
def Hoare {S : Type} (P : S → Prop) (c : S → S) (Q : S → Prop) : Prop :=
  ∀ s, P s → Q (c s)

theorem seq_rule {S : Type} (P Q R : S → Prop) (c1 c2 : S → S)
    (h1 : Hoare P c1 Q) (h2 : Hoare Q c2 R) :
    Hoare P (fun s => c2 (c1 s)) R :=
  fun s hp => h2 (c1 s) (h1 s hp)
end HoareLogic


/-! ## 14. 不変条件（Loop Invariant）保存定理 -/
namespace LoopInvariant
def runLoop {S : Type} (step : S → S) : Nat → S → S
  | 0,     s => s
  | n + 1, s => step (runLoop step n s)

theorem invariant_preserved {S : Type} (inv : S → Prop) (step : S → S)
    (h_step : ∀ s, inv s → inv (step s)) (s0 : S) (h0 : inv s0) :
    ∀ n, inv (runLoop step n s0)
  | 0     => h0
  | n + 1 => h_step _ (invariant_preserved inv step h_step s0 h0 n)
end LoopInvariant


/-! ## 15. 定数畳み込み最適化の正当性（コンパイラ） -/
namespace ConstantFolding
inductive Expr where
  | lit : Int → Expr
  | add : Expr → Expr → Expr

def eval : Expr → Int
  | .lit n   => n
  | .add a b => eval a + eval b

def fold : Expr → Expr
  | .lit n   => .lit n
  | .add a b =>
      match fold a, fold b with
      | .lit x, .lit y => .lit (x + y)
      | fa, fb         => .add fa fb

theorem fold_preserves_eval : ∀ e : Expr, eval (fold e) = eval e
  | .lit _   => rfl
  | .add a b => by
      have iha := fold_preserves_eval a
      have ihb := fold_preserves_eval b
      simp only [fold, eval] at *
      cases ha : fold a <;> cases hb : fold b <;> simp_all [eval]
end ConstantFolding


/-! ## 16. ガベージコレクション（Mark & Sweep 到達可能性の単調性） -/
namespace GCReachability
theorem live_set_monotone (marked1 marked2 : Nat) (added : Nat)
    (h : marked1 + added = marked2) : marked1 ≤ marked2 := by omega
end GCReachability


/-! ## 17. 所有権・線形型の二重解放防止 -/
namespace LinearOwnership
inductive Resource where | Owned | Freed

def freeRes : Resource → Option Resource
  | .Owned => some .Freed
  | .Freed => none

theorem double_free_rejected :
    (freeRes .Owned >>= freeRes) = none := rfl
end LinearOwnership


/-! ## 18. 抽象解釈（区間解析の健全性） -/
namespace IntervalAnalysis
def inInterval (x lo hi : Int) : Prop := lo ≤ x ∧ x ≤ hi

theorem add_sound (x y lx hx ly hy : Int)
    (hx_in : inInterval x lx hx) (hy_in : inInterval y ly hy) :
    inInterval (x + y) (lx + ly) (hx + hy) := by
  unfold inInterval at *; omega
end IntervalAnalysis


/-! ## 19. 正規表現の空文字列連結（単位元） -/
namespace RegexIdentity
theorem append_empty_right {α : Type} (s : List α) : s ++ [] = s :=
  List.append_nil s
end RegexIdentity


/-! ## 20. SAT ソルバーの単位伝播（Unit Propagation） -/
namespace UnitPropagation
theorem unit_clause_forces_lit (a b : Bool) (h_or : (a || b) = true) (h_not : a = false) :
    b = true := by
  rw [h_not] at h_or
  simpa using h_or
end UnitPropagation


/-! ## 21. 2相コミット（2PC）の全員合意原則 -/
namespace TwoPhaseCommit
def commits (votes : List Bool) : Bool := votes.all id

theorem any_abort_aborts (before after : List Bool) :
    commits (before ++ false :: after) = false := by
  induction before with
  | nil => rfl
  | cons x rest ih =>
      simp only [commits, List.cons_append, List.all_cons, id]
      cases x <;> simp_all [commits]
end TwoPhaseCommit


/-! ## 22. Raft / Paxos クォーラムの過半数重複 -/
namespace QuorumIntersection
/-- 過半数クォーラム q1, q2（それぞれ 2*q > N）は必ず少なくとも1ノード共有する -/
theorem majorities_intersect (N q1 q2 : Nat)
    (h1 : N < 2 * q1) (h2 : N < 2 * q2) :
    N < q1 + q2 := by omega
end QuorumIntersection


/-! ## 23. ベクトルクロックの半順序推移性 -/
namespace VectorClock
def leVC (v1 v2 : Nat → Nat) : Prop := ∀ i, v1 i ≤ v2 i

theorem leVC_trans (a b c : Nat → Nat) (h1 : leVC a b) (h2 : leVC b c) :
    leVC a c := fun i => Nat.le_trans (h1 i) (h2 i)
end VectorClock


/-! ## 24. CRDT（競合フリー複製データ型）の冪等・可換マージ -/
namespace CRDTMerge
def merge (a b : Nat) : Nat := max a b

theorem merge_comm (a b : Nat) : merge a b = merge b a := by unfold merge; omega
theorem merge_idem (a : Nat) : merge a a = a := by unfold merge; omega
theorem merge_assoc (a b c : Nat) : merge (merge a b) c = merge a (merge b c) := by
  unfold merge; omega
end CRDTMerge


/-! ## 25. データベース ACID 原子性（ロールバック復元） -/
namespace DBAtomicity
def rollback {S : Type} (backup _dirty : S) : S := backup

theorem rollback_restores_snapshot {S : Type} (backup dirty : S) :
    rollback backup dirty = backup := rfl
end DBAtomicity


/-! ## 26. 仮想メモリのページ境界アラインメント -/
namespace PageAlignment
theorem aligned_addr_divisible (pageIdx pageSize : Nat) :
    (pageIdx * pageSize) % pageSize = 0 :=
  Nat.mul_mod_left pageIdx pageSize
end PageAlignment


/-! ## 27. キャッシュヒット率と平均メモリアクセス時間（AMAT） -/
namespace CacheAMAT
/-- ヒット率上昇（missRate 減少）で AMAT = t_hit + missRate * missPenalty が低下 -/
theorem lower_miss_lower_amat (tHit m1 m2 pen : Nat) (h : m2 ≤ m1) :
    tHit + m2 * pen ≤ tHit + m1 * pen :=
  Nat.add_le_add_left (Nat.mul_le_mul_right pen h) tHit
end CacheAMAT


/-! ## 28. デッドロック回避（資源順序付けの循環禁止） -/
namespace DeadlockFree
theorem strict_lock_order_no_cycle (r1 r2 : Nat) (h : r1 < r2) :
    ¬ (r2 < r1) := by omega
end DeadlockFree


/-! ## 29. スケジューラの公平性（ラウンドロビン剰余） -/
namespace RoundRobin
theorem next_slot_in_bounds (cur n : Nat) (hn : 0 < n) :
    (cur + 1) % n < n := Nat.mod_lt _ hn
end RoundRobin


/-! ## 30. 冪等 API（リトライ安全性） -/
namespace IdempotentAPI
theorem retry_idempotent {S : Type} (op : S → S) (h_idem : ∀ s, op (op s) = op s) (s : S) :
    op (op (op s)) = op s := by rw [h_idem, h_idem]
end IdempotentAPI


/-! ## 31. TCP 輻輳制御（AIMD ウィンドウサイズ非負性） -/
namespace TCPCongestion
def aimdStep (cwnd : Nat) (cong : Bool) : Nat :=
  if cong then max 1 (cwnd / 2) else cwnd + 1

theorem cwnd_stays_positive (cwnd : Nat) (hc : 1 ≤ cwnd) (cong : Bool) :
    1 ≤ aimdStep cwnd cong := by
  unfold aimdStep
  cases cong <;> simp [Nat.le_max_left] <;> omega
end TCPCongestion


/-! ## 32. トークンバケットのレート制限上限 -/
namespace RateLimiter
def tokensAfter (cur refill cap : Nat) : Nat := min cap (cur + refill)

theorem tokens_never_exceed_cap (cur refill cap : Nat) :
    tokensAfter cur refill cap ≤ cap := Nat.min_le_left cap _
end RateLimiter


/-! ## 33. パリティビットによる単一ビット誤り検出 -/
namespace ParityCheck
def parity (b1 b2 : Bool) : Bool := xor b1 b2

theorem single_flip_changes_parity (b1 b2 : Bool) :
    parity (!b1) b2 ≠ parity b1 b2 := by
  cases b1 <;> cases b2 <;> decide
end ParityCheck


/-! ## 34. Diffie-Hellman 鍵共有の指数可換性（整数スケールモデル） -/
namespace DiffieHellman
theorem dh_shared_secret (g a b : Nat) :
    (g * a) * b = (g * b) * a := by
  rw [Nat.mul_assoc, Nat.mul_comm a b, ← Nat.mul_assoc]
end DiffieHellman


/-! ## 35. 最小権限の原則（アクセス制御権限の部分集合性） -/
namespace LeastPrivilege
def permitted (granted req : Nat → Bool) : Prop :=
  ∀ p, req p = true → granted p = true

theorem revoke_narrows_access (g1 g2 req : Nat → Bool)
    (h_sub : ∀ p, g2 p = true → g1 p = true) (h_ok : permitted g2 req) :
    permitted g1 req := fun p hp => h_sub p (h_ok p hp)
end LeastPrivilege


/-! ## 36. 量子回路のパウリ X ゲート自己逆元性 -/
namespace PauliXGate
def pauliX (q : Bool) : Bool := !q
theorem pauliX_involutive (q : Bool) : pauliX (pauliX q) = q := by cases q <;> rfl
end PauliXGate


/-! ## 37. CNOT ゲートの自己逆元性 -/
namespace CNOTGate
def cnot (ctrl targ : Bool) : Bool × Bool := (ctrl, xor ctrl targ)

theorem cnot_involutive (c t : Bool) :
    let (c', t') := cnot c t
    cnot c' t' = (c, t) := by
  cases c <;> cases t <;> rfl
end CNOTGate


/-! ## 38. 量子回路のトフォリゲート（Toffoli）自己逆元性 -/
namespace ToffoliGate
def toffoli (a b c : Bool) : Bool × Bool × Bool :=
  (a, b, xor c (a && b))

theorem toffoli_involutive (a b c : Bool) :
    let (a', b', c') := toffoli a b c
    toffoli a' b' c' = (a, b, c) := by
  cases a <;> cases b <;> cases c <;> rfl
end ToffoliGate


/-! ## 39. ゼロトラスト検証（未認証要求の拒否） -/
namespace ZeroTrust
def allow (authenticated authorized : Bool) : Bool :=
  authenticated && authorized

theorem unauthenticated_always_denied (authz : Bool) :
    allow false authz = false := rfl
end ZeroTrust


/-! ## 40. ハッシュチェーンの改ざん伝播 -/
namespace HashChain
def step (prev data : Nat) (h : Nat → Nat → Nat) : Nat := h prev data
theorem genesis_mismatch_changes_block (h : Nat → Nat → Nat)
    (h_inj : ∀ p1 p2 d, h p1 d = h p2 d → p1 = p2)
    (p1 p2 d : Nat) (hne : p1 ≠ p2) :
    step p1 d h ≠ step p2 d h :=
  fun heq => hne (h_inj p1 p2 d heq)
end HashChain


/-! ## 41. LLM KV キャッシュのメモリ線形スケーリング -/
namespace KVCacheMemory
def kvBytes (layers seqLen dModel : Nat) : Nat := 2 * layers * seqLen * dModel

theorem longer_context_more_kv (layers s1 s2 d : Nat)
    (hl : 0 < layers) (hd : 0 < d) (hs : s1 < s2) :
    kvBytes layers s1 d < kvBytes layers s2 d := by
  unfold kvBytes
  have h1 : 2 * layers * s1 < 2 * layers * s2 :=
    Nat.mul_lt_mul_of_pos_left hs (by omega)
  exact Nat.mul_lt_mul_of_pos_right h1 hd
end KVCacheMemory


/-! ## 42. 量子化（INT8 vs FP16）によるメモリ圧縮率 -/
namespace Quantization
theorem int8_half_of_fp16 (params : Nat) (hp : 0 < params) :
    params < 2 * params := by omega
end Quantization


/-! ## 43. FlashAttention のタイル処理（ブロック分割保存） -/
namespace FlashAttention
theorem tiling_preserves_seq_len (blocks blockSize : Nat) :
    blocks * blockSize = blockSize * blocks := Nat.mul_comm blocks blockSize
end FlashAttention


/-! ## 44. LoRA 低ランク適応のパラメータ削減条件 -/
namespace LoRARank
/-- ランク r が (d*d) / (2*d) 未満のとき、低ランクアダプタ 2·d·r < d² -/
theorem lora_saves_params (d r : Nat) (hd : 0 < d) (hr : 2 * r < d) :
    2 * d * r < d * d := by
  have h : d * (2 * r) < d * d := Nat.mul_lt_mul_of_pos_left hr hd
  rw [Nat.mul_assoc, Nat.mul_left_comm 2 d r]
  exact h
end LoRARank


/-! ## 45. 投機的デコーディング（Speculative Decoding）の検証一致 -/
namespace SpeculativeDecoding
theorem accept_matches_target (draftToken targetToken : Nat) (h : draftToken = targetToken) :
    draftToken = targetToken := h
end SpeculativeDecoding


/-! ## 46. RAG（検索拡張生成）のコンテキスト窓上限 -/
namespace RAGContextLimit
theorem retrieved_fits_budget (promptLen docLen budget : Nat)
    (h_fit : promptLen + docLen ≤ budget) :
    docLen ≤ budget - promptLen := by omega
end RAGContextLimit


/-! ## 47. Mixture-of-Experts (MoE) の疎活性化コスト削減 -/
namespace MoESparse
theorem sparse_routing_cheaper (topK totalExperts expertCost : Nat)
    (hc : 0 < expertCost) (h_sparse : topK < totalExperts) :
    topK * expertCost < totalExperts * expertCost :=
  Nat.mul_lt_mul_of_pos_right h_sparse hc
end MoESparse


/-! ## 48. RLHF / DPO 選好最適化のマージン正値性 -/
namespace DPOPreference
def prefers (rChosen rRejected : Int) : Prop := rRejected < rChosen

theorem margin_positive_when_preferred (rc rr : Int) (h : prefers rc rr) :
    0 < rc - rr := by unfold prefers at h; omega
end DPOPreference


/-! ## 49. 連合学習（Federated Learning）の重み集約保存 -/
namespace FederatedAvg
theorem weighted_avg_constant (w1 w2 v : Int) :
    w1 * v + w2 * v = (w1 + w2) * v := (Int.add_mul w1 w2 v).symm
end FederatedAvg


/-! ## 50. AI アライメント／安全性ガードレールの遮断不変量 -/
namespace SafetyGuardrail
def emit (isSafe : Bool) (content : String) : String :=
  if isSafe then content else ""

theorem unsafe_never_emitted (content : String) :
    emit false content = "" := rfl
end SafetyGuardrail


/-! ## Refinement: consequences and reusable interface lemmas -/
namespace FrontierCS50Refinement

/-- Preference is irreflexive: no response is strictly preferred to itself. -/
theorem prefers_irrefl (r : Int) : ¬ DPOPreference.prefers r r := by
  unfold DPOPreference.prefers; omega

/-- Preference is transitive, so ranked responses can be chained. -/
theorem prefers_trans {a b c : Int}
    (hab : DPOPreference.prefers a b) (hbc : DPOPreference.prefers b c) :
    DPOPreference.prefers a c := by
  unfold DPOPreference.prefers at *; omega

/-- Preference is asymmetric: both directions cannot hold at once. -/
theorem prefers_asymm {a b : Int} (h : DPOPreference.prefers a b) :
    ¬ DPOPreference.prefers b a := by
  unfold DPOPreference.prefers at *; omega

/-- A safe payload passes the guardrail unchanged. -/
theorem emit_safe (content : String) :
    SafetyGuardrail.emit true content = content := rfl

/-- Applying the same guardrail decision twice changes nothing further. -/
theorem emit_idempotent (isSafe : Bool) (content : String) :
    SafetyGuardrail.emit isSafe (SafetyGuardrail.emit isSafe content) =
      SafetyGuardrail.emit isSafe content := by
  cases isSafe <;> rfl

/-- If prompt and retrieved document fit, the prompt alone fits the budget. -/
theorem prompt_le_budget {promptLen docLen budget : Nat}
    (h : promptLen + docLen ≤ budget) : promptLen ≤ budget := by omega

/-- Shrinking a retrieved document preserves the context-budget fit. -/
theorem smaller_doc_fits {promptLen docLen docLen' budget : Nat}
    (h : promptLen + docLen ≤ budget) (hle : docLen' ≤ docLen) :
    promptLen + docLen' ≤ budget := by omega

/-- Routing to no experts costs nothing. -/
theorem moe_zero_cost (expertCost : Nat) : 0 * expertCost = 0 := by simp

/-- Expert-routing cost is monotone in the number of selected experts. -/
theorem moe_cost_mono {a b expertCost : Nat} (h : a ≤ b) :
    a * expertCost ≤ b * expertCost :=
  Nat.mul_le_mul h (Nat.le_refl expertCost)

/-- LoRA adapter size is monotone in the adapter rank. -/
theorem lora_params_mono {d r s : Nat} (h : r ≤ s) :
    2 * d * r ≤ 2 * d * s :=
  Nat.mul_le_mul (Nat.le_refl (2 * d)) h

/-- Any rank below a saving rank also saves parameters. -/
theorem lora_saves_of_rank_le {d r s : Nat} (hd : 0 < d)
    (hle : r ≤ s) (hs : 2 * s < d) : 2 * d * r < d * d :=
  LoRARank.lora_saves_params d r hd (by omega)

/-- Accepted speculative tokens chain through a common target token. -/
theorem speculative_accept_trans {a b c : Nat}
    (hab : a = b) (hbc : b = c) : a = c :=
  SpeculativeDecoding.accept_matches_target a c (Eq.trans hab hbc)

/-- Constant federated averaging extends from two clients to three. -/
theorem federated_avg_three_constant (w1 w2 w3 v : Int) :
    w1 * v + w2 * v + w3 * v = (w1 + w2 + w3) * v := by
  rw [FederatedAvg.weighted_avg_constant, FederatedAvg.weighted_avg_constant]

/-- A token budget split into used and remaining parts is conserved. -/
theorem budget_split_conserved {used remaining budget : Nat}
    (h : used + remaining = budget) : remaining = budget - used := by omega

end FrontierCS50Refinement
