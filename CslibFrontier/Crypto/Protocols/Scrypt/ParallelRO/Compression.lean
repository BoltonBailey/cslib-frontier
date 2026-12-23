/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Scrypt.ParallelRO.Model
import CslibFrontier.Crypto.Primitives.MemoryHard.ParallelRO
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Positivity

/-!
# Single-vertex guessing and lockstep multi-copy compression for `ROMix`

This internal infrastructure module proves the two compression bounds needed for the `Ω(N² w)`
domain-separated parallel-ROM cumulative memory-hardness lower bound on the `ROMixOracle` model
(see `CslibFrontier.Crypto.Protocols.Scrypt.ParallelRO.Model` and
`CslibFrontier.Crypto.Protocols.Scrypt.ParallelRO`):

1. **Single-vertex guessing (`ChainNode`, `SingleGuess`, `BadSingleGuess`,
   `prob_badSingleGuess_le`, `exists_singleGuess_of_short_delay`):** at any round `r` with
   `(A.stateAt H r).length < h`, predicting the next evaluation-spine query (or final output)
   without first querying the preceding spine node succeeds with probability at most
   `(A.rounds + 1) / 2 ^ r_sec`.
2. **Lockstep multi-copy compression (`SolvableWithin`, `FastAt`, `IsSeparated`,
   `exists_separated_subset`, `BadCompressAt`, `prob_badCompressAt_le`):** given a `(Δ + 1)`-
   separated set `S` of `t` buckets each having at least a `1 / 4` fraction of `Δ`-solvable outputs
   `y`, a `0`-initial-state lockstep adversary `combAdv` simulates `t` copies of `A` on
   `fillChainDAG N` with at most `t * q` queries; invoking `card_subset_exPostFacto_le` at round
   `0` and averaging over uniform bucket witnesses bounds the probability of `BadCompressAt` by
   `q / 2 ^ r_sec`.

## Main definitions

* `Cslib.Crypto.Protocols.Scrypt.ChainNode`, `Cslib.Crypto.Protocols.Scrypt.chainNodeQuery`,
  `Cslib.Crypto.Protocols.Scrypt.SingleGuess`, `Cslib.Crypto.Protocols.Scrypt.BadSingleGuess`
* `Cslib.Crypto.Protocols.Scrypt.SolvableWithin`, `Cslib.Crypto.Protocols.Scrypt.FastAt`,
  `Cslib.Crypto.Protocols.Scrypt.IsSeparated`, `Cslib.Crypto.Protocols.Scrypt.BadCompressAt`

## Main results

* `Cslib.Crypto.Protocols.Scrypt.prob_badSingleGuess_le`
* `Cslib.Crypto.Protocols.Scrypt.exists_singleGuess_of_short_delay`
* `Cslib.Crypto.Protocols.Scrypt.exists_separated_subset`
* `Cslib.Crypto.Protocols.Scrypt.prob_badCompressAt_le`

## References

* [C. Percival and S. Josefsson, *The scrypt Password-Based Key Derivation Function*,
  RFC 7914][RFC7914], Section 5.
* [J. Alwen, B. Chen, K. Pietrzak, L. Reyzin, and S. Tessaro, *Scrypt is Maximally
  Memory-Hard*][AlwenChenPietrzakReyzinTessaro2017] (background provenance; internal locators not
  verified).
-/

public section

namespace Cslib.Crypto.Protocols.Scrypt

open Cslib.Crypto Cslib.Crypto.MemoryHard Cslib.Probability

/-! ## Forward simulation and window queries -/

section WindowQueries

/-- If `H₁` and `H₂` agree on `A`'s state at `r` and agree on every query submitted by `A` on `H₁`
in rounds `[r, r + k)`, then `A.stateAt H₁ (r + k) = A.stateAt H₂ (r + k)`. -/
theorem stateAt_eq_of_agree_window {N w : ℕ} (A : ROMixParallelROAdversary N w)
    {H₁ H₂ : ROMixOracle N w} {r : Fin (A.rounds + 1)}
    (hst : A.stateAt H₁ r = A.stateAt H₂ r) (k : ℕ) (hk : r.val + k ≤ A.rounds)
    (hagree : ∀ j : Fin A.rounds, r.val ≤ j.val → j.val < r.val + k →
      ∀ qry ∈ A.queryBatch H₁ j, H₁.eval qry = H₂.eval qry) :
    A.stateAt H₁ ⟨r.val + k, by omega⟩ = A.stateAt H₂ ⟨r.val + k, by omega⟩ := by
  induction k with
  | zero => exact hst
  | succ m ih =>
    let j : Fin A.rounds := ⟨r.val + m, by omega⟩
    have hprev : A.stateAt H₁ j.castSucc = A.stateAt H₂ j.castSucc :=
      ih (by omega) fun j' h1 h2 => hagree j' h1 (by omega)
    change A.stateAt H₁ j.succ = A.stateAt H₂ j.succ
    rw [ROMixParallelROAdversary.stateAt_succ, ROMixParallelROAdversary.stateAt_succ, hprev]
    congr 1
    refine List.map_congr_left fun qry hqry =>
      hagree j (by simp [j]) (by simp [j]) qry
        (by rw [ROMixParallelROAdversary.queryBatch, hprev]; exact hqry)

/-- Queries submitted by `A` on `H` in rounds `[r, r')`. -/
private def romixWindowQueries {N w : ℕ} (A : ROMixParallelROAdversary N w)
    (H : ROMixOracle N w) (r r' : ℕ) : List (ROMixQuery N w) :=
  (((List.finRange A.rounds).drop r).take (r' - r)).flatMap (A.queryBatch H)

/-- The length of any query window is bounded by `A.totalQueries H`. -/
private theorem length_romixWindowQueries_le {N w : ℕ} (A : ROMixParallelROAdversary N w)
    (H : ROMixOracle N w) (r r' : ℕ) :
    (romixWindowQueries A H r r').length ≤ A.totalQueries H := by
  have htot : ((List.finRange A.rounds).flatMap (A.queryBatch H)).length = A.totalQueries H := by
    rw [List.length_flatMap, ROMixParallelROAdversary.totalQueries, Fin.sum_univ_def]
  rw [← htot, romixWindowQueries]
  calc ((((List.finRange A.rounds).drop r).take (r' - r)).flatMap (A.queryBatch H)).length
      ≤ (((List.finRange A.rounds).drop r).flatMap (A.queryBatch H)).length := by
          conv_rhs => rw [← List.take_append_drop (r' - r) ((List.finRange A.rounds).drop r)]
          rw [List.flatMap_append, List.length_append]; omega
    _ ≤ ((List.finRange A.rounds).flatMap (A.queryBatch H)).length := by
          conv_rhs => rw [← List.take_append_drop r (List.finRange A.rounds)]
          rw [List.flatMap_append, List.length_append]; omega

/-- Membership characterization for `romixWindowQueries`. -/
private theorem mem_romixWindowQueries_iff {N w : ℕ} (A : ROMixParallelROAdversary N w)
    (H : ROMixOracle N w) {r r' : ℕ} (qry : ROMixQuery N w) :
    qry ∈ romixWindowQueries A H r r' ↔
      ∃ j : Fin A.rounds, r ≤ j.val ∧ j.val < r' ∧ qry ∈ A.queryBatch H j := by
  rw [romixWindowQueries, List.mem_flatMap]
  simp only [List.mem_iff_getElem, List.length_take, List.length_drop, List.length_finRange,
    List.getElem_take, List.getElem_drop, List.getElem_finRange]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, hq⟩
    exact ⟨⟨r + k, by omega⟩, by dsimp only; omega, by dsimp only; omega, hq⟩
  · rintro ⟨j, h1, h2, hq⟩
    exact ⟨j, ⟨j.val - r, by omega, by simp [Fin.ext_iff]; omega⟩, hq⟩

/-- Every smaller window `[r, b₁)` is a list prefix of any larger window `[r, b₂)`. -/
private theorem romixWindowQueries_prefix {N w : ℕ} (A : ROMixParallelROAdversary N w)
    (H : ROMixOracle N w) {r b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    ∃ rest, romixWindowQueries A H r b₂ = romixWindowQueries A H r b₁ ++ rest :=
  ⟨((((List.finRange A.rounds).drop r).take (b₂ - r)).drop (b₁ - r)).flatMap (A.queryBatch H), by
    rw [romixWindowQueries, romixWindowQueries, ← List.flatMap_append]
    congr 1
    rw [show ((List.finRange A.rounds).drop r).take (b₁ - r) =
      (((List.finRange A.rounds).drop r).take (b₂ - r)).take (b₁ - r) by
        rw [List.take_take, Nat.min_eq_left (by omega)],
      List.take_append_drop]⟩

/-- One-round extension of `romixWindowQueries`. -/
private theorem romixWindowQueries_succ {N w : ℕ} (A : ROMixParallelROAdversary N w)
    (H : ROMixOracle N w) {r m : ℕ} (hm : r + m < A.rounds) :
    romixWindowQueries A H r (r + (m + 1)) =
      romixWindowQueries A H r (r + m) ++ A.queryBatch H ⟨r + m, hm⟩ := by
  rw [romixWindowQueries, romixWindowQueries, show r + (m + 1) - r = m + 1 by omega,
    show r + m - r = m by omega, List.take_succ_eq_append_getElem (by simp; omega),
    List.flatMap_append, List.flatMap_singleton]
  simp

/-- If `target` appears in `l`, then `l.findIdx? (fun x => decide (x = target))` returns its first
index `m < l.length` with `l[m] = target` and `l[k]? ≠ some target` for all `k < m`. -/
private theorem exists_first_findIdx {α : Type*} [DecidableEq α] (l : List α) (target : α)
    (hmem : target ∈ l) :
    ∃ (m : ℕ) (hm : m < l.length),
      l.findIdx? (fun x => decide (x = target)) = some m ∧
      l[m]'hm = target ∧
      ∀ k < m, l[k]? ≠ some target := by
  cases hf : l.findIdx? (fun x => decide (x = target)) with
  | none =>
    have := List.findIdx?_eq_none_iff.mp hf target hmem
    simp at this
  | some m =>
    obtain ⟨hm_len, hm_p, hm_prev⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
    refine ⟨m, hm_len, rfl, of_decide_eq_true hm_p, fun k hk hget => ?_⟩
    have hkl : k < l.length := by omega
    rw [List.getElem?_eq_getElem hkl] at hget
    have := hm_prev k hk
    simp [Option.some.inj hget] at this

/-- If `H₁` and `H₂` start at the same state at `r`, agree on every query other than `badQ`, and
`A` on `H₁` never submits `badQ` in `[r, b)`, then `A`'s query batches agree across `[r, b]`. -/
private theorem romixWindowQueries_eq_of_agree_before {N w : ℕ}
    (A : ROMixParallelROAdversary N w) {H₁ H₂ : ROMixOracle N w} {r : Fin (A.rounds + 1)}
    (hst : A.stateAt H₁ r = A.stateAt H₂ r) {badQ : ROMixQuery N w}
    (hdiff : ∀ qry, qry ≠ badQ → H₁.eval qry = H₂.eval qry)
    {b : ℕ} (hb : b < A.rounds)
    (hnoq : ∀ j' : Fin A.rounds, r.val ≤ j'.val → j'.val < b → badQ ∉ A.queryBatch H₁ j') :
    romixWindowQueries A H₁ r.val (b + 1) = romixWindowQueries A H₂ r.val (b + 1) := by
  simp only [romixWindowQueries]
  refine List.flatMap_congr fun j hj => ?_
  rw [List.mem_iff_getElem] at hj
  obtain ⟨k, hk, rfl⟩ := hj
  simp only [List.length_take, List.length_drop, List.length_finRange] at hk
  simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange]
  let j₀ : Fin A.rounds := ⟨r.val + k, by omega⟩
  have hst_eq : A.stateAt H₁ j₀.castSucc = A.stateAt H₂ j₀.castSucc :=
    stateAt_eq_of_agree_window A hst k (by omega) fun j' h1 h2 qry hqry =>
      hdiff qry fun heqq => hnoq j' h1 (by omega) (heqq ▸ hqry)
  change A.queryBatch H₁ j₀ = A.queryBatch H₂ j₀
  simp [ROMixParallelROAdversary.queryBatch, hst_eq]

/-- Shared first-index extraction helper: if `nextQ₁` and `nextQ₂` occur in `A`'s post-`r` windows
at the same first `findIdx?` position and the two runs have identical windows up to
`min j₁ j₂ + 1`, then `nextQ₁ = nextQ₂`. -/
private theorem first_query_match_of_agree {N w : ℕ} (A : ROMixParallelROAdversary N w) {q : ℕ}
    (hq : A.IsQueryBounded q) {H₁ H₂ : ROMixOracle N w} {r : Fin (A.rounds + 1)}
    {j₁ j₂ : Fin A.rounds} (hj₁ : r.val ≤ j₁.val) (hj₂ : r.val ≤ j₂.val)
    {nextQ₁ nextQ₂ : ROMixQuery N w}
    (hmem₁ : nextQ₁ ∈ A.queryBatch H₁ j₁) (hmem₂ : nextQ₂ ∈ A.queryBatch H₂ j₂)
    (hwin : romixWindowQueries A H₁ r.val (min j₁.val j₂.val + 1) =
      romixWindowQueries A H₂ r.val (min j₁.val j₂.val + 1))
    (hidx :
      (match (romixWindowQueries A H₁ r.val A.rounds).findIdx? (fun x => decide (x = nextQ₁)) with
        | some m => if hm : m < q then (⟨m, by omega⟩ : Fin (q + 1)) else Fin.last q
        | none => Fin.last q) =
      (match (romixWindowQueries A H₂ r.val A.rounds).findIdx? (fun x => decide (x = nextQ₂)) with
        | some m => if hm : m < q then (⟨m, by omega⟩ : Fin (q + 1)) else Fin.last q
        | none => Fin.last q)) :
    nextQ₁ = nextQ₂ := by
  have hex : ∀ (H : ROMixOracle N w) (j : Fin A.rounds) (nextQ : ROMixQuery N w),
      r.val ≤ j.val → nextQ ∈ A.queryBatch H j →
      ∃ (m : ℕ) (hm : m < (romixWindowQueries A H r.val (j.val + 1)).length),
        (romixWindowQueries A H r.val (j.val + 1))[m]'hm = nextQ ∧
        (match (romixWindowQueries A H r.val A.rounds).findIdx? (fun x => decide (x = nextQ)) with
          | some m' => if hm' : m' < q then (⟨m', by omega⟩ : Fin (q + 1)) else Fin.last q
          | none => Fin.last q).val = m := fun H j nextQ hj hmem => by
    have hmem_pre : nextQ ∈ romixWindowQueries A H r.val (j.val + 1) :=
      (mem_romixWindowQueries_iff A H nextQ).mpr ⟨j, hj, Nat.lt_succ_self _, hmem⟩
    obtain ⟨m₀, hm₀, hm₀_eq⟩ := List.getElem_of_mem hmem_pre
    obtain ⟨rest, hrest⟩ := romixWindowQueries_prefix A H (r := r.val) (b₁ := j.val + 1)
      (b₂ := A.rounds) (Nat.succ_le_of_lt j.isLt)
    have hlen_le : (romixWindowQueries A H r.val A.rounds).length ≤ q :=
      (length_romixWindowQueries_le A H _ _).trans (hq H)
    obtain ⟨m, hm_len, hf, hm_get, hm_prev⟩ := exists_first_findIdx
      (romixWindowQueries A H r.val A.rounds) nextQ
      (by rw [hrest]; exact List.mem_append_left _ hmem_pre)
    have hm_le : m ≤ m₀ := by_contra fun hgt => by
      have hget0 : (romixWindowQueries A H r.val A.rounds)[m₀]? = some nextQ := by
        rw [hrest, List.getElem?_append_left hm₀, List.getElem?_eq_getElem hm₀, hm₀_eq]
      exact hm_prev m₀ (by omega) hget0
    have hm_lt : m < (romixWindowQueries A H r.val (j.val + 1)).length := by omega
    have hm_q : m < q := by omega
    refine ⟨m, hm_lt, ?_, ?_⟩
    · simpa [hrest, List.getElem_append_left hm_lt] using hm_get
    · simp [hf, hm_q]
  obtain ⟨m₁, hm₁_lt, hm₁_get, hm₁_eq⟩ := hex H₁ j₁ nextQ₁ hj₁ hmem₁
  obtain ⟨m₂, hm₂_lt, hm₂_get, hm₂_eq⟩ := hex H₂ j₂ nextQ₂ hj₂ hmem₂
  have hm_eq : m₁ = m₂ := hm₁_eq.symm.trans ((congrArg Fin.val hidx).trans hm₂_eq)
  subst hm_eq
  by_cases hjle : j₁.val ≤ j₂.val
  · rw [Nat.min_eq_left hjle] at hwin
    obtain ⟨rest, hrest⟩ := romixWindowQueries_prefix A H₂ (r := r.val)
      (b₁ := j₁.val + 1) (b₂ := j₂.val + 1) (by omega)
    rw [← hm₁_get, ← hm₂_get]
    simp [hrest, ← hwin, List.getElem_append_left hm₁_lt]
  · rw [Nat.min_eq_right (by omega)] at hwin
    obtain ⟨rest, hrest⟩ := romixWindowQueries_prefix A H₁ (r := r.val)
      (b₁ := j₂.val + 1) (b₂ := j₁.val + 1) (by omega)
    rw [← hm₁_get, ← hm₂_get]
    simp [hrest, hwin, List.getElem_append_left hm₂_lt]

end WindowQueries

/-! ## Unified single-vertex guessing bound -/

section SingleGuess

/-- Nodes along the `(2 * N + 1)`-vertex `ROMix` evaluation spine: `N` fill vertices followed by
`N + 1` mixing states. -/
inductive ChainNode (N : ℕ) : Type
  | fill : Fin N → ChainNode N
  | mix : Fin (N + 1) → ChainNode N
deriving DecidableEq

/-- Equivalence between `ChainNode N` and `Fin (2 * N + 1)`. -/
@[expose] def ChainNode.equivFin (N : ℕ) : ChainNode N ≃ Fin (2 * N + 1) where
  toFun
    | .fill k => ⟨k.val, by omega⟩
    | .mix t => ⟨N + t.val, by omega⟩
  invFun m :=
    if hm : m.val < N then .fill ⟨m.val, hm⟩ else .mix ⟨m.val - N, by omega⟩
  left_inv u := by
    cases u with
    | fill k => simp [k.isLt]
    | mix t => simp [show ¬ (N + t.val < N) by omega]
  right_inv m := by
    dsimp only
    split_ifs with hm
    · ext; rfl
    · ext; dsimp only; omega

instance instFintypeChainNode (N : ℕ) : Fintype (ChainNode N) :=
  Fintype.ofEquiv (Fin (2 * N + 1)) (ChainNode.equivFin N).symm

/-- The oracle query computing node `u : ChainNode N`. -/
@[expose] noncomputable def chainNodeQuery {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) : ChainNode N → ROMixQuery N w
  | .fill k => Sum.inl (correctQuery (fillChainDAG N) H.fill k)
  | .mix t => Sum.inr (romixMixQuery hN idx H t)

/-- `SingleGuess A hN idx r u H` holds when, starting from round `r`, `A` produces the next spine
query (or final output for `mix N`) depending on node `u` without first querying `u` in `[r, j)`. -/
@[expose] def SingleGuess {N w : ℕ} (A : ROMixParallelROAdversary N w) (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (r : Fin (A.rounds + 1)) (u : ChainNode N)
    (H : ROMixOracle N w) : Prop :=
  match u with
  | .fill k =>
    let nextQ : ROMixQuery N w :=
      if hk : k.val + 1 < N then Sum.inl (correctQuery (fillChainDAG N) H.fill ⟨k.val + 1, hk⟩)
      else Sum.inr (romixMixQuery hN idx H 0)
    ∃ j : Fin A.rounds, r.val ≤ j.val ∧ nextQ ∈ A.queryBatch H j ∧
      ∀ j' : Fin A.rounds, r.val ≤ j'.val → j'.val < j.val →
        chainNodeQuery hN idx H (.fill k) ∉ A.queryBatch H j'
  | .mix t =>
    if ht : t.val < N then
      ∃ j : Fin A.rounds, r.val ≤ j.val ∧
        Sum.inr (romixMixQuery hN idx H ⟨t.val + 1, by omega⟩) ∈ A.queryBatch H j ∧
        ∀ j' : Fin A.rounds, r.val ≤ j'.val → j'.val < j.val →
          chainNodeQuery hN idx H (.mix t) ∉ A.queryBatch H j'
    else
      A.succeeds hN idx H ∧
        ∀ j' : Fin A.rounds, r.val ≤ j'.val →
          chainNodeQuery hN idx H (.mix t) ∉ A.queryBatch H j'

private theorem fillChainDAG_pred_lt {N : ℕ} {u v : Fin N} (hu : u ∈ (fillChainDAG N).preds v) :
    u.val < v.val := by
  simp only [fillChainDAG] at hu
  split_ifs at hu with hv0
  · cases hu
  · have heq := List.mem_singleton.mp hu; subst heq; dsimp only; omega

private theorem fillLabel_eq_of_agree_lt {N w : ℕ} {H₁ H₂ : Oracle (fillChainDAG N) w}
    {k : Fin N} (h : ∀ q : NodeQuery (fillChainDAG N) w, q.vertex.val < k.val → H₁ q = H₂ q) :
    ∀ j : Fin N, j.val < k.val → romixFillLabel H₁ j = romixFillLabel H₂ j := by
  intro j hj
  induction j using (fillChainDAG N).wf.induction with
  | _ j ih =>
    rw [romixFillLabel, romixFillLabel, graphLabel_eq, graphLabel_eq]
    have harg : (⟨j, fun i => graphLabel (fillChainDAG N) H₁ ((fillChainDAG N).preds j)[i.val]⟩ :
        NodeQuery (fillChainDAG N) w) =
        ⟨j, fun i => graphLabel (fillChainDAG N) H₂ ((fillChainDAG N).preds j)[i.val]⟩ := by
      ext
      · rfl
      · refine heq_of_eq (funext fun i => ?_)
        have hmem := List.getElem_mem i.isLt
        exact ih _ hmem (lt_trans (fillChainDAG_pred_lt hmem) hj)
    rw [harg]
    exact h _ hj

private theorem mixLabel_eq_of_agree_lt {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) {H₁ H₂ : ROMixOracle N w}
    (hfill : H₁.fill = H₂.fill) {t : Fin (N + 1)}
    (hmix : ∀ q : MixQuery N w, q.1.val < t.val → H₁.mix q = H₂.mix q) :
    ∀ s : Fin (N + 1), s.val < t.val → romixMixLabel hN idx H₁ s = romixMixLabel hN idx H₂ s := by
  intro s
  refine Fin.induction ?_ ?_ s
  · intro h0; simp only [romixMixLabel_zero, hfill]; exact hmix _ h0
  · intro i ih hi
    have hilt : i.castSucc.val < t.val := by simp at hi ⊢; omega
    simp only [romixMixLabel_succ, hfill, ih hilt]; exact hmix _ hi

private abbrev ShortBits (L : ℕ) : Type := { s : List Bool // s.length < L }

private instance : IsEmpty (ShortBits 0) := ⟨fun s => Nat.not_lt_zero _ s.property⟩

private noncomputable instance instFintypeShortBits : (L : ℕ) → Fintype (ShortBits L)
  | 0 => Fintype.ofIsEmpty
  | L + 1 => Fintype.ofEquiv { s // s ∈ Cslib.BitString.shortWords L }
      (Equiv.subtypeEquivRight fun _ => Cslib.BitString.mem_shortWords.trans Nat.lt_succ_iff.symm)

private theorem card_shortBits_le : (L : ℕ) → Fintype.card (ShortBits L) ≤ 2 ^ L
  | 0 => by simp
  | L + 1 => by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ =>
      Nat.lt_succ_iff.trans Cslib.BitString.mem_shortWords.symm), Fintype.card_coe]
    exact (Cslib.BitString.card_shortWords_lt L).le

private theorem card_le_shortBits_mul {α β : Type*} [Fintype α] [Fintype β] {h w : ℕ}
    (Φ : α × Cslib.BitString w → ShortBits h × β) (hinj : Function.Injective Φ) :
    Fintype.card α * 2 ^ w ≤ 2 ^ h * Fintype.card β := by
  have h1 := Fintype.card_le_of_injective Φ hinj
  simp only [Fintype.card_prod, Cslib.BitString.card] at h1
  exact h1.trans (Nat.mul_le_mul_right _ (card_shortBits_le h))

/-- Counting bound for fill-phase single-vertex guessing at `(r, k)` with `< h` state bits. -/
private theorem card_singleGuess_fill_le {N w : ℕ} (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N)
    (A : ROMixParallelROAdversary N w) {q : ℕ} (hq : A.IsQueryBounded q) (h : ℕ)
    (r : Fin (A.rounds + 1)) (k : Fin N) :
    open Classical in
    (Finset.univ.filter fun H : ROMixOracle N w =>
        (A.stateAt H r).length < h ∧ SingleGuess A hN idx r (.fill k) H).card *
        2 ^ w ≤
      2 ^ h * (q + 1) * Fintype.card (ROMixOracle N w) := by
  classical
  let E := Finset.univ.filter fun H : ROMixOracle N w =>
    (A.stateAt H r).length < h ∧ SingleGuess A hN idx r (.fill k) H
  let nextQ (H : ROMixOracle N w) : ROMixQuery N w :=
    if hk : k.val + 1 < N then Sum.inl (correctQuery (fillChainDAG N) H.fill ⟨k.val + 1, hk⟩)
    else Sum.inr (romixMixQuery hN idx H 0)
  let getIdx (H : ROMixOracle N w) : Fin (q + 1) :=
    match (romixWindowQueries A H r.val A.rounds).findIdx? fun x => decide (x = nextQ H) with
    | some m => if hm : m < q then ⟨m, by omega⟩ else Fin.last q
    | none => Fin.last q
  let Φ : {H : ROMixOracle N w // H ∈ E} × Cslib.BitString w →
      ShortBits h × Fin (q + 1) × ROMixOracle N w :=
    fun ⟨⟨H, hH⟩, y⟩ =>
      (⟨A.stateAt H r, (Finset.mem_filter.mp hH).2.1⟩, getIdx H,
        ⟨Function.update H.fill (correctQuery (fillChainDAG N) H.fill k) y, H.mix⟩)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨H₁, hH₁⟩, y₁⟩ ⟨⟨H₂, hH₂⟩, y₂⟩ heq
    obtain ⟨_, j₁, hj₁, hmem₁, hnoq₁⟩ := (Finset.mem_filter.mp hH₁).2
    obtain ⟨_, j₂, hj₂, hmem₂, _⟩ := (Finset.mem_filter.mp hH₂).2
    simp only [Φ, Prod.mk.injEq] at heq
    obtain ⟨hst_sub, hidx, hpatch⟩ := heq
    have hst : A.stateAt H₁ r = A.stateAt H₂ r := congrArg Subtype.val hst_sub
    have hfill_p := (ROMixOracle.mk.inj hpatch).1
    have hmix_eq : H₁.mix = H₂.mix := (ROMixOracle.mk.inj hpatch).2
    have hcq_eq : correctQuery (fillChainDAG N) H₁.fill k =
        correctQuery (fillChainDAG N) H₂.fill k := by
      have hlt : ∀ q0 : NodeQuery (fillChainDAG N) w, q0.vertex.val < k.val →
          H₁.fill q0 = H₂.fill q0 := fun q0 hqlt => by
        have hne : ∀ f : Oracle (fillChainDAG N) w, q0 ≠ correctQuery (fillChainDAG N) f k :=
          fun _ h => by have := congrArg (fun x => x.vertex.val) h; simp at this; omega
        simpa [Function.update_of_ne (hne H₁.fill), Function.update_of_ne (hne H₂.fill)] using
          congrFun hfill_p q0
      rw [correctQuery, correctQuery]
      congr 1
      funext i
      exact fillLabel_eq_of_agree_lt hlt _ (fillChainDAG_pred_lt (List.getElem_mem i.isLt))
    have hdiff : ∀ qry, qry ≠ chainNodeQuery hN idx H₁ (.fill k) → H₁.eval qry = H₂.eval qry := by
      intro qry hne
      cases qry with
      | inl fq =>
        have hne1 : fq ≠ correctQuery (fillChainDAG N) H₁.fill k :=
          fun h => hne (congrArg Sum.inl h)
        have hne2 : fq ≠ correctQuery (fillChainDAG N) H₂.fill k := hcq_eq ▸ hne1
        simpa [ROMixOracle.eval, Function.update_of_ne hne1, Function.update_of_ne hne2] using
          congrFun hfill_p fq
      | inr mq => exact congrFun hmix_eq mq
    have hwin := romixWindowQueries_eq_of_agree_before A hst hdiff (b := min j₁.val j₂.val)
      (by omega) fun j' h1 h2 => hnoq₁ j' h1 (by omega)
    have hnext_eq := first_query_match_of_agree A hq hj₁ hj₂ hmem₁ hmem₂ hwin hidx
    have hvk_eq : romixFillLabel H₁.fill k = romixFillLabel H₂.fill k := by
      split_ifs at hnext_eq with hk
      · have hqeq := Sum.inl.inj hnext_eq
        rw [correctQuery, correctQuery] at hqeq
        have hpl : (fun i : Fin ((fillChainDAG N).preds ⟨k.val + 1, hk⟩).length =>
            graphLabel (fillChainDAG N) H₁.fill ((fillChainDAG N).preds ⟨k.val + 1, hk⟩)[i.val]) =
          (fun i => graphLabel (fillChainDAG N) H₂.fill
            ((fillChainDAG N).preds ⟨k.val + 1, hk⟩)[i.val]) :=
          eq_of_heq (NodeQuery.mk.inj hqeq).2
        have h0 := congrFun hpl ⟨0, by simp [fillChainDAG]⟩
        simpa [fillChainDAG, romixFillLabel] using h0
      · have hkN : k = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp only; have := k.isLt; omega)
        simpa [romixMixQuery, hkN] using (Prod.mk.inj (Sum.inr.inj hnext_eq)).2
    have hH_eq : H₁ = H₂ := ROMixOracle.ext (funext fun fq => by
      by_cases hq1 : fq = correctQuery (fillChainDAG N) H₁.fill k
      · rw [hq1, apply_correctQuery (fillChainDAG N) H₁.fill k, hcq_eq,
          apply_correctQuery (fillChainDAG N) H₂.fill k]
        exact hvk_eq
      · exact hdiff (Sum.inl fq) fun h => hq1 (Sum.inl.inj h)) hmix_eq
    have hy_eq : y₁ = y₂ := by
      simpa [hcq_eq] using congrFun hfill_p (correctQuery (fillChainDAG N) H₁.fill k)
    exact Prod.ext (Subtype.ext hH_eq) hy_eq
  simpa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_assoc] using
    card_le_shortBits_mul Φ hΦ_inj

/-- Counting bound for mix-phase single-vertex guessing at `(r, t)` with `< h` state bits. -/
private theorem card_singleGuess_mix_le {N w : ℕ} (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N)
    (A : ROMixParallelROAdversary N w) {q : ℕ} (hq : A.IsQueryBounded q) (h : ℕ)
    (r : Fin (A.rounds + 1)) (t : Fin (N + 1)) :
    open Classical in
    (Finset.univ.filter fun H : ROMixOracle N w =>
        (A.stateAt H r).length < h ∧ SingleGuess A hN idx r (.mix t) H).card *
        2 ^ w ≤
      2 ^ h * (q + 1) * N * Fintype.card (ROMixOracle N w) := by
  classical
  let E := Finset.univ.filter fun H : ROMixOracle N w =>
    (A.stateAt H r).length < h ∧ SingleGuess A hN idx r (.mix t) H
  let getIdx (H : ROMixOracle N w) : Fin (q + 1) :=
    if ht : t.val < N then
      let nextQ : ROMixQuery N w := Sum.inr (romixMixQuery hN idx H ⟨t.val + 1, by omega⟩)
      match (romixWindowQueries A H r.val A.rounds).findIdx? fun x => decide (x = nextQ) with
      | some m => if hm : m < q then ⟨m, by omega⟩ else Fin.last q
      | none => Fin.last q
    else Fin.last q
  let Φ : {H : ROMixOracle N w // H ∈ E} × Cslib.BitString w →
      ShortBits h × Fin (q + 1) × Fin N × ROMixOracle N w :=
    fun ⟨⟨H, hH⟩, y⟩ =>
      (⟨A.stateAt H r, (Finset.mem_filter.mp hH).2.1⟩, getIdx H, idx (romixMixLabel hN idx H t),
        ⟨H.fill, Function.update H.mix (romixMixQuery hN idx H t) y⟩)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨H₁, hH₁⟩, y₁⟩ ⟨⟨H₂, hH₂⟩, y₂⟩ heq
    have hsg₁ := (Finset.mem_filter.mp hH₁).2.2
    have hsg₂ := (Finset.mem_filter.mp hH₂).2.2
    simp only [Φ, Prod.mk.injEq] at heq
    obtain ⟨hst_sub, hidx, hextra, hpatch⟩ := heq
    have hst : A.stateAt H₁ r = A.stateAt H₂ r := congrArg Subtype.val hst_sub
    have hfill_eq : H₁.fill = H₂.fill := (ROMixOracle.mk.inj hpatch).1
    have hmix_p := (ROMixOracle.mk.inj hpatch).2
    have hmq_eq : romixMixQuery hN idx H₁ t = romixMixQuery hN idx H₂ t := by
      have hlt : ∀ q0 : MixQuery N w, q0.1.val < t.val → H₁.mix q0 = H₂.mix q0 := fun q0 hqlt => by
        have hne : ∀ H : ROMixOracle N w, q0 ≠ romixMixQuery hN idx H t :=
          fun _ h => by have := congrArg (fun x : MixQuery N w => x.1.val) h; simp at this; omega
        simpa [Function.update_of_ne (hne H₁), Function.update_of_ne (hne H₂)] using
          congrFun hmix_p q0
      refine Fin.cases (fun _ => by simp [romixMixQuery, hfill_eq]) (fun i hlt' => ?_) t hlt
      have hilt : i.castSucc.val < i.succ.val := by simp
      simp [romixMixQuery, hfill_eq, mixLabel_eq_of_agree_lt hN idx hfill_eq hlt' _ hilt]
    have hdiff : ∀ qry, qry ≠ chainNodeQuery hN idx H₁ (.mix t) → H₁.eval qry = H₂.eval qry := by
      intro qry hne
      cases qry with
      | inl fq => exact congrFun hfill_eq fq
      | inr mq =>
        have hne1 : mq ≠ romixMixQuery hN idx H₁ t := fun h => hne (congrArg Sum.inr h)
        have hne2 : mq ≠ romixMixQuery hN idx H₂ t := hmq_eq ▸ hne1
        simpa [ROMixOracle.eval, Function.update_of_ne hne1, Function.update_of_ne hne2] using
          congrFun hmix_p mq
    have hyt_eq : romixMixLabel hN idx H₁ t = romixMixLabel hN idx H₂ t := by
      by_cases ht : t.val < N
      · simp only [SingleGuess, ht, ↓reduceDIte] at hsg₁ hsg₂
        obtain ⟨j₁, hj₁, hmem₁, hnoq₁⟩ := hsg₁
        obtain ⟨j₂, hj₂, hmem₂, _⟩ := hsg₂
        have hwin := romixWindowQueries_eq_of_agree_before A hst hdiff (b := min j₁.val j₂.val)
          (by omega) fun j' h1 h2 => hnoq₁ j' h1 (by omega)
        have hidx' := hidx
        simp only [getIdx, ht, ↓reduceDIte] at hidx'
        have hnext_eq := first_query_match_of_agree A hq hj₁ hj₂ hmem₁ hmem₂ hwin hidx'
        have hti : (⟨t.val, ht⟩ : Fin N).castSucc = t := Fin.ext rfl
        have hxor := (Prod.mk.inj (Sum.inr.inj hnext_eq)).2
        simp only [hti, hfill_eq] at hxor
        rw [hextra] at hxor
        exact add_right_cancel hxor
      · simp only [SingleGuess, ht, ↓reduceDIte] at hsg₁ hsg₂
        have htN : t = Fin.last N := Fin.ext (by simp; omega)
        have hfin_st : A.stateAt H₁ (Fin.last A.rounds) = A.stateAt H₂ (Fin.last A.rounds) := by
          have hlast : (⟨r.val + (A.rounds - r.val), by omega⟩ : Fin (A.rounds + 1)) =
              Fin.last A.rounds := Fin.ext (by simp; omega)
          rw [← hlast]
          exact stateAt_eq_of_agree_window A hst (A.rounds - r.val) (by omega)
            fun j' h1 _ qry hqry => hdiff qry fun heqq => hsg₁.2 j' h1 (heqq ▸ hqry)
        rw [htN]
        exact hsg₁.1.symm.trans ((congrArg A.output hfin_st).trans hsg₂.1)
    have hH_eq : H₁ = H₂ := ROMixOracle.ext hfill_eq (funext fun mq => by
      by_cases hq1 : mq = romixMixQuery hN idx H₁ t
      · rw [hq1, apply_romixMixQuery, hmq_eq, apply_romixMixQuery]; exact hyt_eq
      · exact hdiff (Sum.inr mq) fun h => hq1 (Sum.inr.inj h))
    have hy_eq : y₁ = y₂ := by
      simpa [hmq_eq] using congrFun hmix_p (romixMixQuery hN idx H₁ t)
    exact Prod.ext (Subtype.ext hH_eq) hy_eq
  simpa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_assoc] using
    card_le_shortBits_mul Φ hΦ_inj

private theorem card_singleGuess_le {N w : ℕ} (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N)
    (A : ROMixParallelROAdversary N w) {q : ℕ} (hq : A.IsQueryBounded q) (h : ℕ)
    (r : Fin (A.rounds + 1)) (u : ChainNode N) :
    open Classical in
    (Finset.univ.filter fun H : ROMixOracle N w =>
        (A.stateAt H r).length < h ∧ SingleGuess A hN idx r u H).card * 2 ^ w ≤
      2 ^ h * (q + 1) * N * Fintype.card (ROMixOracle N w) := by
  classical
  cases u with
  | fill k =>
    calc (Finset.univ.filter fun H : ROMixOracle N w =>
            (A.stateAt H r).length < h ∧ SingleGuess A hN idx r (.fill k) H).card * 2 ^ w
        ≤ 2 ^ h * (q + 1) * Fintype.card (ROMixOracle N w) :=
            card_singleGuess_fill_le hN idx A hq h r k
      _ ≤ 2 ^ h * (q + 1) * N * Fintype.card (ROMixOracle N w) := by
            have hmul : 2 ^ h * (q + 1) ≤ 2 ^ h * (q + 1) * N :=
              Nat.le_mul_of_pos_right _ (by omega)
            exact Nat.mul_le_mul_right _ hmul
  | mix t => exact card_singleGuess_mix_le hN idx A hq h r t

/-- Bad single-guess event: at some round `r` where `(A.stateAt H r).length < h`, `A` guesses a
spine node. -/
@[expose] def BadSingleGuess {N w : ℕ} (A : ROMixParallelROAdversary N w) (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (h : ℕ) (H : ROMixOracle N w) : Prop :=
  ∃ r : Fin (A.rounds + 1), (A.stateAt H r).length < h ∧
    ∃ u : ChainNode N, SingleGuess A hN idx r u H

/-- Probability bound on `BadSingleGuess`: at most `(A.rounds + 1) / 2 ^ r_sec`. -/
theorem prob_badSingleGuess_le {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (A : ROMixParallelROAdversary N w) {q b h r_sec : ℕ}
    (hq : A.IsQueryBounded q) (hb : 4 * N ^ 2 * (q + 1) * (N * q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r_sec + b ≤ w) :
    open Classical in
    ((Finset.univ.filter (BadSingleGuess A hN idx h)).card : ℝ) /
        (Fintype.card (ROMixOracle N w) : ℝ) ≤
      ((A.rounds + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r_sec := by
  classical
  let Ev (r : Fin (A.rounds + 1)) (u : ChainNode N) :=
    Finset.univ.filter fun H : ROMixOracle N w =>
      (A.stateAt H r).length < h ∧ SingleGuess A hN idx r u H
  have hsub : Finset.univ.filter (BadSingleGuess A hN idx h) ⊆
      (Finset.univ : Finset (Fin (A.rounds + 1))).biUnion fun r =>
        (Finset.univ : Finset (ChainNode N)).biUnion fun u => Ev r u := by
    intro H hH
    obtain ⟨r, hr, u, hu⟩ := (Finset.mem_filter.mp hH).2
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hu⟩⟩⟩
  have hcard :
      (Finset.univ.filter (BadSingleGuess A hN idx h)).card * 2 ^ w ≤
        (A.rounds + 1) * (2 * N + 1) * (2 ^ h * (q + 1) * N * Fintype.card (ROMixOracle N w)) := by
    have h1 : (Finset.univ.filter (BadSingleGuess A hN idx h)).card ≤
        ∑ r : Fin (A.rounds + 1), ∑ u : ChainNode N, (Ev r u).card :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    calc (Finset.univ.filter (BadSingleGuess A hN idx h)).card * 2 ^ w
        ≤ (∑ r : Fin (A.rounds + 1), ∑ u : ChainNode N, (Ev r u).card) * 2 ^ w :=
              Nat.mul_le_mul_right _ h1
      _ = ∑ r : Fin (A.rounds + 1), ∑ u : ChainNode N, (Ev r u).card * 2 ^ w := by
              simp_rw [Finset.sum_mul]
      _ ≤ ∑ _ : Fin (A.rounds + 1), ∑ _ : ChainNode N,
            2 ^ h * (q + 1) * N * Fintype.card (ROMixOracle N w) :=
              Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun u _ =>
                card_singleGuess_le hN idx A hq h r u
      _ = (A.rounds + 1) * (2 * N + 1) *
            (2 ^ h * (q + 1) * N * Fintype.card (ROMixOracle N w)) := by
              rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
                Fintype.card_congr (ChainNode.equivFin N), Fintype.card_fin, Fintype.card_fin]
              simp only [smul_eq_mul]
              ring
  have h2b : (2 * N + 1) * ((q + 1) * N) ≤ 2 ^ b := by
    have h1 : (2 * N + 1) * N ≤ 4 * N ^ 2 := by nlinarith
    have h2 : 1 ≤ (N * q + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc (2 * N + 1) * ((q + 1) * N)
        = (2 * N + 1) * N * (q + 1) := by ring
      _ ≤ 4 * N ^ 2 * (q + 1) := Nat.mul_le_mul_right _ h1
      _ ≤ 4 * N ^ 2 * (q + 1) * (N * q + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 2 ^ b := hb
  have hpow_w : 2 ^ h * 2 ^ r_sec * 2 ^ b ≤ 2 ^ w := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hw
  have hnat :
      (Finset.univ.filter (BadSingleGuess A hN idx h)).card * 2 ^ r_sec ≤
        (A.rounds + 1) * Fintype.card (ROMixOracle N w) := by
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 ^ w)
    calc (Finset.univ.filter (BadSingleGuess A hN idx h)).card * 2 ^ r_sec * 2 ^ w
        = (Finset.univ.filter (BadSingleGuess A hN idx h)).card * 2 ^ w * 2 ^ r_sec := by ring
      _ ≤ (A.rounds + 1) * (2 * N + 1) *
            (2 ^ h * (q + 1) * N * Fintype.card (ROMixOracle N w)) * 2 ^ r_sec :=
              Nat.mul_le_mul_right _ hcard
      _ = (A.rounds + 1) * Fintype.card (ROMixOracle N w) *
            (2 ^ h * 2 ^ r_sec * ((2 * N + 1) * ((q + 1) * N))) := by ring
      _ ≤ (A.rounds + 1) * Fintype.card (ROMixOracle N w) * (2 ^ h * 2 ^ r_sec * 2 ^ b) := by
            gcongr
      _ ≤ (A.rounds + 1) * Fintype.card (ROMixOracle N w) * 2 ^ w := by gcongr
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)]
  exact_mod_cast hnat

/-- Backward walk along `ChainNode`: if the query for `m` is submitted at round `j ≥ r` with
`j - r < m`, then some earlier node `u` triggers `SingleGuess A hN idx r u H`. -/
theorem exists_singleGuess_of_short_delay {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (A : ROMixParallelROAdversary N w) (H : ROMixOracle N w)
    (r : Fin (A.rounds + 1)) :
    ∀ (m : ℕ) (hm : m < 2 * N + 1) (j : Fin A.rounds),
      r.val ≤ j.val → j.val - r.val < m →
      chainNodeQuery hN idx H ((ChainNode.equivFin N).symm ⟨m, hm⟩) ∈ A.queryBatch H j →
      ∃ u : ChainNode N, SingleGuess A hN idx r u H := by
  intro m
  induction m with
  | zero => intro _ _ _ hlt; omega
  | succ k ih =>
    intro hm j hj hlt hmem
    let prevU := (ChainNode.equivFin N).symm ⟨k, by omega⟩
    by_cases hprev : ∃ j' : Fin A.rounds, r.val ≤ j'.val ∧ j'.val < j.val ∧
        chainNodeQuery hN idx H prevU ∈ A.queryBatch H j'
    · obtain ⟨j', h1, h2, h3⟩ := hprev
      exact ih (by omega) j' h1 (by omega) h3
    · push Not at hprev
      refine ⟨prevU, ?_⟩
      by_cases hkN : k < N
      · have hprev_eq : prevU = .fill ⟨k, hkN⟩ := by simp [prevU, ChainNode.equivFin, hkN]
        rw [hprev_eq] at hprev ⊢
        refine ⟨j, hj, ?_, hprev⟩
        by_cases hk1 : k + 1 < N
        · simpa [SingleGuess, hk1, ChainNode.equivFin, chainNodeQuery] using hmem
        · have hk1' : k + 1 - N = 0 := by omega
          simpa [SingleGuess, hk1, hk1', ChainNode.equivFin, chainNodeQuery] using hmem
      · have hprev_eq : prevU = .mix ⟨k - N, by omega⟩ := by simp [prevU, ChainNode.equivFin, hkN]
        rw [hprev_eq] at hprev ⊢
        have ht : k - N < N := by omega
        simp only [SingleGuess, ht, ↓reduceDIte]
        refine ⟨j, hj, ?_, hprev⟩
        have hsucc : (⟨k + 1 - N, by omega⟩ : Fin (N + 1)) = ⟨k - N + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hnk : ¬ (k + 1 < N) := by omega
        simpa [ChainNode.equivFin, hnk, chainNodeQuery, hsucc] using hmem

end SingleGuess

/-! ## Lockstep multi-copy compression via `card_subset_exPostFacto_le` -/

section LockstepCompression

private def zipLookup {α : Type*} [DecidableEq α] {w : ℕ} (qs : List α)
    (ans : List (Cslib.BitString w)) (a : α) : Cslib.BitString w :=
  ((qs.zip ans).lookup a).getD (fun _ => false)

private theorem zipLookup_map_of_mem {α : Type*} [DecidableEq α] {w : ℕ} (l : List α)
    (f : α → Cslib.BitString w) {a : α} (ha : a ∈ l) : zipLookup l (l.map f) a = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [zipLookup, List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases hax : a = x
    · subst hax; simp
    · rw [beq_false_of_ne hax]; exact ih ((List.mem_cons.mp ha).resolve_left hax)

/-- State of one simulated copy of `A` after `k` rounds from `(r, s)`. -/
private structure CopySim (N w q : ℕ) : Type where
  st : List Bool
  count : Fin (q + 1)
  recorded : Option (MixQuery N w)
  extracted : Option (Cslib.BitString w)

/-- Single-batch update of a one-shot query-index latch: once `acc` is `some`, it stays fixed;
otherwise, if `target` falls in `[count, count + batch.length)`, `extract` reads
`batch[target - count]`. -/
private def latchStep {α β : Type*} (acc : Option β) (count target : ℕ) (batch : List α)
    (extract : α → Option β) : Option β :=
  match acc with
  | some v => some v
  | none =>
    if h : count ≤ target ∧ target - count < batch.length then
      extract (batch[target - count]'h.2)
    else none

private theorem latchStep_eq {α β : Type*} {prefixL batch : List α} {target : ℕ}
    {val : β} {extract : α → Option β}
    (hmatch : (h2 : target < (prefixL ++ batch).length) → (h1 : ¬ target < prefixL.length) →
      extract (batch[target - prefixL.length]'(by rw [List.length_append] at h2; omega)) =
        some val) :
    latchStep (if target < prefixL.length then some val else none) prefixL.length target batch
      extract =
      if target < (prefixL ++ batch).length then some val else none := by
  unfold latchStep
  by_cases h1 : target < prefixL.length
  · have h2 : target < (prefixL ++ batch).length := by rw [List.length_append]; omega
    simp only [h1, h2, ↓reduceIte]
  · by_cases h2 : target < (prefixL ++ batch).length
    · have hc : prefixL.length ≤ target ∧ target - prefixL.length < batch.length := by
        rw [List.length_append] at h2; omega
      simp only [h1, h2, ↓reduceIte, hc, and_self, ↓reduceDIte]
      exact hmatch h2 h1
    · have hc : ¬ (prefixL.length ≤ target ∧ target - prefixL.length < batch.length) := by
        rw [List.length_append] at h2; omega
      simp only [h1, h2, hc, ↓reduceIte, ↓reduceDIte]

/-- Process one query batch for a single copy, updating `(count, recorded, extracted)` and answering
mix queries via `H_mix` (intercepted at `m_inject` / `recorded` with `yVal`) and fill queries via
`fillAns`. -/
private def stepCopy {N w : ℕ} (A : ROMixParallelROAdversary N w) (q : ℕ)
    (H_mix : MixOracle N w) (r : Fin (A.rounds + 1)) (m_inject outIdx : Fin q)
    (yVal : Cslib.BitString w) (k : ℕ) (hk : r.val + (k + 1) ≤ A.rounds)
    (c : CopySim N w q) (fillAns : NodeQuery (fillChainDAG N) w → Cslib.BitString w) :
    CopySim N w q :=
  let j : Fin A.rounds := ⟨r.val + k, by omega⟩
  let batch := (A.queries j c.st).take (q - c.count.val)
  let rec' := latchStep c.recorded c.count.val m_inject.val batch fun qry =>
    match qry with
    | Sum.inr mq => some mq
    | Sum.inl _ => none
  let ext' := latchStep c.extracted c.count.val outIdx.val batch fun qry =>
    match qry with
    | Sum.inr (_, z) => some (z + yVal)
    | Sum.inl _ => none
  let ans := batch.map fun qry =>
    match qry with
    | Sum.inl fq => fillAns fq
    | Sum.inr mq => if rec' = some mq then yVal else H_mix mq
  let st' := A.next j c.st ans
  ⟨st', ⟨min q (c.count.val + batch.length), by omega⟩, rec', ext'⟩

private def stepCopyRow {N w : ℕ} (A : ROMixParallelROAdversary N w) (q : ℕ)
    (H_mix : MixOracle N w) (r : Fin (A.rounds + 1)) (m_inject outIdx : Fin q)
    (yVal : Cslib.BitString w) (k : ℕ) (hk : r.val + (k + 1) ≤ A.rounds)
    (c : CopySim N w q) (row : Fin q → Cslib.BitString w) : CopySim N w q :=
  let j : Fin A.rounds := ⟨r.val + k, by omega⟩
  let batch := (A.queries j c.st).take (q - c.count.val)
  let rec' := latchStep c.recorded c.count.val m_inject.val batch fun qry =>
    match qry with
    | Sum.inr mq => some mq
    | Sum.inl _ => none
  let ext' := latchStep c.extracted c.count.val outIdx.val batch fun qry =>
    match qry with
    | Sum.inr (_, z) => some (z + yVal)
    | Sum.inl _ => none
  let ans := (List.finRange batch.length).map fun idx =>
    match batch[idx.val]'idx.isLt with
    | Sum.inl _ => if hlt : idx.val < q then row ⟨idx.val, hlt⟩ else fun _ => false
    | Sum.inr mq => if rec' = some mq then yVal else H_mix mq
  ⟨A.next j c.st ans, ⟨min q (c.count.val + batch.length), by omega⟩, rec', ext'⟩

private def mkFillRow {N w q : ℕ} (batch : List (ROMixQuery N w))
    (fillAns : NodeQuery (fillChainDAG N) w → Cslib.BitString w) : Fin q → Cslib.BitString w :=
  fun m =>
    if hm : m.val < batch.length then
      match batch[m.val]'hm with
      | Sum.inl fq => fillAns fq
      | Sum.inr _ => fun _ => false
    else fun _ => false

private theorem stepCopyRow_mkFillRow {N w : ℕ} (A : ROMixParallelROAdversary N w) (q : ℕ)
    (H_mix : MixOracle N w) (r : Fin (A.rounds + 1)) (m_inject outIdx : Fin q)
    (yVal : Cslib.BitString w) (k : ℕ) (hk : r.val + (k + 1) ≤ A.rounds) (c : CopySim N w q)
    (fillAns : NodeQuery (fillChainDAG N) w → Cslib.BitString w) :
    stepCopyRow A q H_mix r m_inject outIdx yVal k hk c
      (mkFillRow ((A.queries ⟨r.val + k, by omega⟩ c.st).take (q - c.count.val)) fillAns) =
    stepCopy A q H_mix r m_inject outIdx yVal k hk c fillAns := by
  dsimp only [stepCopyRow, stepCopy]
  congr 2
  refine List.ext_getElem (by simp) fun i _ hi2 => ?_
  rw [List.length_map] at hi2
  have hiq : i < q :=
    lt_of_lt_of_le hi2 ((List.length_take_le _ _).trans (Nat.sub_le q c.count.val))
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
  cases hq : ((A.queries ⟨r.val + k, by omega⟩ c.st).take (q - c.count.val))[i]'hi2 with
  | inl fq => simp only [mkFillRow, hiq, hi2, ↓reduceDIte, hq]
  | inr mq => rfl

private def replayCopy {N w : ℕ} (A : ROMixParallelROAdversary N w) (q : ℕ)
    (H_mix : MixOracle N w) (r : Fin (A.rounds + 1)) (s : List Bool)
    (m_inject outIdx : Fin q) (yVal : Cslib.BitString w) :
    (k : ℕ) → (hk : r.val + k ≤ A.rounds) → (Fin k → Fin q → Cslib.BitString w) →
      CopySim N w q
  | 0, _, _ => ⟨s, 0, none, none⟩
  | k + 1, hk, tr =>
    stepCopyRow A q H_mix r m_inject outIdx yVal k hk
      (replayCopy A q H_mix r s m_inject outIdx yVal k (by omega) (Fin.init tr))
      (tr (Fin.last k))

private abbrev CopyTranscript {N : ℕ} (S : Finset (Fin N)) (q w k : ℕ) : Type :=
  S → Fin k → Fin q → Cslib.BitString w

private instance instNonemptyCopyTranscript {N : ℕ} (S : Finset (Fin N)) (q w k : ℕ) :
    Nonempty (CopyTranscript S q w k) :=
  ⟨fun _ _ _ _ => false⟩

private noncomputable def combBitLen {N : ℕ} (q w : ℕ) (S : Finset (Fin N)) (Δ' : ℕ)
    (j : Fin Δ') : ℕ :=
  Nat.clog 2 (Fintype.card (CopyTranscript S q w (j.val + 1)))

private noncomputable def combUnpackTr {N : ℕ} (q w : ℕ) (S : Finset (Fin N)) (Δ' : ℕ)
    (t : Fin (Δ' + 1)) (st : Cslib.BitString (Fin.cases 0 (combBitLen q w S Δ') t)) :
    CopyTranscript S q w t.val :=
  Fin.cases (fun _ _ => Fin.elim0)
    (fun j b => Function.invFun
      (Cslib.BitString.fintypeEncoding (CopyTranscript S q w (j.val + 1))) b) t st

private noncomputable def combUnpack {N w : ℕ} (A : ROMixParallelROAdversary N w) (q : ℕ)
    (H_mix : MixOracle N w) (r : Fin (A.rounds + 1)) (s : List Bool) (S : Finset (Fin N))
    (Δ' : ℕ) (hΔ' : r.val + Δ' ≤ A.rounds) (m_inject : Fin q) (Y_table : S → Cslib.BitString w)
    (outIdx : S → Fin q) (t : Fin (Δ' + 1))
    (st : Cslib.BitString (Fin.cases 0 (combBitLen q w S Δ') t)) :
    S → CopySim N w q :=
  fun v => replayCopy A q H_mix r s m_inject (outIdx v) (Y_table v) t.val (by omega)
    (combUnpackTr q w S Δ' t st v)

/-- Lockstep multi-copy `pROM` adversary on `fillChainDAG N` with target set `S`: starting from `0`
bits (with `s`, `H_mix`, `m_inject`, `Y_table`, `outIdx` fixed), simulates `|S|` copies of `A` for
`Δ'` rounds, making at most `|S| * q` queries to `H_fill` (`combAdv_isQueryBounded`) and succeeding
whenever every copy extracts its fill label (`combAdv_succeeds_of_allGood`). -/
private noncomputable def combAdv {N w : ℕ} (A : ROMixParallelROAdversary N w) (q : ℕ)
    (H_mix : MixOracle N w) (r : Fin (A.rounds + 1)) (s : List Bool)
    (S : Finset (Fin N)) (Δ' : ℕ) (hΔ' : r.val + Δ' ≤ A.rounds)
    (m_inject : Fin q) (Y_table : S → Cslib.BitString w) (outIdx : S → Fin q) :
    ParallelROAdversary (fillChainDAG N) S w where
  rounds := Δ'
  stateBits := combBitLen q w S Δ'
  queries := fun j st =>
    let copies := combUnpack A q H_mix r s S Δ' hΔ' m_inject Y_table outIdx j.castSucc st
    let jA : Fin A.rounds := ⟨r.val + j.val, by omega⟩
    S.attach.toList.flatMap fun v =>
      ((A.queries jA (copies v).st).take (q - (copies v).count.val)).filterMap fun qry =>
        match qry with
        | Sum.inl fq => some fq
        | Sum.inr _ => none
  next := fun j st ans =>
    let trs := combUnpackTr q w S Δ' j.castSucc st
    let copies := combUnpack A q H_mix r s S Δ' hΔ' m_inject Y_table outIdx j.castSucc st
    let jA : Fin A.rounds := ⟨r.val + j.val, by omega⟩
    let qs := S.attach.toList.flatMap fun v =>
      ((A.queries jA (copies v).st).take (q - (copies v).count.val)).filterMap fun qry =>
        match qry with
        | Sum.inl fq => some fq
        | Sum.inr _ => none
    Cslib.BitString.fintypeEncoding (CopyTranscript S q w (j.val + 1)) fun v : S =>
      Fin.snoc (trs v)
        (mkFillRow ((A.queries jA (copies v).st).take (q - (copies v).count.val))
          (zipLookup qs ans))
  output := fun st v =>
    let copies := combUnpack A q H_mix r s S Δ' hΔ' m_inject Y_table outIdx (Fin.last Δ') st
    (copies v).extracted.getD (fun _ => false)

private theorem combUnpack_stateAt_succ {N w : ℕ} (A : ROMixParallelROAdversary N w) (q : ℕ)
    (H_mix : MixOracle N w) (r : Fin (A.rounds + 1)) (s : List Bool)
    (S : Finset (Fin N)) (Δ' : ℕ) (hΔ' : r.val + Δ' ≤ A.rounds)
    (m_inject : Fin q) (Y_table : S → Cslib.BitString w) (outIdx : S → Fin q)
    (H_fill : Oracle (fillChainDAG N) w) (j : Fin Δ') (v : S) :
    let C := combAdv A q H_mix r s S Δ' hΔ' m_inject Y_table outIdx
    combUnpack A q H_mix r s S Δ' hΔ' m_inject Y_table outIdx j.succ (C.stateAt H_fill j.succ) v =
      stepCopy A q H_mix r m_inject (outIdx v) (Y_table v) j.val (by omega)
        (combUnpack A q H_mix r s S Δ' hΔ' m_inject Y_table outIdx j.castSucc
          (C.stateAt H_fill j.castSucc) v)
        (zipLookup (C.queryBatch H_fill j) ((C.queryBatch H_fill j).map H_fill)) := by
  let C := combAdv A q H_mix r s S Δ' hΔ' m_inject Y_table outIdx
  let cPrev := combUnpack A q H_mix r s S Δ' hΔ' m_inject Y_table outIdx j.castSucc
    (C.stateAt H_fill j.castSucc) v
  have htr : combUnpackTr q w S Δ' j.succ (C.stateAt H_fill j.succ) v =
      Fin.snoc (combUnpackTr q w S Δ' j.castSucc (C.stateAt H_fill j.castSucc) v)
        (mkFillRow ((A.queries ⟨r.val + j.val, by omega⟩ cPrev.st).take (q - cPrev.count.val))
          (zipLookup (C.queryBatch H_fill j) ((C.queryBatch H_fill j).map H_fill))) :=
    (congrArg (fun b => Function.invFun
        (Cslib.BitString.fintypeEncoding (CopyTranscript S q w (j.val + 1))) b v)
      (ParallelROAdversary.stateAt_succ C H_fill j)).trans
      (congrFun (Function.leftInverse_invFun
        (Cslib.BitString.fintypeEncoding (CopyTranscript S q w (j.val + 1))).injective _) v)
  dsimp only [combUnpack, Fin.val_succ]
  rw [replayCopy, htr, Fin.init_snoc, Fin.snoc_last]
  exact stepCopyRow_mkFillRow A q H_mix r m_inject (outIdx v) (Y_table v) j.val (by omega) _ _

/-- Query-budget specification for `combAdv`: `|S|` lockstep copies make at most `S.card * q`
total fill-oracle queries. -/
private theorem combAdv_isQueryBounded {N w : ℕ} (A : ROMixParallelROAdversary N w) (q : ℕ)
    (H_mix : MixOracle N w) (r : Fin (A.rounds + 1)) (s : List Bool)
    (S : Finset (Fin N)) (Δ' : ℕ) (hΔ' : r.val + Δ' ≤ A.rounds)
    (m_inject : Fin q) (Y_table : S → Cslib.BitString w) (outIdx : S → Fin q) :
    (combAdv A q H_mix r s S Δ' hΔ' m_inject Y_table outIdx).IsQueryBounded (S.card * q) := by
  intro H_fill
  let C := combAdv A q H_mix r s S Δ' hΔ' m_inject Y_table outIdx
  let copiesAt (t : Fin (Δ' + 1)) :=
    combUnpack A q H_mix r s S Δ' hΔ' m_inject Y_table outIdx t (C.stateAt H_fill t)
  have hcopy_step : ∀ (j : Fin Δ') (v : S),
      (copiesAt j.succ v).count.val =
        min q ((copiesAt j.castSucc v).count.val +
          ((A.queries ⟨r.val + j.val, by omega⟩ (copiesAt j.castSucc v).st).take
            (q - (copiesAt j.castSucc v).count.val)).length) := fun j v =>
    congrArg (fun c => c.count.val)
      (combUnpack_stateAt_succ A q H_mix r s S Δ' hΔ' m_inject Y_table outIdx H_fill j v)
  have hstep_le : ∀ (j : Fin Δ') (v : S),
      (((A.queries ⟨r.val + j.val, by omega⟩ (copiesAt j.castSucc v).st).take
          (q - (copiesAt j.castSucc v).count.val)).filterMap fun qry =>
            match qry with | Sum.inl fq => some fq | Sum.inr _ => none).length ≤
        (copiesAt j.succ v).count.val - (copiesAt j.castSucc v).count.val := fun j v => by
    have h1 := List.length_filterMap_le
      (fun qry : ROMixQuery N w => match qry with | Sum.inl fq => some fq | Sum.inr _ => none)
      ((A.queries ⟨r.val + j.val, by omega⟩ (copiesAt j.castSucc v).st).take
        (q - (copiesAt j.castSucc v).count.val))
    have h2 := List.length_take_le (q - (copiesAt j.castSucc v).count.val)
      (A.queries ⟨r.val + j.val, by omega⟩ (copiesAt j.castSucc v).st)
    rw [hcopy_step j v]
    have hcnt := (copiesAt j.castSucc v).count.isLt
    omega
  have htele : ∀ (v : S),
      ∑ j : Fin Δ', ((copiesAt j.succ v).count.val - (copiesAt j.castSucc v).count.val) ≤ q := by
    intro v
    let f (k : ℕ) : ℤ := if hk : k ≤ Δ' then (copiesAt ⟨k, by omega⟩ v).count.val else 0
    have hcast : ((∑ j : Fin Δ',
        ((copiesAt j.succ v).count.val - (copiesAt j.castSucc v).count.val) : ℕ) : ℤ) =
        ∑ k ∈ Finset.range Δ', (f (k + 1) - f k) := by
      rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmono : (copiesAt j.castSucc v).count.val ≤ (copiesAt j.succ v).count.val := by
        have := hcopy_step j v; have := (copiesAt j.castSucc v).count.isLt; omega
      simp only [f, Nat.succ_le_of_lt j.isLt, le_of_lt j.isLt, ↓reduceDIte, Nat.cast_sub hmono]
      rfl
    rw [Finset.sum_range_sub] at hcast
    have h0 : f 0 = 0 := by
      simp [f, copiesAt, combUnpack, combUnpackTr, replayCopy]
    have hlast : f Δ' = (copiesAt (Fin.last Δ') v).count.val := by simp [f]; rfl
    have hle : ((copiesAt (Fin.last Δ') v).count.val : ℤ) ≤ q := by
      exact_mod_cast Nat.le_of_lt_succ (copiesAt (Fin.last Δ') v).count.isLt
    exact_mod_cast (hcast.trans (by rw [h0, hlast, sub_zero])).le.trans hle
  let fltLen (j : Fin Δ') (v : S) :=
    (((A.queries ⟨r.val + j.val, by omega⟩ (copiesAt j.castSucc v).st).take
      (q - (copiesAt j.castSucc v).count.val)).filterMap fun qry =>
        match qry with | Sum.inl fq => some fq | Sum.inr _ => none).length
  rw [ParallelROAdversary.totalQueries]
  calc ∑ j : Fin Δ', (C.queryBatch H_fill j).length
      = ∑ j : Fin Δ', ∑ v : S, fltLen j v := Finset.sum_congr rfl fun j _ => by
          change ((S.attach.toList.flatMap _).length) = _
          rw [List.length_flatMap, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    _ = ∑ v : S, ∑ j : Fin Δ', fltLen j v := Finset.sum_comm
    _ ≤ ∑ v : S, ∑ j : Fin Δ',
          ((copiesAt j.succ v).count.val - (copiesAt j.castSucc v).count.val) :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun j _ => hstep_le j v
    _ ≤ ∑ _ : S, q := Finset.sum_le_sum fun v _ => htele v
    _ = S.card * q := by simp

private theorem exPostFacto_initial_in_window {N w : ℕ} {S : Finset (Fin N)}
    (C : ParallelROAdversary (fillChainDAG N) S w) (H_fill : Oracle (fillChainDAG N) w) :
    ∀ (t : ℕ), t ≤ C.rounds → ∀ (v : Fin N),
      t ≤ v.val → v ∈ exPostFactoConfig C H_fill t →
      ∃ u : Fin N, v.val - t ≤ u.val ∧ u.val ≤ v.val ∧ u ∈ exPostFactoConfig C H_fill 0 := by
  intro t
  induction t with
  | zero => intro _ v _ hv; exact ⟨v, by omega, le_rfl, hv⟩
  | succ k ih =>
    intro ht v hv_ge hv_mem
    by_cases hprev : v ∈ exPostFactoConfig C H_fill k
    · obtain ⟨u, h1, h2, h3⟩ := ih (by omega) v (by omega) hprev
      exact ⟨u, by omega, h2, h3⟩
    · have hq : queriedAt C H_fill ⟨k, by omega⟩ v := by
        by_contra hnq
        apply hprev
        rw [mem_exPostFactoConfig] at hv_mem ⊢
        rcases hv_mem with ⟨j, hj, huse, hnoq⟩ | ⟨hb, hvS, hnoq⟩
        · refine Or.inl ⟨j, by omega, huse, fun l hl1 hl2 => ?_⟩
          rcases eq_or_lt_of_le hl1 with heq | hlt
          · exact (Fin.ext heq.symm : l = ⟨k, by omega⟩) ▸ hnq
          · exact hnoq l (by omega) hl2
        · refine Or.inr ⟨by omega, hvS, fun l hl => ?_⟩
          rcases eq_or_lt_of_le hl with heq | hlt
          · exact (Fin.ext heq.symm : l = ⟨k, by omega⟩) ▸ hnq
          · exact hnoq l (by omega)
      let vPrev : Fin N := ⟨v.val - 1, by omega⟩
      have hadj : vPrev ∈ (fillChainDAG N).preds v := by
        simp [fillChainDAG, show v.val ≠ 0 by omega, vPrev]
      have hvPrev : vPrev ∈ exPostFactoConfig C H_fill k := by
        rw [mem_exPostFactoConfig]
        exact Or.inl ⟨⟨k, by omega⟩, le_rfl, ⟨v, hadj, hq⟩, fun _ h1 h2 => by
          dsimp only at h2; omega⟩
      have hv1 : 1 ≤ v.val := by omega
      obtain ⟨u, h1, h2, h3⟩ := ih (by omega) vPrev (by dsimp only [vPrev]; omega) hvPrev
      exact ⟨u, by dsimp only [vPrev] at h1; omega, by dsimp only [vPrev] at h2; omega, h3⟩

/-- A set `S : Finset (Fin N)` is `(Δ + 1)`-separated when every `v ∈ S` satisfies `Δ ≤ v.val` and
any distinct `u ≠ v` in `S` satisfy `Δ < |u.val - v.val|`. -/
@[expose] def IsSeparated {N : ℕ} (S : Finset (Fin N)) (Δ : ℕ) : Prop :=
  (∀ v ∈ S, Δ ≤ v.val) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u.val + Δ < v.val ∨ v.val + Δ < u.val

/-- Any `(Δ + 1)`-separated target set `S ⊆ Fin N` forces at least `S.card` initial ex-post-facto
pebbles at round `0` for every `≤ Δ`-round parallel random oracle adversary on `fillChainDAG N`. -/
private theorem exists_initial_pebbles_of_separated {N w : ℕ} {S : Finset (Fin N)} {Δ : ℕ}
    (hsep : IsSeparated S Δ) (C : ParallelROAdversary (fillChainDAG N) S w) (hR : C.rounds ≤ Δ)
    (H_fill : Oracle (fillChainDAG N) w) :
    ∃ K : Finset (Fin N), K.card = S.card ∧ K ⊆ exPostFactoConfig C H_fill 0 := by
  classical
  have hex : ∀ v : S, ∃ u : Fin N, v.val.val - C.rounds ≤ u.val ∧ u.val ≤ v.val.val ∧
      u ∈ exPostFactoConfig C H_fill 0 := fun v => by
    have hv_fin : v.val ∈ exPostFactoConfig C H_fill C.rounds := by
      rw [mem_exPostFactoConfig]
      exact Or.inr ⟨le_rfl, v.property, fun k hk => absurd k.isLt (by omega)⟩
    exact exPostFacto_initial_in_window C H_fill C.rounds le_rfl v.val
      (le_trans hR (hsep.1 v.val v.property)) hv_fin
  choose f hf1 hf2 hf3 using hex
  let K := (Finset.univ : Finset S).image f
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hne' : a.val ≠ b.val := fun h => hne (Subtype.ext h)
    have ha1 := hf1 a; have ha2 := hf2 a
    have hb1 := hf1 b; have hb2 := hf2 b
    rw [hab] at ha1 ha2
    have hga := hsep.1 a.val a.property
    have hgb := hsep.1 b.val b.property
    rcases hsep.2 a.val a.property b.val b.property hne' with hlt | hgt <;> omega
  refine ⟨K, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  · intro u hu; rcases Finset.mem_image.mp hu with ⟨v, -, rfl⟩; exact hf3 v

/-- Greedy `(Δ + 1)`-packing: any subset `B ⊆ Fin N` of size at least `t * (Δ + 1) + Δ` contains a
`(Δ + 1)`-separated subset `S ⊆ B` of cardinality `t`. -/
theorem exists_separated_subset {N : ℕ} (B : Finset (Fin N)) (Δ t : ℕ)
    (hB : t * (Δ + 1) + Δ ≤ B.card) :
    ∃ S ⊆ B, S.card = t ∧ IsSeparated S Δ := by
  classical
  let B' := B.filter fun v : Fin N => Δ ≤ v.val
  have hB'_ge : t * (Δ + 1) ≤ B'.card := by
    have hlow : (B.filter fun v : Fin N => ¬ Δ ≤ v.val).card ≤ Δ := by
      have hsub : (B.filter fun v : Fin N => ¬ Δ ≤ v.val).image Fin.val ⊆ Finset.range Δ :=
        fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
          exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hv).2; omega)
      calc (B.filter fun v : Fin N => ¬ Δ ≤ v.val).card
          = ((B.filter fun v : Fin N => ¬ Δ ≤ v.val).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range Δ).card := Finset.card_le_card hsub
        _ = Δ := Finset.card_range Δ
    dsimp only [B']
    finset_card [hB, hlow]
  suffices ∀ (k : ℕ) (U : Finset (Fin N)), (∀ v ∈ U, Δ ≤ v.val) → k * (Δ + 1) ≤ U.card →
      ∃ S ⊆ U, S.card = k ∧ IsSeparated S Δ by
    obtain ⟨S, hSU, hcard, hsep⟩ := this t B' (fun v hv => (Finset.mem_filter.mp hv).2) hB'_ge
    exact ⟨S, hSU.trans (Finset.filter_subset _ _), hcard, hsep⟩
  intro k
  induction k with
  | zero =>
    intro U _ _
    exact ⟨∅, Finset.empty_subset _, rfl,
      ⟨fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩⟩
  | succ m ih =>
    intro U hUge hUcard
    have hne : U.Nonempty := Finset.card_pos.mp (by nlinarith)
    let v₀ : Fin N := U.min' hne
    have hv₀ : v₀ ∈ U := Finset.min'_mem U hne
    let U' := U.filter fun u : Fin N => v₀.val + Δ < u.val
    have hdrop : (U.filter fun u : Fin N => ¬ (v₀.val + Δ < u.val)).card ≤ Δ + 1 := by
      have hsub : (U.filter fun u : Fin N => ¬ (v₀.val + Δ < u.val)).image Fin.val ⊆
          Finset.Icc v₀.val (v₀.val + Δ) := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        have huU : u ∈ U := (Finset.mem_filter.mp hu).1
        have hle : v₀.val ≤ u.val := Fin.le_iff_val_le_val.mp (Finset.min'_le U u huU)
        have hnot := (Finset.mem_filter.mp hu).2
        exact Finset.mem_Icc.mpr ⟨hle, by omega⟩
      calc (U.filter fun u : Fin N => ¬ (v₀.val + Δ < u.val)).card
          = ((U.filter fun u : Fin N => ¬ (v₀.val + Δ < u.val)).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Icc v₀.val (v₀.val + Δ)).card := Finset.card_le_card hsub
        _ = Δ + 1 := by rw [Nat.card_Icc]; omega
    have hpart : U'.card + (U.filter fun u : Fin N => ¬ (v₀.val + Δ < u.val)).card = U.card := by
      dsimp only [U']
      finset_card
    have hU'card : m * (Δ + 1) ≤ U'.card := by nlinarith
    obtain ⟨S', hS'U', hS'card, hS'sep⟩ := ih U'
      (fun u hu => hUge u (Finset.mem_filter.mp hu).1) hU'card
    have hv₀_not : v₀ ∉ S' := fun h => by have := (Finset.mem_filter.mp (hS'U' h)).2; omega
    refine ⟨insert v₀ S', Finset.insert_subset hv₀ (hS'U'.trans (Finset.filter_subset _ _)),
      by rw [Finset.card_insert_of_notMem hv₀_not, hS'card],
      ⟨fun v hv => ?_, fun a ha b hb hne => ?_⟩⟩
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact hUge v₀ hv₀
      · exact hS'sep.1 v hv'
    · rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact Or.inl (Finset.mem_filter.mp (hS'U' hb')).2
      · exact Or.inr (Finset.mem_filter.mp (hS'U' ha')).2
      · exact hS'sep.2 a ha' b hb' hne

/-- `SolvableWithin A hN idx H_base i r Δ y` holds when replacing `H_base.mix` at `q_i` by `y`
causes `A` to submit `(i.succ, y ⊕ V[idx y])` at some round in `[r, r + Δ)`. -/
@[expose] def SolvableWithin {N w : ℕ} (A : ROMixParallelROAdversary N w) (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H_base : ROMixOracle N w) (i : Fin N) (r Δ : ℕ)
    (y : Cslib.BitString w) : Prop :=
  let q_i := romixMixQuery hN idx H_base i.castSucc
  let H_pat : ROMixOracle N w := ⟨H_base.fill, Function.update H_base.mix q_i y⟩
  ∃ j : Fin A.rounds, r ≤ j.val ∧ j.val < r + Δ ∧
    Sum.inr (i.succ, y + romixFillLabel H_base.fill (idx y)) ∈ A.queryBatch H_pat j

/-- The buckets `v : Fin N` for which at least a `1 / 4` fraction of `y ∈ idx⁻¹(v)` are
`Δ`-solvable from `(H_base, i, r)`. -/
@[expose] noncomputable def FastAt {N w : ℕ} (A : ROMixParallelROAdversary N w) (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H_base : ROMixOracle N w) (i : Fin N) (r Δ : ℕ) :
    Finset (Fin N) :=
  open Classical in
  Finset.univ.filter fun v : Fin N =>
    (Finset.univ.filter fun y : Cslib.BitString w => idx y = v).card ≤
      4 * (Finset.univ.filter fun y : Cslib.BitString w =>
        idx y = v ∧ SolvableWithin A hN idx H_base i r Δ y).card

/-- `FastAt` is monotone under window enlargement `[r₁, r₁ + Δ₁) ⊆ [r₂, r₂ + Δ₂)`. -/
theorem fastAt_subset_of_window_le {N w : ℕ} (A : ROMixParallelROAdversary N w) (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H_base : ROMixOracle N w) (i : Fin N)
    {r₁ Δ₁ r₂ Δ₂ : ℕ} (hr : r₂ ≤ r₁) (h : r₁ + Δ₁ ≤ r₂ + Δ₂) :
    FastAt A hN idx H_base i r₁ Δ₁ ⊆ FastAt A hN idx H_base i r₂ Δ₂ := by
  classical
  intro v hv
  simp only [FastAt, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  refine hv.trans (Nat.mul_le_mul_left 4 (Finset.card_le_card fun y hy => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  obtain ⟨j, hj1, hj2, hmem⟩ := hy.2
  exact ⟨hy.1, ⟨j, by omega, by omega, hmem⟩⟩

/-- If `qry` does not occur before index `m_inject` in `romixWindowQueries A H r (r + Δ')` and the
prefix window through round `r + m` has length `≤ m_inject`, then `qry` is not in round `r + m`. -/
private theorem not_mem_batch_of_len_le_first_inj {N w : ℕ} (A : ROMixParallelROAdversary N w)
    (H : ROMixOracle N w) {r m Δ' m_inject : ℕ} (hΔ' : r + Δ' ≤ A.rounds) (hm : m + 1 ≤ Δ')
    {qry : ROMixQuery N w}
    (hfirst : ∀ k < m_inject, (romixWindowQueries A H r (r + Δ'))[k]? ≠ some qry)
    (hlen : (romixWindowQueries A H r (r + (m + 1))).length ≤ m_inject)
    (hmem : qry ∈ A.queryBatch H ⟨r + m, by omega⟩) : False := by
  have hwin : qry ∈ romixWindowQueries A H r (r + (m + 1)) :=
    (mem_romixWindowQueries_iff A H qry).mpr
      ⟨⟨r + m, by omega⟩, by dsimp only; omega, by dsimp only; omega, hmem⟩
  obtain ⟨idx0, hidx0, hget0⟩ := List.getElem_of_mem hwin
  obtain ⟨rest, hrest⟩ := romixWindowQueries_prefix A H (r := r) (b₁ := r + (m + 1))
    (b₂ := r + Δ') (by omega)
  exact hfirst idx0 (by omega)
    (by rw [hrest, List.getElem?_append_left hidx0, List.getElem?_eq_getElem hidx0, hget0])

/-- Extract the element at offset `idx0 - prev.length` from round `r + m`'s batch given its position
`idx0` in the enclosing window `[r, r + Δ')`. -/
private theorem batch_getElem_of_window_getElem? {N w : ℕ} (A : ROMixParallelROAdversary N w)
    (H : ROMixOracle N w) {r m Δ' idx0 : ℕ} (hΔ' : r + Δ' ≤ A.rounds) (hm : m + 1 ≤ Δ')
    {qry : ROMixQuery N w} (hget : (romixWindowQueries A H r (r + Δ'))[idx0]? = some qry)
    (h2 : idx0 < (romixWindowQueries A H r (r + m) ++ A.queryBatch H ⟨r + m, by omega⟩).length)
    (h1 : ¬ idx0 < (romixWindowQueries A H r (r + m)).length) :
    (A.queryBatch H ⟨r + m, by omega⟩)[idx0 - (romixWindowQueries A H r (r + m)).length]'(by
      rw [List.length_append] at h2; omega) = qry := by
  have hwin := romixWindowQueries_succ A H (r := r) (m := m) (by omega)
  have h2' : idx0 < (romixWindowQueries A H r (r + (m + 1))).length := by rw [hwin]; exact h2
  obtain ⟨rest, hrest⟩ := romixWindowQueries_prefix A H (r := r) (b₁ := r + (m + 1))
    (b₂ := r + Δ') (by omega)
  rw [hrest, List.getElem?_append_left h2', List.getElem?_eq_getElem h2'] at hget
  rw [← Option.some.inj hget]
  simp [hwin, List.getElem_append_right (Nat.le_of_not_lt h1)]

/-- Single-point mix-oracle patch replacing `H_base.mix` at `romixMixQuery hN idx H_base i.castSucc`
by `y`. -/
private noncomputable abbrev patchedOracle {N w : ℕ} (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N)
    (H_base : ROMixOracle N w) (i : Fin N) (y : Cslib.BitString w) : ROMixOracle N w :=
  ⟨H_base.fill, Function.update H_base.mix (romixMixQuery hN idx H_base i.castSucc) y⟩

/-- Agreement between `H_pat` and `H_base` for all rounds before the first injection query
`m_inject` occurs in `romixWindowQueries A H_base r (r + Δ')`. -/
private theorem patched_agree_before_inj {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (A : ROMixParallelROAdversary N w)
    (H_base : ROMixOracle N w) (i : Fin N) (r : Fin (A.rounds + 1)) (Δ' m_inject : ℕ)
    (hΔ' : r.val + Δ' ≤ A.rounds) (y : Cslib.BitString w)
    (hno_before : ∀ j : Fin A.rounds, j.val < r.val →
      Sum.inr (romixMixQuery hN idx H_base i.castSucc) ∉ A.queryBatch H_base j)
    (hfirst_lt : ∀ m < m_inject,
      (romixWindowQueries A H_base r.val (r.val + Δ'))[m]? ≠
        some (Sum.inr (romixMixQuery hN idx H_base i.castSucc))) :
    let H_pat := patchedOracle hN idx H_base i y
    ∀ (k : ℕ) (hk : k ≤ Δ'),
      (romixWindowQueries A H_base r.val (r.val + k)).length ≤ m_inject →
      A.stateAt H_pat ⟨r.val + k, by omega⟩ = A.stateAt H_base ⟨r.val + k, by omega⟩ ∧
        romixWindowQueries A H_pat r.val (r.val + k) =
          romixWindowQueries A H_base r.val (r.val + k) := by
  let q_i := romixMixQuery hN idx H_base i.castSucc
  intro H_pat k
  induction k with
  | zero =>
    intro _ _
    refine ⟨?_, by simp [romixWindowQueries]⟩
    have hr : (⟨(0 : Fin (A.rounds + 1)).val + r.val, by simp; omega⟩ : Fin (A.rounds + 1)) =
        ⟨r.val + 0, by omega⟩ := Fin.ext (by simp)
    rw [← hr]
    symm
    refine stateAt_eq_of_agree_window A (r := 0)
      (show A.stateAt H_base 0 = A.stateAt H_pat 0 from rfl) r.val (by simp; omega)
      fun j _ hj qry hqry => ?_
    cases qry with
    | inl fq => rfl
    | inr mq =>
      have hne : mq ≠ q_i := fun heq => by
        subst heq; exact hno_before j (by simpa using hj) hqry
      exact (Function.update_of_ne hne y H_base.mix).symm
  | succ m ih =>
    intro hk hlen_succ
    have hwin_b := romixWindowQueries_succ A H_base (r := r.val) (m := m) (by omega)
    have hlen_m : (romixWindowQueries A H_base r.val (r.val + m)).length ≤ m_inject := by
      rw [hwin_b, List.length_append] at hlen_succ; omega
    obtain ⟨hst_m, hwin_m⟩ := ih (by omega) hlen_m
    let jA : Fin A.rounds := ⟨r.val + m, by omega⟩
    have hst_m' : A.stateAt H_pat jA.castSucc = A.stateAt H_base jA.castSucc := hst_m
    have hbatch_eq : A.queryBatch H_pat jA = A.queryBatch H_base jA := by
      simp [ROMixParallelROAdversary.queryBatch, hst_m']
    have hwin_eq : romixWindowQueries A H_pat r.val (r.val + (m + 1)) =
        romixWindowQueries A H_base r.val (r.val + (m + 1)) := by
      rw [romixWindowQueries_succ A H_pat (by omega), hwin_b, hwin_m, hbatch_eq]
    have hst_succ : A.stateAt H_pat ⟨r.val + (m + 1), by omega⟩ =
        A.stateAt H_base ⟨r.val + (m + 1), by omega⟩ := by
      change A.stateAt H_pat jA.succ = A.stateAt H_base jA.succ
      rw [ROMixParallelROAdversary.stateAt_succ, ROMixParallelROAdversary.stateAt_succ, hst_m']
      congr 1
      refine List.map_congr_left fun qry hqry => ?_
      cases qry with
      | inl fq => rfl
      | inr mq =>
        have hne : mq ≠ q_i := fun heq => by
          subst heq
          exact not_mem_batch_of_len_le_first_inj A H_base hΔ' hk hfirst_lt hlen_succ hqry
        exact Function.update_of_ne hne y H_base.mix
    exact ⟨hst_succ, hwin_eq⟩

/-- If the patched run's window up to `r + k` has length `≤ m_inject`, then the base run's window
up to `r + k` also has length `≤ m_inject` and agrees with it. -/
private theorem len_base_le_of_not_lt_patched {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (A : ROMixParallelROAdversary N w)
    (H_base : ROMixOracle N w) (i : Fin N) (r : Fin (A.rounds + 1)) (Δ' m_inject : ℕ)
    (hΔ' : r.val + Δ' ≤ A.rounds) (y : Cslib.BitString w)
    (hno_before : ∀ j : Fin A.rounds, j.val < r.val →
      Sum.inr (romixMixQuery hN idx H_base i.castSucc) ∉ A.queryBatch H_base j)
    (hfirst_lt : ∀ m < m_inject,
      (romixWindowQueries A H_base r.val (r.val + Δ'))[m]? ≠
        some (Sum.inr (romixMixQuery hN idx H_base i.castSucc)))
    {k : ℕ} (hk : k ≤ Δ')
    (hle_p : (romixWindowQueries A (patchedOracle hN idx H_base i y) r.val (r.val + k)).length ≤
      m_inject) :
    (romixWindowQueries A H_base r.val (r.val + k)).length ≤ m_inject := by
  by_contra hgt
  have hex : ∀ n, (romixWindowQueries A H_base r.val (r.val + 0)).length ≤ m_inject →
      m_inject < (romixWindowQueries A H_base r.val (r.val + n)).length →
      ∃ d < n, (romixWindowQueries A H_base r.val (r.val + d)).length ≤ m_inject ∧
        m_inject < (romixWindowQueries A H_base r.val (r.val + (d + 1))).length := by
    intro n
    induction n with
    | zero => intro h0 h1; omega
    | succ s ih =>
      intro h0 h1
      by_cases hs : m_inject < (romixWindowQueries A H_base r.val (r.val + s)).length
      · obtain ⟨d, hd, h1', h2'⟩ := ih h0 hs
        exact ⟨d, by omega, h1', h2'⟩
      · exact ⟨s, Nat.lt_succ_self s, by omega, h1⟩
  obtain ⟨d, hdk, hd1, hd2⟩ := hex k (by simp [romixWindowQueries]) (by omega)
  have hd_ag := patched_agree_before_inj hN idx A H_base i r Δ' m_inject hΔ' y hno_before hfirst_lt
    d (by omega) (by omega)
  let H_pat := patchedOracle hN idx H_base i y
  have hsame : romixWindowQueries A H_pat r.val (r.val + (d + 1)) =
      romixWindowQueries A H_base r.val (r.val + (d + 1)) := by
    rw [romixWindowQueries_succ A H_pat (by omega), romixWindowQueries_succ A H_base (by omega),
      hd_ag.2]
    congr 1
    exact congrArg (A.queries ⟨r.val + d, by omega⟩) hd_ag.1
  obtain ⟨rest, hrest⟩ := romixWindowQueries_prefix A H_pat (r := r.val)
    (b₁ := r.val + (d + 1)) (b₂ := r.val + k) (by omega)
  rw [hrest, List.length_append, hsame] at hle_p
  omega

/-- When the injection query `q_i` first appears during round `r + m` of the patched run, the
corresponding entry of `A.queryBatch H_pat ⟨r + m, _⟩` is `Sum.inr q_i`. -/
private theorem patched_batch_getElem_at_first_inj {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (A : ROMixParallelROAdversary N w)
    (H_base : ROMixOracle N w) (i : Fin N) (r : Fin (A.rounds + 1))
    {Δ' m_inject : ℕ} (hΔ' : r.val + Δ' ≤ A.rounds) (y : Cslib.BitString w)
    (hno_before : ∀ j : Fin A.rounds, j.val < r.val →
      Sum.inr (romixMixQuery hN idx H_base i.castSucc) ∉ A.queryBatch H_base j)
    (hfirst_inj :
      (romixWindowQueries A H_base r.val (r.val + Δ'))[m_inject]? =
        some (Sum.inr (romixMixQuery hN idx H_base i.castSucc)) ∧
      ∀ m < m_inject,
        (romixWindowQueries A H_base r.val (r.val + Δ'))[m]? ≠
          some (Sum.inr (romixMixQuery hN idx H_base i.castSucc)))
    {m : ℕ} (hm : m + 1 ≤ Δ')
    (h2 : m_inject <
      (romixWindowQueries A (patchedOracle hN idx H_base i y) r.val (r.val + m) ++
        A.queryBatch (patchedOracle hN idx H_base i y) ⟨r.val + m, by omega⟩).length)
    (h1 : ¬ m_inject <
      (romixWindowQueries A (patchedOracle hN idx H_base i y) r.val (r.val + m)).length) :
    (A.queryBatch (patchedOracle hN idx H_base i y) ⟨r.val + m, by omega⟩)[m_inject -
      (romixWindowQueries A (patchedOracle hN idx H_base i y) r.val (r.val + m)).length]'(by
      rw [List.length_append] at h2; omega) =
      Sum.inr (romixMixQuery hN idx H_base i.castSucc) := by
  have hag := patched_agree_before_inj hN idx A H_base i r Δ' m_inject hΔ' y hno_before
    hfirst_inj.2 m (by omega)
    (len_base_le_of_not_lt_patched hN idx A H_base i r Δ' m_inject hΔ' y hno_before
      hfirst_inj.2 (k := m) (by omega) (Nat.le_of_not_lt h1))
  have hbq : A.queryBatch (patchedOracle hN idx H_base i y) ⟨r.val + m, by omega⟩ =
      A.queryBatch H_base ⟨r.val + m, by omega⟩ :=
    congrArg (A.queries ⟨r.val + m, by omega⟩) hag.1
  simpa [hag.2, hbq] using batch_getElem_of_window_getElem? A H_base hΔ' hm hfirst_inj.1
    (by rw [← hag.2, ← hbq]; exact h2) (by rw [← hag.2]; exact h1)

/-- In round `r + m` of the patched run, answering any mix query `mq` in `A.queryBatch H_pat` via
the latched injection rule agrees with `H_pat.eval (Sum.inr mq)`. -/
private theorem patched_mix_eval_eq_latch {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (A : ROMixParallelROAdversary N w)
    (H_base : ROMixOracle N w) (i : Fin N) (r : Fin (A.rounds + 1))
    {Δ' m_inject : ℕ} (hΔ' : r.val + Δ' ≤ A.rounds) (y : Cslib.BitString w)
    (hno_before : ∀ j : Fin A.rounds, j.val < r.val →
      Sum.inr (romixMixQuery hN idx H_base i.castSucc) ∉ A.queryBatch H_base j)
    (hfirst_lt : ∀ m < m_inject,
      (romixWindowQueries A H_base r.val (r.val + Δ'))[m]? ≠
        some (Sum.inr (romixMixQuery hN idx H_base i.castSucc)))
    {m : ℕ} (hm : m + 1 ≤ Δ') {mq : MixQuery N w}
    (hmq_mem : Sum.inr mq ∈ A.queryBatch (patchedOracle hN idx H_base i y) ⟨r.val + m, by omega⟩) :
    (if (if m_inject < (romixWindowQueries A (patchedOracle hN idx H_base i y)
        r.val (r.val + (m + 1))).length
      then some (romixMixQuery hN idx H_base i.castSucc) else none) = some mq
      then y else H_base.mix mq) =
      (patchedOracle hN idx H_base i y).eval (Sum.inr mq) := by
  by_cases hm_lt' : m_inject <
      (romixWindowQueries A (patchedOracle hN idx H_base i y) r.val (r.val + (m + 1))).length
  · by_cases hmq : mq = romixMixQuery hN idx H_base i.castSucc
    · subst hmq; simp [hm_lt', patchedOracle, ROMixOracle.eval]
    · simp [hm_lt', patchedOracle, ROMixOracle.eval, Function.update_of_ne hmq, Ne.symm hmq]
  · simp only [hm_lt', ↓reduceIte, ROMixOracle.eval, patchedOracle, reduceCtorEq]
    have hbase_m1 := len_base_le_of_not_lt_patched hN idx A H_base i r Δ' m_inject hΔ' y
      hno_before hfirst_lt hm (Nat.le_of_not_lt hm_lt')
    have hag_m := patched_agree_before_inj hN idx A H_base i r Δ' m_inject hΔ' y hno_before
      hfirst_lt m (by omega)
      (by rw [romixWindowQueries_succ A H_base (by omega), List.length_append] at hbase_m1; omega)
    have hbq : A.queryBatch (patchedOracle hN idx H_base i y) ⟨r.val + m, by omega⟩ =
        A.queryBatch H_base ⟨r.val + m, by omega⟩ :=
      congrArg (A.queries ⟨r.val + m, by omega⟩) hag_m.1
    exact (Function.update_of_ne (fun heq => not_mem_batch_of_len_le_first_inj A H_base
      hΔ' hm hfirst_lt hbase_m1 (by rw [← hbq, ← heq]; exact hmq_mem)) _ _).symm

/-- Simulation correctness of `combAdv`: if `q_i` first occurs at index `m_inject` in `A`'s post-`r`
window on `H_base`, and for each `v ∈ S` the patched run on `Y_table v` submits
`(i.succ, Y_table v + V[v])` at post-`r` index `outIdx v`, then `combAdv` succeeds on `H_base.fill`.
-/
private theorem combAdv_succeeds_of_allGood {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (A : ROMixParallelROAdversary N w) {q : ℕ}
    (hq : A.IsQueryBounded q) (H_base : ROMixOracle N w) (i : Fin N) (r : Fin (A.rounds + 1))
    (S : Finset (Fin N)) (Δ' : ℕ) (hΔ' : r.val + Δ' ≤ A.rounds)
    (m_inject : Fin q) (Y_table : S → Cslib.BitString w) (outIdx : S → Fin q)
    (hno_before : ∀ j : Fin A.rounds, j.val < r.val →
      Sum.inr (romixMixQuery hN idx H_base i.castSucc) ∉ A.queryBatch H_base j)
    (hfirst_inj :
      (romixWindowQueries A H_base r.val (r.val + Δ'))[m_inject.val]? =
        some (Sum.inr (romixMixQuery hN idx H_base i.castSucc)) ∧
      ∀ m < m_inject.val,
        (romixWindowQueries A H_base r.val (r.val + Δ'))[m]? ≠
          some (Sum.inr (romixMixQuery hN idx H_base i.castSucc)))
    (hout : ∀ v : S,
      (romixWindowQueries A (patchedOracle hN idx H_base i (Y_table v)) r.val
        (r.val + Δ'))[(outIdx v).val]? =
        some (Sum.inr (i.succ, Y_table v + romixFillLabel H_base.fill v.val))) :
    (combAdv A q H_base.mix r (A.stateAt H_base r) S Δ' hΔ' m_inject Y_table outIdx).succeeds
      H_base.fill := by
  let q_i := romixMixQuery hN idx H_base i.castSucc
  let C := combAdv A q H_base.mix r (A.stateAt H_base r) S Δ' hΔ' m_inject Y_table outIdx
  let copiesAt (t : Fin (Δ' + 1)) :=
    combUnpack A q H_base.mix r (A.stateAt H_base r) S Δ' hΔ' m_inject Y_table outIdx t
      (C.stateAt H_base.fill t)
  let H_pat (v : S) := patchedOracle hN idx H_base i (Y_table v)
  let win (v : S) (k : ℕ) := romixWindowQueries A (H_pat v) r.val (r.val + k)
  have hinv : ∀ (k : ℕ) (hk : k ≤ Δ') (v : S),
      (copiesAt ⟨k, by omega⟩ v).st = A.stateAt (H_pat v) ⟨r.val + k, by omega⟩ ∧
      (copiesAt ⟨k, by omega⟩ v).count.val = (win v k).length ∧
      (copiesAt ⟨k, by omega⟩ v).recorded =
        (if m_inject.val < (win v k).length then some q_i else none) ∧
      (copiesAt ⟨k, by omega⟩ v).extracted =
        (if (outIdx v).val < (win v k).length then some (romixFillLabel H_base.fill v.val)
          else none) := by
    intro k
    induction k with
    | zero =>
      intro _ v
      have h0 := (patched_agree_before_inj hN idx A H_base i r Δ' m_inject.val hΔ' (Y_table v)
        hno_before hfirst_inj.2 0 (Nat.zero_le _) (by simp [romixWindowQueries])).1
      refine ⟨h0.symm, ?_, ?_, ?_⟩ <;>
        simp [copiesAt, combUnpack, combUnpackTr, replayCopy, win, romixWindowQueries]
    | succ m ihm =>
      intro hk v
      obtain ⟨hst_m, hcnt_m, hrec_m, hext_m⟩ := ihm (by omega) v
      let jA : Fin A.rounds := ⟨r.val + m, by omega⟩
      have hwin_succ : win v (m + 1) = win v m ++ A.queryBatch (H_pat v) jA :=
        romixWindowQueries_succ A (H_pat v) (r := r.val) (m := m) (by omega)
      have hwin_len : (win v (m + 1)).length ≤ q :=
        (length_romixWindowQueries_le A (H_pat v) r.val (r.val + (m + 1))).trans (hq (H_pat v))
      have htake_eq : (A.queries jA (copiesAt ⟨m, by omega⟩ v).st).take
          (q - (copiesAt ⟨m, by omega⟩ v).count.val) = A.queryBatch (H_pat v) jA := by
        rw [hst_m, hcnt_m]
        rw [hwin_succ, List.length_append] at hwin_len
        exact List.take_of_length_le (Nat.le_sub_of_add_le' hwin_len)
      let qB := C.queryBatch H_base.fill ⟨m, by dsimp only [C, combAdv]; omega⟩
      have hstep : copiesAt ⟨m + 1, by omega⟩ v = stepCopy A q H_base.mix r m_inject (outIdx v)
          (Y_table v) m (by omega) (copiesAt ⟨m, by omega⟩ v) (zipLookup qB (qB.map H_base.fill)) :=
        combUnpack_stateAt_succ A q H_base.mix r (A.stateAt H_base r) S Δ' hΔ'
          m_inject Y_table outIdx H_base.fill ⟨m, by omega⟩ v
      have hrec_next : (copiesAt ⟨m + 1, by omega⟩ v).recorded =
          if m_inject.val < (win v (m + 1)).length then some q_i else none := by
        rw [congrArg CopySim.recorded hstep]
        dsimp only [stepCopy]
        rw [hrec_m, htake_eq, hcnt_m, hwin_succ]
        refine latchStep_eq fun h2 h1 => ?_
        rw [patched_batch_getElem_at_first_inj hN idx A H_base i r hΔ' (Y_table v)
          hno_before hfirst_inj hk h2 h1]
      refine ⟨?_, ?_, hrec_next, ?_⟩
      · have hrec_val := (congrArg CopySim.recorded hstep).symm.trans hrec_next
        dsimp only [stepCopy] at hrec_val
        rw [htake_eq] at hrec_val
        rw [congrArg CopySim.st hstep]
        dsimp only [stepCopy]
        change A.next jA _ _ = A.stateAt (H_pat v) jA.succ
        rw [ROMixParallelROAdversary.stateAt_succ]
        refine congrArg₂ (A.next jA) hst_m ?_
        rw [htake_eq, hrec_val]
        refine List.map_congr_left fun qry hqry => ?_
        cases qry with
        | inl fq =>
          refine zipLookup_map_of_mem _ H_base.fill (List.mem_flatMap.mpr
            ⟨v, Finset.mem_toList.mpr (Finset.mem_attach _ _), ?_⟩)
          change fq ∈ ((A.queries jA (copiesAt ⟨m, by omega⟩ v).st).take
            (q - (copiesAt ⟨m, by omega⟩ v).count.val)).filterMap _
          rw [htake_eq]
          exact List.mem_filterMap.mpr ⟨Sum.inl fq, hqry, rfl⟩
        | inr mq =>
          exact patched_mix_eval_eq_latch hN idx A H_base i r hΔ' (Y_table v) hno_before
            hfirst_inj.2 hk hqry
      · rw [congrArg (fun c => c.count.val) hstep,
          show (stepCopy _ _ _ _ _ _ _ _ _ _ _).count.val =
            min q ((copiesAt ⟨m, by omega⟩ v).count.val + _) from rfl,
          htake_eq, hcnt_m, hwin_succ, List.length_append]
        exact Nat.min_eq_right (by rw [hwin_succ, List.length_append] at hwin_len; exact hwin_len)
      · rw [congrArg CopySim.extracted hstep]
        dsimp only [stepCopy]
        rw [hext_m, htake_eq, hcnt_m, hwin_succ]
        refine latchStep_eq fun h2 h1 => ?_
        rw [batch_getElem_of_window_getElem? A (H_pat v) hΔ' hk (hout v) h2 h1]
        dsimp only
        rw [add_comm (Y_table v), Cslib.BitString.add_cancel_right]
  exact funext fun v => by
    change (copiesAt ⟨Δ', Nat.lt_succ_self Δ'⟩ v).extracted.getD (fun _ => false) = _
    rw [(hinv Δ' le_rfl v).2.2.2, ite_eq_left (List.getElem?_eq_some_iff.mp (hout v)).1]
    rfl

/-- Under `IsUniformIndex idx`, every bucket `v : Fin N` has exact fiber size `2 ^ w / N`. -/
theorem card_fiber_of_isUniformIndex {N w : ℕ} {idx : Cslib.BitString w → Fin N}
    (hidx : IsUniformIndex idx) (v : Fin N) :
    (Finset.univ.filter fun y : Cslib.BitString w => idx y = v).card = 2 ^ w / N := by
  have h0 := hidx v
  have hmul : N * (2 ^ w / N) = 2 ^ w := Nat.mul_div_cancel' ⟨_, h0.symm⟩
  have hNpos : 0 < N := v.pos
  nlinarith

/-- Product-filter counting by the first coordinate. -/
private theorem card_filter_prod_fst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (s : Finset α) (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    (Finset.univ.filter fun p : α × β => p.1 ∈ s ∧ P p.1 p.2).card =
      ∑ a ∈ s, (Finset.univ.filter (P a)).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter,
    show (Finset.univ : Finset (α × β)) = Finset.univ ×ˢ Finset.univ from rfl,
    Finset.sum_product, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ s))]
  dsimp only
  have hzero : ∑ a ∈ Finset.univ.filter (· ∉ s), ∑ b : β,
      (if a ∈ s ∧ P a b then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => by
      simp [(Finset.mem_filter.mp ha).2]
  rw [hzero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_congr rfl fun b _ => by simp [ha]

/-- Product-filter counting by the second coordinate. -/
private theorem card_filter_prod_snd {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    (Finset.univ.filter fun p : α × β => P p.1 p.2).card =
      ∑ b : β, (Finset.univ.filter fun a => P a b).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter,
    show (Finset.univ : Finset (α × β)) = Finset.univ ×ˢ Finset.univ from rfl,
    Finset.sum_product_right]
  exact Finset.sum_congr rfl fun b _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Bad multi-copy compression event at `(r, i, Δ)` with `t = (A.stateAt H_base r).length / h + 1`:
`q_i` is not queried before `r`, is queried in `[r, r + Δ')`, and there is a `(Δ + 1)`-separated
subset `S` of size `t` contained in `FastAt A hN idx H_base i r Δ'`. -/
@[expose] def BadCompressAt {N w : ℕ} (A : ROMixParallelROAdversary N w) (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (h : ℕ) (r : Fin (A.rounds + 1)) (i : Fin N) (Δ : ℕ)
    (H_base : ROMixOracle N w) : Prop :=
  let Δ' := min Δ (A.rounds - r.val)
  let t := (A.stateAt H_base r).length / h + 1
  (∀ j : Fin A.rounds, j.val < r.val →
    Sum.inr (romixMixQuery hN idx H_base i.castSucc) ∉ A.queryBatch H_base j) ∧
  (∃ j : Fin A.rounds, r.val ≤ j.val ∧ j.val < r.val + Δ' ∧
    Sum.inr (romixMixQuery hN idx H_base i.castSucc) ∈ A.queryBatch H_base j) ∧
  ∃ S : Finset (Fin N), S.card = t ∧ IsSeparated S Δ ∧ S ⊆ FastAt A hN idx H_base i r Δ'

/-- Parameterized `t`-instance multi-copy compression event at `(r, i, Δ)` with state-length
threshold `L`: `(A.stateAt H_base r).length < L`, `q_i` is first queried in `[r, r + Δ')`, and
there is a `(Δ + 1)`-separated subset `S` of size `t` inside `FastAt A hN idx H_base i r Δ'`. -/
private def BadCompressAtSize {N w : ℕ} (A : ROMixParallelROAdversary N w) (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (r : Fin (A.rounds + 1)) (i : Fin N) (Δ L t : ℕ)
    (H_base : ROMixOracle N w) : Prop :=
  let Δ' := min Δ (A.rounds - r.val)
  (A.stateAt H_base r).length < L ∧
  (∀ j : Fin A.rounds, j.val < r.val →
    Sum.inr (romixMixQuery hN idx H_base i.castSucc) ∉ A.queryBatch H_base j) ∧
  (∃ j : Fin A.rounds, r.val ≤ j.val ∧ j.val < r.val + Δ' ∧
    Sum.inr (romixMixQuery hN idx H_base i.castSucc) ∈ A.queryBatch H_base j) ∧
  ∃ S : Finset (Fin N), S.card = t ∧ IsSeparated S Δ ∧ S ⊆ FastAt A hN idx H_base i r Δ'

private theorem card_powersetCard_fin_le {N t : ℕ} :
    (Finset.powersetCard t (Finset.univ : Finset (Fin N))).card ≤ N ^ t := by
  classical
  let f : {S : Finset (Fin N) // S ∈ Finset.powersetCard t Finset.univ} → (Fin t → Fin N) :=
    fun ⟨S, hS⟩ => S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2
  have hinj : Function.Injective f := by
    rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ h
    apply Subtype.ext
    have h1 := Finset.range_orderEmbOfFin S₁ (Finset.mem_powersetCard.mp hS₁).2
    have h2 := Finset.range_orderEmbOfFin S₂ (Finset.mem_powersetCard.mp hS₂).2
    rw [← Finset.coe_inj, ← h1, ← h2]
    exact congrArg Set.range (congrArg (fun g : Fin t → Fin N => (g : Fin t → Fin N)) h)
  simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

/-- Predicate selecting fill oracles `H_fill` for which `(H_fill, H_mix)` has `< L` state bits at
round `r`, first queries `q_i` in `[r, r + Δ')`, and makes every bucket in `S` fast. -/
private def GoodFillForS {N w : ℕ} (A : ROMixParallelROAdversary N w) (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (r : Fin (A.rounds + 1)) (i : Fin N) (Δ L : ℕ)
    (H_mix : MixOracle N w) (S : Finset (Fin N)) (H_fill : Oracle (fillChainDAG N) w) : Prop :=
  let Δ' := min Δ (A.rounds - r.val)
  (A.stateAt ⟨H_fill, H_mix⟩ r).length < L ∧
  (∀ j : Fin A.rounds, j.val < r.val →
    Sum.inr (romixMixQuery hN idx ⟨H_fill, H_mix⟩ i.castSucc) ∉ A.queryBatch ⟨H_fill, H_mix⟩ j) ∧
  (∃ j : Fin A.rounds, r.val ≤ j.val ∧ j.val < r.val + Δ' ∧
    Sum.inr (romixMixQuery hN idx ⟨H_fill, H_mix⟩ i.castSucc) ∈ A.queryBatch ⟨H_fill, H_mix⟩ j) ∧
  S ⊆ FastAt A hN idx ⟨H_fill, H_mix⟩ i r Δ'

/-- Double-counting lower bound: if every bucket `v ∈ S` has at least a `1 / 4` fraction of
`Δ'`-solvable witnesses for each `H_fill` satisfying `GoodFillForS`, then at least a `4 ^ (-|S|)`
fraction of `(GoodFillForS, ValidY)` pairs are simultaneously solvable across all `v ∈ S`. -/
private theorem card_goodFillForS_pairs_ge {N w : ℕ} (hN : 1 ≤ N)
    {idx : Cslib.BitString w → Fin N} (hidx : IsUniformIndex idx)
    (A : ROMixParallelROAdversary N w) (r : Fin (A.rounds + 1)) (i : Fin N) (Δ L : ℕ)
    (H_mix : MixOracle N w) (S : Finset (Fin N)) :
    open Classical in
    let Δ' := min Δ (A.rounds - r.val)
    let GoodH := Finset.univ.filter (GoodFillForS A hN idx r i Δ L H_mix S)
    let ValidY := ∀ v : S, {y : Cslib.BitString w // idx y = v.val}
    GoodH.card * (2 ^ w / N) ^ S.card ≤
      4 ^ S.card * (Finset.univ.filter fun p : Oracle (fillChainDAG N) w × ValidY =>
        p.1 ∈ GoodH ∧
        ∀ v : S, SolvableWithin A hN idx ⟨p.1, H_mix⟩ i r.val Δ' (p.2 v).val).card := by
  classical
  intro Δ' GoodH ValidY
  let SolvAll (H_fill : Oracle (fillChainDAG N) w) (Y : ValidY) : Prop :=
    ∀ v : S, SolvableWithin A hN idx ⟨H_fill, H_mix⟩ i r.val Δ' (Y v).val
  rw [card_filter_prod_fst GoodH SolvAll, Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun H_fill hHf => ?_
  have hfast := (Finset.mem_filter.mp hHf).2.2.2.2
  let e : {Y : ValidY // SolvAll H_fill Y} ≃ ∀ v : S, {y : Cslib.BitString w //
      idx y = v.val ∧ SolvableWithin A hN idx ⟨H_fill, H_mix⟩ i r.val Δ' y} :=
    ⟨fun ⟨Y, hY⟩ v => ⟨(Y v).val, (Y v).property, hY v⟩,
     fun f => ⟨fun v => ⟨(f v).val, (f v).property.1⟩, fun v => (f v).property.2⟩,
     fun _ => rfl, fun _ => rfl⟩
  have hprod : (Finset.univ.filter (SolvAll H_fill)).card = ∏ v : S,
      (Finset.univ.filter fun y : Cslib.BitString w =>
        idx y = v.val ∧ SolvableWithin A hN idx ⟨H_fill, H_mix⟩ i r.val Δ' y).card := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
    exact Finset.prod_congr rfl fun v _ => Fintype.card_subtype _
  rw [hprod, show (4 : ℕ) ^ S.card = ∏ _ : S, 4 by simp,
    show (2 ^ w / N) ^ S.card = ∏ _ : S, (2 ^ w / N) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun v _ => ?_
  simpa [FastAt, card_fiber_of_isUniformIndex hidx] using hfast v.property

/-- Fixed-witness-table compression bound for `GoodFillForS`: for any fixed separated set `S` and
bucket witness table `Y`, the number of fill oracles satisfying `GoodFillForS` and simultaneously
solvable for every `v ∈ S` on `Y v` is bounded via `combAdv` and `card_subset_exPostFacto_le`. -/
private theorem card_badCompressAt_fixedS_fixedY_le {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (A : ROMixParallelROAdversary N w) {q : ℕ}
    (hq : A.IsQueryBounded q) (r : Fin (A.rounds + 1)) (i : Fin N) (Δ L : ℕ)
    (H_mix : MixOracle N w) (S : Finset (Fin N)) (hS_sep : IsSeparated S Δ)
    (Y : ∀ v : S, {y : Cslib.BitString w // idx y = v.val}) :
    open Classical in
    let Δ' := min Δ (A.rounds - r.val)
    (Finset.univ.filter fun H_fill : Oracle (fillChainDAG N) w =>
        GoodFillForS A hN idx r i Δ L H_mix S H_fill ∧
        ∀ v : S, SolvableWithin A hN idx ⟨H_fill, H_mix⟩ i r.val Δ' (Y v).val).card *
        (2 ^ w) ^ S.card ≤
      2 ^ L * q * q ^ S.card * N ^ S.card *
        ((S.card * q + 1) ^ 2) ^ S.card * Fintype.card (Oracle (fillChainDAG N) w) := by
  classical
  set Δ' := min Δ (A.rounds - r.val)
  set t := S.card
  have hΔ'_le : r.val + Δ' ≤ A.rounds := by omega
  let KSet := Finset.powersetCard t (Finset.univ : Finset (Fin N))
  let Params := ShortBits L × Fin q × (S → Fin q) × KSet
  let adv (p : Params) := combAdv A q H_mix r p.1.val S Δ' hΔ'_le p.2.1 (fun v => (Y v).val) p.2.2.1
  let Hit (p : Params) := Finset.univ.filter fun H_fill =>
    (adv p).succeeds H_fill ∧ p.2.2.2.val ⊆ exPostFactoConfig (adv p) H_fill 0
  have hcover : (Finset.univ.filter fun H_fill => GoodFillForS A hN idx r i Δ L H_mix S H_fill ∧
      ∀ v : S, SolvableWithin A hN idx ⟨H_fill, H_mix⟩ i r.val Δ' (Y v).val) ⊆
      (Finset.univ : Finset Params).biUnion Hit := by
    intro H_fill hHf
    obtain ⟨⟨hlen_lt, hno_b, ⟨j_inj, hj_1, hj_2, hj_mem⟩, _⟩, hsolv⟩ := (Finset.mem_filter.mp hHf).2
    let q_i := romixMixQuery hN idx ⟨H_fill, H_mix⟩ i.castSucc
    obtain ⟨m0, hm0_len, _, hm0_get, hm0_prev⟩ := exists_first_findIdx
      (romixWindowQueries A ⟨H_fill, H_mix⟩ r.val (r.val + Δ')) (Sum.inr q_i)
      ((mem_romixWindowQueries_iff A ⟨H_fill, H_mix⟩ _).mpr ⟨j_inj, hj_1, hj_2, hj_mem⟩)
    let m_inj : Fin q := ⟨m0, lt_of_lt_of_le hm0_len
      ((length_romixWindowQueries_le A ⟨H_fill, H_mix⟩ _ _).trans (hq ⟨H_fill, H_mix⟩))⟩
    have hout_ex : ∀ v : S, ∃ o : Fin q,
        (romixWindowQueries A (patchedOracle hN idx ⟨H_fill, H_mix⟩ i (Y v).val) r.val
          (r.val + Δ'))[o.val]? =
          some (Sum.inr (i.succ, (Y v).val + romixFillLabel H_fill v.val)) := fun v => by
      obtain ⟨j_out, hj_ge, hj_out, hmem_out⟩ := hsolv v
      rw [(Y v).property] at hmem_out
      obtain ⟨idx_o, hidx_o, hget_o⟩ := List.getElem_of_mem
        ((mem_romixWindowQueries_iff _ _ _).mpr ⟨j_out, hj_ge, hj_out, hmem_out⟩)
      exact ⟨⟨idx_o,
          lt_of_lt_of_le hidx_o ((length_romixWindowQueries_le _ _ _ _).trans (hq _))⟩,
        by rw [List.getElem?_eq_getElem hidx_o, hget_o]⟩
    choose outIdx houtIdx using hout_ex
    let C := combAdv A q H_mix r (A.stateAt ⟨H_fill, H_mix⟩ r) S Δ' hΔ'_le m_inj
      (fun v => (Y v).val) outIdx
    have hsuc : C.succeeds H_fill :=
      combAdv_succeeds_of_allGood hN idx A hq ⟨H_fill, H_mix⟩ i r S Δ' hΔ'_le m_inj
        (fun v => (Y v).val) outIdx hno_b
        ⟨by rw [List.getElem?_eq_getElem hm0_len, hm0_get], hm0_prev⟩ houtIdx
    obtain ⟨K, hKcard, hKsub⟩ := exists_initial_pebbles_of_separated hS_sep C
      (by dsimp only [C, combAdv, Δ']; exact Nat.min_le_left _ _) H_fill
    exact Finset.mem_biUnion.mpr
      ⟨(⟨A.stateAt ⟨H_fill, H_mix⟩ r, hlen_lt⟩, m_inj, outIdx,
        ⟨K, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hKcard⟩⟩),
        Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsuc, hKsub⟩⟩
  have hPcard : Fintype.card Params ≤ 2 ^ L * q * q ^ t * N ^ t := by
    simp only [Params, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe, t]
    have hKle : KSet.card ≤ N ^ S.card := card_powersetCard_fin_le
    have hsb : Fintype.card (ShortBits L) ≤ 2 ^ L := card_shortBits_le L
    exact (Nat.mul_le_mul hsb (Nat.mul_le_mul_left q (Nat.mul_le_mul_left _ hKle))).trans_eq
      (by ring)
  calc (Finset.univ.filter fun H_fill => GoodFillForS A hN idx r i Δ L H_mix S H_fill ∧
        ∀ v : S, SolvableWithin A hN idx ⟨H_fill, H_mix⟩ i r.val Δ' (Y v).val).card * (2 ^ w) ^ t
      ≤ (∑ p : Params, (Hit p).card) * (2 ^ w) ^ t :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ = ∑ p : Params, (Hit p).card * (2 ^ w) ^ t := Finset.sum_mul _ _ _
    _ ≤ ∑ _ : Params, ((t * q + 1) ^ 2) ^ t * Fintype.card (Oracle (fillChainDAG N) w) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hqb := combAdv_isQueryBounded A q H_mix r p.1.val S Δ' hΔ'_le p.2.1
          (fun v => (Y v).val) p.2.2.1
        have hcs := card_subset_exPostFacto_le (adv p) hqb (0 : Fin ((adv p).rounds + 1))
          p.2.2.2.val
        rw [(Finset.mem_powersetCard.mp p.2.2.2.property).2] at hcs
        have h0 : 2 ^ (adv p).stateLen 0 = 1 := rfl
        rw [h0, one_mul] at hcs
        exact hcs
    _ ≤ 2 ^ L * q * q ^ t * N ^ t * ((t * q + 1) ^ 2) ^ t *
          Fintype.card (Oracle (fillChainDAG N) w) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hPcard)

/-- Fixed-`H_mix`, fixed-separated-set multi-copy compression bound for `GoodFillForS`. -/
private theorem card_badCompressAt_fixedS_le {N w : ℕ} (hN : 1 ≤ N)
    {idx : Cslib.BitString w → Fin N} (hidx : IsUniformIndex idx)
    (A : ROMixParallelROAdversary N w) {q : ℕ} (hq : A.IsQueryBounded q)
    (r : Fin (A.rounds + 1)) (i : Fin N) (Δ L : ℕ) (H_mix : MixOracle N w)
    (S : Finset (Fin N)) (hS_sep : IsSeparated S Δ) :
    open Classical in
    (Finset.univ.filter (GoodFillForS A hN idx r i Δ L H_mix S)).card * (2 ^ w) ^ S.card ≤
      4 ^ S.card * (2 ^ L * q * q ^ S.card * N ^ S.card *
        ((S.card * q + 1) ^ 2) ^ S.card * Fintype.card (Oracle (fillChainDAG N) w)) := by
  classical
  set Δ' := min Δ (A.rounds - r.val)
  set t := S.card
  let GoodH := Finset.univ.filter (GoodFillForS A hN idx r i Δ L H_mix S)
  let ValidY := ∀ v : S, {y : Cslib.BitString w // idx y = v.val}
  let SolvAll (H_fill : Oracle (fillChainDAG N) w) (Y : ValidY) : Prop :=
    ∀ v : S, SolvableWithin A hN idx ⟨H_fill, H_mix⟩ i r.val Δ' (Y v).val
  let Pairs := Finset.univ.filter fun p : Oracle (fillChainDAG N) w × ValidY =>
    p.1 ∈ GoodH ∧ SolvAll p.1 p.2
  have hM_pos : 0 < 2 ^ w / N := by
    have hmul : N * (2 ^ w / N) = 2 ^ w := Nat.mul_div_cancel' ⟨_, (hidx ⟨0, by omega⟩).symm⟩
    have hpow : 0 < 2 ^ w := Nat.two_pow_pos w
    nlinarith
  have hVY_card : Fintype.card ValidY = (2 ^ w / N) ^ t := by
    rw [Fintype.card_pi]
    simp [Fintype.card_subtype, card_fiber_of_isUniformIndex hidx, t]
  have hlow : GoodH.card * (2 ^ w / N) ^ t ≤ 4 ^ t * Pairs.card :=
    card_goodFillForS_pairs_ge hN hidx A r i Δ L H_mix S
  have hup : Pairs.card * (2 ^ w) ^ t ≤
      (2 ^ w / N) ^ t * (2 ^ L * q * q ^ t * N ^ t * ((t * q + 1) ^ 2) ^ t *
        Fintype.card (Oracle (fillChainDAG N) w)) := by
    rw [show Pairs.card = ∑ Y : ValidY, (Finset.univ.filter fun H_fill =>
        H_fill ∈ GoodH ∧ SolvAll H_fill Y).card from
        card_filter_prod_snd (fun H_fill Y => H_fill ∈ GoodH ∧ SolvAll H_fill Y),
      Finset.sum_mul, ← hVY_card, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun Y _ => ?_
    simpa [GoodH, SolvAll] using
      card_badCompressAt_fixedS_fixedY_le hN idx A hq r i Δ L H_mix S hS_sep Y
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hM_pos t)
  calc GoodH.card * (2 ^ w) ^ t * (2 ^ w / N) ^ t
      = (GoodH.card * (2 ^ w / N) ^ t) * (2 ^ w) ^ t := by ring
    _ ≤ (4 ^ t * Pairs.card) * (2 ^ w) ^ t := Nat.mul_le_mul_right _ hlow
    _ = 4 ^ t * (Pairs.card * (2 ^ w) ^ t) := by ring
    _ ≤ 4 ^ t * ((2 ^ w / N) ^ t * (2 ^ L * q * q ^ t * N ^ t *
          ((t * q + 1) ^ 2) ^ t * Fintype.card (Oracle (fillChainDAG N) w))) :=
            Nat.mul_le_mul_left _ hup
    _ = 4 ^ t * (2 ^ L * q * q ^ t * N ^ t * ((t * q + 1) ^ 2) ^ t *
          Fintype.card (Oracle (fillChainDAG N) w)) * (2 ^ w / N) ^ t := by ring

/-- Fixed-`H_mix` union bound over all `(Δ + 1)`-separated subsets `S` of size `t`. -/
private theorem card_badCompressAt_fixedMix_le {N w : ℕ} (hN : 1 ≤ N)
    {idx : Cslib.BitString w → Fin N} (hidx : IsUniformIndex idx)
    (A : ROMixParallelROAdversary N w) {q : ℕ} (hq : A.IsQueryBounded q)
    (r : Fin (A.rounds + 1)) (i : Fin N) (Δ L t : ℕ) (H_mix : MixOracle N w) :
    open Classical in
    (Finset.univ.filter fun H_fill : Oracle (fillChainDAG N) w =>
        BadCompressAtSize A hN idx r i Δ L t ⟨H_fill, H_mix⟩).card * (2 ^ w) ^ t ≤
      2 ^ L * q * (4 * N ^ 2 * q * (t * q + 1) ^ 2) ^ t *
        Fintype.card (Oracle (fillChainDAG N) w) := by
  classical
  let SepS := (Finset.powersetCard t (Finset.univ : Finset (Fin N))).filter (IsSeparated · Δ)
  have hsub_S : (Finset.univ.filter fun H_fill : Oracle (fillChainDAG N) w =>
      BadCompressAtSize A hN idx r i Δ L t ⟨H_fill, H_mix⟩) ⊆
      SepS.biUnion fun S => Finset.univ.filter (GoodFillForS A hN idx r i Δ L H_mix S) := by
    intro H_fill hH
    obtain ⟨hlen, h1, h2, S, hcard, hsep, hfast⟩ := (Finset.mem_filter.mp hH).2
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, hsep⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlen, h1, h2, hfast⟩⟩
  have hSep_le : SepS.card ≤ N ^ t :=
    (Finset.card_filter_le _ _).trans card_powersetCard_fin_le
  calc (Finset.univ.filter fun H_fill : Oracle (fillChainDAG N) w =>
          BadCompressAtSize A hN idx r i Δ L t ⟨H_fill, H_mix⟩).card * (2 ^ w) ^ t
      ≤ (∑ S ∈ SepS, (Finset.univ.filter (GoodFillForS A hN idx r i Δ L H_mix S)).card) *
            (2 ^ w) ^ t :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub_S).trans Finset.card_biUnion_le)
    _ = ∑ S ∈ SepS, (Finset.univ.filter (GoodFillForS A hN idx r i Δ L H_mix S)).card *
          (2 ^ w) ^ t := Finset.sum_mul _ _ _
    _ ≤ ∑ _ ∈ SepS, 4 ^ t * (2 ^ L * q * q ^ t * N ^ t * ((t * q + 1) ^ 2) ^ t *
          Fintype.card (Oracle (fillChainDAG N) w)) :=
          Finset.sum_le_sum fun S hS => by
            have hcard : S.card = t := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
            simpa [hcard] using card_badCompressAt_fixedS_le hN hidx A hq r i Δ L H_mix S
              (Finset.mem_filter.mp hS).2
    _ ≤ N ^ t * (4 ^ t * (2 ^ L * q * q ^ t * N ^ t * ((t * q + 1) ^ 2) ^ t *
          Fintype.card (Oracle (fillChainDAG N) w))) := by
          rw [Finset.sum_const, smul_eq_mul]; gcongr
    _ = 2 ^ L * q * (4 * N ^ 2 * q * (t * q + 1) ^ 2) ^ t *
          Fintype.card (Oracle (fillChainDAG N) w) := by
          have hpow : (4 * N ^ 2 * q * (t * q + 1) ^ 2) ^ t =
              4 ^ t * (N ^ t * N ^ t) * q ^ t * ((t * q + 1) ^ 2) ^ t := by
            simp only [mul_pow, pow_two]
          rw [hpow]; ring

/-- Total cardinality bound on `BadCompressAtSize A hN idx r i Δ L t` obtained by averaging
`card_badCompressAt_fixedMix_le` over all mixing oracles `H_mix`. -/
private theorem card_badCompressAt_le {N w : ℕ} (hN : 1 ≤ N)
    {idx : Cslib.BitString w → Fin N} (hidx : IsUniformIndex idx)
    (A : ROMixParallelROAdversary N w) {q : ℕ} (hq : A.IsQueryBounded q)
    (r : Fin (A.rounds + 1)) (i : Fin N) (Δ L t : ℕ) :
    open Classical in
    (Finset.univ.filter (BadCompressAtSize A hN idx r i Δ L t)).card * (2 ^ w) ^ t ≤
      2 ^ L * q * (4 * N ^ 2 * q * (t * q + 1) ^ 2) ^ t *
        Fintype.card (ROMixOracle N w) := by
  classical
  let e := ROMixOracle.equivProd N w
  have hsum : (Finset.univ.filter (BadCompressAtSize A hN idx r i Δ L t)).card =
      ∑ H_mix : MixOracle N w, (Finset.univ.filter fun H_fill : Oracle (fillChainDAG N) w =>
        BadCompressAtSize A hN idx r i Δ L t ⟨H_fill, H_mix⟩).card := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr ((Equiv.subtypeEquiv e fun _ => by rfl) :
        {H : ROMixOracle N w // BadCompressAtSize A hN idx r i Δ L t H} ≃
        {p : Oracle (fillChainDAG N) w × MixOracle N w //
          BadCompressAtSize A hN idx r i Δ L t ⟨p.1, p.2⟩}),
      Fintype.card_subtype]
    exact card_filter_prod_snd
      (fun H_fill H_mix => BadCompressAtSize A hN idx r i Δ L t ⟨H_fill, H_mix⟩)
  have hOcard : Fintype.card (ROMixOracle N w) =
      Fintype.card (MixOracle N w) * Fintype.card (Oracle (fillChainDAG N) w) := by
    rw [Fintype.card_congr e, Fintype.card_prod, mul_comm]
  rw [hsum, Finset.sum_mul, hOcard]
  calc ∑ H_mix : MixOracle N w, (Finset.univ.filter fun H_fill : Oracle (fillChainDAG N) w =>
          BadCompressAtSize A hN idx r i Δ L t ⟨H_fill, H_mix⟩).card * (2 ^ w) ^ t
      ≤ ∑ _ : MixOracle N w, 2 ^ L * q * (4 * N ^ 2 * q * (t * q + 1) ^ 2) ^ t *
          Fintype.card (Oracle (fillChainDAG N) w) :=
        Finset.sum_le_sum fun H_mix _ =>
          card_badCompressAt_fixedMix_le hN hidx A hq r i Δ L t H_mix
    _ = 2 ^ L * q * (4 * N ^ 2 * q * (t * q + 1) ^ 2) ^ t *
          (Fintype.card (MixOracle N w) * Fintype.card (Oracle (fillChainDAG N) w)) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring

private theorem sum_Icc_quarter_pow_le (N : ℕ) :
    ∑ t ∈ Finset.Icc 2 N, ((1 / 4 : ℝ)) ^ (t - 1) ≤ 1 / 2 := by
  have hrange : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, ((1 / 4 : ℝ)) ^ (k + 1) = (1 - ((1 / 4 : ℝ)) ^ m) / 3 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [show Finset.Icc 2 N = Finset.Ico 2 (N + 1) from rfl, Finset.sum_Ico_eq_sum_range]
  simp only [show ∀ x, 2 + x - 1 = x + 1 from fun _ => by omega, hrange]
  have hnn : (0 : ℝ) ≤ ((1 / 4 : ℝ)) ^ (N + 1 - 2) := by positivity
  linarith

/-- Shared `ℝ` probability bound from `card_badCompressAt_le` for a fixed size `t` and positive
slack factor `M`. -/
private theorem prob_badCompressAtSize_le_of_mul_le {N w : ℕ} (hN : 1 ≤ N)
    {idx : Cslib.BitString w → Fin N} (hidx : IsUniformIndex idx)
    (A : ROMixParallelROAdversary N w) {q b h r_sec : ℕ} (hq : A.IsQueryBounded q)
    (hw : h + r_sec + b ≤ w) (r : Fin (A.rounds + 1)) (i : Fin N) (Δ t M : ℕ) (hM : 0 < M)
    (hstep : M * 2 ^ r_sec * (4 * N ^ 2 * q * (t * q + 1) ^ 2) ^ t ≤ (2 ^ b * 2 ^ r_sec) ^ t) :
    open Classical in
    ((Finset.univ.filter (BadCompressAtSize A hN idx r i Δ (t * h) t)).card : ℝ) /
        (Fintype.card (ROMixOracle N w) : ℝ) ≤
      (q : ℝ) / ((M : ℝ) * (2 : ℝ) ^ r_sec) := by
  classical
  have hpoww : 2 ^ (t * h) * (2 ^ b * 2 ^ r_sec) ^ t ≤ (2 ^ w) ^ t := by
    rw [← pow_add, ← pow_mul, ← pow_add,
      show t * h + (b + r_sec) * t = (h + r_sec + b) * t by ring, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hw) t
  have hnat : (Finset.univ.filter (BadCompressAtSize A hN idx r i Δ (t * h) t)).card *
      (M * 2 ^ r_sec) ≤ q * Fintype.card (ROMixOracle N w) := by
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < (2 ^ w) ^ t)
    calc (Finset.univ.filter (BadCompressAtSize A hN idx r i Δ (t * h) t)).card *
            (M * 2 ^ r_sec) * (2 ^ w) ^ t
        = (Finset.univ.filter (BadCompressAtSize A hN idx r i Δ (t * h) t)).card *
            (2 ^ w) ^ t * (M * 2 ^ r_sec) := by ring
      _ ≤ 2 ^ (t * h) * q * (4 * N ^ 2 * q * (t * q + 1) ^ 2) ^ t *
            Fintype.card (ROMixOracle N w) * (M * 2 ^ r_sec) :=
          Nat.mul_le_mul_right _ (card_badCompressAt_le hN hidx A hq r i Δ (t * h) t)
      _ = q * Fintype.card (ROMixOracle N w) *
            (2 ^ (t * h) * (M * 2 ^ r_sec * (4 * N ^ 2 * q * (t * q + 1) ^ 2) ^ t)) := by ring
      _ ≤ q * Fintype.card (ROMixOracle N w) * (2 ^ w) ^ t :=
          Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hstep).trans hpoww)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)]
  exact_mod_cast hnat

/-- Arithmetic slack bound for the `2 ≤ t ≤ N` compression terms in `prob_badCompressAt_le`. -/
private theorem badCompress_mul_le_ge_two {N q b r_sec t : ℕ}
    (hq1 : 1 ≤ q) (hlt : q < 2 ^ r_sec) (ht1 : 2 ≤ t) (ht2 : t ≤ N)
    (hb : 4 * N ^ 2 * (q + 1) * (N * q + 1) ^ 2 ≤ 2 ^ b) :
    4 ^ (t - 1) * 2 ^ r_sec * (4 * N ^ 2 * q * (t * q + 1) ^ 2) ^ t ≤
      (2 ^ b * 2 ^ r_sec) ^ t := by
  have ht_add : t - 1 + 1 = t := by omega
  have hsq : (t * q + 1) ^ 2 ≤ (N * q + 1) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
  by_cases hr2 : 2 ≤ r_sec
  · have h4 : 2 ^ 2 ≤ 2 ^ r_sec := Nat.pow_le_pow_right (by decide) hr2
    have h1 : 4 ^ (t - 1) * 2 ^ r_sec ≤ (2 ^ r_sec) ^ t := by
      rw [← ht_add, pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h4 _)
    have h2 : 4 * N ^ 2 * q * (t * q + 1) ^ 2 ≤ 2 ^ b :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ q)) hsq).trans hb
    exact (Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 t)).trans_eq (by rw [mul_pow, mul_comm])
  · obtain ⟨rfl, rfl⟩ : r_sec = 1 ∧ q = 1 := by
      rcases (by omega : r_sec = 0 ∨ r_sec = 1) with rfl | rfl <;> omega
    have hb2 : 2 * (4 * N ^ 2 * 1 * (t * 1 + 1) ^ 2) ≤ 2 ^ b := by nlinarith
    have h4t : 4 ^ (t - 1) * 2 ^ 1 ≤ (2 * 2 ^ 1) ^ t := by
      rw [← ht_add, pow_succ]
      exact Nat.mul_le_mul_left _ (by decide)
    have hmul : 4 ^ (t - 1) * 2 ^ 1 * (4 * N ^ 2 * 1 * (t * 1 + 1) ^ 2) ^ t ≤
        (2 * (4 * N ^ 2 * 1 * (t * 1 + 1) ^ 2) * 2 ^ 1) ^ t :=
      (Nat.mul_le_mul_right _ h4t).trans_eq (by rw [← mul_pow, mul_right_comm])
    exact hmul.trans (by gcongr)

/-- Probability bound on `BadCompressAt A hN idx h r i Δ`: at most `q / 2 ^ r_sec`. -/
theorem prob_badCompressAt_le {N w : ℕ} (hN : 1 ≤ N)
    {idx : Cslib.BitString w → Fin N} (hidx : IsUniformIndex idx)
    (A : ROMixParallelROAdversary N w) {q b h r_sec : ℕ} (hh : 1 ≤ h) (hq : A.IsQueryBounded q)
    (hb : 4 * N ^ 2 * (q + 1) * (N * q + 1) ^ 2 ≤ 2 ^ b) (hw : h + r_sec + b ≤ w)
    (r : Fin (A.rounds + 1)) (i : Fin N) (Δ : ℕ) :
    open Classical in
    ((Finset.univ.filter (BadCompressAt A hN idx h r i Δ)).card : ℝ) /
        (Fintype.card (ROMixOracle N w) : ℝ) ≤
      (q : ℝ) / (2 : ℝ) ^ r_sec := by
  classical
  by_cases hq0 : q = 0
  · subst hq0
    have hempty : Finset.univ.filter (BadCompressAt A hN idx h r i Δ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro H _ ⟨-, ⟨j, -, -, hmem⟩, -⟩
      have hle := (Finset.single_le_sum (f := fun j' : Fin A.rounds => (A.queryBatch H j').length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (hq H)
      have hpos : 0 < (A.queryBatch H j).length := List.length_pos_of_mem hmem
      omega
    simp [hempty]
  by_cases hbig : 2 ^ r_sec ≤ q
  · exact ((div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
      (by exact_mod_cast Finset.card_le_univ _)).trans
      ((one_le_div (by positivity)).mpr (by exact_mod_cast hbig))
  let Ev (t : ℕ) := Finset.univ.filter (BadCompressAtSize A hN idx r i Δ (t * h) t)
  have hsub : Finset.univ.filter (BadCompressAt A hN idx h r i Δ) ⊆
      (Finset.Icc 1 N).biUnion Ev := fun H hH => by
    obtain ⟨h1, h2, S, hcard, hsep, hfast⟩ := (Finset.mem_filter.mp hH).2
    let t := (A.stateAt H r).length / h + 1
    have ht_le : t ≤ N :=
      hcard.symm.trans_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin N))
    have hlt_th : (A.stateAt H r).length < t * h := by
      simpa [t, add_mul] using Nat.lt_div_mul_add (a := (A.stateAt H r).length) (by omega)
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, ht_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_th, h1, h2, S, hcard, hsep, hfast⟩⟩
  have hdiv_sum : ((Finset.univ.filter (BadCompressAt A hN idx h r i Δ)).card : ℝ) /
      (Fintype.card (ROMixOracle N w) : ℝ) ≤
      ((Ev 1).card : ℝ) / (Fintype.card (ROMixOracle N w) : ℝ) +
      ∑ t ∈ Finset.Icc 2 N, ((Ev t).card : ℝ) / (Fintype.card (ROMixOracle N w) : ℝ) := by
    rw [← Finset.sum_div, ← add_div]
    gcongr
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    rw [Finset.Icc_eq_cons_Ioc hN, Finset.sum_cons] at h1
    exact_mod_cast h1
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have h1 := prob_badCompressAtSize_le_of_mul_le (le_refl 1) hidx A hq hw r i Δ 1 1 (by decide)
      (by
        have h1b : 4 * 1 ^ 2 * q * (1 * q + 1) ^ 2 ≤ 2 ^ b := by nlinarith
        simpa only [pow_one, one_mul, mul_comm (2 ^ r_sec)] using
          Nat.mul_le_mul_right (2 ^ r_sec) h1b)
    simp only [show Finset.Icc 2 1 = ∅ by decide, Finset.sum_empty, add_zero] at hdiv_sum
    simpa [Ev] using hdiv_sum.trans h1
  · have h2q : 2 * (4 * N ^ 2 * q * (1 * q + 1) ^ 2) ≤ 2 ^ b := by
      have h2 : 2 * q * (q + 1) ≤ (N * q + 1) ^ 2 :=
        (by nlinarith : 2 * q * (q + 1) ≤ (2 * q + 1) ^ 2).trans
          (Nat.pow_le_pow_left (by nlinarith : 2 * q + 1 ≤ N * q + 1) 2)
      exact ((show 2 * (4 * N ^ 2 * q * (1 * q + 1) ^ 2) =
          4 * N ^ 2 * (q + 1) * (2 * q * (q + 1)) by ring).le.trans
        (Nat.mul_le_mul_left _ h2)).trans hb
    have hdiv1 : ((Ev 1).card : ℝ) / (Fintype.card (ROMixOracle N w) : ℝ) ≤
        ((q : ℝ) / (2 : ℝ) ^ r_sec) * (1 / 2) := by
      simpa [Ev, div_eq_mul_inv, one_div, mul_assoc, mul_comm, mul_left_comm] using
        prob_badCompressAtSize_le_of_mul_le hN hidx A hq hw r i Δ 1 2 (by decide)
          (by simpa [pow_one, mul_right_comm] using Nat.mul_le_mul_right (2 ^ r_sec) h2q)
    have hdiv2 : ∑ t ∈ Finset.Icc 2 N,
        ((Ev t).card : ℝ) / (Fintype.card (ROMixOracle N w) : ℝ) ≤
        ((q : ℝ) / (2 : ℝ) ^ r_sec) * (1 / 2) := by
      refine (Finset.sum_le_sum fun t ht => ?_).trans ((Finset.mul_sum _ _ _).symm.le.trans
        (mul_le_mul_of_nonneg_left (sum_Icc_quarter_pow_le N) (by positivity)))
      simpa [Ev, div_eq_mul_inv, one_div, inv_pow, mul_assoc, mul_comm, mul_left_comm] using
        prob_badCompressAtSize_le_of_mul_le hN hidx A hq hw r i Δ t (4 ^ (t - 1))
          (by positivity) (badCompress_mul_le_ge_two (by omega) (not_le.mp hbig)
            (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2 hb)
    linarith

end LockstepCompression

end Cslib.Crypto.Protocols.Scrypt
