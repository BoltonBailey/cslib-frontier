/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Model
public import CslibFrontier.Algorithms.ThreeSum.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Bounds
import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.SortSearch
import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Staircase
import CslibFrontier.Foundations.Data.Fin.CardFilter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Deterministic 4-Linear Decision Trees for Real and Integer 3SUM

This module constructs deterministic 4-linear decision trees solving 3-set Real 3SUM
(`realThreeSetSum4Linear`) and distinct-position Real and unrestricted-integer 3SUM
(`realThreeSum4Linear`) in at most `24 * n ^ (3 / 2) * √(log₂ (n + 2))` ternary 4-linear queries
([GronlundPettie2018]).

## Main definitions

* `Cslib.Query.ThreeSum.HasThreeSetSum`, `Cslib.Query.ThreeSum.concat3`: 3-set 3SUM predicate and
  3-array vector packing `Fin (3 * n) → G`.
* `Cslib.Query.ThreeSum.realThreeSetSum4Linear`: deterministic 4-linear decision tree for 3-set
  Real 3SUM.
* `Cslib.Query.ThreeSum.HasDistinctThreeSum`: distinct-position 3SUM predicate on `Fin n → G`.
* `Cslib.Query.ThreeSum.realThreeSum4Linear`: deterministic 4-linear decision tree for
  distinct-position Real and unrestricted-integer 3SUM.

## Main results

* `Cslib.Query.ThreeSum.eval_realThreeSetSum4Linear`,
  `Cslib.Query.ThreeSum.countQueries_realThreeSetSum4Linear_le`: correctness and
  `≤ 24 n^{3/2} √(log₂ (n + 2))` query bound for 3-set 3SUM.
* `Cslib.Query.ThreeSum.hasSolution_iff_hasDistinctThreeSum_real`: equivalence between
  `Cslib.Algorithms.ThreeSum.HasSolution` on `ℤ` and `HasDistinctThreeSum` on `ℝ`.
* `Cslib.Query.ThreeSum.eval_realThreeSum4Linear`,
  `Cslib.Query.ThreeSum.eval_realThreeSum4Linear_int`,
  `Cslib.Query.ThreeSum.countQueries_realThreeSum4Linear_le`: correctness and
  `≤ 24 n^{3/2} √(log₂ (n + 2))` query bound for distinct-position Real and integer 3SUM.

## Implementation notes

Distinct-position 3SUM compresses equal-value runs in linear queries (`compressRuns`) to separate
the three solution patterns: (1) three zeros (`hasThree`), (2) a duplicated value plus its negated
double (`checkDupRuns`), and (3) three strictly distinct values (handled by `gpThreeWaySearch` in
`strictMode = true`). Run-compression invariants are bundled in the `Prop` structures `RunInv`,
`ValueRunValid`, and `CompressedRunsSpec`.

## References

* [Allan Grønlund and Seth Pettie,
  *Threesomes, degenerates, and love triangles*][GronlundPettie2018].
-/

public section

namespace Cslib.Query.ThreeSum

section ThreeSetSum

/-- Three-set 3SUM predicate: there exist `i, j, k : Fin n` with `A i + B j + C k = 0`. -/
@[expose] def HasThreeSetSum {n : ℕ} {G : Type*} [AddCommMonoid G] (A B C : Fin n → G) : Prop :=
  ∃ i j k : Fin n, A i + B j + C k = 0

/-- Pack three arrays `A, B, C : Fin n → G` into a single vector `Fin (3 * n) → G`. -/
@[expose] def concat3 {n : ℕ} {G : Type*} (A B C : Fin n → G) (idx : Fin (3 * n)) : G :=
  if h1 : idx.val < n then
    A ⟨idx.val, h1⟩
  else if h2 : idx.val < 2 * n then
    B ⟨idx.val - n, by omega⟩
  else
    C ⟨idx.val - 2 * n, by omega⟩

namespace Concat3

/-- Coordinate index of `A i` inside `Fin (3 * n)`. -/
@[expose] def idxA {n : ℕ} (i : Fin n) : Fin (3 * n) := ⟨i.val, by omega⟩

/-- Coordinate index of `B j` inside `Fin (3 * n)`. -/
@[expose] def idxB {n : ℕ} (j : Fin n) : Fin (3 * n) := ⟨n + j.val, by omega⟩

/-- Coordinate index of `C k` inside `Fin (3 * n)`. -/
@[expose] def idxC {n : ℕ} (k : Fin n) : Fin (3 * n) := ⟨2 * n + k.val, by omega⟩

/-- Evaluating `concat3 A B C` at `idxA i` yields `A i`. -/
@[simp] lemma apply_idxA {n : ℕ} {G : Type*} (A B C : Fin n → G) (i : Fin n) :
    concat3 A B C (idxA i) = A i := by
  unfold concat3 idxA
  simp only [i.isLt, ↓reduceDIte, Fin.eta]

/-- Evaluating `concat3 A B C` at `idxB j` yields `B j`. -/
@[simp] lemma apply_idxB {n : ℕ} {G : Type*} (A B C : Fin n → G) (j : Fin n) :
    concat3 A B C (idxB j) = B j := by
  simp only [concat3, idxB, show ¬ (n + j.val < n) by omega, show n + j.val < 2 * n by omega,
    ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

/-- Evaluating `concat3 A B C` at `idxC k` yields `C k`. -/
@[simp] lemma apply_idxC {n : ℕ} {G : Type*} (A B C : Fin n → G) (k : Fin n) :
    concat3 A B C (idxC k) = C k := by
  simp only [concat3, idxC, show ¬ (2 * n + k.val < n) by omega,
    show ¬ (2 * n + k.val < 2 * n) by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

/-- Any coordinate query in the first two blocks of `Fin (3 * n)` vanishes outside them. -/
lemma coord_supp {n : ℕ} {idx j : Fin (3 * n)} (hidx : idx.val < 2 * n)
    (hj : j ∉ Finset.univ.filter fun t : Fin (3 * n) => t.val < 2 * n) :
    (LinearQuery.coord idx).weights j = 0 :=
  ite_eq_right (c := j = idx) fun heq => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq ▸ hidx⟩)

end Concat3

/-- Deterministic 4-linear decision tree for 3-set Real 3SUM on `concat3 A B C`. -/
noncomputable def realThreeSetSum4Linear (n : ℕ) : FreeM (LinearSignQuery (3 * n) 4) Bool :=
  if hn : 0 < n then do
    let fA : Fin n → LinearQuery (3 * n) 1 := fun i => LinearQuery.coord (Concat3.idxA i)
    let fB : Fin n → LinearQuery (3 * n) 1 := fun j => LinearQuery.coord (Concat3.idxB j)
    let fC : Fin n → LinearQuery (3 * n) 1 := fun k => LinearQuery.coord (Concat3.idxC k)
    let ordA ← weakenLinear (by decide : 1 + 1 ≤ 4) (sortIndicesByLinear fA)
    let ordB ← weakenLinear (by decide : 1 + 1 ≤ 4) (sortIndicesByLinear fB)
    if hlen : ordA.length = n ∧ ordB.length = n then
      let U : Fin n → LinearQuery (3 * n) 1 := fun i => fA (ordA[i.val]'(by omega))
      let V : Fin n → LinearQuery (3 * n) 1 := fun j => fB (ordB[j.val]'(by omega))
      let s := gpBlockSize n
      have hs : 1 ≤ s := le_min hn (le_max_left 1 _)
      gpThreeWaySearch (r := 1) le_rfl hn U V fC s hs false (fun _ _ _ => true)
    else
      pure false
  else
    pure false

private lemma realThreeSetSum4Linear_pos_spec {n : ℕ} (hn : 0 < n) (A B C : Fin n → ℝ) :
    ((realThreeSetSum4Linear n).eval (honestLinearOracle (concat3 A B C)) = true ↔
      HasThreeSetSum A B C) ∧
    (realThreeSetSum4Linear n).countQueries (honestLinearOracle (concat3 A B C)) ≤
      2 * n * Nat.clog 2 n +
        4 * n * Nat.clog 2 (gpDiffCount n (gpBlockSize n) + 1) +
        2 * (gpDiffCount n (gpBlockSize n) - 1) +
        n * ((2 * gpGridSize n (gpBlockSize n) - 1) *
          (Nat.log 2 (gpBlockSize n * gpBlockSize n) + 2)) := by
  unfold realThreeSetSum4Linear
  simp only [hn, ↓reduceDIte, FreeM.eval_bind, FreeM.countQueries_bind, eval_weakenLinear,
    countQueries_weakenLinear]
  set x := concat3 A B C
  set fA : Fin n → LinearQuery (3 * n) 1 := fun i => LinearQuery.coord (Concat3.idxA i)
  set fB : Fin n → LinearQuery (3 * n) 1 := fun j => LinearQuery.coord (Concat3.idxB j)
  set fC : Fin n → LinearQuery (3 * n) 1 := fun k => LinearQuery.coord (Concat3.idxC k)
  obtain ⟨hA_pw, hA_perm⟩ := eval_sortIndicesByLinear fA x
  obtain ⟨hB_pw, hB_perm⟩ := eval_sortIndicesByLinear fB x
  set ordA := (sortIndicesByLinear fA).eval (honestLinearOracle x)
  set ordB := (sortIndicesByLinear fB).eval (honestLinearOracle x)
  have hlen : ordA.length = n ∧ ordB.length = n :=
    ⟨hA_perm.length_eq.trans List.length_finRange, hB_perm.length_eq.trans List.length_finRange⟩
  rw [dite_eq_left hlen]
  set U : Fin n → LinearQuery (3 * n) 1 := fun i => fA (ordA[i.val]'(by omega))
  set V : Fin n → LinearQuery (3 * n) 1 := fun j => fB (ordB[j.val]'(by omega))
  set S_UV : Finset (Fin (3 * n)) := Finset.univ.filter fun idx => idx.val < 2 * n
  obtain ⟨hgp_ev, hgp_q⟩ := gpThreeWaySearch_spec (r := 1) le_rfl hn U V fC S_UV
    (fun _ _ => Concat3.coord_supp (by simp only [Concat3.idxA]; omega))
    (fun _ _ => Concat3.coord_supp (by simp only [Concat3.idxB]; omega))
    (gpBlockSize n) (le_min hn (le_max_left 1 _)) false (fun _ _ _ => true) x
    (fun i j hij => getElem_le_of_pairwise_le hA_pw (by omega) (by omega) hij)
    (fun i j hij => getElem_le_of_pairwise_le hB_pw (by omega) (by omega) hij)
    (fun h => absurd h Bool.false_ne_true) (fun _ _ _ _ => rfl)
  refine ⟨hgp_ev.trans ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, j, k, _, hsum⟩
    refine ⟨ordA[i.val]'(by omega), ordB[j.val]'(by omega), k, ?_⟩
    simpa only [U, V, fA, fB, fC, x, LinearQuery.eval_coord, Concat3.apply_idxA,
      Concat3.apply_idxB, Concat3.apply_idxC] using hsum
  · rintro ⟨i, j, k, hsum⟩
    obtain ⟨pi, hpi, rfl⟩ := List.mem_iff_getElem.mp (hA_perm.symm.subset (List.mem_finRange i))
    obtain ⟨pj, hpj, rfl⟩ := List.mem_iff_getElem.mp (hB_perm.symm.subset (List.mem_finRange j))
    refine ⟨⟨pi, by omega⟩, ⟨pj, by omega⟩, k, rfl, ?_⟩
    simpa only [U, V, fA, fB, fC, x, LinearQuery.eval_coord, Concat3.apply_idxA,
      Concat3.apply_idxB, Concat3.apply_idxC] using hsum
  · simp only [Bool.false_eq_true, ↓reduceIte, S_UV,
      Fin.card_filter_val_lt_of_le (by omega : 2 * n ≤ 3 * n)] at hgp_q
    have hqA := countQueries_sortIndicesByLinear_le fA x
    have hqB := countQueries_sortIndicesByLinear_le fB x
    unfold gpDiffCount gpGridSize
    nlinarith

/-- Correctness of the 4-linear decision tree for 3-set Real 3SUM. -/
theorem eval_realThreeSetSum4Linear (n : ℕ) (A B C : Fin n → ℝ) :
    (realThreeSetSum4Linear n).eval (honestLinearOracle (concat3 A B C)) = true ↔
      HasThreeSetSum A B C := by
  by_cases hn : 0 < n
  · exact (realThreeSetSum4Linear_pos_spec hn A B C).1
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    simp [realThreeSetSum4Linear, HasThreeSetSum]

/-- Subquadratic query bound for 4-linear 3-set Real 3SUM:
at most `24 * n ^ (3 / 2) * √(log₂ (n + 2))` ternary 4-linear queries for all `n`. -/
theorem countQueries_realThreeSetSum4Linear_le {n : ℕ} (A B C : Fin n → ℝ) :
    ((realThreeSetSum4Linear n).countQueries (honestLinearOracle (concat3 A B C)) : ℝ) ≤
      24 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  match n with
  | 0 => simp [realThreeSetSum4Linear, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  | 1 =>
    have hq := (realThreeSetSum4Linear_pos_spec (by omega : 0 < 1) A B C).2
    simp only [show Nat.clog 2 1 = 0 by decide, mul_zero, zero_add] at hq
    simpa only [Nat.cast_ofNat] using real_le_of_le_const_sqrt (c := 24)
      (nat_le_of_gp_one (by simp [gpGridSize, gpBlockSize_one]) hq)
  | n + 2 =>
    exact threeSum_real_bound_core (by omega) _ (realThreeSetSum4Linear_pos_spec (by omega) A B C).2

end ThreeSetSum

section DistinctThreeSum

/-- Distinct-position 3SUM over an arbitrary additive monoid `G`: there exist three pairwise
distinct indices `i, j, k : Fin n` with `x i + x j + x k = 0`. -/
@[expose] def HasDistinctThreeSum {n : ℕ} {G : Type*} [AddCommMonoid G] (x : Fin n → G) : Prop :=
  ∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ x i + x j + x k = 0

/-- Equivalence between `Cslib.Algorithms.ThreeSum.HasSolution` on `ℤ` and `HasDistinctThreeSum`
on `ℝ` via the embedding `ℤ ↪ ℝ`. -/
theorem hasSolution_iff_hasDistinctThreeSum_real {n : ℕ} (x : Fin n → ℤ) :
    Cslib.Algorithms.ThreeSum.HasSolution x ↔ HasDistinctThreeSum (fun i => (x i : ℝ)) := by
  unfold Cslib.Algorithms.ThreeSum.HasSolution HasDistinctThreeSum
  exact ⟨fun ⟨i, j, k, h1, h2, h3, hsum⟩ => ⟨i, j, k, h1, h2, h3,
      by simpa only [Int.cast_add, Int.cast_zero] using congrArg (Int.cast (R := ℝ)) hsum⟩,
    fun ⟨i, j, k, h1, h2, h3, hsum⟩ => ⟨i, j, k, h1, h2, h3,
      Int.cast_injective (α := ℝ) (by simpa only [Int.cast_add, Int.cast_zero] using hsum)⟩⟩

/-- A value run produced by run-length compression of a sorted index list. -/
private structure ValueRun (n : ℕ) where
  /-- Canonical index representing the value of this run. -/
  rep : Fin n
  /-- Optional second distinct index with the same value (when multiplicity `≥ 2`). -/
  dup : Option (Fin n)
  /-- `true` iff the run contains at least three distinct indices. -/
  hasThree : Bool
  deriving DecidableEq

/-- Push a new index `i` with the same value into an active `ValueRun`. -/
private def pushValueRun {n : ℕ} (cur : ValueRun n) (i : Fin n) : ValueRun n :=
  match cur.dup with
  | none => { cur with dup := some i }
  | some _ => { cur with hasThree := true }

/-- Helper loop for run-length compression on a sorted list of indices. -/
private def compressRunsAux {n : ℕ} (cur : ValueRun n) :
    List (Fin n) → FreeM (LinearSignQuery n 4) (List (ValueRun n))
  | [] => pure [cur]
  | i :: rest => do
    let ord ← LinearSignQuery.askM
      (((LinearQuery.coord cur.rep).sub (LinearQuery.coord i)).weaken (by decide : 1 + 1 ≤ 4))
    match ord with
    | .eq => compressRunsAux (pushValueRun cur i) rest
    | _ => do
      let tail ← compressRunsAux { rep := i, dup := none, hasThree := false } rest
      return cur :: tail

/-- Run-length compression of a sorted index list in at most `ord.length - 1` 2-linear queries. -/
private def compressRuns {n : ℕ} : List (Fin n) → FreeM (LinearSignQuery n 4) (List (ValueRun n))
  | [] => pure []
  | i :: rest => compressRunsAux { rep := i, dup := none, hasThree := false } rest

/-- Validity of a single compressed `ValueRun` relative to `x`. -/
private structure ValueRunValid {n : ℕ} {G : Type*} (x : Fin n → G) (r : ValueRun n) : Prop where
  /-- Any recorded duplicate witness is distinct from `r.rep` and shares its value. -/
  dup_spec : ∀ d, r.dup = some d → d ≠ r.rep ∧ x d = x r.rep
  /-- `hasThree = true` certifies three pairwise distinct indices sharing `x r.rep`. -/
  hasThree_spec : r.hasThree = true →
    ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      x a = x r.rep ∧ x b = x r.rep ∧ x c = x r.rep

/-- Correctness invariant for the run-length compression of an index list `S`. -/
private structure CompressedRunsSpec {n : ℕ} {G : Type*} [LinearOrder G] (x : Fin n → G)
    (S : List (Fin n)) (runs : List (ValueRun n)) : Prop where
  /-- Representative values strictly increase along `runs`. -/
  pairwise_lt : runs.Pairwise fun r₁ r₂ => x r₁.rep < x r₂.rep
  /-- Every run's multiplicity witnesses are sound. -/
  valid : ∀ r ∈ runs, ValueRunValid x r
  /-- Every index in `S` has its value represented in `runs`. -/
  covers : ∀ a ∈ S, ∃ r ∈ runs, x a = x r.rep
  /-- Every equal-valued pair of distinct indices in `S` has a run with `dup.isSome`. -/
  covers_dup : ∀ a b, a ∈ S → b ∈ S → a ≠ b → x a = x b →
    ∃ r ∈ runs, x a = x r.rep ∧ r.dup.isSome
  /-- Every equal-valued triple of distinct indices in `S` has a run with `hasThree = true`. -/
  covers_triple : ∀ a b c, a ∈ S → b ∈ S → c ∈ S → a ≠ b → b ≠ c → a ≠ c →
    x a = x b → x b = x c → ∃ r ∈ runs, x a = x r.rep ∧ r.hasThree = true

private lemma CompressedRunsSpec.of_subset {n : ℕ} {G : Type*} [LinearOrder G] {x : Fin n → G}
    {S₁ S₂ : List (Fin n)} {runs : List (ValueRun n)}
    (h : CompressedRunsSpec x S₁ runs) (hsub : ∀ a ∈ S₂, a ∈ S₁) :
    CompressedRunsSpec x S₂ runs where
  pairwise_lt := h.pairwise_lt
  valid := h.valid
  covers a ha := h.covers a (hsub a ha)
  covers_dup a b ha hb := h.covers_dup a b (hsub a ha) (hsub b hb)
  covers_triple a b c ha hb hc := h.covers_triple a b c (hsub a ha) (hsub b hb) (hsub c hc)

/-- Loop invariant for the active run `(cur, Scur)` inside `compressRunsAux`. -/
private structure RunInv {n : ℕ} {G : Type*} (x : Fin n → G) (cur : ValueRun n)
    (Scur : List (Fin n)) : Prop where
  nodup : Scur.Nodup
  rep_mem : cur.rep ∈ Scur
  val_eq : ∀ a ∈ Scur, x a = x cur.rep
  dup_spec : ∀ d, cur.dup = some d → d ∈ Scur ∧ d ≠ cur.rep
  dup_of_two : 2 ≤ Scur.length → cur.dup.isSome
  hasThree_iff : cur.hasThree = true ↔ 3 ≤ Scur.length

private lemma valueRun_valid_of_inv {n : ℕ} {G : Type*} (x : Fin n → G)
    {cur : ValueRun n} {Scur : List (Fin n)} (hinv : RunInv x cur Scur) :
    ValueRunValid x cur where
  dup_spec d hd := ⟨(hinv.dup_spec d hd).2, hinv.val_eq d (hinv.dup_spec d hd).1⟩
  hasThree_spec htr := by
    have hlen3 : 3 ≤ Scur.length := hinv.hasThree_iff.mp htr
    match Scur with
    | a :: b :: c :: _ =>
      have hnd := hinv.nodup
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      exact ⟨a, b, c, hnd.1.1, hnd.2.1.1, hnd.1.2.1,
        hinv.val_eq a (by simp), hinv.val_eq b (by simp), hinv.val_eq c (by simp)⟩
    | [] | [_] | [_, _] => simp at hlen3

private lemma two_le_length_of_mem_ne {α : Type*} {l : List α} {a b : α}
    (hnd : l.Nodup) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : 2 ≤ l.length := by
  classical
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.one_lt_card.mpr ⟨a, List.mem_toFinset.mpr ha, b, List.mem_toFinset.mpr hb, hab⟩

private lemma three_le_length_of_mem_ne {α : Type*} {l : List α} {a b c : α}
    (hnd : l.Nodup) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : 3 ≤ l.length := by
  classical
  rw [← List.toFinset_card_of_nodup hnd]
  have h3 : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  exact h3 ▸ Finset.card_le_card (by simp [Finset.insert_subset_iff, ha, hb, hc])

private lemma runInv_singleton {n : ℕ} {G : Type*} (x : Fin n → G) (i : Fin n) :
    RunInv x { rep := i, dup := none, hasThree := false } [i] where
  nodup := List.nodup_singleton i
  rep_mem := .head _
  val_eq _ ha := by rw [List.mem_singleton.mp ha]
  dup_spec _ hd := by cases hd
  dup_of_two h := by simp at h
  hasThree_iff := by simp

private lemma runInv_push_eq {n : ℕ} {G : Type*} (x : Fin n → G) {cur : ValueRun n}
    {Scur : List (Fin n)} {i : Fin n} (hinv : RunInv x cur Scur) (hi : i ∉ Scur)
    (heq : x cur.rep = x i) :
    (pushValueRun cur i).rep = cur.rep ∧ RunInv x (pushValueRun cur i) (i :: Scur) := by
  have hval : ∀ a ∈ i :: Scur, x a = x cur.rep := fun a ha =>
    (List.mem_cons.mp ha).elim (· ▸ heq.symm) (hinv.val_eq a)
  cases hcd : cur.dup with
  | none =>
    simp only [pushValueRun, hcd]
    refine ⟨trivial, List.nodup_cons.mpr ⟨hi, hinv.nodup⟩, .tail i hinv.rep_mem, hval,
      fun _ hd => Option.some.inj hd ▸ ⟨.head _, fun h => hi (h ▸ hinv.rep_mem)⟩,
      fun _ => rfl, ?_⟩
    have hlen1 : Scur.length < 2 := Nat.lt_of_not_le fun h => by simpa [hcd] using hinv.dup_of_two h
    have hcur3 : cur.hasThree = false :=
      Bool.eq_false_iff.mpr fun h =>
        Nat.not_le_of_lt (Nat.lt_succ_of_lt hlen1) (hinv.hasThree_iff.mp h)
    simp only [hcur3, Bool.false_eq_true, List.length_cons, false_iff]
    omega
  | some d₀ =>
    simp only [pushValueRun, hcd]
    have hd0 := hinv.dup_spec d₀ hcd
    refine ⟨trivial, List.nodup_cons.mpr ⟨hi, hinv.nodup⟩, .tail i hinv.rep_mem, hval,
      fun _ hd => Option.some.inj hd ▸ ⟨.tail i hd0.1, hd0.2⟩,
      fun _ => rfl, ?_⟩
    have := two_le_length_of_mem_ne hinv.nodup hd0.1 hinv.rep_mem hd0.2
    simp only [true_iff, List.length_cons]
    omega

private lemma compressRunsAux_flush_dup_tri {n : ℕ} {G : Type*} [LinearOrder G]
    (x : Fin n → G) {cur : ValueRun n} {Scur tail : List (Fin n)} {tailRuns : List (ValueRun n)}
    (hinv : RunInv x cur Scur) (hlt_all : ∀ b ∈ tail, x cur.rep < x b)
    (ih_dup : ∀ a b, a ∈ tail → b ∈ tail → a ≠ b → x a = x b →
      ∃ r ∈ tailRuns, x a = x r.rep ∧ r.dup.isSome)
    (ih_tri : ∀ a b c, a ∈ tail → b ∈ tail → c ∈ tail → a ≠ b → b ≠ c → a ≠ c →
      x a = x b → x b = x c → ∃ r ∈ tailRuns, x a = x r.rep ∧ r.hasThree = true) :
    (∀ a b, a ∈ Scur ++ tail → b ∈ Scur ++ tail → a ≠ b → x a = x b →
      ∃ r ∈ cur :: tailRuns, x a = x r.rep ∧ r.dup.isSome) ∧
    (∀ a b c, a ∈ Scur ++ tail → b ∈ Scur ++ tail → c ∈ Scur ++ tail →
      a ≠ b → b ≠ c → a ≠ c → x a = x b → x b = x c →
      ∃ r ∈ cur :: tailRuns, x a = x r.rep ∧ r.hasThree = true) := by
  have hsep {u v : Fin n} (hu : u ∈ Scur) (hv : v ∈ tail) (h : x u = x v) : False :=
    ne_of_lt (hlt_all v hv) (hinv.val_eq u hu ▸ h)
  refine ⟨fun a b ha hb hab hxab => ?_, fun a b c ha hb hc hab hbc hac hxab hxbc => ?_⟩
  · rcases List.mem_append.mp ha with haS | haR <;> rcases List.mem_append.mp hb with hbS | hbR
    · exact ⟨cur, .head _, hinv.val_eq a haS,
        hinv.dup_of_two (two_le_length_of_mem_ne hinv.nodup haS hbS hab)⟩
    · exact (hsep haS hbR hxab).elim
    · exact (hsep hbS haR hxab.symm).elim
    · obtain ⟨r, hr, h⟩ := ih_dup a b haR hbR hab hxab
      exact ⟨r, .tail cur hr, h⟩
  · rcases List.mem_append.mp ha with haS | haR
    · have hbS := (List.mem_append.mp hb).resolve_right (hsep haS · hxab)
      have hcS := (List.mem_append.mp hc).resolve_right (hsep haS · (hxab.trans hxbc))
      exact ⟨cur, .head _, hinv.val_eq a haS,
        hinv.hasThree_iff.mpr (three_le_length_of_mem_ne hinv.nodup haS hbS hcS hab hbc hac)⟩
    · have hbR := (List.mem_append.mp hb).resolve_left (hsep · haR hxab.symm)
      have hcR := (List.mem_append.mp hc).resolve_left (hsep · haR (hxab.trans hxbc).symm)
      obtain ⟨r, hr, h⟩ := ih_tri a b c haR hbR hcR hab hbc hac hxab hxbc
      exact ⟨r, .tail cur hr, h⟩

private lemma compressRunsAux_spec {n : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (x : Fin n → G) :
    ∀ (rest : List (Fin n)) (cur : ValueRun n) (Scur : List (Fin n)),
      RunInv x cur Scur →
      (∀ a ∈ Scur, ∀ b ∈ rest, a ≠ b) →
      (rest.Pairwise fun a b => x a ≤ x b) →
      rest.Nodup →
      (∀ b ∈ rest, x cur.rep ≤ x b) →
      CompressedRunsSpec x (Scur ++ rest) ((compressRunsAux cur rest).eval (honestLinearOracle x)) ∧
      (∀ r ∈ (compressRunsAux cur rest).eval (honestLinearOracle x), x cur.rep ≤ x r.rep) ∧
      ((compressRunsAux cur rest).eval (honestLinearOracle x)).length ≤ rest.length + 1 ∧
      (compressRunsAux cur rest).countQueries (honestLinearOracle x) ≤ rest.length := by
  intro rest
  induction rest with
  | nil =>
    intro cur Scur hinv _ _ _ _
    simp only [compressRunsAux, FreeM.eval_pure, FreeM.countQueries_pure, List.append_nil,
      List.length_nil, zero_add]
    exact ⟨⟨List.pairwise_singleton _ _,
        fun _ hr => (List.mem_singleton.mp hr) ▸ valueRun_valid_of_inv x hinv,
        fun a ha => ⟨cur, List.mem_singleton_self _, hinv.val_eq a ha⟩,
        fun a b ha hb hab _ => ⟨cur, List.mem_singleton_self _, hinv.val_eq a ha,
          hinv.dup_of_two (two_le_length_of_mem_ne hinv.nodup ha hb hab)⟩,
        fun a b c ha hb hc hab hbc hac _ _ => ⟨cur, List.mem_singleton_self _, hinv.val_eq a ha,
          hinv.hasThree_iff.mpr (three_le_length_of_mem_ne hinv.nodup ha hb hc hab hbc hac)⟩⟩,
      fun _ hr => (List.mem_singleton.mp hr) ▸ le_rfl, le_rfl, Nat.zero_le _⟩
  | cons i rest ih =>
    intro cur Scur hinv hdisj hpw_r hnd_r hle_r
    have hpw_r' := List.pairwise_cons.mp hpw_r
    have hnd_r' := List.nodup_cons.mp hnd_r
    unfold compressRunsAux
    simp only [FreeM.eval_bind, FreeM.countQueries_bind, eval_askM, countQueries_askM,
      LinearQuery.eval_weaken, LinearQuery.eval_sub, LinearQuery.eval_coord]
    rcases eq_or_lt_of_le (hle_r i List.mem_cons_self) with heq | hlt
    · rw [compare_eq_iff_eq.mpr (sub_eq_zero.mpr heq)]
      obtain ⟨hr_eq, hinv'⟩ := runInv_push_eq x hinv (fun h => hdisj i h i (.head _) rfl) heq
      obtain ⟨ih_spec, ih_ge, ih_len, ih_q⟩ := ih (pushValueRun cur i) (i :: Scur) hinv'
        (fun a ha b hb => (List.mem_cons.mp ha).elim (fun h he => hnd_r'.1 (h ▸ he ▸ hb))
          (fun ha' => hdisj a ha' b (.tail i hb)))
        hpw_r'.2 hnd_r'.2 (fun b hb => hr_eq ▸ hle_r b (.tail i hb))
      exact ⟨ih_spec.of_subset (fun _ _ => by grind),
        fun r hr => hr_eq ▸ ih_ge r hr, by grind, by grind⟩
    · rw [compare_lt_iff_lt.mpr (sub_lt_zero.mpr hlt)]
      simp only [FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
        FreeM.countQueries_pure, add_zero]
      obtain ⟨ih_spec, ih_ge, ih_len, ih_q⟩ := ih { rep := i, dup := none, hasThree := false } [i]
        (runInv_singleton x i) (fun a ha b hb h => hnd_r'.1 ((List.mem_singleton.mp ha) ▸ h ▸ hb))
        hpw_r'.2 hnd_r'.2 hpw_r'.1
      have hlt_all : ∀ b ∈ i :: rest, x cur.rep < x b := fun b hb =>
        (List.mem_cons.mp hb).elim (· ▸ hlt) (lt_of_lt_of_le hlt ∘ hpw_r'.1 b)
      obtain ⟨hdup_flush, htri_flush⟩ := compressRunsAux_flush_dup_tri x hinv hlt_all
        (fun a b ha hb => ih_spec.covers_dup a b ha hb)
        (fun a b c ha hb hc => ih_spec.covers_triple a b c ha hb hc)
      refine ⟨⟨List.pairwise_cons.mpr ⟨fun r hr => lt_of_lt_of_le hlt (ih_ge r hr),
            ih_spec.pairwise_lt⟩,
          fun r hr =>
            (List.mem_cons.mp hr).elim (· ▸ valueRun_valid_of_inv x hinv) (ih_spec.valid r),
          fun a ha => (List.mem_append.mp ha).elim (fun haS => ⟨cur, .head _, hinv.val_eq a haS⟩)
            (fun haR => (ih_spec.covers a haR).imp fun _ ⟨hr, hxr⟩ => ⟨.tail cur hr, hxr⟩),
          hdup_flush, htri_flush⟩,
        fun r hr => (List.mem_cons.mp hr).elim (· ▸ le_rfl)
          (fun hr' => le_of_lt (lt_of_lt_of_le hlt (ih_ge r hr'))), by grind, by grind⟩

/-- Sorted coordinate index list produced by `sortIndicesByLinear` on `x`. -/
private noncomputable abbrev sortedCoordIndices {n : ℕ} (x : Fin n → ℝ) : List (Fin n) :=
  (sortIndicesByLinear (fun i : Fin n => LinearQuery.coord i)).eval (honestLinearOracle x)

/-- Compressed value runs produced by `compressRuns` on `sortedCoordIndices x`. -/
private noncomputable abbrev compressedCoordRuns {n : ℕ} (x : Fin n → ℝ) : List (ValueRun n) :=
  (compressRuns (sortedCoordIndices x)).eval (honestLinearOracle x)

private lemma compressRuns_sorted_spec {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    CompressedRunsSpec x (List.finRange n) (compressedCoordRuns x) ∧
    (compressedCoordRuns x).length ≤ n ∧
    (compressRuns (sortedCoordIndices x)).countQueries (honestLinearOracle x) ≤ n - 1 := by
  obtain ⟨hord_pw, hord_perm⟩ := eval_sortIndicesByLinear (fun i : Fin n => LinearQuery.coord i) x
  have hord_perm' : (sortedCoordIndices x).Perm (List.finRange n) := hord_perm
  have hord_nd : (sortedCoordIndices x).Nodup := hord_perm'.nodup_iff.mpr (List.nodup_finRange n)
  have hord_len : (sortedCoordIndices x).length = n :=
    hord_perm'.length_eq.trans List.length_finRange
  have hord_pw_x : (sortedCoordIndices x).Pairwise fun a b => x a ≤ x b :=
    hord_pw.imp fun h => by simpa only [LinearQuery.eval_coord] using h
  cases hord_eq : sortedCoordIndices x with
  | nil =>
    simp only [hord_eq, List.length_nil] at hord_len
    omega
  | cons i₀ rest =>
    rw [hord_eq] at hord_nd hord_len hord_pw_x hord_perm'
    have hnd' := List.nodup_cons.mp hord_nd
    have hpw' := List.pairwise_cons.mp hord_pw_x
    obtain ⟨hspec, _, hlen_r, hq⟩ := compressRunsAux_spec x rest
      { rep := i₀, dup := none, hasThree := false } [i₀] (runInv_singleton x i₀)
      (fun a ha b hb h => hnd'.1 ((List.mem_singleton.mp ha) ▸ h ▸ hb)) hpw'.2 hnd'.2 hpw'.1
    simp only [List.length_cons] at hord_len
    unfold compressedCoordRuns
    rw [hord_eq]
    exact ⟨hspec.of_subset fun a _ => hord_perm'.symm.subset (List.mem_finRange a),
      hlen_r.trans (by omega), hq.trans (by omega)⟩

/-- Case-3 strict block search on `runs : List (ValueRun n)` when `3 ≤ runs.length`. -/
private noncomputable def threeSumCase3Prog {n : ℕ} (runs : List (ValueRun n))
    (hR : 3 ≤ runs.length) : FreeM (LinearSignQuery n 4) Bool :=
  let U : Fin runs.length → LinearQuery n 1 := fun i => LinearQuery.coord runs[i.val].rep
  let s := gpBlockSize runs.length
  gpThreeWaySearch (r := 1) le_rfl (by omega : 0 < runs.length) U U U s
    (le_min (by omega) (le_max_left 1 _)) true (fun a b c => decide (a ≠ b ∧ b ≠ c ∧ a ≠ c))

private lemma realThreeSum4Linear_case3_spec {n : ℕ} (x : Fin n → ℝ) (runs : List (ValueRun n))
    (hR : 3 ≤ runs.length) (hruns_pw : runs.Pairwise fun r₁ r₂ => x r₁.rep < x r₂.rep) :
    ((threeSumCase3Prog runs hR).eval (honestLinearOracle x) = true ↔
      ∃ a b c : Fin runs.length, (a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧
        x runs[a.val].rep + x runs[b.val].rep + x runs[c.val].rep = 0) ∧
    (threeSumCase3Prog runs hR).countQueries (honestLinearOracle x) ≤
      2 * n * Nat.clog 2 (gpDiffCount runs.length (gpBlockSize runs.length) + 1) +
        2 * (gpDiffCount runs.length (gpBlockSize runs.length) - 1) +
        runs.length * ((2 * gpGridSize runs.length (gpBlockSize runs.length) - 1) *
          (Nat.log 2 (gpBlockSize runs.length * gpBlockSize runs.length) + 3)) := by
  set U : Fin runs.length → LinearQuery n 1 := fun i => LinearQuery.coord runs[i.val].rep
  have hU_st : ∀ i j : Fin runs.length, i < j → (U i).eval x < (U j).eval x := fun i j hij =>
    by simpa only [U, LinearQuery.eval_coord] using
      List.pairwise_iff_getElem.mp hruns_pw i.val j.val i.isLt j.isLt hij
  have hU_mono : ∀ i j : Fin runs.length, i ≤ j → (U i).eval x ≤ (U j).eval x := fun i j hij =>
    (eq_or_lt_of_le hij).elim (· ▸ le_rfl) (le_of_lt ∘ hU_st i j)
  obtain ⟨hev, hq⟩ := gpThreeWaySearch_spec (r := 1) le_rfl (by omega : 0 < runs.length)
    U U U Finset.univ (fun _ _ h => absurd (Finset.mem_univ _) h)
    (fun _ _ h => absurd (Finset.mem_univ _) h) (gpBlockSize runs.length)
    (le_min (by omega) (le_max_left 1 _)) true
    (fun a b c => decide (a ≠ b ∧ b ≠ c ∧ a ≠ c)) x hU_mono hU_mono
    (fun _ => ⟨hU_st, hU_st⟩) (fun h => absurd h.symm Bool.false_ne_true)
  unfold threeSumCase3Prog gpDiffCount gpGridSize
  exact ⟨by simpa only [decide_eq_true_eq, U, LinearQuery.eval_coord] using hev,
    by simpa only [Finset.card_univ, Fintype.card_fin, ↓reduceIte] using hq⟩

/-- Check Case 2 (`a, a, -2a` with `a ≠ 0` and multiplicity `≥ 2`) across all runs. -/
private def checkDupRuns {n : ℕ} (allRuns : List (ValueRun n)) :
    List (ValueRun n) → FreeM (LinearSignQuery n 4) Bool
  | [] => pure false
  | r :: rest =>
    match r.dup with
    | none => checkDupRuns allRuns rest
    | some d => do
      let found ← searchSortedFiltered (by decide : 1 + (1 + 1) ≤ 4)
        (fun q : ValueRun n => LinearQuery.coord q.rep)
        ((LinearQuery.coord r.rep).add (LinearQuery.coord d))
        (fun q => decide (q.rep ≠ r.rep)) allRuns
      if found then return true else checkDupRuns allRuns rest

private lemma checkDupRuns_spec {n : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (x : Fin n → G) (allRuns : List (ValueRun n))
    (hsorted : allRuns.Pairwise fun r₁ r₂ => x r₁.rep < x r₂.rep) :
    ∀ (sub : List (ValueRun n)),
      ((checkDupRuns allRuns sub).eval (honestLinearOracle x) = true ↔
        ∃ r ∈ sub, ∃ d, r.dup = some d ∧ ∃ q ∈ allRuns,
          q.rep ≠ r.rep ∧ x q.rep + (x r.rep + x d) = 0) ∧
      (checkDupRuns allRuns sub).countQueries (honestLinearOracle x) ≤
        sub.length * (if 0 < allRuns.length then Nat.log 2 allRuns.length + 2 else 0) := by
  have hle_pw : allRuns.Pairwise fun r₁ r₂ =>
      (LinearQuery.coord r₁.rep).eval x ≤ (LinearQuery.coord r₂.rep).eval x :=
    hsorted.imp fun h => le_of_lt (by simpa only [LinearQuery.eval_coord] using h)
  intro sub
  induction sub with
  | nil => simp [checkDupRuns]
  | cons r rest ih =>
    unfold checkDupRuns
    cases hd : r.dup with
    | none =>
      refine ⟨ih.1.trans ⟨fun ⟨r', hr', h⟩ => ⟨r', .tail r hr', h⟩, fun ⟨r', hr', d, hd', hq⟩ =>
          (List.mem_cons.mp hr').elim (fun h => absurd (hd.symm.trans (h ▸ hd')) (by simp))
            (fun hr'' => ⟨r', hr'', d, hd', hq⟩)⟩,
        ih.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    | some d =>
      rw [FreeM.eval_bind, FreeM.countQueries_bind]
      have hsf_ev := eval_searchSortedFiltered (by decide : 1 + (1 + 1) ≤ 4)
        (fun q : ValueRun n => LinearQuery.coord q.rep)
        ((LinearQuery.coord r.rep).add (LinearQuery.coord d))
        (fun q => decide (q.rep ≠ r.rep)) allRuns x hle_pw
      have hsf_q := countQueries_searchSortedFiltered_le (by decide : 1 + (1 + 1) ≤ 4)
        (fun q : ValueRun n => LinearQuery.coord q.rep)
        ((LinearQuery.coord r.rep).add (LinearQuery.coord d))
        (fun q => decide (q.rep ≠ r.rep)) allRuns x
      set sProg := searchSortedFiltered (by decide : 1 + (1 + 1) ≤ 4)
        (fun q : ValueRun n => LinearQuery.coord q.rep)
        ((LinearQuery.coord r.rep).add (LinearQuery.coord d))
        (fun q => decide (q.rep ≠ r.rep)) allRuns
      by_cases hf : sProg.eval (honestLinearOracle x) = true
      · simp only [hf, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
        obtain ⟨q, hq, hne, hsum⟩ := hsf_ev.mp hf
        simp only [decide_eq_true_eq, LinearQuery.eval_coord, LinearQuery.eval_add] at hne hsum
        exact ⟨⟨r, .head _, d, hd, q, hq, hne, hsum⟩,
          by nlinarith [List.length_cons (a := r) (as := rest)]⟩
      · rw [ite_eq_right hf]
        refine ⟨ih.1.trans ⟨fun ⟨r', hr', h⟩ => ⟨r', .tail r hr', h⟩,
            fun ⟨r', hr', d', hd', q, hq, hne, hsum⟩ => ?_⟩,
          by nlinarith [List.length_cons (a := r) (as := rest)]⟩
        rcases List.mem_cons.mp hr' with rfl | hr''
        · obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
          exact absurd (hsf_ev.mpr ⟨q, hq, decide_eq_true hne,
            by simpa only [LinearQuery.eval_coord, LinearQuery.eval_add] using hsum⟩) hf
        · exact ⟨r', hr'', d', hd', q, hq, hne, hsum⟩

/-- Deterministic 4-linear decision tree for distinct-position Real 3SUM (`HasDistinctThreeSum`)
and unrestricted-universe integer 3SUM (`Cslib.Algorithms.ThreeSum.HasSolution`). -/
noncomputable def realThreeSum4Linear (n : ℕ) : FreeM (LinearSignQuery n 4) Bool :=
  if hn : 3 ≤ n then do
    let fX : Fin n → LinearQuery n 1 := fun i => LinearQuery.coord i
    let ord ← weakenLinear (by decide : 1 + 1 ≤ 4) (sortIndicesByLinear fX)
    let runs ← compressRuns ord
    let hasZeroTriple ← searchSortedFiltered (by decide : 1 + 0 ≤ 4)
      (fun r : ValueRun n => LinearQuery.coord r.rep)
      (LinearQuery.zero n 0)
      (fun r => r.hasThree) runs
    if hasZeroTriple then
      return true
    else do
      let hasDupTriple ← checkDupRuns runs runs
      if hasDupTriple then
        return true
      else if hR : 3 ≤ runs.length then
        threeSumCase3Prog runs hR
      else
        return false
  else
    pure false

private lemma distinct_vals_of_strict_pairwise {n : ℕ} (x : Fin n → ℝ) (runs : List (ValueRun n))
    (hruns_pw : runs.Pairwise fun r₁ r₂ => x r₁.rep < x r₂.rep)
    {u v : Fin runs.length} (huv : u ≠ v) : x runs[u.val].rep ≠ x runs[v.val].rep :=
  (lt_or_gt_of_ne huv).elim
    (fun hlt => ne_of_lt (List.pairwise_iff_getElem.mp hruns_pw u.val v.val u.isLt v.isLt hlt))
    (fun hgt => ne_of_gt (List.pairwise_iff_getElem.mp hruns_pw v.val u.val v.isLt u.isLt hgt))

private lemma distinctThreeSum_case3_iff {n : ℕ} (x : Fin n → ℝ) (runs : List (ValueRun n))
    (hruns_pw : runs.Pairwise fun r₁ r₂ => x r₁.rep < x r₂.rep)
    (hruns_mem : ∀ a : Fin n, ∃ r ∈ runs, x a = x r.rep)
    (hno_same_val : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      x i + x j + x k = 0 → x i ≠ x j ∧ x j ≠ x k ∧ x i ≠ x k) :
    (∃ a b c : Fin runs.length, (a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧
      x runs[a.val].rep + x runs[b.val].rep + x runs[c.val].rep = 0) ↔
      HasDistinctThreeSum x := by
  constructor
  · rintro ⟨a, b, c, ⟨hab, hbc, hac⟩, hsum⟩
    exact ⟨runs[a.val].rep, runs[b.val].rep, runs[c.val].rep,
      fun h => distinct_vals_of_strict_pairwise x runs hruns_pw hab (congrArg x h),
      fun h => distinct_vals_of_strict_pairwise x runs hruns_pw hbc (congrArg x h),
      fun h => distinct_vals_of_strict_pairwise x runs hruns_pw hac (congrArg x h), hsum⟩
  · rintro ⟨i, j, k, hij, hjk, hik, hsum⟩
    obtain ⟨hxij, hxjk, hxik⟩ := hno_same_val i j k hij hjk hik hsum
    obtain ⟨ri, hri, hxi⟩ := hruns_mem i
    obtain ⟨rj, hrj, hxj⟩ := hruns_mem j
    obtain ⟨rk, hrk, hxk⟩ := hruns_mem k
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hri
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hrj
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hrk
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩,
      ⟨fun h => hxij (by simp only [hxi, hxj, Fin.mk.inj h]),
       fun h => hxjk (by simp only [hxj, hxk, Fin.mk.inj h]),
       fun h => hxik (by simp only [hxi, hxk, Fin.mk.inj h])⟩, by linarith⟩

private lemma no_equal_val_triple_of_no_zero_or_dup {n : ℕ} (x : Fin n → ℝ)
    (runs : List (ValueRun n)) (hspec : CompressedRunsSpec x (List.finRange n) runs)
    (hno_zero : ∀ r ∈ runs, r.hasThree = true → x r.rep ≠ 0)
    (hno_dup : ¬ ∃ r ∈ runs, ∃ d, r.dup = some d ∧ ∃ q ∈ runs,
      q.rep ≠ r.rep ∧ x q.rep + (x r.rep + x d) = 0) :
    ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      x i + x j + x k = 0 → x i ≠ x j ∧ x j ≠ x k ∧ x i ≠ x k := by
  have hpair_ne (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (hsum : x a + x b + x c = 0) (hxab : x a = x b) : False := by
    by_cases hxbc : x b = x c
    · obtain ⟨r, hr, hxr, htr⟩ := hspec.covers_triple a b c (List.mem_finRange _)
        (List.mem_finRange _) (List.mem_finRange _) hab hbc hac hxab hxbc
      exact hno_zero r hr htr (by linarith)
    · obtain ⟨r, hr, hxr, hdp⟩ := hspec.covers_dup a b (List.mem_finRange _)
        (List.mem_finRange _) hab hxab
      obtain ⟨d, hdeq⟩ := Option.isSome_iff_exists.mp hdp
      obtain ⟨_, hxd⟩ := (hspec.valid r hr).dup_spec d hdeq
      obtain ⟨q, hq, hxq⟩ := hspec.covers c (List.mem_finRange _)
      exact hno_dup ⟨r, hr, d, hdeq, q, hq,
        fun h => hxbc (by rw [← hxab, hxr, ← h, ← hxq]), by linarith⟩
  exact fun i j k hij hjk hik hsum => ⟨hpair_ne i j k hij hjk hik hsum,
    hpair_ne j k i hjk hik.symm hij.symm (by linarith),
    hpair_ne i k j hik hjk.symm hij (by linarith)⟩

/-- Correctness of the 4-linear decision tree for distinct-position Real 3SUM. -/
theorem eval_realThreeSum4Linear (n : ℕ) (x : Fin n → ℝ) :
    (realThreeSum4Linear n).eval (honestLinearOracle x) = true ↔ HasDistinctThreeSum x := by
  unfold realThreeSum4Linear
  by_cases hn : 3 ≤ n
  · simp only [hn, ↓reduceDIte, FreeM.eval_bind, eval_weakenLinear]
    set runs := compressedCoordRuns x
    obtain ⟨hspec, _, _⟩ := compressRuns_sorted_spec (by omega) x
    have hzero_ev := eval_searchSortedFiltered (by decide : 1 + 0 ≤ 4)
      (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0) (·.hasThree) runs x
      (hspec.pairwise_lt.imp fun h => le_of_lt (by simpa only [LinearQuery.eval_coord] using h))
    set pZero := searchSortedFiltered (by decide : 1 + 0 ≤ 4)
      (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0) (·.hasThree) runs
    by_cases hz : pZero.eval (honestLinearOracle x) = true
    · simp only [hz, ↓reduceIte, FreeM.eval_pure, true_iff]
      obtain ⟨r, hr, htr, hxr0⟩ := hzero_ev.mp hz
      simp only [LinearQuery.eval_coord, LinearQuery.eval_zero, add_zero] at hxr0
      obtain ⟨a, b, c, hab, hbc, hac, hxa, hxb, hxc⟩ := (hspec.valid r hr).hasThree_spec htr
      exact ⟨a, b, c, hab, hbc, hac, by linarith⟩
    · rw [ite_eq_right hz, FreeM.eval_bind]
      have hdup_ev := (checkDupRuns_spec x runs hspec.pairwise_lt runs).1
      set pDup := checkDupRuns runs runs
      by_cases hd : pDup.eval (honestLinearOracle x) = true
      · simp only [hd, ↓reduceIte, FreeM.eval_pure, true_iff]
        obtain ⟨r, hr, d, hdp, q, hq, hne, hsum⟩ := hdup_ev.mp hd
        obtain ⟨hdne, hxd⟩ := (hspec.valid r hr).dup_spec d hdp
        have hq_ne_d : q.rep ≠ d := fun heq => by
          obtain ⟨iq, hiq, rfl⟩ := List.mem_iff_getElem.mp hq
          obtain ⟨ir, hir, rfl⟩ := List.mem_iff_getElem.mp hr
          exact distinct_vals_of_strict_pairwise x runs hspec.pairwise_lt
            (u := ⟨iq, hiq⟩) (v := ⟨ir, hir⟩)
            (fun h => hne (congrArg (fun u : Fin runs.length => runs[u.val].rep) h))
            (by rw [heq, hxd])
        exact ⟨r.rep, d, q.rep, hdne.symm, hq_ne_d.symm, hne.symm, by linarith⟩
      · rw [ite_eq_right hd]
        have hno_same_val := no_equal_val_triple_of_no_zero_or_dup x runs hspec
          (fun r hr htr hxr0 => hz (hzero_ev.mpr ⟨r, hr, htr,
            by simpa only [LinearQuery.eval_coord, LinearQuery.eval_zero, add_zero] using hxr0⟩))
          (fun h => hd (hdup_ev.mpr h))
        by_cases hR : 3 ≤ runs.length
        · rw [dite_eq_left hR]
          exact (realThreeSum4Linear_case3_spec x runs hR hspec.pairwise_lt).1.trans
            (distinctThreeSum_case3_iff x runs hspec.pairwise_lt
              (fun a => hspec.covers a (List.mem_finRange a)) hno_same_val)
        · rw [dite_eq_right hR]
          simp only [FreeM.eval_pure, Bool.false_eq_true, false_iff]
          intro h
          obtain ⟨a, b, c, ⟨hab, hbc, hac⟩, _⟩ := (distinctThreeSum_case3_iff x runs
            hspec.pairwise_lt (fun a => hspec.covers a (List.mem_finRange a)) hno_same_val).mpr h
          grind
  · simp only [hn, ↓reduceDIte, FreeM.eval_pure, Bool.false_eq_true, false_iff,
      HasDistinctThreeSum, not_exists]
    rintro i j k ⟨hij, hjk, hik, _⟩
    grind

/-- Correctness of the 4-linear decision tree for unrestricted-universe integer 3SUM
(`Cslib.Algorithms.ThreeSum.HasSolution`). -/
theorem eval_realThreeSum4Linear_int (n : ℕ) (x : Fin n → ℤ) :
    (realThreeSum4Linear n).eval (honestLinearOracle fun i => (x i : ℝ)) = true ↔
      Cslib.Algorithms.ThreeSum.HasSolution x :=
  (eval_realThreeSum4Linear n (fun i => (x i : ℝ))).trans
    (hasSolution_iff_hasDistinctThreeSum_real x).symm

private lemma distinctThreeSum_countQueries_nat_le {n : ℕ} (hn3 : 3 ≤ n) (x : Fin n → ℝ) :
    (compressedCoordRuns x).length ≤ n ∧
    (realThreeSum4Linear n).countQueries (honestLinearOracle x) ≤
      (2 * n * logParam n + 3 * n) +
      (if 3 ≤ (compressedCoordRuns x).length then
        2 * n * (2 * logParam n + 1) +
        (2 * (gpDiffCount (compressedCoordRuns x).length
            (gpBlockSize (compressedCoordRuns x).length) - 1) +
          (compressedCoordRuns x).length *
            ((2 * gpGridSize (compressedCoordRuns x).length
                (gpBlockSize (compressedCoordRuns x).length) - 1) *
              (Nat.log 2 (gpBlockSize (compressedCoordRuns x).length *
                gpBlockSize (compressedCoordRuns x).length) + 3)))
      else 0) := by
  unfold realThreeSum4Linear
  simp only [hn3, ↓reduceDIte, FreeM.countQueries_bind, eval_weakenLinear,
    countQueries_weakenLinear]
  obtain ⟨hspec, hruns_len, hruns_q⟩ := compressRuns_sorted_spec (by omega) x
  set runs := compressedCoordRuns x
  have hq_sort := countQueries_sortIndicesByLinear_le (fun i : Fin n => LinearQuery.coord i) x
  have hq_zero := countQueries_searchSortedFiltered_le (by decide : 1 + 0 ≤ 4)
    (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0) (·.hasThree) runs x
  have hq_dup := (checkDupRuns_spec x runs hspec.pairwise_lt runs).2
  set pZero := searchSortedFiltered (by decide : 1 + 0 ≤ 4)
    (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0) (·.hasThree) runs
  set pDup := checkDupRuns runs runs
  have hlog_r : Nat.log 2 runs.length ≤ Nat.log 2 n := Nat.log_mono_right hruns_len
  have hq_zero' : pZero.countQueries (honestLinearOracle x) ≤ Nat.log 2 n + 2 := by
    split_ifs at hq_zero <;> omega
  have hq_dup' : pDup.countQueries (honestLinearOracle x) ≤ n * (Nat.log 2 n + 2) :=
    hq_dup.trans (Nat.mul_le_mul hruns_len (by split_ifs <;> omega))
  have hpref := distinctThreeSum_prefix_nat_le hn3
  dsimp only [sortedCoordIndices] at hruns_q
  refine ⟨hruns_len, ?_⟩
  by_cases hz : pZero.eval (honestLinearOracle x) = true
  · simp only [hz, ↓reduceIte, FreeM.countQueries_pure, add_zero]
    omega
  · rw [ite_eq_right hz, FreeM.countQueries_bind]
    by_cases hd : pDup.eval (honestLinearOracle x) = true
    · simp only [hd, ↓reduceIte, FreeM.countQueries_pure, add_zero]
      omega
    · rw [ite_eq_right hd]
      by_cases hR : 3 ≤ runs.length
      · have hcase3 := (realThreeSum4Linear_case3_spec x runs hR hspec.pairwise_lt).2
        have hm1 := Nat.mul_le_mul_left (2 * n)
          (clog_gpBlock_le (R := runs.length) (by omega) hruns_len)
        simp only [hR, ↓reduceIte]
        dsimp only [runs, compressedCoordRuns, sortedCoordIndices] at hR hcase3 hm1 ⊢
        rw [dite_eq_left hR]
        omega
      · simp only [hR, ↓reduceIte]
        dsimp only [runs, compressedCoordRuns, sortedCoordIndices] at hR
        rw [dite_eq_right hR, FreeM.countQueries_pure, add_zero]
        omega

/-- Subquadratic query bound for 4-linear distinct-position Real 3SUM:
at most `24 * n ^ (3 / 2) * √(log₂ (n + 2))` ternary 4-linear queries for all `n`. -/
theorem countQueries_realThreeSum4Linear_le {n : ℕ} (x : Fin n → ℝ) :
    ((realThreeSum4Linear n).countQueries (honestLinearOracle x) : ℝ) ≤
      24 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  by_cases hn3 : 3 ≤ n
  · obtain ⟨hRn, htot_nat⟩ := distinctThreeSum_countQueries_nat_le hn3 x
    set R := (compressedCoordRuns x).length
    rw [show ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) by norm_cast, real_rpow_three_halves]
    have hpref_r := distinctThreeSum_prefix_real_le hn3
    have hnn : 0 ≤ gpLogScaleReal n := by
      unfold gpLogScaleReal
      positivity
    by_cases hR3 : 3 ≤ R
    · simp only [hR3, ↓reduceIte] at htot_nat
      have htot_r : ((realThreeSum4Linear n).countQueries (honestLinearOracle x) : ℝ) ≤
          ((2 * n * logParam n + 3 * n : ℕ) : ℝ) + ((2 * n * (2 * logParam n + 1) : ℕ) : ℝ) +
          ((2 * (gpDiffCount R (gpBlockSize R) - 1) + R * ((2 * gpGridSize R (gpBlockSize R) - 1) *
            (Nat.log 2 (gpBlockSize R * gpBlockSize R) + 3)) : ℕ) : ℝ) := by
        simpa only [Nat.cast_add, add_assoc] using (Nat.cast_le (α := ℝ)).mpr htot_nat
      have hmonoR : gpLogScaleReal R ≤ gpLogScaleReal n := by
        have hlog : Real.logb 2 ((R + 2 : ℕ) : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity)
            (Nat.cast_le.mpr (by omega : R + 2 ≤ n + 2))
        unfold gpLogScaleReal
        gcongr
      have ht1 := distinctThreeSum_case3_term1_real_le hn3
      have ht2 := distinctThreeSum_case3_term2_real_le hR3
      unfold gpLogScaleReal at hpref_r ht1 ht2 hmonoR hnn
      linarith
    · simp only [hR3, ↓reduceIte, add_zero] at htot_nat
      have htot_r : ((realThreeSum4Linear n).countQueries (honestLinearOracle x) : ℝ) ≤
          ((2 * n * logParam n + 3 * n : ℕ) : ℝ) := Nat.cast_le.mpr htot_nat
      unfold gpLogScaleReal at hpref_r hnn
      linarith
  · simp only [realThreeSum4Linear, hn3, ↓reduceDIte, FreeM.countQueries_pure, Nat.cast_zero]
    have := one_le_sqrt_logb_add_two n
    positivity

end DistinctThreeSum

end Cslib.Query.ThreeSum
