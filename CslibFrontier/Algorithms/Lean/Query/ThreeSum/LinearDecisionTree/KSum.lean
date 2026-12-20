/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Bounds
import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Staircase
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Linear Decision Trees for Even and Odd Real `k`-SUM

This module constructs deterministic linear decision trees for `k`-array Real `k`-SUM
([GronlundPettie2018]):
* Even `k = 2 * r`: `k`-linear decision tree `realEvenKSum` achieving `O_k(n^{k/2})` queries for
  all `k = 2 * r ≥ 4` (`r ≥ 2`), shaving the full `log n` factor off naive meet-in-the-middle
  (correctness `eval_realEvenKSum` holds for all `r`; at `k = 2`, `r = 1`, `realEvenKSum 1 n`
  uses `Θ(n log n)` queries).
* Odd `k = 2 * r + 1 ≥ 3` (`r ≥ 1`): `(2 * k - 2)`-linear (`4 * r`-linear) decision tree
  `realOddKSum` achieving `O_k(n^{k/2} √(log₂ (n + 2)))` queries.

## Main definitions

* `Cslib.Query.ThreeSum.HasKSum`, `Cslib.Query.ThreeSum.concatK`: `k`-array `k`-SUM predicate and
  packed input vector `Fin (k * n) → G`.
* `Cslib.Query.ThreeSum.realEvenKSum`: deterministic `k`-linear decision tree for even `k = 2 * r`.
* `Cslib.Query.ThreeSum.realOddKSum`: deterministic `(2 * k - 2)`-linear decision tree for odd
  `k = 2 * r + 1`.

## Main results

* `Cslib.Query.ThreeSum.eval_realEvenKSum`, `Cslib.Query.ThreeSum.countQueries_realEvenKSum_le`:
  correctness (all `r`) and `((2 * r) ^ 2 + 4 * r + 6) * n ^ r` query bound (`r ≥ 2`).
* `Cslib.Query.ThreeSum.eval_realOddKSum`, `Cslib.Query.ThreeSum.countQueries_realOddKSum_le`:
  correctness (`r ≥ 1`) and `(32 * r ^ 2 + 24) * n ^ ((2 * r + 1) / 2) * √(log₂ (n + 2))` query
  bound for all `r` (`0` queries at `r = 0`).

## Implementation notes

Even `k`-SUM uses `fredmanSort` on the `2 * n ^ r` signed half-sums (`evenKSumForms`) followed by
a single linear scan checking opposite-half neighbors (`scanOppositeHalf`). Odd `k`-SUM Fredman-
sorts the left and right `r`-tuple sums separately and delegates the final `3`-way search against
the `(2 * r)`-th array to `gpThreeWaySearch` with block size `oddKSumBlockSize r n`.

## References

* [Allan Grønlund and Seth Pettie,
  *Threesomes, degenerates, and love triangles*][GronlundPettie2018].
-/

public section

namespace Cslib.Query.ThreeSum

section KSumDefs

/-- `k`-array `k`-SUM predicate over an additive monoid `G`: there exists a tuple
`idx : Fin k → Fin n` with `∑ t : Fin k, A t (idx t) = 0`. -/
@[expose] def HasKSum {k n : ℕ} {G : Type*} [AddCommMonoid G] (A : Fin k → Fin n → G) : Prop :=
  ∃ idx : Fin k → Fin n, ∑ t : Fin k, A t (idx t) = 0

/-- Pack `k` arrays `A : Fin k → Fin n → G` into a single vector `Fin (k * n) → G`. -/
@[expose] def concatK {k n : ℕ} {G : Type*} (A : Fin k → Fin n → G) (idx : Fin (k * n)) : G :=
  let pr := finProdFinEquiv.symm idx
  A pr.fst pr.snd

private lemma concatK_apply {k n : ℕ} {G : Type*} (A : Fin k → Fin n → G)
    (t : Fin k) (i : Fin n) :
    concatK A (finProdFinEquiv (t, i)) = A t i := by
  simp [concatK]

/-- Canonical bijection `Fin (n ^ r) ≃ (Fin r → Fin n)` indexing all `r`-tuples. -/
private noncomputable def tupleEquiv (r n : ℕ) : Fin (n ^ r) ≃ (Fin r → Fin n) :=
  (Fintype.equivFinOfCardEq (by simp only [Fintype.card_fun, Fintype.card_fin])).symm

private lemma sum_fin_two_mul_eq_add {r : ℕ} {G : Type*} [AddCommMonoid G] (f : Fin (2 * r) → G) :
    ∑ t : Fin (2 * r), f t =
      (∑ t : Fin r, f ⟨t.val, by omega⟩) + (∑ t : Fin r, f ⟨r + t.val, by omega⟩) := by
  rw [← Equiv.sum_comp (finCongr (by omega : r + r = 2 * r)) f, Fin.sum_univ_add]
  rfl

end KSumDefs

section EvenKSum

/-- Combined list of `n ^ r` left half-sums and `n ^ r` negated right half-sums for `2 * r`-SUM. -/
private noncomputable def evenKSumForms (r n : ℕ) :
    Fin (n ^ r + n ^ r) → LinearQuery ((2 * r) * n) r := fun idx =>
  if h : idx.val < n ^ r then
    let u := tupleEquiv r n ⟨idx.val, h⟩
    LinearQuery.sumCoords fun t : Fin r => finProdFinEquiv (⟨t.val, by omega⟩, u t)
  else
    let v := tupleEquiv r n ⟨idx.val - n ^ r, by omega⟩
    (LinearQuery.sumCoords fun t : Fin r =>
      finProdFinEquiv (⟨r + t.val, by omega⟩, v t)).neg

/-- Scan adjacent elements of a sorted list of tagged indices, testing equality whenever two
adjacent entries come from opposite halves (`idx < half` vs `idx ≥ half`). -/
private def scanOppositeHalf {n_vars r half : ℕ} (F : Fin (half + half) → LinearQuery n_vars r) :
    List (Fin (half + half)) → FreeM (LinearSignQuery n_vars (r + r)) Bool
  | [] => pure false
  | [_] => pure false
  | a :: b :: rest =>
    if decide (a.val < half) != decide (b.val < half) then do
      let ord ← LinearSignQuery.askM ((F a).sub (F b))
      match ord with
      | .eq => return true
      | _ => scanOppositeHalf F (b :: rest)
    else
      scanOppositeHalf F (b :: rest)

private lemma scanOppositeHalf_spec {n_vars r half : ℕ} {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G]
    (F : Fin (half + half) → LinearQuery n_vars r) (x : Fin n_vars → G) :
    ∀ (l : List (Fin (half + half))),
      (l.Pairwise fun a b => (F a).eval x ≤ (F b).eval x) →
      ((scanOppositeHalf F l).eval (honestLinearOracle x) = true ↔
        ∃ a ∈ l, ∃ b ∈ l, a.val < half ∧ half ≤ b.val ∧ (F a).eval x = (F b).eval x) ∧
      (scanOppositeHalf F l).countQueries (honestLinearOracle x) ≤ l.length := by
  intro l
  induction l with
  | nil =>
    intro _
    simp [scanOppositeHalf]
  | cons a tail ih =>
    cases tail with
    | nil =>
      intro _
      simp only [scanOppositeHalf, FreeM.eval_pure, FreeM.countQueries_pure, List.length_singleton,
        Bool.false_eq_true, false_iff, List.mem_singleton]
      exact ⟨fun ⟨_, rfl, _, rfl, h1, h2, _⟩ => by omega, Nat.zero_le _⟩
    | cons b rest =>
      intro hpw
      have hpw' := List.pairwise_cons.mp hpw
      have hab_le : (F a).eval x ≤ (F b).eval x := hpw'.1 b List.mem_cons_self
      obtain ⟨ih_ev, ih_q⟩ := ih hpw'.2
      unfold scanOppositeHalf
      have hle_tail : ∀ z ∈ b :: rest, (F b).eval x ≤ (F z).eval x := fun z hz =>
        (List.mem_cons.mp hz).elim (· ▸ le_rfl) ((List.pairwise_cons.mp hpw'.2).1 z)
      have hdrop_a (h : ∀ v ∈ b :: rest, (F a).eval x = (F v).eval x →
          (a.val < half ∧ half ≤ v.val ∨ v.val < half ∧ half ≤ a.val) →
          ∃ u ∈ b :: rest, ∃ v ∈ b :: rest, u.val < half ∧ half ≤ v.val ∧
            (F u).eval x = (F v).eval x) :
          (scanOppositeHalf F (b :: rest)).eval (honestLinearOracle x) = true ↔
            ∃ u ∈ a :: b :: rest, ∃ v ∈ a :: b :: rest, u.val < half ∧ half ≤ v.val ∧
              (F u).eval x = (F v).eval x :=
        ih_ev.trans ⟨fun ⟨u, hu, v, hv, h⟩ => ⟨u, .tail a hu, v, .tail a hv, h⟩,
          fun ⟨u, hu, v, hv, hu1, hv1, huv⟩ => by
            rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
            · omega
            · exact h v hv' huv (.inl ⟨hu1, hv1⟩)
            · exact h u hu' huv.symm (.inr ⟨hu1, hv1⟩)
            · exact ⟨u, hu', v, hv', hu1, hv1, huv⟩⟩
      by_cases hopp : (decide (a.val < half) != decide (b.val < half)) = true
      · simp only [hopp, ↓reduceIte, FreeM.eval_bind, FreeM.countQueries_bind,
          eval_askM, countQueries_askM, LinearQuery.eval_sub]
        have htags : (a.val < half ∧ half ≤ b.val) ∨ (b.val < half ∧ half ≤ a.val) := by
          simp only [bne_iff_ne, ne_eq, decide_eq_decide] at hopp
          omega
        rcases eq_or_lt_of_le hab_le with hab_eq | hab_lt
        · rw [compare_eq_iff_eq.mpr (sub_eq_zero.mpr hab_eq)]
          simp only [FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
          exact ⟨htags.elim (fun ⟨ha, hb⟩ => ⟨a, .head _, b, .tail _ (.head _), ha, hb, hab_eq⟩)
              (fun ⟨hb, ha⟩ => ⟨b, .tail _ (.head _), a, .head _, hb, ha, hab_eq.symm⟩),
            by grind⟩
        · rw [compare_lt_iff_lt.mpr (sub_lt_zero.mpr hab_lt)]
          exact ⟨hdrop_a fun _ hv' huv _ =>
              absurd huv (ne_of_lt (lt_of_lt_of_le hab_lt (hle_tail _ hv'))),
            by grind⟩
      · rw [ite_eq_right hopp]
        simp only [bne_iff_ne, ne_eq, decide_eq_decide, not_not] at hopp
        exact ⟨hdrop_a fun v hv' huv htag => htag.elim
            (fun ⟨ha, hv⟩ => ⟨b, .head _, v, hv', hopp.mp ha, hv,
              le_antisymm (hle_tail v hv') (huv ▸ hab_le)⟩)
            (fun ⟨hv, ha⟩ => ⟨v, hv', b, .head _, hv, by omega,
              le_antisymm (huv ▸ hab_le) (hle_tail v hv')⟩),
          by grind⟩

/-- Deterministic `k`-linear (`k = 2 * r`) decision tree for even Real `k`-SUM via
`fredmanSort` on `L ∪ (-R)` followed by a linear adjacent-tag scan. Correctness
(`eval_realEvenKSum`) holds for all `r`; the `O_k(n^{k/2})` query bound
(`countQueries_realEvenKSum_le`) requires `k = 2 * r ≥ 4` (`r ≥ 2`), whereas at `k = 2` (`r = 1`),
`realEvenKSum 1 n` makes `Θ(n log n)` queries. -/
noncomputable def realEvenKSum (r n : ℕ) : FreeM (LinearSignQuery ((2 * r) * n) (r + r)) Bool := do
  let F := evenKSumForms r n
  let sorted ← fredmanSort F (realizableLexPerms ℝ F)
  scanOppositeHalf F sorted

private lemma pairwise_le_of_lexLt {n_vars r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    {f : Fin m → LinearQuery n_vars r} {x : Fin n_vars → G} {l : List (Fin m)}
    (hpw : l.Pairwise (lexLt f x)) : l.Pairwise fun a b => (f a).eval x ≤ (f b).eval x :=
  hpw.imp fun h => h.elim le_of_lt (fun h' => le_of_eq h'.1)

/-- Correctness of the `k`-linear decision tree for even Real `k`-SUM (`k = 2 * r`, all `r`). -/
theorem eval_realEvenKSum (r n : ℕ) (A : Fin (2 * r) → Fin n → ℝ) :
    (realEvenKSum r n).eval (honestLinearOracle (concatK A)) = true ↔ HasKSum A := by
  unfold realEvenKSum
  rw [FreeM.eval_bind]
  set x := concatK A
  set F := evenKSumForms r n
  obtain ⟨hsort_pw, hsort_perm⟩ := eval_fredmanSort F (realizableLexPerms ℝ F) x
    (lexRankPerm_mem_realizableLexPerms ℝ F x)
  rw [(scanOppositeHalf_spec F x _ (pairwise_le_of_lexLt hsort_pw)).1]
  have hFeval_lo (a : Fin (n ^ r + n ^ r)) (ha : a.val < n ^ r) :
      (F a).eval x = ∑ t : Fin r, A ⟨t.val, by omega⟩ (tupleEquiv r n ⟨a.val, ha⟩ t) := by
    simp only [F, evenKSumForms, ha, ↓reduceDIte, LinearQuery.eval_sumCoords, x, concatK_apply]
  have hFeval_hi (b : Fin (n ^ r + n ^ r)) (hb : n ^ r ≤ b.val) :
      (F b).eval x =
        -∑ t : Fin r, A ⟨r + t.val, by omega⟩ (tupleEquiv r n ⟨b.val - n ^ r, by omega⟩ t) := by
    simp only [F, evenKSumForms, show ¬ (b.val < n ^ r) by omega, ↓reduceDIte,
      LinearQuery.eval_neg, LinearQuery.eval_sumCoords, x, concatK_apply]
  constructor
  · rintro ⟨a, _, b, _, ha, hb, heq⟩
    rw [hFeval_lo a ha, hFeval_hi b hb] at heq
    set u := tupleEquiv r n ⟨a.val, ha⟩
    set v := tupleEquiv r n ⟨b.val - n ^ r, by omega⟩
    refine ⟨fun t : Fin (2 * r) =>
      if h : t.val < r then u ⟨t.val, h⟩ else v ⟨t.val - r, by omega⟩, ?_⟩
    rw [sum_fin_two_mul_eq_add]
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta,
      show ∀ t : Fin r, ¬ (r + t.val < r) from fun _ => by omega, Nat.add_sub_cancel_left]
    linarith
  · rintro ⟨idx, hsum⟩
    set ia := (tupleEquiv r n).symm fun t : Fin r => idx ⟨t.val, by omega⟩
    set ib := (tupleEquiv r n).symm fun t : Fin r => idx ⟨r + t.val, by omega⟩
    refine ⟨⟨ia.val, by omega⟩, hsort_perm.symm.subset (List.mem_finRange _),
      ⟨n ^ r + ib.val, by omega⟩, hsort_perm.symm.subset (List.mem_finRange _),
      ia.isLt, Nat.le_add_right _ _, ?_⟩
    rw [hFeval_lo _ ia.isLt, hFeval_hi _ (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left, Fin.eta, ia, ib, Equiv.apply_symm_apply]
    rw [sum_fin_two_mul_eq_add] at hsum
    linarith

/-- Sharp `O_k(n^{k/2})` query bound for even Real `k`-SUM (`k = 2 * r ≥ 4`, `r ≥ 2`), shaving the
full `log n` factor off naive meet-in-the-middle: at most `((2 * r) ^ 2 + 4 * r + 6) * n ^ r`
ternary `k`-linear queries for all `n` (at `k = 2`, `r = 1`, `realEvenKSum 1 n` makes
`Θ(n log n)` queries). -/
theorem countQueries_realEvenKSum_le {r n : ℕ} (hr : 2 ≤ r) (A : Fin (2 * r) → Fin n → ℝ) :
    (realEvenKSum r n).countQueries (honestLinearOracle (concatK A)) ≤
      ((2 * r) ^ 2 + 4 * r + 6) * n ^ r := by
  unfold realEvenKSum
  rw [FreeM.countQueries_bind]
  set x := concatK A
  set F := evenKSumForms r n
  obtain ⟨hsort_pw, hsort_perm⟩ := eval_fredmanSort F (realizableLexPerms ℝ F) x
    (lexRankPerm_mem_realizableLexPerms ℝ F x)
  have hq_sort := countQueries_fredmanSort_realizable_le ℝ F Finset.univ
    (fun _ _ h => absurd (Finset.mem_univ _) h) x
  have hq_scan := (scanOppositeHalf_spec F x _ (pairwise_le_of_lexLt hsort_pw)).2
  rw [hsort_perm.length_eq, List.length_finRange] at hq_scan
  simp only [Finset.card_univ, Fintype.card_fin] at hq_sort
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.zero_pow (by omega : 0 < r), mul_zero] at hq_sort hq_scan ⊢
    omega
  have hclog_m : Nat.clog 2 (n ^ r + n ^ r + 1) ≤ r * n + 2 := by
    have : n ^ r ≤ 2 ^ (r * n) := by nat_log
    nat_log
  have hn2_le : n * n ≤ n ^ r := by simpa only [sq] using Nat.pow_le_pow_right hn hr
  by_cases hn1 : n = 1
  · subst hn1
    have := Nat.mul_le_mul_left (2 * (2 * r)) (by decide : Nat.clog 2 (1 + 1 + 1) ≤ 2)
    simp only [one_pow, mul_one, Nat.add_sub_cancel] at hq_sort hq_scan ⊢
    nlinarith
  · have := Nat.mul_le_mul_left (2 * (2 * r * n)) hclog_m
    have := Nat.mul_le_mul_left (4 * r ^ 2) hn2_le
    have := Nat.mul_le_mul_left (4 * r) (show 2 * n ≤ n ^ r by nlinarith [show 2 ≤ n by omega])
    nlinarith [Nat.sub_le (n ^ r + n ^ r) 1]

end EvenKSum

section OddKSum

/-- Block size `min (n ^ r) (max 1 ⌊√(n * logParam n)⌋)` for odd `k = 2 * r + 1`-SUM. -/
private def oddKSumBlockSize (r n : ℕ) : ℕ :=
  min (n ^ r) (max 1 (Nat.sqrt (n * logParam n)))

/-- Discrete-log real scale `n ^ r * √n * √(logParam n)` for odd `k = 2 * r + 1`-SUM. -/
private noncomputable def oddKSumScale (r n : ℕ) : ℝ :=
  ((n ^ r : ℕ) : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (logParam n : ℝ)

/-- Deterministic `(2 * k - 2)`-linear (`k = 2 * r + 1 ≥ 3`, `r ≥ 1`, so `4 * r`-linear) decision
tree for odd Real `k`-SUM on `concatK A`, achieving `O_k(n^{k/2} √(log₂ (n + 2)))` queries. -/
noncomputable def realOddKSum (r n : ℕ) :
    FreeM (LinearSignQuery ((2 * r + 1) * n) (r + r + (r + r))) Bool :=
  if h : 1 ≤ r ∧ 0 < n then do
    let U₀ : Fin (n ^ r) → LinearQuery ((2 * r + 1) * n) r := fun i =>
      LinearQuery.sumCoords fun t : Fin r =>
        finProdFinEquiv (⟨t.val, by omega⟩, tupleEquiv r n i t)
    let V₀ : Fin (n ^ r) → LinearQuery ((2 * r + 1) * n) r := fun j =>
      LinearQuery.sumCoords fun t : Fin r =>
        finProdFinEquiv (⟨r + t.val, by omega⟩, tupleEquiv r n j t)
    let W : Fin n → LinearQuery ((2 * r + 1) * n) 1 := fun k =>
      LinearQuery.coord (finProdFinEquiv (⟨2 * r, by omega⟩, k))
    let ordU ← weakenLinear (by omega : r + r ≤ r + r + (r + r))
      (fredmanSort U₀ (realizableLexPerms ℝ U₀))
    let ordV ← weakenLinear (by omega : r + r ≤ r + r + (r + r))
      (fredmanSort V₀ (realizableLexPerms ℝ V₀))
    if hlen : ordU.length = n ^ r ∧ ordV.length = n ^ r then
      let U : Fin (n ^ r) → LinearQuery ((2 * r + 1) * n) r := fun i => U₀ (ordU[i.val]'(by omega))
      let V : Fin (n ^ r) → LinearQuery ((2 * r + 1) * n) r := fun j => V₀ (ordV[j.val]'(by omega))
      let s := oddKSumBlockSize r n
      have hNr : 0 < n ^ r := Nat.pow_pos h.2
      have hs : 1 ≤ s := le_min hNr (le_max_left 1 _)
      gpThreeWaySearch h.1 hNr U V W s hs false (fun _ _ _ => true)
    else
      pure false
  else
    pure false

private theorem mono_of_pairwise_lexLt {n_vars r N : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    {f : Fin N → LinearQuery n_vars r} {x : Fin n_vars → G} {ord : List (Fin N)}
    (hpw : ord.Pairwise (lexLt f x)) (hlen : ord.length = N) :
    ∀ i j : Fin N, i ≤ j → (f (ord[i.val]'(by omega))).eval x ≤
      (f (ord[j.val]'(by omega))).eval x := fun i j hij =>
  (eq_or_lt_of_le hij).elim (· ▸ le_rfl) fun hlt =>
    (List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hlt).elim
      le_of_lt (le_of_eq ·.1)

private theorem oddKSum_nL_le_X {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) :
    (n : ℝ) * (logParam n : ℝ) ≤ (5 / 4 : ℝ) * oddKSumScale r n := by
  have h2L3n : 2 * logParam n ≤ 3 * n := two_mul_logParam_le hn
  have hn_le_N : (n : ℝ) ≤ ((n ^ r : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ n ^ r by simpa only [pow_one] using Nat.pow_le_pow_right (by omega) hr)
  have hsqrtL_le_n : Real.sqrt (logParam n : ℝ) ≤ (5 / 4 : ℝ) * Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by cast_linarith)
  unfold oddKSumScale
  have h1 : (n : ℝ) * (Real.sqrt (logParam n : ℝ) * Real.sqrt (logParam n : ℝ)) ≤
      ((n ^ r : ℕ) : ℝ) * (((5 / 4 : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (logParam n : ℝ)) := by
    gcongr
  rw [Real.mul_self_sqrt (by positivity)] at h1
  exact h1.trans_eq (by ring)

private lemma card_finProd_fst_Ico {K n lo hi : ℕ} (hhi : hi ≤ K) :
    (Finset.univ.filter fun idx : Fin (K * n) =>
      lo ≤ (finProdFinEquiv.symm idx).fst.val ∧ (finProdFinEquiv.symm idx).fst.val < hi).card =
      (hi - lo) * n := by
  rw [Finset.card_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [Finset.sum_ite, Fin.card_filter_val_Ico hhi]

private lemma sumCoords_finProd_supp {K n r lo hi : ℕ}
    (coord : Fin r → Fin K × Fin n) (hcoord : ∀ t, lo ≤ (coord t).1.val ∧ (coord t).1.val < hi)
    {j : Fin (K * n)}
    (hj : j ∉ Finset.univ.filter fun idx : Fin (K * n) =>
      lo ≤ (finProdFinEquiv.symm idx).fst.val ∧ (finProdFinEquiv.symm idx).fst.val < hi) :
    (LinearQuery.sumCoords fun t : Fin r => finProdFinEquiv (coord t)).weights j = 0 := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  refine Finset.sum_eq_zero (s := Finset.univ)
    (f := fun t : Fin r => if j = finProdFinEquiv (coord t) then (1 : ℤ) else 0) fun t _ =>
    ite_eq_right fun heq => hj ?_
  simpa only [heq, Equiv.symm_apply_apply] using hcoord t

private lemma oddKSum_hasKSum_iff_threeWay {r n : ℕ}
    (A : Fin (2 * r + 1) → Fin n → ℝ) (ordU ordV : List (Fin (n ^ r)))
    (hU_perm : ordU.Perm (List.finRange (n ^ r))) (hV_perm : ordV.Perm (List.finRange (n ^ r)))
    (hlenU : ordU.length = n ^ r) (hlenV : ordV.length = n ^ r) :
    (∃ i j : Fin (n ^ r), ∃ k : Fin n,
      (∑ t : Fin r, A ⟨t.val, by omega⟩ (tupleEquiv r n (ordU[i.val]'(by omega)) t)) +
      (∑ t : Fin r, A ⟨r + t.val, by omega⟩ (tupleEquiv r n (ordV[j.val]'(by omega)) t)) +
      A ⟨2 * r, by omega⟩ k = 0) ↔ HasKSum A := by
  have hsplit (idx : Fin (2 * r + 1) → Fin n) :
      ∑ t : Fin (2 * r + 1), A t (idx t) =
        (∑ t : Fin r, A ⟨t.val, by omega⟩ (idx ⟨t.val, by omega⟩)) +
        (∑ t : Fin r, A ⟨r + t.val, by omega⟩ (idx ⟨r + t.val, by omega⟩)) +
        A ⟨2 * r, by omega⟩ (idx ⟨2 * r, by omega⟩) := by
    rw [Fin.sum_univ_castSucc, sum_fin_two_mul_eq_add (fun t => A t.castSucc (idx t.castSucc))]
    rfl
  constructor
  · rintro ⟨i, j, k, hsum⟩
    set u := tupleEquiv r n (ordU[i.val]'(by omega))
    set v := tupleEquiv r n (ordV[j.val]'(by omega))
    refine ⟨fun t : Fin (2 * r + 1) =>
      if h1 : t.val < r then u ⟨t.val, h1⟩
      else if h2 : t.val < 2 * r then v ⟨t.val - r, by omega⟩
      else k, ?_⟩
    rw [hsplit]
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta,
      show ∀ t : Fin r, ¬ (r + t.val < r) from fun _ => by omega,
      show ∀ t : Fin r, r + t.val < 2 * r from fun _ => by omega,
      show ¬ (2 * r < r) by omega, show ¬ (2 * r < 2 * r) by omega, Nat.add_sub_cancel_left]
    exact hsum
  · rintro ⟨idx, hsum⟩
    obtain ⟨pi, hpi, hpi_eq⟩ := List.mem_iff_getElem.mp (hU_perm.symm.subset
      (List.mem_finRange ((tupleEquiv r n).symm fun t => idx ⟨t.val, by omega⟩)))
    obtain ⟨pj, hpj, hpj_eq⟩ := List.mem_iff_getElem.mp (hV_perm.symm.subset
      (List.mem_finRange ((tupleEquiv r n).symm fun t => idx ⟨r + t.val, by omega⟩)))
    refine ⟨⟨pi, by omega⟩, ⟨pj, by omega⟩, idx ⟨2 * r, by omega⟩, ?_⟩
    simp only [hpi_eq, hpj_eq, Equiv.apply_symm_apply]
    rwa [hsplit] at hsum

private lemma realOddKSum_pos_spec {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    (A : Fin (2 * r + 1) → Fin n → ℝ) :
    ((realOddKSum r n).eval (honestLinearOracle (concatK A)) = true ↔ HasKSum A) ∧
    (realOddKSum r n).countQueries (honestLinearOracle (concatK A)) ≤
      2 * (r * n) * Nat.clog 2 (n ^ r + 1) + 2 * (n ^ r - 1) +
        (2 * (r * n) * Nat.clog 2 (n ^ r + 1) + 2 * (n ^ r - 1) +
          (2 * (2 * r * n) * Nat.clog 2 (gpDiffCount (n ^ r) (oddKSumBlockSize r n) + 1) +
            2 * (gpDiffCount (n ^ r) (oddKSumBlockSize r n) - 1) +
            n * ((2 * gpGridSize (n ^ r) (oddKSumBlockSize r n) - 1) *
              (Nat.log 2 (oddKSumBlockSize r n * oddKSumBlockSize r n) + 2)))) := by
  set N := n ^ r
  set s := oddKSumBlockSize r n
  have hNr : 0 < N := Nat.pow_pos hn
  unfold realOddKSum
  rw [dite_eq_left ⟨hr, hn⟩]
  simp only [FreeM.eval_bind, FreeM.countQueries_bind, eval_weakenLinear, countQueries_weakenLinear]
  set x := concatK A
  set U₀ : Fin N → LinearQuery ((2 * r + 1) * n) r := fun i =>
    LinearQuery.sumCoords fun t : Fin r =>
      finProdFinEquiv (⟨t.val, by omega⟩, tupleEquiv r n i t)
  set V₀ : Fin N → LinearQuery ((2 * r + 1) * n) r := fun j =>
    LinearQuery.sumCoords fun t : Fin r =>
      finProdFinEquiv (⟨r + t.val, by omega⟩, tupleEquiv r n j t)
  set W : Fin n → LinearQuery ((2 * r + 1) * n) 1 := fun k =>
    LinearQuery.coord (finProdFinEquiv (⟨2 * r, by omega⟩, k))
  obtain ⟨hU_pw, hU_perm⟩ := eval_fredmanSort U₀ (realizableLexPerms ℝ U₀) x
    (lexRankPerm_mem_realizableLexPerms ℝ U₀ x)
  obtain ⟨hV_pw, hV_perm⟩ := eval_fredmanSort V₀ (realizableLexPerms ℝ V₀) x
    (lexRankPerm_mem_realizableLexPerms ℝ V₀ x)
  set ordU := (fredmanSort U₀ (realizableLexPerms ℝ U₀)).eval (honestLinearOracle x)
  set ordV := (fredmanSort V₀ (realizableLexPerms ℝ V₀)).eval (honestLinearOracle x)
  have hlen : ordU.length = N ∧ ordV.length = N :=
    ⟨hU_perm.length_eq.trans List.length_finRange, hV_perm.length_eq.trans List.length_finRange⟩
  rw [dite_eq_left hlen]
  set U : Fin N → LinearQuery ((2 * r + 1) * n) r := fun i => U₀ (ordU[i.val]'(by omega))
  set V : Fin N → LinearQuery ((2 * r + 1) * n) r := fun j => V₀ (ordV[j.val]'(by omega))
  set S_U : Finset (Fin ((2 * r + 1) * n)) := Finset.univ.filter fun idx =>
    0 ≤ (finProdFinEquiv.symm idx).fst.val ∧ (finProdFinEquiv.symm idx).fst.val < r
  set S_V : Finset (Fin ((2 * r + 1) * n)) := Finset.univ.filter fun idx =>
    r ≤ (finProdFinEquiv.symm idx).fst.val ∧ (finProdFinEquiv.symm idx).fst.val < 2 * r
  set S_UV : Finset (Fin ((2 * r + 1) * n)) := Finset.univ.filter fun idx =>
    0 ≤ (finProdFinEquiv.symm idx).fst.val ∧ (finProdFinEquiv.symm idx).fst.val < 2 * r
  obtain ⟨hgp_ev, hgp_q⟩ := gpThreeWaySearch_spec hr hNr U V W S_UV
    (fun _ _ => sumCoords_finProd_supp _ fun t => ⟨Nat.zero_le _, by dsimp only; omega⟩)
    (fun _ _ => sumCoords_finProd_supp _ fun t => ⟨Nat.zero_le _, by dsimp only; omega⟩)
    s (le_min hNr (le_max_left 1 _)) false (fun _ _ _ => true) x
    (mono_of_pairwise_lexLt hU_pw hlen.1) (mono_of_pairwise_lexLt hV_pw hlen.2)
    (fun h => absurd h Bool.false_ne_true) (fun _ _ _ _ => rfl)
  refine ⟨?_, ?_⟩
  · rw [hgp_ev]
    simpa only [true_and, U, V, U₀, V₀, W, x, LinearQuery.eval_sumCoords, LinearQuery.eval_coord,
      concatK_apply] using oddKSum_hasKSum_iff_threeWay A ordU ordV hU_perm hV_perm hlen.1 hlen.2
  · have hqU := countQueries_fredmanSort_realizable_le ℝ U₀ S_U
      (fun _ _ => sumCoords_finProd_supp _ fun t => ⟨Nat.zero_le _, t.isLt⟩) x
    have hqV := countQueries_fredmanSort_realizable_le ℝ V₀ S_V
      (fun _ _ => sumCoords_finProd_supp _ fun t => by dsimp only; omega) x
    rw [card_finProd_fst_Ico (by omega : r ≤ 2 * r + 1), Nat.sub_zero] at hqU
    rw [card_finProd_fst_Ico (by omega : 2 * r ≤ 2 * r + 1), show 2 * r - r = r by omega] at hqV
    rw [card_finProd_fst_Ico (by omega : 2 * r ≤ 2 * r + 1), Nat.sub_zero] at hgp_q
    simp only [Bool.false_eq_true, ↓reduceIte] at hgp_q
    exact Nat.add_le_add hqU (Nat.add_le_add hqV hgp_q)

/-- Correctness of the `(2 * k - 2)`-linear decision tree for odd Real `k`-SUM
(`k = 2 * r + 1 ≥ 3`, `r ≥ 1`). -/
theorem eval_realOddKSum {r n : ℕ} (hr : 1 ≤ r) (A : Fin (2 * r + 1) → Fin n → ℝ) :
    (realOddKSum r n).eval (honestLinearOracle (concatK A)) = true ↔ HasKSum A := by
  by_cases hn : 0 < n
  · exact (realOddKSum_pos_spec hr hn A).1
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    simp only [realOddKSum, lt_irrefl, and_false, ↓reduceDIte, FreeM.eval_pure,
      Bool.false_eq_true, false_iff, HasKSum, not_exists]
    exact fun idx => (idx ⟨0, by omega⟩).elim0

private lemma oddKSumScale_nonneg (r n : ℕ) : 0 ≤ oddKSumScale r n := by
  unfold oddKSumScale
  positivity

private lemma oddKSumBlockSize_sq_le {r n : ℕ} (hn : 2 ≤ n) :
    oddKSumBlockSize r n * oddKSumBlockSize r n ≤ n * logParam n := by
  have hL3 : 3 ≤ logParam n := three_le_logParam hn
  have hs : oddKSumBlockSize r n ≤ Nat.sqrt (n * logParam n) :=
    (min_le_right _ _).trans_eq (max_eq_right (Nat.le_sqrt.mpr (by nlinarith)))
  exact (Nat.mul_le_mul hs hs).trans (Nat.sqrt_le _)

private lemma oddKSum_stair_real_le {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) :
    ((n * ((2 * gpGridSize (n ^ r) (oddKSumBlockSize r n) - 1) *
      (Nat.log 2 (oddKSumBlockSize r n * oddKSumBlockSize r n) + 2)) : ℕ) : ℝ) ≤
      10 * oddKSumScale r n := by
  have hNr : 0 < n ^ r := Nat.pow_pos (by omega)
  set N := n ^ r
  set L := logParam n
  set s := oddKSumBlockSize r n
  set g := gpGridSize N s
  set X := oddKSumScale r n
  have hL3 : 3 ≤ L := three_le_logParam hn
  have hlog_ss : Nat.log 2 (s * s) + 2 ≤ 2 * L + 1 := by
    have : Nat.log 2 (s * s) ≤ Nat.log 2 (n * L) := Nat.log_mono_right (oddKSumBlockSize_sq_le hn)
    have : Nat.log 2 (n * L) < 2 * L := nat_log_mul_logParam_lt hn
    omega
  have hX_nn : 0 ≤ X := oddKSumScale_nonneg r n
  have hnL_le_X : (n : ℝ) * (L : ℝ) ≤ (5 / 4 : ℝ) * X := oddKSum_nL_le_X hr hn
  have h2L1 : 2 * (L : ℝ) + 1 ≤ (7 / 3 : ℝ) * (L : ℝ) := by
    have : (3 : ℝ) ≤ L := Nat.cast_le.mpr hL3
    linarith
  by_cases hN_le_sq : N ≤ Nat.sqrt (n * L)
  · have hs_eq : s = N := min_eq_left (hN_le_sq.trans (le_max_right 1 _))
    have hg1 : g = 1 := by
      unfold g gpGridSize
      rw [hs_eq]
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    have hnat : n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)) ≤ n * (2 * L + 1) := by
      rw [hg1]
      nlinarith
    have hr1 : ((n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)) : ℕ) : ℝ) ≤
        (n : ℝ) * (2 * (L : ℝ) + 1) := by exact_mod_cast hnat
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · push Not at hN_le_sq
    have hsq2 : 2 ≤ Nat.sqrt (n * L) := Nat.le_sqrt.mpr (by nlinarith)
    have hs_eq : s = Nat.sqrt (n * L) := by
      unfold s oddKSumBlockSize
      rw [max_eq_right (by omega : 1 ≤ Nat.sqrt (n * L)), min_eq_right hN_le_sq.le]
    have hsqrt_lt : Real.sqrt ((n : ℝ) * (L : ℝ)) < (s : ℝ) + 1 :=
      sqrt_mul_lt_succ_of_lt (hs_eq ▸ Nat.lt_succ_sqrt (n * L))
    have hs_lower : (2 / 3 : ℝ) * Real.sqrt ((n : ℝ) * (L : ℝ)) ≤ (s : ℝ) := by
      have : (2 : ℝ) ≤ s := Nat.cast_le.mpr (hs_eq ▸ hsq2)
      linarith
    have hnat : n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)) ≤
        n * (2 * (N / s) + 1) * (2 * L + 1) := by
      have hg_le : g ≤ N / s + 1 := gpGridSize_le_div_add_one (by omega)
      rw [mul_assoc]
      gcongr
      omega
    have hr1 : ((n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)) : ℕ) : ℝ) ≤
        (n : ℝ) * (2 * ((N / s : ℕ) : ℝ) + 1) * (2 * (L : ℝ) + 1) := by exact_mod_cast hnat
    have hdiv_sqrt := div_le_mul_div_of_lower (N := N) (α := 2 / 3) (β := 3 / 2)
      (by norm_num) (by positivity) (by norm_num) hs_lower
    have hA : 2 * ((N / s : ℕ) : ℝ) + 1 ≤
        3 * ((N : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) + 1 := by linarith
    have hstep1 : (n : ℝ) * (2 * ((N / s : ℕ) : ℝ) + 1) * (2 * (L : ℝ) + 1) ≤
        (n : ℝ) * (3 * ((N : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) + 1) * ((7 / 3 : ℝ) * L) := by
      gcongr
    have hmul_div : (n : ℝ) * ((N : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) * (L : ℝ) = X :=
      mul_div_sqrt_mul_eq (by positivity) (by positivity)
    have hstep2 : (n : ℝ) * (3 * ((N : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) + 1) *
          ((7 / 3 : ℝ) * L) =
        7 * ((n : ℝ) * ((N : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) * L) +
        (7 / 3 : ℝ) * ((n : ℝ) * L) := by ring
    linarith

/-- Bundled ceiling-log and difference-count bounds for odd `k`-SUM (`r ≥ 1`, `n ≥ 2`). -/
private structure OddKSumClogBounds (r n : ℕ) : Prop where
  diff_count_le : gpDiffCount (n ^ r) (oddKSumBlockSize r n) ≤ 2 * n ^ r * oddKSumBlockSize r n
  clog_N_le : Nat.clog 2 (n ^ r + 1) ≤ r * logParam n
  clog_diff_le : Nat.clog 2 (gpDiffCount (n ^ r) (oddKSumBlockSize r n) + 1) ≤
    2 * r * logParam n + 1

private lemma oddKSum_clog_bounds {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) :
    OddKSumClogBounds r n := by
  set N := n ^ r
  set L := logParam n
  set s := oddKSumBlockSize r n
  have hs_le_N : s ≤ N := min_le_left _ _
  have hm_le : gpDiffCount N s ≤ 2 * N * s :=
    gpDiffCount_le_two_mul (le_min (Nat.pow_pos (by omega)) (le_max_left 1 _)) hs_le_N
  have hclog_N : Nat.clog 2 (N + 1) ≤ r * L := by
    have h1 : n + 1 ≤ 2 ^ L := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
      unfold L logParam
      omega
    have : N + 1 ≤ (n + 1) ^ r := Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega)
    nat_log
  have hclog_m : Nat.clog 2 (gpDiffCount N s + 1) ≤ 2 * r * L + 1 := by
    have hm2 : gpDiffCount N s + 1 ≤ 2 * (N + 1) * (N + 1) := by nlinarith
    have : 1 + r * L + r * L = 2 * r * L + 1 := by ring
    nat_log
  exact ⟨hm_le, hclog_N, hclog_m⟩

private lemma oddKSum_real_bound_core {r n q : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    (hq : q ≤ 2 * (r * n) * Nat.clog 2 (n ^ r + 1) + 2 * (n ^ r - 1) +
      (2 * (r * n) * Nat.clog 2 (n ^ r + 1) + 2 * (n ^ r - 1) +
        (2 * (2 * r * n) * Nat.clog 2 (gpDiffCount (n ^ r) (oddKSumBlockSize r n) + 1) +
          2 * (gpDiffCount (n ^ r) (oddKSumBlockSize r n) - 1) +
          n * ((2 * gpGridSize (n ^ r) (oddKSumBlockSize r n) - 1) *
            (Nat.log 2 (oddKSumBlockSize r n * oddKSumBlockSize r n) + 2))))) :
    (q : ℝ) ≤ (32 * (r : ℝ) ^ 2 + 24) * (n : ℝ) ^ ((2 * r + 1 : ℝ) / 2) *
      Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  set N := n ^ r
  set L := logParam n
  set s := oddKSumBlockSize r n
  set X := oddKSumScale r n
  have hL3 : 3 ≤ L := three_le_logParam hn
  have hcb := oddKSum_clog_bounds hr hn
  have hX_eq : (N : ℝ) * Real.sqrt ((n : ℝ) * (L : ℝ)) = X := by
    unfold X oddKSumScale
    rw [Real.sqrt_mul (by positivity)]
    ring
  have hX_nn : 0 ≤ X := oddKSumScale_nonneg r n
  have hnL_le_X : (n : ℝ) * (L : ℝ) ≤ (5 / 4 : ℝ) * X := oddKSum_nL_le_X hr hn
  have hN_le_X : (N : ℝ) ≤ (1 / 2 : ℝ) * X := by
    have hsq_ge : (2 : ℝ) ≤ Real.sqrt ((n : ℝ) * (L : ℝ)) :=
      Real.le_sqrt (by norm_num) (by positivity) |>.mpr (by cast_nlinarith)
    nlinarith [hX_eq, Nat.cast_nonneg (α := ℝ) N]
  have hsq_real : (s : ℝ) ≤ Real.sqrt ((n : ℝ) * (L : ℝ)) :=
    nat_le_sqrt_mul_of_sq_le (oddKSumBlockSize_sq_le hn)
  have htot_nat : q ≤ (12 * r ^ 2 * (n * L) + 4 * r * n) + (4 * N + 4 * (N * s)) +
      n * ((2 * gpGridSize N s - 1) * (Nat.log 2 (s * s) + 2)) := by
    have h1 := Nat.mul_le_mul_left (2 * (r * n)) hcb.clog_N_le
    have h2 := Nat.mul_le_mul_left (2 * (2 * r * n)) hcb.clog_diff_le
    have h3 : gpDiffCount N s - 1 ≤ 2 * N * s := (Nat.sub_le _ 1).trans hcb.diff_count_le
    have h4 : N - 1 ≤ N := Nat.sub_le N 1
    nlinarith
  have htot_r : (q : ℝ) ≤
      (12 * (r : ℝ) ^ 2 * ((n : ℝ) * (L : ℝ)) + 4 * (r : ℝ) * (n : ℝ)) +
      (4 * (N : ℝ) + 4 * ((N : ℝ) * (s : ℝ))) +
      ((n * ((2 * gpGridSize N s - 1) * (Nat.log 2 (s * s) + 2)) : ℕ) : ℝ) := by
    exact_mod_cast htot_nat
  have h4rn : 3 * (4 * (r : ℝ) * (n : ℝ)) ≤ 4 * ((r : ℝ) ^ 2 * ((n : ℝ) * (L : ℝ))) := by
    exact_mod_cast (by nlinarith [Nat.mul_le_mul (show r ≤ r ^ 2 by nlinarith) hL3] :
      3 * (4 * r * n) ≤ 4 * (r ^ 2 * (n * L)))
  have h4Ns : 4 * ((N : ℝ) * (s : ℝ)) ≤ 4 * X := by
    nlinarith [hX_eq, hsq_real, Nat.cast_nonneg (α := ℝ) N]
  have hq_X : (q : ℝ) ≤ (20 * (r : ℝ) ^ 2 + 16) * X := by
    have h1 : (40 / 3 : ℝ) * ((r : ℝ) ^ 2 * ((n : ℝ) * (L : ℝ))) ≤ 20 * ((r : ℝ) ^ 2 * X) := by
      nlinarith [hnL_le_X, sq_nonneg (r : ℝ), hX_nn]
    linarith [oddKSum_stair_real_le hr hn]
  rw [show ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) by norm_cast, real_rpow_odd_half]
  have hL_logb := sqrt_logParam_le_five_fourths_logb hn
  unfold X oddKSumScale at hq_X
  rw [Nat.cast_pow] at hq_X
  calc (q : ℝ) ≤ (20 * (r : ℝ) ^ 2 + 16) * ((n : ℝ) ^ r * Real.sqrt n * Real.sqrt L) := hq_X
    _ ≤ (20 * (r : ℝ) ^ 2 + 16) * ((n : ℝ) ^ r * Real.sqrt n *
          ((5 / 4 : ℝ) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)))) := by gcongr
    _ ≤ (32 * (r : ℝ) ^ 2 + 24) * ((n : ℝ) ^ r * Real.sqrt n) *
          Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
        nlinarith [show 0 ≤ (n : ℝ) ^ r * Real.sqrt n *
          Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) by positivity, sq_nonneg (r : ℝ)]

/-- Sub-`n^{⌈k/2⌉}` query bound for odd Real `k`-SUM (`k = 2 * r + 1`):
at most `(32 * r ^ 2 + 24) * n ^ ((2 * r + 1) / 2) * √(log₂ (n + 2))` ternary `(2 * k - 2)`-linear
queries for all `r` and `n` (beating the `Ω(n^{(k + 1) / 2})` `k`-linear barrier by
`Ω(√(n / log n))` for every odd `k ≥ 3`, and `0` queries at `r = 0`). -/
theorem countQueries_realOddKSum_le {r n : ℕ} (A : Fin (2 * r + 1) → Fin n → ℝ) :
    ((realOddKSum r n).countQueries (honestLinearOracle (concatK A)) : ℝ) ≤
      (32 * (r : ℝ) ^ 2 + 24) * (n : ℝ) ^ ((2 * r + 1 : ℝ) / 2) *
        Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  by_cases h : 1 ≤ r ∧ 0 < n
  · obtain ⟨hr, hn⟩ := h
    match n with
    | 0 => omega
    | 1 =>
      have hq := (realOddKSum_pos_spec hr (by omega : 0 < 1) A).2
      have h1 : (realOddKSum r 1).countQueries (honestLinearOracle (concatK A)) ≤ 4 * r + 2 := by
        have hs : oddKSumBlockSize r 1 = 1 := by
          simpa only [oddKSumBlockSize, one_pow] using min_eq_left (le_max_left 1 _)
        simp only [gpDiffCount, gpGridSize, hs, one_pow, mul_one, Nat.add_sub_cancel, Nat.div_one,
          Nat.sub_self, mul_zero, zero_add, show Nat.clog 2 2 = 1 by decide,
          show Nat.clog 2 1 = 0 by decide, show Nat.log 2 1 = 0 by decide] at hq
        omega
      have hsqrt := one_le_sqrt_logb_add_two 1
      simp only [Nat.cast_one, Real.one_rpow, mul_one] at hsqrt ⊢
      cast_nlinarith [sq_nonneg ((r : ℝ) - 1)]
    | n + 2 =>
      exact oddKSum_real_bound_core hr (by omega) (realOddKSum_pos_spec hr (by omega) A).2
  · simp only [realOddKSum, h, ↓reduceDIte, FreeM.countQueries_pure, Nat.cast_zero]
    positivity

end OddKSum

end Cslib.Query.ThreeSum
