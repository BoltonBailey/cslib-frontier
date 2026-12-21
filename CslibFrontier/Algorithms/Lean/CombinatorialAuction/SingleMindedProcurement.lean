/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.SetCover.Greedy
public import CslibFrontier.GameTheory.Mechanism.Frugality
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Foundations.Data.List.ArgMin

/-!
# Greedy set-cover procurement mechanism for single-minded suppliers

This module formalizes the mechanism-design and approximation step of Exercise 11.9(b) of
[BlumrosenNisan2007] (Chapter 11, p. 299); it is **not** a machine-level polynomial-time theorem
(the polynomial-time clause of Exercise 11.9(b) remains open under issue `#7789`). It builds
directly on the weighted set-cover greedy algorithm in `Cslib.Algorithms.Lean.SetCover` (which
covers part (a), the `(1 + log m)`-approximation bound) and the procurement mechanism framework in
`Cslib.GameTheory.Mechanism.Frugality`.

## Precision notes on the printed source

1. **Printed `argmax` typo in Exercise 11.9(a) (p. 299):** [BlumrosenNisan2007] prints
   `j ∈ argmax_k v_k / |R ∩ S_k|` in the greedy loop for minimizing total procurement cost; this
   should be `argmin_k v_k / |R ∩ S_k|` (minimizing cost per newly covered item, as implemented by
   `SetCover.bestSet` and `SetCover.greedy`).
2. **No-monopoly assumption for finite critical payments:** if some supplier `i` is the unique
   supplier covering some element `a ∈ U`, then `i` is selected by `SetCover.greedy` for every
   cost bid `z ≥ 0` and no finite critical payment exists. Under the monopoly-free condition
   `IsMonopolyFree (setCoverFamily S U)` (every `N \ {i}` still covers `U`), every winning
   supplier has a finite, explicitly computable critical payment `greedyCriticalValue`.
3. **No machine-level running-time claim:** the greedy allocation and critical-payment rules are
   pure Lean functions; machine polynomial-time complexity remains open under issue `#7789`.

## Main definitions

* `Cslib.Algorithms.Lean.CombinatorialAuction.setCoverFamily`: the feasible family of subsets
  `C ⊆ N` covering `U` via `S`.
* `Cslib.Algorithms.Lean.CombinatorialAuction.greedyCriticalValueLoop`,
  `Cslib.Algorithms.Lean.CombinatorialAuction.greedyCriticalValue`: explicit critical-value payment
  for supplier `i`, computed as the maximum of `|S i ∩ R| * (w j / |S j ∩ R|)` over rounds `(R, j)`
  of `SetCover.greedy` run without supplier `i`.
* `Cslib.Algorithms.Lean.CombinatorialAuction.greedyProcurementMechanism`: the greedy
  `ProcurementMechanism N (setCoverFamily S U)` paying `greedyCriticalValue` to winning suppliers
  and `0` to losers.

## Main results

* `Cslib.Algorithms.Lean.CombinatorialAuction.mem_greedy_of_le_of_subset`,
  `Cslib.Algorithms.Lean.CombinatorialAuction.mem_greedy_of_le`: bundle-and-cost monotonicity and
  cost monotonicity of `SetCover.greedy`.
* `Cslib.Algorithms.Lean.CombinatorialAuction.mem_greedy_of_lt_greedyCriticalValue`,
  `Cslib.Algorithms.Lean.CombinatorialAuction.notMem_greedy_of_greedyCriticalValue_lt`,
  `Cslib.Algorithms.Lean.CombinatorialAuction.sSup_winningBids_eq_greedyCriticalValue`: exact
  threshold and supremum characterization of `greedyCriticalValue`.
* `Cslib.Algorithms.Lean.CombinatorialAuction.greedyProcurementMechanism_isDSIC`,
  `Cslib.Algorithms.Lean.CombinatorialAuction.greedyProcurementMechanism_isIR`,
  `Cslib.Algorithms.Lean.CombinatorialAuction.greedyProcurementMechanism_losersPaidZero`:
  truthfulness, individual rationality, and loser-zero-payment normalization (**Exercise 11.9(b)**,
  [BlumrosenNisan2007], p. 299).
* `Cslib.Algorithms.Lean.CombinatorialAuction.greedyProcurementMechanism_isDSIC_bundle`:
  truthfulness extends to single-minded suppliers that may also under-report any deliverable
  sub-bundle `S' ⊆ S i`.
* `Cslib.Algorithms.Lean.CombinatorialAuction.greedyProcurementMechanism_cost_le_harmonic_mul`,
  `Cslib.Algorithms.Lean.CombinatorialAuction.greedyProcurementMechanism_cost_le_one_add_log_mul`:
  `H(|U|)` and `(1 + log |U|)` cost-approximation guarantees reused from `SetCover.Greedy`.

## References

* [L. Blumrosen and N. Nisan, *Combinatorial Auctions*][BlumrosenNisan2007], Chapter 11,
  Exercise 11.9, p. 299.
-/

public section

namespace Cslib.Algorithms.Lean.CombinatorialAuction

open Finset
open Cslib.Algorithms.Lean.SetCover
open Cslib.GameTheory.Mechanism.Frugality

/-! ### List `argmin` perturbation lemmas -/

section ArgminHelpers

/-- When candidate `i` becomes at least as eligible and no costlier, while all other candidates
keep identical eligibility and cost, `i` winning implies `i` still wins. -/
private theorem argmin_filter_update_eq_self {α β : Type*} [LinearOrder β]
    {J : List α} {p₁ p₂ : α → Bool} {f₁ f₂ : α → β} {i : α}
    (hp_ne : ∀ k ≠ i, p₁ k = p₂ k) (hf_ne : ∀ k ≠ i, f₁ k = f₂ k)
    (hp_i : p₁ i = true → p₂ i = true) (hf_i : p₁ i = true → f₂ i ≤ f₁ i)
    (h1 : (J.filter p₁).argmin f₁ = some i) :
    (J.filter p₂).argmin f₂ = some i := by
  classical
  have hpi : p₁ i = true := (List.mem_filter.1 (List.argmin_mem h1)).2
  induction J with
  | nil => simp at h1
  | cons x t ih =>
    by_cases hxi : x = i
    · subst hxi
      simp only [List.filter_cons, hp_i hpi, ↓reduceIte, List.argmin_cons]
      cases h2 : (t.filter p₂).argmin f₂ with
      | none => rfl
      | some c =>
        have hle : f₂ x ≤ f₂ c := if hcx : c = x then hcx ▸ le_rfl else
          (hf_i hpi).trans <| (List.le_of_mem_argmin (List.mem_filter.2
            ⟨List.mem_cons_of_mem _ (List.mem_filter.1 (List.argmin_mem h2)).1,
              (hp_ne c hcx).trans (List.mem_filter.1 (List.argmin_mem h2)).2⟩) h1).trans_eq
            (hf_ne c hcx)
        simp [not_lt.2 hle]
    · cases hpx : p₁ x <;> simp only [List.filter_cons, ← hp_ne x hxi, hpx,
        Bool.false_eq_true, ↓reduceIte, List.argmin_cons] at h1 ⊢
      · exact ih h1
      · cases h1t : (t.filter p₁).argmin f₁ with
        | none => simp [h1t, hxi] at h1
        | some c =>
          simp only [h1t] at h1
          split_ifs at h1 with hlt
          · obtain rfl := Option.some.inj h1
            simp [ih h1t, (hf_i hpi).trans_lt (hf_ne x hxi ▸ hlt)]
          · exact absurd (Option.some.inj h1) hxi

end ArgminHelpers

/-! ### Monotonicity of greedy set cover -/

section Monotonicity

variable {N M : Type*} [DecidableEq N] [DecidableEq M]

private theorem bestSet_filter_ne_congr {S₁ S₂ : N → Finset M} {w₁ w₂ : N → ℝ} {J : List N}
    {R : Finset M} {i : N} (hS : ∀ k ≠ i, S₁ k = S₂ k) (hw : ∀ k ≠ i, w₁ k = w₂ k) :
    bestSet S₁ w₁ (J.filter (· ≠ i)) R = bestSet S₂ w₂ (J.filter (· ≠ i)) R := by
  unfold bestSet
  rw [List.filter_congr (q := fun x => decide (S₂ x ∩ R).Nonempty) fun x hx => by
    simp [hS x (of_decide_eq_true (List.mem_filter.1 hx).2)]]
  exact List.argmin_congr_mem (J.filter (· ≠ i)) _ (fun _ hx => (List.mem_filter.1 hx).1)
    fun x hx => by simp [costPerUncovered, hS x (of_decide_eq_true (List.mem_filter.1 hx).2),
      hw x (of_decide_eq_true (List.mem_filter.1 hx).2)]

private theorem bestSet_eq_self_or_of_congr {S₁ S₂ : N → Finset M} {w₁ w₂ : N → ℝ}
    (J : List N) (R : Finset M) (i : N)
    (hS : ∀ k ≠ i, S₁ k = S₂ k) (hw : ∀ k ≠ i, w₁ k = w₂ k) :
    bestSet S₁ w₁ J R = some i ∨ bestSet S₁ w₁ J R = bestSet S₂ w₂ (J.filter (· ≠ i)) R := by
  have haux (l : List N) (f : N → ℝ) :
      l.argmin f = some i ∨ l.argmin f = (l.filter (· ≠ i)).argmin f := by
    induction l with
    | nil => exact .inr rfl
    | cons x t ih =>
      simp only [List.argmin_cons, List.filter_cons]
      split_ifs with hxi
      · rw [List.argmin_cons]
        rcases ih with h | h
        · by_cases hlt : f i < f x
          · exact .inl (by simp only [h, hlt, ↓reduceIte])
          · cases h0 : (t.filter (· ≠ i)).argmin f with
            | none => exact .inr (by simp only [h, hlt, ↓reduceIte])
            | some c => exact .inr (by simp only [h, hlt, ↓reduceIte,
                not_lt.2 ((not_lt.1 hlt).trans
                  (List.le_of_mem_argmin (List.mem_filter.1 (List.argmin_mem h0)).1 h))])
        · exact .inr (by rw [h])
      · obtain rfl : x = i := by simpa using hxi
        cases h : t.argmin f with
        | none => exact .inl rfl
        | some c =>
          by_cases hlt : f c < f x
          · simpa only [hlt, ↓reduceIte, ← h] using ih
          · exact .inl (by simp only [hlt, ↓reduceIte])
  rw [← bestSet_filter_ne_congr hS hw, bestSet, bestSet]
  simpa only [List.filter_filter, Bool.and_comm] using
    haux (J.filter fun x => decide (S₁ x ∩ R).Nonempty) (costPerUncovered S₁ w₁ R)

/-- **Bundle-and-cost monotonicity of `greedyLoop`** ([BlumrosenNisan2007], Exercise 11.9(b),
p. 299): if candidate `i` is selected by `SetCover.greedyLoop`, then weakly decreasing `i`'s cost
(while keeping it nonnegative) and weakly enlarging `i`'s bundle `S i ⊆ S'` preserves `i`'s
selection. -/
private theorem mem_greedyLoop_of_le_of_subset {S : N → Finset M} {w : N → ℝ} {J : List N}
    {i : N} {S' : Finset M} {c' : ℝ}
    (hc' : 0 ≤ c') (hle : c' ≤ w i) (hsub : S i ⊆ S') :
    ∀ {k : ℕ} {R : Finset M},
      i ∈ greedyLoop S w J k R →
      i ∈ greedyLoop (Function.update S i S') (Function.update w i c') J k R := by
  set S₂ := Function.update S i S'
  set w₂ := Function.update w i c'
  intro k R h
  fun_induction greedyLoop S w J k R with
  | case1 | case2 => simp at h
  | case3 k R j hbest ih =>
    unfold greedyLoop
    by_cases hji : j = i
    · subst hji
      simp [show bestSet S₂ w₂ J R = some j from argmin_filter_update_eq_self
        (fun _ hx => by simp [S₂, Function.update_of_ne hx])
        (fun _ hx => by simp [costPerUncovered, S₂, w₂, Function.update_of_ne hx])
        (fun h1 => decide_eq_true <| by
          simpa [S₂] using (of_decide_eq_true h1).mono (Finset.inter_subset_inter_right hsub))
        (fun h1 => by
          simp only [costPerUncovered, S₂, w₂, Function.update_self]
          exact (div_le_div_of_nonneg_left hc' (Nat.cast_pos.2 (of_decide_eq_true h1).card_pos)
            (Nat.cast_le.2 (Finset.card_le_card (Finset.inter_subset_inter_right hsub)))).trans
            (div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)))
        hbest]
    · rcases bestSet_eq_self_or_of_congr (S₁ := S₂) (w₁ := w₂) (S₂ := S) (w₂ := w) J R i
        (fun _ hx => Function.update_of_ne hx _ _) (fun _ hx => Function.update_of_ne hx _ _)
        with h2 | h2
      · simp [h2]
      · rw [← (bestSet_eq_self_or_of_congr (S₁ := S) (w₁ := w) (S₂ := S) (w₂ := w) J R i
          (fun _ _ => rfl) (fun _ _ => rfl)).resolve_left (by simp [hbest, hji]), hbest] at h2
        simp only [h2, S₂, Function.update_of_ne hji, List.mem_cons]
        exact .inr (ih ((List.mem_cons.1 h).resolve_left (Ne.symm hji)))

/-- **Bundle-and-cost monotonicity of `SetCover.greedy`** ([BlumrosenNisan2007], Exercise 11.9(b),
p. 299). -/
theorem mem_greedy_of_le_of_subset {S : N → Finset M} {w : N → ℝ} {J : List N} {U : Finset M}
    {i : N} {S' : Finset M} {c' : ℝ}
    (hc' : 0 ≤ c') (hle : c' ≤ w i) (hsub : S i ⊆ S')
    (hi : i ∈ greedy S w J U) :
    i ∈ greedy (Function.update S i S') (Function.update w i c') J U :=
  mem_greedyLoop_of_le_of_subset hc' hle hsub hi

/-- **Cost monotonicity of `SetCover.greedy`** ([BlumrosenNisan2007], Exercise 11.9(b), p. 299):
for fixed bundles `S`, lowering supplier `i`'s nonnegative bid preserves winning. -/
theorem mem_greedy_of_le {S : N → Finset M} {w : N → ℝ} {J : List N} {U : Finset M}
    {i : N} {c' : ℝ} (hc' : 0 ≤ c') (hle : c' ≤ w i)
    (hi : i ∈ greedy S w J U) :
    i ∈ greedy S (Function.update w i c') J U := by
  simpa only [Function.update_eq_self] using
    mem_greedy_of_le_of_subset hc' hle Finset.Subset.rfl hi

end Monotonicity

/-! ### Explicit critical-value formula for greedy set-cover procurement -/

section CriticalValue

variable {N M : Type*} [DecidableEq N] [DecidableEq M]

/-- Recursive computation of supplier `i`'s critical value along `k` rounds of `SetCover.greedy`
run without supplier `i` (`J.filter (· ≠ i)`): takes the maximum over every round `(R, j)` of
`|S i ∩ R| * costPerUncovered S w R j` ([BlumrosenNisan2007], Exercise 11.9(b), p. 299). -/
@[expose] noncomputable def greedyCriticalValueLoop (S : N → Finset M) (w : N → ℝ) (J : List N)
    (i : N) : ℕ → Finset M → ℝ
  | 0, _ => 0
  | k + 1, R =>
    match bestSet S w (J.filter (· ≠ i)) R with
    | none => 0
    | some j =>
      max ((S i ∩ R).card * costPerUncovered S w R j)
        (greedyCriticalValueLoop S w J i k (R \ S j))

/-- The **critical value** of supplier `i` in greedy set-cover procurement
([BlumrosenNisan2007], Exercise 11.9(b), p. 299): the highest cost bid at which `i` can beat the
greedy run without `i` in some round before all of `S i` is covered. -/
@[expose] noncomputable def greedyCriticalValue (S : N → Finset M) (w : N → ℝ) (J : List N)
    (U : Finset M) (i : N) : ℝ :=
  greedyCriticalValueLoop S w J i U.card U

/-- `greedyCriticalValueLoop` does not depend on supplier `i`'s own cost bid `w i`. -/
private theorem greedyCriticalValueLoop_update_cost (S : N → Finset M) (w : N → ℝ) (J : List N)
    (i : N) (z : ℝ) :
    ∀ k R, greedyCriticalValueLoop S (Function.update w i z) J i k R =
      greedyCriticalValueLoop S w J i k R := by
  intro k R
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [greedyCriticalValueLoop, greedyCriticalValueLoop,
      bestSet_filter_ne_congr (fun _ _ => rfl) (fun _ hx => Function.update_of_ne hx _ _)]
    cases h : bestSet S w (J.filter (· ≠ i)) R with
    | none => rfl
    | some j => simp only [costPerUncovered, Function.update_of_ne
        (of_decide_eq_true (List.mem_filter.1 (bestSet_spec h).1).2), ih]

/-- `greedyCriticalValue` is independent of supplier `i`'s own cost bid. -/
@[simp]
theorem greedyCriticalValue_update_cost (S : N → Finset M) (w : N → ℝ) (J : List N)
    (U : Finset M) (i : N) (z : ℝ) :
    greedyCriticalValue S (Function.update w i z) J U i = greedyCriticalValue S w J U i :=
  greedyCriticalValueLoop_update_cost S w J i z U.card U

/-- `greedyCriticalValueLoop` is nonnegative whenever all other candidates have nonnegative cost. -/
private theorem greedyCriticalValueLoop_nonneg {S : N → Finset M} {w : N → ℝ} {J : List N} {i : N}
    (hw : ∀ j ∈ J, j ≠ i → 0 ≤ w j) (k : ℕ) (R : Finset M) :
    0 ≤ greedyCriticalValueLoop S w J i k R := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    cases h : bestSet S w (J.filter (· ≠ i)) R <;> simp only [greedyCriticalValueLoop, h]
    · exact le_rfl
    · obtain ⟨hjJ, hji⟩ := List.mem_filter.1 (bestSet_spec h).1
      exact le_max_of_le_left <| mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (hw _ hjJ (of_decide_eq_true hji)) (Nat.cast_nonneg _))

/-- `greedyCriticalValue` is nonnegative on nonnegative cost profiles. -/
theorem greedyCriticalValue_nonneg {S : N → Finset M} {w : N → ℝ} {J : List N} {U : Finset M}
    {i : N} (hw : ∀ j ∈ J, j ≠ i → 0 ≤ w j) :
    0 ≤ greedyCriticalValue S w J U i :=
  greedyCriticalValueLoop_nonneg hw U.card U

/-- `greedyCriticalValueLoop` is monotone in supplier `i`'s declared bundle `S i`. -/
private theorem greedyCriticalValueLoop_mono_bundle {S : N → Finset M} {w : N → ℝ} {J : List N}
    {i : N}
    (hw : ∀ j ∈ J, j ≠ i → 0 ≤ w j) {S' : Finset M} (hsub : S' ⊆ S i) :
    ∀ k R, greedyCriticalValueLoop (Function.update S i S') w J i k R ≤
      greedyCriticalValueLoop S w J i k R := by
  intro k R
  induction k generalizing R with
  | zero => exact le_rfl
  | succ k ih =>
    rw [greedyCriticalValueLoop, greedyCriticalValueLoop,
      bestSet_filter_ne_congr (fun _ hx => Function.update_of_ne hx _ _) (fun _ _ => rfl)]
    cases h : bestSet S w (J.filter (· ≠ i)) R with
    | none => exact le_rfl
    | some j =>
      obtain ⟨hjJ, hji⟩ := List.mem_filter.1 (bestSet_spec h).1
      simp only [Function.update_of_ne (of_decide_eq_true hji), Function.update_self,
        costPerUncovered]
      exact max_le_max (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 (Finset.card_le_card (Finset.inter_subset_inter_right hsub)))
        (div_nonneg (hw j hjJ (of_decide_eq_true hji)) (Nat.cast_nonneg _))) (ih _)

/-- `greedyCriticalValue` is monotone in supplier `i`'s declared bundle `S i`. -/
theorem greedyCriticalValue_mono_bundle {S : N → Finset M} {w : N → ℝ} {J : List N} {U : Finset M}
    {i : N} (hw : ∀ j ∈ J, j ≠ i → 0 ≤ w j) {S' : Finset M} (hsub : S' ⊆ S i) :
    greedyCriticalValue (Function.update S i S') w J U i ≤ greedyCriticalValue S w J U i :=
  greedyCriticalValueLoop_mono_bundle hw hsub U.card U

/-- Below-threshold winning for `greedyLoop`. -/
private theorem mem_greedyLoop_of_lt_greedyCriticalValueLoop {S : N → Finset M} {w : N → ℝ}
    {J : List N}
    {i : N} (hiJ : i ∈ J) {z : ℝ} (hz : 0 ≤ z) :
    ∀ {k : ℕ} {R : Finset M},
      z < greedyCriticalValueLoop S w J i k R →
      i ∈ greedyLoop S (Function.update w i z) J k R := by
  intro k R h
  induction k generalizing R with
  | zero => exact absurd h (not_lt.2 hz)
  | succ k ih =>
    cases hno : bestSet S w (J.filter (· ≠ i)) R <;> simp only [greedyCriticalValueLoop, hno] at h
    · exact absurd h (not_lt.2 hz)
    · rename_i j
      unfold greedyLoop
      rcases bestSet_eq_self_or_of_congr (S₁ := S) (w₁ := Function.update w i z) (S₂ := S) (w₂ := w)
        J R i (fun _ _ => rfl) (fun _ hx => Function.update_of_ne hx _ _) with h_i | h_eq
      · simp [h_i]
      · rw [h_eq.trans hno]
        refine List.mem_cons_of_mem j (ih <| (lt_max_iff.1 h).resolve_left <| not_lt.2 ?_)
        rcases (S i ∩ R).eq_empty_or_nonempty with h0 | hiR
        · simpa [h0] using hz
        · have hmin := (bestSet_spec (h_eq.trans hno)).2.2 i hiJ hiR
          simp only [costPerUncovered, Function.update_of_ne
            (of_decide_eq_true (List.mem_filter.1 (bestSet_spec hno).1).2),
            Function.update_self] at hmin
          exact (le_div_iff₀' (Nat.cast_pos.2 hiR.card_pos)).1 hmin

/-- Above-threshold losing for `greedyLoop`. -/
private theorem notMem_greedyLoop_of_greedyCriticalValueLoop_lt {S : N → Finset M} {w : N → ℝ}
    {J : List N}
    {i : N} {z : ℝ} :
    ∀ {k : ℕ} {R : Finset M},
      R.card ≤ k →
      (∀ a ∈ R, ∃ j ∈ J, j ≠ i ∧ a ∈ S j) →
      greedyCriticalValueLoop S w J i k R < z →
      i ∉ greedyLoop S (Function.update w i z) J k R := by
  intro k R hRk hcov hlt
  induction k generalizing R with
  | zero => simp [greedyLoop]
  | succ k ih =>
    cases hno : bestSet S w (J.filter (· ≠ i)) R <;>
      simp only [greedyCriticalValueLoop, hno] at hlt
    · have hRe : R = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => by
        obtain ⟨j, hjJ, hji, haj⟩ := hcov a ha
        exact Finset.notMem_empty a (bestSet_eq_none_iff.1 hno j
          (List.mem_filter.2 ⟨hjJ, decide_eq_true hji⟩) ▸ Finset.mem_inter.2 ⟨haj, ha⟩)
      rw [greedyLoop, bestSet_eq_none_iff.2 fun j _ => by simp [hRe]]
      simp
    · rename_i j
      obtain ⟨hlt_here, hlt_later⟩ := max_lt_iff.1 hlt
      obtain ⟨hj_filt, hjR, _⟩ := bestSet_spec hno
      have hji : j ≠ i := of_decide_eq_true (List.mem_filter.1 hj_filt).2
      rcases bestSet_eq_self_or_of_congr (S₁ := S) (w₁ := Function.update w i z) (S₂ := S) (w₂ := w)
        J R i (fun _ _ => rfl) (fun _ hx => Function.update_of_ne hx _ _) with h_i | h_eq
      · obtain ⟨_, hiR, hi_min⟩ := bestSet_spec h_i
        have hle := hi_min j (List.mem_filter.1 hj_filt).1 hjR
        simp only [costPerUncovered, Function.update_self,
          Function.update_of_ne hji] at hle hlt_here
        linarith [(div_le_iff₀' (Nat.cast_pos.2 hiR.card_pos)).1 hle]
      · have hcard : (R \ S j).card ≤ k := by
          have := Finset.card_sdiff_add_card_inter R (S j)
          have := (Finset.inter_comm R (S j) ▸ hjR).card_pos
          omega
        rw [greedyLoop, h_eq.trans hno]
        simp [hji.symm, ih hcard (fun a ha => hcov a (Finset.mem_sdiff.1 ha).1) hlt_later]

/-- **Below-threshold winning for `SetCover.greedy`**. -/
theorem mem_greedy_of_lt_greedyCriticalValue {S : N → Finset M} {w : N → ℝ} {J : List N}
    {U : Finset M} {i : N} (hiJ : i ∈ J) {z : ℝ} (hz : 0 ≤ z)
    (hlt : z < greedyCriticalValue S w J U i) :
    i ∈ greedy S (Function.update w i z) J U :=
  mem_greedyLoop_of_lt_greedyCriticalValueLoop hiJ hz hlt

/-- **Above-threshold losing for `SetCover.greedy`**. -/
theorem notMem_greedy_of_greedyCriticalValue_lt {S : N → Finset M} {w : N → ℝ} {J : List N}
    {U : Finset M} {i : N} (hcov : ∀ a ∈ U, ∃ j ∈ J, j ≠ i ∧ a ∈ S j) {z : ℝ}
    (hlt : greedyCriticalValue S w J U i < z) :
    i ∉ greedy S (Function.update w i z) J U :=
  notMem_greedyLoop_of_greedyCriticalValueLoop_lt le_rfl hcov hlt

/-- **Critical value as supremum of winning bids** ([BlumrosenNisan2007], Exercise 11.9(b),
p. 299): under the no-monopoly coverage assumption, `greedyCriticalValue S w J U i` equals
`sSup {z : ℝ | 0 ≤ z ∧ i ∈ greedy S (Function.update w i z) J U}`. -/
theorem sSup_winningBids_eq_greedyCriticalValue {S : N → Finset M} {w : N → ℝ} {J : List N}
    {U : Finset M} {i : N} (hiJ : i ∈ J)
    (hw : ∀ j ∈ J, j ≠ i → 0 ≤ w j) (hcov : ∀ a ∈ U, ∃ j ∈ J, j ≠ i ∧ a ∈ S j) :
    sSup {z : ℝ | 0 ≤ z ∧ i ∈ greedy S (Function.update w i z) J U} =
      greedyCriticalValue S w J U i := by
  set c := greedyCriticalValue S w J U i
  set W := {z : ℝ | 0 ≤ z ∧ i ∈ greedy S (Function.update w i z) J U}
  have hle_c : ∀ z ∈ W, z ≤ c := fun z hz =>
    le_of_not_gt fun hlt => notMem_greedy_of_greedyCriticalValue_lt hcov hlt hz.2
  have hc0 : 0 ≤ c := greedyCriticalValue_nonneg hw
  rcases hc0.eq_or_lt with h0 | hpos
  · rw [← h0]
    rcases W.eq_empty_or_nonempty with hW | ⟨z, hz⟩
    · rw [hW, Real.sSup_empty]
    · exact le_antisymm (csSup_le ⟨z, hz⟩ fun x hx => h0 ▸ hle_c x hx)
        (hz.1.trans (le_csSup ⟨0, fun x hx => h0 ▸ hle_c x hx⟩ hz))
  · refine le_antisymm (csSup_le ⟨0, le_rfl, mem_greedy_of_lt_greedyCriticalValue hiJ le_rfl hpos⟩
      hle_c) (le_of_forall_pos_le_add fun ε hε => ?_)
    linarith [le_csSup ⟨c, hle_c⟩ (show max 0 (c - ε) ∈ W from ⟨le_max_left _ _,
      mem_greedy_of_lt_greedyCriticalValue hiJ (le_max_left _ _) (max_lt hpos (by linarith))⟩),
      le_max_right (0 : ℝ) (c - ε)]

end CriticalValue

/-! ### Greedy set-cover procurement mechanism -/

section ProcurementMechanism

variable {N M : Type*} [Fintype N] [LinearOrder N] [DecidableEq M]

/-- The feasible family of supplier subsets `C ⊆ N` covering all items in `U`. -/
@[expose] def setCoverFamily (S : N → Finset M) (U : Finset M) : Finset (Finset N) :=
  Finset.univ.filter fun C => ∀ a ∈ U, ∃ i ∈ C, a ∈ S i

/-- Canonical tie-breaking order of all suppliers `N`. -/
@[expose] def supplierList (N : Type*) [Fintype N] [LinearOrder N] : List N :=
  (Finset.univ : Finset N).sort (· ≤ ·)

private theorem mem_supplierList (i : N) : i ∈ supplierList N := by
  simp [supplierList]

/-- `IsMonopolyFree (setCoverFamily S U)` is equivalent to every `N \ {i}` covering `U`. -/
theorem isMonopolyFree_setCoverFamily_iff (S : N → Finset M) (U : Finset M) :
    IsMonopolyFree (setCoverFamily S U) ↔ ∀ i : N, ∀ a ∈ U, ∃ j : N, j ≠ i ∧ a ∈ S j := by
  refine ⟨fun h i a ha => ?_, fun h i => ⟨Finset.univ.erase i, ?_, Finset.notMem_erase i _⟩⟩
  · obtain ⟨C, hC, hiC⟩ := h i
    obtain ⟨j, hjC, haj⟩ := (Finset.mem_filter.1 hC).2 a ha
    exact ⟨j, fun hji => hiC (hji ▸ hjC), haj⟩
  · simp only [setCoverFamily, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true]
    exact h i

/-- **Greedy set-cover procurement mechanism** ([BlumrosenNisan2007], Exercise 11.9(b), p. 299):
selects the winning supplier set using `SetCover.greedy` (minimizing `w_k / |R ∩ S_k|`) and pays
each winning supplier its critical value `greedyCriticalValue` and each loser `0`. -/
noncomputable def greedyProcurementMechanism (S : N → Finset M) (U : Finset M)
    (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) :
    ProcurementMechanism N (setCoverFamily S U) where
  alloc b := (greedy S b (supplierList N) U).toFinset
  alloc_mem b := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => ?_⟩
    obtain ⟨i, hi, hai⟩ := greedy_covers (w := b) (J := supplierList N)
      (fun x hx => let ⟨j, hj⟩ := hcov x hx; ⟨j, mem_supplierList j, hj⟩) a ha
    exact ⟨i, List.mem_toFinset.mpr hi, hai⟩
  pay b i :=
    if i ∈ greedy S b (supplierList N) U then greedyCriticalValue S b (supplierList N) U i else 0

/-- Losers receive zero payment in `greedyProcurementMechanism`. -/
theorem greedyProcurementMechanism_losersPaidZero (S : N → Finset M) (U : Finset M)
    (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) :
    (greedyProcurementMechanism S U hcov).LosersPaidZero := by
  intro b _ i hi
  simp_all [greedyProcurementMechanism]

private theorem isMonopolyFree_covers_supplierList {S : N → Finset M} {U : Finset M}
    (hmono : IsMonopolyFree (setCoverFamily S U)) (i : N) :
    ∀ a ∈ U, ∃ j ∈ supplierList N, j ≠ i ∧ a ∈ S j := fun a ha =>
  let ⟨j, hj⟩ := (isMonopolyFree_setCoverFamily_iff S U).1 hmono i a ha
  ⟨j, mem_supplierList j, hj⟩

/-- **Individual rationality of `greedyProcurementMechanism`** ([BlumrosenNisan2007],
Exercise 11.9(b), p. 299) under the no-monopoly condition. -/
theorem greedyProcurementMechanism_isIR (S : N → Finset M) (U : Finset M)
    (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) (hmono : IsMonopolyFree (setCoverFamily S U)) :
    (greedyProcurementMechanism S U hcov).IsIR := by
  intro i b _
  simp only [ProcurementMechanism.utility, greedyProcurementMechanism, List.mem_toFinset]
  split_ifs with hi
  · exact sub_nonneg.2 <| le_of_not_gt fun hlt => (Function.update_eq_self i b ▸
      notMem_greedy_of_greedyCriticalValue_lt (isMonopolyFree_covers_supplierList hmono i) hlt) hi
  · simp

/-- **Bundle-and-cost DSIC for single-minded suppliers** ([BlumrosenNisan2007], Exercise 11.9(b),
p. 299): if supplier `i` has true bundle `S i` and true cost `c_i ≥ 0`, and deviates by reporting
any deliverable sub-bundle `S' ⊆ S i` and cost `c' ≥ 0` (such that the profile still covers `U`),
supplier `i`'s utility never exceeds its utility from truthful reporting `(S i, c_i)`. -/
theorem greedyProcurementMechanism_isDSIC_bundle (S : N → Finset M) (U : Finset M)
    (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) (hmono : IsMonopolyFree (setCoverFamily S U))
    (i : N) (b : N → ℝ) (hb : 0 ≤ b) (c_i : ℝ) (hc_i : 0 ≤ c_i)
    (S' : Finset M) (hsub : S' ⊆ S i) (c' : ℝ)
    (hcov' : ∀ a ∈ U, ∃ j : N, a ∈ Function.update S i S' j) :
    (greedyProcurementMechanism (Function.update S i S') U hcov').utility i c_i
        (Function.update b i c') ≤
      (greedyProcurementMechanism S U hcov).utility i c_i (Function.update b i c_i) := by
  have hcrit_le := greedyCriticalValue_mono_bundle (U := U) (J := supplierList N)
    (fun j _ _ => hb j) hsub
  simp only [ProcurementMechanism.utility, greedyProcurementMechanism, List.mem_toFinset,
    greedyCriticalValue_update_cost]
  split_ifs with hd ht ht
  · linarith
  · linarith [le_of_not_gt fun hlt =>
      ht (mem_greedy_of_lt_greedyCriticalValue (mem_supplierList i) hc_i hlt)]
  · linarith [le_of_not_gt fun hlt =>
      notMem_greedy_of_greedyCriticalValue_lt (isMonopolyFree_covers_supplierList hmono i) hlt ht]
  · rfl

/-- **Dominant-strategy incentive compatibility of `greedyProcurementMechanism`**
([BlumrosenNisan2007], Exercise 11.9(b), p. 299) under the no-monopoly condition. -/
theorem greedyProcurementMechanism_isDSIC (S : N → Finset M) (U : Finset M)
    (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) (hmono : IsMonopolyFree (setCoverFamily S U)) :
    (greedyProcurementMechanism S U hcov).IsDSIC := by
  intro i b c hb hc_i
  have h := greedyProcurementMechanism_isDSIC_bundle S U hcov hmono i b hb c hc_i (S i)
    Finset.Subset.rfl (b i) (by simpa only [Function.update_eq_self] using hcov)
  unfold ProcurementMechanism.utility greedyProcurementMechanism at h ⊢
  simpa only [Function.update_eq_self] using h

/-- **`H(|U|)` cost approximation of `greedyProcurementMechanism`** ([BlumrosenNisan2007],
Exercise 11.9(a)–(b), p. 299), reusing `SetCover.sum_greedy_le_harmonic_card_mul`. -/
theorem greedyProcurementMechanism_cost_le_harmonic_mul (S : N → Finset M) (U : Finset M)
    (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) {b : N → ℝ} (hb : 0 ≤ b)
    {C : Finset N} (hC : C ∈ setCoverFamily S U) :
    ∑ i ∈ (greedyProcurementMechanism S U hcov).alloc b, b i ≤
      (harmonic U.card : ℝ) * ∑ j ∈ C, b j := by
  change ∑ i ∈ (greedy S b (supplierList N) U).toFinset, b i ≤ _
  rw [List.sum_toFinset b nodup_greedy]
  exact sum_greedy_le_harmonic_card_mul (fun j _ => hb j) (fun j _ => mem_supplierList j)
    (Finset.mem_filter.mp hC).2

/-- **`(1 + log |U|)` cost approximation of `greedyProcurementMechanism`** ([BlumrosenNisan2007],
Exercise 11.9(a)–(b), p. 299) on a nonempty ground set `U`, reusing
`SetCover.sum_greedy_le_one_add_log_mul`. -/
theorem greedyProcurementMechanism_cost_le_one_add_log_mul (S : N → Finset M) (U : Finset M)
    (hU : U.Nonempty) (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) {b : N → ℝ} (hb : 0 ≤ b)
    {C : Finset N} (hC : C ∈ setCoverFamily S U) :
    ∑ i ∈ (greedyProcurementMechanism S U hcov).alloc b, b i ≤
      (1 + Real.log U.card) * ∑ j ∈ C, b j := by
  change ∑ i ∈ (greedy S b (supplierList N) U).toFinset, b i ≤ _
  rw [List.sum_toFinset b nodup_greedy]
  exact sum_greedy_le_one_add_log_mul hU.card_pos (fun j _ => hb j)
    (fun j _ => mem_supplierList j) (Finset.mem_filter.mp hC).2
    (fun _ _ => Finset.card_le_card Finset.inter_subset_right)

end ProcurementMechanism

end Cslib.Algorithms.Lean.CombinatorialAuction
