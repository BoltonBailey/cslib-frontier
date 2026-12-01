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
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

private theorem argmin_congr {α β : Type*} [LinearOrder β] {f₁ f₂ : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f₁ x = f₂ x) → l.argmin f₁ = l.argmin f₂
  | [], _ => rfl
  | a :: t, h => by
    have ha : f₁ a = f₂ a := h a List.mem_cons_self
    have ht : ∀ x ∈ t, f₁ x = f₂ x := fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.argmin_cons, argmin_congr ht]
    cases harg : t.argmin f₂ with
    | none => rfl
    | some c =>
      have hc : f₁ c = f₂ c := ht c (List.argmin_mem harg)
      dsimp only
      rw [ha, hc]

private theorem argmin_eq_or_filter_ne {α β : Type*} [DecidableEq α] [LinearOrder β]
    (L : List α) (f : α → β) (i : α) :
    L.argmin f = some i ∨ L.argmin f = (L.filter (· ≠ i)).argmin f := by
  induction L with
  | nil => exact Or.inr rfl
  | cons a t ih =>
    by_cases hai : a = i
    · subst hai
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.argmin_cons]
      rcases ih with h | h
      · rw [h]; simp
      · rw [h]
        cases h' : (t.filter (· ≠ a)).argmin f with
        | none => exact Or.inl rfl
        | some c =>
          dsimp only
          split_ifs
          · exact Or.inr rfl
          · exact Or.inl rfl
    · simp only [List.filter_cons, ne_eq, hai, not_false_eq_true, decide_true, ↓reduceIte,
        List.argmin_cons]
      rcases ih with h | h
      · rw [h]
        dsimp only
        split_ifs with hlt
        · exact Or.inl rfl
        · refine Or.inr ?_
          cases h' : (t.filter (· ≠ i)).argmin f with
          | none => rfl
          | some c =>
            dsimp only
            have hc : c ∈ t := (List.mem_filter.mp (List.argmin_mem h')).1
            have hic : f i ≤ f c := List.le_of_mem_argmin hc h
            have hnot : ¬ f c < f a := not_lt.mpr ((not_lt.mp hlt).trans hic)
            simp [hnot]
      · rw [h]
        exact Or.inr rfl

private theorem argmin_filter_eq_none_or_some {α β : Type*} [LinearOrder β]
    {J : List α} {p₁ p₂ : α → Bool} {f₂ : α → β} {i : α}
    (hp_ne : ∀ k ≠ i, p₁ k = p₂ k)
    (hnone : (J.filter p₁).argmin f₂ = none) :
    (J.filter p₂).argmin f₂ = none ∨ (J.filter p₂).argmin f₂ = some i := by
  rw [List.argmin_eq_none, List.filter_eq_nil_iff] at hnone
  cases h : (J.filter p₂).argmin f₂ with
  | none => exact Or.inl rfl
  | some c =>
    refine Or.inr (congrArg some ?_)
    by_contra hci
    obtain ⟨hcJ, hpc2⟩ := List.mem_filter.mp (List.argmin_mem h)
    have hpc1 : p₁ c = true := (hp_ne c hci).trans hpc2
    exact absurd hpc1 (hnone c hcJ)

/-- When candidate `i` becomes at least as eligible and no costlier, while all other candidates
keep identical eligibility and cost, `i` winning implies `i` still wins, and another candidate `j`
winning implies either `i` or `j` wins. -/
private theorem argmin_filter_update_le {α β : Type*} [LinearOrder β]
    {J : List α} (hnd : J.Nodup) {p₁ p₂ : α → Bool} {f₁ f₂ : α → β} {i : α}
    (hp_ne : ∀ k ≠ i, p₁ k = p₂ k) (hf_ne : ∀ k ≠ i, f₁ k = f₂ k)
    (hp_i : p₁ i = true → p₂ i = true) (hf_i : p₁ i = true → f₂ i ≤ f₁ i) :
    ((J.filter p₁).argmin f₁ = some i → (J.filter p₂).argmin f₂ = some i) ∧
    (∀ j ≠ i, (J.filter p₁).argmin f₁ = some j →
      (J.filter p₂).argmin f₂ = some i ∨ (J.filter p₂).argmin f₂ = some j) := by
  induction J with
  | nil => exact ⟨fun h => by simp at h, fun _ _ h => by simp at h⟩
  | cons a t ih =>
    obtain ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hnd
    by_cases hai : a = i
    · subst hai
      have hfilt_eq : t.filter p₁ = t.filter p₂ :=
        List.filter_congr fun k hk => hp_ne k (fun h => ha_not (h ▸ hk))
      have harg_eq : (t.filter p₁).argmin f₁ = (t.filter p₂).argmin f₂ := by
        rw [hfilt_eq]
        exact argmin_congr fun k hk =>
          hf_ne k (fun h => ha_not (h ▸ (List.mem_filter.mp hk).1))
      constructor
      · intro h1
        by_cases hpa : p₁ a = true
        · have hpa2 : p₂ a = true := hp_i hpa
          simp only [List.filter_cons, hpa, hpa2, ↓reduceIte, List.argmin_cons] at h1 ⊢
          rw [← harg_eq]
          cases ht : (t.filter p₁).argmin f₁ with
          | none => rfl
          | some c =>
            rw [ht] at h1
            dsimp only at h1 ⊢
            have hcne : c ≠ a := fun h => ha_not (h ▸ (List.mem_filter.mp (List.argmin_mem ht)).1)
            have hle : f₁ a ≤ f₁ c := by
              by_contra hlt
              push Not at hlt
              simp only [hlt, ↓reduceIte, Option.some.injEq] at h1
              exact hcne h1
            have hnot : ¬ f₂ c < f₂ a := by
              rw [← hf_ne c hcne]
              exact not_lt.mpr ((hf_i hpa).trans hle)
            simp [hnot]
        · have hpa' : p₁ a = false := Bool.eq_false_iff.mpr hpa
          simp only [List.filter_cons, hpa', Bool.false_eq_true, ↓reduceIte] at h1
          exact absurd (List.mem_filter.mp (List.argmin_mem h1)).1 ha_not
      · intro j hji h1
        by_cases hpa : p₁ a = true
        · have hpa2 : p₂ a = true := hp_i hpa
          simp only [List.filter_cons, hpa, hpa2, ↓reduceIte, List.argmin_cons] at h1 ⊢
          rw [← harg_eq]
          cases ht : (t.filter p₁).argmin f₁ with
          | none =>
            rw [ht] at h1
            simp only [Option.some.injEq] at h1
            exact (hji h1.symm).elim
          | some c =>
            rw [ht] at h1
            dsimp only at h1 ⊢
            split_ifs at h1
            · simp only [Option.some.injEq] at h1
              subst h1
              split_ifs
              · exact Or.inr rfl
              · exact Or.inl rfl
            · simp only [Option.some.injEq] at h1
              exact (hji h1.symm).elim
        · have hpa' : p₁ a = false := Bool.eq_false_iff.mpr hpa
          simp only [List.filter_cons, hpa', Bool.false_eq_true, ↓reduceIte] at h1
          by_cases hpa2 : p₂ a = true
          · simp only [List.filter_cons, hpa2, ↓reduceIte, List.argmin_cons, ← harg_eq, h1]
            split_ifs
            · exact Or.inr rfl
            · exact Or.inl rfl
          · have hpa2' : p₂ a = false := Bool.eq_false_iff.mpr hpa2
            simp only [List.filter_cons, hpa2', Bool.false_eq_true, ↓reduceIte, ← harg_eq, h1]
            exact Or.inr trivial
    · obtain ⟨ih_i, ih_ne⟩ := ih ht_nd
      have hpa_eq : p₁ a = p₂ a := hp_ne a hai
      have hfa_eq : f₁ a = f₂ a := hf_ne a hai
      by_cases hpa : p₁ a = true
      · have hpa2 : p₂ a = true := hpa_eq.symm.trans hpa
        constructor
        · intro h1
          simp only [List.filter_cons, hpa, hpa2, ↓reduceIte, List.argmin_cons] at h1 ⊢
          cases ht1 : (t.filter p₁).argmin f₁ with
          | none =>
            rw [ht1] at h1
            simp only [Option.some.injEq] at h1
            exact (hai h1).elim
          | some c =>
            rw [ht1] at h1
            dsimp only at h1
            split_ifs at h1 with hlt
            · simp only [Option.some.injEq] at h1
              subst h1
              have hpi : p₁ c = true := (List.mem_filter.mp (List.argmin_mem ht1)).2
              rw [ih_i ht1]
              dsimp only
              have hlt2 : f₂ c < f₂ a := lt_of_le_of_lt (hf_i hpi) (hfa_eq ▸ hlt)
              simp [hlt2]
            · simp only [Option.some.injEq] at h1
              exact (hai h1).elim
        · intro j hji h1
          simp only [List.filter_cons, hpa, hpa2, ↓reduceIte, List.argmin_cons] at h1 ⊢
          cases ht1 : (t.filter p₁).argmin f₁ with
          | none =>
            rw [ht1] at h1
            simp only [Option.some.injEq] at h1
            subst h1
            have hnone2 : (t.filter p₁).argmin f₂ = none := by
              rw [List.argmin_eq_none] at ht1 ⊢; exact ht1
            rcases argmin_filter_eq_none_or_some hp_ne hnone2 with h2 | h2
            · rw [h2]; exact Or.inr rfl
            · rw [h2]
              dsimp only
              split_ifs
              · exact Or.inl rfl
              · exact Or.inr rfl
          | some c =>
            rw [ht1] at h1
            dsimp only at h1
            by_cases hci : c = i
            · subst hci
              rw [ih_i ht1]
              dsimp only
              split_ifs at h1
              · simp only [Option.some.injEq] at h1
                exact (hji h1.symm).elim
              · simp only [Option.some.injEq] at h1
                subst h1
                split_ifs
                · exact Or.inl rfl
                · exact Or.inr rfl
            · rcases ih_ne c hci ht1 with h2 | h2
              · rw [h2]
                dsimp only
                split_ifs at h1 with hlt1
                · simp only [Option.some.injEq] at h1
                  subst h1
                  have hcmem2 : c ∈ t.filter p₂ := by
                    obtain ⟨hc1, hc2⟩ := List.mem_filter.mp (List.argmin_mem ht1)
                    exact List.mem_filter.mpr ⟨hc1, (hp_ne c hci).symm.trans hc2⟩
                  have hi_le_c : f₂ i ≤ f₂ c := List.le_of_mem_argmin hcmem2 h2
                  have hlt2 : f₂ i < f₂ a := by
                    rw [← hfa_eq]
                    exact lt_of_le_of_lt (hf_ne c hci ▸ hi_le_c) hlt1
                  simp [hlt2]
                · simp only [Option.some.injEq] at h1
                  subst h1
                  split_ifs
                  · exact Or.inl rfl
                  · exact Or.inr rfl
              · rw [h2]
                dsimp only
                rw [← hf_ne c hci, ← hfa_eq]
                exact Or.inr h1
      · have hpa' : p₁ a = false := Bool.eq_false_iff.mpr hpa
        have hpa2' : p₂ a = false := hpa_eq.symm.trans hpa'
        simp only [List.filter_cons, hpa', hpa2', Bool.false_eq_true, ↓reduceIte]
        exact ⟨ih_i, ih_ne⟩

end ArgminHelpers

/-! ### Monotonicity of greedy set cover -/

section Monotonicity

variable {N M : Type*} [DecidableEq N] [DecidableEq M]

/-- **Bundle-and-cost monotonicity of `greedyLoop`** ([BlumrosenNisan2007], Exercise 11.9(b),
p. 299): if candidate `i` is selected by `SetCover.greedyLoop`, then weakly decreasing `i`'s cost
(while keeping it nonnegative) and weakly enlarging `i`'s bundle `S i ⊆ S'` preserves `i`'s
selection. -/
private theorem mem_greedyLoop_of_le_of_subset {S : N → Finset M} {w : N → ℝ} {J : List N}
    (hnd : J.Nodup) {i : N} {S' : Finset M} {c' : ℝ}
    (hc' : 0 ≤ c') (hle : c' ≤ w i) (hsub : S i ⊆ S') :
    ∀ {k : ℕ} {R : Finset M},
      i ∈ greedyLoop S w J k R →
      i ∈ greedyLoop (Function.update S i S') (Function.update w i c') J k R := by
  intro k
  set S₂ := Function.update S i S'
  set w₂ := Function.update w i c'
  induction k with
  | zero => intro R h; simp [greedyLoop] at h
  | succ k ih =>
    intro R h
    unfold greedyLoop at h ⊢
    cases hbest : bestSet S w J R with
    | none => rw [hbest] at h; simp at h
    | some j =>
      rw [hbest] at h
      have hupd := argmin_filter_update_le hnd (i := i)
        (p₁ := fun x => decide (S x ∩ R).Nonempty)
        (p₂ := fun x => decide (S₂ x ∩ R).Nonempty)
        (f₁ := costPerUncovered S w R)
        (f₂ := costPerUncovered S₂ w₂ R)
        (fun x hx => by simp [S₂, Function.update_of_ne hx])
        (fun x hx => by simp [costPerUncovered, S₂, w₂, Function.update_of_ne hx])
        (fun h1 => by
          have hne : (S i ∩ R).Nonempty := of_decide_eq_true h1
          exact decide_eq_true (by
            simpa [S₂] using hne.mono (Finset.inter_subset_inter_right hsub)))
        (fun h1 => by
          have hne : (S i ∩ R).Nonempty := of_decide_eq_true h1
          have hpos₁ : (0 : ℝ) < (S i ∩ R).card := by exact_mod_cast hne.card_pos
          have hcard_le : ((S i ∩ R).card : ℝ) ≤ (S' ∩ R).card := by
            exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hsub)
          simp only [costPerUncovered, S₂, w₂, Function.update_self]
          calc c' / ((S' ∩ R).card : ℝ)
              ≤ c' / ((S i ∩ R).card : ℝ) := div_le_div_of_nonneg_left hc' hpos₁ hcard_le
            _ ≤ w i / ((S i ∩ R).card : ℝ) := div_le_div_of_nonneg_right hle hpos₁.le)
      by_cases hji : j = i
      · subst hji
        have hbest2 : bestSet S₂ w₂ J R = some j := hupd.1 hbest
        rw [hbest2]
        exact List.mem_cons_self
      · rcases hupd.2 j hji hbest with hbest2 | hbest2
        · change bestSet S₂ w₂ J R = some i at hbest2
          rw [hbest2]
          exact List.mem_cons_self
        · change bestSet S₂ w₂ J R = some j at hbest2
          rw [hbest2]
          rcases List.mem_cons.mp h with rfl | htail
          · exact (hji rfl).elim
          · refine List.mem_cons_of_mem j ?_
            have hSj : S₂ j = S j := Function.update_of_ne hji _ _
            rw [hSj]
            exact ih htail

/-- **Bundle-and-cost monotonicity of `SetCover.greedy`** ([BlumrosenNisan2007], Exercise 11.9(b),
p. 299). -/
theorem mem_greedy_of_le_of_subset {S : N → Finset M} {w : N → ℝ} {J : List N} {U : Finset M}
    (hnd : J.Nodup) {i : N} {S' : Finset M} {c' : ℝ}
    (hc' : 0 ≤ c') (hle : c' ≤ w i) (hsub : S i ⊆ S')
    (hi : i ∈ greedy S w J U) :
    i ∈ greedy (Function.update S i S') (Function.update w i c') J U :=
  mem_greedyLoop_of_le_of_subset hnd hc' hle hsub hi

/-- **Cost monotonicity of `SetCover.greedy`** ([BlumrosenNisan2007], Exercise 11.9(b), p. 299):
for fixed bundles `S`, lowering supplier `i`'s nonnegative bid preserves winning. -/
theorem mem_greedy_of_le {S : N → Finset M} {w : N → ℝ} {J : List N} {U : Finset M}
    (hnd : J.Nodup) {i : N} {c' : ℝ} (hc' : 0 ≤ c') (hle : c' ≤ w i)
    (hi : i ∈ greedy S w J U) :
    i ∈ greedy S (Function.update w i c') J U := by
  simpa only [Function.update_eq_self] using
    mem_greedy_of_le_of_subset hnd hc' hle Finset.Subset.rfl hi

end Monotonicity

/-! ### Explicit critical-value formula for greedy set-cover procurement -/

section CriticalValue

variable {N M : Type*} [DecidableEq N] [DecidableEq M]

private theorem bestSet_filter_ne_update_cost (S : N → Finset M) (w : N → ℝ) (J : List N)
    (R : Finset M) (i : N) (z : ℝ) :
    bestSet S (Function.update w i z) (J.filter (· ≠ i)) R =
      bestSet S w (J.filter (· ≠ i)) R := by
  unfold bestSet
  exact argmin_congr fun x hx => by
    have hxne : x ≠ i := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hx).1).2
    simp [costPerUncovered, Function.update_of_ne hxne]

private theorem bestSet_filter_ne_update_bundle (S : N → Finset M) (w : N → ℝ) (J : List N)
    (R : Finset M) (i : N) (S' : Finset M) :
    bestSet (Function.update S i S') w (J.filter (· ≠ i)) R =
      bestSet S w (J.filter (· ≠ i)) R := by
  unfold bestSet
  have hfilt :
      (J.filter (· ≠ i)).filter (fun x => decide (Function.update S i S' x ∩ R).Nonempty) =
        (J.filter (· ≠ i)).filter (fun x => decide (S x ∩ R).Nonempty) :=
    List.filter_congr fun x hx => by
      have hxne : x ≠ i := of_decide_eq_true (List.mem_filter.mp hx).2
      simp [Function.update_of_ne hxne]
  rw [hfilt]
  exact argmin_congr fun x hx => by
    have hxne : x ≠ i := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hx).1).2
    simp [costPerUncovered, Function.update_of_ne hxne]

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
  intro k
  induction k with
  | zero => intro R; rfl
  | succ k ih =>
    intro R
    unfold greedyCriticalValueLoop
    rw [bestSet_filter_ne_update_cost]
    cases h : bestSet S w (J.filter (· ≠ i)) R with
    | none => rfl
    | some j =>
      have hj : j ≠ i := of_decide_eq_true (List.mem_filter.mp (bestSet_spec h).1).2
      simp only [costPerUncovered, Function.update_of_ne hj, ih]

/-- `greedyCriticalValue` is independent of supplier `i`'s own cost bid. -/
@[simp]
theorem greedyCriticalValue_update_cost (S : N → Finset M) (w : N → ℝ) (J : List N)
    (U : Finset M) (i : N) (z : ℝ) :
    greedyCriticalValue S (Function.update w i z) J U i = greedyCriticalValue S w J U i :=
  greedyCriticalValueLoop_update_cost S w J i z U.card U

/-- `greedyCriticalValueLoop` is nonnegative whenever all other candidates have nonnegative cost. -/
private theorem greedyCriticalValueLoop_nonneg {S : N → Finset M} {w : N → ℝ} {J : List N} {i : N}
    (hw : ∀ j ∈ J, j ≠ i → 0 ≤ w j) :
    ∀ k R, 0 ≤ greedyCriticalValueLoop S w J i k R := by
  intro k
  induction k with
  | zero => intro R; exact le_rfl
  | succ k ih =>
    intro R
    unfold greedyCriticalValueLoop
    cases h : bestSet S w (J.filter (· ≠ i)) R with
    | none => exact le_rfl
    | some j =>
      obtain ⟨hj_filt, _, _⟩ := bestSet_spec h
      obtain ⟨hjJ, hji⟩ := List.mem_filter.mp hj_filt
      have hwj : 0 ≤ w j := hw j hjJ (of_decide_eq_true hji)
      have hterm : 0 ≤ (S i ∩ R).card * costPerUncovered S w R j := by
        unfold costPerUncovered
        positivity
      exact le_max_of_le_left hterm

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
  intro k
  set S₂ := Function.update S i S'
  induction k with
  | zero => intro R; exact le_rfl
  | succ k ih =>
    intro R
    unfold greedyCriticalValueLoop
    rw [bestSet_filter_ne_update_bundle]
    cases h : bestSet S w (J.filter (· ≠ i)) R with
    | none => exact le_rfl
    | some j =>
      obtain ⟨hj_filt, _, _⟩ := bestSet_spec h
      obtain ⟨hjJ, hji⟩ := List.mem_filter.mp hj_filt
      have hjne : j ≠ i := of_decide_eq_true hji
      have hSj : S₂ j = S j := Function.update_of_ne hjne _ _
      have hwj : 0 ≤ w j := hw j hjJ hjne
      have hcost_eq : costPerUncovered S₂ w R j = costPerUncovered S w R j := by
        simp [costPerUncovered, hSj]
      have hcost_nonneg : 0 ≤ costPerUncovered S w R j := by
        unfold costPerUncovered; positivity
      have hcard_le : ((S₂ i ∩ R).card : ℝ) ≤ (S i ∩ R).card := by
        simp only [S₂, Function.update_self]
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hsub)
      dsimp only
      rw [hSj, hcost_eq]
      exact max_le_max (mul_le_mul_of_nonneg_right hcard_le hcost_nonneg) (ih (R \ S j))

/-- `greedyCriticalValue` is monotone in supplier `i`'s declared bundle `S i`. -/
theorem greedyCriticalValue_mono_bundle {S : N → Finset M} {w : N → ℝ} {J : List N} {U : Finset M}
    {i : N} (hw : ∀ j ∈ J, j ≠ i → 0 ≤ w j) {S' : Finset M} (hsub : S' ⊆ S i) :
    greedyCriticalValue (Function.update S i S') w J U i ≤ greedyCriticalValue S w J U i :=
  greedyCriticalValueLoop_mono_bundle hw hsub U.card U

/-- Helper: `bestSet` with `i` updated to `z` either picks `i` or agrees with `bestSet` without
`i`. -/
private theorem bestSet_update_eq_self_or_filter_ne (S : N → Finset M) (w : N → ℝ) (J : List N)
    (R : Finset M) (i : N) (z : ℝ) :
    bestSet S (Function.update w i z) J R = some i ∨
      bestSet S (Function.update w i z) J R = bestSet S w (J.filter (· ≠ i)) R := by
  set w' := Function.update w i z
  set L := J.filter fun x => decide (S x ∩ R).Nonempty
  have hfilt_comm : L.filter (· ≠ i) =
      (J.filter (· ≠ i)).filter fun x => decide (S x ∩ R).Nonempty := by
    simp only [L, List.filter_filter]
    exact List.filter_congr fun x _ => Bool.and_comm _ _
  have hnoI : (L.filter (· ≠ i)).argmin (costPerUncovered S w' R) =
      bestSet S w (J.filter (· ≠ i)) R := by
    rw [hfilt_comm]
    exact bestSet_filter_ne_update_cost S w J R i z
  rcases argmin_eq_or_filter_ne L (costPerUncovered S w' R) i with h_i | h_eq
  · exact Or.inl h_i
  · exact Or.inr (h_eq.trans hnoI)

/-- Helper: if `bestSet` without `i` chooses `j` and `i` has strictly better ratio at `z`, then
`bestSet` with `i` chooses `i`. -/
private theorem bestSet_update_eq_self_of_lt {S : N → Finset M} {w : N → ℝ} {J : List N}
    {R : Finset M} {i j : N} {z : ℝ}
    (hiJ : i ∈ J) (hbest : bestSet S w (J.filter (· ≠ i)) R = some j)
    (hiR : (S i ∩ R).Nonempty)
    (hlt : costPerUncovered S (Function.update w i z) R i < costPerUncovered S w R j) :
    bestSet S (Function.update w i z) J R = some i := by
  set w' := Function.update w i z
  cases h : bestSet S w' J R with
  | none =>
    rw [bestSet_eq_none_iff] at h
    exact absurd (h i hiJ) hiR.ne_empty
  | some m =>
    refine congrArg some ?_
    by_contra hmi
    obtain ⟨hmJ, hmR, hm_min⟩ := bestSet_spec h
    obtain ⟨_, _, hj_min⟩ := bestSet_spec hbest
    have hm_le_i : costPerUncovered S w' R m ≤ costPerUncovered S w' R i := hm_min i hiJ hiR
    have hj_le_m : costPerUncovered S w R j ≤ costPerUncovered S w R m :=
      hj_min m (List.mem_filter.mpr ⟨hmJ, decide_eq_true hmi⟩) hmR
    have hcm_eq : costPerUncovered S w' R m = costPerUncovered S w R m := by
      simp [costPerUncovered, w', Function.update_of_ne hmi]
    linarith

/-- Helper: if `bestSet` without `i` chooses `j` and `i` is either ineligible or strictly worse
than `j` at `z`, then `bestSet` with `i` still chooses `j`. -/
private theorem bestSet_update_eq_of_gt {S : N → Finset M} {w : N → ℝ} {J : List N}
    {R : Finset M} {i j : N} {z : ℝ}
    (hbest : bestSet S w (J.filter (· ≠ i)) R = some j)
    (hgt : (S i ∩ R).Nonempty →
      costPerUncovered S w R j < costPerUncovered S (Function.update w i z) R i) :
    bestSet S (Function.update w i z) J R = some j := by
  set w' := Function.update w i z
  rcases bestSet_update_eq_self_or_filter_ne S w J R i z with h_i | h_eq
  · exfalso
    obtain ⟨_, hiR, hi_min⟩ := bestSet_spec h_i
    obtain ⟨hj_filt, hjR, _⟩ := bestSet_spec hbest
    obtain ⟨hjJ, hji⟩ := List.mem_filter.mp hj_filt
    have hle : costPerUncovered S w' R i ≤ costPerUncovered S w' R j := hi_min j hjJ hjR
    have hcj : costPerUncovered S w' R j = costPerUncovered S w R j := by
      simp [costPerUncovered, w', Function.update_of_ne (of_decide_eq_true hji)]
    linarith [hgt hiR]
  · exact h_eq.trans hbest

/-- Below-threshold winning for `greedyLoop`. -/
private theorem mem_greedyLoop_of_lt_greedyCriticalValueLoop {S : N → Finset M} {w : N → ℝ}
    {J : List N}
    {i : N} (hiJ : i ∈ J) {z : ℝ} (hz : 0 ≤ z) :
    ∀ {k : ℕ} {R : Finset M},
      z < greedyCriticalValueLoop S w J i k R →
      i ∈ greedyLoop S (Function.update w i z) J k R := by
  intro k
  induction k with
  | zero => intro R h; simp [greedyCriticalValueLoop] at h; linarith
  | succ k ih =>
    intro R h
    unfold greedyCriticalValueLoop at h
    cases hno : bestSet S w (J.filter (· ≠ i)) R with
    | none => rw [hno] at h; linarith
    | some j =>
      rw [hno] at h
      unfold greedyLoop
      rcases lt_max_iff.mp h with hlt_here | hlt_later
      · have hiR : (S i ∩ R).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hlt_here
          simp at hlt_here
          linarith
        have hpos : (0 : ℝ) < (S i ∩ R).card := by exact_mod_cast hiR.card_pos
        have hratio : costPerUncovered S (Function.update w i z) R i <
            costPerUncovered S w R j := by
          rw [costPerUncovered, Function.update_self, div_lt_iff₀ hpos]
          linarith
        rw [bestSet_update_eq_self_of_lt hiJ hno hiR hratio]
        exact List.mem_cons_self
      · rcases bestSet_update_eq_self_or_filter_ne S w J R i z with h_i | h_eq
        · rw [h_i]
          exact List.mem_cons_self
        · rw [h_eq.trans hno]
          exact List.mem_cons_of_mem j (ih hlt_later)

/-- Above-threshold losing for `greedyLoop`. -/
private theorem notMem_greedyLoop_of_greedyCriticalValueLoop_lt {S : N → Finset M} {w : N → ℝ}
    {J : List N}
    {i : N} {z : ℝ} :
    ∀ {k : ℕ} {R : Finset M},
      R.card ≤ k →
      (∀ a ∈ R, ∃ j ∈ J, j ≠ i ∧ a ∈ S j) →
      greedyCriticalValueLoop S w J i k R < z →
      i ∉ greedyLoop S (Function.update w i z) J k R := by
  intro k
  induction k with
  | zero => intro R _ _ _; simp [greedyLoop]
  | succ k ih =>
    intro R hRk hcov hlt
    unfold greedyCriticalValueLoop at hlt
    unfold greedyLoop
    cases hno : bestSet S w (J.filter (· ≠ i)) R with
    | none =>
      rw [bestSet_eq_none_iff] at hno
      have hRe : R = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
        obtain ⟨j, hjJ, hji, haj⟩ := hcov a ha
        have hj_empty := hno j (List.mem_filter.mpr ⟨hjJ, decide_eq_true hji⟩)
        exact Finset.notMem_empty a (hj_empty ▸ Finset.mem_inter.mpr ⟨haj, ha⟩)
      have hbest_none : bestSet S (Function.update w i z) J R = none := by
        rw [bestSet_eq_none_iff]
        intro j _
        simp [hRe]
      rw [hbest_none]
      simp
    | some j =>
      rw [hno] at hlt
      obtain ⟨hlt_here, hlt_later⟩ := max_lt_iff.mp hlt
      obtain ⟨hj_filt, hjR, _⟩ := bestSet_spec hno
      have hji : j ≠ i := of_decide_eq_true (List.mem_filter.mp hj_filt).2
      have hbest_j : bestSet S (Function.update w i z) J R = some j := by
        refine bestSet_update_eq_of_gt hno fun hiR => ?_
        have hpos : (0 : ℝ) < (S i ∩ R).card := by exact_mod_cast hiR.card_pos
        change costPerUncovered S w R j < (Function.update w i z i) / ((S i ∩ R).card : ℝ)
        rw [Function.update_self, lt_div_iff₀ hpos]
        linarith
      rw [hbest_j]
      have hcard_sdiff : (R \ S j).card ≤ k := by
        have h1 := Finset.card_sdiff_add_card_inter R (S j)
        have h2 := (Finset.inter_comm R (S j) ▸ hjR).card_pos
        omega
      have htail := ih hcard_sdiff (fun a ha => hcov a (Finset.mem_sdiff.mp ha).1) hlt_later
      simp [hji.symm, htail]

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
  have hc0 : 0 ≤ c := greedyCriticalValue_nonneg hw
  have hle_c : ∀ z ∈ W, z ≤ c := fun z hz =>
    le_of_not_gt fun hlt => notMem_greedy_of_greedyCriticalValue_lt hcov hlt hz.2
  rcases hc0.eq_or_lt with hc_zero | hc_pos
  · rw [← hc_zero]
    rcases W.eq_empty_or_nonempty with hW | hW
    · rw [hW, Real.sSup_empty]
    · refine le_antisymm (csSup_le hW fun z hz => by simpa [← hc_zero] using hle_c z hz) ?_
      obtain ⟨z, hz⟩ := hW
      exact hz.1.trans (le_csSup ⟨0, fun x hx => by simpa [← hc_zero] using hle_c x hx⟩ hz)
  · refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, le_rfl, mem_greedy_of_lt_greedyCriticalValue hiJ le_rfl hc_pos⟩ hle_c
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      set z := max 0 (c - ε)
      have hz0 : 0 ≤ z := le_max_left _ _
      have hz_lt : z < c := max_lt hc_pos (by linarith)
      have hz_mem : z ∈ W := ⟨hz0, mem_greedy_of_lt_greedyCriticalValue hiJ hz0 hz_lt⟩
      have hzs : z ≤ sSup W := le_csSup ⟨c, hle_c⟩ hz_mem
      have hce : c - ε ≤ z := le_max_right _ _
      linarith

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
  constructor
  · intro hmono i a ha
    obtain ⟨C, hC_mem, hiC⟩ := hmono i
    obtain ⟨j, hjC, haj⟩ := (Finset.mem_filter.mp hC_mem).2 a ha
    exact ⟨j, fun hji => hiC (hji ▸ hjC), haj⟩
  · intro hcov i
    refine ⟨Finset.univ.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => ?_⟩,
      Finset.notMem_erase i _⟩
    obtain ⟨j, hji, haj⟩ := hcov i a ha
    exact ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, haj⟩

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
  simp only [greedyProcurementMechanism, List.mem_toFinset] at hi ⊢
  simp [hi]

/-- **Individual rationality of `greedyProcurementMechanism`** ([BlumrosenNisan2007],
Exercise 11.9(b), p. 299) under the no-monopoly condition. -/
theorem greedyProcurementMechanism_isIR (S : N → Finset M) (U : Finset M)
    (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) (hmono : IsMonopolyFree (setCoverFamily S U)) :
    (greedyProcurementMechanism S U hcov).IsIR := by
  intro i b _
  have hcov_i : ∀ a ∈ U, ∃ j ∈ supplierList N, j ≠ i ∧ a ∈ S j := fun a ha => by
    obtain ⟨j, hji, haj⟩ := (isMonopolyFree_setCoverFamily_iff S U).mp hmono i a ha
    exact ⟨j, mem_supplierList j, hji, haj⟩
  unfold ProcurementMechanism.utility greedyProcurementMechanism
  dsimp only
  simp only [List.mem_toFinset]
  by_cases hi : i ∈ greedy S b (supplierList N) U
  · simp only [hi, ↓reduceIte]
    have hle : b i ≤ greedyCriticalValue S b (supplierList N) U i := by
      by_contra hlt
      push Not at hlt
      have hnot := notMem_greedy_of_greedyCriticalValue_lt (w := b) hcov_i hlt
      rw [Function.update_eq_self] at hnot
      exact hnot hi
    linarith
  · simp [hi]

/-- **Dominant-strategy incentive compatibility of `greedyProcurementMechanism`**
([BlumrosenNisan2007], Exercise 11.9(b), p. 299) under the no-monopoly condition. -/
theorem greedyProcurementMechanism_isDSIC (S : N → Finset M) (U : Finset M)
    (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) (hmono : IsMonopolyFree (setCoverFamily S U)) :
    (greedyProcurementMechanism S U hcov).IsDSIC := by
  intro i b c _ hc_i
  have hcov_i : ∀ a ∈ U, ∃ j ∈ supplierList N, j ≠ i ∧ a ∈ S j := fun a ha => by
    obtain ⟨j, hji, haj⟩ := (isMonopolyFree_setCoverFamily_iff S U).mp hmono i a ha
    exact ⟨j, mem_supplierList j, hji, haj⟩
  set crit := greedyCriticalValue S b (supplierList N) U i
  have hcrit_upd : greedyCriticalValue S (Function.update b i c) (supplierList N) U i = crit :=
    greedyCriticalValue_update_cost S b (supplierList N) U i c
  unfold ProcurementMechanism.utility greedyProcurementMechanism
  dsimp only
  simp only [List.mem_toFinset, hcrit_upd]
  by_cases hwin_b : i ∈ greedy S b (supplierList N) U <;>
    by_cases hwin_t : i ∈ greedy S (Function.update b i c) (supplierList N) U
  · simp only [hwin_b, hwin_t, ↓reduceIte]
    exact le_rfl
  · simp only [hwin_b, hwin_t, ↓reduceIte, sub_zero]
    have hle : crit ≤ c := by
      by_contra hlt
      push Not at hlt
      exact hwin_t (mem_greedy_of_lt_greedyCriticalValue (mem_supplierList i) hc_i hlt)
    linarith
  · simp only [hwin_b, hwin_t, ↓reduceIte, sub_zero]
    have hle : c ≤ crit := by
      by_contra hlt
      push Not at hlt
      exact notMem_greedy_of_greedyCriticalValue_lt hcov_i hlt hwin_t
    linarith
  · simp [hwin_b, hwin_t]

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
  have hcov_i : ∀ a ∈ U, ∃ j ∈ supplierList N, j ≠ i ∧ a ∈ S j := fun a ha => by
    obtain ⟨j, hji, haj⟩ := (isMonopolyFree_setCoverFamily_iff S U).mp hmono i a ha
    exact ⟨j, mem_supplierList j, hji, haj⟩
  set crit := greedyCriticalValue S b (supplierList N) U i
  set crit' := greedyCriticalValue (Function.update S i S') b (supplierList N) U i
  have hcrit_le : crit' ≤ crit :=
    greedyCriticalValue_mono_bundle (fun j _ _ => hb j) hsub
  have hcrit_upd : greedyCriticalValue S (Function.update b i c_i) (supplierList N) U i = crit :=
    greedyCriticalValue_update_cost S b (supplierList N) U i c_i
  have hcrit'_upd :
      greedyCriticalValue (Function.update S i S') (Function.update b i c') (supplierList N) U i =
        crit' :=
    greedyCriticalValue_update_cost (Function.update S i S') b (supplierList N) U i c'
  unfold ProcurementMechanism.utility greedyProcurementMechanism
  dsimp only
  simp only [List.mem_toFinset, hcrit_upd, hcrit'_upd]
  by_cases hwin_d : i ∈ greedy (Function.update S i S') (Function.update b i c') (supplierList N) U
  · by_cases hwin_t : i ∈ greedy S (Function.update b i c_i) (supplierList N) U
    · simp only [hwin_d, hwin_t, ↓reduceIte]
      linarith
    · simp only [hwin_d, hwin_t, ↓reduceIte, sub_zero]
      have hle : crit ≤ c_i := by
        by_contra hlt
        push Not at hlt
        exact hwin_t (mem_greedy_of_lt_greedyCriticalValue (mem_supplierList i) hc_i hlt)
      linarith
  · by_cases hwin_t : i ∈ greedy S (Function.update b i c_i) (supplierList N) U
    · simp only [hwin_d, hwin_t, ↓reduceIte, sub_zero]
      have hle : c_i ≤ crit := by
        by_contra hlt
        push Not at hlt
        exact notMem_greedy_of_greedyCriticalValue_lt hcov_i hlt hwin_t
      linarith
    · simp [hwin_d, hwin_t]

/-- **`H(|U|)` cost approximation of `greedyProcurementMechanism`** ([BlumrosenNisan2007],
Exercise 11.9(a)–(b), p. 299), reusing `SetCover.sum_greedy_le_harmonic_card_mul`. -/
theorem greedyProcurementMechanism_cost_le_harmonic_mul (S : N → Finset M) (U : Finset M)
    (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) {b : N → ℝ} (hb : 0 ≤ b)
    {C : Finset N} (hC : C ∈ setCoverFamily S U) :
    ∑ i ∈ (greedyProcurementMechanism S U hcov).alloc b, b i ≤
      (harmonic U.card : ℝ) * ∑ j ∈ C, b j := by
  have hsum :
      ∑ i ∈ (greedyProcurementMechanism S U hcov).alloc b, b i =
        ((greedy S b (supplierList N) U).map b).sum := by
    change ∑ i ∈ (greedy S b (supplierList N) U).toFinset, b i = _
    rw [List.sum_toFinset b nodup_greedy]
  rw [hsum]
  exact sum_greedy_le_harmonic_card_mul (fun j _ => hb j) (fun j _ => mem_supplierList j)
    (Finset.mem_filter.mp hC).2

/-- **`(1 + log |U|)` cost approximation of `greedyProcurementMechanism`** ([BlumrosenNisan2007],
Exercise 11.9(a)–(b), p. 299), reusing `SetCover.sum_greedy_le_one_add_log_mul`. -/
theorem greedyProcurementMechanism_cost_le_one_add_log_mul (S : N → Finset M) (U : Finset M)
    (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) {b : N → ℝ} (hb : 0 ≤ b)
    {C : Finset N} (hC : C ∈ setCoverFamily S U) :
    ∑ i ∈ (greedyProcurementMechanism S U hcov).alloc b, b i ≤
      (1 + Real.log U.card) * ∑ j ∈ C, b j := by
  have hsum :
      ∑ i ∈ (greedyProcurementMechanism S U hcov).alloc b, b i =
        ((greedy S b (supplierList N) U).map b).sum := by
    change ∑ i ∈ (greedy S b (supplierList N) U).toFinset, b i = _
    rw [List.sum_toFinset b nodup_greedy]
  rw [hsum]
  exact sum_greedy_le_one_add_log_mul (d := U.card) (fun j _ => hb j)
    (fun j _ => mem_supplierList j) (Finset.mem_filter.mp hC).2
    (fun _ _ => Finset.card_le_card Finset.inter_subset_right)

end ProcurementMechanism

end Cslib.Algorithms.Lean.CombinatorialAuction
