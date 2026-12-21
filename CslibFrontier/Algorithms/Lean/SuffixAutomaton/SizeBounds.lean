/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.SuffixAutomaton.Basic
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Linear Size Bounds and Sharpness for Suffix and Factor Automata

This module proves the exact worst-case state and transition bounds for the suffix automaton
(DAWG) and minimal factor automaton of a finite word `w : List α` over any alphabet with decidable
equality (`[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`; `[CrochemoreHancart1997]`, §7):

* **State bounds for the suffix automaton (`EndposState w`):**
  - `|w| + 1 ≤ Fintype.card (EndposState w)` for every word `w`, with exact values `1` on `[]` and
    `2` on singletons `[a]`.
  - `Fintype.card (EndposState w) ≤ 2 * |w| - 1` whenever `2 ≤ |w|`.
  - For `3 ≤ |w|`, equality `Fintype.card (EndposState w) = 2 * |w| - 1` holds only for words of
    the form `a :: List.replicate (|w| - 1) b` with `a ≠ b`
    (`eq_cons_replicate_of_card_endposState_eq`),
    and every such word attains `2 * |w| - 1` for all `2 ≤ |w|` (`card_endposState_extremal`).
* **Transition bounds for the suffix automaton (`dawgTransitions w`):**
  - `(dawgTransitions w).card ≤ 3 * |w| - 4` whenever `3 ≤ |w|`, proved by decomposing active
    transitions into the longest-path spanning tree of size `|Q| - 1` and injecting non-tree
    transitions into nonempty proper suffixes of `w` (`card_dawgTransitions_le`).
  - For pairwise distinct `a, b, c` and `3 ≤ n`, the word `a :: List.replicate (n - 2) b ++ [c]`
    attains exactly `3 * n - 4` active transitions (`card_dawgTransitions_extremal`).
* **Minimal factor automaton state bound (`factorClasses w`):**
  - `factorRightContext w u = {z ∈ w.factors | u ++ z <:+: w}` represents the exact Myhill–Nerode
    left quotient `(factorLang w).leftQuotient u` computably
    (`factorRightContext_eq_iff_leftQuotient_eq`).
  - Whenever `3 ≤ |w|`, `(factorClasses w).card ≤ 2 * |w| - 2` (`card_factorClasses_le`), strictly
    below `2 * |w| - 1` because on extremal words `a :: b^{n-1}` the distinct `endpos` classes of
    `[a, b]` and `[b]` collapse (`factorDFA_not_isReduced_extremal`).

## Main definitions

* `Cslib.Algorithms.Lean.SuffixAutomaton.factorRightContext`: computable finite right factor
  context `{z ∈ w.factors | u ++ z <:+: w}` of `u` in `w`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.factorClasses`: finite set of active Myhill–Nerode
  right-factor equivalence classes of `w`.

## Main results

* `Cslib.Algorithms.Lean.SuffixAutomaton.length_add_one_le_card_endposState`:
  `w.length + 1 ≤ Fintype.card (EndposState w)`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.card_endposState_le` and `card_endposState_extremal`:
  exact `2 * |w| - 1` state bound (`2 ≤ |w|`) and sharpness on `a :: b^{n-1}`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.card_dawgTransitions_le` and
  `card_dawgTransitions_extremal`: exact `3 * |w| - 4` transition bound (`3 ≤ |w|`) and sharpness
  on `a :: b^{n-2} ++ [c]`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.factorRightContext_eq_iff_leftQuotient_eq`,
  `card_factorClasses_le`, and `factorDFA_not_isReduced_extremal`: exact `2 * |w| - 2` bound for
  active states of the minimal factor automaton (`3 ≤ |w|`) and non-minimality witness for
  `factorDFA`.

## References

* [A. Blumer, J. Blumer, D. Haussler, A. Ehrenfeucht, M.-T. Chen, and J. Seiferas, *The smallest
  automaton recognizing the subwords of a text*][BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985].
* [M. Crochemore and C. Hancart, *Automata for Matching Patterns*][CrochemoreHancart1997], §7.
-/

public section

assert_not_exists Real

namespace Cslib.Algorithms.Lean.SuffixAutomaton

variable {α : Type*} [DecidableEq α]

/-! ## Laminar family cardinality bounds -/

/-- A finite family of finite sets is laminar if any two members are either disjoint or nested. -/
private def IsLaminar (ℱ : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

private theorem IsLaminar.subset {ℱ₁ ℱ₂ : Finset (Finset ℕ)} (h : IsLaminar ℱ₂) (hsub : ℱ₁ ⊆ ℱ₂) :
    IsLaminar ℱ₁ :=
  fun _ hA _ hB => h _ (hsub hA) _ (hsub hB)

/-- The inclusion-maximal members of a finite family of finite sets. -/
private def maxMembers (ℱ : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  ℱ.filter fun A => ∀ B ∈ ℱ, A ⊆ B → B = A

/-- The inclusion-maximal members `maxMembers ℱ` of a laminar family `ℱ` of nonempty subsets of
`S` are pairwise disjoint and partition `ℱ` into sub-families `ℱ.filter (· ⊆ A)`. -/
private theorem laminar_maximal_partition {S : Finset ℕ} {ℱ : Finset (Finset ℕ)}
    (hSub : ∀ A ∈ ℱ, A.Nonempty ∧ A ⊆ S) (hLam : IsLaminar ℱ) :
    ℱ.card = ∑ A ∈ maxMembers ℱ, (ℱ.filter (· ⊆ A)).card ∧
    ∑ A ∈ maxMembers ℱ, A.card = ((maxMembers ℱ).biUnion id).card ∧
    (maxMembers ℱ).biUnion id ⊆ S := by
  have hM_disj : Set.PairwiseDisjoint (maxMembers ℱ : Set (Finset ℕ)) id :=
    fun A hA B hB hne => by
      simp only [Finset.mem_coe, maxMembers, Finset.mem_filter] at hA hB
      exact (hLam A hA.1 B hB.1).resolve_right fun h =>
        h.elim (fun hAB => hne (hA.2 B hB.1 hAB).symm) (fun hBA => hne (hB.2 A hA.1 hBA))
  have hbiUnion : ℱ = (maxMembers ℱ).biUnion fun A => ℱ.filter (· ⊆ A) := by
    ext B
    simp only [Finset.mem_biUnion, Finset.mem_filter, maxMembers]
    refine ⟨fun hB => ?_, fun ⟨_, _, hB, _⟩ => hB⟩
    obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image (ℱ.filter (B ⊆ ·)) Finset.card
      ⟨B, Finset.mem_filter.mpr ⟨hB, Finset.Subset.rfl⟩⟩
    obtain ⟨hA_in, hBA⟩ := Finset.mem_filter.mp hA
    exact ⟨A, ⟨hA_in, fun C hC hAC => (Finset.eq_of_subset_of_card_le hAC
      (hmax C (Finset.mem_filter.mpr ⟨hC, hBA.trans hAC⟩))).symm⟩, hB, hBA⟩
  have hbi_disj :
      Set.PairwiseDisjoint (maxMembers ℱ : Set (Finset ℕ)) (fun A => ℱ.filter (· ⊆ A)) :=
    fun A₁ hA₁ A₂ hA₂ hne => Finset.disjoint_left.mpr fun B hB₁ hB₂ =>
      let ⟨hB, hBA₁⟩ := Finset.mem_filter.mp hB₁
      let ⟨z, hz⟩ := (hSub B hB).1
      Finset.disjoint_left.mp (hM_disj hA₁ hA₂ hne) (hBA₁ hz) ((Finset.mem_filter.mp hB₂).2 hz)
  refine ⟨by rw [← Finset.card_biUnion hbi_disj, ← hbiUnion],
    (Finset.card_biUnion hM_disj).symm, Finset.biUnion_subset.mpr fun A hA =>
      (hSub A (Finset.mem_filter.mp hA).1).2⟩

/-- Two-part size bound for a laminar family `ℱ` of nonempty subsets of `S` (`1 ≤ |S|`):
1. `|ℱ| + 1 ≤ 2 * |S|`;
2. `|ℱ| + 2 ≤ 2 * |S|` whenever some singleton `{x}` (`x ∈ S`) is absent from `ℱ`. -/
private theorem laminar_card_bounds :
    ∀ n : ℕ, ∀ {S : Finset ℕ}, S.card = n → ∀ {ℱ : Finset (Finset ℕ)},
      (∀ A ∈ ℱ, A.Nonempty ∧ A ⊆ S) → IsLaminar ℱ → 1 ≤ S.card →
      ℱ.card + 1 ≤ 2 * S.card ∧ ((∃ x ∈ S, {x} ∉ ℱ) → ℱ.card + 2 ≤ 2 * S.card) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hSn ℱ hSub hLam hS1
    have hproper (𝒢 : Finset (Finset ℕ)) (hGSub : ∀ A ∈ 𝒢, A.Nonempty ∧ A ⊆ S)
        (hGLam : IsLaminar 𝒢) (hSnot : S ∉ 𝒢) : 𝒢.card + 2 ≤ 2 * S.card := by
      obtain ⟨h𝒢_card, hsum_card, hbiUnion_sub⟩ := laminar_maximal_partition hGSub hGLam
      set M := maxMembers 𝒢
      have hM_sub : M ⊆ 𝒢 := Finset.filter_subset _ _
      have hsum_le_S : ∑ A ∈ M, A.card ≤ S.card := hsum_card ▸ Finset.card_le_card hbiUnion_sub
      have hA_lt {A : Finset ℕ} (hA : A ∈ M) : A.card < n :=
        hSn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨(hGSub A (hM_sub hA)).2, fun h => hSnot (h ▸ hM_sub hA)⟩)
      have hsum_bound : 𝒢.card + M.card ≤ 2 * ∑ A ∈ M, A.card := by
        have h := Finset.sum_le_sum fun A hA =>
          (ih A.card (hA_lt hA) rfl
            (fun B hB => ⟨(hGSub B (Finset.mem_filter.mp hB).1).1, (Finset.mem_filter.mp hB).2⟩)
            (hGLam.subset (Finset.filter_subset _ _))
            (Finset.one_le_card.mpr (hGSub A (hM_sub hA)).1)).1
        rwa [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl), mul_one, ← h𝒢_card,
          ← Finset.mul_sum] at h
      rcases Nat.lt_trichotomy M.card 1 with h0 | h1 | hgt
      · have : ∑ A ∈ M, A.card = 0 := by
          rw [Finset.card_eq_zero.mp (by omega : M.card = 0), Finset.sum_empty]
        omega
      · obtain ⟨A, hMA⟩ := Finset.card_eq_one.mp h1
        have : ∑ B ∈ M, B.card < n := by
          rw [hMA, Finset.sum_singleton]
          exact hA_lt (hMA ▸ Finset.mem_singleton_self A)
        omega
      · omega
    have h1 (𝒢 : Finset (Finset ℕ)) (hGSub : ∀ A ∈ 𝒢, A.Nonempty ∧ A ⊆ S)
        (hGLam : IsLaminar 𝒢) : 𝒢.card + 1 ≤ 2 * S.card := by
      by_cases hSin : S ∈ 𝒢
      · have := hproper (𝒢.erase S) (fun _ hA => hGSub _ (Finset.mem_of_mem_erase hA))
          (hGLam.subset (Finset.erase_subset _ _)) (Finset.notMem_erase S 𝒢)
        have := Finset.card_erase_add_one hSin
        omega
      · exact Nat.le_of_succ_le (hproper 𝒢 hGSub hGLam hSin)
    refine ⟨h1 ℱ hSub hLam, fun ⟨x, hxS, hxNot⟩ => ?_⟩
    have hlam1 : IsLaminar (insert {x} ℱ) := fun A hA B hB => by
      rcases Finset.mem_insert.mp hA with rfl | hA <;> rcases Finset.mem_insert.mp hB with rfl | hB
      · exact Or.inr (Or.inl Finset.Subset.rfl)
      · by_cases hxB : x ∈ B <;> simp [Finset.singleton_subset_iff, hxB]
      · by_cases hxA : x ∈ A <;> simp [Finset.singleton_subset_iff, hxA]
      · exact hLam A hA B hB
    have hb := h1 (insert {x} ℱ) (fun A hA => (Finset.mem_insert.mp hA).elim
      (fun h => h ▸ ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hxS⟩) (hSub A))
      hlam1
    rw [Finset.card_insert_of_notMem hxNot] at hb
    omega

/-! ## Basic and lower state bounds -/

private theorem card_endposState_eq_card_endposClasses (w : List α) :
    Fintype.card (EndposState w) = (endposClasses w).card :=
  Fintype.card_coe (endposClasses w)

private theorem mem_endpos_singleton_iff {w : List α} {c : α} {i : ℕ} :
    i ∈ endpos w [c] ↔ 1 ≤ i ∧ i ≤ w.length ∧ ∃ h : i - 1 < w.length, w[i - 1]'h = c := by
  rw [show [c] = [] ++ [c] from rfl, ← stepEndpos_endpos, mem_stepEndpos_iff, endpos_nil]
  simp only [Finset.mem_range]
  refine ⟨fun ⟨j, _, hlt, hc, hj⟩ => ?_,
    fun ⟨h1, hi, hlt, hc⟩ => ⟨i - 1, by omega, hlt, hc, by omega⟩⟩
  subst hj
  exact ⟨by omega, by omega, by omega, by simpa using hc⟩

theorem card_endposState_nil : Fintype.card (EndposState ([] : List α)) = 1 := by
  rw [card_endposState_eq_card_endposClasses]
  have h : endposClasses ([] : List α) = {{0}} := by
    ext E
    simp [mem_endposClasses_iff, Finset.range_one, eq_comm]
  rw [h, Finset.card_singleton]

/-- If `a` does not occur in `t` and `u` is a prefix of `t`, then `a :: u` occurs in `a :: t`
uniquely at its leading position `u.length + 1`. -/
private theorem endpos_cons_of_notMem_tail {a : α} {t u : List α}
    (ha : a ∉ t) (hu : u <+: t) :
    endpos (a :: t) (a :: u) = {u.length + 1} := by
  ext i
  rw [mem_endpos_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hi, ⟨s, hs⟩⟩ => ?_, fun h => ?_⟩
  · cases s with
    | nil => simpa [List.length_take_of_le hi] using (congrArg List.length hs).symm
    | cons x s' =>
      cases i with
      | zero => simp at hs
      | succ j =>
        rw [List.cons_append, List.take_succ_cons, List.cons.injEq] at hs
        exact absurd (List.mem_of_mem_take (hs.2 ▸ List.mem_append_right s' List.mem_cons_self)) ha
  · subst h
    refine ⟨by simp [hu.length_le], ?_⟩
    rw [List.take_succ_cons, ← List.prefix_iff_eq_take.mp hu]

theorem card_endposState_singleton (a : α) : Fintype.card (EndposState [a]) = 2 := by
  rw [card_endposState_eq_card_endposClasses]
  have hnil : endpos [a] [] = {0, 1} := by
    rw [endpos_nil, List.length_singleton]
    decide
  have hself : endpos [a] [a] = {1} :=
    endpos_cons_of_notMem_tail (by simp) List.nil_prefix
  have h : endposClasses [a] = {{0, 1}, {1}} := by
    ext E
    simp only [mem_endposClasses_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun hE => hE.elim (fun h => ⟨[], List.nil_infix, hnil.trans h.symm⟩)
      (fun h => ⟨[a], List.infix_rfl, hself.trans h.symm⟩)⟩
    rintro ⟨u, hu, rfl⟩
    rcases u with _ | ⟨b, _ | ⟨c, u'⟩⟩
    · exact Or.inl hnil
    · obtain rfl : b = a := List.mem_singleton.mp (hu.subset List.mem_cons_self)
      exact Or.inr hself
    · exact absurd hu.length_le (by simp)
  rw [h, Finset.card_pair (by decide)]

/-- Lower bound: the suffix automaton of `w` has at least `|w| + 1` active states (the `|w| + 1`
prefixes `w.take k` have distinct minimum end positions `k`). -/
theorem length_add_one_le_card_endposState (w : List α) :
    w.length + 1 ≤ Fintype.card (EndposState w) := by
  rw [card_endposState_eq_card_endposClasses, ← Finset.card_range (w.length + 1)]
  refine Finset.card_le_card_of_injOn (fun k => endpos w (w.take k))
    (fun k _ => endpos_mem_endposClasses w (List.take_prefix k w).isInfix)
    fun k₁ hk₁ k₂ hk₂ heq => ?_
  dsimp only at heq
  have hk₁' : k₁ ≤ w.length := Nat.le_of_lt_succ (Finset.mem_range.mp hk₁)
  have hk₂' : k₂ ≤ w.length := Nat.le_of_lt_succ (Finset.mem_range.mp hk₂)
  have h12 := le_of_mem_endpos (heq ▸ mem_endpos_take_self w hk₂')
  have h21 := le_of_mem_endpos (heq.symm ▸ mem_endpos_take_self w hk₁')
  simp only [List.length_take_of_le hk₁', List.length_take_of_le hk₂'] at h12 h21
  omega

/-! ## Upper state bound (`≤ 2|w| - 1`) and extremal characterization -/

private theorem card_endposClasses_le_of_toFinset_card_le_one {w : List α}
    (hw : 0 < w.length) (hcard : w.toFinset.card ≤ 1) :
    (endposClasses w).card ≤ w.length + 1 := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
    (le_antisymm hcard (Finset.one_le_card.mpr ⟨w[0], List.mem_toFinset.mpr (List.getElem_mem hw)⟩))
  have hsub : endposClasses w ⊆
      (Finset.range (w.length + 1)).image (fun k => endpos w (List.replicate k a)) := by
    intro E hE
    obtain ⟨u, hu, rfl⟩ := mem_endposClasses_iff.mp hE
    have hu_eq : u = List.replicate u.length a :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx =>
        Finset.mem_singleton.mp (ha ▸ List.mem_toFinset.mpr (hu.subset hx))⟩
    exact Finset.mem_image.mpr ⟨u.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hu.length_le),
      congrArg _ hu_eq.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))

private theorem eq_singleton_head_of_one_mem_endpos {w u : List α} (hw : 0 < w.length)
    (h1 : 1 ∈ endpos w u) (h0 : 0 ∉ endpos w u) : u = [w[0]'hw] := by
  have hle := le_of_mem_endpos h1
  rcases u with _ | ⟨c, _ | ⟨d, u'⟩⟩
  · exact absurd (zero_mem_endpos_iff.mpr rfl) h0
  · exact congrArg (· :: []) (mem_endpos_singleton_iff.mp h1).2.2.2.symm
  · simp at hle

/-- Letter-partition laminar bound: if `ℱ' = (endposClasses w).erase (endpos w [])`, then
`ℱ'.card + w.toFinset.card ≤ 2 * w.length`, improving by `1` whenever `w` is nonempty and its
first letter recurs (`endpos w [w[0]] ≠ {1}`). -/
private theorem card_erase_root_add_alphabet_le (w : List α) :
    ((endposClasses w).erase (endpos w [])).card + w.toFinset.card +
      (if ∃ h : 0 < w.length, endpos w [w[0]'h] ≠ {1} then 1 else 0) ≤ 2 * w.length := by
  set ℱ' := (endposClasses w).erase (endpos w [])
  let P (c : α) : Finset ℕ := endpos w [c]
  let F (c : α) := ℱ'.filter (· ⊆ P c)
  have hP_disj : Set.PairwiseDisjoint (w.toFinset : Set α) P := fun c₁ _ c₂ _ hne =>
    Finset.disjoint_left.mpr fun i h₁ h₂ =>
      hne ((mem_endpos_singleton_iff.mp h₁).2.2.2.symm.trans (mem_endpos_singleton_iff.mp h₂).2.2.2)
  have hP_union : w.toFinset.biUnion P = Finset.Icc 1 w.length := by
    ext i
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_Icc, P, mem_endpos_singleton_iff]
    exact ⟨fun ⟨_, _, h1, hi, _, _⟩ => ⟨h1, hi⟩,
      fun ⟨h1, hi⟩ => ⟨w[i - 1]'(by omega), List.getElem_mem _, h1, hi, by omega, rfl⟩⟩
  have hP_sum : ∑ c ∈ w.toFinset, (P c).card = w.length := by
    simpa [hP_union] using (Finset.card_biUnion hP_disj).symm
  have hℱ'_cover : ℱ' = w.toFinset.biUnion F := by
    ext E
    simp only [Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset, F]
    refine ⟨fun hE => ?_, fun ⟨_, _, hE, _⟩ => hE⟩
    obtain ⟨u, hu, rfl⟩ := mem_endposClasses_iff.mp (Finset.mem_of_mem_erase hE)
    have hune : u ≠ [] := fun h0 => (Finset.mem_erase.mp hE).1 (h0 ▸ rfl)
    exact ⟨u.getLast hune, hu.subset (List.getLast_mem hune), hE,
      endpos_subset_of_suffix ⟨u.dropLast, List.dropLast_append_getLast hune⟩⟩
  have hℱ'_disj : Set.PairwiseDisjoint (w.toFinset : Set α) F :=
    fun c₁ hc₁ c₂ hc₂ hne => Finset.disjoint_left.mpr fun E hE₁ hE₂ =>
      let ⟨hE_in, hEP₁⟩ := Finset.mem_filter.mp hE₁
      let ⟨i, hi⟩ := nonempty_of_mem_endposClasses (Finset.mem_of_mem_erase hE_in)
      Finset.disjoint_left.mp (hP_disj hc₁ hc₂ hne) (hEP₁ hi) ((Finset.mem_filter.mp hE₂).2 hi)
  have hℱ'_sum : ℱ'.card + w.toFinset.card = ∑ c ∈ w.toFinset, ((F c).card + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl), mul_one,
      ← Finset.card_biUnion hℱ'_disj, ← hℱ'_cover]
  have h2P_sum : 2 * w.length = ∑ c ∈ w.toFinset, (2 * (P c).card) := by
    rw [← Finset.mul_sum, hP_sum]
  have hlam : IsLaminar ℱ' := fun _ hA _ hB =>
    endpos_laminar (Finset.mem_of_mem_erase hA) (Finset.mem_of_mem_erase hB)
  have h_bound (c : α) (hc : c ∈ w.toFinset) :=
    laminar_card_bounds (P c).card rfl (ℱ := F c)
      (fun A hA =>
        ⟨nonempty_of_mem_endposClasses (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1),
          (Finset.mem_filter.mp hA).2⟩)
      (hlam.subset (Finset.filter_subset _ _)) (by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hc)
        exact Finset.one_le_card.mpr
          ⟨i + 1, mem_endpos_singleton_iff.mpr ⟨by omega, hi, by omega, by simp⟩⟩)
  split_ifs with h
  · obtain ⟨hw, hne⟩ := h
    let a := w[0]'hw
    have ha : a ∈ w.toFinset := List.mem_toFinset.mpr (List.getElem_mem hw)
    have h1_not : ({1} : Finset ℕ) ∉ F a := fun hmem => by
      obtain ⟨u, _, hu⟩ :=
        mem_endposClasses_iff.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).1)
      exact hne (eq_singleton_head_of_one_mem_endpos hw (hu.symm ▸ Finset.mem_singleton_self 1)
        (hu.symm ▸ by simp) ▸ hu)
    have hstrict := (h_bound a ha).2 ⟨1, mem_endpos_singleton_iff.mpr ⟨le_rfl, hw, hw, rfl⟩, h1_not⟩
    have hrest := Finset.sum_le_sum (s := w.toFinset.erase a) fun c hc =>
      (h_bound c (Finset.mem_of_mem_erase hc)).1
    have hs1 := Finset.add_sum_erase w.toFinset (fun c => (F c).card + 1) ha
    have hs2 := Finset.add_sum_erase w.toFinset (fun c => 2 * (P c).card) ha
    omega
  · have := Finset.sum_le_sum (s := w.toFinset) fun c hc => (h_bound c hc).1
    omega

/-- **Linear state upper bound for the suffix automaton**
(`[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`; `[CrochemoreHancart1997]`, §7):
for every word `w` of length `≥ 2`, the suffix automaton has at most `2 * |w| - 1` active states. -/
theorem card_endposState_le {w : List α} (hw : 2 ≤ w.length) :
    Fintype.card (EndposState w) ≤ 2 * w.length - 1 := by
  rw [card_endposState_eq_card_endposClasses]
  have := Finset.card_erase_add_one (endpos_mem_endposClasses w List.nil_infix)
  have := card_erase_root_add_alphabet_le w
  rcases Nat.lt_or_ge w.toFinset.card 2 with hlt | hge
  · have := card_endposClasses_le_of_toFinset_card_le_one (w := w) (by omega) (by omega)
    omega
  · omega

/-- **Extremal classification**: for `3 ≤ |w|`, attaining the maximum `2 * |w| - 1` active states
forces `w = a :: List.replicate (|w| - 1) b` for two distinct letters `a ≠ b`. -/
theorem eq_cons_replicate_of_card_endposState_eq {w : List α} (hw : 3 ≤ w.length)
    (hcard : Fintype.card (EndposState w) = 2 * w.length - 1) :
    ∃ a b : α, a ≠ b ∧ w = a :: List.replicate (w.length - 1) b := by
  rw [card_endposState_eq_card_endposClasses] at hcard
  have hce := Finset.card_erase_add_one (endpos_mem_endposClasses w List.nil_infix)
  have hbound := card_erase_root_add_alphabet_le w
  have hw0_pos : 0 < w.length := by omega
  let a : α := w[0]
  have halph_eq : w.toFinset.card = 2 := by
    by_contra hne
    have := card_endposClasses_le_of_toFinset_card_le_one hw0_pos (by omega)
    omega
  have hendpos_a : endpos w [a] = {1} := by
    by_contra hne
    have : ∃ h : 0 < w.length, endpos w [w[0]'h] ≠ {1} := ⟨hw0_pos, hne⟩
    simp only [this, ↓reduceIte] at hbound
    omega
  have ha_mem : a ∈ w.toFinset := List.mem_toFinset.mpr (List.getElem_mem hw0_pos)
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_erase_of_mem ha_mem, halph_eq])
  have hab : a ≠ b := (Finset.mem_erase.mp (hb_eq.symm ▸ Finset.mem_singleton_self b)).1.symm
  refine ⟨a, b, hab, List.ext_getElem
    (by
      simp only [List.length_cons, List.length_replicate]
      omega) fun j hj1 hj2 => ?_⟩
  cases j with
  | zero => rfl
  | succ k =>
    simp only [List.getElem_cons_succ, List.getElem_replicate]
    refine Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_erase.mpr
      ⟨fun hka => ?_, List.mem_toFinset.mpr (List.getElem_mem hj1)⟩)
    have hk2 : k + 2 ∈ endpos w [a] :=
      mem_endpos_singleton_iff.mpr ⟨by omega, hj1, by omega, by simpa using hka⟩
    rw [hendpos_a, Finset.mem_singleton] at hk2
    omega

/-! ## Sharpness of `2 * n - 1` states on `a :: b^{n-1}` -/

private theorem endpos_cons_replicate_head {a b : α} (hab : a ≠ b) (m : ℕ) {k : ℕ} (hk : k ≤ m) :
    endpos (a :: List.replicate m b) (a :: List.replicate k b) = {k + 1} := by
  have ha : a ∉ List.replicate m b := fun h => hab (List.eq_of_mem_replicate h)
  have hu : List.replicate k b <+: List.replicate m b :=
    ⟨List.replicate (m - k) b, by rw [← List.replicate_add, Nat.add_sub_of_le hk]⟩
  simpa only [List.cons_append, List.length_replicate] using endpos_cons_of_notMem_tail ha hu

private theorem endpos_cons_replicate_tail {a b : α} (hab : a ≠ b) (m : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    endpos (a :: List.replicate m b) (List.replicate k b) = Finset.Icc (k + 1) (m + 1) := by
  ext i
  cases i with
  | zero =>
    simp only [mem_endpos_iff, List.take_zero, List.suffix_nil, List.replicate_eq_nil_iff,
      Finset.mem_Icc]
    omega
  | succ r =>
    simp only [mem_endpos_iff, List.length_cons, List.length_replicate, Finset.mem_Icc,
      List.take_succ_cons, List.take_replicate]
    refine ⟨fun ⟨hr, s, hs⟩ => ⟨?_, hr⟩, fun ⟨hkr, hr⟩ =>
      ⟨hr, a :: List.replicate (r - k) b, by
        simp [Nat.min_eq_left (by omega : r ≤ m), show r - k + k = r by omega]⟩⟩
    cases s with
    | nil =>
      cases k with
      | zero => omega
      | succ k' => exact absurd (List.cons.inj hs).1.symm hab
    | cons _ s' =>
      simp only [List.cons_append, List.cons.injEq] at hs
      have hlen := congrArg List.length hs.2
      simp only [List.length_append, List.length_replicate] at hlen
      omega

/-- On `a :: b^m` (`a ≠ b`, `2 ≤ m`), both `[a, b]` and `[b]` are factors with distinct `endpos`
sets (`{2}` vs. `Icc 2 (m + 1)`). -/
private theorem extremal_ab_props {a b : α} (hab : a ≠ b) {m : ℕ} (hm : 2 ≤ m) :
    let w := a :: List.replicate m b
    [a, b] <:+: w ∧ [b] <:+: w ∧ endpos w [a, b] ≠ endpos w [b] := by
  intro w
  have hrep : List.replicate m b = b :: List.replicate (m - 1) b := by
    rw [← List.replicate_succ, show m - 1 + 1 = m by omega]
  refine ⟨⟨[], List.replicate (m - 1) b, by simp [w, hrep]⟩,
    ⟨[a], List.replicate (m - 1) b, by simp [w, hrep]⟩, fun heq => ?_⟩
  have h1 : endpos w [a, b] = {2} := by
    simpa [List.replicate_one] using endpos_cons_replicate_head hab m (k := 1) (by omega)
  have h2 : endpos w [b] = Finset.Icc 2 (m + 1) := by
    simpa [List.replicate_one] using endpos_cons_replicate_tail hab m (k := 1) le_rfl (by omega)
  have h3 : (3 : ℕ) ∈ endpos w [b] := h2 ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← heq, h1] at h3
  simp at h3

/-- Distinct suffix intervals `Icc (k + 2) (m + 1)` for `k < m - 1`. -/
private theorem card_image_Icc_top (m : ℕ) :
    ((Finset.range (m - 1)).image fun k => Finset.Icc (k + 2) (m + 1)).card = m - 1 := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hc := congrArg Finset.card hij
  simp only [Nat.card_Icc] at hc
  omega

/-- **Sharpness of `2 * n - 1` active states**
(`[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`; `[CrochemoreHancart1997]`, §7):
for `2 ≤ n` and distinct letters `a ≠ b`, the word `a :: List.replicate (n - 1) b` has length `n`
and exactly `2 * n - 1` active DAWG states. -/
theorem card_endposState_extremal {a b : α} (hab : a ≠ b) {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (EndposState (a :: List.replicate (n - 1) b)) = 2 * n - 1 := by
  let m := n - 1
  let w := a :: List.replicate m b
  have hwlen : w.length = n := by grind
  apply le_antisymm ((card_endposState_le (w := w) (by omega)).trans_eq (by rw [hwlen]))
  rw [card_endposState_eq_card_endposClasses]
  let A : Finset (Finset ℕ) := {Finset.range (n + 1)}
  let B : Finset (Finset ℕ) := (Finset.range n).image fun k => ({k + 1} : Finset ℕ)
  let C : Finset (Finset ℕ) := (Finset.range (m - 1)).image fun k => Finset.Icc (k + 2) (m + 1)
  have hA_sub : A ⊆ endposClasses w := Finset.singleton_subset_iff.mpr
    (hwlen ▸ endpos_nil w ▸ endpos_mem_endposClasses w List.nil_infix)
  have hB_sub : B ⊆ endposClasses w := Finset.image_subset_iff.mpr fun k hk => by
    have := Finset.mem_range.mp hk
    rw [← endpos_cons_replicate_head hab m (by omega)]
    exact endpos_mem_endposClasses w ⟨[], List.replicate (m - k) b,
      by simp [w, show k + (m - k) = m by omega]⟩
  have hC_sub : C ⊆ endposClasses w := Finset.image_subset_iff.mpr fun k hk => by
    have := Finset.mem_range.mp hk
    rw [← endpos_cons_replicate_tail hab m (k := k + 1) (by omega) (by omega)]
    exact endpos_mem_endposClasses w ⟨[a], List.replicate (m - (k + 1)) b,
      by simp [w, show k + 1 + (m - (k + 1)) = m by omega]⟩
  have hBC : Disjoint B C := Finset.disjoint_left.mpr fun E hEB hEC => by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hEB
    obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hEC
    have := Finset.mem_range.mp hk₂
    have hcard := congrArg Finset.card heq
    rw [Nat.card_Icc, Finset.card_singleton] at hcard
    omega
  have hA_BC : Disjoint A (B ∪ C) := Finset.disjoint_left.mpr fun E hEA hEBC => by
    have h0 : (0 : ℕ) ∈ E :=
      (Finset.mem_singleton.mp hEA).symm ▸ Finset.mem_range.mpr (Nat.succ_pos n)
    rcases Finset.mem_union.mp hEBC with h | h <;>
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
        simp at h0
  have hB_card : B.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_range]
  have hC_card : C.card = m - 1 := card_image_Icc_top m
  have hA_card : A.card = 1 := Finset.card_singleton _
  have htot : (A ∪ (B ∪ C)).card = 2 * n - 1 := by finset_card [A, B, C]
  exact htot ▸ Finset.card_le_card (Finset.union_subset hA_sub (Finset.union_subset hB_sub hC_sub))

/-! ## Transition upper bound (`≤ 3|w| - 4`) via longest-path spanning tree -/

/-- Parent state of a non-root active state `q` in the longest-path spanning tree of the DAWG. -/
private def parentState (w : List α) (q : EndposState w) : EndposState w :=
  ⟨endpos w (longestWord w q).dropLast,
    endpos_mem_endposClasses w ((List.dropLast_prefix _).isInfix.trans (longestWord_isInfix w q))⟩

private def treeEdge (w : List α) (q : EndposState w) (hq : q ≠ rootState w) :
    EndposState w × α × EndposState w :=
  (parentState w q, (longestWord w q).getLast (longestWord_ne_nil_of_ne_root hq), q)

private def treeEdges (w : List α) : Finset (EndposState w × α × EndposState w) :=
  ((Finset.univ : Finset (EndposState w)).erase (rootState w)).attach.image fun ⟨q, hq⟩ =>
    treeEdge w q (Finset.ne_of_mem_erase hq)

private theorem mem_treeEdges_iff {w : List α} {p q : EndposState w} {a : α} :
    (p, a, q) ∈ treeEdges w ↔ longestWord w p ++ [a] = longestWord w q := by
  constructor
  · intro hmem
    obtain ⟨⟨q', hq'⟩, _, heq⟩ := Finset.mem_image.mp hmem
    simp only [treeEdge, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hsplit := List.dropLast_append_getLast
      (longestWord_ne_nil_of_ne_root (Finset.ne_of_mem_erase hq'))
    exact (congrArg (· ++ [_]) (eq_longestWord_of_append_eq hsplit).symm).trans hsplit
  · intro hlong
    have hqne : q ≠ rootState w := fun h0 => by
      have := congrArg List.length hlong
      simp [h0] at this
    refine Finset.mem_image.mpr ⟨⟨q, Finset.mem_erase.mpr ⟨hqne, Finset.mem_univ q⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    simp only [treeEdge, Prod.mk.injEq, and_true]
    exact ⟨Subtype.ext (by simp [parentState, ← hlong, endpos_longestWord]), by simp [← hlong]⟩

private theorem treeEdges_subset_dawgTransitions (w : List α) :
    treeEdges w ⊆ dawgTransitions w := by
  intro e he
  obtain ⟨⟨q, hq⟩, _, rfl⟩ := Finset.mem_image.mp he
  have hne := longestWord_ne_nil_of_ne_root (Finset.ne_of_mem_erase hq)
  have hstep : stepEndpos w (parentState w q).val ((longestWord w q).getLast hne) = q.val := by
    simpa only [parentState, stepEndpos_endpos, List.dropLast_append_getLast hne] using
      endpos_longestWord w q
  simp [treeEdge, mem_dawgTransitions_iff, stepState, hstep,
    nonempty_of_mem_endposClasses q.property]

private theorem card_treeEdges (w : List α) :
    (treeEdges w).card = Fintype.card (EndposState w) - 1 := by
  unfold treeEdges
  rw [Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h => by
    simp only [treeEdge, Prod.mk.injEq] at h
    exact Subtype.ext h.2.2),
    Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- Non-tree edge suffix map `(p, a, q) ↦ longestWord w p ++ [a] ++ w.drop (max q)`. -/
private def edgeSuffix (w : List α) (e : EndposState w × α × EndposState w) : List α :=
  longestWord w e.1 ++ [e.2.1] ++
    w.drop (e.2.2.val.max' (nonempty_of_mem_endposClasses e.2.2.property))

private theorem stepState_eq_some_endpos {w : List α} {p q : EndposState w} {a : α}
    (h : stepState w p a = some q) :
    endpos w (longestWord w p ++ [a]) = q.val := by
  unfold stepState at h
  split_ifs at h with hne
  have hval : stepEndpos w p.val a = q.val := congrArg Subtype.val (Option.some.inj h)
  rw [← hval, ← endpos_longestWord w p, stepEndpos_endpos]

private theorem edgeSuffix_props {w : List α} {e : EndposState w × α × EndposState w}
    (he : e ∈ dawgTransitions w \ treeEdges w) :
    edgeSuffix w e <:+ w ∧ edgeSuffix w e ≠ [] ∧ edgeSuffix w e ≠ w := by
  obtain ⟨p, a, q⟩ := e
  obtain ⟨htr, hnot⟩ := Finset.mem_sdiff.mp he
  have hend := stepState_eq_some_endpos (mem_dawgTransitions_iff.mp htr)
  let m := q.val.max' (nonempty_of_mem_endposClasses q.property)
  have hm_mem : m ∈ q.val := Finset.max'_mem _ _
  have hm_le : m ≤ w.length := (mem_endpos_iff.mp (hend ▸ hm_mem)).1
  refine ⟨append_isSuffix_iff_mem_endpos.mpr ⟨List.drop_suffix m w, by
      rwa [List.length_drop, show w.length - (w.length - m) = m by omega, hend]⟩,
    by simp [edgeSuffix], fun hw_eq => ?_⟩
  have hlen := congrArg List.length hw_eq
  simp only [edgeSuffix, List.length_append, List.length_singleton, List.length_drop] at hlen
  have hq_le := le_of_mem_endpos ((endpos_longestWord w q).symm ▸ hm_mem)
  exact hnot (mem_treeEdges_iff.mpr
    (eq_longestWord_of_length_eq hend (le_antisymm (length_le_longestWord hend) (by grind))))

private theorem edgeSuffix_injOn (w : List α) :
    Set.InjOn (edgeSuffix w) ((dawgTransitions w \ treeEdges w : Finset _) : Set _) := by
  rintro ⟨p₁, a₁, q₁⟩ h₁ ⟨p₂, a₂, q₂⟩ h₂ heq
  wlog hle : (longestWord w p₁).length ≤ (longestWord w p₂).length generalizing p₁ a₁ q₁ p₂ a₂ q₂
  · exact (this p₂ a₂ q₂ h₂ p₁ a₁ q₁ h₁ heq.symm (Nat.le_of_not_ge hle)).symm
  obtain ⟨htr₁, hnot₁⟩ := Finset.mem_sdiff.mp h₁
  have hstep₁ := mem_dawgTransitions_iff.mp htr₁
  have hstep₂ := mem_dawgTransitions_iff.mp (Finset.mem_sdiff.mp h₂).1
  have hlen_eq : (longestWord w p₁).length = (longestWord w p₂).length := by
    refine le_antisymm hle (Nat.le_of_not_lt fun hlt => ?_)
    have htake := congrArg (List.take ((longestWord w p₁).length + 1)) heq
    simp only [edgeSuffix, List.append_assoc] at htake
    rw [← List.append_assoc (longestWord w p₁) [a₁],
      List.take_left' (by simp : (longestWord w p₁ ++ [a₁]).length = (longestWord w p₁).length + 1),
      List.take_append_of_le_length (by omega)] at htake
    have hpref := eq_longestWord_of_append_eq
      (List.take_append_drop ((longestWord w p₁).length + 1) (longestWord w p₂))
    have hsub : (⟨endpos w ((longestWord w p₂).take ((longestWord w p₁).length + 1)),
        endpos_mem_endposClasses w
          ((List.take_prefix _ _).isInfix.trans (longestWord_isInfix w p₂))⟩ :
        EndposState w) = q₁ :=
      Subtype.ext ((congrArg (endpos w) htake.symm).trans (stepState_eq_some_endpos hstep₁))
    exact hnot₁ (mem_treeEdges_iff.mpr (htake.trans (hpref.trans (congrArg (longestWord w) hsub))))
  have hpa : longestWord w p₁ ++ [a₁] = longestWord w p₂ ++ [a₂] := by
    have htake := congrArg (List.take ((longestWord w p₁).length + 1)) heq
    simp only [edgeSuffix] at htake
    rwa [List.take_left' (by simp), hlen_eq, List.take_left' (by simp)] at htake
  obtain ⟨hlong_eq, ha_eq⟩ := List.append_inj hpa hlen_eq
  obtain rfl : a₁ = a₂ := List.singleton_inj.mp ha_eq
  obtain rfl : p₁ = p₂ :=
    Subtype.ext (by rw [← endpos_longestWord w p₁, ← endpos_longestWord w p₂, hlong_eq])
  obtain rfl : q₁ = q₂ := Option.some.inj (hstep₁.symm.trans hstep₂)
  rfl

/-- **Linear transition upper bound for the suffix automaton**
(`[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`; `[CrochemoreHancart1997]`, §7):
for every word `w` of length `≥ 3`, the DAWG has at most `3 * |w| - 4` active transitions. -/
theorem card_dawgTransitions_le {w : List α} (hw : 3 ≤ w.length) :
    (dawgTransitions w).card ≤ 3 * w.length - 4 := by
  let S := (Finset.Icc 1 (w.length - 1)).image fun k => w.drop k
  have hS_card : S.card ≤ w.length - 1 := Finset.card_image_le.trans_eq (by simp)
  have hmaps : Set.MapsTo (edgeSuffix w)
      ((dawgTransitions w \ treeEdges w : Finset _) : Set _) (S : Set _) := fun e he => by
    obtain ⟨hsuf, hne_nil, hne_w⟩ := edgeSuffix_props he
    have := List.length_pos_iff.mpr hne_nil
    have := lt_of_le_of_ne hsuf.length_le fun h => hne_w (hsuf.eq_of_length h)
    exact Finset.mem_image.mpr ⟨w.length - (edgeSuffix w e).length,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (List.suffix_iff_eq_drop.mp hsuf).symm⟩
  have hsplit := Finset.card_sdiff_add_card_eq_card (treeEdges_subset_dawgTransitions w)
  rcases Nat.lt_or_eq_of_le (card_endposState_le (w := w) (by omega)) with hQ_lt | hQ_eq
  · have := Finset.card_le_card_of_injOn (edgeSuffix w) hmaps (edgeSuffix_injOn w)
    rw [card_treeEdges] at hsplit
    omega
  · obtain ⟨a, b, hab, hw_eq⟩ := eq_cons_replicate_of_card_endposState_eq hw hQ_eq
    have hb_in_S : [b] ∈ S := by
      refine Finset.mem_image.mpr ⟨w.length - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      generalize hn : w.length = n at hw hw_eq ⊢
      rw [hw_eq, show n - 1 = (n - 2) + 1 by omega]
      simp
    have hmaps' : Set.MapsTo (edgeSuffix w)
        ((dawgTransitions w \ treeEdges w : Finset _) : Set _) (S.erase [b] : Set _) := by
      rintro ⟨p, c, q⟩ he
      refine Finset.mem_erase.mpr ⟨fun heq_b => ?_, hmaps he⟩
      obtain ⟨htr, hnot⟩ := Finset.mem_sdiff.mp he
      have hend := stepState_eq_some_endpos (mem_dawgTransitions_iff.mp htr)
      have hlen_b := congrArg List.length heq_b
      simp only [edgeSuffix, List.length_append, List.length_singleton, List.length_drop] at hlen_b
      have hp_nil : longestWord w p = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hdrop_nil : w.drop (q.val.max' (nonempty_of_mem_endposClasses q.property)) = [] :=
        List.eq_nil_of_length_eq_zero (by grind)
      obtain rfl : c = b :=
        List.singleton_inj.mp (by simpa [edgeSuffix, hp_nil, hdrop_nil] using heq_b)
      have hq_end : q.val = endpos w [c] := by rw [← hend, hp_nil, List.nil_append]
      have h2 : 2 ∈ endpos w (longestWord w q) := by
        rw [endpos_longestWord, hq_end, hw_eq, mem_endpos_singleton_iff]
        exact ⟨by omega, by grind, by grind, by simp⟩
      have hge1 : 1 ≤ (longestWord w q).length := by
        simpa using length_le_longestWord (w := w) (q := q) (u := [c]) hq_end.symm
      rcases Nat.eq_or_lt_of_le (le_of_mem_endpos h2) with hlen2 | hlt2
      · have ht2 : w.take 2 = [a, c] := by
          rw [hw_eq, show w.length - 1 = (w.length - 2) + 1 by omega, List.replicate_succ]
          rfl
        have hq_ab : longestWord w q = [a, c] :=
          ((mem_endpos_iff.mp h2).2.eq_of_length (ht2 ▸ hlen2)).trans ht2
        exact (extremal_ab_props hab (by omega : 2 ≤ w.length - 1)).2.2
          (by rw [← hw_eq, ← hq_ab, endpos_longestWord, hq_end])
      · refine hnot (mem_treeEdges_iff.mpr ?_)
        rw [hp_nil, List.nil_append]
        exact eq_longestWord_of_length_eq hq_end.symm (by grind)
    have := Finset.card_le_card_of_injOn (edgeSuffix w) hmaps' (edgeSuffix_injOn w)
    have := Finset.card_erase_add_one hb_in_S
    rw [card_treeEdges] at hsplit
    omega

/-! ## Sharpness of `3 * n - 4` transitions on `a :: b^{n-2} ++ [c]` -/

/-- Appending a letter distinct from `u`'s last character leaves `endpos w u` unchanged. -/
private theorem endpos_append_singleton_of_getLast_ne {w u : List α} {c : α}
    (hu : u ≠ []) (hlast : u.getLast hu ≠ c) :
    endpos (w ++ [c]) u = endpos w u := by
  ext i
  simp only [mem_endpos_iff, List.length_append, List.length_singleton]
  refine ⟨fun ⟨hi, hsuf⟩ => ?_,
    fun ⟨hi, hsuf⟩ => ⟨by omega, by rwa [List.take_append_of_le_length hi]⟩⟩
  have hne : i ≠ w.length + 1 := by
    rintro rfl
    rw [show w.length + 1 = (w ++ [c]).length by simp, List.take_length] at hsuf
    exact hlast ((List.append_singleton_isSuffix_iff (u := [])).mp
      (List.IsSuffix.trans ⟨u.dropLast, List.dropLast_append_getLast hu⟩ hsuf)).2
  exact ⟨by omega, by rwa [List.take_append_of_le_length (by omega)] at hsuf⟩

private theorem endpos_abmc_head {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (m : ℕ)
    {k : ℕ} (hk : k ≤ m) :
    endpos (a :: List.replicate m b ++ [c]) (a :: List.replicate k b) = {k + 1} :=
  (endpos_append_singleton_of_getLast_ne (List.cons_ne_nil _ _) fun h =>
    (List.mem_cons.mp (h ▸ List.getLast_mem _)).elim hac.symm
      (fun hm => hbc.symm (List.eq_of_mem_replicate hm))).trans
    (endpos_cons_replicate_head hab m hk)

private theorem endpos_abmc_b {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (m : ℕ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    endpos (a :: List.replicate m b ++ [c]) (List.replicate k b) = Finset.Icc (k + 1) (m + 1) :=
  (endpos_append_singleton_of_getLast_ne (List.ne_nil_of_length_pos (by simp; omega)) fun h =>
    hbc.symm (List.eq_of_mem_replicate (h ▸ List.getLast_mem _))).trans
    (endpos_cons_replicate_tail hab m hk1 hkm)

private def dawgEdgeKeys (w : List α) : Finset (Finset ℕ × α) :=
  (dawgTransitions w).image fun e => (e.1.val, e.2.1)

private theorem mem_dawgEdgeKeys_of_eq {w u : List α} {E : Finset ℕ} {x : α}
    (hE : endpos w u = E) (hux : u ++ [x] <:+: w) :
    (E, x) ∈ dawgEdgeKeys w := by
  subst hE
  let p : EndposState w :=
    ⟨endpos w u, endpos_mem_endposClasses w ((List.prefix_append u [x]).isInfix.trans hux)⟩
  let q : EndposState w := ⟨endpos w (u ++ [x]), endpos_mem_endposClasses w hux⟩
  refine Finset.mem_image.mpr ⟨(p, x, q), mem_dawgTransitions_iff.mpr ?_, rfl⟩
  simp [stepState, stepEndpos_endpos, endpos_nonempty_iff_isInfix.mpr hux, p, q]

private def abmcEdgeKeys (a b c : α) (m : ℕ) : Finset (Finset ℕ × α) :=
  ({Finset.range (m + 3)} ×ˢ ({a, b, c} : Finset α)) ∪
  ((((Finset.range m).image fun k => (({k + 1} : Finset ℕ), b)) ∪ {(({m + 1} : Finset ℕ), c)}) ∪
    (((Finset.range (m - 1)).image fun k => Finset.Icc (k + 2) (m + 1)) ×ˢ ({b, c} : Finset α)))

private theorem card_abmcEdgeKeys {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {m : ℕ} (hm : 1 ≤ m) :
    (abmcEdgeKeys a b c m).card = 3 * m + 2 := by
  let G₀ : Finset (Finset ℕ × α) := {Finset.range (m + 3)} ×ˢ ({a, b, c} : Finset α)
  let G₁b : Finset (Finset ℕ × α) := (Finset.range m).image fun k => (({k + 1} : Finset ℕ), b)
  let G₁ : Finset (Finset ℕ × α) := G₁b ∪ {(({m + 1} : Finset ℕ), c)}
  let G₂ : Finset (Finset ℕ × α) :=
    ((Finset.range (m - 1)).image fun k => Finset.Icc (k + 2) (m + 1)) ×ˢ ({b, c} : Finset α)
  have hG₀ : G₀.card = 3 := by
    rw [Finset.card_product, Finset.card_singleton,
      Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hG₁ : G₁.card = m + 1 := by
    have hd : Disjoint G₁b {(({m + 1} : Finset ℕ), c)} := Finset.disjoint_left.mpr fun p h1 h2 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      exact hbc (Prod.mk.inj (Finset.mem_singleton.mp h2)).2
    rw [Finset.card_union_of_disjoint hd, Finset.card_singleton,
      Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_range]
  have hG₂ : G₂.card = (m - 1) * 2 := by
    rw [Finset.card_product, card_image_Icc_top m, Finset.card_pair hbc]
  have hG₁_prop : ∀ p ∈ G₁, (0 : ℕ) ∉ p.1 ∧ p.1.card = 1 := fun p hp => by
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨by simp, Finset.card_singleton _⟩
    · exact Finset.mem_singleton.mp h ▸ ⟨by simp, Finset.card_singleton _⟩
  have hG₂_prop : ∀ p ∈ G₂, (0 : ℕ) ∉ p.1 ∧ 2 ≤ p.1.card := fun p hp => by
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (Finset.mem_product.mp hp).1
    have := Finset.mem_range.mp hk
    rw [← heq]
    refine ⟨by simp, ?_⟩
    rw [Nat.card_Icc]
    omega
  have d12 : Disjoint G₁ G₂ := Finset.disjoint_left.mpr fun p h1 h2 =>
    absurd ((hG₁_prop p h1).2 ▸ (hG₂_prop p h2).2) (by decide)
  have d0 : Disjoint G₀ (G₁ ∪ G₂) := Finset.disjoint_left.mpr fun p h0 h12 => by
    have hz : (0 : ℕ) ∈ p.1 :=
      (Finset.mem_singleton.mp (Finset.mem_product.mp h0).1) ▸ Finset.mem_range.mpr (Nat.succ_pos _)
    exact (Finset.mem_union.mp h12).elim (fun h1 => (hG₁_prop p h1).1 hz)
      (fun h2 => (hG₂_prop p h2).1 hz)
  change (G₀ ∪ (G₁ ∪ G₂)).card = _
  finset_card [G₀, G₁, G₂]

/-- **Sharpness of `3 * n - 4` active transitions**
(`[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`; `[CrochemoreHancart1997]`, §7):
for pairwise distinct `a, b, c` and `3 ≤ n`, the word `a :: List.replicate (n - 2) b ++ [c]` has
length `n` and exactly `3 * n - 4` active DAWG transitions. -/
theorem card_dawgTransitions_extremal {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {n : ℕ} (hn : 3 ≤ n) :
    (dawgTransitions (a :: List.replicate (n - 2) b ++ [c])).card = 3 * n - 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  have hm1 : 1 ≤ m := by omega
  have hwlen : (a :: List.replicate m b ++ [c]).length = m + 2 := by simp
  apply le_antisymm ((card_dawgTransitions_le (by omega)).trans_eq (by rw [hwlen]))
  have hnil : endpos (a :: List.replicate m b ++ [c]) [] = Finset.range (m + 3) := by
    rw [endpos_nil, hwlen]
  have hK_sub : abmcEdgeKeys a b c m ⊆ dawgEdgeKeys (a :: List.replicate m b ++ [c]) := by
    unfold abmcEdgeKeys
    refine Finset.union_subset ?_ (Finset.union_subset (Finset.union_subset ?_ ?_) ?_)
    · rintro ⟨E, x⟩ hkey
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_insert] at hkey
      rcases hkey with ⟨rfl, hx⟩
      obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp
        (show x ∈ a :: List.replicate m b ++ [c] by
          rcases hx with rfl | rfl | rfl <;> simp [show m ≠ 0 by omega])
      exact mem_dawgEdgeKeys_of_eq hnil ⟨l₁, l₂, by simpa using hl.symm⟩
    · intro key hkey
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hkey
      have := Finset.mem_range.mp hk
      exact mem_dawgEdgeKeys_of_eq (endpos_abmc_head hab hac hbc m (by omega : k ≤ m))
        ⟨[], List.replicate (m - (k + 1)) b ++ [c], by
          simp [← List.replicate_succ', ← List.append_assoc,
            show k + 1 + (m - (k + 1)) = m by omega]⟩
    · exact Finset.singleton_subset_iff.mpr
        (mem_dawgEdgeKeys_of_eq (endpos_abmc_head hab hac hbc m le_rfl) ⟨[], [], by simp⟩)
    · rintro ⟨E, x⟩ hkey
      simp only [Finset.mem_product, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton] at hkey
      obtain ⟨⟨k, hk, rfl⟩, hxb | hxc⟩ := hkey
      · rw [hxb]
        exact mem_dawgEdgeKeys_of_eq (endpos_abmc_b hab hbc m (k := k + 1) (by omega) (by omega))
          ⟨[a], List.replicate (m - (k + 2)) b ++ [c], by
            simp [← List.replicate_succ', ← List.append_assoc,
              show k + 1 + 1 + (m - (k + 2)) = m by omega]⟩
      · rw [hxc]
        exact mem_dawgEdgeKeys_of_eq (endpos_abmc_b hab hbc m (k := k + 1) (by omega) (by omega))
          ⟨a :: List.replicate (m - (k + 1)) b, [], by
            simp [← List.append_assoc, show m - (k + 1) + (k + 1) = m by omega]⟩
  calc 3 * (m + 2) - 4 = 3 * m + 2 := by omega
    _ = (abmcEdgeKeys a b c m).card := (card_abmcEdgeKeys hab hac hbc hm1).symm
    _ ≤ (dawgEdgeKeys (a :: List.replicate m b ++ [c])).card := Finset.card_le_card hK_sub
    _ ≤ (dawgTransitions (a :: List.replicate m b ++ [c])).card := Finset.card_image_le

/-! ## Minimal factor automaton state bound (`≤ 2|w| - 2`) and non-minimality of `factorDFA` -/

/-- Computable finite right factor context `{z ∈ w.factors | u ++ z <:+: w}` of `u` in `w`. -/
@[expose] def factorRightContext (w u : List α) : Finset (List α) :=
  w.factors.filter fun z => u ++ z <:+: w

theorem mem_factorRightContext_iff {w u z : List α} :
    z ∈ factorRightContext w u ↔ u ++ z <:+: w := by
  simp only [factorRightContext, Finset.mem_filter, List.mem_factors, and_iff_right_iff_imp]
  exact fun h => (List.suffix_append u z).isInfix.trans h

/-- Exact agreement between computable `factorRightContext` and Mathlib's `Language.leftQuotient`
for `factorLang w`. -/
theorem factorRightContext_eq_iff_leftQuotient_eq (w u v : List α) :
    factorRightContext w u = factorRightContext w v ↔
      (factorLang w).leftQuotient u = (factorLang w).leftQuotient v := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · ext z
    simp only [Language.mem_leftQuotient, mem_factorLang, ← mem_factorRightContext_iff, h]
  · ext z
    simpa only [mem_factorRightContext_iff, ← mem_factorLang, ← Language.mem_leftQuotient] using
      iff_of_eq (congrArg (z ∈ ·) h)

/-- The computable finite set of active Myhill–Nerode equivalence classes of `factorLang w`. -/
@[expose] def factorClasses (w : List α) : Finset (Finset (List α)) :=
  w.factors.image (factorRightContext w)

private theorem factorRightContext_eq_of_endpos_eq {w u v : List α}
    (h : endpos w u = endpos w v) :
    factorRightContext w u = factorRightContext w v := by
  have hcong := (endpos_eq_iff_suffix_rightCongruence w u v).mp h
  ext z
  simp only [mem_factorRightContext_iff]
  exact ⟨fun ⟨x, y, hxy⟩ =>
      let ⟨x', hx'⟩ := (hcong (z ++ y)).mp ⟨x, by simpa [List.append_assoc] using hxy⟩
      ⟨x', y, by simpa [List.append_assoc] using hx'⟩,
    fun ⟨x, y, hxy⟩ =>
      let ⟨x', hx'⟩ := (hcong (z ++ y)).mpr ⟨x, by simpa [List.append_assoc] using hxy⟩
      ⟨x', y, by simpa [List.append_assoc] using hx'⟩⟩

private theorem factorRightContext_ab_eq_b {a b : α} (hab : a ≠ b) (n : ℕ) :
    factorRightContext (a :: List.replicate (n - 1) b) [a, b] =
      factorRightContext (a :: List.replicate (n - 1) b) [b] := by
  ext z
  simp only [mem_factorRightContext_iff]
  refine ⟨List.IsInfix.trans ⟨[a], [], by simp⟩, fun ⟨u, v, huv⟩ => ?_⟩
  cases u with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at huv
    exact absurd huv.1.symm hab
  | cons x u' =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at huv
    have hz_rep : z = List.replicate z.length b := List.eq_replicate_iff.mpr
      ⟨rfl, fun y hy => List.eq_of_mem_replicate (huv.2 ▸ (by simp [hy] : y ∈ u' ++ b :: z ++ v))⟩
    have hlen := congrArg List.length huv.2
    simp only [List.length_append, List.length_cons, List.length_replicate] at hlen
    refine ⟨[], List.replicate (n - 1 - (z.length + 1)) b, ?_⟩
    simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and]
    rw [hz_rep, List.length_replicate, ← List.replicate_add, ← List.replicate_succ,
      show z.length + (n - 1 - (z.length + 1)) + 1 = n - 1 by omega]

/-- **Non-minimality of `factorDFA` on extremal words** (`[CrochemoreHancart1997]`, §7):
for `3 ≤ n` and `a ≠ b`, `[a, b]` and `[b]` have distinct `endpos` sets in `a :: b^{n-1}` yet
identical right factor contexts, so `factorDFA` is not reduced. -/
theorem factorDFA_not_isReduced_extremal {a b : α} (hab : a ≠ b) {n : ℕ} (hn : 3 ≤ n) :
    ¬ (factorDFA (a :: List.replicate (n - 1) b)).IsReduced := by
  obtain ⟨hab_inf, hb_inf, hend_ne⟩ := extremal_ab_props hab (by omega : 2 ≤ n - 1)
  set w := a :: List.replicate (n - 1) b
  intro hRed
  have heq_acc : (factorDFA w).acceptsFrom ((factorDFA w).eval [a, b]) =
      (factorDFA w).acceptsFrom ((factorDFA w).eval [b]) := by
    ext z
    simp only [DFA.mem_acceptsFrom, DFA.eval, ← DFA.evalFrom_of_append]
    change [a, b] ++ z ∈ (factorDFA w).accepts ↔ [b] ++ z ∈ (factorDFA w).accepts
    rw [mem_accepts_factorDFA_iff, mem_accepts_factorDFA_iff, ← mem_factorRightContext_iff,
      ← mem_factorRightContext_iff, factorRightContext_ab_eq_b hab n]
  have heval_eq := hRed _ _ heq_acc
  simp only [eval_factorDFA, eval_suffixDFA, hab_inf, hb_inf, ↓reduceDIte] at heval_eq
  exact hend_ne (congrArg Subtype.val (Option.some.inj heval_eq))

/-- **Minimal factor automaton state bound**
(`[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`; `[CrochemoreHancart1997]`, §7):
for every word `w` of length `≥ 3`, the active Myhill–Nerode right-factor classes `factorClasses w`
satisfy `(factorClasses w).card ≤ 2 * |w| - 2`. -/
theorem card_factorClasses_le {w : List α} (hw : 3 ≤ w.length) :
    (factorClasses w).card ≤ 2 * w.length - 2 := by
  let φ : EndposState w → Finset (List α) := fun q => factorRightContext w (longestWord w q)
  have himg : factorClasses w = Finset.univ.image φ := by
    ext C
    simp only [factorClasses, Finset.mem_image, List.mem_factors, Finset.mem_univ, true_and, φ]
    exact ⟨fun ⟨u, hu, hC⟩ => ⟨⟨endpos w u, endpos_mem_endposClasses w hu⟩,
        (factorRightContext_eq_of_endpos_eq (endpos_longestWord w _)).trans hC⟩,
      fun ⟨q, hC⟩ => ⟨longestWord w q, longestWord_isInfix w q, hC⟩⟩
  have hle_Q : (factorClasses w).card ≤ Fintype.card (EndposState w) :=
    himg ▸ (Finset.card_image_le.trans_eq Finset.card_univ)
  rcases Nat.lt_or_eq_of_le (card_endposState_le (w := w) (by omega)) with hQ_lt | hQ_eq
  · omega
  · obtain ⟨a, b, hab, hw_eq⟩ := eq_cons_replicate_of_card_endposState_eq hw hQ_eq
    obtain ⟨hab_inf, hb_inf, hend_ne⟩ := extremal_ab_props hab (by omega : 2 ≤ w.length - 1)
    rw [← hw_eq] at hab_inf hb_inf hend_ne
    let q₁ : EndposState w := ⟨endpos w [a, b], endpos_mem_endposClasses w hab_inf⟩
    let q₂ : EndposState w := ⟨endpos w [b], endpos_mem_endposClasses w hb_inf⟩
    have hq_ne : q₁ ≠ q₂ := fun h => hend_ne (congrArg Subtype.val h)
    have hφ_eq : φ q₁ = φ q₂ := by
      dsimp only [φ]
      rw [factorRightContext_eq_of_endpos_eq (endpos_longestWord w q₁),
        factorRightContext_eq_of_endpos_eq (endpos_longestWord w q₂), hw_eq]
      exact factorRightContext_ab_eq_b hab w.length
    have hsub : factorClasses w ⊆ (Finset.univ.erase q₁).image φ :=
      himg ▸ Finset.image_subset_iff.mpr fun q _ => Finset.mem_image.mpr <|
        if hqq : q = q₁ then ⟨q₂, Finset.mem_erase.mpr ⟨hq_ne.symm, Finset.mem_univ _⟩,
          hφ_eq.symm.trans (congrArg φ hqq.symm)⟩
        else ⟨q, Finset.mem_erase.mpr ⟨hqq, Finset.mem_univ _⟩, rfl⟩
    have hlt := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ q₁), Finset.card_univ] at hlt
    omega

/-! ## Concrete boundary and sharpness witnesses -/

private example :
    ("bb".toList ∈ (suffixDFA "abb".toList).accepts) ∧
    ("ab".toList ∉ (suffixDFA "abb".toList).accepts) ∧
    ("ab".toList ∈ (factorDFA "abb".toList).accepts) ∧
    ("ba".toList ∉ (factorDFA "abb".toList).accepts) := by
  simp only [mem_accepts_suffixDFA_iff, mem_accepts_factorDFA_iff]
  decide

private example :
    Fintype.card (EndposState ([0, 1, 1] : List ℕ)) = 5 ∧
    (dawgTransitions ([0, 1, 1, 2] : List ℕ)).card = 8 ∧
    (factorClasses ([0, 1, 1] : List ℕ)).card ≤ 4 :=
  ⟨card_endposState_extremal (a := (0 : ℕ)) (b := 1) (by decide) (n := 3) (by decide),
    card_dawgTransitions_extremal (a := (0 : ℕ)) (b := 1) (c := 2) (by decide) (by decide)
      (by decide) (n := 4) (by decide),
    card_factorClasses_le (w := ([0, 1, 1] : List ℕ)) (by decide)⟩

end Cslib.Algorithms.Lean.SuffixAutomaton
