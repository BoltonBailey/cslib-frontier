/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Basic
public import CslibFrontier.Logics.Propositional.Pigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Pigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Decomp
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Dantchev–Martin–Rhodes `Ω(n)` pigeonhole lower bound and SoS separation

Proves that `PHP^m_n` requires static Sherali–Adams degree at least `n`
(`SheraliAdams.le_of_refutableInDegree_pigeonhole`,
`SheraliAdams.not_refutableInDegree_pigeonhole_sub_one`) over every strictly ordered commutative
ring (`ℤ` included) [Dantchev, Martin and Rhodes][DantchevMartinRhodes2009], gives a matching
degree-`(n + 1)` refutation for `m > n` (`SheraliAdams.refutableInDegree_add_one_pigeonhole`),
and combines this with `SOS.Psatz.refutableInDegree_two_pigeonhole` for an unconditional
degree-`2` Positivstellensatz versus degree-`n` Sherali–Adams separation
(`SheraliAdams.separation_sos_two_vs_sheraliAdams_pigeonhole`).

## Main results

* `Cslib.Logic.PL.SheraliAdams.not_refutableInDegree_pigeonhole_sub_one`,
  `Cslib.Logic.PL.SheraliAdams.le_of_refutableInDegree_pigeonhole`: unconditional `n ≤ d`
  Sherali–Adams degree lower bound on `PHP^m_n`.
* `Cslib.Logic.PL.SheraliAdams.refutableInDegree_add_one_pigeonhole`: matching degree-`(n + 1)`
  refutation for `n < m`.
* `Cslib.Logic.PL.SheraliAdams.separation_sos_two_vs_sheraliAdams_pigeonhole`: degree-`2` SoS
  versus degree-`n` Sherali–Adams separation on `PHP^{n+1}_n`.

## References

* [S. Dantchev, B. Martin, M. Rhodes, *Tight rank lower bounds for the Sherali–Adams proof
  system*][DantchevMartinRhodes2009]
* [N. Fleming, P. K. Kothari, T. Pitassi, *Semialgebraic Proofs and Efficient Algorithm
  Design*][FlemingKothariPitassi2019]
* [D. Grigoriev, E. A. Hirsch, D. V. Pasechnik, *Complexity of semialgebraic proofs*]
  [GrigorievHirschPasechnik2002]
-/

public section

namespace Cslib.Logic.PL.SheraliAdams

open MvPolynomial Finset SOS.Psatz CNF

section PigeonholeLowerBound

variable {R : Type*} [CommRing R]

/-- A finite set of pigeon–hole pairs is a partial matching if no pigeon maps to two holes and no
hole receives two pigeons. -/
private abbrev IsPartialMatching {m n : ℕ} (S : Finset (Fin m × Fin n)) : Prop :=
  (∀ i j₁ j₂, (i, j₁) ∈ S → (i, j₂) ∈ S → j₁ = j₂) ∧
    (∀ i₁ i₂ j, (i₁, j) ∈ S → (i₂, j) ∈ S → i₁ = i₂)

private theorem isPartialMatching_card_eq {m n : ℕ} {S : Finset (Fin m × Fin n)}
    (hS : IsPartialMatching S) :
    #(S.image Prod.fst) = #S ∧ #(S.image Prod.snd) = #S :=
  ⟨card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq =>
      Prod.ext hEq (hS.1 p₁.1 p₁.2 p₂.2 hp₁ (by rwa [hEq])),
    card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq =>
      Prod.ext (hS.2 p₁.1 p₂.1 p₁.2 hp₁ (by rwa [hEq])) hEq⟩

private theorem partialMatching_exists_unique {m n : ℕ} {S : Finset (Fin m × Fin n)}
    (hPM : IsPartialMatching S) {i : Fin m} (hi : i ∈ S.image Prod.fst) :
    ∃ j : Fin n, (i, j) ∈ S ∧ ∀ j', (i, j') ∈ S → j' = j := by
  obtain ⟨⟨i', j⟩, hp, rfl⟩ := mem_image.1 hi
  exact ⟨j, hp, fun j' hj' => hPM.1 i' j' j hj' hp⟩

private noncomputable def partialMatchingExtInv {m n : ℕ} {P : Finset (Fin m)}
    {S : Finset (Fin m × Fin n)} (hPM : IsPartialMatching S) (hSP : ∀ p ∈ S, p.1 ∈ P)
    (g : ↥(P \ S.image Prod.fst) ↪ ↥(Finset.univ \ S.image Prod.snd)) :
    { π : ↥P ↪ Fin n // ∀ p, (hp : p ∈ S) → π ⟨p.1, hSP p hp⟩ = p.2 } :=
  ⟨⟨fun i => if hi : i.val ∈ S.image Prod.fst then
      Classical.choose (partialMatching_exists_unique hPM hi) else
      (g ⟨i.val, mem_sdiff.2 ⟨i.property, hi⟩⟩).val,
    fun i₁ i₂ hEq => by
      have hdisj (a : ↥P) (ha : a.val ∈ S.image Prod.fst) (b : ↥P) (hb : b.val ∉ S.image Prod.fst)
          (h : Classical.choose (partialMatching_exists_unique hPM ha) =
            (g ⟨b.val, mem_sdiff.2 ⟨b.property, hb⟩⟩).val) : False :=
        (mem_sdiff.1 (g ⟨b.val, mem_sdiff.2 ⟨b.property, hb⟩⟩).property).2
          (h ▸ mem_image.2 ⟨⟨a.val, _⟩,
            (Classical.choose_spec (partialMatching_exists_unique hPM ha)).1, rfl⟩)
      by_cases hi₁ : i₁.val ∈ S.image Prod.fst <;> by_cases hi₂ : i₂.val ∈ S.image Prod.fst
      · simp only [hi₁, hi₂, ↓reduceDIte] at hEq
        exact Subtype.ext (hPM.2 i₁.val i₂.val _
          (Classical.choose_spec (partialMatching_exists_unique hPM hi₁)).1
          (hEq ▸ (Classical.choose_spec (partialMatching_exists_unique hPM hi₂)).1))
      · simp only [hi₁, hi₂, ↓reduceDIte] at hEq
        exact absurd hEq (hdisj i₁ hi₁ i₂ hi₂)
      · simp only [hi₁, hi₂, ↓reduceDIte] at hEq
        exact absurd hEq.symm (hdisj i₂ hi₂ i₁ hi₁)
      · simp only [hi₁, hi₂, ↓reduceDIte] at hEq
        exact Subtype.ext (congrArg (Subtype.val : ↥(P \ S.image Prod.fst) → Fin m)
          ((EmbeddingLike.apply_eq_iff_eq g).1 (Subtype.ext hEq)))⟩,
    fun p hp => by
      have hpPS : p.1 ∈ S.image Prod.fst := mem_image.2 ⟨p, hp, rfl⟩
      change (if hi : p.1 ∈ S.image Prod.fst then
          Classical.choose (partialMatching_exists_unique hPM hi) else
          (g ⟨p.1, mem_sdiff.2 ⟨hSP p hp, hi⟩⟩).val) = p.2
      simp only [hpPS, ↓reduceDIte]
      exact ((Classical.choose_spec (partialMatching_exists_unique hPM hpPS)).2 p.2 hp).symm⟩

private noncomputable def partialMatchingExtEquiv {m n : ℕ} {P : Finset (Fin m)}
    {S : Finset (Fin m × Fin n)} (hPM : IsPartialMatching S) (hSP : ∀ p ∈ S, p.1 ∈ P) :
    { π : ↥P ↪ Fin n // ∀ p, (hp : p ∈ S) → π ⟨p.1, hSP p hp⟩ = p.2 } ≃
      (↥(P \ S.image Prod.fst) ↪ ↥(Finset.univ \ S.image Prod.snd)) where
  toFun := fun ⟨π, hπ⟩ =>
    ⟨fun i => ⟨π ⟨i.val, (mem_sdiff.1 i.property).1⟩,
      mem_sdiff.2 ⟨mem_univ _, fun hH => by
        obtain ⟨⟨i', j'⟩, hp', hj'⟩ := mem_image.1 hH
        have hEq : π ⟨i.val, (mem_sdiff.1 i.property).1⟩ = π ⟨i', hSP _ hp'⟩ := by
          rw [hπ _ hp', hj']
        exact (mem_sdiff.1 i.property).2
          (Subtype.ext_iff.1 (π.injective hEq) ▸ mem_image.2 ⟨(i', j'), hp', rfl⟩)⟩⟩,
    fun i₁ i₂ hEq => Subtype.ext <| congrArg (Subtype.val : ↥P → Fin m) <|
      (EmbeddingLike.apply_eq_iff_eq π).1 (Subtype.ext_iff.1 hEq)⟩
  invFun := partialMatchingExtInv hPM hSP
  left_inv := fun ⟨π, hπ⟩ => Subtype.ext <| Function.Embedding.ext fun i => by
    change (if hi : i.val ∈ S.image Prod.fst then
        Classical.choose (partialMatching_exists_unique hPM hi) else π i) = π i
    split_ifs with hi
    · exact (hπ _ (Classical.choose_spec (partialMatching_exists_unique hPM hi)).1).symm
    · rfl
  right_inv := fun g => Function.Embedding.ext fun i => Subtype.ext <| by
    have hi : i.val ∉ S.image Prod.fst := (mem_sdiff.1 i.property).2
    change (if hi' : i.val ∈ S.image Prod.fst then
        Classical.choose (partialMatching_exists_unique hPM hi') else
        (g ⟨i.val, mem_sdiff.2 ⟨(mem_sdiff.1 i.property).1, hi'⟩⟩).val) = (g i).val
    simp only [hi, ↓reduceDIte]

private theorem card_partialMatching_extensions {m n : ℕ} (P : Finset (Fin m))
    (hPn : #P ≤ n) (S : Finset (Fin m × Fin n)) (hSP : ∀ p ∈ S, p.1 ∈ P) :
    ((n - #P).factorial) *
        #(Finset.univ.filter fun π : ↥P ↪ Fin n => ∀ p, (hp : p ∈ S) → π ⟨p.1, hSP p hp⟩ = p.2) =
      if IsPartialMatching S then (n - #S).factorial else 0 := by
  classical
  split_ifs with hPM
  · obtain ⟨hPScard, hHScard⟩ := isPartialMatching_card_eq hPM
    have hPS_sub : S.image Prod.fst ⊆ P := Finset.image_subset_iff.2 hSP
    have hP_rem : #(P \ S.image Prod.fst) = #P - #S := by finset_card
    have hH_rem : #(Finset.univ \ S.image Prod.snd) = n - #S := by finset_card
    have hsub_eq : (n - #S) - (#P - #S) = n - #P := by finset_card
    rw [← Fintype.card_subtype, Fintype.card_congr (partialMatchingExtEquiv hPM hSP),
      Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, hP_rem, hH_rem, ← hsub_eq]
    exact Nat.factorial_mul_descFactorial (Nat.sub_le_sub_right hPn #S)
  · have hemp : (Finset.univ.filter fun π : ↥P ↪ Fin n =>
        ∀ p, (hp : p ∈ S) → π ⟨p.1, hSP p hp⟩ = p.2) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun π hπ => by
        have hcond := (mem_filter.1 hπ).2
        exact hPM ⟨fun i j₁ j₂ h₁ h₂ => (hcond (i, j₁) h₁).symm.trans (hcond (i, j₂) h₂),
          fun i₁ i₂ j h₁ h₂ =>
            congrArg Subtype.val (π.injective ((hcond (i₁, j) h₁).trans (hcond (i₂, j) h₂).symm))⟩
    rw [hemp, card_empty, mul_zero]

private noncomputable def evalOfPhpEmb {m n : ℕ} (P : Finset (Fin m)) (π : ↥P ↪ Fin n) :
    MvPolynomial (Fin m × Fin n) R →+* R :=
  eval fun e => if h : e.1 ∈ P then if π ⟨e.1, h⟩ = e.2 then 1 else 0 else 0

private noncomputable def phpDmrMap (m n : ℕ) : MvPolynomial (Fin m × Fin n) R →ₗ[R] R :=
  PseudoExpectation.multilinearMomentMap fun S =>
    if IsPartialMatching S then ((n - #S).factorial : R) else 0

private theorem phpDmrMap_eval_sum {m n : ℕ} (P : Finset (Fin m)) (hPn : #P ≤ n)
    (p : MvPolynomial (Fin m × Fin n) R)
    (hp : ∀ α ∈ p.support, ∀ e ∈ α.support, e.1 ∈ P) :
    ((n - #P).factorial : R) * ∑ π : ↥P ↪ Fin n, evalOfPhpEmb P π p =
      phpDmrMap (R := R) m n p := by
  classical
  have hmon (α : Fin m × Fin n →₀ ℕ) (hα : ∀ e ∈ α.support, e.1 ∈ P) (c : R) :
      ((n - #P).factorial : R) * ∑ π : ↥P ↪ Fin n, evalOfPhpEmb P π (monomial α c) =
        phpDmrMap (R := R) m n (monomial α c) := by
    rw [phpDmrMap, PseudoExpectation.multilinearMomentMap_monomial]
    simp only [evalOfPhpEmb, eval_monomial, Finsupp.prod]
    have hprod_val (π : ↥P ↪ Fin n) :
        (∏ e ∈ α.support,
            (if h : e.1 ∈ P then if π ⟨e.1, h⟩ = e.2 then (1 : R) else 0 else 0) ^ α e) =
          if ∀ e, (he : e ∈ α.support) → π ⟨e.1, hα e he⟩ = e.2 then 1 else 0 := by
      split_ifs with hmatch
      · exact prod_eq_one fun e he => by simp [hα e he, hmatch e he]
      · push Not at hmatch
        obtain ⟨e, he, hne⟩ := hmatch
        exact prod_eq_zero he (by simp [hα e he, hne, Finsupp.mem_support_iff.1 he])
    simp only [hprod_val, mul_ite, mul_one, mul_zero, sum_ite, sum_const_zero,
      add_zero, sum_const, nsmul_eq_mul]
    have hcnt := congrArg (Nat.cast (R := R))
      (card_partialMatching_extensions P hPn α.support hα)
    push_cast at hcnt
    rw [← mul_assoc, hcnt]
    split_ifs <;> ring
  rw [p.as_sum]
  simp_rw [map_sum]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun α hα => hmon α (hp α hα) (p.coeff α)

private theorem vars_juntaPoly_subset {σ R : Type*} [CommRing R] [Nontrivial R] [DecidableEq σ]
    (pos neg : Finset σ) : (juntaPoly (R := R) pos neg).vars ⊆ pos ∪ neg := by
  rw [juntaPoly_def]
  refine (vars_mul _ _).trans (union_subset_union ?_ ?_)
  · refine (vars_prod _).trans (biUnion_subset.2 fun v hv => ?_)
    rw [vars_X]
    exact singleton_subset_iff.2 hv
  · refine (vars_prod _).trans (biUnion_subset.2 fun w hw => (vars_sub_subset _).trans ?_)
    refine union_subset (by simp [vars_one]) ?_
    rw [vars_X]
    exact singleton_subset_iff.2 hw

private theorem mem_cnfIneqs_cases {σ R : Type*} [CommRing R] [DecidableEq σ]
    {φ : CNF σ} {f : MvPolynomial σ R} (hf : f ∈ SOS.Psatz.cnfIneqs φ) :
    (∃ c ∈ φ, f = c.toIneq.toPoly) ∨ (∃ v, f = X v) ∨ (∃ v, f = 1 - X v) :=
  (SOS.Psatz.forall_mem_cnfIneqs_iff (R := R) (φ := φ)
    (p := fun g => (∃ c ∈ φ, g = c.toIneq.toPoly) ∨ (∃ v, g = X v) ∨ (∃ v, g = 1 - X v))).mpr
    ⟨fun c hc => Or.inl ⟨c, hc, rfl⟩, fun v => Or.inr (Or.inl ⟨v, rfl⟩),
      fun v => Or.inr (Or.inr ⟨v, rfl⟩)⟩ f hf

private theorem phpDmrMap_junta_mul_nonneg_of_eval [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} {pos neg : Finset (Fin m × Fin n)} {f : MvPolynomial (Fin m × Fin n) R}
    (P : Finset (Fin m)) (hPn : #P ≤ n) (hposP : (pos ∪ neg).image Prod.fst ⊆ P)
    (hfvars : ∀ e ∈ f.vars, e.1 ∈ P) (heval : ∀ π : ↥P ↪ Fin n, 0 ≤ evalOfPhpEmb P π f) :
    0 ≤ phpDmrMap (R := R) m n (juntaPoly pos neg * f) := by
  classical
  have hp' : ∀ α ∈ (juntaPoly (R := R) pos neg * f).support, ∀ e ∈ α.support, e.1 ∈ P := by
    intro α hα e he
    rcases mem_union.1 (vars_mul _ f (support_subset_vars_of_mem_support hα he)) with hj | hf'
    · exact hposP (mem_image_of_mem _ (vars_juntaPoly_subset pos neg hj))
    · exact hfvars e hf'
  rw [← phpDmrMap_eval_sum P hPn _ hp']
  refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun π _ => ?_)
  rw [map_mul]
  refine mul_nonneg ?_ (heval π)
  rw [juntaPoly_def, map_mul, map_prod, map_prod]
  refine mul_nonneg (prod_nonneg fun e _ => ?_) (prod_nonneg fun e _ => ?_)
  · simp only [evalOfPhpEmb, eval_X]
    split_ifs <;> norm_num
  · simp only [map_sub, map_one, evalOfPhpEmb, eval_X]
    split_ifs <;> norm_num

private theorem phpDmrMap_junta_mul_pigeon_nonneg [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} {pos neg : Finset (Fin m × Fin n)} (i : Fin m)
    (hcard : #pos + #neg ≤ n - 1) (hn : 1 ≤ n) :
    0 ≤ phpDmrMap (R := R) m n
      (juntaPoly pos neg *
        ((CNF.pigeonClause n i).toIneq.toPoly : MvPolynomial (Fin m × Fin n) R)) := by
  classical
  let P₀ : Finset (Fin m) := (pos ∪ neg).image Prod.fst
  let P := insert i P₀
  have hPn : #P ≤ n := by finset_card
  refine phpDmrMap_junta_mul_nonneg_of_eval P hPn (subset_insert i P₀) ?_ fun π => ?_
  · intro e he
    rw [SOS.Psatz.toPoly_toIneq_pigeonClause (m := m)] at he
    rcases mem_union.1 (vars_sub_subset _ he) with hsum | h1
    · obtain ⟨j, _, hj⟩ := mem_biUnion.1 (vars_sum_subset _ _ hsum)
      rw [vars_X, mem_singleton] at hj
      subst hj
      exact mem_insert_self i P₀
    · simp [vars_one] at h1
  · have hiP : i ∈ P := mem_insert_self i P₀
    simp only [SOS.Psatz.toPoly_toIneq_pigeonClause (m := m), map_sub, map_one, map_sum,
      evalOfPhpEmb, eval_X, hiP, ↓reduceDIte]
    rw [Finset.sum_eq_single (π ⟨i, hiP⟩) (fun _ _ h => ite_eq_right h.symm)
      (fun h => absurd (mem_univ _) h), ite_eq_left rfl, sub_self]

private theorem phpDmrMap_junta_mul_hole_nonneg [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} {pos neg : Finset (Fin m × Fin n)} {i i' : Fin m} (hii' : i < i') (j : Fin n)
    (hdeg : #pos + #neg +
      ((CNF.holeClause i i' j).toIneq.toPoly :
        MvPolynomial (Fin m × Fin n) R).totalDegree ≤ n - 1) :
    0 ≤ phpDmrMap (R := R) m n
      (juntaPoly pos neg *
        ((CNF.holeClause i i' j).toIneq.toPoly : MvPolynomial (Fin m × Fin n) R)) := by
  classical
  let P₀ : Finset (Fin m) := (pos ∪ neg).image Prod.fst
  let P := insert i (insert i' P₀)
  have h1_deg : 1 ≤ ((CNF.holeClause i i' j).toIneq.toPoly :
      MvPolynomial (Fin m × Fin n) R).totalDegree := by
    by_contra h0
    have hdeg0 : ((CNF.holeClause i i' j).toIneq.toPoly :
        MvPolynomial (Fin m × Fin n) R).totalDegree = 0 := by omega
    have heq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 hdeg0
    have h0e := congrArg (eval (fun _ => (0 : R))) heq
    have h1e := congrArg (eval (fun e => if e = (i, j) then (1 : R) else 0)) heq
    simp only [SOS.Psatz.toPoly_toIneq_holeClause (m := m) hii'.ne, map_sub, map_one, eval_X,
      eval_C, ↓reduceIte, sub_zero, sub_self, Prod.mk.injEq, hii'.ne', false_and] at h0e h1e
    exact one_ne_zero (h0e.trans h1e.symm)
  have hPn : #P ≤ n := by finset_card
  refine phpDmrMap_junta_mul_nonneg_of_eval P hPn
    ((subset_insert i' P₀).trans (subset_insert i _)) ?_ fun π => ?_
  · intro e he
    rw [SOS.Psatz.toPoly_toIneq_holeClause (m := m) hii'.ne] at he
    rcases mem_union.1 (vars_sub_subset _ he) with h1 | h2
    · rcases mem_union.1 (vars_sub_subset _ h1) with h1a | h1b
      · simp [vars_one] at h1a
      · rw [vars_X, mem_singleton] at h1b
        exact h1b ▸ mem_insert_self i _
    · rw [vars_X, mem_singleton] at h2
      exact h2 ▸ mem_insert_of_mem (mem_insert_self i' P₀)
  · have hiP : i ∈ P := mem_insert_self i _
    have hi'P : i' ∈ P := mem_insert_of_mem (mem_insert_self i' P₀)
    have hne_pi : π ⟨i, hiP⟩ ≠ π ⟨i', hi'P⟩ := fun hEq =>
      hii'.ne (congrArg Subtype.val (π.injective hEq))
    simp only [SOS.Psatz.toPoly_toIneq_holeClause (m := m) hii'.ne,
      map_sub, map_one, evalOfPhpEmb, eval_X, hiP, hi'P, ↓reduceDIte]
    by_cases h1 : π ⟨i, hiP⟩ = j
    · have h2 : π ⟨i', hi'P⟩ ≠ j := fun h2 => hne_pi (h1.trans h2.symm)
      simp [h1, h2]
    · simp only [h1, ↓reduceIte, sub_zero]
      split_ifs <;> norm_num

private theorem phpDmrMap_junta_mul_box_nonneg [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} {pos neg : Finset (Fin m × Fin n)} (v : Fin m × Fin n) (b : Bool)
    (hdeg : #pos + #neg +
      (if b then (X v : MvPolynomial (Fin m × Fin n) R) else 1 - X v).totalDegree ≤ n - 1) :
    0 ≤ phpDmrMap (R := R) m n
      (juntaPoly pos neg * (if b then (X v : MvPolynomial (Fin m × Fin n) R) else 1 - X v)) := by
  classical
  let P₀ : Finset (Fin m) := (pos ∪ neg).image Prod.fst
  let P := insert v.1 P₀
  have h1_deg :
      (if b then (X v : MvPolynomial (Fin m × Fin n) R) else 1 - X v).totalDegree = 1 := by
    cases b <;> simp [totalDegree_one_sub_X, totalDegree_X]
  have hPn : #P ≤ n := by finset_card
  refine phpDmrMap_junta_mul_nonneg_of_eval P hPn (subset_insert v.1 P₀) ?_ fun π => ?_
  · intro e he
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at he
      rcases mem_union.1 (vars_sub_subset _ he) with h1 | h2
      · simp [vars_one] at h1
      · rw [vars_X, mem_singleton] at h2
        exact h2 ▸ mem_insert_self v.1 P₀
    · simp only [↓reduceIte, vars_X, mem_singleton] at he
      exact he ▸ mem_insert_self v.1 P₀
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one, evalOfPhpEmb, eval_X]
      <;> split_ifs <;> norm_num

private theorem phpDmrMap_junta_mul_factor_nonneg [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} (hn : 1 ≤ n) (pos neg : Finset (Fin m × Fin n))
    (factor : Option (MvPolynomial (Fin m × Fin n) R))
    (hf : ∀ f ∈ factor, f ∈ cnfIneqs (CNF.pigeonhole m n))
    (hdeg : #pos + #neg + factor.elim 0 MvPolynomial.totalDegree ≤ n - 1) :
    0 ≤ phpDmrMap (R := R) m n (juntaPoly pos neg * factor.elim 1 id) := by
  classical
  cases factor with
  | none =>
    let P₀ : Finset (Fin m) := (pos ∪ neg).image Prod.fst
    have hP₀_card : #P₀ ≤ #pos + #neg := card_image_le.trans (card_union_le pos neg)
    simp only [Option.elim_none] at hdeg ⊢
    exact phpDmrMap_junta_mul_nonneg_of_eval P₀ (hP₀_card.trans (by omega)) subset_rfl
      (by simp [vars_one]) (fun _ => by simp)
  | some f =>
    simp only [Option.elim_some, id_eq] at hdeg ⊢
    rcases mem_cnfIneqs_cases (hf f rfl) with ⟨c, hc, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rcases CNF.mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
      · exact phpDmrMap_junta_mul_pigeon_nonneg i (by omega) hn
      · exact phpDmrMap_junta_mul_hole_nonneg hii' j hdeg
    · exact phpDmrMap_junta_mul_box_nonneg v true hdeg
    · exact phpDmrMap_junta_mul_box_nonneg v false hdeg

/-- **Dantchev–Martin–Rhodes degree lower bound**: `PHP^m_n` has no static Sherali–Adams
refutation of degree `n - 1` (for `n ≥ 1`) over any strictly ordered commutative ring. -/
theorem not_refutableInDegree_pigeonhole_sub_one [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} (hn : 1 ≤ n) :
    ¬ RefutableInDegree (cnfIneqs (CNF.pigeonhole m n)) (booleanAxioms (Fin m × Fin n) R)
      (n - 1) := by
  intro hr
  obtain ⟨r⟩ := refutableInDegree_iff.1 hr
  let φ := phpDmrMap (R := R) m n
  have h := congrArg φ r.eq
  rw [map_add, map_list_sum, map_list_sum, List.map_map, List.map_map, map_neg] at h
  have h1 : φ 1 = ((n.factorial : ℕ) : R) := by
    change phpDmrMap (R := R) m n 1 = _
    rw [← C_1, ← monomial_zero', phpDmrMap, PseudoExpectation.multilinearMomentMap_monomial,
      Finsupp.support_zero]
    simp
  have heq0 : (r.eqTerms.map fun p => φ (p.1 * p.2)).sum = 0 :=
    List.sum_eq_zero <| List.forall_mem_map.2 fun p hp => by
      obtain ⟨v, hv⟩ := SOS.Psatz.mem_booleanAxioms.1 (r.eqTerm_mem p hp)
      rw [← hv]
      exact PseudoExpectation.multilinearMomentMap_mul_X_sq_sub_X _ p.1 v
  have h2 : 0 ≤ (r.terms.map fun t => φ t.toPoly).sum :=
    List.sum_nonneg <| List.forall_mem_map.2 fun t ht => by
      rw [Term.toPoly_def, mul_assoc, C_mul', map_smul, smul_eq_mul]
      exact mul_nonneg (r.weight_nonneg t ht)
        (phpDmrMap_junta_mul_factor_nonneg hn t.pos t.neg t.factor (r.factor_mem t ht)
          (Term.degree_def t ▸ r.degree_le t ht))
  have hpos : (0 : R) < ((n.factorial : ℕ) : R) := Nat.cast_pos.2 (Nat.factorial_pos n)
  simp only [Function.comp_def, h1, heq0, zero_add] at h
  exact not_lt_of_ge (h ▸ h2) (neg_lt_zero.2 hpos)

/-- **Linear Sherali–Adams degree lower bound for pigeonhole**: every static Sherali–Adams
refutation of `PHP^m_n` over a strictly ordered commutative ring has degree at least `n`. -/
theorem le_of_refutableInDegree_pigeonhole [LinearOrder R] [IsStrictOrderedRing R]
    {m n d : ℕ}
    (h : RefutableInDegree (cnfIneqs (CNF.pigeonhole m n)) (booleanAxioms (Fin m × Fin n) R) d) :
    n ≤ d := by
  by_cases hn : 1 ≤ n
  · by_contra hlt
    exact not_refutableInDegree_pigeonhole_sub_one hn
      (h.mono Set.Subset.rfl Set.Subset.rfl (by omega))
  · omega

end PigeonholeLowerBound

section PigeonholeUpperBoundAndSeparation

variable {R : Type*} [CommRing R]

private abbrev embedSuccRestrict {k n : ℕ} (g : Fin (k + 1) ↪ Fin n) : Fin k ↪ Fin n :=
  ⟨fun i => g i.castSucc, g.injective.comp (Fin.castSucc_injective k)⟩

private def embedSuccInv {k n : ℕ} (f : Fin k ↪ Fin n) (j : Fin n)
    (hj : j ∉ Finset.univ.image f) : Fin (k + 1) ↪ Fin n :=
  ⟨Fin.lastCases j f,
    Fin.lastCases
      (Fin.lastCases (fun _ => rfl) fun i₂ hEq =>
        absurd (mem_image.2 ⟨i₂, mem_univ _, by simpa using hEq.symm⟩) hj)
      (fun i₁ => Fin.lastCases
        (fun hEq => absurd (mem_image.2 ⟨i₁, mem_univ _, by simpa using hEq⟩) hj)
        fun i₂ hEq => congrArg Fin.castSucc (f.injective (by simpa using hEq)))⟩

private def embedSuccEquiv (k n : ℕ) :
    (Fin (k + 1) ↪ Fin n) ≃
      Σ f : Fin k ↪ Fin n, {j : Fin n // j ∉ Finset.univ.image f} where
  toFun g := ⟨embedSuccRestrict g, ⟨g (Fin.last k), fun h => by
    obtain ⟨i, _, hi⟩ := mem_image.1 h
    exact Fin.castSucc_ne_last i (g.injective hi)⟩⟩
  invFun p := embedSuccInv p.1 p.2.val p.2.property
  left_inv g := Function.Embedding.ext <| Fin.lastCases (by simp [embedSuccInv])
    (fun _ => by simp [embedSuccInv])
  right_inv := fun ⟨f, ⟨j, hj⟩⟩ => by
    have hfst : embedSuccRestrict (embedSuccInv f j hj) = f :=
      Function.Embedding.ext fun x => by
        change Fin.lastCases j f x.castSucc = f x
        simp
    have hsnd : embedSuccInv f j hj (Fin.last k) = j := by
      change Fin.lastCases j f (Fin.last k) = j
      simp
    refine Sigma.ext hfst ((Subtype.heq_iff_coe_eq fun a => ?_).2 hsnd)
    dsimp only
    rw [hfst]

private abbrev phpPair {m n k : ℕ} (hm : n < m) (hk : k ≤ n) (i : Fin k) (f : Fin k ↪ Fin n) :
    Fin m × Fin n :=
  (⟨i.val, Nat.lt_of_lt_of_le i.isLt (hk.trans hm.le)⟩, f i)

private def phpPos {m n k : ℕ} (hm : n < m) (hk : k ≤ n) (f : Fin k ↪ Fin n) :
    Finset (Fin m × Fin n) :=
  Finset.univ.image fun i : Fin k => phpPair hm hk i f

private noncomputable def phpLayer {m n : ℕ} (hm : n < m) (k : ℕ) :
    MvPolynomial (Fin m × Fin n) R :=
  if hk : k ≤ n then ∑ f : Fin k ↪ Fin n, juntaPoly (phpPos hm hk f) ∅ else 0

private theorem php_decomp_hole_cancel [LinearOrder R] [IsStrictOrderedRing R] {m n k : ℕ}
    (hm : n < m) (hk : k ≤ n) (f : Fin k ↪ Fin n) (i : Fin k) :
    let pk : Fin m := ⟨k, Nat.lt_of_le_of_lt hk hm⟩
    Decomp (R := R) (CNF.pigeonhole m n) (n + 1)
      (-(juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, f i))) := by
  intro pk
  have hii' : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (hk.trans hm.le)⟩ : Fin m) ≠ pk := fun hEq =>
    Nat.ne_of_lt i.isLt (congrArg Fin.val hEq)
  have hmem_pair : phpPair hm hk i f ∈ phpPos hm hk f := mem_image_of_mem _ (mem_univ i)
  let Q : MvPolynomial (Fin m × Fin n) R := ∏ x ∈ (phpPos hm hk f).erase (phpPair hm hk i f), X x
  have hprod_split : juntaPoly (R := R) (phpPos hm hk f) ∅ = Q * X (phpPair hm hk i f) := by
    rw [juntaPoly_def, prod_empty, mul_one]
    exact (prod_erase_mul _ _ hmem_pair).symm
  have hid : -(juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, f i)) =
      Q * (X (phpPair hm hk i f) ^ 2 - X (phpPair hm hk i f)) +
        juntaPoly (phpPos hm hk f) ∅ * (1 - X (phpPair hm hk i f) - X (pk, f i)) := by
    rw [hprod_split]
    ring
  have hi_lt : i.val < k := i.isLt
  have hcard : #(phpPos hm hk f) ≤ k := card_image_le.trans (by simp)
  have hQ_deg : Q.totalDegree ≤ k - 1 := by
    have h2 := card_erase_of_mem hmem_pair
    total_degree
  have heq_deg : (Q * (X (phpPair hm hk i f) ^ 2 - X (phpPair hm hk i f))).totalDegree ≤ n + 1 := by
    total_degree
  have hterm_deg : #(phpPos hm hk f) + #(∅ : Finset (Fin m × Fin n)) +
      (1 - X (phpPair hm hk i f) - X (pk, f i) :
        MvPolynomial (Fin m × Fin n) R).totalDegree ≤ n + 1 := by
    rw [← SOS.Psatz.toPoly_toIneq_holeClause (m := m) hii']
    have := Ineq.totalDegree_toPoly_le (R := R)
      (CNF.holeClause (⟨i.val, Nat.lt_of_lt_of_le i.isLt (hk.trans hm.le)⟩) pk (f i)).toIneq
    simp only [card_empty, add_zero]
    omega
  rw [hid]
  exact decomp_add (decomp_eqTerm Q (phpPair hm hk i f) heq_deg)
    (decomp_juntaPoly_factor (disjoint_empty_right _) (some _)
      (by simpa using SOS.Psatz.holePoly_mem_cnfIneqs (R := R) hii' (f i)) hterm_deg)

private theorem php_decomp_per_emb [LinearOrder R] [IsStrictOrderedRing R] {m n k : ℕ}
    (hm : n < m) (hk : k ≤ n) (f : Fin k ↪ Fin n) :
    let pk : Fin m := ⟨k, Nat.lt_of_le_of_lt hk hm⟩
    Decomp (R := R) (CNF.pigeonhole m n) (n + 1)
      ((∑ j ∈ Finset.univ \ Finset.univ.image f,
          juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, j)) -
        juntaPoly (R := R) (phpPos hm hk f) ∅) := by
  intro pk
  have hpig_deg : #(phpPos hm hk f) + #(∅ : Finset (Fin m × Fin n)) +
      (∑ j : Fin n, X (pk, j) - 1 : MvPolynomial (Fin m × Fin n) R).totalDegree ≤ n + 1 := by
    rw [← SOS.Psatz.toPoly_toIneq_pigeonClause (m := m)]
    have hcard : #(phpPos hm hk f) ≤ k := card_image_le.trans (by simp)
    have h1 := Ineq.totalDegree_toPoly_le (R := R) (CNF.pigeonClause n pk).toIneq
    simp only [card_empty, add_zero]
    omega
  have hdPig : Decomp (R := R) (CNF.pigeonhole m n) (n + 1)
      (juntaPoly (R := R) (phpPos hm hk f) ∅ * (∑ j : Fin n, X (pk, j) - 1)) :=
    decomp_juntaPoly_factor (disjoint_empty_right _) (some _)
      (by simpa using SOS.Psatz.pigeonPoly_mem_cnfIneqs (R := R) (n := n) pk) hpig_deg
  have hid_f : (∑ j ∈ Finset.univ \ Finset.univ.image f,
        juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, j)) -
      juntaPoly (R := R) (phpPos hm hk f) ∅ =
      juntaPoly (R := R) (phpPos hm hk f) ∅ * (∑ j : Fin n, X (pk, j) - 1) +
        ∑ i : Fin k, -(juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, f i)) := by
    have himg : (∑ i : Fin k, juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, f i)) =
        ∑ j ∈ Finset.univ.image f, juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, j) := by
      rw [sum_image fun _ _ _ _ hEq => f.injective hEq]
    have hsplit : (∑ j : Fin n, juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, j)) =
        (∑ j ∈ Finset.univ.image f, juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, j)) +
          (∑ j ∈ Finset.univ \ Finset.univ.image f,
            juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, j)) := by
      rw [← sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (subset_univ _)]
    rw [sum_neg_distrib, himg, mul_sub, mul_sum, mul_one]
    linear_combination -hsplit
  rw [hid_f]
  exact decomp_add hdPig (decomp_sum univ _ fun i _ => php_decomp_hole_cancel hm hk f i)

private theorem phpLayer_succ_eq {m n k : ℕ} (hm : n < m) (hk : k ≤ n) :
    let pk : Fin m := ⟨k, Nat.lt_of_le_of_lt hk hm⟩
    phpLayer (R := R) hm (k + 1) = ∑ f : Fin k ↪ Fin n,
      ∑ j ∈ Finset.univ \ Finset.univ.image f,
        juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, j) := by
  intro pk
  by_cases hk1 : k + 1 ≤ n
  · simp only [phpLayer, hk1, ↓reduceDIte]
    rw [Fintype.sum_equiv (embedSuccEquiv k n)
        (fun g => juntaPoly (R := R) (phpPos hm hk1 g) ∅)
        (fun p => juntaPoly (R := R) (phpPos hm hk p.1) ∅ * X (pk, p.2.val)) ?_,
      Fintype.sum_sigma]
    · refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_subtype (Finset.univ \ Finset.univ.image f)
        (p := fun j => j ∉ Finset.univ.image f) (by simp)]
    · intro g
      let p := embedSuccEquiv k n g
      have hpos_eq : phpPos hm hk1 g = insert (pk, p.2.val) (phpPos hm hk p.1) := by
        ext x
        simp only [phpPos, mem_insert, mem_image, mem_univ, true_and]
        refine ⟨fun ⟨i, hi⟩ => ?_, ?_⟩
        · subst hi
          exact i.lastCases (Or.inl rfl) fun j => Or.inr ⟨j, rfl⟩
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨Fin.last k, rfl⟩
          · exact ⟨j.castSucc, rfl⟩
      have hnot_mem : (pk, p.2.val) ∉ phpPos hm hk p.1 := fun hmem => by
        obtain ⟨i, _, hEq⟩ := mem_image.1 hmem
        exact Nat.ne_of_lt i.isLt (congrArg (fun q : Fin m × Fin n => q.1.val) hEq)
      rw [juntaPoly_def, prod_empty, mul_one, hpos_eq, prod_insert hnot_mem,
        juntaPoly_def, prod_empty, mul_one, mul_comm]
  · have hk_eq : k = n := by omega
    subst hk_eq
    simp only [phpLayer, Nat.not_succ_le_self, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun f _ => ?_
    have himg : Finset.univ.image f = Finset.univ :=
      eq_univ_iff_forall.2 fun j => by
        obtain ⟨i, rfl⟩ := Finite.injective_iff_surjective.1 f.injective j
        exact mem_image_of_mem f (mem_univ i)
    simp [himg]

/-- **Matching Sherali–Adams upper bound for pigeonhole**: `PHP^m_n` (`n < m`) admits a
static Sherali–Adams refutation of degree `n + 1` over every strictly ordered commutative ring. -/
theorem refutableInDegree_add_one_pigeonhole [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} (hm : n < m) :
    RefutableInDegree (cnfIneqs (CNF.pigeonhole m n)) (booleanAxioms (Fin m × Fin n) R)
      (n + 1) := by
  classical
  have hM0 : phpLayer (R := R) hm 0 = 1 := by
    simp only [phpLayer, Nat.zero_le, ↓reduceDIte]
    have : Unique (Fin 0 ↪ Fin n) :=
      ⟨⟨Function.Embedding.ofIsEmpty⟩, fun _ => Function.Embedding.ext fun i => Fin.elim0 i⟩
    rw [Fintype.sum_unique]
    simp [phpPos, juntaPoly_def]
  have hM_succ : phpLayer (R := R) hm (n + 1) = 0 := by
    simp [phpLayer]
  have hstep : ∀ k ∈ Finset.range (n + 1),
      Decomp (R := R) (CNF.pigeonhole m n) (n + 1)
        (phpLayer hm (k + 1) - phpLayer hm k) := by
    intro k hk_range
    have hk : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_range)
    have hM_k : phpLayer (R := R) hm k = ∑ f : Fin k ↪ Fin n, juntaPoly (phpPos hm hk f) ∅ := by
      simp [phpLayer, hk]
    rw [phpLayer_succ_eq hm hk, hM_k, ← sum_sub_distrib]
    exact decomp_sum univ _ fun f _ => php_decomp_per_emb hm hk f
  have htel := decomp_sum (Finset.range (n + 1))
    (fun k => phpLayer (R := R) hm (k + 1) - phpLayer hm k) hstep
  rw [Finset.sum_range_sub (fun k => phpLayer (R := R) hm k) (n + 1), hM_succ, hM0,
    zero_sub] at htel
  exact decomp_of_neg_one htel

/-- **Degree-`2` Positivstellensatz vs. `n`-degree Sherali–Adams separation**: on `PHP^{n+1}_n`
over every strictly ordered commutative ring (`ℤ` included), Positivstellensatz refutes in
degree `2` while every static Sherali–Adams refutation requires degree at least `n` (and `n + 1`
suffices). -/
theorem separation_sos_two_vs_sheraliAdams_pigeonhole [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) :
    SOS.Psatz.RefutableInDegree (cnfIneqs (CNF.pigeonhole (n + 1) n))
        (booleanAxioms (Fin (n + 1) × Fin n) R) 2 ∧
      (∀ d : ℕ,
        SheraliAdams.RefutableInDegree (cnfIneqs (CNF.pigeonhole (n + 1) n))
          (booleanAxioms (Fin (n + 1) × Fin n) R) d → n ≤ d) ∧
      SheraliAdams.RefutableInDegree (cnfIneqs (CNF.pigeonhole (n + 1) n))
        (booleanAxioms (Fin (n + 1) × Fin n) R) (n + 1) :=
  ⟨SOS.Psatz.refutableInDegree_two_pigeonhole (Nat.lt_succ_self n),
    fun _ h => le_of_refutableInDegree_pigeonhole h,
    refutableInDegree_add_one_pigeonhole (Nat.lt_succ_self n)⟩

end PigeonholeUpperBoundAndSeparation

end Cslib.Logic.PL.SheraliAdams
