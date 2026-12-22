/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Algebra.InvariantTheory.NoetherBoundMolienAndRichmanChasm

/-!
# Checked Witnesses and Axiom Guards for `NoetherBoundMolienAndRichmanChasm`

Exercises:
1. All-`CommRing` symmetric polynomials, weighted homogeneity, and the universal Hankel
   discriminant formula over `ℤ`, `ZMod 2`, and `ZMod 4` (including `n = 0`).
2. Emmy Noether's `≤ |G|` invariant degree bound and finite generation over `ℚ` and `ZMod 7`,
   contrasted with Richman's modular chasm at `(p, m) ∈ {(2, 3), (3, 3)}`, Campbell–Hughes's exact
   `m = 2` transition identity at `p = 3, 5`, and degree-`< 2` failure at `(p, m) = (2, 2)`.
3. Molien's Hilbert-series theorem over `ℚ` (`S_3`, `A_4`, `n = 0`, and 2D `C_4` rotation), the
   `K`-valued positive-characteristic Molien trace identity over `ZMod 5`, and concrete `finrank`
   computations for `permRep`, `altRep`, and `cyclicDiagRep`.
4. Zero-axiom `#guard_msgs` guard on `Cslib.Algebra.InvariantTheory.esymmWeight`, plus top-level
   `assert_not_exists Real` and `assert_not_exists Complex`.
-/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Algebra.InvariantTheory.NoetherBoundMolienAndRichmanChasm

open Cslib.Algebra.InvariantTheory
open Finset

/-! ### 1. Symmetric polynomials, weighted degree, and Hankel discriminant -/

example :
    (⟨MvPolynomial.esymm (Fin 3) ℤ 2, MvPolynomial.esymm_isSymmetric (Fin 3) ℤ 2⟩ :
        MvPolynomial.symmetricSubalgebra (Fin 3) ℤ).val.IsHomogeneous 2 ↔
      MvPolynomial.IsWeightedHomogeneous (esymmWeight 3)
        ((MvPolynomial.esymmAlgEquiv (Fin 3) ℤ (Fintype.card_fin 3)).symm
          ⟨MvPolynomial.esymm (Fin 3) ℤ 2, MvPolynomial.esymm_isSymmetric (Fin 3) ℤ 2⟩) 2 :=
  isHomogeneous_iff_isWeightedHomogeneous_equiv _

example :
    discriminantPoly ℤ 0 =
      (Matrix.of fun a b : Fin 0 => MvPolynomial.psum (Fin 0) ℤ (a.val + b.val)).det :=
  discriminantPoly_eq_det_powerSum ℤ 0

example :
    discriminantPoly ℤ 3 =
      (Matrix.of fun a b : Fin 3 => MvPolynomial.psum (Fin 3) ℤ (a.val + b.val)).det :=
  discriminantPoly_eq_det_powerSum ℤ 3

example :
    discriminantPoly (ZMod 2) 3 =
      (Matrix.of fun a b : Fin 3 => MvPolynomial.psum (Fin 3) (ZMod 2) (a.val + b.val)).det :=
  discriminantPoly_eq_det_powerSum (ZMod 2) 3

example :
    discriminantPoly (ZMod 4) 3 =
      (Matrix.of fun a b : Fin 3 => MvPolynomial.psum (Fin 3) (ZMod 4) (a.val + b.val)).det :=
  discriminantPoly_eq_det_powerSum (ZMod 4) 3

example :
    discriminantPoly (ZMod 4) 2 ∈ MvPolynomial.symmetricSubalgebra (Fin 2) (ZMod 4) ∧
      ∃! P : MvPolynomial (Fin 2) (ZMod 4),
        (MvPolynomial.esymmAlgEquiv (Fin 2) (ZMod 4) (Fintype.card_fin 2) P).val =
            discriminantPoly (ZMod 4) 2 ∧
          MvPolynomial.IsWeightedHomogeneous (esymmWeight 2) P (2 * (2 - 1)) :=
  discriminantPoly_mem_symSubalgebra_and_unique_elemSym (ZMod 4) 2

/-! ### 2. Emmy Noether's degree bound and Richman's modular chasm -/

example :
    polyAct (permRep ℚ 3) (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)
        (MvPolynomial.X 0) =
      polyAct (permRep ℚ 3) (Equiv.swap (0 : Fin 3) 1)
        (polyAct (permRep ℚ 3) (Equiv.swap (1 : Fin 3) 2) (MvPolynomial.X 0)) :=
  polyAct_mul (permRep ℚ 3) (Equiv.swap 0 1) (Equiv.swap 1 2) (MvPolynomial.X 0)

example :
    MvPolynomial.esymm (Fin 3) ℚ 2 ∈ invariantSubalgebra (permRep ℚ 3) ∧
      reynoldsOp (permRep ℚ 3) (MvPolynomial.X 0) ∈ invariantSubalgebra (permRep ℚ 3) ∧
      reynoldsOp (permRep ℚ 3) (MvPolynomial.esymm (Fin 3) ℚ 2) =
        MvPolynomial.esymm (Fin 3) ℚ 2 ∧
      reynoldsOp (permRep ℚ 3) (MvPolynomial.esymm (Fin 3) ℚ 2 * MvPolynomial.X 0) =
        MvPolynomial.esymm (Fin 3) ℚ 2 * reynoldsOp (permRep ℚ 3) (MvPolynomial.X 0) := by
  have he2 : MvPolynomial.esymm (Fin 3) ℚ 2 ∈ invariantSubalgebra (permRep ℚ 3) := by
    rw [mem_invariantSubalgebra_iff]
    intro σ
    have hact : polyAct (permRep ℚ 3) σ = MvPolynomial.rename σ := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [polyAct_permRep_X, MvPolynomial.rename_X]
    rw [hact]
    exact MvPolynomial.esymm_isSymmetric (Fin 3) ℚ 2 σ
  have hG : (Fintype.card (Equiv.Perm (Fin 3)) : ℚ) ≠ 0 := by
    rw [Fintype.card_perm, Fintype.card_fin]; norm_num [Nat.factorial]
  have hrey := reynoldsOp_isReynoldsProjection (permRep ℚ 3) hG
  exact ⟨he2, hrey.mem_invariant _, hrey.apply_eq_self he2, hrey.mul_left _ he2⟩

example :
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    invariantSubalgebra (permRep (ZMod 7) 3) =
      Algebra.adjoin (ZMod 7) {f : MvPolynomial (Fin 3) (ZMod 7) |
        f ∈ invariantSubalgebra (permRep (ZMod 7) 3) ∧
          f.totalDegree ≤ Fintype.card (Equiv.Perm (Fin 3))} := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine invariantSubalgebra_eq_adjoin_totalDegree_le_card (permRep (ZMod 7) 3) fun m hm1 hm => ?_
  rw [Fintype.card_perm, Fintype.card_fin] at hm
  have hfac : (3 : ℕ).factorial = 6 := by decide
  rw [hfac] at hm
  intro h0
  have hle : 7 ≤ m := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff m 7).mp h0)
  omega

example :
    invariantSubalgebra (permRep ℚ 3) =
      Algebra.adjoin ℚ {f : MvPolynomial (Fin 3) ℚ |
        f ∈ invariantSubalgebra (permRep ℚ 3) ∧
          f.totalDegree ≤ Fintype.card (Equiv.Perm (Fin 3))} :=
  invariantSubalgebra_eq_adjoin_of_charZero (permRep ℚ 3)

example :
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    invariantSubalgebra (permRep (ZMod 7) 3) =
      Algebra.adjoin (ZMod 7) {f : MvPolynomial (Fin 3) (ZMod 7) |
        f ∈ invariantSubalgebra (permRep (ZMod 7) 3) ∧
          f.totalDegree ≤ Fintype.card (Equiv.Perm (Fin 3))} := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine invariantSubalgebra_eq_adjoin_of_card_lt_ringChar (permRep (ZMod 7) 3) ?_
  rw [ZMod.ringChar_zmod_n, Fintype.card_perm, Fintype.card_fin]
  decide

example :
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ S : Finset (MvPolynomial (Fin 3) (ZMod 7)),
      (∀ f ∈ S, f ∈ invariantSubalgebra (permRep (ZMod 7) 3) ∧
        f.totalDegree ≤ Fintype.card (Equiv.Perm (Fin 3))) ∧
        Algebra.adjoin (ZMod 7) (S : Set (MvPolynomial (Fin 3) (ZMod 7))) =
          invariantSubalgebra (permRep (ZMod 7) 3) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine exists_finset_adjoin_eq_invariantSubalgebra (permRep (ZMod 7) 3) fun m hm1 hm => ?_
  rw [Fintype.card_perm, Fintype.card_fin] at hm
  have hfac : (3 : ℕ).factorial = 6 := by decide
  rw [hfac] at hm
  intro h0
  have hdvd : 7 ∣ m := (ZMod.natCast_eq_zero_iff m 7).mp h0
  have hle : 7 ≤ m := Nat.le_of_dvd (by omega) hdvd
  omega

example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Fintype.card (Multiplicative (ZMod 2)) < 3 * (2 - 1) ∧
      richmanInvariant 2 3 ∈ invariantSubalgebra (richmanRep 2 3) ∧
      (richmanInvariant 2 3).totalDegree = 3 * (2 - 1) ∧
      richmanInvariant 2 3 ∉ Algebra.adjoin (ZMod 2)
        {f | f ∈ invariantSubalgebra (richmanRep 2 3) ∧ f.totalDegree < 3 * (2 - 1)} := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hw := richman_modular_noether_chasm 2 (m := 3) (by decide)
  exact ⟨hw.card_lt_degree, hw.mem_invariant, hw.totalDegree_eq, hw.not_mem_adjoin_lt⟩

example :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    Fintype.card (Multiplicative (ZMod 3)) < 3 * (3 - 1) ∧
      richmanInvariant 3 3 ∈ invariantSubalgebra (richmanRep 3 3) ∧
      (richmanInvariant 3 3).totalDegree = 3 * (3 - 1) ∧
      richmanInvariant 3 3 ∉ Algebra.adjoin (ZMod 3)
        {f | f ∈ invariantSubalgebra (richmanRep 3 3) ∧ f.totalDegree < 3 * (3 - 1)} := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hw := richman_modular_noether_chasm 3 (m := 3) (by decide)
  exact ⟨hw.card_lt_degree, hw.mem_invariant, hw.totalDegree_eq, hw.not_mem_adjoin_lt⟩

example :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    richmanInvariant 3 2 =
      -(MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2) ^ (3 - 1) -
        MvPolynomial.X 0 ^ (3 - 1) * MvPolynomial.X 1 ^ (3 - 1) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact richmanInvariant_two_eq 3

example :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    richmanInvariant 5 2 =
      -(MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2) ^ (5 - 1) -
        MvPolynomial.X 0 ^ (5 - 1) * MvPolynomial.X 1 ^ (5 - 1) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact richmanInvariant_two_eq 5

example :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    polyAct (richmanRep 3 2) (Multiplicative.ofAdd (1 : ZMod 3)) (MvPolynomial.X (0 : Fin 4)) =
      MvPolynomial.X (0 : Fin 4) ∧
    polyAct (richmanRep 3 2) (Multiplicative.ofAdd (1 : ZMod 3)) (MvPolynomial.X (2 : Fin 4)) =
      MvPolynomial.X (2 : Fin 4) + MvPolynomial.C (1 : ZMod 3) * MvPolynomial.X (0 : Fin 4) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa [richmanX, richmanY] using
    polyAct_richmanRep_X 3 (m := 2) (Multiplicative.ofAdd (1 : ZMod 3)) (0 : Fin 2)

example :
    invariantSubalgebra (richmanRep 2 2) ≠ Algebra.adjoin (ZMod 2)
      {f | f ∈ invariantSubalgebra (richmanRep 2 2) ∧ f.totalDegree < 2} :=
  richman_charTwo_two_not_adjoin_lt_two

/-! ### 3. Molien's Hilbert-series theorem and `S_n`, `A_n`, `C_m` specializations -/

/-- 90-degree rotation matrix `R_4 = !![0, -1; 1, 0]` of order `4` over `ℚ`. -/
private def rot4Mat : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]

/-- 2D rotation representation of `Multiplicative (ZMod 4)` generated by `rot4Mat`. -/
private noncomputable def rot4Rep :
    Multiplicative (ZMod 4) →* Matrix.GeneralLinearGroup (Fin 2) ℚ where
  toFun g :=
    let k := ZMod.val (Multiplicative.toAdd g)
    let M : ℕ → Matrix (Fin 2) (Fin 2) ℚ := fun m => rot4Mat ^ m
    have h4 : rot4Mat ^ 4 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [rot4Mat, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    { val := M k
      inv := M (4 - k % 4)
      val_inv := by
        simp only [M, ← pow_add]
        have hk : k < 4 := ZMod.val_lt _
        have hmod : k % 4 = k := Nat.mod_eq_of_lt hk
        rw [hmod, show k + (4 - k) = 4 by omega, h4]
      inv_val := by
        simp only [M, ← pow_add]
        have hk : k < 4 := ZMod.val_lt _
        have hmod : k % 4 = k := Nat.mod_eq_of_lt hk
        rw [hmod, show 4 - k + k = 4 by omega, h4] }
  map_one' := by
    apply Units.ext
    change rot4Mat ^ (ZMod.val (0 : ZMod 4)) = 1
    simp only [ZMod.val_zero, pow_zero]
  map_mul' g₁ g₂ := by
    apply Units.ext
    change rot4Mat ^ (ZMod.val (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂)) =
      rot4Mat ^ (ZMod.val (Multiplicative.toAdd g₁)) *
        rot4Mat ^ (ZMod.val (Multiplicative.toAdd g₂))
    rw [← pow_add, ZMod.val_add]
    have h4 : rot4Mat ^ 4 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [rot4Mat, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    have hdiv := Nat.mod_add_div
      ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) 4
    conv_rhs => rw [← hdiv]
    rw [pow_add, pow_mul, h4, one_pow, mul_one]

example :
    (∀ k ≤ 4,
      (molienDenom rot4Mat * ∑ d ∈ range 5,
        Polynomial.C (molienSeriesCoeff rot4Mat d) * Polynomial.X ^ d).coeff k =
      if k = 0 then 1 else 0) ∧
    molienSeriesCoeff rot4Mat 0 = 1 ∧
    molienSeriesCoeff rot4Mat 2 = -1 ∧
    molienSeriesCoeff rot4Mat 4 = 1 := by
  have hden : molienDenom rot4Mat = 1 + Polynomial.X ^ 2 := by
    unfold molienDenom
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      rot4Mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul, map_zero, mul_zero, sub_zero,
      map_neg, map_one, mul_neg, mul_one, zero_sub, neg_neg]
    ring
  let s : ℕ → ℚ := fun d => if d % 2 = 0 then (-1 : ℚ) ^ (d / 2) else 0
  have hs_inv : ∀ k ≤ 4,
      (molienDenom rot4Mat * ∑ d ∈ range 5,
        Polynomial.C (s d) * Polynomial.X ^ d).coeff k = if k = 0 then 1 else 0 := by
    have hpoly : molienDenom rot4Mat * ∑ d ∈ range 5, Polynomial.C (s d) * Polynomial.X ^ d =
        1 + Polynomial.X ^ 6 := by
      rw [hden, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [s]
      norm_num
      ring
    intro k hk
    rw [hpoly, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    have hne : k ≠ 6 := by omega
    rw [ite_eq_right hne, add_zero]
  have hspec := molienDenom_mul_molienSeriesCoeff_eq_one_and_unique (D := 4) rot4Mat
  have huniq := hspec.unique s hs_inv
  refine ⟨hspec.isInverse, ?_, ?_, ?_⟩
  · rw [← huniq 0 (by decide)]; norm_num [s]
  · rw [← huniq 2 (by decide)]; norm_num [s]
  · rw [← huniq 4 (by decide)]; norm_num [s]

example :
    (Fintype.card (Multiplicative (ZMod 4)) : ℚ) *
        (Module.finrank ℚ (homogInvariants rot4Rep 4) : ℚ) =
      ∑ g : Multiplicative (ZMod 4), molienSeriesCoeff (rot4Rep g).val 4 :=
  molien_hilbert_series rot4Rep 4

example :
    (Fintype.card (Equiv.Perm (Fin 3)) : ℚ) *
        (Module.finrank ℚ (homogInvariants (permRep ℚ 3) 4) : ℚ) =
      ∑ g : Equiv.Perm (Fin 3), molienSeriesCoeff (permRep ℚ 3 g).val 4 :=
  molien_hilbert_series (permRep ℚ 3) 4

example :
    (Fintype.card (alternatingGroup (Fin 4)) : ℚ) *
        (Module.finrank ℚ (homogInvariants (altRep ℚ 4) 6) : ℚ) =
      ∑ g : alternatingGroup (Fin 4), molienSeriesCoeff (altRep ℚ 4 g).val 6 :=
  molien_hilbert_series (altRep ℚ 4) 6

example :
    (Fintype.card (Equiv.Perm (Fin 0)) : ℚ) *
        (Module.finrank ℚ (homogInvariants (permRep ℚ 0) 0) : ℚ) =
      ∑ g : Equiv.Perm (Fin 0), molienSeriesCoeff (permRep ℚ 0 g).val 0 :=
  molien_hilbert_series (permRep ℚ 0) 0

example :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    (Fintype.card (Equiv.Perm (Fin 3)) : ZMod 5) *
        (Module.finrank (ZMod 5) (homogInvariants (permRep (ZMod 5) 3) 4) : ZMod 5) =
      ∑ g : Equiv.Perm (Fin 3), molienSeriesCoeff (permRep (ZMod 5) 3 g).val 4 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine molien_hilbert_series_of_card_ne_zero (permRep (ZMod 5) 3) ?_ 4
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

private theorem card_partitions_two_le_two :
    ((Finset.univ : Finset (Nat.Partition 2)).filter fun p => ∀ x ∈ p.parts, x ≤ 2).card = 2 := by
  let p2 : Nat.Partition 2 :=
    { parts := {2}
      parts_pos := fun hx => by simp at hx; omega
      parts_sum := by simp }
  let p11 : Nat.Partition 2 :=
    { parts := {1, 1}
      parts_pos := fun hx => by simp at hx; omega
      parts_sum := by simp }
  have hne : p2 ≠ p11 := by
    intro h
    have hc := congrArg (fun p : Nat.Partition 2 => p.parts.count 2) h
    simp [p2, p11] at hc
  have hset : ((Finset.univ : Finset (Nat.Partition 2)).filter fun p => ∀ x ∈ p.parts, x ≤ 2) =
      {p2, p11} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hle
      by_cases h2 : 2 ∈ p.parts
      · left
        apply Nat.Partition.ext
        obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem h2
        have hsum := p.parts_sum
        rw [hr, Multiset.sum_cons] at hsum
        have hr0 : r = 0 := by
          by_contra hne0
          obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne0
          have hy_pos : 0 < y := p.parts_pos (hr ▸ Multiset.mem_cons_of_mem hy)
          have hyle : y ≤ r.sum := Multiset.le_sum_of_mem hy
          omega
        rw [hr, hr0]
        rfl
      · right
        apply Nat.Partition.ext
        have hall1 : ∀ x ∈ p.parts, x = 1 := by
          intro x hx
          have hpos : 0 < x := p.parts_pos hx
          have hle2 := hle x hx
          have hne2 : x ≠ 2 := fun h => h2 (h ▸ hx)
          omega
        have hrep : p.parts = Multiset.replicate (Multiset.card p.parts) 1 :=
          Multiset.eq_replicate_card.mpr hall1
        have hcard : Multiset.card p.parts = 2 := by
          have hsum := p.parts_sum
          rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
          exact hsum
        rw [hrep, hcard]
        rfl
    · rintro (rfl | rfl) <;> intro x hx <;> simp [p2, p11] at hx <;> omega
  rw [hset, card_pair hne]

private theorem card_partitions_one_le_two :
    ((Finset.univ : Finset (Nat.Partition 1)).filter fun p => ∀ x ∈ p.parts, x ≤ 2).card = 1 := by
  let p1 : Nat.Partition 1 :=
    { parts := {1}
      parts_pos := fun hx => by simp at hx; omega
      parts_sum := by simp }
  have hset : ((Finset.univ : Finset (Nat.Partition 1)).filter fun p => ∀ x ∈ p.parts, x ≤ 2) =
      {p1} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _
      apply Nat.Partition.ext
      have hall1 : ∀ x ∈ p.parts, x = 1 := by
        intro x hx
        have hpos : 0 < x := p.parts_pos hx
        have hle1 : x ≤ 1 := by
          have := Multiset.le_sum_of_mem hx
          rw [p.parts_sum] at this
          exact this
        omega
      have hrep : p.parts = Multiset.replicate (Multiset.card p.parts) 1 :=
        Multiset.eq_replicate_card.mpr hall1
      have hcard : Multiset.card p.parts = 1 := by
        have hsum := p.parts_sum
        rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
        exact hsum
      rw [hrep, hcard]
      rfl
    · rintro rfl x hx
      simp [p1] at hx
      omega
  rw [hset, card_singleton]

example : Module.finrank ℚ (homogInvariants (permRep ℚ 2) 2) = 2 :=
  (finrank_homogInvariants_permRep ℚ 2 2).trans card_partitions_two_le_two

example : Module.finrank ℚ (homogInvariants (altRep ℚ 2) 2) = 3 := by
  rw [finrank_homogInvariants_altRep (by norm_num)]
  have hcond : 2 ≤ 2 ∧ (2 : ℕ).choose 2 ≤ 2 := by decide
  rw [ite_eq_left hcond]
  have hsub : 2 - (2 : ℕ).choose 2 = 1 := by decide
  rw [hsub, card_partitions_two_le_two, card_partitions_one_le_two]

example :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    Module.finrank (ZMod 5)
      (homogInvariants (cyclicDiagRep (K := ZMod 5) (m := 4) (ζ := (2 : ZMod 5))
        (by decide) ![1, 1]) 4) = 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (finrank_homogInvariants_cyclicDiagRep (K := ZMod 5) (m := 4) (ζ := (2 : ZMod 5))
    (by decide) (by decide) ![1, 1] 4).trans (by decide)

example :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    polyAct (cyclicDiagRep (K := ZMod 5) (m := 4) (ζ := (2 : ZMod 5)) (by decide) ![1, 1])
        (Multiplicative.ofAdd (1 : ZMod 4)) (MvPolynomial.X (0 : Fin 2)) =
      MvPolynomial.C (2 : ZMod 5) * MvPolynomial.X (0 : Fin 2) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hval : ZMod.val (1 : ZMod 4) = 1 := by decide
  simpa [hval] using polyAct_cyclicDiagRep_X (K := ZMod 5) (m := 4) (ζ := (2 : ZMod 5))
    (by decide) ![1, 1] (Multiplicative.ofAdd (1 : ZMod 4)) (0 : Fin 2)

example :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    Module.finrank (ZMod 5)
      (homogInvariants (cyclicDiagRep (K := ZMod 5) (m := 4) (ζ := (2 : ZMod 5))
        (by decide) ![1, 1]) 2) = 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (finrank_homogInvariants_cyclicDiagRep (K := ZMod 5) (m := 4) (ζ := (2 : ZMod 5))
    (by decide) (by decide) ![1, 1] 2).trans (by decide)

/-! ### 4. Zero-Axiom Guard -/

/-- info: 'Cslib.Algebra.InvariantTheory.esymmWeight' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algebra.InvariantTheory.esymmWeight

end CslibFrontierTests.Foundations.Algebra.InvariantTheory.NoetherBoundMolienAndRichmanChasm
