/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.DiscriminantAndFactors
public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.TrinomialDiscriminant
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import CslibFrontier.Foundations.FieldTheory.Finite.ConjugateRoots
import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.NormalBasis
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring

/-!
# Stickelberger, Carlitz `mod 8`, and Swan Binary Trinomial Factorization Parity Theorems

Pure-algebra (`assert_not_exists Real`, `assert_not_exists Complex`) formalization of the four
finite-field factorization parity theorems unified by R. G. Swan (1962):
L. Stickelberger's (1897) odd-`q` discriminant parity criterion, L. Carlitz's (1953)
characteristic-`2` `mod 8` discriminant parity criterion over `ZMod 2`, Swan's complete 4-case
binary trinomial parity classification, and Swan's `8 ∣ n` binary trinomial reducibility theorem
[Swan1962].

## Main results

* `Cslib.FieldTheory.OreStickelberger.stickelberger_parity_iff`: Stickelberger's (1897, Swan
  Corollary 1) odd-`q` parity `iff`: for monic squarefree `f ∈ F[X]`,
  `monicIrredFactorCount F f % 2 = f.natDegree % 2 ↔ IsSquare f.discr`.
* `Cslib.FieldTheory.OreStickelberger.carlitz_stickelberger_mod_eight`: Carlitz's (1953, Swan
  Corollary 3) characteristic-`2` `mod 8` criterion: for monic `f ∈ ℤ[X]` with squarefree
  reduction `f̄ ∈ (ZMod 2)[X]`, `Odd f.discr`, `f.discr % 8 ∈ {1, 5}`, and
  `monicIrredFactorCount (ZMod 2) f̄ % 2 = f.natDegree % 2 ↔ f.discr % 8 = 1`.
* `Cslib.FieldTheory.OreStickelberger.swan_zmod_two_trinomial_iff`: Swan's (1962, Corollary 5)
  complete squarefree and irreducible-factor-parity `iff` for binary trinomials `X ^ n + X ^ k + 1`.
* `Cslib.FieldTheory.OreStickelberger.swan_not_irreducible_trinomial_of_eight_dvd`: Swan's
  `8 ∣ n` reducibility theorem: `X ^ n + X ^ k + 1` is reducible over `ZMod 2` whenever `8 ∣ n`
  and `1 ≤ k < n`.

## Implementation notes

`stickelberger_parity_iff` combines `discr_mul_of_monic` from
`OreStickelbergerRabin.DiscriminantAndFactors` with private Frobenius root-orbit machinery
(`IsFrobRootOrbit`, `irred_frobenius_roots_in_algClosure`, `discr_irred_pow_half`) and Euler's
quadratic residue criterion (`isSquare_iff_pow_half_eq_one`).
For `carlitz_stickelberger_mod_eight`, splitting the generic Vandermonde determinant into its
even- and odd-permutation sums `permSignSum n 1` and `permSignSum n (-1)` expresses `f.discr` as
`s ^ 2 - 4 * p` via symmetric polynomials and Vieta's relations; over `AlgebraicClosure (ZMod 2)`,
the `2`-Frobenius permutes the roots with sign `(-1) ^ (deg f - r)`, giving
`(p : K₂) = Δ₊ ^ 2 + Δ₊ = 0 ↔ sign τ = 1`. Finally, `swan_zmod_two_trinomial_iff` and
`swan_not_irreducible_trinomial_of_eight_dvd` combine `carlitz_stickelberger_mod_eight` with the
trinomial discriminant evaluations in `OreStickelbergerRabin.TrinomialDiscriminant`.

## References

* [R. G. Swan, *Factorization of polynomials over finite fields*][Swan1962], Section 2 (pp.
  1101–1103), Corollaries 1, 3, and Section 5 (p. 1105), Corollary 5.
* L. Stickelberger, *Über eine neue Eigenschaft der Diskriminanten algebraischer Zahlkörper*,
  Verh. Internat. Math.-Kongr. Zürich, 1897.
* L. Carlitz, *A theorem of Stickelberger*, Math. Scand. 1, 1953.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.OreStickelberger

open scoped BigOperators

universe u v

/-! ### 1. Frobenius root orbits, Euler's criterion, and Stickelberger's odd-`q` theorem -/

private theorem discr_eq_det_vandermonde_sq {K : Type v} [Field K] {n : ℕ} (α : Fin n → K) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))).discr =
      (Matrix.vandermonde α).det ^ 2 := by
  rw [discr_eq_prod_sub_sq, Matrix.det_vandermonde]

private theorem sum_natDegree_sub_one_eq_sub_card {F : Type u} [Semiring F]
    {S : Finset (Polynomial F)} (hdeg : ∀ g ∈ S, 1 ≤ g.natDegree) :
    ∑ g ∈ S, (g.natDegree - 1) = (∑ g ∈ S, g.natDegree) - S.card := by
  have hadd : (∑ g ∈ S, (g.natDegree - 1)) + S.card = ∑ g ∈ S, g.natDegree := by
    have hcard_sum : S.card = ∑ _ ∈ S, 1 := by simp
    rw [hcard_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    have := hdeg g hg
    omega
  omega

private theorem card_le_sum_natDegree {F : Type u} [Semiring F]
    {S : Finset (Polynomial F)} (hdeg : ∀ g ∈ S, 1 ≤ g.natDegree) :
    S.card ≤ ∑ g ∈ S, g.natDegree := by
  calc S.card = ∑ _ ∈ S, 1 := by simp
    _ ≤ ∑ g ∈ S, g.natDegree := Finset.sum_le_sum hdeg

private theorem neg_one_pow_sub_eq_one_iff {M : Type*} [Monoid M] [HasDistribNeg M]
    (hne : (-1 : M) ≠ 1) {n r : ℕ} (hr : r ≤ n) :
    (-1 : M) ^ (n - r) = 1 ↔ r % 2 = n % 2 := by
  rcases Nat.even_or_odd (n - r) with hev | hodd
  · rw [hev.neg_one_pow]
    simp only [true_iff]
    obtain ⟨k, hk⟩ := hev
    omega
  · rw [hodd.neg_one_pow]
    simp only [hne, false_iff]
    obtain ⟨k, hk⟩ := hodd
    omega

/-- A Frobenius-orbit root factorization of a monic irreducible polynomial `g ∈ F[X]` inside
`AlgebraicClosure F`, recording a root `α` whose `|F|`-Frobenius conjugates split `g`, are
pairwise distinct, and rotate cyclically under `x ↦ x ^ |F|`. -/
private structure IsFrobRootOrbit (F : Type u) [Field F] [Fintype F] (g : Polynomial F)
    (α : AlgebraicClosure F) : Prop where
  /-- `g` splits over `AlgebraicClosure F` into linear factors at the Frobenius orbit of `α`. -/
  map_eq_prod : g.map (algebraMap F (AlgebraicClosure F)) =
    ∏ i : Fin g.natDegree, (Polynomial.X - Polynomial.C (α ^ (Fintype.card F ^ i.val)))
  /-- The `g.natDegree` Frobenius conjugates of `α` are pairwise distinct. -/
  orbit_injective : Function.Injective fun i : Fin g.natDegree => α ^ (Fintype.card F ^ i.val)
  /-- Raising the `i`-th Frobenius conjugate to the `|F|`-th power rotates the orbit by one step. -/
  pow_card_eq_rotate : ∀ i : Fin g.natDegree,
    (α ^ (Fintype.card F ^ i.val)) ^ Fintype.card F =
      α ^ (Fintype.card F ^ (finRotate g.natDegree i).val)

private theorem finRotate_val_eq {d : ℕ} (hd : 1 ≤ d) (i : Fin d) :
    (finRotate d i).val = if i.val + 1 < d then i.val + 1 else 0 := by
  have : NeZero d := ⟨by omega⟩
  by_cases hd1 : d = 1
  · have hi0 : i.val = 0 := by
      have := i.isLt
      omega
    have hfin0 : (finRotate d i).val = 0 := by
      have := (finRotate d i).isLt
      omega
    rw [hfin0, hi0, ite_eq_right (by omega)]
  · rw [finRotate_apply, Fin.val_add]
    have h1 : (1 : Fin d).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : i.val + 1 = d := by
        have := i.isLt
        omega
      rw [heq, Nat.mod_self]

section FrobeniusOrbitsAndEuler

variable (F : Type u) [Field F] [Fintype F]

private theorem irred_frobenius_roots_in_algClosure {g : Polynomial F}
    (hg_mon : g.Monic) (hg_irr : Irreducible g) :
    ∃ α : AlgebraicClosure F, IsFrobRootOrbit F g α := by
  classical
  set K := AlgebraicClosure F
  set q := Fintype.card F
  set d := g.natDegree
  have hd_pos : 1 ≤ d := hg_irr.natDegree_pos
  -- Step 1: pick a root `α ∈ AlgebraicClosure F` of `g`; its minimal polynomial over `F` is `g`.
  have hdeg_ne : (g.map (algebraMap F K)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hg_mon.map (algebraMap F K)).ne_zero,
      hg_mon.natDegree_map (algebraMap F K)]
    exact_mod_cast (by omega : d ≠ 0)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (g.map (algebraMap F K)) hdeg_ne
  let β : Fin d → K := fun i => α ^ (q ^ i.val)
  have haeval : Polynomial.aeval α g = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact hα
  have hmin : minpoly F α = g :=
    (minpoly.eq_of_irreducible_of_monic hg_irr haeval hg_mon).symm
  -- Step 2: every Frobenius conjugate `β i` is a root of `g` and `α ^ (q ^ d) = α`.
  have hroot_all : ∀ i : Fin d, (g.map (algebraMap F K)).eval (β i) = 0 := fun i => by
    rw [Polynomial.eval_map]
    exact eval₂_pow_card_pow_eq_zero _ (Polynomial.aeval_def α g ▸ haeval) i.val
  have hα_cyc : α ^ (q ^ d) = α := by
    have hdvd : g ∣ ((Polynomial.X : Polynomial F) ^ (q ^ d) - Polynomial.X) := by
      have h := hg_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl d)
      rwa [Nat.card_eq_fintype_card] at h
    obtain ⟨h, hh⟩ := hdvd
    have hev := congrArg (Polynomial.aeval α) hh
    rw [map_sub, map_pow, Polynomial.aeval_X, map_mul, haeval, zero_mul] at hev
    exact sub_eq_zero.mp hev
  -- Step 3: minimality of `d = deg g` forces the `d` conjugates to be pairwise distinct.
  have hinj : Function.Injective β := by
    have hlt_ne : ∀ i j : Fin d, i.val < j.val → β i ≠ β j := fun i j hlt hij => by
      have hpow_diff : α ^ (q ^ (j.val - i.val)) = α := by
        have h1 : (α ^ (q ^ (j.val - i.val))) ^ (q ^ i.val) = α ^ (q ^ i.val) := by
          rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
          exact hij.symm
        have hsub : (α ^ (q ^ (j.val - i.val)) - α) ^ (q ^ i.val) = 0 := by
          rw [frobPow_sub F, h1, sub_self]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
      have hdvd_g : g ∣ ((Polynomial.X : Polynomial F) ^ (q ^ (j.val - i.val)) - Polynomial.X) := by
        rw [← hmin]
        refine minpoly.dvd F α ?_
        rw [map_sub, map_pow, Polynomial.aeval_X, hpow_diff, sub_self]
      have hd_dvd : d ∣ (j.val - i.val) :=
        hg_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
          (by rwa [Nat.card_eq_fintype_card])
      have hle := Nat.le_of_dvd (by omega) hd_dvd
      have hjlt := j.isLt
      omega
    intro i j hij
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact absurd hij (hlt_ne i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (hlt_ne j i h)
  -- Step 4: deduce the full linear factorization and cyclic Frobenius action `finRotate d`.
  have hfac : g.map (algebraMap F K) = ∏ i : Fin d, (Polynomial.X - Polynomial.C (β i)) := by
    have hgK_mon := hg_mon.map (algebraMap F K)
    have hdegK : (g.map (algebraMap F K)).natDegree = Fintype.card (Fin d) := by
      rw [hg_mon.natDegree_map (algebraMap F K), Fintype.card_fin]
    have hmain := poly_eq_C_mul_prod_of_roots hinj hroot_all hdegK
    rwa [hgK_mon.leadingCoeff, map_one, one_mul] at hmain
  have hrot : ∀ i : Fin d, (β i) ^ q = β (finRotate d i) := by
    intro i
    dsimp only [β]
    rw [← pow_mul, ← pow_succ, finRotate_val_eq hd_pos i]
    split_ifs with hlt
    · rfl
    · have hlast : i.val + 1 = d := by
        have hilt := i.isLt
        omega
      rw [hlast, pow_zero, pow_one, hα_cyc]
  exact ⟨α, ⟨hfac, hinj, hrot⟩⟩

private theorem discr_irred_pow_half (hodd : Fintype.card F % 2 = 1)
    {g : Polynomial F} (hg_mon : g.Monic) (hg_irr : Irreducible g) :
    g.discr ≠ 0 ∧
    g.discr ^ ((Fintype.card F - 1) / 2) = (-1 : F) ^ (g.natDegree - 1) := by
  classical
  set K := AlgebraicClosure F
  set q := Fintype.card F
  set d := g.natDegree
  obtain ⟨α, horb⟩ := irred_frobenius_roots_in_algClosure F hg_mon hg_irr
  let β : Fin d → K := fun i => α ^ (q ^ i.val)
  have hdiscK : algebraMap F K g.discr = (Matrix.vandermonde β).det ^ 2 := by
    rw [← discr_map_of_monic (algebraMap F K) hg_mon, horb.map_eq_prod, discr_eq_det_vandermonde_sq]
  have hδ_ne : (Matrix.vandermonde β).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun heq => (ne_of_gt (Finset.mem_Ioi.mp hj)) (horb.orbit_injective heq)
  have hdisc_ne : g.discr ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hdiscK
    exact hδ_ne (eq_zero_of_pow_eq_zero hdiscK.symm)
  -- Applying the `q`-Frobenius to the Vandermonde determinant permutes rows by `finRotate d`.
  have hδ_frob : (Matrix.vandermonde β).det ^ q =
      (-1 : K) ^ (d - 1) * (Matrix.vandermonde β).det := by
    have hpow : (Matrix.vandermonde β).det ^ q = (Matrix.vandermonde (fun i => (β i) ^ q)).det := by
      rw [Matrix.det_vandermonde, Matrix.det_vandermonde, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      simpa using frobPow_sub F 1 (β j) (β i)
    rw [hpow]
    have hcomp : Matrix.vandermonde (fun i => (β i) ^ q) =
        (Matrix.vandermonde β).submatrix (finRotate d) id := by
      ext i j
      simp only [Matrix.vandermonde_apply, Matrix.submatrix_apply, id_eq]
      congr 1
      exact horb.pow_card_eq_rotate i
    rw [hcomp, Matrix.det_permute, sign_finRotate]
    simp
  have hδ_qm1 : (Matrix.vandermonde β).det ^ (q - 1) = (-1 : K) ^ (d - 1) := by
    have hq_pos : 1 ≤ q := Fintype.card_pos
    have h1 : (Matrix.vandermonde β).det ^ (q - 1) * (Matrix.vandermonde β).det =
        (-1 : K) ^ (d - 1) * (Matrix.vandermonde β).det := by
      rw [← pow_succ, Nat.sub_add_cancel hq_pos, hδ_frob]
    exact mul_right_cancel₀ hδ_ne h1
  have hq_half : 2 * ((q - 1) / 2) = q - 1 := by omega
  refine ⟨hdisc_ne, (algebraMap F K).injective ?_⟩
  rw [map_pow, hdiscK, ← pow_mul, hq_half, hδ_qm1, map_pow, map_neg, map_one]

private theorem isSquare_iff_pow_half_eq_one
    (hodd : Fintype.card F % 2 = 1) {a : F} (ha : a ≠ 0) :
    IsSquare a ↔ a ^ ((Fintype.card F - 1) / 2) = 1 := by
  classical
  set q := Fintype.card F
  have hq_half : 2 * ((q - 1) / 2) = q - 1 := by omega
  constructor
  · rintro ⟨u, hu⟩
    have hu_ne : u ≠ 0 := fun h0 => ha (by rw [hu, h0, mul_zero])
    rw [hu, ← sq, ← pow_mul, hq_half]
    exact FiniteField.pow_card_sub_one_eq_one u hu_ne
  · intro hpow1
    obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf ζ = q - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, Fintype.card_units]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hζ (Units.mk0 a ha))
    have hk_nat : ∃ m : ℕ, ζ ^ m = Units.mk0 a ha := by
      have hpos : 0 < orderOf ζ := orderOf_pos ζ
      refine ⟨(k % (orderOf ζ : ℤ)).toNat, ?_⟩
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by omega)),
        zpow_mod_orderOf, hk]
    obtain ⟨m, hm⟩ := hk_nat
    have hpow_u : ζ ^ (m * ((q - 1) / 2)) = 1 := by
      apply Units.ext
      rw [pow_mul, hm, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      exact hpow1
    have hdvd : q - 1 ∣ m * ((q - 1) / 2) := by
      conv_lhs => rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hpow_u
    have hm_even : 2 ∣ m := by
      obtain ⟨t, ht⟩ := hdvd
      have hpos_half : 0 < (q - 1) / 2 := by
        have : 2 ≤ q := Fintype.one_lt_card
        omega
      refine ⟨t, Nat.eq_of_mul_eq_mul_right hpos_half ?_⟩
      calc m * ((q - 1) / 2) = (q - 1) * t := ht
        _ = 2 * ((q - 1) / 2) * t := by conv_lhs => rw [← hq_half]
        _ = 2 * t * ((q - 1) / 2) := by ring
    obtain ⟨r, rfl⟩ := hm_even
    refine ⟨((ζ ^ r : Fˣ) : F), ?_⟩
    have hsq_u : (ζ ^ r) * (ζ ^ r) = Units.mk0 a ha := by
      rw [← pow_add, ← two_mul, hm]
    have hv := congrArg Units.val hsq_u
    simpa using hv.symm

/-- L. Stickelberger's (1897) odd-`q` parity theorem: for a monic squarefree polynomial `f`
over a finite field `F` of odd cardinality, the parity of `f.natDegree - r`
(where `r = monicIrredFactorCount F f`) is even if and only if `f.discr` is a square in `F`. -/
theorem stickelberger_parity_iff [DecidableEq F]
    (hodd : Fintype.card F % 2 = 1) {f : Polynomial F} (hf : f.Monic) (hsq : Squarefree f) :
    (monicIrredFactorCount F f % 2 = f.natDegree % 2) ↔ IsSquare f.discr := by
  classical
  set q := Fintype.card F
  have hq_half : 2 * ((q - 1) / 2) = q - 1 := by omega
  have hspec := squarefree_eq_prod_monicIrredFactors F hf hsq
  set S : Finset (Polynomial F) := monicIrredFactorSet F f
  -- Step 1: induct over subsets `T ⊆ S` using `discr_mul_of_monic` and `discr_irred_pow_half`.
  have hprod_disc : ∀ T : Finset (Polynomial F), T ⊆ S →
      (∏ g ∈ T, g).discr ≠ 0 ∧
      (∏ g ∈ T, g).discr ^ ((q - 1) / 2) =
        (-1 : F) ^ (∑ g ∈ T, (g.natDegree - 1)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have h1 : (1 : Polynomial F).discr = 1 := by simpa using Polynomial.discr_C (1 : F)
      simp [h1]
    | @insert g T hgT ih =>
      intro hsub
      have hgS : g ∈ S := hsub (Finset.mem_insert_self g T)
      have hTS : T ⊆ S := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨hT_ne, hT_pow⟩ := ih hTS
      obtain ⟨hg_ne, hg_pow⟩ := discr_irred_pow_half F hodd
        (hspec.monic_of_mem g hgS) (hspec.irreducible_of_mem g hgS)
      have hT_mon : (∏ x ∈ T, x).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun x hx => hspec.monic_of_mem x (hTS hx)
      have hcop_gT : IsCoprime g (∏ x ∈ T, x) :=
        IsCoprime.prod_right fun x hx =>
          isCoprime_of_monic_irreducible_ne (hspec.monic_of_mem g hgS)
            (hspec.irreducible_of_mem g hgS) (hspec.monic_of_mem x (hTS hx))
            (hspec.irreducible_of_mem x (hTS hx)) (fun h => hgT (h ▸ hx))
      have hres_ne : Polynomial.resultant g (∏ x ∈ T, x) g.natDegree (∏ x ∈ T, x).natDegree ≠ 0 :=
        Polynomial.resultant_ne_zero g (∏ x ∈ T, x) hcop_gT
      rw [Finset.prod_insert hgT, discr_mul_of_monic (hspec.monic_of_mem g hgS) hT_mon]
      refine ⟨mul_ne_zero (mul_ne_zero hg_ne hT_ne) (pow_ne_zero 2 hres_ne), ?_⟩
      rw [mul_pow, mul_pow, ← pow_mul, hq_half,
        FiniteField.pow_card_sub_one_eq_one _ hres_ne, mul_one, hg_pow, hT_pow, ← pow_add,
        Finset.sum_insert hgT]
  -- Step 2: evaluate at `T = S` and simplify the exponent `∑ (deg g - 1) = deg f - r`.
  obtain ⟨hf_disc_ne, hf_pow⟩ := hprod_disc S (Finset.Subset.refl S)
  rw [← hspec.eq_prod] at hf_disc_ne hf_pow
  have hdeg_sum : f.natDegree = ∑ g ∈ S, g.natDegree := by
    rw [hspec.eq_prod, Polynomial.natDegree_prod_of_monic _ _ hspec.monic_of_mem]
  have hsum_sub : ∑ g ∈ S, (g.natDegree - 1) = f.natDegree - S.card := by
    rw [sum_natDegree_sub_one_eq_sub_card hspec.one_le_natDegree_of_mem, hdeg_sum]
  rw [hsum_sub, ← hspec.count_eq_card] at hf_pow
  -- Step 3: since `|F|` is odd, `-1 ≠ 1` in `F`, so Euler's criterion matches parities.
  have hneg_ne : (-1 : F) ≠ 1 := by
    intro h
    obtain ⟨p, m, hp, hchar, hcardF⟩ := finiteField_card_eq_prime_pow F
    have : CharP F p := hchar
    have h2 : ((2 : ℕ) : F) = 0 := by
      rw [Nat.cast_two, ← one_add_one_eq_two]
      linear_combination -h
    have hp2 : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp h2
    have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    have hq_even : 2 ∣ q := by
      dsimp only [q]
      rw [hcardF, hpeq]
      exact dvd_pow_self 2 m.ne_zero
    omega
  rw [isSquare_iff_pow_half_eq_one F hodd hf_disc_ne, hf_pow]
  have hr_le : monicIrredFactorCount F f ≤ f.natDegree := by
    rw [hspec.count_eq_card, hdeg_sum]
    exact card_le_sum_natDegree hspec.one_le_natDegree_of_mem
  exact (neg_one_pow_sub_eq_one_iff hneg_ne hr_le).symm

end FrobeniusOrbitsAndEuler

/-! ### 2. Signed Vandermonde half-sums, Vieta evaluation, and Carlitz's `mod 8` theorem -/

/-- Even (`s = 1`) or odd (`s = -1`) permutation half-sum of the generic Vandermonde determinant
in `ℤ[X₀, …, X_{n-1}]`. -/
private noncomputable def permSignSum (n : ℕ) (s : ℤˣ) : MvPolynomial (Fin n) ℤ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = s),
    ∏ i : Fin n, (MvPolynomial.X (σ i)) ^ i.val

/-- Signed elementary symmetric coefficients `(-1) ^ (i + 1) * f.coeff (n - (i + 1))` of an integer
polynomial `f` of degree `n`. -/
private def vietaSignedCoeffs (f : Polynomial ℤ) (n : ℕ) : Fin n → ℤ :=
  fun i => (-1 : ℤ) ^ (i.val + 1) * f.coeff (n - (i.val + 1))

private theorem rename_permSignSum {n : ℕ} (τ : Equiv.Perm (Fin n)) (s : ℤˣ) :
    MvPolynomial.rename τ (permSignSum n s) = permSignSum n (Equiv.Perm.sign τ * s) := by
  unfold permSignSum
  rw [map_sum]
  refine Finset.sum_bij (fun σ _ => τ * σ)
    (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [map_mul, (Finset.mem_filter.mp hσ).right]⟩)
    (fun _ _ _ _ h => mul_left_cancel h)
    (fun σ hσ => ⟨τ⁻¹ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [map_mul, map_inv, (Finset.mem_filter.mp hσ).right, inv_mul_cancel_left]⟩,
      by simp⟩)
    (fun σ _ => by
      simp [map_prod, map_pow, MvPolynomial.rename_X, Equiv.Perm.mul_apply])

private theorem rename_permSignSum_one {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename τ (permSignSum n 1) =
      if Equiv.Perm.sign τ = 1 then permSignSum n 1 else permSignSum n (-1) := by
  rw [rename_permSignSum, mul_one]
  split_ifs with hτ
  · rw [hτ]
  · rw [(Int.units_eq_one_or (Equiv.Perm.sign τ)).resolve_left hτ]

private theorem rename_permSignSum_neg_one {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename τ (permSignSum n (-1)) =
      if Equiv.Perm.sign τ = 1 then permSignSum n (-1) else permSignSum n 1 := by
  rw [rename_permSignSum]
  split_ifs with hτ
  · rw [hτ, one_mul]
  · rw [(Int.units_eq_one_or (Equiv.Perm.sign τ)).resolve_left hτ]
    rfl

private theorem det_vandermonde_X_eq_permSignSum_sub (n : ℕ) :
    (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))).det =
      permSignSum n 1 - permSignSum n (-1) := by
  rw [Matrix.det_apply]
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin n))) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = 1) ∪
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = -1) := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact Int.units_eq_one_or (Equiv.Perm.sign σ)
  have hdisj : Disjoint
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = 1)
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = -1) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have := (Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right
    exact absurd this (by decide)
  rw [hpart, Finset.sum_union hdisj, sub_eq_add_neg]
  unfold permSignSum
  congr 1
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [(Finset.mem_filter.mp hσ).right]
    simp [Matrix.vandermonde_apply]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [(Finset.mem_filter.mp hσ).right]
    simp [Matrix.vandermonde_apply]

private theorem vieta_eval_esymm_roots {K : Type v} [Field K] {f : Polynomial ℤ} {n : ℕ}
    (β : Fin n → K) (hsplit : f.map (Int.castRingHom K) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) (i : Fin n) :
    MvPolynomial.eval₂ (Int.castRingHom K) β (MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) =
      (vietaSignedCoeffs f n i : K) := by
  -- Evaluate `∏ (X + β i) = ∑ e_k X^(n-k)` at `-X` and compare the `X^(n - (i + 1))` coefficient.
  have h1 := congrArg (fun q : Polynomial K => q.comp (-Polynomial.X))
    (Multiset.prod_X_add_C_eq_sum_esymm (Multiset.ofList (List.ofFn β)))
  have hlhs : ((Multiset.ofList (List.ofFn β)).map fun r =>
      Polynomial.X + Polynomial.C r).prod.comp (-Polynomial.X) =
      Polynomial.C ((-1 : K) ^ n) * f.map (Int.castRingHom K) := by
    rw [hsplit, prod_multiset_ofList_map_eq_fin (List.ofFn β), Polynomial.prod_comp]
    have hlen : (List.ofFn β).length = n := List.length_ofFn
    have hcast := Fintype.prod_equiv (Fin.castOrderIso hlen).toEquiv
      (fun j : Fin (List.ofFn β).length =>
        (Polynomial.X + Polynomial.C ((List.ofFn β).get j)).comp (-Polynomial.X))
      (fun j : Fin n => Polynomial.C (-1 : K) * (Polynomial.X - Polynomial.C (β j)))
      (fun j => by
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
          List.get_eq_getElem, List.getElem_ofFn, map_neg, map_one, neg_one_mul]
        change -Polynomial.X + Polynomial.C (β (Fin.cast hlen j)) =
          -(Polynomial.X - Polynomial.C (β (Fin.cast hlen j)))
        ring)
    rw [hcast, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← map_pow]
  have hcard_ms : (Multiset.ofList (List.ofFn β)).card = n := by simp
  rw [hlhs, hcard_ms, Polynomial.sum_comp] at h1
  have hcoeff := congrArg (fun q : Polynomial K => q.coeff (n - (i.val + 1))) h1
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.finsetSum_coeff] at hcoeff
  have hC_neg_one_pow : ∀ m : ℕ, ((-1 : Polynomial K) ^ m) = Polynomial.C ((-1 : K) ^ m) := by
    intro m
    simp
  rw [Finset.sum_eq_single (i.val + 1)] at hcoeff
  · have hcomp_term : ((Polynomial.C ((Multiset.ofList (List.ofFn β)).esymm (i.val + 1)) *
        Polynomial.X ^ (n - (i.val + 1))).comp (-Polynomial.X)).coeff (n - (i.val + 1)) =
        (-1 : K) ^ (n - (i.val + 1)) * (Multiset.ofList (List.ofFn β)).esymm (i.val + 1) := by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        neg_eq_neg_one_mul (Polynomial.X : Polynomial K), mul_pow, hC_neg_one_pow,
        ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
        mul_comm]
    rw [hcomp_term] at hcoeff
    have hev_eq : MvPolynomial.eval₂ (Int.castRingHom K) β
        (MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) =
        (Multiset.ofList (List.ofFn β)).esymm (i.val + 1) := by
      have hcast : Int.castRingHom K = algebraMap ℤ K := rfl
      rw [hcast, ← MvPolynomial.aeval_def, MvPolynomial.aeval_esymm_eq_multiset_esymm]
      congr 1
      change ((List.finRange n : Multiset (Fin n)).map β) = Multiset.ofList (List.ofFn β)
      rw [Multiset.map_coe, List.ofFn_eq_map]
    dsimp only [vietaSignedCoeffs]
    rw [hev_eq, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hsign : (-1 : K) ^ (n - (i.val + 1)) * (-1 : K) ^ (n - (i.val + 1)) = 1 := by
      rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
    have hexp : (n - (i.val + 1)) + n = 2 * (n - (i.val + 1)) + (i.val + 1) := by
      have := i.isLt
      omega
    have hsign2 : (-1 : K) ^ (n - (i.val + 1)) * (-1 : K) ^ n = (-1 : K) ^ (i.val + 1) := by
      rw [← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    have hcoeff' : (-1 : K) ^ (n - (i.val + 1)) *
        (Multiset.ofList (List.ofFn β)).esymm (i.val + 1) =
        (-1 : K) ^ n * (f.coeff (n - (i.val + 1)) : K) := hcoeff.symm
    calc (Multiset.ofList (List.ofFn β)).esymm (i.val + 1)
        = ((-1 : K) ^ (n - (i.val + 1)) * (-1 : K) ^ (n - (i.val + 1))) *
            (Multiset.ofList (List.ofFn β)).esymm (i.val + 1) := by rw [hsign, one_mul]
      _ = (-1 : K) ^ (n - (i.val + 1)) *
            ((-1 : K) ^ (n - (i.val + 1)) *
              (Multiset.ofList (List.ofFn β)).esymm (i.val + 1)) := by ring
      _ = (-1 : K) ^ (n - (i.val + 1)) * ((-1 : K) ^ n * (f.coeff (n - (i.val + 1)) : K)) := by
          rw [hcoeff']
      _ = ((-1 : K) ^ (n - (i.val + 1)) * (-1 : K) ^ n) * (f.coeff (n - (i.val + 1)) : K) := by
          ring
      _ = (-1 : K) ^ (i.val + 1) * (f.coeff (n - (i.val + 1)) : K) := by rw [hsign2]
  · intro j hj hne
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      neg_eq_neg_one_mul (Polynomial.X : Polynomial K), mul_pow, hC_neg_one_pow,
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right, mul_zero]
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hile : i.val + 1 ≤ n := i.isLt
    omega
  · exact fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le i.isLt)) h

/-- Bundled Vieta evaluation of `permSignSum n 1` and `permSignSum n (-1)` at the roots `β` of
`f.map (Int.castRingHom K)`. -/
private structure VietaDeltaEval {K : Type v} [Field K] (f : Polynomial ℤ) {n : ℕ}
    (Ps Pp : MvPolynomial (Fin n) ℤ) (β : Fin n → K) : Prop where
  sum_eq : MvPolynomial.eval₂ (Int.castRingHom K) β (permSignSum n 1) +
      MvPolynomial.eval₂ (Int.castRingHom K) β (permSignSum n (-1)) =
      ((MvPolynomial.eval (vietaSignedCoeffs f n) Ps : ℤ) : K)
  prod_eq : MvPolynomial.eval₂ (Int.castRingHom K) β (permSignSum n 1) *
      MvPolynomial.eval₂ (Int.castRingHom K) β (permSignSum n (-1)) =
      ((MvPolynomial.eval (vietaSignedCoeffs f n) Pp : ℤ) : K)
  sub_eq_det : MvPolynomial.eval₂ (Int.castRingHom K) β (permSignSum n 1) -
      MvPolynomial.eval₂ (Int.castRingHom K) β (permSignSum n (-1)) =
      (Matrix.vandermonde β).det

private theorem vieta_delta_eval {K : Type v} [Field K] {f : Polynomial ℤ} {n : ℕ}
    {Ps Pp : MvPolynomial (Fin n) ℤ}
    (hPs : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) Ps =
      permSignSum n 1 + permSignSum n (-1))
    (hPp : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) Pp =
      permSignSum n 1 * permSignSum n (-1))
    (β : Fin n → K) (hsplit : f.map (Int.castRingHom K) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) :
    VietaDeltaEval f Ps Pp β := by
  have hcomp : ∀ Q : MvPolynomial (Fin n) ℤ,
      MvPolynomial.eval₂ (Int.castRingHom K) β
        (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) Q) =
      ((MvPolynomial.eval (vietaSignedCoeffs f n) Q : ℤ) : K) := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
      change MvPolynomial.eval₂ (Int.castRingHom K) β (MvPolynomial.C c) = (c : K)
      rw [MvPolynomial.eval₂_C]
      rfl
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, MvPolynomial.eval₂_add, map_add, Int.cast_add, ih₁, ih₂]
    | mul_X p₁ i ih =>
      rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_mul, map_mul, MvPolynomial.eval_X,
        Int.cast_mul, ih, vieta_eval_esymm_roots β hsplit i]
  refine ⟨?_, ?_, ?_⟩
  · rw [← MvPolynomial.eval₂_add, ← hPs, hcomp Ps]
  · rw [← MvPolynomial.eval₂_mul, ← hPp, hcomp Pp]
  · rw [← MvPolynomial.eval₂_sub, ← det_vandermonde_X_eq_permSignSum_sub n]
    change (MvPolynomial.eval₂Hom (Int.castRingHom K) β) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.vandermonde_apply]

private theorem discr_eq_sq_sub_four_mul_of_delta {f : Polynomial ℤ} (hf : f.Monic)
    {Ps Pp : MvPolynomial (Fin f.natDegree) ℤ}
    (hPs : MvPolynomial.aeval
      (fun i : Fin f.natDegree => MvPolynomial.esymm (Fin f.natDegree) ℤ (i.val + 1)) Ps =
      permSignSum f.natDegree 1 + permSignSum f.natDegree (-1))
    (hPp : MvPolynomial.aeval
      (fun i : Fin f.natDegree => MvPolynomial.esymm (Fin f.natDegree) ℤ (i.val + 1)) Pp =
      permSignSum f.natDegree 1 * permSignSum f.natDegree (-1)) :
    f.discr =
      (MvPolynomial.eval (vietaSignedCoeffs f f.natDegree) Ps) ^ 2 -
        4 * MvPolynomial.eval (vietaSignedCoeffs f f.natDegree) Pp := by
  let n := f.natDegree
  let K₁ := AlgebraicClosure ℚ
  have hf1_splits : (f.map (Int.castRingHom K₁)).Splits := IsAlgClosed.splits _
  obtain ⟨l₁, hl₁⟩ := Quotient.exists_rep (f.map (Int.castRingHom K₁)).roots
  have hl₁_len : l₁.length = n := by
    have := hf1_splits.natDegree_eq_card_roots
    rw [hf.natDegree_map (Int.castRingHom K₁), ← hl₁] at this
    exact this.symm
  let α₁ : Fin n → K₁ := fun i => l₁.get (Fin.cast hl₁_len.symm i)
  have hsplit₁ : f.map (Int.castRingHom K₁) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (α₁ i)) := by
    rw [hf1_splits.eq_prod_roots_of_monic (hf.map (Int.castRingHom K₁)), ← hl₁]
    change ((Multiset.ofList l₁).map fun a => Polynomial.X - Polynomial.C a).prod = _
    rw [prod_multiset_ofList_map_eq_fin l₁ (fun a => Polynomial.X - Polynomial.C a)]
    exact Fintype.prod_equiv (Fin.castOrderIso hl₁_len).toEquiv _ _ (fun i => by simp [α₁])
  have hdelta := vieta_delta_eval hPs hPp α₁ hsplit₁
  have hK₁ : (Int.castRingHom K₁) f.discr =
      (Int.castRingHom K₁)
        ((MvPolynomial.eval (vietaSignedCoeffs f n) Ps) ^ 2 -
          4 * MvPolynomial.eval (vietaSignedCoeffs f n) Pp) := by
    rw [← discr_map_of_monic (Int.castRingHom K₁) hf, hsplit₁,
      discr_eq_det_vandermonde_sq, ← hdelta.sub_eq_det]
    simp only [eq_intCast, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
    rw [← hdelta.sum_eq, ← hdelta.prod_eq]
    ring
  exact Int.cast_injective hK₁

private theorem exists_delta_esymm_polys (n : ℕ) :
    ∃ Ps Pp : MvPolynomial (Fin n) ℤ,
      MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) Ps =
        permSignSum n 1 + permSignSum n (-1) ∧
      MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) Pp =
        permSignSum n 1 * permSignSum n (-1) := by
  have hsym_sum : MvPolynomial.IsSymmetric (permSignSum n 1 + permSignSum n (-1)) := fun τ => by
    rw [map_add, rename_permSignSum_one, rename_permSignSum_neg_one]
    split_ifs <;> ring
  have hsym_prod : MvPolynomial.IsSymmetric (permSignSum n 1 * permSignSum n (-1)) := fun τ => by
    rw [map_mul, rename_permSignSum_one, rename_permSignSum_neg_one]
    split_ifs <;> ring
  obtain ⟨Ps, hPs⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) (R := ℤ) (n := n)
    (Fintype.card_fin n).le ⟨permSignSum n 1 + permSignSum n (-1), hsym_sum⟩
  obtain ⟨Pp, hPp⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) (R := ℤ) (n := n)
    (Fintype.card_fin n).le ⟨permSignSum n 1 * permSignSum n (-1), hsym_prod⟩
  refine ⟨Ps, Pp, ?_, ?_⟩
  · have := congrArg Subtype.val hPs
    rwa [MvPolynomial.esymmAlgHom_apply] at this
  · have := congrArg Subtype.val hPp
    rwa [MvPolynomial.esymmAlgHom_apply] at this

private theorem sign_sigmaCongrRight_finRotate (T : Finset (Polynomial (ZMod 2))) :
    Equiv.Perm.sign (Equiv.sigmaCongrRight fun g : T => finRotate g.val.natDegree) =
      ∏ g ∈ T, (-1 : ℤˣ) ^ (g.natDegree - 1) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h1 : (Equiv.sigmaCongrRight fun g : (∅ : Finset (Polynomial (ZMod 2))) =>
        finRotate g.val.natDegree) = 1 :=
      Equiv.ext fun ⟨⟨g, hg⟩, _⟩ => absurd hg (Finset.notMem_empty g)
    rw [h1, map_one, Finset.prod_empty]
  | @insert a T haT ih =>
    let eSplit : (Σ g : (insert a T : Finset _), Fin g.val.natDegree) ≃
        Fin a.natDegree ⊕ (Σ g : T, Fin g.val.natDegree) :=
      { toFun := fun ⟨⟨g, hg⟩, i⟩ =>
          if hga : g = a then Sum.inl (Fin.cast (congrArg Polynomial.natDegree hga) i)
          else Sum.inr ⟨⟨g, (Finset.mem_insert.mp hg).resolve_left hga⟩, i⟩
        invFun := fun s => match s with
          | Sum.inl i => ⟨⟨a, Finset.mem_insert_self a T⟩, i⟩
          | Sum.inr ⟨⟨g, hg⟩, i⟩ => ⟨⟨g, Finset.mem_insert_of_mem hg⟩, i⟩
        left_inv := fun ⟨⟨g, hg⟩, i⟩ => by
          dsimp only
          split_ifs with hga
          · subst hga
            rfl
          · rfl
        right_inv := fun s => by
          cases s with
          | inl i => simp
          | inr x =>
            rcases x with ⟨⟨g, hg⟩, i⟩
            have hne : g ≠ a := fun h => haT (h ▸ hg)
            simp [hne] }
    let pSum : Equiv.Perm (Fin a.natDegree ⊕ (Σ g : T, Fin g.val.natDegree)) :=
      Equiv.Perm.sumCongr (finRotate a.natDegree)
        (Equiv.sigmaCongrRight fun g : T => finRotate g.val.natDegree)
    have hconj_ins : Equiv.permCongr eSplit
        (Equiv.sigmaCongrRight fun g : (insert a T : Finset _) =>
          finRotate g.val.natDegree) = pSum := by
      ext s
      cases s with
      | inl i => simp [eSplit, pSum]
      | inr x =>
        rcases x with ⟨⟨g, hg⟩, i⟩
        have hne : g ≠ a := fun h => haT (h ▸ hg)
        simp [eSplit, pSum, hne]
    rw [← Equiv.Perm.sign_permCongr eSplit, hconj_ins]
    dsimp only [pSum]
    rw [Equiv.Perm.sign_sumCongr, sign_finRotate, ih, Finset.prod_insert haT]

private theorem distinct_monic_irred_roots_ne {g₁ g₂ : Polynomial (ZMod 2)}
    (hm₁ : g₁.Monic) (hi₁ : Irreducible g₁) (hm₂ : g₂.Monic) (hi₂ : Irreducible g₂)
    (hne : g₁ ≠ g₂) {x : AlgebraicClosure (ZMod 2)}
    (hr₁ : (g₁.map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))).eval x = 0)
    (hr₂ : (g₂.map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))).eval x = 0) : False := by
  obtain ⟨u, v, huv⟩ := isCoprime_of_monic_irreducible_ne hm₁ hi₁ hm₂ hi₂ hne
  have h1 := congrArg (fun q : Polynomial (ZMod 2) =>
    (q.map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))).eval x) huv
  simp [Polynomial.map_add, Polynomial.map_mul, hr₁, hr₂] at h1

/-- Bundled root factorization and Frobenius permutation data in `AlgebraicClosure (ZMod 2)` for a
monic integer polynomial whose reduction modulo `2` is squarefree. -/
private structure ZMod2FrobRoots (f : Polynomial ℤ)
    (β₂ : Fin f.natDegree → AlgebraicClosure (ZMod 2))
    (τ : Equiv.Perm (Fin f.natDegree)) : Prop where
  map_eq_prod : f.map (Int.castRingHom (AlgebraicClosure (ZMod 2))) =
    ∏ k : Fin f.natDegree, (Polynomial.X - Polynomial.C (β₂ k))
  injective : Function.Injective β₂
  sq_eq_perm : ∀ k : Fin f.natDegree, (β₂ k) ^ 2 = β₂ (τ k)
  sign_eq : Equiv.Perm.sign τ =
    (-1 : ℤˣ) ^ (f.natDegree - monicIrredFactorCount (ZMod 2) (f.map (Int.castRingHom (ZMod 2))))
  factorCount_le : monicIrredFactorCount (ZMod 2) (f.map (Int.castRingHom (ZMod 2))) ≤ f.natDegree

private theorem squarefree_zmod2_frobenius_roots {f : Polynomial ℤ} (hf : f.Monic)
    (hsq : Squarefree (f.map (Int.castRingHom (ZMod 2)))) :
    ∃ (β₂ : Fin f.natDegree → AlgebraicClosure (ZMod 2)) (τ : Equiv.Perm (Fin f.natDegree)),
      ZMod2FrobRoots f β₂ τ := by
  classical
  set K₂ := AlgebraicClosure (ZMod 2)
  set f2 : Polynomial (ZMod 2) := f.map (Int.castRingHom (ZMod 2))
  set n := f.natDegree
  have hf2_mon : f2.Monic := hf.map (Int.castRingHom (ZMod 2))
  have hf2_deg : f2.natDegree = n := hf.natDegree_map (Int.castRingHom (ZMod 2))
  have hspec := squarefree_eq_prod_monicIrredFactors (ZMod 2) hf2_mon hsq
  set S : Finset (Polynomial (ZMod 2)) := monicIrredFactorSet (ZMod 2) f2
  -- Step 1: pick a cyclic `2`-Frobenius root orbit for each irreducible factor `g ∈ S`.
  have hS_roots : ∀ g : S, ∃ α : K₂, IsFrobRootOrbit (ZMod 2) g.val α := fun g =>
    irred_frobenius_roots_in_algClosure (ZMod 2)
      (hspec.monic_of_mem g.val g.property) (hspec.irreducible_of_mem g.val g.property)
  choose αg horb using hS_roots
  -- Step 2: assemble all orbits over the disjoint union `Idx = Σ g : S, Fin g.val.natDegree`.
  let Idx := Σ g : S, Fin g.val.natDegree
  have hdeg_f2 : ∑ g ∈ S, g.natDegree = n := by
    rw [← hf2_deg, hspec.eq_prod, Polynomial.natDegree_prod_of_monic _ _ hspec.monic_of_mem]
  have hIdx_card : Fintype.card Idx = n := by
    dsimp only [Idx]
    rw [Fintype.card_sigma, ← hdeg_f2]
    simpa only [Fintype.card_fin] using Finset.sum_coe_sort S (fun g => g.natDegree)
  let eIdx : Idx ≃ Fin n := Fintype.equivFinOfCardEq hIdx_card
  let β₂ : Fin n → K₂ := fun k => (αg (eIdx.symm k).fst) ^ (2 ^ (eIdx.symm k).snd.val)
  let τIdx : Equiv.Perm Idx := Equiv.sigmaCongrRight fun g => finRotate g.val.natDegree
  let τ : Equiv.Perm (Fin n) := eIdx.symm.trans (τIdx.trans eIdx)
  refine ⟨β₂, τ, ?_, ?_, ?_, ?_, ?_⟩
  · -- Linear factorization over `K₂`.
    have hhom : Int.castRingHom K₂ =
        (algebraMap (ZMod 2) K₂).comp (Int.castRingHom (ZMod 2)) := RingHom.ext_int _ _
    rw [hhom, ← Polynomial.map_map]
    change f2.map (algebraMap (ZMod 2) K₂) = _
    rw [hspec.eq_prod, Polynomial.map_prod]
    symm
    have heq1 : (∏ k : Fin n, (Polynomial.X - Polynomial.C (β₂ k))) =
        ∏ x : Idx, (Polynomial.X - Polynomial.C ((αg x.fst) ^ (2 ^ x.snd.val))) :=
      (Fintype.prod_equiv eIdx _ _ (fun x => by
        dsimp only [β₂]
        rw [Equiv.symm_apply_apply])).symm
    rw [heq1, Fintype.prod_sigma,
      ← Finset.prod_coe_sort S (fun g => g.map (algebraMap (ZMod 2) K₂))]
    exact Finset.prod_congr rfl fun g _ => by
      simpa [ZMod.card] using (horb g).map_eq_prod.symm
  · -- Injectivity: roots within an orbit are distinct, and distinct irreducibles share no roots.
    intro k₁ k₂ hk
    by_contra hne
    have hne_idx : eIdx.symm k₁ ≠ eIdx.symm k₂ := fun h => hne (eIdx.symm.injective h)
    generalize hp₁ : eIdx.symm k₁ = p₁
    generalize hp₂ : eIdx.symm k₂ = p₂
    rw [hp₁, hp₂] at hne_idx
    have hk' : (αg p₁.fst) ^ (2 ^ p₁.snd.val) = (αg p₂.fst) ^ (2 ^ p₂.snd.val) := by
      dsimp only [β₂] at hk
      rwa [hp₁, hp₂] at hk
    rcases p₁ with ⟨g₁, i₁⟩
    rcases p₂ with ⟨g₂, i₂⟩
    dsimp only at hk'
    rcases eq_or_ne g₁ g₂ with rfl | hfst
    · have hinj₁ := (horb g₁).orbit_injective
      simp only [ZMod.card] at hinj₁
      exact hne_idx (congrArg (Sigma.mk g₁) (hinj₁ hk'))
    · refine distinct_monic_irred_roots_ne (hspec.monic_of_mem g₁.val g₁.property)
        (hspec.irreducible_of_mem g₁.val g₁.property) (hspec.monic_of_mem g₂.val g₂.property)
        (hspec.irreducible_of_mem g₂.val g₂.property) (fun h => hfst (Subtype.ext h))
        (x := αg g₁ ^ (2 ^ i₁.val)) ?_ ?_
      · have hfac₁ := (horb g₁).map_eq_prod
        simp only [ZMod.card] at hfac₁
        rw [hfac₁, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i₁) (by simp)
      · have hfac₂ := (horb g₂).map_eq_prod
        simp only [ZMod.card] at hfac₂
        rw [hk', hfac₂, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i₂) (by simp)
  · -- Squaring acts by `τ`.
    intro k
    have hτk : eIdx.symm (τ k) = τIdx (eIdx.symm k) := by
      simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply]
    change (αg (eIdx.symm k).fst ^ 2 ^ (eIdx.symm k).snd.val) ^ 2 =
      αg (eIdx.symm (τ k)).fst ^ 2 ^ (eIdx.symm (τ k)).snd.val
    rw [hτk]
    rcases eIdx.symm k with ⟨g, i⟩
    change (αg g ^ 2 ^ i.val) ^ 2 = αg g ^ 2 ^ (finRotate g.val.natDegree i).val
    simpa only [ZMod.card] using (horb g).pow_card_eq_rotate i
  · -- Sign of `τ` equals `(-1) ^ (deg f - r)`.
    have hconj : Equiv.Perm.sign τ = Equiv.Perm.sign τIdx :=
      Equiv.Perm.sign_permCongr eIdx τIdx
    rw [hconj, sign_sigmaCongrRight_finRotate S, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [sum_natDegree_sub_one_eq_sub_card hspec.one_le_natDegree_of_mem, hdeg_f2,
      hspec.count_eq_card]
  · -- Bound `r ≤ deg f`.
    rw [hspec.count_eq_card]
    change S.card ≤ n
    rw [← hdeg_f2]
    exact card_le_sum_natDegree hspec.one_le_natDegree_of_mem

private theorem eval₂_sq_eq_eval₂_rename_char2 {n : ℕ}
    (β₂ : Fin n → AlgebraicClosure (ZMod 2)) (τ : Equiv.Perm (Fin n))
    (hβ₂_sq : ∀ k : Fin n, (β₂ k) ^ 2 = β₂ (τ k)) (Q : MvPolynomial (Fin n) ℤ) :
    (MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure (ZMod 2))) β₂ Q) ^ 2 =
      MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure (ZMod 2))) β₂
        (MvPolynomial.rename τ Q) := by
  let K₂ := AlgebraicClosure (ZMod 2)
  have hchar2 : CharP K₂ 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K₂).injective 2
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval₂_C, MvPolynomial.rename_C]
    have hhom : Int.castRingHom K₂ =
        (algebraMap (ZMod 2) K₂).comp (Int.castRingHom (ZMod 2)) := RingHom.ext_int _ _
    rw [hhom, RingHom.comp_apply, ← map_pow]
    congr 1
    simp
  | add p₁ p₂ ih₁ ih₂ =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [MvPolynomial.eval₂_add, map_add, MvPolynomial.eval₂_add,
      add_pow_char (R := K₂) (p := 2), ih₁, ih₂]
  | mul_X p₁ i ih =>
    rw [MvPolynomial.eval₂_mul, map_mul, MvPolynomial.eval₂_mul, mul_pow, ih,
      MvPolynomial.eval₂_X, MvPolynomial.rename_X, MvPolynomial.eval₂_X, hβ₂_sq i]

private theorem intCast_eq_zero_iff_even_of_charTwo {K : Type*} [Field K] [CharP K 2] (a : ℤ) :
    a % 2 = 0 ↔ (a : K) = 0 := by
  have h2K : (2 : K) = 0 := (CharP.cast_eq_zero_iff K 2 2).mpr dvd_rfl
  rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨fun _ => ?_, fun _ => by omega⟩
    rw [hk]
    push_cast
    rw [← two_mul, h2K, zero_mul]
  · refine ⟨fun h => by omega, fun h => ?_⟩
    rw [hk] at h
    push_cast at h
    rw [h2K, zero_mul, zero_add] at h
    exact absurd h one_ne_zero

/-- L. Carlitz's (1953) characteristic-`2` Stickelberger `mod 8` discriminant parity theorem:
for any monic `f ∈ ℤ[X]` whose reduction `f̄ ∈ (ZMod 2)[X]` is squarefree,
`f.discr` is odd (`∈ {1, 5} mod 8`) and `r % 2 = deg f % 2 ↔ f.discr % 8 = 1`. -/
theorem carlitz_stickelberger_mod_eight {f : Polynomial ℤ} (hf : f.Monic)
    (hsq : Squarefree (f.map (Int.castRingHom (ZMod 2)))) :
    Odd f.discr ∧
    f.discr % 8 ∈ ({1, 5} : Set ℤ) ∧
    ((monicIrredFactorCount (ZMod 2) (f.map (Int.castRingHom (ZMod 2))) % 2 =
        f.natDegree % 2) ↔ f.discr % 8 = 1) := by
  classical
  set n := f.natDegree
  set f2 : Polynomial (ZMod 2) := f.map (Int.castRingHom (ZMod 2))
  -- Step 1: express `f.discr = s ^ 2 - 4 * p` via symmetric polynomials in the Vandermonde halves.
  obtain ⟨Ps, Pp, hPs_val, hPp_val⟩ := exists_delta_esymm_polys n
  let s : ℤ := MvPolynomial.eval (vietaSignedCoeffs f n) Ps
  let p : ℤ := MvPolynomial.eval (vietaSignedCoeffs f n) Pp
  have hdisc_eq : f.discr = s ^ 2 - 4 * p := discr_eq_sq_sub_four_mul_of_delta hf hPs_val hPp_val
  -- Step 2: lift roots to `K₂ = AlgebraicClosure (ZMod 2)` with Frobenius permutation `τ`.
  let K₂ := AlgebraicClosure (ZMod 2)
  obtain ⟨β₂, τ, hfrob⟩ := squarefree_zmod2_frobenius_roots hf hsq
  have hdelta₂ := vieta_delta_eval hPs_val hPp_val β₂ hfrob.map_eq_prod
  set bpos : K₂ := MvPolynomial.eval₂ (Int.castRingHom K₂) β₂ (permSignSum n 1)
  set bneg : K₂ := MvPolynomial.eval₂ (Int.castRingHom K₂) β₂ (permSignSum n (-1))
  have hchar2 : CharP K₂ 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K₂).injective 2
  have h2K₂ : (2 : K₂) = 0 := (CharP.cast_eq_zero_iff K₂ 2 2).mpr dvd_rfl
  -- Step 3: squarefreeness in `K₂` makes the Vandermonde determinant nonzero, hence `s` is odd
  -- and `f.discr ≡ 1 - 4 * p (mod 8)`.
  have hs_K₂_ne : (s : K₂) ≠ 0 := by
    have hsub_add : bpos - bneg = bpos + bneg := by
      have h0 : bneg + bneg = 0 := by rw [← two_mul, h2K₂, zero_mul]
      linear_combination -h0
    rw [← hdelta₂.sum_eq, ← hsub_add, hdelta₂.sub_eq_det, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun h => (ne_of_gt (Finset.mem_Ioi.mp hj)) (hfrob.injective h)
  have hs_odd : Odd s := by
    have hne0 : s % 2 ≠ 0 := fun h =>
      hs_K₂_ne ((intCast_eq_zero_iff_even_of_charTwo (K := K₂) s).mp h)
    exact Int.odd_iff.mpr (by omega)
  have hs_sq_mod8 : s ^ 2 % 8 = 1 := odd_int_sq_mod_eight (Int.odd_iff.mp hs_odd)
  have hdisc_mod8_cases : f.discr % 8 = if p % 2 = 0 then 1 else 5 := by
    rw [hdisc_eq]
    omega
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hs_odd
    refine ⟨2 * k ^ 2 + 2 * k - 2 * p, ?_⟩
    rw [hdisc_eq, hk]
    ring
  · rw [hdisc_mod8_cases]
    split_ifs <;> simp
  · -- Step 4: in `K₂`, `p = bpos ^ 2 + bpos`, which vanishes iff `τ` is an even permutation.
    have hs_K₂_one : (s : K₂) = 1 := by
      obtain ⟨k, hk⟩ := hs_odd
      rw [hk]
      push_cast
      rw [h2K₂, zero_mul, zero_add]
    have hp_K₂_eq : (p : K₂) = bpos ^ 2 + bpos := by
      have hbneg_eq : bneg = bpos + 1 := by
        have h0 : bpos + bpos = 0 := by rw [← two_mul, h2K₂, zero_mul]
        linear_combination hdelta₂.sum_eq - h0 + hs_K₂_one
      rw [← hdelta₂.prod_eq]
      change bpos * bneg = bpos ^ 2 + bpos
      rw [hbneg_eq]
      ring
    have hbpos_sq : bpos ^ 2 = if Equiv.Perm.sign τ = 1 then bpos else bneg := by
      dsimp only [bpos, bneg]
      rw [eval₂_sq_eq_eval₂_rename_char2 β₂ τ hfrob.sq_eq_perm, rename_permSignSum_one τ]
      split_ifs <;> rfl
    have hzero_iff : (p : K₂) = 0 ↔ Equiv.Perm.sign τ = 1 := by
      rw [hp_K₂_eq, hbpos_sq]
      split_ifs with hτ
      · have h0 : bpos + bpos = 0 := by rw [← two_mul, h2K₂, zero_mul]
        simp [h0, hτ]
      · have h1 : bneg + bpos = 1 := by rw [add_comm, hdelta₂.sum_eq, hs_K₂_one]
        simp [h1, hτ]
    have hmod8_iff : (if p % 2 = 0 then (1 : ℤ) else 5) = 1 ↔ p % 2 = 0 := by
      split_ifs with h <;> simp [h]
    rw [hdisc_mod8_cases, hmod8_iff, intCast_eq_zero_iff_even_of_charTwo (K := K₂), hzero_iff,
      hfrob.sign_eq, neg_one_pow_sub_eq_one_iff (by decide : (-1 : ℤˣ) ≠ 1) hfrob.factorCount_le]

/-! ### 3. Swan's binary trinomial parity and `8 ∣ n` reducibility theorems -/

/-- R. G. Swan's (1962) complete 4-case squarefree and irreducible-factor-parity classification for
binary trinomials `X ^ n + X ^ k + 1 ∈ (ZMod 2)[X]`. -/
theorem swan_zmod_two_trinomial_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (Squarefree ((Polynomial.X : Polynomial (ZMod 2)) ^ n + Polynomial.X ^ k + 1) ↔
      ¬ (n % 2 = 0 ∧ k % 2 = 0)) ∧
    (¬ (n % 2 = 0 ∧ k % 2 = 0) →
      (monicIrredFactorCount (ZMod 2)
          ((Polynomial.X : Polynomial (ZMod 2)) ^ n + Polynomial.X ^ k + 1) % 2 = 0 ↔
        swanSquarefreeEvenFactors n k = true)) := by
  refine ⟨swan_trinomial_squarefree_iff hk hkn, fun hnot => ?_⟩
  set fZ : Polynomial ℤ := Polynomial.X ^ n + Polynomial.C 1 * Polynomial.X ^ k + Polynomial.C 1
  have hmap : fZ.map (Int.castRingHom (ZMod 2)) =
      (Polynomial.X : Polynomial (ZMod 2)) ^ n + Polynomial.X ^ k + 1 := by simp [fZ]
  have hfZ_mon : fZ.Monic := trinomial_monic hkn (1 : ℤ) 1
  have hfZ_deg : fZ.natDegree = n := trinomial_natDegree hkn (1 : ℤ) 1
  have hcar_all := carlitz_stickelberger_mod_eight hfZ_mon
    (hmap ▸ (swan_trinomial_squarefree_iff hk hkn).mpr hnot)
  have hcar := hcar_all.right.right
  rw [hmap, hfZ_deg] at hcar
  unfold swanSquarefreeEvenFactors
  by_cases hn2 : n % 2 = 0
  · rw [ite_eq_left hn2]
    have hcar' : monicIrredFactorCount (ZMod 2)
        ((Polynomial.X : Polynomial (ZMod 2)) ^ n + Polynomial.X ^ k + 1) % 2 = 0 ↔
        fZ.discr % 8 = 1 := by simpa [hn2] using hcar
    rw [hcar']
    exact swan_trinomial_even_n_mod8 hkn hn2 (by omega)
  · rw [ite_eq_right hn2]
    have hn1 : n % 2 = 1 := by omega
    have hcar' : monicIrredFactorCount (ZMod 2)
        ((Polynomial.X : Polynomial (ZMod 2)) ^ n + Polynomial.X ^ k + 1) % 2 = 0 ↔
        fZ.discr % 8 = 5 := by
      have hmem := hcar_all.right.left
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      have h1 : monicIrredFactorCount (ZMod 2)
          ((Polynomial.X : Polynomial (ZMod 2)) ^ n + Polynomial.X ^ k + 1) % 2 = 1 ↔
          fZ.discr % 8 = 1 := by simpa [hn1] using hcar
      rcases hmem with h1' | h5'
      · simp [h1', h1.mpr h1']
      · have hne1 : fZ.discr % 8 ≠ 1 := by omega
        have hne_odd : monicIrredFactorCount (ZMod 2)
            ((Polynomial.X : Polynomial (ZMod 2)) ^ n + Polynomial.X ^ k + 1) % 2 ≠ 1 :=
          fun h => hne1 (h1.mp h)
        simp [h5']
        omega
    rw [hcar']
    exact swan_trinomial_odd_n_mod8 hk hkn hn1

/-- Swan's (1962) `8 ∣ n` binary-trinomial reducibility theorem: whenever `8 ∣ n` and `1 ≤ k < n`,
`X ^ n + X ^ k + 1` is reducible over `ZMod 2`. -/
theorem swan_not_irreducible_trinomial_of_eight_dvd {n k : ℕ} (h8 : 8 ∣ n)
    (hk : 1 ≤ k) (hkn : k < n) :
    ¬ Irreducible ((Polynomial.X : Polynomial (ZMod 2)) ^ n + Polynomial.X ^ k + 1) := by
  intro hirr
  set f : Polynomial (ZMod 2) := Polynomial.X ^ n + Polynomial.X ^ k + 1
  have hsq : Squarefree f := hirr.squarefree
  have hswan := swan_zmod_two_trinomial_iff hk hkn
  have hnot : ¬ (n % 2 = 0 ∧ k % 2 = 0) := hswan.left.mp hsq
  have heven_cnt : monicIrredFactorCount (ZMod 2) f % 2 = 0 := by
    rw [hswan.right hnot]
    obtain ⟨m, rfl⟩ := h8
    unfold swanSquarefreeEvenFactors
    have hm_even : (8 * m) % 2 = 0 := by omega
    have hne2k : 8 * m ≠ 2 * k := by
      intro h2k
      have hk_even : k % 2 = 0 := by omega
      exact hnot ⟨hm_even, hk_even⟩
    rw [ite_eq_left hm_even, ite_eq_right hne2k, decide_eq_true_iff]
    left
    have h8mk : 8 * m * k = 2 * (4 * (m * k)) := by ring
    have hhalf : 8 * m * k / 2 = 4 * (m * k) := by
      rw [h8mk, Nat.mul_div_cancel_left _ (by decide)]
    rw [hhalf]
    omega
  have hcnt1 := monicIrredFactorCount_of_irreducible (ZMod 2) hirr
  rw [hcnt1] at heven_cnt
  omega

end Cslib.FieldTheory.OreStickelberger
