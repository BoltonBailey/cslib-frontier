/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.ImplicitRootClosure
import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.ParameterizedRootPoly
import CslibFrontier.Computability.Circuit.Arithmetic.FormulaInterpolation
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.MvPolynomial.Units
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.Tactic.Ring

/-!
# Positive-Characteristic Constant-Depth Closure Under Factorization

This module establishes positive-characteristic closure under multivariate polynomial factorization
over algebraically closed extensions inside `namespace Cslib.Circuits.Arithmetic`, proved under
standard Lean axioms. For any field `F` of prime characteristic `p` (finite, imperfect, or
infinite) and any algebraically closed extension `L` of `F`:

1. If `g ∈ F[X_1, ..., X_n]` is an irreducible factor of `f` (`deg(f) ≤ d`) of exact multiplicity
   `p ^ ℓ * e` (`Nat.Coprime p e`, `f = g ^ (p ^ ℓ * e) * q`, `¬ g ∣ q`), then `g ^ (p ^ ℓ)` is
   computed over `L` by:
   * an unbounded-fan-in `SPFormula` of product-depth `≤ F_in.productDepth + 5` and node count
     `≤ charPFormulaCost d * F_in.nodeCount`,
   * an unbounded-fan-in `SPCircuit` of product-depth `≤ C_in.productDepth + 5`, depth
     `≤ C_in.depth + 23`, and wire size `≤ (d + n + 6) ^ 36 * C_in.wireSize`, and
   * a binary arithmetic `Formula` of node count `≤ 5 * charPFormulaCost d * F_in.nodeCount` (no
     depth bound is claimed for binary `Formula`).
2. For an arbitrary divisor `g ∣ f` (`f ≠ 0`, `deg(f) ≤ d`), there exists `ℓ ≤ Nat.log p d` such
   that `g ^ (p ^ ℓ)` is computed over `L` by an `SPCircuit` of product-depth
   `≤ C_in.productDepth + 7`, depth `≤ C_in.depth + 26`, and wire size
   `≤ charPCircuitCost d n * C_in.wireSize`.

The proof combines Frobenius descent via `MvPolynomial.expand` (eliminating any perfection
assumption on `F`), Furstenberg's diagonal power-series root representation in positive
characteristic (`exists_spFormula_implicit_root_charP` and
`exists_spCircuit_implicit_root_charP`), generic extension preprocessing
(`exists_valid_preproc_infinite_ext`), and the Frobenius identity
`(ψ + α) ^ (p ^ ℓ) = ψ ^ (p ^ ℓ) + α ^ (p ^ ℓ)`.

### Scope note

This module provides positive-characteristic closure milestones for #14351; `charPFormulaCost d =
(d + 5) ^ 30` and `charPCircuitCost d n = (d + n + 6) ^ 40` are original unoptimized explicit
polynomial bounds sufficient to establish polynomial-size constant-depth closure. The references
[BhattacharjeeEtAl2025], [ChouKumarSolomon2019], and [Furstenberg1967] are cited as background
literature only; internal theorem and page locators were not verified against the primary texts.

## Main definitions

* `Cslib.Circuits.Arithmetic.charPFormulaCost`: polynomial size factor for
  positive-characteristic formula factor closure.
* `Cslib.Circuits.Arithmetic.charPCircuitCost`: polynomial wire-size factor for
  positive-characteristic constant-depth circuit factor closure.

## Main results

* `Cslib.Circuits.Arithmetic.exists_spFormula_pow_charP_of_irreducible_dvd`,
  `Cslib.Circuits.Arithmetic.exists_spCircuit_pow_charP_of_irreducible_dvd`,
  `Cslib.Circuits.Arithmetic.exists_arithFormula_pow_charP_of_irreducible_dvd`:
  positive-characteristic closure for irreducible factors over an arbitrary field `F` of prime
  characteristic `p` via an algebraically closed extension `L` (in particular, taking `F = L`
  covers any algebraically closed field directly).
* `Cslib.Circuits.Arithmetic.exists_spCircuit_pow_charP_of_dvd_log`: positive-characteristic
  `SPCircuit` closure for arbitrary divisors `g ∣ f` up to a `p ^ ℓ`-th power with
  `ℓ ≤ Nat.log p d`.

## References

* [S. Bhattacharjee, M. Kumar, S. S. Rai, V. Ramanathan, R. Saptharishi, and S. Saraf, *Closure
  under factorization from a result of Furstenberg*][BhattacharjeeEtAl2025] (unrefereed preprint).
* [C.-N. Chou, M. Kumar, and N. Solomon, *Closure results for polynomial
  factorization*][ChouKumarSolomon2019].
* [H. Furstenberg, *Algebraic functions over finite fields*][Furstenberg1967].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.RingTheory.PowerSeries Cslib.Circuits
open Cslib.ForMathlib.MvPolynomial (isUnit_iff_totalDegree_eq_zero_of_ne_zero
  totalDegree_pow_of_noZeroDivisors)

/-! ### Positive-characteristic constant-depth factor closure -/

section CharPClosure

/-- Polynomial node-count factor for positive-characteristic formula factor closure. -/
@[expose] def charPFormulaCost (d : ℕ) : ℕ :=
  (d + 5) ^ 30

/-- Polynomial wire-size factor for positive-characteristic constant-depth circuit factor
closure. -/
@[expose] def charPCircuitCost (d n : ℕ) : ℕ :=
  (d + n + 6) ^ 40

private lemma pow_scale_le {M b c a k : ℕ} (hM : b ≤ M) (hc : c ≤ b ^ k) :
    c * M ^ a ≤ M ^ (a + k) :=
  (Nat.mul_le_mul_right (M ^ a) (hc.trans (Nat.pow_le_pow_left hM k))).trans_eq
    (by rw [← pow_add, add_comm])

/-- Frobenius descent over any prime-characteristic field `F` into an algebraically closed field
`L`: repeatedly extracting `p`-th variable powers via `MvPolynomial.expand p` and shifting the
embedding by `(frobenius L p)⁻¹` reduces any irreducible factor `g` to one with a nonzero partial
derivative while preserving `map ι f` and `map ι (g ^ (p ^ ℓ))`. -/
private theorem exists_charP_separable_irreducible_lift {F L : Type*} [Field F] {p : ℕ}
    [CharP F p] [Fact p.Prime] [Field L] [IsAlgClosed L] {n d : ℕ}
    {ℓ e : ℕ} (ι : F →+* L) {f g q : MvPolynomial (Fin n) F}
    (hd : f.totalDegree ≤ d) (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q)
    (hf_eq : f = g ^ (p ^ ℓ * e) * q) :
    ∃ (ι' : F →+* L) (ℓ' : ℕ) (f' g' q' : MvPolynomial (Fin n) F),
      f'.totalDegree ≤ d ∧ Irreducible g' ∧ ¬ g' ∣ q' ∧ f' = g' ^ (p ^ ℓ' * e) * q' ∧
      (∃ i₀ : Fin n, MvPolynomial.pderiv i₀ g' ≠ 0) ∧
      MvPolynomial.map ι' f' = MvPolynomial.map ι f ∧
      MvPolynomial.map ι' (g' ^ (p ^ ℓ')) = MvPolynomial.map ι (g ^ (p ^ ℓ)) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have _ : ExpChar F p := ExpChar.prime hp_prime
  generalize hk : g.totalDegree = k
  induction k using Nat.strong_induction_on generalizing ℓ ι f g q with
  | ind k ih =>
    by_cases hpd : ∃ i₀ : Fin n, MvPolynomial.pderiv i₀ g ≠ 0
    · exact ⟨ι, ℓ, f, g, q, hd, hg_irr, hndvd, hf_eq, hpd, rfl, rfl⟩
    · simp only [not_exists, not_not] at hpd
      have _ : CharP L p := charP_of_injective_ringHom ι.injective p
      have _ : ExpChar L p := ExpChar.prime hp_prime
      have _ : PerfectRing L p := IsAlgClosed.perfectRing L p
      obtain ⟨g₁, hexp⟩ := exists_expand_of_forall_pderiv_eq_zero hpd
      have hg₁_irr : Irreducible g₁ :=
        MvPolynomial.of_irreducible_expand (Fin n) hp_prime.ne_zero (hexp.symm ▸ hg_irr)
      have hg₁_lt : g₁.totalDegree < k := by
        have hpos : 1 ≤ g.totalDegree := Nat.pos_of_ne_zero <|
          (isUnit_iff_totalDegree_eq_zero_of_ne_zero hg_irr.ne_zero).not.mp hg_irr.not_isUnit
        have hdeg : g.totalDegree = p * g₁.totalDegree := by
          rw [← hexp, MvPolynomial.totalDegree_expand, mul_comm]
        rw [← hk, hdeg]
        exact lt_mul_of_one_lt_left
          (Nat.pos_of_ne_zero fun h0 => by
            rw [h0, mul_zero] at hdeg
            omega) hp_prime.one_lt
      let ι₁ : F →+* L := (frobeniusEquiv L p).symm.toRingHom.comp ι
      have hι₁ : ι₁.comp (frobenius F p) = ι := RingHom.ext fun c => by
        change (frobeniusEquiv L p).symm (ι (frobenius F p c)) = ι c
        rw [frobenius_def, map_pow, ← frobenius_def]
        exact (frobeniusEquiv L p).symm_apply_apply (ι c)
      let f₁ := MvPolynomial.map (frobenius F p) f
      let q₁ := MvPolynomial.map (frobenius F p) q
      have hndvd₁ : ¬ g₁ ∣ q₁ := fun ⟨u, hu⟩ =>
        hndvd ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr).dvd_of_dvd_pow
          ⟨MvPolynomial.expand p u, by
            rw [← MvPolynomial.map_frobenius_expand (f := q) p, ← hexp, ← map_mul, ← hu]
            exact MvPolynomial.map_expand p (frobenius F p) q⟩)
      have hf₁_eq : f₁ = g₁ ^ (p ^ (ℓ + 1) * e) * q₁ := by
        dsimp only [f₁, q₁]
        rw [hf_eq, map_mul, map_pow, ← hexp, MvPolynomial.map_frobenius_expand p,
          ← pow_mul, pow_succ', mul_assoc]
      have hf₁_deg : f₁.totalDegree ≤ d := by
        simpa only [f₁, MvPolynomial.totalDegree,
          MvPolynomial.support_map_of_injective f (frobenius_inj F p)] using hd
      obtain ⟨ι', ℓ', f', g', q', hd', hirr', hndvd', hfeq', hpd', hmf', hmg'⟩ :=
        ih g₁.totalDegree hg₁_lt ι₁ hf₁_deg hg₁_irr hndvd₁ hf₁_eq rfl
      refine ⟨ι', ℓ', f', g', q', hd', hirr', hndvd', hfeq', hpd',
        hmf'.trans (by rw [MvPolynomial.map_map, hι₁]), hmg'.trans ?_⟩
      rw [pow_succ', pow_mul, ← MvPolynomial.map_frobenius_expand (f := g₁) p, hexp, map_pow,
        MvPolynomial.map_map, hι₁, ← map_pow]

private theorem truncTotal_charP_pow_recovery {L : Type*} [Field L] {p : ℕ}
    [CharP L p] [Fact p.Prime] [IsAlgClosed L] {n d m ℓ : ℕ} {g_L : MvPolynomial (Fin n) L}
    (hpow_deg : p ^ ℓ * m ≤ d) (hgL_deg : g_L.totalDegree = m)
    {a b : Fin n → L} {c_m : L} (hc_m : c_m ≠ 0)
    (hPg_mon : (lastVariableEquiv L n (C c_m⁻¹ * preprocPoly a b g_L)).Monic)
    (hspec_sep : (specZeroPoly (C c_m⁻¹ * preprocPoly a b g_L)).Separable)
    (hZ_card : #(@Multiset.toFinset L (Classical.decEq L)
      (specZeroPoly (C c_m⁻¹ * preprocPoly a b g_L)).roots) = m)
    {α : Fin m → L}
    (heqZ : ∏ i : Fin m, mvHenselRoot (C c_m⁻¹ * preprocPoly a b g_L) (α i) =
      ∏ x ∈ @Multiset.toFinset L (Classical.decEq L)
        (specZeroPoly (C c_m⁻¹ * preprocPoly a b g_L)).roots,
        mvHenselRoot (C c_m⁻¹ * preprocPoly a b g_L) x) :
    let P_g := C c_m⁻¹ * preprocPoly a b g_L
    let ψ := fun i : Fin m => mvHenselRoot P_g (α i) - MvPowerSeries.C (α i)
    (∀ i : Fin m,
      MvPowerSeries.truncTotal (d + 1) (ψ i ^ (p ^ ℓ)) + MvPolynomial.C (α i ^ (p ^ ℓ)) =
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_g (α i) ^ (p ^ ℓ))) ∧
    MvPolynomial.shift (-b)
      (MvPolynomial.C (((-1 : L) ^ m * c_m) ^ (p ^ ℓ)) *
        truncateTotalDegree d
          (∏ i : Fin m, MvPowerSeries.truncTotal (d + 1)
            (mvHenselRoot P_g (α i) ^ (p ^ ℓ)))) = g_L ^ (p ^ ℓ) := by
  classical
  intro P_g ψ
  have _ : CharP (MvPowerSeries (Fin n) L) p :=
    charP_of_injective_ringHom (f := MvPowerSeries.C)
      (fun x y h => by simpa using congrArg MvPowerSeries.constantCoeff h) p
  refine ⟨fun i => ?_, ?_⟩
  · rw [show mvHenselRoot P_g (α i) = ψ i + MvPowerSeries.C (α i) by simp [ψ],
      add_pow_char_pow, map_add, ← map_pow MvPowerSeries.C, ← MvPolynomial.coe_C,
      (MvPowerSeries.truncTotal_coe_eq_self_iff
        (MvPolynomial.C (α i ^ (p ^ ℓ)) : MvPolynomial (Fin n) L)
        (Nat.succ_ne_zero d)).mpr (by simpa only [totalDegree_C] using Nat.succ_pos d)]
  · have hcoeff0 := prod_mvHenselRoot_preprocPoly (L := L) a b c_m g_L hPg_mon hspec_sep
    dsimp only at hcoeff0
    rw [Algebra.algebraMap_self, Polynomial.map_id, hZ_card, ← heqZ, RingHom.id_apply,
      MvPolynomial.map_id] at hcoeff0
    have hpow_eq : MvPowerSeries.C (((-1 : L) ^ m) ^ (p ^ ℓ)) *
        ∏ i : Fin m, mvHenselRoot P_g (α i) ^ (p ^ ℓ) =
        ((((MvPolynomial.C c_m⁻¹ : MvPolynomial (Fin n) L) *
          MvPolynomial.shift b g_L) ^ (p ^ ℓ) : MvPolynomial (Fin n) L) :
            MvPowerSeries (Fin n) L) := by
      rw [MvPolynomial.coe_pow, MvPolynomial.coe_mul, prod_pow, map_pow, ← mul_pow]
      exact congrArg (· ^ (p ^ ℓ)) hcoeff0
    have hdeg_lhs : (((MvPolynomial.C c_m⁻¹ : MvPolynomial (Fin n) L) *
        MvPolynomial.shift b g_L) ^ (p ^ ℓ)).totalDegree < d + 1 :=
      Nat.lt_succ_of_le <| (totalDegree_pow _ _).trans <|
        (Nat.mul_le_mul_left (p ^ ℓ) <| (totalDegree_mul _ _).trans <| by
          rw [totalDegree_C, zero_add]
          exact (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le
            (fun i => (totalDegree_add _ _).trans (by simp)) _).trans hgL_deg.le).trans hpow_deg
    have htrunc_eq := congrArg (MvPowerSeries.truncTotal (d + 1)) hpow_eq
    rw [← MvPowerSeries.smul_eq_C_mul, LinearMap.map_smul, MvPolynomial.smul_eq_C_mul,
      truncTotal_prod_eq_truncateTotalDegree,
      (MvPowerSeries.truncTotal_coe_eq_self_iff _ (Nat.succ_ne_zero d)).mpr hdeg_lhs] at htrunc_eq
    rw [mul_pow, C_mul, mul_comm (MvPolynomial.C (((-1 : L) ^ m) ^ (p ^ ℓ))), mul_assoc,
      htrunc_eq, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← mul_pow, mul_inv_cancel₀ hc_m,
      one_pow, map_one, one_mul, ← map_pow]
    exact MvPolynomial.shift_neg_shift b (g_L ^ (p ^ ℓ))

private theorem exists_charP_irreducible_root_setup {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [Field L] [IsAlgClosed L] [Algebra F L]
    {n d ℓ e : ℕ} (he1 : 1 ≤ e) {f g q : MvPolynomial (Fin n) F}
    (hd : f.totalDegree ≤ d) (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q)
    (hf_eq : f = g ^ (p ^ ℓ * e) * q) :
    ∃ (ℓ' m : ℕ) (a b : Fin n → L) (c_m : L) (P_g : MvPolynomial (Fin (n + 1)) L)
      (α : Fin m → L),
      let f_L := MvPolynomial.map (algebraMap F L) f
      let P_f := preprocPoly a b f_L
      m ≤ d ∧ p ^ ℓ' * e ≤ d ∧ p ^ ℓ' ≤ d ∧ e ≤ d ∧
      (∀ i, (aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc)
          P_f).totalDegree ≤ d) ∧
      (∀ i, ∃ Q_i : MvPowerSeries (Fin (n + 1)) L,
        MvPowerSeries.constantCoeff (mvHenselRoot P_g (α i) - MvPowerSeries.C (α i)) = 0 ∧
        MvPowerSeries.constantCoeff Q_i ≠ 0 ∧
        (((aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc) P_f) :
            MvPowerSeries (Fin (n + 1)) L) =
          (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc
            (mvHenselRoot P_g (α i) - MvPowerSeries.C (α i))) ^ (p ^ ℓ' * e) * Q_i)) ∧
      (∀ i, MvPowerSeries.truncTotal (d + 1)
          ((mvHenselRoot P_g (α i) - MvPowerSeries.C (α i)) ^ (p ^ ℓ')) +
          MvPolynomial.C (α i ^ (p ^ ℓ')) =
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_g (α i) ^ (p ^ ℓ'))) ∧
      MvPolynomial.shift (-b)
        (MvPolynomial.C (((-1 : L) ^ m * c_m) ^ (p ^ ℓ')) *
          truncateTotalDegree d
            (∏ i, MvPowerSeries.truncTotal (d + 1)
              (mvHenselRoot P_g (α i) ^ (p ^ ℓ')))) =
        MvPolynomial.map (algebraMap F L) (g ^ (p ^ ℓ)) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have _ : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  obtain ⟨ι', ℓ', f', g', q', hd', hg'_irr, hndvd', hf'_eq, hpd', hmf', hmg'⟩ :=
    exists_charP_separable_irreducible_lift (L := L) (algebraMap F L) hd hg_irr hndvd hf_eq
  have hq'0 : q' ≠ 0 := fun h0 => hndvd' (h0 ▸ dvd_zero g')
  set m := g'.totalDegree
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero <|
    (isUnit_iff_totalDegree_eq_zero_of_ne_zero hg'_irr.ne_zero).not.mp hg'_irr.not_isUnit
  have hpℓ'_pos : 1 ≤ p ^ ℓ' := Nat.one_le_pow ℓ' p hp_prime.pos
  have hdeg_fac : p ^ ℓ' * e * m ≤ d := by
    have htot := hf'_eq ▸ hd'
    rw [MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ hg'_irr.ne_zero) hq'0,
      totalDegree_pow_of_noZeroDivisors] at htot
    dsimp only [m]
    omega
  have hpow_m_le : p ^ ℓ' * m ≤ d :=
    (Nat.mul_le_mul_right m (Nat.le_mul_of_pos_right (p ^ ℓ') he1)).trans hdeg_fac
  have hpℓ'e_le : p ^ ℓ' * e ≤ d := (Nat.le_mul_of_pos_right _ hm1).trans hdeg_fac
  obtain ⟨a, b, c_m, _, hc_m, hPg_mon, _, hspec_mon, hspec_deg, hspec_sep, hspec_cop⟩ :=
    @exists_valid_preproc_infinite_ext F L _ _ _ ι'.toAlgebra n g' q' hg'_irr hndvd' hpd'
  rw [RingHom.algebraMap_toAlgebra] at hPg_mon hspec_mon hspec_deg hspec_sep hspec_cop
  set g'_L := MvPolynomial.map ι' g'
  set q'_L := MvPolynomial.map ι' q'
  set P_g := C c_m⁻¹ * preprocPoly a b g'_L
  set P_q' := C (c_m ^ (p ^ ℓ' * e)) * preprocPoly a b q'_L
  have hPf_fac : preprocPoly a b (MvPolynomial.map ι' f') = P_g ^ (p ^ ℓ' * e) * P_q' := by
    have hPg_mul : C c_m * P_g = preprocPoly a b g'_L := by
      simp [P_g, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc_m]
    rw [hf'_eq, map_mul, map_pow, map_mul, map_pow, ← hPg_mul, mul_pow, ← C_pow]
    dsimp only [P_q', q'_L]
    ring
  have hcop' : IsCoprime (specZeroPoly P_g) (specZeroPoly P_q') := by
    rw [show specZeroPoly P_q' = Polynomial.C (c_m ^ (p ^ ℓ' * e)) *
      specZeroPoly (preprocPoly a b q'_L) by simp [P_q', specZeroPoly]]
    exact (isCoprime_mul_unit_left_right
      (Polynomial.isUnit_C.mpr (pow_ne_zero _ hc_m).isUnit) _ _).mpr hspec_cop
  set Z := @Multiset.toFinset L (Classical.decEq L) (specZeroPoly P_g).roots
  have hZ_card : #Z = m := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hspec_sep),
      ← (IsAlgClosed.splits (specZeroPoly P_g)).natDegree_eq_card_roots, hspec_deg]
  let eqZ : Fin m ≃ Z := Fintype.equivOfCardEq (by simp [hZ_card])
  let α : Fin m → L := fun i => (eqZ i).val
  have hα_root (i : Fin m) : ((specZeroPoly P_g).map (algebraMap L L)).eval (α i) = 0 := by
    rw [Algebra.algebraMap_self, Polynomial.map_id]
    exact (Polynomial.mem_roots hspec_mon.ne_zero).mp (Multiset.mem_toFinset.mp (eqZ i).property)
  have hsh_deg (i : Fin m) :
      (aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc)
        (preprocPoly a b (MvPolynomial.map ι' f'))).totalDegree ≤ d :=
    (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le
      (Fin.lastCases (by
        rw [Fin.lastCases_last]
        exact (totalDegree_add _ _).trans (by simp)) fun _ => by
        rw [Fin.lastCases_castSucc]
        simp) _).trans
      ((totalDegree_preprocPoly_le a b _).trans ((totalDegree_map_le ι' f').trans hd'))
  obtain ⟨hadd_φ, hrec_g⟩ := truncTotal_charP_pow_recovery hpow_m_le
    (by simp only [g'_L, m, MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective g' ι'.injective])
    hc_m hPg_mon hspec_sep hZ_card
    ((eqZ.prod_comp fun x : Z => mvHenselRoot P_g x.val).trans (prod_coe_sort Z (mvHenselRoot P_g)))
  rw [← map_pow, hmg'] at hrec_g
  refine ⟨ℓ', m, a, b, c_m, P_g, α, (Nat.le_mul_of_pos_left m hpℓ'_pos).trans hpow_m_le, hpℓ'e_le,
    (Nat.le_mul_of_pos_right _ he1).trans hpℓ'e_le,
    (Nat.le_mul_of_pos_left _ hpℓ'_pos).trans hpℓ'e_le,
    fun i => hmf' ▸ hsh_deg i, fun i => ?_, hadd_φ, hrec_g⟩
  obtain ⟨Q_i, hψ0, _, hQ0_ne, hfac_ps⟩ :=
    mvPoly_taylor_factor_pow (L := L) hPf_fac hspec_sep hcop' (hα_root i)
  rw [hmf', Algebra.algebraMap_self, MvPolynomial.map_id] at hfac_ps
  exact ⟨Q_i, hψ0, hQ0_ne, hfac_ps⟩

/-! #### Unified `SPFormula`/`SPCircuit` irreducible factor pipeline -/

private structure CharPOps.{u, v} (L : Type u) [CommSemiring L] (Repr : ℕ → Type v) where
  poly : ∀ {k}, Repr k → MvPolynomial (Fin k) L
  pDepth : ∀ {k}, Repr k → ℕ
  depth : ∀ {k}, Repr k → ℕ
  const : ∀ {k}, L → Repr k
  add : ∀ {k m}, (Fin m → L) → (Fin m → Repr k) → Repr k
  prodOn : ∀ {k} {ι : Type}, Finset ι → (ι → Repr k) → Repr k
  subst : ∀ {k₁ k₂}, (Fin k₁ → Repr k₂) → Repr k₁ → Repr k₂
  preprocIn : ∀ {k}, (Fin k → L) → (Fin k → L) → Fin k → Repr (k + 1)
  shiftIn : ∀ {k}, (Fin k → L) → Fin k → Repr k
  subsetLowPartNodes : ∀ {k D}, (Fin (D + 1) ↪ L) → Finset (Fin k) → ℕ → Repr k → Repr k
  poly_const : ∀ {k} (c : L), poly (const (k := k) c) = MvPolynomial.C c
  pDepth_const : ∀ {k} (c : L), pDepth (const (k := k) c) = 0
  depth_const_le : ∀ {k} (c : L), depth (const (k := k) c) ≤ 1
  poly_add : ∀ {k m} (c : Fin m → L) (xs : Fin m → Repr k),
    poly (add c xs) = ∑ i, MvPolynomial.C (c i) * poly (xs i)
  pDepth_add_le : ∀ {k m Δ} (c : Fin m → L) {xs : Fin m → Repr k},
    (∀ i, pDepth (xs i) ≤ Δ) → pDepth (add c xs) ≤ Δ
  depth_add_le : ∀ {k m D} (c : Fin m → L) {xs : Fin m → Repr k},
    (∀ i, depth (xs i) ≤ D) → depth (add c xs) ≤ D + 1
  poly_prodOn : ∀ {k} {ι : Type} (s : Finset ι) (xs : ι → Repr k),
    poly (prodOn s xs) = ∏ i ∈ s, poly (xs i)
  pDepth_prodOn_le : ∀ {k Δ} {ι : Type} (s : Finset ι) {xs : ι → Repr k},
    (∀ i ∈ s, pDepth (xs i) ≤ Δ) → pDepth (prodOn s xs) ≤ Δ + 1
  depth_prodOn_le : ∀ {k D} {ι : Type} (s : Finset ι) {xs : ι → Repr k},
    (∀ i ∈ s, depth (xs i) ≤ D) → depth (prodOn s xs) ≤ D + 1
  poly_subst : ∀ {k₁ k₂} (gs : Fin k₁ → Repr k₂) (x : Repr k₁),
    poly (subst gs x) = aeval (fun i => poly (gs i)) (poly x)
  pDepth_subst_le : ∀ {k₁ k₂ B} {gs : Fin k₁ → Repr k₂},
    (∀ i, pDepth (gs i) ≤ B) → ∀ x, pDepth (subst gs x) ≤ pDepth x + B
  depth_subst_le : ∀ {k₁ k₂ B} {gs : Fin k₁ → Repr k₂},
    (∀ i, depth (gs i) ≤ B) → ∀ x, depth (subst gs x) ≤ depth x + B
  poly_preprocIn : ∀ {k} (a b : Fin k → L) (i : Fin k),
    poly (preprocIn a b i) = X i.castSucc + C (a i) * X (Fin.last k) + C (b i)
  pDepth_preprocIn : ∀ {k} (a b : Fin k → L) (i : Fin k), pDepth (preprocIn a b i) = 0
  depth_preprocIn_le : ∀ {k} (a b : Fin k → L) (i : Fin k), depth (preprocIn a b i) ≤ 2
  poly_shiftIn : ∀ {k} (v : Fin k → L) (i : Fin k), poly (shiftIn v i) = X i + C (v i)
  pDepth_shiftIn : ∀ {k} (v : Fin k → L) (i : Fin k), pDepth (shiftIn v i) = 0
  depth_shiftIn_le : ∀ {k} (v : Fin k → L) (i : Fin k), depth (shiftIn v i) ≤ 2
  poly_subsetLowPartNodes : ∀ {k D} (nodes : Fin (D + 1) ↪ L) (S : Finset (Fin k)) {x : Repr k},
    (∀ s ∈ (poly x).support, subsetDegree S s ≤ D) → ∀ r,
    poly (subsetLowPartNodes nodes S r x) = subsetLowPart S r (poly x)
  pDepth_subsetLowPartNodes_le : ∀ {k D} (nodes : Fin (D + 1) ↪ L) (S : Finset (Fin k)) (r : ℕ)
    (x : Repr k), pDepth (subsetLowPartNodes nodes S r x) ≤ pDepth x + 1
  depth_subsetLowPartNodes_le : ∀ {k D} (nodes : Fin (D + 1) ↪ L) (S : Finset (Fin k)) (r : ℕ)
    (x : Repr k), depth (subsetLowPartNodes nodes S r x) ≤ depth x + 3

private lemma CharPOps.poly_shift {L : Type*} [CommSemiring L] {Repr : ℕ → Type*}
    (ops : CharPOps L Repr) {k : ℕ} (v : Fin k → L) (x : Repr k) :
    ops.poly (ops.subst (ops.shiftIn v) x) = MvPolynomial.shift v (ops.poly x) :=
  (ops.poly_subst _ x).trans <|
    congrArg (fun u => aeval u (ops.poly x)) (funext (ops.poly_shiftIn v))

private lemma CharPOps.pDepth_shift {L : Type*} [CommSemiring L] {Repr : ℕ → Type*}
    (ops : CharPOps L Repr) {k : ℕ} (v : Fin k → L) (x : Repr k) :
    ops.pDepth (ops.subst (ops.shiftIn v) x) ≤ ops.pDepth x :=
  (ops.pDepth_subst_le (B := 0) (fun i => (ops.pDepth_shiftIn v i).le) x).trans (Nat.add_zero _).le

private lemma CharPOps.depth_shift {L : Type*} [CommSemiring L] {Repr : ℕ → Type*}
    (ops : CharPOps L Repr) {k : ℕ} (v : Fin k → L) (x : Repr k) :
    ops.depth (ops.subst (ops.shiftIn v) x) ≤ ops.depth x + 2 :=
  ops.depth_subst_le (ops.depth_shiftIn_le v) x

private structure CharPSizeSpec.{u, v} {L : Type u} [Field L] {Repr : ℕ → Type v}
    (ops : CharPOps L Repr) (size : ∀ {k}, Repr k → ℕ) (n d R k_root : ℕ) (C_in : Repr n) :
    Prop where
  root_step : ∀ {p ℓ e : ℕ} [CharP L p] [Fact p.Prime] [IsAlgClosed L],
    Nat.Coprime p e → p ^ ℓ * e ≤ d → p ^ ℓ ≤ d → e ≤ d →
    ∀ (a b : Fin n → L) (α_i : L) (ψ : MvPowerSeries (Fin n) L)
      (Q : MvPowerSeries (Fin (n + 1)) L),
    let C_sh := ops.subst (ops.shiftIn (Fin.lastCases α_i fun _ => 0))
      (ops.subst (ops.preprocIn a b) C_in)
    (ops.poly C_sh).totalDegree ≤ d →
    MvPowerSeries.constantCoeff ψ = 0 → MvPowerSeries.constantCoeff Q ≠ 0 →
    ((ops.poly C_sh : MvPowerSeries (Fin (n + 1)) L) =
      (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc ψ) ^ (p ^ ℓ * e) * Q) →
    ∃ C_ψ : Repr n,
      ops.poly C_ψ = MvPowerSeries.truncTotal (d + 1) (ψ ^ (p ^ ℓ)) ∧
      ops.pDepth C_ψ ≤ ops.pDepth C_sh + 3 ∧
      ops.depth C_ψ ≤ ops.depth C_sh + 11 ∧
      size (ops.add ![1, α_i ^ (p ^ ℓ)] ![C_ψ, ops.const 1]) ≤ R ^ k_root * size C_in
  prodOn_le : ∀ {m : ℕ} (xs : Fin m → Repr n), m ≤ d →
    (∀ i, size (xs i) ≤ R ^ k_root * size C_in) →
    size (ops.prodOn univ xs) ≤ 2 * R ^ (k_root + 1) * size C_in
  subsetLowPart_le : ∀ (nodes : Fin (d ^ 2 + 1) ↪ L) (x : Repr n),
    size x ≤ 2 * R ^ (k_root + 1) * size C_in →
    size (ops.subsetLowPartNodes nodes univ d x) ≤ 7 * R ^ (k_root + 3) * size C_in
  scale_shift_le : ∀ (c : L) (v : Fin n → L) (x : Repr n),
    size x ≤ 7 * R ^ (k_root + 3) * size C_in →
    size (ops.subst (ops.shiftIn v) (ops.add ![c] ![x])) ≤ R ^ (k_root + 5) * size C_in

private theorem exists_charP_repr_pow_of_irreducible_dvd {F L : Type*} [Field F] {p : ℕ}
    [CharP F p] [Fact p.Prime] [Field L] [IsAlgClosed L] [Algebra F L]
    {Repr : ℕ → Type*} (ops : CharPOps L Repr) (size : ∀ {k}, Repr k → ℕ)
    {n d ℓ e R k_root : ℕ} (hpe : Nat.Coprime p e)
    {f g q : MvPolynomial (Fin n) F} (hd : f.totalDegree ≤ d)
    (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q) (hf_eq : f = g ^ (p ^ ℓ * e) * q)
    (C_in : Repr n) (hC_in : ops.poly C_in = MvPolynomial.map (algebraMap F L) f)
    (spec : CharPSizeSpec ops size n d R k_root C_in) :
    ∃ C_out : Repr n,
      ops.poly C_out = MvPolynomial.map (algebraMap F L) (g ^ (p ^ ℓ)) ∧
      ops.pDepth C_out ≤ ops.pDepth C_in + 5 ∧
      ops.depth C_out ≤ ops.depth C_in + 23 ∧
      size C_out ≤ R ^ (k_root + 5) * size C_in := by
  classical
  have _ : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.coprime_zero_right] at hpe
    exact (Fact.out : p.Prime).ne_one hpe
  obtain ⟨ℓ', m, a, b, c_m, P_g, α, hm_le, hpℓe_le, hpℓ_le, he_le,
      hsh_deg, htaylor, hadd_φ, hrec_g⟩ :=
    exists_charP_irreducible_root_setup (L := L) he1 hd hg_irr hndvd hf_eq
  set P_f := preprocPoly a b (MvPolynomial.map (algebraMap F L) f)
  have hroot : ∀ i : Fin m, ∃ C_φi : Repr n,
      ops.poly C_φi = MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_g (α i) ^ (p ^ ℓ')) ∧
      ops.pDepth C_φi ≤ ops.pDepth C_in + 3 ∧ ops.depth C_φi ≤ ops.depth C_in + 16 ∧
      size C_φi ≤ R ^ k_root * size C_in := fun i => by
    obtain ⟨Q_i, hψ0, hQ0_ne, hfac_ps⟩ := htaylor i
    let C_sh := ops.subst (ops.shiftIn (Fin.lastCases (α i) fun _ => 0))
      (ops.subst (ops.preprocIn a b) C_in)
    have hCsh_poly : ops.poly C_sh =
        aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc) P_f := by
      have hPf_p : ops.poly (ops.subst (ops.preprocIn a b) C_in) = P_f :=
        (ops.poly_subst _ C_in).trans <|
          hC_in ▸ congrArg (fun u => aeval u (ops.poly C_in)) (funext (ops.poly_preprocIn a b))
      rw [ops.poly_shift, hPf_p, MvPolynomial.shift]
      exact congrArg (fun u => aeval u P_f) (funext (Fin.lastCases (by simp) fun _ => by simp))
    obtain ⟨C_ψi, hCψ_poly, hCψ_pd, hCψ_d, hCφ_sz⟩ :=
      spec.root_step hpe hpℓe_le hpℓ_le he_le a b (α i) _ Q_i
        (hCsh_poly ▸ hsh_deg i) hψ0 hQ0_ne (hCsh_poly ▸ hfac_ps)
    have hCsh_pd : ops.pDepth C_sh ≤ ops.pDepth C_in :=
      (ops.pDepth_shift _ _).trans <|
        (ops.pDepth_subst_le (B := 0) (fun i => (ops.pDepth_preprocIn a b i).le) C_in).trans
          (Nat.add_zero _).le
    have hCsh_d : ops.depth C_sh ≤ ops.depth C_in + 4 :=
      (ops.depth_shift _ _).trans <|
        Nat.add_le_add_right (ops.depth_subst_le (ops.depth_preprocIn_le a b) C_in) 2
    refine ⟨ops.add ![1, α i ^ (p ^ ℓ')] ![C_ψi, ops.const 1], ?_,
      ops.pDepth_add_le _ (Fin.forall_fin_two.mpr
        ⟨hCψ_pd.trans (Nat.add_le_add_right hCsh_pd 3), by simp [ops.pDepth_const]⟩),
      (ops.depth_add_le (D := ops.depth C_in + 15) _ (Fin.forall_fin_two.mpr
        ⟨hCψ_d.trans (Nat.add_le_add_right hCsh_d 11),
          (ops.depth_const_le (1 : L)).trans (by omega)⟩)).trans (by omega),
      hCφ_sz⟩
    simp only [ops.poly_add, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      hCψ_poly, ops.poly_const, map_one, one_mul, mul_one, hadd_φ i]
  choose C_φ hCφ_poly hCφ_pd hCφ_d hCφ_sz using hroot
  let C_prod := ops.prodOn univ C_φ
  let nodes_d2 : Fin (d ^ 2 + 1) ↪ L := Fin.valEmbedding.trans (Infinite.natEmbedding L)
  let C_tr := ops.subsetLowPartNodes nodes_d2 univ d C_prod
  let C_sc := ops.add ![((-1 : L) ^ m * c_m) ^ (p ^ ℓ')] ![C_tr]
  refine ⟨ops.subst (ops.shiftIn (-b)) C_sc, ?_,
    (ops.pDepth_shift (-b) C_sc).trans <| ops.pDepth_add_le _ <| Fin.forall_fin_one.mpr <|
      (ops.pDepth_subsetLowPartNodes_le nodes_d2 univ d C_prod).trans <|
        Nat.add_le_add_right (ops.pDepth_prodOn_le (Δ := ops.pDepth C_in + 3) univ
          fun i _ => hCφ_pd i) 1,
    (ops.depth_shift (-b) C_sc).trans <| Nat.add_le_add_right
      (ops.depth_add_le (D := ops.depth C_in + 20) _ <| Fin.forall_fin_one.mpr <|
        (ops.depth_subsetLowPartNodes_le nodes_d2 univ d C_prod).trans <|
          Nat.add_le_add_right (ops.depth_prodOn_le (D := ops.depth C_in + 16) univ
            fun i _ => hCφ_d i) 3) 2,
    spec.scale_shift_le _ _ _
      (spec.subsetLowPart_le nodes_d2 C_prod (spec.prodOn_le C_φ hm_le hCφ_sz))⟩
  have hprod_deg : ∀ s ∈ (ops.poly C_prod).support, subsetDegree univ s ≤ d ^ 2 := fun s hs => by
    rw [subsetDegree_univ]
    refine (le_totalDegree hs).trans ?_
    rw [ops.poly_prodOn, prod_congr rfl fun i _ => hCφ_poly i]
    exact (MvPolynomial.totalDegree_finsetProd_le_card_mul (s := univ) fun _ _ =>
      Nat.lt_succ_iff.mp (MvPowerSeries.totalDegree_truncTotal_lt _ (Nat.succ_ne_zero d))).trans
      (by simpa [sq] using Nat.mul_le_mul_right d hm_le)
  rw [ops.poly_shift, ops.poly_add, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, C_tr, C_prod,
    ops.poly_subsetLowPartNodes nodes_d2 univ hprod_deg d, subsetLowPart_univ, ops.poly_prodOn,
    hCφ_poly, hrec_g]

private noncomputable def spFormulaCharPOps (L : Type*) [Field L] : CharPOps L (SPFormula L) where
  poly := SPFormula.polynomial
  pDepth := SPFormula.productDepth
  depth _ := 0
  const := SPFormula.const
  add := SPFormula.add
  prodOn := SPFormula.prodOn
  subst := SPFormula.substFormula
  preprocIn := preprocInputFormula
  shiftIn v := SPFormula.affineInput id (fun _ => 1) v
  subsetLowPartNodes := SPFormula.subsetLowPartNodes
  poly_const := SPFormula.polynomial_const
  pDepth_const := SPFormula.productDepth_const
  depth_const_le _ := Nat.zero_le 1
  poly_add := SPFormula.polynomial_add
  pDepth_add_le c _ h := (SPFormula.productDepth_add c _).le.trans (Finset.sup_le fun i _ => h i)
  depth_add_le _ _ _ := Nat.zero_le _
  poly_prodOn s xs := SPFormula.polynomial_prodOn s xs
  pDepth_prodOn_le _ _ h := SPFormula.productDepth_prodOn_le h
  depth_prodOn_le _ _ _ := Nat.zero_le _
  poly_subst := SPFormula.polynomial_substFormula
  pDepth_subst_le h x := SPFormula.productDepth_substFormula_le h x
  depth_subst_le _ _ := Nat.zero_le _
  poly_preprocIn := polynomial_preprocInputFormula
  pDepth_preprocIn := productDepth_preprocInputFormula
  depth_preprocIn_le _ _ _ := Nat.zero_le _
  poly_shiftIn v i := by rw [SPFormula.polynomial_affineInput, id_eq, map_one, one_mul]
  pDepth_shiftIn v i := SPFormula.productDepth_affineInput _ _ _ i
  depth_shiftIn_le _ _ := Nat.zero_le _
  poly_subsetLowPartNodes := SPFormula.polynomial_subsetLowPartNodes
  pDepth_subsetLowPartNodes_le nodes S r x :=
    (SPFormula.productDepth_subsetLowPartNodes_le nodes S r x).trans (Nat.le_succ _)
  depth_subsetLowPartNodes_le _ _ _ _ := Nat.zero_le _

private noncomputable def spCircuitCharPOps (L : Type*) [Field L] : CharPOps L (SPCircuit L) where
  poly := SPCircuit.polynomial
  pDepth := SPCircuit.productDepth
  depth := Circuit.depth
  const := SPCircuit.const
  add := SPCircuit.add
  prodOn := SPCircuit.prodOn
  subst := SPCircuit.substCircuit
  preprocIn := preprocInputCircuit
  shiftIn v := SPCircuit.affineInput id (fun _ => 1) v
  subsetLowPartNodes := SPCircuit.subsetLowPartNodes
  poly_const := SPCircuit.polynomial_const
  pDepth_const := SPCircuit.productDepth_const
  depth_const_le c := (SPCircuit.depth_const c).le
  poly_add := SPCircuit.polynomial_add
  pDepth_add_le := SPCircuit.productDepth_add_le
  depth_add_le := SPCircuit.depth_add_le
  poly_prodOn := SPCircuit.polynomial_prodOn
  pDepth_prodOn_le _ _ h := SPCircuit.productDepth_prodOn_le h
  depth_prodOn_le _ _ h := SPCircuit.depth_prodOn_le h
  poly_subst := SPCircuit.polynomial_substCircuit
  pDepth_subst_le h x := SPCircuit.productDepth_substCircuit_le h x
  depth_subst_le h x := SPCircuit.depth_substCircuit_le h x
  poly_preprocIn := polynomial_preprocInputCircuit
  pDepth_preprocIn := productDepth_preprocInputCircuit
  depth_preprocIn_le := depth_preprocInputCircuit_le
  poly_shiftIn v i := by rw [SPCircuit.polynomial_affineInput, id_eq, map_one, one_mul]
  pDepth_shiftIn v i := SPCircuit.productDepth_affineInput _ _ _ i
  depth_shiftIn_le v i := SPCircuit.depth_affineInput_le _ _ _ i
  poly_subsetLowPartNodes := SPCircuit.polynomial_subsetLowPartNodes
  pDepth_subsetLowPartNodes_le nodes S r x :=
    (SPCircuit.productDepth_subsetLowPartNodes_le nodes S r x).trans (Nat.le_succ _)
  depth_subsetLowPartNodes_le := SPCircuit.depth_subsetLowPartNodes_le

/-! #### Shared `SPCircuit` wire-size scaling helpers -/

private lemma implicitRoot_base_mul_le {d p ℓ e : ℕ}
    (hpℓe : p ^ ℓ * e ≤ d) (hpℓ : p ^ ℓ ≤ d) (he : e ≤ d) :
    (d + p ^ ℓ * e + 1) * (2 * e * (d + p ^ ℓ) + 1) ≤ 8 * d ^ 3 + 4 * d ^ 2 + 2 * d + 1 := by
  calc (d + p ^ ℓ * e + 1) * (2 * e * (d + p ^ ℓ) + 1)
      ≤ (2 * d + 1) * (2 * d * (2 * d) + 1) := by gcongr <;> omega
    _ = 8 * d ^ 3 + 4 * d ^ 2 + 2 * d + 1 := by ring

private theorem wireSize_substCircuit_scaled_le {L : Type*} {m n R k c₀ c₁ B W : ℕ}
    (hk : 2 ≤ k) (hR1 : 1 ≤ R) (hW : 1 ≤ W) (G : Fin m → SPCircuit L n) (C : SPCircuit L m)
    (hC : C.wireSize ≤ c₀ * R ^ k * W) (hG : ∀ i, (G i).wireSize ≤ B)
    (hB : m * B + n ≤ c₁ * R ^ 2) :
    (SPCircuit.substCircuit G C).wireSize ≤ (c₀ + c₁) * R ^ k * W := by
  have hs : ∑ i : Fin m, (G i).wireSize ≤ m * B :=
    (sum_le_card_nsmul univ _ B fun i _ => hG i).trans_eq (by simp)
  have htail := (hB.trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hR1 hk))).trans
    (Nat.le_mul_of_pos_right _ hW)
  exact ((SPCircuit.wireSize_substCircuit_le G C).trans <|
    (add_right_comm _ C.wireSize n).symm ▸
      Nat.add_le_add ((Nat.add_le_add_right hs n).trans htail) hC).trans_eq (by ring)

private theorem wireSize_prodOn_scaled_le {L : Type*} {ι : Type*} {n R k c W : ℕ}
    (hR6 : 6 ≤ R) (hk : 2 ≤ k) (hW : 1 ≤ W) (s : Finset ι) (xs : ι → SPCircuit L n)
    (hs : #s ≤ R) (hns : #s + n + 1 ≤ 2 * R) (hxs : ∀ i ∈ s, (xs i).wireSize ≤ c * R ^ k * W) :
    (SPCircuit.prodOn s xs).wireSize ≤ (c + 1) * R ^ (k + 1) * W := by
  have hsum := ((sum_le_card_nsmul s _ _ hxs).trans
    (by simpa [smul_eq_mul] using Nat.mul_le_mul_right _ hs)).trans_eq
    (by rw [mul_left_comm, ← mul_assoc, mul_assoc c, ← pow_succ])
  have htail : #s + n + 1 ≤ R ^ (k + 1) * W :=
    ((hns.trans ((Nat.mul_le_mul_right R (by omega : 2 ≤ R)).trans_eq (sq R).symm)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))).trans (Nat.le_mul_of_pos_right _ hW)
  exact ((SPCircuit.wireSize_prodOn_le s xs).trans <|
    (show (∑ i ∈ s, (xs i).wireSize) + #s + n + 1 = (∑ i ∈ s, (xs i).wireSize) + (#s + n + 1) by
      omega) ▸ Nat.add_le_add hsum htail).trans_eq (by ring)

private theorem wireSize_add_singleton_scaled_le {L : Type*} {n R k c W : ℕ}
    (hk : 1 ≤ k) (hW : 1 ≤ W) (hn : n + 2 ≤ R) (a : L) (C : SPCircuit L n)
    (hC : C.wireSize ≤ c * R ^ k * W) :
    (SPCircuit.add ![a] ![C]).wireSize ≤ (c + 1) * R ^ k * W := by
  have h1 := SPCircuit.wireSize_add_le ![a] ![C]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at h1
  have htail := (hn.trans (Nat.le_self_pow (by omega : k ≠ 0) R)).trans
    (Nat.le_mul_of_pos_right _ hW)
  exact (h1.trans ((by omega : C.wireSize + 1 + n + 1 = C.wireSize + (n + 2)) ▸
    Nat.add_le_add hC htail)).trans_eq (by ring)

private theorem spFormulaCharPSizeSpec {L : Type*} [Field L] {n d : ℕ} (F_in : SPFormula L n) :
    CharPSizeSpec (spFormulaCharPOps L) (fun x => x.nodeCount) n d (d + 5) 25 F_in := by
  generalize hM_eq : d + 5 = M
  have hM5 : 5 ≤ M := by omega
  have hFin1 : 1 ≤ F_in.nodeCount := Formula.nodeCount_pos F_in
  have h1 (k : ℕ) : 1 ≤ M ^ k * F_in.nodeCount :=
    (Nat.one_le_pow k M (by omega)).trans (Nat.le_mul_of_pos_right _ hFin1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p ℓ e _ _ _ hpe hpℓe hpℓ he a b α_i ψ Q F_sh hdeg hψ0 hQ0 hfac
    dsimp only [spFormulaCharPOps] at F_sh hdeg hfac ⊢
    obtain ⟨F_ψ, hFψ_p, hFψ_pd, hFψ_nc⟩ :=
      exists_spFormula_implicit_root_charP (F := L) (L := L) (Fact.out : p.Prime).pos hpe
        F_sh hdeg hψ0 hQ0 (by
          rw [Algebra.algebraMap_self, MvPolynomial.map_id]
          exact hfac)
    refine ⟨F_ψ, hFψ_p, hFψ_pd, Nat.zero_le _, ?_⟩
    have hbase : (d + p ^ ℓ * e + 1) * (2 * e * (d + p ^ ℓ) + 1) + 2 ≤ 8 * M ^ 3 := by
      have hmul := implicitRoot_base_mul_le hpℓe hpℓ he
      have hM3 : 8 * M ^ 3 = 8 * d ^ 3 + 120 * d ^ 2 + 600 * d + 1000 := by
        rw [← hM_eq]
        ring
      omega
    have hFsh_nc : F_sh.nodeCount ≤ 12 * F_in.nodeCount := by
      dsimp only [F_sh, spFormulaCharPOps]
      exact (SPFormula.nodeCount_substFormula_le (S := 3)
        (fun k => (SPFormula.nodeCount_affineInput _ _ _ k).le) (by omega) _).trans <|
        (Nat.mul_le_mul_right 3 (SPFormula.nodeCount_substFormula_le (S := 4)
          (fun j => (nodeCount_preprocInputFormula a b j).le) (by omega) F_in)).trans_eq (by ring)
    have hψ_b : F_ψ.nodeCount ≤ 9437184 * M ^ 15 * F_in.nodeCount :=
      (hFψ_nc.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 24 <|
        (Nat.pow_le_pow_left hbase 5).trans_eq (show (8 * M ^ 3) ^ 5 = 32768 * M ^ 15 by
          rw [mul_pow, ← pow_mul]
          norm_num)) hFsh_nc)).trans_eq (by ring)
    have hnc_add : (SPFormula.add ![1, α_i ^ (p ^ ℓ)] ![F_ψ, SPFormula.const 1]).nodeCount =
        F_ψ.nodeCount + 2 := by simp [SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_two]
    change (SPFormula.add ![1, α_i ^ (p ^ ℓ)] ![F_ψ, SPFormula.const 1]).nodeCount ≤
      M ^ 25 * F_in.nodeCount
    rw [hnc_add]
    exact ((Nat.add_le_add hψ_b (Nat.mul_le_mul_left 2 (h1 15))).trans_eq
      (show _ = 9437186 * M ^ 15 * F_in.nodeCount by ring)).trans
      (Nat.mul_le_mul_right F_in.nodeCount (pow_scale_le (k := 10) hM5 (by norm_num)))
  · intro m xs hm hxs
    dsimp only [spFormulaCharPOps]
    rw [SPFormula.nodeCount_prodOn]
    have hs := (sum_le_card_nsmul univ _ _ fun i _ => hxs i).trans
      (by simpa [smul_eq_mul] using Nat.mul_le_mul_right _ hm)
    have hsum : (∑ i, (xs i).nodeCount) + 1 ≤ M ^ 26 * F_in.nodeCount :=
      ((Nat.add_le_add hs (h1 25)).trans_eq (Nat.add_one_mul d _).symm).trans <|
        (Nat.mul_le_mul_right _ (by omega : d + 1 ≤ M)).trans_eq (by rw [← mul_assoc, ← pow_succ'])
    change _ ≤ 2 * M ^ 26 * F_in.nodeCount
    rw [mul_assoc]
    omega
  · intro nodes x hx
    dsimp only [spFormulaCharPOps]
    change (SPFormula.subsetLowPartNodes nodes univ d x).nodeCount ≤ 7 * M ^ 28 * F_in.nodeCount
    have hd2 : 3 * (d ^ 2 + 1) ≤ 3 * M ^ 2 := by
      have : M ^ 2 = d ^ 2 + 10 * d + 25 := by
        rw [← hM_eq]
        ring
      omega
    exact (SPFormula.nodeCount_subsetLowPartNodes_le nodes univ d x).trans <|
      (Nat.add_le_add ((Nat.mul_le_mul hd2 hx).trans_eq
        (show 3 * M ^ 2 * (2 * M ^ 26 * F_in.nodeCount) = 6 * M ^ 28 * F_in.nodeCount by ring))
        (h1 28)).trans_eq (by ring)
  · intro c v x hx
    dsimp only [spFormulaCharPOps]
    change x.nodeCount ≤ 7 * M ^ 28 * F_in.nodeCount at hx
    have hsc : (SPFormula.add ![c] ![x]).nodeCount ≤ 8 * M ^ 28 * F_in.nodeCount := by
      have : (SPFormula.add ![c] ![x]).nodeCount = x.nodeCount + 1 := by
        simp [SPFormula.add, Formula.nodeCount_gate]
      have := h1 28
      rw [mul_assoc] at hx ⊢
      omega
    exact ((SPFormula.nodeCount_substFormula_le (S := 3)
      (fun i => (SPFormula.nodeCount_affineInput _ _ _ i).le) (by omega) _).trans
        ((Nat.mul_le_mul_right 3 hsc).trans_eq (by ring))).trans
      (Nat.mul_le_mul_right F_in.nodeCount (pow_scale_le (c := 24) (k := 2) hM5 (by norm_num)))

private theorem spCircuitCharPSizeSpec {L : Type*} [Field L] {n d : ℕ} (C_in : SPCircuit L n) :
    CharPSizeSpec (spCircuitCharPOps L) (fun x => x.wireSize) n d (d + n + 6) 31 C_in := by
  generalize hR_eq : d + n + 6 = R
  have ⟨hR6, hR1⟩ : 6 ≤ R ∧ 1 ≤ R := by omega
  have hW1 : 1 ≤ C_in.wireSize := SPCircuit.wireSize_pos C_in
  have hR2 : R ^ 2 = d ^ 2 + n ^ 2 + 12 * d + 12 * n + 36 + 2 * d * n := by
    rw [← hR_eq]
    ring
  have hleR3 {a k : ℕ} (hk : 3 ≤ k)
      (ha : a ≤ 6 * (d ^ 2 + n ^ 2 + 12 * d + 12 * n + 36 + 2 * d * n)) :
      a ≤ R ^ k * C_in.wireSize :=
    (((hR2 ▸ ha).trans (pow_scale_le (k := 1) hR6 (by norm_num))).trans
      (Nat.pow_le_pow_right hR1 hk)).trans (Nat.le_mul_of_pos_right _ hW1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p ℓ e _ _ _ hpe hpℓe hpℓ he a b α_i ψ Q C_sh hdeg hψ0 hQ0 hfac
    dsimp only [spCircuitCharPOps] at C_sh hdeg hfac ⊢
    obtain ⟨C_ψ, hCψ_p, hCψ_pd, hCψ_d, hCψ_ws⟩ :=
      exists_spCircuit_implicit_root_charP (F := L) (L := L) (Fact.out : p.Prime).pos hpe
        C_sh hdeg hψ0 hQ0 (by
          rw [Algebra.algebraMap_self, MvPolynomial.map_id]
          exact hfac)
    refine ⟨C_ψ, hCψ_p, hCψ_pd, hCψ_d, ?_⟩
    have hCPf_ws := wireSize_substCircuit_scaled_le (c₀ := 1) (c₁ := 5) le_rfl hR1 hW1
      (preprocInputCircuit a b) C_in
      (by simpa using Nat.mul_le_mul_right C_in.wireSize (Nat.one_le_pow 2 R hR1))
      (wireSize_preprocInputCircuit_le a b)
      (hR2 ▸ (show n * (4 * n + 9) + (n + 1) = 4 * n ^ 2 + 10 * n + 1 by ring).trans_le (by omega))
    have hCsh_ws : C_sh.wireSize ≤ 11 * R ^ 2 * C_in.wireSize := by
      dsimp only [C_sh, spCircuitCharPOps]
      exact wireSize_substCircuit_scaled_le (B := 3 * n + 7) (c₀ := 6) (c₁ := 5) le_rfl hR1 hW1 _ _
        hCPf_ws (fun k => (SPCircuit.wireSize_affineInput_le _ _ _ k).trans (by omega))
        (hR2 ▸ (show (n + 1) * (3 * n + 7) + (n + 1) = 3 * n ^ 2 + 11 * n + 8 by ring).trans_le
          (by omega))
    have hbase : (d + p ^ ℓ * e + 1) * (2 * e * (d + p ^ ℓ) + 1) + n + 3 ≤ 8 * R ^ 3 := by
      have hmul := implicitRoot_base_mul_le hpℓe hpℓ he
      have hR3 : 8 * R ^ 3 = 8 * d ^ 3 + 144 * d ^ 2 + 864 * d + 864 * n + 1728 +
          (24 * d ^ 2 * n + 24 * d * n ^ 2 + 288 * d * n + 8 * n ^ 3 + 144 * n ^ 2) := by
        rw [← hR_eq]
        ring
      omega
    have hψ_ws : C_ψ.wireSize ≤ 69206016 * R ^ 20 * C_in.wireSize :=
      (hCψ_ws.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 24 <|
        (Nat.pow_le_pow_left hbase 6).trans_eq (show (8 * R ^ 3) ^ 6 = 262144 * R ^ 18 by
          rw [mul_pow, ← pow_mul]
          norm_num)) hCsh_ws)).trans_eq (by ring)
    have hφ_ws := SPCircuit.wireSize_add_le ![1, α_i ^ (p ^ ℓ)] ![C_ψ, SPCircuit.const 1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      SPCircuit.wireSize_const] at hφ_ws
    have htail : 2 * n + 4 ≤ 4 * R ^ 20 * C_in.wireSize :=
      ((show 2 * n + 4 ≤ 4 * R by omega).trans
        (Nat.mul_le_mul_left 4 (Nat.le_self_pow (by decide) R))).trans
        (Nat.le_mul_of_pos_right _ hW1)
    exact (hφ_ws.trans (by
      rw [mul_assoc] at hψ_ws htail ⊢
      omega : C_ψ.wireSize + (n + 1) + 2 + n + 1 ≤ 69206020 * R ^ 20 * C_in.wireSize)).trans
      (Nat.mul_le_mul_right _ (pow_scale_le (k := 11) hR6 (by norm_num)))
  · intro m xs hm hxs
    dsimp only [spCircuitCharPOps]
    have hcard : #(univ : Finset (Fin m)) = m := by simp
    simpa only [one_mul, Nat.add_comm 1 1] using wireSize_prodOn_scaled_le (c := 1) hR6 (by omega)
      hW1 univ xs (by omega) (by omega) (fun i _ => by simpa using hxs i)
  · intro nodes x hx
    dsimp only [spCircuitCharPOps]
    change x.wireSize ≤ 2 * R ^ 32 * C_in.wireSize at hx
    refine (SPCircuit.wireSize_subsetLowPartNodes_le nodes univ d x).trans ?_
    have hn2 : 4 * (n + 1) ^ 2 ≤ R ^ 32 * C_in.wireSize := hleR3 (by omega)
      ((show 4 * (n + 1) ^ 2 = 4 * n ^ 2 + 8 * n + 4 by ring).trans_le (by omega))
    have hmul : (d ^ 2 + 1) * (x.wireSize + 4 * (n + 1) ^ 2) ≤ 3 * R ^ 34 * C_in.wireSize :=
      (Nat.mul_le_mul (hR2 ▸ (by omega) : d ^ 2 + 1 ≤ R ^ 2) (Nat.add_le_add hx hn2)).trans_eq
        (by ring)
    have htail : (d ^ 2 + 1) + n + 1 ≤ R ^ 34 * C_in.wireSize := hleR3 (by omega) (by omega)
    change _ ≤ 7 * R ^ 34 * C_in.wireSize
    rw [mul_assoc] at hmul ⊢
    omega
  · intro c v x hx
    dsimp only [spCircuitCharPOps]
    exact (wireSize_substCircuit_scaled_le (k := 34) (c₀ := 8) (c₁ := 6) (by omega) hR1 hW1 _ _
      (wireSize_add_singleton_scaled_le (k := 34) (c := 7) (by omega) hW1 (by omega) c x hx)
      (SPCircuit.wireSize_affineInput_le _ _ _)
      (hR2 ▸ (show n * (3 * n + 4) + n = 3 * n ^ 2 + 5 * n by ring).trans_le (by omega))).trans
      (Nat.mul_le_mul_right _ (pow_scale_le (k := 2) hR6 (by norm_num)))

/-- **Positive-characteristic `SPFormula` factor closure over any prime-characteristic field `F`
into an algebraically closed extension `L`** for an irreducible divisor `g ∣ f` of exact
multiplicity `p ^ ℓ * e` (`Nat.Coprime p e`). -/
theorem exists_spFormula_pow_charP_of_irreducible_dvd {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [Field L] [IsAlgClosed L] [Algebra F L] {n d ℓ e : ℕ}
    (hpe : Nat.Coprime p e)
    {f g q : MvPolynomial (Fin n) F} (hd : f.totalDegree ≤ d)
    (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q) (hf_eq : f = g ^ (p ^ ℓ * e) * q)
    (F_in : SPFormula F n) (hF_in : F_in.polynomial = f) :
    ∃ F_out : SPFormula L n,
      F_out.polynomial = MvPolynomial.map (algebraMap F L) (g ^ (p ^ ℓ)) ∧
      F_out.productDepth ≤ F_in.productDepth + 5 ∧
      F_out.nodeCount ≤ charPFormulaCost d * F_in.nodeCount := by
  let F_L := SPFormula.mapScalars F_in (algebraMap F L)
  obtain ⟨F_out, hpoly, hpd, -, hnc⟩ :=
    exists_charP_repr_pow_of_irreducible_dvd (spFormulaCharPOps L) (fun x => x.nodeCount)
      hpe hd hg_irr hndvd hf_eq F_L
      ((SPFormula.polynomial_mapScalars (algebraMap F L) F_in).trans (congrArg _ hF_in))
      (spFormulaCharPSizeSpec F_L)
  simp only [spFormulaCharPOps, F_L, SPFormula.productDepth_mapScalars,
    SPFormula.nodeCount_mapScalars] at hpoly hpd hnc
  exact ⟨F_out, hpoly, hpd, hnc⟩

/-- **Positive-characteristic `SPCircuit` factor closure over any prime-characteristic field `F`
into an algebraically closed extension `L`** for an irreducible divisor `g ∣ f` of exact
multiplicity `p ^ ℓ * e` (`Nat.Coprime p e`). -/
theorem exists_spCircuit_pow_charP_of_irreducible_dvd {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [Field L] [IsAlgClosed L] [Algebra F L] {n d ℓ e : ℕ}
    (hpe : Nat.Coprime p e)
    {f g q : MvPolynomial (Fin n) F} (hd : f.totalDegree ≤ d)
    (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q) (hf_eq : f = g ^ (p ^ ℓ * e) * q)
    (C_in : SPCircuit F n) (hC_in : C_in.polynomial = f) :
    ∃ C_out : SPCircuit L n,
      C_out.polynomial = MvPolynomial.map (algebraMap F L) (g ^ (p ^ ℓ)) ∧
      C_out.productDepth ≤ C_in.productDepth + 5 ∧
      C_out.depth ≤ C_in.depth + 23 ∧
      SPCircuit.wireSize C_out ≤ (d + n + 6) ^ 36 * SPCircuit.wireSize C_in := by
  let C_L := SPCircuit.mapScalars C_in (algebraMap F L)
  obtain ⟨C_out, hpoly, hpd, hd_out, hws⟩ :=
    exists_charP_repr_pow_of_irreducible_dvd (spCircuitCharPOps L) (fun x => x.wireSize)
      hpe hd hg_irr hndvd hf_eq C_L
      ((SPCircuit.polynomial_mapScalars (algebraMap F L) C_in).trans (congrArg _ hC_in))
      (spCircuitCharPSizeSpec C_L)
  simp only [spCircuitCharPOps, C_L, SPCircuit.productDepth_mapScalars, SPCircuit.depth_mapScalars,
    SPCircuit.wireSize_mapScalars] at hpoly hpd hd_out hws
  exact ⟨C_out, hpoly, hpd, hd_out, hws⟩

/-- **Positive-characteristic binary `Formula` factor closure** for an irreducible divisor `g ∣ f`
of exact multiplicity `p ^ ℓ * e` over any prime-characteristic field `F` via `IsAlgClosed L`. -/
theorem exists_arithFormula_pow_charP_of_irreducible_dvd {F L : Type*} [Field F] {p : ℕ}
    [CharP F p] [Fact p.Prime] [Field L] [IsAlgClosed L] [Algebra F L]
    {n d ℓ e : ℕ} (hpe : Nat.Coprime p e)
    {f g q : MvPolynomial (Fin n) F} (hd : f.totalDegree ≤ d)
    (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q) (hf_eq : f = g ^ (p ^ ℓ * e) * q)
    (F_in : Formula (arithSignature F) n) (hF_in : Formula.arithPoly F_in = f) :
    ∃ F_out : Formula (arithSignature L) n,
      Formula.arithPoly F_out = MvPolynomial.map (algebraMap F L) (g ^ (p ^ ℓ)) ∧
      F_out.nodeCount ≤ 5 * charPFormulaCost d * F_in.nodeCount := by
  obtain ⟨F_sp, hpoly, -, hnc⟩ :=
    exists_spFormula_pow_charP_of_irreducible_dvd (L := L) hpe hd hg_irr hndvd hf_eq
      (arithFormulaToSPFormula F_in)
      ((polynomial_arithFormulaToSPFormula F_in).trans hF_in)
  refine ⟨spFormulaToArithFormula F_sp,
    (arithPoly_spFormulaToArithFormula F_sp).trans hpoly, ?_⟩
  rw [nodeCount_arithFormulaToSPFormula] at hnc
  exact (nodeCount_spFormulaToArithFormula_le F_sp).trans
    ((Nat.mul_le_mul_left 5 hnc).trans_eq (by ring))

/-- **Positive-characteristic constant-depth `SPCircuit` closure for arbitrary divisors `g ∣ f`**:
for any divisor `g ∣ f` (`f ≠ 0`, `f.totalDegree ≤ d`), there exists `ℓ ≤ Nat.log p d` such that
`g ^ (p ^ ℓ)` is computed over `L` within constant additive depth and `poly(d, n)` wire-size
overhead. -/
theorem exists_spCircuit_pow_charP_of_dvd_log {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [Field L] [IsAlgClosed L] [Algebra F L] {n d : ℕ}
    {f g : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d) (hdvd : g ∣ f)
    (C_in : SPCircuit F n) (hC_in : C_in.polynomial = f) :
    ∃ (ℓ : ℕ) (C_out : SPCircuit L n),
      ℓ ≤ Nat.log p d ∧
      C_out.polynomial = MvPolynomial.map (algebraMap F L) (g ^ (p ^ ℓ)) ∧
      C_out.productDepth ≤ C_in.productDepth + 7 ∧
      C_out.depth ≤ C_in.depth + 26 ∧
      SPCircuit.wireSize C_out ≤ charPCircuitCost d n * SPCircuit.wireSize C_in := by
  classical
  have hp_prime : p.Prime := Fact.out
  let ι : F →+* L := algebraMap F L
  have _ : CharP L p := charP_of_injective_algebraMap ι.injective p
  set f_L := MvPolynomial.map ι f
  set g_L := MvPolynomial.map ι g
  have hfL0 : f_L ≠ 0 :=
    fun h0 => hf0 (MvPolynomial.map_injective ι ι.injective (h0.trans (map_zero _).symm))
  have hdvd_L : g_L ∣ f_L := map_dvd (MvPolynomial.map ι) hdvd
  have hgL0 : g_L ≠ 0 := fun h0 => hfL0 (zero_dvd_iff.mp (h0 ▸ hdvd_L))
  have hfL_deg : f_L.totalDegree ≤ d := (totalDegree_map_le ι f).trans hd
  have hgL_deg : g_L.totalDegree ≤ d :=
    (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd_L hfL0).trans hfL_deg
  obtain ⟨c_g, k_irr, hs, _, hk_le, hgL_eq, hhs⟩ := exists_prod_irreducible_of_ne_zero hgL0
  let C_fL : SPCircuit L n := SPCircuit.mapScalars C_in ι
  have hCfL_poly : C_fL.polynomial = f_L :=
    (SPCircuit.polynomial_mapScalars ι C_in).trans (congrArg (MvPolynomial.map ι) hC_in)
  have hirr_data : ∀ j : Fin k_irr, ∃ (ℓ_j : ℕ) (C_j : SPCircuit L n),
      ℓ_j ≤ Nat.log p d ∧ C_j.polynomial = (hs j) ^ (p ^ ℓ_j) ∧
      C_j.productDepth ≤ C_in.productDepth + 5 ∧ C_j.depth ≤ C_in.depth + 23 ∧
      SPCircuit.wireSize C_j ≤ (d + n + 6) ^ 36 * SPCircuit.wireSize C_in := fun j => by
    obtain ⟨hh_irr, hm1, hh_dvd_gL⟩ := hhs j
    obtain ⟨M_j, u_j, hM1, hMd_mul, _, hndvd_u, hfL_fac⟩ :=
      exists_pow_mul_not_dvd_of_irreducible hh_irr hfL0 (hh_dvd_gL.trans hdvd_L)
    have hM0 : M_j ≠ 0 := by omega
    have hM_eq := (Nat.ordProj_mul_ordCompl_eq_self M_j p).symm
    have hpℓ_le_d : p ^ (M_j.factorization p) ≤ d :=
      (Nat.le_mul_of_pos_right _ (Nat.ordCompl_pos p hM0)).trans
        (hM_eq ▸ (Nat.le_mul_of_pos_right M_j hm1).trans (hMd_mul.trans hfL_deg))
    obtain ⟨C_j, hCj_poly, hCj_pd, hCj_d, hCj_ws⟩ :=
      exists_spCircuit_pow_charP_of_irreducible_dvd (F := L) (L := L)
        (Nat.coprime_ordCompl hp_prime hM0) hfL_deg hh_irr hndvd_u (hM_eq ▸ hfL_fac) C_fL hCfL_poly
    simp only [C_fL, Algebra.algebraMap_self, MvPolynomial.map_id,
      SPCircuit.productDepth_mapScalars, SPCircuit.depth_mapScalars,
      SPCircuit.wireSize_mapScalars] at hCj_poly hCj_pd hCj_d hCj_ws
    exact ⟨M_j.factorization p, C_j, Nat.le_log_of_pow_le hp_prime.one_lt hpℓ_le_d,
      hCj_poly, hCj_pd, hCj_d, hCj_ws⟩
  choose ℓ_fn C_fn hℓ_log_fn hC_poly_fn hC_pd_fn hC_d_fn hC_ws_fn using hirr_data
  let ℓ : ℕ := (univ : Finset (Fin k_irr)).sup ℓ_fn
  have hℓ_le : ℓ ≤ Nat.log p d := Finset.sup_le fun j _ => hℓ_log_fn j
  have hpℓ_max_le : p ^ ℓ ≤ d + 1 := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [Nat.le_zero.mp (by simpa using hℓ_le)]
    · exact (Nat.pow_le_pow_right hp_prime.pos hℓ_le).trans
        ((Nat.pow_log_le_self p hd0).trans (Nat.le_succ d))
  let C_raised (j : Fin k_irr) : SPCircuit L n :=
    SPCircuit.prodOn (range (p ^ (ℓ - ℓ_fn j))) fun _ => C_fn j
  let C_prod : SPCircuit L n := SPCircuit.prodOn univ C_raised
  refine ⟨ℓ, SPCircuit.add ![c_g ^ (p ^ ℓ)] ![C_prod], hℓ_le, ?_,
    SPCircuit.productDepth_add_le _ _ (Fin.forall_fin_one.mpr <|
      SPCircuit.productDepth_prodOn_le (Δ := C_in.productDepth + 6) fun j _ =>
        SPCircuit.productDepth_prodOn_le (Δ := C_in.productDepth + 5) fun _ _ => hC_pd_fn j),
    (SPCircuit.depth_add_le (D := C_in.depth + 25) _ _ (Fin.forall_fin_one.mpr <|
      SPCircuit.depth_prodOn_le (D := C_in.depth + 24) fun j _ =>
        SPCircuit.depth_prodOn_le (D := C_in.depth + 23) fun _ _ => hC_d_fn j)).trans (by omega),
    ?_⟩
  · simp only [C_prod, C_raised, SPCircuit.polynomial_add, Fin.sum_univ_one, Matrix.cons_val_zero,
      SPCircuit.polynomial_prodOn, prod_const, card_range, hC_poly_fn, ← pow_mul, ← pow_add]
    rw [_root_.map_pow (MvPolynomial.map ι) g (p ^ ℓ)]
    change _ = g_L ^ (p ^ ℓ)
    rw [hgL_eq, mul_pow, ← C_pow, ← prod_pow]
    exact congrArg _ (prod_congr rfl fun j _ => by
      rw [Nat.add_sub_of_le (Finset.le_sup (f := ℓ_fn) (mem_univ j))])
  · rw [charPCircuitCost]
    have hk_d : k_irr ≤ d := hk_le.trans hgL_deg
    have hp_sub_all (j : Fin k_irr) : p ^ (ℓ - ℓ_fn j) ≤ d + 1 :=
      (Nat.pow_le_pow_right hp_prime.pos (Nat.sub_le _ _)).trans hpℓ_max_le
    generalize hR_eq : d + n + 6 = R
    have hR6 : 6 ≤ R := by omega
    have hW1 : 1 ≤ C_in.wireSize := SPCircuit.wireSize_pos C_in
    refine (wireSize_add_singleton_scaled_le (c := 3) (by omega) hW1 (by omega) _ C_prod <|
      wireSize_prodOn_scaled_le (c := 2) hR6 (by omega) hW1 univ C_raised
        (by simpa only [card_univ, Fintype.card_fin] using hk_d.trans (by omega : d ≤ R))
        (by simpa only [card_univ, Fintype.card_fin] using show k_irr + n + 1 ≤ 2 * R by omega)
        fun j _ => wireSize_prodOn_scaled_le (c := 1) hR6 (by omega) hW1 _ _
          (by simpa only [card_range] using (hp_sub_all j).trans (by omega : d + 1 ≤ R))
          (by simpa only [card_range] using
            (Nat.add_le_add_right (Nat.add_le_add_right (hp_sub_all j) n) 1).trans (by omega))
          (fun _ _ => by simpa [← hR_eq] using hC_ws_fn j)).trans
      (Nat.mul_le_mul_right _ (pow_scale_le (k := 2) hR6 (by norm_num)))

end CharPClosure

section SanityChecks

private example :
    let F := ZMod 2
    let L := AlgebraicClosure F
    let g : MvPolynomial (Fin 2) F := X 0
    (∃ F_out : SPFormula L 2,
      F_out.polynomial = MvPolynomial.map (algebraMap F L) (g ^ (2 ^ 1)) ∧
      F_out.productDepth ≤ 6 ∧
      F_out.nodeCount ≤ charPFormulaCost 3 * 4) ∧
    (∃ C_out : SPCircuit L 2,
      C_out.polynomial = MvPolynomial.map (algebraMap F L) (g ^ (2 ^ 1)) ∧
      C_out.productDepth ≤ 6) ∧
    (∃ ℓ : ℕ, ∃ C_out : SPCircuit L 2,
      ℓ ≤ Nat.log 2 3 ∧
      C_out.polynomial = MvPolynomial.map (algebraMap F L) (g ^ (2 ^ ℓ))) := by
  intro F L g
  let f : MvPolynomial (Fin 2) F := (X 0) ^ 2 * X 1
  have hq : ¬ g ∣ (X 1 : MvPolynomial (Fin 2) F) := by
    rintro ⟨u, hu⟩
    have h0 := congrArg (MvPolynomial.eval ![0, 1]) hu
    simp [g] at h0
  have hf_eq : f = g ^ (2 ^ 1 * 1) * X 1 := by simp [f, g]
  have hf0 : f ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval ![1, 1]) h0
    simp [f] at h1
  have hdeg : f.totalDegree ≤ 3 := by
    dsimp only [f]
    total_degree
  have hg_irr : Irreducible g := by
    rw [← MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv F 1).toMulEquiv]
    simpa [g, MvPolynomial.finSuccEquiv_X_zero] using
      (Polynomial.irreducible_X (R := MvPolynomial (Fin 1) F))
  let F_in : SPFormula F 2 := SPFormula.mul ![Formula.input 0, Formula.input 0, Formula.input 1]
  have hF_poly : F_in.polynomial = f := by
    simp [F_in, f, SPFormula.polynomial_mul, Fin.prod_univ_three, sq]
  have hF_pd : F_in.productDepth ≤ 1 := by
    rw [show F_in = SPFormula.mul ![Formula.input 0, Formula.input 0, Formula.input 1] from rfl,
      SPFormula.productDepth_mul]
    exact Nat.add_le_add_right (Finset.sup_le fun i _ =>
      match i with | ⟨0, _⟩ => by simp | ⟨1, _⟩ => by simp | ⟨2, _⟩ => by simp) 1
  have hF_nc : F_in.nodeCount = 4 := by
    simp [F_in, SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_three]
  obtain ⟨F_out, hFp, hFpd, hFnc⟩ :=
    exists_spFormula_pow_charP_of_irreducible_dvd (F := F) (L := L) (p := 2) (d := 3)
      (ℓ := 1) (e := 1) (Nat.coprime_one_right 2) hdeg hg_irr hq hf_eq F_in hF_poly
  let C_in : SPCircuit F 2 :=
    SPCircuit.mul ![SPCircuit.input 0, SPCircuit.input 0, SPCircuit.input 1]
  have hC_poly : C_in.polynomial = f := by
    simp [C_in, f, SPCircuit.polynomial_mul, SPCircuit.polynomial_input, Fin.prod_univ_three, sq]
  have hC_pd : C_in.productDepth ≤ 1 :=
    (SPCircuit.productDepth_mul_le (Δ := 0) _ fun i => match i with
      | ⟨0, _⟩ => by simp [SPCircuit.productDepth_input]
      | ⟨1, _⟩ => by simp [SPCircuit.productDepth_input]
      | ⟨2, _⟩ => by simp [SPCircuit.productDepth_input]).trans (by omega)
  obtain ⟨C_out, hCp, hCpd, -, -⟩ :=
    exists_spCircuit_pow_charP_of_irreducible_dvd (F := F) (L := L) (p := 2) (d := 3)
      (ℓ := 1) (e := 1) (Nat.coprime_one_right 2) hdeg hg_irr hq hf_eq C_in hC_poly
  obtain ⟨ℓ, C_log, hℓ, hClp, -, -, -⟩ :=
    exists_spCircuit_pow_charP_of_dvd_log (F := F) (L := L) (p := 2) (d := 3) hf0 hdeg
      ⟨g * X 1, by
        simp only [f, g, sq]
        ring⟩ C_in hC_poly
  exact ⟨⟨F_out, hFp, by omega, by simpa [hF_nc] using hFnc⟩,
    ⟨C_out, hCp, by omega⟩, ⟨ℓ, C_log, hℓ, hClp⟩⟩

end SanityChecks

end Cslib.Circuits.Arithmetic
