/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.IPS.LiftedIMM
import CslibFrontier.Computability.Circuit.Arithmetic.ConstantDepthAllFields
import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuitOps
import Mathlib.Tactic.Ring

/-!
# Constant-Depth IPS Product-Depth Hierarchy Separation (Coarse Depth Gap)

This module proves an unconditional superpolynomial product-depth hierarchy separation for
constant-depth `SPCircuit`-`IPS` (`RefutableInLinearSPWireSizeAndProductDepth` vs.
`RefutableInSPWireSizeAndProductDepth`), separating arbitrary (possibly nonlinear) product-depth-`δ`
`SPCertificate` refutations from linear-in-axioms product-depth-`(2 * (4 ^ (δ + 9) - 1) + 1)`
`SPCertificate` refutations over every characteristic-0 field (and field-uniformly over fields
satisfying `CharZeroOrGt K (hierarchyCharBound δ c b)`).

This is a **coarse exponential-in-`δ` depth-gap variant** (`2 * (4 ^ (δ + 9) - 1) + 1` vs. `δ`) of
the sharper linear depth-gap separation (`Δ` vs. `Δ / 10`) in Behera, Hansen, Limaye, and
Srinivasan [BeheraHansenLimayeSrinivasan2026] (ECCC TR26-002). Composing directly with this
repository's canonical `CslibFrontier.Computability.Circuit.Arithmetic.ConstantDepthAllFields`
(`4 ^ δ' - 1` root) and
`CslibFrontier.Computability.Circuit.Arithmetic.Factorization.FactorClosure` (`+ 8`
product-depth, `+ 9` with `multiplesPoly`) produces the `2 * (4 ^ (δ + 9) - 1) + 1` vs. `δ` gap.
Sharpening this depth gap to the linear `Δ` vs. `Δ / 10` separation of
[BeheraHansenLimayeSrinivasan2026] remains open and is tracked in issue `#18509`; removing the
`CharZeroOrGt` threshold to reach fixed small positive characteristic is tracked alongside `#14351`.
Internal theorem and section locators were not verified against the primary ECCC TR26-002 text, and
the explicit wire-size and characteristic thresholds are library-specific bounds.

## Proof outline

1. **Schedule-independent extraction of an `SPCircuit` for `IMM` from an arbitrary constant-depth
   `IPS` refutation** (`halfSpec_spCircuit_of_liftedImm`,
   `exists_spCircuit_imm_of_spCertificate_refutation`):
   Combining `exists_spCircuit_of_spCertificate_refutation`
   (`CslibFrontier.Logics.Propositional.Algebraic.IPS.FunctionalMethod`) with affine rescaling
   `(G₁ + 1) / 2` and the `2⁻¹`-specialization `halfSpecCircuit`
   (`CslibFrontier.Logics.Propositional.Algebraic.IPS.LiftedIMM`) converts **any** (possibly
   nonlinear) product-depth-`δ` `SPCertificate` refutation of
   `liftedImmRefutationPoly K b k r :: boolAxioms ...` into an unrestricted `SPCircuit` computing
   `imm K (2 ^ k) ((b + 1) ^ r)` at product-depth `≤ δ + 9` and polynomial wire-size.
2. **Coarse-gap constant-depth `IPS` product-depth hierarchy separation**
   (`exists_constantDepth_ips_hierarchy_separation_charZeroOrGt`,
   `exists_constantDepth_ips_hierarchy_separation`):
   Setting `r := hierarchyDepth δ = 2 * (4 ^ (δ + 9) - 1)` and
   `k := hierarchyBitWidth δ b = (4 * (δ + 9) + 10) * ((b + 1) ^ r + 1) ^ 2`:
   - `refutableInLinearSP_liftedImmRefutationPoly` provides a **linear-in-axioms** constant-depth
     `SPCertificate` refutation at product-depth `r + 1 = 2 * (4 ^ (δ + 9) - 1) + 1` with wire-size
     `S := hierarchyUpperWireBound δ b ≤ (2 ^ k) ^ O_{δ}(b)` (exponent linear in `b`);
   - Any (possibly nonlinear) product-depth-`δ` `SPCertificate` refutation of wire-size `≤ S ^ c`
     extracts via `exists_spCircuit_of_refutableInSPWireSizeAndProductDepth` an `SPCircuit` for
     `imm K (2 ^ k) ((b + 1) ^ r)` of product-depth `≤ δ + 9` and wire-size
     `≤ (2 ^ k) ^ O_{δ, c}(b)`, contradicting `SPCircuit.rpow_le_wireCount_of_imm_growing_depth`
     (`CslibFrontier.Computability.Circuit.Arithmetic.ConstantDepthAllFields`), which forces
     wire-size `≥ (2 ^ k) ^ Ω_{δ}(b ^ 2)` (exponent quadratic in `b`).

## Main definitions

* `Cslib.Logic.PL.IPS.immFlatEquiv`: canonical bijection between
  `Fin ((b + 1) ^ r * (2 ^ k * 2 ^ k))` and `Fin ((b + 1) ^ r) × Fin (2 ^ k) × Fin (2 ^ k)`.
* `Cslib.Logic.PL.IPS.hierarchyDepth`: upper product-depth parameter `2 * (4 ^ (δ + 9) - 1)`.
* `Cslib.Logic.PL.IPS.hierarchyBitWidth`: bit-width schedule `k` ensuring the `IMM` lower-bound
  hypotheses.
* `Cslib.Logic.PL.IPS.hierarchyUpperWireBound`: explicit linear-in-axioms wire-size upper bound.
* `Cslib.Logic.PL.IPS.hierarchyCharBound`: explicit characteristic threshold for `CharZeroOrGt`.

## Main results

* `Cslib.Logic.PL.IPS.halfSpec_spCircuit_of_liftedImm`: circuit-level `2⁻¹`-specialization from
  `liftedImmPoly` to `imm`.
* `Cslib.Logic.PL.IPS.exists_spCircuit_imm_of_spCertificate_refutation`: schedule-independent
  extraction of an unrestricted `SPCircuit` for `imm` from an arbitrary constant-depth
  `SPCertificate` refutation.
* `Cslib.Logic.PL.IPS.exists_constantDepth_ips_hierarchy_separation_charZeroOrGt`: field-uniform
  coarse-gap (`2 * (4 ^ (δ + 9) - 1) + 1` vs. `δ`) constant-depth `IPS` product-depth hierarchy
  separation over every field with `CharZeroOrGt`.
* `Cslib.Logic.PL.IPS.exists_constantDepth_ips_hierarchy_separation`: unconditional coarse-gap
  (`2 * (4 ^ (δ + 9) - 1) + 1` vs. `δ`) constant-depth `IPS` product-depth hierarchy separation
  over every characteristic-0 field.

## References

* [A. R. Behera, M. R. D. Hansen, N. Limaye, S. Srinivasan, *Separation Results for Constant-Depth
  and Multilinear Ideal Proof Systems*][BeheraHansenLimayeSrinivasan2026], ECCC TR26-002, 2026.
-/

public section

namespace Cslib.Logic.PL.IPS

open MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.Logic.PL.Algebraic

/-! ### Section 1: Circuit-level extraction of `IMM` from constant-depth `IPS` refutations -/

section LowerBoundPipeline

/-- Canonical bijection between `Fin ((b + 1) ^ r * (2 ^ k * 2 ^ k))` and the `IMM` variable
space `Fin ((b + 1) ^ r) × Fin (2 ^ k) × Fin (2 ^ k)`. -/
@[expose] def immFlatEquiv (b k r : ℕ) :
    Fin ((b + 1) ^ r * (2 ^ k * 2 ^ k)) ≃ Fin ((b + 1) ^ r) × Fin (2 ^ k) × Fin (2 ^ k) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

/-- Circuit-level `2⁻¹`-specialization: given an `SPCircuit` computing `liftedImmPoly K b k r 0 0`
(indexed via `liftedVarEquiv b k r`) over a field `K` with `2 ≠ 0`, substituting `halfSpecCircuit`
and rescaling by `2 ^ (((b + 1) ^ r - 1) * k)` yields an `SPCircuit` computing
`imm K (2 ^ k) ((b + 1) ^ r)` with no increase in product-depth. -/
theorem halfSpec_spCircuit_of_liftedImm {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {b k r : ℕ}
    (H : SPCircuit K (liftedVarCard b k r))
    (hH : H.polynomial = MvPolynomial.rename (liftedVarEquiv b k r) (liftedImmPoly K b k r 0 0)) :
    let N := liftedVarCard b k r
    let N_imm := (b + 1) ^ r * (2 ^ k * 2 ^ k)
    ∃ G : SPCircuit K N_imm,
      MvPolynomial.rename (immFlatEquiv b k r) G.polynomial =
        imm K (2 ^ k) ((b + 1) ^ r) ∧
      G.productDepth ≤ H.productDepth ∧
      G.wireSize ≤ H.wireSize + (N + 2) * (N_imm + 1) + 4 := by
  intro N N_imm
  let sub : Fin N → SPCircuit K N_imm := fun i =>
    match halfSpecCircuit b k ((liftedVarEquiv b k r).symm i) with
    | Sum.inl x => SPCircuit.input ((immFlatEquiv b k r).symm x)
    | Sum.inr () => SPCircuit.const (2 : K)⁻¹
  let H' : SPCircuit K N_imm := SPCircuit.substCircuit sub H
  let scale : K := (2 : K) ^ (((b + 1) ^ r - 1) * k)
  let G : SPCircuit K N_imm := SPCircuit.add ![scale] ![H']
  have hGpoly : MvPolynomial.rename (immFlatEquiv b k r) G.polynomial =
      imm K (2 ^ k) ((b + 1) ^ r) := by
    simp only [G, H', SPCircuit.polynomial_add, Fin.sum_univ_one, Matrix.cons_val_zero,
      SPCircuit.polynomial_substCircuit, hH, map_mul, rename_C, aeval_rename]
    have hcomp : (MvPolynomial.rename (immFlatEquiv b k r)).comp
        (MvPolynomial.aeval ((fun i => (sub i).polynomial) ∘ liftedVarEquiv b k r)) =
        MvPolynomial.aeval (halfSpecMap K b k (r := r)) := by
      ext v
      simp only [AlgHom.comp_apply, aeval_X, Function.comp_apply, sub, Equiv.symm_apply_apply,
        halfSpecMap_eq_halfSpecCircuit]
      cases halfSpecCircuit b k v <;> simp
    change MvPolynomial.C scale *
      ((MvPolynomial.rename (immFlatEquiv b k r)).comp
        (MvPolynomial.aeval ((fun i => (sub i).polynomial) ∘ liftedVarEquiv b k r)))
        (liftedImmPoly K b k r 0 0) = _
    rw [hcomp, aeval_halfSpecMap_liftedImmPoly h2 b k r 0 0, ← mul_assoc, ← map_mul]
    have hcancel : scale * (2 : K)⁻¹ ^ (((b + 1) ^ r - 1) * k) = 1 := by
      simp only [scale, ← mul_pow, mul_inv_cancel₀ h2, one_pow]
    rw [hcancel, map_one, one_mul]
    rfl
  have hsub_pd (i : Fin N) : (sub i).productDepth ≤ 0 := by
    dsimp only [sub]
    cases halfSpecCircuit b k ((liftedVarEquiv b k r).symm i) <;> simp
  have hG_pd : G.productDepth ≤ H.productDepth :=
    SPCircuit.productDepth_add_le _ _ fun a => by
      fin_cases a
      change H'.productDepth ≤ H.productDepth
      simpa only [add_zero] using SPCircuit.productDepth_substCircuit_le hsub_pd H
  have hsub_ws (i : Fin N) : (sub i).wireSize ≤ N_imm + 1 := by
    dsimp only [sub]
    cases halfSpecCircuit b k ((liftedVarEquiv b k r).symm i) with
    | inl _ => rw [SPCircuit.wireSize_input]; omega
    | inr _ => rw [SPCircuit.wireSize_const]
  have hH'_ws : H'.wireSize ≤ H.wireSize + N * (N_imm + 1) + N_imm := by
    refine (SPCircuit.wireSize_substCircuit_le sub H).trans ?_
    have hsum : (∑ i : Fin N, (sub i).wireSize) ≤ N * (N_imm + 1) :=
      (Finset.sum_le_sum fun i _ => hsub_ws i).trans (by simp)
    omega
  have hG_ws : G.wireSize ≤ H.wireSize + (N + 2) * (N_imm + 1) + 4 := by
    refine (SPCircuit.wireSize_add_le _ _).trans ?_
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    nlinarith
  exact ⟨G, hGpoly, hG_pd, hG_ws⟩

private theorem two_ne_zero_of_charZeroOrGt_add_two_pow_five {K : Type*} [Field K] {x : ℕ}
    (hchar : CharZeroOrGt K ((x + 2) ^ 5)) : (2 : K) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using hchar.natCast_ne_zero (by omega)
    ((by norm_num : 2 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left (Nat.le_add_left 2 x) 5))

private theorem halfSpec_spCircuit_of_liftedImmRefutation {K : Type*} [Field K]
    (h2ne : (2 : K) ≠ 0) {b k r : ℕ} (G₁ : SPCircuit K (liftedVarCard b k r))
    (hG₁poly : G₁.polynomial = liftedImmRefutationPoly K b k r) :
    let N := liftedVarCard b k r
    let N_imm := (b + 1) ^ r * (2 ^ k * 2 ^ k)
    ∃ G : SPCircuit K N_imm,
      MvPolynomial.rename (immFlatEquiv b k r) G.polynomial =
        imm K (2 ^ k) ((b + 1) ^ r) ∧
      G.productDepth ≤ G₁.productDepth ∧
      G.wireSize ≤ G₁.wireSize + (N + 4) * (N_imm + 1) + 2 * N + 10 := by
  intro N N_imm
  let H : SPCircuit K N := SPCircuit.add ![(2 : K)⁻¹, (2 : K)⁻¹] ![G₁, SPCircuit.const 1]
  have hHpoly : H.polynomial =
      MvPolynomial.rename (liftedVarEquiv b k r) (liftedImmPoly K b k r 0 0) := by
    simp only [H, SPCircuit.polynomial_add, SPCircuit.polynomial_const, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hG₁poly,
      liftedImmRefutationPoly, map_one, mul_one]
    have h2inv : MvPolynomial.C (2 : K)⁻¹ * (2 : MvPolynomial (Fin N) K) = 1 := by
      rw [show (2 : MvPolynomial (Fin N) K) = MvPolynomial.C 2 by rw [map_ofNat], ← map_mul,
        inv_mul_cancel₀ h2ne, map_one]
    calc MvPolynomial.C (2 : K)⁻¹ *
            (2 * MvPolynomial.rename (liftedVarEquiv b k r) (liftedImmPoly K b k r 0 0) - 1) +
            MvPolynomial.C (2 : K)⁻¹
        = (MvPolynomial.C (2 : K)⁻¹ * 2) *
            MvPolynomial.rename (liftedVarEquiv b k r) (liftedImmPoly K b k r 0 0) := by ring
      _ = MvPolynomial.rename (liftedVarEquiv b k r) (liftedImmPoly K b k r 0 0) := by
          rw [h2inv, one_mul]
  have hH_pd : H.productDepth ≤ G₁.productDepth :=
    SPCircuit.productDepth_add_le _ _ fun a => by fin_cases a <;> simp
  have hH_ws : H.wireSize ≤ G₁.wireSize + 2 * N + 4 := by
    refine (SPCircuit.wireSize_add_le _ _).trans ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      SPCircuit.wireSize_const]
    omega
  obtain ⟨G, hGpoly, hGpd, hGws⟩ := halfSpec_spCircuit_of_liftedImm h2ne H hHpoly
  have hmul : (N + 2) * (N_imm + 1) ≤ (N + 4) * (N_imm + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  exact ⟨G, hGpoly, hGpd.trans hH_pd, hGws.trans (by dsimp only [N, N_imm] at hH_ws hmul ⊢; omega)⟩

/-- **Extraction of an `SPCircuit` for `IMM` from an arbitrary constant-depth `IPS` refutation**
[BeheraHansenLimayeSrinivasan2026]: given **any** (possibly nonlinear) `SPCertificate` refutation
`C` of `liftedImmRefutationPoly K b k r :: boolAxioms (Fin N) K` over a field `K` satisfying
`CharZeroOrGt K ((W ^ (C.productDepth + 1) + 2) ^ 5)`, there exists an unrestricted
`SPCircuit K ((b + 1) ^ r * (2 ^ k * 2 ^ k))` computing `imm K (2 ^ k) ((b + 1) ^ r)` (up to
`immFlatEquiv b k r`) with product-depth `≤ C.productDepth + 9` and polynomial wire-size. -/
theorem exists_spCircuit_imm_of_spCertificate_refutation {K : Type*} [Field K] {b k r : ℕ}
    {C : SPCertificate (Fin (liftedVarCard b k r)) K
      (liftedImmRefutationPoly K b k r :: boolAxioms (Fin (liftedVarCard b k r)) K).length}
    (href : C.IsRefutation
      (liftedImmRefutationPoly K b k r :: boolAxioms (Fin (liftedVarCard b k r)) K))
    (hchar : CharZeroOrGt K
      (((C.inputCount * (5 * liftedVarCard b k r + 6) + C.wireSize +
          3 * liftedVarCard b k r + 4) ^ (C.productDepth + 1) + 2) ^ 5)) :
    let N := liftedVarCard b k r
    let N_imm := (b + 1) ^ r * (2 ^ k * 2 ^ k)
    let W := C.inputCount * (5 * N + 6) + C.wireSize + 3 * N + 4
    let D := W ^ (C.productDepth + 1)
    ∃ G : SPCircuit K N_imm,
      MvPolynomial.rename (immFlatEquiv b k r) G.polynomial =
        imm K (2 ^ k) ((b + 1) ^ r) ∧
      G.productDepth ≤ C.productDepth + 9 ∧
      G.wireSize ≤ factorClosureCircuitCost D N * W + (N + 4) * (N_imm + 1) + 2 * N + 10 := by
  intro N N_imm W D
  obtain ⟨G₁, hG₁poly, hG₁pd, hG₁ws⟩ := exists_spCircuit_of_spCertificate_refutation href hchar
  obtain ⟨G, hGpoly, hGpd, hGws⟩ :=
    halfSpec_spCircuit_of_liftedImmRefutation
      (two_ne_zero_of_charZeroOrGt_add_two_pow_five hchar) G₁ hG₁poly
  exact ⟨G, hGpoly, hGpd.trans hG₁pd,
    hGws.trans (by dsimp only [N, N_imm, W, D] at hG₁ws ⊢; omega)⟩

end LowerBoundPipeline

/-! ### Section 2: Parameter schedule and unconditional constant-depth IPS hierarchy separation -/

section HierarchySeparation

/-- Target recursion depth `r := 2 * (4 ^ (δ + 9) - 1)` for separating product-depth `δ`
unrestricted `SPCircuit`-`IPS` from product-depth `r + 1` linear `SPCircuit`-`IPS`. -/
@[expose] def hierarchyDepth (δ : ℕ) : ℕ :=
  2 * (4 ^ (δ + 9) - 1)

/-- Bit width `k := (4 * (δ + 9) + 10) * ((b + 1) ^ hierarchyDepth δ + 1) ^ 2` ensuring
`10 * d ≤ k` and `SPFormula.smCost d ^ (δ + 9) ≤ 2 ^ k`. -/
@[expose] def hierarchyBitWidth (δ b : ℕ) : ℕ :=
  (4 * (δ + 9) + 10) * ((b + 1) ^ hierarchyDepth δ + 1) ^ 2

/-- Explicit linear-in-axioms wire-size upper bound at product-depth `hierarchyDepth δ + 1`. -/
@[expose] def hierarchyUpperWireBound (δ b : ℕ) : ℕ :=
  liftedRefutationWireBound b (hierarchyBitWidth δ b) (hierarchyDepth δ)

/-- Explicit characteristic lower bound needed for `FactorClosure.exists_spCircuit_of_dvd` at
wire-size budget `hierarchyUpperWireBound δ b ^ c` and product-depth `δ`. -/
@[expose] def hierarchyCharBound (δ c b : ℕ) : ℕ :=
  let N := liftedVarCard b (hierarchyBitWidth δ b) (hierarchyDepth δ)
  let s := hierarchyUpperWireBound δ b ^ c
  let W := s * (5 * N + 6) + s + 3 * N + 4
  (W ^ (δ + 1) + 2) ^ 5

private theorem hierarchy_ten_mul_le_bitWidth (δ b : ℕ) :
    10 * (b + 1) ^ hierarchyDepth δ ≤ hierarchyBitWidth δ b :=
  Nat.mul_le_mul (by omega : 10 ≤ 4 * (δ + 9) + 10)
    ((Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _))

private theorem le_pow_succ_of_mul {n c e x : ℕ} (hc : c ≤ n) (hx : x ≤ c * n ^ e) :
    x ≤ n ^ (e + 1) :=
  (hx.trans (Nat.mul_le_mul_right _ hc)).trans_eq (pow_succ' n e).symm

private theorem pow_add_five_mul_le_pow {n N W δ A p : ℕ} (hn : 16 ≤ n) (hN : N ≤ n ^ 4)
    (hA : 8 ≤ A) (hW : W ≤ n ^ A) :
    (W ^ (δ + 1) + N + 5) ^ p * W ≤ n ^ (p * ((δ + 1) * A + 1) + A) := by
  have hD : W ^ (δ + 1) ≤ n ^ ((δ + 1) * A) :=
    (Nat.pow_le_pow_left hW (δ + 1)).trans_eq (by rw [← Nat.pow_mul, Nat.mul_comm])
  have h4 : 4 ≤ (δ + 1) * A :=
    (by omega : 4 ≤ 1 * A).trans (Nat.mul_le_mul_right A (Nat.succ_pos δ))
  have hN' : N ≤ n ^ ((δ + 1) * A) := hN.trans (Nat.pow_le_pow_right (by omega) h4)
  have h5 : 5 ≤ n ^ ((δ + 1) * A) := (by omega : 5 ≤ n).trans (Nat.le_self_pow (by omega) n)
  have hbase : W ^ (δ + 1) + N + 5 ≤ n ^ ((δ + 1) * A + 1) :=
    le_pow_succ_of_mul (by omega : 3 ≤ n) (by omega)
  have hfc : (W ^ (δ + 1) + N + 5) ^ p ≤ n ^ (p * ((δ + 1) * A + 1)) :=
    (Nat.pow_le_pow_left hbase p).trans_eq (by rw [← Nat.pow_mul, Nat.mul_comm])
  exact (Nat.mul_le_mul hfc hW).trans_eq (Nat.pow_add n _ A).symm

private theorem exists_spCircuit_imm_of_hierarchy_refutation {K : Type*} [Field K] {δ c b : ℕ}
    (href : RefutableInSPWireSizeAndProductDepth
      (liftedImmRefutationPoly K b (hierarchyBitWidth δ b) (hierarchyDepth δ) ::
        boolAxioms (Fin (liftedVarCard b (hierarchyBitWidth δ b) (hierarchyDepth δ))) K)
      (hierarchyUpperWireBound δ b ^ c) δ)
    (hchar : CharZeroOrGt K (hierarchyCharBound δ c b)) :
    let r := hierarchyDepth δ
    let k := hierarchyBitWidth δ b
    let E := (94 * (δ + 1) + 2) * (c * (r * (2 * b + 8) + 12) + 8) + 100
    ∃ G : SPCircuit K ((b + 1) ^ r * (2 ^ k * 2 ^ k)),
      MvPolynomial.rename (immFlatEquiv b k r) G.polynomial = imm K (2 ^ k) ((b + 1) ^ r) ∧
      G.productDepth ≤ δ + 9 ∧
      G.wireSize + 1 ≤ (2 ^ k) ^ E := by
  intro r k E
  let N := liftedVarCard b k r
  let N_imm := (b + 1) ^ r * (2 ^ k * 2 ^ k)
  let s := hierarchyUpperWireBound δ b ^ c
  let W := s * (5 * N + 6) + s + 3 * N + 4
  let n := 2 ^ k
  let B := c * (r * (2 * b + 8) + 12)
  obtain ⟨G₁, hG₁poly, hG₁pd, hG₁ws⟩ :=
    exists_spCircuit_of_refutableInSPWireSizeAndProductDepth href hchar
  obtain ⟨G, hGpoly, hGpd, hGws⟩ := halfSpec_spCircuit_of_liftedImmRefutation
    (two_ne_zero_of_charZeroOrGt_add_two_pow_five hchar) G₁ hG₁poly
  refine ⟨G, hGpoly, hGpd.trans hG₁pd, ?_⟩
  have hd : 10 * (b + 1) ^ r ≤ k := hierarchy_ten_mul_le_bitWidth δ b
  have hn_ge : 16 ≤ n := (by norm_num : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos
    (by have := Nat.one_le_pow r (b + 1) (Nat.succ_pos b); omega))
  have hn4 : 16 ≤ n ^ 4 := hn_ge.trans (Nat.le_self_pow (by decide) n)
  have hN_le : N ≤ n ^ 4 := liftedVarCard_le_pow hd
  have hNimm_le : N_imm ≤ n ^ 3 := (Nat.mul_le_mul_right (n * n)
    ((by omega : (b + 1) ^ r ≤ k).trans Nat.lt_two_pow_self.le)).trans_eq (by ring)
  have hW_le : W ≤ n ^ (B + 8) := by
    have hs_le : s ≤ n ^ B := (Nat.pow_le_pow_left (liftedRefutationWireBound_le_pow hd) c).trans_eq
      (by rw [← Nat.pow_mul, Nat.mul_comm])
    have hs1 : s + 1 ≤ 2 * n ^ B := by have := Nat.one_le_pow B n (by omega); omega
    have hmul := (Nat.mul_le_mul hs1 (by omega : 5 * N + 7 ≤ 6 * n ^ 4)).trans_eq
      (by rw [Nat.pow_add]; ring : 2 * n ^ B * (6 * n ^ 4) = 12 * n ^ (B + 4))
    have hW_eq : W + (2 * N + 3) = (s + 1) * (5 * N + 7) := by dsimp only [W]; ring
    exact (le_pow_succ_of_mul (by omega : 12 ≤ n) (by omega : W ≤ 12 * n ^ (B + 4))).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hterm1 : factorClosureCircuitCost (W ^ (δ + 1)) N * W ≤ n ^ (E - 1) := by
    have hE_eq : 94 * ((δ + 1) * (B + 8) + 1) + (B + 8) + (B + 14) = E := by dsimp only [E, B]; ring
    exact (pow_add_five_mul_le_pow (δ := δ) (A := B + 8) (p := 94) hn_ge hN_le
      (Nat.le_add_left 8 B) hW_le).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hterm2 : (N + 4) * (N_imm + 1) + 2 * N + 11 ≤ n ^ (E - 1) := by
    have hmul := (Nat.mul_le_mul (by omega : N + 4 ≤ 2 * n ^ 4)
      (by have := Nat.one_le_pow 3 n (by omega); omega : N_imm + 4 ≤ 5 * n ^ 3)).trans_eq
      (by ring : 2 * n ^ 4 * (5 * n ^ 3) = 10 * n ^ 7)
    have hle : (N + 4) * (N_imm + 1) + 2 * N + 11 + (N + 1) = (N + 4) * (N_imm + 4) := by ring
    exact (le_pow_succ_of_mul (by omega : 10 ≤ n) (by omega : _ ≤ 10 * n ^ 7)).trans
      (Nat.pow_le_pow_right (by omega) (by dsimp only [E]; omega))
  exact (le_pow_succ_of_mul (by omega : 2 ≤ n) (by
    dsimp only [N, N_imm, W, s, r, k] at hG₁ws hGws hterm1 hterm2 ⊢; omega)).trans_eq
      (congrArg (n ^ ·) (Nat.sub_add_cancel (by dsimp only [E]; omega)))

private theorem imm_rpow_lower_bound_of_hierarchy {K : Type*} [Field K] {δ b : ℕ}
    (hb : 8 ≤ b) {G : SPCircuit K ((b + 1) ^ hierarchyDepth δ *
      (2 ^ hierarchyBitWidth δ b * 2 ^ hierarchyBitWidth δ b))}
    (hGpd : G.productDepth ≤ δ + 9)
    (hGpoly : MvPolynomial.rename (immFlatEquiv b (hierarchyBitWidth δ b) (hierarchyDepth δ))
      G.polynomial = imm K (2 ^ hierarchyBitWidth δ b) ((b + 1) ^ hierarchyDepth δ)) :
    ((2 ^ hierarchyBitWidth δ b : ℕ) : ℝ) ^
        (((b + 1 : ℕ) : ℝ) ^ 2 / (80 * (2 * (δ + 9) + 1 : ℕ))) ≤
      ((G.wireSize + 1 : ℕ) : ℝ) := by
  let δ' := δ + 9
  let r := hierarchyDepth δ
  let k := hierarchyBitWidth δ b
  let d := (b + 1) ^ r
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos two_pos)⟩
  have hR_eq : (d : ℝ) ^ (1 / (4 ^ δ' - 1 : ℝ)) = ((b + 1 : ℕ) : ℝ) ^ 2 := by
    have hq_ne : 4 ^ δ' - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) (by norm_num))
    dsimp only [d, r, hierarchyDepth, δ'] at hq_ne ⊢
    rw [pow_mul, Nat.cast_pow, show (4 ^ (δ + 9) - 1 : ℝ) = ((4 ^ (δ + 9) - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]; push_cast; ring,
      one_div, Real.pow_rpow_inv_natCast (by positivity) hq_ne, Nat.cast_pow]
  have h81 : (81 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 81 ≤ (b + 1) ^ 2)
  have hsm_nat : SPFormula.smCost d ^ δ' ≤ 2 ^ k :=
    (Nat.pow_le_pow_left (SPFormula.smCost_le_two_pow Nat.lt_two_pow_self) δ').trans <| by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right two_pos <| (Nat.mul_le_mul_right δ'
        ((fun m => by nlinarith : ∀ m, (2 * m + 1) * (m + 1) + 2 ≤ 4 * (m + 1) ^ 2) d)).trans
        (by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (by omega))
  have hsmR : (SPFormula.smCost d ^ δ' : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (4 ^ δ' - 1 : ℝ)) / 80)) :=
    (by exact_mod_cast hsm_nat : (SPFormula.smCost d ^ δ' : ℝ) ≤ (2 : ℝ) ^ k).trans <| by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (le_mul_of_one_le_right (Nat.cast_nonneg k) (by rw [hR_eq]; linarith))
  have hlb := SPCircuit.rpow_le_wireCount_of_imm_growing_depth (immFlatEquiv b k r) (by omega)
    (hierarchy_ten_mul_le_bitWidth δ b) le_rfl (Nat.pow_lt_pow_right one_lt_two k.lt_succ_self)
    (by rw [hR_eq]; linarith) hsmR hGpd hGpoly
  rwa [hR_eq, show G.wireCount + G.size + ((b + 1) ^ r * (2 ^ k * 2 ^ k)) + 1 = G.wireSize + 1 by
    unfold SPCircuit.wireSize; dsimp only [r, k]; omega] at hlb

/-- **Field-uniform constant-depth `IPS` product-depth hierarchy separation (coarse
`2 * (4 ^ (δ + 9) - 1) + 1` vs. `δ` depth-gap variant of [BeheraHansenLimayeSrinivasan2026])
over zero or large characteristic**:
for every lower product-depth budget `δ : ℕ` and every polynomial exponent `c : ℕ`, there exists
an explicit threshold `b₀ : ℕ` (depending only on `δ` and `c`, independent of the field `K`) such
that for every field `K`, every `b ≥ b₀` with `CharZeroOrGt K (hierarchyCharBound δ c b)`, the
addressing-lifted `IMM` system
`liftedImmRefutationPoly K b (hierarchyBitWidth δ b) (hierarchyDepth δ) :: boolAxioms ...`
admits a **linear-in-axioms** constant-depth `SPCertificate` refutation of product-depth at most
`hierarchyDepth δ + 1 = 2 * (4 ^ (δ + 9) - 1) + 1` and wire-size at most
`S := hierarchyUpperWireBound δ b`, yet admits **no** (possibly nonlinear) constant-depth
`SPCertificate` refutation of product-depth at most `δ` and wire-size at most `S ^ c` (a coarse
exponential-in-`δ` depth-gap variant of the cited linear `Δ` vs. `Δ / 10` separation). -/
theorem exists_constantDepth_ips_hierarchy_separation_charZeroOrGt (δ c : ℕ) :
    ∃ b₀ : ℕ, ∀ (K : Type*) [Field K] {b : ℕ}, b₀ ≤ b →
      CharZeroOrGt K (hierarchyCharBound δ c b) →
        let k := hierarchyBitWidth δ b
        let r := hierarchyDepth δ
        let F := liftedImmRefutationPoly K b k r :: boolAxioms (Fin (liftedVarCard b k r)) K
        let S := hierarchyUpperWireBound δ b
        RefutableInLinearSPWireSizeAndProductDepth F S (r + 1) ∧
          ¬ RefutableInSPWireSizeAndProductDepth F (S ^ c) δ := by
  let δ' := δ + 9
  let linCoeff := (94 * (δ + 1) + 2) * (c * (2 * hierarchyDepth δ)) + 1
  let constCoeff := (94 * (δ + 1) + 2) * (c * (8 * hierarchyDepth δ + 12) + 8) + 100
  refine ⟨max 8 (80 * (2 * δ' + 1) * (linCoeff + constCoeff + 1)), fun K _ b hb hchar =>
    ⟨refutableInLinearSP_liftedImmRefutationPoly K b _ _, fun href => ?_⟩⟩
  let r := hierarchyDepth δ
  obtain ⟨G, hGpoly, hGpd, hGws_le⟩ := exists_spCircuit_imm_of_hierarchy_refutation href hchar
  have hlb := imm_rpow_lower_bound_of_hierarchy ((le_max_left _ _).trans hb) hGpd hGpoly
  let E := (94 * (δ + 1) + 2) * (c * (r * (2 * b + 8) + 12) + 8) + 100
  have hE_lt : (E : ℝ) < ((b + 1 : ℕ) : ℝ) ^ 2 / (80 * (2 * δ' + 1 : ℕ)) := by
    have hE_eq : E + b = linCoeff * b + constCoeff := by
      dsimp only [E, linCoeff, constCoeff, r]; ring
    have hmul : (linCoeff + constCoeff + 1) * (b + 1) =
        linCoeff * b + constCoeff + (linCoeff + constCoeff * b + b + 1) := by ring
    have hE_nat : 80 * (2 * δ' + 1) * E < (b + 1) ^ 2 :=
      calc 80 * (2 * δ' + 1) * E
          < 80 * (2 * δ' + 1) * ((linCoeff + constCoeff + 1) * (b + 1)) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ = (80 * (2 * δ' + 1) * (linCoeff + constCoeff + 1)) * (b + 1) := by ring
        _ ≤ (b + 1) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_right _ (((le_max_right _ _).trans hb).trans b.le_succ)
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (80 : ℝ) * ((2 * δ' + 1 : ℕ) : ℝ)), mul_comm]
    exact_mod_cast hE_nat
  exact not_lt_of_ge (hlb.trans (Nat.cast_le.2 hGws_le)) <| by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt
      (by exact_mod_cast Nat.one_lt_two_pow (by unfold hierarchyBitWidth; positivity)) hE_lt

/-- **Unconditional constant-depth `IPS` product-depth hierarchy separation (coarse
`2 * (4 ^ (δ + 9) - 1) + 1` vs. `δ` depth-gap variant of [BeheraHansenLimayeSrinivasan2026])
over every characteristic-0 field**:
for every lower product-depth budget `δ : ℕ` and every polynomial exponent `c : ℕ`, there exists
an explicit field-uniform threshold `b₀ : ℕ` such that for every characteristic-0 field `K` and
every `b ≥ b₀`, the explicit Boolean-cube polynomial system
`liftedImmRefutationPoly K b (hierarchyBitWidth δ b) (hierarchyDepth δ) :: boolAxioms ...`
admits a **linear-in-axioms** constant-depth `SPCertificate` refutation of product-depth at most
`hierarchyDepth δ + 1 = 2 * (4 ^ (δ + 9) - 1) + 1` and wire-size
`S := hierarchyUpperWireBound δ b`, yet admits **no** (possibly nonlinear) constant-depth
`SPCertificate` refutation of product-depth at most `δ` and wire-size at most `S ^ c` (a coarse
exponential-in-`δ` depth-gap variant of the cited linear `Δ` vs. `Δ / 10` separation). -/
theorem exists_constantDepth_ips_hierarchy_separation (δ c : ℕ) :
    ∃ b₀ : ℕ, ∀ (K : Type*) [Field K] [CharZero K] {b : ℕ}, b₀ ≤ b →
      let k := hierarchyBitWidth δ b
      let r := hierarchyDepth δ
      let F := liftedImmRefutationPoly K b k r :: boolAxioms (Fin (liftedVarCard b k r)) K
      let S := hierarchyUpperWireBound δ b
      RefutableInLinearSPWireSizeAndProductDepth F S (r + 1) ∧
        ¬ RefutableInSPWireSizeAndProductDepth F (S ^ c) δ :=
  let ⟨b₀, hb₀⟩ := exists_constantDepth_ips_hierarchy_separation_charZeroOrGt δ c
  ⟨b₀, fun K _ _ _ hb => hb₀ K hb (CharZeroOrGt.of_charZero K _)⟩

end HierarchySeparation

end Cslib.Logic.PL.IPS
