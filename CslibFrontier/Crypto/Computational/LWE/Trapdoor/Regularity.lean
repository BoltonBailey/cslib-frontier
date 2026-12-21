/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Basic
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Probability.BitString.SubsetSum.Matrix
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Leftover-hash regularity for Micciancio–Peikert gadget trapdoors

This module proves statistical leftover-hash regularity for the Micciancio–Peikert trapdoor pair
`(Abar, Abar * R)` modulo `2 ^ w`, where `Abar` is uniform in
`Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))` and `R : Matrix (Fin mbar) (Fin n × Fin w) ℤ` is drawn
either uniformly from `{0, 1}` (`sampleBinaryTrapdoor`) or from independent centered binomials
`sampleTrapdoorMatrix mbar n w η` with `1 ≤ η`.

Both cases satisfy the concrete `CloseTo` bound
`lhlBound n mbar w = (n * w) * √(2 ^ (w * n) / 2 ^ mbar) / 2`, obtained by transposing the
row-subset-sum leftover-hash bound `Cslib.BitString.SubsetSum.dist_mul_le` and (for centered
binomials with `η = k + 1`) splitting off one independent uniform binary coordinate per entry of
`R` and applying additive shift invariance of uniform matrices. As a corollary, the public matrix
output by `genTrap n mbar w η H` is within `lhlBound n mbar w` of `genTrapIdeal n mbar w H` and of
uniform for every `1 ≤ η` and every tag `H` (closing the regularity gap noted on `genTrapIdeal`
in `CslibFrontier/Crypto/Computational/LWE/Trapdoor/Basic.lean`).

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.lhlBound`: the leftover-hash statistical distance bound
  `(n * w) * √(2 ^ (w * n) / 2 ^ mbar) / 2`.
* `Cslib.Crypto.LWE.Trapdoor.sampleBinaryTrapdoor`: uniform `{0, 1}`-valued trapdoor matrix
  sampler.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.mem_support_sampleBinaryTrapdoor_iff`,
  `Cslib.Crypto.LWE.Trapdoor.natAbs_le_one_of_mem_support_sampleBinaryTrapdoor`: support
  characterization and entry bound `|R j p| ≤ 1` for binary trapdoors.
* `Cslib.Crypto.LWE.Trapdoor.closeTo_mul_binaryTrapdoor_uniform`: `(Abar, Abar * R)` is within
  `lhlBound n mbar w` of uniform for binary trapdoors `R ← sampleBinaryTrapdoor mbar n w`.
* `Cslib.Crypto.LWE.Trapdoor.closeTo_mul_add_binaryTrapdoor_uniform`: shift invariance when an
  independent integer matrix `S` is added to a binary trapdoor `B`.
* `Cslib.Crypto.LWE.Trapdoor.closeTo_mul_sampleTrapdoorMatrix_uniform`: `(Abar, Abar * R)` is
  within `lhlBound n mbar w` of uniform for centered-binomial trapdoors
  `R ← sampleTrapdoorMatrix mbar n w η` whenever `1 ≤ η`.
* `Cslib.Crypto.LWE.Trapdoor.closeTo_genTrap_fst_genTrapIdeal`,
  `Cslib.Crypto.LWE.Trapdoor.closeTo_genTrap_fst_uniform`: the public matrix of `genTrap` is
  within `lhlBound n mbar w` of `genTrapIdeal` and of uniform for every `1 ≤ η` and tag `H`.
* `Cslib.Crypto.LWE.Trapdoor.negligible_lhlBound`: `lhlBound (n κ) (mbar κ) (w κ)` is negligible
  when `n κ * w κ` is polynomially bounded and `w κ * n κ + 2 * κ ≤ mbar κ` eventually.

## Scope

* All regularity bounds are concrete at fixed parameters over `ProbComp` and `PMF` (with
  asymptotic negligibility of `lhlBound` in `negligible_lhlBound`).
* Material deviations from [MicciancioPeikert2012], Section 5.2 (Algorithm 1 and Theorem 5.1;
  numbering following IACR ePrint 2011/501; `manual/sources.md` records bibliographic metadata
  only):
  1. The modulus is fixed to a power of two `q = 2 ^ w` rather than a general modulus `q`.
  2. Trapdoor matrices `R` are drawn uniformly from `{0, 1}` (`sampleBinaryTrapdoor`) or from
     independent centered binomials (`sampleTrapdoorMatrix mbar n w η` with `1 ≤ η`), rather than
     discrete Gaussians, and regularity is proved via the GSW-style row-subset-sum leftover hash
     lemma (`Cslib.BitString.SubsetSum.dist_mul_le`), yielding `lhlBound n mbar w` with a linear
     `n * w` factor (`mbar ≥ w * n + 2 * κ`).
  3. No singular-value / spectral-norm (`s_1(R)`) trapdoor-quality bound is formalized here.

## References

* [D. Micciancio, C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Section 5.2 (Algorithm 1, numbering following IACR ePrint
  2011/501).
* [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Section 3.2]
  [GentrySahaiWaters2013].
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.BitString
open scoped NNReal ENNReal _root_.Matrix

/-- Leftover-hash statistical distance bound `(n * w) * √(2 ^ (w * n) / 2 ^ mbar) / 2` for an
`n × (n * w)` block `Abar * R` generated from a uniform `n × mbar` matrix `Abar` modulo `2 ^ w`
and a binary (or `η ≥ 1` centered-binomial) trapdoor `R`. -/
@[expose] noncomputable def lhlBound (n mbar w : ℕ) : ℝ≥0 :=
  ((n * w : ℕ) : ℝ≥0) * NNReal.sqrt ((2 : ℝ≥0) ^ (w * n) / (2 : ℝ≥0) ^ mbar) / 2

/-- Sample a uniform `{0, 1}`-valued trapdoor matrix `R : Matrix (Fin mbar) (Fin n × Fin w) ℤ`. -/
@[expose] noncomputable def sampleBinaryTrapdoor (mbar n w : ℕ) :
    ProbComp (_root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) :=
  (fun B : _root_.Matrix (Fin mbar) (Fin n × Fin w) Bool => B.map fun b => (b.toNat : ℤ)) <$>
    ProbComp.uniform (_root_.Matrix (Fin mbar) (Fin n × Fin w) Bool)

/-- Support characterization of `sampleBinaryTrapdoor`: `R` is in the support iff every entry is
`0` or `1`. -/
theorem mem_support_sampleBinaryTrapdoor_iff (mbar n w : ℕ)
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) :
    R ∈ (ProbComp.eval (sampleBinaryTrapdoor mbar n w)).support ↔
      ∀ j p, R j p = 0 ∨ R j p = 1 := by
  simp only [sampleBinaryTrapdoor, ProbComp.eval_map, ProbComp.eval_uniform,
    PMF.mem_support_map_iff, PMF.mem_support_uniformOfFintype, true_and]
  exact ⟨fun ⟨B, h⟩ j p => h ▸ by cases B j p <;> simp, fun hR =>
    ⟨_root_.Matrix.of fun j p => decide (R j p = 1),
      _root_.Matrix.ext fun j p => by rcases hR j p with h | h <;> simp [h]⟩⟩

/-- Every entry of a binary trapdoor sample has magnitude at most `1`. -/
theorem natAbs_le_one_of_mem_support_sampleBinaryTrapdoor {mbar n w : ℕ}
    {R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    (hR : R ∈ (ProbComp.eval (sampleBinaryTrapdoor mbar n w)).support) (j : Fin mbar)
    (p : Fin n × Fin w) :
    (R j p).natAbs ≤ 1 := by
  rcases (mem_support_sampleBinaryTrapdoor_iff mbar n w R).mp hR j p with h | h <;> simp [h]

private def transposeEquiv {α β γ : Type*} : _root_.Matrix α β γ ≃ _root_.Matrix β α γ where
  toFun M := Mᵀ
  invFun M := Mᵀ
  left_inv M := M.transpose_transpose
  right_inv M := M.transpose_transpose

open Classical in
/-- Leftover-hash regularity for uniform binary trapdoors: `(Abar, Abar * R)` is within
`lhlBound n mbar w` of the uniform distribution on
`Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) × Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))`. -/
theorem closeTo_mul_binaryTrapdoor_uniform (n mbar w : ℕ) :
    CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))).bind fun Abar =>
        (ProbComp.eval (sampleBinaryTrapdoor mbar n w)).map fun R =>
          (Abar, Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w))))
      (PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
      (lhlBound n mbar w) := by
  have hclose := (closeTo_of_dist_le (ε := lhlBound n mbar w) (by
    simpa [lhlBound, ← pow_mul] using
      SubsetSum.dist_mul_le (q := 2 ^ w) (m := mbar) (d := n) (Rows := Fin n × Fin w))).map
    (Equiv.prodCongr transposeEquiv transposeEquiv)
  rw [PMF.uniformOfFintype_prod, PMF.uniformOfFintype_map_equiv] at hclose
  convert hclose using 1
  rw [PMF.map_bind]
  relabel_uniform transposeEquiv with A
  simp only [sampleBinaryTrapdoor, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
  relabel_uniform transposeEquiv with r
  simp [transposeEquiv, _root_.Matrix.transpose_mul, _root_.Matrix.transpose_map,
    _root_.Matrix.map_map, Function.comp_def]

/-- Shift invariance of trapdoor leftover-hash regularity: adding any independent integer matrix
`S` to a uniform binary trapdoor `B` preserves the `lhlBound n mbar w` closeness of
`(Abar, Abar * (B + S))` to uniform. -/
theorem closeTo_mul_add_binaryTrapdoor_uniform (n mbar w : ℕ)
    (μ : PMF (_root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)) :
    CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))).bind fun Abar =>
        (μ.bind fun S =>
          (ProbComp.eval (sampleBinaryTrapdoor mbar n w)).map fun B => B + S).map fun R =>
          (Abar, Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w))))
      (PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
      (lhlBound n mbar w) := by
  have hpoint (S : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) :=
    (closeTo_mul_binaryTrapdoor_uniform n mbar w).map
      (Equiv.prodCongrRight fun Abar => Equiv.addRight (Abar * S.map (Int.cast : ℤ → ZMod (2 ^ w))))
  simp only [PMF.uniformOfFintype_map_equiv] at hpoint
  convert CloseTo.bind_right μ fun S _ => hpoint S using 1
  · simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    pmf_swap with S Abar B
    rw [show (B + S).map (Int.cast : ℤ → ZMod (2 ^ w)) = B.map Int.cast + S.map Int.cast from
      _root_.Matrix.ext fun _ _ => Int.cast_add _ _, _root_.Matrix.mul_add]
    rfl
  · exact (PMF.bind_const _ _).symm

private def cbdTail (k : ℕ) (bits : Fin (2 * k + 1) → Bool) : ℤ :=
  (((List.ofFn bits).take k).count true : ℤ) - ((List.ofFn bits).drop k).count true

private theorem eval_sampleCenteredBinomial_succ (k : ℕ) :
    ProbComp.eval (ProbComp.sampleCenteredBinomial (k + 1)) =
      (PMF.uniformOfFintype (Bool × (Fin (2 * k + 1) → Bool))).map fun p =>
        (p.1.toNat : ℤ) + cbdTail k p.2 := by
  rw [ProbComp.eval_sampleCenteredBinomial_eq_map, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    BitString.uniformList_succ, BitString.uniformList, ← PMF.uniformOfFintype_prod]
  pmf_swap with b bits
  cases b <;> simp [cbdTail, add_comm, add_sub_assoc]

private theorem eval_replicateFin_of_eval_map {α β : Type} [Fintype α] [Nonempty α]
    (m : ℕ) (p : ProbComp β) (f : α → β)
    (hp : ProbComp.eval p = (PMF.uniformOfFintype α).map f) :
    ProbComp.eval (OracleComp.replicateFin m p) =
      (PMF.uniformOfFintype (Fin m → α)).map (fun v i => f (v i)) := by
  rw [OracleComp.replicateFin_eq_pi,
    ProbComp.eval_pi_congr fun _ =>
      hp.trans (by rw [← ProbComp.eval_uniform, ← ProbComp.eval_map]),
    ← OracleComp.replicateFin_eq_pi, ProbComp.eval_replicateFin_map_coords,
    OracleComp.replicateFin_eq_pi, ProbComp.eval_pi_uniform]

private theorem eval_sampleTrapdoorMatrix_succ (mbar n w k : ℕ) :
    ProbComp.eval (sampleTrapdoorMatrix mbar n w (k + 1)) =
      (PMF.uniformOfFintype
        (_root_.Matrix (Fin mbar) (Fin n × Fin w) (Fin (2 * k + 1) → Bool))).bind fun T =>
        (ProbComp.eval (sampleBinaryTrapdoor mbar n w)).map fun B => B + T.map (cbdTail k) := by
  let α := Bool × (Fin (2 * k + 1) → Bool)
  let g : α → ℤ := fun p => (p.1.toNat : ℤ) + cbdTail k p.2
  have hinner := eval_replicateFin_of_eval_map w _ g (eval_sampleCenteredBinomial_succ k)
  have hrow : ProbComp.eval (sampleTrapdoorRow n w (k + 1)) =
      (PMF.uniformOfFintype (Fin n × Fin w → α)).map (fun row p => g (row p)) := by
    rw [sampleTrapdoorRow, ProbComp.eval_map, eval_replicateFin_of_eval_map n _ _ hinner,
      PMF.map_comp]
    relabel_uniform (Equiv.curry (Fin n) (Fin w) α).symm
  refine (eval_replicateFin_of_eval_map mbar _ _ hrow).trans ?_
  simp only [sampleBinaryTrapdoor, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
  relabel_uniform
    (((Equiv.piCongrRight fun _ : Fin mbar => Equiv.arrowProdEquivProdArrow _ _ _).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)).trans (Equiv.prodComm _ _)) with M

/-- Leftover-hash regularity for centered-binomial trapdoors `sampleTrapdoorMatrix mbar n w η`:
for every `1 ≤ η`, `(Abar, Abar * R)` is within `lhlBound n mbar w` of uniform. -/
theorem closeTo_mul_sampleTrapdoorMatrix_uniform (n mbar w : ℕ) {η : ℕ} (hη : 1 ≤ η) :
    CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))).bind fun Abar =>
        (ProbComp.eval (sampleTrapdoorMatrix mbar n w η)).map fun R =>
          (Abar, Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w))))
      (PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
      (lhlBound n mbar w) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hη
  convert closeTo_mul_add_binaryTrapdoor_uniform n mbar w
    ((PMF.uniformOfFintype _).map fun T : _root_.Matrix _ _ (Fin (2 * k + 1) → Bool) =>
      T.map (cbdTail k)) using 1
  congr 1 with Abar
  rw [eval_sampleTrapdoorMatrix_succ, PMF.bind_map]
  rfl

/-- Statistical regularity of `GenTrap` ([MicciancioPeikert2012], Section 5.2, Algorithm 1,
numbering following IACR ePrint 2011/501): for every `1 ≤ η` and every tag `H`, the public matrix
of `genTrap n mbar w η H` is within `lhlBound n mbar w` of the uniform distribution. -/
theorem closeTo_genTrap_fst_uniform (n mbar w : ℕ) {η : ℕ} (hη : 1 ≤ η)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    CloseTo
      ((ProbComp.eval (genTrap n mbar w η H)).map Prod.fst)
      (PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w))))
      (lhlBound n mbar w) := by
  let assemble :
      (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
        _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) ≃
      _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) :=
    ((Equiv.prodCongrRight fun _ => Equiv.subLeft (H * gadgetMatrix w)).trans
      (Equiv.arrowProdEquivProdArrow _ _ _).symm).trans
      (Equiv.piCongrRight fun _ => (Equiv.sumArrowEquivProdArrow _ _ _).symm)
  convert (closeTo_mul_sampleTrapdoorMatrix_uniform n mbar w hη).map assemble using 1
  · simp only [genTrap, ProbComp.eval_bind, ProbComp.eval_pure, eval_sampleMatrix, PMF.map_bind,
      PMF.map_comp, PMF.pure_map, Function.comp_def, assemble, taggedMatrix, taggedRightBlock]
    rfl
  · exact (PMF.uniformOfFintype_map_equiv assemble).symm

/-- Statistical regularity of `GenTrap` relative to `genTrapIdeal`: for every `1 ≤ η` and every
tag `H`, the public matrix of `genTrap n mbar w η H` is within `lhlBound n mbar w` of
`genTrapIdeal n mbar w H`. -/
theorem closeTo_genTrap_fst_genTrapIdeal (n mbar w : ℕ) {η : ℕ} (hη : 1 ≤ η)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    CloseTo
      ((ProbComp.eval (genTrap n mbar w η H)).map Prod.fst)
      (ProbComp.eval (genTrapIdeal n mbar w H))
      (lhlBound n mbar w) := by
  simpa only [eval_genTrapIdeal_eq_uniform] using closeTo_genTrap_fst_uniform n mbar w hη H

open Filter in
/-- Asymptotic negligibility of `lhlBound`: if `n κ * w κ` is polynomially bounded and
`w κ * n κ + 2 * κ ≤ mbar κ` eventually, then `lhlBound (n κ) (mbar κ) (w κ)` is negligible. -/
theorem negligible_lhlBound {n mbar w : ℕ → ℕ}
    (hcount : PolynomiallyBounded fun κ => n κ * w κ)
    (hmargin : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ) :
    Negligible fun κ => lhlBound (n κ) (mbar κ) (w κ) := by
  have := negligible_mul_sqrt_pow_two_div_pow_two hcount hmargin
  negligible using fun κ => div_le_self (by positivity) (by norm_num : (1 : ℝ≥0) ≤ 2)

end Cslib.Crypto.LWE.Trapdoor
