/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.DivisorCanonicalProduct

import CslibFrontier.Foundations.Analysis.Complex.DivisorQuotient
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Tactic.FieldSimp

/-!
# Hadamard quotient

For a nontrivial entire function `f : ℂ → ℂ`, this module defines the Hadamard canonical-product
denominator
`hadamardDenom m f z = z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z`
and proves that when the nonzero divisor indices satisfy
`Summable (fun p => ‖p.val‖⁻¹ ^ (m + 1))`, the quotient `f / hadamardDenom m f` admits an entire
zero-free representative `H : ℂ → ℂ` with
`f z = H z * z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z` for all `z : ℂ`.

This module is an intermediate building block supporting Hadamard factorization ([Hadamard1893],
Part II, §§27–28, pp. 201–204 and §32, pp. 208–209): it factors out the origin zero order (§27,
p. 201) and forms the entire zero-free quotient `F / (z ^ k * Φ)` via meromorphic normal form (§28,
p. 204), without proving the growth bound on `H` (§32, pp. 208–209) or assembling full finite-order
Hadamard factorization (tracked in #18689).

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization`), reusing
`DivisorCanonicalProduct` and `DivisorQuotient` (including
`analyticOrderAt_divisorCanonicalProduct_eq`), upgrading `analyticOrderNatAt_hadamardDenom_eq` to
`ℕ∞`-valued `analyticOrderAt_hadamardDenom_eq`, privatizing `divisor_hadamardQuotient_eq_zero`, and
omitting `bddAbove_norm_divisorCanonicalProduct_div_pow_annulus` and unused centered definitions.

## Main definitions

* `Cslib.ForMathlib.Complex.hadamardDenom`: the denominator
  `z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z`.

## Main results

* `Cslib.ForMathlib.Complex.differentiable_hadamardDenom`: `hadamardDenom m f` is entire under
  inverse-power summability.
* `Cslib.ForMathlib.Complex.analyticOrderAt_hadamardDenom_eq` and
  `Cslib.ForMathlib.Complex.divisor_hadamardDenom_eq`: for nontrivial entire `f`,
  `hadamardDenom m f` matches the `ℕ∞`-valued `analyticOrderAt` and `MeromorphicOn.divisor` of
  `f` on `Set.univ`.
* `Cslib.ForMathlib.Complex.hadamardDenom_eq_zero_iff`: for nontrivial entire `f`,
  `hadamardDenom m f` has the same zero set as `f`.
* `Cslib.ForMathlib.Complex.exists_entire_nonzero_hadamardQuotient`: existence of an entire
  zero-free `H` satisfying
  `f z = H z * z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z`.

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
-/

public section

noncomputable section

open Complex Filter Set Topology

namespace Cslib.ForMathlib.Complex

/-- The denominator `z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z` in the
Hadamard quotient construction. -/
def hadamardDenom (m : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z

/-- Defining formula for `hadamardDenom`. -/
theorem hadamardDenom_def (m : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    hadamardDenom m f z = z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z := by
  unfold hadamardDenom
  rfl

/-- Under inverse-power summability of the nonzero divisor indices, `hadamardDenom m f` is entire.
-/
@[fun_prop]
theorem differentiable_hadamardDenom (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (m + 1))) :
    Differentiable ℂ (hadamardDenom m f) := by
  rw [funext (hadamardDenom_def m f)]
  exact (differentiable_id.pow _).mul (differentiable_divisorCanonicalProduct h_sum)

private lemma meromorphicOrderAt_ne_top_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0) (z : ℂ) :
    meromorphicOrderAt f z ≠ ⊤ := by
  have hne : analyticOrderAt f z ≠ ⊤ :=
    analyticOrderAt_ne_top_of_exists_ne_zero (hf.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (let ⟨w, hw⟩ := hnot; ⟨w, mem_univ w, hw⟩) (mem_univ z)
  rw [(hf.analyticAt z).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hne]
  simp

/-- At every point `z : ℂ`, `hadamardDenom m f` has the same `ℕ∞`-valued analytic order as any
nontrivial entire function `f`. -/
theorem analyticOrderAt_hadamardDenom_eq (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ w : ℂ, f w ≠ 0)
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (m + 1))) (z : ℂ) :
    analyticOrderAt (hadamardDenom m f) z = analyticOrderAt f z := by
  have hfan : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hne : analyticOrderAt f z ≠ ⊤ :=
    analyticOrderAt_ne_top_of_exists_ne_zero hfan isPreconnected_univ
      (let ⟨w, hw⟩ := hnot; ⟨w, mem_univ w, hw⟩) (mem_univ z)
  have hpowA : AnalyticAt ℂ (fun w : ℂ => w ^ analyticOrderNatAt f 0) z :=
    analyticAt_id.pow (analyticOrderNatAt f 0)
  have hcprodA : AnalyticAt ℂ (divisorCanonicalProduct m f Set.univ) z :=
    (differentiable_divisorCanonicalProduct h_sum).analyticAt z
  rw [funext (hadamardDenom_def m f), analyticOrderAt_fun_mul hpowA hcprodA]
  by_cases hz0 : z = 0
  · subst hz0
    have hpow0 : analyticOrderAt (fun w : ℂ => w ^ analyticOrderNatAt f 0) 0 =
        analyticOrderAt f 0 := by
      rw [show (fun w : ℂ => w ^ analyticOrderNatAt f 0) =
          (id : ℂ → ℂ) ^ analyticOrderNatAt f 0 from rfl,
        analyticOrderAt_pow analyticAt_id, analyticOrderAt_id, nsmul_eq_mul, mul_one,
        Nat.cast_analyticOrderNatAt hne]
    have hc0 : analyticOrderAt (divisorCanonicalProduct m f Set.univ) 0 = 0 :=
      hcprodA.analyticOrderAt_eq_zero.2 (by simp [divisorCanonicalProduct_zero])
    rw [hpow0, hc0, add_zero]
  · have hpowz : analyticOrderAt (fun w : ℂ => w ^ analyticOrderNatAt f 0) z = 0 :=
      hpowA.analyticOrderAt_eq_zero.2 (pow_ne_zero _ hz0)
    rw [hpowz, analyticOrderAt_divisorCanonicalProduct_eq hfan h_sum (mem_univ z) hz0 hne,
      zero_add]

/-- For a nontrivial entire function `f` satisfying canonical-product summability,
`hadamardDenom m f` has the exact same zero set as `f`. -/
theorem hadamardDenom_eq_zero_iff {m : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ w : ℂ, f w ≠ 0)
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (m + 1))) {z : ℂ} :
    hadamardDenom m f z = 0 ↔ f z = 0 := by
  have hdenA := (differentiable_hadamardDenom m f h_sum).analyticAt z
  rw [← not_iff_not]
  change hadamardDenom m f z ≠ 0 ↔ f z ≠ 0
  rw [← hdenA.analyticOrderAt_eq_zero, ← (hf.analyticAt z).analyticOrderAt_eq_zero,
    analyticOrderAt_hadamardDenom_eq m hf hnot h_sum z]

/-- On `Set.univ`, `hadamardDenom m f` has the exact same divisor as any nontrivial entire function
`f`. -/
theorem divisor_hadamardDenom_eq (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ w : ℂ, f w ≠ 0)
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (m + 1))) :
    MeromorphicOn.divisor (hadamardDenom m f) Set.univ = MeromorphicOn.divisor f Set.univ := by
  ext z
  have hdenA : AnalyticOnNhd ℂ (hadamardDenom m f) Set.univ :=
    (differentiable_hadamardDenom m f h_sum).differentiableOn.analyticOnNhd isOpen_univ
  have hfA : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  rw [divisor_eq_analyticOrderNatAt hdenA (mem_univ z),
    divisor_eq_analyticOrderNatAt hfA (mem_univ z)]
  simp only [analyticOrderNatAt, analyticOrderAt_hadamardDenom_eq m hf hnot h_sum z]

private lemma divisor_hadamardQuotient_eq_zero (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (m + 1))) :
    MeromorphicOn.divisor (fun z : ℂ => f z / hadamardDenom m f z) Set.univ = 0 := by
  have hden_diff : Differentiable ℂ (hadamardDenom m f) := differentiable_hadamardDenom m f h_sum
  rcases hnot with ⟨z1, hz1⟩
  have hden1 : hadamardDenom m f z1 ≠ 0 :=
    (hadamardDenom_eq_zero_iff hf ⟨z1, hz1⟩ h_sum).not.mpr hz1
  have hden_nt : ∀ z ∈ Set.univ, meromorphicOrderAt (hadamardDenom m f) z ≠ ⊤ :=
    fun z _ => meromorphicOrderAt_ne_top_of_differentiable hden_diff ⟨z1, hden1⟩ z
  have hinv_nt : ∀ z ∈ Set.univ, meromorphicOrderAt (hadamardDenom m f)⁻¹ z ≠ ⊤ :=
    fun z hz htop => hden_nt z hz <| by
      rw [meromorphicOrderAt_inv] at htop; simpa using congrArg Neg.neg htop
  have hdiv_eq : (fun z : ℂ => f z / hadamardDenom m f z) = f * (hadamardDenom m f)⁻¹ :=
    funext fun _ => div_eq_mul_inv _ _
  rw [hdiv_eq, MeromorphicOn.divisor_mul (fun z _ => (hf.analyticAt z).meromorphicAt)
    (MeromorphicOn.inv fun z _ => (hden_diff.analyticAt z).meromorphicAt)
    (fun z _ => meromorphicOrderAt_ne_top_of_differentiable hf ⟨z1, hz1⟩ z) hinv_nt,
    MeromorphicOn.divisor_inv, divisor_hadamardDenom_eq m hf ⟨z1, hz1⟩ h_sum, add_neg_cancel]

/-- For a nontrivial entire function `f` whose nonzero divisor indices satisfy canonical-product
summability of genus `m`, there exists an entire zero-free function `H : ℂ → ℂ` with
`f z = H z * z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z` for all `z : ℂ`.
The nontriviality hypothesis `hnot` is essential because `H` is nowhere zero. -/
theorem exists_entire_nonzero_hadamardQuotient (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (m + 1))) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H z ≠ 0) ∧ ∀ z : ℂ,
      f z = H z * z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z := by
  let denom : ℂ → ℂ := hadamardDenom m f
  let q : ℂ → ℂ := fun z => f z / denom z
  have hden_diff : Differentiable ℂ denom := differentiable_hadamardDenom m f h_sum
  have hq_mero : MeromorphicOn q Set.univ := fun z _ =>
    (hf.analyticAt z).meromorphicAt.div (hden_diff.analyticAt z).meromorphicAt
  let H : ℂ → ℂ := toMeromorphicNFOn q Set.univ
  have hNF : MeromorphicNFOn H Set.univ := meromorphicNFOn_toMeromorphicNFOn q Set.univ
  have hdivH : MeromorphicOn.divisor H Set.univ = 0 := by
    rw [show H = toMeromorphicNFOn q Set.univ from rfl,
      MeromorphicOn.divisor_of_toMeromorphicNFOn hq_mero]
    exact divisor_hadamardQuotient_eq_zero m hf hnot h_sum
  have hHA : AnalyticOnNhd ℂ H Set.univ :=
    (MeromorphicNFOn.divisor_nonneg_iff_analyticOnNhd hNF).1 (by simp [hdivH])
  have hH_diff : Differentiable ℂ H := fun z => (hHA z (mem_univ z)).differentiableAt
  rcases hnot with ⟨z1, hz1⟩
  have hden1 : denom z1 ≠ 0 := (hadamardDenom_eq_zero_iff hf ⟨z1, hz1⟩ h_sum).not.mpr hz1
  have hqA1 : AnalyticAt ℂ q z1 := (hf.analyticAt z1).div (hden_diff.analyticAt z1) hden1
  have htoEq : toMeromorphicNFAt q z1 = q := toMeromorphicNFAt_eq_self.2 hqA1.meromorphicNFAt
  have hH1 : H z1 = q z1 := by
    rw [show H z1 = toMeromorphicNFOn q Set.univ z1 from rfl,
      toMeromorphicNFOn_eq_toMeromorphicNFAt hq_mero (mem_univ z1), htoEq]
  have hH1_ne : H z1 ≠ 0 := hH1 ▸ div_ne_zero hz1 hden1
  have hH_ne : ∀ z : ℂ, H z ≠ 0 := fun z hHz => by
    have hneTop := analyticOrderAt_ne_top_of_exists_ne_zero hHA isPreconnected_univ
      ⟨z1, mem_univ z1, hH1_ne⟩ (mem_univ z)
    have hdivz : (analyticOrderNatAt H z : ℤ) = 0 := by
      simpa [hdivH] using (divisor_eq_analyticOrderNatAt hHA (mem_univ z)).symm
    have hzero : analyticOrderAt H z = 0 := by
      rw [← Nat.cast_analyticOrderNatAt hneTop]; exact_mod_cast hdivz
    exact ((hHA z (mem_univ z)).analyticOrderAt_eq_zero.1 hzero) hHz
  have hlocal : f =ᶠ[𝓝 z1] fun z => H z * denom z := by
    have hden_ne : ∀ᶠ z in 𝓝 z1, denom z ≠ 0 :=
      hden_diff.continuous.continuousAt.eventually_ne hden1
    have hH_eq_q : H =ᶠ[𝓝 z1] q := by
      simpa [H, htoEq] using toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hq_mero (mem_univ z1)
    filter_upwards [hden_ne, hH_eq_q] with z hzden hHz
    rw [hHz]
    dsimp only [q]
    field_simp [hzden]
  have hglob : f = fun z => H z * denom z :=
    AnalyticOnNhd.eq_of_eventuallyEq (hf.differentiableOn.analyticOnNhd isOpen_univ)
      (hHA.mul (hden_diff.differentiableOn.analyticOnNhd isOpen_univ)) hlocal
  refine ⟨H, hH_diff, hH_ne, fun z => ?_⟩
  simpa [denom, hadamardDenom_def, mul_assoc] using congrFun hglob z

private example : hadamardDenom 0 (0 : ℂ → ℂ) 0 = 1 := by
  have h0 : analyticOrderNatAt (0 : ℂ → ℂ) 0 = 0 := by simp [analyticOrderNatAt]
  simp [hadamardDenom_def, h0]

end Cslib.ForMathlib.Complex
