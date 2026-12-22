/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity
public import CslibFrontier.Foundations.Data.Matrix.Binary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.BitString.ZModPow2
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete finite-control trapdoor regularity bounds, recovery, and refutations

Packages the Micciancio–Peikert leftover-hash trapdoor regularity bounds of
`CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity` into canonical bit-word ensembles,
unbounded (`fun _ (_ : Unit) _ => True`) and finite-control (`WithinDistinguisherControl`)
`Game.IndistinguishableWithin` security bounds, uniform strict-PPT
`ComputationallyIndistinguishable` recovery, and concrete/asymptotic parameter-and-noise refutation
witnesses (`#4088`, `#5285`).

The upper bounds are unconditional information-theoretic transfers of `CloseTo` (and hence hold
against computationally unbounded distinguishers). On the refutation side,
`genTrapRightBlockDist`, `binaryTrapdoorRangeDist`, and `genTrapRangeDist` are `noncomputable`
unbounded distinguishers (`fun _ (_ : Unit) _ => True`), whereas `genTrapTagOneWordDist`,
`binaryTrapdoorFixedRangeDist`, and `genTrapFixedRangeDist` are computable uniform strict-PPT
word distinguishers producing explicit `PolynomiallyBounded` `ControlProfile` witnesses.

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.trapdoorPublicWord`: canonical row-major `Cslib.Matrix.toBinary`
  encoding of a partitioned `[Abar | B]` matrix over `ZMod (2 ^ w)`.
* `Cslib.Crypto.LWE.Trapdoor.mulTrapdoorLaw`,
  `Cslib.Crypto.LWE.Trapdoor.mulTrapdoorWordLaw`,
  `Cslib.Crypto.LWE.Trapdoor.genTrapPublicWordLaw`: pair and binary-word ensembles for
  `(Abar, Abar * R)` and the public matrix of `genTrap`.
* `Cslib.Crypto.LWE.Trapdoor.genTrapRightBlockDist`,
  `Cslib.Crypto.LWE.Trapdoor.genTrapTagOneWordDist`,
  `Cslib.Crypto.LWE.Trapdoor.binaryTrapdoorRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.genTrapRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.binaryTrapdoorFixedRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.genTrapFixedRangeDist`: explicit tag/right-block, column-range, and
  uniform strict-PPT small-`mbar` (`n = 1, mbar = 1`) refutation distinguishers.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.map_trapdoorPublicWord_uniform`: uniform bitstring pushforward
  equality for `trapdoorPublicWord`.
* `Cslib.Crypto.LWE.Trapdoor.indistinguishableWithin_mulBinaryTrapdoor`,
  `Cslib.Crypto.LWE.Trapdoor.indistinguishableWithin_mulSampleTrapdoorMatrix`,
  `Cslib.Crypto.LWE.Trapdoor.indistinguishableWithin_genTrap`,
  `Cslib.Crypto.LWE.Trapdoor.indistinguishableWithin_mulBinaryTrapdoorWord_control`,
  `Cslib.Crypto.LWE.Trapdoor.indistinguishableWithin_mulSampleTrapdoorWord_control`,
  `Cslib.Crypto.LWE.Trapdoor.indistinguishableWithin_genTrapWord_control`: concrete statistical and
  finite-control `lhlBound` indistinguishability bounds.
* `Cslib.Crypto.LWE.Trapdoor.computationallyIndistinguishable_mulBinaryTrapdoorWord`,
  `Cslib.Crypto.LWE.Trapdoor.computationallyIndistinguishable_mulSampleTrapdoorWord`,
  `Cslib.Crypto.LWE.Trapdoor.computationallyIndistinguishable_genTrapWord`: original asymptotic
  uniform strict-PPT pseudorandomness recovery corollaries of the `CloseTo` regularity bounds and
  `negligible_lhlBound`.
* `Cslib.Crypto.LWE.Trapdoor.one_sub_le_advantage_genTrapRightBlockDist`,
  `Cslib.Crypto.LWE.Trapdoor.not_genTrap_indistinguishableWithin_of_zero`: `η = 0 ∨ mbar = 0`
  full right-block recovery break.
* `Cslib.Crypto.LWE.Trapdoor.isPPT_genTrapTagOneWordDist`,
  `Cslib.Crypto.LWE.Trapdoor.one_sub_le_advantage_genTrapTagOneWordDist`,
  `Cslib.Crypto.LWE.Trapdoor.exists_controlProfile_not_genTrap_controlWithin_of_zero`,
  `Cslib.Crypto.LWE.Trapdoor.not_computationallyIndistinguishable_genTrapWord_of_zero`: uniform
  strict-PPT break against `genTrap ... 1` whenever `1 ≤ n κ` and `η κ = 0 ∨ mbar κ = 0` (covering
  all `w κ`, nontrivial when `1 ≤ w κ`, with arbitrary `n, mbar, w, η` schedules on the
  asymptotic trailing-bit break).
* `Cslib.Crypto.LWE.Trapdoor.one_sub_le_advantage_binaryTrapdoorRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.not_mulBinaryTrapdoor_indistinguishableWithin_range`,
  `Cslib.Crypto.LWE.Trapdoor.one_sub_le_advantage_genTrapRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.not_genTrap_indistinguishableWithin_range`: parameterized column-range
  advantage lower bounds and unbounded refutations for `mbar < w * n` and
  `(2 * η + 1) ^ mbar < 2 ^ (w * n)`.
* `Cslib.Crypto.LWE.Trapdoor.isPPT_binaryTrapdoorFixedRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.one_sub_le_advantage_binaryTrapdoorFixedRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.exists_controlProfile_not_binaryTrapdoor_controlWithin_oneCol`,
  `Cslib.Crypto.LWE.Trapdoor.not_computationallyIndistinguishable_binaryTrapdoorWord_oneCol`,
  `Cslib.Crypto.LWE.Trapdoor.isPPT_genTrapFixedRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.one_sub_le_advantage_genTrapFixedRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.exists_controlProfile_not_genTrap_controlWithin_oneCol`,
  `Cslib.Crypto.LWE.Trapdoor.not_computationallyIndistinguishable_genTrapWord_oneCol`: computable
  uniform strict-PPT `(n, mbar) = (1, 1)` refutations for binary trapdoors and centered-binomial
  `genTrap` (`η = 1, H = 1`).

## Scope

* All concrete upper bounds and refutations inherit the parameter/noise setting and material
  deviations documented in `CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity`
  (power-of-two modulus `q = 2 ^ w`; uniform `{0, 1}` or centered-binomial trapdoors `R` rather than
  discrete Gaussians; no `s_1(R)` trapdoor-quality bound).
* This module adds no `IsPPT` efficiency certificate for `genTrap` itself, and
  `ComputationallyIndistinguishable` is strictly weaker than the underlying statistical `CloseTo`
  closeness.
* `computationallyIndistinguishable_genTrapWord` is an original word-level corollary of
  `closeTo_genTrap_fst_uniform` (a downstream step from `[MicciancioPeikert2012]`, Section 5.2,
  rather than its full Theorem 5.1 statement; `manual/sources.md` records `[MicciancioPeikert2012]`
  bibliographic metadata only, with internal theorem locators unverified).

## References

* [D. Micciancio, C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Section 5.2 (background reference for `GenTrap`;
  `WithinDistinguisherControl` and asymptotic word-level packaging are original formalization
  infrastructure).
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.BitString
open Cslib.Probability.ControlTime Turing.MultiTapeTM Filter
open scoped NNReal ENNReal _root_.Matrix

/-! ### Canonical trapdoor matrix words and ensembles -/

section Encodings

private def trapdoorMatrixEquiv (n mbar w : ℕ) :
    _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) ≃
      _root_.Matrix (Fin n) (Fin (mbar + n * w)) (ZMod (2 ^ w)) where
  toFun A i k :=
    (finSumFinEquiv.symm k).elim (fun j => A i (Sum.inl j))
      (fun q => A i (Sum.inr (finProdFinEquiv.symm q)))
  invFun M i x :=
    M i (finSumFinEquiv (match x with
      | Sum.inl j => Sum.inl j
      | Sum.inr p => Sum.inr (finProdFinEquiv p)))
  left_inv A := by
    ext i x
    rcases x with j | ⟨r, c⟩
    · simp
    · simp only [Sum.elim_inr, Equiv.symm_apply_apply]
  right_inv M := by
    ext i k
    rcases hk : finSumFinEquiv.symm k with j | q
    · have hk' : k = finSumFinEquiv (Sum.inl j) := (Equiv.symm_apply_eq _).mp hk
      subst hk'
      simp
    · have hk' : k = finSumFinEquiv (Sum.inr q) := (Equiv.symm_apply_eq _).mp hk
      subst hk'
      simp only [Sum.elim_inr, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private def fromColsEquiv (n mbar w : ℕ) :
    (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
        _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) ≃
      _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) where
  toFun pair := _root_.Matrix.fromCols pair.1 pair.2
  invFun A := (A.toCols₁, A.toCols₂)
  left_inv := fun ⟨_, _⟩ => by ext <;> simp
  right_inv _ := by simp

/-- Canonical row-major `Cslib.Matrix.toBinary` (LSB-first per residue) encoding of a
partitioned trapdoor matrix
`[Abar | B] : Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w))`, ordering `Sum.inl j` at
columns `0 .. mbar - 1` and `Sum.inr (r, c)` at columns `mbar + (c + w * r)` via `finSumFinEquiv`
and `finProdFinEquiv`. -/
@[expose] def trapdoorPublicWord {n mbar w : ℕ}
    (A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w))) : List Bool :=
  Cslib.Matrix.toBinary fun (i : Fin n) (k : Fin (mbar + n * w)) =>
    (finSumFinEquiv.symm k).elim (fun j => A i (Sum.inl j))
      (fun q => A i (Sum.inr (finProdFinEquiv.symm q)))

/-- Exact bit length of `trapdoorPublicWord A`. -/
@[simp] theorem length_trapdoorPublicWord {n mbar w : ℕ}
    (A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w))) :
    (trapdoorPublicWord A).length = n * (mbar + n * w) * w :=
  Cslib.Matrix.length_toBinary _

/-- Serializing a uniform `Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w))` via
`trapdoorPublicWord` yields `BitString.uniformList (n * (mbar + n * w) * w)`. -/
theorem map_trapdoorPublicWord_uniform (n mbar w : ℕ) :
    (PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)))).map
        trapdoorPublicWord =
      BitString.uniformList (n * (mbar + n * w) * w) := by
  rw [← map_toBinary_matrix_uniform,
    ← PMF.uniformOfFintype_map_equiv (trapdoorMatrixEquiv n mbar w),
    PMF.map_comp]
  rfl

private theorem map_fromCols_trapdoorPublicWord_uniform (n mbar w : ℕ) :
    (PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)))).map
        (fun pair => trapdoorPublicWord (_root_.Matrix.fromCols pair.1 pair.2)) =
      BitString.uniformList (n * (mbar + n * w) * w) := by
  rw [← map_trapdoorPublicWord_uniform, ← PMF.uniformOfFintype_map_equiv (fromColsEquiv n mbar w),
    PMF.map_comp]
  rfl

/-- Reading a left-block entry `(i, j)` of `trapdoorPublicWord A` recovers `A i (Sum.inl j)`. -/
theorem binaryEntry_trapdoorPublicWord_inl {n mbar w : ℕ}
    (A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)))
    (i : Fin n) (j : Fin mbar) :
    (Cslib.Matrix.binaryEntry (mbar + n * w) w (trapdoorPublicWord A) i.val j.val :
        ZMod (2 ^ w)) =
      A i (Sum.inl j) := by
  have h := Cslib.Matrix.binaryEntry_toBinary (trapdoorMatrixEquiv n mbar w A) i
    (Fin.castAdd (n * w) j)
  have heq : (finSumFinEquiv.symm (Fin.castAdd (n * w) j) : Fin mbar ⊕ Fin (n * w)) =
      Sum.inl j := (Equiv.symm_apply_eq _).mpr rfl
  refine h.trans ?_
  change (finSumFinEquiv.symm (Fin.castAdd (n * w) j)).elim _ _ = _
  rw [heq]
  rfl

/-- Reading a right-block entry `(i, mbar + (c + w * r))` of `trapdoorPublicWord A` recovers
`A i (Sum.inr (r, c))`. -/
theorem binaryEntry_trapdoorPublicWord_inr {n mbar w : ℕ}
    (A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)))
    (i : Fin n) (r : Fin n) (c : Fin w) :
    (Cslib.Matrix.binaryEntry (mbar + n * w) w (trapdoorPublicWord A) i.val
        (mbar + (c.val + w * r.val)) : ZMod (2 ^ w)) =
      A i (Sum.inr (r, c)) := by
  have h := Cslib.Matrix.binaryEntry_toBinary (trapdoorMatrixEquiv n mbar w A) i
    (Fin.natAdd mbar (finProdFinEquiv (r, c)))
  have heq : (finSumFinEquiv.symm (Fin.natAdd mbar (finProdFinEquiv (r, c))) :
      Fin mbar ⊕ Fin (n * w)) = Sum.inr (finProdFinEquiv (r, c)) :=
    (Equiv.symm_apply_eq _).mpr rfl
  refine h.trans ?_
  change (finSumFinEquiv.symm (Fin.natAdd mbar (finProdFinEquiv (r, c)))).elim _ _ = _
  rw [heq, Sum.elim_inr, Equiv.symm_apply_apply]

/-- Joint pair law `(Abar, Abar * R)` for uniform `Abar` and trapdoor sampler `trapS`. -/
@[expose] noncomputable def mulTrapdoorLaw (n mbar w : ℕ)
    (trapS : ProbComp (_root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)) :
    PMF (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
      _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) :=
  (PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))).bind fun Abar =>
    (ProbComp.eval trapS).map fun R => (Abar, Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w)))

/-- Canonical word law for `(Abar, Abar * R)` serialized as `[Abar | Abar * R]`. -/
@[expose] noncomputable def mulTrapdoorWordLaw (n mbar w : ℕ)
    (trapS : ProbComp (_root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)) : PMF (List Bool) :=
  (mulTrapdoorLaw n mbar w trapS).map fun pair =>
    trapdoorPublicWord (_root_.Matrix.fromCols pair.1 pair.2)

/-- Canonical public-matrix word law for `genTrap n mbar w η H`. -/
@[expose] noncomputable def genTrapPublicWordLaw (n mbar w η : ℕ)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) : PMF (List Bool) :=
  (ProbComp.eval (genTrap n mbar w η H)).map fun out => trapdoorPublicWord out.1

end Encodings

/-! ### Statistical, finite-control, and asymptotic regularity bounds -/

section ConcreteBounds

private theorem indistinguishableWithin_of_closeTo_family {Adversary : Type*}
    {α : ℕ → Type} {real ideal : ∀ κ, PMF (α κ)}
    {evalGame : Adversary → ∀ κ, α κ → Game} {ε : ℕ → ℝ≥0}
    (hclose : ∀ κ, CloseTo (real κ) (ideal κ) (ε κ)) :
    Game.IndistinguishableWithin
      (fun D κ => (real κ).bind (evalGame D κ))
      (fun D κ => (ideal κ).bind (evalGame D κ))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun κ _ => ε κ) := fun κ _ D _ =>
  Game.advantage_bind_le_of_closeTo (hclose κ) (evalGame D κ)

private theorem indistinguishableWithin_word_of_closeTo {n mbar w : ℕ → ℕ}
    {real : ℕ → PMF (List Bool)} {ε : ℕ → ℝ≥0}
    (hclose : ∀ κ, CloseTo (real κ) (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ))
      (ε κ)) :
    Game.IndistinguishableWithin
      (fun (D : Cslib.Crypto.Distinguisher) κ => distinguishingGame (real κ) (D κ))
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) (D κ))
      WithinDistinguisherControl (fun κ _ => ε κ) := fun κ _ D _ =>
  Game.advantage_bind_le_of_closeTo (hclose κ) fun word => ProbComp.eval (D κ word)

private theorem computationallyIndistinguishable_of_eventually_closeTo_lhl
    {n mbar w η : ℕ → ℕ} {real : ℕ → PMF (List Bool)}
    (hcount : PolynomiallyBounded fun κ => n κ * w κ)
    (hmargin : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ)
    (hη : ∀ᶠ κ in atTop, 1 ≤ η κ)
    (hclose : ∀ κ, 1 ≤ η κ →
      CloseTo (real κ) (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ))
        (lhlBound (n κ) (mbar κ) (w κ))) :
    ComputationallyIndistinguishable real
      (fun κ => BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) := by
  refine indistinguishable_of_controlWithin (ε := fun κ _ =>
      if 1 ≤ η κ then lhlBound (n κ) (mbar κ) (w κ) else 1) (fun κ _ D _ => ?_) (fun _ _ => ?_)
  · dsimp only
    split_ifs with h
    · exact Game.advantage_bind_le_of_closeTo (hclose κ h) _
    · exact Game.advantage_le_one _ _
  · exact negligible_of_eventually_le (negligible_lhlBound hcount hmargin)
      (hη.mono fun κ h => by simp [h])

private theorem closeTo_mulBinaryTrapdoorWord (n mbar w : ℕ) :
    CloseTo (mulTrapdoorWordLaw n mbar w (sampleBinaryTrapdoor mbar n w))
      (BitString.uniformList (n * (mbar + n * w) * w)) (lhlBound n mbar w) := by
  simpa only [mulTrapdoorWordLaw, mulTrapdoorLaw, map_fromCols_trapdoorPublicWord_uniform] using
    (closeTo_mul_binaryTrapdoor_uniform n mbar w).map
      (fun pair => trapdoorPublicWord (_root_.Matrix.fromCols pair.1 pair.2))

private theorem closeTo_mulSampleTrapdoorWord (n mbar w : ℕ) {η : ℕ} (hη : 1 ≤ η) :
    CloseTo (mulTrapdoorWordLaw n mbar w (sampleTrapdoorMatrix mbar n w η))
      (BitString.uniformList (n * (mbar + n * w) * w)) (lhlBound n mbar w) := by
  simpa only [mulTrapdoorWordLaw, mulTrapdoorLaw, map_fromCols_trapdoorPublicWord_uniform] using
    (closeTo_mul_sampleTrapdoorMatrix_uniform n mbar w hη).map
      (fun pair => trapdoorPublicWord (_root_.Matrix.fromCols pair.1 pair.2))

private theorem closeTo_genTrapWord (n mbar w : ℕ) {η : ℕ} (hη : 1 ≤ η)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    CloseTo (genTrapPublicWordLaw n mbar w η H)
      (BitString.uniformList (n * (mbar + n * w) * w)) (lhlBound n mbar w) := by
  simpa only [genTrapPublicWordLaw, PMF.map_comp, Function.comp_def,
    map_trapdoorPublicWord_uniform] using
    (closeTo_genTrap_fst_uniform n mbar w hη H).map trapdoorPublicWord

/-- Unbounded concrete leftover-hash regularity bound for `(Abar, Abar * R)` with binary
trapdoors `sampleBinaryTrapdoor`. -/
theorem indistinguishableWithin_mulBinaryTrapdoor (n mbar w : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (D : ∀ κ, (_root_.Matrix (Fin (n κ)) (Fin (mbar κ)) (ZMod (2 ^ w κ)) ×
            _root_.Matrix (Fin (n κ)) (Fin (n κ) × Fin (w κ)) (ZMod (2 ^ w κ))) → Game) κ =>
        (mulTrapdoorLaw (n κ) (mbar κ) (w κ)
          (sampleBinaryTrapdoor (mbar κ) (n κ) (w κ))).bind (D κ))
      (fun D κ => (PMF.uniformOfFintype _).bind (D κ))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun κ _ => lhlBound (n κ) (mbar κ) (w κ)) :=
  indistinguishableWithin_of_closeTo_family fun κ =>
    closeTo_mul_binaryTrapdoor_uniform (n κ) (mbar κ) (w κ)

/-- Unbounded concrete leftover-hash regularity bound for `(Abar, Abar * R)` with centered-binomial
trapdoors `sampleTrapdoorMatrix` (`1 ≤ η κ`). -/
theorem indistinguishableWithin_mulSampleTrapdoorMatrix (n mbar w η : ℕ → ℕ)
    (hη : ∀ κ, 1 ≤ η κ) :
    Game.IndistinguishableWithin
      (fun (D : ∀ κ, (_root_.Matrix (Fin (n κ)) (Fin (mbar κ)) (ZMod (2 ^ w κ)) ×
            _root_.Matrix (Fin (n κ)) (Fin (n κ) × Fin (w κ)) (ZMod (2 ^ w κ))) → Game) κ =>
        (mulTrapdoorLaw (n κ) (mbar κ) (w κ)
          (sampleTrapdoorMatrix (mbar κ) (n κ) (w κ) (η κ))).bind (D κ))
      (fun D κ => (PMF.uniformOfFintype _).bind (D κ))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun κ _ => lhlBound (n κ) (mbar κ) (w κ)) :=
  indistinguishableWithin_of_closeTo_family fun κ =>
    closeTo_mul_sampleTrapdoorMatrix_uniform (n κ) (mbar κ) (w κ) (hη κ)

/-- Unbounded concrete regularity bound comparing the public matrix of `genTrap` against
`genTrapIdeal` whenever `∀ κ, 1 ≤ η κ`. -/
theorem indistinguishableWithin_genTrap (n mbar w η : ℕ → ℕ)
    (H : ∀ κ, _root_.Matrix (Fin (n κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (hη : ∀ κ, 1 ≤ η κ) :
    Game.IndistinguishableWithin
      (fun (D : ∀ κ, _root_.Matrix (Fin (n κ)) (Fin (mbar κ) ⊕ (Fin (n κ) × Fin (w κ)))
            (ZMod (2 ^ w κ)) → Game) κ =>
        ((ProbComp.eval (genTrap (n κ) (mbar κ) (w κ) (η κ) (H κ))).map Prod.fst).bind (D κ))
      (fun D κ => (ProbComp.eval (genTrapIdeal (n κ) (mbar κ) (w κ) (H κ))).bind (D κ))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun κ _ => lhlBound (n κ) (mbar κ) (w κ)) :=
  indistinguishableWithin_of_closeTo_family fun κ =>
    closeTo_genTrap_fst_genTrapIdeal (n κ) (mbar κ) (w κ) (hη κ) (H κ)

/-- Finite-control (`WithinDistinguisherControl`) word-level regularity bound for `(Abar, Abar * R)`
with binary trapdoors `sampleBinaryTrapdoor`. -/
theorem indistinguishableWithin_mulBinaryTrapdoorWord_control (n mbar w : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame
          (mulTrapdoorWordLaw (n κ) (mbar κ) (w κ)
            (sampleBinaryTrapdoor (mbar κ) (n κ) (w κ))) (D κ))
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) (D κ))
      WithinDistinguisherControl (fun κ _ => lhlBound (n κ) (mbar κ) (w κ)) :=
  indistinguishableWithin_word_of_closeTo fun κ =>
    closeTo_mulBinaryTrapdoorWord (n κ) (mbar κ) (w κ)

/-- Finite-control (`WithinDistinguisherControl`) word-level regularity bound for `(Abar, Abar * R)`
with centered-binomial trapdoors `sampleTrapdoorMatrix` (`1 ≤ η κ`). -/
theorem indistinguishableWithin_mulSampleTrapdoorWord_control (n mbar w η : ℕ → ℕ)
    (hη : ∀ κ, 1 ≤ η κ) :
    Game.IndistinguishableWithin
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame
          (mulTrapdoorWordLaw (n κ) (mbar κ) (w κ)
            (sampleTrapdoorMatrix (mbar κ) (n κ) (w κ) (η κ))) (D κ))
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) (D κ))
      WithinDistinguisherControl (fun κ _ => lhlBound (n κ) (mbar κ) (w κ)) :=
  indistinguishableWithin_word_of_closeTo fun κ =>
    closeTo_mulSampleTrapdoorWord (n κ) (mbar κ) (w κ) (hη κ)

/-- Finite-control (`WithinDistinguisherControl`) word-level regularity bound for the public
matrix of `genTrap` whenever `∀ κ, 1 ≤ η κ`. -/
theorem indistinguishableWithin_genTrapWord_control (n mbar w η : ℕ → ℕ)
    (H : ∀ κ, _root_.Matrix (Fin (n κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (hη : ∀ κ, 1 ≤ η κ) :
    Game.IndistinguishableWithin
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (genTrapPublicWordLaw (n κ) (mbar κ) (w κ) (η κ) (H κ)) (D κ))
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) (D κ))
      WithinDistinguisherControl (fun κ _ => lhlBound (n κ) (mbar κ) (w κ)) :=
  indistinguishableWithin_word_of_closeTo fun κ =>
    closeTo_genTrapWord (n κ) (mbar κ) (w κ) (hη κ) (H κ)

/-- Asymptotic uniform strict-PPT pseudorandomness recovery for `(Abar, Abar * R)` with binary
trapdoors from finite-control regularity bounds and `negligible_lhlBound`. -/
theorem computationallyIndistinguishable_mulBinaryTrapdoorWord {n mbar w : ℕ → ℕ}
    (hcount : PolynomiallyBounded fun κ => n κ * w κ)
    (hmargin : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ) :
    ComputationallyIndistinguishable
      (fun κ =>
        mulTrapdoorWordLaw (n κ) (mbar κ) (w κ) (sampleBinaryTrapdoor (mbar κ) (n κ) (w κ)))
      (fun κ => BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) :=
  indistinguishable_of_controlWithin
    (indistinguishableWithin_mulBinaryTrapdoorWord_control n mbar w)
    fun _ _ => negligible_lhlBound hcount hmargin

/-- Asymptotic uniform strict-PPT pseudorandomness recovery for `(Abar, Abar * R)` with
centered-binomial trapdoors whenever `n κ * w κ` is polynomially bounded (`hcount`),
`w κ * n κ + 2 * κ ≤ mbar κ` holds eventually (`hmargin`), and `1 ≤ η κ` holds eventually (`hη`). -/
theorem computationallyIndistinguishable_mulSampleTrapdoorWord {n mbar w η : ℕ → ℕ}
    (hcount : PolynomiallyBounded fun κ => n κ * w κ)
    (hmargin : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ)
    (hη : ∀ᶠ κ in atTop, 1 ≤ η κ) :
    ComputationallyIndistinguishable
      (fun κ =>
        mulTrapdoorWordLaw (n κ) (mbar κ) (w κ)
          (sampleTrapdoorMatrix (mbar κ) (n κ) (w κ) (η κ)))
      (fun κ => BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) :=
  computationallyIndistinguishable_of_eventually_closeTo_lhl hcount hmargin hη fun κ h =>
    closeTo_mulSampleTrapdoorWord (n κ) (mbar κ) (w κ) h

/-- Original asymptotic uniform strict-PPT pseudorandomness corollary of
`closeTo_genTrap_fst_uniform` (a downstream step after `[MicciancioPeikert2012]`, Section 5.2;
see module `Scope` for deviations) whenever `n κ * w κ` is polynomially bounded,
`w κ * n κ + 2 * κ ≤ mbar κ` eventually, and `1 ≤ η κ` eventually. -/
theorem computationallyIndistinguishable_genTrapWord {n mbar w η : ℕ → ℕ}
    (H : ∀ κ, _root_.Matrix (Fin (n κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (hcount : PolynomiallyBounded fun κ => n κ * w κ)
    (hmargin : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ)
    (hη : ∀ᶠ κ in atTop, 1 ≤ η κ) :
    ComputationallyIndistinguishable
      (fun κ => genTrapPublicWordLaw (n κ) (mbar κ) (w κ) (η κ) (H κ))
      (fun κ => BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) :=
  computationallyIndistinguishable_of_eventually_closeTo_lhl hcount hmargin hη fun κ h =>
    closeTo_genTrapWord (n κ) (mbar κ) (w κ) h (H κ)

end ConcreteBounds

/-! ### Concrete lower-bound and boundary refutation witnesses -/

section Refutations

private theorem mem_genTrap_support {n mbar w η : ℕ}
    {H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))}
    {out : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) ×
      _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    (hout : out ∈ (ProbComp.eval (genTrap n mbar w η H)).support) :
    ∃ Abar R, (∀ j p, (R j p).natAbs ≤ η) ∧ out = (taggedMatrix w Abar R H, R) := by
  rcases out with ⟨A, R⟩
  simp only [genTrap, ProbComp.eval_bind, ProbComp.eval_pure, eval_sampleMatrix,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, mem_support_sampleTrapdoorMatrix_iff,
    Prod.mk.injEq] at hout
  obtain ⟨Abar, -, R', hR, h1, h2⟩ := hout
  exact ⟨Abar, R', hR, Prod.ext h1 h2⟩

private theorem genTrap_zero_mul_eq {n mbar w η : ℕ}
    (hzero : η = 0 ∨ mbar = 0)
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (hR : ∀ j p, (R j p).natAbs ≤ η) :
    Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w)) = 0 := by
  ext i p
  rcases hzero with rfl | rfl
  · have h0 : R = 0 := by
      ext j q
      exact Int.natAbs_eq_zero.mp (Nat.le_zero.mp (hR j q))
    subst h0
    simp
  · simp

private theorem not_computationallyIndistinguishable_of_one_sub_div_two_pow
    {w : ℕ → ℕ} {real ideal : ℕ → PMF (List Bool)}
    {D : Cslib.Crypto.Distinguisher} (hD : IsPPT encBool D)
    {q k : ℕ} (hq : (q : ℝ≥0) < (2 : ℝ≥0) ^ k)
    (hfreq : ∃ᶠ κ in atTop,
      k ≤ w κ ∧
        (1 : ℝ≥0) - (q : ℝ≥0) / (2 : ℝ≥0) ^ w κ ≤
          Game.advantage (distinguishingGame (real κ) (D κ)) (distinguishingGame (ideal κ) (D κ))) :
    ¬ ComputationallyIndistinguishable real ideal := by
  intro hind
  have hc : 0 < (1 : ℝ≥0) - (q : ℝ≥0) / (2 : ℝ≥0) ^ k :=
    tsub_pos_of_lt ((div_lt_one (by positivity)).2 hq)
  refine not_negligible_of_frequently_ge hc.ne' (hfreq.mono fun κ ⟨hwk, hadv⟩ => ?_) (hind D hD)
  dsimp only
  have h2pow : (2 : ℝ≥0) ^ k ≤ (2 : ℝ≥0) ^ w κ := pow_le_pow_right₀ (by norm_num) hwk
  have hle : (q : ℝ≥0) / (2 : ℝ≥0) ^ w κ ≤ (q : ℝ≥0) / (2 : ℝ≥0) ^ k :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h2pow
  exact (tsub_le_tsub_left hle 1).trans hadv

/-! #### 1. Zero-noise (`η = 0`) and zero-width (`mbar = 0`) collapse -/

/-- Typed unbounded right-block distinguisher testing `A.toCols₂ = H * gadgetMatrix w`. -/
noncomputable def genTrapRightBlockDist (n mbar w : ℕ)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) → Game :=
  fun A => PMF.pure (decide (A.toCols₂ = H * gadgetMatrix w))

private theorem genTrapRightBlockDist_ideal_le (n mbar w : ℕ)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    Game.succProbability
        ((ProbComp.eval (genTrapIdeal n mbar w H)).bind (genTrapRightBlockDist n mbar w H)) ≤
      ((2 : ℝ≥0) ^ (w * (n * (n * w))))⁻¹ := by
  have hlaw :
      ((ProbComp.eval (genTrapIdeal n mbar w H)).bind (genTrapRightBlockDist n mbar w H)) =
        (PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)))).bind
          fun B => PMF.pure (decide (B = H * gadgetMatrix w)) := by
    rw [eval_genTrapIdeal_eq_uniform,
      ← PMF.uniformOfFintype_bind_bijective (fromColsEquiv n mbar w).bijective fun _ => rfl,
      ← PMF.uniformOfFintype_prod_map_snd
        (α := _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
        (β := _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))),
      PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun pair => by
      simp only [Function.comp_def, genTrapRightBlockDist, fromColsEquiv, Equiv.coe_fn_mk,
        _root_.Matrix.toCols₂_fromCols]
      rfl)
  rw [← ENNReal.coe_le_coe, hlaw, Game.coe_succProbability_ennreal,
    PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply]
  have hcard :
      Fintype.card (_root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) =
        2 ^ (w * (n * (n * w))) := by
    change Fintype.card (Fin n → Fin n × Fin w → ZMod (2 ^ w)) = _
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    rw [← pow_mul, ← pow_mul, mul_comm (n * w) n]
  rw [hcard]
  push_cast
  exact le_rfl

/-- Explicit `1 - 2 ^ (-(w * (n * (n * w))))` advantage lower bound for
`genTrapRightBlockDist` whenever `η = 0` or `mbar = 0`. -/
theorem one_sub_le_advantage_genTrapRightBlockDist {n mbar w η : ℕ}
    (hzero : η = 0 ∨ mbar = 0)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    (1 : ℝ≥0) - ((2 : ℝ≥0) ^ (w * (n * (n * w))))⁻¹ ≤
      Game.advantage
        (((ProbComp.eval (genTrap n mbar w η H)).map Prod.fst).bind
          (genTrapRightBlockDist n mbar w H))
        ((ProbComp.eval (genTrapIdeal n mbar w H)).bind (genTrapRightBlockDist n mbar w H)) := by
  classical
  have hreal :
      Game.succProbability
          (((ProbComp.eval (genTrap n mbar w η H)).map Prod.fst).bind
            (genTrapRightBlockDist n mbar w H)) = 1 := by
    refine Game.succProbability_eq_one_iff.mpr
      (PMF.bind_eq_pure_of_forall_mem_support fun A hA => ?_)
    rw [PMF.mem_support_map_iff] at hA
    rcases hA with ⟨out, hout, rfl⟩
    obtain ⟨Abar, R, hR, hEq⟩ := mem_genTrap_support hout
    rw [hEq]
    have hmul := genTrap_zero_mul_eq hzero Abar R hR
    simp [genTrapRightBlockDist, taggedMatrix, taggedRightBlock, hmul]
  exact Game.tsub_le_advantage_of_le hreal.ge (genTrapRightBlockDist_ideal_le n mbar w H)

/-- Any unbounded `Game.IndistinguishableWithin` claim comparing `genTrap` and `genTrapIdeal`
below `1 - 2 ^ (-(w κ * (n κ * (n κ * w κ))))` is refuted when `η κ = 0 ∨ mbar κ = 0`. -/
theorem not_genTrap_indistinguishableWithin_of_zero {n mbar w η : ℕ → ℕ}
    {H : ∀ κ, _root_.Matrix (Fin (n κ)) (Fin (n κ)) (ZMod (2 ^ w κ))}
    {ε : ℕ → Unit → ℝ≥0} (κ : ℕ) (hzero : η κ = 0 ∨ mbar κ = 0)
    (hlt : ε κ () < 1 - ((2 : ℝ≥0) ^ (w κ * (n κ * (n κ * w κ))))⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun (D : ∀ κ, _root_.Matrix (Fin (n κ)) (Fin (mbar κ) ⊕ (Fin (n κ) × Fin (w κ)))
              (ZMod (2 ^ w κ)) → Game) κ =>
          ((ProbComp.eval (genTrap (n κ) (mbar κ) (w κ) (η κ) (H κ))).map Prod.fst).bind (D κ))
        (fun D κ => (ProbComp.eval (genTrapIdeal (n κ) (mbar κ) (w κ) (H κ))).bind (D κ))
        (fun (_ : ℕ) (_ : Unit) _ => True) ε :=
  Game.IndistinguishableWithin.not_of_lt κ ()
    (fun k => genTrapRightBlockDist (n k) (mbar k) (w k) (H k)) trivial
    (lt_of_lt_of_le hlt (one_sub_le_advantage_genTrapRightBlockDist hzero (H κ)))

/-- Computable uniform strict-PPT word distinguisher for `genTrap ... 1` (effective for
`1 ≤ w κ`; at `w κ = 0`, `binaryEntry 0 0 word.reverse 0 0 == 1` returns `false`): tests whether
the reversed trailing `w κ`-bit entry encodes `1` (the reverse of `false ^ (w κ - 1) ++ [true]`,
matching `2 ^ (w κ - 1)` modulo `2 ^ w κ` at the final matrix entry without depending on `mbar`). -/
def genTrapTagOneWordDist (w : ℕ → ℕ) : Cslib.Crypto.Distinguisher :=
  fun κ word => pure (Cslib.Matrix.binaryEntry 0 (w κ) word.reverse 0 0 == 1)

/-- `genTrapTagOneWordDist w` is uniform strict PPT whenever `w` is unary polynomial-time
computable (`hw`). -/
theorem isPPT_genTrapTagOneWordDist {w : ℕ → ℕ}
    (hw : ComputableInPolyTime w encUnary encUnary) :
    IsPPT encBool (genTrapTagOneWordDist w) :=
  open ComputableInPolyTime in
  (beq (matrixBinaryEntry (const 0) (hw.comp' (fst encUnary encBits))
      (bitsReverse.comp' (snd encUnary encBits)) (const 0) (const 0)) (const 1)).isPPTOn

private theorem zmod_eq_nat_iff_lt {m u k : ℕ} (hu : u < m) :
    (u : ZMod m) = (k : ZMod m) ↔ u = k % m := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu]

private theorem binaryValue_cons_replicate_false (k : ℕ) :
    Cslib.BitString.binaryValue (true :: List.replicate k false) = 2 ^ k := by
  have hfold (n a : ℕ) :
      (List.replicate n false).foldl (fun value bit => 2 * value + bit.toNat) a = 2 ^ n * a := by
    induction n generalizing a with
    | zero => simp only [List.replicate_zero, List.foldl_nil, pow_zero, one_mul]
    | succ n ih =>
      simp only [List.replicate_succ, List.foldl_cons, Bool.toNat_false, add_zero, ih,
        pow_succ, mul_assoc, mul_left_comm _ 2]
  simp only [Cslib.BitString.binaryValue, List.foldl_cons, Bool.toNat_true, mul_zero, zero_add,
    hfold, mul_one]

private theorem binaryEntry_zero_foldr_eq {w : ℕ} {u : List Bool} (hw : w ≤ u.length) :
    Cslib.Matrix.binaryEntry 0 w u 0 0 = (u.take w).foldr Nat.bit 0 := by
  simp [Cslib.Matrix.binaryEntry, Cslib.BitString.listRow, List.take_append_of_le_length hw]

private theorem genTrap_lastBlock_reverse_eq {n mbar w η : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (hzero : η = 0 ∨ mbar = 0) (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) (hR : ∀ j p, (R j p).natAbs ≤ η) :
    let cols := mbar + n * w
    let word := trapdoorPublicWord (taggedMatrix w Abar R 1)
    let k := (n * cols - 1) * w
    word.length = k + w ∧
      (word.drop k).reverse = true :: List.replicate (w - 1) false := by
  intro cols word k
  have hcols : 1 ≤ cols := Nat.le_add_left_of_le (Nat.mul_pos hn hw)
  have hmul_pos : 1 ≤ n * cols := Nat.mul_pos hn hcols
  have hlen : word.length = n * cols * w := length_trapdoorPublicWord _
  have hk_add : k + w = n * cols * w := by
    dsimp [k]
    rw [← Nat.add_one_mul (n * cols - 1) w, Nat.sub_add_cancel hmul_pos]
  have hlen_kw : word.length = k + w := hlen.trans hk_add.symm
  refine ⟨hlen_kw, ?_⟩
  have hdrop_len : (word.drop k).length = w := by
    rw [List.length_drop, hlen_kw]
    omega
  have hrev_len : (word.drop k).reverse.length = w := by
    rw [List.length_reverse, hdrop_len]
  have hidx : (n - 1) * cols + (cols - 1) = n * cols - 1 := by
    rw [← Nat.add_sub_assoc hcols, ← Nat.add_one_mul (n - 1) cols, Nat.sub_add_cancel hn]
  have hentry : Cslib.Matrix.binaryEntry cols w word (n - 1) (cols - 1) =
      (word.drop k).foldr Nat.bit 0 := by
    rw [Cslib.Matrix.binaryEntry, hidx, Cslib.BitString.listRow]
    rw [show (n * cols - 1) * w = k from rfl, List.take_append_of_le_length hdrop_len.ge,
      List.take_of_length_le hdrop_len.le]
  have hcol_eq : mbar + ((w - 1) + w * (n - 1)) = cols - 1 := by
    have h1 : (w - 1) + w * (n - 1) = n * w - 1 := by
      rw [Nat.add_comm (w - 1), ← Nat.add_sub_assoc hw, ← Nat.mul_add_one,
        Nat.sub_add_cancel hn, Nat.mul_comm]
    dsimp [cols]
    rw [h1, Nat.add_sub_assoc (Nat.mul_pos hn hw)]
  have hinr := binaryEntry_trapdoorPublicWord_inr (taggedMatrix w Abar R 1)
    ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    ⟨w - 1, Nat.sub_lt hw Nat.one_pos⟩
  have hmul := genTrap_zero_mul_eq hzero Abar R hR
  have hpow_lt : 2 ^ (w - 1) < 2 ^ w :=
    pow_lt_pow_right₀ (by norm_num) (Nat.sub_lt hw Nat.one_pos)
  have hentry_val : (word.drop k).foldr Nat.bit 0 = 2 ^ (w - 1) := by
    rw [← hentry]
    have hz : (Cslib.Matrix.binaryEntry cols w word (n - 1) (cols - 1) : ZMod (2 ^ w)) =
        ((2 ^ (w - 1) : ℕ) : ZMod (2 ^ w)) := by
      have hinr' : (Cslib.Matrix.binaryEntry cols w word (n - 1) (cols - 1) : ZMod (2 ^ w)) =
          taggedMatrix w Abar R 1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
            (Sum.inr (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩,
              ⟨w - 1, Nat.sub_lt hw Nat.one_pos⟩)) := by
        simpa [cols, word, hcol_eq] using hinr
      rw [hinr']
      simp [taggedMatrix, taggedRightBlock, hmul, gadgetMatrix]
    exact ((zmod_eq_nat_iff_lt (Cslib.Matrix.binaryEntry_lt _ _ _ _ _)).mp hz).trans
      (Nat.mod_eq_of_lt hpow_lt)
  have hbin : Cslib.BitString.binaryValue (word.drop k).reverse =
      Cslib.BitString.binaryValue (true :: List.replicate (w - 1) false) := by
    rw [binaryValue_cons_replicate_false, ← hentry_val]
    simp [Cslib.BitString.binaryValue, List.foldl_reverse, ← Nat.bit_val]
  exact Cslib.BitString.binaryValue_injective_of_length_eq
    (by simp [hrev_len, Nat.sub_add_cancel hw]) hbin

private theorem genTrapTagOneWordDist_uniform_le {n mbar w : ℕ → ℕ} (κ : ℕ)
    (hn0 : 0 < n κ) (hw0 : 0 < w κ) :
    Game.succProbability
        (distinguishingGame (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ))
          (genTrapTagOneWordDist w κ)) ≤
      ((2 : ℝ≥0) ^ w κ)⁻¹ := by
  have : Fact (1 < 2 ^ w κ) := ⟨one_lt_pow₀ (by norm_num) hw0.ne'⟩
  have hlaw :
      distinguishingGame (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ))
          (genTrapTagOneWordDist w κ) =
        (PMF.uniformOfFintype (ZMod (2 ^ w κ))).bind fun x => PMF.pure (decide (x = 1)) := by
    let L := n κ * (mbar κ + n κ * w κ) * w κ
    have hwL : w κ ≤ L := by
      simpa [L, one_mul] using
        Nat.mul_le_mul_right (w κ) (Nat.mul_pos hn0 (Nat.add_pos_right _ (Nat.mul_pos hn0 hw0)))
    have hrev : (BitString.uniformList L).map List.reverse = BitString.uniformList L :=
      BitString.uniformList_map_of_bijective List.reverse List.reverse_involutive.bijective
        (fun _ => by simp) L
    trans ((BitString.uniformList L).map (List.take (w κ))).bind fun s =>
        PMF.pure (decide (s.foldr Nat.bit 0 = 1))
    · rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
      conv_lhs => rw [← hrev, PMF.bind_map]
      rw [PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
      dsimp only [Function.comp_def, genTrapTagOneWordDist]
      rw [List.reverse_reverse,
        binaryEntry_zero_foldr_eq (BitString.length_of_mem_support_uniformList hu ▸ hwL)]
      exact congrArg PMF.pure (Bool.eq_iff_iff.mpr (by simp))
    · rw [BitString.uniformList_take hwL, ← BitString.uniformOfFintype_map_lowBits (w κ),
        PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun x _ => congrArg PMF.pure ?_
      dsimp only [Function.comp_def]
      rw [show (BitString.lowBits (w κ) x.val).foldr Nat.bit 0 = x.val from
        Nat.foldr_bit_testBit (Nat.size_le.2 x.val_lt)]
      exact decide_eq_decide.mpr
        ⟨fun h => by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_one],
         fun h => by subst h; exact ZMod.val_one (2 ^ w κ)⟩
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, hlaw,
    Probability.PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply, ZMod.card]
  simp

/-- Explicit `1 - (2 ^ w κ)⁻¹` distinguishing advantage lower bound for `genTrapTagOneWordDist w`
against `genTrap (n κ) (mbar κ) (w κ) (η κ) 1` when `η κ = 0 ∨ mbar κ = 0` and `1 ≤ n κ` (bound
holds for all `w κ`, trivial `0` at `w κ = 0`). -/
theorem one_sub_le_advantage_genTrapTagOneWordDist {n mbar w η : ℕ → ℕ} (κ : ℕ)
    (hn : 1 ≤ n κ) (hzero : η κ = 0 ∨ mbar κ = 0) :
    (1 : ℝ≥0) - ((2 : ℝ≥0) ^ w κ)⁻¹ ≤
      Game.advantage
        (distinguishingGame (genTrapPublicWordLaw (n κ) (mbar κ) (w κ) (η κ) 1)
          (genTrapTagOneWordDist w κ))
        (distinguishingGame (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ))
          (genTrapTagOneWordDist w κ)) := by
  rcases Nat.eq_zero_or_pos (w κ) with hw0 | hw
  · simp [hw0]
  · have hreal : Game.succProbability
        (distinguishingGame (genTrapPublicWordLaw (n κ) (mbar κ) (w κ) (η κ) 1)
          (genTrapTagOneWordDist w κ)) = 1 := by
      refine Game.succProbability_eq_one_iff.mpr ?_
      rw [distinguishingGame_eq_bind, genTrapPublicWordLaw, PMF.monad_bind_eq_bind, PMF.bind_map]
      refine PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
      obtain ⟨Abar, R, hR, hEq⟩ := mem_genTrap_support hout
      obtain ⟨hlen, hlast⟩ := genTrap_lastBlock_reverse_eq hn hw hzero Abar R hR
      have htake_rev :
          (trapdoorPublicWord (taggedMatrix (w κ) Abar R 1)).reverse.take (w κ) =
            true :: List.replicate (w κ - 1) false := by
        conv_lhs =>
          rw [← List.take_append_drop ((n κ * (mbar κ + n κ * w κ) - 1) * w κ)
            (trapdoorPublicWord _), List.reverse_append, hlast]
        rw [List.take_append_of_le_length (by simp [Nat.sub_add_cancel hw]),
          List.take_of_length_le (by simp [Nat.sub_add_cancel hw])]
      have hbin : Cslib.Matrix.binaryEntry 0 (w κ)
          (trapdoorPublicWord (taggedMatrix (w κ) Abar R 1)).reverse 0 0 = 1 := by
        rw [binaryEntry_zero_foldr_eq (by simp [hlen]), htake_rev]
        simp [Nat.foldr_bit_replicate_false, Nat.bit]
      simp [genTrapTagOneWordDist, hEq, hbin]
    exact Game.tsub_le_advantage_of_le hreal.ge (genTrapTagOneWordDist_uniform_le κ hn hw)

/-- Concrete finite-control (`WithinDistinguisherControl`) refutation against `genTrap ... 1`:
whenever `w` is unary polynomial-time computable (`hw`), there exists a single polynomially
bounded `ControlProfile` `B` (independent of `n`, `mbar`, `η`, `ε`, and `κ`) refuting any
concrete bound strictly below `1 - (2 ^ w κ)⁻¹` at any `κ` where `1 ≤ n κ` and
`η κ = 0 ∨ mbar κ = 0` (even when `w κ * n κ + 2 * κ ≤ mbar κ` holds). -/
theorem exists_controlProfile_not_genTrap_controlWithin_of_zero {w : ℕ → ℕ}
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {n mbar η : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ),
        1 ≤ n κ → (η κ = 0 ∨ mbar κ = 0) → ε κ B < 1 - ((2 : ℝ≥0) ^ w κ)⁻¹ →
        ¬ Game.IndistinguishableWithin
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (genTrapPublicWordLaw (n k) (mbar k) (w k) (η k) 1) (D k))
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (BitString.uniformList (n k * (mbar k + n k * w k) * w k))
                (D k))
            WithinDistinguisherControl ε := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_genTrapTagOneWordDist hw)
  exact ⟨B, hBpoly, fun {n mbar η ε} κ hnk hzero hlt => Game.IndistinguishableWithin.not_of_lt κ B _
    (hB κ) (lt_of_lt_of_le hlt (one_sub_le_advantage_genTrapTagOneWordDist κ hnk hzero))⟩

private def genTrapLastBitDist : Cslib.Crypto.Distinguisher :=
  fun _ word => pure (word.reverse.getD 0 false)

private theorem isPPT_genTrapLastBitDist : IsPPT encBool genTrapLastBitDist :=
  open ComputableInPolyTime in
  (bitsGetDWithInput (bitsReverse.comp' (snd encUnary encBits)) (const 0) false).isPPTOn

/-- Asymptotic uniform strict-PPT refutation of `genTrap ... 1` pseudorandomness whenever
`η κ = 0 ∨ mbar κ = 0` holds infinitely often alongside `1 ≤ n κ` and `1 ≤ w κ` (holding for
arbitrary `n, mbar, w, η` schedules with no computability hypotheses). -/
theorem not_computationallyIndistinguishable_genTrapWord_of_zero {n mbar w η : ℕ → ℕ}
    (hfreq : ∃ᶠ κ in atTop, 1 ≤ n κ ∧ 1 ≤ w κ ∧ (η κ = 0 ∨ mbar κ = 0)) :
    ¬ ComputationallyIndistinguishable
        (fun κ => genTrapPublicWordLaw (n κ) (mbar κ) (w κ) (η κ) 1)
        (fun κ => BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) := by
  intro hind
  refine not_negligible_of_frequently_ge (c := (2 : ℝ≥0)⁻¹) (by norm_num)
    (hfreq.mono fun κ ⟨hnk, hwk, hzero⟩ => ?_) (hind genTrapLastBitDist isPPT_genTrapLastBitDist)
  dsimp only
  have hreal : Game.succProbability
      (distinguishingGame (genTrapPublicWordLaw (n κ) (mbar κ) (w κ) (η κ) 1)
        (genTrapLastBitDist κ)) = 1 := by
    refine Game.succProbability_eq_one_iff.mpr ?_
    rw [distinguishingGame_eq_bind, genTrapPublicWordLaw, PMF.monad_bind_eq_bind, PMF.bind_map]
    refine PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
    obtain ⟨Abar, R, hR, hEq⟩ := mem_genTrap_support hout
    obtain ⟨_, hlast⟩ := genTrap_lastBlock_reverse_eq hnk hwk hzero Abar R hR
    dsimp only [Function.comp_def, genTrapLastBitDist]
    rw [hEq, ProbComp.eval_pure]
    refine congrArg PMF.pure ?_
    conv_lhs =>
      rw [← List.take_append_drop ((n κ * (mbar κ + n κ * w κ) - 1) * w κ) (trapdoorPublicWord _),
        List.reverse_append, hlast]
    rfl
  have hrand : distinguishingGame (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ))
      (genTrapLastBitDist κ) = PMF.uniformOfFintype Bool := by
    set L := n κ * (mbar κ + n κ * w κ) * w κ
    have hpos : 1 ≤ L :=
      Nat.mul_pos (Nat.mul_pos hnk (Nat.add_pos_right _ (Nat.mul_pos hnk hwk))) hwk
    rw [distinguishingGame_eq_bind, show L = (L - 1) + 1 by omega, BitString.uniformList_snoc,
      PMF.monad_bind_eq_bind, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, genTrapLastBitDist, ProbComp.eval_pure,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, PMF.bind_pure,
      PMF.bind_const]
  rw [hrand]
  have hs2 : Game.succProbability (PMF.uniformOfFintype Bool) ≤ (2 : ℝ≥0)⁻¹ := by
    rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, PMF.uniformOfFintype_apply]
    norm_num
  simpa only [show (1 : ℝ≥0) - (2 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ from tsub_eq_of_eq_add (by norm_num)] using
    Game.tsub_le_advantage_of_le hreal.ge hs2

/-! #### 2. Parameterized column-range lower bounds (`mbar < w * n` and small-`mbar`) -/

/-- Unbounded column-`(0, 0)` range distinguisher for `(Abar, Abar * R)` with binary trapdoors:
checks whether column `(0, 0)` of the right block lies in `{ Abar *ᵥ b | b : Fin mbar → Bool }`. -/
noncomputable def binaryTrapdoorRangeDist (n mbar w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
      _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) → Game :=
  fun pair => PMF.pure (decide (∃ b : Fin mbar → Bool,
    (fun i => pair.2 i (⟨0, hn⟩, ⟨0, hw⟩)) =
      pair.1 *ᵥ fun j => ((b j).toNat : ZMod (2 ^ w))))

private theorem map_col0_uniform (n w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    (PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)))).map
        (fun B : _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)) =>
          fun i => B i (⟨0, hn⟩, ⟨0, hw⟩)) =
      PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)) := by
  rw [← PMF.uniformOfFintype_pi_map_eval (ι := Fin n × Fin w)
      (π := fun _ => Fin n → ZMod (2 ^ w)) (⟨0, hn⟩, ⟨0, hw⟩),
    ← PMF.uniformOfFintype_map_equiv (Equiv.piComm fun _ _ => ZMod (2 ^ w)), PMF.map_comp]
  rfl

private theorem succProbability_uniform_prod_col_image_le {α : Type*} [Fintype α]
    (n mbar w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (img : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) → α →
      (Fin n → ZMod (2 ^ w))) :
    Game.succProbability
        ((PMF.uniformOfFintype
            (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
              _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)))).bind fun pair =>
          PMF.pure (decide (∃ a : α,
            (fun i => pair.2 i (⟨0, hn⟩, ⟨0, hw⟩)) = img pair.1 a))) ≤
      (Fintype.card α : ℝ≥0) / (2 : ℝ≥0) ^ (w * n) := by
  classical
  rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  refine Game.succProbability_bind_le_of_support _ _ fun Abar _ => ?_
  have hmap :
      ((PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)))).bind
          fun B => PMF.pure (decide (∃ a : α, (fun i => B i (⟨0, hn⟩, ⟨0, hw⟩)) = img Abar a))) =
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map
          fun v => decide (∃ a : α, v = img Abar a) := by
    rw [← map_col0_uniform n w hn hw, PMF.map_comp]
    rfl
  rw [hmap, Game.succProbability_map_le_iff_toOuterMeasure_le]
  let S : Finset (Fin n → ZMod (2 ^ w)) := Finset.univ.image (img Abar)
  have hset :
      {v : Fin n → ZMod (2 ^ w) | decide (∃ a : α, v = img Abar a) = true} = (S : Set _) := by
    ext v
    simp [S, eq_comm]
  have hS : S.card ≤ Fintype.card α := Finset.card_image_le.trans_eq Finset.card_univ
  have hdom : Fintype.card (Fin n → ZMod (2 ^ w)) = 2 ^ (w * n) := by
    simp [ZMod.card, pow_mul]
  rw [hset, PMF.toOuterMeasure_uniformOfFintype, hdom, ENNReal.coe_div (by positivity)]
  have hfilt : (Finset.univ.filter (· ∈ (S : Set (Fin n → ZMod (2 ^ w))))).card = S.card := by
    simp
  rw [← div_eq_mul_inv, hfilt]
  push_cast
  exact ENNReal.div_le_div_right (by exact_mod_cast hS) _

/-- Explicit `1 - 2 ^ mbar / 2 ^ (w * n)` advantage lower bound for `binaryTrapdoorRangeDist` on
`(Abar, Abar * R)` with `sampleBinaryTrapdoor` (in general a strict lower bound due to column
collisions when `Abar` is non-injective on `{0, 1}^mbar`, e.g., at `Abar = 0`). -/
theorem one_sub_le_advantage_binaryTrapdoorRangeDist (n mbar w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    (1 : ℝ≥0) - (2 : ℝ≥0) ^ mbar / (2 : ℝ≥0) ^ (w * n) ≤
      Game.advantage
        ((mulTrapdoorLaw n mbar w (sampleBinaryTrapdoor mbar n w)).bind
          (binaryTrapdoorRangeDist n mbar w hn hw))
        ((PMF.uniformOfFintype _).bind (binaryTrapdoorRangeDist n mbar w hn hw)) := by
  have hreal :
      Game.succProbability
          ((mulTrapdoorLaw n mbar w (sampleBinaryTrapdoor mbar n w)).bind
            (binaryTrapdoorRangeDist n mbar w hn hw)) = 1 := by
    refine Game.succProbability_eq_one_iff.mpr
      (PMF.bind_eq_pure_of_forall_mem_support fun pair hpair => ?_)
    simp only [mulTrapdoorLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hpair
    obtain ⟨Abar, -, R, hR, rfl⟩ := hpair
    have hbin := (mem_support_sampleBinaryTrapdoor_iff mbar n w R).mp hR
    let p0 : Fin n × Fin w := (⟨0, hn⟩, ⟨0, hw⟩)
    let b : Fin mbar → Bool := fun j => decide (R j p0 = 1)
    have hb : (fun i => (Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w))) i p0) =
        Abar *ᵥ fun j => ((b j).toNat : ZMod (2 ^ w)) := by
      ext i
      simp only [_root_.Matrix.mul_apply, _root_.Matrix.map_apply, _root_.Matrix.mulVec,
        dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases hbin j p0 with hj | hj <;> simp [b, hj]
    exact congrArg PMF.pure (decide_eq_true ⟨b, hb⟩)
  have hrand :
      Game.succProbability
          ((PMF.uniformOfFintype _).bind (binaryTrapdoorRangeDist n mbar w hn hw)) ≤
        (2 : ℝ≥0) ^ mbar / (2 : ℝ≥0) ^ (w * n) := by
    have hc := succProbability_uniform_prod_col_image_le n mbar w hn hw
      (fun (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (b : Fin mbar → Bool) =>
        Abar *ᵥ fun j => ((b j).toNat : ZMod (2 ^ w)))
    have hdef : binaryTrapdoorRangeDist n mbar w hn hw = fun pair =>
        PMF.pure (decide (∃ b : Fin mbar → Bool,
          (fun i => pair.2 i (⟨0, hn⟩, ⟨0, hw⟩)) =
            pair.1 *ᵥ fun j => ((b j).toNat : ZMod (2 ^ w)))) := rfl
    rw [hdef]
    simpa [Fintype.card_bool] using hc
  exact Game.tsub_le_advantage_of_le hreal.ge hrand

private theorem pos_of_lt_one_sub_div_two_pow {a b : ℕ} {x c : ℝ≥0} (hc : 1 ≤ c)
    (hlt : x < 1 - c / (2 : ℝ≥0) ^ (a * b)) : 0 < b ∧ 0 < a := by
  have hpos : 0 < a * b := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, pow_zero, div_one, tsub_eq_zero_of_le hc] at hlt
    exact not_lt_of_ge bot_le hlt
  exact ⟨Nat.pos_of_mul_pos_left hpos, Nat.pos_of_mul_pos_right hpos⟩

/-- Whenever `ε κ () < 1 - 2 ^ mbar κ / 2 ^ (w κ * n κ)` (which forces `0 < w κ` and `0 < n κ`,
e.g. `mbar κ < w κ * n κ` and `ε κ () < 1 / 2`), binary trapdoor regularity is refuted against
unbounded distinguishers. -/
theorem not_mulBinaryTrapdoor_indistinguishableWithin_range {n mbar w : ℕ → ℕ}
    {ε : ℕ → Unit → ℝ≥0} (κ : ℕ)
    (hlt : ε κ () < 1 - (2 : ℝ≥0) ^ mbar κ / (2 : ℝ≥0) ^ (w κ * n κ)) :
    ¬ Game.IndistinguishableWithin
        (fun (D : ∀ κ, (_root_.Matrix (Fin (n κ)) (Fin (mbar κ)) (ZMod (2 ^ w κ)) ×
              _root_.Matrix (Fin (n κ)) (Fin (n κ) × Fin (w κ)) (ZMod (2 ^ w κ))) → Game) κ =>
          (mulTrapdoorLaw (n κ) (mbar κ) (w κ)
            (sampleBinaryTrapdoor (mbar κ) (n κ) (w κ))).bind (D κ))
        (fun D κ => (PMF.uniformOfFintype _).bind (D κ))
        (fun (_ : ℕ) (_ : Unit) _ => True) ε := by
  obtain ⟨hn, hw⟩ := pos_of_lt_one_sub_div_two_pow (one_le_pow₀ (by norm_num)) hlt
  let D : ∀ k, (_root_.Matrix (Fin (n k)) (Fin (mbar k)) (ZMod (2 ^ w k)) ×
      _root_.Matrix (Fin (n k)) (Fin (n k) × Fin (w k)) (ZMod (2 ^ w k))) → Game :=
    fun k =>
      if h : 0 < n k ∧ 0 < w k then binaryTrapdoorRangeDist (n k) (mbar k) (w k) h.1 h.2
      else fun _ => PMF.pure false
  have hD : D κ = binaryTrapdoorRangeDist (n κ) (mbar κ) (w κ) hn hw := dite_eq_left ⟨hn, hw⟩
  exact Game.IndistinguishableWithin.not_of_lt κ () D trivial
    (lt_of_lt_of_le hlt
      (hD ▸ one_sub_le_advantage_binaryTrapdoorRangeDist (n κ) (mbar κ) (w κ) hn hw))

/-- Unbounded column-`(0, 0)` range distinguisher for `genTrap`: checks whether the first
right-block column lies in `{ (H * G)_0 - Abar *ᵥ r | r ∈ [-η, η]^mbar }`. -/
noncomputable def genTrapRangeDist (n mbar w η : ℕ) (hn : 0 < n) (hw : 0 < w)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) → Game :=
  fun A => PMF.pure (decide (∃ v : Fin mbar → Fin (2 * η + 1),
    (fun i => A i (Sum.inr (⟨0, hn⟩, ⟨0, hw⟩))) =
      (fun i => (H * (gadgetMatrix w : _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
        i (⟨0, hn⟩, ⟨0, hw⟩)) -
        A.toCols₁ *ᵥ fun j => (((v j).val : ℤ) - (η : ℤ) : ZMod (2 ^ w))))

private theorem genTrapRangeDist_real_eq_one (n mbar w η : ℕ) (hn : 0 < n) (hw : 0 < w)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    Game.succProbability
        (((ProbComp.eval (genTrap n mbar w η H)).map Prod.fst).bind
          (genTrapRangeDist n mbar w η hn hw H)) = 1 := by
  refine Game.succProbability_eq_one_iff.mpr
    (PMF.bind_eq_pure_of_forall_mem_support fun A hA => ?_)
  rw [PMF.mem_support_map_iff] at hA
  rcases hA with ⟨out, hout, rfl⟩
  obtain ⟨Abar, R, hbd, hEq⟩ := mem_genTrap_support hout
  let p0 : Fin n × Fin w := (⟨0, hn⟩, ⟨0, hw⟩)
  let v : Fin mbar → Fin (2 * η + 1) := fun j =>
    ⟨(R j p0 + (η : ℤ)).toNat, by have := hbd j p0; omega⟩
  refine congrArg PMF.pure (decide_eq_true ⟨v, funext fun i => ?_⟩)
  simp only [hEq, taggedMatrix, _root_.Matrix.fromCols_apply_inr, taggedRightBlock,
    Pi.sub_apply, _root_.Matrix.sub_apply, _root_.Matrix.mul_apply,
    _root_.Matrix.map_apply, _root_.Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := hbd j p0
  have hcast : ((v j).val : ℤ) - (η : ℤ) = R j p0 := by dsimp [v]; omega
  rw [← hcast]
  push_cast
  rfl

private theorem genTrapRangeDist_ideal_le (n mbar w η : ℕ) (hn : 0 < n) (hw : 0 < w)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    Game.succProbability
        ((ProbComp.eval (genTrapIdeal n mbar w H)).bind
          (genTrapRangeDist n mbar w η hn hw H)) ≤
      ((2 * η + 1 : ℝ≥0) ^ mbar) / (2 : ℝ≥0) ^ (w * n) := by
  have hc := succProbability_uniform_prod_col_image_le n mbar w hn hw
    (fun (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
      (v : Fin mbar → Fin (2 * η + 1)) =>
      (fun i =>
        (H * (gadgetMatrix w : _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
          i (⟨0, hn⟩, ⟨0, hw⟩)) -
        Abar *ᵥ fun j => (((v j).val : ℤ) - (η : ℤ) : ZMod (2 ^ w)))
  have hideal :
      ((ProbComp.eval (genTrapIdeal n mbar w H)).bind (genTrapRangeDist n mbar w η hn hw H)) =
        (PMF.uniformOfFintype
            (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
              _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)))).bind fun pair =>
          PMF.pure (decide (∃ v : Fin mbar → Fin (2 * η + 1),
            (fun i => pair.2 i (⟨0, hn⟩, ⟨0, hw⟩)) =
              (fun i => (H * (gadgetMatrix w : _root_.Matrix (Fin n) (Fin n × Fin w)
                  (ZMod (2 ^ w)))) i (⟨0, hn⟩, ⟨0, hw⟩)) -
                pair.1 *ᵥ fun j => (((v j).val : ℤ) - (η : ℤ) : ZMod (2 ^ w)))) := by
    rw [eval_genTrapIdeal_eq_uniform]
    trans (PMF.uniformOfFintype _).bind fun pair =>
        genTrapRangeDist n mbar w η hn hw H (fromColsEquiv n mbar w pair)
    · exact (PMF.uniformOfFintype_bind_bijective (fromColsEquiv n mbar w).bijective
        fun _ => rfl).symm
    · refine congrArg (PMF.bind _) (funext fun pair => congrArg PMF.pure (decide_eq_decide.mpr ?_))
      simp [fromColsEquiv]
  rw [hideal]
  simpa [Fintype.card_fin, Nat.cast_add, Nat.cast_mul] using hc

/-- Explicit `1 - (2 * η + 1) ^ mbar / 2 ^ (w * n)` advantage lower bound for `genTrapRangeDist`
against `genTrap` vs `genTrapIdeal` (for every `η` and tag `H`, whenever `0 < n` and `0 < w`; in
general a strict lower bound due to collisions, e.g., when `Abar = 0` or `2 * Abar = 0`). -/
theorem one_sub_le_advantage_genTrapRangeDist (n mbar w η : ℕ) (hn : 0 < n) (hw : 0 < w)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    (1 : ℝ≥0) - ((2 * η + 1 : ℝ≥0) ^ mbar) / (2 : ℝ≥0) ^ (w * n) ≤
      Game.advantage
        (((ProbComp.eval (genTrap n mbar w η H)).map Prod.fst).bind
          (genTrapRangeDist n mbar w η hn hw H))
        ((ProbComp.eval (genTrapIdeal n mbar w H)).bind
          (genTrapRangeDist n mbar w η hn hw H)) :=
  Game.tsub_le_advantage_of_le (genTrapRangeDist_real_eq_one n mbar w η hn hw H).ge
    (genTrapRangeDist_ideal_le n mbar w η hn hw H)

/-- Refutes unbounded `Game.IndistinguishableWithin` between `genTrap` and `genTrapIdeal`
whenever `ε κ () < 1 - (2 * η κ + 1) ^ mbar κ / 2 ^ (w κ * n κ)` (which forces `0 < n κ` and
`0 < w κ`). -/
theorem not_genTrap_indistinguishableWithin_range {n mbar w η : ℕ → ℕ}
    {H : ∀ κ, _root_.Matrix (Fin (n κ)) (Fin (n κ)) (ZMod (2 ^ w κ))}
    {ε : ℕ → Unit → ℝ≥0} (κ : ℕ)
    (hlt : ε κ () < 1 - ((2 * η κ + 1 : ℝ≥0) ^ mbar κ) / (2 : ℝ≥0) ^ (w κ * n κ)) :
    ¬ Game.IndistinguishableWithin
        (fun (D : ∀ κ, _root_.Matrix (Fin (n κ)) (Fin (mbar κ) ⊕ (Fin (n κ) × Fin (w κ)))
              (ZMod (2 ^ w κ)) → Game) κ =>
          ((ProbComp.eval (genTrap (n κ) (mbar κ) (w κ) (η κ) (H κ))).map Prod.fst).bind (D κ))
        (fun D κ => (ProbComp.eval (genTrapIdeal (n κ) (mbar κ) (w κ) (H κ))).bind (D κ))
        (fun (_ : ℕ) (_ : Unit) _ => True) ε := by
  obtain ⟨hn, hw⟩ := pos_of_lt_one_sub_div_two_pow (one_le_pow₀ (by simp)) hlt
  let D : ∀ k, _root_.Matrix (Fin (n k)) (Fin (mbar k) ⊕ (Fin (n k) × Fin (w k)))
      (ZMod (2 ^ w k)) → Game :=
    fun k =>
      if h : 0 < n k ∧ 0 < w k then genTrapRangeDist (n k) (mbar k) (w k) (η k) h.1 h.2 (H k)
      else fun _ => PMF.pure false
  have hD : D κ = genTrapRangeDist (n κ) (mbar κ) (w κ) (η κ) hn hw (H κ) := dite_eq_left ⟨hn, hw⟩
  exact Game.IndistinguishableWithin.not_of_lt κ () D trivial
    (lt_of_lt_of_le hlt
      (hD ▸ one_sub_le_advantage_genTrapRangeDist (n κ) (mbar κ) (w κ) (η κ) hn hw (H κ)))

/-! #### 3. Uniform strict-PPT small-`mbar` (`n = 1, mbar = 1`) refutations -/

private theorem sqrt_one_col_length (w : ℕ) : (1 * (1 + 1 * w) * w).sqrt = w := by
  rw [one_mul, one_mul, add_mul, one_mul, add_comm]
  have hle : w ≤ (w * w + w).sqrt := Nat.le_sqrt.mpr (Nat.le_add_right _ _)
  have hlt : (w * w + w).sqrt < w + 1 := Nat.sqrt_lt.mpr (by
    rw [add_mul, mul_add, one_mul, mul_one]
    omega)
  omega

private theorem computableInPolyTime_wordSqrt :
    ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length.sqrt)
      (encProd encUnary encBits) encUnary :=
  ComputableInPolyTime.unary_sqrt.comp'
    (ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.snd encUnary encBits))

private theorem computableInPolyTime_twoColEntry (col : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        let w := p.2.length.sqrt
        Cslib.Matrix.binaryEntry (1 + w) w p.2 0 col)
      (encProd encUnary encBits) encNat :=
  open ComputableInPolyTime in
  matrixBinaryEntry (unary_add' (const 1) computableInPolyTime_wordSqrt)
    computableInPolyTime_wordSqrt (snd encUnary encBits) (const 0) (const col)

/-- Computable uniform strict-PPT word distinguisher for binary trapdoors with `n = 1, mbar = 1`
(effective for `1 ≤ w κ`, recovering `w = word.length.sqrt` from the word length): tests whether
entry `(0, 1)` equals `0` or entry `(0, 0)` modulo `2 ^ w`. -/
def binaryTrapdoorFixedRangeDist : Cslib.Crypto.Distinguisher :=
  fun _ word =>
    let w := word.length.sqrt
    let a := Cslib.Matrix.binaryEntry (1 + w) w word 0 0
    let u := Cslib.Matrix.binaryEntry (1 + w) w word 0 1
    pure (decide (u = 0 ∨ u = a))

/-- `binaryTrapdoorFixedRangeDist` is uniform strict PPT. -/
theorem isPPT_binaryTrapdoorFixedRangeDist :
    IsPPT encBool binaryTrapdoorFixedRangeDist :=
  open ComputableInPolyTime in
  (decide_or (decide_eq' (computableInPolyTime_twoColEntry 1) (const 0))
    (decide_eq' (computableInPolyTime_twoColEntry 1) (computableInPolyTime_twoColEntry 0))).isPPTOn

private theorem binaryTrapdoorFixedRangeDist_pullback {w : ℕ → ℕ} (κ : ℕ) (hw : 1 ≤ w κ)
    (pair : _root_.Matrix (Fin 1) (Fin 1) (ZMod (2 ^ w κ)) ×
      _root_.Matrix (Fin 1) (Fin 1 × Fin (w κ)) (ZMod (2 ^ w κ))) :
    ProbComp.eval
        (binaryTrapdoorFixedRangeDist κ
          (trapdoorPublicWord (_root_.Matrix.fromCols pair.1 pair.2))) =
      binaryTrapdoorRangeDist 1 1 (w κ) Nat.one_pos hw pair := by
  let M := _root_.Matrix.fromCols pair.1 pair.2
  have h0 := binaryEntry_trapdoorPublicWord_inl M 0 0
  have h1 := binaryEntry_trapdoorPublicWord_inr M 0 0 ⟨0, hw⟩
  simp only [M, Nat.one_mul, Fin.val_zero, mul_zero, add_zero, _root_.Matrix.fromCols_apply_inl,
    _root_.Matrix.fromCols_apply_inr] at h0 h1
  have hlt0 := Cslib.Matrix.binaryEntry_lt (1 + w κ) (w κ) (trapdoorPublicWord M) 0 0
  have hlt1 := Cslib.Matrix.binaryEntry_lt (1 + w κ) (w κ) (trapdoorPublicWord M) 0 1
  dsimp only [binaryTrapdoorFixedRangeDist, binaryTrapdoorRangeDist, ProbComp.eval_pure]
  rw [length_trapdoorPublicWord, sqrt_one_col_length]
  refine congrArg PMF.pure (decide_eq_decide.mpr ⟨?_, ?_⟩)
  · rintro (hu0 | hua)
    · refine ⟨fun _ => false, funext fun i => ?_⟩
      have hz := (zmod_eq_nat_iff_lt hlt1).mpr (hu0.trans (Nat.zero_mod _).symm)
      rw [h1, Nat.cast_zero] at hz
      simpa [Fin.eq_zero i, _root_.Matrix.mulVec, dotProduct] using hz
    · refine ⟨fun _ => true, funext fun i => ?_⟩
      have hz : (Cslib.Matrix.binaryEntry (1 + w κ) (w κ) (trapdoorPublicWord M) 0 1 :
          ZMod (2 ^ w κ)) = (Cslib.Matrix.binaryEntry (1 + w κ) (w κ) (trapdoorPublicWord M) 0 0 :
          ZMod (2 ^ w κ)) := congrArg Nat.cast hua
      rw [h0, h1] at hz
      simpa [Fin.eq_zero i, _root_.Matrix.mulVec, dotProduct] using hz
  · rintro ⟨b, hb⟩
    have hb0 := congrFun hb 0
    simp only [_root_.Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton] at hb0
    cases hval : b 0 <;> simp only [hval, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero,
      Nat.cast_one, mul_zero, mul_one] at hb0
    · exact Or.inl <| (Nat.zero_mod _).symm ▸ (zmod_eq_nat_iff_lt (k := 0) hlt1).mp
        (by rwa [h1, Nat.cast_zero])
    · exact Or.inr <| (Nat.mod_eq_of_lt hlt0).symm ▸
        (zmod_eq_nat_iff_lt (k := Cslib.Matrix.binaryEntry (1 + w κ) (w κ)
          (trapdoorPublicWord M) 0 0) hlt1).mp (by rwa [h1, h0])

private theorem distinguishingGame_map_eq_bind {α : Type*} (μ : PMF α) (enc : α → List Bool)
    (D : List Bool → ProbComp Bool) (G : α → Game) (h : ∀ a, ProbComp.eval (D (enc a)) = G a) :
    distinguishingGame (μ.map enc) D = μ.bind G := by
  rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map]
  exact congrArg (PMF.bind μ) (funext h)

/-- Explicit `1 - 2 / 2 ^ w κ` distinguishing advantage lower bound for
`binaryTrapdoorFixedRangeDist` at `(n, mbar) = (1, 1)` (in general a strict lower bound due to
collisions when `Abar = 0`; trivial `0` when `w κ ≤ 1`). -/
theorem one_sub_le_advantage_binaryTrapdoorFixedRangeDist {w : ℕ → ℕ} (κ : ℕ) :
    (1 : ℝ≥0) - 2 / (2 : ℝ≥0) ^ w κ ≤
      Game.advantage
        (distinguishingGame
          (mulTrapdoorWordLaw 1 1 (w κ) (sampleBinaryTrapdoor 1 1 (w κ)))
          (binaryTrapdoorFixedRangeDist κ))
        (distinguishingGame (BitString.uniformList (1 * (1 + 1 * w κ) * w κ))
          (binaryTrapdoorFixedRangeDist κ)) := by
  rcases Nat.eq_zero_or_pos (w κ) with hw0 | hw
  · rw [hw0, pow_zero, div_one, tsub_eq_zero_of_le (by norm_num)]
    exact bot_le
  · rw [mulTrapdoorWordLaw, ← map_fromCols_trapdoorPublicWord_uniform 1 1 (w κ),
      distinguishingGame_map_eq_bind _ _ _ _ (binaryTrapdoorFixedRangeDist_pullback κ hw),
      distinguishingGame_map_eq_bind _ _ _ _ (binaryTrapdoorFixedRangeDist_pullback κ hw)]
    simpa [mul_one] using one_sub_le_advantage_binaryTrapdoorRangeDist 1 1 (w κ) Nat.one_pos hw

/-- Concrete finite-control (`WithinDistinguisherControl`) refutation of binary trapdoor
regularity at `(n, mbar) = (1, 1)` for arbitrary `w : ℕ → ℕ` whenever `ε κ B < 1 - 2 / 2 ^ w κ`
(in particular `2 ≤ w κ` and `ε κ B < 1 / 2`). -/
theorem exists_controlProfile_not_binaryTrapdoor_controlWithin_oneCol :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {w : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ),
        ε κ B < 1 - 2 / (2 : ℝ≥0) ^ w κ →
        ¬ Game.IndistinguishableWithin
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (mulTrapdoorWordLaw 1 1 (w k) (sampleBinaryTrapdoor 1 1 (w k)))
                (D k))
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (BitString.uniformList (1 * (1 + 1 * w k) * w k)) (D k))
            WithinDistinguisherControl ε := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn
    isPPT_binaryTrapdoorFixedRangeDist
  exact ⟨B, hBpoly, fun {w ε} κ hlt => Game.IndistinguishableWithin.not_of_lt κ B _ (hB κ)
    (lt_of_lt_of_le hlt (one_sub_le_advantage_binaryTrapdoorFixedRangeDist κ))⟩

/-- Asymptotic uniform strict-PPT refutation of binary trapdoor regularity at
`(n, mbar) = (1, 1)` for arbitrary `w : ℕ → ℕ` whenever `2 ≤ w κ` holds infinitely often
(witnessing necessity of `w * n ≤ mbar`, violated whenever `2 ≤ w κ` at `n = mbar = 1`). -/
theorem not_computationallyIndistinguishable_binaryTrapdoorWord_oneCol {w : ℕ → ℕ}
    (hfreq : ∃ᶠ κ in atTop, 2 ≤ w κ) :
    ¬ ComputationallyIndistinguishable
        (fun κ => mulTrapdoorWordLaw 1 1 (w κ) (sampleBinaryTrapdoor 1 1 (w κ)))
        (fun κ => BitString.uniformList (1 * (1 + 1 * w κ) * w κ)) :=
  not_computationallyIndistinguishable_of_one_sub_div_two_pow
    isPPT_binaryTrapdoorFixedRangeDist (q := 2) (k := 2) (by norm_num)
    (hfreq.mono fun κ hwk => ⟨hwk, one_sub_le_advantage_binaryTrapdoorFixedRangeDist κ⟩)

/-- Computable uniform strict-PPT word distinguisher for `genTrap 1 1 (w κ) 1 1` (recovering
`w = word.length.sqrt` from the word length): tests whether entry `(0, 1)` modulo `2 ^ w` lies in
`{1 - a, 1, 1 + a}` where `a` is entry `(0, 0)`. -/
def genTrapFixedRangeDist : Cslib.Crypto.Distinguisher := fun _ word =>
  let w := word.length.sqrt
  let q := 2 ^ w
  let a := Cslib.Matrix.binaryEntry (1 + w) w word 0 0
  let u := Cslib.Matrix.binaryEntry (1 + w) w word 0 1
  pure (decide ((u + a) % q = 1 ∨ u = 1 ∨ u = (1 + a) % q))

/-- `genTrapFixedRangeDist` is uniform strict PPT. -/
theorem isPPT_genTrapFixedRangeDist :
    IsPPT encBool genTrapFixedRangeDist :=
  open ComputableInPolyTime in
  have ha := computableInPolyTime_twoColEntry 0
  have hu := computableInPolyTime_twoColEntry 1
  have hw := computableInPolyTime_wordSqrt
  (decide_or (decide_eq' (binary_mod_two_pow (binary_add' hu ha) hw) (const 1))
    (decide_or (decide_eq' hu (const 1))
      (decide_eq' hu (binary_mod_two_pow (binary_add' (const 1) ha) hw)))).isPPTOn

private theorem genTrapFixedRangeDist_entry_equiv {w : ℕ} [Fact (1 < 2 ^ w)] (word : List Bool) :
    decide ((Cslib.Matrix.binaryEntry (1 + w) w word 0 1 +
          Cslib.Matrix.binaryEntry (1 + w) w word 0 0) % 2 ^ w = 1 ∨
        Cslib.Matrix.binaryEntry (1 + w) w word 0 1 = 1 ∨
        Cslib.Matrix.binaryEntry (1 + w) w word 0 1 =
          (1 + Cslib.Matrix.binaryEntry (1 + w) w word 0 0) % 2 ^ w) =
      decide ((Cslib.Matrix.binaryEntry (1 + w) w word 0 1 : ZMod (2 ^ w)) =
          1 - (Cslib.Matrix.binaryEntry (1 + w) w word 0 0 : ZMod (2 ^ w)) ∨
        (Cslib.Matrix.binaryEntry (1 + w) w word 0 1 : ZMod (2 ^ w)) = 1 ∨
        (Cslib.Matrix.binaryEntry (1 + w) w word 0 1 : ZMod (2 ^ w)) =
          1 + (Cslib.Matrix.binaryEntry (1 + w) w word 0 0 : ZMod (2 ^ w))) := by
  have hu := Cslib.Matrix.binaryEntry_lt (1 + w) w word 0 1
  have h1 := (zmod_eq_nat_iff_lt (m := 2 ^ w) (Fact.out : 1 < 2 ^ w)
    (k := Cslib.Matrix.binaryEntry (1 + w) w word 0 1 +
      Cslib.Matrix.binaryEntry (1 + w) w word 0 0)).symm
  have h2 := (zmod_eq_nat_iff_lt (m := 2 ^ w) (k := 1) hu).symm
  have h3 := (zmod_eq_nat_iff_lt (m := 2 ^ w)
    (k := 1 + Cslib.Matrix.binaryEntry (1 + w) w word 0 0) hu).symm
  refine decide_eq_decide.mpr (or_congr ?_ (or_congr ?_ ?_))
  · rw [eq_comm, h1]; push_cast
    exact ⟨fun h => eq_sub_of_add_eq h.symm, fun h => (add_eq_of_eq_sub h).symm⟩
  · simpa [Nat.mod_eq_of_lt (Fact.out : 1 < 2 ^ w)] using h2
  · simpa [Nat.cast_add, Nat.cast_one] using h3

private theorem genTrapFixedRangeDist_pullback {w : ℕ → ℕ} (κ : ℕ) (hw : 1 ≤ w κ)
    (A : _root_.Matrix (Fin 1) (Fin 1 ⊕ (Fin 1 × Fin (w κ))) (ZMod (2 ^ w κ))) :
    ProbComp.eval (genTrapFixedRangeDist κ (trapdoorPublicWord A)) =
      genTrapRangeDist 1 1 (w κ) 1 Nat.one_pos hw 1 A := by
  have : Fact (1 < 2 ^ w κ) := ⟨one_lt_pow₀ (by norm_num) (by omega)⟩
  have h0 := binaryEntry_trapdoorPublicWord_inl A 0 0
  have h1 := binaryEntry_trapdoorPublicWord_inr A 0 0 ⟨0, hw⟩
  simp only [Nat.one_mul, Fin.val_zero, mul_zero, add_zero] at h0 h1
  dsimp only [genTrapFixedRangeDist, genTrapRangeDist, ProbComp.eval_pure]
  rw [length_trapdoorPublicWord, sqrt_one_col_length, genTrapFixedRangeDist_entry_equiv, h0, h1]
  refine congrArg PMF.pure (decide_eq_decide.mpr ⟨?_, ?_⟩)
  · rintro (h | h | h)
    · exact ⟨fun _ => 2, funext fun i => by
        simp [Fin.eq_zero i, _root_.Matrix.mulVec, dotProduct, gadgetMatrix, h,
          show (2 : ZMod (2 ^ w κ)) - 1 = 1 by norm_num]⟩
    · exact ⟨fun _ => 1, funext fun i => by
        simp [Fin.eq_zero i, _root_.Matrix.mulVec, dotProduct, gadgetMatrix, h]⟩
    · exact ⟨fun _ => 0, funext fun i => by
        simp [Fin.eq_zero i, _root_.Matrix.mulVec, dotProduct, gadgetMatrix, sub_neg_eq_add, h]⟩
  · rintro ⟨v, hv⟩
    have hv0 := congrFun hv 0
    simp only [Pi.sub_apply, _root_.Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, _root_.Matrix.toCols₁_apply] at hv0
    norm_num at hv0
    rcases hv' : v 0 with ⟨k, hk⟩
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl
    · exact Or.inr (Or.inr (by
        rw [hv'] at hv0
        simpa [sub_neg_eq_add] using hv0))
    · exact Or.inr (Or.inl (by
        rw [hv'] at hv0
        simpa using hv0))
    · exact Or.inl (by
        rw [hv'] at hv0
        simpa [show (2 : ZMod (2 ^ w κ)) - 1 = 1 by norm_num] using hv0)

/-- Explicit `1 - 3 / 2 ^ w κ` distinguishing advantage lower bound for `genTrapFixedRangeDist`
against `genTrap 1 1 (w κ) 1 1` (in general a strict lower bound due to collisions when
`Abar = 0` or `2 * Abar = 0`; trivial `0` when `w κ ≤ 1`). -/
theorem one_sub_le_advantage_genTrapFixedRangeDist {w : ℕ → ℕ} (κ : ℕ) :
    (1 : ℝ≥0) - 3 / (2 : ℝ≥0) ^ w κ ≤
      Game.advantage
        (distinguishingGame (genTrapPublicWordLaw 1 1 (w κ) 1 1) (genTrapFixedRangeDist κ))
        (distinguishingGame (BitString.uniformList (1 * (1 + 1 * w κ) * w κ))
          (genTrapFixedRangeDist κ)) := by
  rcases Nat.eq_zero_or_pos (w κ) with hw0 | hw
  · rw [hw0, pow_zero, div_one, tsub_eq_zero_of_le (by norm_num)]
    exact bot_le
  · rw [genTrapPublicWordLaw, show (fun out : _ × _ => trapdoorPublicWord out.1) =
        trapdoorPublicWord ∘ Prod.fst from rfl, ← PMF.map_comp,
      ← map_trapdoorPublicWord_uniform 1 1 (w κ), ← eval_genTrapIdeal_eq_uniform 1 1 (w κ) 1,
      distinguishingGame_map_eq_bind _ _ _ _ (genTrapFixedRangeDist_pullback κ hw),
      distinguishingGame_map_eq_bind _ _ _ _ (genTrapFixedRangeDist_pullback κ hw)]
    have h := one_sub_le_advantage_genTrapRangeDist 1 1 (w κ) 1 Nat.one_pos hw 1
    simp only [Nat.cast_one, mul_one, pow_one] at h
    rwa [show (2 : ℝ≥0) + 1 = 3 by norm_num] at h

/-- Concrete finite-control (`WithinDistinguisherControl`) refutation of `genTrap` regularity at
`(n, mbar, η, H) = (1, 1, 1, 1)` for arbitrary `w : ℕ → ℕ` whenever `ε κ B < 1 - 3 / 2 ^ w κ`
(in particular `2 ≤ w κ` and `ε κ B < 1 / 4`, or `3 ≤ w κ` and `ε κ B < 5 / 8`). -/
theorem exists_controlProfile_not_genTrap_controlWithin_oneCol :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {w : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ),
        ε κ B < 1 - 3 / (2 : ℝ≥0) ^ w κ →
        ¬ Game.IndistinguishableWithin
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (genTrapPublicWordLaw 1 1 (w k) 1 1) (D k))
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (BitString.uniformList (1 * (1 + 1 * w k) * w k)) (D k))
            WithinDistinguisherControl ε := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn isPPT_genTrapFixedRangeDist
  exact ⟨B, hBpoly, fun {w ε} κ hlt => Game.IndistinguishableWithin.not_of_lt κ B _ (hB κ)
    (lt_of_lt_of_le hlt (one_sub_le_advantage_genTrapFixedRangeDist κ))⟩

/-- Asymptotic uniform strict-PPT refutation of `genTrap` pseudorandomness at
`(n, mbar, η, H) = (1, 1, 1, 1)` for arbitrary `w : ℕ → ℕ` whenever `2 ≤ w κ` holds infinitely
often. -/
theorem not_computationallyIndistinguishable_genTrapWord_oneCol {w : ℕ → ℕ}
    (hfreq : ∃ᶠ κ in atTop, 2 ≤ w κ) :
    ¬ ComputationallyIndistinguishable
        (fun κ => genTrapPublicWordLaw 1 1 (w κ) 1 1)
        (fun κ => BitString.uniformList (1 * (1 + 1 * w κ) * w κ)) :=
  not_computationallyIndistinguishable_of_one_sub_div_two_pow
    isPPT_genTrapFixedRangeDist (q := 3) (k := 2)
    (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
    (hfreq.mono fun κ hwk => ⟨hwk, one_sub_le_advantage_genTrapFixedRangeDist κ⟩)

end Refutations

end Cslib.Crypto.LWE.Trapdoor
