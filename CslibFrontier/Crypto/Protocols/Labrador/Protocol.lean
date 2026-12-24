/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Labrador.RelaxedOpening
public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.CoordFork
public import CslibFrontier.Probability.JohnsonLindenstrauss.Modular
import CslibFrontier.Foundations.Algebra.UnitDiffVanishing
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generic 1-Round LaBRADOR Coordinate-Star Extraction and JL Soundness

Proves original explicit-constant 1-round relaxed extraction for the non-ZK LaBRADOR folding step
over any `spec : SplittingRingSpec`, motivated by [BeullensSeiler2023] (locator not verified):

1. **Coordinate-wise `c`-round extraction** (`StarLeafInv`, `extractCoordStarZ`,
   `extractCoordStarZ_sound`, `extractCRound`, `extractCRound_sound`): extracts `r` relaxed
   openings with `r`-independent bounds `D = 118`, `V = 2 * bZComp`, and inner Module-SIS bound
   `472 * bZComp` from an `O(r²)` `CoordStar` (`1 + 2 * r + r * (r - 1) / 2` transcripts).
2. **Computable two-bundle collision extraction** (`collideFoldBundles`,
   `collideFoldBundles_sound`, `collideFoldBundles_eq_none`): given two valid `FoldBundle`s opening
   the same `u₁`, either returns `none` (certifying identical normalized `s` vectors) or an
   explicit `IsEll2MSISSolution` on `B` (`2 * bT`) or `A` (`472 * bZComp`).
3. **Random-linear-combination bad-set bounds** (`omegaErr`, `omegaBadSet`, `omega_bad_card_le`,
   `omega_bad_fraction_le` `≤ 1 / |C|`; `psiErr`, `psiBadSet`, `psi_bad_card_le`,
   `psi_bad_fraction_le` `≤ (1 / minPrime) ^ ℓψ`), proved via a private `[Ring R]`
   unit-difference RLC bound (since `CslibFrontier.Probability.LinearCombination` is restricted to
   fields).
4. **JL finalization and lower-tail bound** (`finalizeJL`, `finalizeJL_sound`, `jlFailure_prob_le`),
   bridging `IsJLFailure` over uniform `JLSeed` to
   `Cslib.Probability.ModularJL.modular_jl_lower_tail_all_centered`.

Two inline private examples over `lab62SplittingSpec` (`r = 1, n = 1, L = 1, K = 1, mJl = 2,
ℓψ = 1`) exercise `extractCRound_sound` on a nonzero honest witness and verify strict `< 1` bounds
from `omega_bad_fraction_le` and `psi_bad_fraction_le` on a failing witness.

## Scope

* **Single-round algebraic/combinatorial extraction:** this module does not yet compose
  `coordStarFork` with two-call binding forking across the `ω` and `ψ` rounds or recurse across
  multiple folding levels; those live in downstream LaBRADOR modules.
* **Explicit `bpSq` and `βExt`:** because `LabradorFoldParams` omits `bpSq` and `βExt`,
  `finalizeJL` takes `βExt` explicitly while `IsJLFailure` and `finalizeJL_sound` take both `bpSq`
  and `βExt`.
* **Pure-`ℓ₁` challenge constant:** uses `T = 59` from `challengeC193114`, giving `D = 118` and
  inner Module-SIS bound `2 * 118 * (2 * bZComp) = 472 * bZComp` (independent of `r`).
* **Source correspondence:** original explicit-constant formalization motivated by
  [BeullensSeiler2023]; the primary source was not inspected locally, so no internal theorem,
  lemma, or section locators are attributed (locator not verified).

## Main definitions

* `Cslib.Crypto.Protocols.Labrador.StarLeafInv`, `extractCoordStarZ`: coordinate-star leaf
  invariant and `r`-independent relaxed-opening extractor (opaque behind
  `extractCoordStarZ_sound`).
* `Cslib.Crypto.Protocols.Labrador.FoldBundle`, `FoldBundle.toVecs`, `FoldBundle.Valid`,
  `IsJLFailure`, `LabradorFoldBreak`.
* `Cslib.Crypto.Protocols.Labrador.collideRelaxedOpenings` (opaque behind
  `collideRelaxedOpenings_sound` and `collideRelaxedOpenings_eq_none`),
  `extractCRound` (opaque behind `extractCRound_sound`),
  `collideFoldBundles` (opaque behind `collideFoldBundles_sound` and `collideFoldBundles_eq_none`),
  `omegaErr`, `omegaBadSet`, `psiErr`, `psiBadSet`, `finalizeJL`.

## Main results

* `Cslib.Crypto.Protocols.Labrador.collideRelaxedOpenings_sound`, `collideRelaxedOpenings_eq_none`.
* `Cslib.Crypto.Protocols.Labrador.extractCoordStarZ_sound`, `extractCRound_sound`.
* `Cslib.Crypto.Protocols.Labrador.collideFoldBundles_sound`, `collideFoldBundles_eq_none`.
* `Cslib.Crypto.Protocols.Labrador.omega_mem_badSet_of_eq`, `omega_good_of_err_zero`,
  `omega_bad_card_le`, `omega_bad_fraction_le`, `psi_mem_badSet_of_eq`, `psi_good_of_err_zero`,
  `psi_bad_card_le`, `psi_bad_fraction_le`.
* `Cslib.Crypto.Protocols.Labrador.finalizeJL_sound`, `jlFailure_prob_le`.

## References

* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Labrador

open Cslib Cslib.Probability
open Cslib.Crypto.Protocols.TreeSpecialSound Cslib.Probability.ModularJL Cslib.Probability.PMF
open scoped BigOperators ENNReal Matrix

/-! ### 1. Single-Coordinate Update Identities -/

private theorem sum_update_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {r : ℕ} (c : Fin r → R) (i : Fin r) (x : R) (v : Fin r → M) :
    (∑ a : Fin r, Function.update c i x a • v a) =
      (∑ a : Fin r, c a • v a) + (x - c i) • v i := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp only [Function.update_self, sub_smul]
  · intro a _ hai
    simp only [Function.update_of_ne hai, sub_self]
  · intro h
    exact (h (Finset.mem_univ i)).elim

private theorem sum_update_mul {R : Type*} [CommRing R] {r : ℕ}
    (c : Fin r → R) (i : Fin r) (x : R) (w : Fin r → R) :
    (∑ a : Fin r, Function.update c i x a * w a) =
      (∑ a : Fin r, c a * w a) + (x - c i) * w i := by
  simpa only [smul_eq_mul] using sum_update_smul c i x w

private theorem sum_mul_add_symm {R : Type*} [CommRing R] {r : ℕ}
    {g : Fin r → Fin r → R} (hgSym : ∀ a b, g a b = g b a) (c : Fin r → R) (i : Fin r) :
    (∑ a : Fin r, c a * (g a i + g i a)) = 2 * ∑ a : Fin r, c a * g a i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [hgSym i a]; ring

private theorem bilinear_update_expand {R : Type*} [CommRing R] {r : ℕ}
    (c : Fin r → R) (i : Fin r) (x : R) (M : Fin r → Fin r → R) :
    (∑ a : Fin r, ∑ b : Fin r, Function.update c i x a * Function.update c i x b * M a b) =
      (∑ a : Fin r, ∑ b : Fin r, c a * c b * M a b) +
      (∑ a : Fin r, c a * (M a i + M i a)) * (x - c i) +
      M i i * (x - c i) ^ 2 := by
  set δ := x - c i
  have hrow (a : Fin r) :
      (∑ b : Fin r, Function.update c i x a * Function.update c i x b * M a b) =
        Function.update c i x a * (∑ b : Fin r, c b * M a b + δ * M a i) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact congrArg _ (sum_update_mul c i x (M a))
  simp_rw [hrow]
  rw [sum_update_mul c i x (fun a => ∑ b : Fin r, c b * M a b + δ * M a i)]
  have hL : (∑ a : Fin r, c a * (∑ b : Fin r, c b * M a b + δ * M a i)) =
      (∑ a : Fin r, ∑ b : Fin r, c a * c b * M a b) + (∑ a : Fin r, c a * M a i) * δ := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
      (Finset.sum_congr rfl fun _ _ => by ring)
  have hmid : (∑ a : Fin r, c a * (M a i + M i a)) =
      (∑ a : Fin r, c a * M a i) + (∑ a : Fin r, c a * M i a) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hL, hmid]
  ring

/-! ### 2. `r`-Independent Coordinate-Star `c`-Round Extraction (`472 * V`) -/

private theorem sum_update_labChal_smul {spec : SplittingRingSpec} {n r : ℕ}
    (c : Fin r → LabChallenge) (i : Fin r) (x : LabChallenge) (v : Fin r → Fin n → spec.Ring) :
    (∑ a : Fin r, (Function.update c i x a).toRing spec • v a) =
      (∑ a : Fin r, (c a).toRing spec • v a) + (x.toRing spec - (c i).toRing spec) • v i := by
  simp_rw [Function.apply_update (fun _ (y : LabChallenge) => y.toRing spec)]
  exact sum_update_smul (fun a => (c a).toRing spec) i (x.toRing spec) v

private theorem update_diff_mulVec {spec : SplittingRingSpec} {κ n r : ℕ}
    {A : Matrix (Fin κ) (Fin n) spec.Ring} {t : Fin r → Fin κ → spec.Ring}
    {c : Fin r → LabChallenge} {i : Fin r} {x : LabChallenge}
    {u0 u1 : Fin n × Fin 64 → ℤ}
    (h0 : A *ᵥ liftIntVec spec u0 = ∑ a : Fin r, (c a).toRing spec • t a)
    (h1 : A *ᵥ liftIntVec spec u1 = ∑ a : Fin r, (Function.update c i x a).toRing spec • t a) :
    A *ᵥ liftIntVec spec (u1 - u0) = spec.ofIntPoly (x.val - (c i).val) • t i := by
  rw [liftIntVec_sub, Matrix.mulVec_sub, h1, h0, sum_update_labChal_smul, add_sub_cancel_left,
    spec.ofIntPoly_sub]
  rfl

private def mkDiffOp (spec : SplittingRingSpec) {n : ℕ} {c x : LabChallenge} (hne : x ≠ c)
    (uBase uNew : Fin n × Fin 64 → ℤ) : RelaxedOpening spec n :=
  ⟨x.val - c.val, uNew - uBase, by rw [spec.ofIntPoly_sub]; exact labChallenge_sub_isUnit spec hne⟩

private theorem mkDiffOp_valid {spec : SplittingRingSpec} {κ n r V : ℕ}
    {A : Matrix (Fin κ) (Fin n) spec.Ring} {t : Fin r → Fin κ → spec.Ring}
    {c : Fin r → LabChallenge} {i : Fin r} {x : LabChallenge} (hne : x ≠ c i)
    {u0 u1 : Fin n × Fin 64 → ℤ}
    (hv0 : polyVecEll2Sq u0 ≤ (V : ℤ) ^ 2) (hv1 : polyVecEll2Sq u1 ≤ (V : ℤ) ^ 2)
    (hA0 : A *ᵥ liftIntVec spec u0 = ∑ a : Fin r, (c a).toRing spec • t a)
    (hA1 : A *ᵥ liftIntVec spec u1 = ∑ a : Fin r, (Function.update c i x a).toRing spec • t a) :
    (mkDiffOp spec hne u0 u1).Valid A (t i) 118 (2 * V) :=
  ⟨labChallenge_diff_l1_le _ _, polyVecEll2Sq_sub_le hv1 hv0, update_diff_mulVec hA0 hA1⟩

private theorem affine_of_toVec_eq {spec : SplittingRingSpec} {n : ℕ}
    {c x : LabChallenge} {uBase uNew : Fin n × Fin 64 → ℤ} (hne : x ≠ c)
    {s : Fin n → spec.Ring} (heq : (mkDiffOp spec hne uBase uNew).toVec = s) :
    liftIntVec spec uNew = liftIntVec spec uBase + (x.toRing spec - c.toRing spec) • s := by
  rw [← sub_eq_iff_eq_add', ← liftIntVec_sub, ← heq]
  have hd := (mkDiffOp spec hne uBase uNew).denom_smul_toVec
  dsimp only [mkDiffOp] at hd
  rw [spec.ofIntPoly_sub] at hd
  exact hd.symm

private def checkOpeningPair {spec : SplittingRingSpec} {n : ℕ}
    (opA opB : RelaxedOpening spec n) : Unit ⊕ (Fin n → spec.Ring) :=
  if spec.ofIntPoly opA.denom • liftIntVec spec opB.num =
      spec.ofIntPoly opB.denom • liftIntVec spec opA.num then
    .inl ()
  else
    .inr (liftIntVec spec (relaxedCollisionVec opB opA))

private theorem checkOpeningPair_sound {spec : SplittingRingSpec} {κ n D V : ℕ}
    {A : Matrix (Fin κ) (Fin n) spec.Ring} {ti : Fin κ → spec.Ring}
    {opA opB : RelaxedOpening spec n}
    (hA : opA.Valid A ti D V) (hB : opB.Valid A ti D V) :
    (checkOpeningPair opA opB = .inl () → opB.toVec = opA.toVec) ∧
    (∀ u, checkOpeningPair opA opB = .inr u → IsEll2MSISSolution spec (2 * (D * V)) A u) := by
  dsimp only [checkOpeningPair]
  split_ifs with h
  · exact ⟨fun _ => (RelaxedOpening.toVec_eq_iff opB opA).mpr h, fun _ hc => (by cases hc)⟩
  · have hne : opB.toVec ≠ opA.toVec := fun he =>
      h ((RelaxedOpening.toVec_eq_iff opB opA).mp he)
    refine ⟨fun hc => (by cases hc), fun u hc => ?_⟩
    cases hc
    exact relaxedOpening_collision_msis A ti hB hA hne

/-- Computably compare two `r`-tuples of `RelaxedOpening`s: returns `none` when all `r` normalized
ring vectors agree (`∀ i, (opB i).toVec = (opA i).toVec`), or `some u` with an explicit
cross-multiplied Module-SIS kernel vector on the first disagreeing coordinate. Kept opaque behind
`collideRelaxedOpenings_sound` and `collideRelaxedOpenings_eq_none`. -/
def collideRelaxedOpenings {spec : SplittingRingSpec} {r n : ℕ}
    (opA opB : Fin r → RelaxedOpening spec n) : Option (Fin n → spec.Ring) :=
  match sequenceFinSum r (fun i => checkOpeningPair (opA i) (opB i)) with
  | .inl _ => none
  | .inr u => some u

/-- Any vector `u` returned by `collideRelaxedOpenings` on two valid `RelaxedOpening` tuples for
the same commitments `t` under matrix `A` is an `IsEll2MSISSolution` of `ℓ₂` bound
`2 * (D * V)`. -/
theorem collideRelaxedOpenings_sound {spec : SplittingRingSpec} {κ n r D V : ℕ}
    {A : Matrix (Fin κ) (Fin n) spec.Ring} {t : Fin r → Fin κ → spec.Ring}
    {opA opB : Fin r → RelaxedOpening spec n}
    (hA : ∀ i, (opA i).Valid A (t i) D V) (hB : ∀ i, (opB i).Valid A (t i) D V)
    {u : Fin n → spec.Ring} (hc : collideRelaxedOpenings opA opB = some u) :
    IsEll2MSISSolution spec (2 * (D * V)) A u := by
  dsimp only [collideRelaxedOpenings] at hc
  have h := sequenceFinSum_sound (R := IsEll2MSISSolution spec (2 * (D * V)) A)
    (P := fun i (_ : Unit) => (opB i).toVec = (opA i).toVec)
    (f := fun i => checkOpeningPair (opA i) (opB i)) fun i => by
      have hpair := checkOpeningPair_sound (hA i) (hB i)
      cases hm : checkOpeningPair (opA i) (opB i) with
      | inl _ => exact hpair.1 hm
      | inr _ => exact hpair.2 _ hm
  cases hm : sequenceFinSum r (fun i => checkOpeningPair (opA i) (opB i)) with
  | inl _ => simp only [hm, reduceCtorEq] at hc
  | inr u' =>
    simp only [hm, Option.some.injEq] at hc
    subst hc
    rwa [hm] at h

/-- When `collideRelaxedOpenings` returns `none`, both `RelaxedOpening` tuples normalize to the
same ring-vector tuple. -/
theorem collideRelaxedOpenings_eq_none {spec : SplittingRingSpec} {r n : ℕ}
    {opA opB : Fin r → RelaxedOpening spec n} (hc : collideRelaxedOpenings opA opB = none) :
    (fun i => (opB i).toVec) = (fun i => (opA i).toVec) := by
  dsimp only [collideRelaxedOpenings] at hc
  have hseq := sequenceFinSum_sound (R := fun _ => True)
    (P := fun i (_ : Unit) => (opB i).toVec = (opA i).toVec)
    (f := fun i => checkOpeningPair (opA i) (opB i)) fun i => by
      dsimp only [checkOpeningPair]
      split_ifs with h
      · exact (RelaxedOpening.toVec_eq_iff (opB i) (opA i)).mpr h
      · trivial
  cases hs : sequenceFinSum r (fun i => checkOpeningPair (opA i) (opB i)) with
  | inr _ => simp only [hs, reduceCtorEq] at hc
  | inl _ =>
    rw [hs] at hseq
    exact funext hseq

/-- Pointwise leaf invariant for `extractCoordStarZ`: an integer response `u` has squared `ℓ₂` norm
at most `V ^ 2` and satisfies the linear commitment, Gram, and aggregated-linear checks at `c`. -/
@[expose] def StarLeafInv {spec : SplittingRingSpec} {κ n r : ℕ}
    (A : Matrix (Fin κ) (Fin n) spec.Ring) (t : Fin r → Fin κ → spec.Ring)
    (g h : Fin r → Fin r → spec.Ring) (φ : Fin r → Fin n → spec.Ring) (V : ℕ)
    (c : Fin r → LabChallenge) (u : Fin n × Fin 64 → ℤ) : Prop :=
  let z := liftIntVec spec u
  let cR : Fin r → spec.Ring := fun a => (c a).toRing spec
  polyVecEll2Sq u ≤ (V : ℤ) ^ 2 ∧
  A *ᵥ z = ∑ a : Fin r, cR a • t a ∧
  z ⬝ᵥ z = ∑ a : Fin r, ∑ b : Fin r, cR a * cR b * g a b ∧
  (∑ a : Fin r, cR a • φ a) ⬝ᵥ z = ∑ a : Fin r, ∑ b : Fin r, cR a * cR b * h a b

private theorem star_quad_coeffs {spec : SplittingRingSpec} {n r : ℕ}
    {M : Fin r → Fin r → spec.Ring} {c₀ : Fin r → LabChallenge} {i : Fin r}
    {x₁ x₂ : LabChallenge} (hne10 : x₁ ≠ c₀ i) (hne20 : x₂ ≠ c₀ i) (hne21 : x₂ ≠ x₁)
    {u0 u1 v0 v1 : Fin n → spec.Ring}
    (h0 : u0 ⬝ᵥ v0 = ∑ a, ∑ b, (c₀ a).toRing spec * (c₀ b).toRing spec * M a b)
    (h1 : (u0 + (x₁.toRing spec - (c₀ i).toRing spec) • u1) ⬝ᵥ
          (v0 + (x₁.toRing spec - (c₀ i).toRing spec) • v1) =
        ∑ a, ∑ b, (Function.update c₀ i x₁ a).toRing spec *
          (Function.update c₀ i x₁ b).toRing spec * M a b)
    (h2 : (u0 + (x₂.toRing spec - (c₀ i).toRing spec) • u1) ⬝ᵥ
          (v0 + (x₂.toRing spec - (c₀ i).toRing spec) • v1) =
        ∑ a, ∑ b, (Function.update c₀ i x₂ a).toRing spec *
          (Function.update c₀ i x₂ b).toRing spec * M a b) :
    u0 ⬝ᵥ v1 + u1 ⬝ᵥ v0 = ∑ a : Fin r, (c₀ a).toRing spec * (M a i + M i a) ∧
    u1 ⬝ᵥ v1 = M i i := by
  let cR : Fin r → spec.Ring := fun a => (c₀ a).toRing spec
  let k0 := u0 ⬝ᵥ v0 - ∑ a, ∑ b, cR a * cR b * M a b
  let k1 := (u0 ⬝ᵥ v1 + u1 ⬝ᵥ v0) - ∑ a, cR a * (M a i + M i a)
  let k2 := u1 ⬝ᵥ v1 - M i i
  have mkZ (x : LabChallenge)
      (hx : (u0 + (x.toRing spec - cR i) • u1) ⬝ᵥ (v0 + (x.toRing spec - cR i) • v1) =
        ∑ a, ∑ b, (Function.update c₀ i x a).toRing spec *
          (Function.update c₀ i x b).toRing spec * M a b) :
      k0 + k1 * (x.toRing spec - cR i) + k2 * (x.toRing spec - cR i) ^ 2 = 0 := by
    simp_rw [Function.apply_update (fun _ (y : LabChallenge) => y.toRing spec)] at hx
    rw [bilinear_update_expand cR i (x.toRing spec) M] at hx
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hx
    dsimp only [k0, k1, k2]
    rw [← sub_eq_zero.mpr hx]
    ring
  obtain ⟨_, rk1, rk2⟩ := quad_zero_of_three_unit_diff
    (a₀ := k0) (a₁ := k1) (a₂ := k2) (x₀ := 0)
    (x₁ := x₁.toRing spec - cR i) (x₂ := x₂.toRing spec - cR i)
    (by simpa only [sub_zero] using labChallenge_sub_isUnit spec hne10)
    (by simpa only [sub_zero] using labChallenge_sub_isUnit spec hne20)
    (by simpa only [sub_sub_sub_cancel_right] using labChallenge_sub_isUnit spec hne21)
    (by simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, k0]
        exact sub_eq_zero.mpr h0)
    (mkZ x₁ h1) (mkZ x₂ h2)
  exact ⟨sub_eq_zero.mp rk1, sub_eq_zero.mp rk2⟩

private theorem star_cross_gram {spec : SplittingRingSpec} {n r : ℕ}
    {g : Fin r → Fin r → spec.Ring} (hgSym : ∀ a b, g a b = g b a)
    {c₀ : Fin r → LabChallenge} {i j : Fin r} (hij : i < j)
    {xj xij : LabChallenge} (hnej : xj ≠ c₀ j) (hneij : xij ≠ c₀ i)
    {z0 zj si sj : Fin n → spec.Ring}
    (hzj : zj = z0 + (xj.toRing spec - (c₀ j).toRing spec) • sj)
    (hGdiag : si ⬝ᵥ si = g i i)
    (hGlin : si ⬝ᵥ z0 = ∑ a : Fin r, (c₀ a).toRing spec * g a i)
    (hGj : zj ⬝ᵥ zj = ∑ a, ∑ b, (Function.update c₀ j xj a).toRing spec *
        (Function.update c₀ j xj b).toRing spec * g a b)
    (hGij : (zj + (xij.toRing spec - (c₀ i).toRing spec) • si) ⬝ᵥ
          (zj + (xij.toRing spec - (c₀ i).toRing spec) • si) =
        ∑ a, ∑ b, (Function.update (Function.update c₀ j xj) i xij a).toRing spec *
          (Function.update (Function.update c₀ j xj) i xij b).toRing spec * g a b) :
    si ⬝ᵥ sj = g i j := by
  let cj := Function.update c₀ j xj
  let cjR : Fin r → spec.Ring := fun a => (cj a).toRing spec
  have hcji : cjR i = (c₀ i).toRing spec := by
    simp only [cjR, cj, Function.update_of_ne (ne_of_lt hij)]
  simp_rw [Function.apply_update (fun _ (y : LabChallenge) => y.toRing spec)
    (Function.update c₀ j xj) i xij] at hGij
  rw [bilinear_update_expand cjR i (xij.toRing spec) g, hcji, sum_mul_add_symm hgSym] at hGij
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm zj si, hGj, hGdiag] at hGij
  have hlinJ : si ⬝ᵥ zj = ∑ a : Fin r, cjR a * g a i := by
    apply sub_eq_zero.mp
    apply spec.two_isUnit.mul_right_eq_zero.mp
    apply (labChallenge_sub_isUnit spec hneij).mul_right_eq_zero.mp
    rw [← sub_eq_zero.mpr hGij]
    ring
  have hcjSum : (∑ a : Fin r, cjR a * g a i) =
      (∑ a : Fin r, (c₀ a).toRing spec * g a i) +
        (xj.toRing spec - (c₀ j).toRing spec) * g j i := by
    dsimp only [cjR, cj]
    simp_rw [Function.apply_update (fun _ (y : LabChallenge) => y.toRing spec)]
    exact sum_update_mul (fun a => (c₀ a).toRing spec) j (xj.toRing spec) (fun a => g a i)
  rw [hzj, dotProduct_add, dotProduct_smul, smul_eq_mul, hGlin, hcjSum] at hlinJ
  exact ((labChallenge_sub_isUnit spec hnej).mul_left_cancel
    (add_left_cancel hlinJ)).trans (hgSym j i)

/-- Extract `r` relaxed openings with `r`-independent bounds `(D = 118, V = 2 * bZComp)` from a
`CoordStar` of folded integer responses, or return an explicit Module-SIS kernel vector for `A` of
norm at most `472 * bZComp`. Kept opaque behind `extractCoordStarZ_sound`. -/
def extractCoordStarZ (spec : SplittingRingSpec) {r n : ℕ}
    (st : CoordStar LabChallenge r (Fin n × Fin 64 → ℤ)) :
    (Fin r → RelaxedOpening spec n) ⊕ (Fin n → spec.Ring) :=
  let op1 (i : Fin r) := mkDiffOp spec (st.ne10 i) st.baseVal (st.val1 i)
  match collideRelaxedOpenings op1 (fun i => mkDiffOp spec (st.ne20 i) st.baseVal (st.val2 i)) with
  | some u => .inr u
  | none =>
    match sequenceUpperTriSum r () (fun i j hij =>
        checkOpeningPair (op1 i)
          (mkDiffOp spec (st.neCross i j hij) (st.val1 j) (st.valCross i j hij))) with
    | .inr u => .inr u
    | .inl _ => .inl op1

/-- Soundness of `extractCoordStarZ`: from any `CoordStar` satisfying `StarLeafInv` with symmetric
`g`, returns either `r` valid relaxed openings with `r`-independent bounds `(118, 2 * V)` matching
the full Gram matrix `g` and diagonal `h i i`, or an `IsEll2MSISSolution` for `A` of bound
`472 * V`. -/
theorem extractCoordStarZ_sound {spec : SplittingRingSpec} {κ n r V : ℕ}
    {A : Matrix (Fin κ) (Fin n) spec.Ring} {t : Fin r → Fin κ → spec.Ring}
    {g h : Fin r → Fin r → spec.Ring} (hgSym : ∀ a b, g a b = g b a)
    {φ : Fin r → Fin n → spec.Ring}
    {st : CoordStar LabChallenge r (Fin n × Fin 64 → ℤ)}
    (hAll : st.All (StarLeafInv A t g h φ V)) :
    match extractCoordStarZ spec st with
    | .inl ops =>
        (∀ i, (ops i).Valid A (t i) 118 (2 * V)) ∧
        (∀ i j, (ops i).toVec ⬝ᵥ (ops j).toVec = g i j) ∧
        (∀ i, φ i ⬝ᵥ (ops i).toVec = h i i)
    | .inr u => IsEll2MSISSolution spec (472 * V) A u := by
  have ⟨⟨hv0, hA0, hG0, hH0⟩, h1, h2, hC⟩ := hAll
  let op1 (i : Fin r) := mkDiffOp spec (st.ne10 i) st.baseVal (st.val1 i)
  have hop1 (i : Fin r) : (op1 i).Valid A (t i) 118 (2 * V) :=
    mkDiffOp_valid (st.ne10 i) hv0 (h1 i).1 hA0 (h1 i).2.1
  dsimp only [extractCoordStarZ]
  cases hm2 : collideRelaxedOpenings op1
      (fun i => mkDiffOp spec (st.ne20 i) st.baseVal (st.val2 i)) with
  | some u =>
    exact (collideRelaxedOpenings_sound hop1
      (fun i => mkDiffOp_valid (st.ne20 i) hv0 (h2 i).1 hA0 (h2 i).2.1) hm2).mono (by omega)
  | none =>
    dsimp only
    have hs2 := congrFun (collideRelaxedOpenings_eq_none hm2)
    let opC (i j : Fin r) (hij : i < j) :=
      mkDiffOp spec (st.neCross i j hij) (st.val1 j) (st.valCross i j hij)
    have hsC := sequenceUpperTriSum_sound (dflt := ()) (R := IsEll2MSISSolution spec (472 * V) A)
      (P := fun i j hij (_ : Unit) => (opC i j hij).toVec = (op1 i).toVec)
      (f := fun i j hij => checkOpeningPair (op1 i) (opC i j hij)) fun i j hij => by
        have hvalid : (opC i j hij).Valid A (t i) 118 (2 * V) := by
          have hne' : st.altCross i j hij ≠ Function.update st.base j (st.alt1 j) i := by
            rw [Function.update_of_ne (ne_of_lt hij)]
            exact st.neCross i j hij
          have hv := mkDiffOp_valid hne' (h1 j).1 (hC i j hij).1 (h1 j).2.1 (hC i j hij).2.1
          simpa only [opC, mkDiffOp, Function.update_of_ne (ne_of_lt hij)] using hv
        have hc := checkOpeningPair_sound (hop1 i) hvalid
        cases hcm : checkOpeningPair (op1 i) (opC i j hij) with
        | inl _ => exact hc.1 hcm
        | inr _ => exact (hc.2 _ hcm).mono (by omega)
    cases hmC : sequenceUpperTriSum r () (fun i j hij => checkOpeningPair (op1 i)
        (opC i j hij)) with
    | inr _ => simpa only [hmC] using hsC
    | inl _ =>
      dsimp only
      rw [hmC] at hsC
      have hz1 (i : Fin r) := affine_of_toVec_eq (st.ne10 i) (rfl : (op1 i).toVec = _)
      have hz2 (i : Fin r) := affine_of_toVec_eq (st.ne20 i) (hs2 i)
      have hdiag (i : Fin r) :
          (op1 i).toVec ⬝ᵥ liftIntVec spec st.baseVal = ∑ a, (st.base a).toRing spec * g a i ∧
          (op1 i).toVec ⬝ᵥ (op1 i).toVec = g i i ∧ φ i ⬝ᵥ (op1 i).toVec = h i i := by
        obtain ⟨hgL, hgD⟩ := star_quad_coeffs (M := g) (u1 := (op1 i).toVec) (v1 := (op1 i).toVec)
          (st.ne10 i) (st.ne20 i) (st.ne21 i) hG0 (by simpa only [← hz1 i] using (h1 i).2.2.1)
          (by simpa only [← hz2 i] using (h2 i).2.2.1)
        rw [dotProduct_comm (liftIntVec spec st.baseVal), ← two_mul, sum_mul_add_symm hgSym] at hgL
        obtain ⟨_, hhD⟩ := star_quad_coeffs (M := h) (u1 := φ i) (v1 := (op1 i).toVec)
          (st.ne10 i) (st.ne20 i) (st.ne21 i) hH0
          (by simpa only [← sum_update_labChal_smul, ← hz1 i] using (h1 i).2.2.2)
          (by simpa only [← sum_update_labChal_smul, ← hz2 i] using (h2 i).2.2.2)
        exact ⟨spec.two_isUnit.mul_left_cancel hgL, hgD, hhD⟩
      have hGlt (i j : Fin r) (hij : i < j) : (op1 i).toVec ⬝ᵥ (op1 j).toVec = g i j :=
        star_cross_gram hgSym hij (st.ne10 j) (st.neCross i j hij) (hz1 j) (hdiag i).2.1
          (hdiag i).1 (h1 j).2.2.1
          (by simpa only [← affine_of_toVec_eq (st.neCross i j hij) (hsC i j hij)]
            using (hC i j hij).2.2.1)
      refine ⟨hop1, fun i j => ?_, fun i => (hdiag i).2.2⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hGlt i j hij
      · exact (hdiag i).2.1
      · exact (dotProduct_comm _ _).trans ((hGlt j i hji).trans (hgSym j i))

/-! ### 3. `FoldBundle`, `LabradorFoldBreak`, `extractCRound`, and Bundle Collisions -/

/-- Intermediate extracted bundle from the `c`-round: outer `tLimbs` plus `r` relaxed openings. -/
structure FoldBundle (spec : SplittingRingSpec) {r : ℕ} (n : ℕ)
    (fp : LabradorFoldParams spec r) where
  /-- Common short `tLimbs` opening of `u₁`. -/
  tLimbs : Fin (r * fp.κ * fp.d₁) × Fin 64 → ℤ
  /-- Relaxed openings of each inner commitment `t_i` (with `D = 118`, `V = 2 * bZComp`). -/
  sOps : Fin r → RelaxedOpening spec n

/-- Normalized ring-vector witness `(s_0, …, s_{r-1})` of a `FoldBundle`. -/
@[expose] noncomputable def FoldBundle.toVecs {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (bd : FoldBundle spec n fp) :
    Fin r → Fin n → spec.Ring :=
  fun i => (bd.sOps i).toVec

/-- Validity of a `FoldBundle` with respect to `u₁` and bounds `(bZComp, bT)`. -/
@[expose] def FoldBundle.Valid {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    (u₁ : Fin fp.κ₁ → spec.Ring) (bZComp bT : ℕ) (bd : FoldBundle spec n fp) : Prop :=
  crs.matB *ᵥ liftIntVec spec bd.tLimbs = u₁ ∧
  polyVecEll2Sq bd.tLimbs ≤ (bT : ℤ) ^ 2 ∧
  ∀ i : Fin r, (bd.sOps i).Valid crs.matA (tOfLimbs spec fp.b₁ fp.d₁ bd.tLimbs i)
    118 (2 * bZComp)

/-- Predicate asserting a modular JL lower-tail failure at threshold `bpSq` and target `βExt`. -/
@[expose] def IsJLFailure (spec : SplittingRingSpec) {r n mJl : ℕ} (bpSq βExt : ℕ)
    (Ω : JLSeed mJl (r * (n * 64))) (sInt : Fin r → Fin n × Fin 64 → ℤ) : Prop :=
  (∀ i p, 2 * |sInt i p| ≤ (spec.modulus : ℤ)) ∧
  (βExt : ℤ) ^ 2 < (∑ i : Fin r, polyVecEll2Sq (sInt i)) ∧
  (∑ row : Fin mJl, (jlProject spec Ω sInt row) ^ 2) ≤ (bpSq : ℤ)

/-- Failure/break outcome of 1-round LaBRADOR extraction: a Module-SIS break on `A`, `B`, or `C`,
or a modular JL lower-tail failure retaining the commitment `u₁`, JL seed `Ω`, and opening
`FoldBundle` so `collideFoldBundles` can extract a Module-SIS break on any disagreeing opening. -/
inductive LabradorFoldBreak (spec : SplittingRingSpec) {r : ℕ} (n : ℕ)
    (fp : LabradorFoldParams spec r) where
  /-- Short nonzero kernel vector for inner commitment matrix `A`. -/
  | msisA (u : Fin n → spec.Ring)
  /-- Short nonzero kernel vector for outer commitment matrix `B`. -/
  | msisB (u : Fin (r * fp.κ * fp.d₁) → spec.Ring)
  /-- Short nonzero kernel vector for outer commitment matrix `C`. -/
  | msisC (u : Fin ((r * r + r * r) * fp.d₂) → spec.Ring)
  /-- Centered witness bound to `u₁` via `bd` exceeding `βExt` yet passing JL under `Ω`. -/
  | jlFail (u₁ : Fin fp.κ₁ → spec.Ring) (Ω : JLSeed fp.mJl (r * (n * 64)))
      (bd : FoldBundle spec n fp) (sInt : Fin r → Fin n × Fin 64 → ℤ)

private def checkFoldLeaf {spec : SplittingRingSpec} {r n : ℕ}
    (fp : LabradorFoldParams spec r) (ref op : FoldedOpening n fp) :
    (Fin n × Fin 64 → ℤ) ⊕ LabradorFoldBreak spec n fp :=
  if liftIntVec spec op.tLimbs = liftIntVec spec ref.tLimbs then
    if liftIntVec spec op.ghLimbs = liftIntVec spec ref.ghLimbs then
      .inl (recompZInt fp.bz op.zLimbs)
    else .inr (.msisC (liftIntVec spec (op.ghLimbs - ref.ghLimbs)))
  else .inr (.msisB (liftIntVec spec (op.tLimbs - ref.tLimbs)))

/-- Extract a `FoldBundle` (or a Module-SIS break on `A`/`B`/`C`) from an `O(r²)` `CoordStar` of
`FoldedOpening`s. Kept opaque behind `extractCRound_sound`. -/
def extractCRound {spec : SplittingRingSpec} {r n : ℕ}
    (fp : LabradorFoldParams spec r)
    (st : CoordStar LabChallenge r (FoldedOpening n fp)) :
    FoldBundle spec n fp ⊕ LabradorFoldBreak spec n fp :=
  match st.mapOrBreak (checkFoldLeaf fp st.baseVal) with
  | .inr brk => .inr brk
  | .inl zSt => match extractCoordStarZ spec zSt with
    | .inr u => .inr (.msisA u)
    | .inl ops => .inl ⟨st.baseVal.tLimbs, ops⟩

/-- Soundness of `extractCRound`: from any valid `CoordStar` of `1 + 2 * r + r * (r - 1) / 2`
folded openings, yields either a `FoldBundle` (with `r`-independent bounds `D = 118`,
`V = 2 * bZComp`) satisfying `evalConstraint α φAgg s = bAgg`, or a Module-SIS break on `A`
(`472 * bZComp`), `B` (`2 * bT`), or `C` (`2 * bGH`). -/
theorem extractCRound_sound {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    {u₁ : Fin fp.κ₁ → spec.Ring} {u₂ : Fin fp.κ₂ → spec.Ring}
    {α : Fin r → Fin r → spec.Ring} {φAgg : Fin r → Fin n → spec.Ring} {bAgg : spec.Ring}
    {bZ : Fin fp.dz → ℕ} {bT bGH : ℕ}
    {st : CoordStar LabChallenge r (FoldedOpening n fp)}
    (hAll : st.All fun c op =>
      op.AlgValid crs u₁ u₂ α φAgg bAgg c ∧ op.NormValid bZ bT bGH) :
    let bZComp := ∑ ℓ : Fin fp.dz, fp.bz ^ ℓ.val * bZ ℓ
    match extractCRound fp st with
    | .inl bd => bd.Valid crs u₁ bZComp bT ∧ evalConstraint α φAgg bd.toVecs = bAgg
    | .inr (.msisA u) => IsEll2MSISSolution spec (472 * bZComp) crs.matA u
    | .inr (.msisB u) => IsEll2MSISSolution spec (2 * bT) crs.matB u
    | .inr (.msisC u) => IsEll2MSISSolution spec (2 * bGH) crs.matC u
    | .inr (.jlFail ..) => False := by
  intro bZComp
  let ref := st.baseVal
  obtain ⟨⟨hrB, hrC, _, hrSym, hrAgg, _, _⟩, ⟨_, hrTb, hrGHb⟩⟩ := hAll.1
  let tR := tOfLimbs spec fp.b₁ fp.d₁ ref.tLimbs
  let gR := gOfLimbs spec fp.b₂ fp.d₂ ref.ghLimbs
  let hR := hOfLimbs spec fp.b₂ fp.d₂ ref.ghLimbs
  let IsMSIS : LabradorFoldBreak spec n fp → Prop
    | .msisA u => IsEll2MSISSolution spec (472 * bZComp) crs.matA u
    | .msisB u => IsEll2MSISSolution spec (2 * bT) crs.matB u
    | .msisC u => IsEll2MSISSolution spec (2 * bGH) crs.matC u
    | .jlFail .. => False
  have hchk := CoordStar.mapOrBreak_sound (f := checkFoldLeaf fp ref)
    (Q := StarLeafInv crs.matA tR gR hR φAgg bZComp) (R := IsMSIS)
    hAll fun _ op ⟨⟨hB, hC, hA, _, _, hH, hG⟩, ⟨hNz, hNt, hNgh⟩⟩ => by
      dsimp only [checkFoldLeaf]
      split_ifs with ht hgh
      · have hteq : tOfLimbs spec fp.b₁ fp.d₁ op.tLimbs = tR := by simp only [tOfLimbs, tR, ht]
        have hgeq : gOfLimbs spec fp.b₂ fp.d₂ op.ghLimbs = gR := by simp only [gOfLimbs, gR, hgh]
        have hheq : hOfLimbs spec fp.b₂ fp.d₂ op.ghLimbs = hR := by simp only [hOfLimbs, hR, hgh]
        exact ⟨multiLimb_polyVec_ell2Sq_le fp.bz fp.dz op.zLimbs bZ hNz,
          by rw [hA, hteq], by rw [hG, hgeq], by rw [hH, hheq]⟩
      · exact shortOpening_collision_msis spec crs.matC hNgh hrGHb (hC.trans hrC.symm) hgh
      · exact shortOpening_collision_msis spec crs.matB hNt hrTb (hB.trans hrB.symm) ht
  dsimp only [extractCRound]
  cases hm : st.mapOrBreak (checkFoldLeaf fp ref) with
  | inr brk =>
    rw [hm] at hchk
    cases brk <;> exact hchk
  | inl zSt =>
    dsimp only
    rw [hm] at hchk
    have hp := extractCoordStarZ_sound hrSym hchk
    cases hres : extractCoordStarZ spec zSt with
    | inr _ =>
      dsimp only
      rwa [hres] at hp
    | inl _ =>
      dsimp only
      rw [hres] at hp
      rcases hp with ⟨hV, hG, hH⟩
      refine ⟨⟨hrB, hrTb, hV⟩, ?_⟩
      simp only [FoldBundle.toVecs, evalConstraint, evalQuad, evalLin, hG, hH]
      exact hrAgg

/-- Computably compare two `FoldBundle`s opening the same `u₁`: returns `none` if they agree on
both `tLimbs` and every normalized `s_i`, or `some (.msisB _)` / `some (.msisA _)` on disagreement.
Kept opaque behind `collideFoldBundles_sound` and `collideFoldBundles_eq_none`. -/
def collideFoldBundles {spec : SplittingRingSpec} {r n : ℕ}
    (fp : LabradorFoldParams spec r) (b₀ b₁ : FoldBundle spec n fp) :
    Option (LabradorFoldBreak spec n fp) :=
  if liftIntVec spec b₁.tLimbs = liftIntVec spec b₀.tLimbs then
    (collideRelaxedOpenings b₀.sOps b₁.sOps).map .msisA
  else
    some (.msisB (liftIntVec spec (b₁.tLimbs - b₀.tLimbs)))

/-- Any break returned by `collideFoldBundles` is a valid Module-SIS solution on `A`
(`472 * bZComp`) or `B` (`2 * bT`). -/
theorem collideFoldBundles_sound {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    {u₁ : Fin fp.κ₁ → spec.Ring} {bZComp bT : ℕ} {b₀ b₁ : FoldBundle spec n fp}
    (h₀ : b₀.Valid crs u₁ bZComp bT) (h₁ : b₁.Valid crs u₁ bZComp bT)
    {brk : LabradorFoldBreak spec n fp} (hc : collideFoldBundles fp b₀ b₁ = some brk) :
    match brk with
    | .msisA u => IsEll2MSISSolution spec (472 * bZComp) crs.matA u
    | .msisB u => IsEll2MSISSolution spec (2 * bT) crs.matB u
    | .msisC _ | .jlFail .. => False := by
  dsimp only [collideFoldBundles] at hc
  split_ifs at hc with ht
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hteq : tOfLimbs spec fp.b₁ fp.d₁ b₁.tLimbs = tOfLimbs spec fp.b₁ fp.d₁ b₀.tLimbs := by
      simp only [tOfLimbs, ht]
    exact (collideRelaxedOpenings_sound h₀.2.2 (fun i => hteq ▸ h₁.2.2 i) hu).mono (by omega)
  · cases hc
    exact shortOpening_collision_msis spec crs.matB h₁.2.1 h₀.2.1 (h₁.1.trans h₀.1.symm) ht

/-- If `collideFoldBundles` returns `none`, both bundles have identical normalized `s` vectors. -/
theorem collideFoldBundles_eq_none {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} {b₀ b₁ : FoldBundle spec n fp}
    (hc : collideFoldBundles fp b₀ b₁ = none) : b₁.toVecs = b₀.toVecs := by
  dsimp only [collideFoldBundles] at hc
  split_ifs at hc with ht
  exact collideRelaxedOpenings_eq_none (Option.map_eq_none_iff.mp hc)

/-! ### 4. `ω`-Round and `ℓψ`-Fold `ψ`-Round RLC Bad-Set Bounds -/

private theorem rlc_bad_card_le {C R : Type*} [Fintype C] [Ring R] [DecidableEq R]
    {M : ℕ} (emb : C → R) (hunit : ∀ a b : C, a ≠ b → IsUnit (emb a - emb b))
    (err : Fin M → R) (hne : ∃ k : Fin M, err k ≠ 0) :
    (Finset.univ.filter fun v : Fin M → C => ∑ j : Fin M, emb (v j) * err j = 0).card ≤
      Fintype.card C ^ (M - 1) := by
  obtain ⟨k, hk⟩ := hne
  let e := Equiv.piSplitAt k (fun _ : Fin M => C)
  have hsum : (Finset.univ.filter fun v : Fin M → C =>
        ∑ j : Fin M, emb (v j) * err j = 0).card =
      ∑ rest : {j : Fin M // j ≠ k} → C, (Finset.univ.filter fun x : C =>
        ∑ j : Fin M, emb (e.symm (x, rest) j) * err j = 0).card := by
    rw [Finset.card_filter, ← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
  have hfib (rest : {j : Fin M // j ≠ k} → C) :
      (Finset.univ.filter fun x : C =>
        ∑ j : Fin M, emb (e.symm (x, rest) j) * err j = 0).card ≤ 1 := by
    refine Finset.card_le_one_iff.mpr fun {a b} ha hb => ?_
    by_contra hab
    have hs : (∑ j : Fin M, emb (e.symm (a, rest) j) * err j) -
        (∑ j : Fin M, emb (e.symm (b, rest) j) * err j) = 0 := by
      rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, sub_zero]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k] at hs
    · simp only [e, Equiv.piSplitAt_symm_apply, ↓reduceDIte, ← sub_mul] at hs
      exact hk ((hunit a b hab).mul_right_eq_zero.mp hs)
    · intro j _ hjk
      simp only [e, Equiv.piSplitAt_symm_apply, hjk, ↓reduceDIte, sub_self]
    · intro h
      exact (h (Finset.mem_univ k)).elim
  rw [hsum]
  refine (Finset.sum_le_sum fun rest _ => hfib rest).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fun,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

private theorem rlc_bad_fraction_le {C R : Type*} [Fintype C] [Nonempty C] [Ring R] [DecidableEq R]
    {M : ℕ} (emb : C → R) (hunit : ∀ a b : C, a ≠ b → IsUnit (emb a - emb b))
    (err : Fin M → R) (hne : ∃ k : Fin M, err k ≠ 0) :
    ((Finset.univ.filter fun v : Fin M → C =>
        ∑ j : Fin M, emb (v j) * err j = 0).card : ℝ) /
      Fintype.card (Fin M → C) ≤ 1 / (Fintype.card C : ℝ) := by
  have hM : 1 ≤ M := let ⟨k, _⟩ := hne; Nat.succ_le_of_lt k.pos
  have hC : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  have hle : ((Finset.univ.filter fun v : Fin M → C =>
        ∑ j : Fin M, emb (v j) * err j = 0).card : ℝ) ≤
      (Fintype.card C : ℝ) ^ (M - 1) := by exact_mod_cast rlc_bad_card_le emb hunit err hne
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine (div_le_div_of_nonneg_right hle (by positivity)).trans_eq ?_
  rw [show (Fintype.card C : ℝ) ^ M =
      (Fintype.card C : ℝ) ^ (M - 1) * Fintype.card C by rw [← pow_succ, Nat.sub_add_cancel hM]]
  field_simp

private theorem rlc_matrix_bad_card_eq {C R : Type*} [Fintype C] [Ring R] [DecidableEq R]
    {M : ℕ} (ℓ : ℕ) (emb : C → R) (err : Fin M → R) :
    (Finset.univ.filter fun ψ : Fin ℓ → Fin M → C =>
        ∀ t : Fin ℓ, ∑ j : Fin M, emb (ψ t j) * err j = 0).card =
      (Finset.univ.filter fun v : Fin M → C => ∑ j : Fin M, emb (v j) * err j = 0).card ^ ℓ := by
  have heq : (Finset.univ.filter fun ψ : Fin ℓ → Fin M → C =>
        ∀ t : Fin ℓ, ∑ j : Fin M, emb (ψ t j) * err j = 0) =
      Fintype.piFinset (fun _ : Fin ℓ =>
        Finset.univ.filter fun v : Fin M → C => ∑ j : Fin M, emb (v j) * err j = 0) := by
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]

/-- Error vector of the `L` full-ring constraints plus `ℓψ` `ψ`-aggregated constraints at `s`. -/
@[expose] def omegaErr {spec : SplittingRingSpec} {r n L K mJl ℓψ : ℕ}
    (stmt : PrincipalRelationStmt spec r n L K) (Ω : JLSeed mJl (r * (n * 64)))
    (ψ : PsiChal spec ℓψ K mJl) (bpp : Fin ℓψ → spec.Ring)
    (s : Fin r → Fin n → spec.Ring) : Fin (L + ℓψ) → spec.Ring :=
  Fin.append
    (fun f => evalConstraint (stmt.a f) (stmt.φ f) s - stmt.b f)
    (fun t => evalConstraint (psiAggA stmt (ψ t)) (psiAggPhi stmt Ω (ψ t)) s - bpp t)

/-- Set of `ω : OmegaChal L ℓψ` annihilating `omegaErr`. -/
@[expose] noncomputable def omegaBadSet {spec : SplittingRingSpec} {r n L K mJl ℓψ : ℕ}
    (stmt : PrincipalRelationStmt spec r n L K) (Ω : JLSeed mJl (r * (n * 64)))
    (ψ : PsiChal spec ℓψ K mJl) (bpp : Fin ℓψ → spec.Ring)
    (s : Fin r → Fin n → spec.Ring) : Finset (OmegaChal L ℓψ) :=
  Finset.univ.filter fun ω =>
    ∑ j : Fin (L + ℓψ), (ω j).toRing spec * omegaErr stmt Ω ψ bpp s j = 0

/-- Satisfying the `ω`-aggregated constraint places `ω` in `omegaBadSet`. -/
theorem omega_mem_badSet_of_eq {spec : SplittingRingSpec} {r n L K mJl ℓψ : ℕ}
    {stmt : PrincipalRelationStmt spec r n L K} {Ω : JLSeed mJl (r * (n * 64))}
    {ψ : PsiChal spec ℓψ K mJl} {bpp : Fin ℓψ → spec.Ring}
    {s : Fin r → Fin n → spec.Ring} {ω : OmegaChal L ℓψ}
    (heq : evalConstraint (omegaAggA stmt ψ ω) (omegaAggPhi stmt Ω ψ ω) s =
      omegaAggB stmt bpp ω) :
    ω ∈ omegaBadSet stmt Ω ψ bpp s := by
  simp only [omegaBadSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_add,
    omegaErr, Fin.append_left, Fin.append_right, mul_sub, Finset.sum_sub_distrib]
  rw [evalConstraint_omegaAgg, omegaAggB] at heq
  rw [← sub_eq_zero.mpr heq]
  ring

/-- Vanishing `omegaErr` recovers all `L` full-ring constraints and all `ℓψ` `ψ`-row equations. -/
theorem omega_good_of_err_zero {spec : SplittingRingSpec} {r n L K mJl ℓψ : ℕ}
    {stmt : PrincipalRelationStmt spec r n L K} {Ω : JLSeed mJl (r * (n * 64))}
    {ψ : PsiChal spec ℓψ K mJl} {bpp : Fin ℓψ → spec.Ring}
    {s : Fin r → Fin n → spec.Ring}
    (hz : ∀ j, omegaErr stmt Ω ψ bpp s j = 0) :
    (∀ f : Fin L, evalConstraint (stmt.a f) (stmt.φ f) s = stmt.b f) ∧
    (∀ t : Fin ℓψ,
      evalConstraint (psiAggA stmt (ψ t)) (psiAggPhi stmt Ω (ψ t)) s = bpp t) :=
  ⟨fun f => sub_eq_zero.mp (by simpa only [omegaErr, Fin.append_left] using hz (Fin.castAdd ℓψ f)),
   fun t => sub_eq_zero.mp (by simpa only [omegaErr, Fin.append_right] using hz (Fin.natAdd L t))⟩

/-- RLC `ω`-round bad-set cardinality: at most `|C| ^ (L + ℓψ - 1)` when `omegaErr ≠ 0`. -/
theorem omega_bad_card_le {spec : SplittingRingSpec} {r n L K mJl ℓψ : ℕ}
    (stmt : PrincipalRelationStmt spec r n L K) (Ω : JLSeed mJl (r * (n * 64)))
    (ψ : PsiChal spec ℓψ K mJl) (bpp : Fin ℓψ → spec.Ring)
    (s : Fin r → Fin n → spec.Ring) (hne : ∃ j, omegaErr stmt Ω ψ bpp s j ≠ 0) :
    (omegaBadSet stmt Ω ψ bpp s).card ≤ Fintype.card LabChallenge ^ (L + ℓψ - 1) :=
  rlc_bad_card_le (fun c : LabChallenge => c.toRing spec)
    (fun _ _ h => labChallenge_sub_isUnit spec h) (omegaErr stmt Ω ψ bpp s) hne

/-- RLC `ω`-round bad-set fraction: at most `1 / |C|` (independent of `L + ℓψ`) when
`omegaErr ≠ 0`. -/
theorem omega_bad_fraction_le {spec : SplittingRingSpec} {r n L K mJl ℓψ : ℕ}
    (stmt : PrincipalRelationStmt spec r n L K) (Ω : JLSeed mJl (r * (n * 64)))
    (ψ : PsiChal spec ℓψ K mJl) (bpp : Fin ℓψ → spec.Ring)
    (s : Fin r → Fin n → spec.Ring) (hne : ∃ j, omegaErr stmt Ω ψ bpp s j ≠ 0) :
    ((omegaBadSet stmt Ω ψ bpp s).card : ℝ) / Fintype.card (OmegaChal L ℓψ) ≤
      1 / (Fintype.card LabChallenge : ℝ) :=
  rlc_bad_fraction_le (fun c : LabChallenge => c.toRing spec)
    (fun _ _ h => labChallenge_sub_isUnit spec h) (omegaErr stmt Ω ψ bpp s) hne

/-- Error vector of the `K` constant-term constraints plus `mJl` JL projection rows at `s`. -/
@[expose] def psiErr {spec : SplittingRingSpec} {r n L K mJl : ℕ}
    (stmt : PrincipalRelationStmt spec r n L K) (Ω : JLSeed mJl (r * (n * 64)))
    (p : Fin mJl → ℤ) (s : Fin r → Fin n → spec.Ring) : Fin (K + mJl) → ZMod spec.modulus :=
  Fin.append
    (fun k => (evalConstraint (stmt.a' k) (stmt.φ' k) s).coeffs 0 - stmt.b' k)
    (fun row => (evalLin (jlRowPhi spec Ω row) s).coeffs 0 - (p row : ZMod spec.modulus))

/-- Set of `ℓψ`-row RLC matrices `ψ : PsiChal spec ℓψ K mJl` annihilating `psiErr` in all rows. -/
@[expose] def psiBadSet {spec : SplittingRingSpec} {r n L K mJl : ℕ} (ℓψ : ℕ)
    (stmt : PrincipalRelationStmt spec r n L K) (Ω : JLSeed mJl (r * (n * 64)))
    (p : Fin mJl → ℤ) (s : Fin r → Fin n → spec.Ring) : Finset (PsiChal spec ℓψ K mJl) :=
  Finset.univ.filter fun ψ =>
    ∀ t : Fin ℓψ,
      ∑ j : Fin (K + mJl), ((ψ t j).val : ZMod spec.modulus) * psiErr stmt Ω p s j = 0

/-- Passing `psiCheckOk` and all `ℓψ` `ψ`-row equations places `ψ` in `psiBadSet`. -/
theorem psi_mem_badSet_of_eq {spec : SplittingRingSpec} {r n L K mJl ℓψ : ℕ}
    {stmt : PrincipalRelationStmt spec r n L K} {Ω : JLSeed mJl (r * (n * 64))}
    {p : Fin mJl → ℤ} {ψ : PsiChal spec ℓψ K mJl} {bpp : Fin ℓψ → spec.Ring}
    {s : Fin r → Fin n → spec.Ring} (hpsi : psiCheckOk stmt p ψ bpp)
    (heq : ∀ t : Fin ℓψ,
      evalConstraint (psiAggA stmt (ψ t)) (psiAggPhi stmt Ω (ψ t)) s = bpp t) :
    ψ ∈ psiBadSet ℓψ stmt Ω p s := by
  simp only [psiBadSet, Finset.mem_filter, Finset.mem_univ, true_and]
  intro t
  have hct : (evalConstraint (psiAggA stmt (ψ t)) (psiAggPhi stmt Ω (ψ t)) s).coeffs 0 =
      psiAggTarget stmt p (ψ t) := by
    rw [heq t]
    exact hpsi t
  rw [evalConstraint_psiAgg, psiAggTarget] at hct
  simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_sum, Negacyclic.coeffs_smul,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hct
  simp only [Fin.sum_univ_add, psiErr, Fin.append_left, Fin.append_right, mul_sub,
    Finset.sum_sub_distrib]
  rw [← sub_eq_zero.mpr hct]
  ring

/-- Vanishing `psiErr` recovers all `K` constant-term constraints and all `mJl` JL row equations. -/
theorem psi_good_of_err_zero {spec : SplittingRingSpec} {r n L K mJl : ℕ}
    {stmt : PrincipalRelationStmt spec r n L K} {Ω : JLSeed mJl (r * (n * 64))}
    {p : Fin mJl → ℤ} {s : Fin r → Fin n → spec.Ring}
    (hz : ∀ j, psiErr stmt Ω p s j = 0) :
    (∀ k : Fin K, (evalConstraint (stmt.a' k) (stmt.φ' k) s).coeffs 0 = stmt.b' k) ∧
    (∀ row : Fin mJl,
      (evalLin (jlRowPhi spec Ω row) s).coeffs 0 = (p row : ZMod spec.modulus)) :=
  ⟨fun k => sub_eq_zero.mp (by simpa only [psiErr, Fin.append_left] using hz (Fin.castAdd mJl k)),
   fun row => sub_eq_zero.mp (by simpa only [psiErr, Fin.append_right] using hz (Fin.natAdd K row))⟩

/-- `ℓψ`-fold `ψ`-round bad-set cardinality: at most `(minPrime ^ (K + mJl - 1)) ^ ℓψ` when
`psiErr ≠ 0`. -/
theorem psi_bad_card_le {spec : SplittingRingSpec} {r n L K mJl : ℕ} (ℓψ : ℕ)
    (stmt : PrincipalRelationStmt spec r n L K) (Ω : JLSeed mJl (r * (n * 64)))
    (p : Fin mJl → ℤ) (s : Fin r → Fin n → spec.Ring)
    (hne : ∃ j, psiErr stmt Ω p s j ≠ 0) :
    (psiBadSet ℓψ stmt Ω p s).card ≤ (spec.minPrime ^ (K + mJl - 1)) ^ ℓψ := by
  dsimp only [psiBadSet]
  rw [rlc_matrix_bad_card_eq (emb := fun a : Fin spec.minPrime => (a.val : ZMod spec.modulus))]
  refine Nat.pow_le_pow_left ?_ ℓψ
  simpa only [Fintype.card_fin] using
    rlc_bad_card_le (fun a : Fin spec.minPrime => (a.val : ZMod spec.modulus))
      (fun _ _ hab => spec.scalarChal_sub_isUnit hab) (psiErr stmt Ω p s) hne

/-- `ℓψ`-fold `ψ`-round bad-set fraction: at most `(1 / minPrime) ^ ℓψ` when `psiErr ≠ 0`. -/
theorem psi_bad_fraction_le {spec : SplittingRingSpec} {r n L K mJl : ℕ} (ℓψ : ℕ)
    (stmt : PrincipalRelationStmt spec r n L K) (Ω : JLSeed mJl (r * (n * 64)))
    (p : Fin mJl → ℤ) (s : Fin r → Fin n → spec.Ring)
    (hne : ∃ j, psiErr stmt Ω p s j ≠ 0) :
    ((psiBadSet ℓψ stmt Ω p s).card : ℝ) / Fintype.card (PsiChal spec ℓψ K mJl) ≤
      ((1 : ℝ) / spec.minPrime) ^ ℓψ := by
  dsimp only [psiBadSet, PsiChal]
  rw [rlc_matrix_bad_card_eq (emb := fun a : Fin spec.minPrime => (a.val : ZMod spec.modulus)),
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, ← div_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ ℓψ
  simpa only [Fintype.card_fin] using
    rlc_bad_fraction_le (fun a : Fin spec.minPrime => (a.val : ZMod spec.modulus))
      (fun _ _ hab => spec.scalarChal_sub_isUnit hab) (psiErr stmt Ω p s) hne

/-! ### 5. JL Finalization and Modular JL Lower-Tail Bound -/

/-- Center-lift a validated `FoldBundle` into a `PrincipalRelationWit` at norm bound `βExt`, or emit
`LabradorFoldBreak.jlFail u₁ Ω bd sInt` retaining the `u₁`-opening bundle. -/
@[expose] noncomputable def finalizeJL {spec : SplittingRingSpec} {r n : ℕ}
    (fp : LabradorFoldParams spec r) (βExt : ℕ) (u₁ : Fin fp.κ₁ → spec.Ring)
    (Ω : JLSeed fp.mJl (r * (n * 64))) (bd : FoldBundle spec n fp) :
    PrincipalRelationWit r n ⊕ LabradorFoldBreak spec n fp :=
  let sInt : Fin r → Fin n × Fin 64 → ℤ := fun i => centerLiftVec spec (bd.sOps i).toVec
  if (∑ i : Fin r, polyVecEll2Sq (sInt i)) ≤ (βExt : ℤ) ^ 2 then .inl ⟨sInt⟩
  else .inr (.jlFail u₁ Ω bd sInt)

/-- Core JL finalization dichotomy on a ring-level candidate vector `s : Fin r → Fin n → spec.Ring`
satisfying all algebraic full-ring, constant-term, and JL equations: its centered integer lift
`sInt` either satisfies `principalRelation` at bound `βExt` (when `‖sInt‖₂² ≤ βExt²`) or witnesses
`IsJLFailure` under `Ω` (otherwise). -/
theorem centerLift_principalRelation_or_isJLFailure {spec : SplittingRingSpec} {r n L K mJl : ℕ}
    {stmt : PrincipalRelationStmt spec r n L K}
    {Ω : JLSeed mJl (r * (n * 64))} {p : Fin mJl → ℤ} {bpSq : ℕ} (βExt : ℕ)
    (hjl : jlCheckOk spec bpSq p) {s : Fin r → Fin n → spec.Ring}
    (hfull : ∀ f : Fin L, evalConstraint (stmt.a f) (stmt.φ f) s = stmt.b f)
    (hct : ∀ k : Fin K, (evalConstraint (stmt.a' k) (stmt.φ' k) s).coeffs 0 = stmt.b' k)
    (hjlEq : ∀ row : Fin mJl,
      (evalLin (jlRowPhi spec Ω row) s).coeffs 0 = (p row : ZMod spec.modulus)) :
    let sInt : Fin r → Fin n × Fin 64 → ℤ := fun i => centerLiftVec spec (s i)
    ((∑ i : Fin r, polyVecEll2Sq (sInt i)) ≤ (βExt : ℤ) ^ 2 →
      principalRelation spec { stmt with β := βExt } ⟨sInt⟩) ∧
    (¬ (∑ i : Fin r, polyVecEll2Sq (sInt i)) ≤ (βExt : ℤ) ^ 2 →
      IsJLFailure spec bpSq βExt Ω sInt) := by
  intro sInt
  have hlift : (fun i => liftIntVec spec (sInt i)) = s :=
    funext fun i => liftIntVec_centerLiftVec spec (s i)
  have hcent : ∀ i q, 2 * |sInt i q| ≤ (spec.modulus : ℤ) :=
    fun i q => centerLiftVec_centered spec (s i) q
  refine ⟨fun hnorm => ⟨fun f => ?_, fun k => ?_, hnorm, hcent⟩, fun hnorm => ?_⟩
  · change evalConstraint (stmt.a f) (stmt.φ f) (fun i => liftIntVec spec (sInt i)) = stmt.b f
    rw [hlift]
    exact hfull f
  · change (evalConstraint (stmt.a' k) (stmt.φ' k)
      (fun i => liftIntVec spec (sInt i))).coeffs 0 = stmt.b' k
    rw [hlift]
    exact hct k
  · refine ⟨hcent, lt_of_not_ge hnorm, ?_⟩
    have hpeq (row : Fin mJl) : jlProject spec Ω sInt row = p row := by
      have hz := hjlEq row
      rw [← hlift, constCoeff_jlRowPhi_eq] at hz
      exact spec.valMinAbs_eq_of_zmod_eq hz (hjl.2 row)
    change (∑ row : Fin mJl, (jlProject spec Ω sInt row) ^ 2) ≤ (bpSq : ℤ)
    simp_rw [hpeq]
    exact hjl.1

/-- Soundness of `finalizeJL`: given a `FoldBundle` satisfying all `L` full-ring, `K`
constant-term, and `mJl` JL row equations under a `p` passing `jlCheckOk`, produces either a valid
`PrincipalRelationWit` at `βExt` or a `.jlFail` break pinned to `(u₁, Ω, bd)` whose centered
witness satisfies `IsJLFailure spec bpSq βExt Ω sInt`. -/
theorem finalizeJL_sound {spec : SplittingRingSpec} {r n L K : ℕ}
    {fp : LabradorFoldParams spec r}
    {stmt : PrincipalRelationStmt spec r n L K} {u₁ : Fin fp.κ₁ → spec.Ring}
    {Ω : JLSeed fp.mJl (r * (n * 64))} {p : Fin fp.mJl → ℤ} {bpSq βExt : ℕ}
    (hjl : jlCheckOk spec bpSq p)
    {bd : FoldBundle spec n fp}
    (hfull : ∀ f : Fin L, evalConstraint (stmt.a f) (stmt.φ f) bd.toVecs = stmt.b f)
    (hct : ∀ k : Fin K,
      (evalConstraint (stmt.a' k) (stmt.φ' k) bd.toVecs).coeffs 0 = stmt.b' k)
    (hjlEq : ∀ row : Fin fp.mJl,
      (evalLin (jlRowPhi spec Ω row) bd.toVecs).coeffs 0 = (p row : ZMod spec.modulus)) :
    match finalizeJL fp βExt u₁ Ω bd with
    | .inl wit => principalRelation spec { stmt with β := βExt } wit
    | .inr brk => ∃ sInt, brk = .jlFail u₁ Ω bd sInt ∧
        sInt = (fun i => centerLiftVec spec (bd.sOps i).toVec) ∧
        IsJLFailure spec bpSq βExt Ω sInt := by
  have hd := centerLift_principalRelation_or_isJLFailure βExt hjl hfull hct hjlEq
  dsimp only [finalizeJL]
  split_ifs with hnorm
  · exact hd.1 hnorm
  · exact ⟨_, rfl, rfl, hd.2 hnorm⟩

/-- Modular JL lower-tail bound for `IsJLFailure` over uniform `JLSeed` (derived from
`modular_jl_lower_tail_all_centered`): for any witness `sInt`, the probability over
`Ω ← uniformOfFintype (JLSeed mJl (r * (n * 64)))` that `IsJLFailure spec bpSq βExt Ω sInt` holds
is at most `max (BinTail mJl k) (rhoHS γ δ tA tB ^ mJl)`. -/
theorem jlFailure_prob_le (spec : SplittingRingSpec) {r n mJl k B₀ bpSq βExt : ℕ}
    {γ δ tA tB : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (htA : 0 < tA) (htB : 0 < tB) (hβ : 0 < βExt)
    (hnowrap : 4 * (r * (n * 64)) * B₀ < spec.modulus)
    (hbpLe : (bpSq : ℝ) ≤ (Real.sqrt (mJl / 2) * (βExt : ℝ) / γ) ^ 2)
    (hBp : (Real.sqrt (mJl / 2) * (βExt : ℝ) / γ) ^ 2 ≤ ((k : ℝ) + 1) * (B₀ : ℝ) ^ 2)
    (sInt : Fin r → Fin n × Fin 64 → ℤ) :
    ((PMF.uniformOfFintype (JLSeed mJl (r * (n * 64)))).toOuterMeasure
      {Ω | IsJLFailure spec bpSq βExt Ω sInt}).toReal ≤
      max ((∑ j ∈ Finset.range (k + 1), (Nat.choose mJl j : ℝ)) / (2 : ℝ) ^ mJl)
        (rhoHS γ δ tA tB ^ mJl) := by
  by_cases hcond : (∀ i p, 2 * |sInt i p| ≤ (spec.modulus : ℤ)) ∧
      (βExt : ℤ) ^ 2 < ∑ i : Fin r, polyVecEll2Sq (sInt i)
  · rcases hcond with ⟨hcent, hbig⟩
    have hnormR : (βExt : ℝ) ^ 2 ≤ ∑ j, (flattenWit sInt j : ℝ) ^ 2 := by
      have hZ : (βExt : ℤ) ^ 2 ≤ ∑ j, flattenWit sInt j ^ 2 := by
        rw [flattenWit_ell2Sq]
        exact le_of_lt hbig
      exact_mod_cast hZ
    have htail := modular_jl_lower_tail_all_centered hγ hδ htA htB (Nat.cast_pos.mpr hβ)
      hnowrap hBp (flattenWit sInt) (fun _ => hcent _ _) hnormR
    dsimp only at htail
    rw [jlMatrixPMF, PMF.toOuterMeasure_map_apply] at htail
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((PMF.uniformOfFintype (JLSeed mJl (r * (n * 64)))).toOuterMeasure.mono fun Ω hΩ => ?_)).trans
      htail
    have hprojR : ∑ row : Fin mJl, (jlProject spec Ω sInt row : ℝ) ^ 2 ≤ (bpSq : ℝ) := by
      exact_mod_cast hΩ.2.2
    exact le_trans (by simpa only [jlProject, jlMatOfSeed] using hprojR) hbpLe
  · have hempty : {Ω : JLSeed mJl (r * (n * 64)) | IsJLFailure spec bpSq βExt Ω sInt} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hΩ => hcond ⟨hΩ.1, hΩ.2.1⟩
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    exact le_max_of_le_left (by positivity)

/-! ### 6. Inline Non-Vacuity Witness over `lab62SplittingSpec` -/

-- Concrete 1-round extraction witness over `lab62SplittingSpec` (`r = 1, n = 1, L = 1, K = 1,
-- mJl = 2, ℓψ = 1`) with nonzero witness `s = 1`, exercising `extractCRound_sound`.
private example (Ω : JLSeed 2 (1 * (1 * 64))) (ψ : PsiChal lab62SplittingSpec 1 1 2)
    (ω : OmegaChal 1 1) :
    let spec := lab62SplittingSpec
    let fp : LabradorFoldParams spec 1 :=
      { κ := 1, κ₁ := 1, κ₂ := 1, b₁ := 2 ^ 16, d₁ := 4, b₂ := 2 ^ 16, d₂ := 4
        bz := 16, dz := 2, mJl := 2, ℓψ := 1, βHon := 1
        hQ₁ := by rw [lab62SplittingSpec_modulus]; decide
        hc₁ := by rw [lab62SplittingSpec_modulus]; decide
        hQ₂ := by rw [lab62SplittingSpec_modulus]; decide
        hc₂ := by rw [lab62SplittingSpec_modulus]; decide
        hbz := by decide, hdz := by decide
        hcz := by rw [lab62SplittingSpec_modulus]; decide }
    let crs : LabradorFoldCRS spec 1 fp :=
      { matA := 1, matB := fun _ _ => 1, matC := fun _ _ => 1 }
    let wit : PrincipalRelationWit 1 1 :=
      { sInt := fun _ p => if p.2 = 0 then 1 else 0 }
    let stmt : PrincipalRelationStmt spec 1 1 1 1 :=
      { a := fun _ _ _ => 1, φ := fun _ _ _ => 1, b := fun _ => 2
        a' := fun _ _ _ => 1, φ' := fun _ _ _ => 1, b' := fun _ => 2, β := 1 }
    let bpp := honestBpp stmt wit Ω ψ
    let B := fp.honestNextEll2Sq 1
    let bZComp := ∑ ℓ : Fin fp.dz, fp.bz ^ ℓ.val * B
    ∃ st : CoordStar LabChallenge 1 (FoldedOpening 1 fp),
      match extractCRound fp st with
      | .inl bd => bd.Valid crs (honestU1 crs wit) bZComp B ∧
          evalConstraint (omegaAggA stmt ψ ω) (omegaAggPhi stmt Ω ψ ω) bd.toVecs =
            omegaAggB stmt bpp ω
      | .inr (.msisA u) => IsEll2MSISSolution spec (472 * bZComp) crs.matA u
      | .inr (.msisB u) => IsEll2MSISSolution spec (2 * B) crs.matB u
      | .inr (.msisC u) => IsEll2MSISSolution spec (2 * B) crs.matC u
      | .inr (.jlFail ..) => False := by
  intro spec fp crs wit stmt bpp B bZComp
  have hw1 : wit.toRing spec 0 0 = 1 := by
    ext k
    simp only [PrincipalRelationWit.toRing, liftIntVec, SplittingRingSpec.ofIntPoly,
      Negacyclic.coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_one, wit,
      Fin.ext_iff, Fin.val_zero]
    split_ifs <;> simp
  have hrel : principalRelation spec stmt wit := by
    refine ⟨fun _ => by simp [evalConstraint, evalQuad, evalLin, dotProduct, stmt, hw1,
        one_add_one_eq_two],
      fun _ => by simp [evalConstraint, evalQuad, evalLin, dotProduct, stmt, hw1,
        one_add_one_eq_two],
      by dsimp only [PrincipalRelationWit.totalEll2Sq, polyVecEll2Sq, wit, stmt]; decide,
      fun _ p => by
        have hQ : (4096 : ℤ) < spec.modulus := by exact_mod_cast spec.modulus_gt_4096
        by_cases hp : p.2 = 0
        · simp only [wit, hp, ↓reduceIte, abs_one, mul_one]; omega
        · simp [wit, hp]⟩
  have hcard : 2 < Fintype.card LabChallenge := by
    rw [Fintype.card_coe]
    exact lt_trans (by norm_num : 2 < 2 ^ 135) challengeC193114_card.2
  obtain ⟨c0, _, c1, _, c2, _, h01, h02, h12⟩ :=
    (Finset.two_lt_card (s := (Finset.univ : Finset LabChallenge))).mp (by rwa [Finset.card_univ])
  let φAgg := omegaAggPhi stmt Ω ψ ω
  have hleaf (c : Fin 1 → LabChallenge) :
      (honestOpening crs φAgg wit c).AlgValid crs (honestU1 crs wit) (honestU2 crs φAgg wit)
        (omegaAggA stmt ψ ω) φAgg (omegaAggB stmt bpp ω) c ∧
      (honestOpening crs φAgg wit c).NormValid (fun _ => B) B B := by
    have htot := honest_opening_total_ell2Sq_le crs φAgg hrel.2.2.1 c
    have hBsq : (B : ℤ) ≤ (B : ℤ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide) B
    have hz0 : 0 ≤ ∑ ℓ, polyVecEll2Sq ((honestOpening crs φAgg wit c).zLimbs ℓ) :=
      Finset.sum_nonneg fun _ _ => polyVecEll2Sq_nonneg _
    have ht0 := polyVecEll2Sq_nonneg (honestOpening crs φAgg wit c).tLimbs
    have hgh0 := polyVecEll2Sq_nonneg (honestOpening crs φAgg wit c).ghLimbs
    refine ⟨honest_opening_algValid crs hrel Ω ψ ω c, fun ℓ => ?_, by linarith, by linarith⟩
    have hℓ := Finset.single_le_sum (fun j _ => polyVecEll2Sq_nonneg
      ((honestOpening crs φAgg wit c).zLimbs j)) (Finset.mem_univ ℓ)
    linarith
  let st : CoordStar LabChallenge 1 (FoldedOpening 1 fp) :=
    { base := fun _ => c0, baseVal := honestOpening crs φAgg wit (fun _ => c0)
      alt1 := fun _ => c1, alt2 := fun _ => c2
      ne10 := fun _ => h01.symm, ne20 := fun _ => h02.symm, ne21 := fun _ => h12.symm
      val1 := fun i => honestOpening crs φAgg wit (Function.update (fun _ => c0) i c1)
      val2 := fun i => honestOpening crs φAgg wit (Function.update (fun _ => c0) i c2)
      altCross := fun i j hij => absurd hij (by omega)
      neCross := fun i j hij => absurd hij (by omega)
      valCross := fun i j hij => absurd hij (by omega) }
  have hsound := extractCRound_sound (bZ := fun _ => B) (bT := B) (bGH := B)
    crs (st := st)
    ⟨hleaf _, fun _ => hleaf _, fun _ => hleaf _, fun i j hij => absurd hij (by omega)⟩
  dsimp only [φAgg] at hsound
  refine ⟨st, ?_⟩
  dsimp only [bZComp]
  cases h : extractCRound fp st with
  | inl _ => dsimp only; rwa [h] at hsound
  | inr brk =>
    cases brk <;> (dsimp only; rwa [h] at hsound)

-- Concrete RLC bad-set witness over `lab62SplittingSpec`: on the failing witness `s = 0` for
-- `b = b' = 2`, both `omega_bad_fraction_le` and `psi_bad_fraction_le` give strict `< 1` bounds.
private example (Ω : JLSeed 2 (1 * (1 * 64))) (ψ : PsiChal lab62SplittingSpec 1 1 2)
    (bpp : Fin 1 → lab62SplittingSpec.Ring) :
    let spec := lab62SplittingSpec
    let stmt : PrincipalRelationStmt spec 1 1 1 1 :=
      { a := fun _ _ _ => 1, φ := fun _ _ _ => 1, b := fun _ => 2
        a' := fun _ _ _ => 1, φ' := fun _ _ _ => 1, b' := fun _ => 2, β := 1 }
    ((omegaBadSet stmt Ω ψ bpp 0).card : ℝ) / Fintype.card (OmegaChal 1 1) < 1 ∧
    ((psiBadSet 1 stmt Ω 0 0).card : ℝ) / Fintype.card (PsiChal spec 1 1 2) < 1 := by
  intro spec stmt
  constructor
  · have hne : ∃ j, omegaErr stmt Ω ψ bpp 0 j ≠ 0 := ⟨Fin.castAdd 1 0, by
      simp only [omegaErr, Fin.append_left, evalConstraint, evalQuad, evalLin, dotProduct,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_sub, neg_ne_zero, stmt]
      exact spec.two_isUnit.ne_zero⟩
    have hC : (1 : ℝ) < Fintype.card LabChallenge := by
      rw [Fintype.card_coe]
      exact_mod_cast lt_trans (by norm_num : 1 < 2 ^ 135) challengeC193114_card.2
    exact (omega_bad_fraction_le stmt Ω ψ bpp 0 hne).trans_lt
      ((div_lt_one (by linarith)).mpr hC)
  · have hne : ∃ j, psiErr stmt Ω 0 0 j ≠ 0 := ⟨Fin.castAdd 2 0, by
      simp only [psiErr, Fin.append_left, evalConstraint, evalQuad, evalLin, dotProduct,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Negacyclic.coeffs_zero,
        zero_sub, neg_ne_zero, stmt]
      exact (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr spec.modulus_odd)).isUnit.ne_zero⟩
    have hmp : (1 : ℝ) < spec.minPrime := by
      exact_mod_cast lt_trans (by decide : 1 < 4096) spec.minPrime_gt_4096
    simpa only [pow_one] using (psi_bad_fraction_le 1 stmt Ω 0 0 hne).trans_lt
      (by rw [pow_one, div_lt_one (by linarith)]; exact hmp)

end Cslib.Crypto.Protocols.Labrador
