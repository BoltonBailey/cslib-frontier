/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform

/-!
# Packed Shamir Secret Sharing (Algebraic and Exact-`PMF` Layer)

This module formalizes the non-interactive algebraic and exact-`PMF` polynomial ramp
secret-sharing layer over a field `F`, generalizing Shamir's threshold scheme ([Shamir1979]) to
share a vector `secrets : SecretIdx → F` of `ℓ = |SecretIdx|` secrets in a single degree-`d`
polynomial with privacy threshold `t` and reconstruction threshold `d + 1` (`t + ℓ ≤ d + 1`,
`d < |Party|`).

1. **Packed Polynomial Construction & SIMD Reconstruction:**
   - Given disjoint injective evaluation maps `params.secretPoint : SecretIdx → F` and
     `params.partyPoint : Party → F`, `packPoly params r secrets` adds
     `Lagrange.interpolate Finset.univ params.secretPoint secrets` to
     `Lagrange.nodal Finset.univ params.secretPoint * tailPolynomial params.paddingDim r`, where
     `params.paddingDim = params.degree + 1 - |SecretIdx|` (`≥ params.privacyThreshold`).
   - Every polynomial `packPoly params r secrets` has degree at most `params.degree` and evaluates
     to `secrets j` at `params.secretPoint j`.
   - From any coalition `S : Finset Party` of size at least `params.degree + 1`, `packReconstruct`
     recovers the entire vector `secrets` via Lagrange interpolation
     (`packReconstruct_packShare_eq`).
   - Taking `SecretIdx = Unit` with `secretPoint () = 0` and `degree = privacyThreshold` recovers
     standard `Shamir.share` (`packShare_ofShamirParams`).

2. **SIMD Additive & Multiplicative Homomorphisms:**
   - `packPoly`, `packShare`, and `packReconstruct` are `F`-linear in both secrets and randomness
     (`packShare_add`, `packShare_smul`, `packReconstruct_add_packShare`).
   - Multiplying two degree-`≤ d` sharing polynomials yields a polynomial of degree at most `2 * d`
     evaluating to `s₁ j * s₂ j` at `secretPoint j` (`degree_packPoly_mul_lt`), so any coalition
     `S` with `2 * params.degree + 1 ≤ S.card` reconstructs `fun j => s₁ j * s₂ j`
     (`packReconstruct_mul_packShare_eq`).

3. **Exact `t`-Threshold Privacy & Ramp-Gap Non-Uniformity:**
   - For every coalition `T` with `T.card ≤ params.privacyThreshold`, `packInterpRandomness`
     interpolates a padding vector matching arbitrary target shares `σ : T → F`
     (`packShare_packInterpRandomness`).
   - Over a finite field `F`, uniform sampling of `PackedRandomness params` induces the exact
     uniform distribution on `T → F`, independent of `secrets`
     (`uniformOfFintype_map_restrict_packShare`, `viewDist_packShare_eq`).
   - Over a finite field `F`, any coalition `U` with `params.paddingDim < U.card` (in particular
     `t < U.card` when `t + ℓ = d + 1`) receives a non-uniform joint distribution
     (`packShare_not_uniform_of_threshold_lt`), and mixed interpolation over `SecretIdx ⊕ Party`
     exposes a fixed linear relation on secrets and shares
     (`eval_secretPoint_eq_sum_eval_basis_mixed`).

## Scope

This module formalizes only the non-interactive algebraic and exact-`PMF` polynomial ramp
secret-sharing layer after Franklin and Yung (*Communication complexity of secure computation*,
STOC 1992), pending primary-source verification and registration. Interactive degree-reduction
and resharing protocols, MPC communication-complexity theorems, and efficiency certificates are out
of scope. No `references.bib` entry for Franklin–Yung (STOC 1992), checked primary-source locators,
or `register_result` entry is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.PackedParams`: ramp parameters with disjoint
  injective secret and party evaluation points.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.PackedRandomness`: tail padding coefficients of
  dimension `params.degree + 1 - Fintype.card SecretIdx`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.packPoly`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.packShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.packReconstruct`: packed polynomial, party share,
  and SIMD vector reconstruction.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.packInterpRandomness`: Lagrange share interpolation
  for `T.card ≤ params.privacyThreshold`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.eval_packPoly_secretPoint`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.degree_packPoly_lt`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.packReconstruct_packShare_eq`: correctness and SIMD
  reconstruction from any `params.degree + 1` parties.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.packReconstruct_add_packShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.packReconstruct_mul_packShare_eq`: SIMD additive and
  Hadamard-multiplicative homomorphism.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.uniformOfFintype_map_restrict_packShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.viewDist_packShare_eq`: exact `t`-threshold
  information-theoretic privacy.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.packShare_not_uniform_of_threshold_lt`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.eval_secretPoint_eq_sum_eval_basis_mixed`:
  ramp-gap non-uniformity and mixed linear relation beyond `params.privacyThreshold`.

## References

* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

open Cslib.Probability Finset

section Params

/-- Parameters for packed Shamir secret sharing of `Fintype.card SecretIdx` secrets across
`Fintype.card Party` parties, with privacy threshold `privacyThreshold` and sharing polynomial
degree bound `degree`. -/
structure PackedParams (F : Type*) (SecretIdx Party : Type*)
    [Fintype SecretIdx] [Fintype Party] where
  /-- Privacy threshold `t`: any coalition of at most `t` parties learns nothing. -/
  privacyThreshold : ℕ
  /-- Sharing polynomial degree bound `d`: any `d + 1` parties reconstruct all secrets. -/
  degree : ℕ
  /-- Ramp dimension bound `t + ℓ ≤ d + 1`, leaving at least `t` padding degrees of freedom. -/
  privacyThreshold_add_card_le : privacyThreshold + Fintype.card SecretIdx ≤ degree + 1
  /-- Standard availability condition `d < |Party|` so all parties together can reconstruct. -/
  degree_lt_card : degree < Fintype.card Party
  /-- Public evaluation point assigned to each packed secret coordinate. -/
  secretPoint : SecretIdx → F
  /-- Distinct secret coordinates receive distinct evaluation points. -/
  secretPoint_injective : Function.Injective secretPoint
  /-- Public evaluation point assigned to each party. -/
  partyPoint : Party → F
  /-- Distinct parties receive distinct evaluation points. -/
  partyPoint_injective : Function.Injective partyPoint
  /-- Secret evaluation points and party evaluation points are disjoint. -/
  disjoint_points : ∀ j i, secretPoint j ≠ partyPoint i

namespace PackedParams

variable {F SecretIdx Party : Type*} [Fintype SecretIdx] [Fintype Party]

/-- Number of random padding degrees of freedom: `params.degree + 1 - Fintype.card SecretIdx`. -/
@[expose] def paddingDim (params : PackedParams F SecretIdx Party) : ℕ :=
  params.degree + 1 - Fintype.card SecretIdx

theorem privacyThreshold_le_paddingDim (params : PackedParams F SecretIdx Party) :
    params.privacyThreshold ≤ params.paddingDim :=
  Nat.le_sub_of_add_le params.privacyThreshold_add_card_le

/-- Combined evaluation point map on `SecretIdx ⊕ Party`. -/
@[expose] def allPoint (params : PackedParams F SecretIdx Party) : SecretIdx ⊕ Party → F :=
  Sum.elim params.secretPoint params.partyPoint

@[simp] theorem allPoint_inl (params : PackedParams F SecretIdx Party) (j : SecretIdx) :
    params.allPoint (Sum.inl j) = params.secretPoint j := rfl

@[simp] theorem allPoint_inr (params : PackedParams F SecretIdx Party) (i : Party) :
    params.allPoint (Sum.inr i) = params.partyPoint i := rfl

theorem allPoint_injective (params : PackedParams F SecretIdx Party) :
    Function.Injective params.allPoint :=
  params.secretPoint_injective.sumElim params.partyPoint_injective params.disjoint_points

/-- Embed standard Shamir parameters into packed parameters with a single secret (`Unit`)
evaluated at `0`. -/
@[expose] def ofShamirParams [Zero F] (params : Params F Party) : PackedParams F Unit Party where
  privacyThreshold := params.threshold
  degree := params.threshold
  privacyThreshold_add_card_le := by simp
  degree_lt_card := params.threshold_lt_card
  secretPoint _ := 0
  secretPoint_injective := fun _ _ _ => rfl
  partyPoint := params.point
  partyPoint_injective := params.point_injective
  disjoint_points _ i h := (params.point_nonzero i) h.symm

end PackedParams

/-- Padding coefficient vector in `Fin params.paddingDim → F`. -/
abbrev PackedRandomness {F SecretIdx Party : Type*} [Fintype SecretIdx] [Fintype Party]
    (params : PackedParams F SecretIdx Party) :=
  Fin params.paddingDim → F

end Params

section Sharing

variable {F SecretIdx Party : Type*} [Field F] [Fintype SecretIdx] [Fintype Party]

/-- Packed Shamir sharing polynomial of degree at most `params.degree` encoding `secrets` at
`params.secretPoint` using padding randomness `r`. -/
@[expose] noncomputable def packPoly (params : PackedParams F SecretIdx Party)
    (r : PackedRandomness params) (secrets : SecretIdx → F) : _root_.Polynomial F :=
  open scoped Classical in
  _root_.Lagrange.interpolate Finset.univ params.secretPoint secrets +
    _root_.Lagrange.nodal Finset.univ params.secretPoint *
      Polynomial.tailPolynomial params.paddingDim r

@[simp] theorem eval_packPoly_secretPoint (params : PackedParams F SecretIdx Party)
    (r : PackedRandomness params) (secrets : SecretIdx → F) (j : SecretIdx) :
    (packPoly params r secrets).eval (params.secretPoint j) = secrets j := by
  classical
  simp only [packPoly, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul,
    Lagrange.eval_interpolate_at_node _ params.secretPoint_injective.injOn (mem_univ j),
    Lagrange.eval_nodal_at_node (mem_univ j), zero_mul, add_zero]

theorem degree_packPoly_lt (params : PackedParams F SecretIdx Party)
    (r : PackedRandomness params) (secrets : SecretIdx → F) :
    (packPoly params r secrets).degree < ((params.degree + 1 : ℕ) : WithBot ℕ) := by
  classical
  have hle := le_trans (Nat.le_add_left _ _) params.privacyThreshold_add_card_le
  refine (_root_.Polynomial.degree_add_le _ _).trans_lt <| max_lt
    ((Lagrange.degree_interpolate_lt _ params.secretPoint_injective.injOn).trans_le
      (WithBot.coe_le_coe.mpr ((card_univ (α := SecretIdx)).symm ▸ hle))) ?_
  rw [_root_.Polynomial.degree_mul, Lagrange.degree_nodal, card_univ,
    ← Nat.add_sub_of_le hle, Nat.cast_add]
  exact WithBot.add_lt_add_left WithBot.coe_ne_bot (Polynomial.tailPolynomial_degree_lt ..)

theorem natDegree_packPoly_le (params : PackedParams F SecretIdx Party)
    (r : PackedRandomness params) (secrets : SecretIdx → F) :
    (packPoly params r secrets).natDegree ≤ params.degree :=
  _root_.Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    ((_root_.Polynomial.degree_lt_iff_coeff_zero _ _).mp (degree_packPoly_lt ..))

/-- Packed Shamir share held by party `i`. -/
@[expose] noncomputable def packShare (params : PackedParams F SecretIdx Party)
    (r : PackedRandomness params) (secrets : SecretIdx → F) (i : Party) : F :=
  (packPoly params r secrets).eval (params.partyPoint i)

theorem packPoly_ofShamirParams (params : Params F Party)
    (r : PackedRandomness (PackedParams.ofShamirParams params)) (s : Unit → F) :
    packPoly (PackedParams.ofShamirParams params) r s =
      Polynomial.sharingPolynomial (s ()) (Polynomial.tailPolynomial params.threshold r) := by
  classical
  simp [packPoly, Polynomial.sharingPolynomial, PackedParams.ofShamirParams,
    PackedParams.paddingDim, Lagrange.interpolate_apply, Lagrange.basis, Lagrange.nodal_eq]

/-- Standard `Shamir.share` coincides with `packShare` at `PackedParams.ofShamirParams`. -/
theorem packShare_ofShamirParams (params : Params F Party)
    (r : PackedRandomness (PackedParams.ofShamirParams params)) (s : Unit → F) (i : Party) :
    packShare (PackedParams.ofShamirParams params) r s i =
      share params r (s ()) i :=
  congrArg (·.eval (params.point i)) (packPoly_ofShamirParams params r s)

/-- Reconstruct all `SecretIdx` secrets in SIMD from a coalition `S`'s shares `σ : S → F` by
evaluating the Lagrange interpolant at `params.secretPoint`. -/
noncomputable def packReconstruct (params : PackedParams F SecretIdx Party)
    (S : Finset Party) (σ : S → F) (j : SecretIdx) : F :=
  open scoped Classical in
  (_root_.Lagrange.interpolate S.attach (fun i : S => params.partyPoint i) σ).eval
    (params.secretPoint j)

omit [Field F] in
private theorem partyPoint_injOn_attach (params : PackedParams F SecretIdx Party)
    (S : Finset Party) :
    Set.InjOn (fun i : S => params.partyPoint i) (S.attach : Finset S) :=
  fun _ _ _ _ hij => Subtype.ext (params.partyPoint_injective hij)

/-- Reconstructing values of any polynomial of degree `< S.card` recovers its evaluations at
`params.secretPoint`. -/
theorem packReconstruct_eq_eval_of_degree_lt (params : PackedParams F SecretIdx Party)
    (S : Finset Party) {p : _root_.Polynomial F} (hp : p.degree < S.card) (j : SecretIdx) :
    packReconstruct params S (fun i => p.eval (params.partyPoint i)) j =
      p.eval (params.secretPoint j) := by
  classical
  rw [packReconstruct,
    ← Lagrange.eq_interpolate (partyPoint_injOn_attach params S) (by simpa using hp)]

/-- **SIMD Packed Reconstruction**: any coalition `S` of size at least `params.degree + 1`
reconstructs every secret coordinate `j` from its shares. -/
theorem packReconstruct_packShare_eq (params : PackedParams F SecretIdx Party)
    (r : PackedRandomness params) (secrets : SecretIdx → F)
    {S : Finset Party} (hS : params.degree + 1 ≤ S.card) :
    packReconstruct params S (fun i => packShare params r secrets i) = secrets :=
  funext fun j =>
    (packReconstruct_eq_eval_of_degree_lt params S
      ((degree_packPoly_lt ..).trans_le (mod_cast hS)) j).trans (eval_packPoly_secretPoint ..)

end Sharing

section Homomorphism

variable {F SecretIdx Party : Type*} [Field F] [Fintype SecretIdx] [Fintype Party]

@[simp] theorem packPoly_zero (params : PackedParams F SecretIdx Party) :
    packPoly params 0 0 = 0 := by
  classical
  simp [packPoly]

theorem packPoly_add (params : PackedParams F SecretIdx Party)
    (r₁ r₂ : PackedRandomness params) (s₁ s₂ : SecretIdx → F) :
    packPoly params (r₁ + r₂) (s₁ + s₂) =
      packPoly params r₁ s₁ + packPoly params r₂ s₂ := by
  classical
  grind [packPoly, Polynomial.tailPolynomial_add]

theorem packPoly_smul (params : PackedParams F SecretIdx Party) (c : F)
    (r : PackedRandomness params) (secrets : SecretIdx → F) :
    packPoly params (c • r) (c • secrets) = c • packPoly params r secrets := by
  classical
  simp only [packPoly, map_smul, Polynomial.tailPolynomial_smul, smul_add, mul_smul_comm]

theorem packPoly_sum {ι : Type*} (S : Finset ι) (params : PackedParams F SecretIdx Party)
    (r : ι → PackedRandomness params) (s : ι → SecretIdx → F) :
    packPoly params (∑ k ∈ S, r k) (∑ k ∈ S, s k) = ∑ k ∈ S, packPoly params (r k) (s k) := by
  classical
  simp only [packPoly, map_sum, Polynomial.tailPolynomial_sum, Finset.mul_sum,
    Finset.sum_add_distrib]

@[simp] theorem packShare_zero (params : PackedParams F SecretIdx Party) (i : Party) :
    packShare params 0 0 i = 0 := by
  simp [packShare]

theorem packShare_add (params : PackedParams F SecretIdx Party)
    (r₁ r₂ : PackedRandomness params) (s₁ s₂ : SecretIdx → F) (i : Party) :
    packShare params (r₁ + r₂) (s₁ + s₂) i =
      packShare params r₁ s₁ i + packShare params r₂ s₂ i := by
  simp [packShare, packPoly_add]

theorem packShare_smul (params : PackedParams F SecretIdx Party) (c : F)
    (r : PackedRandomness params) (secrets : SecretIdx → F) (i : Party) :
    packShare params (c • r) (c • secrets) i = c * packShare params r secrets i := by
  simp [packShare, packPoly_smul]

theorem packShare_sum {ι : Type*} (S : Finset ι) (params : PackedParams F SecretIdx Party)
    (r : ι → PackedRandomness params) (s : ι → SecretIdx → F) (i : Party) :
    packShare params (∑ k ∈ S, r k) (∑ k ∈ S, s k) i =
      ∑ k ∈ S, packShare params (r k) (s k) i := by
  simp [packShare, packPoly_sum, _root_.Polynomial.eval_finsetSum]

@[simp] theorem packReconstruct_zero (params : PackedParams F SecretIdx Party)
    (S : Finset Party) :
    packReconstruct params S (0 : S → F) = 0 := by
  classical
  ext _
  simp only [packReconstruct, map_zero, _root_.Polynomial.eval_zero, Pi.zero_apply]

theorem packReconstruct_add (params : PackedParams F SecretIdx Party)
    (S : Finset Party) (σ₁ σ₂ : S → F) :
    packReconstruct params S (σ₁ + σ₂) =
      packReconstruct params S σ₁ + packReconstruct params S σ₂ := by
  classical
  ext _
  simp only [packReconstruct, map_add, _root_.Polynomial.eval_add, Pi.add_apply]

theorem packReconstruct_smul (params : PackedParams F SecretIdx Party)
    (S : Finset Party) (c : F) (σ : S → F) :
    packReconstruct params S (c • σ) = c • packReconstruct params S σ := by
  classical
  ext _
  simp only [packReconstruct, map_smul, _root_.Polynomial.eval_smul, Pi.smul_apply]

theorem packReconstruct_sum {ι : Type*} (T : Finset ι)
    (params : PackedParams F SecretIdx Party) (S : Finset Party) (σ : ι → S → F) :
    packReconstruct params S (∑ k ∈ T, σ k) =
      ∑ k ∈ T, packReconstruct params S (σ k) := by
  classical
  ext _
  simp only [packReconstruct, map_sum, _root_.Polynomial.eval_finsetSum, Finset.sum_apply]

/-- Reconstructing pointwise sums of packed shares recovers `s₁ + s₂`. -/
theorem packReconstruct_add_packShare (params : PackedParams F SecretIdx Party)
    (r₁ r₂ : PackedRandomness params) (s₁ s₂ : SecretIdx → F)
    {S : Finset Party} (hS : params.degree + 1 ≤ S.card) :
    packReconstruct params S
        (fun i => packShare params r₁ s₁ i + packShare params r₂ s₂ i) =
      s₁ + s₂ := by
  simpa only [← packShare_add] using packReconstruct_packShare_eq params (r₁ + r₂) (s₁ + s₂) hS

/-- The product of two packed sharing polynomials has degree `< 2 * params.degree + 1`. -/
theorem degree_packPoly_mul_lt (params : PackedParams F SecretIdx Party)
    (r₁ r₂ : PackedRandomness params) (s₁ s₂ : SecretIdx → F) :
    (packPoly params r₁ s₁ * packPoly params r₂ s₂).degree <
      ((2 * params.degree + 1 : ℕ) : WithBot ℕ) :=
  _root_.Polynomial.degree_le_natDegree.trans_lt <| mod_cast Nat.lt_succ_of_le <|
    _root_.Polynomial.natDegree_mul_le.trans <|
      (two_mul params.degree).symm ▸
        Nat.add_le_add (natDegree_packPoly_le ..) (natDegree_packPoly_le ..)

/-- **SIMD Multiplicative (Hadamard) Homomorphism**: any coalition `S` with
`2 * params.degree + 1 ≤ S.card` reconstructs the coordinatewise product `fun j => s₁ j * s₂ j`
from pointwise share products. -/
theorem packReconstruct_mul_packShare_eq (params : PackedParams F SecretIdx Party)
    (r₁ r₂ : PackedRandomness params) (s₁ s₂ : SecretIdx → F)
    {S : Finset Party} (hS : 2 * params.degree + 1 ≤ S.card) :
    packReconstruct params S
        (fun i => packShare params r₁ s₁ i * packShare params r₂ s₂ i) =
      fun j => s₁ j * s₂ j :=
  funext fun j => by
    simpa [packShare] using packReconstruct_eq_eval_of_degree_lt params S
      ((degree_packPoly_mul_lt params r₁ r₂ s₁ s₂).trans_le (WithBot.coe_le_coe.mpr hS)) j

end Homomorphism

section Privacy

variable {F SecretIdx Party : Type*} [Field F] [Fintype SecretIdx] [Fintype Party]

private noncomputable def packInterpTailPolynomial (params : PackedParams F SecretIdx Party)
    (T : Finset Party) (secrets : SecretIdx → F) (σ : T → F) : _root_.Polynomial F :=
  open scoped Classical in
  _root_.Lagrange.interpolate T.attach (fun i : T => params.partyPoint i)
    (fun i : T =>
      (σ i - (_root_.Lagrange.interpolate Finset.univ params.secretPoint secrets).eval
        (params.partyPoint i)) /
        (_root_.Lagrange.nodal Finset.univ params.secretPoint).eval (params.partyPoint i))

open scoped Classical in
private theorem packInterpTailPolynomial_degree_lt (params : PackedParams F SecretIdx Party)
    (T : Finset Party) (hT : T.card ≤ params.privacyThreshold)
    (secrets : SecretIdx → F) (σ : T → F) :
    (packInterpTailPolynomial params T secrets σ).degree < params.paddingDim :=
  (Lagrange.degree_interpolate_lt _ (partyPoint_injOn_attach params T)).trans_le
    (by simpa using hT.trans params.privacyThreshold_le_paddingDim)

/-- Padding coefficient vector in `PackedRandomness params` matching target coalition shares
`σ : T → F` for any coalition `T` of size at most `params.privacyThreshold`. -/
noncomputable def packInterpRandomness (params : PackedParams F SecretIdx Party)
    (T : Finset Party) (hT : T.card ≤ params.privacyThreshold)
    (secrets : SecretIdx → F) (σ : T → F) : PackedRandomness params :=
  _root_.Polynomial.degreeLTEquiv F params.paddingDim
    ⟨packInterpTailPolynomial params T secrets σ,
      _root_.Polynomial.mem_degreeLT.mpr
        (packInterpTailPolynomial_degree_lt params T hT secrets σ)⟩

/-- Sharing `secrets` with `packInterpRandomness params T hT secrets σ` produces `σ i` at every
party `i : T`. -/
@[simp] theorem packShare_packInterpRandomness (params : PackedParams F SecretIdx Party)
    (T : Finset Party) (hT : T.card ≤ params.privacyThreshold)
    (secrets : SecretIdx → F) (σ : T → F) (i : T) :
    packShare params (packInterpRandomness params T hT secrets σ) secrets i = σ i := by
  classical
  simp only [packShare, packPoly, packInterpRandomness, Polynomial.tailPolynomial,
    LinearEquiv.symm_apply_apply, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul,
    packInterpTailPolynomial, Lagrange.eval_interpolate_at_node _
      (partyPoint_injOn_attach params T) (mem_attach T i), mul_div_cancel₀ _
      (Lagrange.eval_nodal_not_at_node fun j _ => (params.disjoint_points j i).symm),
    add_sub_cancel]

/-- **Exact `t`-Threshold Privacy**: over a finite field `F`, for any coalition `T` of size at
most `params.privacyThreshold` and any secret vector `secrets : SecretIdx → F`, the joint
distribution of `T`'s shares under uniform `PackedRandomness params` is uniform on `T → F`. -/
theorem uniformOfFintype_map_restrict_packShare [Fintype F] [DecidableEq Party]
    (params : PackedParams F SecretIdx Party) (T : Finset Party)
    (hT : T.card ≤ params.privacyThreshold) (secrets : SecretIdx → F) :
    (PMF.uniformOfFintype (PackedRandomness params)).map
        (fun r (i : T) => packShare params r secrets i) =
      PMF.uniformOfFintype (T → F) :=
  PMF.uniformOfFintype_map_of_shift fun c =>
    ⟨Equiv.addRight (packInterpRandomness params T hT 0 c), fun r => funext fun i => by
      simpa using packShare_add params r (packInterpRandomness params T hT 0 c) secrets 0 i⟩

/-- Any two secret vectors induce identical share distributions on every coalition `T` with
`T.card ≤ params.privacyThreshold`. -/
theorem viewDist_packShare_eq [Fintype F] (params : PackedParams F SecretIdx Party)
    (T : Finset Party) (hT : T.card ≤ params.privacyThreshold) (s₀ s₁ : SecretIdx → F) :
    viewDistOf (PMF.uniformOfFintype (PackedRandomness params)) (packShare params) T s₀ =
      viewDistOf (PMF.uniformOfFintype (PackedRandomness params)) (packShare params) T s₁ := by
  classical
  exact (uniformOfFintype_map_restrict_packShare params T hT s₀).trans
    (uniformOfFintype_map_restrict_packShare params T hT s₁).symm

/-- **Ramp-Gap Non-Uniformity**: over any finite field `F`, no coalition `U` of size exceeding
`params.paddingDim` (in particular, `params.privacyThreshold < U.card` for tight parameters
`t + ℓ = d + 1`) receives a uniform share distribution on `U → F`. -/
theorem packShare_not_uniform_of_threshold_lt [Fintype F]
    [DecidableEq Party]
    (params : PackedParams F SecretIdx Party)
    (U : Finset Party) (hU : params.paddingDim < U.card) (secrets : SecretIdx → F) :
    (PMF.uniformOfFintype (PackedRandomness params)).map
        (fun r (i : U) => packShare params r secrets i) ≠
      PMF.uniformOfFintype (U → F) := by
  intro heq
  have hle := Fintype.card_le_of_surjective (fun r (i : U) => packShare params r secrets i) fun y =>
    let ⟨r, _, hr⟩ := (PMF.mem_support_map_iff ..).mp (heq ▸ PMF.mem_support_uniformOfFintype y)
    ⟨r, hr⟩
  exact (Nat.pow_lt_pow_right Fintype.one_lt_card hU).not_ge (by simpa [Fintype.card_fun] using hle)

/-- **Mixed Secret–Party Linear Relation**: for any subsets `S_sec ⊆ SecretIdx` and `S_pty ⊆ Party`
whose combined size is at least `params.degree + 1`, the packed polynomial's evaluation at any
point `x : F` (in particular at a secret point `params.secretPoint j₀` or another party point) is a
fixed linear combination of `{secrets j : j ∈ S_sec}` and `{packShare params r secrets i : i ∈
S_pty}`. -/
theorem eval_packPoly_eq_sum_eval_basis_mixed [DecidableEq SecretIdx] [DecidableEq Party]
    (params : PackedParams F SecretIdx Party)
    (S_sec : Finset SecretIdx) (S_pty : Finset Party)
    (hS : params.degree + 1 ≤ S_sec.card + S_pty.card)
    (r : PackedRandomness params) (secrets : SecretIdx → F) (x : F) :
    (packPoly params r secrets).eval x =
      ∑ j ∈ S_sec,
        (_root_.Lagrange.basis (S_sec.disjSum S_pty) params.allPoint
          (Sum.inl j)).eval x * secrets j +
      ∑ i ∈ S_pty,
        (_root_.Lagrange.basis (S_sec.disjSum S_pty) params.allPoint
          (Sum.inr i)).eval x * packShare params r secrets i := by
  simpa [sum_disjSum, packShare] using Lagrange.eval_eq_sum_eval_basis_mul_eval
    (s := S_sec.disjSum S_pty) params.allPoint_injective.injOn
    ((degree_packPoly_lt params r secrets).trans_le
      (WithBot.coe_le_coe.mpr (card_disjSum S_sec S_pty ▸ hS))) x

/-- Specialization of `eval_packPoly_eq_sum_eval_basis_mixed` at `params.secretPoint j₀`, exposing
the exact linear relation between `secrets j₀`, the other secrets, and any coalition `U` with
`params.degree + 1 ≤ (Finset.univ.erase j₀).card + U.card`. -/
theorem eval_secretPoint_eq_sum_eval_basis_mixed [DecidableEq SecretIdx] [DecidableEq Party]
    (params : PackedParams F SecretIdx Party)
    (j₀ : SecretIdx) (U : Finset Party)
    (hU : params.degree + 1 ≤ (Finset.univ.erase j₀).card + U.card)
    (r : PackedRandomness params) (secrets : SecretIdx → F) :
    secrets j₀ =
      ∑ j ∈ Finset.univ.erase j₀,
        (_root_.Lagrange.basis ((Finset.univ.erase j₀).disjSum U) params.allPoint
          (Sum.inl j)).eval (params.secretPoint j₀) * secrets j +
      ∑ i ∈ U,
        (_root_.Lagrange.basis ((Finset.univ.erase j₀).disjSum U) params.allPoint
          (Sum.inr i)).eval (params.secretPoint j₀) *
          packShare params r secrets i := by
  simpa only [eval_packPoly_secretPoint] using
    eval_packPoly_eq_sum_eval_basis_mixed params _ U hU r secrets (params.secretPoint j₀)

end Privacy

end Cslib.Crypto.Protocols.SecretSharing.Shamir
