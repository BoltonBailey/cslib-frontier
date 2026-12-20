/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF
public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.QDBDHI
public import CslibFrontier.Crypto.Primitives.VRF
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Algebra.Polynomial.Inductions
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Dodis–Yampolskiy VRF: Two-Stage Selective and Adaptive `q`-DBDHI Steps

This module complements `CslibFrontier.Crypto.Computational.DodisYampolskiyVRF` and
`CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.QDBDHI` by instantiating the canonical
`Cslib.Crypto.VRF` interface (`CslibFrontier.Crypto.Primitives.VRF`) for the randomized-base
asymmetric Dodis–Yampolskiy VRF (`dyVRF`, `dyVRFOn`) and proving **fixed-group typed two-stage**
selective and adaptive pseudorandomness advantage inequalities (allowing evaluation oracle queries
both **before** and **after** receiving the challenge output `y*`) against
`PairingGroupFamily.qDbdhiRealGame` and `PairingGroupFamily.qDbdhiRandomGame`.

## Relation to `DodisYampolskiyVRF.Security`

`CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security` proves an asymptotic word-level
strict-PPT security theorem (`QDBDHI.dyVrfPreChallengeSecure`) restricted to pre-challenge-only
adversaries (`VRFAdversary.guess` receives no evaluation oracle). This module reuses the exact same
algebraic core (`DodisYampolskiyVRF.Params`), randomized-base key structure (`g₀' = r • g₀`,
fixed `g₁ = P.G₁.generator d`), and asymmetric `QDBDHI` experiments (`qDbdhiRealGame`,
`qDbdhiRandomGame`), and covers full **two-stage** (pre- and post-challenge oracle) selective and
adaptive distinguishers (`VRF.SelectiveAdversary`, `VRF.AdaptiveAdversary`).

**Scope:** `dySelectiveToQDBDHI` and `dyAdaptiveToQDBDHI` are fixed-group typed
`QDBDHIDistinguisher` reductions parameterized by a unit-rerandomization law `μLaw` (defaulting to
exact uniform on `(ZMod q)ˣ`). Their word-level uniform strict-PPT counterparts, exact `PMF` law
equalities at `sampleNonzeroExp`, and asymptotic `PairingGroupFamily.QDBDHI` pseudorandomness
theorems for full two-stage (pre- and post-challenge oracle) selective and adaptive word
adversaries live in `CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.TwoStageSecurity`.
Accordingly, this module does not register a `CslibFrontierResults/` entry.

## Main definitions

* `Cslib.Crypto.DodisYampolskiyVRF.DYPublicKey`, `Cslib.Crypto.DodisYampolskiyVRF.DYSecretKey`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyVRF`, `Cslib.Crypto.DodisYampolskiyVRF.dyVRFOn`:
  randomized-base Dodis–Yampolskiy VRF packaged as a `Cslib.Crypto.VRF` directly over
  `DodisYampolskiyVRF.Params`.
* `Cslib.Crypto.DodisYampolskiyVRF.dySelectiveToQDBDHI`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyAdaptiveToQDBDHI`: fixed-group typed `Q`-DBDHI reductions for
  two-stage selective and adaptive VRF distinguishers, parameterized by a base-rerandomization unit
  law `μLaw`.

## Main results

* `Cslib.Crypto.DodisYampolskiyVRF.dyVRF_completeOn`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyVRFOn_completeOn`: completeness on all inputs `s + x ≠ 0`
  via `Params.verify_eval_proof`.
* `Cslib.Crypto.DodisYampolskiyVRF.dyVRF_stronglyUniqueOn`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyVRFOn_stronglyUniqueOn`: unconditional malicious-key strong
  uniqueness (`StronglyUniqueOn (fun _ => True)`) via `Params.verify_unique`.
* `Cslib.Crypto.DodisYampolskiyVRF.eval_dySelectiveToQDBDHI`,
  `Cslib.Crypto.DodisYampolskiyVRF.eval_dySelectiveToQDBDHI_ofFn`,
  `Cslib.Crypto.DodisYampolskiyVRF.eval_dyAdaptiveToQDBDHI`: exact evaluation laws of the typed
  reductions on arbitrary inputs and on power tables `[α^i • g₀]` for arbitrary `μLaw`, bridging to
  the word-level certified reductions.
* `Cslib.Crypto.DodisYampolskiyVRF.advantage_dySelective_qDBDHI_le_of_μLaw`,
  `Cslib.Crypto.DodisYampolskiyVRF.advantage_dyAdaptive_avgSelective_qDBDHI_le_of_μLaw`:
  single-world per-group statistical hops generalizing `μLaw` within `CloseTo` distance `δ` of
  uniform units.
* `Cslib.Crypto.DodisYampolskiyVRF.selectiveAdvantage_dyVRFOn_le_qDbdhi`: fixed-group typed
  selective advantage inequality against `qDbdhiRealGame` / `qDbdhiRandomGame` (with `2 * |D| / q`
  statistical term).
* `Cslib.Crypto.DodisYampolskiyVRF.adaptiveAdvantage_dyVRFOn_le_qDbdhi`: fixed-group typed
  two-stage adaptive advantage inequality on any nonempty finite domain `D` with `|D| ≤ Q + 1`
  (loss factor `|D|`).

## References

* [Y. Dodis and A. Yampolskiy, *A Verifiable Random Function with Short Proofs and
  Keys*][DodisYampolskiy2005], PKC 2005, pp. 416–431.
* S. Micali, M. O. Rabin, and S. P. Vadhan, *Verifiable Random Functions*, FOCS 1999,
  pp. 120–130.
-/

public section

namespace Cslib.Crypto.DodisYampolskiyVRF

open Cslib Cslib.Crypto Cslib.Crypto.PairingGroupFamily Cslib.Probability Polynomial Finset
open scoped BigOperators ENNReal NNReal

/-! ### `Cslib.Crypto.VRF` instantiation over `DodisYampolskiyVRF.Params` -/

section DYConstruction

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- Public key for the randomized-base asymmetric Dodis–Yampolskiy VRF: a key-specific base
generator `base = r • g₀ ∈ G₀` and public key element `key = s • g₁ ∈ G₁` (matching
`DodisYampolskiyVRF.Params` with fixed `g₂ = P.G₁.generator d`). -/
@[ext] structure DYPublicKey where
  /-- Key-specific base generator `r • g₀ ∈ G₀`. -/
  base : P.G₀.Carrier d
  /-- Public key element `s • g₁ ∈ G₁`. -/
  key : P.G₁.Carrier d

/-- Secret key for the randomized-base asymmetric Dodis–Yampolskiy VRF. -/
@[ext] structure DYSecretKey where
  /-- Key-specific base generator `r • g₀ ∈ G₀`. -/
  base : P.G₀.Carrier d
  /-- Secret exponent `s ∈ ZMod q`. -/
  secret : ZMod (P.G₀.order d)

/-- The randomized-base asymmetric Dodis–Yampolskiy VRF packaged as a canonical `Cslib.Crypto.VRF`
over `ZMod q`, delegating `eval` and `verify` to `DodisYampolskiyVRF.Params`.

A generated public key has `pk.base ≠ 0` and passes the nonzero-base guard. At the forbidden point
`sk.secret + x = 0`, `eval` returns `(0, 0)` (by `0⁻¹ = 0` in `ZMod q`), and the pairing equation
rejects because its left-hand side is `0` while `params.target ≠ 0` (proved by
`Params.not_verify_of_add_eq_zero`). Separately, `verify` checks `pk.base ≠ 0` (matching
`dyWordVerify`) to reject malformed zero-base public keys and yield unconditional strong uniqueness
for arbitrary public keys. -/
@[expose] noncomputable def dyVRF :
    VRF (DYPublicKey P d) (DYSecretKey P d) (ZMod (P.G₀.order d))
      (P.GT.Carrier d) (P.G₀.Carrier d) where
  keyGen := do
    let r ← ProbComp.uniform (ZMod (P.G₀.order d))ˣ
    let s ← ProbComp.uniform (ZMod (P.G₀.order d))
    let g₀' := (r : ZMod (P.G₀.order d)) • P.G₀.generator d
    pure (⟨g₀', s • P.G₁.generator d⟩, ⟨g₀', s⟩)
  eval sk x :=
    let params : Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) :=
      ⟨P.pair d, sk.base, P.G₁.generator d⟩
    (params.eval sk.secret x, params.proof sk.secret x)
  verify pk x y π :=
    let params : Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) :=
      ⟨P.pair d, pk.base, P.G₁.generator d⟩
    decide (pk.base ≠ 0) && decide (params.verify pk.key x y π)

/-- The randomized-base Dodis–Yampolskiy VRF restricted to a finite domain
`D : Finset (ZMod q)`. -/
@[expose] noncomputable def dyVRFOn (D : Finset (ZMod (P.G₀.order d))) :
    VRF (DYPublicKey P d) (DYSecretKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d) where
  keyGen := (dyVRF P d).keyGen
  eval sk x := (dyVRF P d).eval sk x.val
  verify pk x y π := (dyVRF P d).verify pk x.val y π

/-- Completeness of `dyVRF` on all key pairs from `keyGen` and all inputs `x` with `s + x ≠ 0`,
delegating to `Params.verify_eval_proof`. -/
theorem dyVRF_completeOn :
    (dyVRF P d).CompleteOn (fun sk x => sk.secret + x ≠ 0) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro pk sk hsupp x hx
  simp only [dyVRF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure] at hsupp
  rw [PMF.mem_support_bind_iff] at hsupp
  obtain ⟨r, _, hsupp⟩ := hsupp
  supp_cases hsupp
  have hr : (r : ZMod (P.G₀.order d)) • P.G₀.generator d ≠ 0 := fun h =>
    r.ne_zero (P.G₀.smul_generator_injective d (by simpa only [zero_smul] using h))
  simp only [dyVRF, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hr, Params.verify_eval_proof ⟨P.pair d, _, P.G₁.generator d⟩ hx⟩

/-- Completeness of `dyVRFOn P d D` on all inputs `x : D` with `sk.secret + x.val ≠ 0`. -/
theorem dyVRFOn_completeOn (D : Finset (ZMod (P.G₀.order d))) :
    (dyVRFOn P d D).CompleteOn (fun sk x => sk.secret + x.val ≠ 0) :=
  fun pk sk hsupp x hx => dyVRF_completeOn P d pk sk hsupp x.val hx

/-- **Unconditional malicious-key strong uniqueness** of `dyVRF`: for **every** public key `pk`
(even maliciously chosen, since `verify` rejects `pk.base = 0`) and every input `x`, both output
`y` and proof `π` are uniquely determined, delegating to `Params.verify_unique`. -/
theorem dyVRF_stronglyUniqueOn :
    (dyVRF P d).StronglyUniqueOn (fun _ => True) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro pk _ x y₁ y₂ π₁ π₂ h₁ h₂
  simp only [dyVRF, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
  obtain ⟨s₀, hs₀⟩ := P.G₁.toFamily.smul_generator_surjective d pk.key
  let s : ZMod (P.G₀.order d) := s₀
  let params : Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) :=
    ⟨P.pair d, pk.base, P.G₁.generator d⟩
  have hnd : params.LeftNondegenerate := fun _ ha =>
    P.pair_right_generator_injective d (by simpa only [params, map_zero, LinearMap.zero_apply]
      using ha)
  have htarget : params.target ≠ 0 := fun h => h₁.1 <| P.pair_right_generator_injective d <| by
    simpa only [params, Params.target, map_zero, LinearMap.zero_apply] using h
  have hpk : params.pk s = pk.key := hs₀
  exact params.verify_unique hnd htarget s x (hpk.symm ▸ h₁.2) (hpk.symm ▸ h₂.2)

/-- **Unconditional malicious-key strong uniqueness** of `dyVRFOn P d D` for every public key. -/
theorem dyVRFOn_stronglyUniqueOn (D : Finset (ZMod (P.G₀.order d))) :
    (dyVRFOn P d D).StronglyUniqueOn (fun _ => True) :=
  fun pk hpk x => dyVRF_stronglyUniqueOn P d pk hpk x.val

end DYConstruction

/-! ### Degree-`Q` shifted polynomial-division algebra -/

section DYPolynomialAlgebra

variable {F : Type*} [Field F] [DecidableEq F]

private noncomputable def dyPoly (D : Finset F) (xStar : F) : Polynomial F :=
  ∏ x ∈ D.erase xStar, (Polynomial.X + Polynomial.C (x - xStar))

private noncomputable def dyQueryPoly (D : Finset F) (xStar x : F) : Polynomial F :=
  ∏ y ∈ (D.erase xStar).erase x, (Polynomial.X + Polynomial.C (y - xStar))

private noncomputable def dyChallengeQuot (D : Finset F) (xStar : F) : Polynomial F :=
  (dyPoly D xStar).divX

private theorem natDegree_dyPoly_le {D : Finset F} {xStar : F} {Q : ℕ}
    (hxStar : xStar ∈ D) (hD : D.card ≤ Q + 1) :
    (dyPoly D xStar).natDegree ≤ Q := by
  unfold dyPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_add_C (x - xStar))]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem hxStar]
  omega

private theorem natDegree_dyQueryPoly_le {D : Finset F} {xStar : F} {Q : ℕ} (x : F)
    (hxStar : xStar ∈ D) (hD : D.card ≤ Q + 1) :
    (dyQueryPoly D xStar x).natDegree ≤ Q := by
  unfold dyQueryPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun y _ => Polynomial.monic_X_add_C (y - xStar))]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one]
  finset_card

private theorem natDegree_dyChallengeQuot_le {D : Finset F} {xStar : F} {Q : ℕ}
    (hxStar : xStar ∈ D) (hD : D.card ≤ Q + 1) :
    (dyChallengeQuot D xStar).natDegree ≤ Q :=
  Polynomial.natDegree_divX_le.trans (natDegree_dyPoly_le hxStar hD)

private theorem eval_dyPoly (D : Finset F) (xStar α : F) :
    (dyPoly D xStar).eval α = ∏ x ∈ D.erase xStar, (α + (x - xStar)) := by
  simp [dyPoly, Polynomial.eval_prod]

private theorem eval_dyPoly_zero_ne_zero (D : Finset F) (xStar : F) :
    (dyPoly D xStar).eval 0 ≠ 0 := by
  rw [eval_dyPoly]
  refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
  rw [zero_add]
  exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hx)

private theorem eval_dyPoly_ne_zero_of_not_mem {D : Finset F} {xStar α : F}
    (hα : α ∉ D.image (fun x => xStar - x)) :
    (dyPoly D xStar).eval α ≠ 0 := by
  rw [eval_dyPoly]
  refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
  intro h0
  apply hα
  refine Finset.mem_image.mpr ⟨x, Finset.mem_of_mem_erase hx, ?_⟩
  linear_combination -h0

private theorem eval_dyQueryPoly {D : Finset F} {xStar x α : F}
    (hx : x ∈ D.erase xStar) (hne : α - xStar + x ≠ 0) :
    (dyQueryPoly D xStar x).eval α = (α - xStar + x)⁻¹ * (dyPoly D xStar).eval α := by
  have hfac : (Polynomial.X + Polynomial.C (x - xStar)) * dyQueryPoly D xStar x =
      dyPoly D xStar :=
    Finset.mul_prod_erase (D.erase xStar) (fun y => Polynomial.X + Polynomial.C (y - xStar)) hx
  have hev := congrArg (Polynomial.eval α) hfac
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hev
  have hlin : α + (x - xStar) = α - xStar + x := by ring
  rw [hlin] at hev
  apply mul_left_cancel₀ hne
  rw [hev, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

private theorem dy_challenge_identity (D : Finset F) (xStar : F) {α : F} (hα : α ≠ 0) :
    (dyChallengeQuot D xStar).eval α + (dyPoly D xStar).eval 0 * α⁻¹ =
      (dyPoly D xStar).eval α * α⁻¹ := by
  have hev := congrArg (Polynomial.eval α) (Polynomial.X_mul_divX_add (dyPoly D xStar))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.coeff_zero_eq_eval_zero] at hev
  apply mul_right_cancel₀ hα
  calc ((dyChallengeQuot D xStar).eval α + (dyPoly D xStar).eval 0 * α⁻¹) * α
      = α * (dyPoly D xStar).divX.eval α + (dyPoly D xStar).eval 0 * (α⁻¹ * α) := by
          simp only [dyChallengeQuot]
          ring
    _ = (dyPoly D xStar).eval α := by rw [inv_mul_cancel₀ hα, mul_one, hev]
    _ = (dyPoly D xStar).eval α * (α⁻¹ * α) := by rw [inv_mul_cancel₀ hα, mul_one]
    _ = (dyPoly D xStar).eval α * α⁻¹ * α := by ring

end DYPolynomialAlgebra

/-! ### Fixed-group typed two-stage selective and adaptive `Q`-DBDHI reductions -/

section DYSecurity

private noncomputable def evalPowersG₀ (P : PairingGroupFamily) (d : P.G₀.Desc)
    (powers₀ : List (P.G₀.Carrier d)) (f : Polynomial (ZMod (P.G₀.order d))) :
    P.G₀.Carrier d :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i • powers₀.getD i 0

private theorem evalPowersG₀_ofFn (P : PairingGroupFamily) (d : P.G₀.Desc) {Q : ℕ}
    (α : ZMod (P.G₀.order d)) {f : Polynomial (ZMod (P.G₀.order d))} (hf : f.natDegree ≤ Q) :
    evalPowersG₀ P d (List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d) f =
      f.eval α • P.G₀.generator d := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  unfold evalPowersG₀
  rw [Polynomial.eval_eq_sum_range, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiQ : i < Q + 1 := by
    rw [Finset.mem_range] at hi
    omega
  rw [List.getD_ofFn_of_lt _ hiQ 0, smul_smul]

/-- Fixed-group typed two-stage selective VRF-to-`Q`-DBDHI reduction (reusing
`PairingGroupFamily.QDBDHIDistinguisher` with `powers₀` in `G₀` and a single `α • g₁` in `G₁`),
parameterized by a base-rerandomization unit law `μLaw` (defaulting to exact uniform on
`(ZMod (P.G₀.order d))ˣ`): answers both pre- and post-challenge queries `x ∈ D \ {x*}` via shifted
polynomial division and synthesizes the challenge via `Z`. The certified word-level counterpart
lives in `CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.TwoStageSecurity`. -/
noncomputable def dySelectiveToQDBDHI (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : Finset (ZMod (P.G₀.order d))) (xStar : D)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d))
    (μLaw : ProbComp (ZMod (P.G₀.order d))ˣ := ProbComp.uniform (ZMod (P.G₀.order d))ˣ) :
    P.QDBDHIDistinguisher :=
  fun _ d' powers₀ u₁ Z =>
    letI : DecidableEq P.G₀.Desc := Function.Injective.decidableEq P.G₀.encDesc.injective
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    if h : d' = d then
      let powers : List (P.G₀.Carrier d) := h ▸ powers₀
      let u : P.G₁.Carrier d := h ▸ u₁
      let z : P.GT.Carrier d := h ▸ Z
      do
        let μ ← μLaw
        let f := dyPoly D xStar.val
        let p := dyChallengeQuot D xStar.val
        let c₀ := f.eval 0
        let g₀' := (μ : ZMod (P.G₀.order d)) • evalPowersG₀ P d powers f
        let pk' : DYPublicKey P d := ⟨g₀', u - xStar.val • P.G₁.generator d⟩
        let yStar := (μ : ZMod (P.G₀.order d)) •
          (P.pair d (evalPowersG₀ P d powers p) (P.G₁.generator d) + c₀ • z)
        let oracle : {x : D // x ≠ xStar} → ProbComp (P.GT.Carrier d × P.G₀.Carrier d) :=
          fun ⟨⟨x, _⟩, _⟩ =>
            let π := (μ : ZMod (P.G₀.order d)) •
              evalPowersG₀ P d powers (dyQueryPoly D xStar.val x)
            pure (P.pair d π (P.G₁.generator d), π)
        VRF.runWithout xStar oracle (A pk' yStar)
    else pure false

/-- Fixed-group typed two-stage adaptive VRF-to-`Q`-DBDHI reduction on a finite nonempty domain `D`,
parameterized by a base-rerandomization unit law `μLaw` (defaulting to exact uniform on
`(ZMod (P.G₀.order d))ˣ`): guesses `x* ←$ D` uniformly and runs `dySelectiveToQDBDHI`. The
certified word-level counterpart lives in
`CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.TwoStageSecurity`. -/
noncomputable def dyAdaptiveToQDBDHI (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : Finset (ZMod (P.G₀.order d))) (hDne : D.Nonempty)
    (A : VRF.AdaptiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d))
    (μLaw : ProbComp (ZMod (P.G₀.order d))ˣ := ProbComp.uniform (ZMod (P.G₀.order d))ˣ) :
    P.QDBDHIDistinguisher :=
  letI : Nonempty D := Finset.nonempty_coe_sort.mpr hDne
  fun n d' powers₀ u₁ Z => do
    let xStar ← ProbComp.uniform D
    dySelectiveToQDBDHI P d D xStar (VRF.adaptiveToSelective xStar A) μLaw n d' powers₀ u₁ Z

/-- Exact evaluation law of `dySelectiveToQDBDHI` on arbitrary inputs `(powers₀, u₁, Z)` for any
unit law `μLaw`. -/
theorem eval_dySelectiveToQDBDHI (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : Finset (ZMod (P.G₀.order d))) (xStar : D)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d))
    (μLaw : ProbComp (ZMod (P.G₀.order d))ˣ) (n : ℕ)
    (powers₀ : List (P.G₀.Carrier d)) (u₁ : P.G₁.Carrier d) (Z : P.GT.Carrier d) :
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let evalPow (f : Polynomial (ZMod (P.G₀.order d))) : P.G₀.Carrier d :=
      ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i • powers₀.getD i 0
    let f : Polynomial (ZMod (P.G₀.order d)) :=
      ∏ x ∈ D.erase xStar.val, (Polynomial.X + Polynomial.C (x - xStar.val))
    ProbComp.eval (dySelectiveToQDBDHI P d D xStar A μLaw n d powers₀ u₁ Z) =
    (ProbComp.eval μLaw).bind fun μ =>
      let g₀' := (μ : ZMod (P.G₀.order d)) • evalPow f
      let pk' : DYPublicKey P d := ⟨g₀', u₁ - xStar.val • P.G₁.generator d⟩
      let yStar := (μ : ZMod (P.G₀.order d)) •
        (P.pair d (evalPow f.divX) (P.G₁.generator d) + f.eval 0 • Z)
      let oracle : {x : D // x ≠ xStar} → ProbComp (P.GT.Carrier d × P.G₀.Carrier d) :=
        fun ⟨⟨x, _⟩, _⟩ =>
          let π := (μ : ZMod (P.G₀.order d)) •
            evalPow (∏ y ∈ (D.erase xStar.val).erase x,
              (Polynomial.X + Polynomial.C (y - xStar.val)))
          pure (P.pair d π (P.G₁.generator d), π)
      ProbComp.eval (VRF.runWithout xStar oracle (A pk' yStar)) := by
  simp only [dySelectiveToQDBDHI, ↓reduceDIte, ProbComp.eval_bind]
  rfl

/-- Exact evaluation law of `dySelectiveToQDBDHI` on a power table `[α^i • g₀]` for any unit law
`μLaw`, arbitrary scalar `α : ZMod (P.G₀.order d)`, and arbitrary challenge element `Z : GT`. -/
theorem eval_dySelectiveToQDBDHI_ofFn (P : PairingGroupFamily) (d : P.G₀.Desc) {Q : ℕ}
    (D : Finset (ZMod (P.G₀.order d))) (xStar : D) (hD : D.card ≤ Q + 1)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d))
    (μLaw : ProbComp (ZMod (P.G₀.order d))ˣ) (n : ℕ)
    (α : ZMod (P.G₀.order d)) (Z : P.GT.Carrier d) :
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let f : Polynomial (ZMod (P.G₀.order d)) :=
      ∏ x ∈ D.erase xStar.val, (Polynomial.X + Polynomial.C (x - xStar.val))
    ProbComp.eval (dySelectiveToQDBDHI P d D xStar A μLaw n d
      (List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d)
      (α • P.G₁.generator d) Z) =
    (ProbComp.eval μLaw).bind fun μ =>
      let g₀' := ((μ : ZMod (P.G₀.order d)) * f.eval α) • P.G₀.generator d
      let pk' : DYPublicKey P d := ⟨g₀', (α - xStar.val) • P.G₁.generator d⟩
      let yStar := (μ : ZMod (P.G₀.order d)) •
        (f.divX.eval α • P.GT.generator d + f.eval 0 • Z)
      let oracle : {x : D // x ≠ xStar} → ProbComp (P.GT.Carrier d × P.G₀.Carrier d) :=
        fun ⟨⟨x, _⟩, _⟩ =>
          let π := ((μ : ZMod (P.G₀.order d)) *
            (∏ y ∈ (D.erase xStar.val).erase x, (α + (y - xStar.val)))) • P.G₀.generator d
          pure (P.pair d π (P.G₁.generator d), π)
      ProbComp.eval (VRF.runWithout xStar oracle (A pk' yStar)) := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  simp only [dySelectiveToQDBDHI, ↓reduceDIte, ProbComp.eval_bind]
  congr 1
  funext μ
  have hpk :
      (⟨(μ : ZMod (P.G₀.order d)) •
          evalPowersG₀ P d (List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d)
            (dyPoly D xStar.val),
        α • P.G₁.generator d - xStar.val • P.G₁.generator d⟩ : DYPublicKey P d) =
      ⟨((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.val).eval α) • P.G₀.generator d,
        (α - xStar.val) • P.G₁.generator d⟩ := by
    congr 1
    · rw [evalPowersG₀_ofFn P d α (natDegree_dyPoly_le xStar.property hD), smul_smul]
    · exact (sub_smul _ _ _).symm
  have hy :
      (μ : ZMod (P.G₀.order d)) •
        (P.pair d (evalPowersG₀ P d
            (List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d)
            (dyChallengeQuot D xStar.val)) (P.G₁.generator d) +
          (dyPoly D xStar.val).eval 0 • Z) =
      (μ : ZMod (P.G₀.order d)) •
        ((dyPoly D xStar.val).divX.eval α • P.GT.generator d +
          (dyPoly D xStar.val).eval 0 • Z) := by
    rw [evalPowersG₀_ofFn P d α (natDegree_dyChallengeQuot_le xStar.property hD),
      LinearMap.map_smul₂, P.pair_generator]
    rfl
  have horacle :
      (fun (⟨⟨x, _⟩, _⟩ : {x : D // x ≠ xStar}) =>
        let π := (μ : ZMod (P.G₀.order d)) •
          evalPowersG₀ P d (List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d)
            (dyQueryPoly D xStar.val x)
        (pure (P.pair d π (P.G₁.generator d), π) :
          ProbComp (P.GT.Carrier d × P.G₀.Carrier d))) =
      (fun ⟨⟨x, _⟩, _⟩ =>
        let π := ((μ : ZMod (P.G₀.order d)) *
          (∏ y ∈ (D.erase xStar.val).erase x, (α + (y - xStar.val)))) • P.G₀.generator d
        pure (P.pair d π (P.G₁.generator d), π)) := by
    funext ⟨⟨x, _⟩, _⟩
    dsimp only
    rw [evalPowersG₀_ofFn P d α (natDegree_dyQueryPoly_le x xStar.property hD), smul_smul]
    simp only [dyQueryPoly, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
  rw [hpk, hy, horacle]
  rfl

/-- Exact evaluation law of `dyAdaptiveToQDBDHI` as a uniform target guess over `D` followed by
`dySelectiveToQDBDHI`. -/
theorem eval_dyAdaptiveToQDBDHI (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : Finset (ZMod (P.G₀.order d))) (hDne : D.Nonempty)
    (A : VRF.AdaptiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d))
    (μLaw : ProbComp (ZMod (P.G₀.order d))ˣ)
    (n : ℕ) (d' : P.G₀.Desc) (powers₀ : List (P.G₀.Carrier d'))
    (u₁ : P.G₁.Carrier d') (Z : P.GT.Carrier d') :
    letI : Nonempty D := Finset.nonempty_coe_sort.mpr hDne
    ProbComp.eval (dyAdaptiveToQDBDHI P d D hDne A μLaw n d' powers₀ u₁ Z) =
      (PMF.uniformOfFintype D).bind fun xStar =>
        ProbComp.eval (dySelectiveToQDBDHI P d D xStar
          (VRF.adaptiveToSelective xStar A) μLaw n d' powers₀ u₁ Z) := by
  simp only [dyAdaptiveToQDBDHI, ProbComp.eval_bind, ProbComp.eval_uniform]

private theorem sim_oracle_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : Finset (ZMod (P.G₀.order d))) (xStar : D)
    {α : ZMod (P.G₀.order d)} (hα : α ∉ D.image (fun x => xStar.val - x))
    (μ : (ZMod (P.G₀.order d))ˣ) :
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let g₀' := ((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.val).eval α) • P.G₀.generator d
    (fun x : {x : D // x ≠ xStar} =>
      (pure ((dyVRFOn P d D).eval ⟨g₀', α - xStar.val⟩ x.val) :
        ProbComp (P.GT.Carrier d × P.G₀.Carrier d))) =
    (fun ⟨⟨x, _⟩, _⟩ =>
      let π := ((μ : ZMod (P.G₀.order d)) *
        (∏ y ∈ (D.erase xStar.val).erase x, (α + (y - xStar.val)))) • P.G₀.generator d
      pure (P.pair d π (P.G₁.generator d), π)) := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  funext ⟨⟨x, hxD⟩, hxne⟩
  have hxErase : x ∈ D.erase xStar.val :=
    Finset.mem_erase.mpr ⟨fun h => hxne (Subtype.ext h), hxD⟩
  have hdenom : α - xStar.val + x ≠ 0 := fun h0 =>
    hα (Finset.mem_image.mpr ⟨x, hxD, by linear_combination -h0⟩)
  have hπ :
      ((μ : ZMod (P.G₀.order d)) *
        (∏ y ∈ (D.erase xStar.val).erase x, (α + (y - xStar.val)))) • P.G₀.generator d =
        (α - xStar.val + x)⁻¹ •
          (((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.val).eval α) • P.G₀.generator d) := by
    have hq : (dyQueryPoly D xStar.val x).eval α =
        ∏ y ∈ (D.erase xStar.val).erase x, (α + (y - xStar.val)) := by
      simp only [dyQueryPoly, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
    rw [← hq, eval_dyQueryPoly hxErase hdenom, smul_smul]
    congr 1
    ring
  simp only [dyVRFOn, dyVRF, Params.eval, Params.proof, Params.target, hπ, LinearMap.map_smul₂]

private theorem eval_dySelective_at_z (P : PairingGroupFamily) (d : P.G₀.Desc) {Q : ℕ}
    (D : Finset (ZMod (P.G₀.order d))) (xStar : D) (hD : D.card ≤ Q + 1)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d))
    {α : ZMod (P.G₀.order d)} (hα : α ∉ D.image (fun x => xStar.val - x))
    (z : ZMod (P.G₀.order d)) :
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    ProbComp.eval ((dySelectiveToQDBDHI P d D xStar A) 0 d
      (List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d)
      (α • P.G₁.generator d) (z • P.GT.generator d)) =
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun μ =>
      let g₀' := ((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.val).eval α) • P.G₀.generator d
      let pk' : DYPublicKey P d := ⟨g₀', (α - xStar.val) • P.G₁.generator d⟩
      let sk' : DYSecretKey P d := ⟨g₀', α - xStar.val⟩
      let y := ((μ : ZMod (P.G₀.order d)) *
        ((dyChallengeQuot D xStar.val).eval α + (dyPoly D xStar.val).eval 0 * z)) •
          P.GT.generator d
      ProbComp.eval (VRF.runWithout xStar
        (fun x => pure ((dyVRFOn P d D).eval sk' x.val)) (A pk' y)) := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  rw [eval_dySelectiveToQDBDHI_ofFn P d D xStar hD A (ProbComp.uniform _) 0 α
      (z • P.GT.generator d), ProbComp.eval_uniform]
  congr 1
  funext μ
  rw [← sim_oracle_eq P d D xStar hα μ, smul_smul, ← add_smul, smul_smul]
  rfl

private theorem eval_dySelectiveReal_eq_qDBDHIReal_at (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (xStar : D) (hD : D.card ≤ Q + 1)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d))
    {α : ZMod (P.G₀.order d)} (hα : α ∉ D.image (fun x => xStar.val - x)) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind (fun r =>
      let g₀' := (r : ZMod (P.G₀.order d)) • P.G₀.generator d
      let pk' : DYPublicKey P d := ⟨g₀', (α - xStar.val) • P.G₁.generator d⟩
      let sk' : DYSecretKey P d := ⟨g₀', α - xStar.val⟩
      ProbComp.eval (VRF.runWithout xStar
        (fun x => pure ((dyVRFOn P d D).eval sk' x.val))
        (A pk' ((dyVRFOn P d D).eval sk' xStar).1))) =
    ProbComp.eval ((dySelectiveToQDBDHI P d D xStar A) 0 d
      (List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d)
      (α • P.G₁.generator d) (α⁻¹ • P.GT.generator d)) := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hα_ne : α ≠ 0 := fun h0 =>
    hα (Finset.mem_image.mpr ⟨xStar.val, xStar.property, by rw [sub_self, h0]⟩)
  let fUnit : (ZMod (P.G₀.order d))ˣ :=
    Units.mk0 ((dyPoly D xStar.val).eval α) (eval_dyPoly_ne_zero_of_not_mem hα)
  rw [eval_dySelective_at_z P d D xStar hD A hα α⁻¹]
  relabel_uniform ← Equiv.mulRight fUnit with μ
  simp only [Equiv.coe_mulRight, Units.val_mul, Units.val_mk0, fUnit,
    dy_challenge_identity D xStar.val hα_ne, dyVRFOn, dyVRF, Params.eval, Params.target,
    LinearMap.map_smul₂, P.pair_generator, smul_smul, sub_add_cancel]
  have hsc : α⁻¹ * ((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.val).eval α) =
      (μ : ZMod (P.G₀.order d)) * ((dyPoly D xStar.val).eval α * α⁻¹) := by ring
  rw [hsc]

private theorem eval_dySelectiveRand_eq_qDBDHIRand_at (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.GT.Carrier d)] {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (xStar : D)
    (hD : D.card ≤ Q + 1)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d))
    {α : ZMod (P.G₀.order d)} (hα : α ∉ D.image (fun x => xStar.val - x)) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind (fun r =>
      let g₀' := (r : ZMod (P.G₀.order d)) • P.G₀.generator d
      let pk' : DYPublicKey P d := ⟨g₀', (α - xStar.val) • P.G₁.generator d⟩
      let sk' : DYSecretKey P d := ⟨g₀', α - xStar.val⟩
      (PMF.uniformOfFintype (P.GT.Carrier d)).bind fun yStar =>
        ProbComp.eval (VRF.runWithout xStar
          (fun x => pure ((dyVRFOn P d D).eval sk' x.val))
          (A pk' yStar))) =
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun δ =>
      ProbComp.eval ((dySelectiveToQDBDHI P d D xStar A) 0 d
        (List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d)
        (α • P.G₁.generator d) (δ • P.GT.generator d))) := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let fUnit : (ZMod (P.G₀.order d))ˣ :=
    Units.mk0 ((dyPoly D xStar.val).eval α) (eval_dyPoly_ne_zero_of_not_mem hα)
  simp_rw [eval_dySelective_at_z P d D xStar hD A hα]
  conv_rhs => rw [PMF.bind_comm]
  relabel_uniform ← Equiv.mulRight fUnit with μ
  simp only [Equiv.coe_mulRight, Units.val_mul, Units.val_mk0, fUnit]
  let a : ZMod (P.G₀.order d) := (μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.val).eval 0
  have ha_ne : a ≠ 0 := mul_ne_zero μ.ne_zero (eval_dyPoly_zero_ne_zero D xStar.val)
  let b : ZMod (P.G₀.order d) := (μ : ZMod (P.G₀.order d)) * (dyChallengeQuot D xStar.val).eval α
  let aff : ZMod (P.G₀.order d) ≃ P.GT.Carrier d :=
    ((Equiv.mulLeft₀ a ha_ne).trans (Equiv.addLeft b)).trans
      (Equiv.ofBijective _ (P.GT.toFamily.smul_generator_bijective d))
  relabel_uniform ← aff with δ
  simp only [aff, Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.mulLeft₀_apply,
    Equiv.coe_addLeft]
  have hsc : b + a * δ = (μ : ZMod (P.G₀.order d)) *
      ((dyChallengeQuot D xStar.val).eval α + (dyPoly D xStar.val).eval 0 * δ) := by
    simp only [a, b]
    ring
  rw [hsc]

private theorem selectiveGame_dyVRFOn_shift (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.GT.Carrier d)] (D : Finset (ZMod (P.G₀.order d))) (xStar : D) (isRandom : Bool)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    (dyVRFOn P d D).selectiveGame isRandom xStar A =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun r =>
          let g₀' := (r : ZMod (P.G₀.order d)) • P.G₀.generator d
          let pk' : DYPublicKey P d := ⟨g₀', (α - xStar.val) • P.G₁.generator d⟩
          let sk' : DYSecretKey P d := ⟨g₀', α - xStar.val⟩
          (if isRandom then PMF.uniformOfFintype (P.GT.Carrier d)
            else PMF.pure ((dyVRFOn P d D).eval sk' xStar).1).bind fun yStar =>
            ProbComp.eval (VRF.runWithout xStar
              (fun x => pure ((dyVRFOn P d D).eval sk' x.val)) (A pk' yStar)) := by
  cases isRandom <;> (
    simp only [VRF.selectiveGame, VRF.selectiveExperiment, dyVRFOn, dyVRF, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    rw [PMF.bind_comm]
    exact (PMF.uniformOfFintype_bind_equiv (Equiv.subRight xStar.val) _).symm)

private theorem advantage_dySelective_qDBDHI_le (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.GT.Carrier d)] {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (xStar : D)
    (hD : D.card ≤ Q + 1) (isRandom : Bool)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    Game.advantage
        ((dyVRFOn P d D).selectiveGame isRandom xStar A)
        (if isRandom then
          P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
            (dySelectiveToQDBDHI P d D xStar A) 0
        else
          P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
            (dySelectiveToQDBDHI P d D xStar A) 0) ≤
      (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) := by
  let bad : Finset (ZMod (P.G₀.order d)) := D.image (fun x => xStar.val - x)
  have hcard : (bad.card : ℝ≥0) / (Fintype.card (ZMod (P.G₀.order d)) : ℝ≥0) ≤
      (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) := by
    rw [ZMod.card]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (Nat.cast_nonneg _)
  rw [selectiveGame_dyVRFOn_shift]
  cases isRandom with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, qDbdhiRealGame,
      PMF.monad_bind_eq_bind]
    exact (Game.advantage_bind_uniformOfFintype_of_notMem_le bad _ _ fun α hα =>
      eval_dySelectiveReal_eq_qDBDHIReal_at P d D xStar hD A hα).trans hcard
  | true =>
    simp only [↓reduceIte, qDbdhiRandomGame, PMF.monad_bind_eq_bind, PMF.pure_bind]
    exact (Game.advantage_bind_uniformOfFintype_of_notMem_le bad _ _ fun α hα =>
      eval_dySelectiveRand_eq_qDBDHIRand_at P d D xStar hD A hα).trans hcard

private theorem advantage_dySelective_μLaw_le (P : PairingGroupFamily) (d : P.G₀.Desc) {Q : ℕ}
    (D : Finset (ZMod (P.G₀.order d))) (xStar : D) (isRandom : Bool)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d))
    (μLaw : ProbComp (ZMod (P.G₀.order d))ˣ) {δ : ℝ≥0}
    (hμ : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ) (ProbComp.eval μLaw) δ) (n : ℕ) :
    Game.advantage
        (if isRandom then
          P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
            (dySelectiveToQDBDHI P d D xStar A) 0
        else
          P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
            (dySelectiveToQDBDHI P d D xStar A) 0)
        (if isRandom then
          P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
            (dySelectiveToQDBDHI P d D xStar A μLaw) n
        else
          P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
            (dySelectiveToQDBDHI P d D xStar A μLaw) n) ≤ δ := by
  cases isRandom with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, qDbdhiRealGame, PMF.monad_bind_eq_bind,
      PMF.pure_bind]
    refine Game.advantage_bind_le_nnreal _ _ _ fun α => ?_
    simp only [dySelectiveToQDBDHI, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_uniform]
    exact Game.advantage_bind_le_of_closeTo hμ _
  | true =>
    simp only [↓reduceIte, qDbdhiRandomGame, PMF.monad_bind_eq_bind, PMF.pure_bind]
    peel_binds α β
    simp only [dySelectiveToQDBDHI, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_uniform]
    exact Game.advantage_bind_le_of_closeTo hμ _

/-- Single-world per-group statistical hop linking `(dyVRFOn P d D).selectiveGame isRandom xStar A`
to `dySelectiveToQDBDHI P d D xStar A μLaw` for any unit sampler `μLaw` within `CloseTo` distance
`δ` of uniform units on `(ZMod (P.G₀.order d))ˣ` (library infrastructure consumed by
`TwoStageSecurity`). -/
theorem advantage_dySelective_qDBDHI_le_of_μLaw (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.GT.Carrier d)] {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (xStar : D)
    (hD : D.card ≤ Q + 1) (isRandom : Bool)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d))
    (μLaw : ProbComp (ZMod (P.G₀.order d))ˣ) {δ : ℝ≥0}
    (hμ : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ) (ProbComp.eval μLaw) δ) (n : ℕ) :
    Game.advantage
        ((dyVRFOn P d D).selectiveGame isRandom xStar A)
        (if isRandom then
          P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
            (dySelectiveToQDBDHI P d D xStar A μLaw) n
        else
          P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
            (dySelectiveToQDBDHI P d D xStar A μLaw) n) ≤
      (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) + δ :=
  (Game.advantage_triangle _ _ _).trans <|
    add_le_add (advantage_dySelective_qDBDHI_le P d D xStar hD isRandom A)
      (advantage_dySelective_μLaw_le P d D xStar isRandom A μLaw hμ n)

/-- **Fixed-group typed selective advantage bound for Dodis–Yampolskiy VRF against asymmetric
`Q`-DBDHI** (after [DodisYampolskiy2005]): a concrete per-group typed inequality whose certified
word-level counterpart and asymptotic `QDBDHI` theorem live in
`CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.TwoStageSecurity`. For any finite domain
`D` with `|D| ≤ Q + 1`, target `x* ∈ D`, and selective distinguisher `A`,
`selectiveAdvantage ≤ qDbdhiAdvantage + 2 * |D| / q`. -/
theorem selectiveAdvantage_dyVRFOn_le_qDbdhi (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.GT.Carrier d)] {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (xStar : D)
    (hD : D.card ≤ Q + 1)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    (dyVRFOn P d D).selectiveAdvantage xStar A ≤
      Game.advantage
        (P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
          (dySelectiveToQDBDHI P d D xStar A) 0)
        (P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
          (dySelectiveToQDBDHI P d D xStar A) 0) +
        2 * (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) := by
  have h1 := advantage_dySelective_qDBDHI_le P d D xStar hD false A
  have h2 := advantage_dySelective_qDBDHI_le P d D xStar hD true A
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  simp only [↓reduceIte] at h2
  exact (Game.advantage_four_hop_le h1 h2).trans_eq (by ring)

/-- Single-world per-group statistical hop linking the uniform-target average selective game of
`VRF.adaptiveToSelective xStar A` to `dyAdaptiveToQDBDHI P d D hDne A μLaw` for any unit sampler
`μLaw` within `CloseTo` distance `δ` of uniform units on `(ZMod (P.G₀.order d))ˣ` (library
infrastructure consumed by `TwoStageSecurity`). -/
theorem advantage_dyAdaptive_avgSelective_qDBDHI_le_of_μLaw (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.GT.Carrier d)] {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (hDne : D.Nonempty)
    (hD : D.card ≤ Q + 1) (isRandom : Bool)
    (A : VRF.AdaptiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d))
    (μLaw : ProbComp (ZMod (P.G₀.order d))ˣ) {δ : ℝ≥0}
    (hμ : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ) (ProbComp.eval μLaw) δ) (n : ℕ) :
    letI : Nonempty D := Finset.nonempty_coe_sort.mpr hDne
    Game.advantage
        ((PMF.uniformOfFintype D).bind fun xStar =>
          (dyVRFOn P d D).selectiveGame isRandom xStar (VRF.adaptiveToSelective xStar A))
        (if isRandom then
          P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
            (dyAdaptiveToQDBDHI P d D hDne A μLaw) n
        else
          P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
            (dyAdaptiveToQDBDHI P d D hDne A μLaw) n) ≤
      (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) + δ := by
  let _ : Nonempty D := Finset.nonempty_coe_sort.mpr hDne
  have hcomm :
      (if isRandom then
        P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
          (dyAdaptiveToQDBDHI P d D hDne A μLaw) n
      else
        P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
          (dyAdaptiveToQDBDHI P d D hDne A μLaw) n) =
      (PMF.uniformOfFintype D).bind fun xStar =>
        if isRandom then
          P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
            (dySelectiveToQDBDHI P d D xStar (VRF.adaptiveToSelective xStar A) μLaw) n
        else
          P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
            (dySelectiveToQDBDHI P d D xStar (VRF.adaptiveToSelective xStar A) μLaw) n := by
    cases isRandom <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, qDbdhiRealGame, qDbdhiRandomGame,
        dyAdaptiveToQDBDHI, PMF.monad_bind_eq_bind, PMF.pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      pmf_swap)
  rw [hcomm]
  exact Game.advantage_bind_le_nnreal (PMF.uniformOfFintype D) _ _ fun xStar =>
    advantage_dySelective_qDBDHI_le_of_μLaw P d D xStar hD isRandom
      (VRF.adaptiveToSelective xStar A) μLaw hμ n

/-- **Fixed-group typed two-stage adaptive advantage bound for Dodis–Yampolskiy VRF against
asymmetric `Q`-DBDHI** (after [DodisYampolskiy2005]): a concrete per-group typed inequality whose
certified word-level counterpart and asymptotic `QDBDHI` theorem live in
`CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.TwoStageSecurity`. Covers full two-stage
adaptive distinguishers making both pre- and post-challenge evaluation oracle queries, with
factor-`|D|` loss on any nonempty `D` with `|D| ≤ Q + 1`. -/
theorem adaptiveAdvantage_dyVRFOn_le_qDbdhi (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.GT.Carrier d)] {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (hDne : D.Nonempty)
    (hD : D.card ≤ Q + 1)
    (A : VRF.AdaptiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    (dyVRFOn P d D).adaptiveAdvantage A ≤
      (D.card : ℝ≥0) *
        (Game.advantage
          (P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
            (dyAdaptiveToQDBDHI P d D hDne A) 0)
          (P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
            (dyAdaptiveToQDBDHI P d D hDne A) 0) +
          2 * (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0)) := by
  let _ : Nonempty D := Finset.nonempty_coe_sort.mpr hDne
  have hrefl : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ)
      (ProbComp.eval (ProbComp.uniform (ZMod (P.G₀.order d))ˣ)) (0 : ℝ≥0) := by
    simpa only [ProbComp.eval_uniform, ENNReal.coe_zero] using CloseTo.refl _
  have h1 := advantage_dyAdaptive_avgSelective_qDBDHI_le_of_μLaw P d D hDne hD false A
    (ProbComp.uniform (ZMod (P.G₀.order d))ˣ) hrefl 0
  have h2 := advantage_dyAdaptive_avgSelective_qDBDHI_le_of_μLaw P d D hDne hD true A
    (ProbComp.uniform (ZMod (P.G₀.order d))ˣ) hrefl 0
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h1
  simp only [↓reduceIte, add_zero] at h2
  rw [VRF.adaptiveAdvantage_eq_card_mul_avg_selective, Fintype.card_coe]
  exact mul_le_mul_of_nonneg_left ((Game.advantage_four_hop_le h1 h2).trans_eq (by ring))
    (Nat.cast_nonneg _)

end DYSecurity

end Cslib.Crypto.DodisYampolskiyVRF
