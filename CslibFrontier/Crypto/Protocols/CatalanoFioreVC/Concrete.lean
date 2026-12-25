/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.RSAUnitInversion.Concrete
public import CslibFrontier.Crypto.Computational.StrongRSA.Concrete
public import CslibFrontier.Crypto.Protocols.CatalanoFioreVC.RSA
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Concrete finite-control position-binding bounds and refutations for Catalano–Fiore VC

Packages `CslibFrontier/Crypto/Protocols/CatalanoFioreVC/RSA.lean` (`#4088`, `#5285`) with
finite-control (`ControlTime.ControlProfile`) concrete position-binding reductions to both standard
RSA (`WithinRSAInversionControl`) and Strong RSA (`WithinStrongRSAControl`), exact non-vacuous
`< 1` operating-regime thresholds, asymptotic `PositionBinding` recovery, and sharp parameter/known-
order refutations:

* **Finite-control standard-RSA transfers (`rsaUnitInversionGame`, `rsaInversionGame`):**
  `exists_withinRSAInversionControl_positionBindingToRSA` lifts every
  `WithinPositionBindingControl n B A` adversary through `positionBindingToRSA primes A` with
  `ControlTime.keepPrepPostControlProfile` overheads (and composes with
  `exists_withinRSAInversionControl_unitRSAToRSA` for
  `unitRSAToRSA (positionBindingToRSA primes A)`), giving the `Game.SuccWithin` transfers
  `succWithin_positionBindingGame_of_rsaUnitControlWithin` and
  `succWithin_positionBindingGame_of_rsaControlWithin` (overheads hoisted ahead of `gen` and
  `εRSA`, with `(primes n).length` factor), the per-PPT-adversary existential-profile corollaries
  (`succProbability_positionBindingGame_le_of_rsaUnitControlWithin`,
  `succProbability_positionBindingGame_le_of_rsaControlWithin`, with `B` hoisted ahead of `gen`
  and `εRSA` and linked via `WithinRSAInversionControl`), asymptotic recovery
  (`positionBinding_of_rsaUnitControlWithin`, `positionBinding_of_rsaControlWithin`), and the exact
  `< 1` threshold `rsaVCConcreteError_lt_one_iff`.
* **Tight finite-control Strong-RSA transfers (`strongRSAGame`):**
  `exists_withinStrongRSAControl_positionBindingToStrongRSA` lifts `WithinPositionBindingControl`
  through `positionBindingToStrongRSA primes A`, yielding the lossless factor-`1` concrete
  `Game.SuccWithin` transfer `succWithin_positionBindingGame_of_strongRSAControlWithin` (overheads
  hoisted ahead of `setup` and `εSRSA`), the per-PPT-adversary existential-profile corollary
  `succProbability_positionBindingGame_le_of_strongRSAControlWithin` (with `B` hoisted ahead of
  `setup` and `εSRSA` and linked via `WithinStrongRSAControl`), and asymptotic recovery
  `positionBinding_of_strongRSAControlWithin` (via `Cslib.Crypto.strongRSA_of_controlWithin` in
  `CslibFrontier/Crypto/Computational/StrongRSA/Concrete.lean`).
* **Known-order `= 1` break and blind `1`-guess `φ(N)⁻¹` floor:**
  `succProbability_positionBindingGame_knownOrderEquivocator_ge` and
  `succProbability_positionBindingGame_knownOrderEquivocator_eq_one` lift `knownOrderEquivocator`
  to per-parameter `≥ (setup n p₀)` and `= 1` success probabilities and finite-control refutation
  `not_positionBindingControlWithin_of_knownOrder`. Without knowing the order,
  `trivialOneEquivocator` (`⟨1 % N, 0, 0, 1, 1 % N, 1 % N⟩`) hits every `rsaVCSetup` whenever the
  random unit base `a = 1`, giving the universal `(M : ℝ≥0)⁻¹` concrete refutation
  `not_positionBindingControlWithin_of_totient_le` and asymptotic refutation
  `not_positionBinding_of_nonnegl_totient_inv`.
* **Exponent-range `≤ 1` degeneracy boundary:**
  `succProbability_positionBindingGame_eq_zero_of_exponents_le_one` shows `positionBindingGame` has
  exact success probability `0` for every adversary whenever every exponent in `primes n` is `≤ 1`
  (including `primes n = []`).

## Main definitions

* `Cslib.Crypto.Protocols.CatalanoFioreVC.WithinPositionBindingControl`: finite-control
  `ControlProfile` admissibility predicate for position-binding adversaries.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.trivialOneEquivocator`: uniform strict-PPT `O(1)`
  equivocator succeeding whenever `a = 1` (equivalent to `a ≡ 1 [MOD N]` for `a < N`, `1 < N`)
  and `1 < (primes n)[0]`.

## Main results

* `CatalanoFioreVC.exists_withinRSAInversionControl_positionBindingToRSA`,
  `CatalanoFioreVC.succWithin_positionBindingGame_of_rsaUnitControlWithin`,
  `CatalanoFioreVC.succWithin_positionBindingGame_of_rsaControlWithin`,
  `CatalanoFioreVC.succProbability_positionBindingGame_le_of_rsaUnitControlWithin`,
  `CatalanoFioreVC.succProbability_positionBindingGame_le_of_rsaControlWithin`,
  `CatalanoFioreVC.positionBinding_of_rsaUnitControlWithin`,
  `CatalanoFioreVC.positionBinding_of_rsaControlWithin`,
  `CatalanoFioreVC.rsaVCConcreteError_lt_one_iff`.
* `CatalanoFioreVC.exists_withinStrongRSAControl_positionBindingToStrongRSA`,
  `CatalanoFioreVC.succWithin_positionBindingGame_of_strongRSAControlWithin`,
  `CatalanoFioreVC.succProbability_positionBindingGame_le_of_strongRSAControlWithin`,
  `CatalanoFioreVC.positionBinding_of_strongRSAControlWithin`.
* `CatalanoFioreVC.succProbability_positionBindingGame_knownOrderEquivocator_ge`,
  `CatalanoFioreVC.succProbability_positionBindingGame_knownOrderEquivocator_eq_one`,
  `CatalanoFioreVC.not_positionBindingControlWithin_of_knownOrder`.
* `CatalanoFioreVC.isPPT_trivialOneEquivocator`,
  `CatalanoFioreVC.succProbability_positionBindingGame_trivialOne_ge`,
  `CatalanoFioreVC.succProbability_positionBindingGame_trivialOne_ge_of_totient_le`,
  `CatalanoFioreVC.not_positionBindingControlWithin_of_totient_le`,
  `CatalanoFioreVC.not_positionBinding_of_nonnegl_totient_inv`.
* `CatalanoFioreVC.succProbability_positionBindingGame_eq_zero_of_exponents_le_one`.

## References

* D. Catalano and D. Fiore, *Vector Commitments and Their Applications*, PKC 2013.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §10.3, §10.6.2, and §10.9.
-/

public section

namespace Cslib.Crypto.Protocols.CatalanoFioreVC

open Cslib.Crypto Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Finite-control predicates and standard-RSA concrete bounds -/

/-- A `PositionBindingAdversary` runs within finite-control profile `B` on `(encUnary,
encPublicParams)` -> `encEquivocation`. -/
abbrev WithinPositionBindingControl (n : ℕ) (B : ControlProfile)
    (A : PositionBindingAdversary) : Prop :=
  WithinControlProfile (encProd encUnary encPublicParams) encEquivocation n B fun p => A p.1 p.2

/-- **Adversary-independent finite-control lift for `positionBindingToRSA`:** whenever `primes` is
computable in polynomial time, universal `keepPrepPostControlProfile` overheads lift every
`WithinPositionBindingControl` adversary to a `WithinRSAInversionControl` inverter. -/
theorem exists_withinRSAInversionControl_positionBindingToRSA {primes : ℕ → List ℕ}
    (hprimes : ComputableInPolyTime primes encUnary (encList encNat)) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : PositionBindingAdversary),
        WithinPositionBindingControl n B A →
        WithinRSAInversionControl n (keepPrepPostControlProfile kGlue sGlue c d B)
          (positionBindingToRSA primes A) := by
  let prep : RSAInput → ℕ × PublicParams := fun x =>
    (x.secParam, derivePublicParams x.publicKey.N x.challenge (primes x.secParam))
  let post : RSAInput × Equivocation → ℕ := fun z =>
    extractRootMod z.1.publicKey.N z.1.challenge (primes z.1.secParam)
      z.2.pos z.2.msg₁ z.2.msg₂ z.2.open₁ z.2.open₂
  have hpRSA : ComputableInPolyTime (fun x : RSAInput => primes x.secParam)
      encRSAInput (encList encNat) := hprimes.comp (by fun_prop)
  have hprep : ComputableInPolyTime prep encRSAInput (encProd encUnary encPublicParams) :=
    (by fun_prop : ComputableInPolyTime (fun x : RSAInput => x.secParam) encRSAInput encUnary).prod
      (computableInPolyTime_derivePublicParams (by fun_prop) (by fun_prop) hpRSA)
  have hpPost : ComputableInPolyTime (fun z : RSAInput × Equivocation => primes z.1.secParam)
      (encProd encRSAInput encEquivocation) (encList encNat) := hprimes.comp (by fun_prop)
  have hpost : ComputableInPolyTime post (encProd encRSAInput encEquivocation) encNat :=
    computableInPolyTime_extractRootMod (by fun_prop) (by fun_prop) hpPost
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hpp⟩ :=
    exists_withinControlProfile_keepPrepPost (ComputableInPolyTime.id' (encIn := encRSAInput))
      hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  refine (hpp n B (fun p => A p.1 p.2) hA).congr fun x => ?_
  simp only [positionBindingToRSA, post, prep, ProbComp.eval_map, Functor.map_map,
    ProbComp.eval_bind, ProbComp.eval_pure]
  exact (PMF.bind_pure_comp _ _).symm

/-- **Concrete `Game.SuccWithin` position-binding bound from `rsaUnitInversionGame`:** there exist
reduction overheads `(kGlue, sGlue, c, d)` (`1 ≤ c ∧ 1 ≤ d`) depending only on `primes` (hoisted
ahead of `gen` and `εRSA`) such that whenever `primes n` yields distinct primes coprime to
`desc.totient`, every `WithinRSAInversionControl` bound `εRSA` on `rsaUnitInversionGame` lifts to
`WithinPositionBindingControl` with factor `(primes n).length` and `keepPrepPostControlProfile`
overheads. -/
theorem succWithin_positionBindingGame_of_rsaUnitControlWithin
    {primes : ℕ → List ℕ} (hprimes_pt : ComputableInPolyTime primes encUnary (encList encNat)) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (gen : RSAGen) {εRSA : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (rsaUnitInversionGame (rsaGenWithExponents gen primes))
          WithinRSAInversionControl εRSA →
        (∀ n, (primes n).Nodup) → (∀ n, ∀ e ∈ primes n, e.Prime) →
        (∀ n, ∀ desc ∈ (gen n).support, ∀ e ∈ primes n, Nat.Coprime e desc.totient) →
        Game.SuccWithin (positionBindingGame (rsaVCSetup gen primes))
          WithinPositionBindingControl fun n B =>
            ((primes n).length : ℝ≥0) * εRSA n (keepPrepPostControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ :=
    exists_withinRSAInversionControl_positionBindingToRSA hprimes_pt
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun gen εRSA hRSA hnd hprimes hcop n B A hA => ?_⟩
  exact (succProbability_positionBindingGame_le_rsaUnitInversionGame gen primes A n (hnd n)
    (hprimes n) (hcop n)).trans (mul_le_mul_of_nonneg_left
      (hRSA n (keepPrepPostControlProfile kGlue sGlue c d B) (positionBindingToRSA primes A)
        (hlift n B A hA)) zero_le)

/-- **Concrete `Game.SuccWithin` position-binding bound from `rsaInversionGame`:** there exist
nested reduction overheads `(k₁, s₁, c₁, d₁)` and `(k₂, s₂, c₂, d₂)`
(`1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂`) depending only on `primes` (hoisted ahead of `gen` and
`εRSA`) such that whenever `primes n` yields distinct primes coprime to `desc.totient`, every
`WithinRSAInversionControl` bound `εRSA` on `rsaInversionGame` lifts to
`WithinPositionBindingControl` with factor `(primes n).length` and composed
`keepPrepPostControlProfile` overheads. -/
theorem succWithin_positionBindingGame_of_rsaControlWithin
    {primes : ℕ → List ℕ} (hprimes_pt : ComputableInPolyTime primes encUnary (encList encNat)) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (gen : RSAGen) {εRSA : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (rsaInversionGame (rsaGenWithExponents gen primes))
          WithinRSAInversionControl εRSA →
        (∀ n, (primes n).Nodup) → (∀ n, ∀ e ∈ primes n, e.Prime) →
        (∀ n, ∀ desc ∈ (gen n).support, ∀ e ∈ primes n, Nat.Coprime e desc.totient) →
        Game.SuccWithin (positionBindingGame (rsaVCSetup gen primes))
          WithinPositionBindingControl fun n B =>
            ((primes n).length : ℝ≥0) *
              εRSA n (keepPrepPostControlProfile k₂ s₂ c₂ d₂
                (keepPrepPostControlProfile k₁ s₁ c₁ d₁ B)) := by
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hlift₁⟩ :=
    exists_withinRSAInversionControl_positionBindingToRSA hprimes_pt
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hlift₂⟩ := exists_withinRSAInversionControl_unitRSAToRSA
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂,
    fun gen εRSA hRSA hnd hprimes hcop n B A hA => ?_⟩
  exact (succProbability_positionBindingGame_le_rsaInversionGame gen primes A n (hnd n)
    (hprimes n) (hcop n)).trans (mul_le_mul_of_nonneg_left
      (hRSA n _ (unitRSAToRSA (positionBindingToRSA primes A)) (hlift₂ n _ _ (hlift₁ n B A hA)))
      zero_le)

/-- **Per-PPT-adversary existential-profile corollary from `rsaUnitInversionGame`
(`rsaGenWithExponents`):** for any polytime `primes` and uniform strict-PPT
`PositionBindingAdversary` `A`, there exists a single polynomially bounded `ControlProfile` `B`
certifying `WithinRSAInversionControl` for `positionBindingToRSA primes A` everywhere (fixed
ahead of `gen` and `εRSA`), giving the bound `((primes n).length : ℝ≥0) * εRSA n B` on
`positionBindingGame` at every `n` satisfying distinctness, primality, and totient coprimality.
For the adversary-independent finite-control transfer, see
`succWithin_positionBindingGame_of_rsaUnitControlWithin`. -/
theorem succProbability_positionBindingGame_le_of_rsaUnitControlWithin
    {primes : ℕ → List ℕ} (hprimes_pt : ComputableInPolyTime primes encUnary (encList encNat))
    {A : PositionBindingAdversary} (hA : A.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ n, WithinRSAInversionControl n B (positionBindingToRSA primes A)) ∧
      ∀ (gen : RSAGen) {εRSA : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (rsaUnitInversionGame (rsaGenWithExponents gen primes))
          WithinRSAInversionControl εRSA →
        ∀ n : ℕ, (primes n).Nodup → (∀ e ∈ primes n, e.Prime) →
          (∀ desc ∈ (gen n).support, ∀ e ∈ primes n, Nat.Coprime e desc.totient) →
          Game.succProbability (positionBindingGame (rsaVCSetup gen primes) A n) ≤
            ((primes n).length : ℝ≥0) * εRSA n B := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_positionBindingToRSA hprimes_pt hA)
  refine ⟨B, hB, hw, fun gen εRSA hRSA n hnd hpr hcop => ?_⟩
  exact (succProbability_positionBindingGame_le_rsaUnitInversionGame gen primes A n hnd hpr
    hcop).trans (mul_le_mul_of_nonneg_left
      (hRSA n B (positionBindingToRSA primes A) (hw n)) zero_le)

/-- **Per-PPT-adversary existential-profile corollary from `rsaInversionGame`
(`rsaGenWithExponents`):** for any polytime `primes` and uniform strict-PPT
`PositionBindingAdversary` `A`, there exists a single polynomially bounded `ControlProfile` `B`
certifying `WithinRSAInversionControl` for `unitRSAToRSA (positionBindingToRSA primes A)`
everywhere (fixed ahead of `gen` and `εRSA`), giving the bound
`((primes n).length : ℝ≥0) * εRSA n B` on `positionBindingGame` at every `n` satisfying
distinctness, primality, and totient coprimality. For the adversary-independent finite-control
transfer, see `succWithin_positionBindingGame_of_rsaControlWithin`. -/
theorem succProbability_positionBindingGame_le_of_rsaControlWithin
    {primes : ℕ → List ℕ} (hprimes_pt : ComputableInPolyTime primes encUnary (encList encNat))
    {A : PositionBindingAdversary} (hA : A.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ n, WithinRSAInversionControl n B (unitRSAToRSA (positionBindingToRSA primes A))) ∧
      ∀ (gen : RSAGen) {εRSA : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (rsaInversionGame (rsaGenWithExponents gen primes))
          WithinRSAInversionControl εRSA →
        ∀ n : ℕ, (primes n).Nodup → (∀ e ∈ primes n, e.Prime) →
          (∀ desc ∈ (gen n).support, ∀ e ∈ primes n, Nat.Coprime e desc.totient) →
          Game.succProbability (positionBindingGame (rsaVCSetup gen primes) A n) ≤
            ((primes n).length : ℝ≥0) * εRSA n B := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn
      (isPPT_unitRSAToRSA (isPPT_positionBindingToRSA hprimes_pt hA))
  refine ⟨B, hB, hw, fun gen εRSA hRSA n hnd hpr hcop => ?_⟩
  exact (succProbability_positionBindingGame_le_rsaInversionGame gen primes A n hnd hpr
    hcop).trans (mul_le_mul_of_nonneg_left
      (hRSA n B (unitRSAToRSA (positionBindingToRSA primes A)) (hw n)) zero_le)

/-- Recover asymptotic `PositionBinding` from negligible finite-control `WithinRSAInversionControl`
bounds on `rsaUnitInversionGame (rsaGenWithExponents gen primes)`. -/
theorem positionBinding_of_rsaUnitControlWithin {gen : RSAGen} {primes : ℕ → List ℕ}
    {εRSA : ℕ → ControlProfile → ℝ≥0}
    (hRSA :
      Game.SuccWithin (rsaUnitInversionGame (rsaGenWithExponents gen primes))
        WithinRSAInversionControl εRSA)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εRSA n B)
    (hprimes_pt : ComputableInPolyTime primes encUnary (encList encNat))
    (hvalid : ∀ᶠ n in Filter.atTop,
      (primes n).Nodup ∧ (∀ e ∈ primes n, e.Prime) ∧
        (∀ desc ∈ (gen n).support, ∀ e ∈ primes n, Nat.Coprime e desc.totient)) :
    PositionBinding (rsaVCSetup gen primes) :=
  positionBinding_of_rsaUnitOneWay (rsaUnitOneWay_of_controlWithin hRSA hneg) hprimes_pt hvalid

/-- Recover asymptotic `PositionBinding` from negligible finite-control `WithinRSAInversionControl`
bounds on `rsaInversionGame (rsaGenWithExponents gen primes)`. -/
theorem positionBinding_of_rsaControlWithin {gen : RSAGen} {primes : ℕ → List ℕ}
    {εRSA : ℕ → ControlProfile → ℝ≥0}
    (hRSA :
      Game.SuccWithin (rsaInversionGame (rsaGenWithExponents gen primes))
        WithinRSAInversionControl εRSA)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εRSA n B)
    (hprimes_pt : ComputableInPolyTime primes encUnary (encList encNat))
    (hvalid : ∀ᶠ n in Filter.atTop,
      (primes n).Nodup ∧ (∀ e ∈ primes n, e.Prime) ∧
        (∀ desc ∈ (gen n).support, ∀ e ∈ primes n, Nat.Coprime e desc.totient)) :
    PositionBinding (rsaVCSetup gen primes) :=
  positionBinding_of_rsaOneWay (rsaOneWay_of_controlWithin hRSA hneg) hprimes_pt hvalid

/-- Exact `< 1` non-vacuity regime for the `k`-prime standard-RSA concrete bound `(k : ℝ≥0) * ε`:
non-vacuous iff `k = 0` or `ε < (k : ℝ≥0)⁻¹`. -/
theorem rsaVCConcreteError_lt_one_iff (k : ℕ) (ε : ℝ≥0) :
    (k : ℝ≥0) * ε < 1 ↔ k = 0 ∨ ε < (k : ℝ≥0)⁻¹ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hkpos : (0 : ℝ≥0) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [← lt_div_iff₀' hkpos, one_div]
    simp [hk]

/-! ### Tight finite-control Strong-RSA transfers and recovery -/

/-- **Adversary-independent finite-control lift for `positionBindingToStrongRSA`:** universal
`keepPrepPostControlProfile` overheads lift every `WithinPositionBindingControl` adversary to a
`WithinStrongRSAControl` adversary whenever `primes` is computable in polynomial time. -/
theorem exists_withinStrongRSAControl_positionBindingToStrongRSA {primes : ℕ → List ℕ}
    (hprimes : ComputableInPolyTime primes encUnary (encList encNat)) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : PositionBindingAdversary),
        WithinPositionBindingControl n B A →
        WithinStrongRSAControl n (keepPrepPostControlProfile kGlue sGlue c d B)
          (positionBindingToStrongRSA primes A) := by
  let prep : ℕ × GUOParams → ℕ × PublicParams := fun x =>
    (x.1, derivePublicParams x.2.modulus x.2.base (primes x.1))
  let post : (ℕ × GUOParams) × Equivocation → ℕ × ℕ := fun z =>
    (extractRootMod z.1.2.modulus z.1.2.base (primes z.1.1)
      z.2.pos z.2.msg₁ z.2.msg₂ z.2.open₁ z.2.open₂, (primes z.1.1).getD z.2.pos 0)
  have hpPrep : ComputableInPolyTime (fun x : ℕ × GUOParams => primes x.1)
      (encProd encUnary encGUOParams) (encList encNat) := hprimes.comp (by fun_prop)
  have hprep : ComputableInPolyTime prep
      (encProd encUnary encGUOParams) (encProd encUnary encPublicParams) :=
    (by fun_prop : ComputableInPolyTime (fun x : ℕ × GUOParams => x.1)
      (encProd encUnary encGUOParams) encUnary).prod
      (computableInPolyTime_derivePublicParams (by fun_prop) (by fun_prop) hpPrep)
  have hpPost : ComputableInPolyTime (fun z : (ℕ × GUOParams) × Equivocation => primes z.1.1)
      (encProd (encProd encUnary encGUOParams) encEquivocation) (encList encNat) :=
    hprimes.comp (by fun_prop)
  have hpost : ComputableInPolyTime post
      (encProd (encProd encUnary encGUOParams) encEquivocation) (encProd encNat encNat) :=
    (computableInPolyTime_extractRootMod (by fun_prop) (by fun_prop) hpPost
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).prod
      (ComputableInPolyTime.listGetD_binary 0 hpPost (by fun_prop))
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hpp⟩ :=
    exists_withinControlProfile_keepPrepPost
      (ComputableInPolyTime.id' (encIn := encProd encUnary encGUOParams)) hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  refine (hpp n B (fun p => A p.1 p.2) hA).congr fun x => ?_
  simp only [positionBindingToStrongRSA, post, prep, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure]
  exact (PMF.bind_pure_comp _ _).symm

/-- **Lossless concrete `Game.SuccWithin` position-binding bound from `strongRSAGame`:** there
exist reduction overheads `(kGlue, sGlue, c, d)` (`1 ≤ c ∧ 1 ≤ d`) depending only on `primes`
(hoisted ahead of `setup` and `εSRSA`) preserving any Strong-RSA bound `εSRSA` without the
`(primes n).length` security loss. -/
theorem succWithin_positionBindingGame_of_strongRSAControlWithin
    {primes : ℕ → List ℕ} (hprimes_pt : ComputableInPolyTime primes encUnary (encList encNat)) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (setup : ℕ → PMF GUOParams) {εSRSA : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (strongRSAGame setup) WithinStrongRSAControl εSRSA →
        (∀ n, (primes n).Nodup) → (∀ n, ∀ e ∈ primes n, e.Prime) →
        Game.SuccWithin (positionBindingGame (guoVCSetup setup primes))
          WithinPositionBindingControl fun n B =>
            εSRSA n (keepPrepPostControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ :=
    exists_withinStrongRSAControl_positionBindingToStrongRSA hprimes_pt
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun setup εSRSA hSRSA hnd hprimes n B A hA => ?_⟩
  exact (succProbability_positionBindingGame_le_strongRSAGame setup primes A n (hnd n)
    (hprimes n)).trans (hSRSA n (keepPrepPostControlProfile kGlue sGlue c d B)
      (positionBindingToStrongRSA primes A) (hlift n B A hA))

/-- **Per-PPT-adversary lossless existential-profile corollary from `strongRSAGame`:** for any
polytime `primes` and uniform strict-PPT `PositionBindingAdversary` `A`, there exists a single
polynomially bounded `ControlProfile` `B` certifying `WithinStrongRSAControl` for
`positionBindingToStrongRSA primes A` everywhere (fixed ahead of `setup` and `εSRSA`), giving the
lossless bound `εSRSA n B` whenever `primes n` consists of distinct primes. For the
adversary-independent finite-control transfer, see
`succWithin_positionBindingGame_of_strongRSAControlWithin`. -/
theorem succProbability_positionBindingGame_le_of_strongRSAControlWithin
    {primes : ℕ → List ℕ} (hprimes_pt : ComputableInPolyTime primes encUnary (encList encNat))
    {A : PositionBindingAdversary} (hA : A.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ n, WithinStrongRSAControl n B (positionBindingToStrongRSA primes A)) ∧
      ∀ (setup : ℕ → PMF GUOParams) {εSRSA : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (strongRSAGame setup) WithinStrongRSAControl εSRSA →
        ∀ n : ℕ, (primes n).Nodup → (∀ e ∈ primes n, e.Prime) →
          Game.succProbability (positionBindingGame (guoVCSetup setup primes) A n) ≤
            εSRSA n B := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_positionBindingToStrongRSA hprimes_pt hA)
  refine ⟨B, hB, hw, fun setup εSRSA hSRSA n hnd hpr => ?_⟩
  exact (succProbability_positionBindingGame_le_strongRSAGame setup primes A n hnd hpr).trans
    (hSRSA n B (positionBindingToStrongRSA primes A) (hw n))

/-- Recover asymptotic `PositionBinding` from negligible finite-control `WithinStrongRSAControl`
bounds on `strongRSAGame`. -/
theorem positionBinding_of_strongRSAControlWithin {setup : ℕ → PMF GUOParams} {primes : ℕ → List ℕ}
    {εSRSA : ℕ → ControlProfile → ℝ≥0}
    (hSRSA : Game.SuccWithin (strongRSAGame setup) WithinStrongRSAControl εSRSA)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εSRSA n B)
    (hprimes_pt : ComputableInPolyTime primes encUnary (encList encNat))
    (hvalid : ∀ᶠ n in Filter.atTop, (primes n).Nodup ∧ ∀ e ∈ primes n, e.Prime) :
    PositionBinding (guoVCSetup setup primes) :=
  positionBinding_of_strongRSA (strongRSA_of_controlWithin hSRSA hneg) hprimes_pt hvalid

/-! ### Known-order `= 1` trapdoor refutation and blind `1`-guess `φ(N)⁻¹` floor -/

/-- For any single supported parameter `p₀ : GUOParams` whose base order divides `u n (derive...)`
coprime to `e₀`, `knownOrderEquivocator u` wins with probability at least `(setup n p₀).toNNReal`.
-/
theorem succProbability_positionBindingGame_knownOrderEquivocator_ge
    (setup : ℕ → PMF GUOParams) (primes : ℕ → List ℕ) (u : ℕ → PublicParams → ℕ)
    (n : ℕ) (p₀ : GUOParams) (hpos : 0 < (primes n).length) (he1 : 1 < (primes n)[0]'hpos)
    (hN : 0 < p₀.modulus)
    (hag : p₀.base ^ u n (derivePublicParams p₀.modulus p₀.base (primes n)) ≡ 1 [MOD p₀.modulus])
    (hcop :
      Nat.Coprime ((primes n)[0]'hpos) (u n (derivePublicParams p₀.modulus p₀.base (primes n)))) :
    (setup n p₀).toNNReal ≤
      Game.succProbability
        (positionBindingGame (guoVCSetup setup primes) (knownOrderEquivocator u) n) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [ENNReal.coe_toNNReal (_root_.PMF.apply_ne_top _ _)]
  dsimp only [positionBindingGame, Game.withSetup, guoVCSetup, knownOrderEquivocator]
  rw [PMF.bind_map]
  simp only [Function.comp_def, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.bind_apply, PMF.pure_apply]
  refine le_trans ?_ (le_tsum _ p₀)
  have hv := isValid_knownOrderEquivocator hN hpos he1 hag hcop
  simp only [derivePublicParams, eq_comm (a := true)]
  split_ifs with hif
  · simp
  · exact False.elim (hif (by simpa only [derivePublicParams, List.getD] using hv))

/-- Whenever `0 < (primes n).length`, `1 < (primes n)[0]`, and every supported `(N, a)` has
`0 < N`, `a ^ u ≡ 1 [MOD N]`, and `Nat.Coprime (primes n)[0] u`, `knownOrderEquivocator u` wins
`positionBindingGame` with exact probability `1`. -/
theorem succProbability_positionBindingGame_knownOrderEquivocator_eq_one
    (setup : ℕ → PMF GUOParams) (primes : ℕ → List ℕ) (u : ℕ → PublicParams → ℕ)
    (n : ℕ) (hpos : 0 < (primes n).length) (he1 : 1 < (primes n)[0]'hpos)
    (hsupp : ∀ p ∈ (setup n).support, 0 < p.modulus ∧
      p.base ^ u n (derivePublicParams p.modulus p.base (primes n)) ≡ 1 [MOD p.modulus] ∧
      Nat.Coprime ((primes n)[0]'hpos) (u n (derivePublicParams p.modulus p.base (primes n)))) :
    Game.succProbability
        (positionBindingGame (guoVCSetup setup primes) (knownOrderEquivocator u) n) = 1 := by
  have heq : positionBindingGame (guoVCSetup setup primes) (knownOrderEquivocator u) n =
      PMF.pure true := by
    dsimp only [positionBindingGame, guoVCSetup, Game.withSetup]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun pp hpp => ?_
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff ..).mp hpp
    obtain ⟨hN, hag, hcop⟩ := hsupp p hp
    rw [knownOrderEquivocator, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    exact congrArg PMF.pure (isValid_knownOrderEquivocator hN hpos he1 hag hcop)
  simp [Game.succProbability, heq]

/-- **Concrete known-order `WithinPositionBindingControl` refutation:** any polytime order-multiple
oracle `u` yields one polynomially bounded `ControlProfile` `B` witnessing
`WithinPositionBindingControl` everywhere, refuting every `Game.SuccWithin` bound strictly below
`(setup n p₀).toNNReal` whenever `(primes n)[0] > 1` is coprime to `u` on `p₀`. -/
theorem not_positionBindingControlWithin_of_knownOrder {u : ℕ → PublicParams → ℕ}
    (hu : ComputableInPolyTime (fun p : ℕ × PublicParams => u p.1 p.2)
      (encProd encUnary encPublicParams) encNat) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinPositionBindingControl m B (knownOrderEquivocator u)) ∧
      ∀ (setup : ℕ → PMF GUOParams) (primes : ℕ → List ℕ)
        {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ) (p₀ : GUOParams)
        (hpos : 0 < (primes n).length), 1 < (primes n)[0]'hpos → 0 < p₀.modulus →
        p₀.base ^ u n (derivePublicParams p₀.modulus p₀.base (primes n)) ≡ 1 [MOD p₀.modulus] →
        Nat.Coprime ((primes n)[0]'hpos) (u n (derivePublicParams p₀.modulus p₀.base (primes n))) →
        ε n B < (setup n p₀).toNNReal →
        ¬ Game.SuccWithin (positionBindingGame (guoVCSetup setup primes))
            WithinPositionBindingControl ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn (isPPT_knownOrderEquivocator hu)
  refine ⟨B, hB, hw, fun setup primes ε n p₀ hpos he1 hN hag hcop hε => ?_⟩
  refine Game.SuccWithin.not_of_lt n B _ (hw n) ?_
  exact lt_of_lt_of_le hε
    (succProbability_positionBindingGame_knownOrderEquivocator_ge setup primes u n p₀ hpos he1
      hN hag hcop)

/-- Blind constant `1`-base equivocator outputting `⟨1 % N, 0, 0, 1, 1 % N, 1 % N⟩`: succeeds
whenever the sampled base is `a = 1` (equivalent to `a ≡ 1 [MOD N]` for reduced `a < N` with
`1 < N`, as drawn in `rsaVCSetup`) and `1 < (primes n)[0]`, without knowing `φ(N)`. -/
@[expose] def trivialOneEquivocator : PositionBindingAdversary :=
  fun _ pp => pure ⟨1 % pp.modulus, 0, 0, 1, 1 % pp.modulus, 1 % pp.modulus⟩

/-- `trivialOneEquivocator` is uniformly strict PPT. -/
theorem isPPT_trivialOneEquivocator : trivialOneEquivocator.IsPPT := by
  realize_ppt [PositionBindingAdversary.IsPPT, trivialOneEquivocator]

private theorem isValid_trivialOneEquivocator {N : ℕ} (hN : 0 < N) {es : List ℕ}
    (hpos : 0 < es.length) (he1 : 1 < es[0]'hpos) :
    Equivocation.isValid (derivePublicParams N 1 es) ⟨1 % N, 0, 0, 1, 1 % N, 1 % N⟩ = true := by
  have h1c : Nat.Coprime 1 N := Nat.coprime_one_left N
  have hmod1 : Nat.Coprime (1 % N) N := (ZMod.coprime_mod_iff_coprime 1 N).mpr h1c
  have hv₀ : verifyMod (derivePublicParams N 1 es) (1 % N) (1 % N) 0 0 = true := by
    rw [verifyMod_eq_true_iff_verify hN h1c]
    refine ⟨hpos, hmod1, hmod1, le_rfl, ?_, Units.ext (by simp [ZMod.coe_unitOfCoprime])⟩
    dsimp only
    omega
  have hv₁ : verifyMod (derivePublicParams N 1 es) (1 % N) (1 % N) 0 1 = true := by
    rw [verifyMod_eq_true_iff_verify hN h1c]
    refine ⟨hpos, hmod1, hmod1, by omega, ?_, Units.ext ?_⟩
    · dsimp only
      omega
    · have hu1 : ZMod.unitOfCoprime 1 h1c = (1 : (ZMod N)ˣ) :=
        Units.ext (by simp [ZMod.coe_unitOfCoprime])
      simp [gen, hu1, ZMod.coe_unitOfCoprime]
  simp only [Equivocation.isValid, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨by omega, hv₀⟩, hv₁⟩

/-- Blind constant-guess `φ(N)⁻¹` floor for `rsaVCSetup`: whenever `1 < (primes n)[0]`,
`trivialOneEquivocator` succeeds with probability at least
`(∑' desc, gen n desc * (desc.totient : ℝ≥0∞)⁻¹).toNNReal`. -/
theorem succProbability_positionBindingGame_trivialOne_ge (gen : RSAGen) (primes : ℕ → List ℕ)
    (n : ℕ) (hpos : 0 < (primes n).length) (he1 : 1 < (primes n)[0]'hpos) :
    (∑' desc : RSADesc, gen n desc * (desc.totient : ℝ≥0∞)⁻¹).toNNReal ≤
      Game.succProbability
        (positionBindingGame (rsaVCSetup gen primes) trivialOneEquivocator n) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [ENNReal.coe_toNNReal (_root_.ne_top_of_le_ne_top ENNReal.one_ne_top
    (Probability.PMF.tsum_mul_le_of_forall_le (gen n) fun desc =>
      ENNReal.inv_le_one.mpr (by exact_mod_cast desc.totient_gt_one.le)))]
  dsimp only [positionBindingGame, Game.withSetup, rsaVCSetup, guoVCSetup, rsaGUOSetup,
    trivialOneEquivocator]
  rw [PMF.bind_map]
  simp only [Function.comp_def, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply]
  refine tsum_le_tsum fun desc => mul_le_mul_of_nonneg_left ?_ zero_le
  refine le_trans ?_ (le_tsum _ 1)
  have h1 : ((1 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val = 1 := by
    have : Fact (1 < desc.modulus) := ⟨desc.modulus_gt_one⟩
    simp [ZMod.val_one]
  have htot : desc.modulus.totient = (desc.p - 1) * (desc.q - 1) := by
    rw [RSADesc.modulus, Nat.totient_mul ((Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq),
      Nat.totient_prime desc.hp, Nat.totient_prime desc.hq]
  rw [h1]
  have hv := isValid_trivialOneEquivocator desc.modulus_pos hpos he1
  simp only [PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient, htot, RSADesc.totient,
    derivePublicParams, eq_comm (a := true)]
  split_ifs with hif
  · simp
  · exact False.elim (hif (by simpa only [derivePublicParams] using hv))

/-- Whenever every supported modulus in `(gen n).support` has `desc.totient ≤ M` and
`1 < (primes n)[0]`, `trivialOneEquivocator` succeeds with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem succProbability_positionBindingGame_trivialOne_ge_of_totient_le (gen : RSAGen)
    (primes : ℕ → List ℕ) (n M : ℕ) (hpos : 0 < (primes n).length) (he1 : 1 < (primes n)[0]'hpos)
    (hle : ∀ desc ∈ (gen n).support, desc.totient ≤ M) :
    (M : ℝ≥0)⁻¹ ≤
      Game.succProbability
        (positionBindingGame (rsaVCSetup gen primes) trivialOneEquivocator n) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  refine le_trans ?_ (succProbability_positionBindingGame_trivialOne_ge gen primes n hpos he1)
  rw [← ENNReal.coe_le_coe, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hM), ENNReal.coe_natCast,
    ENNReal.coe_toNNReal (_root_.ne_top_of_le_ne_top ENNReal.one_ne_top
      (Probability.PMF.tsum_mul_le_of_forall_le (gen n) fun desc =>
        ENNReal.inv_le_one.mpr (by exact_mod_cast desc.totient_gt_one.le)))]
  exact Probability.PMF.le_tsum_mul_of_support (gen n) fun desc hdesc =>
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hle desc hdesc))

/-- **Universal concrete `WithinPositionBindingControl` refutation:** there exists a single
polynomially bounded `ControlProfile` `B` (`trivialOneEquivocator`) refuting every `Game.SuccWithin`
bound strictly below `(M : ℝ≥0)⁻¹` whenever `desc.totient ≤ M` and `1 < (primes n)[0]`. -/
theorem not_positionBindingControlWithin_of_totient_le :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinPositionBindingControl m B trivialOneEquivocator) ∧
      ∀ (gen : RSAGen) (primes : ℕ → List ℕ) {ε : ℕ → ControlProfile → ℝ≥0} (n M : ℕ)
        (hpos : 0 < (primes n).length), 1 < (primes n)[0]'hpos →
        (∀ desc ∈ (gen n).support, desc.totient ≤ M) → ε n B < (M : ℝ≥0)⁻¹ →
        ¬ Game.SuccWithin (positionBindingGame (rsaVCSetup gen primes))
            WithinPositionBindingControl ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_trivialOneEquivocator
  refine ⟨B, hB, hw, fun gen primes ε n M hpos he1 hle hε => Game.SuccWithin.not_of_lt n B _
    (hw n) ?_⟩
  exact lt_of_lt_of_le hε
    (succProbability_positionBindingGame_trivialOne_ge_of_totient_le gen primes n M hpos he1 hle)

/-- **Asymptotic blind refutation:** if `1 < (primes n)[0]` and `desc.totient ≤ M n` eventually on
`(gen n).support` with non-negligible `(M n : ℝ≥0)⁻¹`, then `PositionBinding (rsaVCSetup gen
primes)` fails even without knowing the factorization or base order. -/
theorem not_positionBinding_of_nonnegl_totient_inv {gen : RSAGen} {primes : ℕ → List ℕ}
    {M : ℕ → ℕ}
    (hle : ∀ᶠ n in Filter.atTop, ∃ hpos : 0 < (primes n).length,
      1 < (primes n)[0]'hpos ∧ ∀ desc ∈ (gen n).support, desc.totient ≤ M n)
    (hnonnegl : ¬ Negligible fun n => (M n : ℝ≥0)⁻¹) :
    ¬ PositionBinding (rsaVCSetup gen primes) := by
  intro hpb
  refine hnonnegl (negligible_of_eventually_le (hpb trivialOneEquivocator
    isPPT_trivialOneEquivocator) ?_)
  filter_upwards [hle] with n ⟨hpos, he1, htot⟩
  exact succProbability_positionBindingGame_trivialOne_ge_of_totient_le gen primes n (M n)
    hpos he1 htot

/-! ### Exponent-range `≤ 1` degeneracy boundary -/

/-- Whenever every exponent in `primes n` is `≤ 1` (including `primes n = []`), no two distinct
messages can lie in `[0, e_i)`, so `positionBindingGame` succeeds with exact probability `0` for
every adversary. -/
theorem succProbability_positionBindingGame_eq_zero_of_exponents_le_one (setup : ℕ → PMF GUOParams)
    (primes : ℕ → List ℕ) (A : PositionBindingAdversary) (n : ℕ)
    (hle : ∀ e ∈ primes n, e ≤ 1) :
    Game.succProbability (positionBindingGame (guoVCSetup setup primes) A n) = 0 := by
  have hzero : positionBindingGame (guoVCSetup setup primes) A n = PMF.pure false := by
    dsimp only [positionBindingGame, guoVCSetup, Game.withSetup]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun pp hpp => ?_
    obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff ..).mp hpp
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun eqv _ => ?_
    by_cases hpos : eqv.pos < (primes n).length
    · have h1 := hle _ (List.getElem_mem hpos)
      refine congrArg PMF.pure (Bool.eq_false_iff.mpr fun hv => ?_)
      simp only [Equivocation.isValid, verifyMod, derivePublicParams,
        List.getD_eq_getElem _ 0 hpos, Bool.and_eq_true, decide_eq_true_eq] at hv
      omega
    · simp [Equivocation.isValid, verifyMod, derivePublicParams, hpos]
  simp [Game.succProbability, hzero]

end Cslib.Crypto.Protocols.CatalanoFioreVC
