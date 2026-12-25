/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.CollisionResistant.Concrete
public import CslibFrontier.Crypto.Computational.RSAHash
public import CslibFrontier.Crypto.Computational.RSAUnitInversion.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control security bounds and refutations for the RSA hash

Packages `CslibFrontier.Crypto.Computational.RSAHash` (`[BonehShoup2023]`, §10.6.2, Theorem 10.7,
pp. 415–417) with finite-control (`ControlTime.ControlProfile`) concrete security transfers,
asymptotic `CollisionResistantForOn` recovery, and sharp parameter/hypothesis refutations
(`#4088`, `#5285`):

* **Finite-control reduction certification and `Game.SuccWithin` transfers:**
  `exists_withinRSAInversionControl_rsaHashToRSA` lifts any
  `WithinCollisionControl encRSAHashKey n B` collision finder through `rsaHashToRSA` to a
  `WithinRSAInversionControl` inverter with
  adversary-independent `ControlTime.keepPrepPostControlProfile` overheads, yielding the concrete
  transfers `succWithin_collisionGameFor_rsaHash_of_rsaUnitControlWithin`,
  `succWithin_collisionGameFor_rsaHash_of_rsaControlWithin`, and
  `succWithin_collisionGameFor_rsaHashProb_of_rsaControlWithin` (with universal overheads hoisted
  ahead of `gen` and `εRSA`), and asymptotic recovery
  `collisionResistantForOn_rsaHash_of_rsaUnitControlWithin` and
  `collisionResistantForOn_rsaHash_of_rsaControlWithin`.
* **Blind constant-pair floor (`rsaHashConstOnePairFinder`) and small-modulus brute force
  (`rsaHashSmallModFinder`):** whenever `2 ≤ desc.e`, `((1, 0), (1, 1))` collides iff `y = 1`,
  giving an exact game equality with `rsaUnitInversionGame gen rsaUnitTrivialOneInverter n`, a
  universal `(M : ℝ≥0)⁻¹` concrete `WithinCollisionControl` refutation
  `not_rsaHashControlWithin_of_totient_le`, and an asymptotic break when `(M n : ℝ≥0)⁻¹` is not
  negligible; for any modulus bound `desc.modulus ≤ M` (`2 ≤ desc.e`), `rsaHashSmallModFinder M`
  achieves collision probability `= 1`, refuting every concrete bound `< 1`.
* **Exponent sharpness (`e = 1` injectivity and composite `e = 9` necessity):**
  `succProbability_collisionGameFor_rsaHash_e_eq_one` proves exact `0` collision probability for
  all adversaries when `desc.e = 1`, while `rsaHashCompositeNineFinder` at `N = 15, e = 9`
  (`rsaHashCompositeNineDesc`) achieves collision probability `1 / 8` while `rsaHashToRSA`
  achieves `0` in `rsaUnitInversionGame`, proving necessity of `desc.e.Prime` in
  `succProbability_collisionGameFor_rsaHash_le_rsaUnitInversionGame`.

## Main definitions

* `Cslib.Crypto.rsaHashConstOnePairFinder`: uniform strict-PPT `((1, 0), (1, 1))` collision
  finder achieving exact `φ(N)⁻¹` success whenever `2 ≤ desc.e`.
* `Cslib.Crypto.rsaHashSmallModRoot`, `Cslib.Crypto.rsaHashSmallModFinder`: bounded `e`-th root
  collision finder achieving probability `1` when `desc.modulus ≤ M` and `2 ≤ desc.e`.
* `Cslib.Crypto.rsaHashCompositeNineDesc`, `Cslib.Crypto.rsaHashCompositeNineFinder`: composite
  `e = 9, N = 15` witness refuting the `rsaUnitInversionGame` reduction bound without primality.

## Main results

* `Cslib.Crypto.exists_withinRSAInversionControl_rsaHashToRSA`,
  `Cslib.Crypto.succWithin_collisionGameFor_rsaHash_of_rsaUnitControlWithin`,
  `Cslib.Crypto.succWithin_collisionGameFor_rsaHash_of_rsaControlWithin`,
  `Cslib.Crypto.succWithin_collisionGameFor_rsaHashProb_of_rsaControlWithin`: concrete
  finite-control search-to-inversion transfers with universal overheads hoisted before `gen` and
  `εRSA`.
* `Cslib.Crypto.collisionResistantForOn_rsaHash_of_rsaUnitControlWithin`,
  `Cslib.Crypto.collisionResistantForOn_rsaHash_of_rsaControlWithin`: asymptotic
  `CollisionResistantForOn` recovery from finite-control RSA bounds.
* `Cslib.Crypto.collisionGameFor_rsaHash_constOnePair_eq_rsaUnitInversionGame`,
  `Cslib.Crypto.not_rsaHashControlWithin_of_totient_le`,
  `Cslib.Crypto.not_collisionResistantForOn_rsaHash_of_nonnegl_totient_inv`: blind guessing
  tightness and concrete/asymptotic refutations.
* `Cslib.Crypto.succProbability_collisionGameFor_rsaHash_smallMod_eq_one`,
  `Cslib.Crypto.succProbability_collisionGameFor_rsaHashProb_smallMod_eq_one`,
  `Cslib.Crypto.not_rsaHashControlWithin_of_modulus_le`,
  `Cslib.Crypto.not_rsaHashProbControlWithin_of_modulus_le`,
  `Cslib.Crypto.not_collisionResistantForOn_rsaHashProb_of_modulus_le`: small-modulus `= 1`
  collision breaks for both ideal and fair-coin base setups.
* `Cslib.Crypto.succProbability_collisionGameFor_rsaHash_e_eq_one`,
  `Cslib.Crypto.not_succProbability_collisionGameFor_le_rsaUnitInversionGame_of_composite`:
  exponent `e = 1` and composite `e = 9` sharpness witnesses.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §10.6.2, pp. 415–417.
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Finite-control reduction lifting and asymptotic recovery -/

/-- **Adversary-independent finite-control lift for `rsaHashToRSA`:** universal machine overheads
`(kGlue, sGlue, c, d)` (`1 ≤ c`, `1 ≤ d`) lift every `WithinCollisionControl encRSAHashKey n B A`
collision finder to a `WithinRSAInversionControl n (keepPrepPostControlProfile kGlue sGlue c d B)`
RSA inverter. -/
theorem exists_withinRSAInversionControl_rsaHashToRSA :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : CollisionFinderFor RSAHashKey),
        WithinCollisionControl encRSAHashKey n B A →
        WithinRSAInversionControl n (keepPrepPostControlProfile kGlue sGlue c d B)
          (rsaHashToRSA A) := by
  let prep : RSAInput → ℕ × RSAHashKey := fun x => (x.secParam, ⟨x.publicKey, x.challenge⟩)
  let post : RSAInput × (List Bool × List Bool) → ℕ := fun z =>
    rsaHashRoot z.1.publicKey.N z.1.publicKey.e z.1.challenge
      (rsaHashDecoder.decode z.2.1).1 (rsaHashDecoder.decode z.2.1).2
      (rsaHashDecoder.decode z.2.2).1 (rsaHashDecoder.decode z.2.2).2
  have hprep : ComputableInPolyTime prep encRSAInput (encProd encUnary encRSAHashKey) := by
    realize_ppt [prep]
  have _ := @computableInPolyTime_rsaHashRoot
  have hpost :
      ComputableInPolyTime post (encProd encRSAInput (encProd encBits encBits)) encNat := by
    realize_ppt [post]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hpp⟩ :=
    exists_withinControlProfile_keepPrepPost (ComputableInPolyTime.id' (encIn := encRSAInput))
      hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  refine (hpp n B (fun p => A p.1 p.2) hA).congr fun x => ?_
  simp only [rsaHashToRSA, post, prep, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.map_comp, Function.comp_def]
  exact (PMF.bind_pure_comp _ _).symm

/-- **Concrete finite-control RSA-hash collision bound** from `WithinRSAInversionControl` on
`rsaUnitInversionGame`: universal overheads `(kGlue, sGlue, c, d)` (`1 ≤ c`, `1 ≤ d`), hoisted
ahead of `gen` and `εRSA`, transfer every finite-control bound `εRSA` on `rsaUnitInversionGame` to
`WithinCollisionControl encRSAHashKey` whenever every key in `(gen n).support` has prime `e`. -/
theorem succWithin_collisionGameFor_rsaHash_of_rsaUnitControlWithin :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (gen : RSAGen) {εRSA : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (rsaUnitInversionGame gen) WithinRSAInversionControl εRSA →
        (∀ n, ∀ desc ∈ (gen n).support, desc.e.Prime) →
        Game.SuccWithin
          (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
            (rsaHashSetup gen) rsaHash validRSAHashInput)
          (WithinCollisionControl encRSAHashKey)
          fun n B => εRSA n (keepPrepPostControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ := exists_withinRSAInversionControl_rsaHashToRSA
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun gen εRSA hRSA hprime n B A hA => ?_⟩
  exact (succProbability_collisionGameFor_rsaHash_le_rsaUnitInversionGame gen A n (hprime n)).trans
    (hRSA n (keepPrepPostControlProfile kGlue sGlue c d B) (rsaHashToRSA A) (hlift n B A hA))

/-- **Concrete finite-control RSA-hash collision bound from `rsaInversionGame`:** universal
overheads `(k₁, s₁, c₁, d₁)` and `(k₂, s₂, c₂, d₂)`, hoisted ahead of `gen` and `εRSA`, compose
`exists_withinRSAInversionControl_rsaHashToRSA` and `exists_withinRSAInversionControl_unitRSAToRSA`
to transfer any finite-control `WithinRSAInversionControl` bound on `rsaInversionGame gen` to
`collisionGameFor` under `rsaHashSetup gen` whenever `desc.e.Prime` holds on `(gen n).support`. -/
theorem succWithin_collisionGameFor_rsaHash_of_rsaControlWithin :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (gen : RSAGen) {εRSA : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (rsaInversionGame gen) WithinRSAInversionControl εRSA →
        (∀ n, ∀ desc ∈ (gen n).support, desc.e.Prime) →
        Game.SuccWithin
          (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
            (rsaHashSetup gen) rsaHash validRSAHashInput)
          (WithinCollisionControl encRSAHashKey)
          fun n B =>
            εRSA n (keepPrepPostControlProfile k₂ s₂ c₂ d₂
              (keepPrepPostControlProfile k₁ s₁ c₁ d₁ B)) := by
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hhash⟩ := exists_withinRSAInversionControl_rsaHashToRSA
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hunit⟩ := exists_withinRSAInversionControl_unitRSAToRSA
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂,
    fun gen εRSA hRSA hprime n B A hA => ?_⟩
  exact (succProbability_collisionGameFor_rsaHash_le_rsaInversionGame gen A n (hprime n)).trans
    (hRSA n _ (unitRSAToRSA (rsaHashToRSA A)) (hunit n _ _ (hhash n B A hA)))

/-- **Concrete finite-control collision bound under fair-coin base sampling (`rsaHashSetupProb`):**
transfers any `WithinRSAInversionControl` bound on `rsaInversionGame gen` with the same universal
overheads plus the fair-coin sampling error `(2 / 3) ^ n + n / 2 ^ n`. -/
theorem succWithin_collisionGameFor_rsaHashProb_of_rsaControlWithin :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (gen : RSAGen) {εRSA : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (rsaInversionGame gen) WithinRSAInversionControl εRSA →
        (∀ n, ∀ desc ∈ (gen n).support, desc.e.Prime) →
        Game.SuccWithin
          (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
            (rsaHashSetupProb gen) rsaHash validRSAHashInput)
          (WithinCollisionControl encRSAHashKey)
          fun n B =>
            εRSA n (keepPrepPostControlProfile k₂ s₂ c₂ d₂
              (keepPrepPostControlProfile k₁ s₁ c₁ d₁ B)) +
              ((2 / 3 : ℝ≥0) ^ n + (n : ℝ≥0) / 2 ^ n) := by
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hhash⟩ := exists_withinRSAInversionControl_rsaHashToRSA
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hunit⟩ := exists_withinRSAInversionControl_unitRSAToRSA
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂,
    fun gen εRSA hRSA hprime n B A hA => ?_⟩
  exact (succProbability_collisionGameFor_rsaHashProb_le_rsaInversionGame gen A n (hprime n)).trans
    (add_le_add (hRSA n _ (unitRSAToRSA (rsaHashToRSA A)) (hunit n _ _ (hhash n B A hA))) le_rfl)

/-- Recover asymptotic `CollisionResistantForOn` for `rsaHash` from negligible finite-control
`WithinRSAInversionControl` bounds on `rsaUnitInversionGame` when `desc.e` is eventually prime
on `(gen n).support`. -/
theorem collisionResistantForOn_rsaHash_of_rsaUnitControlWithin {gen : RSAGen}
    {εRSA : ℕ → ControlProfile → ℝ≥0}
    (hRSA : Game.SuccWithin (rsaUnitInversionGame gen) WithinRSAInversionControl εRSA)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εRSA n B)
    (hprime : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, desc.e.Prime) :
    CollisionResistantForOn (Param := RSAHashKey) (Digest := fun _ => ℕ)
      encRSAHashKey (rsaHashSetup gen) rsaHash validRSAHashInput :=
  (rsaUnitOneWay_of_controlWithin hRSA hneg).collisionResistantForOn_rsaHash hprime

/-- Recover asymptotic `CollisionResistantForOn` for `rsaHash` from negligible finite-control
`WithinRSAInversionControl` bounds on `rsaInversionGame` when `desc.e` is eventually prime on
`(gen n).support`. -/
theorem collisionResistantForOn_rsaHash_of_rsaControlWithin {gen : RSAGen}
    {εRSA : ℕ → ControlProfile → ℝ≥0}
    (hRSA : Game.SuccWithin (rsaInversionGame gen) WithinRSAInversionControl εRSA)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εRSA n B)
    (hprime : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, desc.e.Prime) :
    CollisionResistantForOn (Param := RSAHashKey) (Digest := fun _ => ℕ)
      encRSAHashKey (rsaHashSetup gen) rsaHash validRSAHashInput :=
  (rsaOneWay_of_controlWithin hRSA hneg).collisionResistantForOn_rsaHash hprime

/-! ### Blind constant-pair guessing tightness and totient refutations -/

/-- Constant-pair collision finder outputting `(1, 0)` and `(1, 1)` encoded in binary: collides
under `rsaHash` whenever `2 ≤ desc.e` and the random unit base equals `1`. -/
@[expose] def rsaHashConstOnePairFinder : CollisionFinderFor RSAHashKey :=
  fun _ _ => pure (encProd encNat encNat (1, 0), encProd encNat encNat (1, 1))

/-- `rsaHashConstOnePairFinder` is uniformly strict PPT. -/
theorem isPPTOn_rsaHashConstOnePairFinder :
    IsPPTOn (encProd encUnary encRSAHashKey) (encProd encBits encBits)
      (fun p => rsaHashConstOnePairFinder p.1 p.2) :=
  (ComputableInPolyTime.const _).isPPTOn

/-- Whenever every supported key in `(gen n).support` satisfies `2 ≤ desc.e`, the collision game
for `rsaHashConstOnePairFinder` equals `rsaUnitInversionGame gen rsaUnitTrivialOneInverter n`. -/
theorem collisionGameFor_rsaHash_constOnePair_eq_rsaUnitInversionGame (gen : RSAGen) (n : ℕ)
    (he : ∀ desc ∈ (gen n).support, 2 ≤ desc.e) :
    collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
        (rsaHashSetup gen) rsaHash validRSAHashInput rsaHashConstOnePairFinder n =
      rsaUnitInversionGame gen rsaUnitTrivialOneInverter n := by
  rw [rsaUnitInversionGame_eq]
  dsimp only [collisionGameFor, Game.withSetup, collisionExperiment, rsaHashSetup,
    rsaHashConstOnePairFinder, rsaUnitTrivialOneInverter]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun desc hdesc => ?_
  have he2 : 2 ≤ desc.e := he desc hdesc
  have hlt : 1 < desc.modulus := desc.modulus_gt_one
  refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
  rw [dite_eq_left hlt]
  simp only [pmf_norm, ProbComp.eval_pure]
  refine congrArg PMF.pure ?_
  have hl :
      isCollisionFor (Param := RSAHashKey) (Digest := fun _ => ℕ) rsaHash validRSAHashInput n
          ⟨desc.publicKey, (y : ZMod desc.modulus).val⟩
          (encProd encNat encNat (1, 0)) (encProd encNat encNat (1, 1)) =
        decide ((y : ZMod desc.modulus).val = 1) := by
    have hneq : encProd encNat encNat (1, 0) ≠ encProd encNat encNat (1, 1) := by decide
    have hv0 : validRSAHashInput n ⟨desc.publicKey, (y : ZMod desc.modulus).val⟩
        (encProd encNat encNat (1, 0)) = true := by
      simp only [validRSAHashInput, rsaHashDecoder.decode_enc, beq_self_eq_true, decide_true,
        Bool.true_and, eq_true hlt, eq_true (Nat.lt_of_lt_of_le Nat.zero_lt_two he2),
        eq_true (Nat.coprime_one_left _)]
    have hv1 : validRSAHashInput n ⟨desc.publicKey, (y : ZMod desc.modulus).val⟩
        (encProd encNat encNat (1, 1)) = true := by
      simp only [validRSAHashInput, rsaHashDecoder.decode_enc, beq_self_eq_true, decide_true,
        Bool.true_and, eq_true hlt, decide_eq_true (by omega : 1 < desc.e),
        eq_true (Nat.coprime_one_left _)]
    have hh0 :
        rsaHash ⟨desc.publicKey, (y : ZMod desc.modulus).val⟩ (encProd encNat encNat (1, 0)) =
          1 := by
      simp only [rsaHash, rsaHashDecoder.decode_enc, powMod_of_ne_zero desc.modulus_pos.ne',
        one_pow, pow_zero, mul_one, Nat.mod_eq_of_lt hlt]
    have hh1 :
        rsaHash ⟨desc.publicKey, (y : ZMod desc.modulus).val⟩ (encProd encNat encNat (1, 1)) =
          (y : ZMod desc.modulus).val := by
      simp only [rsaHash, rsaHashDecoder.decode_enc, powMod_of_ne_zero desc.modulus_pos.ne',
        one_pow, pow_one, Nat.mod_eq_of_lt hlt, one_mul,
        Nat.mod_eq_of_lt (ZMod.val_lt (y : ZMod desc.modulus))]
    rw [Bool.eq_iff_iff, isCollisionFor_eq_true_iff, decide_eq_true_eq]
    simp only [hv0, hv1, hneq, ne_eq, not_false_eq_true, hh0, hh1, true_and, eq_comm]
  have hr :
      decide ((⟨1, hlt⟩ : Fin desc.modulus) = desc.unitResidue y) =
        decide ((y : ZMod desc.modulus).val = 1) := by
    simp only [RSADesc.unitResidue, Fin.ext_iff, eq_comm]
  rw [hl, hr]

/-- `(M : ℝ≥0)⁻¹` blind collision floor whenever every supported key in `(gen n).support`
has `2 ≤ desc.e` and `desc.totient ≤ M` (tight when `desc.totient = M`, matching
`rsaUnitInversionGame`). -/
theorem succProbability_collisionGameFor_rsaHash_constOnePair_ge (gen : RSAGen) (n M : ℕ)
    (hle : ∀ desc ∈ (gen n).support, 2 ≤ desc.e ∧ desc.totient ≤ M) :
    (M : ℝ≥0)⁻¹ ≤
      Game.succProbability
        (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
          (rsaHashSetup gen) rsaHash validRSAHashInput rsaHashConstOnePairFinder n) := by
  rw [collisionGameFor_rsaHash_constOnePair_eq_rsaUnitInversionGame gen n
    fun d hd => (hle d hd).1]
  exact succProbability_rsaUnitInversionGame_trivialOne_ge gen n M fun d hd => (hle d hd).2

/-- **Universal concrete `WithinCollisionControl` refutation:** there exists a single
polynomially bounded `ControlProfile` `B` such that `rsaHashConstOnePairFinder` runs within `B`
at every `n`, and whenever every key in `(gen n).support` has `2 ≤ desc.e` and `desc.totient ≤ M`,
no `Game.SuccWithin` bound strictly below `(M : ℝ≥0)⁻¹` can hold. -/
theorem not_rsaHashControlWithin_of_totient_le :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ n, WithinCollisionControl encRSAHashKey n B rsaHashConstOnePairFinder) ∧
      ∀ (gen : RSAGen) {ε : ℕ → ControlProfile → ℝ≥0} (n M : ℕ),
        (∀ desc ∈ (gen n).support, 2 ≤ desc.e ∧ desc.totient ≤ M) →
        ε n B < (M : ℝ≥0)⁻¹ →
        ¬ Game.SuccWithin
            (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
              (rsaHashSetup gen) rsaHash validRSAHashInput)
            (WithinCollisionControl encRSAHashKey) ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPTOn_rsaHashConstOnePairFinder
  refine ⟨B, hB, hw, fun gen ε n M hle hε => Game.SuccWithin.not_of_lt n B _ (hw n) ?_⟩
  exact lt_of_lt_of_le hε (succProbability_collisionGameFor_rsaHash_constOnePair_ge gen n M hle)

/-- Asymptotic `CollisionResistantForOn` refutation: whenever `2 ≤ desc.e` and `desc.totient ≤ M n`
eventually on `(gen n).support` with non-negligible `(M n : ℝ≥0)⁻¹`, `rsaHash` is not
collision resistant. -/
theorem not_collisionResistantForOn_rsaHash_of_nonnegl_totient_inv {gen : RSAGen} {M : ℕ → ℕ}
    (hle : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, 2 ≤ desc.e ∧ desc.totient ≤ M n)
    (hnonnegl : ¬ Negligible fun n => (M n : ℝ≥0)⁻¹) :
    ¬ CollisionResistantForOn (Param := RSAHashKey) (Digest := fun _ => ℕ)
        encRSAHashKey (rsaHashSetup gen) rsaHash validRSAHashInput := by
  intro hCR
  refine hnonnegl
    (negligible_of_eventually_le (hCR.negligible _ isPPTOn_rsaHashConstOnePairFinder) ?_)
  filter_upwards [hle] with n hn
  exact succProbability_collisionGameFor_rsaHash_constOnePair_ge gen n (M n) hn

/-! ### Bounded-modulus `e`-th root search (`= 1` collision break) -/

/-- Bounded-fuel search for an `e`-th root `a < min N M` of `y % N` coprime to `N`, returning `0`
if none is found below `M`. -/
@[expose] def rsaHashSmallModRoot (M N e y : ℕ) : ℕ :=
  match M with
  | 0 => 0
  | k + 1 =>
    if k < N ∧ Nat.Coprime k N ∧ powMod N k e = y % N then k
    else rsaHashSmallModRoot k N e y

/-- Uniform strict-PPT collision finder searching moduli bounded by `M` (for each fixed `M`) for an
`e`-th root `a` of the hash base `k.base` and pairing `(a, 0)` with `(1, 1)`. -/
@[expose] def rsaHashSmallModFinder (M : ℕ) : CollisionFinderFor RSAHashKey :=
  fun _ k =>
    pure (encProd encNat encNat (rsaHashSmallModRoot M k.publicKey.N k.publicKey.e k.base, 0),
      encProd encNat encNat (1, 1))

attribute [local fun_prop] computableInPolyTime_powMod

private theorem computableInPolyTime_rsaHashSmallModRoot (M : ℕ) {α : Type} {enc : α ↪ List Bool}
    {N e y : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat) (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun x => rsaHashSmallModRoot M (N x) (e x) (y x)) enc encNat := by
  induction M with
  | zero => exact ComputableInPolyTime.const 0
  | succ k ih =>
    have _ := ComputableInPolyTime.binary_gcd' (ComputableInPolyTime.const k) hN
    change ComputableInPolyTime (fun x =>
      if k < N x ∧ Nat.Coprime k (N x) ∧ powMod (N x) k (e x) = y x % N x then k
      else rsaHashSmallModRoot k (N x) (e x) (y x)) enc encNat
    realize_ppt [Nat.Coprime]

/-- For every fixed modulus cap `M`, `rsaHashSmallModFinder M` is uniformly strict PPT. -/
theorem isPPTOn_rsaHashSmallModFinder (M : ℕ) :
    IsPPTOn (encProd encUnary encRSAHashKey) (encProd encBits encBits)
      (fun p => rsaHashSmallModFinder M p.1 p.2) := by
  have _ := fun {α : Type} {enc : α ↪ List Bool} {N e y : α → ℕ}
    (hN : ComputableInPolyTime N enc encNat) (he : ComputableInPolyTime e enc encNat)
    (hy : ComputableInPolyTime y enc encNat) =>
    computableInPolyTime_rsaHashSmallModRoot M hN he hy
  realize_ppt [rsaHashSmallModFinder]

private theorem rsaHashSmallModRoot_spec {M N e y a₀ : ℕ} (ha₀ : a₀ < M) (hlt : a₀ < N)
    (hcop : Nat.Coprime a₀ N) (hpow : powMod N a₀ e = y % N) :
    rsaHashSmallModRoot M N e y < N ∧ Nat.Coprime (rsaHashSmallModRoot M N e y) N ∧
      powMod N (rsaHashSmallModRoot M N e y) e = y % N := by
  induction M with
  | zero => omega
  | succ k ih =>
    unfold rsaHashSmallModRoot
    split_ifs with hcond
    · exact hcond
    · have hne : a₀ ≠ k := fun heq => hcond (heq ▸ ⟨hlt, hcop, hpow⟩)
      exact ih (by omega)

/-- For any `desc` with `desc.modulus ≤ M` and `2 ≤ desc.e` and any unit base `y < desc.modulus`,
`rsaHashSmallModFinder M` outputs a valid collision of `rsaHash`. -/
private theorem isCollisionFor_rsaHashSmallModFinder {M n y : ℕ} (desc : RSADesc)
    (hM : desc.modulus ≤ M) (he2 : 2 ≤ desc.e) (hy : y < desc.modulus)
    (hycop : Nat.Coprime y desc.modulus) :
    isCollisionFor (Param := RSAHashKey) (Digest := fun _ => ℕ) rsaHash validRSAHashInput n
      ⟨desc.publicKey, y⟩
      (encProd encNat encNat (rsaHashSmallModRoot M desc.modulus desc.e y, 0))
      (encProd encNat encNat (1, 1)) = true := by
  set a₀ := rsaInvert desc.modulus desc.d y
  have ha₀_lt : a₀ < desc.modulus := Nat.mod_lt _ desc.modulus_pos
  have hev : rsaEval desc.modulus desc.e a₀ = y := rsaEval_rsaInvert desc hy
  have ha₀_cop : Nat.Coprime a₀ desc.modulus :=
    (coprime_rsaEval_iff desc a₀).mp (hev.symm ▸ hycop)
  have ha₀_pow : powMod desc.modulus a₀ desc.e = y % desc.modulus := by
    rw [powMod_of_ne_zero desc.modulus_pos.ne']
    simpa [rsaEval, Nat.mod_eq_of_lt hy] using hev
  obtain ⟨ha_lt, ha_cop, ha_pow⟩ :=
    rsaHashSmallModRoot_spec (lt_of_lt_of_le ha₀_lt hM) ha₀_lt ha₀_cop ha₀_pow
  set a := rsaHashSmallModRoot M desc.modulus desc.e y
  have hneq : encProd encNat encNat (a, 0) ≠ encProd encNat encNat (1, 1) := fun h => by
    have h2 := congrArg (fun l => (rsaHashDecoder.decode l).2) h
    simp only [rsaHashDecoder.decode_enc] at h2
    exact Nat.zero_ne_one h2
  have hlt1 : 1 < desc.modulus := desc.modulus_gt_one
  have hv0 : validRSAHashInput n ⟨desc.publicKey, y⟩ (encProd encNat encNat (a, 0)) = true := by
    simp only [validRSAHashInput, rsaHashDecoder.decode_enc, beq_self_eq_true, decide_true,
      Bool.true_and, eq_true ha_lt, eq_true ha_cop,
      eq_true (Nat.lt_of_lt_of_le Nat.zero_lt_two he2)]
  have hv1 : validRSAHashInput n ⟨desc.publicKey, y⟩ (encProd encNat encNat (1, 1)) = true := by
    simp only [validRSAHashInput, rsaHashDecoder.decode_enc, beq_self_eq_true, decide_true,
      Bool.true_and, eq_true hlt1, decide_eq_true (by omega : 1 < desc.e),
      eq_true (Nat.coprime_one_left _)]
  have hh : rsaHash ⟨desc.publicKey, y⟩ (encProd encNat encNat (a, 0)) =
      rsaHash ⟨desc.publicKey, y⟩ (encProd encNat encNat (1, 1)) := by
    simp only [rsaHash, rsaHashDecoder.decode_enc,
      powMod_of_ne_zero desc.modulus_pos.ne'] at ha_pow ⊢
    simp only [pow_zero, mul_one, one_pow, pow_one, Nat.mod_eq_of_lt hlt1, one_mul, ha_pow,
      Nat.mod_eq_of_lt hy]
  exact isCollisionFor_eq_true_iff.mpr ⟨hv0, hv1, hneq, hh⟩

/-- Whenever every supported key in `(gen n).support` satisfies `desc.modulus ≤ M` and
`2 ≤ desc.e`, `rsaHashSmallModFinder M` finds a valid collision with exact probability `1`. -/
theorem succProbability_collisionGameFor_rsaHash_smallMod_eq_one (gen : RSAGen) (M n : ℕ)
    (hbound : ∀ desc ∈ (gen n).support, desc.modulus ≤ M ∧ 2 ≤ desc.e) :
    Game.succProbability
        (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
          (rsaHashSetup gen) rsaHash validRSAHashInput (rsaHashSmallModFinder M) n) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  dsimp only [collisionGameFor, Game.withSetup, collisionExperiment, rsaHashSetup,
    rsaHashSmallModFinder]
  simp only [pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun desc hdesc =>
    PMF.bind_eq_pure_of_forall_mem_support fun y _ => congrArg PMF.pure ?_
  obtain ⟨hM, he2⟩ := hbound desc hdesc
  exact isCollisionFor_rsaHashSmallModFinder desc hM he2 (ZMod.val_lt _)
    (ZMod.val_coe_unit_coprime y)

/-- Whenever every supported key in `(gen n).support` satisfies `desc.modulus ≤ M` and
`2 ≤ desc.e`, `rsaHashSmallModFinder M` finds a valid collision under the fair-coin setup
`rsaHashSetupProb gen` with exact probability `1`. -/
theorem succProbability_collisionGameFor_rsaHashProb_smallMod_eq_one (gen : RSAGen) (M n : ℕ)
    (hbound : ∀ desc ∈ (gen n).support, desc.modulus ≤ M ∧ 2 ≤ desc.e) :
    Game.succProbability
        (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
          (rsaHashSetupProb gen) rsaHash validRSAHashInput (rsaHashSmallModFinder M) n) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  dsimp only [collisionGameFor, Game.withSetup, collisionExperiment, rsaHashSetupProb,
    rsaHashKeyGenProb, rsaHashSmallModFinder]
  simp only [pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun desc hdesc =>
    PMF.bind_eq_pure_of_forall_mem_support fun y hy => congrArg PMF.pure ?_
  obtain ⟨hM, he2⟩ := hbound desc hdesc
  exact isCollisionFor_rsaHashSmallModFinder desc hM he2
    (lt_of_mem_support_rsaHashSampleBase desc.modulus_gt_one hy)
    (coprime_of_mem_support_rsaHashSampleBase hy)

/-- **Small-modulus `= 1` collision refutation:** for any modulus bound `M`, there exists a
polynomially bounded `ControlProfile` `B` such that `rsaHashSmallModFinder M` runs within `B` at
every `n`, refuting any `WithinCollisionControl encRSAHashKey` bound strictly below `1` at any `n`
where `(gen n).support` satisfies `desc.modulus ≤ M` and `2 ≤ desc.e`. -/
theorem not_rsaHashControlWithin_of_modulus_le (M : ℕ) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ n, WithinCollisionControl encRSAHashKey n B (rsaHashSmallModFinder M)) ∧
      ∀ (gen : RSAGen) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ),
        (∀ desc ∈ (gen n).support, desc.modulus ≤ M ∧ 2 ≤ desc.e) →
        ε n B < 1 →
        ¬ Game.SuccWithin
            (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
              (rsaHashSetup gen) rsaHash validRSAHashInput)
            (WithinCollisionControl encRSAHashKey) ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn (isPPTOn_rsaHashSmallModFinder M)
  refine ⟨B, hB, hw, fun gen ε n hbound hε => Game.SuccWithin.not_of_lt n B _ (hw n) ?_⟩
  rwa [succProbability_collisionGameFor_rsaHash_smallMod_eq_one gen M n hbound]

/-- **Small-modulus `= 1` concrete refutation under `rsaHashSetupProb`:** for any modulus bound
`M`, no `WithinCollisionControl encRSAHashKey` bound strictly below `1` can hold for
`rsaHashSetupProb gen` at any `n` where `(gen n).support` satisfies `desc.modulus ≤ M` and
`2 ≤ desc.e`. -/
theorem not_rsaHashProbControlWithin_of_modulus_le (M : ℕ) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ n, WithinCollisionControl encRSAHashKey n B (rsaHashSmallModFinder M)) ∧
      ∀ (gen : RSAGen) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ),
        (∀ desc ∈ (gen n).support, desc.modulus ≤ M ∧ 2 ≤ desc.e) →
        ε n B < 1 →
        ¬ Game.SuccWithin
            (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
              (rsaHashSetupProb gen) rsaHash validRSAHashInput)
            (WithinCollisionControl encRSAHashKey) ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn (isPPTOn_rsaHashSmallModFinder M)
  refine ⟨B, hB, hw, fun gen ε n hbound hε => Game.SuccWithin.not_of_lt n B _ (hw n) ?_⟩
  rwa [succProbability_collisionGameFor_rsaHashProb_smallMod_eq_one gen M n hbound]

/-- **Fixed-modulus asymptotic refutation under `rsaHashSetupProb`:** whenever `desc.modulus ≤ M`
and `2 ≤ desc.e` eventually hold on `(gen n).support`, `rsaHash` is not collision resistant under
the fair-coin setup `rsaHashSetupProb gen`. -/
theorem not_collisionResistantForOn_rsaHashProb_of_modulus_le {gen : RSAGen} (M : ℕ)
    (hbound : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, desc.modulus ≤ M ∧ 2 ≤ desc.e) :
    ¬ CollisionResistantForOn (Param := RSAHashKey) (Digest := fun _ => ℕ)
        encRSAHashKey (rsaHashSetupProb gen) rsaHash validRSAHashInput := by
  intro hCR
  refine not_negligible_const one_ne_zero
    (negligible_of_eventually_le (hCR.negligible _ (isPPTOn_rsaHashSmallModFinder M)) ?_)
  filter_upwards [hbound] with n hn
  rw [succProbability_collisionGameFor_rsaHashProb_smallMod_eq_one gen M n hn]

/-! ### Exponent sharpness: `e = 1` injectivity and composite `e = 9` necessity -/

/-- When `desc.e = 1` across `(gen n).support`, `validRSAHashInput` restricts `b` to `0`, making
`rsaHash` injective on valid inputs so every adversary has exact collision probability `0`. -/
theorem succProbability_collisionGameFor_rsaHash_e_eq_one (gen : RSAGen)
    (A : CollisionFinderFor RSAHashKey) (n : ℕ)
    (he1 : ∀ desc ∈ (gen n).support, desc.e = 1) :
    Game.succProbability
        (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
          (rsaHashSetup gen) rsaHash validRSAHashInput A n) = 0 := by
  rw [Game.succProbability_eq_zero_iff]
  dsimp only [collisionGameFor, Game.withSetup, collisionExperiment, rsaHashSetup]
  simp only [pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun desc hdesc =>
    PMF.bind_eq_pure_of_forall_mem_support fun y _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun pair _ => congrArg PMF.pure ?_
  by_contra htrue
  have hcoll := Bool.eq_true_of_not_eq_false htrue
  obtain ⟨hv₁, hv₂, hne, hH⟩ := isCollisionFor_eq_true_iff.mp hcoll
  simp only [validRSAHashInput, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    he1 desc hdesc] at hv₁ hv₂
  obtain ⟨⟨⟨hc₁, ha₁⟩, _⟩, hb₁⟩ := hv₁
  obtain ⟨⟨⟨hc₂, ha₂⟩, _⟩, hb₂⟩ := hv₂
  have hb₁0 : (rsaHashDecoder.decode pair.1).2 = 0 := Nat.lt_one_iff.mp hb₁
  have hb₂0 : (rsaHashDecoder.decode pair.2).2 = 0 := Nat.lt_one_iff.mp hb₂
  simp only [rsaHash, powMod_of_ne_zero desc.modulus_pos.ne', he1 desc hdesc, hb₁0, hb₂0,
    pow_one, pow_zero, Nat.mod_eq_of_lt desc.modulus_gt_one, mul_one,
    Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hH
  exact hne (hc₁.symm.trans ((congrArg (encProd encNat encNat)
    (Prod.ext hH (hb₁0.trans hb₂0.symm))).trans hc₂))

/-- Composite-exponent RSA witness `N = 15 = 3 * 5`, `e = 9`, `d = 1` (`¬ e.Prime`,
`Nat.Coprime 9 φ(15)`). -/
@[expose] def rsaHashCompositeNineDesc : RSADesc where
  p := 3
  q := 5
  e := 9
  d := 1
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Uniform strict-PPT collision finder witnessing failure of the reduction bound without prime `e`:
at `y = 2` (`1 / 8` probability mod `15`), it outputs the valid colliding pair `(1, 0), (2, 3)`
(`9` not coprime to `3`), and at `y ≠ 2` it outputs `(0, 0), (0, 1)` so `rsaHashRoot` returns `0`
(failing to invert unit `y` while failing `validRSAHashInput`). -/
@[expose] def rsaHashCompositeNineFinder : CollisionFinderFor RSAHashKey :=
  fun _ k =>
    if k.base == 2 then
      pure (encProd encNat encNat (1, 0), encProd encNat encNat (2, 3))
    else
      pure (encProd encNat encNat (0, 0), encProd encNat encNat (0, 1))

/-- `rsaHashCompositeNineFinder` is uniformly strict PPT. -/
theorem isPPTOn_rsaHashCompositeNineFinder :
    IsPPTOn (encProd encUnary encRSAHashKey) (encProd encBits encBits)
      (fun p => rsaHashCompositeNineFinder p.1 p.2) := by
  realize_ppt [rsaHashCompositeNineFinder]

/-- On `gen := fun _ => PMF.pure rsaHashCompositeNineDesc` (`N = 15, e = 9`),
`rsaHashCompositeNineFinder` succeeds in `collisionGameFor` with exact probability `1 / 8`. -/
theorem succProbability_collisionGameFor_rsaHash_compositeNine_eq (n : ℕ) :
    Game.succProbability
        (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
          (rsaHashSetup (fun _ => PMF.pure rsaHashCompositeNineDesc)) rsaHash validRSAHashInput
          rsaHashCompositeNineFinder n) =
      (1 / 8 : ℝ≥0) := by
  classical
  have h15 : rsaHashCompositeNineDesc.modulus = 15 := rfl
  have hcard : Fintype.card (ZMod rsaHashCompositeNineDesc.modulus)ˣ = 8 := by
    rw [ZMod.card_units_eq_totient, h15]
    decide
  let u₂ : (ZMod rsaHashCompositeNineDesc.modulus)ˣ :=
    ZMod.unitOfCoprime 2 (by rw [h15]; decide)
  have hu₂_val : (u₂ : ZMod rsaHashCompositeNineDesc.modulus).val = 2 := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, h15]
  have hcoll2 : isCollisionFor (Param := RSAHashKey) (Digest := fun _ => ℕ) rsaHash
      validRSAHashInput n ⟨rsaHashCompositeNineDesc.publicKey, 2⟩
      (encProd encNat encNat (1, 0)) (encProd encNat encNat (2, 3)) = true := by
    change isCollisionFor (Param := RSAHashKey) (Digest := fun _ => ℕ) rsaHash
      validRSAHashInput 0 ⟨rsaHashCompositeNineDesc.publicKey, 2⟩
      (encProd encNat encNat (1, 0)) (encProd encNat encNat (2, 3)) = true
    decide +kernel
  have hbad (y : ℕ) : isCollisionFor (Param := RSAHashKey) (Digest := fun _ => ℕ) rsaHash
      validRSAHashInput n ⟨rsaHashCompositeNineDesc.publicKey, y⟩
      (encProd encNat encNat (0, 0)) (encProd encNat encNat (0, 1)) = false := by
    have hv : validRSAHashInput n ⟨rsaHashCompositeNineDesc.publicKey, y⟩
        (encProd encNat encNat (0, 0)) = false := by
      change validRSAHashInput 0 ⟨rsaHashCompositeNineDesc.publicKey, 0⟩
        (encProd encNat encNat (0, 0)) = false
      decide +kernel
    simp only [isCollisionFor, hv, Bool.false_and]
  refine Game.succProbability_eq_iff_apply_true_eq.mpr ?_
  dsimp only [collisionGameFor, Game.withSetup, collisionExperiment, rsaHashSetup,
    rsaHashCompositeNineFinder]
  simp only [pmf_norm, PMF.pure_bind]
  rw [PMF.bind_apply]
  simp only [pmf_norm, PMF.uniformOfFintype_apply, tsum_fintype]
  refine (Finset.sum_congr rfl (g := fun y : (ZMod rsaHashCompositeNineDesc.modulus)ˣ =>
      if y = u₂ then ((1 / 8 : ℝ≥0) : ℝ≥0∞) else 0) fun y _ => ?_).trans (by simp)
  rw [hcard]
  by_cases hy : y = u₂
  · subst hy
    rw [hu₂_val]
    simp only [beq_self_eq_true, ↓reduceIte, ProbComp.eval_pure, pmf_norm, hcoll2,
      one_div, ENNReal.coe_inv (by norm_num : (8 : ℝ≥0) ≠ 0)]
    norm_num
  · have hne2 : (y : ZMod rsaHashCompositeNineDesc.modulus).val ≠ 2 := fun hval =>
      hy (Units.ext (ZMod.val_injective _ (by simpa [hu₂_val] using hval)))
    simp only [beq_eq_false_iff_ne.mpr hne2, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_pure, pmf_norm, hbad, PMF.pure_apply, Bool.true_eq_false, mul_zero,
      hy]

/-- On `gen := fun _ => PMF.pure rsaHashCompositeNineDesc` (`N = 15, e = 9`),
`rsaHashToRSA rsaHashCompositeNineFinder` succeeds in `rsaUnitInversionGame` with exact
probability `0`. -/
theorem succProbability_rsaUnitInversionGame_compositeNine_eq_zero (n : ℕ) :
    Game.succProbability
        (rsaUnitInversionGame (fun _ => PMF.pure rsaHashCompositeNineDesc)
          (rsaHashToRSA rsaHashCompositeNineFinder) n) = 0 := by
  rw [Game.succProbability_eq_zero_iff, rsaUnitInversionGame_eq_uniform_challenge]
  dsimp only [rsaHashToRSA, rsaHashCompositeNineFinder, RSADesc.unitResidue]
  simp only [pmf_norm, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun y _ => ?_
  have h15 : rsaHashCompositeNineDesc.modulus = 15 := rfl
  have he9 : rsaHashCompositeNineDesc.e = 9 := rfl
  by_cases hy : (y : ZMod rsaHashCompositeNineDesc.modulus).val = 2
  · have hroot : rsaHashRoot 15 9 2 1 0 2 3 = 1 := by
      unfold rsaHashRoot commonRoot BinaryGcd.modInv
      decide
    have heval1 : rsaEval 15 9 1 ≠ 2 := by decide
    simp only [hy, beq_self_eq_true, ↓reduceIte, pmf_norm, rsaHashDecoder.decode_enc, h15,
      he9, hroot, decide_eq_false heval1]
  · have hroot0 : rsaHashRoot 15 9 (y : ZMod rsaHashCompositeNineDesc.modulus).val 0 0 0 1 =
        0 := by
      simp [rsaHashRoot, commonRoot]
    have heval0 : rsaEval 15 9 0 = 0 := by decide
    have hy_ne0 : (y : ZMod rsaHashCompositeNineDesc.modulus).val ≠ 0 := by
      intro h0
      have hcop := h0 ▸ ZMod.val_coe_unit_coprime y
      simp [h15] at hcop
    simp only [beq_eq_false_iff_ne.mpr hy, Bool.false_eq_true, ↓reduceIte, pmf_norm,
      rsaHashDecoder.decode_enc, h15, he9, hroot0, heval0, decide_eq_false hy_ne0.symm]

/-- **Primality necessity witness:** without `desc.e.Prime`, the pointwise reduction inequality
`succProbability_collisionGameFor_rsaHash_le_rsaUnitInversionGame` fails (`1 / 8 > 0`) for the
uniform strict-PPT finder `rsaHashCompositeNineFinder` at `N = 15, e = 9`. -/
theorem not_succProbability_collisionGameFor_le_rsaUnitInversionGame_of_composite (n : ℕ) :
    ¬ Game.succProbability
          (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
            (rsaHashSetup (fun _ => PMF.pure rsaHashCompositeNineDesc)) rsaHash validRSAHashInput
            rsaHashCompositeNineFinder n) ≤
        Game.succProbability
          (rsaUnitInversionGame (fun _ => PMF.pure rsaHashCompositeNineDesc)
            (rsaHashToRSA rsaHashCompositeNineFinder) n) := by
  rw [succProbability_collisionGameFor_rsaHash_compositeNine_eq,
    succProbability_rsaUnitInversionGame_compositeNine_eq_zero]
  norm_num

end Cslib.Crypto
