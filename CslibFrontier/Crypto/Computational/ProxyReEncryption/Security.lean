/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyCPA
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.ProxyReEncryption.Concrete
public import CslibFrontier.Crypto.Computational.ProxyReEncryption.Scheme
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Asymptotic IND-CPA Security of `BBS` and `AFGH` Proxy Re-Encryption

This module proves asymptotic concrete-parameter word-level IND-CPA security for the `BBS` and
`AFGH` schemes defined in `CslibFrontier.Crypto.Computational.ProxyReEncryption.Scheme` in two
fixed-party settings:

* **One published re-encryption key (fixed two-party model):** the key generator publishes a single
  static key bundle containing one re-encryption key between two fixed parties, with no
  re-encryption or re-key oracle, no adaptive corruptions, and no further users.
* **Single-key encryption:** derived directly from the published-re-key theorems by projecting out
  the target public key (`undelimit pkBundle`).

Concretely, for a deterministic group-parameter schedule `d`:

1. **`BBS` (`Cslib.Crypto.PrimeOrderGroupFamily.DDH`)**: under `PrimeOrderGroupFamily.DDH`,
   `(bbsPreKeyGen F d, bbsPreEncryptEncoded F d)` and its bitwise word scheme satisfy `INDCPAOn`
   and `WordINDCPAOracle` when `(pkA, pkB, rk_{A → B})` is published for two fixed honest parties,
   and `(bbsKeyGen F d, bbsEncryptEncoded F d)` / `bbsWordEncrypt F d` follow by projection.
2. **`AFGH` Level 1 (`Cslib.Crypto.PairingGroupFamily.DecisionBDH`)**: for symmetric pairings
   `P.G₁ = P.G₀.self`, under `PairingGroupFamily.DecisionBDH`, `(afghLevel1PreKeyGen P d,
   afghLevel1PreEncryptEncoded P d)` and its bitwise word scheme satisfy `INDCPAOn` and
   `WordINDCPAOracle` when `(pkB, skC, pkC, rk_{C → B})` is published for an honest target
   delegatee `B` and one fixed corrupted delegator `C`; single-key level-1 security follows by
   projection.
3. **`AFGH` Level 2 (`Cslib.Crypto.ProxyReEncryption.InvDBDH`)**: for any `PairingGroupFamily` `P`
   (without requiring pairing symmetry `P.G₁ = P.G₀.self`; note, however, that `AFGH` decryption
   and re-encryption correctness in `Scheme.lean` only hold for symmetric pairings
   `P.G₁ = P.G₀.self`), hardness of the novel inverse-exponent assumption `InvDBDH` implies IND-CPA
   security for `(afghLevel2PreKeyGen P d, afghLevel2PreEncryptEncoded P d)` and its bitwise word
   scheme when `(pkA, pkB, rk_{A → B})` is published for two fixed honest parties, and single-key
   level-2 security follows by projection. Under `pk = α • g₀`, a level-2 ciphertext
   `(r • (α • g₀), m + r • gT)` rewrites (for `α ≠ 0`, setting `ρ = r * α`) as
   `(ρ • g₀, m + ρ • (α⁻¹ • gT))`, so `afghL2InvDBDHDistinguisher` reduces breaking `AFGH` level-2
   IND-CPA to breaking `InvDBDH` (up to the `1 / order` and `2⁻ⁿ` exponent-sampling gaps; no
   converse is proved here, since `ρ` is hidden inside the ciphertext whereas `InvDBDH` fixes
   `ρ = 1`).

Inverse group-order negligibility comes directly from `DDH.negligible_inv_order`
(`CslibFrontier/Crypto/Computational/DiffieHellman/Order.lean`), `DecisionBDH.negligible_inv_order`
(`CslibFrontier/Crypto/Computational/Pairing/Assumptions.lean`), and `InvDBDH.negligible_inv_order`,
so no separate group-order decay hypothesis is needed.

## Main definitions

* `Cslib.Crypto.ProxyReEncryption.InvDBDHInput`, `Cslib.Crypto.ProxyReEncryption.encInvDBDHInput`,
  `Cslib.Crypto.ProxyReEncryption.InvDBDHDistinguisher`,
  `Cslib.Crypto.ProxyReEncryption.invDbdhRealExperiment`,
  `Cslib.Crypto.ProxyReEncryption.invDbdhRandomExperiment`,
  `Cslib.Crypto.ProxyReEncryption.invDbdhRealGame`,
  `Cslib.Crypto.ProxyReEncryption.invDbdhRandomGame`,
  `Cslib.Crypto.ProxyReEncryption.InvDBDH`: the novel inverse-exponent assumption for `AFGH`
  level-2 security.
* `Cslib.Crypto.ProxyReEncryption.bbsPreWordEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.afghLevel1PreWordEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.afghLevel2PreWordEncrypt`: multi-bit bitwise encryption under the
  fixed-party published-re-key bundles.
* `Cslib.Crypto.ProxyReEncryption.bbsSingleMsgWordGame`,
  `Cslib.Crypto.ProxyReEncryption.bbsSingleMsgDDHDistinguisher`: word-level fixed-message
  single-ciphertext `BBS` hiding game over arbitrary group-parameter setup laws and its certified
  `DDH` distinguisher twin of `ddhToBbsSingleMsg`.

## Main results

* `Cslib.Crypto.ProxyReEncryption.InvDBDH.negligible_expected_inv_order`,
  `Cslib.Crypto.ProxyReEncryption.InvDBDH.negligible_inv_order`: inverse group-order negligibility
  under `InvDBDH`.
* `Cslib.Crypto.ProxyReEncryption.indcpaOn_bbsPreEncryptEncoded`,
  `Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_bbsPreWordEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.indcpaOn_bbsEncryptEncoded`,
  `Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_bbsWordEncrypt`: encoded and single-challenge
  CPA-oracle word IND-CPA security for `BBS` under `DDH` (with one published re-key and single-key).
* `Cslib.Crypto.ProxyReEncryption.isPPT_ddhToBbsSingleMsg`,
  `Cslib.Crypto.ProxyReEncryption.negligible_bbsSingleMsgExperiment_of_ddh`: direct uniform
  strict-PPT certification of `ddhToBbsSingleMsg` and asymptotic fixed-message hiding for the
  ideal-sampling typed `bbsSingleMsgExperiment` under `PrimeOrderGroupFamily.DDH`.
* `Cslib.Crypto.ProxyReEncryption.isPPT_bbsSingleMsgDDHDistinguisher`,
  `Cslib.Crypto.ProxyReEncryption.advantage_bbsSingleMsgWordGame_le_ddh`,
  `Cslib.Crypto.ProxyReEncryption.negligible_bbsSingleMsgWordGame_of_ddh`: uniform strict-PPT
  certification, concrete `DDH` bound, and asymptotic fixed-message single-ciphertext hiding step
  for `BBS` over arbitrary setup laws `setup` under `PrimeOrderGroupFamily.DDH`.
* `Cslib.Crypto.ProxyReEncryption.indcpaOn_afghLevel1PreEncryptEncoded`,
  `Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_afghLevel1PreWordEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.indcpaOn_afghEncrypt₁Encoded`,
  `Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_afghWordEncrypt₁`: encoded and single-challenge
  CPA-oracle word IND-CPA security for `AFGH` level 1 under `DecisionBDH` for symmetric pairings.
* `Cslib.Crypto.ProxyReEncryption.indcpaOn_afghLevel2PreEncryptEncoded_of_invDBDH`,
  `Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_afghLevel2PreWordEncrypt_of_invDBDH`,
  `Cslib.Crypto.ProxyReEncryption.indcpaOn_afghEncrypt₂Encoded_of_invDBDH`,
  `Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_afghWordEncrypt₂_of_invDBDH`: encoded and
  single-challenge CPA-oracle word IND-CPA security for `AFGH` level 2 implied by `InvDBDH`
  (while decryption and re-encryption correctness in `Scheme.lean` require `P.G₁ = P.G₀.self`).
-/

public section

namespace Cslib.Crypto.ProxyReEncryption

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF PrimeOrderGroupFamily PairingGroupFamily

attribute [local fun_prop] ComputableInPolyTime.binary_modInv'
  PrimeOrderGroupFamily.isPPTOn_sampleExp PrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp
  PrimeOrderGroupFamily.computableInPolyTime_encodeBit
  PairingGroupFamily.computableInPolyTime_pairEncoded

/-! ### Shared PMF, uniform-bijection, and `INDCPAOn` reduction helpers -/

section Helpers

/-- Generic bit-guessing reduction wrapper: runs `adversary.choose n pk`, filters by `valid`,
constructs a challenge ciphertext via `mkCt` on `if bit then m₁ else m₀`, and runs
`adversary.guess`. -/
private noncomputable def runCPAOnReduction {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (bit : Bool)
    (adversary : AdversaryOf Msg) (pk : List Bool) (n : ℕ)
    (mkCt : Msg → ProbComp (List Bool)) : ProbComp Bool := do
  let choice ← adversary.choose n pk
  if valid n pk choice.msg₀ choice.msg₁ then
    let ct ← mkCt (if bit then choice.msg₁ else choice.msg₀)
    adversary.guess n choice.state ct
  else pure false

private noncomputable def runCPAOnGame {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (bit : Bool)
    (adversary : AdversaryOf Msg) (pk : List Bool) (n : ℕ)
    (ctLaw : Msg → PMF (List Bool)) : Game :=
  (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
    if valid n pk choice.msg₀ choice.msg₁ then
      (ctLaw (if bit then choice.msg₁ else choice.msg₀)).bind fun ct =>
        ProbComp.eval (adversary.guess n choice.state ct)
    else PMF.pure false

private theorem eval_runCPAOnReduction {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (bit : Bool)
    (adversary : AdversaryOf Msg) (pk : List Bool) (n : ℕ)
    (mkCt : Msg → ProbComp (List Bool)) :
    ProbComp.eval (runCPAOnReduction valid bit adversary pk n mkCt) =
      runCPAOnGame valid bit adversary pk n (fun m => ProbComp.eval (mkCt m)) := by
  simp only [runCPAOnReduction, runCPAOnGame, pmf_norm, apply_ite ProbComp.eval]

private theorem eval_gameOn_eq_bind_runCPAOnGame {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn valid keyGen encrypt adversary bit n) =
      ((ProbComp.eval (keyGen n)).map Prod.fst).bind fun pk =>
        runCPAOnGame valid bit adversary pk n fun m => ProbComp.eval (encrypt n pk m) := by
  simp only [gameOn, runCPAOnGame, pmf_norm, apply_ite ProbComp.eval]

private theorem runCPAOnGame_bind_right {Msg α : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (bit : Bool)
    (adversary : AdversaryOf Msg) (pk : List Bool) (n : ℕ)
    (p : PMF α) (ctLaw : Msg → α → PMF (List Bool)) :
    runCPAOnGame valid bit adversary pk n (fun m => p.bind (ctLaw m)) =
      p.bind fun x => runCPAOnGame valid bit adversary pk n (fun m => ctLaw m x) := by
  simp only [runCPAOnGame]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun choice _ => ?_
  by_cases hv : valid n pk choice.msg₀ choice.msg₁ = true
  · simp only [hv, ↓reduceIte, PMF.bind_bind]
  · simp [hv, PMF.bind_const]

private theorem runCPAOnGame_bind_sampleExp
    (valid : ℕ → List Bool → List Bool → List Bool → Bool) (bit : Bool)
    (adversary : AdversaryOf (List Bool)) (pk : List Bool) (n : ℕ)
    {enc : List Bool → ProbComp (List Bool)} {F : PrimeOrderGroupFamily} {d : F.Desc}
    {ctOf : List Bool → ℕ → List Bool}
    (henc : ∀ m, ProbComp.eval (enc m) =
      (ProbComp.eval (F.sampleExp n d)).bind fun r => PMF.pure (ctOf m r)) :
    runCPAOnGame valid bit adversary pk n (fun m => ProbComp.eval (enc m)) =
      (ProbComp.eval (F.sampleExp n d)).bind fun r =>
        runCPAOnGame valid bit adversary pk n fun m => PMF.pure (ctOf m r) := by
  trans runCPAOnGame valid bit adversary pk n fun m =>
      (ProbComp.eval (F.sampleExp n d)).bind fun r => PMF.pure (ctOf m r)
  · congr 1
    exact funext henc
  · exact runCPAOnGame_bind_right valid bit adversary pk n (ProbComp.eval (F.sampleExp n d)) _

private theorem runCPAOnGame_bind_uniform_hide (F : PrimeOrderGroupFamily) (d : F.Desc)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (adversary : AdversaryOf (List Bool)) (pk : List Bool) (n : ℕ)
    (hsound : ∀ m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (F.encode d) ∧ m₁ ∈ Set.range (F.encode d))
    {c : ZMod (F.order d)} (hc : c ≠ 0) (wrap : List Bool → PMF (List Bool)) (bit : Bool) :
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun x =>
      runCPAOnGame valid bit adversary pk n fun m =>
        wrap (F.add (d, m, F.encode d ((c * x) • F.generator d)))) =
      (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
        if valid n pk choice.msg₀ choice.msg₁ then
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
            (wrap (F.encode d (y • F.generator d))).bind fun ct =>
              ProbComp.eval (adversary.guess n choice.state ct)
        else PMF.pure false := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [runCPAOnGame]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun choice _ => ?_
  by_cases hv : valid n pk choice.msg₀ choice.msg₁ = true
  · simp only [hv, ↓reduceIte]
    obtain ⟨⟨e₀, he₀⟩, ⟨e₁, he₁⟩⟩ :=
      hsound choice.msg₀ choice.msg₁ hv
    let e := if bit then e₁ else e₀
    have he :
        (if bit then choice.msg₁ else choice.msg₀) = F.encode d e := by
      cases bit <;> simp [e, he₀, he₁]
    simp only [he, F.add_encode]
    simpa only [Equiv.mulLeft₀_apply, add_comm e] using
      (Probability.PMF.uniformOfFintype_bind_equiv (Equiv.mulLeft₀ c hc) fun y =>
        (wrap (F.encode d (y • F.generator d + e))).bind fun ct =>
          ProbComp.eval (adversary.guess n choice.state ct)).trans
        (F.uniform_smul_generator_add d e fun g =>
          (wrap (F.encode d g)).bind fun ct =>
            ProbComp.eval (adversary.guess n choice.state ct))
  · simp [hv, PMF.bind_const]

private theorem advantage_uniform_hide_ne_zero_le (F : PrimeOrderGroupFamily) (d : F.Desc)
    {α : Type*} (outer : PMF α) (pkOf : α → List Bool)
    (wrap : ZMod (F.order d) → α → List Bool → PMF (List Bool))
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (adversary : AdversaryOf (List Bool)) (n : ℕ)
    (hsound : ∀ pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (F.encode d) ∧ m₁ ∈ Set.range (F.encode d)) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
        outer.bind fun x =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
            runCPAOnGame valid false adversary (pkOf x) n fun m =>
              wrap c x (F.add (d, m, F.encode d ((c * γ) • F.generator d))))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
        outer.bind fun x =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
            runCPAOnGame valid true adversary (pkOf x) n fun m =>
              wrap c x (F.add (d, m, F.encode d ((c * γ) • F.generator d)))) ≤
      (F.order d : ℝ≥0)⁻¹ := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simpa only [Finset.card_singleton, Nat.cast_one, ZMod.card, one_div] using
    Game.advantage_bind_uniformOfFintype_of_notMem_le ({0} : Finset (ZMod (F.order d)))
      (fun c => outer.bind fun x => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
        runCPAOnGame valid false adversary (pkOf x) n fun m =>
          wrap c x (F.add (d, m, F.encode d ((c * γ) • F.generator d))))
      (fun c => outer.bind fun x => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
        runCPAOnGame valid true adversary (pkOf x) n fun m =>
          wrap c x (F.add (d, m, F.encode d ((c * γ) • F.generator d))))
      fun c hc => PMF.bind_congr_on_support _ _ _ fun x _ => by
        have hc0 : c ≠ 0 := by simpa only [Finset.mem_singleton] using hc
        exact (runCPAOnGame_bind_uniform_hide F d adversary (pkOf x) n (hsound (pkOf x)) hc0
          (wrap c x) false).trans
          (runCPAOnGame_bind_uniform_hide F d adversary (pkOf x) n (hsound (pkOf x)) hc0
            (wrap c x) true).symm

private theorem isPPTOn_runCPAOnReduction {Chall Msg : Type} {encC : Chall ↪ List Bool}
    {encMsg : Msg ↪ List Bool}
    {sec : Chall → ℕ} {pk : Chall → List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {bit : Bool}
    {adversary : AdversaryOf Msg}
    {mkCt : Chall → Msg → ProbComp (List Bool)}
    (hsec : ComputableInPolyTime sec encC encUnary)
    (hpk : ComputableInPolyTime pk encC encBits)
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × Msg × Msg => valid p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encChallengePairInput encMsg) encBool)
    (hmkCt : IsPPTOn (encProd encC encMsg) encBits fun x => mkCt x.1 x.2)
    (hA : adversary.IsPPT encMsg) :
    IsPPTOn encC encBool fun x =>
      runCPAOnReduction valid bit adversary (pk x) (sec x) (mkCt x) := by
  have hchoose := hA.choose.on
  have hguess := hA.guess
  dsimp only [encChallengePairInput] at hvalid hchoose hguess ⊢
  cases bit <;> dsimp only [runCPAOnReduction] <;>
    realize_ppt

private theorem isPPTOn_mkPkRunCPAOn {Chall : Type} {encC : Chall ↪ List Bool}
    {sec : Chall → ℕ} {mkPk : Chall → ProbComp (List Bool)}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {bit : Bool}
    {adversary : AdversaryOf (List Bool)}
    {mkCt : Chall → List Bool → ProbComp (List Bool)}
    (hsec : ComputableInPolyTime sec encC encUnary)
    (hmkPk : IsPPTOn encC encBits mkPk)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hmkCt : IsPPTOn (encProd encC encBits) encBits fun p => mkCt p.1 p.2)
    (hA : adversary.IsPPT encBits) :
    IsPPTOn encC encBool (fun x => do
      let pk ← mkPk x
      runCPAOnReduction valid bit adversary pk (sec x) (mkCt x)) := by
  have hrun : IsPPTOn (encProd encC encBits) encBool (fun p =>
      runCPAOnReduction valid bit adversary p.2 (sec p.1) (mkCt p.1)) :=
    isPPTOn_runCPAOnReduction (by realize_ppt) (by realize_ppt) hvalid
      (hmkCt.preprocess (prepare := fun p : (Chall × List Bool) × List Bool => (p.1.1, p.2))
        (by realize_ppt)) hA
  realize_ppt

private theorem advantage_indcpaOn_of_symmetric_hop (gF gT rF rT iF iT : Game)
    {B R : ℝ≥0} (hRF : Game.advantage gF rF ≤ B) (hRT : Game.advantage gT rT ≤ B)
    (hI : Game.advantage iF iT ≤ R) :
    Game.advantage gF gT ≤ Game.advantage rF iF + Game.advantage rT iT + (R + (B + B)) := by
  game_trans [rF, iF, iT, rT] using [hRF, le_rfl, hI, le_rfl, hRT]

private theorem indcpaOn_of_symmetric_reduction
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (adv : AdversaryOf (List Bool))
    (realG randG : Bool → ℕ → Game) {B R : ℕ → ℝ≥0}
    (hB : Negligible B) (hR : Negligible R)
    (hReal : ∀ bit n, Game.advantage (ProbComp.eval (gameOn valid keyGen encrypt adv bit n))
      (realG bit n) ≤ B n)
    (hRand : ∀ n, Game.advantage (randG false n) (randG true n) ≤ R n)
    (hF : Negligible fun n => Game.advantage (realG false n) (randG false n))
    (hT : Negligible fun n => Game.advantage (realG true n) (randG true n)) :
    Negligible (Encryption.advantage (gameOn valid keyGen encrypt adv)) := by
  negligible using fun n =>
    advantage_indcpaOn_of_symmetric_hop _ _ _ _ _ _ (hReal false n) (hReal true n) (hRand n)

/-- Project single-key `INDCPAOn` security directly from a published-re-key bundle whose
`undelimit` marginal equals `keyGen`'s public-key marginal. -/
private theorem indcpaOn_of_undelimit_pkBundle
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen preKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {enc : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hmarg : ∀ n, (ProbComp.eval (preKeyGen n)).map (undelimit ∘ Prod.fst) =
      (ProbComp.eval (keyGen n)).map Prod.fst)
    (hpre : INDCPAOn (fun n pk m₀ m₁ => valid n (undelimit pk) m₀ m₁) encBits preKeyGen
      (fun n pk m => enc n (undelimit pk) m)) :
    INDCPAOn valid encBits keyGen enc := by
  intro adv hA
  let advPre : AdversaryOf (List Bool) :=
    { choose := fun n pk => adv.choose n (undelimit pk)
      guess := adv.guess }
  have hAPre : advPre.IsPPT encBits :=
    ⟨hA.choose.on.preprocess (prepare := fun p : ℕ × List Bool => (p.1, undelimit p.2))
      (by realize_ppt), hA.guess⟩
  have hgame (bit : Bool) (n : ℕ) :
      ProbComp.eval (gameOn valid keyGen enc adv bit n) =
        ProbComp.eval (gameOn (fun n pk m₀ m₁ => valid n (undelimit pk) m₀ m₁)
          preKeyGen (fun n pk m => enc n (undelimit pk) m) advPre bit n) := by
    rw [eval_gameOn_eq_bind_runCPAOnGame, eval_gameOn_eq_bind_runCPAOnGame, ← hmarg n,
      PMF.bind_map, PMF.bind_map]
    rfl
  simpa only [Encryption.advantage, hgame false, hgame true] using hpre advPre hAPre

private theorem computableInPolyTime_valid_undelimit
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool) :
    ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n (undelimit pk) m₀ m₁)
      (encChallengePairInput encBits) encBool := by
  dsimp only [encChallengePairInput] at hvalid ⊢
  realize_ppt

private theorem bbs_rekey_eq_val {q a b : ℕ} (hq : q.Prime) (ha1 : 1 ≤ a) (haq : a < q) :
    BinaryGcd.modInv a q * b % q = ((a : ZMod q)⁻¹ * (b : ZMod q)).val := by
  have hcast : ((BinaryGcd.modInv a q * b % q : ℕ) : ZMod q) = (a : ZMod q)⁻¹ * (b : ZMod q) := by
    rw [ZMod.natCast_mod, Nat.cast_mul, BinaryGcd.natCast_modInv_eq_inv_of_prime hq ha1 haq]
  rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ hq.pos)]

/-- Shared re-key bundle simulation hop for `BBS` and `AFGH` level 2: replacing independent
`b ← sampleNonzeroExp` and `rk = a⁻¹ * b` with `rk ← sampleExp` and `b = a * rk` costs at most
`((F.order d)⁻¹ + 1 / 2 ^ n) + 1 / 2 ^ n`. -/
private theorem advantage_rekey_bundle_sim_le (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (K : ZMod (F.order d) → ZMod (F.order d) → ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
          K (a : ZMod (F.order d)) (b : ZMod (F.order d))
            ((a : ZMod (F.order d))⁻¹ * (b : ZMod (F.order d))))
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleExp n d)).bind fun rkRaw =>
          K (a : ZMod (F.order d))
            ((a : ZMod (F.order d)) * (rkRaw : ZMod (F.order d)))
            (rkRaw : ZMod (F.order d))) ≤
      ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n) + 1 / 2 ^ n := by
  peel_binds a
  have hane := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d a_mem
  have hbij :
      (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun t =>
        K (a : ZMod (F.order d)) ((a : ZMod (F.order d)) * t) t) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun b =>
        K (a : ZMod (F.order d)) b ((a : ZMod (F.order d))⁻¹ * b)) := by
    let e : ZMod (F.order d) ≃ ZMod (F.order d) :=
      have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
      Equiv.mulLeft₀ (a : ZMod (F.order d)) hane
    relabel_uniform e with t
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    simp only [e, Equiv.mulLeft₀_apply, inv_mul_cancel_left₀ hane]
  have h2 :
      Game.advantage
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          K (a : ZMod (F.order d)) b ((a : ZMod (F.order d))⁻¹ * b))
        ((ProbComp.eval (F.sampleExp n d)).bind fun rkRaw =>
          K (a : ZMod (F.order d))
            ((a : ZMod (F.order d)) * (rkRaw : ZMod (F.order d)))
            (rkRaw : ZMod (F.order d))) ≤ 1 / 2 ^ n := by
    rw [← hbij, Game.advantage_comm]
    exact F.advantage_bind_sampleExp_le n d fun t =>
      K (a : ZMod (F.order d)) ((a : ZMod (F.order d)) * t) t
  game_trans [(PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
      K (a : ZMod (F.order d)) b ((a : ZMod (F.order d))⁻¹ * b)] using
    [F.advantage_bind_sampleNonzeroExp_le n d fun b =>
        K (a : ZMod (F.order d)) b ((a : ZMod (F.order d))⁻¹ * b), h2]

private def validGroupBit (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ) (_ : List Bool)
    (m₀ m₁ : List Bool) : Bool :=
  decide (m₀ = F.encodeBit (d n) false ∨ m₀ = F.encodeBit (d n) true) &&
    decide (m₁ = F.encodeBit (d n) false ∨ m₁ = F.encodeBit (d n) true)

private theorem computableInPolyTime_validGroupBit {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool =>
      validGroupBit F d p.1 p.2.1 p.2.2.1 p.2.2.2) (encChallengePairInput encBits) encBool := by
  have := F.computableInPolyTime_encodeBit
  realize_ppt [validGroupBit, encChallengePairInput]

private theorem sound_validGroupBit {F : PrimeOrderGroupFamily} (d : ℕ → F.Desc)
    (n : ℕ) (pk m₀ m₁ : List Bool) (hv : validGroupBit F d n pk m₀ m₁ = true) :
    m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n)) := by
  simp only [validGroupBit, Bool.and_eq_true, decide_eq_true_eq,
    F.encodeBit_eq_encode_bitElement] at hv
  constructor
  · rcases hv.1 with rfl | rfl <;> exact ⟨_, rfl⟩
  · rcases hv.2 with rfl | rfl <;> exact ⟨_, rfl⟩

private theorem indcpaBit_of_indcpaOn_encoded
    {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encEncoded : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (henc : ∀ valid : ℕ → List Bool → List Bool → List Bool → Bool,
      ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool =>
        valid p.1 p.2.1 p.2.2.1 p.2.2.2) (encChallengePairInput encBits) encBool →
      (∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
        m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n))) →
      INDCPAOn valid encBits keyGen encEncoded) :
    INDCPA keyGen (fun n pk b => encEncoded n pk (F.encodeBit (d n) b)) := by
  have hEnc := henc (validGroupBit F d) (computableInPolyTime_validGroupBit hd)
    (sound_validGroupBit d)
  intro adv hA
  let advEnc : AdversaryOf (List Bool) :=
    { choose := fun n pk => (fun c =>
          { msg₀ := F.encodeBit (d n) c.msg₀,
            msg₁ := F.encodeBit (d n) c.msg₁, state := c.state }) <$> adv.choose n pk
      guess := adv.guess }
  have hAEnc : advEnc.IsPPT encBits := by
    refine ⟨hA.choose.on.map_with ?_, hA.guess⟩
    have := F.computableInPolyTime_encodeBit
    realize_ppt
  have hgame (bit : Bool) (n : ℕ) :
      ProbComp.eval (game keyGen (fun n pk b => encEncoded n pk (F.encodeBit (d n) b))
        adv bit n) =
        ProbComp.eval (gameOn (validGroupBit F d) keyGen encEncoded advEnc bit n) := by
    simp only [game, gameOn, advEnc, pmf_norm, apply_ite ProbComp.eval]
    refine PMF.bind_congr_on_support _ _ _ fun keys _ =>
      PMF.bind_congr_on_support _ _ _ fun choice _ => ?_
    have hv : validGroupBit F d n keys.1 (F.encodeBit (d n) choice.msg₀)
        (F.encodeBit (d n) choice.msg₁) = true := by
      cases hm0 : choice.msg₀ <;> cases hm1 : choice.msg₁ <;>
        simp [validGroupBit]
    rw [hv]
    cases bit <;> simp
  simpa only [Encryption.advantage, hgame false, hgame true] using hEnc advEnc hAEnc

private theorem wordINDCPAOracle_of_indcpaOn_encoded
    {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encEncoded : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hkg : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencBit : IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => encEncoded x.1 x.2.1 (F.encodeBit (d x.1) x.2.2)))
    (henc : ∀ valid : ℕ → List Bool → List Bool → List Bool → Bool,
      ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool =>
        valid p.1 p.2.1 p.2.2.1 p.2.2.2) (encChallengePairInput encBits) encBool →
      (∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
        m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n))) →
      INDCPAOn valid encBits keyGen encEncoded) :
    WordINDCPAOracle keyGen
      (bitwiseEncrypt fun n pk b => encEncoded n pk (F.encodeBit (d n) b)) :=
  ((indcpaBit_of_indcpaOn_encoded hd henc).wordINDCPA_bitwiseEncrypt hkg hencBit).wordINDCPAOracle
    (isPPTOn_bitwiseEncrypt hencBit)

end Helpers

/-! ### Novel inverse-exponent assumption `InvDBDH` for `AFGH` level-2 security -/

/-- The input of an `InvDBDH` distinguisher: security parameter `n`, group parameters `d`, base
public key element `u₀ : P.G₀.Carrier d`, and candidate target element `z : P.GT.Carrier d`. -/
structure InvDBDHInput (P : PairingGroupFamily) where
  /-- Security parameter passed in unary. -/
  secParam : ℕ
  /-- Pairing group description. -/
  groupParameters : P.G₀.Desc
  /-- Public element `α • g₀`. -/
  basePublic : P.G₀.Carrier groupParameters
  /-- Candidate target element (`α⁻¹ • gT` in real, independent `δ • gT` in random). -/
  candidateTarget : P.GT.Carrier groupParameters

/-- Framing encoding of `InvDBDHInput P`. -/
enc_structure encInvDBDHInput (P : PairingGroupFamily) : InvDBDHInput P where
  secParam : encUnary, groupParameters : P.G₀.encDesc,
  basePublic : (P.G₀.encode groupParameters) using (P.G₀.encode_injective groupParameters),
  candidateTarget : (P.GT.encode groupParameters) using (P.GT.encode_injective groupParameters)

/-- Distinguisher for `InvDBDH`. -/
abbrev InvDBDHDistinguisher (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → P.GT.Carrier d → ProbComp Bool

/-- Uniform strict-PPT predicate on `InvDBDHDistinguisher P`. -/
@[expose] def InvDBDHDistinguisher.IsPPT {P : PairingGroupFamily}
    (distinguisher : InvDBDHDistinguisher P) : Prop :=
  IsPPTOn (encInvDBDHInput P) encBool fun x =>
    distinguisher x.secParam x.groupParameters x.basePublic x.candidateTarget

/-- Real experiment of `InvDBDH` inside one group `d`: draws `α ← ZMod (P.G₀.order d)` uniformly
and runs `D` on `(α • g₀, α⁻¹ • gT)` (where `0⁻¹ = 0`). -/
@[expose] noncomputable def invDbdhRealExperiment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : P.G₀.Carrier d → P.GT.Carrier d → ProbComp Bool) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
    ProbComp.eval (D (α • P.G₀.generator d) (α⁻¹ • P.GT.generator d))

/-- Random experiment of `InvDBDH` inside one group `d`: draws independent `α, δ ← ZMod q` and
runs `D` on `(α • g₀, δ • gT)`. -/
@[expose] noncomputable def invDbdhRandomExperiment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : P.G₀.Carrier d → P.GT.Carrier d → ProbComp Bool) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
      ProbComp.eval (D (α • P.G₀.generator d) (δ • P.GT.generator d))

/-- Real `InvDBDH` game averaged over `setup n`. -/
@[expose] noncomputable def invDbdhRealGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (D : InvDBDHDistinguisher P) (n : ℕ) : Game :=
  (setup n).bind fun d => invDbdhRealExperiment P d (D n d)

/-- Random `InvDBDH` game averaged over `setup n`. -/
@[expose] noncomputable def invDbdhRandomGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (D : InvDBDHDistinguisher P) (n : ℕ) : Game :=
  (setup n).bind fun d => invDbdhRandomExperiment P d (D n d)

/-- The Decisional Inverse Bilinear Diffie–Hellman assumption (`InvDBDH`) for pairing family `P`
and setup law `setup`: every uniform strict-PPT distinguisher has negligible advantage separating
`(1ⁿ, d, α • g₀, α⁻¹ • gT)` from `(1ⁿ, d, α • g₀, δ • gT)` for uniform `α, δ ← ZMod (order d)`
(with `0⁻¹ = 0` in `ZMod (order d)`).

This assumption is novel to this library:
* **Relation to `q`-DBDHI and `PairingGroupFamily.DecisionBDH`:** it is the `degree = 1`
  specialization of `PairingGroupFamily.QDBDHI` with `α • g₁` omitted, matching the symmetric
  `1`-DBDHI target problem of Dodis and Yampolskiy (PKC 2005) when `G₀ = G₁` and `setup` is
  efficiently samplable, up to including `α = 0` via `0⁻¹ = 0`. No implication to or from
  `PairingGroupFamily.DecisionBDH` is proved here.
* **Plausibility:** in the generic bilinear group model on cryptographic pairing families with
  efficiently samplable nondegenerate `setup`, pairing `g₀` or `α • g₀` with `g₁` produces only
  target-group multiples `c₀ • gT + c₁ • (α • gT)` of degree at most `1` in `α`, never `α⁻¹ • gT`.
* **`InvDBDH` hardness implies `AFGH` level-2 IND-CPA:** under `pk = α • g₀`, a level-2
  ciphertext `(r • (α • g₀), m + r • gT)` rewrites via `ρ = r * α` (for `α ≠ 0`) as
  `(ρ • g₀, m + ρ • (α⁻¹ • gT))`, so `afghL2InvDBDHDistinguisher` reduces breaking `AFGH` level-2
  IND-CPA to distinguishing `InvDBDH` (one-way up to the `1 / order` and `2⁻ⁿ` exponent-sampling
  gaps). No converse is proved here, because `ρ` is hidden inside the ciphertext whereas `InvDBDH`
  fixes `ρ = 1`. Note also that while `InvDBDH` and the level-2 IND-CPA reduction hold for any
  `PairingGroupFamily`, `AFGH` decryption and re-encryption correctness in `Scheme.lean` only hold
  for symmetric pairings (`P.G₁ = P.G₀.self`). -/
@[expose] def InvDBDH (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  Game.Indistinguishable (invDbdhRealGame P setup) (invDbdhRandomGame P setup)
    InvDBDHDistinguisher.IsPPT

/-- Private identity test for `InvDBDH`: accepts iff `u = 0` and `z = 0`. -/
private def invDbdhIdentityTest (P : PairingGroupFamily) : InvDBDHDistinguisher P :=
  fun _ _ u z => pure (decide (u = 0) && decide (z = 0))

private theorem isPPT_invDbdhIdentityTest (P : PairingGroupFamily) :
    (invDbdhIdentityTest P).IsPPT := by
  refine (by realize_ppt : IsPPTOn (encInvDBDHInput P) encBool fun x =>
    pure (decide (P.G₀.encode x.groupParameters x.basePublic =
        P.G₀.encode x.groupParameters 0) &&
      decide (P.GT.encode x.groupParameters x.candidateTarget =
        P.GT.encode x.groupParameters 0))).congr fun x => by
    simp only [invDbdhIdentityTest, ProbComp.eval_pure,
      (P.G₀.encode_injective _).eq_iff, (P.GT.encode_injective _).eq_iff]

/-- Helper deriving negligible expected inverse group order from `InvDBDH` over arbitrary `setup`.
-/
theorem InvDBDH.negligible_expected_inv_order {P : PairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} (hInv : InvDBDH P setup) :
    Negligible fun n => (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  have hadv := hInv (invDbdhIdentityTest P) (isPPT_invDbdhIdentityTest P)
  have hbound : ∀ n, (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      2 * Game.advantage (invDbdhRealGame P setup (invDbdhIdentityTest P) n)
        (invDbdhRandomGame P setup (invDbdhIdentityTest P) n) := by
    intro n
    refine P.G₀.expected_inv_order_le_two_mul_advantage_of_inv_sq (setup n) _ _
      (fun d => ?_) (fun d => ?_)
    · simp only [invDbdhRealExperiment, invDbdhIdentityTest, ProbComp.eval_pure, smul_eq_zero,
        P.G₀.generator_ne_zero, P.GT.generator_ne_zero, or_false, inv_eq_zero,
        ← Bool.decide_and, and_self]
      simpa only [ZMod.card, eq_comm (a := (0 : ZMod (P.G₀.order d)))] using
        Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod (P.G₀.order d))
    · simp only [invDbdhRandomExperiment, invDbdhIdentityTest, ProbComp.eval_pure, smul_eq_zero,
        P.G₀.generator_ne_zero, P.GT.generator_ne_zero, or_false]
      rw [Probability.PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true,
        PMF.uniformOfFintype_apply, ZMod.card]
  negligible using hbound

/-- Helper deriving negligible `(P.G₀.order (d n))⁻¹` from `InvDBDH` on `fun n => PMF.pure (d n)`.
-/
theorem InvDBDH.negligible_inv_order {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hInv : InvDBDH P fun n => PMF.pure (d n)) :
    Negligible fun n => (P.G₀.order (d n) : ℝ≥0)⁻¹ := by
  refine hInv.negligible_expected_inv_order.congr fun n => ?_
  simp [PMF.pure_apply]

/-! ### `BBS` IND-CPA security under `DDH` (one published re-key and single-key) -/

section BBS

private noncomputable def bbsPreMkPk (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (u : F.Carrier d) : ProbComp (List Bool) := do
  let rkRaw ← F.sampleExp n d
  let rkMod := rkRaw % F.order d
  let pkA := encProd F.encDesc encBits (d, F.encode d u)
  let pkB := encProd F.encDesc encBits (d, F.smul (d, rkMod, F.encode d u))
  return encPreTriple (pkA, pkB, encNat rkMod)

private noncomputable def bbsDDHDistinguisher (F : PrimeOrderGroupFamily)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) : F.DDHDistinguisher :=
  fun n d u v w => do
    let pk ← bbsPreMkPk F n d u
    runCPAOnReduction valid bit adversary pk n fun m =>
      pure (encProd encBits encBits (F.encode d w, F.add (d, m, F.encode d v)))

private theorem isPPT_bbsDDHDistinguisher (F : PrimeOrderGroupFamily)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {adversary : AdversaryOf (List Bool)} {bit : Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hA : adversary.IsPPT encBits) :
    (bbsDDHDistinguisher F valid adversary bit).IsPPT :=
  isPPTOn_mkPkRunCPAOn (by realize_ppt) (by realize_ppt [bbsPreMkPk, encPreTriple]) hvalid
    (by realize_ppt) hA

private theorem ddhRandomGame_bbsDDHDistinguisher_eq (F : PrimeOrderGroupFamily)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {d : ℕ → F.Desc}
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n)))
    (adversary : AdversaryOf (List Bool)) (n : ℕ) :
    F.ddhRandomGame (fun k => PMF.pure (d k))
      (bbsDDHDistinguisher F valid adversary false) n =
    F.ddhRandomGame (fun k => PMF.pure (d k))
      (bbsDDHDistinguisher F valid adversary true) n := by
  let q := F.order (d n)
  let U := PMF.uniformOfFintype (ZMod q)
  have hside (bit : Bool) :
      F.ddhRandomGame (fun k => PMF.pure (d k))
        (bbsDDHDistinguisher F valid adversary bit) n =
      U.bind fun α => U.bind fun γ =>
        (ProbComp.eval (bbsPreMkPk F n (d n) (α • F.generator (d n)))).bind fun pk =>
          (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
            if valid n pk choice.msg₀ choice.msg₁ then
              U.bind fun y => ProbComp.eval (adversary.guess n choice.state
                (encProd encBits encBits (F.encode (d n) (γ • F.generator (d n)),
                  F.encode (d n) (y • F.generator (d n)))))
            else PMF.pure false := by
    trans U.bind fun α => U.bind fun γ =>
        (ProbComp.eval (bbsPreMkPk F n (d n) (α • F.generator (d n)))).bind fun pk =>
          U.bind fun β => runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits
            encBits (F.encode (d n) (γ • F.generator (d n)),
              F.add (d n, m, F.encode (d n) (β • F.generator (d n)))))
    · simp only [PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup_pure,
        eval_ddhRandomExperiment, bbsDDHDistinguisher, pmf_norm, eval_runCPAOnReduction, U]
      pmf_swap
    · peel_binds α γ pk
      have : Fact q.Prime := ⟨F.prime_order (d n)⟩
      simpa only [one_mul, PMF.pure_bind] using
        runCPAOnGame_bind_uniform_hide F (d n) adversary pk n (hsound n pk)
          (c := (1 : ZMod q)) one_ne_zero (fun c₂ => PMF.pure (encProd encBits encBits
            (F.encode (d n) (γ • F.generator (d n)), c₂))) bit
  rw [hside false, hside true]

private noncomputable def bbsPreKernel (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (α bZ rkZ β : ZMod (F.order (d n))) : Game :=
  let pkA := encProd F.encDesc encBits (d n, F.encode (d n) (α • F.generator (d n)))
  let pkB := encProd F.encDesc encBits (d n, F.encode (d n) (bZ • F.generator (d n)))
  runCPAOnGame valid bit adversary (encPreTriple (pkA, pkB, encNat rkZ.val)) n fun m =>
    PMF.pure (encProd encBits encBits
      (F.encode (d n) ((α * β) • F.generator (d n)),
        F.add (d n, m, F.encode (d n) (β • F.generator (d n)))))

private theorem advantage_bbsPre_ddhReal_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval
        (gameOn valid (BBS.bbsPreKeyGen F d) (BBS.bbsPreEncryptEncoded F d) adversary bit n))
      (F.ddhRealGame (fun k => PMF.pure (d k))
        (bbsDDHDistinguisher F valid adversary bit) n) ≤
      (((F.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) + 1 / 2 ^ n) +
        (1 / 2 ^ n + ((F.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n)) := by
  let q := F.order (d n)
  let K := bbsPreKernel F d valid adversary bit n
  let U := PMF.uniformOfFintype (ZMod q)
  let S := ProbComp.eval (F.sampleExp n (d n))
  let SN := ProbComp.eval (F.sampleNonzeroExp n (d n))
  have hgame : ProbComp.eval (gameOn valid (BBS.bbsPreKeyGen F d) (BBS.bbsPreEncryptEncoded F d)
      adversary bit n) =
      SN.bind fun a => SN.bind fun b => S.bind fun r =>
        K a b ((a : ZMod q)⁻¹ * b) r := by
    rw [eval_gameOn_eq_bind_runCPAOnGame, BBS.eval_bbsPreKeyGen_fst]
    simp only [PMF.bind_bind, PMF.pure_bind]
    peel_binds a b
    obtain ⟨ha1, haq⟩ := F.mem_support_sampleNonzeroExp n (d n) a_mem
    dsimp only [K, bbsPreKernel]
    rw [bbs_rekey_eq_val (F.prime_order (d n)) ha1 haq]
    exact runCPAOnGame_bind_sampleExp valid bit adversary _ n fun m => by
      rw [BBS.eval_bbsPreEncryptEncoded_bundle, BBS.eval_bbsEncryptEncoded d n (a : ZMod q) m]
  have hideal : F.ddhRealGame (fun k => PMF.pure (d k))
      (bbsDDHDistinguisher F valid adversary bit) n =
      U.bind fun α => S.bind fun rkRaw => U.bind fun β => K α (α * rkRaw) rkRaw β := by
    trans U.bind fun α => U.bind fun β => S.bind fun rkRaw => K α (α * rkRaw) rkRaw β
    · simp only [PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup_pure, eval_ddhRealExperiment,
        bbsDDHDistinguisher, bbsPreMkPk, pmf_norm, eval_runCPAOnReduction, F.smul_encode, K,
        bbsPreKernel, ZMod.val_natCast, ZMod.natCast_mod, U, S]
      peel_binds α β rkRaw
      rw [smul_smul, mul_comm (rkRaw : ZMod q) α]
    · pmf_swap
  rw [hgame, hideal]
  game_trans [SN.bind fun a => S.bind fun rkRaw => S.bind fun r => K a (a * rkRaw) rkRaw r,
      SN.bind fun a => S.bind fun rkRaw => U.bind fun β => K a (a * rkRaw) rkRaw β] using
    [advantage_rekey_bundle_sim_le F n (d n) fun a b rk => S.bind fun r => K a b rk r,
      by peel_binds; exact F.advantage_bind_sampleExp_le n (d n) _,
      F.advantage_bind_sampleNonzeroExp_le n (d n) fun α =>
        S.bind fun rkRaw => U.bind fun β => K α (α * rkRaw) rkRaw β]

/-- Multi-bit encryption for `BBS` under the fixed two-party `bbsPreKeyGen` public bundle
`(pkA, pkB, rk_{A → B})`. -/
noncomputable abbrev bbsPreWordEncrypt (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (BBS.bbsPreEncryptBit F d)

/-- **Encoded group-element IND-CPA security for `BBS` with one published re-encryption key under
`DDH`**: in the fixed two-party model where `(pkA, pkB, rk_{A → B})` is published (with no
re-encryption/re-key oracles or adaptive corruptions), `(bbsPreKeyGen F d,
bbsPreEncryptEncoded F d)` satisfies `INDCPAOn` for any polytime `valid` admitting only encoded
group elements. -/
theorem indcpaOn_bbsPreEncryptEncoded {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n))) :
    INDCPAOn valid encBits (BBS.bbsPreKeyGen F d) (BBS.bbsPreEncryptEncoded F d) := by
  intro adv hA
  have hinv := hDDH.negligible_inv_order
  exact indcpaOn_of_symmetric_reduction adv
    (fun bit n => F.ddhRealGame (fun k => PMF.pure (d k)) (bbsDDHDistinguisher F valid adv bit) n)
    (fun bit n => F.ddhRandomGame (fun k => PMF.pure (d k)) (bbsDDHDistinguisher F valid adv bit) n)
    (by negligible) negligible_zero (fun bit n => advantage_bbsPre_ddhReal_le F d valid adv bit n)
    (fun n => by rw [ddhRandomGame_bbsDDHDistinguisher_eq F hsound adv n, Game.advantage_self])
    (hDDH _ (isPPT_bbsDDHDistinguisher F (bit := false) hvalid hA))
    (hDDH _ (isPPT_bbsDDHDistinguisher F (bit := true) hvalid hA))

/-- **Single-challenge CPA-oracle word IND-CPA security for `BBS` with one published re-encryption
key under `DDH`** (fixed two-party model publishing `(pkA, pkB, rk_{A → B})`, no re-encryption or
re-key oracles). -/
theorem wordINDCPAOracle_bbsPreWordEncrypt {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPAOracle (BBS.bbsPreKeyGen F d) (bbsPreWordEncrypt F d) :=
  wordINDCPAOracle_of_indcpaOn_encoded hd (BBS.isPPTOn_bbsPreKeyGen hd)
    (BBS.isPPTOn_bbsPreEncryptBit hd) fun _ hv hs => indcpaOn_bbsPreEncryptEncoded hDDH hv hs

/-- **Encoded group-element single-key IND-CPA security for `BBS` under `DDH`**: derived directly
from `indcpaOn_bbsPreEncryptEncoded` by projecting `undelimit pkBundle = pkA`. -/
theorem indcpaOn_bbsEncryptEncoded {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n))) :
    INDCPAOn valid encBits (BBS.bbsKeyGen F d) (BBS.bbsEncryptEncoded F d) :=
  indcpaOn_of_undelimit_pkBundle (BBS.map_undelimit_bbsPreKeyGen d)
    (indcpaOn_bbsPreEncryptEncoded hDDH (computableInPolyTime_valid_undelimit hvalid)
      fun n pk m₀ m₁ h => hsound n (undelimit pk) m₀ m₁ h)

/-- **Single-challenge CPA-oracle single-key word IND-CPA security for `BBS` (`bbsWordEncrypt`)
under `DDH`**. -/
theorem wordINDCPAOracle_bbsWordEncrypt {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPAOracle (BBS.bbsKeyGen F d) (BBS.bbsWordEncrypt F d) :=
  wordINDCPAOracle_of_indcpaOn_encoded hd (BBS.isPPTOn_bbsKeyGen hd)
    (BBS.isPPTOn_bbsEncryptBit hd) fun _ hv hs => indcpaOn_bbsEncryptEncoded hDDH hv hs

end BBS

/-! ### Fixed-message single-ciphertext `BBS` hiding over arbitrary setup laws -/

section BBSSingleMsg

/-- Word-level fixed-message single-ciphertext hiding game for `BBS` over an arbitrary
group-parameter setup law `setup`: draws `d ← setup n`, generates a key pair via
`BBS.bbsKeyGen F (fun _ => d) n`, encrypts `if b then m₁ n d else m₀ n d` via
`BBS.bbsEncryptEncoded F (fun _ => d) n`, and runs `D n pk ct`. Fixed-message single-ciphertext
step only (NOT full IND-CPA; no encryption, re-encryption, or re-key oracles). -/
@[expose] noncomputable def bbsSingleMsgWordGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m₀ m₁ : ℕ → F.Desc → List Bool) (b : Bool)
    (D : ℕ → List Bool → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let (pk, _) ← BBS.bbsKeyGen F (fun _ => d) n
    let ct ← BBS.bbsEncryptEncoded F (fun _ => d) n pk (if b then m₁ n d else m₀ n d)
    D n pk ct

/-- Word-level `DDH` distinguisher for fixed-message single-ciphertext hiding in `BBS`: on input
`(n, d, u, v, w)`, forms `pk = encProd F.encDesc encBits (d, F.encode d u)` and ciphertext
`encProd encBits encBits (F.encode d w, F.add (d, m n d, F.encode d v))` and runs `D n pk ct`.
This is the certified uniform strict-PPT word-level twin of `ddhToBbsSingleMsg`. -/
@[expose] def bbsSingleMsgDDHDistinguisher (F : PrimeOrderGroupFamily)
    (m : ℕ → F.Desc → List Bool) (D : ℕ → List Bool → List Bool → ProbComp Bool) :
    F.DDHDistinguisher :=
  fun n d u v w =>
    D n (encProd F.encDesc encBits (d, F.encode d u))
      (encProd encBits encBits (F.encode d w, F.add (d, m n d, F.encode d v)))

/-- `bbsSingleMsgDDHDistinguisher` is uniformly strict PPT whenever `m` is computable in polynomial
time from `(n, d)` and `D` is uniformly strict PPT on `(n, pk, ct)`. -/
theorem isPPT_bbsSingleMsgDDHDistinguisher {F : PrimeOrderGroupFamily}
    {m : ℕ → F.Desc → List Bool}
    {D : ℕ → List Bool → List Bool → ProbComp Bool}
    (hm : ComputableInPolyTime (fun ⟨n, d⟩ => m n d) (encProd encUnary F.encDesc) encBits)
    (hD : IsPPTOn (encKeyedInput encBits) encBool (fun ⟨n, pk, ct⟩ => D n pk ct)) :
    (bbsSingleMsgDDHDistinguisher F m D).IsPPT := by
  dsimp only [PrimeOrderGroupFamily.DDHDistinguisher.IsPPT,
    CyclicGroupFamily.DDHDistinguisherFor.IsPPTWith, bbsSingleMsgDDHDistinguisher]
  have hD' : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBool
      (fun x : ℕ × List Bool × List Bool => D x.1 x.2.1 x.2.2) := hD
  have hm' : ComputableInPolyTime (fun x : ℕ × F.Desc => m x.1 x.2)
      (encProd encUnary F.encDesc) encBits := hm
  realize_ppt

/-- Fixed-group typed distinguisher viewing a word distinguisher `D` at `(n, d)` on group elements
`(pkElem, (c₁, c₂))` through `F.encode d`. -/
private def typedSingleMsgDistinguisher (F : PrimeOrderGroupFamily)
    (D : ℕ → List Bool → List Bool → ProbComp Bool) (n : ℕ) (d : F.Desc) :
    F.Carrier d → F.Carrier d × F.Carrier d → ProbComp Bool :=
  fun pk ct =>
    D n (encProd F.encDesc encBits (d, F.encode d pk))
      (encProd encBits encBits (F.encode d ct.1, F.encode d ct.2))

/-- **The certified distinguisher runs `ddhToBbsSingleMsg`.** Whenever `m n d = F.encode d mElem`,
the word distinguisher `bbsSingleMsgDDHDistinguisher F m D` at `(n, d, u, v, w)` equals
`ddhToBbsSingleMsg mElem (typedSingleMsgDistinguisher F D n d) u v w` as a `ProbComp Bool`
program, covering both `ddhRealExperiment` and `ddhRandomExperiment`. -/
private theorem bbsSingleMsgDDHDistinguisher_eq_ddhToBbsSingleMsg (F : PrimeOrderGroupFamily)
    (m : ℕ → F.Desc → List Bool) (D : ℕ → List Bool → List Bool → ProbComp Bool)
    (n : ℕ) (d : F.Desc) {mElem : F.Carrier d} (hm : m n d = F.encode d mElem)
    (u v w : F.Carrier d) :
    bbsSingleMsgDDHDistinguisher F m D n d u v w =
      ddhToBbsSingleMsg mElem (typedSingleMsgDistinguisher F D n d) u v w := by
  simp only [bbsSingleMsgDDHDistinguisher, ddhToBbsSingleMsg, typedSingleMsgDistinguisher, hm,
    F.add_encode]

private theorem ddhRandomGame_bbsSingleMsgDDHDistinguisher_eq (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {m₀ m₁ : ℕ → F.Desc → List Bool}
    (D : ℕ → List Bool → List Bool → ProbComp Bool) (n : ℕ)
    (h₀ : ∀ d ∈ (setup n).support, m₀ n d ∈ Set.range (F.encode d))
    (h₁ : ∀ d ∈ (setup n).support, m₁ n d ∈ Set.range (F.encode d)) :
    F.ddhRandomGame setup (bbsSingleMsgDDHDistinguisher F m₀ D) n =
      F.ddhRandomGame setup (bbsSingleMsgDDHDistinguisher F m₁ D) n := by
  simp only [PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup]
  refine PMF.bind_congr_on_support _ _ _ fun d hd => ?_
  obtain ⟨m₀Elem, hm₀⟩ := h₀ d hd
  obtain ⟨m₁Elem, hm₁⟩ := h₁ d hd
  have hfun₀ : bbsSingleMsgDDHDistinguisher F m₀ D n d =
      ddhToBbsSingleMsg m₀Elem (typedSingleMsgDistinguisher F D n d) :=
    funext fun u => funext fun v => funext fun w =>
      bbsSingleMsgDDHDistinguisher_eq_ddhToBbsSingleMsg F m₀ D n d hm₀.symm u v w
  have hfun₁ : bbsSingleMsgDDHDistinguisher F m₁ D n d =
      ddhToBbsSingleMsg m₁Elem (typedSingleMsgDistinguisher F D n d) :=
    funext fun u => funext fun v => funext fun w =>
      bbsSingleMsgDDHDistinguisher_eq_ddhToBbsSingleMsg F m₁ D n d hm₁.symm u v w
  rw [hfun₀, hfun₁]
  exact ddhRandomExperiment_ddhToBbsSingleMsg_eq (F.smul_generator_surjective d) m₀Elem m₁Elem
    (typedSingleMsgDistinguisher F D n d)

private theorem eval_bbsKeyGen_fst (F : PrimeOrderGroupFamily) (d : F.Desc) (n : ℕ) :
    (ProbComp.eval (BBS.bbsKeyGen F (fun _ => d) n)).map Prod.fst =
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        PMF.pure (encProd F.encDesc encBits
          (d, F.encode d ((a : ZMod (F.order d)) • F.generator d))) := by
  rw [← BBS.map_undelimit_bbsPreKeyGen (fun _ => d) n, ← PMF.map_comp,
    BBS.eval_bbsPreKeyGen_fst (fun _ => d) n]
  simp only [pmf_norm, encPreTriple, encProd_apply, encBits_apply, undelimit_delimit_append,
    PMF.bind_const]

private theorem eval_bbsSingleMsgWordGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m₀ m₁ : ℕ → F.Desc → List Bool) (b : Bool)
    (D : ℕ → List Bool → List Bool → ProbComp Bool) (n : ℕ) :
    bbsSingleMsgWordGame F setup m₀ m₁ b D n =
      (setup n).bind fun d =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
          (ProbComp.eval (F.sampleExp n d)).bind fun r =>
            ProbComp.eval (D n
              (encProd F.encDesc encBits
                (d, F.encode d ((a : ZMod (F.order d)) • F.generator d)))
              (encProd encBits encBits
                (F.encode d (((a : ZMod (F.order d)) * (r : ZMod (F.order d))) • F.generator d),
                  F.add (d, (if b then m₁ else m₀) n d,
                    F.encode d ((r : ZMod (F.order d)) • F.generator d))))) := by
  simp only [bbsSingleMsgWordGame, Game.withSetup]
  refine PMF.bind_congr_on_support _ _ _ fun d _ => ?_
  have hfst : ProbComp.eval (do
        let (pk, _) ← BBS.bbsKeyGen F (fun _ => d) n
        let ct ← BBS.bbsEncryptEncoded F (fun _ => d) n pk (if b then m₁ n d else m₀ n d)
        D n pk ct) =
      ((ProbComp.eval (BBS.bbsKeyGen F (fun _ => d) n)).map Prod.fst).bind fun pk =>
        (ProbComp.eval (BBS.bbsEncryptEncoded F (fun _ => d) n pk
          ((if b then m₁ else m₀) n d))).bind fun ct =>
          ProbComp.eval (D n pk ct) := by
    cases b <;> simp [pmf_norm]
  rw [hfst, eval_bbsKeyGen_fst]
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun a _ => ?_
  rw [BBS.eval_bbsEncryptEncoded (fun _ => d) n (a : ZMod (F.order d))]
  simp only [PMF.bind_bind, PMF.pure_bind]

private theorem advantage_bind_units_expected_inv_order (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) (K : (d : F.Desc) → ZMod (F.order d) → Game) :
    Game.advantage
        (setup.bind fun d =>
          (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u => K d (u : ZMod (F.order d)))
        (setup.bind fun d =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α => K d α) ≤
      (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  refine F.advantage_bind_le_expected_inv_order setup _ _ fun d => ?_
  have hq : (F.order d).Prime := F.prime_order d
  have hsub : F.order d - (F.order d).totient = 1 := by
    rw [Nat.totient_prime hq]
    have := hq.two_le
    omega
  rw [Game.advantage_comm]
  simpa only [hsub, Nat.cast_one, one_div] using Game.advantage_bind_units_le (F.order d) (K d)

private theorem advantage_bbsSingleMsgWordGame_ddhRealGame_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m₀ m₁ : ℕ → F.Desc → List Bool) (b : Bool)
    (D : ℕ → List Bool → List Bool → ProbComp Bool) (n : ℕ) :
    Game.advantage (bbsSingleMsgWordGame F setup m₀ m₁ b D n)
        (F.ddhRealGame setup (bbsSingleMsgDDHDistinguisher F (if b then m₁ else m₀) D) n) ≤
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 2 / 2 ^ n := by
  let msg := if b then m₁ else m₀
  let K (d : F.Desc) (α β : ZMod (F.order d)) : Game :=
    ProbComp.eval (D n (encProd F.encDesc encBits (d, F.encode d (α • F.generator d)))
      (encProd encBits encBits
        (F.encode d ((α * β) • F.generator d),
          F.add (d, msg n d, F.encode d (β • F.generator d)))))
  have hreal : F.ddhRealGame setup (bbsSingleMsgDDHDistinguisher F msg D) n =
      (setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β => K d α β := by
    simp only [PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup, eval_ddhRealExperiment,
      bbsSingleMsgDDHDistinguisher, K]
  rw [eval_bbsSingleMsgWordGame, hreal]
  game_trans [
      (setup n).bind fun d =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β => K d a β,
      (setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β => K d u β] using
    [by
        peel_binds d a
        exact F.advantage_bind_sampleExp_le n d (K d a),
      by
        peel_binds d
        exact F.advantage_bind_sampleNonzeroExp_units_le n d
          (fun α => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β => K d α β),
      advantage_bind_units_expected_inv_order F (setup n)
        (fun d α => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β => K d α β)]

/-- Concrete word-level `DDH` bound for `bbsSingleMsgWordGame` over an arbitrary group-parameter
setup law `setup`: whenever `m₀ n d` and `m₁ n d` are encoded group elements on `(setup n).support`,
the distinguishing advantage is bounded by the `DDH` advantages of `bbsSingleMsgDDHDistinguisher`
for `m₀` and `m₁` plus twice the expected inverse group order and `4 / 2 ^ n` from approximate
exponent sampling. -/
theorem advantage_bbsSingleMsgWordGame_le_ddh (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {m₀ m₁ : ℕ → F.Desc → List Bool}
    (D : ℕ → List Bool → List Bool → ProbComp Bool) (n : ℕ)
    (h₀ : ∀ d ∈ (setup n).support, m₀ n d ∈ Set.range (F.encode d))
    (h₁ : ∀ d ∈ (setup n).support, m₁ n d ∈ Set.range (F.encode d)) :
    Game.advantage (bbsSingleMsgWordGame F setup m₀ m₁ false D n)
        (bbsSingleMsgWordGame F setup m₀ m₁ true D n) ≤
      Game.advantage (F.ddhRealGame setup (bbsSingleMsgDDHDistinguisher F m₀ D) n)
          (F.ddhRandomGame setup (bbsSingleMsgDDHDistinguisher F m₀ D) n) +
        Game.advantage (F.ddhRealGame setup (bbsSingleMsgDDHDistinguisher F m₁ D) n)
          (F.ddhRandomGame setup (bbsSingleMsgDDHDistinguisher F m₁ D) n) +
        (2 * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 4 / 2 ^ n) := by
  have h := advantage_indcpaOn_of_symmetric_hop
    (bbsSingleMsgWordGame F setup m₀ m₁ false D n)
    (bbsSingleMsgWordGame F setup m₀ m₁ true D n)
    (F.ddhRealGame setup (bbsSingleMsgDDHDistinguisher F m₀ D) n)
    (F.ddhRealGame setup (bbsSingleMsgDDHDistinguisher F m₁ D) n)
    (F.ddhRandomGame setup (bbsSingleMsgDDHDistinguisher F m₀ D) n)
    (F.ddhRandomGame setup (bbsSingleMsgDDHDistinguisher F m₁ D) n)
    (advantage_bbsSingleMsgWordGame_ddhRealGame_le F setup m₀ m₁ false D n)
    (advantage_bbsSingleMsgWordGame_ddhRealGame_le F setup m₀ m₁ true D n)
    (by rw [ddhRandomGame_bbsSingleMsgDDHDistinguisher_eq F setup D n h₀ h₁, Game.advantage_self])
  refine h.trans_eq ?_
  ring

/-- **Asymptotic fixed-message single-ciphertext hiding step for `BBS` under `DDH`** (step toward
Blaze–Bleumer–Strauss, EUROCRYPT 1998, and Ateniese–Fu–Green–Hohenberger, NDSS 2005 / TISSEC 2006;
tracked under `#5293`): for any prime-order group family `F` and group-parameter setup law `setup`
satisfying `F.DDH setup`, any polynomial-time encoded message schedules `m₀, m₁` landing in
`Set.range (F.encode d)` on `(setup n).support`, and any uniform strict-PPT distinguisher `D` on
`(n, pk, ct)`, the distinguishing advantage in `bbsSingleMsgWordGame` is negligible.

This is a fixed-message single-ciphertext step (messages are fixed before seeing `pk`, with no
encryption, re-encryption, or re-key oracles, so **not** full IND-CPA or adaptive PRE security;
see `indcpaOn_bbsPreEncryptEncoded` and `indcpaOn_bbsEncryptEncoded` for deterministic-schedule
chosen-message `INDCPAOn`). It provides the asymptotic word-level counterpart to
`advantage_bbsSingleMsgExperiment_le_ddh` in `Concrete.lean` over arbitrary setup laws `setup`. -/
theorem negligible_bbsSingleMsgWordGame_of_ddh {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup)
    {m₀ m₁ : ℕ → F.Desc → List Bool}
    (hm₀ : ComputableInPolyTime (fun ⟨n, d⟩ => m₀ n d) (encProd encUnary F.encDesc) encBits)
    (hm₁ : ComputableInPolyTime (fun ⟨n, d⟩ => m₁ n d) (encProd encUnary F.encDesc) encBits)
    (h₀ : ∀ n, ∀ d ∈ (setup n).support, m₀ n d ∈ Set.range (F.encode d))
    (h₁ : ∀ n, ∀ d ∈ (setup n).support, m₁ n d ∈ Set.range (F.encode d))
    {D : ℕ → List Bool → List Bool → ProbComp Bool}
    (hD : IsPPTOn (encKeyedInput encBits) encBool (fun ⟨n, pk, ct⟩ => D n pk ct)) :
    Negligible fun n =>
      Game.advantage (bbsSingleMsgWordGame F setup m₀ m₁ false D n)
        (bbsSingleMsgWordGame F setup m₀ m₁ true D n) := by
  have hinv := hDDH.negligible_expected_inv_order
  have hd0 := hDDH _ (isPPT_bbsSingleMsgDDHDistinguisher hm₀ hD)
  have hd1 := hDDH _ (isPPT_bbsSingleMsgDDHDistinguisher hm₁ hD)
  negligible using fun n => advantage_bbsSingleMsgWordGame_le_ddh F setup D n (h₀ n) (h₁ n)

/-- `ddhToBbsSingleMsg` is uniformly strict PPT as a `PrimeOrderGroupFamily.DDHDistinguisher`
whenever the encoded message schedule `(n, d) ↦ F.encode d (m n d)` is computable in polynomial
time and the single-ciphertext distinguisher `D` is uniformly strict PPT on `(n, d, pk, c₁, c₂)`. -/
theorem isPPT_ddhToBbsSingleMsg {F : PrimeOrderGroupFamily}
    {m : ℕ → (d : F.Desc) → F.Carrier d}
    {D : ℕ → (d : F.Desc) → F.Carrier d → F.Carrier d × F.Carrier d → ProbComp Bool}
    (hm : ComputableInPolyTime (fun ⟨n, d⟩ => F.encode d (m n d))
      (encProd encUnary F.encDesc) encBits)
    (hD : PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (F := F)
      fun n d pk c₁ c₂ => D n d pk (c₁, c₂)) :
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (F := F)
      fun n d => ddhToBbsSingleMsg (m n d) (D n d) := by
  have hD' : IsPPTOn F.encDDHInput encBool fun x =>
      D x.secParam x.groupParameters x.leftPublic (x.rightPublic, x.candidateShared) := hD
  have hsec : ComputableInPolyTime (fun x : F.DDHInput => x.secParam) F.encDDHInput encUnary := by
    realize_ppt
  have hd : ComputableInPolyTime (fun x : F.DDHInput => x.groupParameters)
      F.encDDHInput F.encDesc := by
    realize_ppt
  have hm' : ComputableInPolyTime
      (fun x : F.DDHInput => F.encode x.groupParameters (m x.secParam x.groupParameters))
      F.encDDHInput encBits :=
    hm.comp (hsec.prod hd)
  have hright : ComputableInPolyTime
      (fun x : F.DDHInput => F.encode x.groupParameters x.rightPublic)
      F.encDDHInput encBits := by
    realize_ppt
  have hadd : ComputableInPolyTime
      (fun x : F.DDHInput =>
        F.encode x.groupParameters (m x.secParam x.groupParameters + x.rightPublic))
      F.encDDHInput encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_add hd hm' hright
  have hleft : ComputableInPolyTime
      (fun x : F.DDHInput => F.encode x.groupParameters x.leftPublic)
      F.encDDHInput encBits := by
    realize_ppt
  have hcand : ComputableInPolyTime
      (fun x : F.DDHInput => F.encode x.groupParameters x.candidateShared)
      F.encDDHInput encBits := by
    realize_ppt
  have hprep : ComputableInPolyTime
      (fun x : F.DDHInput =>
        ({ toCDHInput :=
             { secParam := x.secParam
               groupParameters := x.groupParameters
               leftPublic := x.leftPublic
               rightPublic := x.candidateShared }
           candidateShared := m x.secParam x.groupParameters + x.rightPublic } : F.DDHInput))
      F.encDDHInput F.encDDHInput := by
    obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ :=
      hsec.prod (hd.prod (hleft.prod (hcand.prod hadd)))
    exact ⟨t, s, ht, hs, k, State, hfin, tm, fun x => by
      simpa only [F.encDDHInput_apply] using htm x⟩
  exact hD'.preprocess hprep

/-- **Asymptotic fixed-message single-ciphertext hiding for typed `bbsSingleMsgExperiment` under
`DDH`**: lifts `advantage_bbsSingleMsgExperiment_le_ddh` over any setup law `setup` satisfying
`F.DDH setup` using the direct efficiency witness `isPPT_ddhToBbsSingleMsg`. This is the
ideal-sampling typed counterpart to the fair-coin word-level theorem
`negligible_bbsSingleMsgWordGame_of_ddh`. -/
theorem negligible_bbsSingleMsgExperiment_of_ddh {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    {m₀ m₁ : ℕ → (d : F.Desc) → F.Carrier d}
    (hm₀ : ComputableInPolyTime (fun ⟨n, d⟩ => F.encode d (m₀ n d))
      (encProd encUnary F.encDesc) encBits)
    (hm₁ : ComputableInPolyTime (fun ⟨n, d⟩ => F.encode d (m₁ n d))
      (encProd encUnary F.encDesc) encBits)
    {D : ℕ → (d : F.Desc) → F.Carrier d → F.Carrier d × F.Carrier d → ProbComp Bool}
    (hD : PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (F := F)
      fun n d pk c₁ c₂ => D n d pk (c₁, c₂)) :
    Negligible fun n =>
      Game.advantage
        (Game.withSetup (setup n) fun d =>
          bbsSingleMsgExperiment (F.order d) (F.generator d) (m₀ n d) (m₁ n d) false (D n d))
        (Game.withSetup (setup n) fun d =>
          bbsSingleMsgExperiment (F.order d) (F.generator d) (m₀ n d) (m₁ n d) true (D n d)) := by
  have hinv := hDDH.negligible_expected_inv_order
  have hd0 := hDDH (fun n d => ddhToBbsSingleMsg (m₀ n d) (D n d)) (isPPT_ddhToBbsSingleMsg hm₀ hD)
  have hd1 := hDDH (fun n d => ddhToBbsSingleMsg (m₁ n d) (D n d)) (isPPT_ddhToBbsSingleMsg hm₁ hD)
  have hreal (b : Bool) (n : ℕ) :
      Game.advantage
        (Game.withSetup (setup n) fun d =>
          bbsSingleMsgExperiment (F.order d) (F.generator d) (m₀ n d) (m₁ n d) b (D n d))
        (F.ddhRealGame setup
          (fun n d => ddhToBbsSingleMsg ((if b then m₁ else m₀) n d) (D n d)) n) ≤
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    have henc (d : F.Desc) (a r : ZMod (F.order d)) (m : F.Carrier d) :
        BBS.enc (F.generator d) (a • F.generator d) m r =
          ((a * r) • F.generator d, m + r • F.generator d) := by
      simp [BBS.enc, smul_smul, mul_comm r a]
    cases b <;>
      simpa only [Game.withSetup, bbsSingleMsgExperiment_eq, PrimeOrderGroupFamily.ddhRealGame_eq,
          eval_ddhRealExperiment, ddhToBbsSingleMsg, henc, ProbComp.eval_bind,
          ProbComp.eval_uniform, Bool.false_eq_true, ↓reduceIte] using
        advantage_bind_units_expected_inv_order F (setup n) fun d α =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
            ProbComp.eval (D n d (α • F.generator d)
              (((α * r) • F.generator d), _ + r • F.generator d))
  have hrand (n : ℕ) :
      F.ddhRandomGame setup (fun n d => ddhToBbsSingleMsg (m₀ n d) (D n d)) n =
        F.ddhRandomGame setup (fun n d => ddhToBbsSingleMsg (m₁ n d) (D n d)) n := by
    simp only [PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup]
    exact PMF.bind_congr_on_support _ _ _ fun d _ =>
      ddhRandomExperiment_ddhToBbsSingleMsg_eq (F.smul_generator_surjective d)
        (m₀ n d) (m₁ n d) (D n d)
  have hbound (n : ℕ) :
      Game.advantage
        (Game.withSetup (setup n) fun d =>
          bbsSingleMsgExperiment (F.order d) (F.generator d) (m₀ n d) (m₁ n d) false (D n d))
        (Game.withSetup (setup n) fun d =>
          bbsSingleMsgExperiment (F.order d) (F.generator d) (m₀ n d) (m₁ n d) true (D n d)) ≤
      Game.advantage (F.ddhRealGame setup (fun n d => ddhToBbsSingleMsg (m₀ n d) (D n d)) n)
          (F.ddhRandomGame setup (fun n d => ddhToBbsSingleMsg (m₀ n d) (D n d)) n) +
        Game.advantage (F.ddhRealGame setup (fun n d => ddhToBbsSingleMsg (m₁ n d) (D n d)) n)
          (F.ddhRandomGame setup (fun n d => ddhToBbsSingleMsg (m₁ n d) (D n d)) n) +
        2 * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    have h := advantage_indcpaOn_of_symmetric_hop
      (Game.withSetup (setup n) fun d =>
        bbsSingleMsgExperiment (F.order d) (F.generator d) (m₀ n d) (m₁ n d) false (D n d))
      (Game.withSetup (setup n) fun d =>
        bbsSingleMsgExperiment (F.order d) (F.generator d) (m₀ n d) (m₁ n d) true (D n d))
      (F.ddhRealGame setup (fun n d => ddhToBbsSingleMsg (m₀ n d) (D n d)) n)
      (F.ddhRealGame setup (fun n d => ddhToBbsSingleMsg (m₁ n d) (D n d)) n)
      (F.ddhRandomGame setup (fun n d => ddhToBbsSingleMsg (m₀ n d) (D n d)) n)
      (F.ddhRandomGame setup (fun n d => ddhToBbsSingleMsg (m₁ n d) (D n d)) n)
      (hreal false n) (hreal true n) (by rw [hrand n, Game.advantage_self])
    refine h.trans_eq ?_
    ring
  negligible using hbound

end BBSSingleMsg

/-! ### `AFGH` Level-1 IND-CPA security under `DecisionBDH` (one published re-key and single-key) -/

section AFGHLevel1

private theorem advantage_bind_sampleExp_uniform_mul_le (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (k : ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleExp n d)).bind fun r => k (r : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ => k (β * γ)) ≤
      1 / 2 ^ n + (F.order d : ℝ≥0)⁻¹ := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  game_trans [(PMF.uniformOfFintype (ZMod (F.order d))).bind k] using
    [F.advantage_bind_sampleExp_le n d k,
      by simpa only [ZMod.card, one_div] using
        Game.advantage_bind_uniformOfFintype_of_ne_le (0 : ZMod (F.order d))
          (fun β => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ => k (β * γ))
          ((PMF.uniformOfFintype (ZMod (F.order d))).bind k)
          fun β hβ => Probability.PMF.uniformOfFintype_bind_equiv (Equiv.mulLeft₀ β hβ) k]

private noncomputable def afghL1PreMkPk (P : PairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (u₀ : P.G₀.Carrier d) : ProbComp (List Bool) := do
  let c ← P.G₀.sampleNonzeroExp n d
  let invC := BinaryGcd.modInv c (P.G₀.order d)
  let pkB := encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀)
  let pkC := encProd P.G₀.encDesc encBits
    (d, P.G₀.smul (d, c, P.G₀.encode d (P.G₀.generator d)))
  let rkCB := P.G₀.smul (d, invC, P.G₀.encode d u₀)
  return encPreQuad (pkB, encNat c, pkC, rkCB)

private noncomputable def afghL1DBDHDistinguisher (P : PairingGroupFamily)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) : P.DBDHDistinguisher :=
  fun n d u₀ _ v₀ w₁ z => do
    let pk ← afghL1PreMkPk P n d u₀
    runCPAOnReduction valid bit adversary pk n fun m =>
      pure (encProd encBits encBits
        (P.GT.encode d z,
          P.GT.toFamily.add (d, m, P.pairEncoded (d, P.G₀.encode d v₀, P.G₁.encode d w₁))))

private theorem isPPT_afghL1DBDHDistinguisher (P : PairingGroupFamily)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {adversary : AdversaryOf (List Bool)} {bit : Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁) (encChallengePairInput encBits) encBool)
    (hA : adversary.IsPPT encBits) :
    (afghL1DBDHDistinguisher P valid adversary bit).IsPPT :=
  isPPTOn_mkPkRunCPAOn (by realize_ppt) (by realize_ppt [afghL1PreMkPk, encPreQuad]) hvalid
    (by realize_ppt) hA

private theorem advantage_dbdhRandomGame_afghL1_le (P : PairingGroupFamily)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {d : ℕ → P.G₀.Desc}
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n)))
    (adversary : AdversaryOf (List Bool)) (n : ℕ) :
    Game.advantage
      (P.dbdhRandomGame (fun k => PMF.pure (d k))
        (afghL1DBDHDistinguisher P valid adversary false) n)
      (P.dbdhRandomGame (fun k => PMF.pure (d k))
        (afghL1DBDHDistinguisher P valid adversary true) n) ≤
      (P.G₀.order (d n) : ℝ≥0)⁻¹ := by
  let q := P.G₀.order (d n)
  let U := PMF.uniformOfFintype (ZMod q)
  let outer : PMF (ZMod q × List Bool) :=
    U.bind fun α => U.bind fun δ =>
      (ProbComp.eval (afghL1PreMkPk P n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
        PMF.pure (δ, pk)
  have hside (bit : Bool) : P.dbdhRandomGame (fun k => PMF.pure (d k))
      (afghL1DBDHDistinguisher P valid adversary bit) n =
      U.bind fun β => outer.bind fun x => U.bind fun γ =>
        runCPAOnGame valid bit adversary x.2 n fun m => PMF.pure (encProd encBits encBits
          (P.GT.encode (d n) (x.1 • P.GT.generator (d n)),
            P.GT.toFamily.add (d n, m, P.GT.encode (d n) ((β * γ) • P.GT.generator (d n))))) := by
    simp only [PairingGroupFamily.dbdhRandomGame, Game.withSetup_pure, eval_dbdhRandomExperiment,
      afghL1DBDHDistinguisher, outer, pmf_norm, eval_runCPAOnReduction,
      P.pairEncoded_smul_generator_smul_generator, U]
    pmf_swap
  rw [hside false, hside true]
  exact advantage_uniform_hide_ne_zero_le P.GT.toFamily (d n) outer Prod.snd
    (fun _ x c₂ => PMF.pure (encProd encBits encBits
      (P.GT.encode (d n) (x.1 • P.GT.generator (d n)), c₂))) adversary n (hsound n)

private theorem eval_afghL1Pre_gameOn_eq (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn valid (AFGH.afghLevel1PreKeyGen P d)
      (AFGH.afghLevel1PreEncryptEncoded P d) adversary bit n) =
    (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun b =>
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
        (ProbComp.eval
            (afghL1PreMkPk P n (d n) ((b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))).bind
          fun pk =>
            runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits encBits
              (P.GT.encode (d n)
                (((b : ZMod (P.G₀.order (d n))) * (r : ZMod (P.G₀.order (d n)))) •
                  P.GT.generator (d n)),
                P.GT.toFamily.add (d n, m,
                  P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n))))) := by
  rw [eval_gameOn_eq_bind_runCPAOnGame, AFGH.eval_afghLevel1PreKeyGen_fst]
  simp only [afghL1PreMkPk, pmf_norm, P.G₀.smul_encode, smul_smul]
  refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
  obtain ⟨hc1, hcq⟩ := P.G₀.mem_support_sampleNonzeroExp n (d n) hc
  rw [BinaryGcd.natCast_modInv_eq_inv_of_prime (P.G₀.prime_order (d n)) hc1 hcq]
  exact runCPAOnGame_bind_sampleExp valid bit adversary _ n fun m => by
    rw [AFGH.eval_afghLevel1PreEncryptEncoded_bundle,
      AFGH.eval_afghEncrypt₁Encoded hsym d n (b : ZMod (P.G₀.order (d n))) m]

private theorem advantage_afghL1Pre_dbdhReal_le (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (gameOn valid (AFGH.afghLevel1PreKeyGen P d)
        (AFGH.afghLevel1PreEncryptEncoded P d) adversary bit n))
      (P.dbdhRealGame (fun k => PMF.pure (d k))
        (afghL1DBDHDistinguisher P valid adversary bit) n) ≤
      (1 / 2 ^ n + (P.G₀.order (d n) : ℝ≥0)⁻¹) + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) := by
  rw [eval_afghL1Pre_gameOn_eq P hsym d valid adversary bit n]
  let q := P.G₀.order (d n)
  let U := PMF.uniformOfFintype (ZMod q)
  let K (α r : ZMod q) : Game :=
    (ProbComp.eval (afghL1PreMkPk P n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
      runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits encBits
        (P.GT.encode (d n) ((α * r) • P.GT.generator (d n)),
          P.GT.toFamily.add (d n, m, P.GT.encode (d n) (r • P.GT.generator (d n)))))
  have hideal : P.dbdhRealGame (fun k => PMF.pure (d k))
      (afghL1DBDHDistinguisher P valid adversary bit) n =
      U.bind fun α => U.bind fun β => U.bind fun γ => K α (β * γ) := by
    simp only [PairingGroupFamily.dbdhRealGame, Game.withSetup_pure, eval_dbdhRealExperiment,
      afghL1DBDHDistinguisher, pmf_norm, eval_runCPAOnReduction,
      P.pairEncoded_smul_generator_smul_generator, mul_assoc, K, U, q]
  rw [hideal]
  game_trans [(ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun b =>
      U.bind fun β => U.bind fun γ => K b (β * γ)] using
    [by peel_binds b; exact advantage_bind_sampleExp_uniform_mul_le P.G₀ n (d n) (K b),
      P.G₀.advantage_bind_sampleNonzeroExp_le n (d n) fun α =>
        U.bind fun β => U.bind fun γ => K α (β * γ)]

/-- Multi-bit level-1 encryption for `AFGH` under `afghLevel1PreKeyGen`'s fixed-party public
bundle `(pkB, skC, pkC, rk_{C → B})`. -/
noncomputable abbrev afghLevel1PreWordEncrypt (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (AFGH.afghLevel1PreEncryptBit P d)

/-- **Encoded target-group IND-CPA security for `AFGH` level 1 with one published re-key from a
fixed corrupted delegator under `DecisionBDH`** (symmetric pairings `P.G₁ = P.G₀.self`): holds
when `(pkB, skC, pkC, rk_{C → B})` is published (single-challenge IND-CPA in the fixed-party
model, with no re-encryption/re-key oracles or adaptive corruptions). -/
theorem indcpaOn_afghLevel1PreEncryptEncoded {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n))) :
    INDCPAOn valid encBits (AFGH.afghLevel1PreKeyGen P d)
      (AFGH.afghLevel1PreEncryptEncoded P d) := by
  intro adv hA
  have hinv := hDBDH.negligible_inv_order
  exact indcpaOn_of_symmetric_reduction adv
    (fun bit n => P.dbdhRealGame (fun k => PMF.pure (d k))
      (afghL1DBDHDistinguisher P valid adv bit) n)
    (fun bit n => P.dbdhRandomGame (fun k => PMF.pure (d k))
      (afghL1DBDHDistinguisher P valid adv bit) n)
    (by negligible) hinv (fun bit n => advantage_afghL1Pre_dbdhReal_le P hsym d valid adv bit n)
    (fun n => advantage_dbdhRandomGame_afghL1_le P hsound adv n)
    (hDBDH _ (isPPT_afghL1DBDHDistinguisher P (bit := false) hvalid hA))
    (hDBDH _ (isPPT_afghL1DBDHDistinguisher P (bit := true) hvalid hA))

/-- **Single-challenge CPA-oracle word IND-CPA security for `AFGH` level 1 with one published re-key
from a fixed corrupted delegator under `DecisionBDH`** (symmetric pairings, publishing
`(pkB, skC, pkC, rk_{C → B})`, no re-encryption or re-key oracles). -/
theorem wordINDCPAOracle_afghLevel1PreWordEncrypt {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    WordINDCPAOracle (AFGH.afghLevel1PreKeyGen P d) (afghLevel1PreWordEncrypt P d) :=
  wordINDCPAOracle_of_indcpaOn_encoded (F := P.GT.toFamily) hd
    (AFGH.isPPTOn_afghLevel1PreKeyGen hd) (AFGH.isPPTOn_afghLevel1PreEncryptBit hd)
    fun _ hv hs => indcpaOn_afghLevel1PreEncryptEncoded hDBDH hsym hv hs

/-- **Encoded target-group single-key IND-CPA security for `AFGH` level 1 under `DecisionBDH`**
(symmetric pairings `P.G₁ = P.G₀.self`): derived directly from
`indcpaOn_afghLevel1PreEncryptEncoded` by projecting `undelimit pkBundle = pkB`. -/
theorem indcpaOn_afghEncrypt₁Encoded {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n))) :
    INDCPAOn valid encBits (AFGH.afghKeyGen P d) (AFGH.afghEncrypt₁Encoded P d) :=
  indcpaOn_of_undelimit_pkBundle (AFGH.map_undelimit_afghLevel1PreKeyGen d)
    (indcpaOn_afghLevel1PreEncryptEncoded hDBDH hsym (computableInPolyTime_valid_undelimit hvalid)
      fun n pk m₀ m₁ h => hsound n (undelimit pk) m₀ m₁ h)

/-- **Single-challenge CPA-oracle single-key word IND-CPA security for `AFGH` level 1
(`afghWordEncrypt₁`) under `DecisionBDH`** (symmetric pairings `P.G₁ = P.G₀.self`). -/
theorem wordINDCPAOracle_afghWordEncrypt₁ {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    WordINDCPAOracle (AFGH.afghKeyGen P d) (AFGH.afghWordEncrypt₁ P d) :=
  wordINDCPAOracle_of_indcpaOn_encoded (F := P.GT.toFamily) hd
    (BBS.isPPTOn_bbsKeyGen (F := P.G₀) hd) (AFGH.isPPTOn_afghEncryptBit₁ hd)
    fun _ hv hs => indcpaOn_afghEncrypt₁Encoded hDBDH hsym hv hs

end AFGHLevel1

/-! ### `AFGH` Level-2 IND-CPA security under `InvDBDH` (one published re-key and single-key) -/

section AFGHLevel2

private noncomputable def afghL2PreMkPk (P : PairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (u : P.G₀.Carrier d) : ProbComp (List Bool) := do
  let rkRaw ← P.G₀.sampleExp n d
  let rkMod := rkRaw % P.G₀.order d
  let pkA := encProd P.G₀.encDesc encBits (d, P.G₀.encode d u)
  let pkB := encProd P.G₀.encDesc encBits (d, P.G₀.smul (d, rkMod, P.G₀.encode d u))
  let rkAB := P.G₀.smul (d, rkMod, P.G₀.encode d (P.G₀.generator d))
  return encPreTriple (pkA, pkB, rkAB)

private noncomputable def afghL2InvDBDHDistinguisher (P : PairingGroupFamily)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) : InvDBDHDistinguisher P :=
  fun n d u z => do
    let pk ← afghL2PreMkPk P n d u
    runCPAOnReduction valid bit adversary pk n fun m => do
      let r ← P.G₀.sampleExp n d
      let c₁ := P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))
      let c₂ := P.GT.toFamily.add (d, m, P.GT.toFamily.smul (d, r, P.GT.encode d z))
      return encProd encBits encBits (c₁, c₂)

private theorem isPPT_afghL2InvDBDHDistinguisher (P : PairingGroupFamily)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {adversary : AdversaryOf (List Bool)} {bit : Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁) (encChallengePairInput encBits) encBool)
    (hA : adversary.IsPPT encBits) :
    (afghL2InvDBDHDistinguisher P valid adversary bit).IsPPT :=
  isPPTOn_mkPkRunCPAOn (by realize_ppt) (by realize_ppt [afghL2PreMkPk, encPreTriple]) hvalid
    (by realize_ppt) hA

private theorem advantage_invDbdhRandomGame_afghL2_le (P : PairingGroupFamily)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {d : ℕ → P.G₀.Desc}
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n)))
    (adversary : AdversaryOf (List Bool)) (n : ℕ) :
    Game.advantage
      (invDbdhRandomGame P (fun k => PMF.pure (d k))
        (afghL2InvDBDHDistinguisher P valid adversary false) n)
      (invDbdhRandomGame P (fun k => PMF.pure (d k))
        (afghL2InvDBDHDistinguisher P valid adversary true) n) ≤
      1 / 2 ^ n + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) := by
  let q := P.G₀.order (d n)
  let U := PMF.uniformOfFintype (ZMod q)
  let outer : PMF (List Bool) :=
    U.bind fun α => ProbComp.eval (afghL2PreMkPk P n (d n) (α • P.G₀.generator (d n)))
  let ct (r δ : ZMod q) (m : List Bool) : PMF (List Bool) :=
    PMF.pure (encProd encBits encBits (P.G₀.encode (d n) (r • P.G₀.generator (d n)),
      P.GT.toFamily.add (d n, m, P.GT.encode (d n) ((r * δ) • P.GT.generator (d n)))))
  let V (bit : Bool) (r : ZMod q) : Game :=
    outer.bind fun pk => U.bind fun δ => runCPAOnGame valid bit adversary pk n (ct r δ)
  have hbit (bit : Bool) : Game.advantage (invDbdhRandomGame P (fun k => PMF.pure (d k))
      (afghL2InvDBDHDistinguisher P valid adversary bit) n) (U.bind (V bit)) ≤ 1 / 2 ^ n := by
    have hrand : invDbdhRandomGame P (fun k => PMF.pure (d k))
        (afghL2InvDBDHDistinguisher P valid adversary bit) n =
        (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r => V bit r := by
      simp only [invDbdhRandomGame, PMF.pure_bind, invDbdhRandomExperiment,
        afghL2InvDBDHDistinguisher, pmf_norm, eval_runCPAOnReduction, P.G₀.smul_encode,
        P.GT.smul_encode, PrimeOrderGroupFamily.Companion.toFamily, smul_smul, V, outer, ct, U]
      trans U.bind fun α => U.bind fun δ =>
          (ProbComp.eval (afghL2PreMkPk P n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
            (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
              runCPAOnGame valid bit adversary pk n (ct r δ)
      · peel_binds α δ pk
        exact runCPAOnGame_bind_right valid bit adversary pk n _ _
      · pmf_swap
    exact hrand ▸ P.G₀.advantage_bind_sampleExp_le n (d n) (V bit)
  have hunif : Game.advantage (U.bind (V false)) (U.bind (V true)) ≤ (q : ℝ≥0)⁻¹ :=
    advantage_uniform_hide_ne_zero_le P.GT.toFamily (d n) outer id (fun (r : ZMod q) _ c₂ =>
      PMF.pure (encProd encBits encBits (P.G₀.encode (d n) (r • P.G₀.generator (d n)), c₂)))
      adversary n (hsound n)
  game_trans [U.bind (V false), U.bind (V true)] using [hbit false, hunif, hbit true]

private noncomputable def afghL2EncGame (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (α r : ZMod (P.G₀.order (d n))) : Game :=
  (ProbComp.eval (afghL2PreMkPk P n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
    runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits encBits
      (P.G₀.encode (d n) (r • (α • P.G₀.generator (d n))),
        P.GT.toFamily.add (d n, m, P.GT.encode (d n) (r • P.GT.generator (d n)))))

private noncomputable def afghL2InvGame (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (α r' : ZMod (P.G₀.order (d n))) : Game :=
  (ProbComp.eval (afghL2PreMkPk P n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
    runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits encBits
      (P.G₀.encode (d n) (r' • P.G₀.generator (d n)),
        P.GT.toFamily.add (d n, m, P.GT.encode (d n) (r' • (α⁻¹ • P.GT.generator (d n))))))

private theorem advantage_afghL2_mkPk_invDbdhReal_le (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage
      ((ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
        (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
          afghL2EncGame P d valid adversary bit n
            (a : ZMod (P.G₀.order (d n))) (r : ZMod (P.G₀.order (d n))))
      (invDbdhRealGame P (fun k => PMF.pure (d k))
        (afghL2InvDBDHDistinguisher P valid adversary bit) n) ≤
      (1 / 2 ^ n + 1 / 2 ^ n) + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) := by
  let q := P.G₀.order (d n)
  let U := PMF.uniformOfFintype (ZMod q)
  let S := ProbComp.eval (P.G₀.sampleExp n (d n))
  let SN := ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))
  let I := afghL2InvGame P d valid adversary bit n
  have hreal : invDbdhRealGame P (fun k => PMF.pure (d k))
      (afghL2InvDBDHDistinguisher P valid adversary bit) n =
      U.bind fun α => S.bind fun r' => I α r' := by
    simp only [invDbdhRealGame, PMF.pure_bind, invDbdhRealExperiment, afghL2InvDBDHDistinguisher,
      pmf_norm, eval_runCPAOnReduction, P.G₀.smul_encode, P.GT.smul_encode,
      PrimeOrderGroupFamily.Companion.toFamily, I, afghL2InvGame, U, S]
    peel_binds α
    exact (PMF.bind_congr_on_support _ _ _ fun pk _ =>
      runCPAOnGame_bind_right valid bit adversary pk n _ _).trans (PMF.bind_comm _ _ _)
  rw [hreal]
  game_trans [SN.bind fun a => U.bind (I a), SN.bind fun a => S.bind fun r' => I a r'] using
    [by
      peel_binds a
      have hane := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) a_mem
      have hbij : U.bind (afghL2EncGame P d valid adversary bit n a) = U.bind (I a) := by
        let e : ZMod q ≃ ZMod q :=
          have : Fact q.Prime := ⟨P.G₀.prime_order (d n)⟩; Equiv.mulLeft₀ (a : ZMod q) hane
        dsimp only [U]; relabel_uniform e with r
        have : Fact q.Prime := ⟨P.G₀.prime_order (d n)⟩
        simp only [I, afghL2EncGame, afghL2InvGame, e, Equiv.mulLeft₀_apply]
        rw [mul_comm (a : ZMod q) r, ← mul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hane,
          mul_one]
      exact hbij ▸ P.G₀.advantage_bind_sampleExp_le n (d n) _,
    by peel_binds a; rw [Game.advantage_comm]; exact P.G₀.advantage_bind_sampleExp_le n (d n) _,
    P.G₀.advantage_bind_sampleNonzeroExp_le n (d n) fun α => S.bind fun r' => I α r']

private noncomputable def afghL2PreKernel (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b rk : ZMod (P.G₀.order (d n))) : Game :=
  (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
    let pkAWord := encProd P.G₀.encDesc encBits
      (d n, P.G₀.encode (d n) (a • P.G₀.generator (d n)))
    let pkBWord := encProd P.G₀.encDesc encBits
      (d n, P.G₀.encode (d n) (b • P.G₀.generator (d n)))
    let pkBundle := encPreTriple (pkAWord, pkBWord, P.G₀.encode (d n) (rk • P.G₀.generator (d n)))
    runCPAOnGame valid bit adversary pkBundle n fun m => PMF.pure (encProd encBits encBits
      (P.G₀.encode (d n) ((r : ZMod (P.G₀.order (d n))) • (a • P.G₀.generator (d n))),
        P.GT.toFamily.add (d n, m,
          P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)))))

private theorem advantage_afghL2Pre_to_mkPk_le (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (gameOn valid (AFGH.afghLevel2PreKeyGen P d)
        (AFGH.afghLevel2PreEncryptEncoded P d) adversary bit n))
      ((ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
        (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
          afghL2EncGame P d valid adversary bit n
            (a : ZMod (P.G₀.order (d n))) (r : ZMod (P.G₀.order (d n)))) ≤
      ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) + 1 / 2 ^ n := by
  let q := P.G₀.order (d n)
  let K := afghL2PreKernel P d valid adversary bit n
  let S := ProbComp.eval (P.G₀.sampleExp n (d n))
  let SN := ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))
  have hgame : ProbComp.eval (gameOn valid (AFGH.afghLevel2PreKeyGen P d)
      (AFGH.afghLevel2PreEncryptEncoded P d) adversary bit n) =
      SN.bind fun a => SN.bind fun b => K a b ((a : ZMod q)⁻¹ * b) := by
    rw [eval_gameOn_eq_bind_runCPAOnGame, AFGH.eval_afghLevel2PreKeyGen_fst]
    simp only [PMF.bind_bind, PMF.pure_bind]
    peel_binds a b
    exact runCPAOnGame_bind_sampleExp valid bit adversary _ n fun m => by
      rw [AFGH.eval_afghLevel2PreEncryptEncoded_bundle,
        AFGH.eval_afghEncrypt₂Encoded d n ((a : ZMod q) • P.G₀.generator (d n)) m]
  have hend : (SN.bind fun a => S.bind fun r => afghL2EncGame P d valid adversary bit n a r) =
      SN.bind fun a => S.bind fun rkRaw => K a (a * rkRaw) rkRaw := by
    simp only [afghL2EncGame, afghL2PreMkPk, pmf_norm, P.G₀.smul_encode, ZMod.natCast_mod, K,
      afghL2PreKernel, SN, S]
    peel_binds a
    simp_rw [show ∀ rkRaw : ℕ, ((a : ZMod q) * rkRaw) • P.G₀.generator (d n) =
        (rkRaw : ZMod q) • ((a : ZMod q) • P.G₀.generator (d n)) from
        fun _ => by rw [mul_comm, mul_smul]]
    pmf_swap
  exact hgame.symm ▸ hend.symm ▸ advantage_rekey_bundle_sim_le P.G₀ n (d n) K

/-- Multi-bit level-2 encryption for `AFGH` under `afghLevel2PreKeyGen`'s fixed two-party public
bundle `(pkA, pkB, rk_{A → B})`. -/
noncomputable abbrev afghLevel2PreWordEncrypt (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (AFGH.afghLevel2PreEncryptBit P d)

/-- Conditional step toward #5293: `InvDBDH` hardness implies encoded target-group IND-CPA security
for `AFGH` level 2 with one published re-encryption key in the stated fixed two-party model
publishing `(pkA, pkB, rk_{A → B})` for any `PairingGroupFamily` `P` (without pairing symmetry,
re-encryption or re-key oracles, or adaptive corruptions). Note, however, that `AFGH` decryption
and re-encryption correctness in `Scheme.lean` only hold for symmetric pairings
(`P.G₁ = P.G₀.self`). Under `pkA = α • g₀`, a level-2 ciphertext `(r • (α • g₀), m + r • gT)`
rewrites as `(ρ • g₀, m + ρ • (α⁻¹ • gT))` (`ρ = r * α`), so `afghL2InvDBDHDistinguisher` turns an
IND-CPA adversary into an `InvDBDH` distinguisher (one-way up to the `1 / order` and `2⁻ⁿ`
exponent-sampling gaps; no converse is proved, since `ρ` is hidden inside the ciphertext whereas
`InvDBDH` fixes `ρ = 1`); this reduction additionally absorbs the re-key bijection
`(b • g₀, (a⁻¹ * b) • g₀) ↦ (t • pkA, t • g₀)`. -/
theorem indcpaOn_afghLevel2PreEncryptEncoded_of_invDBDH {P : PairingGroupFamily}
    {d : ℕ → P.G₀.Desc} (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n))) :
    INDCPAOn valid encBits (AFGH.afghLevel2PreKeyGen P d)
      (AFGH.afghLevel2PreEncryptEncoded P d) := by
  intro adv hA
  have hinv := hInv.negligible_inv_order
  exact indcpaOn_of_symmetric_reduction adv
    (fun bit n => invDbdhRealGame P (fun k => PMF.pure (d k))
      (afghL2InvDBDHDistinguisher P valid adv bit) n)
    (fun bit n => invDbdhRandomGame P (fun k => PMF.pure (d k))
      (afghL2InvDBDHDistinguisher P valid adv bit) n)
    (by negligible) (by negligible)
    (fun bit n => (Game.advantage_triangle _ _ _).trans (add_le_add
      (advantage_afghL2Pre_to_mkPk_le P d valid adv bit n)
      (advantage_afghL2_mkPk_invDbdhReal_le P d valid adv bit n)))
    (fun n => advantage_invDbdhRandomGame_afghL2_le P hsound adv n)
    (hInv _ (isPPT_afghL2InvDBDHDistinguisher P (bit := false) hvalid hA))
    (hInv _ (isPPT_afghL2InvDBDHDistinguisher P (bit := true) hvalid hA))

/-- Conditional step toward #5293: `InvDBDH` hardness implies single-challenge CPA-oracle word
IND-CPA security for `AFGH` level 2 with one published re-key (`(pkA, pkB, rk_{A → B})`) in the
fixed two-party model for any `PairingGroupFamily` without pairing symmetry, re-encryption oracles,
or re-key oracles (`AFGH` decryption and re-encryption correctness in `Scheme.lean` only hold for
symmetric pairings `P.G₁ = P.G₀.self`). -/
theorem wordINDCPAOracle_afghLevel2PreWordEncrypt_of_invDBDH {P : PairingGroupFamily}
    {d : ℕ → P.G₀.Desc} (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    WordINDCPAOracle (AFGH.afghLevel2PreKeyGen P d) (afghLevel2PreWordEncrypt P d) :=
  wordINDCPAOracle_of_indcpaOn_encoded (F := P.GT.toFamily) hd
    (AFGH.isPPTOn_afghLevel2PreKeyGen hd) (AFGH.isPPTOn_afghLevel2PreEncryptBit hd)
    fun _ hv hs => indcpaOn_afghLevel2PreEncryptEncoded_of_invDBDH hInv hv hs

/-- Conditional step toward #5293: `InvDBDH` hardness implies encoded target-group single-key
IND-CPA security for `AFGH` level 2, derived directly from
`indcpaOn_afghLevel2PreEncryptEncoded_of_invDBDH` by projecting `undelimit pkBundle = pkA` for
any `PairingGroupFamily` `P` (without pairing symmetry; note `AFGH` decryption and re-encryption
correctness in `Scheme.lean` only hold for symmetric pairings `P.G₁ = P.G₀.self`). As noted in
`InvDBDH`, `afghL2InvDBDHDistinguisher` transforms an IND-CPA adversary into an `InvDBDH`
distinguisher (one-way up to the `1 / order` and `2⁻ⁿ` exponent-sampling gaps, with no converse
proved). -/
theorem indcpaOn_afghEncrypt₂Encoded_of_invDBDH {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n))) :
    INDCPAOn valid encBits (AFGH.afghKeyGen P d) (AFGH.afghEncrypt₂Encoded P d) :=
  indcpaOn_of_undelimit_pkBundle (AFGH.map_undelimit_afghLevel2PreKeyGen d)
    (indcpaOn_afghLevel2PreEncryptEncoded_of_invDBDH hInv
      (computableInPolyTime_valid_undelimit hvalid)
      fun n pk m₀ m₁ h => hsound n (undelimit pk) m₀ m₁ h)

/-- Conditional step toward #5293: `InvDBDH` hardness implies single-challenge CPA-oracle single-key
word IND-CPA security for `AFGH` level 2 (`afghWordEncrypt₂`) for any `PairingGroupFamily` without
pairing symmetry (`AFGH` decryption and re-encryption correctness in `Scheme.lean` only hold for
symmetric pairings `P.G₁ = P.G₀.self`). -/
theorem wordINDCPAOracle_afghWordEncrypt₂_of_invDBDH {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    WordINDCPAOracle (AFGH.afghKeyGen P d) (AFGH.afghWordEncrypt₂ P d) :=
  wordINDCPAOracle_of_indcpaOn_encoded (F := P.GT.toFamily) hd
    (BBS.isPPTOn_bbsKeyGen (F := P.G₀) hd) (AFGH.isPPTOn_afghEncryptBit₂ hd)
    fun _ hv hs => indcpaOn_afghEncrypt₂Encoded_of_invDBDH hInv hv hs

end AFGHLevel2

end Cslib.Crypto.ProxyReEncryption
