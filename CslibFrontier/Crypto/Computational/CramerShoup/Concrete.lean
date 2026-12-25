/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant.Concrete
public import CslibFrontier.Crypto.Computational.CramerShoup
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.Encryption.CCA.AssociatedData
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Malleability
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.CramerShoup.Interleaved
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete native bounds, asymptotic recovery, hash breaks, and conditional 1CCA steps

This module develops unconditional concrete native inequalities, concrete-to-asymptotic recovery
wrappers, `1`-query colliding-hash breaks, and the pre-existing conditional finite-control
1CCA reduction steps for Multiplicative Cramer–Shoup
(`Cslib.Crypto.PrimeOrderGroupFamily.cramerShoupMsgCCA2Game`, native `Encryption.cca2GameOn`,
`Encryption.cca2ADGameOn`, and `Encryption.interleavedCca2GameOn`):

* **Pre-existing conditional 1CCA reduction steps**:
  `indcca2ControlWithin_cramerShoupMsgCCA2Game_ideal_of_reduction_le`,
  `indcca2ControlWithin_cramerShoup_of_reduction_le`, and
  `indcca2ControlWithin_cramerShoup_of_baseDDH_reduction_le` against
  `CramerShoupControlResources` (`q1`, `q2`, `ddh : ControlProfile`,
  `collision : ControlProfile`) satisfying `WithinCramerShoupControlResources`.
  These theorems are NOT self-contained concrete 1CCA bounds and do not yet match
  [BonehShoup2023], Theorem 12.9 / Exercise 12.27: `WithinCramerShoupControlResources` is a
  type-(iv) caller-supplied predicate assuming `WithinDDHControl` and `WithinCollisionControl`
  bounds directly on the proof's constructed DDH distinguishers and CRHF collision finders rather
  than deriving them from a control budget on the 1CCA adversary (`#4088`, `#5285`). Moreover, the
  concrete hash bound here uses full collision resistance of `cramerShoupHashMod H`, whereas
  [CramerShoup2003], Theorem 1 (Section 6.2) needs only target collision resistance (UOWHF/TCR).
* **Unconditional concrete native inequalities**: `advantage_cca2GameOn_cramerShoup_le`,
  `advantage_cca2ADGameOn_cramerShoup_le`, and `advantage_interleavedCca2GameOn_cramerShoup_le`
  combine the `10 / q + 16 / 2 ^ n` key-generation/encryption `sampleNonzeroExp` / `sampleModNat`
  loss with the `42 / 2 ^ n` reduction sampling loss (`(2 * q1 + 2 * q2 + 12) / m + 58 / 2 ^ n`
  total) and `F.ddhSampleKey` lift to base-group `F`, with `dyadicSize (Q n)` scaling for
  multi-challenge interleaved CCA ([BonehShoup2023], Theorem 12.1).
* **Concrete-to-asymptotic recovery**: `indcca2On_cramerShoup_of_controlWithin`,
  `indcca2ADOn_cramerShoup_bitStringAD_of_controlWithin`, and
  `indcca2InterleavedOn_cramerShoup_of_controlWithin`.
* **`1`-query colliding-hash breaks**: `cramerShoupCollidingEMaulAdversary` achieves
  exact `1CCA` advantage `1` when `H` collides on `(v, w, e + g, [])` and `(v, w, e, [])`, and
  `cramerShoupCollidingADAdversary` achieves exact `1CCA-AD` advantage `1` when `H` collides across
  distinct associated data `ad₀ ≠ ad₁`, refuting any bound `< 1` via
  `Game.IndistinguishableWithin.not_of_lt`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.CramerShoupControlResources`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WithinCramerShoupControlResources`: 1CCA resource bundle and
  caller-supplied reduction finite-control predicate.
* `Cslib.Crypto.PrimeOrderGroupFamily.cramerShoupMsgConcreteBound`,
  `Cslib.Crypto.PrimeOrderGroupFamily.cramerShoupConcreteBound`: explicit concrete 1CCA bounds.
* `Cslib.Crypto.PrimeOrderGroupFamily.cramerShoupCollidingEMaulAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.cramerShoupCollidingADAdversary`: strict-PPT `1`-query
  colliding-hash adversaries.

## Main results

* `PrimeOrderGroupFamily.indcca2ControlWithin_cramerShoupMsgCCA2Game_ideal_of_reduction_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcca2ControlWithin_cramerShoup_of_reduction_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcca2ControlWithin_cramerShoup_of_baseDDH_reduction_le`:
  conditional intermediate finite-control 1CCA reduction steps.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_cca2GameOn_cramerShoup_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_cca2ADGameOn_cramerShoup_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_interleavedCca2GameOn_cramerShoup_le`:
  unconditional concrete native inequalities.
* `Cslib.Crypto.PrimeOrderGroupFamily.indcca2On_cramerShoup_of_controlWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcca2ADOn_cramerShoup_bitStringAD_of_controlWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcca2InterleavedOn_cramerShoup_of_controlWithin`:
  asymptotic security recovery from finite-control DDH and CRHF assumptions.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_cca2GameOn_cramerShoupCollidingEMaul_eq_one`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_indcca2Within_cramerShoup_of_collidingE`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_cca2ADGameOn_cramerShoupCollidingAD_eq_one`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_indcca2ADWithin_cramerShoup_of_collidingAD`:
  certified `1`-query colliding-hash breaks.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Encryption Game Turing.MultiTapeTM
open scoped NNReal

variable (F : PrimeOrderGroupFamily)

/-- Concrete 1CCA resource bundle for Multiplicative Cramer–Shoup: phase-1/2 query budgets and
finite-control `ControlProfile`s for the DDH distinguishers and collision finders. -/
structure CramerShoupControlResources where
  /-- Phase-1 decryption query bound before seeing the challenge ciphertext. -/
  q1 : ℕ
  /-- Phase-2 decryption query bound after seeing the challenge ciphertext. -/
  q2 : ℕ
  /-- Finite-control profile for the DDH reduction distinguishers. -/
  ddh : ControlProfile
  /-- Finite-control profile for the hash collision finders. -/
  collision : ControlProfile

/-- Concrete admissibility predicate for a 1CCA adversary relative to explicit reduction
finite-control resources `CramerShoupControlResources`. -/
@[expose] def WithinCramerShoupControlResources
    (hasAD : Bool) {Msg AD : Type} (encodeMsg : F.Desc × Msg → List Bool)
    (encodeAD : F.Desc × AD → List Bool) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (n : ℕ) (r : CramerShoupControlResources) (adversary : ADCCA2AdversaryOf Msg AD) : Prop :=
  F.HonestPhase1QueryBound setup adversary n r.q1 ∧
    F.HonestPhase2QueryBound hasAD encodeAD setup H isElem adversary n r.q2 ∧
    (∀ bit, WithinDDHControl F n r.ddh
      (F.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg encodeAD H isElem adversary bit)) ∧
    (∀ bit, WithinCollisionControl F.encDesc n r.collision
      (F.cramerShoupMsgToCollisionFinder hasAD encodeMsg encodeAD H isElem adversary bit))

/-- Explicit concrete ideal-game 1CCA bound from `εDDH`, `εCR`, order bound `m n`, and query caps
`(r.q1, r.q2)` (after [BonehShoup2023], equation (12.19)). -/
@[expose] noncomputable def cramerShoupMsgConcreteBound (εDDH εCR : ℕ → ControlProfile → ℝ≥0)
    (m : ℕ → ℕ) (n : ℕ) (r : CramerShoupControlResources) : ℝ≥0 :=
  2 * εDDH n r.ddh + 2 * εCR n r.collision +
    ((2 * r.q1 + 2 * r.q2 + 2 : ℕ) : ℝ≥0) / (m n : ℝ≥0) + 42 / 2 ^ n

/-- Explicit concrete native-game 1CCA bound accounting for the `10 / q + 16 / 2 ^ n`
key-generation and encryption nonzero-sampling loss alongside `cramerShoupMsgConcreteBound`. -/
@[expose] noncomputable def cramerShoupConcreteBound (εDDH εCR : ℕ → ControlProfile → ℝ≥0)
    (m : ℕ → ℕ) (n : ℕ) (r : CramerShoupControlResources) : ℝ≥0 :=
  2 * εDDH n r.ddh + 2 * εCR n r.collision +
    ((2 * r.q1 + 2 * r.q2 + 12 : ℕ) : ℝ≥0) / (m n : ℝ≥0) + 58 / 2 ^ n

/-- Conditional intermediate reduction step for the exact-uniform ideal PMF game
`cramerShoupMsgCCA2Game` (not a standalone concrete 1CCA theorem or [BonehShoup2023],
Theorem 12.9 / Exercise 12.27). Assumes caller-supplied type-(iv)
`WithinCramerShoupControlResources` finite-control bounds directly on the proof's constructed DDH
distinguishers and CRHF collision finders rather than deriving them from a budget on the 1CCA
adversary (`#4088`, `#5285`). -/
theorem indcca2ControlWithin_cramerShoupMsgCCA2Game_ideal_of_reduction_le
    (hasAD : Bool) {Msg AD : Type} (encodeMsg : F.Desc × Msg → List Bool)
    (encodeAD : F.Desc × AD → List Bool) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (hAD : ∀ p, hasAD = true ∨ encodeAD p = [])
    {εDDH εCR : ℕ → ControlProfile → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHControl F) εDDH)
    (hCR : SuccWithin
      (collisionGameFor setup (fun d x => (ofBits (H (d, x)) : ZMod (F.order d)))
        fun _ => F.isCramerShoupHashInput hasAD isElem)
      (WithinCollisionControl F.encDesc) εCR)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d) :
    IndistinguishableWithin
      (fun adversary n =>
        F.cramerShoupMsgCCA2Game hasAD encodeMsg encodeAD setup H isElem adversary false n)
      (fun adversary n =>
        F.cramerShoupMsgCCA2Game hasAD encodeMsg encodeAD setup H isElem adversary true n)
      (F.WithinCramerShoupControlResources hasAD encodeMsg encodeAD setup H isElem)
      (cramerShoupMsgConcreteBound εDDH εCR m) := by
  intro n r adversary ⟨hq1, hq2, hddh, hcr⟩
  change SuccWithin (collisionGameFor setup (F.cramerShoupHashMod H) _) _ _ at hCR
  refine (F.advantage_cramerShoupMsgCCA2Game_le_ideal_of_honest_bounds hasAD encodeMsg encodeAD
    setup H isElem hmem hAD adversary n r.q1 r.q2 (m n) (hm0 n) (hm n) hq1 hq2).trans ?_
  have hd0 := hDDH n r.ddh _ (hddh false)
  have hd1 := hDDH n r.ddh _ (hddh true)
  have hc0 := hCR n r.collision _ (hcr false)
  have hc1 := hCR n r.collision _ (hcr true)
  dsimp only [cramerShoupCCA2Bound, cramerShoupMsgConcreteBound]
  calc
    _ ≤ εDDH n r.ddh + εDDH n r.ddh + εCR n r.collision + εCR n r.collision +
        ((2 * r.q1 + 2 * r.q2 + 2 : ℕ) : ℝ≥0) / (m n : ℝ≥0) + 42 / 2 ^ n := by gcongr
    _ = 2 * εDDH n r.ddh + 2 * εCR n r.collision +
        ((2 * r.q1 + 2 * r.q2 + 2 : ℕ) : ℝ≥0) / (m n : ℝ≥0) + 42 / 2 ^ n := by ring

private theorem withKeySetup_pure_order_le (d : ℕ → F.Desc) (keyLen : ℕ → ℕ)
    {n m : ℕ} (hm : m ≤ F.order (d n)) :
    ∀ p ∈ (F.withKeySetup (fun k => PMF.pure (d k)) keyLen n).support, m ≤ F.withKey.order p :=
  fun p hp => by
    obtain ⟨hd', -⟩ := F.mem_support_withKeySetup (d := p.1) (k := p.2) hp
    simpa only [PrimeOrderGroupFamily.withKey, (PMF.mem_support_pure_iff _ _).mp hd'] using hm

/-- Conditional intermediate reduction step for native Cramer–Shoup (`cca2GameOn` of
`(cramerShoupValid, cramerShoupKeyGenProb, cramerShoupEncryptProb, cramerShoupDecryptOpt)`),
wrapping `indcca2ControlWithin_cramerShoupMsgCCA2Game_ideal_of_reduction_le` across
`advantage_cca2GameOn_cramerShoupGroupCCA2Game_le`. Not a standalone concrete 1CCA theorem: still
assumes type-(iv) `WithinDDHControl F.withKey` and `WithinCollisionControl F.withKey.encDesc`
bounds on the proof's constructed reductions rather than a budget on the adversary (`#4088`,
`#5285`). -/
theorem indcca2ControlWithin_cramerShoup_of_reduction_le
    {H : (F.Desc × List Bool) × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) (keyLen : ℕ → ℕ)
    {εDDH εCR : ℕ → ControlProfile → ℝ≥0}
    (hDDH : IndistinguishableWithin
      (F.withKey.ddhRealGame (F.withKeySetup (fun n => PMF.pure (d n)) keyLen))
      (F.withKey.ddhRandomGame (F.withKeySetup (fun n => PMF.pure (d n)) keyLen))
      (WithinDDHControl F.withKey) εDDH)
    (hCR : SuccWithin
      (collisionGameFor
        (fun n => (ProbComp.eval (BitString.sampleList (keyLen n))).map fun hk => (d n, hk))
        (fun (p : F.Desc × List Bool) x => (ofBits (H (p, x)) : ZMod (F.order p.1)))
        (fun _ p => F.isCramerShoupHashInput false isElem p.1))
      (WithinCollisionControl (encProd F.encDesc encBits)) εCR)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, m n ≤ F.order (d n)) :
    IndistinguishableWithin
      (fun (adversary : WordCCA2Adversary) n =>
        ProbComp.eval (cca2GameOn (F.cramerShoupValid isElem d) encBits
          (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
          (F.cramerShoupDecryptOpt H isElem d) adversary false n))
      (fun (adversary : WordCCA2Adversary) n =>
        ProbComp.eval (cca2GameOn (F.cramerShoupValid isElem d) encBits
          (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
          (F.cramerShoupDecryptOpt H isElem d) adversary true n))
      (fun n r (adversary : WordCCA2Adversary) =>
        F.withKey.WithinCramerShoupControlResources false Prod.snd (fun _ => [])
          (F.withKeySetup (fun n => PMF.pure (d n)) keyLen) H (F.isElemWithKey isElem) n r
          adversary.toADUnit)
      (cramerShoupConcreteBound εDDH εCR m) := by
  intro n r adversary hA
  have hideal := F.withKey.indcca2ControlWithin_cramerShoupMsgCCA2Game_ideal_of_reduction_le false
    Prod.snd (fun _ => []) (F.withKeySetup (fun n => PMF.pure (d n)) keyLen) H
    (F.isElemWithKey isElem) (F.isElemWithKey_iff hmem) (fun _ => .inr rfl)
    hDDH (F.withKeySetup_pure d keyLen ▸ hCR) hm0
    (fun k => F.withKeySetup_pure_order_le d keyLen (hm k))
    n r adversary.toADUnit hA
  dsimp only [cramerShoupMsgConcreteBound, cramerShoupConcreteBound] at hideal ⊢
  have hinv : (F.order (d n) : ℝ≥0)⁻¹ ≤ 1 / (m n : ℝ≥0) := by
    simpa only [one_div] using inv_anti₀ (Nat.cast_pos.mpr (hm0 n)) (Nat.cast_le.mpr (hm n))
  game_trans using
    [F.advantage_cca2GameOn_cramerShoupGroupCCA2Game_le H isElem hmem d keyLen adversary false n,
      hideal,
      F.advantage_cca2GameOn_cramerShoupGroupCCA2Game_le H isElem hmem d keyLen adversary true n]
  calc
    _ ≤ (5 * (1 / (m n : ℝ≥0)) + 8 / 2 ^ n) +
        (2 * εDDH n r.ddh + 2 * εCR n r.collision +
          ((2 * r.q1 + 2 * r.q2 + 2 : ℕ) : ℝ≥0) / (m n : ℝ≥0) + 42 / 2 ^ n) +
        (5 * (1 / (m n : ℝ≥0)) + 8 / 2 ^ n) := by
      gcongr
    _ = _ := by
      push_cast
      ring

/-- Conditional intermediate reduction step for native Cramer–Shoup from base-group `DDH`:
composes `indcca2ControlWithin_cramerShoup_of_reduction_le` with `ddhWithKey_controlWithin` when
`keyLen` is computable in polynomial time, while retaining type-(iv) caller-supplied finite-control
assumptions on the constructed DDH and CRHF reductions (`#4088`, `#5285`). -/
theorem indcca2ControlWithin_cramerShoup_of_baseDDH_reduction_le
    {H : (F.Desc × List Bool) × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {εDDH εCR : ℕ → ControlProfile → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (d n))
      (F.ddhRandomGame fun n => PMF.pure (d n)) (WithinDDHControl F) εDDH)
    (hCR : SuccWithin
      (collisionGameFor
        (fun n => (ProbComp.eval (BitString.sampleList (keyLen n))).map fun hk => (d n, hk))
        (fun (p : F.Desc × List Bool) x => (ofBits (H (p, x)) : ZMod (F.order p.1)))
        (fun _ p => F.isCramerShoupHashInput false isElem p.1))
      (WithinCollisionControl (encProd F.encDesc encBits)) εCR)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, m n ≤ F.order (d n)) :
    ∃ kGlue sGlue c dGlue : ℕ, IndistinguishableWithin
      (fun (adversary : WordCCA2Adversary) n =>
        ProbComp.eval (cca2GameOn (F.cramerShoupValid isElem d) encBits
          (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
          (F.cramerShoupDecryptOpt H isElem d) adversary false n))
      (fun (adversary : WordCCA2Adversary) n =>
        ProbComp.eval (cca2GameOn (F.cramerShoupValid isElem d) encBits
          (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
          (F.cramerShoupDecryptOpt H isElem d) adversary true n))
      (fun n r (adversary : WordCCA2Adversary) =>
        F.withKey.WithinCramerShoupControlResources false Prod.snd (fun _ => [])
          (F.withKeySetup (fun n => PMF.pure (d n)) keyLen) H (F.isElemWithKey isElem) n r
          adversary.toADUnit)
      (cramerShoupConcreteBound
        (fun n B => εDDH n (samplePrepareControlProfile kGlue sGlue c dGlue B)) εCR m) := by
  obtain ⟨kGlue, sGlue, c, dGlue, -, -, hwithKey⟩ := ddhWithKey_controlWithin hDDH hkeyLen
  exact ⟨kGlue, sGlue, c, dGlue,
    F.indcca2ControlWithin_cramerShoup_of_reduction_le hmem d keyLen hwithKey hCR hm0 hm⟩

/-! ### Unconditional concrete native 1CCA and 1CCA-AD inequalities -/

private theorem cramerShoupCCA2Bound_withKey_eq
    (hasAD : Bool) {Msg AD : Type} (encodeMsg : F.withKey.Desc × Msg → List Bool)
    (encodeAD : F.withKey.Desc × AD → List Bool)
    (d : ℕ → F.Desc) (keyLen : ℕ → ℕ)
    (H : F.withKey.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (adversary : ADCCA2AdversaryOf Msg AD) (n q1 q2 m : ℕ)
    (hm0 : 0 < m) (hm : m ≤ F.order (d n)) :
    F.withKey.cramerShoupCCA2Bound hasAD encodeMsg encodeAD
        (F.withKeySetup (fun k => PMF.pure (d k)) keyLen) H (F.isElemWithKey isElem)
        adversary n q1 q2 m + (5 * (F.order (d n) : ℝ≥0)⁻¹ + 8 / 2 ^ n) +
        (5 * (F.order (d n) : ℝ≥0)⁻¹ + 8 / 2 ^ n) ≤
      Game.advantage
        (F.ddhRealGame (fun k => PMF.pure (d k))
          (F.ddhSampleKey keyLen (F.withKey.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg
            encodeAD H (F.isElemWithKey isElem) adversary false)) n)
        (F.ddhRandomGame (fun k => PMF.pure (d k))
          (F.ddhSampleKey keyLen (F.withKey.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg
            encodeAD H (F.isElemWithKey isElem) adversary false)) n) +
      Game.advantage
        (F.ddhRealGame (fun k => PMF.pure (d k))
          (F.ddhSampleKey keyLen (F.withKey.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg
            encodeAD H (F.isElemWithKey isElem) adversary true)) n)
        (F.ddhRandomGame (fun k => PMF.pure (d k))
          (F.ddhSampleKey keyLen (F.withKey.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg
            encodeAD H (F.isElemWithKey isElem) adversary true)) n) +
      Game.succProbability
        (collisionGameFor (F.withKeySetup (fun k => PMF.pure (d k)) keyLen)
          (F.withKey.cramerShoupHashMod H)
          (fun _ => F.withKey.isCramerShoupHashInput hasAD (F.isElemWithKey isElem))
          (F.withKey.cramerShoupMsgToCollisionFinder hasAD encodeMsg encodeAD H
            (F.isElemWithKey isElem) adversary false) n) +
      Game.succProbability
        (collisionGameFor (F.withKeySetup (fun k => PMF.pure (d k)) keyLen)
          (F.withKey.cramerShoupHashMod H)
          (fun _ => F.withKey.isCramerShoupHashInput hasAD (F.isElemWithKey isElem))
          (F.withKey.cramerShoupMsgToCollisionFinder hasAD encodeMsg encodeAD H
            (F.isElemWithKey isElem) adversary true) n) +
      ((2 * q1 + 2 * q2 + 12 : ℕ) : ℝ≥0) / (m : ℝ≥0) + 58 / 2 ^ n := by
  dsimp only [cramerShoupCCA2Bound]
  rw [← F.ddhRealGame_ddhSampleKey, ← F.ddhRandomGame_ddhSampleKey,
    ← F.ddhRealGame_ddhSampleKey, ← F.ddhRandomGame_ddhSampleKey]
  have hinv : (F.order (d n) : ℝ≥0)⁻¹ ≤ 1 / (m : ℝ≥0) := by
    simpa only [one_div] using inv_anti₀ (Nat.cast_pos.mpr hm0) (Nat.cast_le.mpr hm)
  calc
    _ ≤ _ + (5 * (1 / (m : ℝ≥0)) + 8 / 2 ^ n) + (5 * (1 / (m : ℝ≥0)) + 8 / 2 ^ n) := by
      gcongr
    _ = _ := by
      push_cast
      ring

/-- **Unconditional concrete native 1CCA inequality** for Multiplicative Cramer-Shoup
(`Encryption.cca2GameOn`): for any query-bounded `WordCCA2Adversary`, the distinguishing advantage
is bounded by the two base-group `F` DDH advantages (via `F.ddhSampleKey`), the two keyed CRHF
collision probabilities on `F.withKey.isCramerShoupHashInput false`, the statistical term
`(2 * Q₁ n + 2 * Q₂ n + 12) / m`, and the total dyadic `sampleModNat` loss `58 / 2 ^ n`. -/
theorem advantage_cca2GameOn_cramerShoup_le
    (H : F.withKey.Desc × List Bool → List Bool) {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) (keyLen : ℕ → ℕ)
    (adversary : WordCCA2Adversary) (Q₁ Q₂ : ℕ → ℕ)
    (hQ : adversary.IsQueryBounded Q₁ Q₂) (n m : ℕ)
    (hm0 : 0 < m) (hm : m ≤ F.order (d n)) :
    Game.advantage
      (ProbComp.eval (cca2GameOn (F.cramerShoupValid isElem d) encBits
        (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
        (F.cramerShoupDecryptOpt H isElem d) adversary false n))
      (ProbComp.eval (cca2GameOn (F.cramerShoupValid isElem d) encBits
        (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
        (F.cramerShoupDecryptOpt H isElem d) adversary true n)) ≤
      Game.advantage
        (F.ddhRealGame (fun k => PMF.pure (d k))
          (F.ddhSampleKey keyLen (F.withKey.cramerShoupToDDHDistinguisher H
            (F.isElemWithKey isElem) adversary false)) n)
        (F.ddhRandomGame (fun k => PMF.pure (d k))
          (F.ddhSampleKey keyLen (F.withKey.cramerShoupToDDHDistinguisher H
            (F.isElemWithKey isElem) adversary false)) n) +
      Game.advantage
        (F.ddhRealGame (fun k => PMF.pure (d k))
          (F.ddhSampleKey keyLen (F.withKey.cramerShoupToDDHDistinguisher H
            (F.isElemWithKey isElem) adversary true)) n)
        (F.ddhRandomGame (fun k => PMF.pure (d k))
          (F.ddhSampleKey keyLen (F.withKey.cramerShoupToDDHDistinguisher H
            (F.isElemWithKey isElem) adversary true)) n) +
      Game.succProbability
        (collisionGameFor (F.withKeySetup (fun k => PMF.pure (d k)) keyLen)
          (F.withKey.cramerShoupHashMod H)
          (fun _ => F.withKey.isCramerShoupHashInput false (F.isElemWithKey isElem))
          (F.withKey.cramerShoupToCollisionFinder H (F.isElemWithKey isElem) adversary false) n) +
      Game.succProbability
        (collisionGameFor (F.withKeySetup (fun k => PMF.pure (d k)) keyLen)
          (F.withKey.cramerShoupHashMod H)
          (fun _ => F.withKey.isCramerShoupHashInput false (F.isElemWithKey isElem))
          (F.withKey.cramerShoupToCollisionFinder H (F.isElemWithKey isElem) adversary true) n) +
      ((2 * Q₁ n + 2 * Q₂ n + 12 : ℕ) : ℝ≥0) / (m : ℝ≥0) + 58 / 2 ^ n := by
  have hideal := F.withKey.advantage_cramerShoupGroupCCA2Game_le_ideal
    (F.withKeySetup (fun k => PMF.pure (d k)) keyLen) H (F.isElemWithKey isElem)
    (F.isElemWithKey_iff hmem) adversary Q₁ Q₂ hQ n m hm0
    (F.withKeySetup_pure_order_le d keyLen hm)
  refine le_trans ?_ (F.cramerShoupCCA2Bound_withKey_eq false Prod.snd (fun _ => []) d keyLen H
    isElem adversary.toADUnit n (Q₁ n) (Q₂ n) m hm0 hm)
  game_trans using
    [F.advantage_cca2GameOn_cramerShoupGroupCCA2Game_le H isElem hmem d keyLen adversary false n,
      hideal,
      F.advantage_cca2GameOn_cramerShoupGroupCCA2Game_le H isElem hmem d keyLen adversary true n]

/-- **Unconditional concrete native 1CCA-AD inequality** for Multiplicative Cramer-Shoup with
associated data (`Encryption.cca2ADGameOn`): for any query-bounded `WordADCCA2Adversary AD`, the
distinguishing advantage is bounded by the two base-group `F` DDH advantages (via
`F.ddhSampleKey`), the two keyed CRHF collision probabilities on
`F.withKey.isCramerShoupHashInput true`, `(2 * Q₁ n + 2 * Q₂ n + 12) / m`, and `58 / 2 ^ n`. -/
theorem advantage_cca2ADGameOn_cramerShoup_le
    {AD : Type} (encAD : AD ↪ List Bool)
    (H : F.withKey.Desc × List Bool → List Bool) {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) (keyLen : ℕ → ℕ)
    (adversary : WordADCCA2Adversary AD) (Q₁ Q₂ : ℕ → ℕ)
    (hQ : adversary.IsQueryBounded Q₁ Q₂) (n m : ℕ)
    (hm0 : 0 < m) (hm : m ≤ F.order (d n)) :
    Game.advantage
      (ProbComp.eval (cca2ADGameOn (F.cramerShoupValid isElem d) encAD encBits
        (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupADEncryptProb encAD H d)
        (F.cramerShoupADDecryptOpt H isElem d) adversary false n))
      (ProbComp.eval (cca2ADGameOn (F.cramerShoupValid isElem d) encAD encBits
        (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupADEncryptProb encAD H d)
        (F.cramerShoupADDecryptOpt H isElem d) adversary true n)) ≤
      Game.advantage
        (F.ddhRealGame (fun k => PMF.pure (d k))
          (F.ddhSampleKey keyLen (F.withKey.cramerShoupADToDDHDistinguisher encAD H
            (F.isElemWithKey isElem) adversary false)) n)
        (F.ddhRandomGame (fun k => PMF.pure (d k))
          (F.ddhSampleKey keyLen (F.withKey.cramerShoupADToDDHDistinguisher encAD H
            (F.isElemWithKey isElem) adversary false)) n) +
      Game.advantage
        (F.ddhRealGame (fun k => PMF.pure (d k))
          (F.ddhSampleKey keyLen (F.withKey.cramerShoupADToDDHDistinguisher encAD H
            (F.isElemWithKey isElem) adversary true)) n)
        (F.ddhRandomGame (fun k => PMF.pure (d k))
          (F.ddhSampleKey keyLen (F.withKey.cramerShoupADToDDHDistinguisher encAD H
            (F.isElemWithKey isElem) adversary true)) n) +
      Game.succProbability
        (collisionGameFor (F.withKeySetup (fun k => PMF.pure (d k)) keyLen)
          (F.withKey.cramerShoupHashMod H)
          (fun _ => F.withKey.isCramerShoupHashInput true (F.isElemWithKey isElem))
          (F.withKey.cramerShoupADToCollisionFinder encAD H (F.isElemWithKey isElem)
            adversary false) n) +
      Game.succProbability
        (collisionGameFor (F.withKeySetup (fun k => PMF.pure (d k)) keyLen)
          (F.withKey.cramerShoupHashMod H)
          (fun _ => F.withKey.isCramerShoupHashInput true (F.isElemWithKey isElem))
          (F.withKey.cramerShoupADToCollisionFinder encAD H (F.isElemWithKey isElem)
            adversary true) n) +
      ((2 * Q₁ n + 2 * Q₂ n + 12 : ℕ) : ℝ≥0) / (m : ℝ≥0) + 58 / 2 ^ n := by
  have hideal := F.withKey.advantage_cramerShoupADGroupCCA2Game_le_ideal encAD
    (F.withKeySetup (fun k => PMF.pure (d k)) keyLen) H (F.isElemWithKey isElem)
    (F.isElemWithKey_iff hmem) adversary Q₁ Q₂ hQ n m hm0
    (F.withKeySetup_pure_order_le d keyLen hm)
  refine le_trans ?_ (F.cramerShoupCCA2Bound_withKey_eq true Prod.snd (fun p => encAD p.2) d keyLen
    H isElem adversary n (Q₁ n) (Q₂ n) m hm0 hm)
  game_trans using
    [F.advantage_cca2ADGameOn_cramerShoupADGroupCCA2Game_le encAD H isElem hmem d keyLen adversary
        false n,
      hideal,
      F.advantage_cca2ADGameOn_cramerShoupADGroupCCA2Game_le encAD H isElem hmem d keyLen adversary
        true n]

/-! ### Unconditional concrete interleaved CCA inequality -/

/-- **Unconditional concrete interleaved multi-challenge CCA inequality** for native Multiplicative
Cramer–Shoup (`Encryption.interleavedCca2GameOn`), combining `advantage_interleavedCca2GameOn`,
`isQueryBounded_interleavedToSingle`, and `advantage_cca2GameOn_cramerShoup_le`, given an explicit
decryption reply-length bound `decBound` (`hdecBound`) for `interleavedToSingle`. -/
theorem advantage_interleavedCca2GameOn_cramerShoup_le
    (H : F.withKey.Desc × List Bool → List Bool) {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) (keyLen : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    (adversary : InterleavedCCA2AdversaryOf (List Bool)) (Q qStep qFinish : ℕ → ℕ)
    (hQ : adversary.IsQueryBounded Q qStep qFinish) (n m : ℕ)
    (hdecBound : ∀ keys ∈ (ProbComp.eval (F.cramerShoupKeyGenProb d keyLen n)).support,
      ∀ req, (encSilentOption encBits (F.cramerShoupDecryptOpt H isElem d n keys.2 req)).length ≤
        decBound n req)
    (hm0 : 0 < m) (hm : m ≤ F.order (d n)) :
    let single := interleavedToSingle (F.cramerShoupValid isElem d)
      (F.cramerShoupEncryptProb H d) decBound Q adversary
    Game.advantage
      (ProbComp.eval (interleavedCca2GameOn (F.cramerShoupValid isElem d) encBits
        (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
        (F.cramerShoupDecryptOpt H isElem d) adversary false n))
      (ProbComp.eval (interleavedCca2GameOn (F.cramerShoupValid isElem d) encBits
        (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
        (F.cramerShoupDecryptOpt H isElem d) adversary true n)) ≤
      (dyadicSize (Q n) : ℝ≥0) *
        (Game.advantage
          (F.ddhRealGame (fun k => PMF.pure (d k))
            (F.ddhSampleKey keyLen (F.withKey.cramerShoupToDDHDistinguisher H
              (F.isElemWithKey isElem) single false)) n)
          (F.ddhRandomGame (fun k => PMF.pure (d k))
            (F.ddhSampleKey keyLen (F.withKey.cramerShoupToDDHDistinguisher H
              (F.isElemWithKey isElem) single false)) n) +
        Game.advantage
          (F.ddhRealGame (fun k => PMF.pure (d k))
            (F.ddhSampleKey keyLen (F.withKey.cramerShoupToDDHDistinguisher H
              (F.isElemWithKey isElem) single true)) n)
          (F.ddhRandomGame (fun k => PMF.pure (d k))
            (F.ddhSampleKey keyLen (F.withKey.cramerShoupToDDHDistinguisher H
              (F.isElemWithKey isElem) single true)) n) +
        Game.succProbability
          (collisionGameFor (F.withKeySetup (fun k => PMF.pure (d k)) keyLen)
            (F.withKey.cramerShoupHashMod H)
            (fun _ => F.withKey.isCramerShoupHashInput false (F.isElemWithKey isElem))
            (F.withKey.cramerShoupToCollisionFinder H (F.isElemWithKey isElem) single false) n) +
        Game.succProbability
          (collisionGameFor (F.withKeySetup (fun k => PMF.pure (d k)) keyLen)
            (F.withKey.cramerShoupHashMod H)
            (fun _ => F.withKey.isCramerShoupHashInput false (F.isElemWithKey isElem))
            (F.withKey.cramerShoupToCollisionFinder H (F.isElemWithKey isElem) single true) n) +
        ((2 * (Q n * (qStep n + 1)) + 2 * (Q n * (qStep n + 1) + qFinish n) + 12 : ℕ) : ℝ≥0) /
          (m : ℝ≥0) +
        58 / 2 ^ n) := by
  intro single
  rw [advantage_interleavedCca2GameOn (F.cramerShoupValid isElem d) encBits
    (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
    (F.cramerShoupDecryptOpt H isElem d) decBound Q adversary n hdecBound (hQ.numRounds_le n)]
  exact mul_le_mul_of_nonneg_left
    (F.advantage_cca2GameOn_cramerShoup_le H hmem d keyLen single
      (fun k => Q k * (qStep k + 1)) (fun k => Q k * (qStep k + 1) + qFinish k)
      (isQueryBounded_interleavedToSingle (valid := F.cramerShoupValid isElem d)
        (encrypt := F.cramerShoupEncryptProb H d) (decBound := decBound) Q hQ) n m hm0 hm)
    zero_le

/-! ### Concrete-to-asymptotic recovery -/

/-- Recover asymptotic `INDCCA2On` for native Multiplicative Cramer–Shoup from finite-control
concrete DDH (`WithinDDHControl F`) and keyed CRHF (`WithinCollisionControl F.withKey.encDesc`)
bounds negligible along every polynomial `ControlProfile` (`#11120`). -/
theorem indcca2On_cramerShoup_of_controlWithin
    {H : (F.Desc × List Bool) × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc)
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    {εDDH εCR : ℕ → ControlProfile → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (d n))
      (F.ddhRandomGame fun n => PMF.pure (d n)) (WithinDDHControl F) εDDH)
    (hDDHNeg : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => εDDH n b)
    (hCR : SuccWithin
      (collisionGameFor
        (fun n => (ProbComp.eval (BitString.sampleList (keyLen n))).map fun hk => (d n, hk))
        (fun (p : F.Desc × List Bool) x => (ofBits (H (p, x)) : ZMod (F.order p.1)))
        (fun _ p => F.isCramerShoupHashInput false isElem p.1))
      (WithinCollisionControl (encProd F.encDesc encBits)) εCR)
    (hCRNeg : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => εCR n b) :
    INDCCA2On (F.cramerShoupValid isElem d) encBits encBits
      (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
      (F.cramerShoupDecryptOpt H isElem d) := by
  have hddh := ddh_of_controlWithin hDDH hDDHNeg
  have hinv : Negligible fun n => (1 / F.order (d n) : ℝ≥0) := by
    simpa only [one_div] using hddh.negligible_inv_order
  exact hddh.indcca2On_cramerShoup hH hisElem hd hkeyLen hmem
    (collisionResistantForOn_of_controlWithin hCR hCRNeg) (fun n => (F.prime_order (d n)).pos)
    (fun _ => le_rfl) hinv

/-- Recover asymptotic `INDCCA2ADOn` for native Multiplicative Cramer–Shoup with bit-string
associated data from finite-control concrete DDH and keyed CRHF bounds negligible along every
polynomial `ControlProfile` (`#11120`). -/
theorem indcca2ADOn_cramerShoup_bitStringAD_of_controlWithin
    {H : (F.Desc × List Bool) × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc)
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    {εDDH εCR : ℕ → ControlProfile → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (d n))
      (F.ddhRandomGame fun n => PMF.pure (d n)) (WithinDDHControl F) εDDH)
    (hDDHNeg : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => εDDH n b)
    (hCR : SuccWithin
      (collisionGameFor
        (fun n => (ProbComp.eval (BitString.sampleList (keyLen n))).map fun hk => (d n, hk))
        (fun (p : F.Desc × List Bool) x => (ofBits (H (p, x)) : ZMod (F.order p.1)))
        (fun _ p => F.isCramerShoupHashInput true isElem p.1))
      (WithinCollisionControl (encProd F.encDesc encBits)) εCR)
    (hCRNeg : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => εCR n b) :
    INDCCA2ADOn (F.cramerShoupValid isElem d) encBits encBits encBits
      (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupADEncryptProb encBits H d)
      (F.cramerShoupADDecryptOpt H isElem d) := by
  have hddh := ddh_of_controlWithin hDDH hDDHNeg
  have hinv : Negligible fun n => (1 / F.order (d n) : ℝ≥0) := by
    simpa only [one_div] using hddh.negligible_inv_order
  exact hddh.indcca2ADOn_cramerShoup_bitStringAD hH hisElem hd hkeyLen hmem
    (collisionResistantForOn_of_controlWithin hCR hCRNeg) (fun n => (F.prime_order (d n)).pos)
    (fun _ => le_rfl) hinv

/-- Recover asymptotic `INDCCA2InterleavedOn` for native Multiplicative Cramer–Shoup from
finite-control concrete DDH and keyed CRHF bounds negligible along every polynomial
`ControlProfile` (`#11120`). -/
theorem indcca2InterleavedOn_cramerShoup_of_controlWithin
    {H : (F.Desc × List Bool) × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc)
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    {εDDH εCR : ℕ → ControlProfile → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (d n))
      (F.ddhRandomGame fun n => PMF.pure (d n)) (WithinDDHControl F) εDDH)
    (hDDHNeg : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => εDDH n b)
    (hCR : SuccWithin
      (collisionGameFor
        (fun n => (ProbComp.eval (BitString.sampleList (keyLen n))).map fun hk => (d n, hk))
        (fun (p : F.Desc × List Bool) x => (ofBits (H (p, x)) : ZMod (F.order p.1)))
        (fun _ p => F.isCramerShoupHashInput false isElem p.1))
      (WithinCollisionControl (encProd F.encDesc encBits)) εCR)
    (hCRNeg : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => εCR n b) :
    INDCCA2InterleavedOn (F.cramerShoupValid isElem d) encBits encBits
      (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
      (F.cramerShoupDecryptOpt H isElem d) := by
  have hddh := ddh_of_controlWithin hDDH hDDHNeg
  have hinv : Negligible fun n => (1 / F.order (d n) : ℝ≥0) := by
    simpa only [one_div] using hddh.negligible_inv_order
  exact hddh.indcca2InterleavedOn_cramerShoup hH hisElem hd hkeyLen hmem
    (collisionResistantForOn_of_controlWithin hCR hCRNeg) (fun n => (F.prime_order (d n)).pos)
    (fun _ => le_rfl) hinv

/-! ### `1`-query colliding-hash breaks -/

private theorem exists_of_mem_support_cramerShoupKeyGenProb
    (d : ℕ → F.Desc) (keyLen : ℕ → ℕ) {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.cramerShoupKeyGenProb d keyLen n)).support) :
    ∃ (hk : List Bool) (a : ℕ) (sk : CramerShoupSK ℕ),
      hk.length = keyLen n ∧
      (a : ZMod (F.order (d n))) ≠ 0 ∧
      F.isValidCramerShoupSK (d n) sk = true ∧
      F.isWellFormedCramerShoupPublicKey (d n) keys.1 = true ∧
      keys.1 = F.withKey.encodeCramerShoupPublicKey (d n, hk)
        (F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n))) sk ∧
      keys.2 = encProd encBits encCramerShoupSK (hk, sk) := by
  supp_cases hkeys [cramerShoupKeyGenProb] with ⟨hk, hhk, a, ha, sk, hskMem, hEq⟩
  have hhkLen : hk.length = keyLen n :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList (keyLen n) ▸ hhk)
  have ha0 : (a : ZMod (F.order (d n))) ≠ 0 :=
    F.withKey.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n, hk) ha
  have hskValid : F.isValidCramerShoupSK (d n) sk = true :=
    F.withKey.isValidCramerShoupSK_of_mem_support_sampleCramerShoupNonzeroSK hskMem
  have hpkWF := F.isWellFormedCramerShoupPublicKey_of_mem_support ha hskMem
  have hsmul : F.withKey.smul ((d n, hk), a, F.withKey.encode (d n, hk)
      (F.withKey.generator (d n, hk))) =
      F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n)) :=
    F.withKey.smul_encode (d n, hk) a (F.withKey.generator (d n, hk))
  refine ⟨hk, a, sk, hhkLen, ha0, hskValid, ?_, ?_, ?_⟩
  · rw [hEq]
    exact hpkWF
  · rw [hEq, hsmul]
  · rw [hEq]

private theorem exists_cramerShoupEncrypt_of_key
    (H : F.withKey.Desc × List Bool → List Bool)
    (d : ℕ → F.Desc) {n : ℕ} {hk : List Bool} {a : ℕ} {sk : CramerShoupSK ℕ}
    {mVal : F.Carrier (d n)} {adWord ct keys₁ : List Bool} {b : ℕ}
    (hpk : keys₁ = F.withKey.encodeCramerShoupPublicKey (d n, hk)
      (F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n))) sk)
    (hct : ct = F.withKey.encodeCramerShoupEncrypt H (d n, cramerShoupPkHashKey keys₁)
      (decodeCramerShoupPublicKeyWords (dropDelimited keys₁)) (F.encode (d n) mVal) adWord b) :
    let pkVal := F.withKey.cramerShoupPublicKey (d n, hk) (a : ZMod (F.order (d n)))
      (sk.s : ZMod (F.order (d n))) (sk.t : ZMod (F.order (d n)))
      (sk.s₁ : ZMod (F.order (d n))) (sk.t₁ : ZMod (F.order (d n)))
      (sk.s₂ : ZMod (F.order (d n))) (sk.t₂ : ZMod (F.order (d n)))
    ct = F.withKey.encodeCramerShoupCiphertext (d n, hk)
      (F.withKey.cramerShoupEncrypt H (d n, hk) pkVal mVal adWord
        (b : ZMod (F.order (d n)))) := by
  subst hpk
  rw [hct, F.cramerShoupPkHashKey_encodeCramerShoupPublicKey,
    F.withKey.encodeCramerShoupPublicKey_encode (d n, hk) a sk]
  simp only [encodeCramerShoupPublicKeyValues, encProd_apply, dropDelimited_delimit_append,
    decodeCramerShoupPublicKeyWords_encCramerShoupPublicKeyWords]
  exact F.withKey.encodeCramerShoupEncrypt_encode H (d n, hk) _ mVal adWord b

private theorem cramerShoupADDecryptOpt_of_hash_eq
    (H : F.withKey.Desc × List Bool → List Bool) {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) {n : ℕ} {hk : List Bool} {a : ℕ} {sk : CramerShoupSK ℕ} {b : ℕ}
    (ha : (a : ZMod (F.order (d n))) ≠ 0) (hb : (b : ZMod (F.order (d n))) ≠ 0)
    (hskValid : F.isValidCramerShoupSK (d n) sk = true)
    {mVal shift : F.Carrier (d n)} {adOrig adQuery : List Bool}
    (hhash :
      let pkVal := F.withKey.cramerShoupPublicKey (d n, hk) (a : ZMod (F.order (d n)))
        (sk.s : ZMod (F.order (d n))) (sk.t : ZMod (F.order (d n)))
        (sk.s₁ : ZMod (F.order (d n))) (sk.t₁ : ZMod (F.order (d n)))
        (sk.s₂ : ZMod (F.order (d n))) (sk.t₂ : ZMod (F.order (d n)))
      let ctAlg := F.withKey.cramerShoupEncrypt H (d n, hk) pkVal mVal adOrig
        (b : ZMod (F.order (d n)))
      F.withKey.cramerShoupHashMod H (d n, hk)
        (F.withKey.encodeCramerShoupTuple (d n, hk) ctAlg.v ctAlg.w (ctAlg.e + shift) adQuery) =
      F.withKey.cramerShoupHashMod H (d n, hk)
        (F.withKey.encodeCramerShoupTuple (d n, hk) ctAlg.v ctAlg.w ctAlg.e adOrig)) :
    let pkVal := F.withKey.cramerShoupPublicKey (d n, hk) (a : ZMod (F.order (d n)))
      (sk.s : ZMod (F.order (d n))) (sk.t : ZMod (F.order (d n)))
      (sk.s₁ : ZMod (F.order (d n))) (sk.t₁ : ZMod (F.order (d n)))
      (sk.s₂ : ZMod (F.order (d n))) (sk.t₂ : ZMod (F.order (d n)))
    let ctAlg := F.withKey.cramerShoupEncrypt H (d n, hk) pkVal mVal adOrig
      (b : ZMod (F.order (d n)))
    let ctAlg' : CramerShoupCiphertext (F.Carrier (d n)) :=
      ⟨ctAlg.v, ctAlg.w, ctAlg.e + shift, ctAlg.z'⟩
    F.cramerShoupADDecryptOpt H isElem d n (encProd encBits encCramerShoupSK (hk, sk))
      (F.withKey.encodeCramerShoupCiphertext (d n, hk) ctAlg') adQuery =
      some (F.encode (d n) (mVal + shift)) := by
  intro pkVal ctAlg ctAlg'
  have hdecAlg :
      F.withKey.cramerShoupDecrypt H (d n, hk) (sk.map Nat.cast) ctAlg' adQuery =
        some (mVal + shift) := by
    dsimp only [cramerShoupDecrypt, ctAlg']
    rw [hhash]
    have hok := F.withKey.cramerShoupDecrypt_cramerShoupEncrypt H (d n, hk)
      (a : ZMod (F.order (d n))) (sk.s : ZMod (F.order (d n))) (sk.t : ZMod (F.order (d n)))
      (sk.s₁ : ZMod (F.order (d n))) (sk.t₁ : ZMod (F.order (d n)))
      (sk.s₂ : ZMod (F.order (d n))) (sk.t₂ : ZMod (F.order (d n)))
      (b : ZMod (F.order (d n))) ha hb mVal adOrig
    dsimp only [cramerShoupDecrypt] at hok
    split_ifs at hok with hz
    · have heq : ctAlg.e - ProjectiveHash.projHash F.withKey (d n, hk)
          (sk.s : ZMod (F.order (d n))) (sk.t : ZMod (F.order (d n))) ctAlg.v ctAlg.w = mVal := by
        simpa [ctAlg, pkVal, CramerShoupSK.map] using hok
      split_ifs with hz'
      · congr 1
        calc ctAlg.e + shift -
              ProjectiveHash.projHash F.withKey (d n, hk) (sk.s : ZMod (F.order (d n)))
                (sk.t : ZMod (F.order (d n))) ctAlg.v ctAlg.w
            = (ctAlg.e - ProjectiveHash.projHash F.withKey (d n, hk)
                (sk.s : ZMod (F.order (d n))) (sk.t : ZMod (F.order (d n))) ctAlg.v ctAlg.w) +
                shift := by abel
          _ = mVal + shift := by rw [heq]
      · exact absurd (by simpa [ctAlg, pkVal, CramerShoupSK.map] using hz) hz'
  simp only [cramerShoupADDecryptOpt, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, decodeCramerShoupSK_encCramerShoupSK, beq_self_eq_true, hskValid,
    Bool.and_self, ↓reduceIte]
  rw [F.withKey.decodeCramerShoup_encode H (F.isElemWithKey isElem)
    (F.isElemWithKey_iff hmem), hdecAlg]
  rfl

private theorem computableInPolyTime_targetGen {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        encSilentOption encBits (some (F.encode (d p.1) (F.generator (d p.1)))))
      (encProd encUnary encBits) encBits := by
  have hgen := F.computableInPolyTime_encode_generator
    (hd.comp (ComputableInPolyTime.fst encUnary encBits))
  change ComputableInPolyTime
    (fun p : ℕ × List Bool => true :: F.encode (d p.1) (F.generator (d p.1)))
    (encProd encUnary encBits) encBits
  realize_ppt

/-- **Strict-PPT `1`-query colliding-hash adversary against AD-free Multiplicative Cramer–Shoup**
(`Encryption.cca2GameOn`): submits challenge messages `g` (`bit = false`) and `0` (`bit = true`),
mauls the challenge ciphertext `(v, w, e, z')` to `(v, w, e + g, z')` using `F.add`, queries
decryption once, and tests whether the decrypted word equals `g`. When `H` collides on
`(v, w, e + g, [])` and `(v, w, e, [])`, the verification tag `z'` stays valid and decryption
recovers `g` exactly when `bit = true`. -/
@[expose] def cramerShoupCollidingEMaulAdversary (d : ℕ → F.Desc) : WordCCA2Adversary :=
  maulAdversary
    (fun n _ => F.encode (d n) (F.generator (d n)))
    (fun n _ => F.smul (d n, 0, F.encode (d n) (F.generator (d n))))
    (fun n _ ct =>
      let (v, w, e, z') := decodeBits4 ct
      encBits4 (v, w, F.add (d n, e, F.encode (d n) (F.generator (d n))), z'))
    (fun n _ => encSilentOption encBits (some (F.encode (d n) (F.generator (d n)))))

/-- `cramerShoupCollidingEMaulAdversary` issues `0` Phase 1 queries and `1` Phase 2 query. -/
theorem isQueryBounded_cramerShoupCollidingEMaulAdversary (d : ℕ → F.Desc) :
    (F.cramerShoupCollidingEMaulAdversary d).IsQueryBounded (fun _ => 0) (fun _ => 1) :=
  isQueryBounded_maulAdversary _ _ _ _

/-- `cramerShoupCollidingEMaulAdversary` is uniformly strict oracle PPT whenever `d` is computable
in polynomial time. -/
theorem isPPT_cramerShoupCollidingEMaulAdversary {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (F.cramerShoupCollidingEMaulAdversary d).IsPPT := by
  have hd1 : ComputableInPolyTime (fun p : ℕ × List Bool => d p.1)
      (encProd encUnary encBits) F.encDesc := hd.comp (ComputableInPolyTime.fst _ _)
  have hd2 : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => d p.1)
      encGuessInput F.encDesc := hd.comp (ComputableInPolyTime.fst _ _)
  have hgen1 := F.computableInPolyTime_encode_generator hd1
  have hgen2 := F.computableInPolyTime_encode_generator hd2
  have hzero : ComputableInPolyTime
      (fun p : ℕ × List Bool => F.smul (d p.1, 0, F.encode (d p.1) (F.generator (d p.1))))
      (encProd encUnary encBits) encBits :=
    F.computableInPolyTime_smul_comp hd1 (.const 0) hgen1
  have hdec : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => decodeBits4 p.2.2)
      encGuessInput (encProd encBits (encProd encBits (encProd encBits encBits))) :=
    computableInPolyTime_decodeBits4.comp (by realize_ppt)
  have hmaul : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      let parts := decodeBits4 p.2.2
      encBits4 (parts.1, parts.2.1,
        F.add (d p.1, parts.2.2.1, F.encode (d p.1) (F.generator (d p.1))), parts.2.2.2))
      encGuessInput encBits := by
    have he : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
        (decodeBits4 p.2.2).2.2.1) encGuessInput encBits := by
      realize_ppt
    have hadd := F.computableInPolyTime_add_comp hd2 he hgen2
    realize_ppt [encBits4]
  exact isPPT_maulAdversary hgen1 hzero hmaul (F.computableInPolyTime_targetGen hd)

private theorem maulCond_cramerShoupCollidingEMaul
    (H : F.withKey.Desc × List Bool → List Bool) {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) (keyLen : ℕ → ℕ) {n : ℕ}
    (hcol : ∀ hk : List Bool, hk.length = keyLen n → ∀ v w e : F.Carrier (d n),
      F.withKey.cramerShoupHashMod H (d n, hk)
        (F.withKey.encodeCramerShoupTuple (d n, hk) v w (e + F.generator (d n)) []) =
      F.withKey.cramerShoupHashMod H (d n, hk)
        (F.withKey.encodeCramerShoupTuple (d n, hk) v w e []))
    (bit : Bool) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.cramerShoupKeyGenProb d keyLen n)).support)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (F.cramerShoupEncryptProb H d n keys.1
      (if bit then F.smul (d n, 0, F.encode (d n) (F.generator (d n)))
        else F.encode (d n) (F.generator (d n))))).support) :
    let maul := fun n _ ct =>
      let parts := decodeBits4 ct
      encBits4 (parts.1, parts.2.1,
        F.add (d n, parts.2.2.1, F.encode (d n) (F.generator (d n))), parts.2.2.2)
    maul n keys.1 ct ≠ ct ∧
      (encSilentOption encBits (F.cramerShoupDecryptOpt H isElem d n keys.2 (maul n keys.1 ct)) =
        encSilentOption encBits (some (F.encode (d n) (F.generator (d n)))) ↔ bit = true) := by
  intro maul
  obtain ⟨hk, a, sk, hhkLen, ha0, hskValid, hpkWF, hpk, hsk⟩ :=
    F.exists_of_mem_support_cramerShoupKeyGenProb d keyLen hkeys
  have hm0 : F.smul (d n, 0, F.encode (d n) (F.generator (d n))) = F.encode (d n) 0 := by
    simpa using F.smul_encode (d n) 0 (F.generator (d n))
  let mVal : F.Carrier (d n) := if bit then 0 else F.generator (d n)
  have hmWord : (if bit then F.smul (d n, 0, F.encode (d n) (F.generator (d n)))
      else F.encode (d n) (F.generator (d n))) = F.encode (d n) mVal := by
    cases bit <;> simp [mVal, hm0]
  supp_cases hct [cramerShoupEncryptProb, hpkWF, ↓reduceIte, hmWord] with ⟨b, hb, rfl⟩
  have hctEq := F.exists_cramerShoupEncrypt_of_key H d hpk rfl
    (mVal := mVal) (adWord := []) (b := b)
  set pkVal := F.withKey.cramerShoupPublicKey (d n, hk) (a : ZMod (F.order (d n)))
    (sk.s : ZMod _) (sk.t : ZMod _) (sk.s₁ : ZMod _) (sk.t₁ : ZMod _)
    (sk.s₂ : ZMod _) (sk.t₂ : ZMod _)
  set ctAlg := F.withKey.cramerShoupEncrypt H (d n, hk) pkVal mVal [] (b : ZMod (F.order (d n)))
  let ctAlg' : CramerShoupCiphertext _ := ⟨ctAlg.v, ctAlg.w, ctAlg.e + F.generator (d n), ctAlg.z'⟩
  have hmaulEq : maul n keys.1 (F.withKey.encodeCramerShoupCiphertext (d n, hk) ctAlg) =
      F.withKey.encodeCramerShoupCiphertext (d n, hk) ctAlg' := by
    dsimp only [maul, encodeCramerShoupCiphertext, CramerShoupCiphertext.map]
    rw [show encCramerShoupCiphertextWords ⟨F.encode (d n) ctAlg.v, F.encode (d n) ctAlg.w,
        F.encode (d n) ctAlg.e, F.encode (d n) ctAlg.z'⟩ =
      encBits4 (F.encode (d n) ctAlg.v, F.encode (d n) ctAlg.w, F.encode (d n) ctAlg.e,
        F.encode (d n) ctAlg.z') from rfl, decodeBits4_encBits4, F.add_encode]
    rfl
  rw [hctEq, hmaulEq]
  constructor
  · intro hEq
    have hDec := congrArg decodeCramerShoupCiphertextWords hEq
    simp only [encodeCramerShoupCiphertext,
      decodeCramerShoupCiphertextWords_encCramerShoupCiphertextWords,
      CramerShoupCiphertext.map, CramerShoupCiphertext.mk.injEq, ctAlg'] at hDec
    exact F.generator_ne_zero (d n) (by simpa [ctAlg] using F.encode_injective (d n) hDec.2.2.1)
  · rw [hsk, cramerShoupDecryptOpt, F.cramerShoupADDecryptOpt_of_hash_eq H hmem d ha0
      (F.withKey.natCast_ne_zero_of_mem_sampleNonzeroExp n _ hb) hskValid
      (hcol hk hhkLen ctAlg.v ctAlg.w ctAlg.e)]
    constructor
    · intro hTarget
      have hVal := F.encode_injective (d n)
        (Option.some.inj ((encSilentOption encBits).injective hTarget))
      cases bit with
      | false =>
        have hg0 : F.generator (d n) = 0 := by simpa [mVal] using hVal
        exact (F.generator_ne_zero (d n) hg0).elim
      | true => rfl
    · rintro rfl
      simp [mVal]

/-- When `cramerShoupHashMod H` collides on `(v, w, e + g, [])` and `(v, w, e, [])` under every
`keyLen n`-bit hash key, the `1`-query adversary `cramerShoupCollidingEMaulAdversary` distinguishes
world `false` from world `true` in `cca2GameOn` with exact advantage `1`. -/
theorem advantage_cca2GameOn_cramerShoupCollidingEMaul_eq_one
    (H : F.withKey.Desc × List Bool → List Bool) {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) (keyLen : ℕ → ℕ) {n : ℕ}
    (hcol : ∀ hk : List Bool, hk.length = keyLen n → ∀ v w e : F.Carrier (d n),
      F.withKey.cramerShoupHashMod H (d n, hk)
        (F.withKey.encodeCramerShoupTuple (d n, hk) v w (e + F.generator (d n)) []) =
      F.withKey.cramerShoupHashMod H (d n, hk)
        (F.withKey.encodeCramerShoupTuple (d n, hk) v w e [])) :
    Game.advantage
      (ProbComp.eval (cca2GameOn (F.cramerShoupValid isElem d) encBits
        (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
        (F.cramerShoupDecryptOpt H isElem d) (F.cramerShoupCollidingEMaulAdversary d) false n))
      (ProbComp.eval (cca2GameOn (F.cramerShoupValid isElem d) encBits
        (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
        (F.cramerShoupDecryptOpt H isElem d) (F.cramerShoupCollidingEMaulAdversary d) true n)) =
      1 := by
  refine advantage_cca2GameOn_maulAdversary (fun keys _ => ?_)
    (fun bit keys hkeys ct hct => F.maulCond_cramerShoupCollidingEMaul H hmem d keyLen hcol
      bit hkeys hct)
  have hm0 : F.smul (d n, 0, F.encode (d n) (F.generator (d n))) = F.encode (d n) 0 := by
    simpa using F.smul_encode (d n) 0 (F.generator (d n))
  simp only [cramerShoupValid, hm0, (hmem _ _).mpr ⟨_, rfl⟩, Bool.and_self]

/-- Any concrete 1CCA security predicate admitting `cramerShoupCollidingEMaulAdversary` at `(n, r)`
cannot hold with error `ε n r < 1` when `H` collides on `(v, w, e + g, [])` and `(v, w, e, [])`
under every `keyLen n`-bit hash key. -/
theorem not_indcca2Within_cramerShoup_of_collidingE
    {Resource : Type*} {Within : ℕ → Resource → WordCCA2Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (H : F.withKey.Desc × List Bool → List Bool) {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) (keyLen : ℕ → ℕ) {n : ℕ} {r : Resource}
    (hW : Within n r (F.cramerShoupCollidingEMaulAdversary d))
    (hε : ε n r < 1)
    (hcol : ∀ hk : List Bool, hk.length = keyLen n → ∀ v w e : F.Carrier (d n),
      F.withKey.cramerShoupHashMod H (d n, hk)
        (F.withKey.encodeCramerShoupTuple (d n, hk) v w (e + F.generator (d n)) []) =
      F.withKey.cramerShoupHashMod H (d n, hk)
        (F.withKey.encodeCramerShoupTuple (d n, hk) v w e [])) :
    ¬ IndistinguishableWithin
      (fun adversary k => ProbComp.eval (cca2GameOn (F.cramerShoupValid isElem d) encBits
        (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
        (F.cramerShoupDecryptOpt H isElem d) adversary false k))
      (fun adversary k => ProbComp.eval (cca2GameOn (F.cramerShoupValid isElem d) encBits
        (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
        (F.cramerShoupDecryptOpt H isElem d) adversary true k))
      Within ε :=
  IndistinguishableWithin.not_of_lt n r (F.cramerShoupCollidingEMaulAdversary d) hW
    (by
      rw [F.advantage_cca2GameOn_cramerShoupCollidingEMaul_eq_one H hmem d keyLen hcol]
      exact hε)

/-- **Strict-PPT `1`-query colliding-associated-data adversary against Multiplicative Cramer–Shoup
with associated data** (`Encryption.cca2ADGameOn`): submits challenge messages `0` (`bit = false`)
and `g` (`bit = true`) under associated data `ad₀`, replays the untouched challenge ciphertext `ct`
under distinct associated data `ad₁ ≠ ad₀` (`1` Phase 2 decryption query, never blocked by the
`(ct, encAD ad₀)` challenge-exclusion check), and tests whether the returned word equals `g`. -/
def cramerShoupCollidingADAdversary {AD : Type} (encAD : AD ↪ List Bool)
    (d : ℕ → F.Desc) (ad₀ ad₁ : AD) : WordADCCA2Adversary AD :=
  adIgnoreAdversary encAD
    (fun n _ => F.smul (d n, 0, F.encode (d n) (F.generator (d n))))
    (fun n _ => F.encode (d n) (F.generator (d n)))
    (fun _ _ => ad₀)
    (fun _ _ => ad₁)
    (fun n _ => encSilentOption encBits (some (F.encode (d n) (F.generator (d n)))))

/-- `cramerShoupCollidingADAdversary` issues `0` Phase 1 queries and `1` Phase 2 query. -/
theorem isQueryBounded_cramerShoupCollidingADAdversary {AD : Type} (encAD : AD ↪ List Bool)
    (d : ℕ → F.Desc) (ad₀ ad₁ : AD) :
    (F.cramerShoupCollidingADAdversary encAD d ad₀ ad₁).IsQueryBounded (fun _ => 0) (fun _ => 1) :=
  isQueryBounded_adIgnoreAdversary encAD _ _ _ _ _

/-- `cramerShoupCollidingADAdversary` is uniformly strict oracle PPT whenever `d` is computable in
polynomial time. -/
theorem isPPT_cramerShoupCollidingADAdversary {AD : Type} (encAD : AD ↪ List Bool)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) (ad₀ ad₁ : AD) :
    (F.cramerShoupCollidingADAdversary encAD d ad₀ ad₁).IsPPT encAD := by
  have hd' : ComputableInPolyTime (fun p : ℕ × List Bool => d p.1)
      (encProd encUnary encBits) F.encDesc := hd.comp (ComputableInPolyTime.fst _ _)
  have hgen := F.computableInPolyTime_encode_generator hd'
  have hzero := F.computableInPolyTime_smul_comp hd' (.const 0) hgen
  exact isPPT_adIgnoreAdversary encAD hzero hgen (.const ad₀) (.const ad₁)
    (F.computableInPolyTime_targetGen hd)

/-- When `cramerShoupHashMod H` collides on `(v, w, e, encAD ad₁)` and `(v, w, e, encAD ad₀)` for
distinct `ad₁ ≠ ad₀` under every `keyLen n`-bit hash key, the `1`-query adversary
`cramerShoupCollidingADAdversary` distinguishes `false` from `true` in `cca2ADGameOn` with exact
advantage `1`. -/
theorem advantage_cca2ADGameOn_cramerShoupCollidingAD_eq_one
    {AD : Type} (encAD : AD ↪ List Bool)
    (H : F.withKey.Desc × List Bool → List Bool) {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) (keyLen : ℕ → ℕ) {n : ℕ} {ad₀ ad₁ : AD} (had : ad₁ ≠ ad₀)
    (hcol : ∀ hk : List Bool, hk.length = keyLen n → ∀ v w e : F.Carrier (d n),
      F.withKey.cramerShoupHashMod H (d n, hk)
        (F.withKey.encodeCramerShoupTuple (d n, hk) v w e (encAD ad₁)) =
      F.withKey.cramerShoupHashMod H (d n, hk)
        (F.withKey.encodeCramerShoupTuple (d n, hk) v w e (encAD ad₀))) :
    Game.advantage
      (ProbComp.eval (cca2ADGameOn (F.cramerShoupValid isElem d) encAD encBits
        (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupADEncryptProb encAD H d)
        (F.cramerShoupADDecryptOpt H isElem d)
        (F.cramerShoupCollidingADAdversary encAD d ad₀ ad₁) false n))
      (ProbComp.eval (cca2ADGameOn (F.cramerShoupValid isElem d) encAD encBits
        (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupADEncryptProb encAD H d)
        (F.cramerShoupADDecryptOpt H isElem d)
        (F.cramerShoupCollidingADAdversary encAD d ad₀ ad₁) true n)) = 1 := by
  have hm0 : F.smul (d n, 0, F.encode (d n) (F.generator (d n))) = F.encode (d n) 0 := by
    simpa using F.smul_encode (d n) 0 (F.generator (d n))
  have hworld (bit : Bool) :
      ProbComp.eval (cca2ADGameOn (F.cramerShoupValid isElem d) encAD encBits
        (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupADEncryptProb encAD H d)
        (F.cramerShoupADDecryptOpt H isElem d)
        (F.cramerShoupCollidingADAdversary encAD d ad₀ ad₁) bit n) = PMF.pure bit := by
    refine eval_cca2ADGameOn_adIgnoreAdversary (fun _ _ => by
        simp [cramerShoupValid, hm0, (hmem _ _).mpr ⟨_, rfl⟩])
      (fun _ _ => had) fun keys hkeys ct hct => ?_
    obtain ⟨hk, a, sk, hhkLen, ha0, hskValid, hpkWF, hpk, hsk⟩ :=
      F.exists_of_mem_support_cramerShoupKeyGenProb d keyLen hkeys
    let mVal : F.Carrier (d n) := if bit then F.generator (d n) else 0
    have hmWord : (if bit then F.encode (d n) (F.generator (d n))
        else F.smul (d n, 0, F.encode (d n) (F.generator (d n)))) = F.encode (d n) mVal := by
      cases bit <;> simp [mVal, hm0]
    supp_cases hct [cramerShoupADEncryptProb, hpkWF, ↓reduceIte, hmWord] with ⟨b, hb, rfl⟩
    have hb0 : (b : ZMod (F.order (d n))) ≠ 0 :=
      F.withKey.natCast_ne_zero_of_mem_sampleNonzeroExp n _ hb
    have hctEq := F.exists_cramerShoupEncrypt_of_key H d hpk rfl
      (mVal := mVal) (adWord := encAD ad₀) (b := b)
    have hdecOpt : F.cramerShoupADDecryptOpt H isElem d n keys.2
        (F.withKey.encodeCramerShoupEncrypt H (d n, cramerShoupPkHashKey keys.1)
          (decodeCramerShoupPublicKeyWords (dropDelimited keys.1)) (F.encode (d n) mVal)
          (encAD ad₀) b) (encAD ad₁) =
        some (F.encode (d n) mVal) := by
      rw [hctEq, hsk]
      simpa [add_zero] using F.cramerShoupADDecryptOpt_of_hash_eq H hmem d ha0 hb0 hskValid
        (shift := 0) (by simpa [add_zero] using hcol hk hhkLen _ _ _)
    rw [hdecOpt]
    constructor
    · intro hEq
      have hVal := F.encode_injective (d n)
        (Option.some.inj ((encSilentOption encBits).injective hEq))
      cases bit with
      | false => exact (F.generator_ne_zero (d n) hVal.symm).elim
      | true => rfl
    · rintro rfl
      simp [mVal]
  rw [hworld false, hworld true, Game.advantage_pure_false_left]
  simp [Game.succProbability]

/-- Any concrete 1CCA-AD security predicate admitting `cramerShoupCollidingADAdversary` at
`(n, r)` cannot hold with error `ε n r < 1` when `H` collides on `(v, w, e, encAD ad₁)` and
`(v, w, e, encAD ad₀)` for distinct `ad₁ ≠ ad₀` under every `keyLen n`-bit hash key. -/
theorem not_indcca2ADWithin_cramerShoup_of_collidingAD
    {AD : Type} {Resource : Type*} {Within : ℕ → Resource → WordADCCA2Adversary AD → Prop}
    {ε : ℕ → Resource → ℝ≥0} (encAD : AD ↪ List Bool)
    (H : F.withKey.Desc × List Bool → List Bool) {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) (keyLen : ℕ → ℕ) {n : ℕ} {r : Resource} {ad₀ ad₁ : AD}
    (had : ad₁ ≠ ad₀) (hW : Within n r (F.cramerShoupCollidingADAdversary encAD d ad₀ ad₁))
    (hε : ε n r < 1)
    (hcol : ∀ hk : List Bool, hk.length = keyLen n → ∀ v w e : F.Carrier (d n),
      F.withKey.cramerShoupHashMod H (d n, hk)
        (F.withKey.encodeCramerShoupTuple (d n, hk) v w e (encAD ad₁)) =
      F.withKey.cramerShoupHashMod H (d n, hk)
        (F.withKey.encodeCramerShoupTuple (d n, hk) v w e (encAD ad₀))) :
    ¬ IndistinguishableWithin
      (fun adversary k => ProbComp.eval (cca2ADGameOn (F.cramerShoupValid isElem d) encAD encBits
        (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupADEncryptProb encAD H d)
        (F.cramerShoupADDecryptOpt H isElem d) adversary false k))
      (fun adversary k => ProbComp.eval (cca2ADGameOn (F.cramerShoupValid isElem d) encAD encBits
        (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupADEncryptProb encAD H d)
        (F.cramerShoupADDecryptOpt H isElem d) adversary true k))
      Within ε :=
  IndistinguishableWithin.not_of_lt n r (F.cramerShoupCollidingADAdversary encAD d ad₀ ad₁) hW
    (by
      rw [F.advantage_cca2ADGameOn_cramerShoupCollidingAD_eq_one encAD H hmem d keyLen had hcol]
      exact hε)

end Cslib.Crypto.PrimeOrderGroupFamily
