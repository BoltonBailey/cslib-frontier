/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Core
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Sampling
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop

/-!
# PVW08 Dual-Mode DDH UC Oblivious Transfer: Honest-Sender DDH Reduction (`0 ∉ C`)

Proves the concrete `DDHAdv + q⁻¹ + 25 / 2 ^ κ` distinguishing advantage bound
(`advantage_pvwOT_honestSender_sampled_le`) for the fair-coin (`PrimeOrderGroupFamily.sampleExp`)
sanitized protocol `pvwOTProtocol` (a shifted-key variant of the dual-mode DDH cryptosystem of
[PeikertVaikuntanathanWaters2008], Sections 3–5, locator not verified) against `fot Bool` with
unified simulator `pvwOTSim` and the dummy adversary whenever sender `0` is honest (`0 ∉ C`,
covering `C = {1}` and `C = ∅`), in the single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid UC
port model (#8377 / #5293):

* **Corrupted receiver (`C = {1}`):** One DDH hop on `(h, u, v)` switches from Decryption Mode
  `(α • g, y • g, (α * y) • g)` to Messy Mode `(α • g, y • g, z • g)`. Whenever `z ≠ α * y` (all
  but `1 / q` of choices), at most one branch of any canonical key `(A, B)` satisfies
  `B_j = α • A_j`, so `pvwExtractChoice` leaves the opposite branch messy and
  `pvwEncryptBranch_messy_eq` yields exact `0`-error kernel intertwining on the ideal-sampling hop.
* **Both honest (`C = ∅`):** The CRS stays in Decryption Mode `(α • g, y • g, (α * y) • g)`. An
  exact `0`-error kernel shifts receiver `1`'s key to `(w • g, (α * w) • g)` (`w = r + b * y`) and
  delivers `msgs.select b` directly via `pvw_decrypt_correct`. One DDH hop on `(h, A, B)` (sampling
  `y` locally for `u = y • g, v = y • h` without knowing `α`) replaces it with `(w₁ • g, w₂ • g)`.
  Whenever `w₂ ≠ α * w₁` (all but `1 / q` of choices), both branches are simultaneously messy
  (`B₀ - α • A₀ = B₁ - α • A₁ ≠ 0`), so encrypting `⟨false, false⟩` matches encrypting `msgs`.
* **Fair-coin switching:** The exact-sampling (`pvwUnifExp`) protocol `pvwOTProtocolIdeal`,
  `pvwOTSimIdeal`, both-honest hybrid machine, and DDH distinguisher serve only as private
  intermediate hybrid hops, replaced via `Sampling.lean` statistical switching by
  `pvwBothHonestMachineSampled` and `pvwDDHDistinguisherSampled`.

## Scope notes

`pvwDDHDistinguisherSampled` runs an arbitrary environment `Z` (no call bound is assumed) with
auxiliary input sampled from `draw`. No `DDHDistinguisher.IsPPT` hypothesis is assumed here; the
uniform strict-PPT certificates for `pvwOTSim`, `compSim`, and `pvwDDHDistinguisherSampled` and
asymptotic `UC.Computational.EmulatesOn` composition are proved in `Certificates.lean` and
`Realize.lean` (#8377 / #5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PVWBothHonestState`,
  `Cslib.Crypto.Protocols.UC.pvwBothHonestMachineSampled`: state and fair-coin (`sampleExp`)
  clamped fixed-`(crs, pk)` both-honest machine for `C = ∅`.
* `Cslib.Crypto.Protocols.UC.pvwDDHDistinguisherSampled`: fair-coin (`sampleExp`) explicit
  `DDHDistinguisher`.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_pvwOT_honestSender_sampled_le`: concrete
  `DDHAdv + (F.order (d κ))⁻¹ + 25 / 2 ^ κ` bound for `pvwOTProtocol` vs. `fot Bool` with
  `pvwOTSim` for every `C` with `0 ∉ C`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified; dual-mode
  cryptosystems, generic UC OT protocol, and DDH instantiation).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH) and Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability PVWOTInternal
open scoped ENNReal NNReal

/-! ### Both-honest hybrid machine and unified DDH distinguisher -/

/-- State of `pvwBothHonestMachineSampled` and its private exact-sampling hybrid counterpart
(no receiver discrete-log randomness stored). -/
structure PVWBothHonestState : Type where
  /-- Honest sender `0`'s message pair, write-once. -/
  senderMsgs : Option (OTMessages Bool) := none
  /-- Honest sender `0`'s ciphertext pair, write-once. -/
  senderCT : Option PVWSendMsg := none
  /-- Honest receiver `1`'s choice bit, write-once. -/
  recvBit : Option Bool := none
  /-- Honest receiver `1`'s delivered or aborted output, write-once. -/
  recvOut : Option (OTOutput Bool) := none
  deriving DecidableEq, Repr

/-- Private exact-sampling (`pvwUnifExp`) closed execution machine for `C = ∅` with a fixed `crs`
and pre-fixed receiver key `pk₀`. When `dummy = false`, `deliverPK pk₀` encrypts `msgs`; when
`dummy = true`, it encrypts `⟨false, false⟩`. On `deliverCT`, honest receiver `1` outputs
`msgs.select b` directly. -/
private def pvwBothHonestMachine (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (pk₀ : PVWRecvMsg) (dummy : Bool) : Machine OracleSpec.empty PVWExecSpec where
  State := PVWBothHonestState
  init := pure {}
  handle
    | .inl (i, x), st =>
      if i = 0 then
        match x, st.senderMsgs with
        | .send msgs, none => pure (none, { st with senderMsgs := some msgs })
        | _, _ => pure (none, st)
      else match x with
        | .choose b =>
          if st.recvBit.isNone then pure (none, { st with recvBit := some b }) else pure (none, st)
        | .query => pure (st.recvOut, st)
        | .send _ => pure (none, st)
    | .inr (.inl _), st => pure (.inl none, st)
    | .inr (.inr (.inl .readPK)), st =>
      pure (.inr (.inl (.pk (if st.recvBit.isSome then some pk₀ else none))), st)
    | .inr (.inr (.inl (.deliverPK pk))), st =>
      match st.senderMsgs, st.senderCT with
      | some msgs, none =>
        if st.recvBit.isSome && (pk == pk₀) then do
          let payload : OTMessages Bool := if dummy then ⟨false, false⟩ else msgs
          let ct ← ProbOracleComp.sample (pvwSampleEncPair F desc crs pk₀ payload)
          pure (.inr (.inl .ack), { st with senderCT := some ct })
        else pure (.inr (.inl .ack), st)
      | _, _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl .readCT)), st => pure (.inr (.inl (.ct st.senderCT)), st)
    | .inr (.inr (.inl (.deliverCT ct))), st =>
      match st.recvOut, st.senderMsgs, st.recvBit with
      | none, some msgs, some b =>
        if st.senderCT == some ct then
          pure (.inr (.inl .ack), { st with recvOut := some (.delivered (msgs.select b)) })
        else pure (.inr (.inl .ack), st)
      | _, _, _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl .abort)), st =>
      match st.recvOut with
      | none => pure (.inr (.inl .ack), { st with recvOut := some .aborted })
      | some _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inr (.inl _))), st => pure (.inr (.inr (.inl none)), st)
    | .inr (.inr (.inr (.inr ()))), st => pure (.inr (.inr (.inr crs)), st)

/-- Private exact-sampling (`pvwUnifExp`) intermediate DDH distinguisher used internally in the
honest-sender hybrid step towards `pvwDDHDistinguisherSampled` (`0 ∉ C`). -/
private def pvwDDHDistinguisher (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) :
    F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  if (1 : Fin 2) ∈ C then
    fun κ desc h u v => do
      let z ← draw κ
      let crs : CRSTriple := { h := F.encode desc h, u := F.encode desc u, v := F.encode desc v }
      (pvwFixedCRSMachine F desc crs C).run (Z κ z)
  else
    fun κ desc h a b => do
      let y ← pvwUnifExp (F.order desc)
      let z ← draw κ
      let wg := F.encode desc (F.generator desc)
      let wh := F.encode desc h
      let crs : CRSTriple := { h := wh, u := F.smul (desc, y, wg), v := F.smul (desc, y, wh) }
      let pk₀ : PVWRecvMsg := { a := F.encode desc a, b := F.encode desc b }
      (pvwBothHonestMachine F.toPrimeOrderGroupFamily desc crs pk₀ false).run (Z κ z)

/-! ### Shared PMF helper -/

private theorem map_eq_bind_pure_map {α β γ : Type} (p : PMF (α × β)) (f : β → γ) :
    p.map (fun x => (x.1, f x.2)) = p.bind fun x => (PMF.pure (f x.2)).map (x.1, ·) := by
  simp only [← PMF.bind_pure_comp, Function.comp_def, PMF.pure_bind]

/-! ### Case 1: Corrupted receiver, honest sender (`C = {1}`) -/

private structure CRInv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (s : PVWSimState × OTState Bool) : Prop where
  hcrs : s.1.crs = crsOfExponents F desc α y z
  halpha : s.1.alpha = α.val
  hab : s.2.aborted = false
  hnone : s.1.simCT = none → s.2.receiverChoice = none ∧ s.2.delivered = false

private def crRep (p : PVWSimState × OTState Bool) : PVWState :=
  { senderMsgs := p.2.senderMsgs, senderCT := p.1.simCT }

private abbrev CRStepProp (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y z : ZMod (F.order (d κ)))
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (s : PVWSimState × OTState Bool) : Prop :=
  let Fp := F.toPrimeOrderGroupFamily
  pvwFixedStep F (d κ) (crsOfExponents Fp (d κ) α y z) {1} q (crRep s) =
    (pvwIdealStep F d κ {1} q s).map (fun p => (p.1, crRep p.2)) ∧
    ∀ p ∈ (pvwIdealStep F d κ {1} q s).support, CRInv Fp (d κ) α y z p.2

private theorem eval_pvwSampleEncPair_messy_match (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (hz : z ≠ α * y) (A B : F.Carrier desc) (msgs : OTMessages Bool) :
    let crs := crsOfExponents F desc α y z
    let pk : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
    let b := pvwExtractChoice F desc α.val pk
    let simMsgs : OTMessages Bool :=
      if b then ⟨false, msgs.select true⟩ else ⟨msgs.select false, false⟩
    (pvwSampleEncPair F desc crs pk msgs).eval =
      (pvwSampleEncPair F desc crs pk simMsgs).eval := by
  dsimp only; rw [eval_pvwSampleEncPair, eval_pvwSampleEncPair]
  by_cases hBA : B = α • A
  · have hb : pvwExtractChoice F desc α.val { a := F.encode desc A, b := F.encode desc B } =
        false := by simp [pvwExtractChoice, hBA, F.smul_encode]
    have hm1 : B - z • F.generator desc ≠ α • (A - y • F.generator desc) := by
      intro heq; apply hz
      have h0 : (z - α * y) • F.generator desc = 0 := by
        rw [sub_smul, mul_smul]; rw [smul_sub, ← hBA] at heq
        exact sub_eq_zero.mpr (sub_right_inj.mp heq)
      exact sub_eq_zero.mp (F.smul_generator_injective desc (by dsimp only; rw [h0, zero_smul]))
    simp only [hb, Bool.false_eq_true, ↓reduceIte, OTMessages.select]
    refine congrArg _ (funext fun _ => ?_)
    rw [pvwEncryptBranch_messy_eq F desc α y z true (by simpa only [↓reduceIte] using hm1) msgs.m₁]
  · have hb : pvwExtractChoice F desc α.val { a := F.encode desc A, b := F.encode desc B } =
        true := by
      simp only [pvwExtractChoice, F.smul_encode, ZMod.natCast_zmod_val, Bool.not_eq_true',
        beq_eq_false_iff_ne]
      exact fun heq => hBA (F.encode_injective desc heq)
    simp only [hb, ↓reduceIte, OTMessages.select]
    rw [pvwEncryptBranch_messy_eq F desc α y z false
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using hBA) msgs.m₀]

private theorem cr_step_deliverPK_active (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y z : ZMod (F.order (d κ))) (hz : z ≠ α * y) (pk : PVWRecvMsg)
    (stS : PVWSimState) (fSt : OTState Bool) (msgs : OTMessages Bool)
    (hs : CRInv F.toPrimeOrderGroupFamily (d κ) α y z (stS, fSt))
    (hct : stS.simCT = none) (hsm : fSt.senderMsgs = some msgs)
    (hvalid : (F.isElem (d κ, pk.a) && F.isElem (d κ, pk.b)) = true) :
    CRStepProp F d κ α y z (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hvalid
  obtain ⟨A, _, hA⟩ := F.exists_decode_eq_some_of_isElem ha
  obtain ⟨B, _, hB⟩ := F.exists_decode_eq_some_of_isElem hb
  have hpkEq : pk = { a := F.encode (d κ) A, b := F.encode (d κ) B } := by
    cases pk; simp only [PVWRecvMsg.mk.injEq]; exact ⟨hA.symm, hB.symm⟩
  obtain ⟨hrc, _⟩ := hs.hnone hct
  have hcrs : stS.crs = crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y z := hs.hcrs
  have halpha : stS.alpha = α.val := hs.halpha
  have hab : fSt.aborted = false := hs.hab
  dsimp only at hrc
  let crs := crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y z
  let b := pvwExtractChoice F.toPrimeOrderGroupFamily (d κ) α.val pk
  let simMsgs : OTMessages Bool :=
    if b then ⟨false, msgs.select true⟩ else ⟨msgs.select false, false⟩
  let fSt' : OTState Bool := { fSt with receiverChoice := some b, delivered := true }
  have hR : pvwIdealStep F d κ {1} (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) =
      (pvwSampleEncPair F.toPrimeOrderGroupFamily (d κ) crs pk simMsgs).eval.map fun ct =>
        (.inr (.inl .ack), ({ stS with simCT := some ct }, fSt')) := by
    rw [pvwIdealStep_inr]
    simp only [pvwOTSimAtIdeal, StateT.run, h0, h1, hct, hvalid, ↓reduceIte,
      evalFotSimProg_bind, evalFotSimProg_query_inr, evalFotSimProg_query_inl_of_mem h1,
      evalFotSimProg_sample, evalFotSimProg_pure, fot, h10, OTState.status, hsm, hrc, hab,
      halpha, hcrs, OTState.receiverOutput, Option.isSome_some, Option.isNone_none,
      Bool.not_false, Bool.false_eq_true, Bool.and_self, ProbComp.eval_pure, PMF.pure_map,
      PMF.pure_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
    cases hb' : pvwExtractChoice F.toPrimeOrderGroupFamily (d κ) α.val pk <;>
      simp [crs, b, simMsgs, fSt', hb', hsm, hab, PMF.map, Function.comp_def]
  refine ⟨?_, fun p hp => by
    rw [hR, PMF.mem_support_map_iff] at hp; rcases hp with ⟨_, _, rfl⟩
    exact ⟨hcrs, halpha, hab, fun h => by cases h⟩⟩
  rw [hR, PMF.map_comp]
  simp only [pvwFixedStep, crRep, pvwFixedCRSMachine, StateT.run, h0, h1, hsm, hct, hvalid,
    ↓reduceIte, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure,
    Function.comp_def, PMF.map]
  subst hpkEq
  rw [eval_pvwSampleEncPair_messy_match F.toPrimeOrderGroupFamily (d κ) α y z hz A B msgs]
  simp only [crs, b, simMsgs, fSt', hsm]

private theorem cr_step_deliverPK (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y z : ZMod (F.order (d κ))) (hz : z ≠ α * y) (pk : PVWRecvMsg)
    (stS : PVWSimState) (fSt : OTState Bool)
    (hs : CRInv F.toPrimeOrderGroupFamily (d κ) α y z (stS, fSt)) :
    CRStepProp F d κ α y z (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  cases hct : stS.simCT with
  | some _ =>
    rw [CRStepProp, pvwIdealStep_inr]
    cases hsm : fSt.senderMsgs <;>
      simp [pvwFixedStep, crRep, pvwFixedCRSMachine, pvwOTSimAtIdeal, h0, hct, hsm, StateT.run, hs]
  | none =>
    by_cases hvalid : (F.isElem (d κ, pk.a) && F.isElem (d κ, pk.b)) = true
    · cases hsm : fSt.senderMsgs with
      | none =>
        rw [CRStepProp, pvwIdealStep_inr]
        simp [pvwFixedStep, crRep, pvwFixedCRSMachine, pvwOTSimAtIdeal, h0, h1, hct, hsm, hvalid,
          StateT.run, evalFotSimProg_bind, evalFotSimProg_query_inr, fot, OTState.status, hs]
      | some msgs => exact cr_step_deliverPK_active F d κ α y z hz pk stS fSt msgs hs hct hsm hvalid
    · have hvF := Bool.eq_false_iff.mpr hvalid
      rw [CRStepProp, pvwIdealStep_inr]
      cases hsm : fSt.senderMsgs <;>
        simp [pvwFixedStep, crRep, pvwFixedCRSMachine, pvwOTSimAtIdeal, h0, h1, hct, hsm, hvF,
          StateT.run, hs]

private theorem eval_fixedCRS_eq_ideal_corruptReceiver_of_ne (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (α y z : ZMod (F.order (d κ))) (hz : z ≠ α * y)
    (prog : ProbOracleComp PVWExecSpec Bool) :
    let crs := crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y z
    ((pvwFixedCRSMachine F (d κ) crs {1}).run prog).eval =
      ((pvwIdealFromInit F d κ {1} { crs := crs, alpha := α.val, y := y.val }).run prog).eval := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  let crs := crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y z
  have hstep : ∀ q s, CRInv F.toPrimeOrderGroupFamily (d κ) α y z s →
      CRStepProp F d κ α y z q s := by
    intro q ⟨stS, fSt⟩ hs
    have hcrs : stS.crs = crs := hs.hcrs
    rcases q with ⟨i, x⟩ | qNet
    · fin_cases i
      · change CRStepProp F d κ α y z (.inl (0, x)) (stS, fSt)
        rw [CRStepProp, pvwIdealStep_inl_of_notMem _ _ _ h0]
        cases x with
        | send msgs =>
          cases hsm : fSt.senderMsgs with
          | none =>
            refine ⟨by simp [pvwFixedStep, crRep, pvwFixedCRSMachine, h0, fot, hsm, StateT.run],
              fun p hp => by
                simp only [fot, ↓reduceIte, hsm, Option.isNone_none, ProbComp.eval_pure,
                  PMF.pure_map, PMF.mem_support_pure_iff] at hp
                cases hp; exact ⟨hs.hcrs, hs.halpha, hs.hab, hs.hnone⟩⟩
          | some _ =>
            simp [pvwFixedStep, crRep, pvwFixedCRSMachine, h0, fot, hsm, StateT.run, hs]
        | choose _ | query =>
          simp [pvwFixedStep, crRep, pvwFixedCRSMachine, h0, fot, StateT.run, hs]
      · change CRStepProp F d κ α y z (.inl (1, x)) (stS, fSt)
        rw [CRStepProp, pvwIdealStep_inl_of_mem _ _ _ h1]
        simp [pvwFixedStep, crRep, pvwFixedCRSMachine, h1, StateT.run, hs]
    · rcases qNet with ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
      case inr.inl.deliverPK => exact cr_step_deliverPK F d κ α y z hz pk stS fSt hs
      all_goals
        rw [CRStepProp, pvwIdealStep_inr]
        simp [pvwFixedStep, crRep, pvwFixedCRSMachine, pvwOTSimAtIdeal, h0, h1, hcrs, crs,
          StateT.run, hs]
  refine Machine.eval_run_eq_of_kernel
    (pvwFixedCRSMachine F (d κ) crs {1})
    (pvwIdealFromInit F d κ {1} { crs := crs, alpha := α.val, y := y.val })
    (CRInv F.toPrimeOrderGroupFamily (d κ) α y z) (fun s => PMF.pure (crRep s))
    (fun q s hs =>
      (PMF.pure_bind _ _).trans ((hstep q s hs).1.trans (map_eq_bind_pure_map _ crRep)))
    (fun q s hs => (hstep q s hs).2)
    (by simp [pvwFixedCRSMachine, pvwIdealFromInit, crRep])
    (fun s hs => by
      obtain rfl : s = ({ crs := crs, alpha := α.val, y := y.val }, {}) :=
        (PMF.mem_support_pure_iff _ _).mp hs
      exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩) prog

private theorem advantage_pvwOT_corruptReceiver_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) {1} Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) {1} Z κ z).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F {1} Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F {1} Z draw) κ) +
      (F.order (d κ) : ℝ≥0)⁻¹ := by
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have hcond : (decide ((0 : Fin 2) ∉ ({1} : Finset (Fin 2))) &&
      decide ((1 : Fin 2) ∈ ({1} : Finset (Fin 2)))) = true := by decide
  let desc := d κ; let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
  have hreal : ((draw κ).eval.bind fun w =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) {1} Z κ w).eval) =
      F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisher F {1} Z draw) κ := by
    simp only [exec_dummyAdversary, eval_exec_pvwOTProtocolIdeal_eq_fixedCRS, pvwRealCRS_eval,
      PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup_pure, eval_ddhRealExperiment,
      pvwDDHDistinguisher, h1, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind, PMF.pure_bind,
      crsOfExponents]
    rw [PMF.bind_comm]; exact congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
  have hrand : F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisher F {1} Z draw) κ =
      uQ.bind fun α => uQ.bind fun y => uQ.bind fun z => (draw κ).eval.bind fun w =>
        ((pvwFixedCRSMachine F desc
          (crsOfExponents F.toPrimeOrderGroupFamily desc α y z) {1}).run (Z κ w)).eval := by
    simp only [PrimeOrderGroupFamily.ddhRandomGame_eq,
      Game.withSetup_pure, eval_ddhRandomExperiment,
      pvwDDHDistinguisher, h1, ↓reduceIte, ProbComp.eval_bind, crsOfExponents, uQ, desc]
  have hideal : ((draw κ).eval.bind fun w =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) {1} Z κ w).eval) =
      uQ.bind fun α => uQ.bind fun y => uQ.bind fun z => (draw κ).eval.bind fun w =>
        ((pvwIdealFromInit F d κ {1}
          { crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y z,
            alpha := α.val, y := y.val }).run (Z κ w)).eval := by
    simp_rw [exec, eval_exec_pvwIdeal_eq_bind_init]
    simp only [pvwOTSimAtIdeal, hcond, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      bind_eval_pvwUnifExp, PMF.bind_bind, PMF.pure_bind, F.smul_encode, ZMod.natCast_zmod_val,
      crsOfExponents, uQ, desc]
    rw [PMF.bind_comm]; refine congrArg _ (funext fun _ => ?_)
    rw [PMF.bind_comm]; exact congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
  rw [hreal]
  refine (Game.advantage_triangle _ (F.toPrimeOrderGroupFamily.ddhRandomGame
    (fun n => PMF.pure (d n)) (pvwDDHDistinguisher F {1} Z draw) κ) _).trans
    (add_le_add le_rfl ?_)
  rw [hrand, hideal]
  refine Game.advantage_bind_le_nnreal uQ _ _ fun α =>
    Game.advantage_bind_le_nnreal uQ _ _ fun y =>
      (Game.advantage_uniform_bind_of_eq_of_ne (α * y) _ _ fun z hz =>
        congrArg _ (funext fun w =>
          eval_fixedCRS_eq_ideal_corruptReceiver_of_ne F d κ α y z hz (Z κ w))).trans_eq
        (one_div _)

/-! ### Case 2: Both parties honest (`C = ∅`) -/

private abbrev bhEagerPKMachine (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (samplePK : ProbComp PVWRecvMsg) (dummy : Bool) : Machine OracleSpec.empty PVWExecSpec :=
  paramInitMachine samplePK ({} : PVWBothHonestState)
    fun pk => (pvwBothHonestMachine F desc crs pk dummy).handle

private noncomputable def bhEagerStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (dummy : Bool) (q) (p : PVWBothHonestState × PVWRecvMsg) :
    PMF (PVWExecSpec q × (PVWBothHonestState × PVWRecvMsg)) :=
  (Machine.closeEval (((pvwBothHonestMachine F desc crs p.2 dummy).handle q).run p.1)).map
    fun x => (x.1, (x.2, p.2))

private def sampleDecPK (F : PrimeOrderGroupFamily) (desc : F.Desc) (α : ZMod (F.order desc)) :
    ProbComp PVWRecvMsg := do
  let w ← pvwUnifExp (F.order desc); let g := F.generator desc
  return { a := F.encode desc ((w : ZMod (F.order desc)) • g)
           b := F.encode desc ((α * (w : ZMod (F.order desc))) • g) }

private def sampleRandPK (F : PrimeOrderGroupFamily) (desc : F.Desc) : ProbComp PVWRecvMsg := do
  let w₁ ← pvwUnifExp (F.order desc); let w₂ ← pvwUnifExp (F.order desc)
  let wg := F.encode desc (F.generator desc)
  return { a := F.smul (desc, w₁, wg), b := F.smul (desc, w₂, wg) }

private noncomputable def bhLazyKernel {S : Type} (base : S → PVWBothHonestState)
    (pkOf : S → Option PVWRecvMsg) (samplePK : ProbComp PVWRecvMsg) (s : S) :
    PMF (PVWBothHonestState × PVWRecvMsg) :=
  match pkOf s with
  | some pk => PMF.pure (base s, pk)
  | none => samplePK.eval.map (base s, ·)

private theorem bhLazy_det {S : Type} {F : PrimeOrderGroupFamily} {desc : F.Desc} {crs : CRSTriple}
    {dummy : Bool} {base : S → PVWBothHonestState} {pkOf : S → Option PVWRecvMsg}
    {samplePK : ProbComp PVWRecvMsg} {Inv : S → Prop}
    {stepS : (q : _) → S → PMF (PVWExecSpec q × S)} {q} {s s' : S} (r : PVWExecSpec q)
    (hpk : pkOf s' = pkOf s) (hinv : Inv s')
    (h1 : ∀ pk, ((pvwBothHonestMachine F desc crs pk dummy).handle q).run (base s) =
      pure (r, base s'))
    (h2 : stepS q s = PMF.pure (r, s')) :
    ((bhLazyKernel base pkOf samplePK s).bind fun p => bhEagerStep F desc crs dummy q p) =
      (stepS q s).bind (fun z => (bhLazyKernel base pkOf samplePK z.2).map (z.1, ·)) ∧
      ∀ z ∈ (stepS q s).support, Inv z.2 := by
  have h1' : ∀ pk, bhEagerStep F desc crs dummy q (base s, pk) = PMF.pure (r, (base s', pk)) :=
    fun pk => by
      dsimp only [bhEagerStep]; rw [h1 pk]
      exact (congrArg (PMF.map _) (Machine.closeEval_pure _)).trans (PMF.pure_map _ _)
  refine ⟨?_, fun z hz => by rw [h2, PMF.mem_support_pure_iff] at hz; cases hz; exact hinv⟩
  rw [h2, PMF.pure_bind]; dsimp only [bhLazyKernel]; rw [hpk]
  cases pkOf s with
  | some pk => rw [PMF.pure_bind, h1' pk, PMF.pure_map]
  | none =>
    rw [PMF.bind_map, PMF.map_comp]; simp only [Function.comp_def, h1', ← PMF.bind_pure_comp]

private structure BHRealInv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (st : PVWState) : Prop where
  hrc : ∀ rc, st.recvChoice = some rc →
    rc.rand < F.order desc ∧
      rc.pk = pvwChoosePK F desc (crsOfExponents F desc α y (α * y)) rc.bit rc.rand
  hct : ∀ ct, st.senderCT = some ct →
    ∃ msgs rc, st.senderMsgs = some msgs ∧ st.recvChoice = some rc ∧
      pvwDecrypt F desc rc.bit rc.rand ct = msgs.select rc.bit

private def bhRealBase (st : PVWState) : PVWBothHonestState :=
  { senderMsgs := st.senderMsgs, senderCT := st.senderCT,
    recvBit := st.recvChoice.map (·.bit), recvOut := st.recvOut }

private abbrev BHRealStepProp (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc))
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (st : PVWState) : Prop :=
  let Fp := F.toPrimeOrderGroupFamily
  let crs := crsOfExponents Fp desc α y (α * y)
  let ker := bhLazyKernel bhRealBase (fun s => s.recvChoice.map (·.pk)) (sampleDecPK Fp desc α)
  ((ker st).bind fun p => bhEagerStep Fp desc crs false q p) =
    (pvwFixedStep F desc crs ∅ q st).bind (fun z => (ker z.2).map (z.1, ·)) ∧
    ∀ z ∈ (pvwFixedStep F desc crs ∅ q st).support, BHRealInv Fp desc α y z.2

private theorem bhReal_step_inl (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (i : Fin 2) (x : OTInput Bool) (st : PVWState)
    (hs : BHRealInv F.toPrimeOrderGroupFamily desc α y st) :
    BHRealStepProp F desc α y (.inl (i, x)) st := by
  fin_cases i
  · change BHRealStepProp F desc α y (.inl (0, x)) st
    cases x <;> cases hsm : st.senderMsgs <;>
      try (refine bhLazy_det none rfl hs ?_ ?_ <;>
        [(intro _; simp [bhRealBase, pvwBothHonestMachine, StateT.run, *]);
         simp [pvwFixedStep, pvwFixedCRSMachine, StateT.run, *]] <;> done)
    rename_i msgs
    refine bhLazy_det (s' := { st with senderMsgs := some msgs }) none rfl
      ⟨hs.hrc, fun ct h => by rcases hs.hct ct h with ⟨_, _, hm, _⟩; simp [hsm] at hm⟩
      (fun _ => by simp [bhRealBase, pvwBothHonestMachine, StateT.run, hsm])
      (by simp [pvwFixedStep, pvwFixedCRSMachine, StateT.run, hsm])
  · change BHRealStepProp F desc α y (.inl (1, x)) st
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    cases x with
    | choose b =>
      cases hrc : st.recvChoice with
      | some _ =>
        exact bhLazy_det none rfl hs
          (fun _ => by simp [bhRealBase, pvwBothHonestMachine, StateT.run, h10, hrc])
          (by simp [pvwFixedStep, pvwFixedCRSMachine, StateT.run, h10, hrc])
      | none =>
        refine ⟨?_, fun z hz => ?_⟩
        · simp only [bhLazyKernel, bhRealBase, hrc, bhEagerStep, pvwBothHonestMachine,
            pvwFixedStep, pvwFixedCRSMachine, Finset.notMem_empty, h10, ↓reduceIte, StateT.run,
            Option.map_none, Option.isNone_none, sampleDecPK, ProbComp.eval_bind,
            ProbComp.eval_pure, bind_eval_pvwUnifExp, ZMod.natCast_zmod_val,
            Machine.closeEval_pure, Machine.closeEval_bind, Machine.closeEval_sample,
            PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, Option.map_some]
          let e : ZMod (F.order desc) ≃ ZMod (F.order desc) :=
            if b then Equiv.addRight y else Equiv.refl _
          rw [← PMF.uniformOfFintype_bind_equiv e]
          refine congrArg _ (funext fun r => ?_)
          have hpk := pvwChoosePK_decMode F.toPrimeOrderGroupFamily desc α y r b
          cases b <;> simp only [e, Equiv.coe_addRight, Equiv.refl_apply, Bool.false_eq_true,
            ↓reduceIte] at hpk ⊢ <;> rw [hpk]
        · simp only [pvwFixedStep, pvwFixedCRSMachine, Finset.notMem_empty, h10, ↓reduceIte,
            StateT.run, hrc, Machine.closeEval_bind, Machine.closeEval_sample,
            Machine.closeEval_pure, bind_eval_pvwUnifExp, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff] at hz
          rcases hz with ⟨r, _, rfl⟩
          exact ⟨fun _ h => by cases h; exact ⟨r.val_lt, rfl⟩,
            fun ct h => by rcases hs.hct ct h with ⟨_, _, _, hc, _⟩; simp [hrc] at hc⟩
    | query =>
      exact bhLazy_det st.recvOut rfl hs
        (fun _ => by simp [bhRealBase, pvwBothHonestMachine, StateT.run, h10])
        (by simp [pvwFixedStep, pvwFixedCRSMachine, StateT.run, h10])
    | send _ =>
      exact bhLazy_det none rfl hs
        (fun _ => by simp [bhRealBase, pvwBothHonestMachine, StateT.run, h10])
        (by simp [pvwFixedStep, pvwFixedCRSMachine, StateT.run, h10])

private theorem bhReal_step_deliverPK (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (pk : PVWRecvMsg) (st : PVWState)
    (hs : BHRealInv F.toPrimeOrderGroupFamily desc α y st) :
    BHRealStepProp F desc α y (.inr (.inr (.inl (.deliverPK pk)))) st := by
  cases hsm : st.senderMsgs <;> cases hct : st.senderCT <;> cases hrc : st.recvChoice <;>
    try (refine bhLazy_det (Sum.inr (.inl .ack)) rfl hs ?_ ?_ <;>
      [(intro _; simp [bhRealBase, pvwBothHonestMachine, StateT.run, *]);
       simp [pvwFixedStep, pvwFixedCRSMachine, StateT.run, *]] <;> done)
  rename_i msgs rc
  by_cases hpk : pk = rc.pk
  · subst hpk; refine ⟨?_, fun z hz => ?_⟩
    · simp only [bhLazyKernel, bhRealBase, bhEagerStep, pvwBothHonestMachine, pvwFixedStep,
        pvwFixedCRSMachine, Finset.notMem_empty, ↓reduceIte, StateT.run, hsm, hct, hrc,
        Option.isSome_some, Option.map_some, beq_self_eq_true, Bool.and_self,
        Bool.false_eq_true, Machine.closeEval_bind, Machine.closeEval_sample,
        Machine.closeEval_pure, PMF.pure_bind, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
    · simp only [pvwFixedStep, pvwFixedCRSMachine, pvwSampleEncPair, Finset.notMem_empty,
        ↓reduceIte, StateT.run, hsm, hct, hrc, Option.map_some, beq_self_eq_true,
        Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
      rcases hz with ⟨s₀, _, t₀, _, s₁, _, t₁, _, rfl⟩
      refine ⟨fun rc' h => hs.hrc rc' (hrc.trans h), fun _ h => ?_⟩
      cases h; refine ⟨msgs, rc, rfl, rfl, ?_⟩; rw [(hs.hrc rc hrc).2]
      exact pvw_decrypt_correct F.toPrimeOrderGroupFamily desc α y (α * y) rc.bit rc.rand
        s₀ t₀ s₁ t₁ msgs
  · have hne1 : (some rc.pk == some pk) = false :=
      beq_false_of_ne fun h => hpk (Option.some.inj h).symm
    simp [BHRealStepProp, bhLazyKernel, bhRealBase, bhEagerStep, pvwBothHonestMachine,
      pvwFixedStep, pvwFixedCRSMachine, StateT.run, hsm, hct, hrc, hpk, hne1, hs]

private theorem bhReal_step_deliverCT (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (ct : PVWSendMsg) (st : PVWState)
    (hs : BHRealInv F.toPrimeOrderGroupFamily desc α y st) :
    BHRealStepProp F desc α y (.inr (.inr (.inl (.deliverCT ct)))) st := by
  cases ho : st.recvOut <;> cases hrc : st.recvChoice <;>
    try (refine bhLazy_det (Sum.inr (.inl .ack)) rfl hs ?_ ?_ <;>
      [(intro _; simp [bhRealBase, pvwBothHonestMachine, StateT.run, *]);
       simp [pvwFixedStep, pvwFixedCRSMachine, StateT.run, *]] <;> done)
  rename_i rc
  by_cases hmatch : st.senderCT = some ct
  · obtain ⟨msgs, rc', hsm, hrc', hdec⟩ := hs.hct ct hmatch
    rw [hrc] at hrc'; cases hrc'
    exact bhLazy_det (s' := { st with recvOut := some (.delivered (msgs.select rc.bit)) })
      (Sum.inr (.inl .ack)) rfl ⟨hs.hrc, hs.hct⟩
      (fun _ => by simp [bhRealBase, pvwBothHonestMachine, StateT.run, ho, hrc, hsm, hmatch])
      (by simp [pvwFixedStep, pvwFixedCRSMachine, StateT.run, ho, hrc, hmatch, hdec])
  · have hne : (st.senderCT == some ct) = false := beq_false_of_ne hmatch
    cases hsm : st.senderMsgs <;>
      exact bhLazy_det (Sum.inr (.inl .ack)) rfl hs
        (fun _ => by simp [bhRealBase, pvwBothHonestMachine, StateT.run, ho, hrc, hsm, hne])
        (by simp [pvwFixedStep, pvwFixedCRSMachine, StateT.run, ho, hrc, hne])

private theorem bhReal_step_inr (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (qNet : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (st : PVWState)
    (hs : BHRealInv F.toPrimeOrderGroupFamily desc α y st) :
    BHRealStepProp F desc α y (.inr qNet) st := by
  let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
  rcases qNet with ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · exact bhLazy_det (Sum.inl none) rfl hs (fun _ => rfl) rfl
  · cases hrc : st.recvChoice with
    | none =>
      exact bhLazy_det (Sum.inr (.inl (.pk none))) rfl hs
        (fun _ => by simp [bhRealBase, pvwBothHonestMachine, StateT.run, hrc])
        (by simp [pvwFixedStep, pvwFixedCRSMachine, StateT.run, hrc])
    | some _ =>
      simp [BHRealStepProp, bhLazyKernel, bhRealBase, bhEagerStep, pvwBothHonestMachine,
        pvwFixedStep, pvwFixedCRSMachine, StateT.run, hrc, hs]
  · exact bhReal_step_deliverPK F desc α y pk st hs
  · exact bhLazy_det (Sum.inr (.inl (.ct st.senderCT))) rfl hs (fun _ => rfl)
      (by simp [pvwFixedStep, pvwFixedCRSMachine, StateT.run])
  · exact bhReal_step_deliverCT F desc α y ct st hs
  · cases ho : st.recvOut with
    | some _ =>
      exact bhLazy_det (Sum.inr (.inl .ack)) rfl hs
        (fun _ => by simp [bhRealBase, pvwBothHonestMachine, StateT.run, ho])
        (by simp [pvwFixedStep, pvwFixedCRSMachine, StateT.run, ho])
    | none =>
      exact bhLazy_det (s' := { st with recvOut := some .aborted }) (Sum.inr (.inl .ack)) rfl
        ⟨hs.hrc, hs.hct⟩
        (fun _ => by simp [bhRealBase, pvwBothHonestMachine, StateT.run, ho])
        (by simp [pvwFixedStep, pvwFixedCRSMachine, StateT.run, ho])
  · exact bhLazy_det (Sum.inr (.inr (.inl none))) rfl hs (fun _ => rfl)
      (by simp [pvwFixedStep, pvwFixedCRSMachine, StateT.run])
  · exact bhLazy_det (Sum.inr (.inr (.inr crs))) rfl hs (fun _ => rfl) rfl

private theorem eval_bothHonest_false_eq_true_of_ne (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y w₁ w₂ : ZMod (F.order desc)) (hw : w₂ ≠ α * w₁)
    (prog : ProbOracleComp PVWExecSpec Bool) :
    let crs := crsOfExponents F desc α y (α * y)
    let pk₀ : PVWRecvMsg :=
      { a := F.encode desc (w₁ • F.generator desc), b := F.encode desc (w₂ • F.generator desc) }
    ((pvwBothHonestMachine F desc crs pk₀ false).run prog).eval =
      ((pvwBothHonestMachine F desc crs pk₀ true).run prog).eval := by
  let g := F.generator desc; let crs := crsOfExponents F desc α y (α * y)
  let pk₀ : PVWRecvMsg := { a := F.encode desc (w₁ • g), b := F.encode desc (w₂ • g) }
  have hm0 : w₂ • g ≠ α • (w₁ • g) := fun h => hw (by
    rw [smul_smul] at h; exact F.smul_generator_injective desc h)
  have hm1 : w₂ • g - (α * y) • g ≠ α • (w₁ • g - y • g) := fun h => hw (by
    rw [← sub_smul, ← sub_smul, smul_smul] at h
    linear_combination F.smul_generator_injective desc h)
  have hst : ∀ q (st : PVWBothHonestState),
      Machine.closeEval (((pvwBothHonestMachine F desc crs pk₀ false).handle q).run st) =
        Machine.closeEval (((pvwBothHonestMachine F desc crs pk₀ true).handle q).run st) := by
    intro q st
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩) <;> try rfl
    dsimp only [pvwBothHonestMachine, StateT.run]
    cases st.senderMsgs with
    | none => rfl
    | some msgs =>
      cases st.senderCT with
      | some _ => rfl
      | none =>
        by_cases hcond : (st.recvBit.isSome && (pk == pk₀)) = true
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Machine.closeEval_bind,
            Machine.closeEval_sample, Machine.closeEval_pure]
          have henc : (pvwSampleEncPair F desc crs pk₀ msgs).eval =
              (pvwSampleEncPair F desc crs pk₀ ⟨false, false⟩).eval := by
            rw [eval_pvwSampleEncPair, eval_pvwSampleEncPair,
              pvwEncryptBranch_messy_eq F desc α y (α * y) false
                (by simpa only [Bool.false_eq_true, ↓reduceIte] using hm0) msgs.m₀]
            refine congrArg _ (funext fun _ => ?_)
            rw [pvwEncryptBranch_messy_eq F desc α y (α * y) true
              (by simpa only [↓reduceIte] using hm1) msgs.m₁]
          rw [henc]
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  exact Machine.eval_run_eq_of_kernel (pvwBothHonestMachine F desc crs pk₀ false)
    (pvwBothHonestMachine F desc crs pk₀ true) (fun _ => True) PMF.pure
    (fun q st _ => (PMF.pure_bind _ _).trans ((hst q st).trans (by
      let p := Machine.closeEval (((pvwBothHonestMachine F desc crs pk₀ true).handle q).run st)
      exact (PMF.map_id p).symm.trans (map_eq_bind_pure_map p id))))
    (fun _ _ _ _ _ => trivial) (PMF.bind_pure _).symm (fun _ _ => trivial) prog

private structure BHIdealInv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (s : PVWSimState × OTState Bool) : Prop where
  hcrs : s.1.crs = crsOfExponents F desc α y (α * y)
  hdone : s.1.recDone = (s.2.delivered || s.2.aborted)
  hpk : s.1.simPK.isSome → s.2.receiverChoice.isSome
  hct : s.1.simCT.isSome → s.2.senderMsgs.isSome ∧ s.2.receiverChoice.isSome ∧ s.1.simPK.isSome
  hdel : s.2.delivered = true →
    s.2.senderMsgs.isSome ∧ s.2.receiverChoice.isSome ∧ s.2.aborted = false ∧ s.1.simCT.isSome
  hab : s.2.aborted = true → s.2.delivered = false

private theorem BHIdealInv.out_some {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {stS : PVWSimState} {fSt : OTState Bool}
    (hs : BHIdealInv F desc α y (stS, fSt)) (hd : stS.recDone = true) :
    ∃ o, fSt.receiverOutput = some o :=
  otState_receiverOutput_exists (hs.hdone.symm.trans hd) fun hdel =>
    let ⟨hm, hr, hab, _⟩ := hs.hdel hdel; ⟨hm, hr, hab⟩

private theorem BHIdealInv.withSimCT {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {stS stS' : PVWSimState} {fSt : OTState Bool}
    {msgs : OTMessages Bool} {b : Bool} (hs : BHIdealInv F desc α y (stS, fSt))
    (hsm : fSt.senderMsgs = some msgs) (hrc : fSt.receiverChoice = some b)
    (hcrs : stS'.crs = stS.crs) (hdone : stS'.recDone = stS.recDone)
    (hpk' : stS'.simPK.isSome = true) (hct' : stS'.simCT.isSome = true) :
    BHIdealInv F desc α y (stS', fSt) :=
  ⟨hcrs.trans hs.hcrs, hdone.trans hs.hdone, (fun _ => by simp [hrc]),
    (fun _ => ⟨by simp [hsm], by simp [hrc], hpk'⟩),
    (fun hd => by have h := hs.hdel hd; exact ⟨h.1, h.2.1, h.2.2.1, hct'⟩), hs.hab⟩

private def bhIdealBase (s : PVWSimState × OTState Bool) : PVWBothHonestState :=
  { senderMsgs := s.2.senderMsgs, senderCT := s.1.simCT,
    recvBit := s.2.receiverChoice, recvOut := s.2.receiverOutput }

private abbrev BHIdealStepProp (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ)))
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (s : PVWSimState × OTState Bool) : Prop :=
  let Fp := F.toPrimeOrderGroupFamily
  let crs := crsOfExponents Fp (d κ) α y (α * y)
  let ker := bhLazyKernel bhIdealBase (fun t => t.1.simPK.map (·.pk)) (sampleRandPK Fp (d κ))
  ((ker s).bind fun p => bhEagerStep Fp (d κ) crs true q p) =
    (pvwIdealStep F d κ ∅ q s).bind (fun z => (ker z.2).map (z.1, ·)) ∧
    ∀ z ∈ (pvwIdealStep F d κ ∅ q s).support, BHIdealInv Fp (d κ) α y z.2

private theorem bhIdeal_step_recDone (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) {nq : PVWNetQ} (stS : PVWSimState)
    (fSt : OTState Bool) (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt))
    (hd : stS.recDone = true) (hnq : (∃ ct, nq = .deliverCT ct) ∨ nq = .abort) :
    BHIdealStepProp F d κ α y (.inr (.inr (.inl nq))) (stS, fSt) := by
  obtain ⟨o, ho⟩ := hs.out_some hd
  rcases hnq with ⟨ct, rfl⟩ | rfl <;>
    exact bhLazy_det (Sum.inr (.inl .ack)) rfl hs
      (fun _ => by simp [bhIdealBase, pvwBothHonestMachine, StateT.run, ho])
      (by rw [pvwIdealStep_inr]; simp [pvwOTSimAtIdeal, StateT.run, hd])

private def bhIdealDeliverPKCont (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (pk pk₀ : PVWRecvMsg) (st1 : PVWSimState) :
    ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (RoutedNetR (OTOutput Bool) OTBackdoorReply))
      (RoutedNetR (OTOutput Bool) PVWFullNetR × PVWSimState) :=
  if pk = pk₀ then do
    let ct ← ProbOracleComp.sample (pvwSampleEncPair F desc crs pk₀ ⟨false, false⟩)
    pure (.inr (.inl .ack), { st1 with simCT := some ct })
  else pure (.inr (.inl .ack), st1)

private theorem bhIdeal_deliverPK_cont (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (pk pk₀ : PVWRecvMsg) (stS st1 : PVWSimState)
    (fSt : OTState Bool) (msgs : OTMessages Bool) (b : Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt))
    (hct : stS.simCT = none) (hsm : fSt.senderMsgs = some msgs) (hrc : fSt.receiverChoice = some b)
    (hcrs1 : st1.crs = stS.crs) (hdone1 : st1.recDone = stS.recDone) (hct1 : st1.simCT = none)
    (hpk1 : st1.simPK.map (·.pk) = some pk₀) :
    let Fp := F.toPrimeOrderGroupFamily; let crs := crsOfExponents Fp (d κ) α y (α * y)
    let ker := bhLazyKernel bhIdealBase (fun t => t.1.simPK.map (·.pk)) (sampleRandPK Fp (d κ))
    let step := (evalFotSimProg ∅ (bhIdealDeliverPKCont Fp (d κ) stS.crs pk pk₀ st1) fSt).map
      fun ((r, st'), fs') => (r, (st', fs'))
    bhEagerStep Fp (d κ) crs true (.inr (.inr (.inl (.deliverPK pk))))
        (bhIdealBase (stS, fSt), pk₀) =
      step.bind (fun z => (ker z.2).map (z.1, ·)) ∧
    ∀ z ∈ step.support, BHIdealInv Fp (d κ) α y z.2 := by
  have hcrs : stS.crs = crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y) := hs.hcrs
  have hpk1Some : st1.simPK.isSome = true := by
    cases hp : st1.simPK <;> simp [hp] at hpk1 ⊢
  by_cases heq : pk = pk₀
  · refine ⟨?_, fun z hz => ?_⟩
    · simp only [bhIdealDeliverPKCont, heq, ↓reduceIte, bhEagerStep, bhIdealBase, bhLazyKernel,
        pvwBothHonestMachine, StateT.run, hsm, hct, hrc, hcrs, hpk1, Option.isSome_some,
        beq_self_eq_true, Bool.and_self, evalFotSimProg_bind, evalFotSimProg_sample,
        evalFotSimProg_pure, Machine.closeEval_bind, Machine.closeEval_sample,
        Machine.closeEval_pure, PMF.bind_map, PMF.map_bind, PMF.pure_bind, PMF.pure_map,
        PMF.bind_bind, Function.comp_def]
    · simp only [bhIdealDeliverPKCont, heq, ↓reduceIte, evalFotSimProg_bind,
        evalFotSimProg_sample, evalFotSimProg_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Function.comp_def] at hz
      rcases hz with ⟨_, _, hz⟩; cases hz
      exact hs.withSimCT hsm hrc hcrs1 hdone1 hpk1Some rfl
  · have hne : (pk == pk₀) = false := beq_false_of_ne heq
    refine ⟨?_, fun z hz => ?_⟩
    · simp only [bhIdealDeliverPKCont, heq, hne, ↓reduceIte, bhEagerStep, bhIdealBase,
        bhLazyKernel, pvwBothHonestMachine, StateT.run, hsm, hct, hct1, hrc, hpk1,
        Option.isSome_some, Bool.and_false, Bool.false_eq_true, evalFotSimProg_pure,
        Machine.closeEval_pure, PMF.pure_map, PMF.pure_bind]
    · simp only [bhIdealDeliverPKCont, heq, ↓reduceIte, evalFotSimProg_pure, PMF.pure_map,
        PMF.mem_support_pure_iff] at hz
      cases hz
      exact ⟨hcrs1.trans hs.hcrs, hdone1.trans hs.hdone, (fun _ => by simp [hrc]),
        (fun h => by simp [hct1] at h),
        (fun hd => by have h := hs.hdel hd; simp [hct] at h), hs.hab⟩

private theorem bhIdeal_step_deliverPK_ready (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (pk : PVWRecvMsg) (stS : PVWSimState)
    (fSt : OTState Bool) (msgs : OTMessages Bool) (b : Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt))
    (hct : stS.simCT = none) (hsm : fSt.senderMsgs = some msgs)
    (hrc : fSt.receiverChoice = some b) :
    BHIdealStepProp F d κ α y (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) := by
  let Fp := F.toPrimeOrderGroupFamily
  let ker := bhLazyKernel bhIdealBase (fun t => t.1.simPK.map (·.pk)) (sampleRandPK Fp (d κ))
  rw [BHIdealStepProp]
  cases hpk : stS.simPK with
  | some sp =>
    have hsim : pvwIdealStep F d κ ∅ (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) =
        (evalFotSimProg ∅ (bhIdealDeliverPKCont Fp (d κ) stS.crs pk sp.pk stS) fSt).map
          (fun ((r, st'), fs') => (r, (st', fs'))) := by
      rw [pvwIdealStep_inr]
      simp only [pvwOTSimAtIdeal, Finset.notMem_empty, ↓reduceIte, StateT.run, hct, hpk,
        evalFotSimProg_bind, evalFotSimProg_query_inr, fot, OTState.status, hsm, hrc,
        Option.isSome_some, Bool.and_self, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
        pure_bind, bhIdealDeliverPKCont, Fp]
    have hker : ker (stS, fSt) = PMF.pure (bhIdealBase (stS, fSt), sp.pk) := by
      simp [ker, bhLazyKernel, hpk]
    rw [hsim]; change ((ker (stS, fSt)).bind _) = _ ∧ _; rw [hker, PMF.pure_bind]
    exact bhIdeal_deliverPK_cont F d κ α y pk sp.pk stS stS fSt msgs b hs hct hsm hrc rfl rfl hct
      (by simp [hpk])
  | none =>
    have hsim : pvwIdealStep F d κ ∅ (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) =
        (sampleRandPK Fp (d κ)).eval.bind fun p =>
          (evalFotSimProg ∅
            (bhIdealDeliverPKCont Fp (d κ) stS.crs pk p { stS with simPK := some ⟨p, 0⟩ }) fSt).map
            (fun ((r, st'), fs') => (r, (st', fs'))) := by
      rw [pvwIdealStep_inr]
      simp only [pvwOTSimAtIdeal, Finset.notMem_empty, ↓reduceIte, StateT.run, hct, hpk,
        evalFotSimProg_bind, evalFotSimProg_query_inr, evalFotSimProg_sample, fot, OTState.status,
        hsm, hrc, Option.isSome_some, Bool.and_self, ProbComp.eval_pure, ProbComp.eval_bind,
        sampleRandPK, PMF.pure_map, PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.bind_bind,
        pure_bind, Function.comp_def, bhIdealDeliverPKCont, Fp]
    have hker : ker (stS, fSt) = (sampleRandPK Fp (d κ)).eval.map (bhIdealBase (stS, fSt), ·) := by
      simp [ker, bhLazyKernel, hpk]
    rw [hsim]; refine ⟨?_, fun z hz => ?_⟩
    · change ((ker (stS, fSt)).bind _) = _
      rw [hker, PMF.bind_map, PMF.bind_bind]
      exact congrArg _ (funext fun p => (bhIdeal_deliverPK_cont F d κ α y pk p stS
        { stS with simPK := some ⟨p, 0⟩ } fSt msgs b hs hct hsm hrc rfl rfl hct rfl).1)
    · rw [PMF.mem_support_bind_iff] at hz; rcases hz with ⟨p, _, hz⟩
      exact (bhIdeal_deliverPK_cont F d κ α y pk p stS
        { stS with simPK := some ⟨p, 0⟩ } fSt msgs b hs hct hsm hrc rfl rfl hct rfl).2 z hz

private theorem bhIdeal_step_inl (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (i : Fin 2) (x : OTInput Bool)
    (stS : PVWSimState) (fSt : OTState Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt)) :
    BHIdealStepProp F d κ α y (.inl (i, x)) (stS, fSt) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hnoDel : fSt.senderMsgs = none ∨ fSt.receiverChoice = none → fSt.delivered = false := by
    intro h; cases hd : fSt.delivered with
    | false => rfl
    | true => have h' := hs.hdel hd; dsimp only at h'; rcases h with hm | hr <;> simp_all
  fin_cases i
  · change BHIdealStepProp F d κ α y (.inl (0, x)) (stS, fSt)
    cases x <;> cases hsm : fSt.senderMsgs <;>
      try (refine bhLazy_det none rfl hs ?_ ?_ <;>
        [(intro _; simp [bhIdealBase, pvwBothHonestMachine, StateT.run, *]);
         (rw [pvwIdealStep_inl_of_notMem _ _ _ (Finset.notMem_empty 0)]; simp [fot, *])] <;> done)
    rename_i msgs
    have hdF := hnoDel (Or.inl hsm)
    refine bhLazy_det (s' := (stS, { fSt with senderMsgs := some msgs })) none rfl
      ⟨hs.hcrs, hs.hdone, hs.hpk, (fun h => by have := hs.hct h; simp [hsm] at this),
        (fun hd => by simp [hdF] at hd), hs.hab⟩
      (fun _ => by
        simp [bhIdealBase, pvwBothHonestMachine, StateT.run, hsm, OTState.receiverOutput, hdF])
      (by rw [pvwIdealStep_inl_of_notMem _ _ _ (Finset.notMem_empty 0)]; simp [fot, hsm])
  · change BHIdealStepProp F d κ α y (.inl (1, x)) (stS, fSt)
    cases x with
    | choose b =>
      cases hrc : fSt.receiverChoice with
      | none =>
        have hdF := hnoDel (Or.inr hrc)
        refine bhLazy_det (s' := (stS, { fSt with receiverChoice := some b })) none rfl
          ⟨hs.hcrs, hs.hdone, (fun _ => rfl), (fun h => by have := hs.hct h; simp [hrc] at this),
            (fun hd => by simp [hdF] at hd), hs.hab⟩
          (fun _ => by
            simp [bhIdealBase, pvwBothHonestMachine, StateT.run, h10, hrc,
              OTState.receiverOutput, hdF])
          (by rw [pvwIdealStep_inl_of_notMem _ _ _ (Finset.notMem_empty 1)]; simp [fot, h10, hrc])
      | some _ =>
        exact bhLazy_det none rfl hs
          (fun _ => by simp [bhIdealBase, pvwBothHonestMachine, StateT.run, h10, hrc])
          (by rw [pvwIdealStep_inl_of_notMem _ _ _ (Finset.notMem_empty 1)]; simp [fot, h10, hrc])
    | query =>
      exact bhLazy_det fSt.receiverOutput rfl hs
        (fun _ => by simp [bhIdealBase, pvwBothHonestMachine, StateT.run, h10])
        (by rw [pvwIdealStep_inl_of_notMem _ _ _ (Finset.notMem_empty 1)]; simp [fot, h10])
    | send _ =>
      exact bhLazy_det none rfl hs
        (fun _ => by simp [bhIdealBase, pvwBothHonestMachine, StateT.run, h10])
        (by rw [pvwIdealStep_inl_of_notMem _ _ _ (Finset.notMem_empty 1)]; simp [fot, h10])

private theorem bhIdeal_step_readPK (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (stS : PVWSimState) (fSt : OTState Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt)) :
    BHIdealStepProp F d κ α y (.inr (.inr (.inl .readPK))) (stS, fSt) := by
  have hcrs : stS.crs = crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y) := hs.hcrs
  cases hrc : fSt.receiverChoice with
  | none =>
    have hpkN : stS.simPK = none := by
      cases hp : stS.simPK with
      | none => rfl
      | some _ => have := hs.hpk (by simp [hp]); simp [hrc] at this
    exact bhLazy_det (Sum.inr (.inl (.pk none))) rfl hs
      (fun _ => by simp [bhIdealBase, pvwBothHonestMachine, StateT.run, hrc])
      (by rw [pvwIdealStep_inr]
          simp [pvwOTSimAtIdeal, StateT.run, hpkN, hrc, evalFotSimProg_bind,
            evalFotSimProg_query_inr, fot, OTState.status])
  | some _ =>
    rw [BHIdealStepProp, pvwIdealStep_inr]
    cases hpk : stS.simPK with
    | some _ =>
      simp [bhLazyKernel, bhIdealBase, bhEagerStep, pvwBothHonestMachine, pvwOTSimAtIdeal,
        StateT.run, hpk, hrc, hs]
    | none =>
      refine ⟨?_, fun z hz => ?_⟩
      · simp only [bhLazyKernel, bhIdealBase, bhEagerStep, pvwBothHonestMachine, pvwOTSimAtIdeal,
          sampleRandPK, Finset.notMem_empty, ↓reduceIte, StateT.run, hpk, hrc,
          Option.map_none, Option.map_some, Option.isSome_some, evalFotSimProg_bind,
          evalFotSimProg_query_inr, evalFotSimProg_sample, evalFotSimProg_pure, fot,
          OTState.status, ProbComp.eval_bind, ProbComp.eval_pure, Machine.closeEval_pure,
          PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.pure_bind, PMF.bind_bind, Function.comp_def]
      · simp only [pvwOTSimAtIdeal, Finset.notMem_empty, ↓reduceIte, StateT.run, hpk,
          evalFotSimProg_bind, evalFotSimProg_query_inr, evalFotSimProg_sample,
          evalFotSimProg_pure, fot, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
          OTState.status, hrc, Option.isSome_some, PMF.bind_map, PMF.map_bind,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Function.comp_def] at hz
        rcases hz with ⟨_, _, _, _, hz⟩; cases hz
        exact ⟨hcrs, hs.hdone, (fun _ => by simp [hrc]),
          (fun h => ⟨(hs.hct h).1, by simp [hrc], rfl⟩), hs.hdel, hs.hab⟩

private theorem bhIdeal_step_deliverCT (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (ct : PVWSendMsg) (stS : PVWSimState)
    (fSt : OTState Bool) (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt)) :
    BHIdealStepProp F d κ α y (.inr (.inr (.inl (.deliverCT ct)))) (stS, fSt) := by
  have hcrs : stS.crs = crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y) := hs.hcrs
  cases hd : stS.recDone with
  | true => exact bhIdeal_step_recDone F d κ α y stS fSt hs hd (.inl ⟨ct, rfl⟩)
  | false =>
    obtain ⟨hdel, hab⟩ := Bool.or_eq_false_iff.mp (hs.hdone.symm.trans hd)
    dsimp only at hdel hab
    have ho : fSt.receiverOutput = none := by simp [OTState.receiverOutput, hdel, hab]
    by_cases hmatch : stS.simCT = some ct
    · obtain ⟨hm, hr, _⟩ := hs.hct (by simp [hmatch])
      cases hsm : fSt.senderMsgs <;> [simp [hsm] at hm; skip]
      cases hrc : fSt.receiverChoice <;> [simp [hrc] at hr; skip]
      refine bhLazy_det (s' := ({ stS with recDone := true }, { fSt with delivered := true }))
        (Sum.inr (.inl .ack)) rfl
        ⟨hcrs, rfl, hs.hpk, hs.hct,
          (fun _ => ⟨by simp [hsm], by simp [hrc], hab, by simp [hmatch]⟩),
          (fun h => by rw [hab] at h; cases h)⟩
        (fun _ => by simp [bhIdealBase, pvwBothHonestMachine, StateT.run, hmatch, hsm, hrc, hdel,
          hab, OTState.receiverOutput])
        (by rw [pvwIdealStep_inr]
            simp only [pvwOTSimAtIdeal, Finset.notMem_empty, decide_false, hd, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte, hmatch, beq_self_eq_true, StateT.run,
              evalFotSimProg_bind, evalFotSimProg_query_inr, evalFotSimProg_pure, fot, hsm, hrc,
              hab, Option.isSome_some, Bool.not_false, Bool.and_self, ProbComp.eval_pure,
              PMF.pure_map, PMF.pure_bind])
    · have hne : (stS.simCT == some ct) = false := beq_false_of_ne hmatch
      exact bhLazy_det (Sum.inr (.inl .ack)) rfl hs
        (fun _ => by cases hsm : fSt.senderMsgs <;> cases hrc : fSt.receiverChoice <;>
          simp [bhIdealBase, pvwBothHonestMachine, StateT.run, ho, hne, hsm, hrc])
        (by rw [pvwIdealStep_inr]; simp [pvwOTSimAtIdeal, StateT.run, hd, hne])

private theorem bhIdeal_step_inr (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (qNet : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (stS : PVWSimState) (fSt : OTState Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt)) :
    BHIdealStepProp F d κ α y (.inr qNet) (stS, fSt) := by
  let crs := crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)
  have hcrs : stS.crs = crs := hs.hcrs
  rcases qNet with ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · exact bhLazy_det (Sum.inl none) rfl hs (fun _ => rfl)
      (by rw [pvwIdealStep_inr]; simp [pvwOTSimAtIdeal, StateT.run])
  · exact bhIdeal_step_readPK F d κ α y stS fSt hs
  · cases hct : stS.simCT <;> cases hsm : fSt.senderMsgs <;> cases hrc : fSt.receiverChoice <;>
      try (refine bhLazy_det (Sum.inr (.inl .ack)) rfl hs ?_ ?_ <;>
        [(intro _; simp [bhIdealBase, pvwBothHonestMachine, StateT.run, *]);
         (rw [pvwIdealStep_inr]; simp [pvwOTSimAtIdeal, StateT.run, evalFotSimProg_bind,
           evalFotSimProg_query_inr, fot, OTState.status, *])] <;> done)
    exact bhIdeal_step_deliverPK_ready F d κ α y pk stS fSt _ _ hs hct hsm hrc
  · exact bhLazy_det (Sum.inr (.inl (.ct stS.simCT))) rfl hs (fun _ => rfl)
      (by rw [pvwIdealStep_inr]; simp [pvwOTSimAtIdeal, StateT.run])
  · exact bhIdeal_step_deliverCT F d κ α y ct stS fSt hs
  · cases hd : stS.recDone with
    | true => exact bhIdeal_step_recDone F d κ α y stS fSt hs hd (.inr rfl)
    | false =>
      obtain ⟨hdel, hab⟩ := Bool.or_eq_false_iff.mp (hs.hdone.symm.trans hd)
      dsimp only at hdel hab
      exact bhLazy_det (s' := ({ stS with recDone := true }, { fSt with aborted := true }))
        (Sum.inr (.inl .ack)) rfl
        ⟨hcrs, by simp, hs.hpk, hs.hct, (fun h => by rw [hdel] at h; cases h), (fun _ => hdel)⟩
        (fun _ => by simp [bhIdealBase, pvwBothHonestMachine, StateT.run, hdel, hab,
          OTState.receiverOutput])
        (by rw [pvwIdealStep_inr]
            simp only [pvwOTSimAtIdeal, Finset.notMem_empty, decide_false, hd, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte, StateT.run, evalFotSimProg_bind,
              evalFotSimProg_query_inr, evalFotSimProg_pure, fot, hdel, Bool.not_false,
              ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind])
  · exact bhLazy_det (Sum.inr (.inr (.inl none))) rfl hs (fun _ => rfl)
      (by rw [pvwIdealStep_inr]; simp [pvwOTSimAtIdeal, StateT.run])
  · exact bhLazy_det (Sum.inr (.inr (.inr crs))) rfl hs (fun _ => rfl)
      (by rw [pvwIdealStep_inr]; simp [pvwOTSimAtIdeal, hcrs, StateT.run])

private theorem bhReal_pt (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (prog : ProbOracleComp PVWExecSpec Bool) :
    ((pvwFixedCRSMachine F desc (crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y))
        ∅).run prog).eval =
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun r =>
        ((pvwBothHonestMachine F.toPrimeOrderGroupFamily desc
          (crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y))
          { a := F.encode desc (r • F.generator desc),
            b := F.encode desc ((α * r) • F.generator desc) } false).run prog).eval := by
  let Fp := F.toPrimeOrderGroupFamily; let crs := crsOfExponents Fp desc α y (α * y)
  have heq : ∀ q (p : PVWBothHonestState × PVWRecvMsg),
      Machine.closeEval (((bhEagerPKMachine Fp desc crs (sampleDecPK Fp desc α) false).handle
        q).run p) = bhEagerStep Fp desc crs false q p := fun _ _ => Machine.closeEval_map _ _
  have hk := (Machine.eval_run_eq_of_kernel
    (bhEagerPKMachine Fp desc crs (sampleDecPK Fp desc α) false)
    (pvwFixedCRSMachine F desc crs ∅) (BHRealInv Fp desc α y)
    (bhLazyKernel bhRealBase (fun s => s.recvChoice.map (·.pk)) (sampleDecPK Fp desc α))
    (fun q st hs => (congrArg _ (funext (heq q))).trans (by cases q with
      | inl p => exact (bhReal_step_inl F desc α y p.1 p.2 st hs).1
      | inr qn => exact (bhReal_step_inr F desc α y qn st hs).1))
    (fun q st hs => by cases q with
      | inl p => exact (bhReal_step_inl F desc α y p.1 p.2 st hs).2
      | inr qn => exact (bhReal_step_inr F desc α y qn st hs).2)
    (by simp [bhEagerPKMachine, paramInitMachine, pvwFixedCRSMachine, bhLazyKernel, bhRealBase])
    (fun s hs => by
      obtain rfl : s = {} := (PMF.mem_support_pure_iff _ _).mp hs
      exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩) prog).symm
  refine hk.trans ((eval_run_paramInitMachine (sampleDecPK Fp desc α) ({} : PVWBothHonestState)
    (fun pk => (pvwBothHonestMachine Fp desc crs pk false).handle) prog).trans ?_)
  simp only [sampleDecPK, ProbComp.eval_bind, ProbComp.eval_pure, bind_eval_pvwUnifExp,
    PMF.bind_bind, PMF.pure_bind, ZMod.natCast_zmod_val, crs, Fp]; rfl

private theorem bhIdeal_pt (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (α y : ZMod (F.order (d κ))) (prog : ProbOracleComp PVWExecSpec Bool) :
    ((pvwIdealFromInit F d κ ∅
        { crs := crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y),
          alpha := α.val, y := y.val }).run prog).eval =
      (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind fun w₁ =>
        (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind fun w₂ =>
          ((pvwBothHonestMachine F.toPrimeOrderGroupFamily (d κ)
            (crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y))
            { a := F.encode (d κ) (w₁ • F.generator (d κ)),
              b := F.encode (d κ) (w₂ • F.generator (d κ)) } true).run prog).eval := by
  let Fp := F.toPrimeOrderGroupFamily; let crs := crsOfExponents Fp (d κ) α y (α * y)
  have heq : ∀ q (p : PVWBothHonestState × PVWRecvMsg),
      Machine.closeEval (((bhEagerPKMachine Fp (d κ) crs (sampleRandPK Fp (d κ)) true).handle
        q).run p) = bhEagerStep Fp (d κ) crs true q p := fun _ _ => Machine.closeEval_map _ _
  have hk := (Machine.eval_run_eq_of_kernel
    (bhEagerPKMachine Fp (d κ) crs (sampleRandPK Fp (d κ)) true)
    (pvwIdealFromInit F d κ ∅ { crs := crs, alpha := α.val, y := y.val })
    (BHIdealInv Fp (d κ) α y)
    (bhLazyKernel bhIdealBase (fun t => t.1.simPK.map (·.pk)) (sampleRandPK Fp (d κ)))
    (fun q s hs => (congrArg _ (funext (heq q))).trans (by cases q with
      | inl p => exact (bhIdeal_step_inl F d κ α y p.1 p.2 s.1 s.2 hs).1
      | inr qn => exact (bhIdeal_step_inr F d κ α y qn s.1 s.2 hs).1))
    (fun q s hs => by cases q with
      | inl p => exact (bhIdeal_step_inl F d κ α y p.1 p.2 s.1 s.2 hs).2
      | inr qn => exact (bhIdeal_step_inr F d κ α y qn s.1 s.2 hs).2)
    (by simp [bhEagerPKMachine, paramInitMachine, pvwIdealFromInit, bhLazyKernel, bhIdealBase,
      OTState.receiverOutput])
    (fun s hs => by
      obtain rfl : s = ({ crs := crs, alpha := α.val, y := y.val }, {}) :=
        (PMF.mem_support_pure_iff _ _).mp hs
      exact ⟨rfl, rfl, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h)⟩)
    prog).symm
  refine hk.trans ((eval_run_paramInitMachine (sampleRandPK Fp (d κ)) ({} : PVWBothHonestState)
    (fun pk => (pvwBothHonestMachine Fp (d κ) crs pk true).handle) prog).trans ?_)
  simp only [sampleRandPK, ProbComp.eval_bind, ProbComp.eval_pure, bind_eval_pvwUnifExp,
    PMF.bind_bind, PMF.pure_bind, F.smul_encode, ZMod.natCast_zmod_val, crs, Fp]; rfl

private theorem bothHonest_ideal_eq (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    let Fp := F.toPrimeOrderGroupFamily; let uQ := PMF.uniformOfFintype (ZMod (F.order (d κ)))
    ((draw κ).eval.bind fun w =>
      (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) ∅ Z κ w).eval) =
      uQ.bind fun α => uQ.bind fun w₁ => uQ.bind fun w₂ => uQ.bind fun y =>
        (draw κ).eval.bind fun w =>
          ((pvwBothHonestMachine Fp (d κ) (crsOfExponents Fp (d κ) α y (α * y))
            { a := F.encode (d κ) (w₁ • F.generator (d κ)),
              b := F.encode (d κ) (w₂ • F.generator (d κ)) } true).run (Z κ w)).eval := by
  have hcond : (decide ((0 : Fin 2) ∉ (∅ : Finset (Fin 2))) &&
      decide ((1 : Fin 2) ∈ (∅ : Finset (Fin 2)))) = false := by decide
  let Fp := F.toPrimeOrderGroupFamily; let uQ := PMF.uniformOfFintype (ZMod (F.order (d κ)))
  dsimp only; simp_rw [exec, eval_exec_pvwIdeal_eq_bind_init]
  simp only [pvwOTSimAtIdeal, hcond, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, bind_eval_pvwUnifExp, PMF.bind_bind, PMF.pure_bind, F.smul_encode,
    ZMod.natCast_zmod_val, smul_smul]
  have hfold : ∀ (w : List Bool) (α y : ZMod (F.order (d κ))),
      ((pvwIdealFromInit F d κ ∅
        { crs := { h := F.encode (d κ) (α • F.generator (d κ)),
                   u := F.encode (d κ) (y • F.generator (d κ)),
                   v := F.encode (d κ) ((y * α) • F.generator (d κ)) },
          alpha := α.val, y := y.val }).run (Z κ w)).eval =
      uQ.bind fun w₁ => uQ.bind fun w₂ =>
        ((pvwBothHonestMachine Fp (d κ) (crsOfExponents Fp (d κ) α y (α * y))
          { a := F.encode (d κ) (w₁ • F.generator (d κ)),
            b := F.encode (d κ) (w₂ • F.generator (d κ)) } true).run (Z κ w)).eval := by
    intro w α y; rw [mul_comm y α]; exact bhIdeal_pt F d κ α y (Z κ w)
  refine (congrArg _ (funext fun w => congrArg _ (funext fun α =>
    congrArg _ (funext fun y => hfold w α y)))).trans ?_
  rw [PMF.bind_comm]; refine congrArg _ (funext fun _ => ?_)
  refine (PMF.bind_comm _ _ _).trans ?_
  refine (congrArg _ (funext fun _ => (PMF.bind_comm _ _ _).trans
    (congrArg _ (funext fun _ => PMF.bind_comm _ _ _)))).trans ?_
  rw [PMF.bind_comm]; exact congrArg _ (funext fun _ => PMF.bind_comm _ _ _)

private theorem advantage_pvwOT_bothHonest_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) ∅ Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) ∅ Z κ z).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F ∅ Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F ∅ Z draw) κ) +
      (F.order (d κ) : ℝ≥0)⁻¹ := by
  let Fp := F.toPrimeOrderGroupFamily; let uQ := PMF.uniformOfFintype (ZMod (F.order (d κ)))
  have hreal : ((draw κ).eval.bind fun w =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) ∅ Z κ w).eval) =
      Fp.ddhRealGame (fun n => PMF.pure (d n)) (pvwDDHDistinguisher F ∅ Z draw) κ := by
    simp only [exec_dummyAdversary, eval_exec_pvwOTProtocolIdeal_eq_fixedCRS, pvwRealCRS_eval,
      PMF.bind_bind, PMF.pure_bind]
    simp_rw [bhReal_pt]
    simp only [PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup_pure, eval_ddhRealExperiment,
      pvwDDHDistinguisher, Finset.notMem_empty, ↓reduceIte, ProbComp.eval_bind,
      bind_eval_pvwUnifExp, F.smul_encode, ZMod.natCast_zmod_val, smul_smul, crsOfExponents,
      Fp]
    rw [PMF.bind_comm]; refine congrArg _ (funext fun α => ?_)
    refine (PMF.bind_comm _ _ _).trans ?_
    refine (congrArg _ (funext fun _ => PMF.bind_comm _ _ _)).trans ?_
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun y => ?_))
    rw [mul_comm y α]
  have hrand : Fp.ddhRandomGame (fun n => PMF.pure (d n)) (pvwDDHDistinguisher F ∅ Z draw) κ =
      uQ.bind fun α => uQ.bind fun w₁ => uQ.bind fun w₂ => uQ.bind fun y =>
        (draw κ).eval.bind fun w =>
          ((pvwBothHonestMachine Fp (d κ) (crsOfExponents Fp (d κ) α y (α * y))
            { a := F.encode (d κ) (w₁ • F.generator (d κ)),
              b := F.encode (d κ) (w₂ • F.generator (d κ)) } false).run (Z κ w)).eval := by
    simp only [PrimeOrderGroupFamily.ddhRandomGame_eq,
      Game.withSetup_pure, eval_ddhRandomExperiment,
      pvwDDHDistinguisher, Finset.notMem_empty, ↓reduceIte, ProbComp.eval_bind,
      bind_eval_pvwUnifExp, F.smul_encode, ZMod.natCast_zmod_val, smul_smul, crsOfExponents,
      mul_comm, Fp, uQ]
  rw [hreal]
  refine (Game.advantage_triangle _ (Fp.ddhRandomGame (fun n => PMF.pure (d n))
    (pvwDDHDistinguisher F ∅ Z draw) κ) _).trans (add_le_add le_rfl ?_)
  rw [hrand, bothHonest_ideal_eq F d Z draw κ]
  refine Game.advantage_bind_le_nnreal uQ _ _ fun α =>
    Game.advantage_bind_le_nnreal uQ _ _ fun w₁ =>
      (Game.advantage_uniform_bind_of_eq_of_ne (α * w₁) _ _ fun w₂ hw =>
        congrArg _ (funext fun y => congrArg _ (funext fun w =>
          eval_bothHonest_false_eq_true_of_ne Fp (d κ) α y w₁ w₂ hw (Z κ w)))).trans_eq
        (one_div _)

/-- Private ideal-sampling honest-sender hybrid bound using `pvwDDHDistinguisher`. -/
private theorem advantage_pvwOT_honestSender_ideal (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ z).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F C Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F C Z draw) κ) +
      (F.order (d κ) : ℝ≥0)⁻¹ := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · have hC : C = {1} := by ext i; fin_cases i <;> simp [h0, h1]
    subst hC; exact advantage_pvwOT_corruptReceiver_le F d Z draw κ
  · have hC : C = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
    subst hC; exact advantage_pvwOT_bothHonest_le F d Z draw κ

/-! ### Fair-coin (`sampleExp`) both-honest machine, sampled distinguisher, and unified bound -/

/-- Fair-coin (`sampleExp`), clamped version of `pvwBothHonestMachine` for `C = ∅` with fixed `crs`
and pre-fixed receiver key `pk₀` (#8377 / #5293). -/
@[expose] noncomputable def pvwBothHonestMachineSampled (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (crs : CRSTriple) (κ : ℕ) (pk₀ : PVWRecvMsg) (dummy : Bool) :
    Machine OracleSpec.empty PVWExecSpec where
  State := PVWBothHonestState
  init := pure {}
  handle
    | .inl (i, x), st =>
      if i = 0 then
        match x, st.senderMsgs with
        | .send msgs, none => pure (none, { st with senderMsgs := some msgs })
        | _, _ => pure (none, st)
      else match x with
        | .choose b =>
          if st.recvBit.isNone then pure (none, { st with recvBit := some b })
          else pure (none, st)
        | .query => pure (st.recvOut, st)
        | .send _ => pure (none, st)
    | .inr (.inl _), st => pure (.inl none, st)
    | .inr (.inr (.inl .readPK)), st =>
      pure (.inr (.inl (.pk (if st.recvBit.isSome then
        some (pvwClampRecvMsg (F.elemLenBound desc) pk₀) else none))), st)
    | .inr (.inr (.inl (.deliverPK pk))), st =>
      let B := F.elemLenBound desc
      match st.senderMsgs, st.senderCT with
      | some msgs, none =>
        if st.recvBit.isSome && (pk == pvwClampRecvMsg B pk₀) then do
          let payload : OTMessages Bool := if dummy then ⟨false, false⟩ else msgs
          let ct ← ProbOracleComp.sample
            (pvwSampleEncPairSampled F desc κ (clampCRS B crs) (pvwClampRecvMsg B pk₀) payload)
          pure (.inr (.inl .ack), { st with senderCT := some (pvwClampSendMsg B ct) })
        else pure (.inr (.inl .ack), st)
      | _, _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl .readCT)), st =>
      pure (.inr (.inl (.ct (st.senderCT.map (pvwClampSendMsg (F.elemLenBound desc))))), st)
    | .inr (.inr (.inl (.deliverCT ct))), st =>
      match st.recvOut, st.senderMsgs, st.recvBit with
      | none, some msgs, some b =>
        if st.senderCT == some ct then
          pure (.inr (.inl .ack), { st with recvOut := some (.delivered (msgs.select b)) })
        else pure (.inr (.inl .ack), st)
      | _, _, _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl .abort)), st =>
      match st.recvOut with
      | none => pure (.inr (.inl .ack), { st with recvOut := some .aborted })
      | some _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inr (.inl _))), st => pure (.inr (.inr (.inl none)), st)
    | .inr (.inr (.inr (.inr ()))), st =>
      pure (.inr (.inr (.inr (clampCRS (F.elemLenBound desc) crs))), st)

/-- Fair-coin (`sampleExp`) explicit DDH distinguisher for the honest-sender reduction (`0 ∉ C`):
embeds `(h, u, v)` as the CRS in `pvwFixedCRSMachineSampled` when `1 ∈ C` (`C = {1}`), or draws
fresh `y ← F.sampleExp κ desc` for `crs = (h, y • g, y • h)` and embeds `(a, b)` as `pk₀` in
`pvwBothHonestMachineSampled ... false` when `1 ∉ C` (`C = ∅`). -/
@[expose] noncomputable def pvwDDHDistinguisherSampled (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) :
    F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  if (1 : Fin 2) ∈ C then
    fun κ desc h u v => do
      let z ← draw κ
      let crs : CRSTriple := { h := F.encode desc h, u := F.encode desc u, v := F.encode desc v }
      (pvwFixedCRSMachineSampled F desc crs κ C).run (Z κ z)
  else
    fun κ desc h a b => do
      let y ← F.toPrimeOrderGroupFamily.sampleExp κ desc
      let z ← draw κ
      let wg := F.encode desc (F.generator desc)
      let wh := F.encode desc h
      let crs : CRSTriple := { h := wh, u := F.smul (desc, y, wg), v := F.smul (desc, y, wh) }
      let pk₀ : PVWRecvMsg := { a := F.encode desc a, b := F.encode desc b }
      (pvwBothHonestMachineSampled F.toPrimeOrderGroupFamily desc crs κ pk₀ false).run (Z κ z)

private noncomputable def pvwBothHonestBudget (κ : ℕ) (st : PVWBothHonestState) : ℝ≥0∞ :=
  (((if st.senderCT.isNone then (4 : ℝ≥0) else 0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞)

private theorem closeTo_pvwBothHonest_deliverPK {β : Type} (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (A B : F.Carrier desc) (κ : ℕ)
    (dummy : Bool) (pk : PVWRecvMsg) (st : PVWBothHonestState)
    (hst : ∀ ct, st.senderCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct)
    {k₁ k₂ : RoutedNetR (OTOutput Bool) PVWFullNetR × PVWBothHonestState → PMF β}
    (hk : ∀ r s₁ s₂,
      s₁ = s₂ ∧ (∀ ct, s₂.senderCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct) →
      CloseTo (k₁ (r, s₁)) (k₂ (r, s₂)) (pvwBothHonestBudget κ s₁)) :
    let crs := crsOfExponents F desc α y z
    let pk₀ : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
    CloseTo
      ((Machine.closeEval
        (((pvwBothHonestMachineSampled F desc crs κ pk₀ dummy).handle
          (.inr (.inr (.inl (.deliverPK pk))))).run st)).bind k₁)
      ((Machine.closeEval
        (((pvwBothHonestMachine F desc crs pk₀ dummy).handle
          (.inr (.inr (.inl (.deliverPK pk))))).run st)).bind k₂)
      (pvwBothHonestBudget κ st) := by
  let crs := crsOfExponents F desc α y z
  let pk₀ : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
  rcases hsm : st.senderMsgs with _ | msgs <;> rcases hct : st.senderCT with _ | ct
  · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hsm,
      Machine.closeEval_pure, PMF.pure_bind]
    exact hk _ st st ⟨rfl, hst⟩
  · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hsm,
      Machine.closeEval_pure, PMF.pure_bind]
    exact hk _ st st ⟨rfl, hst⟩
  · have hcrs := clampCRS_crsOfExponents F desc α y z
    have hpk := pvwClampRecvMsg_encode F desc A B
    have hst0 : ∀ c, st.senderCT = some c → pvwClampSendMsg (F.elemLenBound desc) c = c :=
      fun _ hc => by rw [hct] at hc; cases hc
    by_cases hcond : (st.recvBit.isSome && (pk == pk₀)) = true
    · obtain ⟨hrb, hpkEq⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hcond
      simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hsm, hct, hcrs, hpk,
        hrb, hpkEq, pk₀, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure, pmf_norm]
      have h4 : pvwBothHonestBudget κ st = (((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + 0 := by
        simp [pvwBothHonestBudget, hct]
      rw [h4]
      exact closeTo_pvwSampleEncPairSampled F desc κ ⟨α, y, z, rfl⟩ A B
        (if dummy then ⟨false, false⟩ else msgs) (ε := (0 : ℝ≥0∞))
        (fun c => k₁ (.inr (.inl .ack),
          { senderMsgs := some msgs, senderCT := some c, recvBit := st.recvBit,
            recvOut := st.recvOut }))
        (fun c => k₂ (.inr (.inl .ack),
          { senderMsgs := some msgs, senderCT := some c, recvBit := st.recvBit,
            recvOut := st.recvOut }))
        fun c hc => (hk _ _ _ ⟨rfl, fun c' hc' => by cases hc'; exact hc⟩).mono
          (by simp [pvwBothHonestBudget])
    · have hcondF : (st.recvBit.isSome && (pk == pk₀)) = false := Bool.eq_false_iff.mpr hcond
      simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hsm, hct, hpk, pk₀,
        hcondF, Bool.false_eq_true, ↓reduceIte, Machine.closeEval_pure, PMF.pure_bind]
      exact hk _ st st ⟨rfl, hst0⟩
  · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hsm, hct,
      Machine.closeEval_pure, PMF.pure_bind]
    exact hk _ st st ⟨rfl, hst⟩

private theorem closeTo_pvwBothHonest_inl {β : Type} (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (κ : ℕ) (pk₀ : PVWRecvMsg) (dummy : Bool) (i : Fin 2)
    (x : OTInput Bool) (st : PVWBothHonestState)
    (hst : ∀ ct, st.senderCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct)
    {k₁ k₂ : Option (OTOutput Bool) × PVWBothHonestState → PMF β}
    (hk : ∀ r s₁ s₂,
      s₁ = s₂ ∧ (∀ ct, s₂.senderCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct) →
      CloseTo (k₁ (r, s₁)) (k₂ (r, s₂)) (pvwBothHonestBudget κ s₁)) :
    CloseTo
      ((Machine.closeEval
        (((pvwBothHonestMachineSampled F desc crs κ pk₀ dummy).handle (.inl (i, x))).run
          st)).bind k₁)
      ((Machine.closeEval
        (((pvwBothHonestMachine F desc crs pk₀ dummy).handle (.inl (i, x))).run st)).bind k₂)
      (pvwBothHonestBudget κ st) := by
  by_cases hi : i = 0
  · subst hi
    simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, ↓reduceIte]
    cases x <;> cases st.senderMsgs <;> simp only [Machine.closeEval_pure, PMF.pure_bind] <;>
      exact hk _ _ _ ⟨rfl, fun c hc => hst c hc⟩
  · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hi, ↓reduceIte]
    cases x
    · simp only [Machine.closeEval_pure, PMF.pure_bind]; exact hk _ _ _ ⟨rfl, hst⟩
    · by_cases hrb : st.recvBit.isNone <;>
        simp only [hrb, Bool.false_eq_true, ↓reduceIte, Machine.closeEval_pure,
          PMF.pure_bind] <;> exact hk _ _ _ ⟨rfl, hst⟩
    · simp only [Machine.closeEval_pure, PMF.pure_bind]; exact hk _ _ _ ⟨rfl, hst⟩

/-- On canonical CRS and public key encodings, `pvwBothHonestMachineSampled` and
`pvwBothHonestMachine` are within statistical distance `4 / 2 ^ κ` for any client program type `β`
(#8377 / #5293). -/
private theorem closeTo_eval_run_pvwBothHonestMachineSampled {β : Type} (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (A B : F.Carrier desc) (κ : ℕ)
    (dummy : Bool) (prog : ProbOracleComp PVWExecSpec β) :
    let crs := crsOfExponents F desc α y z
    let pk₀ : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
    CloseTo ((pvwBothHonestMachineSampled F desc crs κ pk₀ dummy).run prog).eval
      ((pvwBothHonestMachine F desc crs pk₀ dummy).run prog).eval
      (((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  dsimp only
  let crs := crsOfExponents F desc α y z
  let pk₀ : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
  have h4 : (((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) = pvwBothHonestBudget κ {} := by
    simp [pvwBothHonestBudget]
  rw [h4]
  refine Machine.closeTo_eval_run (pvwBothHonestMachineSampled F desc crs κ pk₀ dummy)
    (pvwBothHonestMachine F desc crs pk₀ dummy)
    (fun s₁ s₂ => s₁ = s₂ ∧
      ∀ ct, s₂.senderCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct)
    (pvwBothHonestBudget κ) (pvwBothHonestBudget κ {}) prog ?_ ?_
  · intro k₁ k₂ hk
    dsimp only [pvwBothHonestMachineSampled, pvwBothHonestMachine] at k₁ k₂ hk ⊢
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    exact hk {} {} ⟨rfl, fun _ h => by cases h⟩
  · intro q s₁ st k₁ k₂ ⟨hEq, hst⟩ hk
    dsimp only [pvwBothHonestMachineSampled, pvwBothHonestMachine] at s₁ st k₁ k₂ hEq hst hk
    subst s₁
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
    · exact closeTo_pvwBothHonest_inl F desc crs κ pk₀ dummy i x st hst hk
    · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run,
        Machine.closeEval_pure, PMF.pure_bind]
      exact hk _ st st ⟨rfl, hst⟩
    · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, pk₀,
        pvwClampRecvMsg_encode, Machine.closeEval_pure, PMF.pure_bind]
      exact hk _ st st ⟨rfl, hst⟩
    · exact closeTo_pvwBothHonest_deliverPK F desc α y z A B κ dummy pk st hst hk
    · have hmap : st.senderCT.map (pvwClampSendMsg (F.elemLenBound desc)) = st.senderCT := by
        cases hct : st.senderCT with
        | none => rfl
        | some c => exact congrArg some (hst c hct)
      simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hmap,
        Machine.closeEval_pure, PMF.pure_bind]
      exact hk _ st st ⟨rfl, hst⟩
    · obtain ⟨sm, sct, rb, ro⟩ := st
      cases ro <;> cases sm <;> cases rb <;>
        simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run,
          Machine.closeEval_pure, PMF.pure_bind]
      all_goals try (split_ifs <;> simp only [Machine.closeEval_pure, PMF.pure_bind])
      all_goals exact hk _ _ _ ⟨rfl, hst⟩
    · obtain ⟨sm, sct, rb, ro⟩ := st
      cases ro <;>
        simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run,
          Machine.closeEval_pure, PMF.pure_bind] <;>
        exact hk _ _ _ ⟨rfl, hst⟩
    · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run,
        Machine.closeEval_pure, PMF.pure_bind]
      exact hk _ st st ⟨rfl, hst⟩
    · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, crs,
        clampCRS_crsOfExponents, Machine.closeEval_pure, PMF.pure_bind]
      exact hk _ st st ⟨rfl, hst⟩

private theorem closeTo_pvwDDHDistinguisherSampled_pt (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) (α b c : ZMod (F.order (d κ))) :
    let g := F.generator (d κ)
    CloseTo
      (pvwDDHDistinguisherSampled F C Z draw κ (d κ) (α • g) (b • g) (c • g)).eval
      (pvwDDHDistinguisher F C Z draw κ (d κ) (α • g) (b • g) (c • g)).eval
      (((if (1 : Fin 2) ∈ C then (4 : ℝ≥0) else 5) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  dsimp only
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [pvwDDHDistinguisherSampled, pvwDDHDistinguisher, h1, ↓reduceIte, ProbComp.eval_bind]
    refine (CloseTo.bind_right (draw κ).eval fun z _ =>
      closeTo_eval_run_pvwFixedCRSMachineSampled F (d κ) α b c κ C (Z κ z)).mono ?_
    simp [h0, h1]
  · let Fp := F.toPrimeOrderGroupFamily
    have hL : (pvwDDHDistinguisherSampled F C Z draw κ (d κ) (α • F.generator (d κ))
          (b • F.generator (d κ)) (c • F.generator (d κ))).eval =
        ((Fp.sampleExp κ (d κ)).eval.map (Nat.cast : ℕ → ZMod (F.order (d κ)))).bind fun y =>
          (draw κ).eval.bind fun z =>
            ((pvwBothHonestMachineSampled Fp (d κ) (crsOfExponents Fp (d κ) α y (α * y)) κ
              { a := F.encode (d κ) (b • F.generator (d κ)),
                b := F.encode (d κ) (c • F.generator (d κ)) } false).run (Z κ z)).eval := by
      simp only [pvwDDHDistinguisherSampled, h1, ↓reduceIte, ProbComp.eval_bind, PMF.bind_map,
        Function.comp_def, F.smul_encode, smul_smul, crsOfExponents, Fp]
      refine congrArg _ (funext fun y => ?_)
      rw [mul_comm (y : ZMod (F.order (d κ))) α]
    have hR : (pvwDDHDistinguisher F C Z draw κ (d κ) (α • F.generator (d κ))
          (b • F.generator (d κ)) (c • F.generator (d κ))).eval =
        (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind fun y =>
          (draw κ).eval.bind fun z =>
            ((pvwBothHonestMachine Fp (d κ) (crsOfExponents Fp (d κ) α y (α * y))
              { a := F.encode (d κ) (b • F.generator (d κ)),
                b := F.encode (d κ) (c • F.generator (d κ)) } false).run (Z κ z)).eval := by
      simp only [pvwDDHDistinguisher, h1, ↓reduceIte, ProbComp.eval_bind, bind_eval_pvwUnifExp,
        F.smul_encode, ZMod.natCast_zmod_val, smul_smul, crsOfExponents, Fp]
      refine congrArg _ (funext fun y => ?_)
      rw [mul_comm y α]
    rw [hL, hR]
    simp only [h1, ↓reduceIte]
    have h5 : (((5 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) =
        (1 / 2 ^ κ : ℝ≥0) + (((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, ← add_div]; congr 1; norm_num
    rw [h5]
    exact (Fp.closeTo_uniform_sampleExp κ (d κ)).symm.bind fun y _ =>
      CloseTo.bind_right (draw κ).eval fun z _ =>
        closeTo_eval_run_pvwBothHonestMachineSampled Fp (d κ) α y (α * y)
          (b • F.generator (d κ)) (c • F.generator (d κ)) κ false (Z κ z)

private theorem closeTo_ddhReal_pvwDDHDistinguisherSampled (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    CloseTo
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisherSampled F C Z draw) κ)
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisher F C Z draw) κ)
      (((if (1 : Fin 2) ∈ C then (4 : ℝ≥0) else 5) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  simp only [PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup_pure, eval_ddhRealExperiment]
  peel_binds
  exact closeTo_pvwDDHDistinguisherSampled_pt F d h0 Z draw κ _ _ _

private theorem closeTo_ddhRandom_pvwDDHDistinguisherSampled (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    CloseTo
      (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisherSampled F C Z draw) κ)
      (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisher F C Z draw) κ)
      (((if (1 : Fin 2) ∈ C then (4 : ℝ≥0) else 5) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  simp only [PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup_pure, eval_ddhRandomExperiment]
  peel_binds
  exact closeTo_pvwDDHDistinguisherSampled_pt F d h0 Z draw κ _ _ _

private theorem ddh_adv_pvwDDHDistinguisher_le_sampled (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisher F C Z draw) κ)
      (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisher F C Z draw) κ) ≤
    Game.advantage
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisherSampled F C Z draw) κ)
      (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisherSampled F C Z draw) κ) +
    (if (1 : Fin 2) ∈ C then (8 : ℝ≥0) else 10) / 2 ^ κ := by
  have hreal := Game.closeTo_iff_advantage_le.mp
    (closeTo_ddhReal_pvwDDHDistinguisherSampled F d h0 Z draw κ).symm
  have hrand := Game.closeTo_iff_advantage_le.mp
    (closeTo_ddhRandom_pvwDDHDistinguisherSampled F d h0 Z draw κ)
  game_trans using [hreal, le_rfl, hrand]
  rw [add_right_comm, add_comm ((if (1 : Fin 2) ∈ C then (4 : ℝ≥0) else 5) / 2 ^ κ + _)]
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte, ← add_div] <;> norm_num

/-- Concrete honest-sender (`0 ∉ C`) DDH distinguishing advantage bound for the fair-coin
(`sampleExp`) sanitized protocol `pvwOTProtocol` against `fot Bool` with simulator `pvwOTSim` for
the dummy adversary under any auxiliary-input sampler `draw` (#8377, #5293). The exact-sampling
(`pvwUnifExp`) protocol `pvwOTProtocolIdeal`, `pvwOTSimIdeal`, and exact-sampling DDH
distinguisher serve only as internal hybrid hops. -/
theorem advantage_pvwOT_honestSender_sampled_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F C Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F C Z draw) κ) +
      (F.order (d κ) : ℝ≥0)⁻¹ +
      (25 : ℝ≥0) / 2 ^ κ := by
  have hp : Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval) ≤
      (if (1 : Fin 2) ∈ C then (6 : ℝ≥0) else 7) / 2 ^ κ :=
    Game.advantage_bind_le_nnreal (draw κ).eval _ _ fun z =>
      (advantage_pvwOTProtocol_ideal_le F d C Z κ z).trans_eq (by
        by_cases h1 : (1 : Fin 2) ∈ C <;> simp [h0, h1] <;> norm_num)
  have hs : Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval) ≤
      (if (1 : Fin 2) ∈ C then (7 : ℝ≥0) else 8) / 2 ^ κ :=
    Game.advantage_bind_le_nnreal (draw κ).eval _ _ fun z =>
      (Game.closeTo_iff_advantage_le.mp
        (closeTo_eval_exec_pvwOTSim_ideal F d C Z κ z).symm).trans_eq (by
          by_cases h1 : (1 : Fin 2) ∈ C <;> simp [h0, h1] <;> norm_num)
  have hid := advantage_pvwOT_honestSender_ideal F d h0 Z draw κ
  have hddh := ddh_adv_pvwDDHDistinguisher_le_sampled F d h0 Z draw κ
  have hslack : (if (1 : Fin 2) ∈ C then (6 : ℝ≥0) else 7) / 2 ^ κ +
      ((if (1 : Fin 2) ∈ C then (8 : ℝ≥0) else 10) / 2 ^ κ +
        (if (1 : Fin 2) ∈ C then (7 : ℝ≥0) else 8) / 2 ^ κ) ≤ (25 : ℝ≥0) / 2 ^ κ := by
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte, ← add_div]
    · exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · norm_num
  game_trans using [hp, hid.trans (add_le_add hddh le_rfl), hs]
  calc _ = Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F C Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F C Z draw) κ) +
      (F.order (d κ) : ℝ≥0)⁻¹ +
      ((if (1 : Fin 2) ∈ C then (6 : ℝ≥0) else 7) / 2 ^ κ +
        ((if (1 : Fin 2) ∈ C then (8 : ℝ≥0) else 10) / 2 ^ κ +
          (if (1 : Fin 2) ∈ C then (7 : ℝ≥0) else 8) / 2 ^ κ)) := by ring
    _ ≤ _ := add_le_add le_rfl hslack

end Cslib.Crypto.Protocols.UC
