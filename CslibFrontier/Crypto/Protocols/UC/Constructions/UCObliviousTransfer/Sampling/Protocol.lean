/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Protocol
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Core
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Sampling.Internal
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Protocol Sampling Bridge for Fair-Coin (`sampleExp`) PVW08 OT

Connects the fair-coin (`PrimeOrderGroupFamily.sampleExp`), state-sanitized protocol
`pvwOTProtocol`, ciphertext sampler `pvwSampleEncPairSampled`, and fixed-CRS machine
`pvwFixedCRSMachineSampled` — for a shifted-key variant of [PeikertVaikuntanathanWaters2008]
(Sections 3–5; locator not verified) — to their exact-sampling counterparts `pvwOTProtocolIdeal`,
`pvwSampleEncPair`, and `pvwFixedCRSMachine` (`pvwUnifExp`) in the static-corruption, pull-based,
single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid UC port model (#8377 / #5293).

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOTProtocol_eq_fixedCRS`: fixed-CRS reduction for the
  fair-coin (`sampleExp`) sanitized protocol `pvwOTProtocol` over any client program type `α`.
* `Cslib.Crypto.Protocols.UC.closeTo_pvwSampleEncPairSampled`: `4 / 2 ^ κ` closeness bridge
  between `pvwSampleEncPairSampled` and `pvwSampleEncPair`.
* `Cslib.Crypto.Protocols.UC.closeTo_eval_run_pvwFixedCRSMachineSampled`: arbitrary-type
  `CloseTo` distance bound between `pvwFixedCRSMachineSampled` and `pvwFixedCRSMachine`.
* `Cslib.Crypto.Protocols.UC.closeTo_eval_exec_pvwOTProtocol_ideal`: arbitrary-type `CloseTo`
  distance bound between `pvwOTProtocol` and `pvwOTProtocolIdeal` under `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.advantage_pvwOTProtocol_ideal_le`: `Game.advantage` bound between
  `pvwOTProtocol` and `pvwOTProtocolIdeal` under `dummyAdversary`.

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

/-! ### Fixed-CRS reduction for `pvwOTProtocol` -/

section FixedCRSHelpers

variable (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (κ : ℕ) (C : Finset (Fin 2))

private noncomputable abbrev fixedCRSWithSampleS (d : ℕ → F.Desc) :
    Machine OracleSpec.empty PVWExecSpec :=
  paramInitMachine (pvwCRS F.toPrimeOrderGroupFamily d κ) ({} : PVWState)
    fun crs => (pvwFixedCRSMachineSampled F (d κ) crs κ C).handle

private theorem pvwStep_ocrs_irrel_inl (crs : CRSTriple) (i : Fin 2) (x : OTInput Bool)
    (st : PVWState)
    (h : (match x with
      | .choose _ => decide (i ∈ C) || decide (i = 0) ||
          (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
            st).recvChoice.isSome
      | _ => true) = true) :
    pvwStep F desc κ C none (.inl (i, x)) st = pvwStep F desc κ C (some crs) (.inl (i, x)) st := by
  dsimp only [pvwStep]
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
  by_cases hi0 : i = 0 <;> simp only [hi0, ↓reduceIte]
  cases x with
  | send _ | query => rfl
  | choose b =>
    simp only [hi, hi0, decide_false, Bool.false_or] at h
    cases hrc : (sanitizePVWState _ _ st).recvChoice <;> simp_all

private theorem pvwStep_ocrs_irrel_inr (crs : CRSTriple) (nq : PVWNetQ) (st : PVWState)
    (h : (match nq with
      | .deliverPK _ => decide ((0 : Fin 2) ∈ C) ||
          (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
            st).senderMsgs.isNone ||
          (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
            st).senderCT.isSome
      | _ => true) = true) :
    pvwStep F desc κ C none (.inr nq) st = pvwStep F desc κ C (some crs) (.inr nq) st := by
  dsimp only [pvwStep]
  cases nq with
  | readPK | readCT | deliverCT _ | abort => rfl
  | deliverPK pk =>
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
    cases hsm : (sanitizePVWState _ _ st).senderMsgs <;>
      cases hct : (sanitizePVWState _ _ st).senderCT <;> simp_all

private theorem evalFcrs_guard_sample {α : Type} (crsD : ℕ → ProbComp CRSTriple) (i : Fin 2)
    (crs : CRSTriple) (cond : Bool) (f : Option CRSTriple → ProbComp α)
    (hnone : cond = true → f none = f (some crs)) (hni : cond = false → i ∉ C) :
    evalFcrs crsD κ C
      (if cond then ProbOracleComp.sample (f none)
        else ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (i, ()) >>= fun o =>
          ProbOracleComp.sample (f o)) crs =
      (f (some crs)).eval.map (·, crs) := by
  cases hc : cond
  · simp only [Bool.false_eq_true, ↓reduceIte, evalFcrs_bind,
      evalFcrs_query_of_notMem _ κ (hni hc), PMF.pure_bind, evalFcrs_sample]
  · simp only [↓reduceIte, evalFcrs_sample, hnone hc]

private theorem pvwStep_sanitized (ocrs : Option CRSTriple) (q) (st : PVWState)
    {y : protocolSpec 2 (OTInput Bool) (OTOutput Bool) PVWNetQ PVWNetR q × PVWState}
    (hy : y ∈ (pvwStep F desc κ C ocrs q st).eval.support) :
    sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) y.2 = y.2 := by
  dsimp only [pvwStep] at hy
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hy
  rcases hy with ⟨z, -, rfl⟩
  exact sanitizePVWState_idem _ _ z.2

private theorem pvwFixedCRSMachineSampled_handle_sanitized (crs : CRSTriple) (q) (st : PVWState)
    {y : PVWExecSpec q × PVWState}
    (hy : y ∈ (Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle q).run
      st)).support) :
    sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) y.2 = y.2 := by
  rcases q with ⟨i, inp⟩ | _ | nq | _ | _
  case inl =>
    simp only [pvwFixedCRSMachineSampled, StateT.run, Machine.closeEval_sample] at hy
    exact pvwStep_sanitized F desc κ C (some crs) (.inl (i, inp)) st hy
  case inr.inr.inl =>
    simp only [pvwFixedCRSMachineSampled, StateT.run, Machine.closeEval_sample,
      ProbComp.eval_map] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact pvwStep_sanitized F desc κ C (some crs) (.inr nq) st hz
  all_goals
    simp only [pvwFixedCRSMachineSampled, StateT.run, Machine.closeEval_pure] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact sanitizePVWState_idem _ _ st

private theorem fixedCRSS_step_inl (d : ℕ → F.Desc) (i : Fin 2) (x : OTInput Bool)
    (st : PVWState) (crs : CRSTriple)
    (hst : sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) st = st) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle (.inl (i, x))).run
        (st, crs)) =
      Machine.closeEval (((fixedCRSWithSampleS F κ C d).handle (.inl (i, x))).run (st, crs)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inl_of_mem _ _ hi]
    uc_norm [fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled, pvwStep, hi,
      ↓reduceIte, StateT.run, hst]
  · refine (closeEval_corruptRouter_compose_fcrs_inl_of_notMem (pvwOTHybrid F d)
      (pvwCRS F.toPrimeOrderGroupFamily d) κ hi x st crs).trans ?_
    change (evalFcrs (pvwCRS F.toPrimeOrderGroupFamily d) κ C
      (((pvwOTHybridAt F (d κ) κ C).handle (.inl (i, x))).run st) crs).map
      (fun ((r, st'), crs') => (r, ((st', crs') : PVWState × CRSTriple))) = _
    dsimp only [pvwOTHybridAt, fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled,
      StateT.run]
    cases x with
    | send _ | query =>
      rw [evalFcrs_sample, pvwStep_ocrs_irrel_inl F (d κ) κ C crs i _ st rfl]
      uc_norm
    | choose b =>
      rw [evalFcrs_guard_sample κ C (pvwCRS F.toPrimeOrderGroupFamily d) 1 crs _
        (fun o => pvwStep F (d κ) κ C o (.inl (i, .choose b)) st)
        (fun hc => pvwStep_ocrs_irrel_inl F (d κ) κ C crs i (.choose b) st hc)
        (fun hc => by
          fin_cases i
          · simp at hc
          · exact hi)]
      uc_norm

private theorem fixedCRSS_step_net (d : ℕ → F.Desc) (nq : PVWNetQ) (st : PVWState)
    (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle
        (.inr (.inr (.inl nq)))).run (st, crs)) =
      Machine.closeEval (((fixedCRSWithSampleS F κ C d).handle
        (.inr (.inr (.inl nq)))).run (st, crs)) := by
  refine (closeEval_corruptRouter_compose_fcrs_net (pvwOTHybrid F d)
    (pvwCRS F.toPrimeOrderGroupFamily d) κ C nq st crs).trans ?_
  change (evalFcrs (pvwCRS F.toPrimeOrderGroupFamily d) κ C
    (((pvwOTHybridAt F (d κ) κ C).handle (.inr nq)).run st) crs).map
    (fun ((r, st'), crs') =>
      ((Sum.inr (Sum.inl r) : RoutedNetR (OTOutput Bool) PVWFullNetR),
        ((st', crs') : PVWState × CRSTriple))) = _
  dsimp only [pvwOTHybridAt, fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled,
    StateT.run]
  cases nq with
  | readPK | readCT | deliverCT _ | abort =>
    rw [evalFcrs_sample, pvwStep_ocrs_irrel_inr F (d κ) κ C crs _ st rfl]
    uc_norm
  | deliverPK pk =>
    rw [evalFcrs_guard_sample κ C (pvwCRS F.toPrimeOrderGroupFamily d) 0 crs _
      (fun o => pvwStep F (d κ) κ C o (.inr (.deliverPK pk)) st)
      (fun hc => pvwStep_ocrs_irrel_inr F (d κ) κ C crs (.deliverPK pk) st hc)
      (fun hc hm => by simp only [hm, decide_true, Bool.true_or, Bool.true_eq_false] at hc)]
    uc_norm

private theorem fixedCRSS_step (d : ℕ → F.Desc) (q) (st : PVWState) (crs : CRSTriple)
    (hcrs : clampCRS (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) crs = crs)
    (hst : sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) st = st) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle q).run (st, crs)) =
      Machine.closeEval (((fixedCRSWithSampleS F κ C d).handle q).run (st, crs)) := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq | fq
  · exact fixedCRSS_step_inl F κ C d i x st crs hst
  · by_cases hi : i ∈ C
    · rw [closeEval_corruptRouter_inr_inl_mem C (pvwOTProtocol F d κ C) hi x (st, crs)]
      cases x <;>
        uc_norm [pvwOTProtocol, compose, Machine.comp, hybridWrap, pvwOTHybrid, pvwOTHybridAt,
          pvwStep, hi, decide_true, Bool.true_or, ↓reduceIte, StateT.run, fixedCRSWithSampleS,
          paramInitMachine, pvwFixedCRSMachineSampled, hst]
    · refine (closeEval_corruptRouter_inr_inl_notMem C _ hi x _).trans ?_
      uc_norm [fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled, StateT.run, hst]
  · exact fixedCRSS_step_net F κ C d nq st crs
  · refine (closeEval_corruptRouter_compose_fcrs_sub (pvwOTHybrid F d)
      (pvwCRS F.toPrimeOrderGroupFamily d) κ C fq st crs).trans ?_
    rcases fq with ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
      uc_norm [fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled, StateT.run,
        hcrs, hst]

end FixedCRSHelpers

/-- Running the fair-coin (`sampleExp`) sanitized protocol `pvwOTProtocol` with `dummyAdversary`
is identically distributed to sampling `crs` from `pvwCRS` and running `pvwFixedCRSMachineSampled`
on that fixed `crs`. -/
theorem eval_exec_pvwOTProtocol_eq_fixedCRS {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec α) :
    ((corruptRouter C (pvwOTProtocol F d κ C)).run prog).eval =
      (pvwCRS F.toPrimeOrderGroupFamily d κ).eval.bind fun crs =>
        ((pvwFixedCRSMachineSampled F (d κ) crs κ C).run prog).eval := by
  let M₁ := corruptRouter C (pvwOTProtocol F d κ C)
  let M₂ := fixedCRSWithSampleS F κ C d
  let castS : M₂.State → M₁.State := fun s => s
  let Inv : M₂.State → Prop := fun p =>
    clampCRS (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) p.2 = p.2 ∧
      sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) (F.order (d κ)) p.1 = p.1
  have heq : (M₁.run prog).eval = (M₂.run prog).eval :=
    Machine.eval_run_eq_of_kernel M₁ M₂ Inv (fun s => PMF.pure (castS s))
      (fun q ⟨st, crs⟩ hs => by
        have hstep : Machine.closeEval ((M₁.handle q).run (castS (st, crs))) =
            Machine.closeEval ((M₂.handle q).run (st, crs)) :=
          fixedCRSS_step F κ C d q st crs hs.1 hs.2
        rw [PMF.pure_bind, hstep]
        simp only [PMF.pure_map]
        exact (PMF.bind_pure _).symm)
      (fun q ⟨st, crs⟩ hs y hm => by
        have hm' : y ∈ (Machine.closeEval ((fun x => (x.1, (x.2, crs))) <$>
            ((pvwFixedCRSMachineSampled F (d κ) crs κ C).handle q).run st)).support := hm
        rw [Machine.closeEval_map] at hm'
        obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm'
        exact ⟨hs.1, pvwFixedCRSMachineSampled_handle_sanitized F (d κ) κ C crs q st hz⟩)
      (by
        uc_norm [M₁, M₂, castS, corruptRouter, pvwOTProtocol, compose, Machine.comp, hybridWrap,
          pvwOTHybrid, pvwOTHybridAt, fcrs, IdealFunctionality.toProtocol, fixedCRSWithSampleS,
          paramInitMachine, ← PMF.bind_pure_comp])
      (fun s hs => by
        have hs' : s ∈ (ProbComp.eval ((fun p => (({} : PVWState), p)) <$>
          pvwCRS F.toPrimeOrderGroupFamily d κ)).support := hs
        rw [ProbComp.eval_map] at hs'
        obtain ⟨crs, hcrs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs'
        obtain ⟨α, y, rfl⟩ := exists_exponents_of_mem_support_pvwCRS _ _ _ hcrs
        exact ⟨clampCRS_crsOfExponents _ _ _ _ _, rfl⟩) prog
  exact heq.trans (eval_run_paramInitMachine (pvwCRS F.toPrimeOrderGroupFamily d κ)
    ({} : PVWState) (fun crs => (pvwFixedCRSMachineSampled F (d κ) crs κ C).handle) prog)

/-! ### Four-draw ciphertext sampler bridge -/

/-- Switching `pvwSampleEncPairSampled` (`F.sampleExp`) with clamped ciphertexts to exact uniform
`pvwSampleEncPair` (`pvwUnifExp`) incurs statistical distance at most `4 / 2 ^ κ`, preserving any
`ε`-close continuation over `pvwClampSendMsg`-invariant ciphertexts. -/
-- game-spelling: exempt[ennreal-in-signature] (Probability.CloseTo uses ℝ≥0∞; moved verbatim)
theorem closeTo_pvwSampleEncPairSampled {α : Type} (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) {crs : CRSTriple}
    (hcrs : ∃ a y z : ZMod (F.order desc), crs = crsOfExponents F desc a y z)
    (ga gb : F.Carrier desc) (msgs : OTMessages Bool) {ε : ℝ≥0∞} (f g : PVWSendMsg → PMF α)
    (hfg : ∀ ct, pvwClampSendMsg (F.elemLenBound desc) ct = ct → CloseTo (f ct) (g ct) ε) :
    let B := F.elemLenBound desc
    let pk : PVWRecvMsg := { a := F.encode desc ga, b := F.encode desc gb }
    CloseTo ((pvwSampleEncPairSampled F desc κ crs pk msgs).eval.bind
        fun ct => f (pvwClampSendMsg B ct))
      ((pvwSampleEncPair F desc crs pk msgs).eval.bind g)
      ((((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ε) := by
  rcases hcrs with ⟨a, y, z, rfl⟩
  let q := F.order desc
  let crs := crsOfExponents F desc a y z
  let pk : PVWRecvMsg := { a := F.encode desc ga, b := F.encode desc gb }
  let ctOf (a₀ a₁ a₂ a₃ : ZMod q) : PVWSendMsg :=
    pvwEncryptPair F desc crs pk a₀.val a₁.val a₂.val a₃.val msgs
  dsimp only
  simp only [pvwSampleEncPairSampled, pvwSampleEncPair, ProbComp.eval_bind, ProbComp.eval_pure,
    bind_eval_pvwUnifExp, pmf_norm,
    pvwClampSendMsg_encryptPair_encode F desc a y z ga gb _ _ _ _ msgs]
  have hmod (s₀ t₀ s₁ t₁ : ℕ) :
      pvwEncryptPair F desc (crsOfExponents F desc a y z)
          { a := F.encode desc ga, b := F.encode desc gb } s₀ t₀ s₁ t₁ msgs =
        ctOf (s₀ : ZMod q) (t₀ : ZMod q) (s₁ : ZMod q) (t₁ : ZMod q) :=
    pvwEncryptPair_mod F desc (a • F.generator desc) (y • F.generator desc)
      (z • F.generator desc) ga gb s₀ t₀ s₁ t₁ msgs
  simp_rw [hmod, ZMod.natCast_zmod_val]
  rw [show (((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ε =
      (((2 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ((((2 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ε) by
    rw [← add_assoc, coe_div_two_pow_add]
    norm_num]
  exact closeTo_sampleExp_bind2 F desc κ
    (fun a₀ a₁ => (F.sampleExp κ desc).eval.bind fun s₁ =>
      (F.sampleExp κ desc).eval.bind fun t₁ =>
        f (ctOf a₀ a₁ (s₁ : ZMod q) (t₁ : ZMod q)))
    (fun a₀ a₁ => (PMF.uniformOfFintype (ZMod q)).bind fun s₁ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun t₁ =>
        g (ctOf a₀ a₁ s₁ t₁))
    fun a₀ a₁ =>
      closeTo_sampleExp_bind2 F desc κ (fun a₂ a₃ => f (ctOf a₀ a₁ a₂ a₃))
        (fun a₂ a₃ => g (ctOf a₀ a₁ a₂ a₃)) fun a₂ a₃ =>
          hfg _ (pvwClampSendMsg_encryptPair_encode F desc a y z ga gb _ _ _ _ msgs)

/-! ### Canonical state invariant, draw budget, and one-pass `Machine.closeTo_eval_run` bridge -/

section ProtocolCloseHelpers

private structure PVWCanonInv (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (st : PVWState) :
    Prop where
  hct : ∀ sm, st.senderCT = some sm →
    pvwClampSendMsg (F.toPrimeOrderGroupFamily.elemLenBound desc) sm = sm
  hrc : ∀ rc, st.recvChoice = some rc →
    rc.rand < F.order desc ∧
      ∃ A B : F.Carrier desc, rc.pk = { a := F.encode desc A, b := F.encode desc B }

private noncomputable def pvwSampleBudget (C : Finset (Fin 2)) (κ : ℕ) (st : PVWState) : ℝ≥0∞ :=
  ((((if (1 : Fin 2) ∉ C ∧ st.recvChoice.isNone then (1 : ℝ≥0) else 0) +
    (if (0 : Fin 2) ∉ C ∧ st.senderCT.isNone then 4 else 0)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞)

private abbrev PVWCanonCont {R β : Type} (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (κ : ℕ) (k₁ k₂ : R × PVWState → PMF β) : Prop :=
  ∀ a s, PVWCanonInv F desc s → CloseTo (k₁ (a, s)) (k₂ (a, s)) (pvwSampleBudget C κ s)

variable {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}

private theorem PVWCanonInv.sanitize {st : PVWState} (h : PVWCanonInv F desc st) :
    sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) st = st := by
  cases st with
  | mk sm ct rc ro =>
    simp only [sanitizePVWState, PVWState.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_⟩
    · cases ct with
      | none => rfl
      | some s => simp only [Option.map_some, h.hct s rfl]
    · cases rc with
      | none => rfl
      | some r =>
        obtain ⟨hlt, A, B, hpk⟩ := h.hrc r rfl
        have hcl : pvwClampRecvMsg (F.toPrimeOrderGroupFamily.elemLenBound desc) r.pk = r.pk :=
          hpk ▸ pvwClampRecvMsg_encode F.toPrimeOrderGroupFamily desc A B
        simp only [Option.map_some, Nat.mod_eq_of_lt hlt, hcl]

private theorem sanitize_senderCT_canon {st : PVWState} (hst : PVWCanonInv F desc st)
    (ct : PVWSendMsg) :
    sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
        { st with senderCT := some ct } =
      { st with senderCT := some (pvwClampSendMsg (F.toPrimeOrderGroupFamily.elemLenBound desc)
        ct) } := by
  have hcl := hst.sanitize
  cases st
  simp only [sanitizePVWState, PVWState.mk.injEq] at hcl ⊢
  obtain ⟨-, -, hrc, -⟩ := hcl
  exact ⟨trivial, rfl, hrc, trivial⟩

private theorem pvwCanon_with_recvChoice {st : PVWState} (hst : PVWCanonInv F desc st)
    (α y z : ZMod (F.order desc)) (b : Bool) (r : ZMod (F.order desc)) :
    PVWCanonInv F desc { st with recvChoice := some ⟨b, r.val, pvwChoosePK
      F.toPrimeOrderGroupFamily desc (crsOfExponents F.toPrimeOrderGroupFamily desc α y z)
      b r.val⟩ } :=
  ⟨hst.hct, fun _ heq => by
    cases heq
    refine ⟨r.val_lt, ?_⟩
    rw [pvwChoosePK_crsOfExponents]
    cases b <;> exact ⟨_, _, rfl⟩⟩

private theorem pvwSampleBudget_add_recvChoice {C : Finset (Fin 2)} {κ : ℕ}
    (h1 : (1 : Fin 2) ∉ C) {st : PVWState} (hrc : st.recvChoice = none) (rc : PVWRecvChoice) :
    (((1 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + pvwSampleBudget C κ { st with recvChoice := some rc } =
      pvwSampleBudget C κ st := by
  simp only [pvwSampleBudget, h1, hrc, Option.isNone_none, Option.isNone_some, Bool.false_eq_true,
    not_false_eq_true, and_self, and_false, ↓reduceIte, zero_add, coe_div_two_pow_add]

private theorem pvwSampleBudget_add_senderCT {C : Finset (Fin 2)} {κ : ℕ}
    (h0 : (0 : Fin 2) ∉ C) {st : PVWState} (hct : st.senderCT = none) (ct : PVWSendMsg) :
    (((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + pvwSampleBudget C κ { st with senderCT := some ct } =
      pvwSampleBudget C κ st := by
  simp only [pvwSampleBudget, h0, hct, Option.isNone_none, Option.isNone_some, Bool.false_eq_true,
    not_false_eq_true, and_self, and_false, ↓reduceIte, add_zero, coe_div_two_pow_add]
  congr 1
  rw [add_comm]

private theorem closeTo_det_step {C : Finset (Fin 2)} {κ : ℕ} {R β : Type} {r : R}
    {st st' : PVWState} (hst' : PVWCanonInv F desc st') {k₁ k₂ : R × PVWState → PMF β}
    (hk : PVWCanonCont F desc C κ k₁ k₂)
    {p : ProbComp (R × PVWState)}
    (hp : p.eval = PMF.pure (r, sanitizePVWState
      (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) st') := by uc_norm)
    (hb : pvwSampleBudget C κ st' = pvwSampleBudget C κ st := by rfl) :
    CloseTo ((Machine.closeEval (ProbOracleComp.sample p)).bind k₁)
      ((Machine.closeEval (pure (r, st'))).bind k₂) (pvwSampleBudget C κ st) := by
  simp only [Machine.closeEval_sample, Machine.closeEval_pure, hp, PMF.pure_bind, hst'.sanitize,
    ← hb]
  exact hk r st' hst'

private theorem exists_encode_of_deliverPK_ok {C : Finset (Fin 2)} {pk : PVWRecvMsg}
    {st : PVWState} (hst : PVWCanonInv F desc st)
    (hok : (if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
      else st.recvChoice.map (·.pk) == some pk) = true) :
    ∃ A B : F.Carrier desc, pk = { a := F.encode desc A, b := F.encode desc B } := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, ↓reduceIte] at hok
    exact exists_encode_of_isElem_recvMsg F desc hok
  · simp only [h1, ↓reduceIte, beq_iff_eq] at hok
    cases hrc : st.recvChoice with
    | none => simp only [hrc, Option.map_none, reduceCtorEq] at hok
    | some rc =>
      obtain ⟨_, A, B, hAB⟩ := hst.hrc rc hrc
      exact ⟨A, B, (Option.some.inj (by simpa [hrc] using hok)).symm.trans hAB⟩

private theorem pvwSampleEncPairSampled_eval_bind {α : Type} (Fp : PrimeOrderGroupFamily)
    (desc : Fp.Desc) (κ : ℕ) (crs : CRSTriple) (pk : PVWRecvMsg) (msgs : OTMessages Bool)
    (f : PVWSendMsg → PMF α) :
    ((Fp.sampleExp κ desc).eval.bind fun s₀ => (Fp.sampleExp κ desc).eval.bind fun t₀ =>
      (Fp.sampleExp κ desc).eval.bind fun s₁ => (Fp.sampleExp κ desc).eval.bind fun t₁ =>
        f (pvwEncryptPair Fp desc crs pk s₀ t₀ s₁ t₁ msgs)) =
      (pvwSampleEncPairSampled Fp desc κ crs pk msgs).eval.bind f := by
  simp only [pvwSampleEncPairSampled, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]

private theorem closeTo_fixedCRSS_inl {β : Type} (α y z : ZMod (F.order desc)) (κ : ℕ)
    (C : Finset (Fin 2)) (i : Fin 2) (x : OTInput Bool) (st : PVWState)
    (hst : PVWCanonInv F desc st)
    (hcrs : clampCRS (F.toPrimeOrderGroupFamily.elemLenBound desc)
      (crsOfExponents F.toPrimeOrderGroupFamily desc α y z) =
      crsOfExponents F.toPrimeOrderGroupFamily desc α y z)
    {k₁ k₂ : Option (OTOutput Bool) × PVWState → PMF β} (hk : PVWCanonCont F desc C κ k₁ k₂) :
    let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y z
    CloseTo ((Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle
        (.inl (i, x))).run st)).bind k₁)
      ((Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle
        (.inl (i, x))).run st)).bind k₂)
      (pvwSampleBudget C κ st) := by
  dsimp only [pvwFixedCRSMachineSampled, pvwStep, pvwFixedCRSMachine, StateT.run]
  rw [hst.sanitize]
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
  · exact closeTo_det_step hst hk
  · by_cases hi0 : i = 0 <;> simp only [hi0, ↓reduceIte]
    · cases x <;> cases st.senderMsgs
      case send.none =>
        exact closeTo_det_step (st' := { st with senderMsgs := some _ }) ⟨hst.hct, hst.hrc⟩ hk
      all_goals exact closeTo_det_step hst hk
    · cases x
      case choose b =>
        cases hrc : st.recvChoice
        case none =>
          let Fp := F.toPrimeOrderGroupFamily
          let crs := crsOfExponents Fp desc α y z
          let stR (r : ZMod (F.order desc)) : PVWState :=
            { st with recvChoice := some ⟨b, r.val, pvwChoosePK Fp desc crs b r.val⟩ }
          have hi1 : (1 : Fin 2) ∉ C :=
            (show i = 1 by fin_cases i <;> [exact (hi0 rfl).elim; rfl]) ▸ hi
          uc_norm [hcrs, bind_eval_pvwUnifExp]
          have hsan (r : ℕ) :
              sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
                  { st with recvChoice := some ⟨b, r % F.order desc,
                    pvwChoosePK F.toPrimeOrderGroupFamily desc
                      (crsOfExponents F.toPrimeOrderGroupFamily desc α y z) b
                      (r % F.order desc)⟩ } =
                stR (r : ZMod (F.order desc)) := by
            simpa only [stR, crs, Fp, ZMod.val_natCast] using
              (pvwCanon_with_recvChoice hst α y z b (r : ZMod (F.order desc))).sanitize
          simp_rw [hsan]
          rw [← pvwSampleBudget_add_recvChoice hi1 hrc ⟨b, 0, { a := [], b := [] }⟩]
          exact closeTo_sampleExp_bind Fp desc κ (fun r => k₁ (none, stR r))
            (fun r => k₂ (none, stR r))
            fun r => hk none (stR r) (pvwCanon_with_recvChoice hst α y z b r)
        case some => exact closeTo_det_step hst hk
      all_goals exact closeTo_det_step hst hk

private theorem closeTo_fixedCRSS_net {β : Type} (α y z : ZMod (F.order desc)) (κ : ℕ)
    (C : Finset (Fin 2)) (nq : PVWNetQ) (st : PVWState) (hst : PVWCanonInv F desc st)
    (hcrs : clampCRS (F.toPrimeOrderGroupFamily.elemLenBound desc)
      (crsOfExponents F.toPrimeOrderGroupFamily desc α y z) =
      crsOfExponents F.toPrimeOrderGroupFamily desc α y z)
    {k₁ k₂ : RoutedNetR (OTOutput Bool) PVWFullNetR × PVWState → PMF β}
    (hk : PVWCanonCont F desc C κ k₁ k₂) :
    let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y z
    CloseTo ((Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle
        (.inr (.inr (.inl nq)))).run st)).bind k₁)
      ((Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle
        (.inr (.inr (.inl nq)))).run st)).bind k₂)
      (pvwSampleBudget C κ st) := by
  dsimp only [pvwFixedCRSMachineSampled, pvwStep, pvwFixedCRSMachine, StateT.run]
  rw [hst.sanitize]
  cases nq with
  | readPK | readCT => exact closeTo_det_step hst hk
  | deliverPK pk =>
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
    · exact closeTo_det_step hst hk
    · cases hsm : st.senderMsgs <;> cases hct : st.senderCT
      case some.none msgs =>
        dsimp only
        by_cases hok : (if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
            else st.recvChoice.map (·.pk) == some pk) = true
        · simp only [hok, ↓reduceIte]
          rw [← hsm]
          obtain ⟨A, B, rfl⟩ := exists_encode_of_deliverPK_ok hst hok
          uc_norm [hcrs, pvwClampRecvMsg_encode F.toPrimeOrderGroupFamily desc A B,
            sanitize_senderCT_canon hst]
          rw [pvwSampleEncPairSampled_eval_bind (f := fun ct => k₁ (.inr (.inl .ack),
                { st with senderCT := some (pvwClampSendMsg
                  (F.toPrimeOrderGroupFamily.elemLenBound desc) ct) })),
            ← pvwSampleBudget_add_senderCT h0 hct ⟨⟨[], []⟩, ⟨[], []⟩⟩]
          exact closeTo_pvwSampleEncPairSampled F.toPrimeOrderGroupFamily desc κ
            ⟨α, y, z, rfl⟩ A B msgs
            (ε := pvwSampleBudget C κ { st with senderCT := some ⟨⟨[], []⟩, ⟨[], []⟩⟩ })
            (fun ct => k₁ (.inr (.inl .ack), { st with senderCT := some ct }))
            (fun ct => k₂ (.inr (.inl .ack), { st with senderCT := some ct }))
            fun ct hbd => hk _ { st with senderCT := some ct }
              ⟨fun _ hc => Option.some.inj hc ▸ hbd, hst.hrc⟩
        · simp only [hok, Bool.false_eq_true, ↓reduceIte]
          exact closeTo_det_step hst hk
      all_goals exact closeTo_det_step hst hk
  | deliverCT ct =>
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
    · exact closeTo_det_step hst hk
    · cases st.recvOut <;> cases hrc : st.recvChoice
      case none.some rc =>
        dsimp only
        split_ifs
        · rw [← hrc]
          exact closeTo_det_step (st' := { st with recvOut := some (.delivered _) })
            ⟨hst.hct, hst.hrc⟩ hk
        · exact closeTo_det_step hst hk
      all_goals exact closeTo_det_step hst hk
  | abort =>
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
    · exact closeTo_det_step hst hk
    · cases st.recvOut
      · exact closeTo_det_step (st' := { st with recvOut := some .aborted }) ⟨hst.hct, hst.hrc⟩ hk
      · exact closeTo_det_step hst hk

end ProtocolCloseHelpers

/-- On any canonical CRS `crsOfExponents`, `pvwFixedCRSMachineSampled` (`sampleExp` +
sanitization) and `pvwFixedCRSMachine` (`pvwUnifExp`) are statistically close in `CloseTo` for any
client program type `β`, with distance at most
`((if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ`
(`5 / 2 ^ κ`, `1 / 2 ^ κ`, `4 / 2 ^ κ`, `0` on `∅`, `{0}`, `{1}`, `{0, 1}`). -/
-- game-spelling: exempt[ennreal-in-signature] (Probability.CloseTo uses ℝ≥0∞; moved verbatim)
theorem closeTo_eval_run_pvwFixedCRSMachineSampled {β : Type}
    (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (α y z : ZMod (F.order desc))
    (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec β) :
    let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y z
    CloseTo ((pvwFixedCRSMachineSampled F desc crs κ C).run prog).eval
      ((pvwFixedCRSMachine F desc crs C).run prog).eval
      ((((if (1 : Fin 2) ∈ C then (0 : ℝ≥0) else 1) +
        (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  dsimp only
  let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y z
  have hcrs : clampCRS (F.toPrimeOrderGroupFamily.elemLenBound desc) crs = crs :=
    clampCRS_crsOfExponents F.toPrimeOrderGroupFamily desc α y z
  have hbud : pvwSampleBudget C κ {} =
      ((((if (1 : Fin 2) ∈ C then (0 : ℝ≥0) else 1) +
        (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
    by_cases h1 : (1 : Fin 2) ∈ C <;> by_cases h0 : (0 : Fin 2) ∈ C <;>
      simp [pvwSampleBudget, h1, h0]
  rw [← hbud]
  refine Machine.closeTo_eval_run (pvwFixedCRSMachineSampled F desc crs κ C)
    (pvwFixedCRSMachine F desc crs C) (fun s₁ s₂ => s₁ = s₂ ∧ PVWCanonInv F desc s₂)
    (pvwSampleBudget C κ) (pvwSampleBudget C κ {}) prog ?_ ?_
  · intro k₁ k₂ hk
    dsimp only [pvwFixedCRSMachineSampled, pvwFixedCRSMachine] at k₁ k₂ hk ⊢
    simpa only [ProbComp.eval_pure, PMF.pure_bind] using
      hk {} {} ⟨rfl, ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩⟩
  · intro q s₁ st k₁ k₂ ⟨hEq, hst⟩ hk
    dsimp only [pvwFixedCRSMachineSampled, pvwFixedCRSMachine] at s₁ st k₁ k₂ hEq hst hk
    subst s₁
    have hk' : PVWCanonCont F desc C κ k₁ k₂ := fun a s hs => hk a s s ⟨rfl, hs⟩
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq | ⟨i, ⟨⟩⟩ | ⟨⟩
    case inl => exact closeTo_fixedCRSS_inl α y z κ C i x st hst hcrs hk'
    case inr.inr.inl => exact closeTo_fixedCRSS_net α y z κ C nq st hst hcrs hk'
    all_goals
      simp only [pvwFixedCRSMachineSampled, pvwFixedCRSMachine, StateT.run, Machine.closeEval_pure,
        hcrs, hst.sanitize, PMF.pure_bind]
      exact hk' _ st hst

/-- Switching the fair-coin (`sampleExp`) sanitized protocol `pvwOTProtocol` to
`pvwOTProtocolIdeal` under `dummyAdversary` yields `CloseTo` distance at most
`(2 + (if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ`
for any client program type `α`. -/
-- game-spelling: exempt[ennreal-in-signature] (Probability.CloseTo uses ℝ≥0∞; moved verbatim)
theorem closeTo_eval_exec_pvwOTProtocol_ideal {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec α) :
    CloseTo ((corruptRouter C (pvwOTProtocol F d κ C)).run prog).eval
      ((corruptRouter C (pvwOTProtocolIdeal F d κ C)).run prog).eval
      (((2 + (if (1 : Fin 2) ∈ C then (0 : ℝ≥0) else 1) +
        (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  let Fp := F.toPrimeOrderGroupFamily
  rw [eval_exec_pvwOTProtocol_eq_fixedCRS, eval_exec_pvwOTProtocolIdeal_eq_fixedCRS,
    pvwRealCRS_eval]
  simp only [pvwCRS, pmf_norm]
  simp_rw [ddhCRS_eq_crsOfExponents F.toPrimeOrderGroupFamily (d κ)]
  rw [show (((2 + (if (1 : Fin 2) ∈ C then (0 : ℝ≥0) else 1) +
        (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) =
      (((2 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) +
        ((((if (1 : Fin 2) ∈ C then (0 : ℝ≥0) else 1) +
          (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) by
    rw [coe_div_two_pow_add, add_assoc]]
  exact closeTo_sampleExp_bind2 Fp (d κ) κ
    (fun a b => ((pvwFixedCRSMachineSampled F (d κ)
      (crsOfExponents Fp (d κ) a b (a * b)) κ C).run prog).eval)
    (fun a b => ((pvwFixedCRSMachine F (d κ)
      (crsOfExponents Fp (d κ) a b (a * b)) C).run prog).eval)
    fun a b => closeTo_eval_run_pvwFixedCRSMachineSampled F (d κ) a b (a * b) κ C prog

/-- Switching the fair-coin (`sampleExp`) sanitized protocol `pvwOTProtocol` to
`pvwOTProtocolIdeal` under `dummyAdversary` changes the output distribution by at most
`(2 + (if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ`
(`7 / 2 ^ κ`, `3 / 2 ^ κ`, `6 / 2 ^ κ`, `2 / 2 ^ κ` on `∅`, `{0}`, `{1}`, `{0, 1}`). -/
theorem advantage_pvwOTProtocol_ideal_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2)) (Z : PVWEnvironment) (κ : ℕ) (z : List Bool) :
    Game.advantage
      (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval ≤
      (2 + (if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ := by
  rw [exec_dummyAdversary, exec_dummyAdversary]
  exact Game.closeTo_iff_advantage_le.mp
    (closeTo_eval_exec_pvwOTProtocol_ideal F d κ C (Z κ z))

end Cslib.Crypto.Protocols.UC
