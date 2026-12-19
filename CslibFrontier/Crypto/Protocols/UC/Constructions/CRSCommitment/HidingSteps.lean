/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Binding
public import CslibFrontier.Languages.Probabilistic.Oracle.LazyDraw
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# CRS-Hybrid Dual-Mode DDH Commitment: Honest-Committer Step Kernels

Internal closed single-step PMF transition kernels and pre-sampling lemmas used by
`CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Security` for the honest-committer
(`0 ∉ C`) 6-hop DDH reduction (#5293, #8377), and shared with
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.HidingSteps` (which imports this
module publicly to reuse `simCommitPair`, `fixedCRSRead`, `fixedCRSStepWithPMF`, and
`fixedCRSStepWithPMF_presample_step`).

All declarations live under `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.CRSExecQ`: query type alias for the
  $\mathcal{F}_{\mathrm{crs}}$-hybrid commitment execution (sharing `CRSExecSpec`,
  `evalFcomSimProg`, and its pure/bind/backdoor laws with
  `CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Binding`).
* `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.simCommitPair`: simulator commitment ciphertext
  `{ c₁ := r₀ • g, c₂ := (r₀ * x) • g }` under trapdoor `x`.
* `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.fixedCRSStepWithPMF`,
  `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.fixedCRSRead`: closed single-step PMF kernel of
  `fixedCRSMachine` parameterized by the committer's exponent law and its exponent state reader.
* `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.simInitHonest`,
  `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.idealSimStepWithPMF`: honest-committer initial
  simulator state and closed single-step PMF kernel parameterized by the simulator's randomness law.

## Main results

* `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.closeEval_fixedCRSMachine_eq_stepWithPMF`,
  `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.fixedCRSStepWithPMF_presample_step`,
  `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.runWith_fixedCRSStepWithPMF_eq_bind`:
  step kernel identification, single-step pre-sampling, and full pre-sampling for `fixedCRSMachine`
  (Hop 3).
* `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.execIdeal_init_honest`,
  `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.closeEval_execIdeal_eq_idealSimStepWithPMF`,
  `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.runWith_idealSimStepWithPMF_eq_bind`:
  initialization, step kernel identification, and single-draw pre-sampling for the honest-committer
  ideal execution (Hop 5).
-/

public section

namespace Cslib.Crypto.Protocols.UC.CRSCommitmentInternal

open Probability
open Cslib.Crypto
open ProbOracleComp (presampleRelate runWith_presample presample_pure_step presample_draw_step)
open scoped ENNReal NNReal

/-- Environment query type for the $\mathcal{F}_{\mathrm{crs}}$-hybrid commitment execution. -/
abbrev CRSExecQ : Type :=
  Fin 2 × CommitmentInput ⊕ RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ

/-! ### Algebraic helpers -/

/-- Simulator commitment ciphertext `{ c₁ := r₀ • g, c₂ := (r₀ * x) • g }` encoded for an
equivocable CRS with trapdoor `x`. -/
@[expose] def simCommitPair (F : PrimeOrderGroupFamily) (desc : F.Desc) (xNat : ℕ)
    (r₀ : ZMod (F.order desc)) : CRSCommitMsg :=
  let wg := F.encode desc (F.generator desc)
  { c₁ := F.smul (desc, r₀.val, wg), c₂ := F.smul (desc, (r₀.val * xNat) % F.order desc, wg) }

/-- `simCommitPair` equals `dualModeCommit` on bit `false` under the equivocable CRS
`crsOfExponents F desc x s (x * s)`. -/
theorem simCommitPair_eq_dualModeCommit_false (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s r₀ : ZMod (F.order desc)) :
    simCommitPair F desc x.val r₀ =
      dualModeCommit F desc (crsOfExponents F desc x s (x * s)) false r₀.val := by
  rw [dualModeCommit_crsOfExponents]
  simp only [simCommitPair, Bool.false_eq_true, ↓reduceIte, F.smul_encode, ZMod.natCast_mod,
    Nat.cast_mul, ZMod.natCast_zmod_val]

/-! ### Parameterized fixed-CRS handler and pre-sampling (Hop 3) -/

/-- Closed single-step PMF transition kernel of `fixedCRSMachine` parameterized by the
honest committer's exponent distribution `dR`. -/
@[expose] noncomputable def fixedCRSStepWithPMF (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc))) :
    (q : CRSExecQ) →
      StateT (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) PMF (CRSExecSpec q)
  | .inl (i, x) => fun st =>
    if i ∈ C then PMF.pure (none, st)
    else if i = 0 then
      match x, st.1 with
      | .commit b, .idle =>
        let B := F.elemLenBound desc
        dR.map fun r =>
          (none, (.committed (dualModeCommit F desc (clampCRS B crs) b r.val)
            { bit := b, rand := r.val }, st.2))
      | .openCom, .committed c o => PMF.pure (none, (.opened c o, st.2))
      | _, _ => PMF.pure (none, st)
    else
      match x, st.2 with
      | .query, .committed _ => PMF.pure (some .receipt, st)
      | .query, .opened b => PMF.pure (some (.opened b), st)
      | _, _ => PMF.pure (none, st)
  | .inr (.inl _) => fun st => PMF.pure (.inl none, st)
  | .inr (.inr (.inl nq)) => fun st =>
    let B := F.elemLenBound desc
    let qOrd := F.order desc
    let cCRS := clampCRS B crs
    match nq with
    | .readCommit =>
      let resp := match st.1 with
        | .idle => none
        | .committed c _ | .opened c _ =>
          some { c₁ := clampWord B c.c₁, c₂ := clampWord B c.c₂ }
      PMF.pure (.inr (.inl (.commitMsg resp)), st)
    | .readOpen =>
      let resp := match st.1 with
        | .opened _ o => some { bit := o.bit, rand := o.rand % qOrd }
        | _ => none
      PMF.pure (.inr (.inl (.openMsg resp)), st)
    | .deliverCommit c =>
      let nextR :=
        if (1 : Fin 2) ∈ C then st.2
        else match st.2 with
          | .waiting =>
            let allow := if (0 : Fin 2) ∈ C then true else match st.1 with
              | .committed c₀ _ | .opened c₀ _ => decide (c = c₀)
              | .idle => false
            if allow then .committed c else st.2
          | _ => st.2
      PMF.pure (.inr (.inl .ack), (st.1, nextR))
    | .deliverOpen o =>
      let nextR :=
        if (1 : Fin 2) ∈ C then st.2
        else match st.2 with
          | .committed c =>
            let allow := if (0 : Fin 2) ∈ C then true else match st.1 with
              | .opened _ o₀ => decide (o = o₀)
              | _ => false
            if allow && dualModeVerify F desc cCRS c o then .opened o.bit else st.2
          | _ => st.2
      PMF.pure (.inr (.inl .ack), (st.1, nextR))
  | .inr (.inr (.inr (.inl (i, ())))) => fun st =>
    if i ∈ C then PMF.pure (.inr (.inr (.inl (some (clampCRS (F.elemLenBound desc) crs)))), st)
    else PMF.pure (.inr (.inr (.inl none)), st)
  | .inr (.inr (.inr (.inr ()))) => fun st =>
    PMF.pure (.inr (.inr (.inr (clampCRS (F.elemLenBound desc) crs))), st)

/-- Closing `fixedCRSMachine.handle` equals `fixedCRSStepWithPMF` driven by `F.sampleExp`. -/
theorem closeEval_fixedCRSMachine_eq_stepWithPMF (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (crs : CRSTriple) (κ : ℕ) (C : Finset (Fin 2)) (q : CRSExecQ)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) :
    Machine.closeEval (((fixedCRSMachine F desc crs κ C).handle q).run st) =
      fixedCRSStepWithPMF F desc crs C
        ((F.sampleExp κ desc).eval.map (Nat.cast : ℕ → ZMod (F.order desc))) q st := by
  rcases st with ⟨stC, stR⟩
  rcases q with ⟨i, x⟩ | ⟨_ | ⟨nq | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩⟩ <;>
    dsimp only [fixedCRSMachine, fixedCRSMachineWith, fixedCRSStepWithPMF, StateT.run]
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, Machine.closeEval_pure]
    by_cases h0 : i = 0 <;> simp only [h0, ↓reduceIte]
    · cases x <;> cases stC <;> simp only [Machine.closeEval_pure]
      uc_norm [ZMod.val_natCast, ← PMF.bind_pure_comp]
    · cases x <;> cases stR <;> exact Machine.closeEval_pure _
  · exact Machine.closeEval_pure _
  · cases nq with
    | readCommit | readOpen => cases stC <;> exact Machine.closeEval_pure _
    | deliverCommit c =>
      by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte, Machine.closeEval_pure]
      cases stR <;> try exact Machine.closeEval_pure _
      by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte, Machine.closeEval_pure]
      cases stC <;> simp only [Bool.false_eq_true, decide_eq_true_eq, ↓reduceIte] <;>
        (try split_ifs) <;> exact Machine.closeEval_pure _
    | deliverOpen o =>
      by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte, Machine.closeEval_pure]
      cases stR <;> try exact Machine.closeEval_pure _
      by_cases h0 : (0 : Fin 2) ∈ C <;>
        simp only [h0, decide_true, decide_false, Bool.true_or, Bool.false_or, Bool.true_and,
          ↓reduceIte]
      · split_ifs <;> exact Machine.closeEval_pure _
      · cases stC <;> simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;>
          (try split_ifs) <;> exact Machine.closeEval_pure _
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, Machine.closeEval_pure]
  · exact Machine.closeEval_pure _

/-- State-recovery reader for `fixedCRSStepWithPMF`, extracting the committer's drawn exponent
once committed or opened. -/
@[expose] noncomputable def fixedCRSRead (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) :
    Option (ZMod (F.order desc)) :=
  match st.1 with
  | .idle => none | .committed _ o | .opened _ o => some (o.rand : ZMod (F.order desc))

/-- Single-step pre-sampling commutation for `fixedCRSStepWithPMF`. -/
theorem fixedCRSStepWithPMF_presample_step (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc))) (q : CRSExecQ)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) :
    (fixedCRSStepWithPMF F desc crs C dR q st).bind
        (fun p => (presampleRelate dR (fixedCRSRead F desc) p.2).map (p.1, ·)) =
      (presampleRelate dR (fixedCRSRead F desc) st).bind fun p =>
        (fixedCRSStepWithPMF F desc crs C (PMF.pure p.2) q p.1).map fun x =>
          (x.1, (x.2, p.2)) := by
  rcases st with ⟨stC, stR⟩
  rcases q with ⟨i, x⟩ | ⟨_ | ⟨nq | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩⟩ <;> dsimp only [fixedCRSStepWithPMF]
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · exact presample_pure_step rfl fun _ => by simp only [PMF.pure_map]
    · by_cases h0 : i = 0 <;> simp only [h0, ↓reduceIte]
      · cases x <;> cases stC
        · exact presample_draw_step (read := fixedCRSRead F desc) (s := (.idle, stR)) rfl
            (fun _ => by simp only [fixedCRSRead, ZMod.natCast_zmod_val])
            (fun _ => by simp only [PMF.pure_map])
        all_goals exact presample_pure_step rfl fun _ => by simp only [PMF.pure_map]
      · cases x <;> cases stR <;> exact presample_pure_step rfl fun _ => by simp only [PMF.pure_map]
  · exact presample_pure_step rfl fun _ => by simp only [PMF.pure_map]
  · cases nq <;> exact presample_pure_step rfl fun _ => by simp only [PMF.pure_map]
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] <;>
      exact presample_pure_step rfl fun _ => by simp only [PMF.pure_map]
  · exact presample_pure_step rfl fun _ => by simp only [PMF.pure_map]

/-- Pre-sampling lemma for Hop 3: running `fixedCRSStepWithPMF` with exponent distribution `dR`
equals drawing `r ~ dR` upfront and running with `PMF.pure r`. -/
theorem runWith_fixedCRSStepWithPMF_eq_bind (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc)))
    (prog : ProbOracleComp CRSExecSpec Bool) :
    (ProbOracleComp.runWith (fixedCRSStepWithPMF F desc crs C dR) prog
        ((.idle, .waiting) : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)).map
        Prod.fst =
      dR.bind fun r =>
        (ProbOracleComp.runWith (fixedCRSStepWithPMF F desc crs C (PMF.pure r)) prog
          ((.idle, .waiting) : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)).map
          Prod.fst :=
  runWith_presample (fixedCRSStepWithPMF F desc crs C) dR (fixedCRSRead F desc)
    (.idle, .waiting) rfl (fixedCRSStepWithPMF_presample_step F desc crs C dR) prog

/-! ### Parameterized honest-committer ideal handler and pre-sampling (Hop 5) -/

/-- Initial simulator state in the honest-committer branch (`0 ∉ C`) for trapdoor exponents
`(x, s)`. -/
@[expose] def simInitHonest (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s : ZMod (F.order desc)) : CRSSimState :=
  let crs := crsOfExponents F desc x s (x * s)
  { x := x.val, s := s.val, wh := crs.h, wu := crs.u, wv := crs.v, wDelta := [] }

/-- Initial state distribution of the ideal execution when `0 ∉ C`. -/
theorem execIdeal_init_honest (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) :
    (execMachine fcom.toProtocol (crsCommitSim F d) κ C).init.eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          PMF.pure (simInitHonest F (d κ) (x : ZMod (F.order (d κ))) (s : ZMod (F.order (d κ))),
            (ValComState.idle : CommitmentState)) := by
  change ProbComp.eval (do
    let _ ← pure (ValComState.idle : CommitmentState)
    let sA ← (crsCommitSim F d κ C).init
    pure (sA, (ValComState.idle : CommitmentState))) = _
  simp only [crsCommitSim, crsCommitSimWith, h0, ↓reduceIte, simInitHonest, crsOfExponents,
    F.smul_encode, ZMod.val_natCast, ZMod.natCast_mod, Nat.cast_mul, pmf_norm]

/-- Closed single-step PMF transition kernel of the ideal execution when `0 ∉ C`, parameterized by
the simulator's commitment randomness distribution `dR`. -/
@[expose] noncomputable def idealSimStepWithPMF (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc))) :
    (q : CRSExecQ) → StateT (CRSSimState × CommitmentState) PMF (CRSExecSpec q)
  | .inl (i, x) => fun (stRaw, fSt) =>
    if i ∈ C then PMF.pure (none, (stRaw, fSt))
    else (fcom.onInput i x fSt).eval.map fun p => (p.1, (stRaw, p.2))
  | .inr (.inl _) => fun (stRaw, fSt) =>
    let B := F.elemLenBound desc; let qOrd := F.order desc
    let st := sanitizeSimState B qOrd stRaw
    PMF.pure (.inl none, (sanitizeSimState B qOrd st, fSt))
  | .inr (.inr (.inr (.inl (i, ())))) => fun (stRaw, fSt) =>
    let B := F.elemLenBound desc; let qOrd := F.order desc
    let st := sanitizeSimState B qOrd stRaw
    let crs : CRSTriple := { h := st.wh, u := st.wu, v := st.wv }
    if i ∈ C then PMF.pure (.inr (.inr (.inl (some crs))), (sanitizeSimState B qOrd st, fSt))
    else PMF.pure (.inr (.inr (.inl none)), (sanitizeSimState B qOrd st, fSt))
  | .inr (.inr (.inr (.inr ()))) => fun (stRaw, fSt) =>
    let B := F.elemLenBound desc; let qOrd := F.order desc
    let st := sanitizeSimState B qOrd stRaw
    let crs : CRSTriple := { h := st.wh, u := st.wu, v := st.wv }
    PMF.pure (.inr (.inr (.inr crs)), (sanitizeSimState B qOrd st, fSt))
  | .inr (.inr (.inl nq)) => fun (stRaw, fSt) =>
    let B := F.elemLenBound desc; let qOrd := F.order desc
    let st := sanitizeSimState B qOrd stRaw
    match nq with
    | .readCommit =>
      match st.simCommit with
      | some sc =>
        PMF.pure (.inr (.inl (.commitMsg (some sc.msg))), (sanitizeSimState B qOrd st, fSt))
      | none =>
        match fSt with
        | .idle => PMF.pure (.inr (.inl (.commitMsg none)), (sanitizeSimState B qOrd st, fSt))
        | .active _ _ =>
          dR.map fun r₀ =>
            let msg := simCommitPair F desc st.x r₀
            (.inr (.inl (.commitMsg (some msg))),
              (sanitizeSimState B qOrd { st with simCommit := some { msg := msg, rand := r₀.val } },
                fSt))
    | .readOpen =>
      match fSt with
      | .active b ph =>
        if ph.opened then
          match st.simCommit with
          | some sc =>
            let rOpen := if b then (sc.rand + qOrd - st.s) % qOrd else sc.rand
            PMF.pure (.inr (.inl (.openMsg (some { bit := b, rand := rOpen }))),
              (sanitizeSimState B qOrd st, fSt))
          | none =>
            dR.map fun r₀ =>
              let msg := simCommitPair F desc st.x r₀
              let rOpen := if b then (r₀.val + qOrd - st.s) % qOrd else r₀.val
              (.inr (.inl (.openMsg (some { bit := b, rand := rOpen }))),
                (sanitizeSimState B qOrd
                  { st with simCommit := some { msg := msg, rand := r₀.val } }, fSt))
        else PMF.pure (.inr (.inl (.openMsg none)), (sanitizeSimState B qOrd st, fSt))
      | .idle => PMF.pure (.inr (.inl (.openMsg none)), (sanitizeSimState B qOrd st, fSt))
    | .deliverCommit c =>
      if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), (sanitizeSimState B qOrd st, fSt))
      else match st.recState with
        | .waiting =>
          match st.simCommit with
          | some sc =>
            if c = sc.msg then
              PMF.pure (.inr (.inl .ack),
                (sanitizeSimState B qOrd { st with recState := .committed none },
                  fSt.applyDeliverCommit))
            else PMF.pure (.inr (.inl .ack), (sanitizeSimState B qOrd st, fSt))
          | none =>
            match fSt with
            | .active b ph =>
              dR.map fun r₀ =>
                let msg := simCommitPair F desc st.x r₀
                let st₁ := { st with simCommit := some { msg := msg, rand := r₀.val } }
                if c = msg then
                  (.inr (.inl .ack),
                    (sanitizeSimState B qOrd { st₁ with recState := .committed none },
                      .active b { ph with recDelivered := true }))
                else (.inr (.inl .ack), (sanitizeSimState B qOrd st₁, .active b ph))
            | .idle => PMF.pure (.inr (.inl .ack), (sanitizeSimState B qOrd st, fSt))
        | _ => PMF.pure (.inr (.inl .ack), (sanitizeSimState B qOrd st, fSt))
    | .deliverOpen o =>
      let next : CRSSimRec × CommitmentState :=
        if (1 : Fin 2) ∈ C then (st.recState, fSt)
        else match st.recState, st.simCommit, fSt with
          | .committed _, some sc, .active b' ph =>
            if ph.opened then
              let rOpen := if b' then (sc.rand + qOrd - st.s) % qOrd else sc.rand
              if o = { bit := b', rand := rOpen } then
                let fSt' := if ph.recDelivered then .active b' { ph with openDelivered := true }
                  else .active b' ph
                (.opened, fSt')
              else (st.recState, fSt)
            else (st.recState, fSt)
          | _, _, _ => (st.recState, fSt)
      PMF.pure (.inr (.inl .ack), (sanitizeSimState B qOrd { st with recState := next.1 }, next.2))

@[local crs_commit_simps]
private theorem evalFcomSimProg_bind_sample {α β : Type} (C : Finset (Fin 2))
    (sp : ProbComp α) (fSt : CommitmentState)
    (k : α → ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput))) β) :
    evalFcomSimProg C (ProbOracleComp.sample sp >>= k) fSt =
      sp.eval.bind fun a => evalFcomSimProg C (k a) fSt :=
  Machine.closeEval_runFrom_liftRightProgram_sample_bind _
    (corruptRouter C (fcom.toProtocol 0 C)) sp k fSt

/-- Closing the ideal execution handler when `0 ∉ C` equals `idealSimStepWithPMF` driven by
`F.sampleExp`. -/
theorem closeEval_execIdeal_eq_idealSimStepWithPMF (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (q : CRSExecQ)
    (stPair : CRSSimState × CommitmentState) :
    Machine.closeEval
        (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run stPair) =
      idealSimStepWithPMF F (d κ) C
        ((F.sampleExp κ (d κ)).eval.map (Nat.cast : ℕ → ZMod (F.order (d κ)))) q stPair := by
  rcases stPair with ⟨stRaw, fSt⟩
  let st := sanitizeSimState (F.elemLenBound (d κ)) (F.order (d κ)) stRaw
  rcases q with ⟨i, x⟩ | qAdv
  · by_cases hi : i ∈ C <;> simp only [idealSimStepWithPMF, hi, ↓reduceIte]
    · exact closeEval_execMachine_ideal_inl_of_mem fcom (crsCommitSim F d) κ hi x (stRaw, fSt)
    · exact closeEval_execMachine_ideal_inl_of_notMem fcom (crsCommitSim F d) κ hi x (stRaw, fSt)
  · refine (closeEval_crsCommitIdeal_inr F d κ C qAdv stRaw fSt).trans ?_
    change (evalFcomSimProg C (((crsCommitSim F d κ C).handle qAdv).run stRaw) fSt).map
      (fun ((reply, simState), idealState) => (reply, (simState, idealState))) = _
    rcases qAdv with _ | ⟨nq | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩ <;>
      simp only [crsCommitSim, crsCommitSimWith, StateT.run, idealSimStepWithPMF,
        crs_commit_simps, PMF.pure_map]
    · cases nq with
      | readCommit =>
        simp only [h0, ↓reduceIte]
        cases st.simCommit <;> simp only [crs_commit_simps, PMF.pure_map]
        cases fSt
        · simp only [crs_commit_simps, ValComState.backdoorView, PMF.pure_map]
        · simp only [crs_commit_simps, ValComState.backdoorView_active,
            ← PMF.bind_pure_comp, pmf_norm, simCommitPair, ZMod.val_natCast,
            F.smul_encode, ZMod.natCast_mod, Nat.cast_mul]
      | readOpen =>
        simp only [h0, ↓reduceIte, crs_commit_simps]
        cases fSt <;> simp only [ValComState.backdoorView, crs_commit_simps, PMF.pure_map]
        rename_i _ ph
        cases ph.opened <;>
          simp only [Bool.false_eq_true, ↓reduceIte, crs_commit_simps, PMF.pure_map]
        cases st.simCommit <;> simp only [crs_commit_simps, PMF.pure_map]
        simp only [crs_commit_simps, ← PMF.bind_pure_comp, simCommitPair, ZMod.val_natCast,
          pmf_norm]
      | deliverCommit c =>
        by_cases h1 : (1 : Fin 2) ∈ C <;>
          simp only [h1, h0, ↓reduceIte, crs_commit_simps, PMF.pure_map]
        cases st.recState <;> simp only [crs_commit_simps, PMF.pure_map]
        cases st.simCommit with
        | some sc =>
          by_cases hcc : c = sc.msg <;> simp only [hcc, ↓reduceIte, crs_commit_simps, PMF.pure_map]
        | none =>
          cases fSt
          · simp only [crs_commit_simps, ValComState.backdoorView, PMF.pure_map]
          · simp only [crs_commit_simps, ValComState.backdoorView_active,
              ← PMF.bind_pure_comp, pmf_norm]
            refine congrArg _ (funext fun r₀ => ?_)
            simp only [simCommitPair, ZMod.val_natCast]
            split_ifs <;> simp only [crs_commit_simps, pmf_norm]
      | deliverOpen o =>
        by_cases h1 : (1 : Fin 2) ∈ C <;>
          simp only [h1, h0, ↓reduceIte, crs_commit_simps, PMF.pure_map]
        cases hrec : (sanitizeSimState (F.elemLenBound (d κ)) (F.order (d κ)) stRaw).recState
        case committed _ =>
          cases hsc : (sanitizeSimState (F.elemLenBound (d κ)) (F.order (d κ)) stRaw).simCommit
          · simp only [crs_commit_simps, PMF.pure_map, ← hrec, ← hsc]
          · cases fSt with
            | idle =>
              simp only [crs_commit_simps, ValComState.backdoorView, PMF.pure_map, ← hrec, ← hsc]
            | active b' ph =>
              simp only [crs_commit_simps, ValComState.backdoorView_active, ← hrec, ← hsc]
              cases hop : ph.opened
              · simp only [Bool.false_eq_true, ↓reduceIte, crs_commit_simps, PMF.pure_map]
              · simp only [↓reduceIte]
                cases hrd : ph.recDelivered <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
                  split_ifs <;>
                  simp only [crs_commit_simps, hop, hrd, Bool.true_and, Bool.false_eq_true,
                    ↓reduceIte, PMF.pure_map]
        all_goals simp only [crs_commit_simps, PMF.pure_map, ← hrec]
    · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, crs_commit_simps, PMF.pure_map]

private noncomputable def idealSimRead (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (p : CRSSimState × CommitmentState) : Option (ZMod (F.order desc)) :=
  (sanitizeSimState (F.elemLenBound desc) (F.order desc) p.1).simCommit.map
    fun sc => (sc.rand : ZMod (F.order desc))

private theorem idealSimRead_sanitize_of_eq {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {s stRaw : CRSSimState} {fSt f' : CommitmentState}
    (hs : s.simCommit = (sanitizeSimState (F.elemLenBound desc) (F.order desc) stRaw).simCommit) :
    idealSimRead F desc (sanitizeSimState (F.elemLenBound desc) (F.order desc) s, f') =
      idealSimRead F desc (stRaw, fSt) := by
  have h : (sanitizeSimState (F.elemLenBound desc) (F.order desc) s).simCommit =
      (sanitizeSimState (F.elemLenBound desc) (F.order desc) stRaw).simCommit := by
    have hid := congrArg CRSSimState.simCommit
      (sanitizeSimState_idem (F.elemLenBound desc) (F.order desc) stRaw)
    simpa only [sanitizeSimState, hs] using hid
  simp only [idealSimRead, sanitizeSimState_idem, h]

private theorem idealSimRead_draw (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (stRaw : CRSSimState) (r₀ : ZMod (F.order desc)) (msg : CRSCommitMsg) (rS : CRSSimRec)
    (f' : CommitmentState) :
    idealSimRead F desc
      (sanitizeSimState (F.elemLenBound desc) (F.order desc)
        { sanitizeSimState (F.elemLenBound desc) (F.order desc) stRaw with
            simCommit := some { msg := msg, rand := r₀.val }, recState := rS }, f') = some r₀ := by
  simp only [idealSimRead, sanitizeSimState, Option.map_some,
    Nat.mod_eq_of_lt r₀.val_lt, ZMod.natCast_zmod_val]

/-- Pre-sampling lemma for Hop 5: running `idealSimStepWithPMF` with randomness distribution `dR`
equals drawing `r₀ ~ dR` upfront and running with `PMF.pure r₀`. -/
theorem runWith_idealSimStepWithPMF_eq_bind (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc))) (st₀ : CRSSimState)
    (fSt₀ : CommitmentState)
    (h₀ : (sanitizeSimState (F.elemLenBound desc) (F.order desc) st₀).simCommit = none)
    (prog : ProbOracleComp CRSExecSpec Bool) :
    (ProbOracleComp.runWith (idealSimStepWithPMF F desc C dR) prog (st₀, fSt₀)).map Prod.fst =
      dR.bind fun r₀ =>
        (ProbOracleComp.runWith (idealSimStepWithPMF F desc C (PMF.pure r₀)) prog
          (st₀, fSt₀)).map Prod.fst := by
  refine runWith_presample (idealSimStepWithPMF F desc C) dR (idealSimRead F desc)
    (st₀, fSt₀) (by simp only [idealSimRead, h₀, Option.map_none]) ?_ prog
  intro q ⟨stRaw, fSt⟩
  have hSelf := fun {s : CRSSimState} {f' : CommitmentState} (hs) =>
    idealSimRead_sanitize_of_eq (F := F) (desc := desc) (s := s) (stRaw := stRaw)
      (fSt := fSt) (f' := f') hs
  rcases q with ⟨i, x⟩ | ⟨_ | ⟨nq | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩⟩ <;> dsimp only [idealSimStepWithPMF]
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · exact presample_pure_step (read := idealSimRead F desc) rfl fun _ => by
        simp only [PMF.pure_map]
    · cases hsc : (sanitizeSimState (F.elemLenBound desc) (F.order desc) stRaw).simCommit <;>
        simp only [presampleRelate, idealSimRead, hsc, Option.map_none, Option.map_some,
          ← PMF.bind_pure_comp, pmf_norm]
      exact PMF.bind_comm _ _ _
  · exact presample_pure_step (hSelf rfl) fun _ => by simp only [PMF.pure_map]
  · cases nq with
    | readCommit =>
      cases hsc : (sanitizeSimState (F.elemLenBound desc) (F.order desc) stRaw).simCommit
      · cases fSt
        · exact presample_pure_step (hSelf rfl) fun _ => by simp only [hsc, PMF.pure_map]
        · exact presample_draw_step (by simp only [idealSimRead, hsc, Option.map_none])
            (fun r₀ => idealSimRead_draw F desc stRaw r₀ _ _ _)
            fun _ => by simp only [hsc, PMF.pure_map]
      · exact presample_pure_step (hSelf rfl) fun _ => by simp only [hsc, PMF.pure_map]
    | readOpen =>
      cases fSt with
      | idle => exact presample_pure_step (hSelf rfl) fun _ => by simp only [PMF.pure_map]
      | active _ ph =>
        cases hop : ph.opened <;> simp only [hop, Bool.false_eq_true, ↓reduceIte]
        · exact presample_pure_step (hSelf rfl) fun _ => by
            simp only [hop, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
        · cases hsc : (sanitizeSimState (F.elemLenBound desc) (F.order desc) stRaw).simCommit
          · exact presample_draw_step (by simp only [idealSimRead, hsc, Option.map_none])
              (fun r₀ => idealSimRead_draw F desc stRaw r₀ _ _ _)
              fun _ => by simp only [hop, hsc, ↓reduceIte, PMF.pure_map]
          · exact presample_pure_step (hSelf rfl) fun _ => by
              simp only [hop, hsc, ↓reduceIte, PMF.pure_map]
    | deliverCommit c =>
      by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
      · exact presample_pure_step (hSelf rfl) fun _ => by simp only [PMF.pure_map]
      · cases hrec : (sanitizeSimState (F.elemLenBound desc) (F.order desc) stRaw).recState
        case waiting =>
          cases hsc : (sanitizeSimState (F.elemLenBound desc) (F.order desc) stRaw).simCommit
          · cases fSt
            · exact presample_pure_step (hSelf rfl) fun _ => by simp only [hrec, hsc, PMF.pure_map]
            · exact presample_draw_step (by simp only [idealSimRead, hsc, Option.map_none])
                (fun r₀ => by split_ifs <;> exact idealSimRead_draw F desc stRaw r₀ _ _ _)
                fun _ => by simp only [hrec, hsc, PMF.pure_map]
          · rename_i sc
            by_cases hcc : c = sc.msg <;> simp only [hcc, ↓reduceIte] <;>
              exact presample_pure_step (hSelf (by first | rfl | exact hsc.symm)) fun _ => by
                simp only [hrec, hsc, hcc, ↓reduceIte, PMF.pure_map]
        all_goals exact presample_pure_step (hSelf rfl) fun _ => by simp only [hrec, PMF.pure_map]
    | deliverOpen _ => exact presample_pure_step (hSelf rfl) fun _ => by simp only [PMF.pure_map]
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] <;>
      exact presample_pure_step (hSelf rfl) fun _ => by simp only [PMF.pure_map]
  · exact presample_pure_step (hSelf rfl) fun _ => by simp only [PMF.pure_map]

end Cslib.Crypto.Protocols.UC.CRSCommitmentInternal
