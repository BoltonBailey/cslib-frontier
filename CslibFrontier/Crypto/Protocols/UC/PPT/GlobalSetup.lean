/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Crypto.Protocols.UC.PPT.Execution
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT closure for UC with global setup

Library infrastructure toward #6043 (no cited result): defines uniform strict-PPT predicates in
this library's word model for global-setup UC participants (`GlobalSetup`, `GlobalProtocol`,
`GlobalAdversary`, `GlobalHybridProtocol`, and `GlobalEnvironment`) over an arbitrary shared setup
interface `iG : WordInterface GSpec`, and proves strict-PPT and reply-bound closure for the
shared-port wiring wrappers (`shareRight`, `passRight`, `gLiftAdversary`, `gHybridWrap`), the
global-setup dummy adversary (`gDummyAdversary`), adversary and hybrid absorption
(`gAbsorbAdversary`, `gAbsorbHybrid`), and full global-setup execution (`GlobalExec`).

Because `gExec_eq_gExec_dummy` and `gExec_dummyAdversary` reduce `GlobalExec G π A C Z` to a
closed run of `G κ` against `shareRight (routeCorrupt C (π κ C))` linked with
`gAbsorbAdversary C A Z`, `isPPT_globalExec` and `isPPT_globalExec_of_reachable` require no
`Machine.comp` certificate, call budget, or request-length bound.

As in `CslibFrontier.Crypto.Protocols.UC.PPT.Execution`, efficient corruption routing in
`GlobalEnvironment.IsPPT.gAbsorbHybrid`, `GlobalEnvironment.IsPPT.gAbsorbHybrid_of_reachable`,
`isPPT_globalExec`, and `isPPT_globalExec_of_reachable` takes the polynomial-time party-index
extraction hypothesis `ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1) encBits
(encFinite (Fin n))`, discharged automatically for `WordPort.party` by
`WordPort.computable_partyIndex`. No implication is claimed between strict-PPT certificates here
and the call-budget predicates (`PolyBounded`) of `CslibFrontier.Crypto.Protocols.UC.GlobalSetup`,
nor to the ITM GUC/EUC model of [CanettiDPW2007] (ePrint 2006/432, §2.2.2–§2.2.3, pp. 15–18).

## Main definitions

* `Cslib.Crypto.Protocols.UC.GlobalSetup.IsPPT`,
  `Cslib.Crypto.Protocols.UC.GlobalProtocol.IsPPT`,
  `Cslib.Crypto.Protocols.UC.GlobalAdversary.IsPPT`,
  `Cslib.Crypto.Protocols.UC.GlobalHybridProtocol.IsPPT`,
  `Cslib.Crypto.Protocols.UC.GlobalEnvironment.IsPPT`: strict-PPT predicates in this library's word
  model for global-setup UC participants over an arbitrary `WordInterface GSpec`.

## Main results

* `Cslib.Crypto.Protocols.UC.GlobalAdversary.isPPT_gDummyAdversary` and
  `Cslib.Crypto.Protocols.UC.Machine.isReplyBounded_gDummyAdversary`: strict-PPT and reply-bound
  certificates for `gDummyAdversary`.
* `Cslib.Crypto.Protocols.UC.Machine.IsPPTFamily.shareRight`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.shareRight`,
  `Cslib.Crypto.Protocols.UC.Machine.IsPPTFamily.passRight`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.passRight`: strict-PPT and reply-bound
  preservation for shared-port pass-through wrappers.
* `Cslib.Crypto.Protocols.UC.GlobalAdversary.IsPPT.gLiftAdversary`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.gLiftAdversary`,
  `Cslib.Crypto.Protocols.UC.GlobalHybridProtocol.IsPPT.gHybridWrap`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.gHybridWrap`: strict-PPT and reply-bound
  preservation for `gLiftAdversary` and `gHybridWrap`.
* `Cslib.Crypto.Protocols.UC.GlobalEnvironment.IsPPT.gAbsorbAdversary_of_reachable`,
  `Cslib.Crypto.Protocols.UC.GlobalEnvironment.IsPPT.gAbsorbAdversary`,
  `Cslib.Crypto.Protocols.UC.GlobalEnvironment.IsPPT.gAbsorbHybrid_of_reachable`,
  `Cslib.Crypto.Protocols.UC.GlobalEnvironment.IsPPT.gAbsorbHybrid`: absorbing a strict-PPT global
  adversary or global hybrid protocol into a strict-PPT global environment preserves
  `GlobalEnvironment.IsPPT`.
* `Cslib.Crypto.Protocols.UC.isPPT_globalExec_of_reachable` and
  `Cslib.Crypto.Protocols.UC.isPPT_globalExec`: global-setup UC execution `GlobalExec` of a
  strict-PPT global setup, protocol, adversary, and environment is `IsPPT encBool`.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (full version ePrint 2006/432, October 3, 2007, §2.2.2–§2.2.3,
  pp. 15–18, Definitions 1–2; published TCC 2007 LNCS 4392 pagination not inspected): motivation
  and model context only for global-setup UC execution. All constructions and results here are
  original library infrastructure for this word model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Probability Turing.MultiTapeTM

/-! ### Strict-PPT predicates for global-setup UC participants -/

/-- Library construction (no cited definition): a global setup `G` is strict PPT in this library's
word model for interface `iG` when its closed machine family (with `n = 0` parties) admits a
`PPTCertificate`. -/
@[expose] def GlobalSetup.IsPPT {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (iG : WordInterface GSpec) : Prop :=
  Machine.IsPPTFamily (n := 0) (fun κ _ => G κ) WordInterface.empty iG

/-- Library construction (no cited definition): a global-setup protocol `π` is strict PPT in this
library's word model for party port `party`, network port `net`, and global setup interface `iG`. -/
@[expose] def GlobalProtocol.IsPPT {n : ℕ} {In Out NetQ NetR : Type} {ιG : Type} {GSpec : ιG → Type}
    (π : GlobalProtocol n In Out NetQ NetR GSpec)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (iG : WordInterface GSpec) : Prop :=
  Machine.IsPPTFamily π iG (WordInterface.protocol party net)

/-- Library construction (no cited definition): a global-setup adversary `A` is strict PPT in this
library's word model for imported network port `net`, shared global setup interface `iG`, and
exported control port `adv`. -/
@[expose] def GlobalAdversary.IsPPT {n : ℕ} {AdvQ AdvR NetQ NetR : Type}
    {ιG : Type} {GSpec : ιG → Type}
    (A : GlobalAdversary n AdvQ AdvR NetQ NetR GSpec)
    (net : WordPort NetQ NetR) (adv : WordPort AdvQ AdvR)
    (iG : WordInterface GSpec) : Prop :=
  Machine.IsPPTFamily A ((WordInterface.net net).sum iG) (WordInterface.net adv)

/-- Library construction (no cited definition): a global-setup hybrid protocol `ρ` is strict PPT in
this library's word model for party port `party`, outer network port `net`, subroutine party port
`subParty`, and shared global setup interface `iG`. -/
@[expose] def GlobalHybridProtocol.IsPPT {n : ℕ} {In Out NetQ NetR SubIn SubOut : Type}
    {ιG : Type} {GSpec : ιG → Type}
    (ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    (iG : WordInterface GSpec) : Prop :=
  Machine.IsPPTFamily ρ ((WordInterface.net subParty).sum iG) (WordInterface.protocol party net)

/-- Library construction (no cited definition): a global-setup environment `Z` is uniform strict
oracle PPT in this library's word model over `(WordInterface.exec party adv).sum iG`. -/
@[expose] def GlobalEnvironment.IsPPT {n : ℕ} {In Out AdvQ AdvR : Type}
    {ιG : Type} {GSpec : ιG → Type}
    (Z : GlobalEnvironment n In Out AdvQ AdvR GSpec)
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (iG : WordInterface GSpec) : Prop :=
  IsOraclePPTOn (Operation := ((WordInterface.exec party adv).sum iG).Channel) encEnvParam encBool
    (fun e : EnvParam =>
      ProbOracleComp.lowerWith ((WordInterface.exec party adv).sum iG) e.replyBound
        (Z e.secParam e.aux))

/-! ### Global-setup dummy adversary -/

/-- Library infrastructure (no cited result), toward #6043: the global-setup dummy adversary
`gDummyAdversary` is strict PPT in this library's word model over any network `WordPort` and
shared setup interface `iG`. -/
theorem GlobalAdversary.isPPT_gDummyAdversary (n : ℕ) {NetQ NetR : Type}
    {ιG : Type} {GSpec : ιG → Type}
    (net : WordPort NetQ NetR) (iG : WordInterface GSpec) :
    (gDummyAdversary n NetQ NetR GSpec).IsPPT net net iG := by
  let iIn := (WordInterface.net net).sum iG
  let iOut := WordInterface.net net
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := by simp only [gDummyAdversary, punitWordCodec, map_pure]; realize_ppt
    handle := ?_
    normalize := by realize_ppt [punitWordCodec]
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun p req s result hr => by
      dsimp only [wordHandle] at hr
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact Nat.le_refl 0 }⟩
  have hq : IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam n) (encFinite iOut.Channel) encBits) encBits
      (fun ⟨p, ⟨_, w⟩, _⟩ =>
        iIn.reply (iIn.decodeQuery (.inl ()) w) <$>
          ProbOracleComp.lowerWith iIn p.replyBound
            (ProbOracleComp.query (iIn.decodeQuery (.inl ()) w))) :=
    iIn.isOraclePPTOn_lowerWith_decodeQuery (by unfold encHandlerCall; realize_ppt)
      (by unfold encHandlerCall; realize_ppt) (by unfold encHandlerCall; realize_ppt)
  refine (hq.map (f := fun w => (w, ([] : List Bool))) (by realize_ppt)).congr
    fun ⟨p, ⟨_, w⟩, state⟩ _ _ _ => ?_
  simp only [wordHandle, gDummyAdversary, punitWordCodec, iIn, iOut, StateT.run, StateT.lift,
    ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

/-- Library infrastructure (no cited result), toward #6043: `gDummyAdversary` is reply-bounded over
any network `WordPort` and shared setup interface `iG`. -/
theorem Machine.isReplyBounded_gDummyAdversary (n : ℕ) {NetQ NetR : Type}
    {ιG : Type} {GSpec : ιG → Type}
    (net : WordPort NetQ NetR) (iG : WordInterface GSpec) :
    Machine.IsReplyBounded (gDummyAdversary n NetQ NetR GSpec)
      ((WordInterface.net net).sum iG) (WordInterface.net net) := by
  obtain ⟨bound, hpoly, hle⟩ := (WordInterface.net net).exists_polyBounded_reply_take (n := n)
  refine ⟨bound, hpoly, fun p q s x hx => ?_⟩
  obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure
    ((WordInterface.net net).sum iG) p.replyBound (.inl q) s hx
  simpa only [WordInterface.sum] using hw ▸ hle p q w

/-! ### Shared-port pass-through wrappers (`shareRight` and `passRight`) -/

/-- Shared extension machine backing both `shareRight` (`fwd = id`) and `passRight`
(`fwd = Sum.inr`). -/
private abbrev extendRightMachine {ιJ ιI ιE : Type} {J : ιJ → Type} {E : ιE → Type}
    (fwd : ιI → ιJ) (M : Machine J E) : Machine J (E ⊕ₒ fun i => J (fwd i)) where
  State := M.State
  init := M.init
  handle
    | .inl e => M.handle e
    | .inr i => StateT.lift (ProbOracleComp.query (fwd i))

private theorem isPPTFamily_extendRight {n : ℕ} {ιJ ιI ιE : Type}
    {J : ιJ → Type} {E : ιE → Type} {M : ℕ → Finset (Fin n) → Machine J E}
    (fwd : ιI → ιJ) {iJ : WordInterface J} (iI : WordInterface (fun i => J (fwd i)))
    {iE : WordInterface E} (fwdCh : iI.Channel → iJ.Channel)
    (hdec : ∀ c w, iJ.decodeQuery (fwdCh c) w = fwd (iI.decodeQuery c w))
    (hrep : ∀ i r, iJ.reply (fwd i) r = iI.reply i r)
    (hM : Machine.IsPPTFamily M iJ iE) :
    Machine.IsPPTFamily (fun κ C => extendRightMachine fwd (M κ C)) iJ (iE.sum iI) := by
  obtain ⟨cert⟩ := hM
  have hstep : CertifiedStep cert iJ (chOut := (iE.sum iI).Channel) cert.growth
      (fun p ch w state =>
        wordHandle (fun κ C => extendRightMachine fwd (M κ C)) iJ (iE.sum iI) cert.codec
          p (ch, w) state) := by
    refine CertifiedStep.byChannel fun ch => ?_
    rcases ch with cE | cI
    · exact (CertifiedStep.pass cert cE id ComputableInPolyTime.id'
        (fun _ _ => le_rfl)).congr fun _ _ _ _ => rfl
    · refine (CertifiedStep.forward cert iJ (fwdCh cI) id
          ComputableInPolyTime.id').congr fun p _ w state => ?_
      simp only [wordHandle, extendRightMachine, WordInterface.sum, StateT.run_lift,
        bind_pure_comp, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, Functor.map_map,
        id_eq]
      have hprog : ∀ (q₁ : ιJ) (q₂ : ιI), q₁ = fwd q₂ →
          (fun r => (iI.reply q₂ r,
            (cert.codec p.secParam p.corrupted).enc
              ((cert.codec p.secParam p.corrupted).decode state))) <$>
            ProbOracleComp.simulate (iJ.lowerQuery p.replyBound)
              (ProbOracleComp.query (fwd q₂)) =
          (fun r => (iJ.reply q₁ r,
            (cert.codec p.secParam p.corrupted).enc
              ((cert.codec p.secParam p.corrupted).decode state))) <$>
            ProbOracleComp.simulate (iJ.lowerQuery p.replyBound) (ProbOracleComp.query q₁) := by
        rintro q₁ q₂ rfl; simp only [hrep]
      exact hprog _ _ (hdec cI w)
  exact ⟨{
    codec := cert.codec
    init := cert.init
    normalize := cert.normalize
    growth := cert.growth
    growth_poly := cert.growth_poly
    handle := hstep.ppt
    preserve := fun p req => hstep.preserve p req.1 req.2 }⟩

private theorem isReplyBounded_extendRight {n : ℕ} {ιJ ιI ιE : Type}
    {J : ιJ → Type} {E : ιE → Type} {M : ℕ → Finset (Fin n) → Machine J E}
    (fwd : ιI → ιJ) {iJ : WordInterface J} (iI : WordInterface (fun i => J (fwd i)))
    {iE : WordInterface E}
    (hrep : ∀ i r, iJ.reply (fwd i) r = iI.reply i r)
    (hM : Machine.IsReplyBounded M iJ iE) :
    Machine.IsReplyBounded (fun κ C => extendRightMachine fwd (M κ C)) iJ (iE.sum iI) := by
  obtain ⟨bound, hpoly, hle⟩ := hM
  obtain ⟨boundJ, hpolyJ, hleJ⟩ := iJ.exists_polyBounded_reply_take (n := n)
  refine ⟨fun p => bound p + boundJ p, hpoly.add hpolyJ, fun p q s x hx => ?_⟩
  cases q with
  | inl qE => exact (hle p qE s x hx).trans (Nat.le_add_right _ _)
  | inr qI =>
    obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure iJ p.replyBound
      (fwd qI) s hx
    have hlen : (iI.reply qI x.1).length = (iJ.reply (fwd qI) x.1).length := by rw [hrep]
    simpa only [WordInterface.sum, hlen] using (hw ▸ hleJ p (fwd qI) w).trans (Nat.le_add_left _ _)

private theorem shareRight_eq_extendRight {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) : UC.shareRight M = extendRightMachine (J := I) _root_.id M := by
  refine congrArg (Machine.mk M.State M.init) (funext fun q => ?_)
  cases q <;> rfl

private theorem passRight_eq_extendRight {ιL ιE ιI : Type}
    {L : ιL → Type} {E : ιE → Type} {I : ιI → Type}
    (M : Machine (L ⊕ₒ I) E) : UC.passRight M = extendRightMachine (J := L ⊕ₒ I) Sum.inr M := by
  refine congrArg (Machine.mk M.State M.init) (funext fun q => ?_)
  cases q <;> rfl

/-- Library infrastructure (no cited result), toward #6043: `shareRight` preserves
`Machine.IsPPTFamily` over any pair of `WordInterface`s. -/
theorem Machine.IsPPTFamily.shareRight {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (hM : Machine.IsPPTFamily M iI iE) :
    Machine.IsPPTFamily (fun κ C => UC.shareRight (M κ C)) iI (iE.sum iI) := by
  simpa only [shareRight_eq_extendRight] using
    isPPTFamily_extendRight (J := I) _root_.id iI _root_.id (fun _ _ => rfl) (fun _ _ => rfl) hM

/-- Library infrastructure (no cited result), toward #6043: `shareRight` preserves
`Machine.IsReplyBounded` over any pair of `WordInterface`s. -/
theorem Machine.IsReplyBounded.shareRight {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (hM : Machine.IsReplyBounded M iI iE) :
    Machine.IsReplyBounded (fun κ C => UC.shareRight (M κ C)) iI (iE.sum iI) := by
  simpa only [shareRight_eq_extendRight] using
    isReplyBounded_extendRight (J := I) _root_.id iI (fun _ _ => rfl) hM

/-- Library infrastructure (no cited result), toward #6043: `passRight` preserves
`Machine.IsPPTFamily` over any triple of `WordInterface`s. -/
theorem Machine.IsPPTFamily.passRight {n : ℕ} {ιL ιE ιI : Type}
    {L : ιL → Type} {E : ιE → Type} {I : ιI → Type}
    {M : ℕ → Finset (Fin n) → Machine (L ⊕ₒ I) E}
    {iL : WordInterface L} {iE : WordInterface E} {iI : WordInterface I}
    (hM : Machine.IsPPTFamily M (iL.sum iI) iE) :
    Machine.IsPPTFamily (fun κ C => UC.passRight (M κ C)) (iL.sum iI) (iE.sum iI) := by
  simpa only [passRight_eq_extendRight] using
    isPPTFamily_extendRight (J := L ⊕ₒ I) Sum.inr iI Sum.inr
      (fun _ _ => rfl) (fun _ _ => rfl) hM

/-- Library infrastructure (no cited result), toward #6043: `passRight` preserves
`Machine.IsReplyBounded` over any triple of `WordInterface`s. -/
theorem Machine.IsReplyBounded.passRight {n : ℕ} {ιL ιE ιI : Type}
    {L : ιL → Type} {E : ιE → Type} {I : ιI → Type}
    {M : ℕ → Finset (Fin n) → Machine (L ⊕ₒ I) E}
    {iL : WordInterface L} {iE : WordInterface E} {iI : WordInterface I}
    (hM : Machine.IsReplyBounded M (iL.sum iI) iE) :
    Machine.IsReplyBounded (fun κ C => UC.passRight (M κ C)) (iL.sum iI) (iE.sum iI) := by
  simpa only [passRight_eq_extendRight] using
    isReplyBounded_extendRight (J := L ⊕ₒ I) Sum.inr iI (fun _ _ => rfl) hM

/-! ### Global adversary lifting (`gLiftAdversary`) -/

private abbrev liftNetWithGPortMap {n : ℕ} {In Out NetQ NetR : Type}
    {ιG : Type} {GSpec : ιG → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (iG : WordInterface GSpec) :
    WordInterface.PortMap ((WordInterface.net net).sum iG)
      ((WordInterface.protocol party net).sum iG) :=
  (WordInterface.PortMap.inr (WordInterface.net party) (WordInterface.net net)).sumLeft iG

private theorem adapt_liftNetWithGPortMap {n : ℕ} {In Out NetQ NetR α : Type}
    {ιG : Type} {GSpec : ιG → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (iG : WordInterface GSpec)
    (prog : ProbOracleComp (netSpec NetQ NetR ⊕ₒ GSpec) α) :
    (liftNetWithGPortMap party net iG).adapt prog =
      liftNetWithG (n := n) (In := In) (Out := Out) prog := by
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog)
    (funext fun | .inl _ => rfl | .inr (.inl _) => id_map _ | .inr (.inr _) => id_map _)

/-- Library infrastructure (no cited result), toward #6043: lifting a strict-PPT global adversary
past the party port (`gLiftAdversary`) preserves `Machine.IsPPTFamily`. -/
theorem GlobalAdversary.IsPPT.gLiftAdversary {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {ιG : Type} {GSpec : ιG → Type}
    {A : GlobalAdversary n AdvQ AdvR NetQ NetR GSpec}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR} {iG : WordInterface GSpec}
    (hA : A.IsPPT net adv iG) :
    Machine.IsPPTFamily (fun κ C => UC.gLiftAdversary (In := In) (Out := Out) (A κ C))
      ((WordInterface.protocol party net).sum iG) ((WordInterface.exec party adv).sum iG) := by
  obtain ⟨cert⟩ := hA
  let iIn := (WordInterface.protocol party net).sum iG
  let iOut := (WordInterface.exec party adv).sum iG
  let pm := liftNetWithGPortMap party net iG
  have hstep : CertifiedStep cert iIn (chOut := iOut.Channel) cert.growth
      (fun p ch w state =>
        wordHandle (fun κ C => UC.gLiftAdversary (In := In) (Out := Out) (A κ C))
          iIn iOut cert.codec p (ch, w) state) := by
    refine CertifiedStep.byChannel fun ch => ?_
    rcases ch with (⟨⟨⟩⟩ | ⟨⟨⟩⟩) | cG
    · refine (CertifiedStep.forward cert iIn (.inl (.inl ())) id
          ComputableInPolyTime.id').congr fun _ _ _ _ => ?_
      simp only [wordHandle, UC.gLiftAdversary, iIn, iOut, StateT.run, ProbOracleComp.lowerWith,
        id_eq, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      rfl
    · refine (CertifiedStep.adapt cert pm id ComputableInPolyTime.id' (fun _ => rfl)
          (fun _ => rfl) (fun p c w => by cases c <;> exact List.length_take_le p.replyBound w)
          () id ComputableInPolyTime.id' (fun _ _ => le_rfl)).congr fun _ _ _ _ => ?_
      rw [adapt_liftNetWithGPortMap]; rfl
    · refine (CertifiedStep.forward cert iIn (.inr cG) id
          ComputableInPolyTime.id').congr fun _ _ _ _ => ?_
      simp only [wordHandle, UC.gLiftAdversary, iIn, iOut, StateT.run, ProbOracleComp.lowerWith,
        id_eq, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      rfl
  exact ⟨{
    codec := cert.codec
    init := cert.init
    normalize := cert.normalize
    growth := cert.growth
    growth_poly := cert.growth_poly
    handle := hstep.ppt
    preserve := fun p req => hstep.preserve p req.1 req.2 }⟩

/-- Library infrastructure (no cited result), toward #6043: `gLiftAdversary` preserves
`Machine.IsReplyBounded`. -/
theorem Machine.IsReplyBounded.gLiftAdversary {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {ιG : Type} {GSpec : ιG → Type}
    {A : GlobalAdversary n AdvQ AdvR NetQ NetR GSpec}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR} {iG : WordInterface GSpec}
    (hA : Machine.IsReplyBounded A ((WordInterface.net net).sum iG) (WordInterface.net adv)) :
    Machine.IsReplyBounded (fun κ C => UC.gLiftAdversary (In := In) (Out := Out) (A κ C))
      ((WordInterface.protocol party net).sum iG) ((WordInterface.exec party adv).sum iG) := by
  let iIn := (WordInterface.protocol party net).sum iG
  obtain ⟨boundA, hpolyA, hleA⟩ := hA
  obtain ⟨boundIn, hpolyIn, hleIn⟩ := iIn.exists_polyBounded_reply_take (n := n)
  refine ⟨fun p => boundA p + boundIn p, hpolyA.add hpolyIn, fun p q s x hx => ?_⟩
  rcases q with (qP | qA) | qG
  · obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure iIn p.replyBound
      (.inl (.inl qP)) s hx
    simpa only [WordInterface.exec, WordInterface.protocol, WordInterface.sum] using
      (hw ▸ hleIn p (.inl (.inl qP)) w).trans (Nat.le_add_left _ _)
  · have hx' : x ∈ OracleComp.support (ProbOracleComp.lowerWith ((WordInterface.net net).sum iG)
        p.replyBound (((A p.secParam p.corrupted).handle qA).run s)) := by
      have hsup := (liftNetWithGPortMap party net iG).support_lowerWith_adapt
        (fun c _ => by cases c <;> rfl) p.replyBound (((A p.secParam p.corrupted).handle qA).run s)
      rw [adapt_liftNetWithGPortMap] at hsup
      exact hsup ▸ hx
    exact (hleA p qA s x hx').trans (Nat.le_add_right _ _)
  · obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure iIn p.replyBound
      (.inr qG) s hx
    simpa only [WordInterface.sum] using (hw ▸ hleIn p (.inr qG) w).trans (Nat.le_add_left _ _)

/-! ### Global-setup hybrid wrapper (`gHybridWrap`) -/

private abbrev liftPartyWithGPortMap {n : ℕ} {SubIn SubOut NQ NR : Type}
    {ιG : Type} {GSpec : ιG → Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq : WordPort NQ NR)
    (iG : WordInterface GSpec) :
    WordInterface.PortMap ((WordInterface.net subParty).sum iG)
      ((WordInterface.protocol subParty nq).sum iG) :=
  (WordInterface.PortMap.inl (WordInterface.net subParty) (WordInterface.net nq)).sumLeft iG

private theorem adapt_liftPartyWithGPortMap {n : ℕ} {SubIn SubOut NQ NR α : Type}
    {ιG : Type} {GSpec : ιG → Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq : WordPort NQ NR)
    (iG : WordInterface GSpec)
    (prog : ProbOracleComp (partySpec n SubIn SubOut ⊕ₒ GSpec) α) :
    (liftPartyWithGPortMap subParty nq iG).adapt prog =
      liftPartyWithG (NetQ := NQ) (NetR := NR) prog := by
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog)
    (funext fun | .inl _ => rfl | .inr (.inl _) => id_map _ | .inr (.inr _) => id_map _)

private theorem support_lowerWith_liftPartyWithG {n : ℕ} {SubIn SubOut NQ NR α : Type}
    {ιG : Type} {GSpec : ιG → Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq : WordPort NQ NR)
    (iG : WordInterface GSpec) (limit : ℕ)
    (prog : ProbOracleComp (partySpec n SubIn SubOut ⊕ₒ GSpec) α) :
    OracleComp.support (ProbOracleComp.lowerWith ((WordInterface.protocol subParty nq).sum iG)
        limit (liftPartyWithG (NetQ := NQ) (NetR := NR) prog)) =
      OracleComp.support (ProbOracleComp.lowerWith ((WordInterface.net subParty).sum iG)
        limit prog) :=
  adapt_liftPartyWithGPortMap subParty nq iG prog ▸
    (liftPartyWithGPortMap subParty nq iG).support_lowerWith_adapt
      (fun c _ => by cases c <;> rfl) limit prog

/-- Library infrastructure (no cited result), toward #6043: `gHybridWrap` preserves strict PPT. -/
theorem GlobalHybridProtocol.IsPPT.gHybridWrap
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ιG : Type} {GSpec : ιG → Type}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {iG : WordInterface GSpec}
    (hρ : ρ.IsPPT party net subParty iG) :
    Machine.IsPPTFamily (fun κ C => UC.gHybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
      ((WordInterface.protocol subParty nq).sum iG)
      (WordInterface.protocol party (WordPort.sum net nq)) :=
  let ⟨cert⟩ := hρ
  ⟨cert.hybridWrapWith liftPartyWithG
    (fun q => ProbOracleComp.query
      (spec := protocolSpec n SubIn SubOut NQ NR ⊕ₒ GSpec) (Sum.inl (Sum.inr q)))
    (liftPartyWithGPortMap subParty nq iG) (fun c _ => by cases c <;> rfl)
    (adapt_liftPartyWithGPortMap subParty nq iG) (.inl (.inr ())) (fun _ _ => rfl)⟩

/-- Library infrastructure (no cited result), toward #6043: `gHybridWrap` preserves
`Machine.IsReplyBounded`. -/
theorem Machine.IsReplyBounded.gHybridWrap
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ιG : Type} {GSpec : ιG → Type}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {iG : WordInterface GSpec}
    (hρ : Machine.IsReplyBounded ρ ((WordInterface.net subParty).sum iG)
      (WordInterface.protocol party net)) :
    Machine.IsReplyBounded (fun κ C => UC.gHybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
      ((WordInterface.protocol subParty nq).sum iG)
      (WordInterface.protocol party (WordPort.sum net nq)) :=
  hρ.hybridWrapWith liftPartyWithG
    (fun q => ProbOracleComp.query
      (spec := protocolSpec n SubIn SubOut NQ NR ⊕ₒ GSpec) (Sum.inl (Sum.inr q)))
    (fun _ _ => OracleComp.interpret_map _ _ _)
    (fun _ _ => support_lowerWith_liftPartyWithG subParty nq iG _ _)
    (fun qs => .inl (.inr qs)) (fun _ _ => rfl)

/-! ### Global-setup absorption (`gAbsorbAdversary`, `gAbsorbHybrid`) and execution (`GlobalExec`)
-/

/-- Library infrastructure (no cited result), toward #6043: absorbing a strict-PPT global adversary
into a strict-PPT global environment preserves `GlobalEnvironment.IsPPT` under a caller-specific
reachable reply cap. -/
theorem GlobalEnvironment.IsPPT.gAbsorbAdversary_of_reachable
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιG : Type} {GSpec : ιG → Type}
    {Z : GlobalEnvironment n In Out AdvQ AdvR GSpec}
    {A : GlobalAdversary n AdvQ AdvR NetQ NetR GSpec}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR} {iG : WordInterface GSpec}
    (hZ : Z.IsPPT party adv iG) (hA : A.IsPPT net adv iG) (C : Finset (Fin n))
    (hcap : Computational.ReplyCapOn (fun κ set => UC.gLiftAdversary (A κ set))
      ((WordInterface.exec party net).sum iG) ((WordInterface.exec party adv).sum iG) C Z) :
    (gAbsorbAdversary C A Z).IsPPT party net iG :=
  let ⟨cap, hcapPoly, hreach⟩ := hcap
  Machine.isOraclePPTOn_lowerWith_link_of_reachable hZ (hA.gLiftAdversary (party := party))
    C cap hcapPoly hreach

/-- Library infrastructure (no cited result), toward #6043: absorbing a reply-bounded strict-PPT
global adversary into a strict-PPT global environment (`gAbsorbAdversary`) preserves
`GlobalEnvironment.IsPPT`. -/
theorem GlobalEnvironment.IsPPT.gAbsorbAdversary
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιG : Type} {GSpec : ιG → Type}
    {Z : GlobalEnvironment n In Out AdvQ AdvR GSpec}
    {A : GlobalAdversary n AdvQ AdvR NetQ NetR GSpec}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR} {iG : WordInterface GSpec}
    (hZ : Z.IsPPT party adv iG) (hA : A.IsPPT net adv iG)
    (hAR : Machine.IsReplyBounded A ((WordInterface.net net).sum iG) (WordInterface.net adv))
    (C : Finset (Fin n)) :
    (gAbsorbAdversary C A Z).IsPPT party net iG :=
  hZ.gAbsorbAdversary_of_reachable hA C
    (Computational.ReplyCapOn.of_global Z C (hAR.gLiftAdversary (party := party)))

/-- Library infrastructure (no cited result), toward #6043: absorbing a strict-PPT global hybrid
protocol into a strict-PPT global environment (`gAbsorbHybrid`) preserves `GlobalEnvironment.IsPPT`
under a caller-specific reachable reply cap. Efficient corruption routing requires `hparty`
(discharged for `WordPort.party` by `WordPort.computable_partyIndex`). -/
theorem GlobalEnvironment.IsPPT.gAbsorbHybrid_of_reachable
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type} {ιG : Type} {GSpec : ιG → Type}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {Z : GlobalEnvironment n In Out
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)) GSpec}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {iG : WordInterface GSpec}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (WordPort.sum party (WordPort.sum net (WordPort.sum subParty nq))) iG)
    (hρ : ρ.IsPPT party net subParty iG) (C : Finset (Fin n))
    (hcap : Computational.ReplyCapOn
      (fun κ set => UC.passRight (routeCorrupt set
        (UC.gHybridWrap (NQ := RoutedNetQ n SubIn NQ) (NR := RoutedNetR SubOut NR) (ρ κ set))))
      ((WordInterface.exec subParty (WordPort.sum subParty nq)).sum iG)
      ((WordInterface.exec party
        (WordPort.sum party (WordPort.sum net (WordPort.sum subParty nq)))).sum iG) C Z) :
    (gAbsorbHybrid C ρ Z).IsPPT subParty (WordPort.sum subParty nq) iG :=
  let ⟨cap, hcapPoly, hreach⟩ := hcap
  Machine.isOraclePPTOn_lowerWith_link_of_reachable hZ
    (((hρ.gHybridWrap (nq := WordPort.sum subParty nq)).routeCorrupt hparty).passRight)
    C cap hcapPoly hreach

/-- Library infrastructure (no cited result), toward #6043: absorbing a reply-bounded strict-PPT
global hybrid protocol into a strict-PPT global environment (`gAbsorbHybrid`) preserves
`GlobalEnvironment.IsPPT`. Efficient corruption routing requires `hparty` (discharged for
`WordPort.party` by `WordPort.computable_partyIndex`). -/
theorem GlobalEnvironment.IsPPT.gAbsorbHybrid
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type} {ιG : Type} {GSpec : ιG → Type}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {Z : GlobalEnvironment n In Out
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)) GSpec}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {iG : WordInterface GSpec}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (WordPort.sum party (WordPort.sum net (WordPort.sum subParty nq))) iG)
    (hρ : ρ.IsPPT party net subParty iG)
    (hρR : Machine.IsReplyBounded ρ ((WordInterface.net subParty).sum iG)
      (WordInterface.protocol party net))
    (C : Finset (Fin n)) :
    (gAbsorbHybrid C ρ Z).IsPPT subParty (WordPort.sum subParty nq) iG :=
  hZ.gAbsorbHybrid_of_reachable hparty hρ C
    (Computational.ReplyCapOn.of_global Z C
      ((hρR.gHybridWrap (nq := WordPort.sum subParty nq)).routeCorrupt.passRight))

/-- Library infrastructure (no cited result), toward #6043: untruncated global-setup UC execution
`GlobalExec G π A C Z` is strict PPT in `(1^κ, z)` whenever the adversary, routed protocol, and
global setup links carry reachable `Computational.ReplyCapOn`s. -/
theorem isPPT_globalExec_of_reachable
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιG : Type} {GSpec : ιG → Type}
    {G : GlobalSetup GSpec} {π : GlobalProtocol n In Out NetQ NetR GSpec}
    {A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec}
    {Z : GlobalEnvironment n In Out AdvQ AdvR GSpec}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR} {iG : WordInterface GSpec}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hG : G.IsPPT iG) (hπ : π.IsPPT party net iG)
    (hA : A.IsPPT (WordPort.sum party net) adv iG) (hZ : Z.IsPPT party adv iG)
    (C : Finset (Fin n))
    (capA : Computational.ReplyCapOn (fun κ set => UC.gLiftAdversary (A κ set))
      ((WordInterface.exec party (WordPort.sum party net)).sum iG)
      ((WordInterface.exec party adv).sum iG) C Z)
    (capπ : Computational.ReplyCapOn (fun κ set => UC.shareRight (routeCorrupt set (π κ set)))
      iG ((WordInterface.exec party (WordPort.sum party net)).sum iG) C
      (gAbsorbAdversary C A Z))
    (capG : Computational.ReplyCapOn (n := 0) (fun κ _ => G κ) WordInterface.empty iG ∅
      (fun κ z => (UC.shareRight (routeCorrupt C (π κ C))).link (gAbsorbAdversary C A Z κ z))) :
    IsPPT encBool (fun κ z => GlobalExec G π A C Z κ z) := by
  have hZ1 := hZ.gAbsorbAdversary_of_reachable hA C capA
  obtain ⟨capπFn, hcapπPoly, hreachπ⟩ := capπ
  have hZ2 := Machine.isOraclePPTOn_lowerWith_link_of_reachable hZ1
    ((hπ.routeCorrupt hparty).shareRight) C capπFn hcapπPoly hreachπ
  exact (Machine.isPPT_run_of_reachable hZ2 hG ∅ capG).congr
    fun κ z => by rw [gExec_eq_gExec_dummy, gExec_dummyAdversary]

/-- Library infrastructure (no cited result), toward #6043: global-setup UC execution
`GlobalExec G π A C Z` of a reply-bounded strict-PPT global setup, protocol, adversary, and
strict-PPT environment is strict PPT in `(1^κ, z)`. Efficient corruption routing requires `hparty`
(discharged for `WordPort.party` by `WordPort.computable_partyIndex`). -/
theorem isPPT_globalExec
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιG : Type} {GSpec : ιG → Type}
    {G : GlobalSetup GSpec} {π : GlobalProtocol n In Out NetQ NetR GSpec}
    {A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec}
    {Z : GlobalEnvironment n In Out AdvQ AdvR GSpec}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR} {iG : WordInterface GSpec}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hG : G.IsPPT iG)
    (hGR : Machine.IsReplyBounded (n := 0) (fun κ _ => G κ) WordInterface.empty iG)
    (hπ : π.IsPPT party net iG)
    (hπR : Machine.IsReplyBounded π iG (WordInterface.protocol party net))
    (hA : A.IsPPT (WordPort.sum party net) adv iG)
    (hAR : Machine.IsReplyBounded A ((WordInterface.net (WordPort.sum party net)).sum iG)
      (WordInterface.net adv))
    (hZ : Z.IsPPT party adv iG) (C : Finset (Fin n)) :
    IsPPT encBool (fun κ z => GlobalExec G π A C Z κ z) :=
  isPPT_globalExec_of_reachable hparty hG hπ hA hZ C
    (Computational.ReplyCapOn.of_global Z C (hAR.gLiftAdversary (party := party)))
    (Computational.ReplyCapOn.of_global (gAbsorbAdversary C A Z) C hπR.routeCorrupt.shareRight)
    (Computational.ReplyCapOn.of_global _ ∅ hGR)

end Cslib.Crypto.Protocols.UC
