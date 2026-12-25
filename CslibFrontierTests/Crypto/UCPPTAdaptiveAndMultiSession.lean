/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwineConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSession
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete non-vacuity and boundary witnesses for `UC.PPT` adaptive and multi-session reductions

Exercises the concrete word ports, strict-PPT certificates, and computational composition
headlines added for #5293 across all four targets:

1. **Adaptive adversary absorption (`UC.PPT.AdaptiveDummy`):** concrete `flipAdv` and `probeAdvEnv`
   satisfying `AdaptiveEnvironment.IsPPT.absorbAdaptiveAdversary`.
2. **Adaptive hybrid absorption (`UC.PPT.AdaptiveComposition`):** concrete `.erasing` 2-party
   hybrid `echoHybrid` (issuing input-dependent subroutine queries) and `.corrupt`-querying
   environment `probeHybridEnv` exercising `adaptiveHybridViewDecoder` and
   `AdaptiveEnvironment.IsPPT.absorbAdaptiveHybrid_of_erasing`.
3. **Heterogeneous multi-session composition (`UC.PPT.HetMultiSession`):** both the `m = 0`
   boundary witness and a genuinely heterogeneous `m = 2` witness (`Bool` vs. `Unit` session
   types) with query-issuing `queryHetHybrid` (querying both sessions through
   `hetMultiPartyInterface`) and `probeHetEnv` (issuing input-dependent queries through
   `WordPort.hetMultiNet`), satisfying `Environment.IsPPT.hetSessionHopEnv` and
   `negligible_advantage_composeHetFamily_of_isPPT`.
4. **Dynamic-SID multi-session randomized-hop reduction (`UC.PPT.DynamicMultiSession`):** concrete
   `SID = ℕ` witness (`dSID := Decoder.unary`, `b := fun _ => 2`, `dyadicSize 3 = 4`) with
   query-issuing `queryDynHybrid` (querying input-dependent dynamic SIDs via `WordPort.dynParty`)
   and `probeDynEnv` (issuing input-dependent queries through `WordPort.dynNet`), satisfying
   `DynHybridProtocol.IsPPT.absorbDynHybrid`, `advantage_composeDyn_eq_dyadicSize_mul`,
   `Environment.IsPPT.dynUniformHopEnv`, and `negligible_advantage_composeDyn_of_isPPT`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCPPTAdaptiveAndMultiSession

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared concrete ports and stateless codecs -/

private noncomputable def unitPort : WordPort Unit Unit :=
  WordPort.ofDecoder (Decoder.finite Unit) (Decoder.finite Unit)

private def boolPort : WordPort Bool Bool :=
  WordPort.ofDecoder Decoder.bool Decoder.bool

private noncomputable def partyPort (n : ℕ) [Nonempty (Fin n)] (In Out : Type)
    {encIn : In ↪ List Bool} (dIn : Decoder encIn)
    {encOut : Out ↪ List Bool} (dOut : Decoder encOut) :
    WordPort (Fin n × In) (Option Out) :=
  WordPort.ofDecoder (Decoder.pair (Decoder.finite (Fin n)) dIn) (Decoder.option dOut)

private theorem computable_partyPort_fst (n : ℕ) [Nonempty (Fin n)] (In Out : Type)
    {encIn : In ↪ List Bool} (dIn : Decoder encIn)
    {encOut : Out ↪ List Bool} (dOut : Decoder encOut) :
    ComputableInPolyTime (fun w => ((partyPort n In Out dIn dOut).queryDecoder.decode w).1)
      encBits (encFinite (Fin n)) := by
  have _ := (Decoder.finite (Fin n)).computableInPolyTime
  change ComputableInPolyTime
    (fun w => (Decoder.finite (Fin n)).decode (undelimit w)) encBits (encFinite (Fin n))
  realize_ppt

private noncomputable def unitStateCodec : WordCodec Unit :=
  WordCodec.ofDecoder (Decoder.finite Unit)

private theorem isPPTOn_unitInit (n : ℕ) :
    IsPPTOn (encPPTParam n) encBits (fun _ => unitStateCodec.enc <$> (pure () : ProbComp Unit)) :=
  (ComputableInPolyTime.const (encIn := encPPTParam n) (encOut := encBits)
    (unitStateCodec.enc ())).isPPTOn.congr fun _ => by
      simp only [map_pure]

private theorem computable_unitNormalize (n : ℕ) :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool => unitStateCodec.enc (unitStateCodec.decode x.2))
      (encProd (encPPTParam n) encBits) encBits :=
  (ComputableInPolyTime.const (encIn := encProd (encPPTParam n) encBits) (encOut := encBits)
    (unitStateCodec.enc ())).of_enc_eq fun _ => rfl

private theorem isOraclePPTOn_constUnitStep {n : ℕ} {ιI : Type} {I : ιI → Type}
    (iIn : WordInterface I) {Ch : Type} [Finite Ch] (w : List Bool) :
    IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam n) (encFinite Ch) encBits) (encProd encBits encBits)
      (fun _ => pure (w, unitStateCodec.enc ())) :=
  (ComputableInPolyTime.const
    (encIn := encHandlerCall (encPPTParam n) (encFinite Ch) encBits)
    (encOut := encProd encBits encBits) (w, unitStateCodec.enc ())).isOraclePPTOn

/-! ### 1. Adaptive adversary absorption witness (`AdaptiveDummy`) -/

private noncomputable def party2Bool : WordPort (Fin 2 × Bool) (Option Bool) :=
  partyPort 2 Bool Bool Decoder.bool Decoder.bool

private def flipAdv : AdaptiveAdversary 2 Bool Bool Unit Unit Unit Bool Bool where
  initial _ := ∅
  machine _ := {
    State := Unit
    init := pure ()
    handle b := fun _ =>
      (fun _ => (!b, ())) <$> ProbOracleComp.query
        (spec := netSpec (AdaptiveNetQ 2 Bool Unit) (AdaptiveNetR Bool Unit Unit)) (.net ()) }

private def probeAdvEnv : AdaptiveEnvironment 2 Bool Bool Bool Bool := fun _ _ =>
  ProbOracleComp.query (spec := adaptiveExecSpec 2 Bool Bool Bool Bool) (.inr true)

private theorem flipAdv_isPPT :
    flipAdv.IsPPT (WordPort.adaptiveNet party2Bool unitPort (Decoder.finite Unit)) boolPort := by
  let netA := WordPort.adaptiveNet party2Bool unitPort (Decoder.finite Unit)
  let iIn := WordInterface.net netA
  let iOut := WordInterface.net boolPort
  have hbool := Decoder.bool.computableInPolyTime
  have hq : IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits
      fun x =>
        iIn.reply (.net ()) <$>
          ProbOracleComp.lowerWith iIn x.1.replyBound
            (ProbOracleComp.query (spec := netSpec (AdaptiveNetQ 2 Bool Unit)
              (AdaptiveNetR Bool Unit Unit)) (.net ())) :=
    iIn.isOraclePPTOn_lowerWith_query
      (ComputableInPolyTime.const ())
      (ComputableInPolyTime.const (netA.query (.net ())))
      (by
        unfold encHandlerCall
        realize_ppt)
  have hpost : ComputableInPolyTime
      (fun z : (PPTParam 0 × (iOut.Channel × List Bool) × List Bool) × List Bool =>
        (encBool (!(Decoder.bool.decode z.1.2.1.2)), unitStateCodec.enc ()))
      (encProd (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits)
      (encProd encBits encBits) := by
    have hnot : ComputableInPolyTime
        (fun z : (PPTParam 0 × (iOut.Channel × List Bool) × List Bool) × List Bool =>
          !(Decoder.bool.decode z.1.2.1.2))
        (encProd (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits)
        encBool := by
      unfold encHandlerCall
      realize_ppt
    exact hnot.encoding_comp.prod (ComputableInPolyTime.const _)
  have hhandle := (hq.map_with
      (f := fun x _ => (encBool (!(Decoder.bool.decode x.2.1.2)), unitStateCodec.enc ()))
      hpost).congr fun x _ _ _ => by
    dsimp only [wordHandle, flipAdv, iIn, iOut, WordInterface.net, boolPort, WordPort.ofDecoder]
    simp only [ProbOracleComp.lowerWith]
    rfl
  refine ⟨{
    codec := fun _ _ => unitStateCodec
    init := isPPTOn_unitInit 0
    normalize := computable_unitNormalize 0
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    handle := hhandle
    preserve := fun _ _ _ _ hres => by
      obtain ⟨⟨_, ⟨⟩⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      exact le_rfl }⟩

private theorem flipAdv_replyBounded :
    Machine.IsReplyBounded (n := 0) (fun κ _ => flipAdv.machine κ)
      (WordInterface.net (WordPort.adaptiveNet party2Bool unitPort (Decoder.finite Unit)))
      (WordInterface.net boolPort) :=
  ⟨fun _ => 1, PolyBounded.const 1, fun _ _ _ _ _ => le_rfl⟩

private theorem probeAdvEnv_isPPT : probeAdvEnv.IsPPT party2Bool boolPort := by
  let iE := WordInterface.adaptiveExec party2Bool boolPort
  have hq : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits
      (fun e => iE.reply (.inr true) <$>
        ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query (spec := adaptiveExecSpec 2 Bool Bool Bool Bool) (.inr true))) :=
    iE.isOraclePPTOn_lowerWith_query
      (ComputableInPolyTime.const (encOut := encFinite iE.Channel) (.inr ()))
      (ComputableInPolyTime.const (boolPort.query true))
      (by realize_ppt)
  exact (hq.map Decoder.bool.computableInPolyTime).congr fun e _ _ _ =>
    congrArg (fun p => ProbOracleComp.runWith _ p _) (by
      rw [Functor.map_map]
      exact (congrArg (· <$> _) (funext fun b => boolPort.replyDecoder.decode_enc b)).trans
        (id_map _))

/-- Non-vacuity witness for `AdaptiveEnvironment.IsPPT.absorbAdaptiveAdversary`. -/
theorem witness_absorbAdaptiveAdversary_isPPT :
    (absorbAdaptiveAdversary flipAdv probeAdvEnv).IsPPT party2Bool
      (WordPort.adaptiveNet party2Bool unitPort (Decoder.finite Unit)) :=
  probeAdvEnv_isPPT.absorbAdaptiveAdversary flipAdv_isPPT flipAdv_replyBounded

/-! ### 2. Adaptive hybrid absorption witness (`AdaptiveComposition`) -/

private def echoHybrid : AdaptiveHybridProtocol 2 Bool Bool Unit Unit Bool Bool Unit where
  machine _ := {
    State := Unit
    init := pure ()
    handle
      | .inl (i, b) => fun _ =>
          (fun _ => (some (!b), ())) <$>
            ProbOracleComp.query (spec := partySpec 2 Bool Bool) (i, b)
      | .inr () => fun _ => pure ((), ()) }
  view _ _ _ := ()
  onCorrupt _ _ _ := ()
  memory := .erasing

private theorem echoHybrid_isPPT :
    echoHybrid.IsPPT party2Bool unitPort party2Bool (Decoder.finite Unit) := by
  let iIn := WordInterface.net party2Bool
  let iOut := WordInterface.protocol party2Bool unitPort
  have hpartyQ := party2Bool.queryDecoder.computableInPolyTime
  have hpartyBranch : IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
      fun x => wordHandle (n := 0) (fun κ _ => echoHybrid.machine κ) iIn iOut
        (fun _ _ => unitStateCodec) x.1 (.inl (), x.2.1.2) x.2.2 := by
    have hq : IsOraclePPTOn (Operation := iIn.Channel)
        (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits
        fun x =>
          let p := party2Bool.queryDecoder.decode x.2.1.2
          iIn.reply p <$>
            ProbOracleComp.lowerWith iIn x.1.replyBound
              (ProbOracleComp.query (spec := partySpec 2 Bool Bool) p) :=
      iIn.isOraclePPTOn_lowerWith_query
        (ComputableInPolyTime.const ())
        (by
          have heq := party2Bool.queryDecoder.computableInPolyTime.encoding_comp
          unfold encHandlerCall
          realize_ppt)
        (by
          unfold encHandlerCall
          realize_ppt)
    have hpost : ComputableInPolyTime
        (fun z : (PPTParam 0 × (iOut.Channel × List Bool) × List Bool) × List Bool =>
          (party2Bool.reply (some (!(party2Bool.queryDecoder.decode z.1.2.1.2).2)),
            unitStateCodec.enc ()))
        (encProd (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits)
        (encProd encBits encBits) := by
      have hrep : ComputableInPolyTime
          (fun p : Fin 2 × Bool => party2Bool.reply (some (!p.2))) party2Bool.query encBits :=
        ComputableInPolyTime.of_finite (encIn := party2Bool.query) (encOut := encBits) _
      have harg : ComputableInPolyTime
          (fun z : (PPTParam 0 × (iOut.Channel × List Bool) × List Bool) × List Bool =>
            party2Bool.queryDecoder.decode z.1.2.1.2)
          (encProd (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits)
          party2Bool.query := by
        unfold encHandlerCall
        realize_ppt
      exact (hrep.comp harg).prod (ComputableInPolyTime.const _)
    exact (hq.map_with
        (f := fun x _ => (party2Bool.reply (some (!(party2Bool.queryDecoder.decode x.2.1.2).2)),
          unitStateCodec.enc ()))
        hpost).congr fun x _ _ _ => by
      dsimp only [wordHandle, echoHybrid, iIn, iOut, WordInterface.protocol, WordInterface.sum,
        WordInterface.net, StateT.run]
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, Functor.map_map]
      rfl
  have hnetBranch : IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
      fun x => wordHandle (n := 0) (fun κ _ => echoHybrid.machine κ) iIn iOut
        (fun _ _ => unitStateCodec) x.1 (.inr (), x.2.1.2) x.2.2 :=
    (isOraclePPTOn_constUnitStep (n := 0) iIn (Ch := iOut.Channel) (unitPort.reply ())).congr
      fun _ _ _ _ => by
        dsimp only [wordHandle, echoHybrid, iIn, iOut, WordInterface.protocol, WordInterface.sum,
          WordInterface.net, StateT.run]
        simp only [ProbOracleComp.lowerWith_pure, map_pure]
        rfl
  refine ⟨{
    machine := {
      codec := fun _ _ => unitStateCodec
      init := isPPTOn_unitInit 0
      normalize := computable_unitNormalize 0
      growth := fun _ _ => 0
      growth_poly := PolyBounded.const 0
      handle := IsOraclePPTOn.finite_cases (Operation := iIn.Channel)
        (tagEncoding := encFinite iOut.Channel)
        (tag := fun x : PPTParam 0 × (iOut.Channel × List Bool) × List Bool => x.2.1.1)
        (branch := fun ch x => wordHandle (n := 0) (fun κ _ => echoHybrid.machine κ) iIn iOut
          (fun _ _ => unitStateCodec) x.1 (ch, x.2.1.2) x.2.2)
        (by
          unfold encHandlerCall
          realize_ppt)
        (fun | .inl () => hpartyBranch | .inr () => hnetBranch)
      preserve := fun _ _ _ _ hres => by
        obtain ⟨⟨_, ⟨⟩⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
        exact le_rfl }
    view_poly := ComputableInPolyTime.const ()
    viewBound := fun _ => (encFinite Unit ()).length
    viewBound_poly := PolyBounded.const _
    view_le := fun _ _ _ => le_rfl
    onCorrupt_poly := ComputableInPolyTime.const (unitStateCodec.enc ())
    corruptGrowth := fun _ => 0
    corruptGrowth_poly := PolyBounded.const 0
    corrupt_le := fun _ _ _ => le_rfl }⟩

private theorem echoHybrid_replyBounded :
    Machine.IsReplyBounded (n := 0) (fun κ _ => echoHybrid.machine κ)
      (WordInterface.net party2Bool) (WordInterface.protocol party2Bool unitPort) := by
  refine ⟨fun _ => 2 + (unitPort.reply ()).length, PolyBounded.const _, fun _ q _ ⟨rx, _⟩ _ => ?_⟩
  rcases q with ⟨i, b⟩ | ⟨⟩
  · change (encSilentOption encBool rx).length ≤ 2 + (unitPort.reply ()).length
    rcases rx with _ | (_ | _) <;> simp [encSilentOption_none, encSilentOption_some]
  · change (unitPort.reply ()).length ≤ 2 + (unitPort.reply ()).length
    omega

private def probeHybridExtract :
    AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit) → Bool
  | .corrupt rep => rep.isSome
  | _ => false

private def probeHybridEnv : AdaptiveEnvironment 2 Bool Bool
    (AdaptiveNetQ 2 Bool (Unit ⊕ RoutedNetQ 2 Bool Unit))
    (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)) :=
  fun _ z =>
    probeHybridExtract <$>
      ProbOracleComp.query (spec := adaptiveExecSpec 2 Bool Bool
        (AdaptiveNetQ 2 Bool (Unit ⊕ RoutedNetQ 2 Bool Unit))
        (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)))
        (.inr (.corrupt (if z.headD false then 1 else 0)))

private theorem probeHybridEnv_isPPT :
    probeHybridEnv.IsPPT party2Bool
      (WordPort.adaptiveNet party2Bool (WordPort.sum unitPort (WordPort.sum party2Bool unitPort))
        (adaptiveHybridViewDecoder (Decoder.finite Unit) (Decoder.finite Unit))) := by
  let outerNet := WordPort.adaptiveNet party2Bool
    (WordPort.sum unitPort (WordPort.sum party2Bool unitPort))
    (adaptiveHybridViewDecoder (Decoder.finite Unit) (Decoder.finite Unit))
  let iE := WordInterface.adaptiveExec party2Bool outerNet
  let qf (e : EnvParam) :
      AdaptivePartyQ 2 Bool ⊕ AdaptiveNetQ 2 Bool (Unit ⊕ RoutedNetQ 2 Bool Unit) :=
    .inr (.corrupt (if e.aux.headD false then 1 else 0))
  have hreq : ComputableInPolyTime (fun e : EnvParam => iE.request (qf e)) encEnvParam encBits := by
    refine (ComputableInPolyTime.ite
      (c := fun e : EnvParam => e.aux.headD false)
      (by realize_ppt)
      (ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBits)
        (outerNet.query (.corrupt 1)))
      (ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBits)
        (outerNet.query (.corrupt 0)))).of_enc_eq fun e => ?_
    cases hb : e.aux.headD false <;> simp only [qf, hb] <;> rfl
  have hq : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits
      (fun e => iE.reply (qf e) <$>
        ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query (spec := adaptiveExecSpec 2 Bool Bool
            (AdaptiveNetQ 2 Bool (Unit ⊕ RoutedNetQ 2 Bool Unit))
            (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)))
            (qf e))) :=
    iE.isOraclePPTOn_lowerWith_query
      (ComputableInPolyTime.const (encOut := encFinite iE.Channel) (.inr ())) hreq (by realize_ppt)
  have hpost : ComputableInPolyTime
      (fun w : List Bool => w.headD false && !w.tail.headD false && w.tail.tail.headD false)
      encBits encBool := by realize_ppt
  exact (hq.map hpost).congr fun e _ _ _ =>
    congrArg (fun p => ProbOracleComp.runWith _ p _) (by
      dsimp only [probeHybridEnv, ProbOracleComp.lowerWith]
      refine (Functor.map_map _ _ _).trans ?_
      refine (congrArg (· <$> _) (funext fun r => ?_)).trans
        (ProbOracleComp.simulate_map (iE.lowerQuery e.replyBound) probeHybridExtract
          (ProbOracleComp.query (spec := adaptiveExecSpec 2 Bool Bool
            (AdaptiveNetQ 2 Bool (Unit ⊕ RoutedNetQ 2 Bool Unit))
            (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)))
            (qf e))).symm
      rcases r with _ | (_ | _) | _ <;> rfl)

/-- Non-vacuity witness for `AdaptiveEnvironment.IsPPT.absorbAdaptiveHybrid_of_erasing`. -/
theorem witness_absorbAdaptiveHybrid_of_erasing_isPPT :
    (absorbAdaptiveHybrid .adaptive (fun _ => ∅) echoHybrid probeHybridEnv).IsPPT party2Bool
      (WordPort.adaptiveNet party2Bool unitPort (Decoder.finite Unit)) :=
  probeHybridEnv_isPPT.absorbAdaptiveHybrid_of_erasing .adaptive
    (ComputableInPolyTime.const ∅) (Decoder.finite Unit)
    (computable_partyPort_fst 2 Bool Bool Decoder.bool Decoder.bool)
    rfl echoHybrid_isPPT echoHybrid_replyBounded

/-! ### 3. Heterogeneous multi-session witnesses (`m = 0` boundary and `m = 2` heterogeneous) -/

private def constFalseEnv {n : ℕ} {In Out AdvQ AdvR : Type} :
    Environment n In Out AdvQ AdvR := fun _ _ => pure false

private theorem constFalseEnv_isPPT {n : ℕ} {In Out AdvQ AdvR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR) :
    (constFalseEnv (n := n) (In := In) (Out := Out) (AdvQ := AdvQ) (AdvR := AdvR)).IsPPT
      party adv :=
  (ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBool) false).isOraclePPTOn.congr
    fun _ _ _ _ => by
      simp only [constFalseEnv, ProbOracleComp.lowerWith_pure]

private def trivialHetHybrid (m : ℕ) (SubIn SubOut : Fin m → Type) :
    HetMultiHybridProtocol m 1 Bool Bool Unit Unit SubIn SubOut := fun _ _ => {
  State := Unit
  init := pure ()
  handle
    | .inl _ => fun _ => pure (none, ())
    | .inr () => fun _ => pure ((), ()) }

private theorem trivialHetHybrid_isPPT (m : ℕ) (SubIn SubOut : Fin m → Type)
    (party : WordPort (Fin 1 × Bool) (Option Bool))
    (subParty : (j : Fin m) → WordPort (Fin 1 × SubIn j) (Option (SubOut j))) :
    (trivialHetHybrid m SubIn SubOut).IsPPT party unitPort subParty := by
  let iIn := hetMultiPartyInterface subParty
  let iOut := WordInterface.protocol party unitPort
  refine ⟨{
    codec := fun _ _ => unitStateCodec
    init := isPPTOn_unitInit 1
    normalize := computable_unitNormalize 1
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    handle := IsOraclePPTOn.finite_cases (Operation := iIn.Channel)
      (tagEncoding := encFinite iOut.Channel)
      (tag := fun x : PPTParam 1 × (iOut.Channel × List Bool) × List Bool => x.2.1.1)
      (branch := fun ch x => wordHandle (trivialHetHybrid m SubIn SubOut) iIn iOut
        (fun _ _ => unitStateCodec) x.1 (ch, x.2.1.2) x.2.2)
      (by
        unfold encHandlerCall
        realize_ppt)
      (fun
        | .inl () => (isOraclePPTOn_constUnitStep (n := 1) iIn (Ch := iOut.Channel)
            (party.reply none)).congr fun _ _ _ _ => by
              simp only [wordHandle, trivialHetHybrid, iOut, WordInterface.protocol,
                WordInterface.sum, WordInterface.net, StateT.run, ProbOracleComp.lowerWith_pure,
                map_pure]
              rfl
        | .inr () => (isOraclePPTOn_constUnitStep (n := 1) iIn (Ch := iOut.Channel)
            (unitPort.reply ())).congr fun _ _ _ _ => by
              simp only [wordHandle, trivialHetHybrid, iOut, WordInterface.protocol,
                WordInterface.sum, WordInterface.net, StateT.run, ProbOracleComp.lowerWith_pure,
                map_pure]
              rfl)
    preserve := fun _ _ _ _ hres => by
      obtain ⟨⟨_, ⟨⟩⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      exact le_rfl }⟩

private theorem trivialHetHybrid_replyBounded (m : ℕ) (SubIn SubOut : Fin m → Type)
    (party : WordPort (Fin 1 × Bool) (Option Bool))
    (subParty : (j : Fin m) → WordPort (Fin 1 × SubIn j) (Option (SubOut j))) :
    Machine.IsReplyBounded (trivialHetHybrid m SubIn SubOut)
      (hetMultiPartyInterface subParty) (WordInterface.protocol party unitPort) := by
  refine ⟨fun _ => (party.reply none).length + (unitPort.reply ()).length, PolyBounded.const _,
    fun _ q _ ⟨rx, _⟩ hx => ?_⟩
  rcases q with ⟨_, _⟩ | ⟨⟩
  · simp only [trivialHetHybrid, StateT.run, ProbOracleComp.lowerWith_pure] at hx
    obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
    change (party.reply none).length ≤ (party.reply none).length + (unitPort.reply ()).length
    omega
  · simp only [trivialHetHybrid, StateT.run, ProbOracleComp.lowerWith_pure] at hx
    obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
    change (unitPort.reply ()).length ≤ (party.reply none).length + (unitPort.reply ()).length
    omega

private def idleProto {n : ℕ} (In Out NQ NR : Type) (nr₀ : NR) :
    Protocol n In Out NQ NR := fun _ _ => {
  State := Unit
  init := pure ()
  handle
    | .inl _ => fun _ => pure (none, ())
    | .inr _ => fun _ => pure (nr₀, ()) }

private theorem idleProto_isPPT {n : ℕ} (In Out NQ NR : Type) (nr₀ : NR)
    (party : WordPort (Fin n × In) (Option Out)) (nq : WordPort NQ NR) :
    (idleProto (n := n) In Out NQ NR nr₀).IsPPT party nq := by
  let iOut := WordInterface.protocol party nq
  refine ⟨{
    codec := fun _ _ => unitStateCodec
    init := isPPTOn_unitInit n
    normalize := computable_unitNormalize n
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    handle := IsOraclePPTOn.finite_cases (Operation := WordInterface.empty.Channel)
      (tagEncoding := encFinite iOut.Channel)
      (tag := fun x : PPTParam n × (iOut.Channel × List Bool) × List Bool => x.2.1.1)
      (branch := fun ch x => wordHandle (idleProto (n := n) In Out NQ NR nr₀)
        WordInterface.empty iOut (fun _ _ => unitStateCodec) x.1 (ch, x.2.1.2) x.2.2)
      (by
        unfold encHandlerCall
        realize_ppt)
      (fun
        | .inl () => (isOraclePPTOn_constUnitStep (n := n) WordInterface.empty
            (Ch := iOut.Channel) (party.reply none)).congr fun _ _ _ _ => by
              simp only [wordHandle, idleProto, iOut, WordInterface.protocol, WordInterface.sum,
                WordInterface.net, StateT.run, ProbOracleComp.lowerWith_pure, map_pure]
              rfl
        | .inr () => (isOraclePPTOn_constUnitStep (n := n) WordInterface.empty
            (Ch := iOut.Channel) (nq.reply nr₀)).congr fun _ _ _ _ => by
              simp only [wordHandle, idleProto, iOut, WordInterface.protocol, WordInterface.sum,
                WordInterface.net, StateT.run, ProbOracleComp.lowerWith_pure, map_pure]
              rfl)
    preserve := fun _ _ _ _ hres => by
      obtain ⟨⟨_, ⟨⟩⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      exact le_rfl }⟩

private theorem idleProto_replyBounded {n : ℕ} (In Out NQ NR : Type) (nr₀ : NR)
    (party : WordPort (Fin n × In) (Option Out)) (nq : WordPort NQ NR) :
    Machine.IsReplyBounded (idleProto (n := n) In Out NQ NR nr₀)
      WordInterface.empty (WordInterface.protocol party nq) := by
  refine ⟨fun _ => (party.reply none).length + (nq.reply nr₀).length, PolyBounded.const _,
    fun _ q _ ⟨rx, _⟩ hx => ?_⟩
  rcases q with ⟨_, _⟩ | _
  · simp only [idleProto, StateT.run, ProbOracleComp.lowerWith_pure] at hx
    obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
    change (party.reply none).length ≤ (party.reply none).length + (nq.reply nr₀).length
    omega
  · simp only [idleProto, StateT.run, ProbOracleComp.lowerWith_pure] at hx
    obtain ⟨hrx, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
    change (nq.reply rx).length ≤ (party.reply none).length + (nq.reply nr₀).length
    rw [hrx]
    omega

private theorem execMachine_idleProto_dummy_isPPT {n : ℕ} (In Out NQ NR : Type) (nr₀ : NR)
    (party : WordPort (Fin n × In) (Option Out)) (nq : WordPort NQ NR) :
    SSP.Package.IsPPT (fun κ => execMachine (idleProto (n := n) In Out NQ NR nr₀)
        (dummyAdversary n _ _) κ ∅)
      WordInterface.empty (WordInterface.exec party (WordPort.sum party nq)) ∧
    SSP.Package.IsReplyBounded (fun κ => execMachine (idleProto (n := n) In Out NQ NR nr₀)
        (dummyAdversary n _ _) κ ∅)
      WordInterface.empty (WordInterface.exec party (WordPort.sum party nq)) := by
  let P := idleProto (n := n) In Out NQ NR nr₀
  let iOut := WordInterface.exec party (WordPort.sum party nq)
  let codec : WordCodec (PUnit × Unit) :=
    { enc := ⟨fun _ => [], fun ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ _ => rfl⟩
      decode := fun _ => (PUnit.unit, ())
      decode_enc := fun ⟨⟨⟩, ⟨⟩⟩ => rfl }
  have hnetBranch : IsOraclePPTOn (Operation := WordInterface.empty.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
      fun x => wordHandle (n := 0)
        (fun κ _ => execMachine P (dummyAdversary n _ _) κ ∅)
        WordInterface.empty iOut (fun _ _ => codec) x.1 (.inr (), x.2.1.2) x.2.2 := by
    have hhead : ComputableInPolyTime
        (fun x : PPTParam 0 × (iOut.Channel × List Bool) × List Bool => x.2.1.2.headD false)
        (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBool := by
      unfold encHandlerCall
      realize_ppt
    have htrue : IsOraclePPTOn (Operation := WordInterface.empty.Channel)
        (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
        (fun _ => pure (true :: nq.reply nr₀, [])) :=
      (ComputableInPolyTime.const (true :: nq.reply nr₀, [])).isOraclePPTOn
    have hfalse : IsOraclePPTOn (Operation := WordInterface.empty.Channel)
        (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
        (fun _ => pure (false :: party.reply none, [])) :=
      (ComputableInPolyTime.const (false :: party.reply none, [])).isOraclePPTOn
    refine (IsOraclePPTOn.cond hhead htrue hfalse).congr fun x _ _ _ => ?_
    dsimp only [wordHandle, execMachine, Machine.comp, liftAdversary, dummyAdversary,
      Machine.liftRight, Machine.id, corruptRouter, P, idleProto, iOut, WordInterface.exec,
      WordInterface.protocol, WordInterface.sum, WordInterface.net, WordPort.sum,
      WordPort.ofDecoder, Decoder.sum, StateT.run, StateT.lift, codec]
    cases hw : x.2.1.2.headD false
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [↓reduceIte]
      rfl
  refine ⟨⟨{
    codec := fun _ _ => codec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 0) (encOut := encBits) []).isPPTOn
      |>.congr fun _ => by
        dsimp only [execMachine, Machine.comp, liftAdversary, dummyAdversary, Machine.liftRight,
          Machine.id, corruptRouter, P, idleProto, codec]
        simp only [pure_bind]
        rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    handle := IsOraclePPTOn.finite_cases (Operation := WordInterface.empty.Channel)
      (tagEncoding := encFinite iOut.Channel)
      (tag := fun x : PPTParam 0 × (iOut.Channel × List Bool) × List Bool => x.2.1.1)
      (branch := fun ch x => wordHandle (n := 0)
        (fun κ _ => execMachine P (dummyAdversary n _ _) κ ∅)
        WordInterface.empty iOut (fun _ _ => codec) x.1 (ch, x.2.1.2) x.2.2)
      (by
        unfold encHandlerCall
        realize_ppt)
      (fun
        | .inl () => (ComputableInPolyTime.const (party.reply none, [])).isOraclePPTOn.congr
            fun _ _ _ _ => rfl
        | .inr () => hnetBranch)
    preserve := fun _ _ _ _ hres => by
      obtain ⟨⟨_, ⟨⟨⟩, ⟨⟩⟩⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      exact le_rfl }⟩, ?_⟩
  refine ⟨fun _ => (party.reply none).length + (nq.reply nr₀).length + 2, PolyBounded.const _,
    fun _ q _ ⟨rx, _⟩ hx => ?_⟩
  rcases q with ⟨_, _⟩ | (⟨_, _⟩ | _)
  · obtain ⟨hrx, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
    change (party.reply rx).length ≤ (party.reply none).length + (nq.reply nr₀).length + 2
    rw [hrx]
    change (party.reply none).length ≤ (party.reply none).length + (nq.reply nr₀).length + 2
    omega
  · obtain ⟨hrx, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
    change ((WordPort.sum party nq).reply rx).length ≤
      (party.reply none).length + (nq.reply nr₀).length + 2
    rw [hrx]
    change (false :: party.reply none).length ≤ _
    simp only [List.length_cons]
    omega
  · obtain ⟨hrx, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
    change ((WordPort.sum party nq).reply rx).length ≤
      (party.reply none).length + (nq.reply nr₀).length + 2
    rw [hrx]
    change (true :: nq.reply nr₀).length ≤ _
    simp only [List.length_cons]
    omega

/-- `m = 0` boundary witness for `negligible_advantage_composeHetFamily_of_isPPT`. -/
theorem witness_composeHetFamily_zero_isPPT :
    let π0 : (j : Fin 0) → Protocol 1 (Fin.elim0 j) (Fin.elim0 j) (Fin.elim0 j) (Fin.elim0 j) :=
      fun j => j.elim0
    let S0 : (j : Fin 0) →
        Adversary 1 (RoutedNetQ 1 (Fin.elim0 j) (Fin.elim0 j))
          (RoutedNetR (Fin.elim0 j) (Fin.elim0 j))
          (RoutedNetQ 1 (Fin.elim0 j) (Fin.elim0 j))
          (RoutedNetR (Fin.elim0 j) (Fin.elim0 j)) :=
      fun j => j.elim0
    Negligible (fun κ =>
      advantage
        (composeHetFamily (trivialHetHybrid 0 Fin.elim0 Fin.elim0) π0)
        (composeHetFamily (trivialHetHybrid 0 Fin.elim0 Fin.elim0) π0)
        (dummyAdversary 1 _ _) (hetMultiHybridSim S0) ∅ constFalseEnv κ []) := by
  let party1 := partyPort 1 Bool Bool Decoder.bool Decoder.bool
  exact negligible_advantage_composeHetFamily_of_isPPT
    (party := party1) (net := unitPort) (subParty := fun j : Fin 0 => j.elim0)
    (nq₁ := fun j : Fin 0 => j.elim0) ∅
    (computable_partyPort_fst 1 Bool Bool Decoder.bool Decoder.bool)
    (fun j => j.elim0)
    (constFalseEnv_isPPT _ _)
    (trivialHetHybrid_isPPT 0 _ _ _ _)
    (trivialHetHybrid_replyBounded 0 _ _ _ _)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0)

private def hetSubTy : Fin 2 → Type
  | ⟨0, _⟩ => Bool
  | ⟨1, _⟩ => Unit

private def hetNetTy : Fin 2 → Type
  | ⟨0, _⟩ => Unit
  | ⟨1, _⟩ => Bool

private instance : ∀ j : Fin 2, Finite (hetSubTy j)
  | ⟨0, _⟩ => inferInstanceAs (Finite Bool)
  | ⟨1, _⟩ => inferInstanceAs (Finite Unit)

private instance : ∀ j : Fin 2, Finite (hetNetTy j)
  | ⟨0, _⟩ => inferInstanceAs (Finite Unit)
  | ⟨1, _⟩ => inferInstanceAs (Finite Bool)

private noncomputable def hetSubParty :
    (j : Fin 2) → WordPort (Fin 1 × hetSubTy j) (Option (hetSubTy j))
  | ⟨0, _⟩ => partyPort 1 Bool Bool Decoder.bool Decoder.bool
  | ⟨1, _⟩ => partyPort 1 Unit Unit (Decoder.finite Unit) (Decoder.finite Unit)

private noncomputable def hetSubNet : (j : Fin 2) → WordPort (hetNetTy j) (hetNetTy j)
  | ⟨0, _⟩ => unitPort
  | ⟨1, _⟩ => boolPort

private def hetProto : (j : Fin 2) → Protocol 1 (hetSubTy j) (hetSubTy j) (hetNetTy j) (hetNetTy j)
  | ⟨0, _⟩ => idleProto Bool Bool Unit Unit ()
  | ⟨1, _⟩ => idleProto Unit Unit Bool Bool false

private def queryHetHybrid : HetMultiHybridProtocol 2 1 Bool Bool Unit Unit hetSubTy hetSubTy :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (i, b) => fun _ =>
          (fun out : Option Bool => (out, ())) <$>
            ProbOracleComp.query (spec := hetMultiPartySpec 2 1 hetSubTy hetSubTy) ⟨0, i, !b⟩
      | .inr () => fun _ =>
          (fun _ => ((), ())) <$>
            ProbOracleComp.query (spec := hetMultiPartySpec 2 1 hetSubTy hetSubTy) ⟨1, 0, ()⟩ }

private theorem queryHetHybrid_isPPT :
    queryHetHybrid.IsPPT
      (partyPort 1 Bool Bool Decoder.bool Decoder.bool) unitPort hetSubParty := by
  let party1 := partyPort 1 Bool Bool Decoder.bool Decoder.bool
  let iIn := hetMultiPartyInterface hetSubParty
  let iOut := WordInterface.protocol party1 unitPort
  have hpartyQ := party1.queryDecoder.computableInPolyTime
  have hpartyBranch : IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 1) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
      fun x => wordHandle queryHetHybrid iIn iOut (fun _ _ => unitStateCodec) x.1
        (.inl (), x.2.1.2) x.2.2 := by
    have hreq : ComputableInPolyTime
        (fun x : PPTParam 1 × (iOut.Channel × List Bool) × List Bool =>
          let p := party1.queryDecoder.decode x.2.1.2
          (hetSubParty 0).query (p.1, !p.2))
        (encHandlerCall (encPPTParam 1) (encFinite iOut.Channel) encBits) encBits := by
      have hf : ComputableInPolyTime (fun p : Fin 1 × Bool => (hetSubParty 0).query (p.1, !p.2))
          party1.query encBits :=
        ComputableInPolyTime.of_finite (encIn := party1.query) (encOut := encBits) _
      have harg : ComputableInPolyTime
          (fun x : PPTParam 1 × (iOut.Channel × List Bool) × List Bool =>
            party1.queryDecoder.decode x.2.1.2)
          (encHandlerCall (encPPTParam 1) (encFinite iOut.Channel) encBits) party1.query := by
        unfold encHandlerCall
        realize_ppt
      exact hf.comp harg
    have hq : IsOraclePPTOn (Operation := iIn.Channel)
        (encHandlerCall (encPPTParam 1) (encFinite iOut.Channel) encBits) encBits
        fun x =>
          let p := party1.queryDecoder.decode x.2.1.2
          iIn.reply ⟨0, p.1, !p.2⟩ <$>
            ProbOracleComp.lowerWith iIn x.1.replyBound
              (ProbOracleComp.query (spec := hetMultiPartySpec 2 1 hetSubTy hetSubTy)
                ⟨0, p.1, !p.2⟩) :=
      iIn.isOraclePPTOn_lowerWith_query
        (ComputableInPolyTime.const (encOut := encFinite iIn.Channel) (0 : Fin 2))
        hreq (by unfold encHandlerCall; realize_ppt)
    have hpost : ComputableInPolyTime
        (fun z : (PPTParam 1 × (iOut.Channel × List Bool) × List Bool) × List Bool =>
          (z.2, unitStateCodec.enc ()))
        (encProd (encHandlerCall (encPPTParam 1) (encFinite iOut.Channel) encBits) encBits)
        (encProd encBits encBits) := by
      unfold encHandlerCall
      realize_ppt
    exact (hq.map_with (f := fun _ repW => (repW, unitStateCodec.enc ())) hpost).congr
      fun x _ _ _ => by
        dsimp only [wordHandle, queryHetHybrid, iIn, iOut, WordInterface.protocol,
          WordInterface.sum, WordInterface.net, hetMultiPartyInterface, StateT.run]
        simp only [ProbOracleComp.lowerWith]
        rfl
  have hnetBranch : IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 1) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
      fun x => wordHandle queryHetHybrid iIn iOut (fun _ _ => unitStateCodec) x.1
        (.inr (), x.2.1.2) x.2.2 := by
    have hq : IsOraclePPTOn (Operation := iIn.Channel)
        (encHandlerCall (encPPTParam 1) (encFinite iOut.Channel) encBits) encBits
        fun x =>
          iIn.reply ⟨1, 0, ()⟩ <$>
            ProbOracleComp.lowerWith iIn x.1.replyBound
              (ProbOracleComp.query (spec := hetMultiPartySpec 2 1 hetSubTy hetSubTy)
                ⟨1, 0, ()⟩) :=
      iIn.isOraclePPTOn_lowerWith_query
        (ComputableInPolyTime.const (encOut := encFinite iIn.Channel) (1 : Fin 2))
        (ComputableInPolyTime.const ((hetSubParty 1).query (0, ())))
        (by unfold encHandlerCall; realize_ppt)
    have hpost : ComputableInPolyTime
        (fun _ : (PPTParam 1 × (iOut.Channel × List Bool) × List Bool) × List Bool =>
          (unitPort.reply (), unitStateCodec.enc ()))
        (encProd (encHandlerCall (encPPTParam 1) (encFinite iOut.Channel) encBits) encBits)
        (encProd encBits encBits) :=
      ComputableInPolyTime.const _
    exact (hq.map_with (f := fun _ _ => (unitPort.reply (), unitStateCodec.enc ())) hpost).congr
      fun x _ _ _ => by
        dsimp only [wordHandle, queryHetHybrid, iIn, iOut, WordInterface.protocol,
          WordInterface.sum, WordInterface.net, hetMultiPartyInterface, StateT.run]
        simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, Functor.map_map]
        rfl
  refine ⟨{
    codec := fun _ _ => unitStateCodec
    init := isPPTOn_unitInit 1
    normalize := computable_unitNormalize 1
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    handle := IsOraclePPTOn.finite_cases (Operation := iIn.Channel)
      (tagEncoding := encFinite iOut.Channel)
      (tag := fun x : PPTParam 1 × (iOut.Channel × List Bool) × List Bool => x.2.1.1)
      (branch := fun ch x => wordHandle queryHetHybrid iIn iOut (fun _ _ => unitStateCodec) x.1
        (ch, x.2.1.2) x.2.2)
      (by unfold encHandlerCall; realize_ppt)
      (fun | .inl () => hpartyBranch | .inr () => hnetBranch)
    preserve := fun _ _ _ _ hres => by
      obtain ⟨⟨_, ⟨⟩⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      exact le_rfl }⟩

private theorem queryHetHybrid_replyBounded :
    Machine.IsReplyBounded queryHetHybrid (hetMultiPartyInterface hetSubParty)
      (WordInterface.protocol (partyPort 1 Bool Bool Decoder.bool Decoder.bool) unitPort) := by
  refine ⟨fun _ => 2 + (unitPort.reply ()).length, PolyBounded.const _, fun _ q _ ⟨rx, _⟩ _ => ?_⟩
  rcases q with ⟨_, _⟩ | ⟨⟩
  · change (encSilentOption encBool rx).length ≤ 2 + (unitPort.reply ()).length
    rcases rx with _ | (_ | _) <;> simp [encSilentOption_none, encSilentOption_some]
  · change (unitPort.reply ()).length ≤ 2 + (unitPort.reply ()).length
    omega

private def probeHetExtract :
    RoutedNetR Bool (Unit ⊕ ((j : Fin 2) × RoutedNetR (hetSubTy j) (hetNetTy j))) → Bool
  | .inr (.inr ⟨⟨1, _⟩, .inr b'⟩) => b'
  | _ => false

private def probeHetEnv : Environment 1 Bool Bool
    (RoutedNetQ 1 Bool (HetMultiNetQ 2 Unit fun j => RoutedNetQ 1 (hetSubTy j) (hetNetTy j)))
    (RoutedNetR Bool (Unit ⊕ ((j : Fin 2) × RoutedNetR (hetSubTy j) (hetNetTy j)))) :=
  fun _ z =>
    probeHetExtract <$>
      ProbOracleComp.query
        (spec := execSpec 1 Bool Bool
          (RoutedNetQ 1 Bool (HetMultiNetQ 2 Unit fun j => RoutedNetQ 1 (hetSubTy j) (hetNetTy j)))
          (RoutedNetR Bool (Unit ⊕ ((j : Fin 2) × RoutedNetR (hetSubTy j) (hetNetTy j)))))
        (.inr (.inr (.sub 1 (.inr (z.headD false)))))

private theorem probeHetEnv_isPPT :
    let party1 := partyPort 1 Bool Bool Decoder.bool Decoder.bool
    probeHetEnv.IsPPT party1
      (WordPort.sum party1 (WordPort.hetMultiNet unitPort fun j =>
        WordPort.sum (hetSubParty j) (hetSubNet j))) := by
  let party1 := partyPort 1 Bool Bool Decoder.bool Decoder.bool
  let outerNet := WordPort.sum party1 (WordPort.hetMultiNet unitPort fun j =>
    WordPort.sum (hetSubParty j) (hetSubNet j))
  let iE := WordInterface.exec party1 outerNet
  let qf (e : EnvParam) :
      (Fin 1 × Bool) ⊕ RoutedNetQ 1 Bool
        (HetMultiNetQ 2 Unit fun j => RoutedNetQ 1 (hetSubTy j) (hetNetTy j)) :=
    .inr (.inr (.sub 1 (.inr (e.aux.headD false))))
  have hreq : ComputableInPolyTime (fun e : EnvParam => iE.request (qf e)) encEnvParam encBits := by
    refine (ComputableInPolyTime.ite
      (c := fun e : EnvParam => e.aux.headD false)
      (by realize_ppt)
      (ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBits)
        (outerNet.query (.inr (.sub 1 (.inr true)))))
      (ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBits)
        (outerNet.query (.inr (.sub 1 (.inr false)))))).of_enc_eq fun e => ?_
    cases hb : e.aux.headD false <;> simp only [qf, hb] <;> rfl
  have hq : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits
      (fun e => iE.reply (qf e) <$>
        ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query
            (spec := execSpec 1 Bool Bool
              (RoutedNetQ 1 Bool
                (HetMultiNetQ 2 Unit fun j => RoutedNetQ 1 (hetSubTy j) (hetNetTy j)))
              (RoutedNetR Bool (Unit ⊕ ((j : Fin 2) × RoutedNetR (hetSubTy j) (hetNetTy j)))))
            (qf e))) :=
    iE.isOraclePPTOn_lowerWith_query
      (ComputableInPolyTime.const (encOut := encFinite iE.Channel) (.inr ())) hreq (by realize_ppt)
  have hpost : ComputableInPolyTime
      (fun w : List Bool => probeHetExtract (outerNet.replyDecoder.decode w))
      encBits encBool :=
    (ComputableInPolyTime.of_finite (encIn := outerNet.reply) (encOut := encBool)
      probeHetExtract).comp outerNet.replyDecoder.computableInPolyTime
  exact (hq.map hpost).congr fun e _ _ _ =>
    congrArg (fun p => ProbOracleComp.runWith _ p _) (by
      dsimp only [probeHetEnv, ProbOracleComp.lowerWith]
      refine (Functor.map_map _ _ _).trans ?_
      refine (congrArg (· <$> _) (funext fun r => ?_)).trans
        (ProbOracleComp.simulate_map (iE.lowerQuery e.replyBound) probeHetExtract
          (ProbOracleComp.query
            (spec := execSpec 1 Bool Bool
              (RoutedNetQ 1 Bool
                (HetMultiNetQ 2 Unit fun j => RoutedNetQ 1 (hetSubTy j) (hetNetTy j)))
              (RoutedNetR Bool (Unit ⊕ ((j : Fin 2) × RoutedNetR (hetSubTy j) (hetNetTy j)))))
            (qf e))).symm
      exact congrArg probeHetExtract (outerNet.replyDecoder.decode_enc r))

/-- Genuinely heterogeneous `m = 2` witness (`Bool`/`Unit` session types) with query-issuing
`queryHetHybrid` and `probeHetEnv` exercising `WordPort.hetMultiNet`,
`Environment.IsPPT.hetSessionHopEnv` (at `j₀ = 0` and `j₀ = 1`), and
`negligible_advantage_composeHetFamily_of_isPPT`. -/
theorem witness_hetMultiSession_two_isPPT :
    let S : (j : Fin 2) →
        Adversary 1 (RoutedNetQ 1 (hetSubTy j) (hetNetTy j))
          (RoutedNetR (hetSubTy j) (hetNetTy j))
          (RoutedNetQ 1 (hetSubTy j) (hetNetTy j))
          (RoutedNetR (hetSubTy j) (hetNetTy j)) :=
      fun _ => dummyAdversary 1 _ _
    (hetSessionHopEnv ∅ queryHetHybrid hetProto hetProto S probeHetEnv 0).IsPPT
      (hetSubParty 0) (WordPort.sum (hetSubParty 0) (hetSubNet 0)) ∧
    (hetSessionHopEnv ∅ queryHetHybrid hetProto hetProto S probeHetEnv 1).IsPPT
      (hetSubParty 1) (WordPort.sum (hetSubParty 1) (hetSubNet 1)) ∧
    Negligible (fun κ =>
      advantage (composeHetFamily queryHetHybrid hetProto)
        (composeHetFamily queryHetHybrid hetProto)
        (dummyAdversary 1 _ _) (hetMultiHybridSim S) ∅ probeHetEnv κ []) := by
  let party1 := partyPort 1 Bool Bool Decoder.bool Decoder.bool
  let S : (j : Fin 2) →
      Adversary 1 (RoutedNetQ 1 (hetSubTy j) (hetNetTy j))
        (RoutedNetR (hetSubTy j) (hetNetTy j))
        (RoutedNetQ 1 (hetSubTy j) (hetNetTy j))
        (RoutedNetR (hetSubTy j) (hetNetTy j)) :=
    fun _ => dummyAdversary 1 _ _
  have hparty1 := computable_partyPort_fst 1 Bool Bool Decoder.bool Decoder.bool
  have hsubParty : ∀ j : Fin 2,
      ComputableInPolyTime (fun w => ((hetSubParty j).queryDecoder.decode w).1)
        encBits (encFinite (Fin 1)) := fun j => by
    fin_cases j
    · exact computable_partyPort_fst 1 Bool Bool Decoder.bool Decoder.bool
    · exact computable_partyPort_fst 1 Unit Unit (Decoder.finite Unit) (Decoder.finite Unit)
  have hπ : ∀ j : Fin 2, (hetProto j).IsPPT (hetSubParty j) (hetSubNet j) := fun j => by
    fin_cases j
    · exact idleProto_isPPT Bool Bool Unit Unit () _ _
    · exact idleProto_isPPT Unit Unit Bool Bool false _ _
  have hπR : ∀ j : Fin 2, Machine.IsReplyBounded (hetProto j) WordInterface.empty
      (WordInterface.protocol (hetSubParty j) (hetSubNet j)) := fun j => by
    fin_cases j
    · exact idleProto_replyBounded Bool Bool Unit Unit () _ _
    · exact idleProto_replyBounded Unit Unit Bool Bool false _ _
  have hφS : ∀ j : Fin 2,
      SSP.Package.IsPPT (fun κ => execMachine (hetProto j) (S j) κ ∅) WordInterface.empty
        (WordInterface.exec (hetSubParty j) (WordPort.sum (hetSubParty j) (hetSubNet j))) :=
    fun j => by
      fin_cases j
      · exact (execMachine_idleProto_dummy_isPPT Bool Bool Unit Unit () _ _).1
      · exact (execMachine_idleProto_dummy_isPPT Unit Unit Bool Bool false _ _).1
  have hφSR : ∀ j : Fin 2,
      SSP.Package.IsReplyBounded (fun κ => execMachine (hetProto j) (S j) κ ∅) WordInterface.empty
        (WordInterface.exec (hetSubParty j) (WordPort.sum (hetSubParty j) (hetSubNet j))) :=
    fun j => by
      fin_cases j
      · exact (execMachine_idleProto_dummy_isPPT Bool Bool Unit Unit () _ _).2
      · exact (execMachine_idleProto_dummy_isPPT Unit Unit Bool Bool false _ _).2
  refine ⟨
    probeHetEnv_isPPT.hetSessionHopEnv ∅ 0 hparty1 (fun j _ => hsubParty j)
      queryHetHybrid_isPPT queryHetHybrid_replyBounded
      (fun j _ => hπ j) (fun j _ => hπR j) (fun j _ => hφS j) (fun j _ => hφSR j),
    probeHetEnv_isPPT.hetSessionHopEnv ∅ 1 hparty1 (fun j _ => hsubParty j)
      queryHetHybrid_isPPT queryHetHybrid_replyBounded
      (fun j _ => hπ j) (fun j _ => hπR j) (fun j _ => hφS j) (fun j _ => hφSR j),
    negligible_advantage_composeHetFamily_of_isPPT ∅ hparty1 hsubParty probeHetEnv_isPPT
      queryHetHybrid_isPPT queryHetHybrid_replyBounded hπ hπR hφS hφSR
      (fun j D _ => by
        have h0 : (fun κ => advantage (hetProto j) (hetProto j) (dummyAdversary 1 _ _) (S j) ∅
            D κ []) = fun _ => 0 := funext fun κ => by
          dsimp only [S, advantage]
          exact Game.advantage_self _
        rw [h0]
        exact negligible_zero)⟩

/-! ### 4. Dynamic-SID multi-session witness (`SID = ℕ`, `b = 2`, `dyadicSize 3 = 4`) -/

private def queryDynHybrid : DynHybridProtocol ℕ 2 Bool Bool Unit Unit Bool Bool := fun _ _ => {
  State := Unit
  init := pure ()
  handle
    | .inl (i, b) => fun _ =>
        (fun out : Option Bool => (out, ())) <$>
          ProbOracleComp.query (spec := dynPartySpec ℕ 2 Bool Bool)
            ⟨if b then 1 else 0, i, !b⟩
    | .inr () => fun _ => pure ((), ()) }

private theorem queryDynHybrid_isPPT :
    queryDynHybrid.IsPPT Decoder.unary party2Bool unitPort party2Bool := by
  let dynPort := WordPort.dynParty Decoder.unary party2Bool
  let iIn := WordInterface.net dynPort
  let iOut := WordInterface.protocol party2Bool unitPort
  have hpartyQ := party2Bool.queryDecoder.computableInPolyTime
  have hpartyBranch : IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 2) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
      fun x => wordHandle queryDynHybrid iIn iOut (fun _ _ => unitStateCodec) x.1
        (.inl (), x.2.1.2) x.2.2 := by
    have hreq : ComputableInPolyTime
        (fun x : PPTParam 2 × (iOut.Channel × List Bool) × List Bool =>
          let p := party2Bool.queryDecoder.decode x.2.1.2
          dynPort.query ⟨if p.2 then 1 else 0, p.1, !p.2⟩)
        (encHandlerCall (encPPTParam 2) (encFinite iOut.Channel) encBits) encBits := by
      have hf : ComputableInPolyTime
          (fun p : Fin 2 × Bool => dynPort.query ⟨if p.2 then 1 else 0, p.1, !p.2⟩)
          party2Bool.query encBits :=
        ComputableInPolyTime.of_finite (encIn := party2Bool.query) (encOut := encBits) _
      have harg : ComputableInPolyTime
          (fun x : PPTParam 2 × (iOut.Channel × List Bool) × List Bool =>
            party2Bool.queryDecoder.decode x.2.1.2)
          (encHandlerCall (encPPTParam 2) (encFinite iOut.Channel) encBits) party2Bool.query := by
        unfold encHandlerCall
        realize_ppt
      exact hf.comp harg
    have hq : IsOraclePPTOn (Operation := iIn.Channel)
        (encHandlerCall (encPPTParam 2) (encFinite iOut.Channel) encBits) encBits
        fun x =>
          let p := party2Bool.queryDecoder.decode x.2.1.2
          iIn.reply ⟨if p.2 then 1 else 0, p.1, !p.2⟩ <$>
            ProbOracleComp.lowerWith iIn x.1.replyBound
              (ProbOracleComp.query (spec := dynPartySpec ℕ 2 Bool Bool)
                ⟨if p.2 then 1 else 0, p.1, !p.2⟩) :=
      iIn.isOraclePPTOn_lowerWith_query
        (ComputableInPolyTime.const ()) hreq (by unfold encHandlerCall; realize_ppt)
    have hpost : ComputableInPolyTime
        (fun z : (PPTParam 2 × (iOut.Channel × List Bool) × List Bool) × List Bool =>
          (z.2, unitStateCodec.enc ()))
        (encProd (encHandlerCall (encPPTParam 2) (encFinite iOut.Channel) encBits) encBits)
        (encProd encBits encBits) := by
      unfold encHandlerCall
      realize_ppt
    exact (hq.map_with (f := fun _ repW => (repW, unitStateCodec.enc ())) hpost).congr
      fun x _ _ _ => by
        dsimp only [wordHandle, queryDynHybrid, iIn, iOut, WordInterface.protocol,
          WordInterface.sum, WordInterface.net, dynPort, WordPort.dynParty, WordPort.ofEquiv,
          WordPort.ofDecoder, Decoder.mapEquiv, Decoder.map, StateT.run]
        simp only [ProbOracleComp.lowerWith]
        rfl
  have hnetBranch : IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 2) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
      fun x => wordHandle queryDynHybrid iIn iOut (fun _ _ => unitStateCodec) x.1
        (.inr (), x.2.1.2) x.2.2 :=
    (isOraclePPTOn_constUnitStep (n := 2) iIn (Ch := iOut.Channel) (unitPort.reply ())).congr
      fun _ _ _ _ => by
        simp only [wordHandle, queryDynHybrid, iOut, WordInterface.protocol, WordInterface.sum,
          WordInterface.net, StateT.run]
        rfl
  refine ⟨{
    codec := fun _ _ => unitStateCodec
    init := isPPTOn_unitInit 2
    normalize := computable_unitNormalize 2
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    handle := IsOraclePPTOn.finite_cases (Operation := iIn.Channel)
      (tagEncoding := encFinite iOut.Channel)
      (tag := fun x : PPTParam 2 × (iOut.Channel × List Bool) × List Bool => x.2.1.1)
      (branch := fun ch x => wordHandle queryDynHybrid iIn iOut
        (fun _ _ => unitStateCodec) x.1 (ch, x.2.1.2) x.2.2)
      (by unfold encHandlerCall; realize_ppt)
      (fun | .inl () => hpartyBranch | .inr () => hnetBranch)
    preserve := fun _ _ _ _ hres => by
      obtain ⟨⟨_, ⟨⟩⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      exact le_rfl }⟩

private theorem queryDynHybrid_replyBounded :
    Machine.IsReplyBounded queryDynHybrid
      (WordInterface.net (WordPort.dynParty Decoder.unary party2Bool))
      (WordInterface.protocol party2Bool unitPort) := by
  refine ⟨fun _ => 2 + (unitPort.reply ()).length, PolyBounded.const _, fun _ q _ ⟨rx, _⟩ _ => ?_⟩
  rcases q with ⟨_, _⟩ | ⟨⟩
  · change (encSilentOption encBool rx).length ≤ 2 + (unitPort.reply ()).length
    rcases rx with _ | (_ | _) <;> simp [encSilentOption_none, encSilentOption_some]
  · change (unitPort.reply ()).length ≤ 2 + (unitPort.reply ()).length
    omega

private def probeDynExtract : RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit) → Bool
  | .inr (.inr (.inl (some out))) => out
  | _ => false

private def probeDynEnv : Environment 2 Bool Bool
    (RoutedNetQ 2 Bool (DynNetQ ℕ Unit (RoutedNetQ 2 Bool Unit)))
    (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) :=
  fun _ z =>
    probeDynExtract <$>
      ProbOracleComp.query
        (spec := execSpec 2 Bool Bool
          (RoutedNetQ 2 Bool (DynNetQ ℕ Unit (RoutedNetQ 2 Bool Unit)))
          (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
        (.inr (.inr (.sub (if z.headD false then 1 else 0) (.inl (0, z.headD false)))))

private theorem probeDynEnv_isPPT :
    probeDynEnv.IsPPT party2Bool
      (WordPort.sum party2Bool (WordPort.dynNet Decoder.unary unitPort
        (WordPort.sum party2Bool unitPort))) := by
  let outerNet := WordPort.sum party2Bool (WordPort.dynNet Decoder.unary unitPort
    (WordPort.sum party2Bool unitPort))
  let iE := WordInterface.exec party2Bool outerNet
  let qf (e : EnvParam) :
      (Fin 2 × Bool) ⊕ RoutedNetQ 2 Bool (DynNetQ ℕ Unit (RoutedNetQ 2 Bool Unit)) :=
    .inr (.inr (.sub (if e.aux.headD false then 1 else 0) (.inl (0, e.aux.headD false))))
  have hreq : ComputableInPolyTime (fun e : EnvParam => iE.request (qf e)) encEnvParam encBits := by
    refine (ComputableInPolyTime.ite
      (c := fun e : EnvParam => e.aux.headD false)
      (by realize_ppt)
      (ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBits)
        (outerNet.query (.inr (.sub 1 (.inl (0, true))))))
      (ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBits)
        (outerNet.query (.inr (.sub 0 (.inl (0, false))))))).of_enc_eq fun e => ?_
    cases hb : e.aux.headD false <;> simp only [qf, hb] <;> rfl
  have hq : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits
      (fun e => iE.reply (qf e) <$>
        ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query
            (spec := execSpec 2 Bool Bool
              (RoutedNetQ 2 Bool (DynNetQ ℕ Unit (RoutedNetQ 2 Bool Unit)))
              (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
            (qf e))) :=
    iE.isOraclePPTOn_lowerWith_query
      (ComputableInPolyTime.const (encOut := encFinite iE.Channel) (.inr ())) hreq (by realize_ppt)
  have hpost : ComputableInPolyTime
      (fun w : List Bool => probeDynExtract (outerNet.replyDecoder.decode w))
      encBits encBool :=
    (ComputableInPolyTime.of_finite (encIn := outerNet.reply) (encOut := encBool)
      probeDynExtract).comp outerNet.replyDecoder.computableInPolyTime
  exact (hq.map hpost).congr fun e _ _ _ =>
    congrArg (fun p => ProbOracleComp.runWith _ p _) (by
      dsimp only [probeDynEnv, ProbOracleComp.lowerWith]
      refine (Functor.map_map _ _ _).trans ?_
      refine (congrArg (· <$> _) (funext fun r => ?_)).trans
        (ProbOracleComp.simulate_map (iE.lowerQuery e.replyBound) probeDynExtract
          (ProbOracleComp.query
            (spec := execSpec 2 Bool Bool
              (RoutedNetQ 2 Bool (DynNetQ ℕ Unit (RoutedNetQ 2 Bool Unit)))
              (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
            (qf e))).symm
      exact congrArg probeDynExtract (outerNet.replyDecoder.decode_enc r))

/-- Concrete `SID = ℕ`, `b = 2` (`dyadicSize 3 = 4`) non-vacuity and boundary witness with
query-issuing `queryDynHybrid` and `probeDynEnv` exercising `WordPort.dynParty`, `WordPort.dynNet`,
`DynHybridProtocol.IsPPT.absorbDynHybrid`, `advantage_composeDyn_eq_dyadicSize_mul`,
`Environment.IsPPT.dynUniformHopEnv`, and `negligible_advantage_composeDyn_of_isPPT`. -/
theorem witness_dynamicMultiSession_isPPT :
    let π := idleProto (n := 2) Bool Bool Unit Unit ()
    let S := dummyAdversary 2 (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit)
    let b : ℕ → ℕ := fun _ => 2
    Probability.dyadicSize (b 0 + 1) = 4 ∧
    SSP.Distinguisher.IsPPT (absorbDynHybrid ∅ queryDynHybrid probeDynEnv)
      (WordInterface.dynSession Decoder.unary
        (WordInterface.exec party2Bool (WordPort.sum party2Bool unitPort))) ∧
    (dynUniformHopEnv ∅ queryDynHybrid π π S probeDynEnv b).IsPPT
      party2Bool (WordPort.sum party2Bool unitPort) ∧
    advantage (composeDyn queryDynHybrid π) (composeDyn queryDynHybrid π)
      (dummyAdversary 2 _ _) (dynHybridSim S) ∅ probeDynEnv 0 [] =
      (4 : ℝ≥0) * advantage π π (dummyAdversary 2 _ _) S ∅
        (dynUniformHopEnv ∅ queryDynHybrid π π S probeDynEnv b) 0 [] ∧
    Negligible (fun κ =>
      advantage (composeDyn queryDynHybrid π) (composeDyn queryDynHybrid π)
        (dummyAdversary 2 _ _) (dynHybridSim S) ∅ probeDynEnv κ []) := by
  let π := idleProto (n := 2) Bool Bool Unit Unit ()
  let S := dummyAdversary 2 (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit)
  let b : ℕ → ℕ := fun _ => 2
  have hdyadic : Probability.dyadicSize (b 0 + 1) = 4 := by
    dsimp only [b, Probability.dyadicSize]
    decide
  have hparty2 := computable_partyPort_fst 2 Bool Bool Decoder.bool Decoder.bool
  have hπ := idleProto_isPPT (n := 2) Bool Bool Unit Unit () party2Bool unitPort
  have hπR := idleProto_replyBounded (n := 2) Bool Bool Unit Unit () party2Bool unitPort
  have ⟨hφS, hφSR⟩ := execMachine_idleProto_dummy_isPPT (n := 2) Bool Bool Unit Unit ()
    party2Bool unitPort
  have hρ_q : queryDynHybrid.PolyBounded 1 := fun _ _ =>
    ⟨(OracleComp.IsCostBounded.pure _ 0).mono (by simp), fun q _ => by
      rcases q with ⟨i, b⟩ | ⟨⟩
      · exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun _ =>
          (OracleComp.IsCostBounded.pure _ 0).mono (by simp)⟩
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (by simp)⟩
  have hZ_q : probeDynEnv.PolyBounded 1 := fun _ _ =>
    OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun _ =>
      (OracleComp.IsCostBounded.pure _ 0).mono (by simp)⟩
  have hqb : ∀ κ, OracleComp.IsQueryBounded (absorbDynHybrid ∅ queryDynHybrid probeDynEnv κ [])
      (b κ) := fun κ => by
    dsimp only [absorbDynHybrid, probeDynEnv, Machine.link, routeCorrupt, dynHybridWrap,
      hybridWrapWith, DynNetQ.split, StateT.run, StateT.lift]
    simp only [Machine.runFrom_map, Machine.runFrom_query, List.headD_nil, Bool.false_eq_true,
      ↓reduceIte, Functor.map_map]
    exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp [b], fun _ => by
      exact (OracleComp.IsCostBounded.pure _ 0).mono (by simp)⟩
  refine ⟨hdyadic,
    queryDynHybrid_isPPT.absorbDynHybrid Decoder.unary ∅ hparty2 probeDynEnv_isPPT
      queryDynHybrid_replyBounded,
    probeDynEnv_isPPT.dynUniformHopEnv Decoder.unary ∅ (ComputableInPolyTime.const 2)
      hparty2 hparty2 queryDynHybrid_isPPT queryDynHybrid_replyBounded hπ hπR hφS hφSR,
    by
      have heq := advantage_composeDyn_eq_dyadicSize_mul queryDynHybrid π π S ∅ probeDynEnv b 0 []
        (hqb 0)
      rw [hdyadic] at heq
      exact heq,
    negligible_advantage_composeDyn_of_isPPT Decoder.unary ∅ hρ_q hZ_q
      hparty2 hparty2 probeDynEnv_isPPT queryDynHybrid_isPPT queryDynHybrid_replyBounded
      hπ hπR hφS hφSR (fun D _ => by
        have h0 : (fun κ => advantage π π (dummyAdversary 2 _ _) S ∅ D κ []) = fun _ => 0 :=
          funext fun κ => by
            dsimp only [S, advantage]
            exact Game.advantage_self _
        rw [h0]
        exact negligible_zero)⟩

/-! ### 5. Shared `encFinFn`, `WordCodec.Call`, `UC/PPT` multi-session, and kernel witnesses -/

private theorem witness_finFn_helpers :
    (Decoder.finFn 2 Decoder.bool).decode (encFinFn 2 encBool ![true, false]) =
      ![true, false] ∧
    (encFinFn 2 encBool (Function.update ![true, false] 1 true)).length ≤
      (encFinFn 2 encBool ![true, false]).length + 2 * 0 :=
  ⟨(Decoder.finFn 2 Decoder.bool).decode_enc _,
    length_encFinFn_update_le encBool ![true, false] 1 true (by simp)⟩

private theorem witness_polyTime_finFn_and_call :
    ComputableInPolyTime
      (fun x : (Fin 2 → Bool) × (Fin 2 × Bool) => Function.update x.1 x.2.1 x.2.2)
      (encProd (encFinFn 2 encBool) (encProd (encFinEnum (Fin 2)) encBool))
      (encFinFn 2 encBool) ∧
    ComputableInPolyTime (fun i : Fin 3 => i.val) (encFinEnum (Fin 3)) encNat ∧
    ComputableInPolyTime
      (fun c : WordCodec.Call 2 Unit =>
        (c.param, (c.request.channel, c.request.payload), c.stateWord))
      (WordCodec.callEnc (ch := Unit) 2)
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) ∧
    ComputableInPolyTime (WordCodec.Call.param (n := 2) (ch := Unit))
      (WordCodec.callEnc (ch := Unit) 2) (encPPTParam 2) ∧
    ComputableInPolyTime (fun c : WordCodec.Call 2 Unit => c.request.channel)
      (WordCodec.callEnc (ch := Unit) 2) (encFinite Unit) ∧
    ComputableInPolyTime (fun c : WordCodec.Call 2 Unit => c.request.payload)
      (WordCodec.callEnc (ch := Unit) 2) encBits ∧
    ComputableInPolyTime (WordCodec.Call.stateWord (n := 2) (ch := Unit))
      (WordCodec.callEnc (ch := Unit) 2) encBits :=
  ⟨ComputableInPolyTime.finFn_update (.fst _ _)
      ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
      ((ComputableInPolyTime.snd _ _).comp (.snd _ _)),
    ComputableInPolyTime.finVal_bin .id',
    WordCodec.call_to_handler, WordCodec.call_param_pt, WordCodec.call_ch_pt,
    WordCodec.call_pay_pt, WordCodec.call_sw_pt⟩

private noncomputable def homOuterNetPort2 : WordPort (MultiNetQ 2 Unit Bool) (Unit ⊕ Bool) :=
  let qEquiv : MultiNetQ 2 Unit Bool ≃ Unit ⊕ (Fin 2 × Bool) :=
    { toFun := fun | .outer q => .inl q | .sub j q => .inr (j, q)
      invFun := fun | .inl q => .outer q | .inr (j, q) => .sub j q
      left_inv := fun | .outer _ => rfl | .sub _ _ => rfl
      right_inv := fun | .inl _ => rfl | .inr (_, _) => rfl }
  WordPort.ofEquiv qEquiv ((Decoder.finite Unit).sum ((WordPort.finDecoder 2).pair Decoder.bool))
    (Equiv.refl _) ((Decoder.finite Unit).sum Decoder.bool)

private theorem witness_multiSession_wrappers (p : PPTParam 1) (w : List Bool) :
    let certHet := Classical.choice queryHetHybrid_isPPT
    let wrapHet := certHet.hetMultiHybridWrap hetSubNet
    let homParty := partyPort 1 Bool Bool Decoder.bool Decoder.bool
    let homSub := partyPort 1 Bool Bool Decoder.bool Decoder.bool
    let homHybrid : MultiHybridProtocol 2 1 Bool Bool Unit Unit Bool Bool :=
      fun _ _ =>
        { State := Unit
          init := pure ()
          handle
            | .inl (i, b) => fun _ =>
                (fun r => (r, ())) <$>
                  ProbOracleComp.query (spec := multiPartySpec 2 1 Bool Bool) ⟨0, i, b⟩
            | .inr () => fun _ => pure ((), ()) }
    ∀ (certHom : PPTCertificate homHybrid (hetMultiPartyInterface fun _ : Fin 2 => homSub)
        (WordInterface.protocol homParty unitPort)),
      wrapHet.growth p w = certHet.growth p w + certHet.growth p w.tail + certHet.growth p [] ∧
      (multiHybridWrapCert boolPort homOuterNetPort2 certHom (fun _ => rfl) (fun _ => rfl)
        (fun u => by
          dsimp only [homOuterNetPort2, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv,
            Decoder.map, Equiv.coe_fn_symm_mk, Decoder.sum, Decoder.pair, unitPort, boolPort]
          cases u.headD false <;> rfl)).growth p w =
          certHom.growth p w + certHom.growth p w.tail := by
  intro certHet wrapHet homParty homSub homHybrid certHom
  exact ⟨PPTCertificate.hetMultiHybridWrap_growth certHet hetSubNet p w,
    multiHybridWrapCert_growth boolPort homOuterNetPort2 certHom
      (fun _ => rfl) (fun _ => rfl) _ p w⟩

private theorem witness_lift_and_parFin2 :
    (OracleComp.IsCostBounded
      (SSP.depSessionInterface fun j =>
        WordInterface.exec (hetSubParty j) (hetSubNet j)).requestCost
      (liftHetMultiParty (SubIn := hetSubTy) (SubOut := hetSubTy)
        (NQ := hetNetTy) (NR := hetNetTy) (pure true)) 0) ∧
    (OracleComp.IsCostBounded
      (SSP.depSessionInterface fun _ : Fin 2 => WordInterface.exec
        (partyPort 1 Bool Bool Decoder.bool Decoder.bool) boolPort).requestCost
      (liftMultiParty (m := 2) (n := 1) (SubIn := Bool) (SubOut := Bool)
        (NQ := Bool) (NR := Bool) (pure true)) 0) ∧
    (let M := fun (j : Fin 2) κ C => corruptRouter C (hetProto j κ C)
      let iE := fun j : Fin 2 =>
        WordInterface.exec (hetSubParty j) (WordPort.sum (hetSubParty j) (hetSubNet j))
      let d0 : PPTCertificate (M 0) WordInterface.empty (iE 0) :=
        (Classical.choice (idleProto_isPPT (n := 1) Bool Bool Unit Unit ()
          (hetSubParty 0) (hetSubNet 0))).routeCorrupt
          (computable_partyPort_fst 1 Bool Bool Decoder.bool Decoder.bool)
      let d1 : PPTCertificate (M 1) WordInterface.empty (iE 1) :=
        (Classical.choice (idleProto_isPPT (n := 1) Unit Unit Bool Bool false
          (hetSubParty 1) (hetSubNet 1))).routeCorrupt
          (computable_partyPort_fst 1 Unit Unit (Decoder.finite Unit) (Decoder.finite Unit))
      let d := parFin2Cert (M := M) (iE := iE) d0 d1
      d.codec 0 ∅ = fin2PiCodec (S := fun j => (M j 0 ∅).State) (d0.codec 0 ∅) (d1.codec 0 ∅) ∧
      d.growth ⟨0, 0, ∅⟩ [] = 2 * (d0.growth ⟨0, 0, ∅⟩ [] + d1.growth ⟨0, 0, ∅⟩ []) ∧
      (∀ (c : (j : Fin 2) → WordCodec PUnit) (s : (j : Fin 2) → PUnit),
        ((finPiCodec c).enc (Function.update s 0 PUnit.unit)).length ≤
          ((finPiCodec c).enc s).length + 2 * 0)) := by
  refine ⟨isCostBounded_liftHetMultiParty hetSubParty hetSubNet (.pure true 0),
    isCostBounded_liftMultiParty _ _ (.pure true 0), ?_⟩
  intro M iE d0 d1 d
  exact ⟨parFin2Cert_codec d0 d1 0 ∅, parFin2Cert_growth d0 d1 ⟨0, 0, ∅⟩ [], fun c s =>
    length_finPiCodec_update_le c s 0 PUnit.unit (by simp)⟩

private theorem witness_kernel_step_maps :
    let M : Machine OracleSpec.empty (fun _ : Unit => Bool) :=
      { State := Unit, init := pure (), handle := fun _ _ => pure (true, ()) }
    (∀ (r : Bool), ((r, ()), ()) ∈
        (Machine.closeEval (M.runFrom ((fun a : Bool × Unit => (id a.1, a.2)) <$>
          pure (true, ())) ())).support →
      ∃ r1 : Bool, ((r1, ()), ()) ∈ (Machine.closeEval (M.runFrom (pure (true, ())) ())).support) ∧
    ((Machine.closeEval (Equiv.prodAssoc Bool Unit M.State <$>
          M.runFrom (pure (true, ())) ())).bind
        (fun (r, s₁, sub') => (PMF.pure (id s₁, sub')).map (r, ·)) =
      Machine.closeEval (Equiv.prodAssoc Bool Unit M.State <$>
        M.runFrom (Prod.map id id <$> pure (true, ())) ())) := by
  intro M
  exact ⟨fun _ h => Machine.mem_runFrom_map_fst M id (pure (true, ())) () h,
    Machine.comp_step_map M id rfl ()⟩

end CslibFrontierTests.Crypto.UCPPTAdaptiveAndMultiSession
