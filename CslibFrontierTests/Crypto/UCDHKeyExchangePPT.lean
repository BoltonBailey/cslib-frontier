/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Realize
import CslibFrontierTests.Crypto.UCDHKeyExchange

/-!
# UC Diffie-Hellman key exchange PPT and multi-session tests
-/

set_option linter.privateModule false

/-!
## Tests for strict-PPT certificates and computational UC emulation of Diffie–Hellman key exchange

Concrete off-image descriptor-decoder checks, explicit port wire-layout checks, non-dummy and
dummy adversary admissibility discharges, concrete execution of a nonempty-reply environment on a
two-group Schnorr family, and full instantiations of `isPPT_dhSim`, `isPPT_compSim_dhSim`,
`isPPT_dhSampledDistinguisher`, `dhDummyWitness_of_ddh`, and `dh_emulatesOn_admissible_of_ddh`.

Note: deterministic binary-input primality testing (AKS) is not formalized in this repository, so
no total deterministic polynomial-time `Decoder schnorrDecodableGroups.encDesc` is constructed over
all binary triples `(p, q, g)`. Instead, we build a concrete `DecodablePrimeOrderGroupFamily`
`twoSchnorrGroups` restricting `schnorrDecodableGroups` to the two real prime-order Schnorr groups
`d23 = (23, 11, 2)` and `d47 = (47, 23, 2)` while retaining `schnorrDecodableGroups`'s exact
binary-triple descriptor encoding `encDesc` and an explicit concrete `Decoder` for it. Because
DDH fails on any finite/constant small-order setup, `twoSchnorrGroups` is used only for concrete
PPT, wire-layout, execution, and admissibility checks without `DDH`;
`dh_emulatesOn_admissible_of_ddh` and `dhDummyWitness_of_ddh` are instantiated parametrically over
`schnorrDecodableGroups` and over arbitrary `DecodablePrimeOrderGroupFamily` instances for any
supplied `descDecoder` and `gen`.
-/

section

namespace CslibFrontierTests.Crypto.UCDHKeyExchangePPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCDHKeyExchange
  (d23 d23_ne_d47 encTwoDesc td23 td47 twoDescDecoder twoSchnorrGroups)

/-! ### Concrete off-image decoder and port wire-layout checks -/

private noncomputable abbrev pPort := keGroupPartyPort twoSchnorrGroups twoDescDecoder
private noncomputable abbrev rPort := dhRealNetPort twoSchnorrGroups twoDescDecoder
private noncomputable abbrev iPort := dhIdealNetPort twoSchnorrGroups twoDescDecoder
private noncomputable abbrev bPort := keBackdoorPort twoSchnorrGroups twoDescDecoder

-- Concrete off-image fallback checks for `twoDescDecoder`.
example :
    twoDescDecoder.decode [] = td23 ∧
      twoDescDecoder.decode [true, false, true] = td23 := by
  constructor
  · have hne : ([] : List Bool) ≠ encTwoDesc td47 := by
      intro h
      have hlen : 0 < (encTwoDesc td47).length := by
        change 0 < (encProd encNat (encProd encNat encNat) (47, 23, 2)).length
        rw [length_encProd]; omega
      rw [← h] at hlen; exact Nat.lt_irrefl 0 hlen
    simp only [twoDescDecoder, beq_iff_eq, hne, ↓reduceIte]; rfl
  · have hne : ([true, false, true] : List Bool) ≠ encTwoDesc td47 := by
      intro h
      have hlen : 3 < (encTwoDesc td47).length := by
        change 3 < (encProd encNat (encProd encNat encNat) (47, 23, 2)).length
        rw [length_encProd, length_encProd]
        have : (encNat 47).length = 6 := by decide
        dsimp only
        omega
      rw [← h] at hlen; simp at hlen
    simp only [twoDescDecoder, beq_iff_eq, hne, ↓reduceIte]; rfl

-- Concrete `keGroupPartyPort` and `keBackdoorPort` wire-layout checks on explicit bit words.
example :
    pPort.query (0, .params) = [false, false] ∧
      pPort.query (1, .key) = [true, true, false, true] ∧
      pPort.queryDecoder.decode [false, false] = (0, .params) ∧
      pPort.queryDecoder.decode [true, true, false, true] = (1, .key) ∧
      bPort.query .status = [false] ∧
      bPort.query (.deliver 1) = [true, false, true] ∧
      bPort.query (.setKey [true, false]) = [true, true, true, false] := by
  have hq0 : pPort.query (0, .params) = [false, false] := by
    rw [pPort, keGroupPartyPort_query]; decide
  have hq1 : pPort.query (1, .key) = [true, true, false, true] := by
    rw [pPort, keGroupPartyPort_query]; decide
  refine ⟨hq0, hq1, ?_, ?_,
    by rw [bPort, keBackdoorPort_query]; decide,
    by rw [bPort, keBackdoorPort_query]; decide,
    by rw [bPort, keBackdoorPort_query]; decide⟩
  · rw [← hq0]; exact pPort.queryDecoder.decode_enc (0, .params)
  · rw [← hq1]; exact pPort.queryDecoder.decode_enc (1, .key)

-- External `module` definitional unfolding of all eight exposed `DHKeyExchange.Ports` definitions,
-- including off-image behavior of `authInputDecoder` on malformed word `[false, true]`.
example :
    encAuthInput (.send [true, false]) = [true, true, false] ∧
      authInputDecoder.decode [false, true] = .send [true] ∧
      (keGroupInputPort twoSchnorrGroups twoDescDecoder).query .key = [true] ∧
      authInputPort.queryDecoder = authInputDecoder ∧
      duplexPartyPort = WordPort.party authInputPort ∧
      duplexBackdoorPort.query (.release 1) = [true, true, false, true] ∧
      (dhRawNetPort twoSchnorrGroups twoDescDecoder).query (.inl ()) = [false] ∧
      (keBackdoorPort twoSchnorrGroups twoDescDecoder).query (.deliver 1) = [true, false, true] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Non-vacuity discharges, concrete execution, and headline theorem instantiations -/

/-- Concrete sampler flipping a constant choice on `twoSchnorrGroups` (`td23` on even `κ`, `td47`
on odd `κ`; only for non-vacuity testing since small-order setups fail DDH). -/
private noncomputable def sampleTwoGen : ℕ → ProbComp twoSchnorrGroups.Desc :=
  fun κ => pure (if κ % 2 == 0 then td23 else td47)

private def constAux : Computational.Sampler := fun _ => pure [true, false]

private theorem isPPTOn_constAux : IsPPTOn encUnary encBits constAux :=
  (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) [true, false]).isPPTOn

-- Direct instantiation of `isPPT_dhSim`, `isPPT_compSim_dhSim`, and `dhSource_eligible_dummy`.
example :
    (dhSim twoSchnorrGroups).IsPPT iPort rPort ∧
      (compSim (dhSim twoSchnorrGroups)
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups))).IsPPT iPort rPort ∧
      (dhSource twoSchnorrGroups twoDescDecoder rPort).Eligible rPort
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) :=
  ⟨isPPT_dhSim twoSchnorrGroups twoDescDecoder,
    isPPT_compSim_dhSim twoSchnorrGroups twoDescDecoder
      (dhAdversaryAdmissible_dummy twoSchnorrGroups twoDescDecoder),
    dhSource_eligible_dummy twoSchnorrGroups twoDescDecoder⟩

-- Concrete non-dummy passive adversary (Bool control port, ignores queries and returns `true`).
private noncomputable def passiveAdv :
    ExecAdversary 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) DhNetQ
      (DhNetR twoSchnorrGroups) Bool Bool :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ s := pure (true, s) }

private def boolPort : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

private theorem passiveAdv_admissible :
    DhAdversaryAdmissible twoSchnorrGroups twoDescDecoder boolPort passiveAdv where
  steady :=
    ⟨{ codec := fun _ _ => punitWordCodec
       init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
       handle := (ComputableInPolyTime.const (encIn := encHandlerCall (encPPTParam 2)
         (encFinite Unit) encBits) (encOut := encProd encBits encBits) (encBool true, []))
         |>.isPPTOn.isOraclePPTOn
       normalize := ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits)
         (encOut := encBits) []
       growth := fun _ _ => 0
       growth_poly := PolyBounded.const 0
       preserve := fun _ _ _ _ hr => by
         unfold wordHandle at hr
         obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
         exact Nat.le_refl 0 }, fun _ _ _ => le_rfl⟩
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ _ => OracleComp.QueriesSatisfy.pure _⟩

private theorem passiveAdv_isReplyBounded :
    Machine.IsReplyBounded passiveAdv (WordInterface.net rPort) (WordInterface.net boolPort) :=
  ⟨fun _ => 1, PolyBounded.const 1, fun _ _ _ _ hx => by
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    exact le_rfl⟩

private theorem dhSource_tests_passiveAdv (C : Finset (Fin 2))
    {Z : Environment 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) Bool Bool}
    (hZ : Z.IsPPT pPort boolPort) :
    (dhSource twoSchnorrGroups twoDescDecoder boolPort).Tests pPort boolPort passiveAdv C Z :=
  ⟨hZ, Computational.ReplyCap.of_global Z C
    (passiveAdv_isReplyBounded.liftRight (iL := WordInterface.net pPort))⟩

-- Nonempty-reply environment: asks honest party `0` for `.params` and accepts only
-- `some (.inl td47)`.
private noncomputable def accept47 (r : Option (twoSchnorrGroups.Desc ⊕ List Bool)) : Bool :=
  pPort.reply r == pPort.reply (some (.inl td47))

private theorem accept47_eq_true_iff (r : Option (twoSchnorrGroups.Desc ⊕ List Bool)) :
    accept47 r = true ↔ r = some (.inl td47) := by
  unfold accept47
  rw [beq_iff_eq]
  exact pPort.reply.injective.eq_iff

private theorem accept47_td23 : accept47 (some (.inl td23)) = false := by
  cases h : accept47 (some (.inl td23)) with
  | false => rfl
  | true =>
    have hEq := (accept47_eq_true_iff _).mp h
    exact (d23_ne_d47 (congrArg Subtype.val (Sum.inl.inj (Option.some.inj hEq)))).elim

private theorem accept47_td47 : accept47 (some (.inl td47)) = true :=
  (accept47_eq_true_iff _).mpr rfl

private noncomputable def params47Env {AdvQ AdvR : Type} :
    Environment 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) AdvQ AdvR :=
  fun _ _ => accept47 <$> queryParty (0 : Fin 2) .params

private theorem isPPT_params47Env {AdvQ AdvR : Type} (adv : WordPort AdvQ AdvR) :
    (params47Env (AdvQ := AdvQ) (AdvR := AdvR)).IsPPT pPort adv := by
  have hrb : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hacc : ComputableInPolyTime accept47 pPort.reply encBool :=
    (ComputableInPolyTime.beq ComputableInPolyTime.id'
      (.const (pPort.reply (some (.inl td47))))).comp
      (ComputableInPolyTime.of_eq (encIn := pPort.reply) (encOut := encBits)
        (f := pPort.reply) fun _ => rfl)
  have hq : IsOraclePPTOn (Operation := Unit ⊕ Unit) encEnvParam pPort.reply fun e =>
      pPort.replyDecoder.decode <$>
        (List.take e.replyBound <$>
          ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
            (.inl (), pPort.query (0, .params))) :=
    (IsOraclePPTOn.query_take (Sum.inl () : Unit ⊕ Unit)
      (.const (pPort.query (0, .params))) hrb).map
      pPort.replyDecoder.computableInPolyTime
  refine (hq.map hacc).congr fun e _ o t => ?_
  simp only [params47Env, queryParty, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.exec,
    WordInterface.sum, WordInterface.net]
  rfl

private theorem eval_exec_dhReal_params47 {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) DhNetQ
      (DhNetR twoSchnorrGroups) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (sA : (A κ ∅).State) (hinit : (A κ ∅).init = pure sA) :
    (exec (dhReal twoSchnorrGroups sampleTwoGen) A ∅ params47Env κ z).eval =
      PMF.pure (if κ % 2 == 0 then false else true) := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary]
  have habs : absorbAdversary ∅ A params47Env κ z = params47Env κ z := by
    change (ProbOracleComp.sample (A κ ∅).init >>= fun s =>
      Prod.fst <$> (liftAdversary (A κ ∅)).runFrom
        (accept47 <$> queryParty (0 : Fin 2) KeGroupInput.params) s) =
        accept47 <$> queryParty (0 : Fin 2) KeGroupInput.params
    rw [hinit, ProbOracleComp.sample_pure, pure_bind]
    erw [Machine.runFrom_map, Machine.runFrom_query]
    change Prod.fst <$> (Prod.map accept47 id <$>
      ((fun r => (r, sA)) <$> queryParty (0 : Fin 2) KeGroupInput.params)) = _
    simp only [Functor.map_map, Prod.map_apply]
  rw [habs]
  change (Machine.closeProgram
    (ProbOracleComp.sample (dhRealMachine twoSchnorrGroups sampleTwoGen κ ∅).init >>= fun s =>
      Prod.fst <$> (dhRealMachine twoSchnorrGroups sampleTwoGen κ ∅).runFrom
        (accept47 <$> queryParty (0 : Fin 2) KeGroupInput.params) s)).eval = _
  have hstep (s : (dhRealMachine twoSchnorrGroups sampleTwoGen κ ∅).State) :
      Prod.fst <$> (dhRealMachine twoSchnorrGroups sampleTwoGen κ ∅).runFrom
        (accept47 <$> queryParty (0 : Fin 2) KeGroupInput.params) s =
        pure (accept47 (some (.inl s.1.desc))) := by
    rw [Machine.runFrom_map, Machine.runFrom_query]
    erw [dhRealMachine_handle_params _ _ _ _ (Finset.notMem_empty 0) s.1 s.2]
    rfl
  simp_rw [hstep, Machine.closeProgram_bind, Machine.closeProgram_sample,
    Machine.closeProgram_pure]
  have hfin :
      ((dhRealMachine twoSchnorrGroups sampleTwoGen κ ∅).init >>= fun s =>
        pure (accept47 (some (.inl s.1.desc)))) =
        (do
          let d ← sampleTwoGen κ
          let _ ← twoSchnorrGroups.sampleExp κ d
          let _ ← twoSchnorrGroups.sampleExp κ d
          pure (accept47 (some (.inl d)))) := by
    simp only [dhRealMachine, corruptRouter, dhReal, compose, hybridWrap, dhProtocol, fauthDuplex,
      IdealFunctionality.toProtocol, Machine.comp, bind_assoc, pure_bind]
  rw [hfin]
  simp only [sampleTwoGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]
  cases κ % 2 == 0
  · simp [accept47_td47]
  · simp [accept47_td23]

-- Concrete nonempty-reply tester admission, `isPPT_dhSampledDistinguisher` (both `dummyAdversary`
-- and `passiveAdv`), and execution outputs without DDH: `false` at `κ = 0`, `true` at `κ = 1`.
example :
    (dhSource twoSchnorrGroups twoDescDecoder rPort).Tests pPort rPort
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) ∅ params47Env ∧
      (dhSampledDistinguisher twoSchnorrGroups
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) params47Env constAux).IsPPT ∧
      (dhSource twoSchnorrGroups twoDescDecoder boolPort).Tests pPort boolPort
        passiveAdv ∅ params47Env ∧
      (dhSampledDistinguisher twoSchnorrGroups passiveAdv params47Env constAux).IsPPT ∧
      (exec (dhReal twoSchnorrGroups sampleTwoGen)
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) ∅ params47Env 0 []).eval =
        PMF.pure false ∧
      (exec (dhReal twoSchnorrGroups sampleTwoGen)
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) ∅ params47Env 1 []).eval =
        PMF.pure true ∧
      (exec (dhReal twoSchnorrGroups sampleTwoGen) passiveAdv ∅ params47Env 0 []).eval =
        PMF.pure false ∧
      (exec (dhReal twoSchnorrGroups sampleTwoGen) passiveAdv ∅ params47Env 1 []).eval =
        PMF.pure true := by
  have hdElig := dhSource_eligible_dummy twoSchnorrGroups twoDescDecoder
  have hdTest := dhSource_tests_dummy twoSchnorrGroups twoDescDecoder ∅ (isPPT_params47Env rPort)
  have hpTest := dhSource_tests_passiveAdv ∅ (isPPT_params47Env boolPort)
  refine ⟨hdTest,
    isPPT_dhSampledDistinguisher twoSchnorrGroups twoDescDecoder
      hdElig.1 hdTest.1 hdTest.2 isPPTOn_constAux,
    hpTest,
    isPPT_dhSampledDistinguisher twoSchnorrGroups twoDescDecoder
      ⟨passiveAdv_admissible.steady.choose⟩ hpTest.1 hpTest.2 isPPTOn_constAux,
    ?_, ?_, ?_, ?_⟩
  · simpa using eval_exec_dhReal_params47
      (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) 0 [] PUnit.unit rfl
  · simpa using eval_exec_dhReal_params47
      (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) 1 [] PUnit.unit rfl
  · simpa using eval_exec_dhReal_params47 passiveAdv 0 [] PUnit.unit rfl
  · simpa using eval_exec_dhReal_params47 passiveAdv 1 [] PUnit.unit rfl

-- Verify `isPPT_compSim_dhSim` and eligibility for the non-dummy adversary (`boolPort`).
example : (compSim (dhSim twoSchnorrGroups) passiveAdv).IsPPT iPort boolPort :=
  isPPT_compSim_dhSim twoSchnorrGroups twoDescDecoder passiveAdv_admissible

example : (dhSource twoSchnorrGroups twoDescDecoder boolPort).Eligible boolPort passiveAdv :=
  ⟨⟨passiveAdv_admissible.steady.choose⟩, passiveAdv_admissible⟩

-- Parametric instantiation over full `schnorrDecodableGroups` for any `descDecoder` and `gen`.
example (descDecoder : Decoder schnorrDecodableGroups.encDesc)
    (gen : ℕ → ProbComp schnorrDecodableGroups.Desc)
    (hddh : schnorrDecodableGroups.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.EmulatesOn
      (keGroupPartyPort schnorrDecodableGroups descDecoder)
      (dhRealNetPort schnorrDecodableGroups descDecoder)
      (dhSource schnorrDecodableGroups descDecoder
        (dhRealNetPort schnorrDecodableGroups descDecoder))
      (dhTarget schnorrDecodableGroups descDecoder DhRealQ (DhRealR schnorrDecodableGroups))
      (dhReal schnorrDecodableGroups gen) (fkeGroup schnorrDecodableGroups gen).toProtocol :=
  dh_emulatesOn_admissible_of_ddh schnorrDecodableGroups descDecoder gen
    (dhRealNetPort schnorrDecodableGroups descDecoder) hddh

-- Parametric ordinary-`module` instantiation of `dh_emulatesOn_admissible_of_ddh` and
-- `dhDummyWitness_of_ddh` over an arbitrary `DecodablePrimeOrderGroupFamily` `F`.
example (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.EmulatesOn (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
        (dhSource F descDecoder (dhRealNetPort F descDecoder))
        (dhTarget F descDecoder DhRealQ (DhRealR F))
        (dhReal F gen) (fkeGroup F gen).toProtocol ∧
      Computational.Witness (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
        (dhSource F descDecoder (dhRealNetPort F descDecoder))
        (dhTarget F descDecoder DhRealQ (DhRealR F))
        (dhReal F gen) (fkeGroup F gen).toProtocol
        (dummyAdversary 2 DhRealQ (DhRealR F)) (dhSim F) :=
  ⟨dh_emulatesOn_admissible_of_ddh F descDecoder gen (dhRealNetPort F descDecoder) hddh,
    dhDummyWitness_of_ddh F descDecoder gen hddh⟩

end CslibFrontierTests.Crypto.UCDHKeyExchangePPT

end

/-!
## Tests for tight multi-session UC Diffie–Hellman key exchange

Concrete multi-session non-interference, port wire-layout checks, non-dummy and dummy adversary
admissibility and tester discharges, and concrete execution of a nonempty-reply multi-session
environment on `twoSchnorrGroups` (`SID := Bool`).

Note: `twoSchnorrGroups` is a finite constant family used only for concrete PPT, wire-layout,
execution, and admissibility checks without `DDH` (any finite/constant setup fails DDH).
-/
namespace CslibFrontierTests.Crypto.UCMultiDHKeyExchange

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal
open CslibFrontierTests.Crypto.UCDHKeyExchange
  (d23_ne_d47 td23 td47 twoDescDecoder twoSchnorrGroups)

/-! ### Multi-session non-interference and port roundtrips -/

private noncomputable abbrev pPort :=
  keGroupMultiPartyPort twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool

private noncomputable abbrev rPort :=
  dhMultiRealNetPort twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool

private noncomputable abbrev bPort :=
  keMultiBackdoorPort twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool

-- Multi-session non-interference: updating distinct `Bool` sessions keeps each session's
-- `KeState` and `DhSessionState` isolated via `assocGet_assocSet`.
example (s0 s1 : DhSessionState) (h01 : s0 ≠ s1) (k0 k1 : KeState) (hk01 : k0 ≠ k1) :
    let m := assocSet (assocSet ([] : List (Bool × DhSessionState)) false s0) true s1
    let mk := assocSet (assocSet ([] : List (Bool × KeState)) false k0) true k1
    assocGet m false = some s0 ∧ assocGet m true = some s1 ∧ assocGet m false ≠ assocGet m true ∧
      assocGet mk false = some k0 ∧ assocGet mk true = some k1 ∧
      assocGet mk false ≠ assocGet mk true := by
  intro m mk
  have hfalse : assocGet m false = some s0 := by
    dsimp only [m]
    rw [assocGet_assocSet_ne _ (by decide : false ≠ true), assocGet_assocSet_self]
  have htrue : assocGet m true = some s1 := assocGet_assocSet_self ..
  have hkfalse : assocGet mk false = some k0 := by
    dsimp only [mk]
    rw [assocGet_assocSet_ne _ (by decide : false ≠ true), assocGet_assocSet_self]
  have hktrue : assocGet mk true = some k1 := assocGet_assocSet_self ..
  exact ⟨hfalse, htrue, fun h => h01 (Option.some.inj (hfalse.symm.trans (h.trans htrue))),
    hkfalse, hktrue, fun h => hk01 (Option.some.inj (hkfalse.symm.trans (h.trans hktrue)))⟩

-- Concrete multi-session wire-layout and explicit bitstring decoder checks over `SID := Bool`.
example :
    pPort.query (0, ⟨false, .params⟩) = [false, true, false, false, false] ∧
      pPort.query (1, ⟨true, .key⟩) = [true, true, false, true, true, false, true] ∧
      bPort.query (.inl ()) = [false] ∧
      bPort.query (.inr ⟨true, .status⟩) = [true, true, true, false, false] ∧
      rPort.query (.inr (.inl ())) = [true, false] ∧
      pPort.queryDecoder.decode [false, true, false, false, false] = (0, ⟨false, .params⟩) ∧
      pPort.queryDecoder.decode [true, true, false, true, true, false, true] = (1, ⟨true, .key⟩) ∧
      bPort.queryDecoder.decode [false] = .inl () ∧
      bPort.queryDecoder.decode [true, true, true, false, false] = .inr ⟨true, .status⟩ ∧
      rPort.queryDecoder.decode [true, false] = .inr (.inl ()) := by
  have hp0 : pPort.query (0, ⟨false, .params⟩) = [false, true, false, false, false] := by
    simp only [pPort, keGroupMultiPartyPort, WordPort.party, keGroupMultiInputPort_query,
      keGroupInputPort]
    decide
  have hp1 : pPort.query (1, ⟨true, .key⟩) = [true, true, false, true, true, false, true] := by
    simp only [pPort, keGroupMultiPartyPort, WordPort.party, keGroupMultiInputPort_query,
      keGroupInputPort]
    decide
  have hb0 : bPort.query (.inl ()) = [false] := by
    simp only [bPort, keMultiBackdoorPort_query]
    decide
  have hb1 : bPort.query (.inr ⟨true, .status⟩) = [true, true, true, false, false] := by
    simp only [bPort, keMultiBackdoorPort_query]
    decide
  have hr0 : rPort.query (.inr (.inl ())) = [true, false] := by
    simp only [rPort, dhMultiRealNetPort, WordPort.sum, encSum_inr, dhMultiRawNetPort_query]
    decide
  refine ⟨hp0, hp1, hb0, hb1, hr0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hp0]
    exact pPort.queryDecoder.decode_enc _
  · rw [← hp1]
    exact pPort.queryDecoder.decode_enc _
  · rw [← hb0]
    exact bPort.queryDecoder.decode_enc _
  · rw [← hb1]
    exact bPort.queryDecoder.decode_enc _
  · rw [← hr0]
    exact rPort.queryDecoder.decode_enc _

/-! ### Sampler and concrete execution checks -/

private noncomputable def sampleTwoGen : ℕ → ProbComp twoSchnorrGroups.Desc :=
  fun κ => pure (if κ == 0 then td23 else td47)

private theorem isPPTOn_sampleTwoGen :
    IsPPTOn encUnary twoSchnorrGroups.encDesc sampleTwoGen := by
  have hcond : ComputableInPolyTime (fun κ : ℕ => κ == 0) encUnary encBool :=
    ComputableInPolyTime.unary_beq ComputableInPolyTime.id' (.const 0)
  exact (hcond.ite' (.const td23) (.const td47)).isPPTOn

-- Concrete non-dummy passive adversary (`Bool` control port, ignores queries and returns `true`).
private noncomputable def passiveAdv :
    ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups) Bool Bool :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ s := pure (true, s) }

private def boolPort : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

private theorem passiveAdv_admissible :
    DhMultiAdversaryAdmissible twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool
      boolPort passiveAdv where
  steady :=
    ⟨{ codec := fun _ _ => punitWordCodec
       init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
       handle := (ComputableInPolyTime.const (encIn := encHandlerCall (encPPTParam 2)
         (encFinite Unit) encBits) (encOut := encProd encBits encBits) (encBool true, []))
         |>.isPPTOn.isOraclePPTOn
       normalize := ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits)
         (encOut := encBits) []
       growth := fun _ _ => 0
       growth_poly := PolyBounded.const 0
       preserve := fun _ _ _ _ hr => by
         unfold wordHandle at hr
         obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
         exact Nat.le_refl 0 }, fun _ _ _ => le_rfl⟩
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem passiveAdv_isReplyBounded :
    Machine.IsReplyBounded passiveAdv (WordInterface.net rPort) (WordInterface.net boolPort) :=
  ⟨fun _ => 1, PolyBounded.const 1, fun _ _ _ _ hx => by
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    exact le_rfl⟩

private theorem dhMultiSource_tests_passiveAdv (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      Bool Bool}
    (hZ : Z.IsPPT pPort boolPort) :
    (dhMultiSource twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool
      boolPort).Tests pPort boolPort passiveAdv C Z :=
  ⟨hZ, Computational.ReplyCap.of_global Z C
    (passiveAdv_isReplyBounded.liftRight (iL := WordInterface.net pPort))⟩

-- Nonempty-reply multi-session environment: asks honest party `0` on session `true` for `.params`
-- and accepts only `some (.inl td47)`.
private noncomputable def accept47 (r : Option (twoSchnorrGroups.Desc ⊕ List Bool)) : Bool :=
  pPort.reply r == pPort.reply (some (.inl td47))

private theorem accept47_eq_true_iff (r : Option (twoSchnorrGroups.Desc ⊕ List Bool)) :
    accept47 r = true ↔ r = some (.inl td47) := by
  unfold accept47
  rw [beq_iff_eq]
  exact pPort.reply.injective.eq_iff

private theorem accept47_td23 : accept47 (some (.inl td23)) = false := by
  cases h : accept47 (some (.inl td23)) with
  | false => rfl
  | true =>
    have hEq := (accept47_eq_true_iff _).mp h
    exact (d23_ne_d47 (congrArg Subtype.val (Sum.inl.inj (Option.some.inj hEq)))).elim

private theorem accept47_td47 : accept47 (some (.inl td47)) = true :=
  (accept47_eq_true_iff _).mpr rfl

private noncomputable def params47Env {AdvQ AdvR : Type} :
    Environment 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      AdvQ AdvR :=
  fun _ _ => accept47 <$> queryParty (0 : Fin 2) ⟨true, .params⟩

private theorem isPPT_params47Env {AdvQ AdvR : Type} (adv : WordPort AdvQ AdvR) :
    (params47Env (AdvQ := AdvQ) (AdvR := AdvR)).IsPPT pPort adv := by
  have hrb : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hacc : ComputableInPolyTime accept47 pPort.reply encBool :=
    (ComputableInPolyTime.beq ComputableInPolyTime.id'
      (.const (pPort.reply (some (.inl td47))))).comp
      (ComputableInPolyTime.of_eq (encIn := pPort.reply) (encOut := encBits)
        (f := pPort.reply) fun _ => rfl)
  have hq : IsOraclePPTOn (Operation := Unit ⊕ Unit) encEnvParam pPort.reply fun e =>
      pPort.replyDecoder.decode <$>
        (List.take e.replyBound <$>
          ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
            (.inl (), pPort.query (0, ⟨true, .params⟩))) :=
    (IsOraclePPTOn.query_take (Sum.inl () : Unit ⊕ Unit)
      (.const (pPort.query (0, ⟨true, .params⟩))) hrb).map
      pPort.replyDecoder.computableInPolyTime
  refine (hq.map hacc).congr fun e _ o t => ?_
  simp only [params47Env, queryParty, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.exec,
    WordInterface.sum, WordInterface.net]
  rfl

private theorem eval_exec_dhMultiReal_params47 {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (sA : (A κ ∅).State) (hinit : (A κ ∅).init = pure sA) :
    (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool) A ∅ params47Env κ z).eval =
      PMF.pure (if κ == 0 then false else true) := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary]
  have habs : absorbAdversary ∅ A params47Env κ z = params47Env κ z := by
    change (ProbOracleComp.sample (A κ ∅).init >>= fun s =>
      Prod.fst <$> (liftAdversary (A κ ∅)).runFrom
        (accept47 <$> queryParty (0 : Fin 2)
          ({ ssid := true, input := .params } : SubSessionInput Bool KeGroupInput)) s) =
        accept47 <$> queryParty (0 : Fin 2)
          ({ ssid := true, input := .params } : SubSessionInput Bool KeGroupInput)
    rw [hinit, ProbOracleComp.sample_pure, pure_bind]
    erw [Machine.runFrom_map, Machine.runFrom_query]
    change Prod.fst <$> (Prod.map accept47 id <$>
      ((fun r => (r, sA)) <$> queryParty (0 : Fin 2)
        ({ ssid := true, input := .params } : SubSessionInput Bool KeGroupInput))) = _
    simp only [Functor.map_map, Prod.map_apply]
  rw [habs]
  change (Machine.closeProgram
    (ProbOracleComp.sample (dhMultiRealMachine twoSchnorrGroups sampleTwoGen Bool κ ∅).init >>=
      fun s => Prod.fst <$>
        (dhMultiRealMachine twoSchnorrGroups sampleTwoGen Bool κ ∅).runFrom
          (accept47 <$> queryParty (0 : Fin 2) ⟨true, .params⟩) s)).eval = _
  have hstep (s : (dhMultiRealMachine twoSchnorrGroups sampleTwoGen Bool κ ∅).State) :
      Prod.fst <$> (dhMultiRealMachine twoSchnorrGroups sampleTwoGen Bool κ ∅).runFrom
        (accept47 <$> queryParty (0 : Fin 2) ⟨true, .params⟩) s =
        pure (accept47 (some (.inl s.1.desc))) := by
    rw [Machine.runFrom_map, Machine.runFrom_query]
    erw [dhMultiRealMachine_handle_inl_params twoSchnorrGroups sampleTwoGen κ ∅
      (Finset.notMem_empty 0) true s]
    rfl
  simp_rw [hstep, Machine.closeProgram_bind, Machine.closeProgram_sample,
    Machine.closeProgram_pure]
  have hfin :
      ((dhMultiRealMachine twoSchnorrGroups sampleTwoGen Bool κ ∅).init >>= fun s =>
        pure (accept47 (some (.inl s.1.desc)))) =
        (sampleTwoGen κ >>= fun d => pure (accept47 (some (.inl d)))) := by
    simp only [dhMultiRealMachine, corruptRouter, dhMultiReal, compose, hybridWrap, dhMultiProtocol,
      IdealFunctionality.multiSessionProtocol, Machine.comp, bind_assoc, pure_bind]
  rw [hfin]
  simp only [sampleTwoGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  cases κ == 0
  · simp [accept47_td47]
  · simp [accept47_td23]

-- Concrete multi-session tester admissions and execution outputs without DDH (`false` at `κ = 0`,
-- `true` at `κ = 1`), alongside `sampleTwoGen` PPT and `passiveAdv` admissibility/eligibility.
example :
    IsPPTOn encUnary twoSchnorrGroups.encDesc sampleTwoGen ∧
      (dhMultiSource twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool rPort).Tests
        pPort rPort (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
        ∅ params47Env ∧
      (dhMultiSource twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool boolPort).Tests
        pPort boolPort passiveAdv ∅ params47Env ∧
      (dhMultiSource twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool boolPort).Eligible
        boolPort passiveAdv ∧
      (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
        (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
        ∅ params47Env 0 []).eval = PMF.pure false ∧
      (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
        (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
        ∅ params47Env 1 []).eval = PMF.pure true ∧
      (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
        passiveAdv ∅ params47Env 0 []).eval = PMF.pure false ∧
      (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
        passiveAdv ∅ params47Env 1 []).eval = PMF.pure true := by
  refine ⟨isPPTOn_sampleTwoGen,
    dhMultiSource_tests_dummy twoSchnorrGroups twoDescDecoder Decoder.bool ∅
      (isPPT_params47Env rPort),
    dhMultiSource_tests_passiveAdv ∅ (isPPT_params47Env boolPort),
    ⟨⟨passiveAdv_admissible.steady.choose⟩, passiveAdv_admissible⟩,
    ?_, ?_, ?_, ?_⟩
  · simpa using eval_exec_dhMultiReal_params47
      (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups)) 0 [] PUnit.unit rfl
  · simpa using eval_exec_dhMultiReal_params47
      (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups)) 1 [] PUnit.unit rfl
  · simpa using eval_exec_dhMultiReal_params47 passiveAdv 0 [] PUnit.unit rfl
  · simpa using eval_exec_dhMultiReal_params47 passiveAdv 1 [] PUnit.unit rfl

/-! ### Concrete `RuntimeBudget` security, extraction, and impossibility checks -/

private noncomputable def twoGroupStepCheck (a : ℕ) (d : twoSchnorrGroups.Desc)
    (u v w : List Bool) : Bool :=
  if u == twoSchnorrGroups.smul
      (d, a, twoSchnorrGroups.encode d (twoSchnorrGroups.generator d)) then
    if twoSchnorrGroups.isElem (d, v) then w == twoSchnorrGroups.smul (d, a, v) else false
  else false

private noncomputable def twoGroupDDHCheckAux :
    ℕ → twoSchnorrGroups.Desc → List Bool → List Bool → List Bool → Bool
  | 0, _, _, _, _ => false
  | a + 1, d, u, v, w =>
    if twoGroupDDHCheckAux a d u v w then true else twoGroupStepCheck a d u v w

private noncomputable def twoGroupDDHCheck (d : twoSchnorrGroups.Desc)
    (u v w : List Bool) : Bool :=
  twoGroupDDHCheckAux 23 d u v w

private theorem twoGroupStepCheck_eq_true_iff (a : ℕ) (d : twoSchnorrGroups.Desc)
    (u v w : List Bool) :
    twoGroupStepCheck a d u v w = true ↔
      u = twoSchnorrGroups.smul
          (d, a, twoSchnorrGroups.encode d (twoSchnorrGroups.generator d)) ∧
        twoSchnorrGroups.isElem (d, v) = true ∧ w = twoSchnorrGroups.smul (d, a, v) := by
  unfold twoGroupStepCheck
  split_ifs with hu hv <;> simp_all [beq_iff_eq]

private theorem twoGroupDDHCheckAux_eq_true_iff (n : ℕ) (d : twoSchnorrGroups.Desc)
    (u v w : List Bool) :
    twoGroupDDHCheckAux n d u v w = true ↔
      ∃ a < n, twoGroupStepCheck a d u v w = true := by
  induction n with
  | zero => simp [twoGroupDDHCheckAux]
  | succ k ih =>
    unfold twoGroupDDHCheckAux
    by_cases hk : twoGroupDDHCheckAux k d u v w = true
    · obtain ⟨a, ha, hstep⟩ := ih.mp hk
      simp only [hk, ↓reduceIte, true_iff]
      exact ⟨a, Nat.lt_succ_of_lt ha, hstep⟩
    · simp only [hk]
      constructor
      · intro hstep; exact ⟨k, Nat.lt_succ_self k, hstep⟩
      · rintro ⟨a, ha, hstep⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
        · exact absurd (ih.mpr ⟨a, hlt, hstep⟩) hk
        · exact hstep

private theorem twoSchnorrGroups_order_le (d : twoSchnorrGroups.Desc) :
    twoSchnorrGroups.order d ≤ 23 := by
  rcases d with ⟨raw, rfl | rfl⟩ <;>
    simp [twoSchnorrGroups, schnorrDecodableGroups, schnorrGroups,
      CslibFrontierTests.Crypto.UCDHKeyExchange.d23,
      CslibFrontierTests.Crypto.UCDHKeyExchange.d47]

private theorem twoGroupDDHCheck_real (κ : ℕ) :
    ∀ d ∈ (sampleTwoGen κ).eval.support, ∀ a b : ZMod (twoSchnorrGroups.order d),
      twoGroupDDHCheck d (twoSchnorrGroups.encode d (a • twoSchnorrGroups.generator d))
        (twoSchnorrGroups.encode d (b • twoSchnorrGroups.generator d))
        (twoSchnorrGroups.encode d ((a * b) • twoSchnorrGroups.generator d)) = true := by
  intro d _ a b
  unfold twoGroupDDHCheck
  rw [twoGroupDDHCheckAux_eq_true_iff]
  refine ⟨a.val, lt_of_lt_of_le (ZMod.val_lt a) (twoSchnorrGroups_order_le d), ?_⟩
  rw [twoGroupStepCheck_eq_true_iff]
  refine ⟨?_, twoSchnorrGroups.isElem_encode d _, ?_⟩
  · rw [twoSchnorrGroups.smul_encode, ZMod.natCast_zmod_val a]
  · rw [twoSchnorrGroups.smul_encode, ZMod.natCast_zmod_val a, smul_smul]

private theorem twoGroupDDHCheck_uniq (d : twoSchnorrGroups.Desc) (u v w₁ w₂ : List Bool)
    (h₁ : twoGroupDDHCheck d u v w₁ = true) (h₂ : twoGroupDDHCheck d u v w₂ = true) :
    w₁ = w₂ := by
  unfold twoGroupDDHCheck at h₁ h₂
  rw [twoGroupDDHCheckAux_eq_true_iff] at h₁ h₂
  obtain ⟨a₁, _, h₁'⟩ := h₁
  obtain ⟨a₂, _, h₂'⟩ := h₂
  rw [twoGroupStepCheck_eq_true_iff] at h₁' h₂'
  rcases h₁' with ⟨hu₁, hv, hw₁⟩
  rcases h₂' with ⟨hu₂, _, hw₂⟩
  have heq_u :
      twoSchnorrGroups.smul (d, a₁, twoSchnorrGroups.encode d (twoSchnorrGroups.generator d)) =
      twoSchnorrGroups.smul (d, a₂, twoSchnorrGroups.encode d (twoSchnorrGroups.generator d)) :=
    hu₁.symm.trans hu₂
  rw [twoSchnorrGroups.smul_encode, twoSchnorrGroups.smul_encode] at heq_u
  have ha : (a₁ : ZMod (twoSchnorrGroups.order d)) = (a₂ : ZMod (twoSchnorrGroups.order d)) :=
    twoSchnorrGroups.smul_generator_injective d (twoSchnorrGroups.encode_injective d heq_u)
  obtain ⟨y, _, rfl⟩ := twoSchnorrGroups.exists_decode_eq_some_of_isElem hv
  rw [hw₁, hw₂, twoSchnorrGroups.smul_encode, twoSchnorrGroups.smul_encode, ha]

private theorem computableInPolyTime_twoGroupDDHCheck :
    ComputableInPolyTime (fun x : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool =>
      twoGroupDDHCheck x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd twoSchnorrGroups.encDesc (encProd encBits (encProd encBits encBits))) encBool := by
  let enc := encProd twoSchnorrGroups.encDesc (encProd encBits (encProd encBits encBits))
  let x := ComputableInPolyTime.id' (encIn := enc)
  have hd : ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool => p.1)
      enc twoSchnorrGroups.encDesc := x.fst'
  have hu : ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool => p.2.1)
      enc encBits := x.snd'.fst'
  have hv : ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool => p.2.2.1)
      enc encBits := x.snd'.snd'.fst'
  have hw : ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool => p.2.2.2)
      enc encBits := x.snd'.snd'.snd'
  have hg := twoSchnorrGroups.computableInPolyTime_encode_generator hd
  have hvis := twoSchnorrGroups.computableInPolyTime_isElem_app hd hv
  have hstep : ∀ a : ℕ, ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool =>
        twoGroupStepCheck a p.1 p.2.1 p.2.2.1 p.2.2.2) enc encBool := fun a => by
    have hsm1 := twoSchnorrGroups.computableInPolyTime_smul_comp hd (.const a) hg
    have hsm2 := twoSchnorrGroups.computableInPolyTime_smul_comp hd (.const a) hv
    exact (ComputableInPolyTime.beq hu hsm1).ite'
      (hvis.ite' (ComputableInPolyTime.beq hw hsm2) (.const false)) (.const false)
  have haux : ∀ n : ℕ, ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool =>
        twoGroupDDHCheckAux n p.1 p.2.1 p.2.2.1 p.2.2.2) enc encBool := fun n => by
    induction n with
    | zero => exact .const false
    | succ k ih => exact ih.ite' (.const true) (hstep k)
  exact haux 23

private theorem sampleTwoGen_invOrder_le (κ : ℕ) :
    (∑' d : twoSchnorrGroups.Desc,
      (sampleTwoGen κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      (11 : ℝ≥0)⁻¹ := by
  let d₀ : twoSchnorrGroups.Desc := if κ == 0 then td23 else td47
  have hev : (sampleTwoGen κ).eval = PMF.pure d₀ := by
    simp [sampleTwoGen, d₀, ProbComp.eval_pure]
  rw [hev]
  have hts : (∑' d : twoSchnorrGroups.Desc,
      PMF.pure d₀ d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹) =
      (twoSchnorrGroups.order d₀ : ℝ≥0∞)⁻¹ := by
    simp [PMF.pure_apply]
  rw [hts]
  have h11 : 11 ≤ twoSchnorrGroups.order d₀ := by
    cases hκ : (κ == 0) <;>
      simp [d₀, hκ, twoSchnorrGroups, schnorrDecodableGroups, schnorrGroups, td23, td47,
        CslibFrontierTests.Crypto.UCDHKeyExchange.d23,
        CslibFrontierTests.Crypto.UCDHKeyExchange.d47]
  have hle : (twoSchnorrGroups.order d₀ : ℝ≥0∞)⁻¹ ≤ ((11 : ℝ≥0) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (by exact_mod_cast h11)
  have hnn : ((twoSchnorrGroups.order d₀ : ℝ≥0∞)⁻¹).toNNReal ≤
      (((11 : ℝ≥0) : ℝ≥0∞)⁻¹).toNNReal :=
    ENNReal.toNNReal_mono (by simp) hle
  simpa only [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, ENNReal.toNNReal_coe] using hnn

private theorem finite_twoCarrier (d : twoSchnorrGroups.Desc) :
    Finite (twoSchnorrGroups.Carrier d) :=
  Nat.finite_of_card_ne_zero (by
    rw [twoSchnorrGroups.card_carrier]
    exact (twoSchnorrGroups.prime_order d).ne_zero)

private noncomputable def twoDescBits : ℕ :=
  max (twoSchnorrGroups.encDesc td23).length (twoSchnorrGroups.encDesc td47).length

private noncomputable def twoElemBits : ℕ :=
  let f23 := @Fintype.ofFinite (twoSchnorrGroups.Carrier td23) (finite_twoCarrier td23)
  let f47 := @Fintype.ofFinite (twoSchnorrGroups.Carrier td47) (finite_twoCarrier td47)
  max (f23.elems.sup fun x => (twoSchnorrGroups.encode td23 x).length)
    (f47.elems.sup fun x => (twoSchnorrGroups.encode td47 x).length)

private noncomputable abbrev twoDummyReplyCap : ℕ :=
  dhMultiDummyReplyCap twoDescBits twoElemBits

private theorem twoDesc_length_le (d : twoSchnorrGroups.Desc) :
    (twoSchnorrGroups.encDesc d).length ≤ twoDescBits := by
  rcases d with ⟨raw, rfl | rfl⟩
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem twoElem_length_le (d : twoSchnorrGroups.Desc)
    (x : twoSchnorrGroups.Carrier d) :
    (twoSchnorrGroups.encode d x).length ≤ twoElemBits := by
  let f23 := @Fintype.ofFinite (twoSchnorrGroups.Carrier td23) (finite_twoCarrier td23)
  let f47 := @Fintype.ofFinite (twoSchnorrGroups.Carrier td47) (finite_twoCarrier td47)
  rcases d with ⟨raw, rfl | rfl⟩
  · exact (Finset.le_sup (f := fun y => (twoSchnorrGroups.encode td23 y).length)
      (f23.complete x)).trans (le_max_left _ _)
  · exact (Finset.le_sup (f := fun y => (twoSchnorrGroups.encode td47 y).length)
      (f47.complete x)).trans (le_max_right _ _)

private theorem twoDummyReplyCap_ge : 29 ≤ twoDummyReplyCap := by
  have h47 : (twoSchnorrGroups.encDesc td47).length = 26 := by
    change (encProd encNat (encProd encNat encNat) (47, 23, 2)).length = 26
    rw [length_encProd, length_encProd]
    have h1 : (encNat 47).length = 6 := by decide
    have h2 : (encNat 23).length = 5 := by decide
    have h3 : (encNat 2).length = 2 := by decide
    dsimp only at h1 h2 h3 ⊢
    omega
  have hdesc : 26 ≤ twoDescBits := h47 ▸ le_max_right _ _
  dsimp only [twoDummyReplyCap, dhMultiDummyReplyCap]
  omega

private theorem eventually_half_add_invOrder_add_poly_lt_one {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) :
    ∃ κ₀, ∀ κ ≥ κ₀,
      (1 : ℝ≥0) / 2 + (f κ : ℝ≥0) / 2 ^ κ +
        (∑' d : twoSchnorrGroups.Desc,
          (sampleTwoGen κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal < 1 := by
  have hneg : Negligible (fun κ => (f κ : ℝ≥0) / 2 ^ κ) :=
    Negligible.polynomiallyBounded_div hf negligible_inv_two_pow
  have htend : Filter.Tendsto (fun κ => (f κ : ℝ≥0) / 2 ^ κ) Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using hneg 0
  obtain ⟨κ₀, hκ₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually_lt_const (by norm_num : (0 : ℝ≥0) < 1 / 4))
  refine ⟨κ₀, fun κ hκ => ?_⟩
  have hlt : (f κ : ℝ≥0) / 2 ^ κ < 1 / 4 := hκ₀ κ hκ
  have hord := sampleTwoGen_invOrder_le κ
  rw [← NNReal.coe_lt_coe] at hlt ⊢
  rw [← NNReal.coe_le_coe] at hord
  push_cast at hlt hord ⊢
  linarith

private theorem isPPTOn_unaryDraw :
    IsPPTOn encUnary encBits (fun κ => pure (List.replicate κ true)) :=
  ((ComputableInPolyTime.id' (encIn := encUnary)).of_enc_eq fun κ => by
    simp only [encUnary_apply, encBits_apply]).isPPTOn

private theorem not_withinStageEnvControlTime_zero_steps {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R} (r₀ : R)
    {κ rc auxLen tapes states : ℕ} {Z' : Environment n I O Q R} :
    ¬ Computational.WithinStageEnvControlTime party control κ rc auxLen ⟨tapes, states, 0⟩ Z' := by
  rintro ⟨_, _, _, M, _, _, hrun⟩
  let nopOracle : (q : (Fin n × I) ⊕ Q) → StateT Unit PMF (execSpec n I O Q R q)
    | .inl _, _ => PMF.pure (none, ())
    | .inr _, _ => PMF.pure (r₀, ())
  have hhalt := (hrun [] (by simp) Unit nopOracle ()).2
    (M.initialConfig (encEnvParam ⟨κ, rc, []⟩), ())
    (by
      change (M.initialConfig (encEnvParam ⟨κ, rc, []⟩), ()) ∈
        (PMF.pure (M.initialConfig (encEnvParam ⟨κ, rc, []⟩), ())).support
      rw [PMF.support_pure]
      exact Set.mem_singleton _)
  exact Option.some_ne_none M.initial hhalt

private noncomputable def overlongAdv :
    ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups) (DhMultiRealQ Bool)
      (DhMultiRealR twoSchnorrGroups) :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ s :=
        pure (.inl (some (.inr (List.replicate (twoDummyReplyCap + 1) true))), s) }

private theorem not_dhMultiNetReplyBounded_overlongAdv (κ : ℕ) :
    ¬ DhMultiNetReplyBounded twoSchnorrGroups twoDescDecoder Decoder.bool rPort
      twoDescBits twoElemBits twoDummyReplyCap overlongAdv κ := by
  intro hb
  have hnone : (rPort.reply (.inl none)).length ≤ twoDummyReplyCap := by
    have hge := twoDummyReplyCap_ge
    have hlen : (rPort.reply (.inl none)).length ≤ 2 := by
      simp [rPort, dhMultiRealNetPort, WordPort.sum, keGroupMultiPartyPort_reply,
        keGroupPartyPort_reply]
    omega
  let netOracle : DhMultiRealQ Bool → StateT Unit PMF (DhMultiRealR twoSchnorrGroups) :=
    fun _ _ => PMF.pure (.inl none, ())
  have hnet : ∀ nq (s : Unit), True → ∀ y ∈ (netOracle nq s).support,
      (rPort.reply y.1).length ≤ twoDummyReplyCap ∧ True := by
    intro _ _ _ y hy
    simp only [netOracle, PMF.mem_support_pure_iff] at hy
    subst hy
    exact ⟨hnone, trivial⟩
  let bad : DhMultiRealR twoSchnorrGroups :=
    .inl (some (.inr (List.replicate (twoDummyReplyCap + 1) true)))
  have hmem : ((bad, PUnit.unit), ()) ∈
      (ProbOracleComp.runWith netOracle
        (((overlongAdv κ ∅).handle (.inr (.inl ()))).run PUnit.unit) ()).support := by
    change ((bad, PUnit.unit), ()) ∈ (PMF.pure ((bad, PUnit.unit), ())).support
    simp
  have hle := hb (.inr (.inl ())) PUnit.unit netOracle (fun _ => True) hnet () trivial
    bad PUnit.unit () hmem
  have hbad : twoDummyReplyCap + 1 ≤ (rPort.reply bad).length := by
    simp [bad, rPort, dhMultiRealNetPort, WordPort.sum, keGroupMultiPartyPort_reply,
      keGroupPartyPort_reply]
  omega

-- Impossibility separations on `twoSchnorrGroups` (`ucWithinCalls` pinned at `qZ = 7` with positive
-- error `1 / 2`, `ConcreteWitness` under `twoDummyReplyCap` with connected `budget`, and
-- `ConcreteEmulates` under positive budget-dependent error) plus unconditional `0`-error
-- `dhMulti_corrupt_concreteEmulates` check.
example (S : ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
    (KeMultiBackdoor Bool) (KeGroupStatus twoSchnorrGroups)
    (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups)) :
    29 ≤ twoDummyReplyCap ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (dhMultiReal twoSchnorrGroups sampleTwoGen Bool))
        (ucGame (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol S)
        ucWithinCalls (fun _ q => if q = 7 then (1 : ℝ≥0) / 2 else 1) ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, twoDummyReplyCap ≤ (budget κ).replyCap) ∧
        (∀ (minCap₂ : ℕ → ℕ)
          (Φ : ℕ → Computational.RuntimeBudget → Computational.RuntimeBudget)
          (ε : ℕ → Computational.RuntimeBudget → ℝ≥0) (κ : ℕ),
          ε κ (budget κ) + (11 : ℝ≥0)⁻¹ < 1 →
          ¬ Computational.ConcreteWitness
            (dhMultiConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool rPort
              (fun _ => twoDummyReplyCap))
            (dhMultiConcreteTarget twoSchnorrGroups twoDescDecoder Decoder.bool rPort minCap₂)
            (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
            (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol
            (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
            S Φ ε) ∧
        (∀ κ ≤ 1,
          ¬ Computational.ConcreteWitness
            (dhMultiConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool rPort
              (fun _ => twoDummyReplyCap))
            (dhMultiConcreteTarget twoSchnorrGroups twoDescDecoder Decoder.bool rPort
              (fun _ => twoDummyReplyCap))
            (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
            (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol
            (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
            S (fun _ b => b)
            (fun n b => if n = κ ∧ b = budget κ then (1 : ℝ≥0) / 2 else 1))) ∧
      ¬ Computational.ConcreteEmulates
        (dhMultiConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool rPort
          (fun _ => twoDummyReplyCap))
        (dhMultiConcreteTarget twoSchnorrGroups twoDescDecoder Decoder.bool rPort (fun _ => 10))
        (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
        (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol
        (fun _ b => b) (fun κ b => (1 : ℝ≥0) / 2 + (b.env.steps : ℝ≥0) / 2 ^ κ) ∧
      Computational.ConcreteEmulates
        (dhMultiCorruptConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool rPort
          (fun _ => 20))
        (dhMultiConcreteTarget twoSchnorrGroups twoDescDecoder Decoder.bool rPort (fun _ => 10))
        (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
        (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol
        (fun _ b => b) (fun _ _ => 0) := by
  have hhalf : ∀ κ, (1 : ℝ≥0) / 2 + (∑' d : twoSchnorrGroups.Desc,
      (sampleTwoGen κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal < 1 := fun κ => by
    have hord := sampleTwoGen_invOrder_le κ
    rw [← NNReal.coe_lt_coe]
    rw [← NNReal.coe_le_coe] at hord
    push_cast at hord ⊢
    linarith
  refine ⟨twoDummyReplyCap_ge,
    not_dhMulti_indistinguishableWithin_ucWithinCalls twoSchnorrGroups sampleTwoGen Bool true
      S (κ := 1) (qZ := 7) (le_refl 7) (by simpa using hhalf 1),
    ?_, ?_,
    dhMulti_corrupt_concreteEmulates twoSchnorrGroups twoDescDecoder Decoder.bool sampleTwoGen rPort
      (fun _ => by omega)⟩
  · obtain ⟨budget, hpoly, hcap, hnot⟩ := not_dhMulti_concreteWitness_of_check twoSchnorrGroups
      twoDescDecoder Decoder.bool sampleTwoGen true twoGroupDDHCheck
      computableInPolyTime_twoGroupDDHCheck (minCap₁ := fun _ => twoDummyReplyCap)
      (PolynomiallyBounded.const twoDummyReplyCap)
    refine ⟨budget, hpoly, hcap, fun minCap₂ Φ ε κ hε => ?_, fun κ _ => ?_⟩
    · exact hnot (minCap₂ := minCap₂) S Φ ε κ (twoGroupDDHCheck_real κ)
        (fun d _ => twoGroupDDHCheck_uniq d)
        ((add_le_add_right (sampleTwoGen_invOrder_le κ) _).trans_lt hε)
    · exact hnot (minCap₂ := fun _ => twoDummyReplyCap) S (fun _ b => b)
        (fun n b => if n = κ ∧ b = budget κ then (1 : ℝ≥0) / 2 else 1) κ
        (twoGroupDDHCheck_real κ) (fun d _ => twoGroupDDHCheck_uniq d) (by simpa using hhalf κ)
  · refine not_dhMulti_concreteEmulates_of_check twoSchnorrGroups twoDescDecoder Decoder.bool
      sampleTwoGen true twoGroupDDHCheck computableInPolyTime_twoGroupDDHCheck
      (minCap₁ := fun _ => twoDummyReplyCap) (minCap₂ := fun _ => 10)
      (PolynomiallyBounded.const twoDummyReplyCap) (fun _ b => b)
      (fun κ b => (1 : ℝ≥0) / 2 + (b.env.steps : ℝ≥0) / 2 ^ κ) fun budget hpoly _ => ?_
    obtain ⟨κ₀, hκ₀⟩ := eventually_half_add_invOrder_add_poly_lt_one hpoly.env_poly.steps_poly
    exact ⟨κ₀, twoGroupDDHCheck_real κ₀, fun d _ => twoGroupDDHCheck_uniq d, hκ₀ κ₀ le_rfl⟩

-- Concrete `WithinStageEnvControlTime` non-vacuity and hoisted polynomial-schedule
-- `advantage_dhMulti_dummy_withinRuntime_le` extraction on `dhMultiKeyCheckEnv` with
-- non-trivial `< 1` additive slack.
example :
    (∃ (budget : ℕ → Computational.RuntimeBudget)
      (Z' : ℕ → Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)),
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (∀ n, 3 ≤ (budget n).replyCap) ∧
      (∀ n, n + 1 ≤ (budget n).auxLen) ∧
      (∀ n κ' z', OracleComp.IsQueryBounded (Z' n κ' z') (2 * (budget n).env.steps)) ∧
      (∀ n κ' z', ProbOracleComp.IsQueryBounded (Z' n κ' z') (budget n).env.steps) ∧
      (∀ n, Computational.WithinStageEnvControlTime Computational.UCSharpnessInternal.bitPartyPort
        Computational.UCSharpnessInternal.bitNetPort n (budget n).replyCap
        (budget n).auxLen (budget n).env (Z' n)) ∧
      (∀ n, Game.advantage
        (exec Computational.UCSharpnessInternal.silentCoinProto (dummyAdversary 1 _ _) ∅ (Z' n) n
          (true :: List.replicate n true)).eval
        (exec (Computational.UCSharpnessInternal.dyadicCoinProto 1 1) (dummyAdversary 1 _ _) ∅
          (Z' n) n (true :: List.replicate n true)).eval = (1 : ℝ≥0) / 2) ∧
      (∀ n, Game.advantage
        (exec Computational.UCSharpnessInternal.silentCoinProto (dummyAdversary 1 _ _) ∅ (Z' n) n
          (false :: List.replicate n true)).eval
        (exec (Computational.UCSharpnessInternal.dyadicCoinProto 1 1) (dummyAdversary 1 _ _) ∅
          (Z' n) n (false :: List.replicate n true)).eval = 0)) ∧
    (∃ (budget : ℕ → Computational.RuntimeBudget)
      (Z' : ℕ → Environment 2 (SubSessionInput Bool KeGroupInput)
        (twoSchnorrGroups.Desc ⊕ List Bool) (DhMultiRealQ Bool)
        (DhMultiRealR twoSchnorrGroups)),
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, twoDummyReplyCap ≤ (budget κ).replyCap) ∧
      (∀ κ, κ ≤ (budget κ).auxLen) ∧
      (∀ κ κ' z', OracleComp.IsQueryBounded (Z' κ κ' z') (2 * (budget κ).env.steps)) ∧
      (∀ κ κ' z', ProbOracleComp.IsQueryBounded (Z' κ κ' z') (budget κ).env.steps) ∧
      (∀ κ, ¬ Computational.WithinStageEnvControlTime pPort rPort κ (budget κ).replyCap
        (budget κ).auxLen ⟨2, 0, (budget κ).env.steps⟩ (Z' κ)) ∧
      (∀ κ, ¬ Computational.WithinStageEnvControlTime pPort rPort κ (budget κ).replyCap
        (budget κ).auxLen ⟨(budget κ).env.tapes, (budget κ).env.states, 0⟩ (Z' κ)) ∧
      (∀ κ, Computational.WithinStageEnvControlTime pPort rPort κ (budget κ).replyCap
        (budget κ).auxLen (budget κ).env (Z' κ)) ∧
      (∀ κ (aux : List Bool), aux.length ≤ (budget κ).auxLen →
        advantage (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
          (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol
          (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
          (dhMultiSim twoSchnorrGroups Bool) ∅
          (dhMultiKeyCheckEnv twoSchnorrGroups Bool true twoGroupDDHCheck) κ aux ≤
          Game.advantage
            (twoSchnorrGroups.toPrimeOrderGroupFamily.ddhRealGame
              (fun n => (sampleTwoGen n).eval)
              (dhMultiDistinguisherOfQueryBounded twoSchnorrGroups Bool
                (fun _ => (budget κ).env.steps)
                (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
                (Z' κ) aux) κ)
            (twoSchnorrGroups.toPrimeOrderGroupFamily.ddhRandomGame
              (fun n => (sampleTwoGen n).eval)
              (dhMultiDistinguisherOfQueryBounded twoSchnorrGroups Bool
                (fun _ => (budget κ).env.steps)
                (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
                (Z' κ) aux) κ) +
            (∑' d : twoSchnorrGroups.Desc,
              (sampleTwoGen κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal +
            (10 * ((budget κ).env.steps + 1) : ℝ≥0) / 2 ^ κ) ∧
      (∃ κ₀, ∀ κ ≥ κ₀,
        (∑' d : twoSchnorrGroups.Desc,
          (sampleTwoGen κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal +
          (10 * ((budget κ).env.steps + 1) : ℝ≥0) / 2 ^ κ < 1)) := by
  refine ⟨Computational.exists_withinStageEnvControlTime_witness, ?_⟩
  obtain ⟨budget, hpoly, hcap, hrun⟩ := Computational.exists_polyRuntimeSchedule
    (isPPT_dhMultiKeyCheckEnv twoSchnorrGroups twoDescDecoder Decoder.bool true twoGroupDDHCheck
      computableInPolyTime_twoGroupDDHCheck)
    isPPTOn_unaryDraw (fun _ => twoDummyReplyCap) (PolynomiallyBounded.const twoDummyReplyCap)
  have haux : ∀ κ, κ ≤ (budget κ).auxLen := fun κ => by
    simpa only [List.length_replicate] using
      (hrun κ).2.2 (List.replicate κ true)
        (by simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff])
  choose Z' hQtot hQ hTM hAdv using fun κ =>
    advantage_dhMulti_dummy_withinRuntime_le twoSchnorrGroups twoDescDecoder sampleTwoGen
      Decoder.bool (fun d _ => twoDesc_length_le d) (fun d _ => twoElem_length_le d)
      (hcap κ) (hrun κ).1
  have hnum_poly : PolynomiallyBounded (fun κ => 10 * ((budget κ).env.steps + 1)) :=
    (PolynomiallyBounded.const 10).mul (hpoly.env_poly.steps_poly.add (.const 1))
  obtain ⟨κ₀, hκ₀⟩ := eventually_half_add_invOrder_add_poly_lt_one hnum_poly
  refine ⟨budget, Z', hpoly, hcap, haux, hQtot, hQ,
    fun _ => Computational.not_withinStageEnvControlTime_zero_states,
    fun _ => not_withinStageEnvControlTime_zero_steps (.inl none),
    hTM, hAdv, κ₀, fun κ hκ => ?_⟩
  have hlt := hκ₀ κ hκ
  rw [← NNReal.coe_lt_coe] at hlt ⊢
  push_cast at hlt ⊢
  linarith

-- Positive and negative `DhMultiNetReplyBounded` witnesses plus hoisted polynomial-schedule
-- instantiation of general-adversary `advantage_dhMulti_withinRuntime_le` on `passiveAdv`.
example :
    (∀ κ, DhMultiNetReplyBounded twoSchnorrGroups twoDescDecoder Decoder.bool boolPort
      twoDescBits twoElemBits 1 passiveAdv κ) ∧
    (∀ κ, ¬ DhMultiNetReplyBounded twoSchnorrGroups twoDescDecoder Decoder.bool rPort
      twoDescBits twoElemBits twoDummyReplyCap overlongAdv κ) ∧
    (∃ (budget : ℕ → Computational.RuntimeBudget)
      (Z' : ℕ → Environment 2 (SubSessionInput Bool KeGroupInput)
        (twoSchnorrGroups.Desc ⊕ List Bool) Bool Bool),
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, max twoDummyReplyCap 1 ≤ (budget κ).replyCap) ∧
      (∀ κ, κ ≤ (budget κ).auxLen) ∧
      (∀ κ κ' z', OracleComp.IsQueryBounded (Z' κ κ' z') (2 * (budget κ).env.steps)) ∧
      (∀ κ κ' z', ProbOracleComp.IsQueryBounded (Z' κ κ' z') (budget κ).env.steps) ∧
      (∀ κ, Computational.WithinStageEnvControlTime pPort boolPort κ (budget κ).replyCap
        (budget κ).auxLen (budget κ).env (Z' κ)) ∧
      (∀ κ (aux : List Bool), aux.length ≤ (budget κ).auxLen →
        advantage (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
          (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol
          passiveAdv (compSim (dhMultiSim twoSchnorrGroups Bool) passiveAdv) ∅
          params47Env κ aux ≤
          Game.advantage
            (twoSchnorrGroups.toPrimeOrderGroupFamily.ddhRealGame
              (fun n => (sampleTwoGen n).eval)
              (dhMultiDistinguisherOfQueryBounded twoSchnorrGroups Bool
                (fun _ => ucAbsorbBound (2 * (budget κ).env.steps) 0)
                passiveAdv (Z' κ) aux) κ)
            (twoSchnorrGroups.toPrimeOrderGroupFamily.ddhRandomGame
              (fun n => (sampleTwoGen n).eval)
              (dhMultiDistinguisherOfQueryBounded twoSchnorrGroups Bool
                (fun _ => ucAbsorbBound (2 * (budget κ).env.steps) 0)
                passiveAdv (Z' κ) aux) κ) +
            (∑' d : twoSchnorrGroups.Desc,
              (sampleTwoGen κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal +
            (10 * (ucAbsorbBound (2 * (budget κ).env.steps) 0 + 1) : ℝ≥0) / 2 ^ κ) ∧
      (∃ κ₀, ∀ κ ≥ κ₀,
        (∑' d : twoSchnorrGroups.Desc,
          (sampleTwoGen κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal +
          (10 * (ucAbsorbBound (2 * (budget κ).env.steps) 0 + 1) : ℝ≥0) / 2 ^ κ < 1)) := by
  have hpReply : ∀ κ, DhMultiNetReplyBounded twoSchnorrGroups twoDescDecoder Decoder.bool
      boolPort twoDescBits twoElemBits 1 passiveAdv κ := fun κ =>
    dhMultiNetReplyBounded_of_forall_reply_le twoSchnorrGroups twoDescDecoder Decoder.bool
      boolPort twoDescBits twoElemBits 1 passiveAdv κ (by rintro (_ | _) <;> decide)
  refine ⟨hpReply, not_dhMultiNetReplyBounded_overlongAdv, ?_⟩
  obtain ⟨budget, hpoly, hcap, hrun⟩ := Computational.exists_polyRuntimeSchedule
    (isPPT_params47Env boolPort) isPPTOn_unaryDraw (fun _ => max twoDummyReplyCap 1)
    (PolynomiallyBounded.const (max twoDummyReplyCap 1))
  have haux : ∀ κ, κ ≤ (budget κ).auxLen := fun κ => by
    simpa only [List.length_replicate] using
      (hrun κ).2.2 (List.replicate κ true)
        (by simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff])
  have hpBound : ∀ κ, (passiveAdv κ ∅).IsBounded 0 := fun _ =>
    ⟨OracleComp.IsCostBounded.pure _ 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩
  choose Z' hQtot hQ hTM hAdv using fun κ =>
    advantage_dhMulti_withinRuntime_le twoSchnorrGroups twoDescDecoder sampleTwoGen Decoder.bool
      boolPort passiveAdv (fun d _ => twoDesc_length_le d) (fun d _ => twoElem_length_le d)
      (hpBound κ) (hpReply κ) (hcap κ) (hrun κ).1
  have habs_poly : PolynomiallyBounded
      (fun κ => 10 * (ucAbsorbBound (2 * (budget κ).env.steps) 0 + 1)) := by
    unfold ucAbsorbBound
    exact (PolynomiallyBounded.const 10).mul
      ((((PolynomiallyBounded.const 0).add (.const 1)).add
        (((PolynomiallyBounded.const 2).mul hpoly.env_poly.steps_poly).mul
          ((PolynomiallyBounded.const 0).add (.const 2)))).add (.const 1))
  obtain ⟨κ₀, hκ₀⟩ := eventually_half_add_invOrder_add_poly_lt_one habs_poly
  refine ⟨budget, Z', hpoly, hcap, haux, hQtot, hQ, hTM, hAdv, κ₀, fun κ hκ => ?_⟩
  have hlt := hκ₀ κ hκ
  rw [← NNReal.coe_lt_coe] at hlt ⊢
  push_cast at hlt ⊢
  linarith

end CslibFrontierTests.Crypto.UCMultiDHKeyExchange
