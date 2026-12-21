/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Protocols.UC.Computational
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow

/-!
# Tests for computational UC execution hardening and profile cuts

Strict private `module` client (0 public declarations) exercising:

1. **Concrete echo-doubling separation witness:** `echoIdeal` is `Protocol.IsPPT`,
   `echoDoublingSim` is `Adversary.IsPPT` with `PUnit` state and globally bounded `Unit` replies,
   `singlePingEnv` is `Environment.IsPPT`, and `AdversaryCap` holds globally—so `echoDoublingSim`
   passes unconstrained `Profile.all` (and even `(Profile.all _).withAdversaryCap`). Yet
   `not_protocolCap_echoDoublingSim` and `not_execCut_echoDoublingSim` prove that no computable
   `ProtocolCap` (hence no `Profile.execCut`) admits `echoDoublingSim` against `echoIdeal`,
   because its `κ + 1` doubling loop reaches reply length `2 ^ (κ + 1) + 1`. By contrast, the
   benign `constPingSim` satisfies `ExecCap`, targeting `Profile.execCut` and certifying that the
   output law of untruncated `exec echoIdeal constPingSim ∅ singlePingEnv` is realized by one
   strict-PPT machine via `Witness.isPPT_ideal_exec`.
2. **Non-degenerate relaying witness (`Profile.execCut` & `ReplyCap.of_global`):**
   against globally reply-bounded `bitEchoProto` and non-constant environment `auxBitEnv` (which
   relays `z.headD false` through the adversary to party `0`, producing `[true] ↦ true` and
   `[false] ↦ false`), distinct simulator `loggingBoolSim ≠ idBoolAdv` targets `Profile.execCut`
   via `ReplyCap.of_global` and certifies `IsPPT encBool` via `Witness.isPPT_ideal_exec`.
3. **Profile monotonicity, asymmetric transitivity, and dummy lifting:** exercises `Profile.all`,
   `.andTester`, `.withAdversaryCap`, `.execCut`, `EmulatesOn.mono` / `Witness.mono`, and
   `Witness.of_dummy`.
-/

set_option linter.privateModule false

open Cslib.ForMathlib (eventually_mul_add_one_pow_lt_pow)

namespace CslibFrontierTests.Crypto.UCComputationalHardening

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Computational
  Cslib.Probability Turing.MultiTapeTM

/-! ### Shared word ports -/

private def msgPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

private def unitPort : WordPort Unit Unit :=
  ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩

private def boolPort : WordPort Bool Bool :=
  ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

private def echoPartyPort : WordPort (Fin 2 × List Bool) (Option (List Bool)) :=
  WordPort.party msgPort

private def echoNetPort :
    WordPort (RoutedNetQ 2 (List Bool) (List Bool)) (RoutedNetR (List Bool) (List Bool)) :=
  WordPort.sum echoPartyPort msgPort

private def bitPartyPort : WordPort (Fin 2 × Bool) (Option Bool) :=
  WordPort.party boolPort

private def bitNetPort : WordPort (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit) :=
  WordPort.sum bitPartyPort unitPort

/-! ### 1. Concrete echo-doubling separation witness vs. `ExecCap` / `Profile.execCut` -/

/-- Minimal echoing protocol abstracting unbounded-echo functionalities: party inputs echo
`some w` and network queries echo `w`. -/
private def echoIdeal : Protocol 2 (List Bool) (List Bool) (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle
      | .inl (_, w), _ => pure (some w, PUnit.unit)
      | .inr w, _ => pure (w, PUnit.unit) }

private theorem echoIdeal_isPPT : echoIdeal.IsPPT echoPartyPort msgPort := by
  let iP := WordInterface.protocol echoPartyPort msgPort
  let EIn := encHandlerCall (encPPTParam 2) (encFinite iP.Channel) encBits
  have hw : ComputableInPolyTime
      (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool => x.2.1.2) EIn encBits := by
    unfold EIn encHandlerCall; fun_prop
  have hrepL : ComputableInPolyTime
      (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool =>
        echoPartyPort.reply (some (echoPartyPort.queryDecoder.decode x.2.1.2).2)) EIn encBits :=
    (ComputableInPolyTime.of_eq (encIn := encOption encBits) (encOut := encBits)
      (f := echoPartyPort.reply) (fun _ => rfl)).comp
      ((ComputableInPolyTime.optionSome encBits).comp
        (((ComputableInPolyTime.snd (encFinEnum (Fin 2)) encBits).comp
          echoPartyPort.queryDecoder.computableInPolyTime).comp hw))
  have htag : ComputableInPolyTime
      (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool => x.2.1.1)
      EIn (encFinite iP.Channel) := by unfold EIn encHandlerCall; fun_prop
  let branch : iP.Channel → PPTParam 2 × (iP.Channel × List Bool) × List Bool →
      FunctionOracleComp WordInterface.empty.Channel (List Bool × List Bool)
    | .inl (), x => pure (echoPartyPort.reply (some (echoPartyPort.queryDecoder.decode x.2.1.2).2),
        [])
    | .inr (), x => pure (x.2.1.2, [])
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    handle := (IsOraclePPTOn.finite_cases (branch := branch) htag fun
      | .inl () => (hrepL.prod (ComputableInPolyTime.const [])).isPPTOn.isOraclePPTOn
      | .inr () => (hw.prod (ComputableInPolyTime.const [])).isPPTOn.isOraclePPTOn).congr
        fun x _ _ _ => by
          rcases x with ⟨p, ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, req⟩, sw⟩ <;>
            simp only [branch, wordHandle, echoIdeal, punitWordCodec, WordInterface.protocol,
              WordInterface.sum, WordInterface.net, msgPort, Decoder.bits, encBits_apply,
              StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, map_pure] <;> rfl
    normalize := ComputableInPolyTime.const []
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ _ hout := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
      exact Nat.le_refl 0 }⟩

/-- Extract a network-channel echo payload from a routed reply. -/
private def extractNetEcho : RoutedNetR (List Bool) (List Bool) → List Bool
  | .inr w => w
  | .inl _ => []

private theorem extractNetEcho_decode (u : List Bool) :
    extractNetEcho (echoNetPort.replyDecoder.decode u) = if u.headD false then u.tail else [] := by
  cases u with
  | nil => rfl
  | cons b t => cases b <;> rfl

/-- Zero-state (`PUnit`), constant-reply (`Unit`) simulator that executes `κ + 1` sequential
echo-doubling rounds `w ↦ w ++ w` against the ideal network port. -/
private def echoDoublingSim :
    ExecAdversary 2 (List Bool) (List Bool) (List Bool) (List Bool) Unit Unit :=
  fun κ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ _ := do
        let _ ← OracleComp.iterate (κ + 1)
          (fun w => extractNetEcho <$>
            ProbOracleComp.query (spec := netSpec (RoutedNetQ 2 (List Bool) (List Bool))
              (RoutedNetR (List Bool) (List Bool))) (.inr (w ++ w))) [true]
        return ((), PUnit.unit) }

private theorem echoDoublingSim_step_ppt :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encBits) encBits
      (fun pair : (PPTParam 2 × (Unit × List Bool) × List Bool) × List Bool =>
        (fun u : List Bool => if u.headD false then u.tail else []) <$>
          (List.take pair.1.1.replyBound <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), true :: (pair.2 ++ pair.2)))) := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hlim : ComputableInPolyTime
      (fun pair : (PPTParam 2 × (Unit × List Bool) × List Bool) × List Bool =>
        pair.1.1.replyBound) (encProd EArg encBits) encUnary := by
    unfold EArg encHandlerCall; fun_prop
  have hq : ComputableInPolyTime
      (fun pair : (PPTParam 2 × (Unit × List Bool) × List Bool) × List Bool =>
        true :: (pair.2 ++ pair.2)) (encProd EArg encBits) encBits :=
    ComputableInPolyTime.bitsCons (.const true)
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.snd _ _))
  have hpost : ComputableInPolyTime (fun u : List Bool => if u.headD false then u.tail else [])
      encBits encBits :=
    ComputableInPolyTime.ite
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false)
      ComputableInPolyTime.bitsTail (ComputableInPolyTime.const [])
  exact (IsOraclePPTOn.query_take () hq hlim).map hpost

private theorem echoDoublingSim_isPPT : echoDoublingSim.IsPPT echoNetPort unitPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hcnt : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      x.1.secParam + 1) EArg encUnary := by unfold EArg encHandlerCall; fun_prop
  have hlim : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      x.1.replyBound) EArg encUnary := by unfold EArg encHandlerCall; fun_prop
  let stepFn (a : PPTParam 2 × (Unit × List Bool) × List Bool) (w : List Bool) :
      FunctionOracleComp Unit (List Bool) :=
    (fun u : List Bool => if u.headD false then u.tail else []) <$>
      (List.take a.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), true :: (w ++ w)))
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (input := EArg)
    (stateEncoding := encBits) (step := stepFn) hcnt (ComputableInPolyTime.const [true])
    echoDoublingSim_step_ppt
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun a _ next hnext => by
      dsimp only [stepFn] at hnext
      obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hu
      have htk := List.length_take_le a.1.replyBound w
      simp only [encBits_apply]; split_ifs
      · simp only [List.length_tail]; omega
      · simp only [List.length_nil]; omega)
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    handle := (hloop.map (ComputableInPolyTime.const (unitPort.reply (), []))).congr
      fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        dsimp only [wordHandle, echoDoublingSim, punitWordCodec, StateT.run,
          ProbOracleComp.lowerWith]
        rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, map_bind, map_pure,
          map_eq_bind_pure_comp, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
          OracleComp.interpret_iterate]
        refine congrArg (fun p => p >>= _)
          (congrArg (fun step => OracleComp.iterate (x.1.secParam + 1) step [true])
            (funext fun w => ?_))
        dsimp only [stepFn]
        rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
          ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, Functor.map_map]
        dsimp only [WordInterface.lowerQuery, WordInterface.net]
        rw [Functor.map_map]
        refine congrArg (fun f => f <$> _)
          (funext fun u => (extractNetEcho_decode (List.take x.1.replyBound u)).symm))
    normalize := ComputableInPolyTime.const []
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ _ hout := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
      exact Nat.le_refl 0 }⟩

private theorem echoDoublingSim_isReplyBounded :
    Machine.IsReplyBounded echoDoublingSim (WordInterface.net echoNetPort)
      (WordInterface.net unitPort) :=
  ⟨fun _ => (unitPort.reply ()).length, PolyBounded.const _, fun _ _ _ _ _ => le_rfl⟩

/-- Single-query environment that pings the adversary once on `unitPort` and outputs `true`. -/
private def singlePingEnv : Environment 2 (List Bool) (List Bool) Unit Unit :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (spec := execSpec 2 (List Bool) (List Bool) Unit Unit)
      (Sum.inr ())
    return true

private theorem singlePingEnv_isPPT : singlePingEnv.IsPPT echoPartyPort unitPort := by
  let iE := WordInterface.exec echoPartyPort unitPort
  have hq := IsOraclePPTOn.query_take (op := (Sum.inr () : iE.Channel))
    (ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBits) (unitPort.query ()))
    (by fun_prop : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary)
  refine (hq.map (ComputableInPolyTime.const (encIn := encBits) (encOut := encBool) true)).congr
    fun e _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      rw [Functor.map_map, map_eq_bind_pure_comp]
      simp only [singlePingEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.map_inr, Sum.elim_inr,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      rfl)

private theorem singlePingEnv_adversaryCap :
    AdversaryCap echoPartyPort echoNetPort unitPort echoDoublingSim ∅ singlePingEnv :=
  ReplyCap.of_global singlePingEnv ∅
    (echoDoublingSim_isReplyBounded.liftRight (iL := WordInterface.net echoPartyPort))

private theorem iter_double_length (k : ℕ) (w : List Bool) :
    (Nat.iterate (fun u => u ++ u) k w).length = 2 ^ k * w.length := by
  induction k generalizing w with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih (w ++ w), List.length_append, pow_succ]; ring

private theorem repliesFitOn_query_inv {ιI ιE α State : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ}
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {q : ιE} {cont : E q → ProbOracleComp E α} {s0 : m.State} {s : State}
    (h : RepliesFitOn m iI iE b L oracle (ProbOracleComp.query q >>= cont) s0 s) :
    (∀ x ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b ((m.handle q).run s0)) s).support,
      (iE.reply q x.1.1).length ≤ L) ∧
    (∀ x ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b ((m.handle q).run s0)) s).support,
      RepliesFitOn m iI iE b L oracle (cont x.1.1) x.1.2 x.2) := by
  generalize hp : (ProbOracleComp.query q >>= cont) = prog at h
  cases h with
  | pure _ _ _ => cases hp
  | coin _ => cases hp
  | query fits next =>
    cases hp
    exact ⟨fits, next⟩

private theorem repliesFitOn_echoIter (κ L k : ℕ) (w : List Bool)
    {α : Type} (cont : List Bool → ProbOracleComp
      (execSpec 2 (List Bool) (List Bool) (RoutedNetQ 2 (List Bool) (List Bool))
        (RoutedNetR (List Bool) (List Bool))) α)
    (hfit : RepliesFitOn (corruptRouter ∅ (echoIdeal κ ∅)) WordInterface.empty
      (WordInterface.exec echoPartyPort echoNetPort) 0 L (fun q => q.1.elim)
      (OracleComp.iterate k (fun u => extractNetEcho <$>
        ProbOracleComp.query (spec := execSpec 2 (List Bool) (List Bool)
          (RoutedNetQ 2 (List Bool) (List Bool)) (RoutedNetR (List Bool) (List Bool)))
          (Sum.inr (Sum.inr (u ++ u)))) w >>= cont) PUnit.unit PUnit.unit) :
    (0 < k → 2 ^ k * w.length + 1 ≤ L) ∧
      RepliesFitOn (corruptRouter ∅ (echoIdeal κ ∅)) WordInterface.empty
        (WordInterface.exec echoPartyPort echoNetPort) 0 L (fun q => q.1.elim)
        (cont (Nat.iterate (fun u => u ++ u) k w)) PUnit.unit PUnit.unit := by
  induction k generalizing cont with
  | zero =>
    rw [OracleComp.iterate_zero, pure_bind] at hfit
    exact ⟨fun h => absurd h (Nat.lt_irrefl 0), hfit⟩
  | succ k ih =>
    rw [OracleComp.iterate_succ, bind_assoc] at hfit
    have hstep := (ih (fun u => (extractNetEcho <$> ProbOracleComp.query
      (spec := execSpec 2 (List Bool) (List Bool) (RoutedNetQ 2 (List Bool) (List Bool))
        (RoutedNetR (List Bool) (List Bool))) (Sum.inr (Sum.inr (u ++ u)))) >>= cont) hfit).2
    rw [bind_map_left] at hstep
    let wₖ := Nat.iterate (fun u => u ++ u) k w
    obtain ⟨fits, next⟩ := repliesFitOn_query_inv hstep
    have hmem : ((Sum.inr (wₖ ++ wₖ), PUnit.unit), PUnit.unit) ∈
        (ProbOracleComp.runWith (fun q => q.1.elim)
          (ProbOracleComp.lowerWith WordInterface.empty 0
            (((corruptRouter ∅ (echoIdeal κ ∅)).handle (Sum.inr (Sum.inr (wₖ ++ wₖ)))).run
              PUnit.unit)) PUnit.unit).support := by
      rw [runWith_lowerWith_empty]
      have hEq : (((corruptRouter ∅ (echoIdeal κ ∅)).handle (Sum.inr (Sum.inr (wₖ ++ wₖ)))).run
          PUnit.unit) = pure (Sum.inr (wₖ ++ wₖ), PUnit.unit) := rfl
      rw [hEq]
      exact (PMF.mem_support_map_iff _ _ _).mpr
        ⟨(Sum.inr (wₖ ++ wₖ), PUnit.unit), Machine.mem_support_closeEval_pure.mpr rfl, rfl⟩
    have hlen := fits _ hmem
    change (true :: (wₖ ++ wₖ)).length ≤ L at hlen
    simp only [List.length_cons, List.length_append, wₖ, iter_double_length] at hlen
    refine ⟨fun _ => ?_, ?_⟩
    · have h2 : 2 ^ (k + 1) * w.length = 2 ^ k * w.length + 2 ^ k * w.length := by ring
      omega
    · simpa only [extractNetEcho, Function.iterate_succ_apply'] using next _ hmem

/-- Untruncated-execution separation witness: even though `echoIdeal` is `Protocol.IsPPT`,
`echoDoublingSim` is `Adversary.IsPPT` with `PUnit` state and globally bounded `Unit` replies,
`singlePingEnv` is `Environment.IsPPT`, and `AdversaryCap` holds globally, no polynomial-time
computable `ProtocolCap` exists for `(echoIdeal, echoDoublingSim, singlePingEnv)`. -/
private theorem not_protocolCap_echoDoublingSim :
    ¬ ProtocolCap echoPartyPort msgPort echoIdeal echoDoublingSim ∅ singlePingEnv := by
  rintro ⟨cap, hcap, hreach⟩
  obtain ⟨c, d, hcd⟩ := hcap.polyBounded_length.exists_le
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits :=
      ComputableInPolyTime.const []
    fun_prop
  obtain ⟨cp, dp, hcp⟩ := hp.polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (eventually_mul_add_one_pow_lt_pow ((c * (cp + 1 + 1) ^ d : ℕ) : ℝ) (dp * d)
      (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (cp + 1 + 1) ^ d * (κ + 1) ^ (dp * d) < 2 ^ κ := by
    exact_mod_cast hκR κ le_rfl
  let e : EnvParam := ⟨κ, 0, []⟩
  have hcap_le : cap e ≤ c * (cp + 1 + 1) ^ d * (κ + 1) ^ (dp * d) := by
    have h1 : (encEnvParam e).length ≤ cp * (κ + 1) ^ dp := by
      simpa only [encUnary_apply, List.length_replicate] using hcp κ
    have h2 : (encEnvParam e).length + 1 ≤ (cp + 1 + 1) * (κ + 1) ^ dp := by
      have hpow := Nat.one_le_pow dp (κ + 1) (Nat.succ_pos κ)
      calc (encEnvParam e).length + 1 ≤ cp * (κ + 1) ^ dp + (κ + 1) ^ dp :=
          Nat.add_le_add h1 hpow
        _ ≤ (cp + 1 + 1) * (κ + 1) ^ dp := by simp only [Nat.add_mul, one_mul]; omega
    have h3 : cap e ≤ c * ((encEnvParam e).length + 1) ^ d := by
      simpa only [encUnary_apply, List.length_replicate] using hcd e
    calc cap e ≤ c * ((cp + 1 + 1) * (κ + 1) ^ dp) ^ d :=
        h3.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 d))
      _ = c * (cp + 1 + 1) ^ d * (κ + 1) ^ (dp * d) := by rw [mul_pow, ← pow_mul, mul_assoc]
  have hfit := hreach e PUnit (fun q => q.1.elim) PUnit.unit PUnit.unit
    ((PMF.mem_support_pure_iff (PUnit.unit : ((corruptRouter ∅ (echoIdeal κ ∅)).State))
      PUnit.unit).mpr rfl)
  have habs : absorbAdversary ∅ echoDoublingSim singlePingEnv κ [] =
      OracleComp.iterate (κ + 1) (fun u => extractNetEcho <$>
        ProbOracleComp.query (spec := execSpec 2 (List Bool) (List Bool)
          (RoutedNetQ 2 (List Bool) (List Bool)) (RoutedNetR (List Bool) (List Bool)))
          (Sum.inr (Sum.inr (u ++ u)))) [true] >>= fun _ => pure true := by
    simp only [absorbAdversary, Machine.link, singlePingEnv, echoDoublingSim, liftAdversary,
      Machine.liftRight, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, Machine.liftRightProgram_bind,
      map_bind, map_pure, bind_assoc]
    rw [Machine.liftRightProgram, OracleComp.interpret_iterate]
    refine congrArg (fun p => p >>= _)
      (congrArg (fun step => OracleComp.iterate (κ + 1) step [true]) (funext fun u => ?_))
    rw [OracleComp.interpret_map, ← Machine.liftRightProgram, Machine.liftRightProgram_query]
  rw [habs] at hfit
  have hpow := (repliesFitOn_echoIter κ (cap e) (κ + 1) [true] (fun _ => pure true) hfit).1
    (Nat.succ_pos κ)
  simp only [List.length_singleton, mul_one, pow_succ] at hpow
  omega

/-- Hardened `Profile.execCut` rejects `echoDoublingSim` on `singlePingEnv`. -/
private theorem not_execCut_echoDoublingSim :
    ¬ (Profile.execCut echoPartyPort msgPort unitPort echoIdeal).Tests echoPartyPort unitPort
      echoDoublingSim ∅ singlePingEnv :=
  fun h => not_protocolCap_echoDoublingSim
    ((Profile.tests_execCut_iff echoPartyPort msgPort unitPort echoIdeal echoDoublingSim ∅
      singlePingEnv).mp h).2.2

/-- Unconstrained `Profile.all` (even with `withAdversaryCap`) admits `echoDoublingSim`, whereas
hardened `Profile.execCut` rejects it. -/
example :
    ((Profile.all echoNetPort).withAdversaryCap echoPartyPort unitPort).Eligible unitPort
      echoDoublingSim ∧
    ((Profile.all echoNetPort).withAdversaryCap echoPartyPort unitPort).Tests echoPartyPort
      unitPort echoDoublingSim ∅ singlePingEnv ∧
    ¬ (Profile.execCut echoPartyPort msgPort unitPort echoIdeal).Tests echoPartyPort unitPort
      echoDoublingSim ∅ singlePingEnv :=
  ⟨(Profile.eligible_all_iff echoNetPort unitPort echoDoublingSim).mpr echoDoublingSim_isPPT,
   ⟨singlePingEnv_isPPT, trivial, singlePingEnv_adversaryCap⟩,
   not_execCut_echoDoublingSim⟩

/-- Benign single-query simulator sending `[]` once on `echoNetPort` (contrast with
`echoDoublingSim`). -/
private def constPingSim :
    ExecAdversary 2 (List Bool) (List Bool) (List Bool) (List Bool) Unit Unit :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ _ := do
        let _ ← ProbOracleComp.query (spec := netSpec (RoutedNetQ 2 (List Bool) (List Bool))
          (RoutedNetR (List Bool) (List Bool))) (.inr [])
        return ((), PUnit.unit) }

private theorem constPingSim_isPPT : constPingSim.IsPPT echoNetPort unitPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hlim : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.replyBound) EArg encUnary := by
    unfold EArg encHandlerCall; fun_prop
  have hq := IsOraclePPTOn.query_take (input := EArg) ()
    (ComputableInPolyTime.const (echoNetPort.query (.inr []))) hlim
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    handle := (hq.map (ComputableInPolyTime.const (unitPort.reply (), []))).congr
      fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        rw [Functor.map_map, map_eq_bind_pure_comp]
        simp only [wordHandle, constPingSim, punitWordCodec, WordInterface.net, StateT.run,
          ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
          ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        exact ((map_bind (m := FunctionOracleComp Unit) _ _ _).trans
          (bind_congr fun _ => map_pure (f := FunctionOracleComp Unit) _ _)).symm)
    normalize := ComputableInPolyTime.const []
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ _ hout := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
      exact Nat.le_refl 0 }⟩

private theorem constPingSim_execCap :
    ExecCap echoPartyPort msgPort unitPort echoIdeal constPingSim ∅ singlePingEnv := by
  refine ⟨ReplyCap.of_global singlePingEnv ∅
      (Machine.IsReplyBounded.liftRight (iL := WordInterface.net echoPartyPort)
        ⟨fun _ => (unitPort.reply ()).length, PolyBounded.const _, fun _ _ _ _ _ => le_rfl⟩),
    fun _ => 1, ComputableInPolyTime.const 1, fun e _ o sO s0 _ => ?_⟩
  have habs : absorbAdversary ∅ constPingSim singlePingEnv e.secParam e.aux =
      ProbOracleComp.query (spec := execSpec 2 (List Bool) (List Bool)
        (RoutedNetQ 2 (List Bool) (List Bool)) (RoutedNetR (List Bool) (List Bool)))
        (Sum.inr (Sum.inr [])) >>= fun _ => pure true := by
    simp only [absorbAdversary, Machine.link, singlePingEnv, constPingSim, liftAdversary,
      Machine.liftRight, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_query, Machine.liftRightProgram_pure, map_bind, map_pure,
      bind_assoc]
  rw [habs]
  refine RepliesFitOn.query_of_run_eq_pure (Sum.inr (Sum.inr [])) s0 PUnit.unit rfl ?_
    (.pure _ _ _)
  change (true :: ([] : List Bool)).length ≤ 1
  simp only [List.length_cons, List.length_nil, le_refl]

/-- Positive `Profile.execCut` + `Witness.isPPT_ideal_exec`: a witness for `constPingSim`
targeting `Profile.execCut` certifies that the output law of untruncated
`exec echoIdeal constPingSim ∅ singlePingEnv` is realized by one strict-PPT machine. -/
example :
    IsPPT encBool (fun κ z => exec echoIdeal constPingSim ∅ singlePingEnv κ z) := by
  let p := (Profile.all echoNetPort).andTester (fun _ C Z => C = ∅ ∧ Z = singlePingEnv)
  have hw : Witness echoPartyPort unitPort p
      (Profile.execCut echoPartyPort msgPort unitPort echoIdeal) echoIdeal echoIdeal
      constPingSim constPingSim :=
    ⟨(Profile.eligible_execCut_iff echoPartyPort msgPort unitPort echoIdeal constPingSim).mpr
        constPingSim_isPPT,
     fun C Z hz => by
       obtain ⟨rfl, rfl⟩ := hz.2.2
       exact (Profile.tests_execCut_iff echoPartyPort msgPort unitPort echoIdeal constPingSim ∅
         singlePingEnv).mpr ⟨hz.1, constPingSim_execCap⟩,
     fun _ _ _ => Close.of_eval_eq fun _ _ => rfl⟩
  exact hw.isPPT_ideal_exec rfl (fun hT => hT.2)
    (WordPort.computable_partyIndex msgPort) echoIdeal_isPPT
    ⟨singlePingEnv_isPPT, trivial, rfl, rfl⟩

/-! ### 2. Non-degenerate relaying witness (`Profile.execCut` & `ReplyCap.of_global`) -/

/-- Globally reply-bounded protocol echoing one bit per party input. -/
private def bitEchoProto : Protocol 2 Bool Bool Unit Unit := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle
      | .inl (_, b), _ => pure (some b, PUnit.unit)
      | .inr (), _ => pure ((), PUnit.unit) }

private theorem bitEchoProto_isPPT : bitEchoProto.IsPPT bitPartyPort unitPort := by
  let iP := WordInterface.protocol bitPartyPort unitPort
  let EIn := encHandlerCall (encPPTParam 2) (encFinite iP.Channel) encBits
  have hw : ComputableInPolyTime
      (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool => x.2.1.2) EIn encBits := by
    unfold EIn encHandlerCall; fun_prop
  have hrepL : ComputableInPolyTime
      (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool =>
        bitPartyPort.reply (some (bitPartyPort.queryDecoder.decode x.2.1.2).2)) EIn encBits :=
    (ComputableInPolyTime.of_eq (encIn := encOption encBool) (encOut := encBits)
      (f := bitPartyPort.reply) (fun _ => rfl)).comp
      ((ComputableInPolyTime.optionSome encBool).comp
        (((ComputableInPolyTime.snd (encFinEnum (Fin 2)) encBool).comp
          bitPartyPort.queryDecoder.computableInPolyTime).comp hw))
  have htag : ComputableInPolyTime
      (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool => x.2.1.1)
      EIn (encFinite iP.Channel) := by unfold EIn encHandlerCall; fun_prop
  let branch : iP.Channel → PPTParam 2 × (iP.Channel × List Bool) × List Bool →
      FunctionOracleComp WordInterface.empty.Channel (List Bool × List Bool)
    | .inl (), x => pure (bitPartyPort.reply (some (bitPartyPort.queryDecoder.decode x.2.1.2).2),
        [])
    | .inr (), _ => pure (unitPort.reply (), [])
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    handle := (IsOraclePPTOn.finite_cases (branch := branch) htag fun
      | .inl () => (hrepL.prod (ComputableInPolyTime.const [])).isPPTOn.isOraclePPTOn
      | .inr () => (ComputableInPolyTime.const (unitPort.reply (), [])).isPPTOn.isOraclePPTOn
      ).congr fun x _ _ _ => by
        rcases x with ⟨p, ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, req⟩, sw⟩ <;>
          simp only [branch, wordHandle, bitEchoProto, punitWordCodec, WordInterface.protocol,
            WordInterface.sum, WordInterface.net, StateT.run, ProbOracleComp.lowerWith,
            ProbOracleComp.simulate_pure, map_pure] <;> rfl
    normalize := ComputableInPolyTime.const []
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ _ hout := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
      exact Nat.le_refl 0 }⟩

private theorem bitEchoProto_isReplyBounded :
    Machine.IsReplyBounded bitEchoProto WordInterface.empty
      (WordInterface.protocol bitPartyPort unitPort) :=
  ⟨fun _ => 2, PolyBounded.const 2, fun _ q _ x hx => by
    rcases q with ⟨_, b⟩ | ⟨⟩
    · simp only [bitEchoProto, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_pure] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      change (bitPartyPort.reply (some b)).length ≤ 2
      dsimp only [bitPartyPort, WordPort.party, boolPort]
      cases b <;> decide
    · simp only [bitEchoProto, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_pure] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      change (unitPort.reply ()).length ≤ 2
      dsimp only [unitPort]; decide⟩

/-- Passive bit-relaying adversary (always returns `b`, keeping state `false`). -/
private def idBoolAdv : ExecAdversary 2 Bool Bool Unit Unit Bool Bool := fun _ _ =>
  { State := Bool, init := pure false, handle b s := pure (b, s) }

/-- Distinct bit-relaying simulator: returns `b` on its first activation (matching `idBoolAdv`
on single-query `auxBitEnv`), flips subsequent calls (`if s then !b else b`), and latches state
to `true`. -/
private def loggingBoolSim : ExecAdversary 2 Bool Bool Unit Unit Bool Bool := fun _ _ =>
  { State := Bool, init := pure false, handle b s := pure (if s then !b else b, true) }

private theorem loggingBoolSim_ne_idBoolAdv : loggingBoolSim ≠ idBoolAdv := by
  let Z₂ : Environment 2 Bool Bool Bool Bool := fun _ _ => do
    let _ ← ProbOracleComp.query (spec := execSpec 2 Bool Bool Bool Bool) (Sum.inr true)
    ProbOracleComp.query (spec := execSpec 2 Bool Bool Bool Bool) (Sum.inr true)
  have hlog : exec bitEchoProto loggingBoolSim ∅ Z₂ 0 [] = pure false := by
    rw [exec_eq_exec_dummy, exec_dummyAdversary]
    simp only [absorbAdversary, Machine.run, Machine.link, Z₂, loggingBoolSim, liftAdversary,
      Machine.liftRight, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, Machine.liftRightProgram_pure,
      map_pure, ↓reduceIte, Bool.not_true, Machine.closeProgram_pure,
      corruptRouter, bitEchoProto]
  have hid : exec bitEchoProto idBoolAdv ∅ Z₂ 0 [] = pure true := by
    rw [exec_eq_exec_dummy, exec_dummyAdversary]
    simp only [absorbAdversary, Machine.run, Machine.link, Z₂, idBoolAdv, liftAdversary,
      Machine.liftRight, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, Machine.liftRightProgram_pure,
      map_pure, Machine.closeProgram_pure, corruptRouter, bitEchoProto]
  intro h
  have h1 := congrArg (fun A => (exec bitEchoProto A ∅ Z₂ 0 []).eval true) h
  rw [hlog, hid] at h1
  simp only [ProbComp.eval_pure, PMF.pure_apply_self, PMF.pure_apply, Bool.true_eq_false,
    ↓reduceIte, zero_ne_one] at h1

private theorem loggingBoolSim_isPPT : loggingBoolSim.IsPPT bitNetPort boolPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hb : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      Decoder.bool.decode x.2.1.2) EArg encBool :=
    Decoder.bool.computableInPolyTime.comp (by unfold EArg encHandlerCall; fun_prop)
  have hs : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      Decoder.bool.decode x.2.2) EArg encBool :=
    Decoder.bool.computableInPolyTime.comp (by unfold EArg encHandlerCall; fun_prop)
  have hrep : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      boolPort.reply (if Decoder.bool.decode x.2.2 then !(Decoder.bool.decode x.2.1.2)
        else Decoder.bool.decode x.2.1.2)) EArg encBits :=
    (ComputableInPolyTime.ite hs (ComputableInPolyTime.bool_not.comp hb) hb).encoding_comp
  have hnext : ComputableInPolyTime (fun _ : PPTParam 2 × (Unit × List Bool) × List Bool =>
      encBool true) EArg encBits :=
    ComputableInPolyTime.const (encBool true)
  refine ⟨{
    codec := fun _ _ => ⟨encBool, Decoder.bool.decode, Decoder.bool.decode_enc⟩
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encBool false)).isPPTOn
    handle := (hrep.prod hnext).isPPTOn.isOraclePPTOn.congr fun x _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        simp only [wordHandle, loggingBoolSim, WordInterface.net, boolPort, StateT.run,
          ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, ProbOracleComp.sample_pure]
        exact (map_pure _ _).symm)
    normalize := (Decoder.bool.computableInPolyTime.comp
      (ComputableInPolyTime.snd _ _)).encoding_comp
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ _ hout := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
      exact Nat.le_refl _ }⟩

private theorem loggingBoolSim_isReplyBounded :
    Machine.IsReplyBounded loggingBoolSim (WordInterface.net bitNetPort)
      (WordInterface.net boolPort) :=
  ⟨fun _ => 1, PolyBounded.const 1, fun _ b s x hx => by
    let s' : Bool := s
    simp only [loggingBoolSim, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_pure] at hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    change (boolPort.reply (if s' then !b else b)).length ≤ 1
    dsimp only [boolPort]; cases s' <;> cases b <;> decide⟩

/-- Non-constant environment relaying `z.headD false` through the adversary to party `0`. -/
private def auxBitEnv : Environment 2 Bool Bool Bool Bool := fun _ z => do
  let b ← ProbOracleComp.query (spec := execSpec 2 Bool Bool Bool Bool)
    (Sum.inr (z.headD false))
  let out ← ProbOracleComp.query (spec := execSpec 2 Bool Bool Bool Bool)
    (Sum.inl ((0 : Fin 2), b))
  return out.getD false

private theorem auxBitEnv_isPPT : auxBitEnv.IsPPT bitPartyPort boolPort := by
  let iE := WordInterface.exec bitPartyPort boolPort
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hq1 := IsOraclePPTOn.query_take (op := (Sum.inr () : iE.Channel))
    (((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      (by fun_prop : ComputableInPolyTime EnvParam.aux encEnvParam encBits)).encoding_comp) hlim
  have hdec1 : ComputableInPolyTime
      (fun pair : EnvParam × List Bool =>
        bitPartyPort.query ((0 : Fin 2), Decoder.bool.decode pair.2))
      (encProd encEnvParam encBits) encBits :=
    ((ComputableInPolyTime.const (encIn := encProd encEnvParam encBits)
        (encOut := encFinEnum (Fin 2)) (0 : Fin 2)).prod
      (Decoder.bool.computableInPolyTime.comp (ComputableInPolyTime.snd _ _))).encoding_comp
  have hq2 := IsOraclePPTOn.query_take (op := (Sum.inl () : iE.Channel)) hdec1
    (hlim.comp (ComputableInPolyTime.fst encEnvParam encBits))
  have hpost : ComputableInPolyTime (fun w : List Bool =>
      (bitPartyPort.replyDecoder.decode w).getD false) encBits encBool :=
    (ComputableInPolyTime.optionGetD encBool).comp
      (bitPartyPort.replyDecoder.computableInPolyTime.prod (ComputableInPolyTime.const false))
  refine (hq1.bind_with (second := fun e w =>
      (fun u => (bitPartyPort.replyDecoder.decode u).getD false) <$>
        (List.take e.replyBound <$> ProbOracleComp.query
          (spec := fun _ : iE.Channel × List Bool => List Bool)
          (Sum.inl (), bitPartyPort.query ((0 : Fin 2), Decoder.bool.decode w))))
      (hq2.map hpost)).congr fun e _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
    refine (bind_map_left (m := FunctionOracleComp iE.Channel) _ _ _).trans ?_
    simp only [auxBitEnv, iE, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      WordInterface.exec, WordInterface.sum, WordInterface.net, boolPort,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine bind_congr (m := FunctionOracleComp (Unit ⊕ Unit)) fun w => ?_
    exact (Functor.map_map (f := FunctionOracleComp (Unit ⊕ Unit)) _ _ _).trans
      (map_eq_bind_pure_comp (m := FunctionOracleComp (Unit ⊕ Unit)) _ _))

/-- Non-degenerate global-cap witness (`Profile.execCut` + `ReplyCap.of_global` +
`Witness.isPPT_ideal_exec`): distinct `loggingBoolSim ≠ idBoolAdv` reproduces the non-constant
output `z.headD false` on `auxBitEnv` across all `C` and certifies `IsPPT encBool`. -/
example :
    loggingBoolSim ≠ idBoolAdv ∧
    (exec bitEchoProto loggingBoolSim ∅ auxBitEnv 0 [true]).eval true = 1 ∧
    (exec bitEchoProto loggingBoolSim ∅ auxBitEnv 0 [false]).eval false = 1 ∧
    IsPPT encBool (fun κ z => exec bitEchoProto loggingBoolSim ∅ auxBitEnv κ z) := by
  have habs_id (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
      absorbAdversary C idBoolAdv auxBitEnv κ z =
        ProbOracleComp.query (spec := execSpec 2 Bool Bool (RoutedNetQ 2 Bool Unit)
          (RoutedNetR Bool Unit)) (Sum.inl ((0 : Fin 2), z.headD false)) >>= fun out =>
          pure (out.getD false) := by
    simp only [absorbAdversary, Machine.link, auxBitEnv, idBoolAdv, liftAdversary,
      Machine.liftRight, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, StateT.lift,
      Machine.liftRightProgram_pure, map_bind, map_pure, bind_assoc]
  have habs_log (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
      absorbAdversary C loggingBoolSim auxBitEnv κ z =
        ProbOracleComp.query (spec := execSpec 2 Bool Bool (RoutedNetQ 2 Bool Unit)
          (RoutedNetR Bool Unit)) (Sum.inl ((0 : Fin 2), z.headD false)) >>= fun out =>
          pure (out.getD false) := by
    simp only [absorbAdversary, Machine.link, auxBitEnv, loggingBoolSim, liftAdversary,
      Machine.liftRight, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, StateT.lift,
      Machine.liftRightProgram_pure, map_bind, map_pure, bind_assoc]
    rfl
  have heval_log (z : List Bool) :
      exec bitEchoProto loggingBoolSim ∅ auxBitEnv 0 z = pure (z.headD false) := by
    rw [exec_eq_exec_dummy, exec_dummyAdversary, habs_log]
    simp only [Machine.run, Machine.link, corruptRouter, bitEchoProto,
      Finset.notMem_empty, ↓reduceIte, ProbOracleComp.sample_pure, pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, StateT.run,
      map_pure, Option.getD_some, Machine.closeProgram_pure]
  let p := (Profile.all bitNetPort).andTester (fun _ _ Z => Z = auxBitEnv)
  have hw : Witness bitPartyPort boolPort p
      (Profile.execCut bitPartyPort unitPort boolPort bitEchoProto) bitEchoProto bitEchoProto
      idBoolAdv loggingBoolSim :=
    ⟨(Profile.eligible_execCut_iff bitPartyPort unitPort boolPort bitEchoProto loggingBoolSim).mpr
        loggingBoolSim_isPPT,
     fun C Z hz =>
       (Profile.tests_execCut_iff bitPartyPort unitPort boolPort bitEchoProto loggingBoolSim
         C Z).mpr
         ⟨hz.1,
          ⟨ReplyCap.of_global Z C
             (loggingBoolSim_isReplyBounded.liftRight (iL := WordInterface.net bitPartyPort)),
           ReplyCap.of_global (absorbAdversary C loggingBoolSim Z) C
             bitEchoProto_isReplyBounded.routeCorrupt⟩⟩,
     fun C Z hz => by
       obtain rfl := hz.2.2
       exact Close.of_eval_eq fun κ z => by
         rw [exec_eq_exec_dummy bitEchoProto idBoolAdv,
           exec_eq_exec_dummy bitEchoProto loggingBoolSim]
         exact congrArg (fun E => (exec bitEchoProto (dummyAdversary 2 _ _) C E κ z).eval)
           (funext fun κ' => funext fun z' => (habs_id C κ' z').trans (habs_log C κ' z').symm)⟩
  exact ⟨loggingBoolSim_ne_idBoolAdv,
    by rw [heval_log]; simp [ProbComp.eval_pure],
    by rw [heval_log]; simp [ProbComp.eval_pure],
    hw.isPPT_ideal_exec rfl (fun hT => hT.2) (WordPort.computable_partyIndex boolPort)
      bitEchoProto_isPPT ⟨auxBitEnv_isPPT, trivial, rfl⟩⟩

/-! ### 3. Profile monotonicity (`EmulatesOn.mono`) and dummy lifting -/

/-- Asymmetric intermediate profiles `t₁` (carrying `Profile.execCut`) and `t₂` (`Profile.all`)
chain cleanly through `EmulatesOn.mono` and `EmulatesOn.trans`. -/
example :
    let p : Profile 2 (List Bool) (List Bool) (List Bool) (List Bool) Unit Unit :=
      { network := echoNetPort
        adversary := fun A => A = constPingSim
        tester := fun _ C Z => C = ∅ ∧ Z = singlePingEnv }
    let t₂ := Profile.all echoNetPort
    EmulatesOn echoPartyPort unitPort p t₂ echoIdeal echoIdeal := by
  intro p t₂
  let t₁ := Profile.execCut echoPartyPort msgPort unitPort echoIdeal
  have h1 : EmulatesOn echoPartyPort unitPort p t₁ echoIdeal echoIdeal := by
    intro A hA
    obtain ⟨_, rfl⟩ := hA
    exact ⟨constPingSim,
      ⟨(Profile.eligible_execCut_iff echoPartyPort msgPort unitPort echoIdeal constPingSim).mpr
          constPingSim_isPPT,
       fun C Z hz => by
         obtain ⟨rfl, rfl⟩ := hz.2
         exact (Profile.tests_execCut_iff echoPartyPort msgPort unitPort echoIdeal constPingSim
           ∅ singlePingEnv).mpr ⟨singlePingEnv_isPPT, constPingSim_execCap⟩,
       fun _ _ _ => Close.of_eval_eq fun _ _ => rfl⟩⟩
  have h2 : EmulatesOn echoPartyPort unitPort t₂ t₂ echoIdeal echoIdeal :=
    fun A hA => ⟨A, hA, fun _ _ hz => hz, fun _ _ _ => Close.of_eval_eq fun _ _ => rfl⟩
  exact (h1.mono (fun _ ha => ha)
    (fun S hS => (Profile.eligible_all_iff echoNetPort unitPort S).mpr hS.1)
    (fun _ _ _ _ hz => hz)
    (fun _ S _ _ C Z _ ht => (Profile.tests_all_iff echoNetPort echoPartyPort unitPort S C Z).mpr
      ht.1)).trans h2

/-- `Witness.of_dummy` lifts the dummy witness for `echoIdeal` across `constPingSim`. -/
example :
    let p : Profile 2 (List Bool) (List Bool) (List Bool) (List Bool) Unit Unit :=
      { network := echoNetPort, adversary := fun A => A = constPingSim,
        tester := fun _ _ _ => True }
    EmulatesOn echoPartyPort unitPort p (Profile.all echoNetPort) echoIdeal echoIdeal := by
  intro p
  let pDum : Profile 2 (List Bool) (List Bool) (List Bool) (List Bool)
      (RoutedNetQ 2 (List Bool) (List Bool)) (RoutedNetR (List Bool) (List Bool)) :=
    (Profile.all echoNetPort).andTester (fun _ _ _ => True)
  have hDum : Witness echoPartyPort echoNetPort pDum (Profile.all echoNetPort) echoIdeal echoIdeal
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) :=
    ⟨(Profile.eligible_all_iff echoNetPort echoNetPort _).mpr
        (Adversary.isPPT_dummyAdversary 2 echoNetPort),
     fun _ _ hz => (Profile.tests_all_iff echoNetPort echoPartyPort echoNetPort _ _ _).mpr hz.1,
     fun _ _ _ => Close.of_eval_eq fun _ _ => rfl⟩
  intro A hA
  obtain ⟨_, rfl⟩ := hA
  exact ⟨_, hDum.of_dummy
    ((Profile.eligible_all_iff echoNetPort unitPort _).mpr
      (constPingSim_isPPT.comp_of_replyBounded_subsingleton
        (Adversary.isPPT_dummyAdversary 2 echoNetPort)
        (Machine.isReplyBounded_id (WordInterface.net echoNetPort))
        (fun _ _ => inferInstanceAs (Subsingleton PUnit))))
    (fun C Z hz =>
      ⟨hz.1.absorbAdversary constPingSim_isPPT
        ⟨fun _ => (unitPort.reply ()).length, PolyBounded.const _, fun _ _ _ _ _ => le_rfl⟩ C,
       trivial, trivial⟩)
    (fun _ _ hz _ => (Profile.tests_all_iff echoNetPort echoPartyPort unitPort _ _ _).mpr hz.1)⟩

end CslibFrontierTests.Crypto.UCComputationalHardening
