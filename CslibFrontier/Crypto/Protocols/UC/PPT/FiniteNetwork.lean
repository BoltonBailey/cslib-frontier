/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-! # Strict-PPT certificates for finite-state network handlers

The initial state and transition table are independent of the security parameter. The
transition program may use the adversarial network. A word-level certificate for each
lowered transition therefore suffices by finite dispatch on the coalition, request and
decoded state. This construction is used by the coin-tossing and receiver-output AND simulators.

## Main results

* `Cslib.Crypto.Protocols.UC.PPTCertificate.ofFiniteNetwork`: lifts lowered finite-state
  transition certificates on a finite-query network port to a `PPTCertificate`.
* `Cslib.Crypto.Protocols.UC.WordPort.isOraclePPTOn_lowerWith_of_fairCoins`: lowers a fair-coin
  network computation over a finite-reply port to `IsOraclePPTOn`.
* `Cslib.Crypto.Protocols.UC.wordStep_pure_of_narrow_isPPT`: strict-PPT certificate for a pure
  finite-state word step that reads its query through a finite polynomial-time tag.
* `Cslib.Crypto.Protocols.UC.IdealFunctionality.wordStep_isPPTOn`: strict-PPT certificate for a
  deterministic `IdealFunctionality.wordStep` computable in polynomial time under total decoders.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-- Lift certificates for individual finite-state transitions to the actual encoded network
machine, including decoding arbitrary words, the imported-reply prefix bound and state growth. -/
@[expose] def PPTCertificate.ofFiniteNetwork {n : ℕ} {State AQ AR NQ NR : Type}
    [Finite State] [Finite AQ]
    (initial : State) (step : Finset (Fin n) → AQ → State →
      ProbOracleComp (netSpec NQ NR) (AR × State))
    (ideal : WordPort NQ NR) (real : WordPort AQ AR)
    (enc : State ↪ List Bool) (decoder : Decoder enc) (capacity : ℕ)
    (fits : ∀ s, (enc s).length ≤ capacity)
    (lower : ∀ C q s, IsOraclePPTOn (Operation := Unit) encUnary (encProd real.reply enc)
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net ideal) limit (step C q s))) :
    PPTCertificate (n := n) (fun _ C => { State := State, init := pure initial, handle := step C })
      (WordInterface.net ideal) (WordInterface.net real) where
  codec _ _ := ⟨enc, decoder.decode, decoder.decode_enc⟩
  init := (ComputableInPolyTime.const (encIn := encPPTParam n) (encOut := encBits)
    (enc initial)).isPPTOn
  normalize := by
    have _ := decoder.computableInPolyTime
    polytime
  handle := by
    let Call := PPTParam n × (Unit × List Bool) × List Bool
    let encCall := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
    have _ := real.queryDecoder.computableInPolyTime
    have _ := decoder.computableInPolyTime
    let tag : Call → Finset (Fin n) × AQ × State :=
      fun x => (x.1.corrupted, real.queryDecoder.decode x.2.1.2, decoder.decode x.2.2)
    let branch : Finset (Fin n) × AQ × State → Call → FunctionOracleComp Unit
        (List Bool × List Bool) :=
      fun ⟨C, q, s⟩ x => (fun r : AR × State => (real.reply r.1, enc r.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net ideal) x.1.replyBound (step C q s)
    have hcases : IsOraclePPTOn encCall (encProd encBits encBits) (fun x => branch (tag x) x) :=
      IsOraclePPTOn.finite_cases
        (tagEncoding := encProd (encFinite (Finset (Fin n))) (encProd real.query enc))
        (tag := tag) (branch := branch) (by polytime [encCall, encHandlerCall, tag])
        (fun ⟨C, q, s⟩ =>
          ((lower C q s).map (f := fun r : AR × State => (real.reply r.1, enc r.2))
            (ComputableInPolyTime.of_eq (encOut := encProd encBits encBits)
              fun _ => rfl)).preprocess
            (input := encCall) (prepare := fun x => x.1.replyBound)
            (by polytime [encCall, encHandlerCall]))
    exact hcases.congr fun _ _ _ _ => rfl
  growth _ _ := capacity
  growth_poly := PolyBounded.const capacity
  preserve _ _ _ _ hr := by
    obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    exact (fits v.2).trans (Nat.le_add_left _ _)

/-- Any `ProbOracleComp (netSpec Q R) α` that only samples fair bits (`unifFin 1`) and queries a
finite-reply `WordPort Q R` lowers to a uniform strict-oracle-PPT computation on
`WordInterface.net port`. -/
theorem WordPort.isOraclePPTOn_lowerWith_of_fairCoins {Q R α : Type}
    (port : WordPort Q R) [Finite R] {out : α ↪ List Bool}
    (p : ProbOracleComp (netSpec Q R) α)
    (hp : OracleComp.QueriesSatisfy (Sum.elim (· = 1) (fun _ => True)) p) :
    IsOraclePPTOn (Operation := Unit) encUnary out
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net port) limit p) := by
  have hunif : IsPPTOn encUnary (encFinite (Fin 2)) (fun _ => ProbComp.unifFin 1) :=
    ((isPPTOn_uniform_bool encUnary).map (ComputableInPolyTime.of_finite
      (fun b : Bool => if b then (1 : Fin 2) else 0))).congr fun _ => by
      ext i
      fin_cases i <;>
        simp [ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply, tsum_fintype]
  induction p with
  | pure a =>
    exact (port.lowerWith_pure (lim := id) (ComputableInPolyTime.const a)).congr
      fun _ _ _ _ => rfl
  | liftBind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    cases q with
    | inl n =>
      obtain rfl : n = 1 := hq
      have hk : IsOraclePPTOn (Operation := Unit) (encProd encUnary (encFinite (Fin 2))) out
          fun z : ℕ × Fin 2 => ProbOracleComp.lowerWith (WordInterface.net port) z.1 (cont z.2) :=
        IsOraclePPTOn.finite_cases (tag := Prod.snd) (ComputableInPolyTime.snd encUnary _)
          fun b => (ih b (hcont b)).preprocess (ComputableInPolyTime.fst encUnary _)
      exact (port.lowerWith_sampleBind (lim := id) (k := fun _ => cont) hunif hk).congr
        fun _ _ _ _ => rfl
    | inr req =>
      exact (port.lowerWith_queryBind (lim := id) ComputableInPolyTime.id'
        (ComputableInPolyTime.const req) fun r => ih r (hcont r)).congr
        fun _ _ _ _ => rfl

/-- A pure finite-state word step is strict PPT under the `noncomputable` unary-rank
`Decoder.finite S` state codec whenever it depends on the query only through a finite tag
`narrowQ q` that is polynomial-time computable from the query word (`hnarrow`, `heq`); a finite
query type takes `narrowQ = unnarrowQ = id`. The step table is a fixed
`ComputableInPolyTime.of_finite` witness, so the certificate is not uniform in `Nat.card QT` or
`Nat.card S` (`#5285`). -/
theorem wordStep_pure_of_narrow_isPPT {Q R S QT : Type}
    [Finite S] [Nonempty S] [Finite QT] {encQT : QT ↪ List Bool}
    (port : WordPort Q R) (narrowQ : Q → QT) (unnarrowQ : QT → Q)
    (step : Q → S → R × S)
    (hnarrow : ComputableInPolyTime (fun w : List Bool => narrowQ (port.queryDecoder.decode w))
      encBits encQT)
    (heq : ∀ (q : Q) (s : S), step q s = step (unnarrowQ (narrowQ q)) s) :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep port (WordCodec.ofDecoder (Decoder.finite S))
        fun q s => pure (step q s)) := by
  let dec := Decoder.finite S
  let codec := WordCodec.ofDecoder dec
  let fn : QT × S → List Bool × List Bool := fun (qt, s) =>
    let res := step (unnarrowQ qt) s
    (port.reply res.1, codec.enc res.2)
  have hfn : ComputableInPolyTime fn (encProd encQT (encFinite S))
      (encProd encBits encBits) := ComputableInPolyTime.of_finite _
  have _ : ComputableInPolyTime codec.decode encBits (encFinite S) := dec.computableInPolyTime
  have hcomp : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        fn (narrowQ (port.queryDecoder.decode p.1), codec.decode p.2))
      (encProd encBits encBits) (encProd encBits encBits) := by
    realize_ppt
  refine hcomp.isPPTOn.congr fun p => ?_
  dsimp only [IdealFunctionality.wordStep, StateT.run, fn]
  rw [map_pure, ProbComp.eval_pure]
  conv_rhs => rw [heq]
  rfl

/-- Lifting a deterministic transition `stepFn` computable in polynomial time under `port` and
`decSt` yields a uniform strict-PPT `IdealFunctionality.wordStep`. -/
theorem IdealFunctionality.wordStep_isPPTOn {Q R S : Type} {port : WordPort Q R}
    {encSt : S ↪ List Bool} (decSt : Decoder encSt)
    (stepFn : Q × S → R × S) (step : Q → StateT S ProbComp R)
    (hEq : ∀ q s, (step q).run s = pure (stepFn (q, s)))
    (hPoly : ComputableInPolyTime stepFn (encProd port.query encSt) (encProd port.reply encSt)) :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep port (WordCodec.ofDecoder decSt) step) := by
  have hW : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (fun r : R × S => (port.reply r.1, encSt r.2))
          (stepFn (port.queryDecoder.decode p.1, decSt.decode p.2)))
      (encProd encBits encBits) (encProd encBits encBits) :=
    (hPoly.comp ((port.queryDecoder.computableInPolyTime.comp (.fst encBits encBits)).prod
      (decSt.computableInPolyTime.comp (.snd encBits encBits)))).of_enc_eq fun _ => rfl
  exact hW.isPPTOn.congr fun _ => by
    dsimp only [IdealFunctionality.wordStep]
    rw [hEq, map_pure]

end Cslib.Crypto.Protocols.UC
