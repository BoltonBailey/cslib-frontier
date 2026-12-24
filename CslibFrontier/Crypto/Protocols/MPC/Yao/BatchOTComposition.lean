/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.MapOutput
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainComposition
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.LabelLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Modular composition of Yao's protocol over a fixed-length batched oblivious-transfer family

This module is a step towards Theorem 7 of [LindellPinkas2009] and Theorem 14 of
[BellareHoangRogaway2012] (#6045, #5293), composing `Yao.oneSidedProtocol` and `Yao.protocol` over
an arbitrary fixed-length batched oblivious-transfer protocol family `OT` realizing
`batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))` for a polynomial-time token
length schedule `msgLen : ℕ → ℕ` matching `Scheme.HasTokenLength n (c n).fn (msgLen n)`.

**Scope and deviations from the cited theorems.**
* Fixed-length string OT (`BitString (msgLen n)`) is adapted to Yao's `List Bool` transfer round
  via `Yao.liftFixedLenBatchOT`; under `Scheme.HasTokenLength n (c n).fn (msgLen n)`, every token
  offered by the garbler has length `msgLen n` so the coercion is lossless. Unlike an unbounded
  `List Bool` OT premise (which is unsatisfiable in the plain model whenever `evaluatorLen ≥ 1`),
  fixed-length `BitString (msgLen n)` batched OT avoids that obstruction; for non-degenerate
  `(c n).evaluatorLen ≥ 1` and `msgLen n ≥ 1`, joint `{0}` and `{1}` plain-model semi-honest
  security rests on computational assumptions (such as DDH and a secure KDF) and is not
  instantiated into `Yao.batchOTFamily` here (`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/`
  proves plain-model DDH+KDF Yao directly).
* Projective encoding uses the fixed-width word layout `G.encode = projectiveEncode` rather than
  arbitrary per-coordinate token widths.
* The evaluator's input bits are transferred via one batched `batchOTSpec` call rather than
  separate per-bit 1-out-of-2 OT calls.
* The circuit schedule `c : ℕ → Params G` and token length `msgLen : ℕ → ℕ` are deterministic and
  polynomial-time; the security notion is stand-alone static-coalition uniform strict-PPT
  `ProtocolFamily.SemiHonestSecure` (non-uniform adversaries and UC composition are out of scope).
* The theorems in this file cover corrupted garbler (`{0}`) only; empty, corrupted-evaluator
  (`{1}`), full-coalition, and all-coalition steps live in
  `CslibFrontier/Crypto/Protocols/MPC/Yao/BatchOTComposition/Evaluator.lean`.

Given a garbling scheme `G`, a uniform circuit-parameter schedule `c : ℕ → Yao.Params G`, a
polynomial-time token length `msgLen : ℕ → ℕ`, and a fixed-length batched-OT protocol family `OT`,
this module defines:

* `Yao.batchOTQueryToFixed`, `Yao.batchOTAnswerToFixed`, `Yao.batchOTAnswerFromFixed`,
  `Yao.liftFixedLenBatchOT`: fixed-length `BitString L` to `List Bool` batched-OT adapter;
* `Yao.batchOTFamily`, `Yao.composedOneSidedFamily`, `Yao.composedFamily`: the fixed-length
  batched-OT family and the one-sided and two-output composed Yao protocol families;
* `Yao.batchOTEncoding`, `Yao.composedOneSidedEncoding`, `Yao.composedEncoding`: machine encodings
  built from caller-supplied coin and transcript encodings (`coinsOT`, `recvOT`) of `OT`;
* `Yao.oneSidedTransferEnv`, `Yao.transferEnv`: explicit uniform reductions mapping any environment
  `Z` for a coalition `I : Finset (Fin 2)` against `composedOneSidedFamily` or `composedFamily` to
  an environment against `batchOTFamily`, together with uniform strict-PPT certificates
  `Yao.isPPT_oneSidedTransferEnv` and `Yao.isPPT_transferEnv` for every coalition `I`;
* `Yao.eval_batchOTGame_oneSidedTransferEnv`, `Yao.eval_batchOTGame_transferEnv`: exact both-world
  (`realGame` and `idealGame`) distribution equalities linking `oneSidedTransferEnv` and
  `transferEnv` to the fixed-coin reductions `Yao.oneSidedTransferDistinguisher` and
  `Yao.transferDistinguisher` of `CslibFrontier/Crypto/Protocols/MPC/Yao/PlainComposition.lean`;
* `Yao.composedOneSidedFamily_semiHonestSecure_garbler`,
  `Yao.composedFamily_semiHonestSecure_garbler`: asymptotic semi-honest security against a
  corrupted garbler (`{0}`) from `ProtocolFamily.SemiHonestSecure` of fixed-length `batchOTFamily`
  at `{0}` and `Scheme.HasTokenLength`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Yao.batchOTQueryToFixed`,
  `Cslib.Crypto.Protocols.MPC.Yao.batchOTAnswerToFixed`,
  `Cslib.Crypto.Protocols.MPC.Yao.batchOTAnswerFromFixed`,
  `Cslib.Crypto.Protocols.MPC.Yao.liftFixedLenBatchOT`
* `Cslib.Crypto.Protocols.MPC.Yao.batchOTFamily`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedYaoFamily`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedFamily`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedFamily`
* `Cslib.Crypto.Protocols.MPC.Yao.batchOTEncoding`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedEncoding`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedEncoding`
* `Cslib.Crypto.Protocols.MPC.Yao.oneSidedTransferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.transferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.TransferDistInput`,
  `Cslib.Crypto.Protocols.MPC.Yao.encTransferDistInput`
* `Cslib.Crypto.Protocols.MPC.Yao.garblerMsgAndFixedOffers`,
  `Cslib.Crypto.Protocols.MPC.Yao.liftOTSim`: shared garbler message/offer helper and
  single-coalition fixed-length batched-OT simulator lifter for `composeSim`.

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.garblerMsgAndFixedOffers_polyTime`,
  `Cslib.Crypto.Protocols.MPC.Yao.garblerMsgAndFixedOffers_ofFn`
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_oneSidedTransferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPT_transferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPTOn_oneSidedTransferDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPTOn_transferDistinguisher`
* `Cslib.Crypto.Protocols.MPC.Yao.eval_batchOTGame_oneSidedTransferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.eval_batchOTGame_transferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.eval_batchOTIdealGame_oneSidedTransferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.eval_batchOTIdealGame_transferEnv`
* `Cslib.Crypto.Protocols.MPC.Yao.eval_expandSimSteps_batchOT`,
  `Cslib.Crypto.Protocols.MPC.Yao.eval_composedYao_realGame`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedFamily_semiHonestSecure_of_hybrid`
* `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedFamily_semiHonestSecure_garbler`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedFamily_semiHonestSecure_garbler`

## References

* [Y. Lindell and B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009], ePrint 2004/175, §4.2, Protocol 2 & Theorem 7.
* [M. Bellare, V. T. Hoang, and P. Rogaway, *Foundations of Garbled
  Circuits*][BellareHoangRogaway2012], §7.1, Fig. 16 & Theorem 14.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Garbling
  Turing.MultiTapeTM _root_.Cslib.Crypto.Protocols.MPC.Composition
open Function (Embedding)

section FixedLenAdapter

/-- Coerce a `List Bool` batched-OT query to fixed-length `BitString L` via `BitString.ofList`. -/
@[expose] def batchOTQueryToFixed (k L : ℕ) (i : Fin 2)
    (q : (batchOTSpec k (List Bool)).Query () i) :
    (batchOTSpec k (BitString L)).Query () i :=
  Fin.cases (motive := fun i =>
    (batchOTSpec k (List Bool)).Query () i → (batchOTSpec k (BitString L)).Query () i)
    (fun offers j b => BitString.ofList L (offers j b)) (fun _ choices => choices) i q

/-- Coerce a `List Bool` batched-OT answer to fixed-length `BitString L` via `BitString.ofList`. -/
@[expose] def batchOTAnswerToFixed (k L : ℕ) (i : Fin 2)
    (a : (batchOTSpec k (List Bool)).Answer () i) :
    (batchOTSpec k (BitString L)).Answer () i :=
  Fin.cases (motive := fun i =>
    (batchOTSpec k (List Bool)).Answer () i → (batchOTSpec k (BitString L)).Answer () i)
    (fun u => u) (fun _ ans j => BitString.ofList L (ans j)) i a

/-- Coerce a fixed-length `BitString L` batched-OT answer back to `List Bool` via `List.ofFn`. -/
@[expose] def batchOTAnswerFromFixed (k L : ℕ) (i : Fin 2)
    (a : (batchOTSpec k (BitString L)).Answer () i) :
    (batchOTSpec k (List Bool)).Answer () i :=
  Fin.cases (motive := fun i =>
    (batchOTSpec k (BitString L)).Answer () i → (batchOTSpec k (List Bool)).Answer () i)
    (fun u => u) (fun _ ans j => List.ofFn (ans j)) i a

/-- Adapt a fixed-length `BitString L` batched-OT protocol `P` to the `List Bool` batched-OT
interface of `Yao.oneSidedProtocol` and `Yao.protocol` by coercing offered strings with
`BitString.ofList L` and converting receiver outputs back via `List.ofFn`. Under
`Scheme.HasTokenLength`, every offered garbler token has length `L` and the coercion is lossless. -/
@[expose] def liftFixedLenBatchOT {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {Coins : Fin 2 → Type} (k L : ℕ)
    (P : Protocol 2 spec sc ((batchOTSpec k (BitString L)).Query ()) Coins
      ((batchOTSpec k (BitString L)).Answer ())) :
    Protocol 2 spec sc ((batchOTSpec k (List Bool)).Query ()) Coins
      ((batchOTSpec k (List Bool)).Answer ()) :=
  (P.mapInput (batchOTQueryToFixed k L)).mapOutput (batchOTAnswerFromFixed k L)

/-- Lift a fixed-length batched-OT joint outcome (coalition views and all-party outputs) to the
`List Bool` batched-OT outcome type for outer query tuple `q`. -/
@[expose] def liftOTOutcome {spec : MultiOracleSpec} {sc : Schedule 2 spec} {Coins : Fin 2 → Type}
    {J : Finset (Fin 2)} (k L : ℕ) (q : (i : Fin 2) → (batchOTSpec k (List Bool)).Query () i)
    (res : ((s : J) → PartyView ((batchOTSpec k (BitString L)).Query ()) Coins sc s.val) ×
      ((s : Fin 2) → (batchOTSpec k (BitString L)).Answer () s)) :
    ((s : J) → PartyView ((batchOTSpec k (List Bool)).Query ()) Coins sc s.val) ×
      ((s : Fin 2) → (batchOTSpec k (List Bool)).Answer () s) :=
  (fun s => ⟨q s.val, (res.1 s).coins, (res.1 s).received⟩,
   fun i => batchOTAnswerFromFixed k L i (res.2 i))

/-- Real execution of `liftFixedLenBatchOT k L P` equals `P.realJoint` on the coerced query tuple
mapped by `liftOTOutcome`. -/
theorem realJoint_liftFixedLenBatchOT {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {Coins : Fin 2 → Type} (k L : ℕ)
    (P : Protocol 2 spec sc ((batchOTSpec k (BitString L)).Query ()) Coins
      ((batchOTSpec k (BitString L)).Answer ()))
    (W : MultiOracleWorld spec) (I : Finset (Fin 2))
    (q : (i : Fin 2) → (batchOTSpec k (List Bool)).Query () i) :
    (liftFixedLenBatchOT k L P).realJoint W I q =
      (P.realJoint W I (fun i => batchOTQueryToFixed k L i (q i))).map
        (liftOTOutcome k L q) := by
  rw [liftFixedLenBatchOT, Protocol.realJoint_mapOutput]
  simp only [Protocol.realJoint, Protocol.evalWith_eq, Protocol.mapInput, liftOTOutcome,
    Steps.evalWith_mapState, Protocol.outputOfView, Steps.outputAt_mapState, pmf_norm]
  rfl

private theorem mem_support_sampleCoins_coinTuple {Fn : Type} {G : Scheme Fn} {n : ℕ}
    {c : Params G} {gCoins : List Bool} (hg : gCoins.length = G.coins n c.fn) :
    coinTuple gCoins ∈ (ProbComp.eval (OracleComp.pi (protocol G n c).sampleCoins)).support :=
  (ProbComp.mem_support_pi_iff _ (coinTuple gCoins)).mpr fun
    | 0 => BitString.eval_sampleList _ ▸ BitString.mem_support_uniformList_iff.mpr hg
    | 1 => show () ∈ (ProbComp.eval (pure ())).support by simp

private theorem batchOTAnswerFromFixed_batchOTAnswer_of_len {k L : ℕ}
    (q : (i : Fin 2) → (batchOTSpec k (List Bool)).Query () i)
    (hq : ∀ j b, (q 0 j b).length = L) :
    (fun i => batchOTAnswerFromFixed k L i
        (batchOTAnswer (fun s => batchOTQueryToFixed k L s (q s)) i)) = batchOTAnswer q := by
  funext i
  fin_cases i
  · rfl
  · funext j
    exact BitString.ofFn_ofList (hq j (q 1 j))

end FixedLenAdapter

section Families

variable {Fn : Type} {G : Scheme Fn} {Desc : Type} {spec₂ : ℕ → Desc → MultiOracleSpec}
  {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}

/-- A fixed-length batched oblivious-transfer protocol family matching the transfer count
`(c n).evaluatorLen` and token length `msgLen n` of a uniform Yao parameter schedule `c`. -/
abbrev batchOTFamily (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())) : ProtocolFamily 2 where
  Desc := Desc
  spec := spec₂
  sc := sc₂
  In n _ := (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()
  Coins := Coins₂
  Out n _ := (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()
  protocol := OT

/-- One-sided Yao's protocol composed with a fixed-length batched-OT protocol family `OT` (adapted
to Yao's `List Bool` transfer round via `liftFixedLenBatchOT`). -/
noncomputable abbrev composedOneSidedFamily (G : Scheme Fn) (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())) : ProtocolFamily 2 where
  Desc := Desc
  spec := spec₂
  sc n d := Schedule.compose (fun _ => sc₂ n d) (oneSidedSchedule (c n))
  In n _ := Input (c n)
  Coins n d := Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (oneSidedSchedule (c n))
  Out _ _ _ := List Bool
  protocol n d := composedOneSidedProtocol G n (c n)
    (liftFixedLenBatchOT (c n).evaluatorLen (msgLen n) (OT n d))

/-- Two-output Yao's protocol composed with a fixed-length batched-OT protocol family `OT` (adapted
to Yao's `List Bool` transfer round via `liftFixedLenBatchOT`). -/
noncomputable abbrev composedFamily (G : Scheme Fn) (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())) : ProtocolFamily 2 where
  Desc := Desc
  spec := spec₂
  sc n d := Schedule.compose (fun _ => sc₂ n d) (schedule (c n))
  In n _ := Input (c n)
  Coins n d := Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (schedule (c n))
  Out _ _ _ := List Bool
  protocol n d := composedProtocol G n (c n)
    (liftFixedLenBatchOT (c n).evaluatorLen (msgLen n) (OT n d))

/-- Parameterized composed Yao protocol family unifying `composedOneSidedFamily` and
`composedFamily` across modular composition proofs. -/
noncomputable abbrev composedYaoFamily (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    {sc₁ : (n : ℕ) → Schedule 2 (batchOTSpec (c n).evaluatorLen (List Bool))}
    (π : (n : ℕ) → Protocol 2 (batchOTSpec (c n).evaluatorLen (List Bool)) (sc₁ n) (Input (c n))
      Coins (fun _ => List Bool)) : ProtocolFamily 2 where
  Desc := Desc
  spec := spec₂
  sc n d := Schedule.compose (fun _ => sc₂ n d) (sc₁ n)
  In n _ := Input (c n)
  Coins n d := Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (sc₁ n)
  Out _ _ _ := List Bool
  protocol n d := (π n).compose fun _ =>
    liftFixedLenBatchOT (c n).evaluatorLen (msgLen n) (OT n d)

/-! ### Machine encodings -/

/-- Sender's view words in `batchOTFamily`: list of `(m₀, m₁)` pairs, encoded coins, and encoded
received transcript. -/
structure BatchOTSenderView where
  /-- The sender's offered message pairs. -/
  offers : List (List Bool × List Bool)
  /-- Encoded word of the sender's coins. -/
  coins : List Bool
  /-- Encoded word of the sender's received transcript. -/
  received : List Bool

/-- Encoding of `BatchOTSenderView`: `offers`, `coins`, `received`, all but the last framed. -/
enc_structure encBatchOTSenderView : BatchOTSenderView where
  offers : (encList (encProd encBits encBits)), coins : encBits, received : encBits

/-- Receiver's view words in `batchOTFamily`: choice bits, encoded coins, and encoded received
transcript. -/
structure BatchOTReceiverView where
  /-- The receiver's choice bits. -/
  choices : List Bool
  /-- Encoded word of the receiver's coins. -/
  coins : List Bool
  /-- Encoded word of the receiver's received transcript. -/
  received : List Bool

/-- Encoding of `BatchOTReceiverView`: `choices`, `coins`, `received`, all but the last framed. -/
enc_structure encBatchOTReceiverView : BatchOTReceiverView where
  choices : encBits, coins : encBits, received : encBits

/-- Garbler's view words in `composedOneSidedFamily`: input bits, Yao coins, and encoded batched-OT
coins and received transcript. -/
structure ComposedOneSidedGarblerView where
  /-- The garbler's input bits. -/
  input : List Bool
  /-- The garbler's garbling coins. -/
  coins : List Bool
  /-- Encoded word of the garbler's batched-OT coins. -/
  otCoins : List Bool
  /-- Encoded word of the garbler's batched-OT received transcript. -/
  otRecv : List Bool

/-- Encoding of `ComposedOneSidedGarblerView`: all fields in order, all but the last framed. -/
enc_structure encComposedOneSidedGarblerView : ComposedOneSidedGarblerView where
  input : encBits, coins : encBits, otCoins : encBits, otRecv : encBits

/-- Garbler's view words in `composedFamily`: `ComposedOneSidedGarblerView` plus the returned
output word. -/
structure ComposedGarblerView where
  /-- The garbler's input bits. -/
  input : List Bool
  /-- The garbler's garbling coins. -/
  coins : List Bool
  /-- Encoded word of the garbler's batched-OT coins. -/
  otCoins : List Bool
  /-- Encoded word of the garbler's batched-OT received transcript. -/
  otRecv : List Bool
  /-- The output word received from the evaluator in the return round. -/
  output : List Bool

/-- Encoding of `ComposedGarblerView`: all fields in order, all but the last framed. -/
enc_structure encComposedGarblerView : ComposedGarblerView where
  input : encBits, coins : encBits, otCoins : encBits, otRecv : encBits, output : encBits

/-- Evaluator's view words in `composedOneSidedFamily` and `composedFamily`: input bits, garbler's
message fields, and encoded batched-OT coins and received transcript. -/
structure ComposedEvaluatorView where
  /-- The evaluator's input bits. -/
  input : List Bool
  /-- The garbled function `F`. -/
  fn : List Bool
  /-- The garbler's input tokens. -/
  garblerLabels : List (List Bool)
  /-- The decoding information `d`. -/
  decInfo : List Bool
  /-- Encoded word of the evaluator's batched-OT coins. -/
  otCoins : List Bool
  /-- Encoded word of the evaluator's batched-OT received transcript. -/
  otRecv : List Bool

/-- Encoding of `ComposedEvaluatorView`: all fields in order, all but the last framed. -/
enc_structure encComposedEvaluatorView : ComposedEvaluatorView where
  input : encBits, fn : encBits, garblerLabels : (encList encBits), decInfo : encBits,
  otCoins : encBits, otRecv : encBits

/-- Party representation types for `batchOTInputEncoding`. -/
abbrev BatchOTInputRep : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) (List (List Bool × List Bool)) (fun _ => List Bool) i

/-- Party representation types for `batchOTOutputEncoding`. -/
abbrev BatchOTOutputRep : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) Unit (fun _ => List (List Bool)) i

/-- Party representation types for `batchOTViewEncoding`. -/
abbrev BatchOTViewRep : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) BatchOTSenderView (fun _ => BatchOTReceiverView) i

/-- Party representation types for `composedOneSidedEncoding`'s views. -/
abbrev ComposedOneSidedViewRep : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) ComposedOneSidedGarblerView
    (fun _ => ComposedEvaluatorView) i

/-- Party representation types for `composedEncoding`'s views. -/
abbrev ComposedViewRep : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) ComposedGarblerView
    (fun _ => ComposedEvaluatorView) i

private theorem pullScheduleReceived_refl_injective {spec : MultiOracleSpec}
    (sc : Schedule 2 spec) (i : Fin 2) :
    Function.Injective
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) sc (s := i) rfl) := by
  induction sc with
  | nil => intro ⟨⟩ ⟨⟩ _; rfl
  | cons r rest ih =>
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    obtain ⟨ha, hb⟩ := Prod.mk.inj h
    cases r <;> exact Prod.ext ha (ih hb)

private theorem batchOTFixedOffers_injective {k L : ℕ} :
    Function.Injective (fun (q : Fin k → Bool → BitString L) =>
      List.ofFn fun j => (List.ofFn (q j false), List.ofFn (q j true))) := fun _ _ h =>
  funext fun j => funext fun b =>
    let hj := congrFun (List.ofFn_injective h) j
    b.casesOn (List.ofFn_injective (congrArg Prod.fst hj))
      (List.ofFn_injective (congrArg Prod.snd hj))

private theorem batchOTFixedAnswers_injective {k L : ℕ} :
    Function.Injective (fun (y : Fin k → BitString L) => List.ofFn fun j => List.ofFn (y j)) :=
  fun _ _ h => funext fun j => List.ofFn_injective (congrFun (List.ofFn_injective h) j)

/-- Input encoding for `batchOTFamily`: list of fixed-length offered pairs for party `0`, choice
bits for party `1`. -/
@[expose] def batchOTInputEncoding (c : ℕ → Params G) (msgLen : ℕ → ℕ) :
    PartyEncoding Desc 2 fun n _ =>
      (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query () where
  Rep := BatchOTInputRep
  enc i := Fin.cases (motive := fun i => BatchOTInputRep i ↪ List Bool)
    (encList (encProd encBits encBits)) (fun _ => encBits) i
  rep n _ i := Fin.cases
    (motive := fun i =>
      (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query () i ↪ BatchOTInputRep i)
    ⟨fun q => List.ofFn fun j => (List.ofFn (q j false), List.ofFn (q j true)), by
      exact batchOTFixedOffers_injective⟩
    (fun _ => ⟨List.ofFn, List.ofFn_injective⟩) i

/-- Output encoding for `batchOTFamily`: `Unit` for party `0`, list of fixed-length received tokens
for party `1`. -/
@[expose] def batchOTOutputEncoding (c : ℕ → Params G) (msgLen : ℕ → ℕ) :
    PartyEncoding Desc 2 fun n _ =>
      (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer () where
  Rep := BatchOTOutputRep
  enc i := Fin.cases (motive := fun i => BatchOTOutputRep i ↪ List Bool)
    encUnit (fun _ => encList encBits) i
  rep n _ i := Fin.cases
    (motive := fun i =>
      (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer () i ↪ BatchOTOutputRep i)
    (Function.Embedding.refl Unit)
    (fun _ => ⟨fun y => List.ofFn fun j => List.ofFn (y j), by
      exact batchOTFixedAnswers_injective⟩) i

/-- View encoding for `batchOTFamily` from coin and received-transcript encodings `coinsOT` and
`recvOT`. -/
@[expose] noncomputable def batchOTViewEncoding (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) :
    PartyEncoding Desc 2 fun n d i =>
      PartyView ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
        (sc₂ n d) i where
  Rep := BatchOTViewRep
  enc i := Fin.cases (motive := fun i => BatchOTViewRep i ↪ List Bool)
    encBatchOTSenderView (fun _ => encBatchOTReceiverView) i
  rep n d i := Fin.cases
    (motive := fun i => PartyView ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ())
        (Coins₂ n d) (sc₂ n d) i ↪ BatchOTViewRep i)
    ⟨fun v => ⟨List.ofFn fun j => (List.ofFn (v.input j false), List.ofFn (v.input j true)),
        coinsOT.enc 0 (coinsOT.rep n d 0 v.coins), recvOT.enc 0 (recvOT.rep n d 0 v.received)⟩, by
      rintro ⟨x₁, c₁, r₁⟩ ⟨x₂, c₂, r₂⟩ h
      obtain ⟨hx, hc, hr⟩ := BatchOTSenderView.mk.inj h
      exact PartyView.ext (batchOTFixedOffers_injective hx)
        ((coinsOT.rep n d 0).injective ((coinsOT.enc 0).injective hc))
        ((recvOT.rep n d 0).injective ((recvOT.enc 0).injective hr))⟩
    (Fin.cases (motive := fun j =>
        PartyView ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ())
          (Coins₂ n d) (sc₂ n d) j.succ ↪ BatchOTViewRep j.succ)
      ⟨fun v => ⟨List.ofFn v.input,
          coinsOT.enc 1 (coinsOT.rep n d 1 v.coins), recvOT.enc 1 (recvOT.rep n d 1 v.received)⟩, by
        rintro ⟨x₁, c₁, r₁⟩ ⟨x₂, c₂, r₂⟩ h
        obtain ⟨hx, hc, hr⟩ := BatchOTReceiverView.mk.inj h
        exact PartyView.ext (List.ofFn_injective hx)
          ((coinsOT.rep n d 1).injective ((coinsOT.enc 1).injective hc))
          ((recvOT.rep n d 1).injective ((recvOT.enc 1).injective hr))⟩
      fun k => k.elim0) i

/-- Machine encoding of `batchOTFamily c msgLen OT`. -/
@[expose] noncomputable def batchOTEncoding (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) :
    (batchOTFamily c msgLen OT).Encoding where
  desc := encDesc
  input := batchOTInputEncoding c msgLen
  output := batchOTOutputEncoding c msgLen
  view := batchOTViewEncoding c msgLen coinsOT recvOT

section ViewWords

variable (c : ℕ → Params G) (coinsOT : PartyEncoding Desc 2 Coins₂)
  (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc)

/-- View words for party `0` in `composedOneSidedFamily`. -/
@[expose] noncomputable def composedOneSidedGarblerViewWords
    (v : PartyView (Input (c n))
      (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (oneSidedSchedule (c n)))
      (Schedule.compose (fun _ => sc₂ n d) (oneSidedSchedule (c n))) 0) :
    ComposedOneSidedGarblerView :=
  let (gCoins, subCoins, _) := v.coins
  let (_, rest) := v.received
  let (otRecv, _) := Schedule.Received.split (sc₁ := (sc₂ n d).map
    (Round.embed (Function.Embedding.refl (Fin 2)))) rest
  ⟨List.ofFn v.input, gCoins, coinsOT.enc 0 (coinsOT.rep n d 0 (subCoins 0 rfl)),
    recvOT.enc 0 (recvOT.rep n d 0
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl otRecv))⟩

/-- View words for party `1` in `composedOneSidedFamily`. -/
@[expose] noncomputable def composedOneSidedEvaluatorViewWords
    (v : PartyView (Input (c n))
      (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (oneSidedSchedule (c n)))
      (Schedule.compose (fun _ => sc₂ n d) (oneSidedSchedule (c n))) 1) :
    ComposedEvaluatorView :=
  let (_, subCoins, _) := v.coins
  let (msgFn, rest) := v.received
  let msg := msgFn rfl
  let (otRecv, _) := Schedule.Received.split (sc₁ := (sc₂ n d).map
    (Round.embed (Function.Embedding.refl (Fin 2)))) rest
  ⟨List.ofFn v.input, msg.fn, msg.labels, msg.decInfo,
    coinsOT.enc 1 (coinsOT.rep n d 1 (subCoins 1 rfl)),
    recvOT.enc 1 (recvOT.rep n d 1
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl otRecv))⟩

/-- View words for party `0` in `composedFamily`. -/
@[expose] noncomputable def composedGarblerViewWords
    (v : PartyView (Input (c n))
      (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (schedule (c n)))
      (Schedule.compose (fun _ => sc₂ n d) (schedule (c n))) 0) : ComposedGarblerView :=
  let (gCoins, subCoins, _) := v.coins
  let (_, rest) := v.received
  let (otRecv, ret) := Schedule.Received.split (sc₁ := (sc₂ n d).map
    (Round.embed (Function.Embedding.refl (Fin 2)))) rest
  let (yMsg, _) := ret
  ⟨List.ofFn v.input, gCoins, coinsOT.enc 0 (coinsOT.rep n d 0 (subCoins 0 rfl)),
    recvOT.enc 0 (recvOT.rep n d 0
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl otRecv)),
    yMsg rfl⟩

/-- View words for party `1` in `composedFamily`. -/
@[expose] noncomputable def composedEvaluatorViewWords
    (v : PartyView (Input (c n))
      (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (schedule (c n)))
      (Schedule.compose (fun _ => sc₂ n d) (schedule (c n))) 1) : ComposedEvaluatorView :=
  let (_, subCoins, _) := v.coins
  let (msgFn, rest) := v.received
  let msg := msgFn rfl
  let (otRecv, _) := Schedule.Received.split (sc₁ := (sc₂ n d).map
    (Round.embed (Function.Embedding.refl (Fin 2)))) rest
  ⟨List.ofFn v.input, msg.fn, msg.labels, msg.decInfo,
    coinsOT.enc 1 (coinsOT.rep n d 1 (subCoins 1 rfl)),
    recvOT.enc 1 (recvOT.rep n d 1
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl otRecv))⟩

private theorem composedView_ext {i : Fin 2}
    {scTail : Schedule 2 (batchOTSpec (c n).evaluatorLen (List Bool))}
    {v₁ v₂ : PartyView (Input (c n))
      (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins
        (.message 0 1 Message :: .oracle () (Embedding.refl (Fin 2)) :: scTail))
      (Schedule.compose (fun _ => sc₂ n d)
        (.message 0 1 Message :: .oracle () (Embedding.refl (Fin 2)) :: scTail)) i}
    (hx : v₁.input = v₂.input) (hc : v₁.coins.1 = v₂.coins.1)
    (hsc : coinsOT.enc i (coinsOT.rep n d i (v₁.coins.2.1 i rfl)) =
      coinsOT.enc i (coinsOT.rep n d i (v₂.coins.2.1 i rfl)))
    (hsub : v₁.coins.2.2 = v₂.coins.2.2) (hm : v₁.received.1 = v₂.received.1)
    (hrec : recvOT.enc i (recvOT.rep n d i (pullScheduleReceived (Embedding.refl (Fin 2)) (sc₂ n d)
        rfl (Schedule.Received.split (sc₁ := (sc₂ n d).map (Round.embed (Embedding.refl (Fin 2))))
          v₁.received.2).1)) =
      recvOT.enc i (recvOT.rep n d i (pullScheduleReceived (Embedding.refl (Fin 2)) (sc₂ n d) rfl
        (Schedule.Received.split (sc₁ := (sc₂ n d).map (Round.embed (Embedding.refl (Fin 2))))
          v₂.received.2).1)))
    (hrest : (Schedule.Received.split (sc₁ := (sc₂ n d).map (Round.embed (Embedding.refl (Fin 2))))
        v₁.received.2).2 =
      (Schedule.Received.split (sc₁ := (sc₂ n d).map (Round.embed (Embedding.refl (Fin 2))))
        v₂.received.2).2) :
    v₁ = v₂ := by
  refine PartyView.ext hx (Prod.ext hc (Prod.ext (by
    funext s hs
    obtain rfl : s = i := hs
    exact (coinsOT.rep n d s).injective ((coinsOT.enc s).injective hsc)) hsub))
    (Prod.ext hm ?_)
  rw [← Schedule.Received.append_split v₁.received.2,
    ← Schedule.Received.append_split v₂.received.2]
  exact congrArg (fun p => p.1.append p.2) (Prod.ext
    (pullScheduleReceived_refl_injective (sc₂ n d) i
      ((recvOT.rep n d i).injective ((recvOT.enc i).injective hrec))) hrest)

private theorem composedOneSidedGarblerViewWords_injective :
    Function.Injective (composedOneSidedGarblerViewWords c coinsOT recvOT n d) := fun _ _ h =>
  let ⟨hx, hc, hsc, hrec⟩ := ComposedOneSidedGarblerView.mk.inj h
  composedView_ext c coinsOT recvOT n d (List.ofFn_injective hx) hc hsc rfl
    (Round.received_message_eq_of_ne (by decide) _ _) hrec rfl

private theorem composedOneSidedEvaluatorViewWords_injective :
    Function.Injective (composedOneSidedEvaluatorViewWords c coinsOT recvOT n d) := fun _ _ h =>
  let ⟨hx, hfn, hlab, hdec, hsc, hrec⟩ := ComposedEvaluatorView.mk.inj h
  composedView_ext c coinsOT recvOT n d (List.ofFn_injective hx) rfl hsc rfl
    (Round.received_message_ext fun _ => Message.ext hfn hlab hdec) hrec rfl

private theorem composedGarblerViewWords_injective :
    Function.Injective (composedGarblerViewWords c coinsOT recvOT n d) := fun _ _ h =>
  let ⟨hx, hc, hsc, hrec, hy⟩ := ComposedGarblerView.mk.inj h
  composedView_ext c coinsOT recvOT n d (List.ofFn_injective hx) hc hsc rfl
    (Round.received_message_eq_of_ne (by decide) _ _) hrec
    (Prod.ext (Round.received_message_ext fun _ => hy) rfl)

private theorem composedEvaluatorViewWords_injective :
    Function.Injective (composedEvaluatorViewWords c coinsOT recvOT n d) := fun _ _ h =>
  let ⟨hx, hfn, hlab, hdec, hsc, hrec⟩ := ComposedEvaluatorView.mk.inj h
  composedView_ext c coinsOT recvOT n d (List.ofFn_injective hx) rfl hsc rfl
    (Round.received_message_ext fun _ => Message.ext hfn hlab hdec) hrec
    (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _) rfl)

end ViewWords

/-- Machine encoding of `composedOneSidedFamily G c msgLen OT`. -/
@[expose] noncomputable def composedOneSidedEncoding (G : Scheme Fn) (c : ℕ → Params G)
    (msgLen : ℕ → ℕ)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) :
    (composedOneSidedFamily G c msgLen OT).Encoding where
  desc := encDesc
  input :=
    { Rep := (inputEncoding G).Rep
      enc := (inputEncoding G).enc
      rep := fun n _ => (inputEncoding G).rep n (c n) }
  output :=
    { Rep := (outputEncoding G).Rep
      enc := (outputEncoding G).enc
      rep := fun n _ => (outputEncoding G).rep n (c n) }
  view :=
    { Rep := ComposedOneSidedViewRep
      enc i := Fin.cases (motive := fun i => ComposedOneSidedViewRep i ↪ List Bool)
        encComposedOneSidedGarblerView (fun _ => encComposedEvaluatorView) i
      rep n d i := Fin.cases
        (motive := fun i => PartyView (Input (c n))
            (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (oneSidedSchedule (c n)))
            (Schedule.compose (fun _ => sc₂ n d) (oneSidedSchedule (c n))) i ↪
          ComposedOneSidedViewRep i)
        ⟨composedOneSidedGarblerViewWords c coinsOT recvOT n d, by
          exact composedOneSidedGarblerViewWords_injective c coinsOT recvOT n d⟩
        (Fin.cases (motive := fun j => PartyView (Input (c n))
              (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (oneSidedSchedule (c n)))
              (Schedule.compose (fun _ => sc₂ n d) (oneSidedSchedule (c n))) j.succ ↪
            ComposedOneSidedViewRep j.succ)
          ⟨composedOneSidedEvaluatorViewWords c coinsOT recvOT n d, by
            exact composedOneSidedEvaluatorViewWords_injective c coinsOT recvOT n d⟩
          fun k => k.elim0) i }

/-- Machine encoding of `composedFamily G c msgLen OT`. -/
@[expose] noncomputable def composedEncoding (G : Scheme Fn) (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) :
    (composedFamily G c msgLen OT).Encoding where
  desc := encDesc
  input :=
    { Rep := (inputEncoding G).Rep
      enc := (inputEncoding G).enc
      rep := fun n _ => (inputEncoding G).rep n (c n) }
  output :=
    { Rep := (outputEncoding G).Rep
      enc := (outputEncoding G).enc
      rep := fun n _ => (outputEncoding G).rep n (c n) }
  view :=
    { Rep := ComposedViewRep
      enc i := Fin.cases (motive := fun i => ComposedViewRep i ↪ List Bool)
        encComposedGarblerView (fun _ => encComposedEvaluatorView) i
      rep n d i := Fin.cases
        (motive := fun i => PartyView (Input (c n))
            (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (schedule (c n)))
            (Schedule.compose (fun _ => sc₂ n d) (schedule (c n))) i ↪ ComposedViewRep i)
        ⟨composedGarblerViewWords c coinsOT recvOT n d, by
          exact composedGarblerViewWords_injective c coinsOT recvOT n d⟩
        (Fin.cases (motive := fun j => PartyView (Input (c n))
              (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (schedule (c n)))
              (Schedule.compose (fun _ => sc₂ n d) (schedule (c n))) j.succ ↪
            ComposedViewRep j.succ)
          ⟨composedEvaluatorViewWords c coinsOT recvOT n d, by
            exact composedEvaluatorViewWords_injective c coinsOT recvOT n d⟩
          fun k => k.elim0) i }

/-! ### Explicit batched-OT transfer environments and uniform PPT certificates -/

/-- Saved state passed between the choosing and guessing stages of transfer environments. -/
private structure TransferEnvState where
  envState : List Bool
  garblerInput : List Bool
  evaluatorInput : List Bool
  garblerCoins : List Bool
  msgFn : List Bool
  msgLabels : List (List Bool)
  msgDecInfo : List Bool

/-- Encoding and total polynomial-time decoder for `TransferEnvState`. -/
private dec_structure encTransferEnvState transferEnvStateDecoder : TransferEnvState where
  envState : Decoder.bits, garblerInput : Decoder.bits, evaluatorInput : Decoder.bits,
  garblerCoins : Decoder.bits, msgFn : Decoder.bits, msgLabels : (Decoder.list Decoder.bits),
  msgDecInfo : Decoder.bits

private abbrev BRecv (sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)) :=
  PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i
private abbrev OTProto (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d))
    (Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type) :=
  (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())
private abbrev vTail (b : Bool) (c : Params G) :
    Schedule 2 (batchOTSpec c.evaluatorLen (List Bool)) :=
  b.casesOn [] [.message 1 0 (List Bool)]
private abbrev vSc (b : Bool) (c : Params G) :
    Schedule 2 (batchOTSpec c.evaluatorLen (List Bool)) :=
  .message 0 1 Message :: .oracle () (Embedding.refl (Fin 2)) :: vTail b c
private noncomputable abbrev yaoComposedFam (c : ℕ → Params G) (msgLen : ℕ → ℕ) (b : Bool)
    (OT : OTProto c msgLen sc₂ Coins₂) : ProtocolFamily 2 :=
  composedYaoFamily c msgLen OT fun n =>
    b.casesOn (motive := fun b => Protocol 2 (batchOTSpec (c n).evaluatorLen (List Bool))
      (vSc b (c n)) (Input (c n)) Coins (fun _ => List Bool))
      (oneSidedProtocol G n (c n)) (protocol G n (c n))
private noncomputable abbrev vEnc (c : ℕ → Params G) (msgLen : ℕ → ℕ) (b : Bool)
    {OT : OTProto c msgLen sc₂ Coins₂} (encDesc : Desc ↪ List Bool)
    (coinsOT : PartyEncoding Desc 2 Coins₂) (recvOT : BRecv sc₂) :
    (yaoComposedFam c msgLen b OT).Encoding :=
  ⟨encDesc,
    ⟨(inputEncoding G).Rep, (inputEncoding G).enc, fun n _ => (inputEncoding G).rep n (c n)⟩,
    ⟨(outputEncoding G).Rep, (outputEncoding G).enc, fun n _ => (outputEncoding G).rep n (c n)⟩,
    ⟨fun i => Fin.cases (motive := fun _ => Type)
        (b.casesOn (motive := fun _ => Type) ComposedOneSidedGarblerView ComposedGarblerView)
        (fun _ => ComposedEvaluatorView) i,
      fun i => Fin.cases (motive := fun i => Fin.cases (motive := fun _ => Type)
          (b.casesOn (motive := fun _ => Type) ComposedOneSidedGarblerView ComposedGarblerView)
          (fun _ => ComposedEvaluatorView) i ↪ List Bool)
        (b.casesOn encComposedOneSidedGarblerView encComposedGarblerView)
        (fun _ => encComposedEvaluatorView) i,
      match b with
      | false => (composedOneSidedEncoding G c msgLen (OT := OT) encDesc coinsOT recvOT).view.rep
      | true => (composedEncoding G c msgLen (OT := OT) encDesc coinsOT recvOT).view.rep⟩⟩
private abbrev vTailCoins (b : Bool) (c : Params G) (C₂ : Fin 2 → Type) (i : Fin 2) :
    Schedule.SubCoins (fun _ : Unit => C₂) (vTail b c) i := b.casesOn () ()
private abbrev vTailRecv (b : Bool) {sp : MultiOracleSpec} (c : Params G) (sc : Schedule 2 sp)
    (y : List Bool) (i : Fin 2) :
    Schedule.Received (Schedule.compose (fun _ : Unit => sc) (vTail b c)) i :=
  match b with
  | false => ()
  | true => (Round.deliverMessage (spec := sp) (sender := 1) (receiver := 0) y i, ())
private noncomputable abbrev vDist (b : Bool) (n : ℕ) (c : Params G) {sp : MultiOracleSpec}
    {sc : Schedule 2 sp} {C₂ : Fin 2 → Type}
    (S₂ : (_ : Unit) → (J : Finset (Fin 2)) → CoalitionSimulator sc
      ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) C₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()) J)
    (I : Finset (Fin 2)) (x : (i : Fin 2) → Input c i) (r : (i : Fin 2) → Coins i)
    (D : (((i : I) → PartyView (Input c) (Schedule.ComposedCoins (fun _ : Unit => C₂) Coins
      (vSc b c)) (Schedule.compose (fun _ : Unit => sc) (vSc b c)) i) × ((i : Fin 2) → List Bool))
      → ProbComp Bool) :=
  b.casesOn (motive := fun b => ((((i : I) → PartyView (Input c) (Schedule.ComposedCoins
    (fun _ : Unit => C₂) Coins (vSc b c)) (Schedule.compose (fun _ : Unit => sc) (vSc b c)) i) ×
    ((i : Fin 2) → List Bool)) → ProbComp Bool) → _)
    (oneSidedTransferDistinguisher n c S₂ I x r) (transferDistinguisher n c S₂ I x r) D

private def inputOfState (c : Params G) (st : TransferEnvState) : (i : Fin 2) → Input c i :=
  fun i => Fin.cases (motive := fun i => Input c i)
    (BitString.ofList c.garblerLen st.garblerInput)
    (fun _ => BitString.ofList c.evaluatorLen st.evaluatorInput) i

private abbrev vComposedView (b : Bool) (c : Params G) (L : ℕ) {sp : MultiOracleSpec}
    (sc : Schedule 2 sp) (C₂ : Fin 2 → Type) {I : Finset (Fin 2)}
    (x : (i : Fin 2) → Input c i) (gC : List Bool) (msg : Message) (y : List Bool)
    (otV : (i : I) → PartyView ((batchOTSpec c.evaluatorLen (BitString L)).Query ()) C₂ sc i.val)
    (i : I) :
    PartyView (Input c) (Schedule.ComposedCoins (fun _ => C₂) Coins (vSc b c))
      (Schedule.compose (fun _ => sc) (vSc b c)) i.val :=
  ⟨x i.val, (coinTuple gC i.val,
    (pushTupleRestrict (Embedding.refl (Fin 2)) I
      (fun t => (otV ⟨t.val, mem_subCoalition.1 t.property⟩).coins) i, vTailCoins b c C₂ i.val)),
    (Round.deliverMessage (spec := sp) (sender := 0) (receiver := 1) msg i.val,
      (pushScheduleReceivedRestrict (Embedding.refl (Fin 2)) I sc
        (fun t => (otV ⟨t.val, mem_subCoalition.1 t.property⟩).received) i).append
        (vTailRecv b c sc y i.val))⟩

private noncomputable def vTransferEnv (b : Bool) (G : Scheme Fn) (c : ℕ → Params G)
    (msgLen : ℕ → ℕ) (OT : OTProto c msgLen sc₂ Coins₂) (I : Finset (Fin 2))
    {setup : ℕ → PMF Desc} (Z : Environment (yaoComposedFam c msgLen b OT) setup I) :
    Environment (batchOTFamily c msgLen OT) setup I where
  choose n d hd := do
    let ch ← Z.choose n d hd
    let gCoins ← BitString.sampleList (G.coins n (c n).fn)
    let msg := garblerMessage G n (c n) (ch.inputs 0) gCoins
    return ⟨fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
        (transferQueries n (c n) ch.inputs (coinTuple gCoins) i),
      encTransferEnvState ⟨ch.state, List.ofFn (ch.inputs 0), List.ofFn (ch.inputs 1),
        gCoins, msg.fn, msg.labels, msg.decInfo⟩⟩
  guess n d st r :=
    let s := transferEnvStateDecoder.decode st
    let msg : Message := ⟨s.msgFn, s.msgLabels, s.msgDecInfo⟩
    let y := evaluatorOutput G msg (fun j => List.ofFn (r.2 1 j))
    Z.guess n d s.envState
      (vComposedView b (c n) (msgLen n) (sc₂ n d) (Coins₂ n d) (inputOfState (c n) s)
        s.garblerCoins msg y r.1, b.casesOn (oneSidedOutputs y) fun _ => y)

/-- **Uniform batched-OT reduction for `composedOneSidedFamily`**: lifts an environment `Z` for any
coalition `I : Finset (Fin 2)` to an environment against fixed-length `batchOTFamily c msgLen OT`.
Its choosing stage runs `Z.choose`, draws the garbler's coins, computes `transferQueries` coerced to
`BitString (msgLen n)`, and saves the inputs, coins, and garbler message in `encTransferEnvState`;
its guessing stage decodes that state, converts the receiver's `BitString (msgLen n)` OT answers to
`List Bool`, computes the evaluator's output, reassembles the composed views, and runs `Z.guess`. -/
noncomputable def oneSidedTransferEnv (G : Scheme Fn) (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    (I : Finset (Fin 2)) {setup : ℕ → PMF Desc}
    (Z : Environment (composedOneSidedFamily G c msgLen OT) setup I) :
    Environment (batchOTFamily c msgLen OT) setup I :=
  vTransferEnv false G c msgLen OT I Z

/-- **Uniform batched-OT reduction for `composedFamily`**: two-output twin of
`oneSidedTransferEnv`, additionally delivering the decoded output `y` to party `0` in the return
round and passing `fun _ => y` as both parties' outputs. -/
noncomputable def transferEnv (G : Scheme Fn) (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    (I : Finset (Fin 2)) {setup : ℕ → PMF Desc}
    (Z : Environment (composedFamily G c msgLen OT) setup I) :
    Environment (batchOTFamily c msgLen OT) setup I :=
  vTransferEnv true G c msgLen OT I Z

attribute [local fun_prop] encParams_fn_polyTime encParams_garblerLen_polyTime
  Scheme.encGarbled_fn_polyTime Scheme.encGarbled_encInfo_polyTime
  Scheme.encGarbled_decInfo_polyTime encTransferEnvState_mk_polyTime
  encTransferEnvState_envState_polyTime encTransferEnvState_garblerInput_polyTime
  encTransferEnvState_evaluatorInput_polyTime encTransferEnvState_garblerCoins_polyTime
  encTransferEnvState_msgFn_polyTime encTransferEnvState_msgLabels_polyTime
  encTransferEnvState_msgDecInfo_polyTime encBatchOTSenderView_coins_polyTime
  encBatchOTSenderView_received_polyTime encBatchOTReceiverView_coins_polyTime
  encBatchOTReceiverView_received_polyTime encComposedOneSidedGarblerView_mk_polyTime
  encComposedOneSidedGarblerView_input_polyTime encComposedOneSidedGarblerView_coins_polyTime
  encComposedOneSidedGarblerView_otCoins_polyTime encComposedOneSidedGarblerView_otRecv_polyTime
  encComposedGarblerView_mk_polyTime encComposedEvaluatorView_mk_polyTime

/-- Truncate-or-pad a computed word to a computed length via `BitString.ofList`. -/
@[local fun_prop]
private theorem ofFn_ofList_polyTime {γ : Type} {enc : γ ↪ List Bool} {len : γ → ℕ}
    {w : γ → List Bool} (hlen : ComputableInPolyTime len enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => List.ofFn (BitString.ofList (len a) (w a))) enc encBits :=
  (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsAppend hw
    ((ComputableInPolyTime.bitsReplicate false).comp hlen)) hlen).of_enc_eq
    fun a => congrArg encBits (BitString.ofFn_ofList_eq_take (len a) (w a))

/-- Compute `(garblerLabels, fixedLenOfferPairs)` directly on word inputs, coercing each offered
token to length `L` via `BitString.ofList L`. -/
def garblerMsgAndFixedOffers (g : Scheme.Garbled) (N glen k L : ℕ) (x₀ : List Bool) :
    List (List Bool) × List (List Bool × List Bool) :=
  ((List.range glen).map fun i => projectiveToken g.encInfo N i (x₀.getD i false),
   (List.range k).map fun j =>
     (List.ofFn (BitString.ofList L (projectiveToken g.encInfo N (glen + j) false)),
      List.ofFn (BitString.ofList L (projectiveToken g.encInfo N (glen + j) true))))

/-- `garblerMsgAndFixedOffers` is computable in polynomial time from encoded garbled circuit,
dimensions, token length, and garbler input word. -/
@[local fun_prop]
theorem garblerMsgAndFixedOffers_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {g : γ → Scheme.Garbled} {N glen k L : γ → ℕ} {x₀ : γ → List Bool}
    (hg : ComputableInPolyTime g enc Scheme.encGarbled)
    (hN : ComputableInPolyTime N enc encUnary) (hglen : ComputableInPolyTime glen enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hL : ComputableInPolyTime L enc encUnary)
    (hx₀ : ComputableInPolyTime x₀ enc encBits) :
    ComputableInPolyTime (fun a => garblerMsgAndFixedOffers (g a) (N a) (glen a) (k a) (L a) (x₀ a))
      enc (encProd (encList encBits) (encList (encProd encBits encBits))) := by
  have hproj : ComputableInPolyTime
      (fun ((encInfo, N), i, b) => projectiveToken encInfo N i b)
      (encProd (encProd encBits encUnary) (encProd encUnary encBool)) encBits := by
    polytime [projectiveToken]
  have hfix : ComputableInPolyTime
      (fun (L, w) => List.ofFn (BitString.ofList L w)) (encProd encUnary encBits) encBits :=
    ofFn_ofList_polyTime (.fst _ _) (.snd _ _)
  realize_ppt [garblerMsgAndFixedOffers]

private theorem garblerMsgAndFixedOffers_snd (n : ℕ) (c : Params G) (L : ℕ) (x₀ : List Bool)
    (gCoins : List Bool) :
    (garblerMsgAndFixedOffers (G.gb n c.fn gCoins) (G.inLen c.fn) c.garblerLen c.evaluatorLen L
        x₀).2 =
      List.ofFn fun j =>
        (List.ofFn (BitString.ofList L (garblerOffer G n c gCoins j false)),
         List.ofFn (BitString.ofList L (garblerOffer G n c gCoins j true))) :=
  List.ext_getElem (by simp [garblerMsgAndFixedOffers]) fun j h₁ _ => by
    simp [garblerMsgAndFixedOffers, garblerOffer]

/-- `garblerMsgAndFixedOffers` on `List.ofFn x₀` agrees with `garblerMessage` labels and
fixed-length `garblerOffer` pairs. -/
theorem garblerMsgAndFixedOffers_ofFn (n : ℕ) (c : Params G) (L : ℕ) (x₀ : BitString c.garblerLen)
    (gCoins : List Bool) :
    garblerMsgAndFixedOffers (G.gb n c.fn gCoins) (G.inLen c.fn) c.garblerLen c.evaluatorLen L
        (List.ofFn x₀) =
      ((garblerMessage G n c x₀ gCoins).labels,
        List.ofFn fun j =>
          (List.ofFn (BitString.ofList L (garblerOffer G n c gCoins j false)),
           List.ofFn (BitString.ofList L (garblerOffer G n c gCoins j true)))) :=
  Prod.ext (List.ext_getElem (by simp [garblerMsgAndFixedOffers, garblerMessage]) fun i h₁ _ => by
      have hi : i < c.garblerLen := by simpa [garblerMsgAndFixedOffers] using h₁
      simp [garblerMsgAndFixedOffers, garblerMessage, List.getD_eq_getElem?_getD, hi])
    (garblerMsgAndFixedOffers_snd n c L (List.ofFn x₀) gCoins)

private def vGarblerViewOf (b : Bool) (g : ComposedOneSidedGarblerView) (y : List Bool) :
    b.casesOn ComposedOneSidedGarblerView ComposedGarblerView :=
  b.casesOn g ⟨g.input, g.coins, g.otCoins, g.otRecv, y⟩

private theorem vGarblerViewOf_polyTime {γ : Type} {enc : γ ↪ List Bool} (b : Bool)
    {g : γ → ComposedOneSidedGarblerView} {y : γ → List Bool}
    (hg : ComputableInPolyTime g enc encComposedOneSidedGarblerView)
    (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a => vGarblerViewOf b (g a) (y a)) enc
      (b.casesOn encComposedOneSidedGarblerView encComposedGarblerView) := by
  cases b <;> realize_ppt [vGarblerViewOf]

section TransferEnvPPT

variable {encFn : Fn ↪ List Bool} {c : ℕ → Params G} {msgLen : ℕ → ℕ}
  {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
  {I : Finset (Fin 2)} {encDesc : Desc ↪ List Bool}
  {coinsOT : PartyEncoding Desc 2 Coins₂}
  {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
  {setup : ℕ → PMF Desc}

private theorem isPPT_vTransferEnv_choose {b : Bool}
    {Z : Environment (yaoComposedFam c msgLen b OT) setup I} (heff : G.IsEfficient encFn)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hchoose : Z.IsPPT (vEnc c msgLen (OT := OT) b encDesc coinsOT recvOT)) :
    IsPPTOn (encSupportedDesc (batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT) setup)
      (encProd (encDPi (batchOTInputEncoding c msgLen).enc) encBits)
      fun p => (fun ch => (fun i => (batchOTInputEncoding c msgLen).rep p.val.1 p.val.2 i
        (ch.inputs i), ch.state)) <$>
          (vTransferEnv b G c msgLen OT I Z).choose p.val.1 p.val.2 p.property := by
  let E_ot := batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT
  let encSD := encSupportedDesc E_ot setup
  let E_arg := encProd (encProd encSD (encProd (encDPi (inputEncoding G).enc) encBits)) encBits
  obtain ⟨hinLen, _, hcoinsEff, hgb, _, _, _, _⟩ := heff
  have hval : ComputableInPolyTime (fun p : SupportedDesc (batchOTFamily c msgLen OT) setup =>
      p.val) encSD (encProd encUnary encDesc) := .of_eq fun _ => rfl
  let mo (n : ℕ) (x0 gC : List Bool) := garblerMsgAndFixedOffers (G.gb n (c n).fn gC)
    (G.inLen (c n).fn) (c n).garblerLen (c n).evaluatorLen (msgLen n) x0
  have hrep : ComputableInPolyTime (fun ((p, x, _), gC) =>
      Fin.cases (motive := BatchOTInputRep) (mo p.val.1 (x 0) gC).2 (fun _ => x 1))
      E_arg (encDPi (batchOTInputEncoding (Desc := Desc) c msgLen).enc) :=
    ComputableInPolyTime.dpi (Fin.forall_fin_two.mpr ⟨by
      change ComputableInPolyTime (fun ((p, x, _), gC) => (mo p.val.1 (x 0) gC).2) E_arg _
      realize_ppt [mo, Params.evaluatorLen], by
      change ComputableInPolyTime (fun ((_, x, _), _) => x 1) E_arg encBits
      realize_ppt⟩)
  have hst : ComputableInPolyTime (fun ((p, x, st), gC) =>
      let g := G.gb p.val.1 (c p.val.1).fn gC
      (⟨st, x 0, x 1, gC, g.fn, (mo p.val.1 (x 0) gC).1, g.decInfo⟩ : TransferEnvState))
      E_arg encTransferEnvState := by realize_ppt [mo, Params.evaluatorLen]
  refine ((hchoose.choose.bind_pair ((isPPTOn_sampleList.preprocess
      (input := encProd encSD (encProd (encDPi (inputEncoding G).enc) encBits))
      (prepare := fun (p, _) => G.coins p.val.1 (c p.val.1).fn) (by realize_ppt)).map_pair
      .id')).map (hrep.prod hst.encoding_comp)).congr fun ⟨⟨n, d⟩, hd⟩ => ?_
  simp only [vTransferEnv, batchOTInputEncoding, inputEncoding, pmf_norm]
  peel_binds ch gCoins
  have hmo := garblerMsgAndFixedOffers_ofFn n (c n) (msgLen n) (ch.inputs 0) gCoins
  exact congrArg PMF.pure (Prod.ext (funext (Fin.forall_fin_two.mpr ⟨congrArg Prod.snd hmo, rfl⟩))
    (congrArg (fun ls => encTransferEnvState ⟨ch.state, List.ofFn (ch.inputs 0),
      List.ofFn (ch.inputs 1), gCoins, (G.gb n (c n).fn gCoins).fn, ls,
      (G.gb n (c n).fn gCoins).decInfo⟩) (congrArg Prod.fst hmo)))

private noncomputable def evalOutputFromGuess (x : GuessInput (batchOTFamily c msgLen OT) I) :
    List Bool :=
  let s := transferEnvStateDecoder.decode x.state
  (G.decode s.msgDecInfo (G.evalGarbled s.msgFn
    (s.msgLabels ++ List.ofFn fun j => List.ofFn (x.outputs 1 j)).flatten)).getD []

private theorem evalOutputFromGuess_polyTime (heff : G.IsEfficient encFn) :
    ComputableInPolyTime (evalOutputFromGuess (G := G) (c := c) (msgLen := msgLen) (OT := OT)
        (I := I))
      (encGuessInput (batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT)) encBits := by
  let E := batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT
  have hst := transferEnvStateDecoder.computableInPolyTime.comp
    (encGuessInput_state_polyTime (I := I) E .id')
  have hot1 : ComputableInPolyTime (fun x : GuessInput (batchOTFamily c msgLen OT) I =>
      List.ofFn fun j => List.ofFn (x.outputs 1 j)) (encGuessInput E) (encList encBits) :=
    E.output.encAll_apply_polyTime (encGuessInput_outputs_polyTime (I := I) E .id') 1
  obtain ⟨_, _, _, _, _, hevG, hdec, _⟩ := heff
  have h_app := (ComputableInDegree.listAppend encBits).computableInPolyTime
  have h_getD := (ComputableInDegree.optionGetD encBits []).computableInPolyTime
  have hflat := ComputableInPolyTime.bitsFlatten (by polytime)
  realize_ppt [evalOutputFromGuess]

private theorem vEnc_view0_push (b : Bool) (n : ℕ) (d : Desc) (h0 : (0 : Fin 2) ∈ I)
    (x₀ : BitString (c n).garblerLen) (gC y : List Bool)
    (otV : (i : I) → PartyView ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ())
      (Coins₂ n d) (sc₂ n d) i.val)
    (m0 : (Round.message (spec := spec₂ n d) (0 : Fin 2) (1 : Fin 2) Message).Received 0) :
    vGarblerViewOf b ⟨List.ofFn x₀, gC,
        ((batchOTViewEncoding c msgLen coinsOT recvOT).rep n d 0 (otV ⟨0, h0⟩)).coins,
        ((batchOTViewEncoding c msgLen coinsOT recvOT).rep n d 0 (otV ⟨0, h0⟩)).received⟩ y =
      (vEnc c msgLen (OT := OT) b encDesc coinsOT recvOT).view.rep n d 0
        ⟨x₀, (gC, (pushTupleRestrict (Embedding.refl (Fin 2)) I
            (fun t => (otV ⟨t.val, mem_subCoalition.1 t.property⟩).coins) ⟨0, h0⟩,
          vTailCoins b (c n) (Coins₂ n d) 0)),
          (m0, (pushScheduleReceivedRestrict (Embedding.refl (Fin 2)) I (sc₂ n d)
            (fun t => (otV ⟨t.val, mem_subCoalition.1 t.property⟩).received) ⟨0, h0⟩).append
            (vTailRecv b (c n) (sc₂ n d) y 0))⟩ := by
  have hrec := (congrArg (fun r => recvOT.enc 0 (recvOT.rep n d 0 r))
    (pullScheduleReceived_pushScheduleReceivedRestrict (Embedding.refl (Fin 2)) I (sc₂ n d)
      (fun t => (otV ⟨t.val, mem_subCoalition.1 t.property⟩).received) (s := 0) h0)).symm
  cases b <;> (
    first | change _ = composedOneSidedGarblerViewWords c coinsOT recvOT n d _
          | change _ = composedGarblerViewWords c coinsOT recvOT n d _
    simp only [vGarblerViewOf, composedOneSidedGarblerViewWords, composedGarblerViewWords,
      Schedule.Received.split_append]
    first | exact congrArg (ComposedOneSidedGarblerView.mk _ _ _) hrec
          | exact congrArg (fun r => ComposedGarblerView.mk _ _ _ r _) hrec)

private theorem isPPT_vTransferEnv_guess {b : Bool}
    {Z : Environment (yaoComposedFam c msgLen b OT) setup I} (heff : G.IsEfficient encFn)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hZ : IsPPTOn (encGuessInput (vEnc c msgLen (OT := OT) b encDesc coinsOT recvOT)) encBool
      fun y => Z.guess y.secParam y.desc y.state (y.views, y.outputs)) :
    IsPPTOn (encGuessInput (batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT)) encBool
      fun x => (vTransferEnv b G c msgLen OT I Z).guess x.secParam x.desc x.state
        (x.views, x.outputs) := by
  let E_c := vEnc c msgLen (OT := OT) b encDesc coinsOT recvOT
  let E_ot := batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT
  let GI := GuessInput (batchOTFamily c msgLen OT) I
  let dec := transferEnvStateDecoder.decode
  obtain ⟨W, hW, hWeq⟩ := hZ.exists_bool_factor (encGuessInput_apply (I := I) E_c)
  have hsec := encGuessInput_secParam_polyTime (I := I) E_ot .id'
  have hdesc := encGuessInput_desc_polyTime (I := I) E_ot .id'
  have hst := transferEnvStateDecoder.computableInPolyTime.comp
    (encGuessInput_state_polyTime (I := I) E_ot .id')
  have hy := evalOutputFromGuess_polyTime (G := G) (c := c) (msgLen := msgLen) (OT := OT) (I := I)
    (encDesc := encDesc) (coinsOT := coinsOT) (recvOT := recvOT) heff
  have hinLen := heff.inLen
  have hv (p : Fin 2) (hp : p ∈ I) := E_ot.view.encCoalition_apply_polyTime
    (encGuessInput_views_polyTime (I := I) E_ot .id') ⟨p, hp⟩
  let gBase (h0 : (0 : Fin 2) ∈ I) (x : GI) : ComposedOneSidedGarblerView :=
    let v := E_ot.view.rep x.secParam x.desc 0 (x.views ⟨0, h0⟩)
    ⟨List.ofFn (BitString.ofList (c x.secParam).garblerLen (dec x.state).garblerInput),
      (dec x.state).garblerCoins, v.coins, v.received⟩
  let eView (h1 : (1 : Fin 2) ∈ I) (x : GI) : ComposedEvaluatorView :=
    let v := E_ot.view.rep x.secParam x.desc 1 (x.views ⟨1, h1⟩)
    ⟨List.ofFn (BitString.ofList (c x.secParam).evaluatorLen (dec x.state).evaluatorInput),
      (dec x.state).msgFn, (dec x.state).msgLabels, (dec x.state).msgDecInfo, v.coins, v.received⟩
  let viewRep (x : GI) (i : I) : E_c.view.Rep i :=
    Fin.cases (motive := fun j => j ∈ I → E_c.view.Rep j) (fun h0 => vGarblerViewOf b (gBase h0 x)
      (evalOutputFromGuess x)) (Fin.cases (motive := fun k => k.succ ∈ I → E_c.view.Rep k.succ)
      (fun h1 => eView h1 x) fun k => k.elim0) i.val i.property
  have hvenc := (ComputableInPolyTime.dpi (enc := fun i : I => E_c.view.enc i) (values := viewRep)
    fun ⟨j, hj⟩ => by
      have hvj := hv j hj
      fin_cases j
      · exact vGarblerViewOf_polyTime b (by realize_ppt [gBase, dec]) hy
      · change ComputableInPolyTime (eView hj) _ _
        realize_ppt [eView, dec, Params.evaluatorLen]).encoding_comp
  let outs (x : GI) : Fin 2 → List Bool :=
    b.casesOn (oneSidedOutputs (evalOutputFromGuess x)) fun _ => evalOutputFromGuess x
  have houts := (ComputableInPolyTime.dpi (enc := E_c.output.enc) (values := outs)
    fun i => by fin_cases i <;> cases b <;> first | exact .const [] | exact hy).encoding_comp
  refine (hW.preprocess (prepare := fun x : GI => (x.secParam, x.desc, (dec x.state).envState,
      encDPi (fun i : I => E_c.view.enc i) (viewRep x),
      encDPi E_c.output.enc (outs x))) (by polytime)).congr
    fun ⟨n, d, st, vs, os⟩ => ?_
  refine congrArg ProbComp.eval ((congrArg W ?_).trans (hWeq ⟨n, d, (dec st).envState, _, _⟩).symm)
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
  dsimp only
  rw [show ∀ v, E_c.view.encCoalition n d I v = encDPi (fun i : I => E_c.view.enc i)
    fun i => E_c.view.rep n d i (v i) from fun _ => rfl]
  refine congrArg (encDPi fun i : I => E_c.view.enc i) (funext fun ⟨j, hj⟩ => ?_)
  fin_cases j
  · exact vEnc_view0_push b n d hj _ _ _ vs _
  · have hrec := (congrArg (fun r => recvOT.enc 1 (recvOT.rep n d 1 r))
      (pullScheduleReceived_pushScheduleReceivedRestrict (Embedding.refl (Fin 2)) I (sc₂ n d)
        (fun t => (vs ⟨t.val, mem_subCoalition.1 t.property⟩).received) (s := 1) hj)).symm
    cases b <;> (
      first | change eView hj _ = composedOneSidedEvaluatorViewWords c coinsOT recvOT n d _
            | change eView hj _ = composedEvaluatorViewWords c coinsOT recvOT n d _
      simp only [eView, dec, composedOneSidedEvaluatorViewWords, composedEvaluatorViewWords,
        Schedule.Received.split_append]
      exact congrArg (ComposedEvaluatorView.mk _ _ _ _ _) hrec)

include encFn c msgLen OT I encDesc coinsOT recvOT setup

/-- **Uniform strict-PPT certificate for `oneSidedTransferEnv`**: holds for **every** coalition
`I : Finset (Fin 2)` whenever `G.IsEfficient encFn`, `c` and `msgLen` are polynomial time, and `Z`
is PPT for `composedOneSidedEncoding`. -/
theorem isPPT_oneSidedTransferEnv {Z : Environment (composedOneSidedFamily G c msgLen OT) setup I}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hZ : Z.IsPPT (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT)) :
    (oneSidedTransferEnv G c msgLen OT I Z).IsPPT
      (batchOTEncoding c msgLen encDesc coinsOT recvOT) where
  choose := isPPT_vTransferEnv_choose (b := false) (coinsOT := coinsOT) (recvOT := recvOT)
    heff hc hmsgLen hZ
  guess := isPPT_vTransferEnv_guess (b := false) heff hc hZ.guess

/-- **Uniform strict-PPT certificate for `transferEnv`**: holds for **every** coalition
`I : Finset (Fin 2)` whenever `G.IsEfficient encFn`, `c` and `msgLen` are polynomial time, and `Z`
is PPT for `composedEncoding`. -/
theorem isPPT_transferEnv {Z : Environment (composedFamily G c msgLen OT) setup I}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hZ : Z.IsPPT (composedEncoding G c msgLen encDesc coinsOT recvOT)) :
    (transferEnv G c msgLen OT I Z).IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT) where
  choose := isPPT_vTransferEnv_choose (b := true) (coinsOT := coinsOT) (recvOT := recvOT)
    heff hc hmsgLen hZ
  guess := isPPT_vTransferEnv_guess (b := true) heff hc hZ.guess

end TransferEnvPPT

/-! ### Exact both-world equalities linking transfer environments to `PlainComposition` -/

private theorem inputOfState_ofFn (c : Params G) (envSt gCoins fn dec : List Bool)
    (labels : List (List Bool)) (x : (i : Fin 2) → Input c i) :
    inputOfState c ⟨envSt, List.ofFn (x 0), List.ofFn (x 1), gCoins, fn, labels, dec⟩ = x := by
  funext i
  fin_cases i
  · exact BitString.ofList_ofFn (x 0)
  · exact BitString.ofList_ofFn (x 1)

section TransferGameBase

variable (c : ℕ → Params G) (msgLen : ℕ → ℕ)
  (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))

section TransferGameEq

variable (W₂ : WorldFamily (batchOTFamily c msgLen OT)) (setup : ℕ → PMF Desc) (I : Finset (Fin 2))
  (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I)
  (S₂ : (n : ℕ) → (d : Desc) → (_ : Unit) → (J : Finset (Fin 2)) →
    CoalitionSimulator (sc₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
      (Coins₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()) J)

include c msgLen OT W₂ setup I S_OT S₂

private theorem eval_batchOTGame_vTransferEnv (v : Bool)
    (Z : Environment (yaoComposedFam c msgLen v OT) setup I) (n : ℕ) (b : Bool) :
    (if b then (batchOTFamily c msgLen OT).realGame W₂ setup I (vTransferEnv v G c msgLen OT I Z) n
     else (batchOTFamily c msgLen OT).idealGame
       (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m))) setup I S_OT
       (vTransferEnv v G c msgLen OT I Z) n) =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (ProbComp.eval (OracleComp.pi (oneSidedProtocol G n (c n)).sampleCoins)).bind fun r =>
              let q := fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                (transferQueries n (c n) ch.inputs r i)
              (if b then (OT n d).realJoint (W₂ n d) (subCoalition (Embedding.refl (Fin 2)) I) q
               else ProbComp.eval (idealJoint
                  (batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n)))
                  (subCoalition (Embedding.refl (Fin 2)) I)
                  ((subCoalition_refl I).symm ▸ S_OT n d) q)).bind
                fun otRes =>
                  ProbComp.eval (vDist v n (c n) (S₂ n d) I ch.inputs r (Z.guess n d ch.state)
                    (liftOTOutcome (c n).evaluatorLen (msgLen n)
                      (transferQueries n (c n) ch.inputs r) otRes))
        else PMF.pure false := by
  let Res (d : Desc) (J : Finset (Fin 2)) :=
    ((s : J) → PartyView ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ())
      (Coins₂ n d) (sc₂ n d) s.val) ×
      ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer () s)
  have hcast (d : Desc) {J : Finset (Fin 2)} (hJ : J = I)
      (μ : (K : Finset (Fin 2)) → K = I → PMF (Res d K)) (f : Res d J → ProbComp Bool) :
      (μ I rfl).bind (fun r => ProbComp.eval (f (fun s => r.1 ⟨s.val, hJ ▸ s.property⟩, r.2))) =
        (μ J hJ).bind (fun r => ProbComp.eval (f r)) := by
    subst hJ
    rfl
  rw [eval_pi_sampleCoins G n (c n)]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (
    refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
    simp only [hd, ↓reduceDIte, vTransferEnv, BitString.eval_sampleList, pmf_norm]
    peel_binds ch gCoins
    first
      | refine Eq.trans ?_
          (hcast d (subCoalition_refl I) (fun J _ => (OT n d).realJoint (W₂ n d) J _) _)
      | refine Eq.trans ?_ (hcast d (subCoalition_refl I) (fun J hJ =>
          ProbComp.eval (idealJoint
            (batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))) J
            (hJ.symm ▸ S_OT n d) _)) _)
    peel_binds otRes
    cases v <;> (
      simp only [vDist, oneSidedTransferDistinguisher, transferDistinguisher, roundDistinguisher,
        kernelProg, liftOTOutcome, batchOTAnswerFromFixed, transferEnvStateDecoder.decode_enc,
        inputOfState_ofFn, pure_bind]
      exact congrArg ProbComp.eval (congrArg (Z.guess n d ch.state)
        (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)))))

/-- **Exact both-world (`realGame` / `idealGame`) equality for `oneSidedTransferEnv`**: for every
garbling scheme `G`, parameters `c`, token length `msgLen`, fixed-length batched-OT protocol family
`OT`, world `W₂`, setup `setup`, coalition `I`, batched-OT simulator `S_OT`, placeholder simulator
`S₂`, environment `Z`, parameter `n`, and world selector `b : Bool`, running `oneSidedTransferEnv`
in `batchOTFamily`'s real (`true`) or ideal (`false`) game has the exact law of drawing `(d, ch, r)`
and running `oneSidedTransferDistinguisher` on the lifted fixed-length batched-OT outcome. -/
theorem eval_batchOTGame_oneSidedTransferEnv
    (Z : Environment (composedOneSidedFamily G c msgLen OT) setup I) (n : ℕ) (b : Bool) :
    (if b then (batchOTFamily c msgLen OT).realGame W₂ setup I
        (oneSidedTransferEnv G c msgLen OT I Z) n
     else (batchOTFamily c msgLen OT).idealGame
       (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m))) setup I S_OT
       (oneSidedTransferEnv G c msgLen OT I Z) n) =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (ProbComp.eval (OracleComp.pi (oneSidedProtocol G n (c n)).sampleCoins)).bind fun r =>
              let q := fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                (transferQueries n (c n) ch.inputs r i)
              (if b then (OT n d).realJoint (W₂ n d)
                  (subCoalition (Function.Embedding.refl (Fin 2)) I) q
               else ProbComp.eval (idealJoint
                  (batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n)))
                  (subCoalition (Function.Embedding.refl (Fin 2)) I)
                  ((subCoalition_refl I).symm ▸ S_OT n d) q)).bind
                fun otRes =>
                  ProbComp.eval (oneSidedTransferDistinguisher n (c n) (S₂ n d) I ch.inputs r
                    (Z.guess n d ch.state)
                    (liftOTOutcome (c n).evaluatorLen (msgLen n)
                      (transferQueries n (c n) ch.inputs r) otRes))
        else PMF.pure false :=
  eval_batchOTGame_vTransferEnv c msgLen OT W₂ setup I S_OT S₂ false Z n b

/-- **Exact both-world (`realGame` / `idealGame`) equality for `transferEnv`**: two-output twin of
`eval_batchOTGame_oneSidedTransferEnv`, linking `transferEnv` to `Yao.transferDistinguisher` across
both `realGame` (`b = true`) and `idealGame` (`b = false`). -/
theorem eval_batchOTGame_transferEnv (Z : Environment (composedFamily G c msgLen OT) setup I)
    (n : ℕ) (b : Bool) :
    (if b then (batchOTFamily c msgLen OT).realGame W₂ setup I (transferEnv G c msgLen OT I Z) n
     else (batchOTFamily c msgLen OT).idealGame
       (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m))) setup I S_OT
       (transferEnv G c msgLen OT I Z) n) =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (ProbComp.eval (OracleComp.pi (protocol G n (c n)).sampleCoins)).bind fun r =>
              let q := fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                (transferQueries n (c n) ch.inputs r i)
              (if b then (OT n d).realJoint (W₂ n d)
                  (subCoalition (Function.Embedding.refl (Fin 2)) I) q
               else ProbComp.eval (idealJoint
                  (batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n)))
                  (subCoalition (Function.Embedding.refl (Fin 2)) I)
                  ((subCoalition_refl I).symm ▸ S_OT n d) q)).bind
                fun otRes =>
                  ProbComp.eval (transferDistinguisher n (c n) (S₂ n d) I ch.inputs r
                    (Z.guess n d ch.state)
                    (liftOTOutcome (c n).evaluatorLen (msgLen n)
                      (transferQueries n (c n) ch.inputs r) otRes))
        else PMF.pure false :=
  eval_batchOTGame_vTransferEnv c msgLen OT W₂ setup I S_OT S₂ true Z n b

end TransferGameEq

section TransferIdealEq

variable (setup : ℕ → PMF Desc) (I : Finset (Fin 2))
  (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I)

include c msgLen OT setup I S_OT

private theorem eval_batchOTIdealGame_vTransferEnv (v : Bool)
    (Z : Environment (yaoComposedFam c msgLen v OT) setup I) (n : ℕ)
    (hlabel : G.HasTokenLength n (c n).fn (msgLen n)) :
    (batchOTFamily c msgLen OT).idealGame
        (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m))) setup I S_OT
        (vTransferEnv v G c msgLen OT I Z) n =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (BitString.uniformList (G.coins n (c n).fn)).bind fun gCoins =>
              let msg := garblerMessage G n (c n) (ch.inputs 0) gCoins
              let out := evaluatorOutput G msg
                fun j => garblerOffer G n (c n) gCoins j (ch.inputs 1 j)
              let q := fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                (transferQueries n (c n) ch.inputs (coinTuple gCoins) i)
              (ProbComp.eval (S_OT n d (I.restrict q) (I.restrict (batchOTAnswer q)))).bind
                fun otV =>
                ProbComp.eval (Z.guess n d ch.state
                  (vComposedView v (c n) (msgLen n) (sc₂ n d) (Coins₂ n d) ch.inputs gCoins msg out
                    otV, v.casesOn (oneSidedOutputs out) fun _ => out))
        else PMF.pure false := by
  simp only [ProtocolFamily.idealGame]
  refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
  simp only [hd, ↓reduceDIte, vTransferEnv, idealJoint, batchOTFunctionality,
    Functionality.ofDeterministic, BitString.eval_sampleList, pmf_norm]
  peel_binds ch
  refine PMF.bind_congr_on_support _ _ _ fun gCoins hgCoins => ?_
  peel_binds otV
  simp only [transferEnvStateDecoder.decode_enc, inputOfState_ofFn]
  rw [show (fun j : Fin (c n).evaluatorLen =>
      List.ofFn (batchOTAnswer (fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
        (transferQueries n (c n) ch.inputs (coinTuple gCoins) i)) 1 j)) =
      fun j => garblerOffer G n (c n) gCoins j (ch.inputs 1 j) from
    funext fun j => BitString.ofFn_ofList (length_transferQueries_garbler hlabel ch.inputs
      (coinTuple gCoins) (mem_support_sampleCoins_coinTuple
        (BitString.mem_support_uniformList_iff.mp hgCoins)) j (ch.inputs 1 j))]

/-- **Exact `idealGame` equality for `oneSidedTransferEnv`** under `Scheme.HasTokenLength` without
requiring a world `W₂`. -/
theorem eval_batchOTIdealGame_oneSidedTransferEnv
    (Z : Environment (composedOneSidedFamily G c msgLen OT) setup I) (n : ℕ)
    (hlabel : G.HasTokenLength n (c n).fn (msgLen n)) :
    (batchOTFamily c msgLen OT).idealGame
        (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m))) setup I S_OT
        (oneSidedTransferEnv G c msgLen OT I Z) n =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (BitString.uniformList (G.coins n (c n).fn)).bind fun gCoins =>
              let msg := garblerMessage G n (c n) (ch.inputs 0) gCoins
              let q := fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                (transferQueries n (c n) ch.inputs (coinTuple gCoins) i)
              (ProbComp.eval (S_OT n d (I.restrict q) (I.restrict (batchOTAnswer q)))).bind
                fun otV =>
                ProbComp.eval (Z.guess n d ch.state
                  (fun i : I =>
                    ⟨ch.inputs i.val, (coinTuple gCoins i.val,
                      (pushTupleRestrict (Function.Embedding.refl (Fin 2)) I
                        (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).coins) i, ())),
                      (Round.deliverMessage (spec := batchOTSpec (c n).evaluatorLen (List Bool))
                          (sender := 0) (receiver := 1) msg i.val,
                        (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I (sc₂ n d)
                          (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).received)
                          i).append ())⟩,
                    oneSidedOutputs (evaluatorOutput G msg
                      fun j => garblerOffer G n (c n) gCoins j (ch.inputs 1 j))))
        else PMF.pure false :=
  eval_batchOTIdealGame_vTransferEnv c msgLen OT setup I S_OT false Z n hlabel

/-- **Exact `idealGame` equality for `transferEnv`**: two-output twin of
`eval_batchOTIdealGame_oneSidedTransferEnv`, without requiring a world `W₂`. -/
theorem eval_batchOTIdealGame_transferEnv (Z : Environment (composedFamily G c msgLen OT) setup I)
    (n : ℕ) (hlabel : G.HasTokenLength n (c n).fn (msgLen n)) :
    (batchOTFamily c msgLen OT).idealGame
        (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m))) setup I S_OT
        (transferEnv G c msgLen OT I Z) n =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (BitString.uniformList (G.coins n (c n).fn)).bind fun gCoins =>
              let msg := garblerMessage G n (c n) (ch.inputs 0) gCoins
              let out := evaluatorOutput G msg
                fun j => garblerOffer G n (c n) gCoins j (ch.inputs 1 j)
              let q := fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                (transferQueries n (c n) ch.inputs (coinTuple gCoins) i)
              (ProbComp.eval (S_OT n d (I.restrict q) (I.restrict (batchOTAnswer q)))).bind
                fun otV =>
                ProbComp.eval (Z.guess n d ch.state
                  (fun i : I =>
                    ⟨ch.inputs i.val, (coinTuple gCoins i.val,
                      (pushTupleRestrict (Function.Embedding.refl (Fin 2)) I
                        (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).coins) i, ())),
                      (Round.deliverMessage (spec := batchOTSpec (c n).evaluatorLen (List Bool))
                          (sender := 0) (receiver := 1) msg i.val,
                        (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I (sc₂ n d)
                          (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).received)
                          i).append
                          (Round.deliverMessage (spec := batchOTSpec (c n).evaluatorLen (List Bool))
                            (sender := 1) (receiver := 0) out i.val, ()))⟩,
                    fun _ => out))
        else PMF.pure false :=
  eval_batchOTIdealGame_vTransferEnv c msgLen OT setup I S_OT true Z n hlabel

end TransferIdealEq

end TransferGameBase

/-! ### Direct uniform PPT certificates for transfer distinguishers -/

/-- Bundled input to `oneSidedTransferDistinguisher` and `transferDistinguisher` at security
parameter `secParam`, setup description `desc`, outer Yao inputs `inputs` and coins `coins`,
environment state `envState`, and fixed-length batched-OT views/outputs `(otViews, otOutputs)`. -/
structure TransferDistInput (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d))
    (Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type) (I : Finset (Fin 2)) where
  /-- The security parameter. -/
  secParam : ℕ
  /-- The public setup description of the batched-OT family. -/
  desc : Desc
  /-- The garbler and evaluator inputs. -/
  inputs : (i : Fin 2) → Input (c secParam) i
  /-- The outer Yao protocol coins (the garbler's coins and unit for the evaluator). -/
  coins : (i : Fin 2) → Coins i
  /-- The environment's saved state. -/
  envState : List Bool
  /-- The corrupted coalition's views of the fixed-length batched-OT subprotocol. -/
  otViews : (s : subCoalition (Function.Embedding.refl (Fin 2)) I) →
    PartyView ((batchOTSpec (c secParam).evaluatorLen (BitString (msgLen secParam))).Query ())
      (Coins₂ secParam desc) (sc₂ secParam desc) s
  /-- Both parties' outputs from the fixed-length batched-OT subprotocol. -/
  otOutputs : (s : Fin 2) →
    (batchOTSpec (c secParam).evaluatorLen (BitString (msgLen secParam))).Answer () s

private noncomputable abbrev encTransferDistFields (encDesc : Desc ↪ List Bool) :
    (ℕ × Desc × ((i : Fin 2) → (inputEncoding G).Rep i) × List Bool × List Bool × List Bool ×
      List Bool) ↪ List Bool :=
  encProd encUnary (encProd encDesc (encProd (encDPi (inputEncoding G).enc)
    (encProd encBits (encProd encBits (encProd encBits encBits)))))

/-- Machine encoding of `TransferDistInput`: the security parameter, setup description, Yao inputs,
garbler coins, environment state, and fixed-length batched-OT views and outputs. -/
noncomputable def encTransferDistInput (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (I : Finset (Fin 2)) :
    TransferDistInput c msgLen sc₂ Coins₂ I ↪ List Bool where
  toFun x := encTransferDistFields (G := G) encDesc
    (x.secParam, x.desc, fun i => (inputEncoding G).rep x.secParam (c x.secParam) i (x.inputs i),
      x.coins 0, x.envState,
      (batchOTViewEncoding c msgLen coinsOT recvOT).encCoalition x.secParam x.desc I
        (fun s => x.otViews ⟨s.val, (subCoalition_refl I).symm ▸ s.property⟩),
      (batchOTOutputEncoding c msgLen).encAll x.secParam x.desc x.otOutputs)
  inj' := by
    rintro ⟨n₁, d₁, x₁, r₁, st₁, v₁, o₁⟩ ⟨n₂, d₂, x₂, r₂, st₂, v₂, o₂⟩ h
    obtain ⟨rfl, rfl, hx, h⟩ : n₁ = n₂ ∧ d₁ = d₂ ∧ _ ∧ _ := by
      simpa only [Prod.mk.injEq] using (encTransferDistFields (G := G) encDesc).injective h
    obtain ⟨hr0, h⟩ := Prod.mk.inj h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨hv, ho⟩ := Prod.mk.inj h
    congr 1
    · exact funext fun i => ((inputEncoding G).rep n₁ (c n₁) i).injective (congrFun hx i)
    · exact funext fun i => Fin.cases (motive := fun j => r₁ j = r₂ j) hr0 (fun _ => rfl) i
    · exact funext fun s => congrFun (((batchOTViewEncoding c msgLen coinsOT recvOT).encCoalition
        n₁ d₁ I).injective hv) ⟨s.val, mem_subCoalition.1 s.property⟩
    · exact ((batchOTOutputEncoding c msgLen).encAll n₁ d₁).injective ho

private def guessInputOfTransferDist (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : OTProto c msgLen sc₂ Coins₂) (I : Finset (Fin 2))
    (x : TransferDistInput c msgLen sc₂ Coins₂ I) :
    GuessInput (batchOTFamily c msgLen OT) I :=
  let msg := garblerMessage G x.secParam (c x.secParam) (x.inputs 0) (x.coins 0)
  ⟨x.secParam, x.desc,
    encTransferEnvState ⟨x.envState, List.ofFn (x.inputs 0), List.ofFn (x.inputs 1),
      x.coins 0, msg.fn, msg.labels, msg.decInfo⟩,
    fun s => x.otViews ⟨s.val, (subCoalition_refl I).symm ▸ s.property⟩,
    x.otOutputs⟩

private theorem guessInputOfTransferDist_polyTime {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {msgLen : ℕ → ℕ} (OT : OTProto c msgLen sc₂ Coins₂) {encDesc : Desc ↪ List Bool}
    {coinsOT : PartyEncoding Desc 2 Coins₂} {recvOT : BRecv sc₂} (I : Finset (Fin 2))
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn)) :
    ComputableInPolyTime (guessInputOfTransferDist c msgLen OT I)
      (encTransferDistInput c msgLen encDesc coinsOT recvOT I)
      (encGuessInput (batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT)) := by
  let E_in := encTransferDistInput c msgLen encDesc coinsOT recvOT I
  let E_ot := batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT
  obtain ⟨hinLen, _, _, hgb, _, _, _, _⟩ := heff
  have hprep : ComputableInPolyTime
      (fun (n, d, inp, r0, envSt, vEnc, oEnc) =>
        let g := G.gb n (c n).fn r0
        let lbl := (garblerMsgAndFixedOffers g (G.inLen (c n).fn) (c n).garblerLen
          (c n).evaluatorLen 0 (inp 0)).1
        (n, d, encTransferEnvState ⟨envSt, inp 0, inp 1, r0, g.fn, lbl, g.decInfo⟩, vEnc, oEnc))
      (encTransferDistFields (G := G) encDesc) (encGuessInputFields E_ot) := by
    realize_ppt [Params.evaluatorLen]
  refine (hprep.comp (.of_eq (encIn := E_in) fun _ => rfl)).of_enc_eq fun x => ?_
  rw [encGuessInput_apply E_ot]
  refine congrArg (encGuessInputFields E_ot)
    (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))))
  dsimp only [Function.comp_apply, guessInputOfTransferDist, inputEncoding]
  exact congrArg (fun ls => encTransferEnvState ⟨x.envState, List.ofFn (x.inputs 0),
      List.ofFn (x.inputs 1), x.coins 0, _, ls, _⟩)
    (congrArg Prod.fst (garblerMsgAndFixedOffers_ofFn x.secParam (c x.secParam) 0 (x.inputs 0)
      (x.coins 0))).symm

private theorem coinTuple_eq (r : (i : Fin 2) → Coins i) : coinTuple (r 0) = r :=
  funext fun i => Fin.cases (motive := fun j => coinTuple (r 0) j = r j) rfl (fun _ => rfl) i

section TransferDistPPT

variable {encFn : Fn ↪ List Bool} {c : ℕ → Params G} {msgLen : ℕ → ℕ}
  (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
  (S₂ : (n : ℕ) → (d : Desc) → (_ : Unit) → (J : Finset (Fin 2)) →
    CoalitionSimulator (sc₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
      (Coins₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()) J)
  {I : Finset (Fin 2)} {encDesc : Desc ↪ List Bool}
  {coinsOT : PartyEncoding Desc 2 Coins₂}
  {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
  {setup : ℕ → PMF Desc}

include encFn c msgLen OT S₂ I encDesc coinsOT recvOT setup

private theorem isPPTOn_vTransferDistinguisher (v : Bool)
    {Z : Environment (yaoComposedFam c msgLen v OT) setup I}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hZ : Z.IsPPT (vEnc c msgLen v encDesc coinsOT recvOT)) :
    IsPPTOn (encTransferDistInput c msgLen encDesc coinsOT recvOT I) encBool
      fun x => vDist v x.secParam (c x.secParam) (S₂ x.secParam x.desc) I x.inputs x.coins
        (Z.guess x.secParam x.desc x.envState)
        (liftOTOutcome (c x.secParam).evaluatorLen (msgLen x.secParam)
          (transferQueries x.secParam (c x.secParam) x.inputs x.coins) (x.otViews, x.otOutputs)) :=
  ((isPPT_vTransferEnv_guess (b := v) heff hc hZ.guess).preprocess
    (guessInputOfTransferDist_polyTime OT I heff hc)).congr fun x => by
    cases v <;> (
      simp only [guessInputOfTransferDist, vTransferEnv, vDist, oneSidedTransferDistinguisher,
        transferDistinguisher, roundDistinguisher, kernelProg, liftOTOutcome,
        batchOTAnswerFromFixed, transferEnvStateDecoder.decode_enc, pure_bind]
      exact congrArg ProbComp.eval (congrArg (Z.guess x.secParam x.desc x.envState)
        (Prod.ext (funext fun i => PartyView.ext
          (congrFun (inputOfState_ofFn (c x.secParam) _ _ _ _ _ x.inputs) i.val)
          (Prod.ext (congrFun (coinTuple_eq x.coins) i.val) rfl) rfl)
          (funext fun i => by fin_cases i <;> rfl))))

/-- **Direct uniform strict-PPT certificate for `oneSidedTransferDistinguisher`**: holds for every
coalition `I : Finset (Fin 2)` and every placeholder simulator family `S₂` whenever
`G.IsEfficient encFn`, `c` is polynomial time, and `Z` is PPT for `composedOneSidedEncoding`. -/
theorem isPPTOn_oneSidedTransferDistinguisher
    {Z : Environment (composedOneSidedFamily G c msgLen OT) setup I}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hZ : Z.IsPPT (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT)) :
    IsPPTOn (encTransferDistInput c msgLen encDesc coinsOT recvOT I) encBool
      fun x => oneSidedTransferDistinguisher x.secParam (c x.secParam) (S₂ x.secParam x.desc) I
        x.inputs x.coins (Z.guess x.secParam x.desc x.envState)
        (liftOTOutcome (c x.secParam).evaluatorLen (msgLen x.secParam)
          (transferQueries x.secParam (c x.secParam) x.inputs x.coins) (x.otViews, x.otOutputs)) :=
  isPPTOn_vTransferDistinguisher OT S₂ false heff hc hZ

/-- **Direct uniform strict-PPT certificate for `transferDistinguisher`**: holds for every
coalition `I : Finset (Fin 2)` and every placeholder simulator family `S₂` whenever
`G.IsEfficient encFn`, `c` is polynomial time, and `Z` is PPT for `composedEncoding`. -/
theorem isPPTOn_transferDistinguisher
    {Z : Environment (composedFamily G c msgLen OT) setup I}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hZ : Z.IsPPT (composedEncoding G c msgLen encDesc coinsOT recvOT)) :
    IsPPTOn (encTransferDistInput c msgLen encDesc coinsOT recvOT I) encBool
      fun x => transferDistinguisher x.secParam (c x.secParam) (S₂ x.secParam x.desc) I
        x.inputs x.coins (Z.guess x.secParam x.desc x.envState)
        (liftOTOutcome (c x.secParam).evaluatorLen (msgLen x.secParam)
          (transferQueries x.secParam (c x.secParam) x.inputs x.coins) (x.otViews, x.otOutputs)) :=
  isPPTOn_vTransferDistinguisher OT S₂ true heff hc hZ

end TransferDistPPT

/-! ### Composed simulators and asymptotic modular composition -/

/-- Extend a single-coalition fixed-length batched-OT simulator family `S_OT` at `I` to the
`List Bool` batched-OT signature required by `composeSim`, coercing queries and answers with
`batchOTQueryToFixed` / `batchOTAnswerToFixed` on `J = I` and falling back to an arbitrary
supported `realJoint` view on coalitions other than `I` (never reached when `composeSim` runs on
`I`). -/
noncomputable def liftOTSim (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) {I : Finset (Fin 2)}
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I) (n : ℕ) (d : Desc) (_ : Unit)
    (J : Finset (Fin 2)) :
    CoalitionSimulator (sc₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
      (Coins₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()) J :=
  if h : J = I then
    fun xJ yJ => do
      let vs ← (h.symm ▸ S_OT n d)
        (fun s => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) s.val (xJ s))
        (fun s => batchOTAnswerToFixed (c n).evaluatorLen (msgLen n) s.val (yJ s))
      return fun s => ⟨xJ s, (vs s).coins, (vs s).received⟩
  else fun xI _ => pure (Classical.choose ((liftFixedLenBatchOT (c n).evaluatorLen (msgLen n)
    (OT n d)).realJoint (W₂ n d) J (fun i =>
      if hi : i ∈ J then xI ⟨i, hi⟩
      else Fin.cases
        (motive := fun s => (batchOTSpec (c n).evaluatorLen (List Bool)).Query () s)
        (fun _ _ => []) (fun _ _ => false) i)).support_nonempty).1

section LiftOT

variable (c : ℕ → Params G) (msgLen : ℕ → ℕ)
  {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
  (W₂ : WorldFamily (batchOTFamily c msgLen OT)) {I : Finset (Fin 2)}
  (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I) (n : ℕ) (d : Desc)
  {J : Finset (Fin 2)} (hJ : J = I)

private theorem liftOTSim_eq_of_eq :
    liftOTSim c msgLen W₂ S_OT n d () J = fun xJ yJ => do
      let vs ← (hJ.symm ▸ S_OT n d)
        (fun s => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) s.val (xJ s))
        (fun s => batchOTAnswerToFixed (c n).evaluatorLen (msgLen n) s.val (yJ s))
      return fun s => ⟨xJ s, (vs s).coins, (vs s).received⟩ :=
  dite_eq_left hJ

private theorem eval_idealJoint_liftOTSim
    (q : (i : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Query () i)
    (hq : ∀ j b, (q 0 j b).length = msgLen n) :
    ProbComp.eval (idealJoint (batchOTWorld (c n).evaluatorLen (List Bool) ()) J
        (liftOTSim c msgLen W₂ S_OT n d () J) q) =
      (ProbComp.eval (idealJoint (batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))) J
        (hJ.symm ▸ S_OT n d)
        (fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i (q i)))).map
        (liftOTOutcome (c n).evaluatorLen (msgLen n) q) := by
  have hans : (fun s : J => batchOTAnswerToFixed (c n).evaluatorLen (msgLen n) s.val
      (J.restrict (batchOTAnswer q) s)) =
      J.restrict (batchOTAnswer (fun i =>
        batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i (q i))) :=
    funext fun ⟨s, _⟩ => by fin_cases s <;> rfl
  simp only [idealJoint, batchOTWorld, batchOTFunctionality, Functionality.ofDeterministic,
    liftOTSim_eq_of_eq c msgLen W₂ S_OT n d hJ, liftOTOutcome, pmf_norm, hans,
    batchOTAnswerFromFixed_batchOTAnswer_of_len q hq]
  rfl

end LiftOT

/-! #### Corrupted garbler (`{0}`) -/

private abbrev S0 := ↥({0} : Finset (Fin 2))
private abbrev s0 : S0 := ⟨0, Finset.mem_singleton_self 0⟩

private theorem forall_s0 {P : S0 → Prop} (h0 : P s0) (s : S0) : P s :=
  (Subtype.ext (Finset.mem_singleton.mp s.property) : s = s0) ▸ h0

private def garblerOTInput (G : Scheme Fn) (n : ℕ) (c : Params G) (L : ℕ) (gCoins : List Bool)
    (j : S0) : (batchOTSpec c.evaluatorLen (BitString L)).Query () j.val :=
  (Finset.mem_singleton.mp j.property).symm ▸
    fun t b => BitString.ofList L (garblerOffer G n c gCoins t b)

private def garblerOTOutput (c : Params G) (L : ℕ) (j : S0) :
    (batchOTSpec c.evaluatorLen (BitString L)).Answer () j.val :=
  (Finset.mem_singleton.mp j.property).symm ▸ ()

/-- Shared `expandSimSteps` evaluation at the Yao batched-OT oracle round for any coalition `I`. -/
theorem eval_expandSimSteps_batchOT (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) {I : Finset (Fin 2)}
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I)
    (n : ℕ) (d : Desc) {scRest : Schedule 2 (batchOTSpec (c n).evaluatorLen (List Bool))}
    (rest : Steps (fun i =>
      ((Input (c n) i × Coins i) ×
        (Round.message (spec := batchOTSpec (c n).evaluatorLen (List Bool)) 0 1 Message).Received i)
        × (Round.oracle (spec := batchOTSpec (c n).evaluatorLen (List Bool)) ()
          (Function.Embedding.refl (Fin 2))).Received i)
      (fun _ => List Bool) scRest)
    (st : (i : I) → (Input (c n) i.val × Coins i.val) ×
      (Round.message (spec := batchOTSpec (c n).evaluatorLen (List Bool)) 0 1 Message).Received
        i.val)
    (recv : (i : I) →
      (Round.oracle (spec := batchOTSpec (c n).evaluatorLen (List Bool)) ()
        (Function.Embedding.refl (Fin 2))).Received i.val × scRest.Received i.val)
    (qOT : (s : I) → (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query () s.val)
    (aOT : (s : I) → (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer () s.val)
    (hq : ∀ s : I, batchOTQueryToFixed (c n).evaluatorLen (msgLen n) s.val
      (transferQuery G n (c n) s.val (st s)) = qOT s)
    (ha : ∀ s : I, batchOTAnswerToFixed (c n).evaluatorLen (msgLen n) s.val
      ((recv s).1 s.val rfl) = aOT s)
    (tailCoins : (i : I) → Schedule.SubCoins (fun _ => Coins₂ n d) scRest i.val)
    (tailRecv : (i : I) →
      Schedule.Received (Schedule.compose (fun _ => sc₂ n d) scRest) i.val)
    (hrest : ∀ st', expandSimSteps (liftOTSim c msgLen W₂ S_OT n d) I rest st'
        (fun i => (recv i).2) = pure (fun i => (tailCoins i, tailRecv i))) :
    ProbComp.eval (expandSimSteps (liftOTSim c msgLen W₂ S_OT n d) I
      (.oracle (transferQuery G n (c n)) rest) st recv) =
      (ProbComp.eval (S_OT n d qOT aOT)).map fun otV i =>
        ((pushTupleRestrict (Function.Embedding.refl (Fin 2)) I
            (fun s => (otV ⟨s.val, mem_subCoalition.1 s.property⟩).coins) i, tailCoins i),
          (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I (sc₂ n d)
            (fun s => (otV ⟨s.val, mem_subCoalition.1 s.property⟩).received) i).append
            (tailRecv i)) := by
  rw [expandSimSteps.eq_def]
  simp only [hrest, pure_bind, pmf_norm, ← PMF.bind_pure_comp]
  have hstep {J : Finset (Fin 2)} (hJ : J = I)
      {q : (s : J) → (batchOTSpec (c n).evaluatorLen (List Bool)).Query () s.val}
      {a : (s : J) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s.val}
      {β : Type} (f : _ → β)
      (hqq : ∀ s, batchOTQueryToFixed (c n).evaluatorLen (msgLen n) s.val (q s) =
        qOT ⟨s.val, hJ ▸ s.property⟩)
      (haa : ∀ s, batchOTAnswerToFixed (c n).evaluatorLen (msgLen n) s.val (a s) =
        aOT ⟨s.val, hJ ▸ s.property⟩) :
      (ProbComp.eval (liftOTSim c msgLen W₂ S_OT n d () J q a)).map f =
        (ProbComp.eval (S_OT n d qOT aOT)).map fun otV => f fun s =>
          ⟨q s, (otV ⟨s.val, hJ ▸ s.property⟩).coins, (otV ⟨s.val, hJ ▸ s.property⟩).received⟩ := by
    subst hJ
    rw [liftOTSim_eq_of_eq c msgLen W₂ S_OT n d rfl]
    simp only [pmf_norm, funext hqq, funext haa, ← PMF.bind_pure_comp]
  exact hstep (subCoalition_refl I) _ (fun s => hq ⟨s.val, mem_subCoalition.1 s.property⟩)
    (fun s => ha ⟨s.val, mem_subCoalition.1 s.property⟩)

private theorem isPPT_vComposedGarblerSim (v : Bool) {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {msgLen : ℕ → ℕ} {OT : OTProto c msgLen sc₂ Coins₂}
    {W₂ : WorldFamily (batchOTFamily c msgLen OT)} {encDesc : Desc ↪ List Bool}
    {coinsOT : PartyEncoding Desc 2 Coins₂} {recvOT : BRecv sc₂}
    {S_OT : SimulatorFamily (batchOTFamily c msgLen OT) {0}}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hS_OT : S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    SimulatorFamily.IsPPT (P := yaoComposedFam c msgLen v OT)
      (vEnc c msgLen v encDesc coinsOT recvOT)
      (v.casesOn (motive := fun v => SimulatorFamily (yaoComposedFam c msgLen v OT) {0})
        (fun n d => composeSim (oneSidedProtocol G n (c n)) (oneSidedGarblerSim G n (c n))
          (liftOTSim c msgLen W₂ S_OT n d))
        (fun n d => composeSim (protocol G n (c n)) (garblerSim G n (c n))
          (liftOTSim c msgLen W₂ S_OT n d))) := by
  let E_c := vEnc c msgLen (OT := OT) v encDesc coinsOT recvOT
  let E_ot := batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT
  let E_in := encProd (encSimInput (I := {0}) E_c) encBits
  obtain ⟨hinLen, _, hcoinsEff, hgb, _, _, _, _⟩ := heff
  have hsec := encSimInput_secParam_polyTime (I := {0}) E_c .id'
  have hdesc := encSimInput_desc_polyTime (I := {0}) E_c .id'
  have hx₀ := E_c.input.encCoalition_apply_polyTime
    (encSimInput_inputs_polyTime (I := {0}) E_c .id') s0
  have hy₀ := E_c.output.encCoalition_apply_polyTime
    (encSimInput_outputs_polyTime (I := {0}) E_c .id') s0
  have hpiIn : ComputableInPolyTime (fun (x, gC) => E_ot.input.encCoalition x.secParam x.desc {0}
      (garblerOTInput G x.secParam (c x.secParam) (msgLen x.secParam) gC)) E_in encBits :=
    (ComputableInPolyTime.pi fun _ : S0 => (show ComputableInPolyTime (fun (x, gC) =>
      (garblerMsgAndFixedOffers (G.gb x.secParam (c x.secParam).fn gC) (G.inLen (c x.secParam).fn)
        (c x.secParam).garblerLen (c x.secParam).evaluatorLen (msgLen x.secParam) []).2) E_in _ by
      realize_ppt [Params.evaluatorLen]).encoding_comp).encoding_comp.of_enc_eq fun (x, gC) =>
      (PartyEncoding.encCoalition_singleton E_ot.input x.secParam x.desc 0 _).trans (congrArg
        (encPi encBits) (funext fun _ => congrArg (encList (encProd encBits encBits))
          (garblerMsgAndFixedOffers_snd _ _ _ [] gC).symm))
  have hpiOut : ComputableInPolyTime (fun (x, _) => E_ot.output.encCoalition x.secParam x.desc {0}
      (garblerOTOutput (c x.secParam) (msgLen x.secParam))) E_in encBits :=
    (ComputableInPolyTime.const (encIn := E_in) (encOut := encBits)
      (encPi encBits fun _ : S0 => encUnit ())).of_enc_eq fun _ =>
      PartyEncoding.encCoalition_singleton E_ot.output _ _ 0 _
  have hpi := ComputableInPolyTime.dpi
    (input := encProd E_in (encDPi fun i : S0 => E_ot.view.enc i))
    (enc := fun i : S0 => E_c.view.enc i)
    (values := fun ((x, gC), otV) (i : S0) =>
      (Finset.mem_singleton.mp i.property).symm ▸ vGarblerViewOf v
        ⟨E_c.input.rep x.secParam x.desc 0 (x.inputs s0), gC, (otV s0).coins, (otV s0).received⟩
        (E_c.output.rep x.secParam x.desc 0 (x.outputs s0)))
    (forall_s0 (vGarblerViewOf_polyTime v (by realize_ppt) (by realize_ppt)))
  refine ((isPPTOn_sampleList.preprocess (prepare := fun x :
      SimInput (yaoComposedFam c msgLen v OT) {0} =>
      G.coins x.secParam (c x.secParam).fn) (by realize_ppt)).bind_pair ((hS_OT.preprocess
      (encSimInput_mk_polyTime E_ot (by realize_ppt) (by realize_ppt) hpiIn hpiOut)).map_pair
      hpi)).congr fun ⟨n, d, xI, yI⟩ => ?_
  cases v <;> (
    simp only [batchOTEncoding, composeSim, oneSidedProtocol, protocol, oneSidedGarblerSim,
      garblerSim, pmf_norm, ← PMF.bind_pure_comp]
    peel_binds gCoins
    rw [expandSimSteps, ProbComp.eval_bind]
    first
      | rw [eval_expandSimSteps_batchOT c msgLen W₂ S_OT n d _ _ _
          (garblerOTInput G n (c n) (msgLen n) gCoins) (garblerOTOutput (c n) (msgLen n))
          (forall_s0 rfl) (forall_s0 rfl) (fun _ => ()) (fun _ => ()) (fun _ => rfl), PMF.bind_map]
      | rw [eval_expandSimSteps_batchOT c msgLen W₂ S_OT n d _ _ _
          (garblerOTInput G n (c n) (msgLen n) gCoins) (garblerOTOutput (c n) (msgLen n))
          (forall_s0 rfl) (forall_s0 rfl) (fun _ => ())
          (fun i => vTailRecv true (c n) (sc₂ n d) (yI s0) i.val) (fun _ => by
            simp only [vTailRecv, expandSimSteps, pure_bind]
            exact congrArg pure (funext (forall_s0 rfl))), PMF.bind_map]
    simp only [pmf_norm]
    peel_binds otV
    exact congrArg PMF.pure (funext (forall_s0
      (vEnc_view0_push _ n d (Finset.mem_singleton_self 0) (xI s0) gCoins (yI s0) otV _))))

/-- Exact real-game equality reducing `composedYaoFamily` to fixed-length `batchOTFamily` via a
transfer environment `Z_ot` for any static coalition `I`. -/
theorem eval_composedYao_realGame {c : ℕ → Params G} {msgLen : ℕ → ℕ}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) (setup : ℕ → PMF Desc) {I : Finset (Fin 2)}
    {sc₁ : (n : ℕ) → Schedule 2 (batchOTSpec (c n).evaluatorLen (List Bool))}
    (π : (n : ℕ) → Protocol 2 (batchOTSpec (c n).evaluatorLen (List Bool)) (sc₁ n) (Input (c n))
      Coins (fun _ => List Bool))
    (Z : Environment (composedYaoFamily c msgLen OT π) setup I)
    (Z_ot : Environment (batchOTFamily c msgLen OT) setup I) (n : ℕ)
    (dist : (d : Desc) → ((i : Fin 2) → Input (c n) i) → ((i : Fin 2) → Coins i) → List Bool →
      ((s : subCoalition (Function.Embedding.refl (Fin 2)) I) →
          PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
            (sc₂ n d) s.val) ×
        ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s) → ProbComp Bool)
    (hbind : ∀ d x r st,
      (kernelRun (fun _ => (liftFixedLenBatchOT (c n).evaluatorLen (msgLen n) (OT n d)).realJoint
          (W₂ n d)) I (π n).steps (fun i => (x i, r i))).bind
          (fun res => ProbComp.eval (Z.guess n d st
            (fun i : I => ⟨x i.val, (r i.val, (res.1 i).1), (res.1 i).2⟩, res.2))) =
        ((liftFixedLenBatchOT (c n).evaluatorLen (msgLen n) (OT n d)).realJoint (W₂ n d)
          (subCoalition (Function.Embedding.refl (Fin 2)) I)
          (transferQueries n (c n) x r)).bind fun otRes =>
            ProbComp.eval (dist d x r st otRes))
    (hgame : (batchOTFamily c msgLen OT).realGame W₂ setup I Z_ot n =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (ProbComp.eval (OracleComp.pi (π n).sampleCoins)).bind fun r =>
              ((OT n d).realJoint (W₂ n d) (subCoalition (Function.Embedding.refl (Fin 2)) I)
                (fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                  (transferQueries n (c n) ch.inputs r i))).bind fun otRes =>
                  ProbComp.eval (dist d ch.inputs r ch.state
                    (liftOTOutcome (c n).evaluatorLen (msgLen n)
                      (transferQueries n (c n) ch.inputs r) otRes))
        else PMF.pure false) :
    (composedYaoFamily c msgLen OT π).realGame W₂ setup I Z n =
      (batchOTFamily c msgLen OT).realGame W₂ setup I Z_ot n := by
  rw [hgame]
  simp only [ProtocolFamily.realGame]
  refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
  simp only [hd, ↓reduceDIte, Protocol.realJoint_compose_eq_kernelRun, pmf_norm]
  peel_binds ch r
  rw [hbind d ch.inputs r ch.state, realJoint_liftFixedLenBatchOT, PMF.bind_map]
  rfl

/-- Shared asymptotic hybrid-OT composition theorem reducing a composed Yao family to fixed-length
`batchOTFamily` at any static coalition `I`, given `Scheme.HasTokenLength` (for `n ≥ 1`), an exact
`batchOTWorld`-hybrid simulator `S₁` (for `n ≥ 1`), and a PPT composed simulator family `S_of` with
matching `idealJoint` law. -/
theorem composedFamily_semiHonestSecure_of_hybrid {c : ℕ → Params G} {msgLen : ℕ → ℕ}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) (setup : ℕ → PMF Desc) {I : Finset (Fin 2)}
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i)
    {sc₁ : (n : ℕ) → Schedule 2 (batchOTSpec (c n).evaluatorLen (List Bool))}
    (π : (n : ℕ) → Protocol 2 (batchOTSpec (c n).evaluatorLen (List Bool)) (sc₁ n) (Input (c n))
      Coins (fun _ => List Bool))
    (hsample : ∀ n, (π n).sampleCoins 0 = BitString.sampleList (G.coins n (c n).fn))
    (hlabel : ∀ n, 0 < n → G.HasTokenLength n (c n).fn (msgLen n))
    (f : (n : ℕ) → Functionality 2 (Input (c n)) (fun _ => List Bool))
    (S₁ : (n : ℕ) → CoalitionSimulator (sc₁ n) (Input (c n)) Coins (fun _ => List Bool) I)
    (hS₁ : ∀ {n}, 0 < n → ∀ x, ProbComp.eval (idealJoint (f n) I (S₁ n) x) =
      (π n).realJoint (batchOTWorld (c n).evaluatorLen (List Bool)) I x)
    (E_c : (composedYaoFamily c msgLen OT π).Encoding)
    (S_of : SimulatorFamily (batchOTFamily c msgLen OT) I →
      SimulatorFamily (composedYaoFamily c msgLen OT π) I)
    (hS_ppt : ∀ S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I,
      S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT) → (S_of S_OT).IsPPT E_c)
    (hS_c : ∀ {S_OT n d x}, ProbComp.eval (idealJoint (f n) I (S_of S_OT n d) x) =
      ProbComp.eval (idealJoint (f n) I
        (composeSim (π n) (S₁ n) (liftOTSim c msgLen W₂ S_OT n d)) x))
    (envOf : Environment (composedYaoFamily c msgLen OT π) setup I →
      Environment (batchOTFamily c msgLen OT) setup I)
    (hEnv_ppt : ∀ Z, Z.IsPPT E_c →
      (envOf Z).IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT))
    (dist : (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I) →
      (Z : Environment (composedYaoFamily c msgLen OT π) setup I) →
      (n : ℕ) → (d : Desc) → ((i : Fin 2) → Input (c n) i) → ((i : Fin 2) → Coins i) →
      List Bool →
      ((s : subCoalition (Function.Embedding.refl (Fin 2)) I) →
          PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
            (sc₂ n d) s.val) ×
        ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s) → ProbComp Bool)
    (hbind : ∀ S_OT Z n d x r st
      (κ : (_ : Unit) → (J : Finset (Fin 2)) →
        ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Query () s) →
        PMF (((s : J) → PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
            (Coins₂ n d) (sc₂ n d) s) ×
          ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s))),
      (kernelRun κ I (π n).steps (fun i => (x i, r i))).bind
          (fun res => ProbComp.eval (Z.guess n d st
            (fun i : I => ⟨x i.val, (r i.val, (res.1 i).1), (res.1 i).2⟩, res.2))) =
        (κ () (subCoalition (Function.Embedding.refl (Fin 2)) I)
          (transferQueries n (c n) x r)).bind fun otRes =>
            ProbComp.eval (dist S_OT Z n d x r st otRes))
    (hgame : ∀ S_OT Z n (b : Bool),
      (if b then (batchOTFamily c msgLen OT).realGame W₂ setup I (envOf Z) n
       else (batchOTFamily c msgLen OT).idealGame
         (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m))) setup I S_OT
         (envOf Z) n) =
        (setup n).bind fun d => open scoped Classical in
          if hd : d ∈ (setup n).support then
            (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
              (ProbComp.eval (OracleComp.pi (π n).sampleCoins)).bind fun r =>
                let q := fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                  (transferQueries n (c n) ch.inputs r i)
                (if b then (OT n d).realJoint (W₂ n d)
                    (subCoalition (Function.Embedding.refl (Fin 2)) I) q
                 else ProbComp.eval
                    (idealJoint (batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n)))
                    (subCoalition (Function.Embedding.refl (Fin 2)) I)
                    ((subCoalition_refl I).symm ▸ S_OT n d) q)).bind
                  fun otRes => ProbComp.eval (dist S_OT Z n d ch.inputs r ch.state
                    (liftOTOutcome (c n).evaluatorLen (msgLen n)
                      (transferQueries n (c n) ch.inputs r) otRes))
          else PMF.pure false)
    (hOT : (batchOTFamily c msgLen OT).SemiHonestSecure W₂
      (fun n _ => batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))) setup I
      (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (composedYaoFamily c msgLen OT π).SemiHonestSecure W₂ (fun n _ => f n) setup I E_c := by
  obtain ⟨S_OT, hS_OT_ppt, hS_OT_sec⟩ := hOT
  refine ⟨S_of S_OT, hS_ppt S_OT hS_OT_ppt, fun Z hZ =>
    negligible_of_eventually_le (hS_OT_sec _ (hEnv_ppt Z hZ)) ?_⟩
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [eval_composedYao_realGame W₂ setup π Z (envOf Z) n (dist S_OT Z n)
    (fun d x r st => hbind S_OT Z n d x r st _)
    (by simpa only [↓reduceIte] using hgame S_OT Z n true)]
  refine le_of_eq (congrArg (Game.advantage _) ?_)
  have hgf := hgame S_OT Z n false
  simp only [Bool.false_eq_true, ↓reduceIte] at hgf
  rw [hgf]
  simp only [ProtocolFamily.idealGame]
  refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
  simp only [hd, ↓reduceDIte, pmf_norm]
  peel_binds ch
  rw [hS_c, ← ProbComp.eval_bind, eval_idealJoint_composeSim_bind, ProbComp.eval_bind,
    hS₁ hn ch.inputs, Protocol.bind_realJoint_composeDistinguisher_eq_kernelRun]
  refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  have hr' : r ∈ (ProbComp.eval (OracleComp.pi (protocol G n (c n)).sampleCoins)).support :=
    (ProbComp.mem_support_pi_iff _ r).mpr fun
      | 0 => show r 0 ∈ (BitString.sampleList (G.coins n (c n).fn)).eval.support from
          hsample n ▸ (ProbComp.mem_support_pi_iff _ r).mp hr 0
      | 1 => show () ∈ (ProbComp.eval (pure ())).support by simp
  rw [hbind S_OT Z n d ch.inputs r ch.state _,
    eval_idealJoint_liftOTSim c msgLen W₂ S_OT n d (subCoalition_refl I) _
      (length_transferQueries_garbler (hlabel n hn) ch.inputs r hr'), PMF.bind_map]
  rfl

section GarblerSec

variable {encFn : Fn ↪ List Bool} (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
  (heff : G.IsEfficient encFn) (c : ℕ → Params G)
  (hc : ComputableInPolyTime c encUnary (encParams encFn))
  (msgLen : ℕ → ℕ) (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
  (hlabel : ∀ n, 0 < n → G.HasTokenLength n (c n).fn (msgLen n))
  (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
  (W₂ : WorldFamily (batchOTFamily c msgLen OT)) (setup : ℕ → PMF Desc)
  (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
  (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i)
  (hOT : (batchOTFamily c msgLen OT).SemiHonestSecure W₂
    (fun n _ => batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))) setup {0}
    (batchOTEncoding c msgLen encDesc coinsOT recvOT))

include encFn hproj hcorrect heff c hc msgLen hmsgLen hlabel OT W₂ setup encDesc coinsOT recvOT hOT

/-- Step towards Theorem 7 of [LindellPinkas2009] and Theorem 14 of [BellareHoangRogaway2012] for
a corrupted garbler (`{0}`) in `composedOneSidedFamily` (#6045, #5293), not the full two-party
theorem: given an efficient, projective, correct garbling scheme `G`, uniform polynomial-time
parameter and token-length schedules `c` and `msgLen` matching `Scheme.HasTokenLength`, and any
semi-honest secure fixed-length batched-OT protocol family `OT` for
`batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))` at `{0}`,
`composedOneSidedFamily G c msgLen OT` is semi-honest secure at `{0}`. The proof reduces directly
to `OT` through the certified uniform reduction `Yao.oneSidedTransferEnv`
(`Yao.isPPT_oneSidedTransferEnv`). Deviations: fixed-width `projectiveEncode`, batched (not
per-bit) OT, deterministic polynomial-time `(c, msgLen)`, arbitrary `setup : ℕ → PMF Desc`, and
stand-alone uniform strict-PPT environments. -/
theorem composedOneSidedFamily_semiHonestSecure_garbler :
    (composedOneSidedFamily G c msgLen OT).SemiHonestSecure W₂
      (fun n _ => oneSidedFunctionality G (c n)) setup {0}
      (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT) :=
  composedFamily_semiHonestSecure_of_hybrid W₂ setup encDesc coinsOT recvOT
    (fun n => oneSidedProtocol G n (c n)) (fun _ => rfl) hlabel
    (fun n => oneSidedFunctionality G (c n)) (fun n => oneSidedGarblerSim G n (c n))
    (fun hn => idealJoint_oneSidedGarblerSim hproj hcorrect hn (c _))
    (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT)
    (fun S_OT n d => composeSim (oneSidedProtocol G n (c n)) (oneSidedGarblerSim G n (c n))
      (liftOTSim c msgLen W₂ S_OT n d))
    (fun _ => isPPT_vComposedGarblerSim false heff hc hmsgLen) rfl
    (oneSidedTransferEnv G c msgLen OT {0}) (fun _ => isPPT_oneSidedTransferEnv heff hc hmsgLen)
    (fun S_OT Z n d x r st => oneSidedTransferDistinguisher n (c n)
      (liftOTSim c msgLen W₂ S_OT n d) {0} x r (Z.guess n d st))
    (fun _ _ _ _ _ _ _ _ => by
      simp only [oneSidedProtocol, kernelRun, oneSidedTransferDistinguisher, roundDistinguisher,
        kernelProg, pmf_norm]
      rfl)
    (fun S_OT Z n => eval_batchOTGame_oneSidedTransferEnv c msgLen OT W₂ setup {0} S_OT
      (liftOTSim c msgLen W₂ S_OT) Z n) hOT

/-- Step towards Theorem 7 of [LindellPinkas2009] for a corrupted garbler (`{0}`) in
`composedFamily` (#6045, #5293), not the full two-party theorem: given an efficient, projective,
correct garbling scheme `G`, uniform polynomial-time parameter and token-length schedules `c` and
`msgLen` matching `Scheme.HasTokenLength`, and any semi-honest secure fixed-length batched-OT
protocol family `OT` for `batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))` at `{0}`,
`composedFamily G c msgLen OT` is semi-honest secure at `{0}`. The proof reduces directly to `OT`
through the certified uniform reduction `Yao.transferEnv` (`Yao.isPPT_transferEnv`). Deviations:
fixed-width `projectiveEncode`, batched (not per-bit) OT, deterministic polynomial-time
`(c, msgLen)`, arbitrary `setup : ℕ → PMF Desc`, and stand-alone uniform strict-PPT
environments. -/
theorem composedFamily_semiHonestSecure_garbler :
    (composedFamily G c msgLen OT).SemiHonestSecure W₂
      (fun n _ => functionality G (c n)) setup {0}
      (composedEncoding G c msgLen encDesc coinsOT recvOT) :=
  composedFamily_semiHonestSecure_of_hybrid W₂ setup encDesc coinsOT recvOT
    (fun n => protocol G n (c n)) (fun _ => rfl) hlabel (fun n => functionality G (c n))
    (fun n => garblerSim G n (c n)) (fun hn => idealJoint_garblerSim hproj hcorrect hn (c _))
    (composedEncoding G c msgLen encDesc coinsOT recvOT)
    (fun S_OT n d => composeSim (protocol G n (c n)) (garblerSim G n (c n))
      (liftOTSim c msgLen W₂ S_OT n d))
    (fun _ => isPPT_vComposedGarblerSim true heff hc hmsgLen) rfl
    (transferEnv G c msgLen OT {0}) (fun _ => isPPT_transferEnv heff hc hmsgLen)
    (fun S_OT Z n d x r st => transferDistinguisher n (c n) (liftOTSim c msgLen W₂ S_OT n d) {0}
      x r (Z.guess n d st))
    (fun _ _ _ _ _ _ _ _ => by
      simp only [protocol, kernelRun, transferDistinguisher, roundDistinguisher, kernelProg,
        pure_bind, pmf_norm]
      rfl)
    (fun S_OT Z n => eval_batchOTGame_transferEnv c msgLen OT W₂ setup {0} S_OT
      (liftOTSim c msgLen W₂ S_OT) Z n) hOT

end GarblerSec

end Families

end Cslib.Crypto.Protocols.MPC.Yao
