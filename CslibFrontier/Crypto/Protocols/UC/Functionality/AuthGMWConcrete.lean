/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW
public import CslibFrontier.Crypto.Protocols.UC.RuntimeCompositionConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PortCodec

/-!
# Concrete Word-Port Bounds, Invariants, and Sharpness for `fAuthGMW`

Original library infrastructure (no cited external theorem) equipping the `n`-party ideal
authenticated committed-wire-share functionality `fAuthGMW n cap`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMW.lean`) with certified binary word ports
and constant reply-length bounds, state and capacity monotonicity, execution invariants, zero-error
security guarantees, and separation witnesses in the static-corruption, pull-only UC execution
model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, `#6043`, `#11047`, `#1212`):

1. **Certified binary word ports & `RuntimeBudget` reply bounds (`authGMWPartyPort`,
   `authGMWBackPort`, `authGMWIdealNetPort`, `execReplyBoundedOn_fAuthGMW_dummy`):**
   Every party reply fits in `4` bits under `authGMWPartyPort`'s nested `Option` codec
   (`length_authGMWPartyPort_reply_le`) and every backdoor reply fits in
   `authGMWBackReplyBound n = 3 * n + 11` bits, independently of `κ` and `cap κ`, giving constant
   `ExecReplyBoundedOn` certificates and the `RuntimeBudget` profile `authGMWRuntimeProfile`.
   (Generic call-budget and hybrid composition theorems live directly in `ExecutionConcrete.lean`,
   `CompositionConcrete.lean`, and `RuntimeCompositionConcrete.lean`.)
2. **State and capacity monotonicity (`exec_fAuthGMW_eq_of_cap_le`,
   `fAuthGMW_cap_indistinguishableWithin`, `fAuthGMW_cap_runtime_concreteWitness`,
   `execMachine_fAuthGMW_monotone`):**
   From any (possibly non-empty) state satisfying `wireCmd w j = none → inputVal w j = none`, every
   execution grows `wires`, `inputVal`, `wireCmd`, `openVote`, `opened`, and `aborted`
   monotonically. Whenever `cap₁ κ ≤ cap₂ κ` and queries stay strictly below `cap₁ κ`
   (`AuthGMWWithinCap`), `fAuthGMW n cap₁` and `fAuthGMW n cap₂` yield identical executions (`0`
   advantage in `Game.IndistinguishableWithin` and `RuntimeBudget` `ConcreteWitness`).
3. **Execution invariants, `0`-error consensus & pre-opening privacy (`execMachine_fAuthGMW_inv`,
   `fAuthGMW_consensus_succWithin`, `exec_fAuthGMW_mapInput_eq`,
   `fAuthGMW_preOpen_indistinguishableWithin`):**
   Every defined or opened wire carries `< cap κ`, unanimous party agreement, and consistent
   `evalWireOp` evaluation (`Game.SuccWithin` error `0` for `authGMWConsensusGame`), and when an
   honest party `i₀ ∉ C` never votes `.openTo`, rewriting `.commitInput` bits preserves executions
   identically (`Game.IndistinguishableWithin` error `0` over arbitrary `A`, `Resource`,
   `Within`).
4. **Codec-tightness & separation witnesses:**
   `5`-query probe `authGMWCapProbe` (exact advantage `1` separating `cap = 0` from `cap = 1`, and
   also separating bit-flipped inputs once `AuthGMWNoOpenVote` is omitted in
   `authGMWOpenProbe_separates`), `3`-query consensus break `authGMWConsensusAttack` against
   unchecked opening delivery `fAuthGMWUncheckedMonitor` (`succProbability = 1`), and `3`-bit
   truncation collision showing `4` bits is tight for the chosen `authGMWPartyPort` codec
   (`authGMWPartyPort_reply_sharp`; not an inherent lower bound on the `5`-value type
   `Option AuthGMWOutput`, which fits in `3` bits).

## Scope and model conventions

Results live in the static-corruption, fixed-`n`-party, pull-only UC execution model
(`Execution.lean`, `ConcreteCalls.lean`, `RuntimeConcrete.lean`); no equivalence to ITM UC
([Canetti2020]) is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMWGateOpEquiv`,
  `Cslib.Crypto.Protocols.UC.encAuthGMWGateOp`,
  `Cslib.Crypto.Protocols.UC.authGMWGateOpDecoder`,
  `Cslib.Crypto.Protocols.UC.authGMWWireOpEquiv`,
  `Cslib.Crypto.Protocols.UC.encAuthGMWWireOp`,
  `Cslib.Crypto.Protocols.UC.authGMWWireOpDecoder`,
  `Cslib.Crypto.Protocols.UC.authGMWInputEquiv`,
  `Cslib.Crypto.Protocols.UC.authGMWBackQEquiv`,
  `Cslib.Crypto.Protocols.UC.authGMWInputPort`,
  `Cslib.Crypto.Protocols.UC.authGMWPartyPort`, `Cslib.Crypto.Protocols.UC.authGMWBackPort`,
  `Cslib.Crypto.Protocols.UC.authGMWIdealNetPort`: shared binary encodings, query
  equivalences, and certified polynomial-time `WordPort` presentations for `fAuthGMW`.
* `Cslib.Crypto.Protocols.UC.authGMWBackReplyBound`,
  `Cslib.Crypto.Protocols.UC.authGMWDummyReplyBound`,
  `Cslib.Crypto.Protocols.UC.authGMWRuntimeProfile`: uniform reply-length caps and `RuntimeBudget`
  profile.
* `Cslib.Crypto.Protocols.UC.AuthGMWState.Le`, `Cslib.Crypto.Protocols.UC.AuthGMWExecInv`,
  `Cslib.Crypto.Protocols.UC.AuthGMWNetWireBound`,
  `Cslib.Crypto.Protocols.UC.AuthGMWWithinCap`: state monotonicity, reachable invariants, and
  wire-ID capacity admission predicates.
* `Cslib.Crypto.Protocols.UC.fAuthGMWMonitor`, `Cslib.Crypto.Protocols.UC.authGMWConsensusGame`,
  `Cslib.Crypto.Protocols.UC.mapAuthGMWInputEnv`,
  `Cslib.Crypto.Protocols.UC.AuthGMWNoOpenVote`: monitored consensus game and pre-opening privacy
  transform.
* `Cslib.Crypto.Protocols.UC.authGMWCapProbe`,
  `Cslib.Crypto.Protocols.UC.fAuthGMWUncheckedMonitor`,
  `Cslib.Crypto.Protocols.UC.authGMWConsensusAttack`: concrete separation witnesses.

## Main results

* `Cslib.Crypto.Protocols.UC.length_authGMWPartyPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.length_authGMWBackPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.length_authGMWIdealNetPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.execReplyBoundedOn_fAuthGMW_of_control`,
  `Cslib.Crypto.Protocols.UC.execReplyBoundedOn_fAuthGMW_dummy`.
* `Cslib.Crypto.Protocols.UC.execMachine_fAuthGMW_monotone`,
  `Cslib.Crypto.Protocols.UC.exec_fAuthGMW_eq_of_cap_le`,
  `Cslib.Crypto.Protocols.UC.exec_fAuthGMW_dummy_eq_of_cap_le`,
  `Cslib.Crypto.Protocols.UC.fAuthGMW_cap_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.fAuthGMW_cap_runtime_concreteWitness`.
* `Cslib.Crypto.Protocols.UC.execMachine_fAuthGMW_inv`,
  `Cslib.Crypto.Protocols.UC.exec_fAuthGMWMonitor_eq`,
  `Cslib.Crypto.Protocols.UC.authGMWConsensusGame_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.fAuthGMW_consensus_succWithin`,
  `Cslib.Crypto.Protocols.UC.exec_fAuthGMW_mapInput_eq`,
  `Cslib.Crypto.Protocols.UC.fAuthGMW_preOpen_indistinguishableWithin`.
* `Cslib.Crypto.Protocols.UC.authGMWCapProbe_separates`,
  `Cslib.Crypto.Protocols.UC.authGMWOpenProbe_separates`,
  `Cslib.Crypto.Protocols.UC.authGMWConsensusAttack_wins_unchecked`,
  `Cslib.Crypto.Protocols.UC.authGMWPartyPort_reply_sharp`,
  `Cslib.Crypto.Protocols.UC.finite_authGMWOutput`,
  `Cslib.Crypto.Protocols.UC.finite_authGMWBackR`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3:
  ideal SFE and concrete security context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3: multi-party Boolean circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Certified word ports and constant reply bounds -/

section WordPorts

/-- Sum equivalence for `AuthGMWGateOp`. -/
@[expose] def authGMWGateOpEquiv :
    AuthGMWGateOp ≃ Bool ⊕ (ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))) :=
  port_equiv% (AuthGMWGateOp ≃ Bool ⊕ (ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))))
    | .const b <=> .inl b
    | .not w₁ <=> .inr (.inl w₁)
    | .xor w₁ w₂ <=> .inr (.inr (.inl (w₁, w₂)))
    | .and w₁ w₂ <=> .inr (.inr (.inr (w₁, w₂)))

/-- Binary encoding for `AuthGMWGateOp`: leading `encSum` tag bits (`false` for `const`,
`true :: false` for `not`, `true :: true :: false` for `xor`, `true :: true :: true` for `and`),
little-endian binary `encNat` wire indices, and `encProd` framing on only the first operand of
`xor`/`and` (not prefix-free across unframed trailing `encNat` operands). -/
abbrev encAuthGMWGateOp : AuthGMWGateOp ↪ List Bool :=
  authGMWGateOpEquiv.toEmbedding.trans
    (encSum encBool (encSum encNat (encSum (encProd encNat encNat) (encProd encNat encNat))))

/-- Sum equivalence between `AuthGMWWireOp n` and `Fin n ⊕ AuthGMWGateOp`. -/
@[expose] def authGMWWireOpEquiv (n : ℕ) : AuthGMWWireOp n ≃ Fin n ⊕ AuthGMWGateOp :=
  port_equiv% (AuthGMWWireOp n ≃ Fin n ⊕ AuthGMWGateOp)
    | .input owner <=> .inl owner
    | .gate op <=> .inr op

/-- Sum equivalence for `AuthGMWInput n`. -/
@[expose] def authGMWInputEquiv (n : ℕ) :
    AuthGMWInput n ≃ (ℕ × Fin n × Bool) ⊕ ((ℕ × AuthGMWGateOp) ⊕ ((ℕ × Fin n) ⊕ (ℕ ⊕ ℕ))) :=
  port_equiv% (AuthGMWInput n ≃
      (ℕ × Fin n × Bool) ⊕ ((ℕ × AuthGMWGateOp) ⊕ ((ℕ × Fin n) ⊕ (ℕ ⊕ ℕ))))
    | .commitInput w owner b <=> .inl (w, owner, b)
    | .gate w op <=> .inr (.inl (w, op))
    | .openTo w r <=> .inr (.inr (.inl (w, r)))
    | .queryWire w <=> .inr (.inr (.inr (.inl w)))
    | .queryOpen w <=> .inr (.inr (.inr (.inr w)))

private port_equiv AuthGMWOutput.equivOptionOptionBool :
    AuthGMWOutput ≃ Option (Option Bool) where
  | .wireReady <=> none
  | .aborted <=> some none
  | .opened b <=> some (some b)

/-- `AuthGMWOutput` is finite. -/
theorem finite_authGMWOutput : Finite AuthGMWOutput :=
  Finite.of_equiv _ AuthGMWOutput.equivOptionOptionBool.symm

/-- Sum equivalence for `AuthGMWBackQ n`. -/
@[expose] def authGMWBackQEquiv (n : ℕ) :
    AuthGMWBackQ n ≃
      Option (((ℕ × AuthGMWWireOp n) ⊕ (ℕ × Fin n)) ⊕ ((ℕ × AuthGMWWireOp n) ⊕ (ℕ × Fin n))) :=
  port_equiv% (AuthGMWBackQ n ≃
      Option (((ℕ × AuthGMWWireOp n) ⊕ (ℕ × Fin n)) ⊕ ((ℕ × AuthGMWWireOp n) ⊕ (ℕ × Fin n))))
    | .abort <=> none
    | .queryWire w op <=> some (.inl (.inl (w, op)))
    | .queryOpen w r <=> some (.inl (.inr (w, r)))
    | .deliverWire w op <=> some (.inr (.inl (w, op)))
    | .deliverOpen w r <=> some (.inr (.inr (w, r)))

/-- Fixed-arity Boolean tuple type matching right-nested binary products for `Fin n → Bool`. -/
private def FinBoolTuple : ℕ → Type
  | 0 => Unit
  | k + 1 => Bool × FinBoolTuple k

private def finBoolTupleEquiv : (n : ℕ) → (Fin n → Bool) ≃ FinBoolTuple n
  | 0 =>
    { toFun := fun _ => ()
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun f => funext fun i => Fin.elim0 i
      right_inv := fun u => by cases u; rfl }
  | k + 1 =>
    { toFun := fun f => (f 0, (finBoolTupleEquiv k).toFun (fun j => f j.succ))
      invFun := fun p => Fin.cases p.1 ((finBoolTupleEquiv k).invFun p.2)
      left_inv := fun f => funext fun i => by
        refine Fin.cases rfl (fun j => ?_) i
        simp only
        exact congrFun ((finBoolTupleEquiv k).left_inv (fun j' => f j'.succ)) j
      right_inv := fun ⟨b, t⟩ => Prod.ext rfl (by simp) }

private def finBoolTupleEnc : (n : ℕ) → FinBoolTuple n ↪ List Bool
  | 0 => encUnit
  | k + 1 => encProd encBool (finBoolTupleEnc k)

private def finBoolTupleDecoder : (n : ℕ) → Decoder (finBoolTupleEnc n)
  | 0 => Decoder.unit
  | k + 1 => Decoder.bool.pair (finBoolTupleDecoder k)

private theorem length_finBoolTupleEnc_le :
    ∀ (n : ℕ) (x : FinBoolTuple n), (finBoolTupleEnc n x).length ≤ 3 * n
  | 0, () => by decide
  | k + 1, (b, t) => by
    have hk := length_finBoolTupleEnc_le k t
    have hd : (delimit (encBool b)).length = 3 := by cases b <;> decide
    calc ((finBoolTupleEnc (k + 1)) (b, t)).length
        = (delimit (encBool b)).length + (finBoolTupleEnc k t).length :=
          length_encProd encBool (finBoolTupleEnc k) (b, t)
      _ = 3 + (finBoolTupleEnc k t).length := by rw [hd]
      _ ≤ 3 * (k + 1) := by omega

private def authGMWBackREquiv (n : ℕ) :
    AuthGMWBackR n ≃
      Option (((Bool × Bool) × FinBoolTuple n) ⊕ ((Bool × Bool) × FinBoolTuple n)) where
  toFun
    | .ack => none
    | .wireStatus votes def_ ab => some (.inl ((def_, ab), (finBoolTupleEquiv n) votes))
    | .openStatus votes op ab => some (.inr ((op, ab), (finBoolTupleEquiv n) votes))
  invFun
    | none => .ack
    | some (.inl ((def_, ab), votes)) => .wireStatus ((finBoolTupleEquiv n).symm votes) def_ ab
    | some (.inr ((op, ab), votes)) => .openStatus ((finBoolTupleEquiv n).symm votes) op ab
  left_inv x := by cases x <;> simp
  right_inv x := by rcases x with _ | (⟨⟨d, a⟩, v⟩ | ⟨⟨o, a⟩, v⟩) <;> simp

private theorem finite_finBoolTuple : ∀ n : ℕ, Finite (FinBoolTuple n)
  | 0 => inferInstanceAs (Finite Unit)
  | k + 1 =>
    have := finite_finBoolTuple k
    inferInstanceAs (Finite (Bool × FinBoolTuple k))

/-- `AuthGMWBackR n` is finite for every fixed `n`. -/
theorem finite_authGMWBackR (n : ℕ) : Finite (AuthGMWBackR n) :=
  have := finite_finBoolTuple n
  Finite.of_equiv _ (authGMWBackREquiv n).symm

/-- Total polynomial-time decoder for `encAuthGMWGateOp`. -/
@[expose] def authGMWGateOpDecoder : Decoder encAuthGMWGateOp :=
  (Decoder.bool.sum (Decoder.nat.sum ((Decoder.nat.pair Decoder.nat).sum
    (Decoder.nat.pair Decoder.nat)))).mapEquiv authGMWGateOpEquiv

/-- Binary encoding for `AuthGMWWireOp n`: `encSum` of a **unary** `Fin n` owner index
(`encFinEnum (Fin n)`) and `encAuthGMWGateOp`. -/
abbrev encAuthGMWWireOp (n : ℕ) : AuthGMWWireOp n ↪ List Bool :=
  (authGMWWireOpEquiv n).toEmbedding.trans (encSum (encFinEnum (Fin n)) encAuthGMWGateOp)

/-- Total polynomial-time decoder for `encAuthGMWWireOp n` (`[NeZero n]`). -/
@[expose] def authGMWWireOpDecoder (n : ℕ) [NeZero n] : Decoder (encAuthGMWWireOp n) :=
  ((WordPort.finDecoder n).sum authGMWGateOpDecoder).mapEquiv (authGMWWireOpEquiv n)

/-- Certified binary word port for single-party `AuthGMWInput n` / `AuthGMWOutput` messages
(`[NeZero n]`). Query layout tags `commitInput | gate | openTo | queryWire | queryOpen` via
`authGMWInputEquiv n` using little-endian binary `encNat` wire indices and **unary** `Fin n` party
indices (`WordPort.finDecoder n` / `encFinEnum (Fin n)`, length `< n`); reply layout uses
nested `Option Bool` (`≤ 3` bits, `≤ 4` with party prefix in `authGMWPartyPort n`). -/
def authGMWInputPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWInput n) AuthGMWOutput :=
  let dIn : Decoder _ :=
    ((Decoder.nat.pair ((WordPort.finDecoder n).pair Decoder.bool)).sum
      ((Decoder.nat.pair authGMWGateOpDecoder).sum
        ((Decoder.nat.pair (WordPort.finDecoder n)).sum (Decoder.nat.sum Decoder.nat)))).mapEquiv
      (authGMWInputEquiv n)
  let dOut : Decoder _ :=
    (Decoder.option (Decoder.option Decoder.bool)).mapEquiv AuthGMWOutput.equivOptionOptionBool
  WordPort.ofDecoder dIn dOut

/-- Query-encoding formula for `authGMWInputPort n`. -/
theorem authGMWInputPort_query_apply (n : ℕ) [NeZero n] (x : AuthGMWInput n) :
    (authGMWInputPort n).query x =
      encSum (encProd encNat (encProd (encFinEnum (Fin n)) encBool))
        (encSum (encProd encNat encAuthGMWGateOp)
          (encSum (encProd encNat (encFinEnum (Fin n))) (encSum encNat encNat)))
        (authGMWInputEquiv n x) := by
  rfl

/-- Certified binary word port for `fAuthGMW` party interactions (`Fin n × AuthGMWInput n` to
`Option AuthGMWOutput`, requiring `n ≥ 1` via `[NeZero n]`). Every party reply encodes in at most
`4` bits under this codec. -/
abbrev authGMWPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × AuthGMWInput n) (Option AuthGMWOutput) :=
  WordPort.party (authGMWInputPort n)

/-- Certified binary word port for the `fAuthGMW` backdoor (`AuthGMWBackQ n` to
`AuthGMWBackR n`). Every backdoor reply encodes in at most `3 * n + 11` bits. -/
def authGMWBackPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWBackQ n) (AuthGMWBackR n) :=
  let dBranch := Decoder.pair Decoder.nat (authGMWWireOpDecoder n) |>.sum
    (Decoder.pair Decoder.nat (WordPort.finDecoder n))
  let dQ : Decoder _ := (Decoder.option (dBranch.sum dBranch)).mapEquiv (authGMWBackQEquiv n)
  let dStatus := (Decoder.bool.pair Decoder.bool).pair (finBoolTupleDecoder n)
  let dR : Decoder _ := (Decoder.option (dStatus.sum dStatus)).mapEquiv (authGMWBackREquiv n)
  WordPort.ofDecoder dQ dR

/-- Query-encoding formula for `authGMWBackPort n`. -/
theorem authGMWBackPort_query_apply (n : ℕ) [NeZero n] (q : AuthGMWBackQ n) :
    (authGMWBackPort n).query q =
      let eWireOp :=
        (authGMWWireOpEquiv n).toEmbedding.trans (encSum (encFinEnum (Fin n)) encAuthGMWGateOp)
      let eBranch := encSum (encProd encNat eWireOp) (encProd encNat (encFinEnum (Fin n)))
      encSilentOption (encSum eBranch eBranch) (authGMWBackQEquiv n q) := by
  rfl

/-- Certified routed ideal network word port for `fAuthGMW n cap`. -/
abbrev authGMWIdealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n)) :=
  WordPort.sum (authGMWPartyPort n) (authGMWBackPort n)

/-- Constant encoded reply-length bound `3 * n + 11` for `authGMWBackPort n`. -/
@[expose] def authGMWBackReplyBound (n : ℕ) : ℕ := 3 * n + 11

/-- Constant encoded reply-length bound `3 * n + 12` for `authGMWIdealNetPort n` / `dummyAdversary`.
-/
@[expose] def authGMWDummyReplyBound (n : ℕ) : ℕ := authGMWBackReplyBound n + 1

/-- Every reply of `authGMWPartyPort n` encodes in at most `4` bits under its chosen nested-`Option`
codec, independently of `n`, `κ`, and `cap κ`. -/
theorem length_authGMWPartyPort_reply_le (n : ℕ) [NeZero n] (r : Option AuthGMWOutput) :
    ((authGMWPartyPort n).reply r).length ≤ 4 := by
  simp only [authGMWPartyPort, authGMWInputPort, WordPort.party, WordPort.ofDecoder,
    Decoder.mapEquiv, Decoder.map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    encSilentOption]
  rcases r with _ | (_ | b | _)
  · decide
  · decide
  · cases b <;> decide
  · decide

/-- Every reply of `authGMWBackPort n` encodes in at most `3 * n + 11` bits, independently of `κ`
and `cap κ`. -/
theorem length_authGMWBackPort_reply_le (n : ℕ) [NeZero n] (r : AuthGMWBackR n) :
    ((authGMWBackPort n).reply r).length ≤ authGMWBackReplyBound n := by
  have hflags : ∀ a b : Bool, (delimit (delimit (encBool a) ++ encBool b)).length = 9 := fun a b =>
    by cases a <;> cases b <;> decide
  cases r with
  | ack =>
    simp [authGMWBackPort, WordPort.ofDecoder, authGMWBackREquiv, encSilentOption,
      authGMWBackReplyBound]
  | wireStatus votes a b | openStatus votes a b =>
    have hv := length_finBoolTupleEnc_le n (finBoolTupleEquiv n votes)
    have hf := hflags a b
    simp only [authGMWBackPort, WordPort.ofDecoder, Decoder.mapEquiv, Decoder.map,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, authGMWBackREquiv,
      Equiv.coe_fn_mk, encSilentOption_some, List.length_cons, encSum_inl, encSum_inr,
      encProd_apply, List.length_append, authGMWBackReplyBound]
    omega

/-- Uniform reply-length bound `authGMWDummyReplyBound n = 3 * n + 12` for
`authGMWIdealNetPort n`. -/
theorem length_authGMWIdealNetPort_reply_le (n : ℕ) [NeZero n]
    (r : RoutedNetR AuthGMWOutput (AuthGMWBackR n)) :
    ((authGMWIdealNetPort n).reply r).length ≤ authGMWDummyReplyBound n := by
  rcases r with rP | rB
  · have hP := length_authGMWPartyPort_reply_le n rP
    simp only [authGMWIdealNetPort, WordPort.sum, encSum_inl, List.length_cons,
      authGMWDummyReplyBound, authGMWBackReplyBound]
    omega
  · have hB := length_authGMWBackPort_reply_le n rB
    simp only [authGMWIdealNetPort, WordPort.sum, encSum_inr, List.length_cons,
      authGMWDummyReplyBound]
    omega

/-- Unconditional `ExecReplyBoundedOn` certificate for any protocol `π` matching `fAuthGMW`'s
party interface against an arbitrary adversary `A` whose control port `ctl` has replies bounded by
`ctrlCap`. -/
theorem execReplyBoundedOn_fAuthGMW_of_control (n : ℕ) [NeZero n]
    {NetQ NetR AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    (π : Protocol n (AuthGMWInput n) AuthGMWOutput NetQ NetR)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput NetQ NetR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) {ctrlCap : ℕ}
    (hctl : ∀ r, (ctl.reply r).length ≤ ctrlCap) :
    Computational.ExecReplyBoundedOn (authGMWPartyPort n) ctl π A κ C (max 4 ctrlCap) :=
  Computational.execReplyBoundedOn_of_forall π A κ C fun q r => by
    rcases q with ⟨i, x⟩ | aq
    · exact (length_authGMWPartyPort_reply_le n r).trans (le_max_left 4 ctrlCap)
    · exact (hctl r).trans (le_max_right 4 ctrlCap)

/-- Unconditional `ExecReplyBoundedOn` certificate for `fAuthGMW n cap` against `dummyAdversary`
with uniform reply cap `authGMWDummyReplyBound n = 3 * n + 12`. -/
theorem execReplyBoundedOn_fAuthGMW_dummy (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin n)) :
    Computational.ExecReplyBoundedOn (authGMWPartyPort n) (authGMWIdealNetPort n)
      (fAuthGMW n cap).toProtocol (dummyAdversary n _ _) κ C (authGMWDummyReplyBound n) := by
  have h := execReplyBoundedOn_fAuthGMW_of_control n (authGMWIdealNetPort n)
    (fAuthGMW n cap).toProtocol (dummyAdversary n _ _) κ C (length_authGMWIdealNetPort_reply_le n)
  simpa [authGMWDummyReplyBound, authGMWBackReplyBound] using h

/-- Concrete `RuntimeBudget`-indexed profile for `(fAuthGMW n cap).toProtocol` on
`(authGMWPartyPort n, authGMWIdealNetPort n)`. -/
@[expose] def authGMWRuntimeProfile (n : ℕ) [NeZero n]
    (p : Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n))) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n))
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (authGMWPartyPort n) (authGMWIdealNetPort n) p
    (fun _ => authGMWDummyReplyBound n)

end WordPorts

/-! ### 2. State and capacity monotonicity -/

section Monotonicity

/-- Monotone transition order on `AuthGMWState n`: `cap` stays fixed while every recorded
`wires`, `inputVal`, `wireCmd`, `openVote`, `opened`, and `aborted` entry persists. -/
structure AuthGMWState.Le {n : ℕ} (s₀ s₁ : AuthGMWState n) : Prop where
  cap_eq : s₁.cap = s₀.cap
  wires_mono : ∀ w b, s₀.wires w = some b → s₁.wires w = some b
  inputVal_mono : ∀ w j b, s₀.inputVal w j = some b → s₁.inputVal w j = some b
  wireCmd_mono : ∀ w j op, s₀.wireCmd w j = some op → s₁.wireCmd w j = some op
  openVote_mono : ∀ w r j, s₀.openVote w r j = true → s₁.openVote w r j = true
  opened_mono : ∀ w r, s₀.opened w r = true → s₁.opened w r = true
  aborted_mono : s₀.aborted = true → s₁.aborted = true

private theorem AuthGMWState.Le.refl {n : ℕ} (s : AuthGMWState n) : s.Le s :=
  ⟨rfl, fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h,
    fun _ _ h => h, fun h => h⟩

private theorem AuthGMWState.Le.trans {n : ℕ} {s₀ s₁ s₂ : AuthGMWState n}
    (h₀₁ : s₀.Le s₁) (h₁₂ : s₁.Le s₂) : s₀.Le s₂ :=
  ⟨h₁₂.cap_eq.trans h₀₁.cap_eq,
    fun w b h => h₁₂.wires_mono w b (h₀₁.wires_mono w b h),
    fun w j b h => h₁₂.inputVal_mono w j b (h₀₁.inputVal_mono w j b h),
    fun w j op h => h₁₂.wireCmd_mono w j op (h₀₁.wireCmd_mono w j op h),
    fun w r j h => h₁₂.openVote_mono w r j (h₀₁.openVote_mono w r j h),
    fun w r h => h₁₂.opened_mono w r (h₀₁.opened_mono w r h),
    fun h => h₁₂.aborted_mono (h₀₁.aborted_mono h)⟩

private theorem AuthGMWState.le_onInput {n : ℕ} (i : Fin n) (x : AuthGMWInput n)
    {s : AuthGMWState n} (hclean : ∀ w j, s.wireCmd w j = none → s.inputVal w j = none) :
    s.Le (s.onInput i x).2 := by
  obtain ⟨hc, hw, ho, hab, _, _, hov, hin, hcmd⟩ := AuthGMWState.onInput_frame i x s
  refine ⟨hc, fun w b hb => hw ▸ hb, (hin hclean).1, hcmd, fun w r j hj => ?_,
    fun w r hr => ho ▸ hr, fun ha => hab ▸ ha⟩
  by_cases hji : j = i
  · subst hji
    cases x <;> dsimp only [AuthGMWState.onInput] <;> split_ifs <;>
      first | exact hj | simp only [hj, ite_self]
  · exact (hov w r j hji).symm ▸ hj

private theorem AuthGMWState.le_onBackdoor {n : ℕ} (q : AuthGMWBackQ n) (s : AuthGMWState n) :
    s.Le (s.onBackdoor q).2 := by
  cases q with
  | queryWire _ _ | queryOpen _ _ =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs <;> exact .refl s
  | deliverWire w' op =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs with hcond
    · cases s.evalWireOp w' op with
      | none => exact .refl s
      | some _ =>
        refine { AuthGMWState.Le.refl s with wires_mono := fun w b hw => ?_ }
        by_cases hww : w = w'
        · subst hww
          simp [hw] at hcond
        · simp [hww, hw]
    · exact .refl s
  | deliverOpen w' r' =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs
    · exact { AuthGMWState.Le.refl s with opened_mono := fun w r ho => by simp [ho] }
    · exact .refl s
  | abort =>
    exact { AuthGMWState.Le.refl s with aborted_mono := fun _ => rfl }

/-- **Execution monotonicity of `fAuthGMW`:** starting from any (possibly non-empty) state `st₀`
whose unrecorded command slots hold no stray input bit (`wireCmd w j = none → inputVal w j = none`,
satisfied by every reachable state via `AuthGMWExecInv.cmd_none_input`), every `execMachine` run
advances `AuthGMWState` monotonically (`st₀.2.Le st₁.2`). -/
theorem execMachine_fAuthGMW_monotone {n : ℕ} {AdvQ AdvR α : Type} (cap : ℕ → ℕ)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR) α)
    {st₀ : (execMachine (fAuthGMW n cap).toProtocol A κ C).State}
    (hclean : ∀ w j, st₀.2.wireCmd w j = none → st₀.2.inputVal w j = none)
    {a : α} {st₁ : (execMachine (fAuthGMW n cap).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fAuthGMW n cap).toProtocol A κ C).runFrom prog st₀)).support) :
    st₀.2.Le st₁.2 :=
  (execMachine_ideal_rel_of_pure (fAuthGMW n cap) A κ C
    (inF := fun i x s => s.onInput i x) (bkF := fun q s => s.onBackdoor q)
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun s s' => (∀ w j, s.wireCmd w j = none → s.inputVal w j = none) →
      (∀ w j, s'.wireCmd w j = none → s'.inputVal w j = none) ∧ s.Le s')
    (fun _ h => ⟨h, .refl _⟩)
    (fun h₁₂ h₂₃ h =>
      let ⟨h₂, l₁₂⟩ := h₁₂ h
      let ⟨h₃, l₂₃⟩ := h₂₃ h₂
      ⟨h₃, l₁₂.trans l₂₃⟩)
    (fun i x s₀ hs => by
      obtain ⟨_, _, _, _, _, _, _, hin, _⟩ := AuthGMWState.onInput_frame i x s₀
      exact ⟨(hin hs).2, AuthGMWState.le_onInput i x hs⟩)
    (fun q₀ s₀ hs => by
      obtain ⟨_, hcmd, hin, _⟩ := AuthGMWState.onBackdoor_fields q₀ s₀
      exact ⟨fun w j hj => hin ▸ hs w j (hcmd ▸ hj), AuthGMWState.le_onBackdoor q₀ s₀⟩)
    prog st₀ hx hclean).2

/-- Shared `exec` intertwining lemma for `fAuthGMW` allowing a party-input map `mapIn` on the left
environment, reused by `exec_fAuthGMW_eq_of_cap_le` and `exec_fAuthGMW_mapInput_eq`. -/
private theorem exec_fAuthGMW_intertwine {n : ℕ} {AdvQ AdvR : Type}
    (cap₁ cap₂ : ℕ → ℕ) (mapIn : AuthGMWInput n → AuthGMWInput n)
    (PIn : Fin n × AuthGMWInput n → Prop)
    (PNet : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n) → Prop)
    (R : AuthGMWState n → AuthGMWState n → Prop)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool)
    (hR₀ : R { cap := cap₁ κ } { cap := cap₂ κ })
    (hIn : ∀ i x {s₁ s₂}, i ∉ C → PIn (i, x) → R s₁ s₂ →
      (s₁.onInput i (mapIn x)).1 = (s₂.onInput i x).1 ∧
        R (s₁.onInput i (mapIn x)).2 (s₂.onInput i x).2)
    (hCor : ∀ i x {s₁ s₂}, i ∈ C → PNet (.inl (i, x)) → R s₁ s₂ →
      (s₁.onInput i x).1 = (s₂.onInput i x).1 ∧ R (s₁.onInput i x).2 (s₂.onInput i x).2)
    (hBack : ∀ q {s₁ s₂}, PNet (.inr q) → R s₁ s₂ →
      (s₁.onBackdoor q).1 = (s₂.onBackdoor q).1 ∧ R (s₁.onBackdoor q).2 (s₂.onBackdoor q).2)
    (hA : ∀ a sA, ProbOracleComp.QueriesSatisfy PNet (((A κ C).handle a).run sA))
    (hZ : ProbOracleComp.QueriesSatisfy (Sum.elim PIn (fun _ => True)) (Z κ z)) :
    let spec := execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR
    exec (fAuthGMW n cap₁).toProtocol A C
        (fun κ' z' => OracleComp.interpret
          (OracleComp.sumHandler (fun k => OracleComp.query (spec := probOracleSpec spec) (.inl k))
            (fun
              | .inl (i, x) => ProbOracleComp.query (spec := spec) (.inl (i, mapIn x))
              | .inr a => ProbOracleComp.query (spec := spec) (.inr a)))
          (Z κ' z')) κ z =
      exec (fAuthGMW n cap₂).toProtocol A C Z κ z := by
  intro spec
  have hinit (c : ℕ → ℕ) :=
    execMachine_ideal_init_of_pure (fAuthGMW n c) A κ C (sF := { cap := c κ }) rfl
  uc_norm [exec, Machine.run, Machine.link, hinit cap₁, hinit cap₂]
  refine bind_congr fun sA => ?_
  rw [← Machine.closeProgram_map, ← Machine.closeProgram_map]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  have hsum : OracleComp.sumHandler (fun k => OracleComp.query (spec := probOracleSpec spec)
      (.inl k)) ProbOracleComp.query = OracleComp.query := funext fun q => by cases q <;> rfl
  have hinter := Machine.runFrom_interpret_intertwine
    (execMachine (fAuthGMW n cap₁).toProtocol A κ C)
    (execMachine (fAuthGMW n cap₂).toProtocol A κ C)
    (fun | .inl (i, x) => ProbOracleComp.query (spec := spec) (.inl (i, mapIn x))
         | .inr a => ProbOracleComp.query (spec := spec) (.inr a))
    ProbOracleComp.query (Sum.elim PIn (fun _ => True))
    (fun st₁ st₂ => st₁.1 = st₂.1 ∧ R st₁.2 st₂.2) (Z κ z) hZ
    (sA, { cap := cap₁ κ }) (sA, { cap := cap₂ κ }) ⟨rfl, hR₀⟩
    (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl)
    fun q st₁ st₂ k₁ k₂ hq ⟨hAeq, hrel⟩ hk => by
      rcases q with ⟨i, x⟩ | a
      · rw [Machine.runFrom_query, Machine.runFrom_query]
        by_cases hi : i ∈ C
        · uc_norm [execMachine_handle_inl_of_mem _ A κ C hi, StateT.run]
          exact hk none _ _ ⟨hAeq, hrel⟩
        · obtain ⟨hr, hs'⟩ := hIn i x hi hq hrel
          uc_norm [execMachine_ideal_handle_inl_of_pure (fAuthGMW n cap₁) A κ C hi _ st₁
              (r := (st₁.2.onInput i (mapIn x)).1) (s' := (st₁.2.onInput i (mapIn x)).2) rfl,
            execMachine_ideal_handle_inl_of_pure (fAuthGMW n cap₂) A κ C hi _ st₂
              (r := (st₂.2.onInput i x).1) (s' := (st₂.2.onInput i x).2) rfl, hAeq, hr]
          exact hk _ (st₂.1, _) (st₂.1, _) ⟨rfl, hs'⟩
      · rw [Machine.runFrom_query, Machine.runFrom_query, execMachine_handle_inr,
          execMachine_handle_inr]
        uc_norm [hAeq, map_eq_pure_bind]
        exact corruptRouter_ideal_runFrom_intertwine_of_pure (fAuthGMW n cap₁) (fAuthGMW n cap₂)
          κ C (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ => False) PNet R (fun _ _ _ _ _ h => h.elim) hCor hBack
          (liftNet (((A κ C).handle a).run st₂.1)) (queriesSatisfy_liftNet (hA a st₂.1))
          st₁.2 st₂.2 hrel _ _ fun ⟨r, sA'⟩ s₁' s₂' hr => hk r (sA', s₁') (sA', s₂') ⟨rfl, hr⟩
  rwa [hsum, OracleComp.interpret_query_eq_self] at hinter

/-- Wire-ID bound predicate on `AuthGMWInput n`: every referenced wire and gate dependency is
strictly below `c`. -/
@[expose] def AuthGMWInput.wiresLt {n : ℕ} (c : ℕ) : AuthGMWInput n → Prop
  | .commitInput w _ _ => w < c
  | .gate w op => w < c ∧ op.inBounds c = true
  | .openTo w _ => w < c
  | .queryWire w => w < c
  | .queryOpen w => w < c

/-- Wire-ID bound predicate on `AuthGMWBackQ n`: every referenced wire and gate dependency is
strictly below `c`. -/
@[expose] def AuthGMWBackQ.wiresLt {n : ℕ} (c : ℕ) : AuthGMWBackQ n → Prop
  | .queryWire w op => w < c ∧ op.inBounds c = true
  | .queryOpen w _ => w < c
  | .deliverWire w op => w < c ∧ op.inBounds c = true
  | .deliverOpen w _ => w < c
  | .abort => True

/-- Wire-ID bound predicate on routed network queries `RoutedNetQ n (AuthGMWInput n)
(AuthGMWBackQ n)`. -/
@[expose] def AuthGMWNetWireBound {n : ℕ} (c : ℕ) :
    RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n) → Prop
  | .inl (_, x) => x.wiresLt c
  | .inr q => q.wiresLt c

/-- Admission predicate on `UCTest` for dummy-adversary capacity monotonicity: every party and
backdoor query in `test.env κ test.aux` keeps all wire IDs below `c`. -/
@[expose] def AuthGMWWithinCap {n : ℕ} (c : ℕ)
    (test : UCTest n (AuthGMWInput n) AuthGMWOutput
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n))) (κ : ℕ) : Prop :=
  ProbOracleComp.QueriesSatisfy
    (Sum.elim (fun p => AuthGMWInput.wiresLt c p.2) (AuthGMWNetWireBound c))
    (test.env κ test.aux)

private def AuthGMWCapRel {n : ℕ} (c₁ c₂ : ℕ) (s₁ s₂ : AuthGMWState n) : Prop :=
  s₁.cap = c₁ ∧ s₂.cap = c₂ ∧ s₁.wires = s₂.wires ∧ s₁.inputVal = s₂.inputVal ∧
    s₁.wireCmd = s₂.wireCmd ∧ s₁.openVote = s₂.openVote ∧ s₁.opened = s₂.opened ∧
    s₁.aborted = s₂.aborted

private theorem AuthGMWCapRel.onInput {n : ℕ} {c₁ c₂ : ℕ} (hle : c₁ ≤ c₂)
    (i : Fin n) {x : AuthGMWInput n} (hx : x.wiresLt c₁)
    {s₁ s₂ : AuthGMWState n} (hrel : AuthGMWCapRel c₁ c₂ s₁ s₂) :
    (s₁.onInput i x).1 = (s₂.onInput i x).1 ∧
      AuthGMWCapRel c₁ c₂ (s₁.onInput i x).2 (s₂.onInput i x).2 := by
  rcases s₁ with ⟨k₁, ws, iv, wc, ov, opd, ab⟩
  rcases s₂ with ⟨k₂, ws', iv', wc', ov', opd', ab'⟩
  dsimp only [AuthGMWCapRel] at hrel
  rcases hrel with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases x with
  | gate w op =>
    obtain ⟨hw1, hop1⟩ := hx
    have hop2 : op.inBounds k₂ = true := by
      cases op <;> simp only [AuthGMWGateOp.inBounds, decide_eq_true_eq] at hop1 ⊢ <;> omega
    simp only [AuthGMWState.onInput, hw1, Nat.lt_of_lt_of_le hw1 hle, hop1, hop2, true_and]
    split_ifs <;> simp [AuthGMWCapRel]
  | commitInput w _ _ | openTo w _ | queryWire w | queryOpen w =>
    dsimp only [AuthGMWInput.wiresLt] at hx
    simp only [AuthGMWState.onInput, hx, Nat.lt_of_lt_of_le hx hle, true_and]
    split_ifs <;> simp [AuthGMWCapRel]

private theorem AuthGMWCapRel.onBackdoor {n : ℕ} {c₁ c₂ : ℕ} (hle : c₁ ≤ c₂)
    {q : AuthGMWBackQ n} (hq : q.wiresLt c₁)
    {s₁ s₂ : AuthGMWState n} (hrel : AuthGMWCapRel c₁ c₂ s₁ s₂) :
    (s₁.onBackdoor q).1 = (s₂.onBackdoor q).1 ∧
      AuthGMWCapRel c₁ c₂ (s₁.onBackdoor q).2 (s₂.onBackdoor q).2 := by
  rcases s₁ with ⟨k₁, ws, iv, wc, ov, opd, ab⟩
  rcases s₂ with ⟨k₂, ws', iv', wc', ov', opd', ab'⟩
  dsimp only [AuthGMWCapRel] at hrel
  rcases hrel with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hop (op : AuthGMWWireOp n) (h : op.inBounds k₁ = true) : op.inBounds k₂ = true :=
    (op.inBounds_iff_deps k₂).mpr fun u hu =>
      Nat.lt_of_lt_of_le ((op.inBounds_iff_deps k₁).mp h u hu) hle
  cases q with
  | queryWire w op =>
    simp [AuthGMWState.onBackdoor, AuthGMWCapRel, hq.1, Nat.lt_of_lt_of_le hq.1 hle, hq.2,
      hop op hq.2]
  | queryOpen w r =>
    dsimp only [AuthGMWBackQ.wiresLt] at hq
    simp [AuthGMWState.onBackdoor, AuthGMWCapRel, hq, Nat.lt_of_lt_of_le hq hle]
  | deliverWire w op =>
    have hev : AuthGMWState.evalWireOp ⟨k₁, ws, iv, wc, ov, opd, ab⟩ w op =
        AuthGMWState.evalWireOp ⟨k₂, ws, iv, wc, ov, opd, ab⟩ w op := by
      rcases op with _ | (_ | _ | _ | _) <;> rfl
    simp only [AuthGMWState.onBackdoor, hq.1, Nat.lt_of_lt_of_le hq.1 hle, hq.2, hop op hq.2,
      true_and, hev]
    split_ifs
    · cases AuthGMWState.evalWireOp ⟨k₂, ws, iv, wc, ov, opd, ab⟩ w op <;> simp [AuthGMWCapRel]
    · simp [AuthGMWCapRel]
  | deliverOpen w r =>
    dsimp only [AuthGMWBackQ.wiresLt] at hq
    simp only [AuthGMWState.onBackdoor, hq, Nat.lt_of_lt_of_le hq hle, true_and]
    split_ifs <;> simp [AuthGMWCapRel]
  | abort => simp [AuthGMWState.onBackdoor, AuthGMWCapRel]

/-- **Capacity monotonicity of `fAuthGMW`:** whenever `cap₁ κ ≤ cap₂ κ`, any adversary/environment
pair whose syntactic queries reference only wires below `cap₁ κ` induces identical execution
distributions under `fAuthGMW n cap₁` and `fAuthGMW n cap₂`. -/
theorem exec_fAuthGMW_eq_of_cap_le {n : ℕ} {AdvQ AdvR : Type} (cap₁ cap₂ : ℕ → ℕ)
    (hle : ∀ κ, cap₁ κ ≤ cap₂ κ)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (hA : ∀ κ C a s, ProbOracleComp.QueriesSatisfy (AuthGMWNetWireBound (cap₁ κ))
      (((A κ C).handle a).run s))
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)
    (hZ : ∀ κ z, ProbOracleComp.QueriesSatisfy
      (Sum.elim (fun p => p.2.wiresLt (cap₁ κ)) (fun _ => True)) (Z κ z))
    (κ : ℕ) (z : List Bool) :
    exec (fAuthGMW n cap₁).toProtocol A C Z κ z =
      exec (fAuthGMW n cap₂).toProtocol A C Z κ z := by
  have h := exec_fAuthGMW_intertwine cap₁ cap₂ _root_.id (fun p => p.2.wiresLt (cap₁ κ))
    (AuthGMWNetWireBound (cap₁ κ)) (AuthGMWCapRel (cap₁ κ) (cap₂ κ)) A C Z κ z
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun i _ _ _ _ hx hr => hr.onInput (hle κ) i hx)
    (fun i _ _ _ _ hx hr => hr.onInput (hle κ) i hx)
    (fun _ _ _ hq hr => hr.onBackdoor (hle κ) hq) (hA κ C) (hZ κ z)
  have hid : OracleComp.sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)) (.inl k))
      (fun
        | .inl (i, x) => ProbOracleComp.query
            (spec := execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR) (.inl (i, _root_.id x))
        | .inr a => ProbOracleComp.query
            (spec := execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR) (.inr a)) =
      OracleComp.query := funext fun q => by rcases q with _ | (⟨_, _⟩ | _) <;> rfl
  simpa only [hid, OracleComp.interpret_query_eq_self] using h

/-- **Dummy-adversary capacity monotonicity of `fAuthGMW`:** whenever `cap₁ κ ≤ cap₂ κ`, any
environment whose queries stay strictly below `cap₁ κ` induces identical distributions under
`fAuthGMW n cap₁` and `fAuthGMW n cap₂`. -/
theorem exec_fAuthGMW_dummy_eq_of_cap_le {n : ℕ} (cap₁ cap₂ : ℕ → ℕ) (hle : ∀ κ, cap₁ κ ≤ cap₂ κ)
    (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n)))
    (κ : ℕ) (z : List Bool)
    (hZ : ProbOracleComp.QueriesSatisfy
      (Sum.elim (fun p => AuthGMWInput.wiresLt (cap₁ κ) p.2) (AuthGMWNetWireBound (cap₁ κ)))
      (Z κ z)) :
    exec (fAuthGMW n cap₁).toProtocol (dummyAdversary n _ _) C Z κ z =
      exec (fAuthGMW n cap₂).toProtocol (dummyAdversary n _ _) C Z κ z :=
  exec_ideal_dummy_eq_of_pure_rel (fAuthGMW n cap₁) (fAuthGMW n cap₂) C Z κ z
    ⟨rfl, rfl⟩ ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (AuthGMWCapRel (cap₁ κ) (cap₂ κ))
    (Sum.elim (fun p => AuthGMWInput.wiresLt (cap₁ κ) p.2) (AuthGMWNetWireBound (cap₁ κ)))
    (AuthGMWInput.wiresLt (cap₁ κ))
    (fun _ _ hx => hx.elim id id)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun i _ _ _ hr hx => hr.onInput (hle κ) i hx)
    (fun _ _ _ hq hr => hr.onBackdoor (hle κ) hq) hZ

/-- **Concrete `0`-error capacity monotonicity (`Game.IndistinguishableWithin`, dummy adversary):**
when `∀ κ, cap₁ κ ≤ cap₂ κ`, every test admitted by `AuthGMWWithinCap (cap₁ κ)` induces
advantage `0` between `fAuthGMW n cap₁` and `fAuthGMW n cap₂`. -/
theorem fAuthGMW_cap_indistinguishableWithin {n : ℕ} {Resource : Type*}
    (cap₁ cap₂ : ℕ → ℕ) (hle : ∀ κ, cap₁ κ ≤ cap₂ κ)
    (Within : ℕ → Resource → UCTest n (AuthGMWInput n) AuthGMWOutput
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n)) → Prop) :
    Game.IndistinguishableWithin
      (ucDummyGame (fAuthGMW n cap₁).toProtocol)
      (ucDummyGame (fAuthGMW n cap₂).toProtocol)
      (fun κ r test => Within κ r test ∧ AuthGMWWithinCap (cap₁ κ) test κ)
      (fun _ _ => 0) :=
  Game.indistinguishableWithin_zero_of_eq fun κ _ test ⟨_, hcap⟩ =>
    congrArg ProbComp.eval
      (exec_fAuthGMW_dummy_eq_of_cap_le cap₁ cap₂ hle test.corrupted test.env κ test.aux hcap)

/-- **Concrete `0`-error capacity monotonicity (`RuntimeBudget`):** restricts
`authGMWRuntimeProfile` to environments whose queries stay strictly below `cap₁ κ`, giving a
`0`-error identity-cost `ConcreteWitness` between `fAuthGMW n cap₁` and `fAuthGMW n cap₂`. -/
theorem fAuthGMW_cap_runtime_concreteWitness (n : ℕ) [NeZero n] (cap₁ cap₂ : ℕ → ℕ)
    (hle : ∀ κ, cap₁ κ ≤ cap₂ κ) :
    let prof := authGMWRuntimeProfile n
      ((Computational.Profile.all (authGMWIdealNetPort n)).andTester
        (fun _ _ Z => ∀ κ z, ProbOracleComp.QueriesSatisfy
          (Sum.elim (fun p => AuthGMWInput.wiresLt (cap₁ κ) p.2) (AuthGMWNetWireBound (cap₁ κ)))
          (Z κ z)))
    Computational.ConcreteWitness prof prof (fAuthGMW n cap₁).toProtocol
      (fAuthGMW n cap₂).toProtocol (dummyAdversary n _ _) (dummyAdversary n _ _)
      (fun _ b => b) (fun _ _ => 0) := by
  refine ⟨⟨Adversary.isPPT_dummyAdversary n (authGMWIdealNetPort n), trivial⟩,
    fun _ _ _ _ _ h => h, fun κ _ C Z draw h => ?_⟩
  have hs : Computational.sampled
      (exec (fAuthGMW n cap₁).toProtocol (dummyAdversary n _ _) C Z) draw κ =
      Computational.sampled
        (exec (fAuthGMW n cap₂).toProtocol (dummyAdversary n _ _) C Z) draw κ := by
    unfold Computational.sampled
    congr 1
    funext z
    rw [exec_fAuthGMW_dummy_eq_of_cap_le cap₁ cap₂ hle C Z κ z (h.1.2 κ z)]
  rw [hs, Game.advantage_self]

end Monotonicity

/-! ### 3. Reachable-state invariants, consensus soundness, and pre-opening privacy -/

section Security

/-- Reachable-state consistency invariant of `fAuthGMW n cap`: preserves `capVal`, tracks
`wireCmd = none → inputVal = none`, keeps all recorded commands within `capVal`, and certifies that
every defined wire has unanimous matching commands and consistent `evalWireOp`, and every opened
entry has a defined wire and unanimous `openVote`. -/
structure AuthGMWExecInv (n : ℕ) (capVal : ℕ) (s : AuthGMWState n) : Prop where
  cap_eq : s.cap = capVal
  cmd_none_input : ∀ w j, s.wireCmd w j = none → s.inputVal w j = none
  cmd_inBounds : ∀ w j op, s.wireCmd w j = some op → w < capVal ∧ op.inBounds capVal = true
  wires_spec : ∀ w b, s.wires w = some b →
    w < capVal ∧ ∃ op, op.inBounds capVal = true ∧
      (∀ j : Fin n, s.wireCmd w j = some op) ∧ s.evalWireOp w op = some b
  opened_spec : ∀ w r, s.opened w r = true →
    w < capVal ∧ (s.wires w).isSome = true ∧ ∀ j : Fin n, s.openVote w r j = true

private theorem evalWireOp_mono {n : ℕ} {s s' : AuthGMWState n} (hle : s.Le s')
    {w : ℕ} {op : AuthGMWWireOp n} {b : Bool} (hev : s.evalWireOp w op = some b) :
    s'.evalWireOp w op = some b := by
  rcases op with owner | (_ | w₁ | ⟨w₁, w₂⟩ | ⟨w₁, w₂⟩)
  · exact hle.inputVal_mono w owner b hev
  · exact hev
  · cases h₁ : s.wires w₁ <;> simp [AuthGMWState.evalWireOp, h₁] at hev
    simpa [AuthGMWState.evalWireOp, hle.wires_mono _ _ h₁] using hev
  · cases h₁ : s.wires w₁ <;> cases h₂ : s.wires w₂ <;>
      simp [AuthGMWState.evalWireOp, h₁, h₂] at hev
    simpa [AuthGMWState.evalWireOp, hle.wires_mono _ _ h₁, hle.wires_mono _ _ h₂] using hev
  · cases h₁ : s.wires w₁ <;> cases h₂ : s.wires w₂ <;>
      simp [AuthGMWState.evalWireOp, h₁, h₂] at hev
    simpa [AuthGMWState.evalWireOp, hle.wires_mono _ _ h₁, hle.wires_mono _ _ h₂] using hev

private theorem AuthGMWExecInv.init {n : ℕ} (capVal : ℕ) :
    AuthGMWExecInv n capVal { cap := capVal } :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ h => (by cases h)⟩

private theorem AuthGMWExecInv.onInput {n capVal : ℕ} (i : Fin n) (x : AuthGMWInput n)
    {s : AuthGMWState n} (hinv : AuthGMWExecInv n capVal s) :
    AuthGMWExecInv n capVal (s.onInput i x).2 := by
  have hle := AuthGMWState.le_onInput i x hinv.cmd_none_input
  obtain ⟨hc, hw, ho, _, _, _, _, hin, _⟩ := AuthGMWState.onInput_frame i x s
  refine ⟨hc.trans hinv.cap_eq, (hin hinv.cmd_none_input).2, fun w j op hop => ?_,
    fun w b hwb => ?_, fun w r hor => ?_⟩
  · cases x with
    | commitInput w' _ _ | gate w' _ =>
      dsimp only [AuthGMWState.onInput] at hop
      split at hop
      · rename_i hcond
        dsimp only at hop
        split_ifs at hop with hwi
        · cases hop
          first | exact ⟨hinv.cap_eq ▸ hwi.1 ▸ hcond.1, rfl⟩
                | exact ⟨hinv.cap_eq ▸ hwi.1 ▸ hcond.1, hinv.cap_eq ▸ hcond.2.1⟩
        · exact hinv.cmd_inBounds w j op hop
      · exact hinv.cmd_inBounds w j op hop
    | openTo _ _ | queryWire _ | queryOpen _ =>
      dsimp only [AuthGMWState.onInput] at hop
      split_ifs at hop <;> exact hinv.cmd_inBounds w j op hop
  · obtain ⟨hwc, op, hopb, hall, hev⟩ := hinv.wires_spec w b (hw ▸ hwb)
    exact ⟨hwc, op, hopb, fun j => hle.wireCmd_mono w j op (hall j), evalWireOp_mono hle hev⟩
  · obtain ⟨hwc, hws, hov⟩ := hinv.opened_spec w r (ho ▸ hor)
    exact ⟨hwc, hw ▸ hws, fun j => hle.openVote_mono w r j (hov j)⟩

private theorem AuthGMWExecInv.onBackdoor {n capVal : ℕ} (q : AuthGMWBackQ n)
    {s : AuthGMWState n} (hinv : AuthGMWExecInv n capVal s) :
    AuthGMWExecInv n capVal (s.onBackdoor q).2 := by
  have hle := AuthGMWState.le_onBackdoor q s
  cases q with
  | queryWire _ _ | queryOpen _ _ =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs <;> exact hinv
  | abort => exact { hinv with }
  | deliverWire w' op' =>
    dsimp only [AuthGMWState.onBackdoor] at hle ⊢
    split_ifs at hle ⊢ with hcond
    · cases hev : s.evalWireOp w' op' with
      | none => exact hinv
      | some v =>
        rw [hev] at hle
        obtain ⟨hwlt, hopb, _, _, hall⟩ := hcond
        refine { hinv with wires_spec := fun w b hwb => ?_, opened_spec := fun w r hor => ?_ }
        · dsimp only at hwb
          split_ifs at hwb with hww
          · subst hww
            cases hwb
            exact ⟨hinv.cap_eq ▸ hwlt, op', hinv.cap_eq ▸ hopb, hall, evalWireOp_mono hle hev⟩
          · obtain ⟨hwc, op, hb, ha, he⟩ := hinv.wires_spec w b hwb
            exact ⟨hwc, op, hb, ha, evalWireOp_mono hle he⟩
        · obtain ⟨hwc, hws, hov⟩ := hinv.opened_spec w r hor
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hws
          exact ⟨hwc, Option.isSome_iff_exists.mpr ⟨b, hle.wires_mono w b hb⟩, hov⟩
    · exact hinv
  | deliverOpen w' r' =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs with hcond
    · refine { hinv with opened_spec := fun w r hor => ?_ }
      dsimp only at hor
      split_ifs at hor with hwr
      · obtain ⟨rfl, rfl⟩ := hwr
        exact ⟨hinv.cap_eq ▸ hcond.1, hcond.2.2.1, hcond.2.2.2⟩
      · exact hinv.opened_spec w r hor
    · exact hinv

/-- **Execution state invariant of `fAuthGMW`:** every state reachable along any execution preserves
`AuthGMWExecInv n (cap κ)`. -/
theorem execMachine_fAuthGMW_inv {n : ℕ} {AdvQ AdvR α : Type} (cap : ℕ → ℕ)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR) α)
    {st₀ : (execMachine (fAuthGMW n cap).toProtocol A κ C).State}
    (hst₀ : st₀ ∈ (execMachine (fAuthGMW n cap).toProtocol A κ C).init.eval.support)
    {a : α} {st₁ : (execMachine (fAuthGMW n cap).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fAuthGMW n cap).toProtocol A κ C).runFrom prog st₀)).support) :
    AuthGMWExecInv n (cap κ) st₁.2 :=
  execMachine_ideal_inv_of_pure (fAuthGMW n cap) A κ C
    (fun _ _ _ => rfl) (fun _ _ => rfl) (AuthGMWExecInv n (cap κ))
    (fun i x _ hs => hs.onInput i x) (fun q _ hs => hs.onBackdoor q) prog
    (mem_support_execMachine_ideal_init_of_pure rfl hst₀ ▸ AuthGMWExecInv.init (cap κ)) hx

/-- Passive consensus/integrity monitor state for `fAuthGMW`: forwards every `AuthGMWState` step
verbatim while recording if any `queryOpen w` output contradicts unanimous agreement or if any
wire definition violates `w < cap`, unanimous `wireCmd`, or `evalWireOp`. -/
structure AuthGMWMonitorState (n : ℕ) : Type where
  /-- Underlying `fAuthGMW` state. -/
  gmw : AuthGMWState n
  /-- Raised if any observed output or wire definition violates consensus/bounds. -/
  consensusBroken : Bool := false

/-- Monitored `fAuthGMW` party step matching `AuthGMWState.onInput` verbatim on `(out, gmw')`. -/
@[expose] noncomputable def AuthGMWMonitorState.input {n : ℕ} (i : Fin n) (x : AuthGMWInput n)
    (s : AuthGMWMonitorState n) : Option AuthGMWOutput × AuthGMWMonitorState n :=
  let step := s.gmw.onInput i x
  let broken' := s.consensusBroken ||
    match x, step.1 with
    | .queryOpen w, some (.opened b) =>
      letI := Classical.propDecidable
      !(decide (w < step.2.cap ∧ step.2.wires w = some b ∧
          ∀ j : Fin n, step.2.openVote w i j = true) &&
        decide (w < step.2.cap ∧ ∃ op : AuthGMWWireOp n, op.inBounds step.2.cap = true ∧
          (∀ j : Fin n, step.2.wireCmd w j = some op) ∧ step.2.evalWireOp w op = some b))
    | _, _ => false
  (step.1, { gmw := step.2, consensusBroken := broken' })

/-- Monitored `fAuthGMW` backdoor step matching `AuthGMWState.onBackdoor` verbatim on
`(r, gmw')`. -/
@[expose] noncomputable def AuthGMWMonitorState.backdoor {n : ℕ} (q : AuthGMWBackQ n)
    (s : AuthGMWMonitorState n) : AuthGMWBackR n × AuthGMWMonitorState n :=
  let step := s.gmw.onBackdoor q
  let broken' := s.consensusBroken ||
    match q with
    | .deliverWire w _ =>
      match step.2.wires w with
      | some b =>
        letI := Classical.propDecidable
        !decide (w < step.2.cap ∧ ∃ op : AuthGMWWireOp n, op.inBounds step.2.cap = true ∧
          (∀ j : Fin n, step.2.wireCmd w j = some op) ∧ step.2.evalWireOp w op = some b)
      | none => false
    | _ => false
  (step.1, { gmw := step.2, consensusBroken := broken' })

/-- Passive invariant-monitored `fAuthGMW` ideal functionality. -/
@[expose] noncomputable def fAuthGMWMonitor (n : ℕ) (cap : ℕ → ℕ) :
    IdealFunctionality n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n) where
  State := AuthGMWMonitorState n
  init κ _ := pure { gmw := { cap := cap κ } }
  onInput i x s := pure (AuthGMWMonitorState.input i x s)
  onBackdoor q s := pure (AuthGMWMonitorState.backdoor q s)

/-- `fAuthGMWMonitor n cap` induces the exact same `exec` program as `fAuthGMW n cap` for every
adversary `A`, corruption set `C`, environment `Z`, security parameter `κ`, and `z`. -/
theorem exec_fAuthGMWMonitor_eq {n : ℕ} {AdvQ AdvR : Type} (cap : ℕ → ℕ)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fAuthGMWMonitor n cap).toProtocol A C Z κ z =
      exec (fAuthGMW n cap).toProtocol A C Z κ z := by
  refine exec_eq_of_protocol_map_state _ _ A C Z κ z AuthGMWMonitorState.gmw
    (by simp [IdealFunctionality.toProtocol, fAuthGMW, fAuthGMWMonitor]) fun q s => ?_
  rcases q with ⟨i, x⟩ | bq <;>
    simp [IdealFunctionality.toProtocol, fAuthGMW, fAuthGMWMonitor, StateT.run,
      AuthGMWMonitorState.input, AuthGMWMonitorState.backdoor]

/-- Concrete UC consensus soundness game for `AuthGMWMonitor`-typed ideal functionalities. -/
@[expose] noncomputable def authGMWConsensusGame {n : ℕ} {AdvQ AdvR : Type}
    (F : IdealFunctionality n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n))
    (extractBroken : F.State → Bool)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR) (κ : ℕ) : Game :=
  ((ProbComp.eval (execMachine F.toProtocol A κ C).init).bind fun st₀ =>
    (Machine.closeEval ((execMachine F.toProtocol A κ C).runFrom (Z κ z) st₀)).map
      fun (_, (_, s)) => extractBroken s)

/-- `authGMWConsensusGame` against `fAuthGMWMonitor n cap` outputs `false` almost surely for
every adversary `A`, corruption set `C`, `z`, `Z`, and `κ`. -/
theorem authGMWConsensusGame_eq_pure_false {n : ℕ} {AdvQ AdvR : Type} (cap : ℕ → ℕ)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR) (κ : ℕ) :
    authGMWConsensusGame (fAuthGMWMonitor n cap) AuthGMWMonitorState.consensusBroken A C z Z κ =
      PMF.pure false := by
  refine execMachine_ideal_obs_eq_pure_false_of_inv (fAuthGMWMonitor n cap) A κ C (Z κ z)
    AuthGMWMonitorState.consensusBroken (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun a => AuthGMWExecInv n (cap κ) a.gmw ∧ a.consensusBroken = false)
    (fun _ hst₀ => mem_support_execMachine_ideal_init_of_pure rfl hst₀ ▸
      ⟨AuthGMWExecInv.init (cap κ), rfl⟩)
    (fun i x s₀ ⟨hi, hb⟩ => ⟨hi.onInput i x, ?_⟩)
    (fun q₀ s₀ ⟨hi, hb⟩ => ⟨hi.onBackdoor q₀, ?_⟩)
    (fun _ h => h.2)
  · dsimp only [AuthGMWMonitorState.input]
    rw [hb, Bool.false_or]
    cases x with
    | queryOpen w =>
      by_cases hcond : w < s₀.gmw.cap ∧ s₀.gmw.opened w i = true
      · rw [show s₀.gmw.onInput i (.queryOpen w) = ((s₀.gmw.wires w).map .opened, s₀.gmw) from by
          simp [AuthGMWState.onInput, hcond]]
        cases hw : s₀.gmw.wires w with
        | none => simp
        | some b =>
          obtain ⟨_, op, hopb, hall, hev⟩ := hi.wires_spec w b hw
          obtain ⟨_, _, hov⟩ := hi.opened_spec w i hcond.2
          simp only [Option.map_some, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hcond.1, hw, hov⟩, hcond.1, op, hi.cap_eq ▸ hopb, hall, hev⟩
      · simp only [AuthGMWState.onInput, hcond, ↓reduceIte]
        split_ifs <;> rfl
    | commitInput _ _ _ | gate _ _ | openTo _ _ | queryWire _ => rfl
  · have hi' := hi.onBackdoor q₀
    dsimp only [AuthGMWMonitorState.backdoor]
    rw [hb, Bool.false_or]
    cases q₀ with
    | deliverWire w op =>
      dsimp only
      cases hw : (s₀.gmw.onBackdoor (.deliverWire w op)).2.wires w with
      | none => rfl
      | some b =>
        obtain ⟨hwc, op', hopb, hall, hev⟩ := hi'.wires_spec w b hw
        simp only [Bool.not_eq_false', decide_eq_true_eq]
        exact ⟨hi'.cap_eq ▸ hwc, op', hi'.cap_eq ▸ hopb, hall, hev⟩
    | queryWire _ _ | queryOpen _ _ | deliverOpen _ _ | abort => rfl

/-- **Unconditional `0`-error consensus & opening soundness of `fAuthGMW`:** over arbitrary `A`,
`C`, `z`, `{Resource}`, and `Within`, `fAuthGMWMonitor` (execution-identical to `fAuthGMW`) never
raises `consensusBroken`. -/
theorem fAuthGMW_consensus_succWithin {n : ℕ} {AdvQ AdvR : Type} {Resource : Type*}
    (cap : ℕ → ℕ)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Within : ℕ → Resource → Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR → Prop) :
    Game.SuccWithin
      (authGMWConsensusGame (fAuthGMWMonitor n cap) AuthGMWMonitorState.consensusBroken A C z)
      Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun κ _ Z _ =>
    authGMWConsensusGame_eq_pure_false cap A C z Z κ

/-- Environment wrapper rewriting party `.commitInput w owner b` inputs via `f w owner b` while
leaving all other party and adversary queries untouched. -/
@[expose] def mapAuthGMWInputEnv {n : ℕ} {AdvQ AdvR : Type} (f : ℕ → Fin n → Bool → Bool)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR) :
    Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR := fun κ z =>
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)) (.inl k))
      fun
        | .inl (i, .commitInput w owner b) =>
          ProbOracleComp.query
            (spec := execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)
            (.inl (i, .commitInput w owner (f w owner b)))
        | q =>
          ProbOracleComp.query
            (spec := execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR) q)
    (Z κ z)

/-- Syntactic guard asserting an environment program never votes `.openTo` on party `i₀`. -/
@[expose] def AuthGMWNoOpenVote {n : ℕ} {AdvQ AdvR α : Type} (i₀ : Fin n)
    (prog : ProbOracleComp (execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR) α) : Prop :=
  ProbOracleComp.QueriesSatisfy
    (Sum.elim (fun p => match p.2 with | .openTo _ _ => p.1 ≠ i₀ | _ => True) (fun _ => True))
    prog

private def authGMWMapInput {n : ℕ} (f : ℕ → Fin n → Bool → Bool) :
    AuthGMWInput n → AuthGMWInput n
  | .commitInput w owner b => .commitInput w owner (f w owner b)
  | y => y

private def AuthGMWBitBlindRel {n : ℕ} (i₀ : Fin n) (s₀ s₁ : AuthGMWState n) : Prop :=
  s₀.cap = s₁.cap ∧ s₀.wireCmd = s₁.wireCmd ∧ s₀.aborted = s₁.aborted ∧
    s₀.openVote = s₁.openVote ∧ s₀.opened = (fun _ _ => false) ∧ s₁.opened = (fun _ _ => false) ∧
    (∀ w r, s₀.openVote w r i₀ = false) ∧
    (∀ w, (s₀.wires w).isSome = (s₁.wires w).isSome) ∧
    (∀ w j, (s₀.inputVal w j).isSome = (s₁.inputVal w j).isSome)

private theorem AuthGMWBitBlindRel.onInput {n : ℕ} {i₀ : Fin n}
    (i : Fin n) (f : ℕ → Fin n → Bool → Bool) (x : AuthGMWInput n)
    (hx : match x with | .openTo _ _ => i ≠ i₀ | _ => True)
    {s₀ s₁ : AuthGMWState n} (hrel : AuthGMWBitBlindRel i₀ s₀ s₁) :
    (s₀.onInput i (authGMWMapInput f x)).1 = (s₁.onInput i x).1 ∧
      AuthGMWBitBlindRel i₀ (s₀.onInput i (authGMWMapInput f x)).2 (s₁.onInput i x).2 := by
  rcases s₀ with ⟨c, w₀, iv₀, wc, ov, o₀, ab⟩
  rcases s₁ with ⟨_, w₁, iv₁, _, _, o₁, _⟩
  dsimp only [AuthGMWBitBlindRel] at hrel
  rcases hrel with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hnv, hw, hin⟩
  have hsame : AuthGMWBitBlindRel i₀ ⟨c, w₀, iv₀, wc, ov, fun _ _ => false, ab⟩
      ⟨c, w₁, iv₁, wc, ov, fun _ _ => false, ab⟩ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, hnv, hw, hin⟩
  cases x with
  | commitInput w owner b =>
    dsimp only [authGMWMapInput, AuthGMWState.onInput]
    split_ifs <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnv, hw, fun w' j => ?_⟩
    · dsimp only
      split_ifs <;> simp [hin w' j]
    · exact hin w' j
    · exact hin w' j
  | gate _ _ =>
    dsimp only [authGMWMapInput, AuthGMWState.onInput]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnv, hw, hin⟩
  | openTo w r =>
    dsimp only [authGMWMapInput, AuthGMWState.onInput]
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun w' r' => by simp [Ne.symm hx, hnv], hw, hin⟩
    · exact ⟨rfl, hsame⟩
  | queryWire w =>
    simp only [authGMWMapInput, AuthGMWState.onInput, hw w]
    split_ifs <;> exact ⟨rfl, hsame⟩
  | queryOpen w =>
    simp only [authGMWMapInput, AuthGMWState.onInput, Bool.false_eq_true, and_false, ↓reduceIte]
    split_ifs <;> exact ⟨rfl, hsame⟩

private theorem AuthGMWBitBlindRel.onBackdoor {n : ℕ} {i₀ : Fin n} (q : AuthGMWBackQ n)
    {s₀ s₁ : AuthGMWState n} (hrel : AuthGMWBitBlindRel i₀ s₀ s₁) :
    (s₀.onBackdoor q).1 = (s₁.onBackdoor q).1 ∧
      AuthGMWBitBlindRel i₀ (s₀.onBackdoor q).2 (s₁.onBackdoor q).2 := by
  rcases s₀ with ⟨c, w₀, iv₀, wc, ov, o₀, ab⟩
  rcases s₁ with ⟨_, w₁, iv₁, _, _, o₁, _⟩
  dsimp only [AuthGMWBitBlindRel] at hrel
  rcases hrel with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hnv, hw, hin⟩
  have hsame : AuthGMWBitBlindRel i₀ ⟨c, w₀, iv₀, wc, ov, fun _ _ => false, ab⟩
      ⟨c, w₁, iv₁, wc, ov, fun _ _ => false, ab⟩ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, hnv, hw, hin⟩
  cases q with
  | queryWire w _ =>
    simp only [AuthGMWState.onBackdoor, hw w]
    split_ifs <;> exact ⟨rfl, hsame⟩
  | queryOpen _ _ =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs <;> exact ⟨rfl, hsame⟩
  | deliverWire w op =>
    have hev : (AuthGMWState.evalWireOp ⟨c, w₀, iv₀, wc, ov, fun _ _ => false, ab⟩ w op).isSome =
        (AuthGMWState.evalWireOp ⟨c, w₁, iv₁, wc, ov, fun _ _ => false, ab⟩ w op).isSome := by
      rw [Bool.eq_iff_iff, AuthGMWState.evalWireOp_isSome_iff_deps,
        AuthGMWState.evalWireOp_isSome_iff_deps]
      cases op <;> simp [hin, hw]
    have hwn : (w₀ w).isNone = (w₁ w).isNone := by
      cases h₀ : w₀ w <;> cases h₁ : w₁ w <;> first | rfl | simpa [h₀, h₁] using hw w
    simp only [AuthGMWState.onBackdoor, hwn]
    split_ifs
    · cases h₀ : AuthGMWState.evalWireOp ⟨c, w₀, iv₀, wc, ov, fun _ _ => false, ab⟩ w op <;>
        cases h₁ : AuthGMWState.evalWireOp ⟨c, w₁, iv₁, wc, ov, fun _ _ => false, ab⟩ w op <;>
        first | exact ⟨rfl, hsame⟩ | simp [h₀, h₁] at hev
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnv, fun w' => ?_, hin⟩
      dsimp only
      split_ifs <;> simp [hw w']
    · exact ⟨rfl, hsame⟩
  | deliverOpen w r =>
    simp only [AuthGMWState.onBackdoor, hw w]
    split_ifs with hcond
    · exact absurd (hcond.2.2.2 i₀) (by simp [hnv w r])
    · exact ⟨rfl, hsame⟩
  | abort => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnv, hw, hin⟩

/-- Whenever honest party `i₀ ∉ C` never votes `.openTo`, transforming all party `.commitInput`
bits via `f w owner b` yields the exact same UC execution program against `fAuthGMW n cap`. -/
theorem exec_fAuthGMW_mapInput_eq {n : ℕ} {AdvQ AdvR : Type} (i₀ : Fin n) (cap : ℕ → ℕ)
    (f : ℕ → Fin n → Bool → Bool)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (C : Finset (Fin n)) (hi₀ : i₀ ∉ C)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (hZ : AuthGMWNoOpenVote i₀ (Z κ z)) :
    exec (fAuthGMW n cap).toProtocol A C (mapAuthGMWInputEnv f Z) κ z =
      exec (fAuthGMW n cap).toProtocol A C Z κ z := by
  refine Eq.trans ?_ (exec_fAuthGMW_intertwine cap cap (authGMWMapInput f)
    (fun p => match p.2 with | .openTo _ _ => p.1 ≠ i₀ | _ => True) (fun _ => True)
    (AuthGMWBitBlindRel i₀) A C Z κ z
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    (fun i x _ _ _ hx hr => hr.onInput i f x hx)
    (fun i x _ _ hi _ hr => by
      have hid : authGMWMapInput (fun _ _ b => b) x = x := by cases x <;> rfl
      simpa only [hid] using hr.onInput i (fun _ _ b => b) x
        (by cases x <;> first | exact fun h => hi₀ (h ▸ hi) | trivial))
    (fun q _ _ _ hr => hr.onBackdoor q)
    (fun _ _ => ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _) hZ)
  congr 3 with κ' z'
  dsimp only [mapAuthGMWInputEnv]
  congr 1 with (_ | ⟨_, x⟩ | _)
  · rfl
  · cases x <;> rfl
  · rfl

/-- **Pre-opening `0`-error input privacy of `fAuthGMW`:** whenever honest party `i₀ ∉ C` never
submits `.openTo` under `Within`, rewriting all committed party input bits via `f w owner b` has
zero distinguishing advantage. -/
theorem fAuthGMW_preOpen_indistinguishableWithin {n : ℕ} {AdvQ AdvR : Type} {Resource : Type*}
    (i₀ : Fin n) (cap : ℕ → ℕ) (f : ℕ → Fin n → Bool → Bool)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (C : Finset (Fin n)) (hi₀ : i₀ ∉ C) (z : List Bool)
    (Within : ℕ → Resource → Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR → Prop)
    (hno : ∀ κ r Z, Within κ r Z → AuthGMWNoOpenVote i₀ (Z κ z)) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fAuthGMW n cap).toProtocol A C (mapAuthGMWInputEnv f Z) κ z).eval)
      (fun Z κ => (exec (fAuthGMW n cap).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) :=
  Game.indistinguishableWithin_zero_of_eq fun κ r Z hZ =>
    congrArg ProbComp.eval (exec_fAuthGMW_mapInput_eq i₀ cap f A C hi₀ Z κ z (hno κ r Z hZ))

/-! ### 4. Codec tightness and separation witnesses -/

/-- The `4`-bit party reply bound is tight for the chosen `authGMWPartyPort` codec: any truncation
to `k ≤ 3` bits identifies `some (.opened false)` and `some (.opened true)`, whereas `4` bits
distinguish them. (This is tightness of the nested-`Option` codec, not an inherent lower bound on
the `5`-value type `Option AuthGMWOutput`, which fits in `3` bits.) -/
theorem authGMWPartyPort_reply_sharp (n : ℕ) [NeZero n] :
    (∀ k ≤ 3,
      List.take k ((authGMWPartyPort n).reply (some (.opened false))) =
        List.take k ((authGMWPartyPort n).reply (some (.opened true)))) ∧
      ((authGMWPartyPort n).reply (some (.opened false))).length = 4 ∧
      (authGMWPartyPort n).reply (some (.opened false)) ≠
        (authGMWPartyPort n).reply (some (.opened true)) := by
  simp only [authGMWPartyPort, authGMWInputPort, WordPort.party, WordPort.ofDecoder,
    Decoder.mapEquiv, Decoder.map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    encSilentOption]
  refine ⟨fun k hk => ?_, by decide, by decide⟩
  interval_cases k <;> decide

/-- Single-wire `1`-party probe: party `0` commits `true` on wire `0`, asks `dummyAdversary` to
deliver wire `0`, votes `.openTo 0 0`, asks `dummyAdversary` to deliver the opening, and returns
whether `queryOpen 0` yields `some (.opened true)`. Used for both capacity separation and
pre-opening guard separation. -/
@[expose] def authGMWCapProbe :
    Environment 1 (AuthGMWInput 1) AuthGMWOutput
      (RoutedNetQ 1 (AuthGMWInput 1) (AuthGMWBackQ 1))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR 1)) := fun _ _ => do
  let _ ← queryParty (0 : Fin 1) (.commitInput 0 0 true)
  let _ ← queryAdv (Sum.inr (.deliverWire 0 (.input 0)))
  let _ ← queryParty (0 : Fin 1) (.openTo 0 0)
  let _ ← queryAdv (Sum.inr (.deliverOpen 0 0))
  let out ← queryParty (0 : Fin 1) (.queryOpen 0)
  return out == some (.opened true)

private theorem exec_fAuthGMW_capProbe_one :
    exec (fAuthGMW 1 (fun _ => 1)).toProtocol (dummyAdversary 1 _ _) ∅ authGMWCapProbe 0 [] =
      pure true := by
  rw [exec_dummyAdversary]
  uc_norm [authGMWCapProbe, Machine.run, Machine.link, corruptRouter,
    IdealFunctionality.toProtocol, fAuthGMW, AuthGMWState.onInput, AuthGMWState.onBackdoor,
    AuthGMWState.evalWireOp, AuthGMWWireOp.inBounds, StateT.run, queryParty, queryAdv]

/-- **Capacity-bound sharpness:** `authGMWCapProbe` outputs `true` with probability `0` against
`fAuthGMW 1 (fun _ => 0)` and `1` against `fAuthGMW 1 (fun _ => 1)`, giving exact distinguishing
advantage `1`. -/
theorem authGMWCapProbe_separates :
    Game.advantage
      (exec (fAuthGMW 1 (fun _ => 0)).toProtocol
        (dummyAdversary 1 _ _) ∅ authGMWCapProbe 0 []).eval
      (exec (fAuthGMW 1 (fun _ => 1)).toProtocol
        (dummyAdversary 1 _ _) ∅ authGMWCapProbe 0 []).eval = 1 := by
  have h0 : exec (fAuthGMW 1 (fun _ => 0)).toProtocol
      (dummyAdversary 1 _ _) ∅ authGMWCapProbe 0 [] = pure false := by
    rw [exec_dummyAdversary]
    uc_norm [authGMWCapProbe, Machine.run, Machine.link, corruptRouter,
      IdealFunctionality.toProtocol, fAuthGMW, AuthGMWState.onInput, AuthGMWState.onBackdoor,
      StateT.run, queryParty, queryAdv]
  rw [h0, exec_fAuthGMW_capProbe_one, ProbComp.eval_pure, ProbComp.eval_pure]
  exact Game.advantage_pure_of_ne (by decide)

/-- Unchecked `fAuthGMW` monitor functionality missing unanimous opening authorization. -/
@[expose] noncomputable def fAuthGMWUncheckedMonitor (n : ℕ) (cap : ℕ → ℕ) :
    IdealFunctionality n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n) where
  State := AuthGMWMonitorState n
  init κ _ := pure { gmw := { cap := cap κ } }
  onInput i x s := pure (AuthGMWMonitorState.input i x s)
  onBackdoor q s := pure <|
    match q with
    | .deliverOpen w r =>
      if w < s.gmw.cap ∧ !s.gmw.aborted ∧ (s.gmw.wires w).isSome then
        let gmw' :=
          { s.gmw with
            opened := fun w' r' => if w' = w ∧ r' = r then true else s.gmw.opened w' r' }
        let bad := !decide (∀ i : Fin n, s.gmw.openVote w r i = true)
        (.ack, { s with gmw := gmw', consensusBroken := s.consensusBroken || bad })
      else (.ack, s)
    | _ => AuthGMWMonitorState.backdoor q s

/-- `1`-party environment attacking `fAuthGMWUncheckedMonitor`: commits wire `0` and delivers an
opening without submitting `.openTo`, triggering `consensusBroken = true`. -/
@[expose] def authGMWConsensusAttack :
    Environment 1 (AuthGMWInput 1) AuthGMWOutput
      (RoutedNetQ 1 (AuthGMWInput 1) (AuthGMWBackQ 1))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR 1)) := fun _ _ => do
  let _ ← queryParty (0 : Fin 1) (.commitInput 0 0 true)
  let _ ← queryAdv (Sum.inr (.deliverWire 0 (.input 0)))
  let _ ← queryAdv (Sum.inr (.deliverOpen 0 0))
  return true

/-- **Consensus-soundness separation:** against `fAuthGMWUncheckedMonitor 1 (fun _ => 1)`,
`authGMWConsensusAttack` wins `authGMWConsensusGame` with probability `1 > 0`. -/
theorem authGMWConsensusAttack_wins_unchecked :
    Game.succProbability
      (authGMWConsensusGame (fAuthGMWUncheckedMonitor 1 (fun _ => 1))
        AuthGMWMonitorState.consensusBroken (dummyAdversary 1 _ _)
        ∅ [] authGMWConsensusAttack 0) = 1 := by
  refine Game.succProbability_eq_one_iff.mpr ?_
  refine (eval_execMachine_dummyAdversary_runFrom
    (fAuthGMWUncheckedMonitor 1 (fun _ => 1)).toProtocol 0 ∅
    (authGMWConsensusAttack 0 []) (fun p => p.2.consensusBroken)).trans ?_
  uc_norm [authGMWConsensusAttack, queryParty, queryAdv, corruptRouter, routeNet,
    IdealFunctionality.toProtocol, fAuthGMWUncheckedMonitor, AuthGMWMonitorState.input,
    AuthGMWMonitorState.backdoor, AuthGMWState.onInput, AuthGMWState.onBackdoor,
    AuthGMWState.evalWireOp, AuthGMWWireOp.inBounds, Finset.notMem_empty, Fin.forall_fin_one,
    StateT.run, ↓reduceIte]
  simp [Fin.forall_fin_one]

/-- **Pre-opening guard sharpness:** dropping `AuthGMWNoOpenVote 0` lets `authGMWCapProbe`
distinguish `mapAuthGMWInputEnv (fun _ _ b => !b)` from the identity environment against
`fAuthGMW 1 (fun _ => 1)` with advantage `1`. -/
theorem authGMWOpenProbe_separates :
    Game.advantage
      (exec (fAuthGMW 1 (fun _ => 1)).toProtocol (dummyAdversary 1 _ _) ∅
        (mapAuthGMWInputEnv (fun _ _ b => !b) authGMWCapProbe) 0 []).eval
      (exec (fAuthGMW 1 (fun _ => 1)).toProtocol
        (dummyAdversary 1 _ _) ∅ authGMWCapProbe 0 []).eval = 1 := by
  have hflip : exec (fAuthGMW 1 (fun _ => 1)).toProtocol
      (dummyAdversary 1 _ _) ∅ (mapAuthGMWInputEnv (fun _ _ b => !b) authGMWCapProbe) 0 [] =
      pure false := by
    rw [exec_dummyAdversary]
    uc_norm [mapAuthGMWInputEnv, authGMWCapProbe, Machine.run, Machine.link, corruptRouter,
      IdealFunctionality.toProtocol, fAuthGMW, AuthGMWState.onInput, AuthGMWState.onBackdoor,
      AuthGMWState.evalWireOp, AuthGMWWireOp.inBounds, StateT.run, queryParty, queryAdv]
  rw [hflip, exec_fAuthGMW_capProbe_one, ProbComp.eval_pure, ProbComp.eval_pure]
  exact Game.advantage_pure_of_ne (by decide)

end Security

end Cslib.Crypto.Protocols.UC

end
