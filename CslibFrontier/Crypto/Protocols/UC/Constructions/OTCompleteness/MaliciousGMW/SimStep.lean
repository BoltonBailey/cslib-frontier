/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Ports
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Crypto.Protocols.UC.WordInterface.Finite
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Word-Step Certificates and Bounded `fAuthGMW` for Malicious GMW

Defines the finite-state bounded ideal functionality `fAuthGMWBounded n M` (bisimilar to
`fAuthGMW n (fun _ => M)` via `BoundedAuthState.toAuthState`), and the lowered step-PPT
certificates for `fAuthGMWBounded`, `maliciousGMWAuthHybrid`, and `maliciousGMWAuthSim`.

`fAuthGMWBounded` is introduced alongside `fAuthGMW` because `AuthGMWState n` stores uncountable
`ℕ → Option Bool` wire tables and therefore cannot carry a `WordCodec`; only step-level coupling
(`toAuthState_empty`, `toAuthState_stepInput`, `toAuthState_stepBackdoor`) is proved here, while
full `exec` equivalence, `PPTCertificate` packaging, and fixed-circuit UC realization are in
`MaliciousGMW.Certificates` and `MaliciousGMW.Realize`.

## Model boundary

All constructions belong to this library's static-corruption, fixed-rank (`n ≥ 1`, `[NeZero n]`),
pull-based, uniform strict-PPT word model (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`) toward
`#1212` for *fixed* `(n, wIn, wOut, C)` and fixed `M`. Strict-PPT uniformity holds in
`(κ, replyBound, Cset, req, state)` at fixed `(n, wIn, wOut, C, M)` — not uniformly or
`poly(n, wIn, wOut, |C|, M)` across growing circuit families (remaining open under `#1212` /
`#5285`), as the `encFinite`/`of_finite` witnesses and `noncomputable` unary-rank `Decoder.finite`
state codecs scale with `Nat.card _`. No equivalence with interactive Turing machine UC
([Canetti2020]) is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.BoundedAuthState.stepInput`,
  `Cslib.Crypto.Protocols.UC.BoundedAuthState.stepBackdoor`,
  `Cslib.Crypto.Protocols.UC.fAuthGMWBounded`: finite-state bounded presentation of
  `fAuthGMW n (fun _ => M)`.

## Main results

* `Cslib.Crypto.Protocols.UC.BoundedAuthState.toAuthState_empty`,
  `Cslib.Crypto.Protocols.UC.BoundedAuthState.toAuthState_stepInput`,
  `Cslib.Crypto.Protocols.UC.BoundedAuthState.toAuthState_stepBackdoor`: exact transition coupling
  between `fAuthGMWBounded n M` and `fAuthGMW n (fun _ => M)`.
* `Cslib.Crypto.Protocols.UC.fAuthGMWBounded_onInput_isPPT`,
  `Cslib.Crypto.Protocols.UC.fAuthGMWBounded_onBackdoor_isPPT`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHybrid_handle_isOraclePPT`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSim_handle_isOraclePPT`: lowered word-step strict-PPT
  certificates.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability Cslib.Circuits

attribute [local instance]
  finite_sfeInput finite_authGMWOutput
  finite_gmwAuthIdealR finite_gmwAuthRealR finite_boundedAuthState nonempty_boundedAuthState
  finite_finGateOp finite_finWireOp

/-! ### Bounded wire-index and query projections -/

private def narrowNat (M w : ℕ) : Option (Fin M) :=
  if h : w < M then some ⟨w, h⟩ else none

private theorem computable_narrowNat (M : ℕ) :
    ComputableInPolyTime (narrowNat M) encNat (encFinite (Option (Fin M))) := by
  have hmin : ComputableInPolyTime (fun w : ℕ => min M w) encNat encUnary :=
    ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.const M)
      ComputableInPolyTime.id'
  have hmod : ComputableInPolyTime
      (fun k : ℕ => (⟨k % (M + 1), Nat.mod_lt k (Nat.succ_pos M)⟩ : Fin (M + 1)))
      encUnary (encFinite (Fin (M + 1))) :=
    ComputableInPolyTime.unary_finMod (Nat.succ_pos M) (encFinite (Fin (M + 1)))
  have hmap : ComputableInPolyTime
      (fun k : Fin (M + 1) => if h : k.val < M then some ⟨k.val, h⟩ else none)
      (encFinite (Fin (M + 1))) (encFinite (Option (Fin M))) :=
    ComputableInPolyTime.of_finite _
  refine (hmap.comp (hmod.comp hmin)).of_enc_eq fun w => ?_
  by_cases hw : w < M
  · simp [narrowNat, hw, Nat.min_eq_right (Nat.le_of_lt hw),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hw)]
  · have hge : M ≤ w := Nat.not_lt.mp hw
    simp [narrowNat, hw, Nat.min_eq_left hge, Nat.mod_eq_of_lt (Nat.lt_succ_self M)]

private theorem computable_ofGateOp? (M : ℕ) :
    ComputableInPolyTime (FinGateOp.ofGateOp? M) encAuthGMWGateOp
      (encFinite (Option (FinGateOp M))) := by
  have _ := computable_narrowNat M
  have hsum : ComputableInPolyTime
      (fun x : Bool ⊕ ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) =>
        Sum.elim (fun b => some (FinGateOp.const b))
          (Sum.elim (fun w => (narrowNat M w).map FinGateOp.not)
            (Sum.elim
              (fun p : ℕ × ℕ => Option.map₂ FinGateOp.xor (narrowNat M p.1) (narrowNat M p.2))
              (fun p : ℕ × ℕ => Option.map₂ FinGateOp.and (narrowNat M p.1) (narrowNat M p.2))))
          x)
      (encSum encBool (encSum encNat (encSum (encProd encNat encNat) (encProd encNat encNat))))
      (encFinite (Option (FinGateOp M))) := by
    realize_ppt
  refine (hsum.comp (ComputableInPolyTime.of_eq (encIn := encAuthGMWGateOp)
    (f := authGMWGateOpEquiv) fun _ => rfl)).of_enc_eq fun op => ?_
  cases op with
  | const _ => rfl
  | not w =>
    by_cases h : w < M <;>
      simp [authGMWGateOpEquiv, FinGateOp.ofGateOp?, narrowNat, h]
  | xor w₁ w₂ | and w₁ w₂ =>
    by_cases h₁ : w₁ < M <;> by_cases h₂ : w₂ < M <;>
      simp [authGMWGateOpEquiv, FinGateOp.ofGateOp?, narrowNat, h₁, h₂, Option.map₂]

private inductive BoundedAuthInput (n M : ℕ) : Type
  | commitInput (w : Option (Fin M)) (owner : Fin n) (b : Bool)
  | gate (w : Option (Fin M)) (op : Option (FinGateOp M))
  | openTo (w : Option (Fin M)) (r : Fin n)
  | queryWire (w : Option (Fin M))
  | queryOpen (w : Option (Fin M))
  deriving DecidableEq

private theorem finite_boundedAuthInput (n M : ℕ) : Finite (BoundedAuthInput n M) :=
  Finite.of_equiv
    ((Option (Fin M) × Fin n × Bool) ⊕ (Option (Fin M) × Option (FinGateOp M)) ⊕
      (Option (Fin M) × Fin n) ⊕ Option (Fin M) ⊕ Option (Fin M))
    { toFun
        | .inl (w, o, b) => .commitInput w o b
        | .inr (.inl (w, op)) => .gate w op
        | .inr (.inr (.inl (w, r))) => .openTo w r
        | .inr (.inr (.inr (.inl w))) => .queryWire w
        | .inr (.inr (.inr (.inr w))) => .queryOpen w
      invFun
        | .commitInput w o b => .inl (w, o, b)
        | .gate w op => .inr (.inl (w, op))
        | .openTo w r => .inr (.inr (.inl (w, r)))
        | .queryWire w => .inr (.inr (.inr (.inl w)))
        | .queryOpen w => .inr (.inr (.inr (.inr w)))
      left_inv := fun x => by rcases x with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | _ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

attribute [local instance] finite_boundedAuthInput

private inductive BoundedAuthBackQ (n M : ℕ) : Type
  | queryWire (w : Option (Fin M)) (op : Option (FinWireOp n M))
  | queryOpen (w : Option (Fin M)) (r : Fin n)
  | deliverWire (w : Option (Fin M)) (op : Option (FinWireOp n M))
  | deliverOpen (w : Option (Fin M)) (r : Fin n)
  | abort
  deriving DecidableEq

private theorem finite_boundedAuthBackQ (n M : ℕ) : Finite (BoundedAuthBackQ n M) :=
  Finite.of_equiv
    ((Option (Fin M) × Option (FinWireOp n M)) ⊕ (Option (Fin M) × Fin n) ⊕
      (Option (Fin M) × Option (FinWireOp n M)) ⊕ (Option (Fin M) × Fin n) ⊕ Unit)
    { toFun
        | .inl (w, op) => .queryWire w op
        | .inr (.inl (w, r)) => .queryOpen w r
        | .inr (.inr (.inl (w, op))) => .deliverWire w op
        | .inr (.inr (.inr (.inl (w, r)))) => .deliverOpen w r
        | .inr (.inr (.inr (.inr ()))) => .abort
      invFun
        | .queryWire w op => .inl (w, op)
        | .queryOpen w r => .inr (.inl (w, r))
        | .deliverWire w op => .inr (.inr (.inl (w, op)))
        | .deliverOpen w r => .inr (.inr (.inr (.inl (w, r))))
        | .abort => .inr (.inr (.inr (.inr ())))
      left_inv := fun x => by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

attribute [local instance] finite_boundedAuthBackQ

private def narrowAuthInput (n M : ℕ) : AuthGMWInput n → BoundedAuthInput n M
  | .commitInput w owner b => .commitInput (narrowNat M w) owner b
  | .gate w op => .gate (narrowNat M w) (FinGateOp.ofGateOp? M op)
  | .openTo w r => .openTo (narrowNat M w) r
  | .queryWire w => .queryWire (narrowNat M w)
  | .queryOpen w => .queryOpen (narrowNat M w)

private def narrowAuthBackQ (n M : ℕ) : AuthGMWBackQ n → BoundedAuthBackQ n M
  | .queryWire w op => .queryWire (narrowNat M w) (FinWireOp.ofWireOp? M op)
  | .queryOpen w r => .queryOpen (narrowNat M w) r
  | .deliverWire w op => .deliverWire (narrowNat M w) (FinWireOp.ofWireOp? M op)
  | .deliverOpen w r => .deliverOpen (narrowNat M w) r
  | .abort => .abort

private abbrev GMWRealQTag (n wIn M : ℕ) : Type :=
  RoutedNetQ n (SFEInput (BitString wIn))
    (Unit ⊕ RoutedNetQ n (BoundedAuthInput n M) (BoundedAuthBackQ n M))

private def narrowRealQ (n wIn M : ℕ) : GMWAuthRealQ n wIn → GMWRealQTag n wIn M
  | .inl p => .inl p
  | .inr (.inl ()) => .inr (.inl ())
  | .inr (.inr (.inl (i, x))) => .inr (.inr (.inl (i, narrowAuthInput n M x)))
  | .inr (.inr (.inr bq)) => .inr (.inr (.inr (narrowAuthBackQ n M bq)))

private theorem computable_narrowAuthInput (n M : ℕ) [NeZero n] :
    ComputableInPolyTime (narrowAuthInput n M) (authGMWInputPort n).query
      (encFinite (BoundedAuthInput n M)) := by
  have _ := computable_narrowNat M
  have _ := computable_ofGateOp? M
  let out := encFinite (BoundedAuthInput n M)
  have hsum : ComputableInPolyTime
      (fun x : (ℕ × Fin n × Bool) ⊕ ((ℕ × AuthGMWGateOp) ⊕ ((ℕ × Fin n) ⊕ (ℕ ⊕ ℕ))) =>
        Sum.elim (fun p : ℕ × Fin n × Bool =>
            BoundedAuthInput.commitInput (narrowNat M p.1) p.2.1 p.2.2)
          (Sum.elim (fun p : ℕ × AuthGMWGateOp =>
              BoundedAuthInput.gate (narrowNat M p.1) (FinGateOp.ofGateOp? M p.2))
            (Sum.elim (fun p : ℕ × Fin n => BoundedAuthInput.openTo (narrowNat M p.1) p.2)
              (Sum.elim (fun w : ℕ => BoundedAuthInput.queryWire (n := n) (narrowNat M w))
                (fun w : ℕ => BoundedAuthInput.queryOpen (n := n) (narrowNat M w))))) x)
      (encSum (encProd encNat (encProd (encFinEnum (Fin n)) encBool))
        (encSum (encProd encNat encAuthGMWGateOp)
          (encSum (encProd encNat (encFinEnum (Fin n))) (encSum encNat encNat)))) out := by
    realize_ppt
  refine (hsum.comp (ComputableInPolyTime.of_eq (encIn := (authGMWInputPort n).query)
    (f := authGMWInputEquiv n) fun x => (authGMWInputPort_query_apply n x).symm)).of_enc_eq
    fun x => ?_
  cases x <;> rfl

private theorem computable_ofWireOp? (n M : ℕ) :
    ComputableInPolyTime (FinWireOp.ofWireOp? (n := n) M)
      ((authGMWWireOpEquiv n).toEmbedding.trans (encSum (encFinEnum (Fin n)) encAuthGMWGateOp))
      (encFinite (Option (FinWireOp n M))) := by
  have _ := computable_ofGateOp? M
  have hsum : ComputableInPolyTime
      (fun x : Fin n ⊕ AuthGMWGateOp =>
        Sum.elim (fun i : Fin n => some (FinWireOp.input (M := M) i))
          (fun op : AuthGMWGateOp => (FinGateOp.ofGateOp? M op).map FinWireOp.gate) x)
      (encSum (encFinEnum (Fin n)) encAuthGMWGateOp) (encFinite (Option (FinWireOp n M))) := by
    realize_ppt
  refine (hsum.comp (ComputableInPolyTime.of_eq (f := authGMWWireOpEquiv n)
    fun _ => rfl)).of_enc_eq fun op => ?_
  cases op <;> rfl

private theorem computable_narrowAuthBackQ (n M : ℕ) [NeZero n] :
    ComputableInPolyTime (narrowAuthBackQ n M) (authGMWBackPort n).query
      (encFinite (BoundedAuthBackQ n M)) := by
  have _ := computable_narrowNat M
  have _ := computable_ofWireOp? n M
  let eWireOp :=
    (authGMWWireOpEquiv n).toEmbedding.trans (encSum (encFinEnum (Fin n)) encAuthGMWGateOp)
  let eBranch := encSum (encProd encNat eWireOp) (encProd encNat (encFinEnum (Fin n)))
  have hopt : ComputableInPolyTime
      (fun x : Option (((ℕ × AuthGMWWireOp n) ⊕ (ℕ × Fin n)) ⊕
          ((ℕ × AuthGMWWireOp n) ⊕ (ℕ × Fin n))) =>
        Option.elim x BoundedAuthBackQ.abort (Sum.elim
          (Sum.elim (fun p : ℕ × AuthGMWWireOp n =>
              BoundedAuthBackQ.queryWire (narrowNat M p.1) (FinWireOp.ofWireOp? M p.2))
            (fun p : ℕ × Fin n => BoundedAuthBackQ.queryOpen (narrowNat M p.1) p.2))
          (Sum.elim (fun p : ℕ × AuthGMWWireOp n =>
              BoundedAuthBackQ.deliverWire (narrowNat M p.1) (FinWireOp.ofWireOp? M p.2))
            (fun p : ℕ × Fin n => BoundedAuthBackQ.deliverOpen (narrowNat M p.1) p.2))))
      (encSilentOption (encSum eBranch eBranch)) (encFinite (BoundedAuthBackQ n M)) := by
    realize_ppt
  refine (hopt.comp (ComputableInPolyTime.of_eq (encIn := (authGMWBackPort n).query)
    (f := authGMWBackQEquiv n) fun q => (authGMWBackPort_query_apply n q).symm)).of_enc_eq
    fun q => ?_
  cases q <;> rfl

private theorem computable_narrowRealQ (n wIn wOut M : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun w : List Bool =>
        narrowRealQ n wIn M ((gmwAuthRealNetPort n wIn wOut).queryDecoder.decode w))
      encBits (encFinite (GMWRealQTag n wIn M)) := by
  have _ := computable_narrowAuthInput n M
  have _ := computable_narrowAuthBackQ n M
  have _ := (gmwAuthRealNetPort n wIn wOut).queryDecoder.computableInPolyTime
  have hreal : ComputableInPolyTime
      (fun q : GMWAuthRealQ n wIn =>
        Sum.elim (fun p : Fin n × SFEInput (BitString wIn) =>
            (Sum.inl p : GMWRealQTag n wIn M))
          (Sum.elim (fun _ : Unit => Sum.inr (.inl ()))
            (Sum.elim (fun p : Fin n × AuthGMWInput n =>
                Sum.inr (.inr (.inl (p.1, narrowAuthInput n M p.2))))
              (fun bq : AuthGMWBackQ n => Sum.inr (.inr (.inr (narrowAuthBackQ n M bq)))))) q)
      (gmwAuthRealNetPort n wIn wOut).query (encFinite (GMWRealQTag n wIn M)) := by
    unfold gmwAuthRealNetPort WordPort.sum
    realize_ppt
  have hreal' : ComputableInPolyTime (narrowRealQ n wIn M)
      (gmwAuthRealNetPort n wIn wOut).query (encFinite (GMWRealQTag n wIn M)) :=
    hreal.of_enc_eq fun q => by rcases q with _ | ⟨⟩ | ⟨_, _⟩ | _ <;> rfl
  realize_ppt

/-! ### Finite-state `fAuthGMWBounded` and coupling with `fAuthGMW` -/

/-- Party-port step on `BoundedAuthState n M`, induced from `AuthGMWState.onInput`. -/
@[expose] def BoundedAuthState.stepInput {n M : ℕ} (i : Fin n) (x : AuthGMWInput n)
    (b : BoundedAuthState n M) : Option AuthGMWOutput × BoundedAuthState n M :=
  let res := b.toAuthState.onInput i x
  (res.1, BoundedAuthState.ofAuthState M res.2)

/-- Backdoor step on `BoundedAuthState n M`, induced from `AuthGMWState.onBackdoor`. -/
@[expose] def BoundedAuthState.stepBackdoor {n M : ℕ} (q : AuthGMWBackQ n)
    (b : BoundedAuthState n M) : AuthGMWBackR n × BoundedAuthState n M :=
  let res := b.toAuthState.onBackdoor q
  (res.1, BoundedAuthState.ofAuthState M res.2)

/-- Finite-state capacity-`M` presentation of `fAuthGMW n (fun _ => M)`. -/
@[expose] def fAuthGMWBounded (n M : ℕ) :
    IdealFunctionality n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n) where
  State := BoundedAuthState n M
  init _ _ := pure {}
  onInput i x b := pure (b.stepInput i x)
  onBackdoor q b := pure (b.stepBackdoor q)

/-- The initial bounded state embeds to `{ cap := M }`. -/
theorem BoundedAuthState.toAuthState_empty (n M : ℕ) :
    ({} : BoundedAuthState n M).toAuthState = { cap := M } := by
  dsimp only [BoundedAuthState.toAuthState]
  congr 1 <;> funext <;> simp

/-- `BoundedAuthState.stepInput` commutes with `BoundedAuthState.toAuthState` and
`AuthGMWState.onInput`. -/
theorem BoundedAuthState.toAuthState_stepInput {n M : ℕ} (i : Fin n) (x : AuthGMWInput n)
    (b : BoundedAuthState n M) :
    (b.stepInput i x).2.toAuthState = (b.toAuthState.onInput i x).2 :=
  BoundedAuthState.toAuthState_ofAuthState (b.toAuthState_inBounds.onInput i x)

/-- `BoundedAuthState.stepBackdoor` commutes with `BoundedAuthState.toAuthState` and
`AuthGMWState.onBackdoor`. -/
theorem BoundedAuthState.toAuthState_stepBackdoor {n M : ℕ} (q : AuthGMWBackQ n)
    (b : BoundedAuthState n M) :
    (b.stepBackdoor q).2.toAuthState = (b.toAuthState.onBackdoor q).2 :=
  BoundedAuthState.toAuthState_ofAuthState (b.toAuthState_inBounds.onBackdoor q)

private def evalNarrowNat {M : ℕ} : Option (Fin M) → ℕ
  | some k => k.val
  | none => M

private def unnarrowGateOp {M : ℕ} : Option (FinGateOp M) → AuthGMWGateOp
  | some op => op.toGateOp
  | none => .not M

private def unnarrowWireOp {n M : ℕ} : Option (FinWireOp n M) → AuthGMWWireOp n
  | some op => op.toWireOp
  | none => .gate (.not M)

/-- Re-embed a bounded `BoundedAuthInput n M` into `AuthGMWInput n`. -/
private def unnarrowInput {n M : ℕ} : BoundedAuthInput n M → AuthGMWInput n
  | .commitInput w o b => .commitInput (evalNarrowNat w) o b
  | .gate w op => .gate (evalNarrowNat w) (unnarrowGateOp op)
  | .openTo w r => .openTo (evalNarrowNat w) r
  | .queryWire w => .queryWire (evalNarrowNat w)
  | .queryOpen w => .queryOpen (evalNarrowNat w)

/-- Re-embed a bounded `BoundedAuthBackQ n M` into `AuthGMWBackQ n`. -/
private def unnarrowBackQ {n M : ℕ} : BoundedAuthBackQ n M → AuthGMWBackQ n
  | .queryWire w op => .queryWire (evalNarrowNat w) (unnarrowWireOp op)
  | .queryOpen w r => .queryOpen (evalNarrowNat w) r
  | .deliverWire w op => .deliverWire (evalNarrowNat w) (unnarrowWireOp op)
  | .deliverOpen w r => .deliverOpen (evalNarrowNat w) r
  | .abort => .abort

private theorem narrowNat_lt_iff (M w : ℕ) :
    evalNarrowNat (narrowNat M w) < M ↔ w < M := by
  unfold narrowNat evalNarrowNat
  split_ifs with h <;> simp [h]

private theorem evalNarrowNat_of_lt {M w : ℕ} (hw : w < M) :
    evalNarrowNat (narrowNat M w) = w := by
  simp [narrowNat, evalNarrowNat, hw]

private theorem inBounds_unnarrowGateOp (M : ℕ) (op : AuthGMWGateOp) :
    (unnarrowGateOp (FinGateOp.ofGateOp? M op)).inBounds M = op.inBounds M := by
  cases op with
  | const _ => rfl
  | not w₁ =>
    dsimp only [FinGateOp.ofGateOp?]
    split_ifs with h <;> simp [unnarrowGateOp, AuthGMWGateOp.inBounds, FinGateOp.toGateOp, h]
  | xor w₁ w₂ =>
    dsimp only [FinGateOp.ofGateOp?]
    split_ifs with h <;> simp [unnarrowGateOp, AuthGMWGateOp.inBounds, FinGateOp.toGateOp, h]
  | and w₁ w₂ =>
    dsimp only [FinGateOp.ofGateOp?]
    split_ifs with h <;> simp [unnarrowGateOp, AuthGMWGateOp.inBounds, FinGateOp.toGateOp, h]

private theorem unnarrowGateOp_of_inBounds {M : ℕ} {op : AuthGMWGateOp}
    (h : op.inBounds M = true) :
    unnarrowGateOp (FinGateOp.ofGateOp? M op) = op := by
  cases op with
  | const _ => rfl
  | not w₁ =>
    simp only [AuthGMWGateOp.inBounds, decide_eq_true_eq] at h
    simp [unnarrowGateOp, FinGateOp.ofGateOp?, FinGateOp.toGateOp, h]
  | xor w₁ w₂ =>
    simp only [AuthGMWGateOp.inBounds, decide_eq_true_eq] at h
    simp [unnarrowGateOp, FinGateOp.ofGateOp?, FinGateOp.toGateOp, h.1, h.2]
  | and w₁ w₂ =>
    simp only [AuthGMWGateOp.inBounds, decide_eq_true_eq] at h
    simp [unnarrowGateOp, FinGateOp.ofGateOp?, FinGateOp.toGateOp, h.1, h.2]

private theorem inBounds_unnarrowWireOp {n : ℕ} (M : ℕ) (op : AuthGMWWireOp n) :
    (unnarrowWireOp (FinWireOp.ofWireOp? M op)).inBounds M = op.inBounds M := by
  by_cases h : op.inBounds M = true
  · have hrt := finWireOp_roundtrip (n := n) (M := M) h
    cases hwo : FinWireOp.ofWireOp? M op with
    | none => simp [hwo] at hrt
    | some fw =>
      simp only [hwo, Option.map_some, Option.some.injEq] at hrt
      simp [unnarrowWireOp, hrt]
  · cases op with
    | input _ => simp [AuthGMWWireOp.inBounds] at h
    | gate g =>
      have hin := inBounds_unnarrowGateOp M g
      cases hgo : FinGateOp.ofGateOp? M g with
      | none => simpa [unnarrowWireOp, FinWireOp.ofWireOp?, AuthGMWWireOp.inBounds,
          unnarrowGateOp, hgo] using hin
      | some fg => simpa [unnarrowWireOp, FinWireOp.ofWireOp?, AuthGMWWireOp.inBounds,
          FinWireOp.toWireOp, unnarrowGateOp, hgo] using hin

private theorem unnarrowWireOp_of_inBounds {n M : ℕ} {op : AuthGMWWireOp n}
    (h : op.inBounds M = true) :
    unnarrowWireOp (FinWireOp.ofWireOp? M op) = op := by
  have hrt := finWireOp_roundtrip (n := n) (M := M) h
  cases hwo : FinWireOp.ofWireOp? M op with
  | none => simp [hwo] at hrt
  | some fw =>
    simp only [hwo, Option.map_some, Option.some.injEq] at hrt
    simp [unnarrowWireOp, hrt]

private theorem onInput_unnarrow_eq {n M : ℕ} {a : AuthGMWState n} (hcap : a.cap = M)
    (i : Fin n) (x : AuthGMWInput n) :
    a.onInput i x = a.onInput i (unnarrowInput (narrowAuthInput n M x)) := by
  cases x with
  | gate w op =>
    dsimp only [narrowAuthInput, unnarrowInput, AuthGMWState.onInput]
    rw [hcap, inBounds_unnarrowGateOp]
    by_cases h : w < M ∧ op.inBounds M = true ∧ (a.wireCmd w i).isNone = true
    · rw [evalNarrowNat_of_lt h.1, unnarrowGateOp_of_inBounds h.2.1]
    · have hcnd : ¬ (evalNarrowNat (narrowNat M w) < M ∧ op.inBounds M = true ∧
          (a.wireCmd (evalNarrowNat (narrowNat M w)) i).isNone = true) := by
        rintro ⟨hw', hop', hcmd'⟩
        have hw : w < M := (narrowNat_lt_iff M w).mp hw'
        rw [evalNarrowNat_of_lt hw] at hcmd'
        exact h ⟨hw, hop', hcmd'⟩
      rw [ite_eq_right h, ite_eq_right hcnd]
  | commitInput w _ _ | openTo w _ | queryWire w | queryOpen w =>
    dsimp only [narrowAuthInput, unnarrowInput, AuthGMWState.onInput]
    rw [hcap]
    by_cases hw : w < M <;> simp [evalNarrowNat_of_lt, narrowNat_lt_iff, hw]

private theorem onBackdoor_unnarrow_eq {n M : ℕ} {a : AuthGMWState n} (hcap : a.cap = M)
    (q : AuthGMWBackQ n) :
    a.onBackdoor q = a.onBackdoor (unnarrowBackQ (narrowAuthBackQ n M q)) := by
  cases q with
  | queryWire w op =>
    dsimp only [narrowAuthBackQ, unnarrowBackQ, AuthGMWState.onBackdoor]
    rw [hcap]
    by_cases hw : w < M
    · rw [ite_eq_left hw, ite_eq_left ((narrowNat_lt_iff M w).mpr hw), evalNarrowNat_of_lt hw]
      by_cases hop : op.inBounds M = true
      · congr 2
        funext i
        simp [hop, unnarrowWireOp_of_inBounds hop]
      · congr 2
        funext i
        simp [hop, inBounds_unnarrowWireOp]
    · simp [hw, (narrowNat_lt_iff M w).not.mpr hw]
  | deliverWire w op =>
    dsimp only [narrowAuthBackQ, unnarrowBackQ, AuthGMWState.onBackdoor]
    rw [hcap, inBounds_unnarrowWireOp]
    by_cases h : w < M ∧ op.inBounds M = true ∧ (!a.aborted) = true ∧
        (a.wires w).isNone = true ∧ ∀ i : Fin n, a.wireCmd w i = some op
    · rw [evalNarrowNat_of_lt h.1, unnarrowWireOp_of_inBounds h.2.1]
    · have hcnd : ¬ (evalNarrowNat (narrowNat M w) < M ∧ op.inBounds M = true ∧
          (!a.aborted) = true ∧ (a.wires (evalNarrowNat (narrowNat M w))).isNone = true ∧
          ∀ i : Fin n, a.wireCmd (evalNarrowNat (narrowNat M w)) i =
            some (unnarrowWireOp (FinWireOp.ofWireOp? M op))) := by
        rintro ⟨hw', hop', hab', hnone', hcmd'⟩
        have hw : w < M := (narrowNat_lt_iff M w).mp hw'
        have hnone : (a.wires w).isNone = true := by rwa [evalNarrowNat_of_lt hw] at hnone'
        have hcmd : ∀ i : Fin n, a.wireCmd w i = some op := fun i => by
          simpa [evalNarrowNat_of_lt hw, unnarrowWireOp_of_inBounds hop'] using hcmd' i
        exact h ⟨hw, hop', hab', hnone, hcmd⟩
      rw [ite_eq_right h, ite_eq_right hcnd]
  | queryOpen w r | deliverOpen w r =>
    dsimp only [narrowAuthBackQ, unnarrowBackQ, AuthGMWState.onBackdoor]
    rw [hcap]
    by_cases hw : w < M <;> simp [hw, evalNarrowNat_of_lt, narrowNat_lt_iff]
  | abort => rfl

/-- Single-activation word-level `onInput` step certificate for `fAuthGMWBounded n M` at fixed
`(n, M)` (not across growing circuit/capacity families, `#1212` / `#5285`). Uniform strict PPT
holds over `(req, state)` using the `noncomputable` unary-rank `Decoder.finite` state encoding
(`< Nat.card (BoundedAuthState n M)`). -/
theorem fAuthGMWBounded_onInput_isPPT (n M : ℕ) [NeZero n] :
    let codec := WordCodec.ofDecoder (Decoder.finite (BoundedAuthState n M))
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep (authGMWPartyPort n) codec
        fun q => (fAuthGMWBounded n M).onInput q.1 q.2) := by
  intro codec
  dsimp only [codec, fAuthGMWBounded]
  have _ := WordPort.computable_partyIndex (n := n) (authGMWInputPort n)
  have _ := computable_narrowAuthInput n M
  have _ := (authGMWPartyPort n).queryDecoder.computableInPolyTime
  refine wordStep_pure_of_narrow_isPPT (S := BoundedAuthState n M) (authGMWPartyPort n)
    (fun q => (q.1, narrowAuthInput n M q.2)) (fun q => (q.1, unnarrowInput q.2))
    (fun q b => b.stepInput q.1 q.2) (by realize_ppt) fun q b => ?_
  dsimp only [BoundedAuthState.stepInput]
  rw [onInput_unnarrow_eq (M := M) (a := b.toAuthState) rfl]

/-- Single-activation word-level `onBackdoor` step certificate for `fAuthGMWBounded n M` at fixed
`(n, M)` (not across growing circuit/capacity families, `#1212` / `#5285`). Uniform strict PPT
holds over `(req, state)` using the `noncomputable` unary-rank `Decoder.finite` state encoding
(`< Nat.card (BoundedAuthState n M)`). -/
theorem fAuthGMWBounded_onBackdoor_isPPT (n M : ℕ) [NeZero n] :
    let codec := WordCodec.ofDecoder (Decoder.finite (BoundedAuthState n M))
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep (authGMWBackPort n) codec (fAuthGMWBounded n M).onBackdoor) := by
  intro codec
  dsimp only [codec, fAuthGMWBounded]
  have _ := computable_narrowAuthBackQ n M
  have _ := (authGMWBackPort n).queryDecoder.computableInPolyTime
  exact wordStep_pure_of_narrow_isPPT (S := BoundedAuthState n M) (authGMWBackPort n)
    (narrowAuthBackQ n M) unnarrowBackQ
    (fun q b => b.stepBackdoor q)
    (by realize_ppt)
    fun q b => by
      dsimp only [BoundedAuthState.stepBackdoor]
      rw [onBackdoor_unnarrow_eq (M := M) (a := b.toAuthState) rfl]

/-! ### Lowered word-step PPT certificate for `maliciousGMWAuthHybrid` -/

private abbrev NoCoins {Q : Type} : ℕ ⊕ Q → Prop := Sum.elim (fun _ => False) (fun _ => True)

private theorem wordHandle_isOraclePPT_of_noCoins {n : ℕ} {Chan Tag NQ NR St : Type}
    {AR : Tag → Type} [Finite Chan] [Finite Tag] [Finite NR] [∀ p, Finite (AR p)] [Finite St]
    {encTag : Tag ↪ List Bool} (subPort : WordPort NQ NR) (outReply : ∀ p, AR p → List Bool)
    (tag : PPTParam n × (Chan × List Bool) × List Bool → Tag)
    (htag : ComputableInPolyTime tag
      (encHandlerCall (encPPTParam n) (encFinite Chan) encBits) encTag)
    (prog : (p : Tag) → ProbOracleComp (netSpec NQ NR) (AR p × St))
    (hno : ∀ p, OracleComp.QueriesSatisfy (NoCoins (Q := NQ)) (prog p)) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam n) (encFinite Chan) encBits) (encProd encBits encBits)
      fun x => (fun res : AR (tag x) × St =>
          (outReply (tag x) res.1, encFinite St res.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net subPort) x.1.replyBound (prog (tag x)) :=
  let encH := encHandlerCall (encPPTParam n) (encFinite Chan) encBits
  (IsOraclePPTOn.finite_cases (tag := tag) htag fun p =>
    ((subPort.isOraclePPTOn_lowerWith_of_fairCoins (out := encFinite (AR p × St)) (prog p)
        ((hno p).mono fun q hq => by cases q with | inl _ => cases hq | inr _ => trivial)).map
      (ComputableInPolyTime.of_finite (encOut := encProd encBits encBits)
        fun res => (outReply p res.1, encFinite St res.2))).preprocess
      (input := encH) (prepare := fun x => x.1.replyBound)
      (by realize_ppt [encH, encHandlerCall])).congr fun _ _ _ _ => rfl

/-- Single-activation lowered handler step certificate for `maliciousGMWAuthHybrid` at fixed
`(n, wIn, wOut, C)` (not across growing circuit families, `#1212` / `#5285`). Uniform strict
oracle PPT holds over `(κ, replyBound, Cset, req, state)` using the `noncomputable` unary-rank
`Decoder.finite (Fin n → Bool)` state encoding (`< 2 ^ n`). -/
theorem maliciousGMWAuthHybrid_handle_isOraclePPT (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    let codec := fun (_ : ℕ) (_ : Finset (Fin n)) =>
      WordCodec.ofDecoder (Decoder.finite (Fin n → Bool))
    let iI := WordInterface.net (authGMWPartyPort n)
    let iE := WordInterface.protocol (sfePartyPort n wIn wOut)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
    IsOraclePPTOn
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (maliciousGMWAuthHybrid n wIn wOut C) iI iE codec x.1 x.2.1 x.2.2) := by
  intro codec iI iE
  let decSt := Decoder.finite (Fin n → Bool)
  let encH := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
  let encQ := encFinite ((Fin n × SFEInput (BitString wIn)) ⊕ Unit)
  let tag : PPTParam n × (iE.Channel × List Bool) × List Bool →
      ((Fin n × SFEInput (BitString wIn)) ⊕ Unit) × (Fin n → Bool) :=
    fun x => (iE.decodeQuery x.2.1.1 x.2.1.2, decSt.decode x.2.2)
  have _ := WordInterface.computable_fixedDecodeQuery iE
  have _ := decSt.computableInPolyTime
  have htag : ComputableInPolyTime tag encH (encProd encQ (encFinite (Fin n → Bool))) := by
    realize_ppt [encH, encHandlerCall, tag]
  have hno : ∀ p : ((Fin n × SFEInput (BitString wIn)) ⊕ Unit) × (Fin n → Bool),
      OracleComp.QueriesSatisfy (NoCoins (Q := Fin n × AuthGMWInput n))
        (((maliciousGMWAuthHybrid n wIn wOut C 0 ∅).handle p.1).run p.2) :=
    fun p => queriesSatisfy_maliciousGMWAuthHybridHandle n wIn wOut C p.1 p.2
  let AR : ((Fin n × SFEInput (BitString wIn)) ⊕ Unit) × (Fin n → Bool) → Type :=
    fun p => protocolSpec n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Unit Unit p.1
  have hfinAR : ∀ p, Finite (AR p) := by
    have := finite_sfeOutput wOut
    rintro ⟨_ | _, _⟩ <;> dsimp [AR, protocolSpec] <;> infer_instance
  exact (wordHandle_isOraclePPT_of_noCoins (AR := AR) (St := Fin n → Bool) (authGMWPartyPort n)
    (fun p r => iE.reply p.1 r) tag htag
    (fun p => ((maliciousGMWAuthHybrid n wIn wOut C 0 ∅).handle p.1).run p.2) hno).congr
    fun _ _ _ _ => by
      dsimp only [tag, wordHandle, codec, iE, WordCodec.ofDecoder]
      rfl

/-! ### Lowered word-step PPT certificate for `maliciousGMWAuthSim` -/

private def unnarrowRealQ {n wIn M : ℕ} : GMWRealQTag n wIn M → GMWAuthRealQ n wIn
  | .inl p => .inl p
  | .inr (.inl ()) => .inr (.inl ())
  | .inr (.inr (.inl (i, xi))) => .inr (.inr (.inl (i, unnarrowInput xi)))
  | .inr (.inr (.inr qb)) => .inr (.inr (.inr (unnarrowBackQ qb)))

private theorem gmwSimCorruptOpenReply_unnarrow_eq {n wIn wOut M : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {a : AuthGMWState n}
    (hcap : a.cap = M) (i : Fin n) (w : ℕ) :
    gmwSimCorruptOpenReply (wIn := wIn) (wOut := wOut) C a i w =
      gmwSimCorruptOpenReply C a i (evalNarrowNat (narrowNat M w)) := by
  dsimp only [gmwSimCorruptOpenReply]
  rw [hcap]
  by_cases hw : w < M <;> simp [hw, evalNarrowNat_of_lt, narrowNat_lt_iff]

private theorem maliciousGMWAuthSim_handle_unnarrow_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (q : GMWAuthRealQ n wIn) (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) :
    ((maliciousGMWAuthSim n wIn wOut C κ Cset).handle q).run b =
      ((maliciousGMWAuthSim n wIn wOut C 0 Cset).handle
        (unnarrowRealQ (narrowRealQ n wIn (gmwCapVal n wIn wOut C) q))).run b := by
  let M := gmwCapVal n wIn wOut C
  have hsync_cap : ∀ st : SFEStatus n,
      (gmwSimSyncHonest C Cset st.submitted b.toAuthState).cap = M := fun _ => rfl
  dsimp only [maliciousGMWAuthSim, StateT.run]
  split_ifs with huniv
  · rcases q with _ | ⟨⟨⟩ | ⟨⟨i, x⟩ | bq⟩⟩ <;> try rfl
    · dsimp only [narrowRealQ, unnarrowRealQ]
      rw [onInput_unnarrow_eq (a := b.toAuthState) rfl]
      rfl
    · dsimp only [narrowRealQ, unnarrowRealQ]
      rw [onBackdoor_unnarrow_eq (a := b.toAuthState) rfl]
      rfl
  · rcases q with _ | ⟨⟨⟩ | ⟨⟨i, x⟩ | bq⟩⟩ <;> try rfl
    · dsimp only [narrowRealQ, unnarrowRealQ]
      split_ifs with hi
      · congr 1
        funext st
        have hin := onInput_unnarrow_eq (hsync_cap st) i x
        cases x with
        | queryOpen w =>
          dsimp only [narrowAuthInput, unnarrowInput]
          rw [gmwSimCorruptOpenReply_unnarrow_eq C (hsync_cap st) i w]
        | commitInput _ _ _ | gate _ _ | openTo _ _ | queryWire _ =>
          dsimp only [narrowAuthInput, unnarrowInput] at hin ⊢
          rw [hin]
      · rfl
    · dsimp only [narrowRealQ, unnarrowRealQ]
      congr 1
      funext st
      cases bq with
      | abort => rfl
      | deliverOpen w r =>
        dsimp only [narrowAuthBackQ, unnarrowBackQ]
        let a₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
        by_cases hw : w < M
        · rw [evalNarrowNat_of_lt hw]
        · have hw' : ¬ evalNarrowNat (narrowNat M w) < M := (narrowNat_lt_iff M w).not.mpr hw
          have hbk (u : ℕ) (hu : ¬ u < M) : (a₁.onBackdoor (.deliverOpen u r)).2 = a₁ := by
            dsimp only [AuthGMWState.onBackdoor]
            rw [hsync_cap st]
            simp [hu]
          have hop (u : ℕ) (hu : ¬ u < M) : a₁.opened u r = false :=
            b.toAuthState_inBounds.opened_ge u r (Nat.not_lt.mp hu)
          rw [hbk w hw, hbk _ hw', hop w hw, hop _ hw']
      | _ =>
        dsimp only
        rw [← onBackdoor_unnarrow_eq (hsync_cap st)]
        rfl

private theorem noCoins_gmwPollSFEStatus {n wIn wOut : ℕ} :
    OracleComp.QueriesSatisfy (NoCoins (Q := GMWAuthIdealQ n wIn))
      (gmwPollSFEStatus (n := n) (wIn := wIn) (wOut := wOut)) :=
  (OracleComp.QueriesSatisfy.query trivial).bind fun r => by
    rcases r with _ | (_ | _) <;> exact OracleComp.QueriesSatisfy.pure _

private theorem noCoins_gmwSimFlushCorruptAux {n wIn wOut : ℕ} (Cset : Finset (Fin n))
    (a : AuthGMWState n) (L : List (Fin n)) :
    OracleComp.QueriesSatisfy (NoCoins (Q := GMWAuthIdealQ n wIn))
      (gmwSimFlushCorruptAux (n := n) (wIn := wIn) (wOut := wOut) Cset a L) := by
  induction L with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons _ _ ih =>
    dsimp only [gmwSimFlushCorruptAux]
    split_ifs
    · exact (OracleComp.QueriesSatisfy.query trivial).bind fun _ => ih
    · exact ih

private theorem noCoins_gmwSimCorruptOpenReply {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (a : AuthGMWState n) (i : Fin n) (w : ℕ) :
    OracleComp.QueriesSatisfy (NoCoins (Q := GMWAuthIdealQ n wIn))
      (gmwSimCorruptOpenReply (n := n) (wIn := wIn) (wOut := wOut) C a i w) := by
  dsimp only [gmwSimCorruptOpenReply]
  split_ifs <;> try exact OracleComp.QueriesSatisfy.pure _
  exact (OracleComp.QueriesSatisfy.query trivial).bind fun r => by
    rcases r with (_ | ⟨_ | _⟩) | _ <;> exact OracleComp.QueriesSatisfy.pure _

private theorem noCoins_maliciousGMWAuthSim_handle {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (Cset : Finset (Fin n)) (qt : GMWRealQTag n wIn (gmwCapVal n wIn wOut C))
    (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) :
    OracleComp.QueriesSatisfy (NoCoins (Q := GMWAuthIdealQ n wIn))
      (((maliciousGMWAuthSim n wIn wOut C 0 Cset).handle (unnarrowRealQ qt)).run b) := by
  dsimp only [maliciousGMWAuthSim, StateT.run]
  split_ifs
  · rcases qt with _ | ⟨⟨⟩ | ⟨⟨_, _⟩ | _⟩⟩ <;> exact OracleComp.QueriesSatisfy.pure _
  · rcases qt with _ | ⟨⟨⟩ | ⟨⟨i, xi⟩ | qb⟩⟩ <;> try exact OracleComp.QueriesSatisfy.pure _
    · dsimp only [unnarrowRealQ]
      split_ifs <;> try exact OracleComp.QueriesSatisfy.pure _
      refine noCoins_gmwPollSFEStatus.bind fun _ => ?_
      cases xi <;> try exact OracleComp.QueriesSatisfy.pure _
      exact (noCoins_gmwSimCorruptOpenReply C _ _ _).bind fun _ =>
        OracleComp.QueriesSatisfy.pure _
    · dsimp only [unnarrowRealQ]
      refine noCoins_gmwPollSFEStatus.bind fun _ => ?_
      cases qb with
      | abort => exact (OracleComp.QueriesSatisfy.query trivial).bind fun _ =>
          OracleComp.QueriesSatisfy.pure _
      | deliverOpen _ _ =>
        refine OracleComp.QueriesSatisfy.bind ?_ fun _ => OracleComp.QueriesSatisfy.pure _
        dsimp only [unnarrowBackQ, gmwSimFlushCorrupt]
        split_ifs
        · exact (noCoins_gmwSimFlushCorruptAux Cset _ _).bind fun _ =>
            (OracleComp.QueriesSatisfy.query trivial).bind fun _ => OracleComp.QueriesSatisfy.pure _
        · exact (noCoins_gmwSimFlushCorruptAux Cset _ _).bind fun _ =>
            OracleComp.QueriesSatisfy.pure _
        · exact OracleComp.QueriesSatisfy.pure _
      | _ => exact OracleComp.QueriesSatisfy.pure _

/-- Single-activation lowered handler step certificate for `maliciousGMWAuthSim` at fixed
`(n, wIn, wOut, C)` (not across growing circuit families, `#1212` / `#5285`). Uniform strict
oracle PPT holds over `(κ, replyBound, Cset, req, state)` using the `noncomputable` unary-rank
`Decoder.finite` state encoding (`< Nat.card (BoundedAuthState n (gmwCapVal n wIn wOut C))`). -/
theorem maliciousGMWAuthSim_handle_isOraclePPT (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    let M := gmwCapVal n wIn wOut C
    let codec := fun (_ : ℕ) (_ : Finset (Fin n)) =>
      WordCodec.ofDecoder (Decoder.finite (BoundedAuthState n M))
    let iI := WordInterface.net (gmwAuthIdealNetPort n wIn wOut)
    let iE := WordInterface.net (gmwAuthRealNetPort n wIn wOut)
    IsOraclePPTOn
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (maliciousGMWAuthSim n wIn wOut C) iI iE codec x.1 x.2.1 x.2.2) := by
  intro M codec iI iE
  let realPort := gmwAuthRealNetPort n wIn wOut
  let decSt := Decoder.finite (BoundedAuthState n M)
  let encH := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
  let tag : PPTParam n × (iE.Channel × List Bool) × List Bool →
      Finset (Fin n) × GMWRealQTag n wIn M × BoundedAuthState n M :=
    fun x => (x.1.corrupted, narrowRealQ n wIn M (realPort.queryDecoder.decode x.2.1.2),
      decSt.decode x.2.2)
  have _ := computable_narrowRealQ n wIn wOut M
  have _ := decSt.computableInPolyTime
  have htag : ComputableInPolyTime tag encH
      (encProd (encFinite (Finset (Fin n)))
        (encProd (encFinite (GMWRealQTag n wIn M)) (encFinite (BoundedAuthState n M)))) := by
    realize_ppt [encH, encHandlerCall, tag]
  refine (wordHandle_isOraclePPT_of_noCoins (gmwAuthIdealNetPort n wIn wOut)
    (fun _ => realPort.reply) tag htag
    (fun p => ((maliciousGMWAuthSim n wIn wOut C 0 p.1).handle
      (unnarrowRealQ p.2.1)).run p.2.2)
    fun ⟨Cset, qt, b⟩ => noCoins_maliciousGMWAuthSim_handle C Cset qt b).congr
    fun x _ _ _ => by
      dsimp only [tag, wordHandle, codec, iE, WordInterface.net, realPort, WordCodec.ofDecoder]
      rw [← maliciousGMWAuthSim_handle_unnarrow_eq]
      rfl

end Cslib.Crypto.Protocols.UC
