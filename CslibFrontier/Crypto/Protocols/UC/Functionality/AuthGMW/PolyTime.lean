/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMWConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Polynomial-Time Codecs, Eliminators, and Query-Length Bounds for `fAuthGMW`

Provides reusable polynomial-time equivalence adapters, constructor eliminators, `inBounds`
computability lemmas, reply-key adapters, and query-encoding length bounds for `AuthGMWGateOp`,
`AuthGMWWireOp n`, `AuthGMWInput n`, and `AuthGMWBackQ n` (`AuthGMWConcrete.lean`), shared across
word-state UC constructions such as `AuthGMWFromHComMul.WordState` (`#1212`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWOutKey`,
  `Cslib.Crypto.Protocols.UC.authGMWOutKeyToOutput`: finite intermediate output key and map to
  `Option AuthGMWOutput`.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMWGateOp_elim_poly`,
  `Cslib.Crypto.Protocols.UC.authGMWWireOp_elim_poly`,
  `Cslib.Crypto.Protocols.UC.authGMWWireOp_cases_poly`,
  `Cslib.Crypto.Protocols.UC.authGMWInput_elim_poly`,
  `Cslib.Crypto.Protocols.UC.authGMWBackQ_elim_poly`: polynomial-time eliminators.
* `Cslib.Crypto.Protocols.UC.computable_authGMWGateOp_inBounds`,
  `Cslib.Crypto.Protocols.UC.computable_authGMWWireOp_inBounds`,
  `Cslib.Crypto.Protocols.UC.computable_authGMWWireOp_depsReady`,
  `Cslib.Crypto.Protocols.UC.computable_authGMWOutKeyToOutput`: `fun_prop` bounds/reply helpers.
* `Cslib.Crypto.Protocols.UC.length_encAuthGMWWireOp_gate_le`,
  `Cslib.Crypto.Protocols.UC.length_authGMWPartyPort_query_commitInput_le`,
  `Cslib.Crypto.Protocols.UC.length_authGMWPartyPort_query_gate_le`,
  `Cslib.Crypto.Protocols.UC.length_authGMWPartyPort_query_openTo_le`,
  `Cslib.Crypto.Protocols.UC.length_authGMWBackPort_query_deliverWire_le`,
  `Cslib.Crypto.Protocols.UC.length_authGMWBackPort_query_deliverOpen_le`: query-length bounds.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

@[fun_prop] theorem computable_authGMWInputEquiv (n : ℕ) [NeZero n] :
    ComputableInPolyTime (authGMWInputEquiv n) (authGMWInputPort n).query
      (encSum (encProd encNat (encProd (encFinEnum (Fin n)) encBool))
        (encSum (encProd encNat encAuthGMWGateOp)
          (encSum (encProd encNat (encFinEnum (Fin n))) (encSum encNat encNat)))) :=
  ComputableInPolyTime.of_eq fun _ => (authGMWInputPort_query_apply n _).symm

@[fun_prop] theorem computable_authGMWBackQEquiv (n : ℕ) [NeZero n] :
    ComputableInPolyTime (authGMWBackQEquiv n) (authGMWBackPort n).query
      (encOption
        (encSum
          (encSum (encProd encNat (encAuthGMWWireOp n)) (encProd encNat (encFinEnum (Fin n))))
          (encSum (encProd encNat (encAuthGMWWireOp n))
            (encProd encNat (encFinEnum (Fin n)))))) :=
  ComputableInPolyTime.of_eq fun _ => (authGMWBackPort_query_apply n _).symm

@[fun_prop] theorem computable_authGMWWireOp_input (n : ℕ) :
    ComputableInPolyTime (fun o : Fin n => (AuthGMWWireOp.input o : AuthGMWWireOp n))
      (encFinEnum (Fin n)) (encAuthGMWWireOp n) :=
  (ComputableInPolyTime.of_eq (encIn := encSum (encFinEnum (Fin n)) encAuthGMWGateOp)
    (encOut := encAuthGMWWireOp n) (f := (authGMWWireOpEquiv n).symm) fun _ => by
    simp [encAuthGMWWireOp]).comp (ComputableInPolyTime.sumInl _ _)

@[fun_prop] theorem computable_authGMWWireOp_gate (n : ℕ) :
    ComputableInPolyTime (fun g : AuthGMWGateOp => (AuthGMWWireOp.gate g : AuthGMWWireOp n))
      encAuthGMWGateOp (encAuthGMWWireOp n) :=
  (ComputableInPolyTime.of_eq (encIn := encSum (encFinEnum (Fin n)) encAuthGMWGateOp)
    (encOut := encAuthGMWWireOp n) (f := (authGMWWireOpEquiv n).symm) fun _ => by
    simp [encAuthGMWWireOp]).comp (ComputableInPolyTime.sumInr _ _)

/-- Polynomial-time equivalence adapter for `AuthGMWWireOp n`. -/
theorem computable_authGMWWireOpEquiv (n : ℕ) :
    ComputableInPolyTime (authGMWWireOpEquiv n) (encAuthGMWWireOp n)
      (encSum (encFinEnum (Fin n)) encAuthGMWGateOp) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Polynomial-time equivalence adapter for `AuthGMWGateOp`. -/
theorem computable_authGMWGateOpEquiv :
    ComputableInPolyTime authGMWGateOpEquiv encAuthGMWGateOp
      (encSum encBool (encSum encNat (encSum (encProd encNat encNat) (encProd encNat encNat)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Polynomial-time eliminator for `AuthGMWGateOp` with an arbitrary captured parameter `γ`. -/
theorem authGMWGateOp_elim_poly {γ δ : Type} {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {fC : γ → Bool → δ} {fN : γ → ℕ → δ} {fX : γ → ℕ × ℕ → δ} {fA : γ → ℕ × ℕ → δ}
    (hC : ComputableInPolyTime (fun p : γ × Bool => fC p.1 p.2) (encProd eg encBool) ed)
    (hN : ComputableInPolyTime (fun p : γ × ℕ => fN p.1 p.2) (encProd eg encNat) ed)
    (hX : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => fX p.1 p.2)
      (encProd eg (encProd encNat encNat)) ed)
    (hA : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => fA p.1 p.2)
      (encProd eg (encProd encNat encNat)) ed) :
    ComputableInPolyTime (fun p : γ × AuthGMWGateOp => match p.2 with
      | .const b => fC p.1 b
      | .not w₁ => fN p.1 w₁
      | .xor w₁ w₂ => fX p.1 (w₁, w₂)
      | .and w₁ w₂ => fA p.1 (w₁, w₂)) (encProd eg encAuthGMWGateOp) ed := by
  have h1 := ComputableInPolyTime.sumElimSnd hX hA
  have h2 := ComputableInPolyTime.sumElimSnd (left := fN)
    (right := fun g => Sum.elim (fX g) (fA g)) hN h1
  have h3 := ComputableInPolyTime.sumElimSnd (left := fC)
    (right := fun g => Sum.elim (fN g) (Sum.elim (fX g) (fA g))) hC h2
  have harg : ComputableInPolyTime (fun p : γ × AuthGMWGateOp => (p.1, authGMWGateOpEquiv p.2))
      (encProd eg encAuthGMWGateOp) _ :=
    (ComputableInPolyTime.fst _ _).prod (computable_authGMWGateOpEquiv.comp (.snd _ _))
  exact (h3.comp harg).of_enc_eq fun ⟨_, g⟩ => by cases g <;> rfl

/-- Polynomial-time two-branch eliminator for `AuthGMWWireOp n` with captured parameter `γ`. -/
theorem authGMWWireOp_elim_poly (n : ℕ) {γ δ : Type} {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {fI : γ → Fin n → δ} {fG : γ → AuthGMWGateOp → δ}
    (hI : ComputableInPolyTime (fun p : γ × Fin n => fI p.1 p.2)
      (encProd eg (encFinEnum (Fin n))) ed)
    (hG : ComputableInPolyTime (fun p : γ × AuthGMWGateOp => fG p.1 p.2)
      (encProd eg encAuthGMWGateOp) ed) :
    ComputableInPolyTime (fun p : γ × AuthGMWWireOp n => match p.2 with
      | .input owner => fI p.1 owner
      | .gate g => fG p.1 g) (encProd eg (encAuthGMWWireOp n)) ed := by
  have h := ComputableInPolyTime.sumElimSnd hI hG
  have harg : ComputableInPolyTime
      (fun p : γ × AuthGMWWireOp n => (p.1, authGMWWireOpEquiv n p.2))
      (encProd eg (encAuthGMWWireOp n)) _ :=
    (ComputableInPolyTime.fst _ _).prod ((computable_authGMWWireOpEquiv n).comp (.snd _ _))
  exact (h.comp harg).of_enc_eq fun ⟨_, op⟩ => by cases op <;> rfl

/-- Polynomial-time five-constructor eliminator for `AuthGMWWireOp n`. -/
theorem authGMWWireOp_cases_poly (n : ℕ) {γ δ : Type} {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {fI : γ → Fin n → δ} {fC : γ → Bool → δ} {fN : γ → ℕ → δ}
    {fX fA : γ → ℕ × ℕ → δ}
    (hI : ComputableInPolyTime (fun p : γ × Fin n => fI p.1 p.2)
      (encProd eg (encFinEnum (Fin n))) ed)
    (hC : ComputableInPolyTime (fun p : γ × Bool => fC p.1 p.2) (encProd eg encBool) ed)
    (hN : ComputableInPolyTime (fun p : γ × ℕ => fN p.1 p.2) (encProd eg encNat) ed)
    (hX : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => fX p.1 p.2)
      (encProd eg (encProd encNat encNat)) ed)
    (hA : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => fA p.1 p.2)
      (encProd eg (encProd encNat encNat)) ed) :
    ComputableInPolyTime (fun p : γ × AuthGMWWireOp n => match p.2 with
      | .input owner => fI p.1 owner
      | .gate (.const b) => fC p.1 b
      | .gate (.not w₁) => fN p.1 w₁
      | .gate (.xor w₁ w₂) => fX p.1 (w₁, w₂)
      | .gate (.and w₁ w₂) => fA p.1 (w₁, w₂))
      (encProd eg (encAuthGMWWireOp n)) ed :=
  (authGMWWireOp_elim_poly n
    (fG := fun x g => match g with
      | .const b => fC x b
      | .not w₁ => fN x w₁
      | .xor w₁ w₂ => fX x (w₁, w₂)
      | .and w₁ w₂ => fA x (w₁, w₂))
    hI (authGMWGateOp_elim_poly hC hN hX hA)).of_enc_eq
    fun ⟨_, op⟩ => by cases op with | input _ => rfl | gate g => cases g <;> rfl

/-- Polynomial-time eliminator for `AuthGMWInput n` over `(authGMWInputPort n).query`. -/
theorem authGMWInput_elim_poly (n : ℕ) [NeZero n] {γ δ : Type} {eg : γ ↪ List Bool}
    {ed : δ ↪ List Bool}
    (f0 : γ → ℕ × Fin n × Bool → δ) (f1 : γ → ℕ × AuthGMWGateOp → δ)
    (f2 : γ → ℕ × Fin n → δ) (f3 : γ → ℕ → δ) (f4 : γ → ℕ → δ)
    (h0 : ComputableInPolyTime (fun p : γ × (ℕ × Fin n × Bool) => f0 p.1 p.2)
      (encProd eg (encProd encNat (encProd (encFinEnum (Fin n)) encBool))) ed)
    (h1 : ComputableInPolyTime (fun p : γ × (ℕ × AuthGMWGateOp) => f1 p.1 p.2)
      (encProd eg (encProd encNat encAuthGMWGateOp)) ed)
    (h2 : ComputableInPolyTime (fun p : γ × (ℕ × Fin n) => f2 p.1 p.2)
      (encProd eg (encProd encNat (encFinEnum (Fin n)))) ed)
    (h3 : ComputableInPolyTime (fun p : γ × ℕ => f3 p.1 p.2) (encProd eg encNat) ed)
    (h4 : ComputableInPolyTime (fun p : γ × ℕ => f4 p.1 p.2) (encProd eg encNat) ed) :
    ComputableInPolyTime (fun p : γ × AuthGMWInput n => match p.2 with
      | .commitInput w o b => f0 p.1 (w, o, b)
      | .gate w g => f1 p.1 (w, g)
      | .openTo w r => f2 p.1 (w, r)
      | .queryWire w => f3 p.1 w
      | .queryOpen w => f4 p.1 w) (encProd eg (authGMWInputPort n).query) ed := by
  have s34 := ComputableInPolyTime.sumElimSnd h3 h4
  have s234 := ComputableInPolyTime.sumElimSnd (left := f2)
    (right := fun g => Sum.elim (f3 g) (f4 g)) h2 s34
  have s1234 := ComputableInPolyTime.sumElimSnd (left := f1)
    (right := fun g => Sum.elim (f2 g) (Sum.elim (f3 g) (f4 g))) h1 s234
  have s01234 := ComputableInPolyTime.sumElimSnd (left := f0)
    (right := fun g => Sum.elim (f1 g) (Sum.elim (f2 g) (Sum.elim (f3 g) (f4 g)))) h0 s1234
  have harg : ComputableInPolyTime (fun p : γ × AuthGMWInput n => (p.1, authGMWInputEquiv n p.2))
      (encProd eg (authGMWInputPort n).query) _ :=
    (ComputableInPolyTime.fst _ _).prod ((computable_authGMWInputEquiv n).comp (.snd _ _))
  exact (s01234.comp harg).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl

/-- Polynomial-time eliminator for `AuthGMWBackQ n` over `(authGMWBackPort n).query`. -/
theorem authGMWBackQ_elim_poly (n : ℕ) [NeZero n] {γ δ : Type} {eg : γ ↪ List Bool}
    {ed : δ ↪ List Bool}
    (f0 : γ → ℕ × AuthGMWWireOp n → δ) (f1 : γ → ℕ × Fin n → δ)
    (f2 : γ → ℕ × AuthGMWWireOp n → δ) (f3 : γ → ℕ × Fin n → δ) (f4 : γ → Unit → δ)
    (h0 : ComputableInPolyTime (fun p : γ × (ℕ × AuthGMWWireOp n) => f0 p.1 p.2)
      (encProd eg (encProd encNat (encAuthGMWWireOp n))) ed)
    (h1 : ComputableInPolyTime (fun p : γ × (ℕ × Fin n) => f1 p.1 p.2)
      (encProd eg (encProd encNat (encFinEnum (Fin n)))) ed)
    (h2 : ComputableInPolyTime (fun p : γ × (ℕ × AuthGMWWireOp n) => f2 p.1 p.2)
      (encProd eg (encProd encNat (encAuthGMWWireOp n))) ed)
    (h3 : ComputableInPolyTime (fun p : γ × (ℕ × Fin n) => f3 p.1 p.2)
      (encProd eg (encProd encNat (encFinEnum (Fin n)))) ed)
    (h4 : ComputableInPolyTime (fun p : γ × Unit => f4 p.1 p.2) (encProd eg encUnit) ed) :
    ComputableInPolyTime (fun p : γ × AuthGMWBackQ n => match p.2 with
      | .queryWire w op => f0 p.1 (w, op)
      | .queryOpen w r => f1 p.1 (w, r)
      | .deliverWire w op => f2 p.1 (w, op)
      | .deliverOpen w r => f3 p.1 (w, r)
      | .abort => f4 p.1 ()) (encProd eg (authGMWBackPort n).query) ed := by
  have s01 := ComputableInPolyTime.sumElimSnd h0 h1
  have s23 := ComputableInPolyTime.sumElimSnd h2 h3
  have s0123 := ComputableInPolyTime.sumElimSnd
    (left := fun g => Sum.elim (f0 g) (f1 g))
    (right := fun g => Sum.elim (f2 g) (f3 g)) s01 s23
  let Eopt := encSum
    (encSum (encProd encNat (encAuthGMWWireOp n)) (encProd encNat (encFinEnum (Fin n))))
    (encSum (encProd encNat (encAuthGMWWireOp n)) (encProd encNat (encFinEnum (Fin n))))
  have h4' : ComputableInPolyTime (fun p : γ × _ => f4 p.1 ()) (encProd eg (encOption Eopt)) ed :=
    h4.comp ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.const ()))
  have hOpt := (ComputableInPolyTime.snd eg (encOption Eopt)).optionElimWithInput
    (body := fun (p : γ × _) s => Sum.elim (Sum.elim (f0 p.1) (f1 p.1))
      (Sum.elim (f2 p.1) (f3 p.1)) s)
    h4' (s0123.comp ((ComputableInPolyTime.fst _ _).fst'.prod (.snd _ _)))
  have harg : ComputableInPolyTime (fun p : γ × AuthGMWBackQ n => (p.1, authGMWBackQEquiv n p.2))
      (encProd eg (authGMWBackPort n).query) (encProd eg (encOption Eopt)) :=
    (ComputableInPolyTime.fst _ _).prod ((computable_authGMWBackQEquiv n).comp (.snd _ _))
  exact (hOpt.comp harg).of_enc_eq fun ⟨_, q⟩ => by cases q <;> rfl

@[fun_prop] theorem computable_authGMWGateOp_inBounds {γ : Type} {eg : γ ↪ List Bool}
    {c : γ → ℕ} {g : γ → AuthGMWGateOp}
    (hc : ComputableInPolyTime c eg encNat)
    (hg : ComputableInPolyTime g eg encAuthGMWGateOp) :
    ComputableInPolyTime (fun x => (g x).inBounds (c x)) eg encBool := by
  let f : γ × AuthGMWGateOp → Bool := fun p => p.2.inBounds (c p.1)
  have hf : ComputableInPolyTime f (encProd eg encAuthGMWGateOp) encBool :=
    (authGMWGateOp_elim_poly
      (fC := fun _ _ => true) (fN := fun x w₁ => decide (w₁ < c x))
      (fX := fun x p => decide (p.1 < c x) && decide (p.2 < c x))
      (fA := fun x p => decide (p.1 < c x) && decide (p.2 < c x))
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)).of_enc_eq
      fun ⟨_, g'⟩ => by cases g' <;> rfl
  exact hf.comp (ComputableInPolyTime.id'.prod hg)

@[fun_prop] theorem computable_authGMWWireOp_inBounds (n : ℕ) {γ : Type} {eg : γ ↪ List Bool}
    {c : γ → ℕ} {op : γ → AuthGMWWireOp n}
    (hc : ComputableInPolyTime c eg encNat)
    (hop : ComputableInPolyTime op eg (encAuthGMWWireOp n)) :
    ComputableInPolyTime (fun x => (op x).inBounds (c x)) eg encBool := by
  let f : γ × AuthGMWWireOp n → Bool := fun p => p.2.inBounds (c p.1)
  have hf : ComputableInPolyTime f (encProd eg (encAuthGMWWireOp n)) encBool :=
    (authGMWWireOp_elim_poly n
      (fI := fun _ _ => true) (fG := fun x g => g.inBounds (c x))
      (by realize_ppt) (by realize_ppt)).of_enc_eq fun ⟨_, op'⟩ => by
        cases op' <;> rfl
  exact hf.comp (ComputableInPolyTime.id'.prod hop)

@[fun_prop] theorem computable_authGMWWireOp_depsReady (n : ℕ) {γ : Type} {eg : γ ↪ List Bool}
    {ready : γ → List ℕ} {op : γ → AuthGMWWireOp n}
    (hr : ComputableInPolyTime ready eg (encList encNat))
    (hop : ComputableInPolyTime op eg (encAuthGMWWireOp n)) :
    ComputableInPolyTime (fun x => (op x).depsReady (ready x)) eg encBool := by
  let f : List ℕ × AuthGMWWireOp n → Bool := fun p => p.2.depsReady p.1
  have hf : ComputableInPolyTime f (encProd (encList encNat) (encAuthGMWWireOp n)) encBool :=
    (authGMWWireOp_cases_poly n (γ := List ℕ) (δ := Bool)
      (eg := encList encNat) (ed := encBool)
      (fI := fun _ _ => true) (fC := fun _ _ => true)
      (fN := fun l w₁ => l.contains w₁)
      (fX := fun l q => l.contains q.1 && l.contains q.2)
      (fA := fun l q => l.contains q.1 && l.contains q.2)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt)).of_enc_eq fun ⟨_, op'⟩ => by
        cases op' with
        | input _ => rfl
        | gate g => cases g <;> rfl
  exact hf.comp (hr.prod hop)

/-- Intermediate sum key representing `Option AuthGMWOutput` with a standard polynomial-time
encoding. -/
abbrev AuthGMWOutKey : Type := Option (Unit ⊕ Option Bool)

/-- Convert an `AuthGMWOutKey` to `Option AuthGMWOutput`. -/
@[expose] def authGMWOutKeyToOutput : AuthGMWOutKey → Option AuthGMWOutput
  | none => none
  | some (.inl ()) => some .aborted
  | some (.inr none) => some .wireReady
  | some (.inr (some b)) => some (.opened b)

@[fun_prop] theorem computable_authGMWOutKeyToOutput (n : ℕ) [NeZero n] :
    ComputableInPolyTime authGMWOutKeyToOutput
      (encSilentOption (encSum encUnit (encSilentOption encBool))) (authGMWPartyPort n).reply :=
  .of_finite _

/-- Length lower bounds for `encAuthGMWWireOp n (.gate _)` operands. -/
theorem length_encAuthGMWWireOp_gate_le (n w₁ w₂ : ℕ) :
    (encNat w₁).length ≤ (encAuthGMWWireOp n (.gate (.not w₁))).length ∧
      (encNat w₁).length + (encNat w₂).length ≤
        (encAuthGMWWireOp n (.gate (.xor w₁ w₂))).length ∧
      (encNat w₁).length + (encNat w₂).length ≤
        (encAuthGMWWireOp n (.gate (.and w₁ w₂))).length := by
  refine ⟨?_, ?_, ?_⟩
  · change (encNat w₁).length ≤ (encSum (encFinEnum (Fin n)) (encSum encBool (encSum encNat
      (encSum (encProd encNat encNat) (encProd encNat encNat)))) (.inr (.inr (.inl w₁)))).length
    enc_len
  · change (encNat w₁).length + (encNat w₂).length ≤ (encSum (encFinEnum (Fin n))
      (encSum encBool (encSum encNat (encSum (encProd encNat encNat) (encProd encNat encNat))))
      (.inr (.inr (.inr (.inl (w₁, w₂)))))).length
    enc_len
  · change (encNat w₁).length + (encNat w₂).length ≤ (encSum (encFinEnum (Fin n))
      (encSum encBool (encSum encNat (encSum (encProd encNat encNat) (encProd encNat encNat))))
      (.inr (.inr (.inr (.inr (w₁, w₂)))))).length
    enc_len

/-- Wire-index query-length lower bound for `.commitInput`. -/
theorem length_authGMWPartyPort_query_commitInput_le (n : ℕ) [NeZero n] (i : Fin n) (w : ℕ)
    (owner : Fin n) (b : Bool) :
    (encNat w).length ≤ ((authGMWPartyPort n).query (i, .commitInput w owner b)).length := by
  change _ ≤ (encProd (encFinEnum (Fin n)) (authGMWInputPort n).query _).length
  rw [length_encProd, authGMWInputPort_query_apply]
  simp only [authGMWInputEquiv, Equiv.coe_fn_mk]
  enc_len

/-- Wire-index and gate-op query-length lower bounds for `.gate`. -/
theorem length_authGMWPartyPort_query_gate_le (n : ℕ) [NeZero n] (i : Fin n) (w : ℕ)
    (g : AuthGMWGateOp) :
    (encNat w).length ≤ ((authGMWPartyPort n).query (i, .gate w g)).length ∧
      (encAuthGMWGateOp g).length ≤ ((authGMWPartyPort n).query (i, .gate w g)).length := by
  constructor <;>
    · change _ ≤ (encProd (encFinEnum (Fin n)) (authGMWInputPort n).query _).length
      rw [length_encProd, authGMWInputPort_query_apply]
      simp only [authGMWInputEquiv, Equiv.coe_fn_mk]
      enc_len

/-- Wire-index query-length lower bound for `.openTo`. -/
theorem length_authGMWPartyPort_query_openTo_le (n : ℕ) [NeZero n] (i : Fin n) (w : ℕ)
    (r : Fin n) :
    2 * (encNat w).length ≤ ((authGMWPartyPort n).query (i, .openTo w r)).length := by
  change _ ≤ (encProd (encFinEnum (Fin n)) (authGMWInputPort n).query _).length
  rw [length_encProd, authGMWInputPort_query_apply]
  simp only [authGMWInputEquiv, Equiv.coe_fn_mk]
  enc_len

/-- Wire-index query-length lower bound for `.deliverWire`. -/
theorem length_authGMWBackPort_query_deliverWire_le (n : ℕ) [NeZero n] (w : ℕ)
    (op : AuthGMWWireOp n) :
    (encNat w).length ≤ ((authGMWBackPort n).query (.deliverWire w op)).length := by
  rw [authGMWBackPort_query_apply]
  simp only [authGMWBackQEquiv, Equiv.coe_fn_mk]
  enc_len [encSilentOption_some]

/-- Wire-index query-length lower bound for `.deliverOpen`. -/
theorem length_authGMWBackPort_query_deliverOpen_le (n : ℕ) [NeZero n] (w : ℕ) (r : Fin n) :
    (encNat w).length ≤ ((authGMWBackPort n).query (.deliverOpen w r)).length := by
  rw [authGMWBackPort_query_apply]
  simp only [authGMWBackQEquiv, Equiv.coe_fn_mk]
  enc_len [encSilentOption_some]

end Cslib.Crypto.Protocols.UC

end
