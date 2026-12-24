/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Party/Network Word Codecs and Oracle-PPT Helpers for `authGMW2HybridWord`

Defines the total `Decoder` codecs (`encAGMWPartyWordState`, `agmwPartyWordStateDecoder`,
`encAGMW2HybridWordState`, `agmw2HybridWordStateDecoder`), shared encoded-length bounds
(`length_encAGMWPartyWordState_setParty_le`, `length_hcomMulPartyPort_query_le`), and
polynomial-time / strict oracle-PPT step lemmas (`computable_agmwPartyStepInput`,
`oppt_agmwNetHandleWord`) for `AuthGMWFromHComMul.WordState` (#1212).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### State word codecs -/

/-- Total framed binary encoding and decoder for `AGMWPartyWordState`. -/
dec_structure encAGMWPartyWordState agmwPartyWordStateDecoder : AGMWPartyWordState where
  wireCmd : (Decoder.list (Decoder.nat.pair (authGMWWireOpDecoder 2))),
  inputVal : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  openVote : (Decoder.list (Decoder.nat.pair (WordPort.finDecoder 2))),
  zeroCommitted : Decoder.bool,
  started : (Decoder.list Decoder.nat),
  shareCommitted : (Decoder.list Decoder.nat),
  share : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  ready : (Decoder.list Decoder.nat),
  openStarted : (Decoder.list (Decoder.nat.pair (WordPort.finDecoder 2))),
  openSent : (Decoder.list (Decoder.nat.pair (WordPort.finDecoder 2))),
  opened : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  aborted : Decoder.bool

/-- Total framed binary encoding and decoder for `AGMW2HybridWordState`. -/
dec_structure encAGMW2HybridWordState agmw2HybridWordStateDecoder : AGMW2HybridWordState where
  party0 : agmwPartyWordStateDecoder, party1 : agmwPartyWordStateDecoder

/-! ### Polynomial-time helpers for party steps and wire operations -/

@[local fun_prop] private theorem computable_agmwDepsReady :
    ComputableInPolyTime (fun p : List ℕ × AuthGMWWireOp 2 => agmwDepsReady p.1 p.2)
      (encProd (encList encNat) (encAuthGMWWireOp 2)) encBool := by
  have h := authGMWWireOp_cases_poly 2 (γ := List ℕ) (δ := Bool)
    (eg := encList encNat) (ed := encBool)
    (fI := fun _ _ => true)
    (fC := fun _ _ => true)
    (fN := fun l w₁ => l.contains w₁)
    (fX := fun l q => l.contains q.1 && l.contains q.2)
    (fA := fun l q => l.contains q.1 && l.contains q.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact h.of_enc_eq fun ⟨r, op⟩ => by
    dsimp only
    cases op with
    | input _ => rfl
    | gate g => cases g <;> simp [agmwDepsReady]

/-- `agmwAsAnd` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwAsAnd :
    ComputableInPolyTime agmwAsAnd (encAuthGMWWireOp 2)
      (encSilentOption (encProd encNat encNat)) := by
  have h := authGMWWireOp_cases_poly 2
    (eg := encUnit) (ed := encSilentOption (encProd encNat encNat))
    (fI := fun _ _ => (none : Option (ℕ × ℕ)))
    (fC := fun _ _ => (none : Option (ℕ × ℕ)))
    (fN := fun _ _ => (none : Option (ℕ × ℕ)))
    (fX := fun _ _ => (none : Option (ℕ × ℕ)))
    (fA := fun _ q => some q)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact (h.comp ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun op => by
    cases op with
    | input _ => rfl
    | gate g => cases g <;> rfl

/-- `agmwSlotShare` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwSlotShare :
    ComputableInPolyTime agmwSlotShare encNat encNat := by realize_ppt [agmwSlotShare]

/-- `agmwSlotLocAnd` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwSlotLocAnd :
    ComputableInPolyTime agmwSlotLocAnd encNat encNat := by realize_ppt [agmwSlotLocAnd]

/-- `agmwSlotMulAB` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwSlotMulAB :
    ComputableInPolyTime agmwSlotMulAB encNat encNat := by realize_ppt [agmwSlotMulAB]

/-- `agmwSlotMulBA` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwSlotMulBA :
    ComputableInPolyTime agmwSlotMulBA encNat encNat := by realize_ppt [agmwSlotMulBA]

/-- `agmwSlotPad` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwSlotPad :
    ComputableInPolyTime (fun p : ℕ × Fin 2 => agmwSlotPad p.1 p.2)
      (encProd encNat (encFinEnum (Fin 2))) encNat := by
  realize_ppt [agmwSlotPad]

/-- `agmwMulAB` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwMulAB :
    ComputableInPolyTime agmwMulAB encNat encNat := by realize_ppt [agmwMulAB]

/-- `agmwMulBA` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwMulBA :
    ComputableInPolyTime agmwMulBA encNat encNat := by realize_ppt [agmwMulBA]

/-- `agmwMulPad` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwMulPad :
    ComputableInPolyTime (fun p : ℕ × Fin 2 => agmwMulPad p.1 p.2)
      (encProd encNat (encFinEnum (Fin 2))) encNat := by
  realize_ppt [agmwMulPad]

/-- `agmwSpecAB` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwSpecAB :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => agmwSpecAB p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encNat encNat)) encMulSpec := by
  realize_ppt [agmwSpecAB]

/-- `agmwSpecBA` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwSpecBA :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => agmwSpecBA p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encNat encNat)) encMulSpec := by
  realize_ppt [agmwSpecBA]

/-- `agmwSpecPad` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwSpecPad :
    ComputableInPolyTime (fun p : ℕ × Fin 2 => agmwSpecPad p.1 p.2)
      (encProd encNat (encFinEnum (Fin 2))) encMulSpec := by
  realize_ppt [agmwSpecPad, agmwSlotZero]

/-- `agmwLinAnd` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwLinAnd :
    ComputableInPolyTime agmwLinAnd encNat (encList encNat) := by realize_ppt [agmwLinAnd]

/-- `agmwLinOpen` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwLinOpen :
    ComputableInPolyTime (fun p : ℕ × Fin 2 => agmwLinOpen p.1 p.2)
      (encProd encNat (encFinEnum (Fin 2))) (encList encNat) := by
  realize_ppt [agmwLinOpen]

/-- `agmwGateOpen` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwGateOpen :
    ComputableInPolyTime
      (fun p : (Fin 2 × ℕ) × AuthGMWWireOp 2 => agmwGateOpen p.1.1 p.1.2 p.2)
      (encProd (encProd (encFinEnum (Fin 2)) encNat) (encAuthGMWWireOp 2))
      (encSilentOption (encProd (encList encNat) encBool)) := by
  let P := encProd (encFinEnum (Fin 2)) encNat
  let E := encSilentOption (encProd (encList encNat) encBool)
  have hfeq : ComputableInPolyTime (fun i : Fin 2 => decide (i = 0))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  have hconst : ComputableInPolyTime
      (fun q : (Fin 2 × ℕ) × Bool => if q.1.1 = 0 then q.2 else false)
      (encProd P encBool) encBool :=
    (ComputableInPolyTime.of_finite (fun x : Fin 2 × Bool => if x.1 = 0 then x.2 else false)).comp
      (by realize_ppt : ComputableInPolyTime (fun q : (Fin 2 × ℕ) × Bool => (q.1.1, q.2))
        (encProd P encBool) (encProd (encFinEnum (Fin 2)) encBool))
  have h := authGMWWireOp_cases_poly 2 (γ := Fin 2 × ℕ) (δ := Option (List ℕ × Bool))
    (eg := P) (ed := E)
    (fI := fun q owner => if q.1 = owner then none else some ([agmwSlotShare q.2], false))
    (fC := fun q b => some ([agmwSlotShare q.2], if q.1 = 0 then b else false))
    (fN := fun q w₁ => some ([agmwSlotShare q.2, agmwSlotShare w₁], decide (q.1 = 0)))
    (fX := fun q p =>
      some ([agmwSlotShare q.2, agmwSlotShare p.1, agmwSlotShare p.2], false))
    (fA := fun _ _ => (none : Option (List ℕ × Bool)))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact h.of_enc_eq fun ⟨⟨i, w⟩, op⟩ => by
    dsimp only [E]
    cases op with
    | input owner => by_cases hi : i = owner <;> simp [agmwGateOpen, hi]
    | gate g => cases g <;> simp [agmwGateOpen]

@[local fun_prop] private theorem computable_agmwLocalShareWord :
    ComputableInPolyTime
      (fun p : (Fin 2 × AGMWPartyWordState × ℕ) × AuthGMWWireOp 2 =>
        agmwLocalShareWord p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd (encFinEnum (Fin 2)) (encProd encAGMWPartyWordState encNat))
        (encAuthGMWWireOp 2)) encBool := by
  let P := encProd (encFinEnum (Fin 2)) (encProd encAGMWPartyWordState encNat)
  have h := authGMWWireOp_cases_poly 2 (γ := Fin 2 × AGMWPartyWordState × ℕ) (δ := Bool)
    (eg := P) (ed := encBool)
    (fI := fun q owner => if q.1 = owner then (q.2.1.inputVal.lookup q.2.2).getD false else false)
    (fC := fun q b => if q.1 = 0 then b else false)
    (fN := fun q w₁ =>
      if q.1 = 0 then !((q.2.1.share.lookup w₁).getD false)
      else (q.2.1.share.lookup w₁).getD false)
    (fX := fun q p =>
      (q.2.1.share.lookup p.1).getD false ^^ (q.2.1.share.lookup p.2).getD false)
    (fA := fun _ _ => false)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact h.of_enc_eq fun ⟨⟨i, st, w⟩, op⟩ => by
    dsimp only
    cases op with
    | input owner => by_cases hi : i = owner <;> simp [agmwLocalShareWord, hi]
    | gate g => cases g <;> simp [agmwLocalShareWord]

@[local fun_prop] private theorem computable_authGMWWireOp_eq :
    ComputableInPolyTime (fun p : AuthGMWWireOp 2 × AuthGMWWireOp 2 => decide (p.1 = p.2))
      (encProd (encAuthGMWWireOp 2) (encAuthGMWWireOp 2)) encBool := by
  let toSum : AuthGMWWireOp 2 → Fin 2 ⊕ (Bool ⊕ (ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ)))) :=
    fun op => Sum.map id authGMWGateOpEquiv (authGMWWireOpEquiv 2 op)
  let E := encSum (encFinEnum (Fin 2))
    (encSum encBool (encSum encNat (encSum (encProd encNat encNat) (encProd encNat encNat))))
  have h1 : ComputableInPolyTime toSum (encAuthGMWWireOp 2) E :=
    ComputableInPolyTime.of_eq fun op => by
      cases op with
      | input _ => rfl
      | gate g => cases g <;> rfl
  have h2 : ComputableInPolyTime
      (fun p : (Fin 2 ⊕ (Bool ⊕ (ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))))) ×
          (Fin 2 ⊕ (Bool ⊕ (ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))))) => decide (p.1 = p.2))
      (encProd E E) encBool := by
    realize_ppt
  have hiff : ∀ a b : AuthGMWWireOp 2, toSum a = toSum b ↔ a = b := by
    intro a b; constructor
    · intro h
      dsimp only [toSum, authGMWWireOpEquiv, authGMWGateOpEquiv] at h
      cases a with
      | input _ =>
        cases b with
        | input _ => simpa using h
        | gate g => cases g <;> simp at h
      | gate ga =>
        cases b with
        | input _ => cases ga <;> simp at h
        | gate gb => cases ga <;> cases gb <;> simp at h <;> simp_all
    · rintro rfl; rfl
  exact (h2.comp ((h1.comp (.fst _ _)).prod (h1.comp (.snd _ _)))).of_enc_eq
    fun p : AuthGMWWireOp 2 × AuthGMWWireOp 2 =>
      congrArg encBool (by simp [hiff])

/-- `agmwExtractMulShare` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwExtractMulShare :
    ComputableInPolyTime agmwExtractMulShare (encSilentOption encHComMulOutput)
      (encSilentOption encBool) := by
  have helim := encHComMulOutput_elim_polyTime
    (encP := encUnit) (encE := encSilentOption encBool)
    (g0 := fun _ : Unit × ℕ => (none : Option Bool))
    (g1 := fun _ : Unit × (List ℕ × Bool) => (none : Option Bool))
    (g2 := fun _ : Unit × (Fin 2 × ℕ × ℕ × ℕ) => (none : Option Bool))
    (g3 := fun x : Unit × (ℕ × Bool) => some x.2.2)
    (g4 := fun _ : Unit × Unit => (none : Option Bool))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hsub : ComputableInPolyTime
      (fun p : Option HComMulOutput × HComMulOutput =>
        encHComMulOutput_elim p.2 (fun _ => none) (fun _ => none) (fun _ => none)
          (fun y => some y.2) (fun _ => none))
      (encProd (encSilentOption encHComMulOutput) encHComMulOutput) (encSilentOption encBool) :=
    helim.comp ((ComputableInPolyTime.const ()).prod (.snd _ _))
  exact (ComputableInPolyTime.optionElimWithInput
    (value := id) (fallback := fun _ => (none : Option Bool))
    (body := fun (_ : Option HComMulOutput) (x : HComMulOutput) =>
      encHComMulOutput_elim x (fun _ => none) (fun _ => none) (fun _ => none)
        (fun y => some y.2) (fun _ => none))
    (.id' (encIn := encSilentOption encHComMulOutput))
    (ComputableInPolyTime.const (none : Option Bool)) hsub).of_enc_eq fun o => by
      cases o with | none => rfl | some x => cases x <;> rfl

/-- `agmwExtractOpened` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwExtractOpened :
    ComputableInPolyTime agmwExtractOpened (encSilentOption encHComMulOutput)
      (encSilentOption encBool) := by
  have helim := encHComMulOutput_elim_polyTime
    (encP := encUnit) (encE := encSilentOption encBool)
    (g0 := fun _ : Unit × ℕ => (none : Option Bool))
    (g1 := fun x : Unit × (List ℕ × Bool) => some x.2.2)
    (g2 := fun _ : Unit × (Fin 2 × ℕ × ℕ × ℕ) => (none : Option Bool))
    (g3 := fun _ : Unit × (ℕ × Bool) => (none : Option Bool))
    (g4 := fun _ : Unit × Unit => (none : Option Bool))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hsub : ComputableInPolyTime
      (fun p : Option HComMulOutput × HComMulOutput =>
        encHComMulOutput_elim p.2 (fun _ => none) (fun y => some y.2) (fun _ => none)
          (fun _ => none) (fun _ => none))
      (encProd (encSilentOption encHComMulOutput) encHComMulOutput) (encSilentOption encBool) :=
    helim.comp ((ComputableInPolyTime.const ()).prod (.snd _ _))
  exact (ComputableInPolyTime.optionElimWithInput
    (value := id) (fallback := fun _ => (none : Option Bool))
    (body := fun (_ : Option HComMulOutput) (x : HComMulOutput) =>
      encHComMulOutput_elim x (fun _ => none) (fun y => some y.2) (fun _ => none)
        (fun _ => none) (fun _ => none))
    (.id' (encIn := encSilentOption encHComMulOutput))
    (ComputableInPolyTime.const (none : Option Bool)) hsub).of_enc_eq fun o => by
      cases o with | none => rfl | some x => cases x <;> rfl

private def hcomMulCheckAnd (o : Option HComMulOutput) (s : Fin 2) (w₁ w₂ d : ℕ) : Bool :=
  match o with
  | some (.andVerified s' w₁' w₂' d') =>
    decide (s' = s ∧ w₁' = w₁ ∧ w₂' = w₂ ∧ d' = d)
  | _ => false

private def hcomMulCheckOpen (o : Option HComMulOutput) (ids : List ℕ) (exp : Bool) : Bool :=
  match o with
  | some (.openedLin ids' b') => decide (ids' = ids ∧ b' = exp)
  | _ => false

private def hcomMulCheckCommit (o : Option HComMulOutput) (id : ℕ) : Bool :=
  match o with
  | some (.committed id') => decide (id' = id)
  | _ => false

@[local fun_prop] private theorem computable_hcomMulCheckAnd :
    ComputableInPolyTime
      (fun p : Option HComMulOutput × (Fin 2 × ℕ × ℕ × ℕ) =>
        match p.2 with
        | (s, w₁, w₂, d) => hcomMulCheckAnd p.1 s w₁ w₂ d)
      (encProd (encSilentOption encHComMulOutput)
        (encProd (encFinEnum (Fin 2)) (encProd encNat (encProd encNat encNat)))) encBool := by
  let Q := encProd (encFinEnum (Fin 2)) (encProd encNat (encProd encNat encNat))
  have helim := encHComMulOutput_elim_polyTime
    (encP := Q) (encE := encBool)
    (g0 := fun _ : (Fin 2 × ℕ × ℕ × ℕ) × ℕ => false)
    (g1 := fun _ : (Fin 2 × ℕ × ℕ × ℕ) × (List ℕ × Bool) => false)
    (g2 := fun q : (Fin 2 × ℕ × ℕ × ℕ) × (Fin 2 × ℕ × ℕ × ℕ) => decide (q.2 = q.1))
    (g3 := fun _ : (Fin 2 × ℕ × ℕ × ℕ) × (ℕ × Bool) => false)
    (g4 := fun _ : (Fin 2 × ℕ × ℕ × ℕ) × Unit => false)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hsub : ComputableInPolyTime
      (fun p : (Option HComMulOutput × (Fin 2 × ℕ × ℕ × ℕ)) × HComMulOutput =>
        encHComMulOutput_elim p.2 (fun _ => false) (fun _ => false)
          (fun y => decide (y = p.1.2)) (fun _ => false) (fun _ => false))
      (encProd (encProd (encSilentOption encHComMulOutput) Q) encHComMulOutput) encBool :=
    helim.comp (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _))
  exact (ComputableInPolyTime.optionElimWithInput
    (value := Prod.fst) (fallback := fun _ => false)
    (body := fun (p : Option HComMulOutput × (Fin 2 × ℕ × ℕ × ℕ)) (x : HComMulOutput) =>
      encHComMulOutput_elim x (fun _ => false) (fun _ => false)
        (fun y => decide (y = p.2)) (fun _ => false) (fun _ => false))
    (.fst (encSilentOption encHComMulOutput) Q)
    (ComputableInPolyTime.const false) hsub).of_enc_eq fun ⟨o, a, b, c, d⟩ =>
      congrArg encBool (by cases o with | none => rfl | some x => cases x <;> rfl)

@[local fun_prop] private theorem computable_hcomMulCheckOpen :
    ComputableInPolyTime
      (fun p : Option HComMulOutput × (List ℕ × Bool) => hcomMulCheckOpen p.1 p.2.1 p.2.2)
      (encProd (encSilentOption encHComMulOutput) (encProd (encList encNat) encBool)) encBool := by
  let Q := encProd (encList encNat) encBool
  have helim := encHComMulOutput_elim_polyTime
    (encP := Q) (encE := encBool)
    (g0 := fun _ : (List ℕ × Bool) × ℕ => false)
    (g1 := fun q : (List ℕ × Bool) × (List ℕ × Bool) => decide (q.2 = q.1))
    (g2 := fun _ : (List ℕ × Bool) × (Fin 2 × ℕ × ℕ × ℕ) => false)
    (g3 := fun _ : (List ℕ × Bool) × (ℕ × Bool) => false)
    (g4 := fun _ : (List ℕ × Bool) × Unit => false)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hsub : ComputableInPolyTime
      (fun p : (Option HComMulOutput × (List ℕ × Bool)) × HComMulOutput =>
        encHComMulOutput_elim p.2 (fun _ => false) (fun y => decide (y = p.1.2))
          (fun _ => false) (fun _ => false) (fun _ => false))
      (encProd (encProd (encSilentOption encHComMulOutput) Q) encHComMulOutput) encBool :=
    helim.comp (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _))
  exact (ComputableInPolyTime.optionElimWithInput
    (value := Prod.fst) (fallback := fun _ => false)
    (body := fun (p : Option HComMulOutput × (List ℕ × Bool)) (x : HComMulOutput) =>
      encHComMulOutput_elim x (fun _ => false) (fun y => decide (y = p.2))
        (fun _ => false) (fun _ => false) (fun _ => false))
    (.fst (encSilentOption encHComMulOutput) Q)
    (ComputableInPolyTime.const false) hsub).of_enc_eq fun ⟨o, ids, exp⟩ =>
      congrArg encBool (by cases o with | none => rfl | some x => cases x <;> rfl)

@[local fun_prop] private theorem computable_hcomMulCheckCommit :
    ComputableInPolyTime
      (fun p : Option HComMulOutput × ℕ => hcomMulCheckCommit p.1 p.2)
      (encProd (encSilentOption encHComMulOutput) encNat) encBool := by
  have helim := encHComMulOutput_elim_polyTime
    (encP := encNat) (encE := encBool)
    (g0 := fun q : ℕ × ℕ => decide (q.2 = q.1))
    (g1 := fun _ : ℕ × (List ℕ × Bool) => false)
    (g2 := fun _ : ℕ × (Fin 2 × ℕ × ℕ × ℕ) => false)
    (g3 := fun _ : ℕ × (ℕ × Bool) => false)
    (g4 := fun _ : ℕ × Unit => false)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hsub : ComputableInPolyTime
      (fun p : (Option HComMulOutput × ℕ) × HComMulOutput =>
        encHComMulOutput_elim p.2 (fun y => decide (y = p.1.2)) (fun _ => false)
          (fun _ => false) (fun _ => false) (fun _ => false))
      (encProd (encProd (encSilentOption encHComMulOutput) encNat) encHComMulOutput) encBool :=
    helim.comp (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _))
  exact (ComputableInPolyTime.optionElimWithInput
    (value := Prod.fst) (fallback := fun _ => false)
    (body := fun (p : Option HComMulOutput × ℕ) (x : HComMulOutput) =>
      encHComMulOutput_elim x (fun y => decide (y = p.2)) (fun _ => false)
        (fun _ => false) (fun _ => false) (fun _ => false))
    (.fst (encSilentOption encHComMulOutput) encNat)
    (ComputableInPolyTime.const false) hsub).of_enc_eq fun ⟨o, id⟩ =>
      congrArg encBool (by cases o with | none => rfl | some x => cases x <;> rfl)

private theorem computable_agmwPartyStepInputKey {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime
      (fun p : ((PPTParam 2 × AGMWPartyWordState) × Fin 2) × AuthGMWInput 2 =>
        match p.2 with
        | .commitInput w o b =>
          (none,
            if (decide (w < cap p.1.1.1.secParam) && (p.1.1.2.wireCmd.lookup w).isNone) = true then
              { p.1.1.2 with
                wireCmd := (w, .input o) :: p.1.1.2.wireCmd
                inputVal := if p.1.2 = o then (w, b) :: p.1.1.2.inputVal else p.1.1.2.inputVal }
            else p.1.1.2)
        | .gate w g =>
          (none,
            if (decide (w < cap p.1.1.1.secParam) && g.inBounds (cap p.1.1.1.secParam) &&
                (p.1.1.2.wireCmd.lookup w).isNone) = true then
              { p.1.1.2 with wireCmd := (w, .gate g) :: p.1.1.2.wireCmd }
            else p.1.1.2)
        | .openTo w r =>
          (none, if decide (w < cap p.1.1.1.secParam) = true then
            { p.1.1.2 with openVote := (w, r) :: p.1.1.2.openVote } else p.1.1.2)
        | .queryWire w =>
          (if (decide (w < cap p.1.1.1.secParam) && p.1.1.2.ready.contains w) = true then
              some (.inr none)
            else if p.1.1.2.aborted = true then some (.inl ()) else none, p.1.1.2)
        | .queryOpen w =>
          (if (decide (w < cap p.1.1.1.secParam) && (p.1.1.2.opened.lookup w).isSome) = true then
              (p.1.1.2.opened.lookup w).elim none fun b => some (.inr (some b))
            else if p.1.1.2.aborted = true then some (.inl ()) else none, p.1.1.2) :
        ((PPTParam 2 × AGMWPartyWordState) × Fin 2) × AuthGMWInput 2 →
          AuthGMWOutKey × AGMWPartyWordState)
      (encProd (encProd (encProd (encPPTParam 2) encAGMWPartyWordState) (encFinEnum (Fin 2)))
        (authGMWInputPort 2).query)
      (encProd (encSilentOption (encSum encUnit (encSilentOption encBool)))
        encAGMWPartyWordState) := by
  let G := encProd (encProd (encPPTParam 2) encAGMWPartyWordState) (encFinEnum (Fin 2))
  have hlt : ComputableInPolyTime (fun p : PPTParam 2 × ℕ => decide (p.2 < cap p.1.secParam))
      (encProd (encPPTParam 2) encNat) encBool :=
    ComputableInPolyTime.binary_lt' (by realize_ppt) (hcap.comp (by realize_ppt))
  refine (authGMWInput_elim_poly 2
    (δ := AuthGMWOutKey × AGMWPartyWordState) (eg := G)
    (ed := encProd (encSilentOption (encSum encUnit (encSilentOption encBool)))
      encAGMWPartyWordState)
    (fun (q : (PPTParam 2 × AGMWPartyWordState) × Fin 2) (x : ℕ × Fin 2 × Bool) =>
      ((none : AuthGMWOutKey),
      if (decide (x.1 < cap q.1.1.secParam) && (q.1.2.wireCmd.lookup x.1).isNone) = true then
        { q.1.2 with
          wireCmd := (x.1, .input x.2.1) :: q.1.2.wireCmd
          inputVal := if q.2 = x.2.1 then (x.1, x.2.2) :: q.1.2.inputVal else q.1.2.inputVal }
      else q.1.2))
    (fun (q : (PPTParam 2 × AGMWPartyWordState) × Fin 2) (x : ℕ × AuthGMWGateOp) =>
      ((none : AuthGMWOutKey),
      if (decide (x.1 < cap q.1.1.secParam) && x.2.inBounds (cap q.1.1.secParam) &&
          (q.1.2.wireCmd.lookup x.1).isNone) = true then
        { q.1.2 with wireCmd := (x.1, .gate x.2) :: q.1.2.wireCmd }
      else q.1.2))
    (fun (q : (PPTParam 2 × AGMWPartyWordState) × Fin 2) (x : ℕ × Fin 2) =>
      ((none : AuthGMWOutKey),
      if decide (x.1 < cap q.1.1.secParam) = true then
        { q.1.2 with openVote := (x.1, x.2) :: q.1.2.openVote }
      else q.1.2))
    (fun (q : (PPTParam 2 × AGMWPartyWordState) × Fin 2) (w : ℕ) =>
      (if (decide (w < cap q.1.1.secParam) && q.1.2.ready.contains w) = true then
          (some (.inr none) : AuthGMWOutKey)
        else if q.1.2.aborted = true then (some (.inl ()) : AuthGMWOutKey)
        else (none : AuthGMWOutKey), q.1.2))
    (fun (q : (PPTParam 2 × AGMWPartyWordState) × Fin 2) (w : ℕ) =>
      (if (decide (w < cap q.1.1.secParam) && (q.1.2.opened.lookup w).isSome) = true then
          (q.1.2.opened.lookup w).elim (none : AuthGMWOutKey) fun b => some (.inr (some b))
        else if q.1.2.aborted = true then (some (.inl ()) : AuthGMWOutKey)
        else (none : AuthGMWOutKey), q.1.2))
    (by have _ := hlt.comp ((by realize_ppt) : ComputableInPolyTime
        (fun p : ((PPTParam 2 × AGMWPartyWordState) × Fin 2) × (ℕ × Fin 2 × Bool) =>
          (p.1.1.1, p.2.1))
        (encProd G (encProd encNat (encProd (encFinEnum (Fin 2)) encBool)))
        (encProd (encPPTParam 2) encNat))
        realize_ppt)
    (by have _ := hlt.comp ((by realize_ppt) : ComputableInPolyTime
        (fun p : ((PPTParam 2 × AGMWPartyWordState) × Fin 2) × (ℕ × AuthGMWGateOp) =>
          (p.1.1.1, p.2.1))
        (encProd G (encProd encNat encAuthGMWGateOp)) (encProd (encPPTParam 2) encNat))
        realize_ppt)
    (by have _ := hlt.comp ((by realize_ppt) : ComputableInPolyTime
        (fun p : ((PPTParam 2 × AGMWPartyWordState) × Fin 2) × (ℕ × Fin 2) => (p.1.1.1, p.2.1))
        (encProd G (encProd encNat (encFinEnum (Fin 2)))) (encProd (encPPTParam 2) encNat))
        realize_ppt)
    (by have _ := hlt.comp ((by realize_ppt) : ComputableInPolyTime
        (fun p : ((PPTParam 2 × AGMWPartyWordState) × Fin 2) × ℕ => (p.1.1.1, p.2))
        (encProd G encNat) (encProd (encPPTParam 2) encNat))
        realize_ppt)
    (by have _ := hlt.comp ((by realize_ppt) : ComputableInPolyTime
        (fun p : ((PPTParam 2 × AGMWPartyWordState) × Fin 2) × ℕ => (p.1.1.1, p.2))
        (encProd G encNat) (encProd (encPPTParam 2) encNat))
        realize_ppt)).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl

/-- Reading party `i`'s word state from `AGMW2HybridWordState` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwPartyList :
    ComputableInPolyTime (fun p : AGMW2HybridWordState × Fin 2 => p.1.partyList p.2)
      (encProd encAGMW2HybridWordState (encFinEnum (Fin 2))) encAGMWPartyWordState := by
  have _ : ComputableInPolyTime (fun i : Fin 2 => decide (i = 0))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  realize_ppt [AGMW2HybridWordState.partyList]

/-- Updating party `i`'s word state in `AGMW2HybridWordState` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwSetParty :
    ComputableInPolyTime
      (fun p : (AGMW2HybridWordState × Fin 2) × AGMWPartyWordState => p.1.1.setParty p.1.2 p.2)
      (encProd (encProd encAGMW2HybridWordState (encFinEnum (Fin 2))) encAGMWPartyWordState)
      encAGMW2HybridWordState := by
  have _ : ComputableInPolyTime (fun i : Fin 2 => decide (i = 0))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  realize_ppt [AGMW2HybridWordState.setParty]

/-- `agmwSetReadyWord` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwSetReadyWord :
    ComputableInPolyTime (fun p : (Finset (Fin 2) × ℕ) × AGMW2HybridWordState =>
        agmwSetReadyWord p.1.1 p.1.2 p.2)
      (encProd (encProd (encFinite (Finset (Fin 2))) encNat) encAGMW2HybridWordState)
      encAGMW2HybridWordState := by
  realize_ppt [agmwSetReadyWord]

/-- `agmwSetAbortWord` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwSetAbortWord :
    ComputableInPolyTime (fun p : Finset (Fin 2) × AGMW2HybridWordState =>
        agmwSetAbortWord p.1 p.2)
      (encProd (encFinite (Finset (Fin 2))) encAGMW2HybridWordState)
      encAGMW2HybridWordState := by
  realize_ppt [agmwSetAbortWord]

/-- `agmwStartWireGuardWord` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwStartWireGuardWord :
    ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × AuthGMWWireOp 2) =>
        agmwStartWireGuardWord p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encNat encAGMWPartyWordState) (encProd encNat (encAuthGMWWireOp 2)))
      encBool := by
  let E := encProd (encProd encNat encAGMWPartyWordState) (encProd encNat (encAuthGMWWireOp 2))
  have hlt : ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × AuthGMWWireOp 2) => decide (p.2.1 < p.1.1))
      E encBool :=
    ComputableInPolyTime.binary_lt' (by realize_ppt) (by realize_ppt)
  realize_ppt [agmwStartWireGuardWord]

/-- `agmwFinishAndGuardWord` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwFinishAndGuardWord :
    ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × ℕ => agmwFinishAndGuardWord p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encAGMWPartyWordState) encNat) encBool := by
  let E := encProd (encProd encNat encAGMWPartyWordState) encNat
  have hlt : ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × ℕ => decide (p.2 < p.1.1)) E encBool :=
    ComputableInPolyTime.binary_lt' (by realize_ppt) (by realize_ppt)
  realize_ppt [agmwFinishAndGuardWord]

/-- `agmwFinalizeGuardWord` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwFinalizeGuardWord :
    ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × AuthGMWWireOp 2) =>
        agmwFinalizeGuardWord p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encNat encAGMWPartyWordState) (encProd encNat (encAuthGMWWireOp 2)))
      encBool := by
  let E := encProd (encProd encNat encAGMWPartyWordState) (encProd encNat (encAuthGMWWireOp 2))
  have hlt : ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × AuthGMWWireOp 2) => decide (p.2.1 < p.1.1))
      E encBool :=
    ComputableInPolyTime.binary_lt' (by realize_ppt) (by realize_ppt)
  realize_ppt [agmwFinalizeGuardWord]

/-- Encoding `((c, p), (w, r))` of the arguments of the opening guards
`agmwStartOpenGuardWord`, `agmwSendOpenGuardWord`, and `agmwFinalizeOpenGuardWord`. -/
abbrev encAGMWOpenGuardArg : (ℕ × AGMWPartyWordState) × (ℕ × Fin 2) ↪ List Bool :=
  encProd (encProd encNat encAGMWPartyWordState) (encProd encNat (encFinEnum (Fin 2)))

private theorem computable_agmwOpenGuard_lt :
    ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × Fin 2) => decide (p.2.1 < p.1.1))
      encAGMWOpenGuardArg
      encBool :=
  ComputableInPolyTime.binary_lt' (by realize_ppt) (by realize_ppt)

/-- `agmwStartOpenGuardWord` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwStartOpenGuardWord :
    ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × Fin 2) =>
        agmwStartOpenGuardWord p.1.1 p.1.2 p.2.1 p.2.2)
      encAGMWOpenGuardArg
      encBool := by
  have _ := computable_agmwOpenGuard_lt
  realize_ppt [agmwStartOpenGuardWord]

/-- `agmwSendOpenGuardWord` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwSendOpenGuardWord :
    ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × Fin 2) =>
        agmwSendOpenGuardWord p.1.1 p.1.2 p.2.1 p.2.2)
      encAGMWOpenGuardArg
      encBool := by
  have _ := computable_agmwOpenGuard_lt
  realize_ppt [agmwSendOpenGuardWord]

/-- `agmwFinalizeOpenGuardWord` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwFinalizeOpenGuardWord :
    ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × Fin 2) =>
        agmwFinalizeOpenGuardWord p.1.1 p.1.2 p.2.1 p.2.2)
      encAGMWOpenGuardArg
      encBool := by
  have _ := computable_agmwOpenGuard_lt
  realize_ppt [agmwFinalizeOpenGuardWord]

/-- `AGMWPartyWordState.stepInput` is computable in polynomial time over word ports. -/
theorem computable_agmwPartyStepInput {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime
      (fun x : (Fin 2 × AuthGMWInput 2) × (PPTParam 2 × AGMWPartyWordState) =>
        let (i, inp) := x.1
        let (p, st) := x.2
        st.stepInput (cap p.secParam) i inp)
      (encProd (authGMWPartyPort 2).query (encProd (encPPTParam 2) encAGMWPartyWordState))
      (encProd (authGMWPartyPort 2).reply encAGMWPartyWordState) := by
  have hstep := computable_agmwPartyStepInputKey hcap
  have hwrap : ComputableInPolyTime
      (fun p : (Fin 2 × AuthGMWInput 2) × (PPTParam 2 × AGMWPartyWordState) =>
        ((p.2, p.1.1), p.1.2))
      (encProd (authGMWPartyPort 2).query (encProd (encPPTParam 2) encAGMWPartyWordState))
      (encProd (encProd (encProd (encPPTParam 2) encAGMWPartyWordState) (encFinEnum (Fin 2)))
        (authGMWInputPort 2).query) := by
    realize_ppt
  have hmap : ComputableInPolyTime
      (fun r : AuthGMWOutKey × AGMWPartyWordState => (authGMWOutKeyToOutput r.1, r.2))
      (encProd (encSilentOption (encSum encUnit (encSilentOption encBool)))
        encAGMWPartyWordState)
      (encProd (authGMWPartyPort 2).reply encAGMWPartyWordState) := by
    realize_ppt
  refine (hmap.comp (hstep.comp hwrap)).of_enc_eq fun ⟨⟨i, x⟩, ⟨p, st⟩⟩ => congrArg _ ?_
  cases x <;> dsimp only [Function.comp_def, AGMWPartyWordState.stepInput, authGMWOutKeyToOutput]
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs
    · cases st.opened.lookup _ <;> rfl
    · rfl
    · rfl

/-! ### Oracle-PPT network handlers via structured call contexts -/

private theorem oppt_qsub {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {qi : α → Fin 2} {qx : α → HComMulInput}
    {k : α → Option HComMulOutput → ProbOracleComp AGMWSubSpec γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin 2)))
    (hqx : ComputableInPolyTime qx ea encHComMulInput)
    (hk : IsOraclePPTOn (encProd ea hcomMulPartyPort.reply) ec fun p =>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) (lim a)
        (qAGMWSub (qi a) (qx a) >>= k a) :=
  hcomMulPartyPort.lowerWith_bind (hcomMulPartyPort.isOraclePPTOn_netCall (hqi.prod hqx) hlim) hk

private theorem oppt_qsub_then {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {qi : α → Fin 2} {qx : α → HComMulInput}
    {k : α → ProbOracleComp AGMWSubSpec γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin 2)))
    (hqx : ComputableInPolyTime qx ea encHComMulInput)
    (hk : IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) (lim a)
        (qAGMWSub (qi a) (qx a) >>= fun _ => k a) :=
  oppt_qsub hlim hqi hqx (hk.preprocess (.fst _ _))

private structure AGMWNetAndCtx where
  state : AGMW2HybridWordState
  party : Fin 2
  wire : ℕ
  w1 : ℕ
  w2 : ℕ

private dec_structure encAGMWNetAndCtx agmwNetAndCtxDecoder : AGMWNetAndCtx where
  state : agmw2HybridWordStateDecoder, party : (WordPort.finDecoder 2), wire : Decoder.nat,
  w1 : Decoder.nat, w2 : Decoder.nat

private structure AGMWNetOtherCtx where
  state : AGMW2HybridWordState
  party : Fin 2
  wire : ℕ
  op : AuthGMWWireOp 2
  ids : List ℕ

private dec_structure encAGMWNetOtherCtx agmwNetOtherCtxDecoder : AGMWNetOtherCtx where
  state : agmw2HybridWordStateDecoder, party : (WordPort.finDecoder 2), wire : Decoder.nat,
  op : (authGMWWireOpDecoder 2), ids : (Decoder.list Decoder.nat)

private structure AGMWNetOpenCtx where
  state : AGMW2HybridWordState
  party : Fin 2
  wire : ℕ
  role : Fin 2

private dec_structure encAGMWNetOpenCtx agmwNetOpenCtxDecoder : AGMWNetOpenCtx where
  state : agmw2HybridWordStateDecoder, party : (WordPort.finDecoder 2), wire : Decoder.nat,
  role : (WordPort.finDecoder 2)

private abbrev HybridNetCtx := PPTParam 2 × AGMW2HybridWordState

private theorem oppt_guardedNet {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} {cor : α → Finset (Fin 2)} {party : α → Fin 2}
    {guard : α → Bool} {st : α → AGMW2HybridWordState}
    {body : α → ProbOracleComp AGMWSubSpec (AGMWNetR × AGMW2HybridWordState)}
    (hcor : ComputableInPolyTime cor ea (encFinite (Finset (Fin 2))))
    (hparty : ComputableInPolyTime party ea (encFinEnum (Fin 2)))
    (hguard : ComputableInPolyTime guard ea encBool)
    (hst : ComputableInPolyTime st ea encAGMW2HybridWordState)
    (hbody : IsOraclePPTOn ea (encProd agmwNetPort.reply encAGMW2HybridWordState) fun a =>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) (lim a) (body a)) :
    IsOraclePPTOn ea (encProd agmwNetPort.reply encAGMW2HybridWordState) fun a =>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) (lim a)
        (if party a ∈ cor a then pure (AGMWNetR.ack, st a)
         else if guard a = true then body a
         else pure (AGMWNetR.ack, st a)) := by
  have hc1 : ComputableInPolyTime (fun a => decide (party a ∈ cor a)) ea encBool :=
    (ComputableInPolyTime.of_finite (fun x : Finset (Fin 2) × Fin 2 => decide (x.2 ∈ x.1))).comp
      (hcor.prod hparty)
  have hPure : IsOraclePPTOn ea (encProd agmwNetPort.reply encAGMW2HybridWordState) fun a =>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) (lim a)
        (pure (AGMWNetR.ack, st a)) :=
    WordPort.lowerWith_pure hcomMulPartyPort ((ComputableInPolyTime.const AGMWNetR.ack).prod hst)
  exact (IsOraclePPTOn.cond hc1 hPure (IsOraclePPTOn.cond hguard hbody hPure)).congr
    fun _ _ _ _ => by simp only [decide_eq_true_eq]; split_ifs <;> rfl

private def agmwStartAndShareVal (st : AGMW2HybridWordState) (i : Fin 2) (w₁ w₂ : ℕ) : Bool :=
  let p := st.partyList i
  (p.share.lookup w₁).getD false && (p.share.lookup w₂).getD false

@[local fun_prop] private theorem computable_agmwStartAndShareVal :
    ComputableInPolyTime
      (fun p : (AGMW2HybridWordState × Fin 2) × (ℕ × ℕ) =>
        agmwStartAndShareVal p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encAGMW2HybridWordState (encFinEnum (Fin 2))) (encProd encNat encNat))
      encBool := by
  realize_ppt [agmwStartAndShareVal]

private def agmwFinishAndShareVal (st : AGMW2HybridWordState) (i : Fin 2) (w : ℕ)
    (r1 r2 : Option HComMulOutput) : Bool :=
  let p := st.partyList i
  let w12 := (agmwAsAnd ((p.wireCmd.lookup w).getD (.input 0))).getD (0, 0)
  (p.share.lookup w12.1).getD false && (p.share.lookup w12.2).getD false ^^
    (agmwExtractMulShare r1).getD false ^^ (agmwExtractMulShare r2).getD false

@[local fun_prop] private theorem computable_agmwFinishAndShareVal :
    ComputableInPolyTime
      (fun p : (AGMW2HybridWordState × Fin 2 × ℕ) ×
          (Option HComMulOutput × Option HComMulOutput) =>
        agmwFinishAndShareVal p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encProd (encProd encAGMW2HybridWordState (encProd (encFinEnum (Fin 2)) encNat))
        (encProd (encSilentOption encHComMulOutput) (encSilentOption encHComMulOutput)))
      encBool := by
  realize_ppt [agmwFinishAndShareVal]

private def agmwNetUpdateShareState (st : AGMW2HybridWordState) (i : Fin 2) (w : ℕ)
    (sh : Bool) (addStarted : Bool) : AGMW2HybridWordState :=
  let p := st.partyList i
  st.setParty i
    { p with
      started := if addStarted then w :: p.started else p.started
      shareCommitted := w :: p.shareCommitted
      share := (w, sh) :: p.share }

@[local fun_prop] private theorem computable_agmwNetUpdateShareState :
    ComputableInPolyTime
      (fun p : (AGMW2HybridWordState × Fin 2 × ℕ) × (Bool × Bool) =>
        agmwNetUpdateShareState p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encProd (encProd encAGMW2HybridWordState (encProd (encFinEnum (Fin 2)) encNat))
        (encProd encBool encBool)) encAGMW2HybridWordState := by
  realize_ppt [agmwNetUpdateShareState]

private theorem hcomMulCheck_eq :
    (∀ ra s w₁ w₂ d,
      hcomMulCheckAnd ra s w₁ w₂ d = decide (ra = some (.andVerified s w₁ w₂ d))) ∧
    (∀ ro ids exp,
      hcomMulCheckOpen ro ids exp = decide (ro = some (.openedLin ids exp))) ∧
    (∀ rc k,
      hcomMulCheckCommit rc k = decide (rc = some (.committed k))) := by
  refine ⟨fun ra s w₁ w₂ d => ?_, fun ro ids exp => ?_, fun rc k => ?_⟩ <;>
    · rename Option HComMulOutput => o
      cases o with
      | none => simp [hcomMulCheckAnd, hcomMulCheckOpen, hcomMulCheckCommit]
      | some v => cases v <;> simp [hcomMulCheckAnd, hcomMulCheckOpen, hcomMulCheckCommit]

private theorem oppt_agmwCheckPeer :
    IsOraclePPTOn
      (encProd encUnary (encProd (encFinEnum (Fin 2)) (encProd encNat (encAuthGMWWireOp 2))))
      encBool
      fun x : ℕ × (Fin 2 × ℕ × AuthGMWWireOp 2) =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1
          (agmwCheckPeer x.2.1 x.2.2.1 x.2.2.2) := by
  let A := ℕ × (Fin 2 × ℕ × AuthGMWWireOp 2)
  let E := encProd encUnary (encProd (encFinEnum (Fin 2)) (encProd encNat (encAuthGMWWireOp 2)))
  let hAnd : IsOraclePPTOn E encBool fun x : A =>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1 (do
        let p := (agmwAsAnd x.2.2.2).getD (0, 0)
        let ra ← qAGMWSub x.2.1 (.queryAnd (agmwSlotShare p.1) (agmwSlotShare p.2)
          (agmwSlotLocAnd x.2.2.1))
        let ro ← qAGMWSub x.2.1 (.queryOpen (agmwLinAnd x.2.2.1))
        pure (hcomMulCheckAnd ra (1 - x.2.1) (agmwSlotShare p.1) (agmwSlotShare p.2)
          (agmwSlotLocAnd x.2.2.1) && hcomMulCheckOpen ro (agmwLinAnd x.2.2.1) false)) :=
    oppt_qsub (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (oppt_qsub (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)))
  let hOpen : IsOraclePPTOn E encBool fun x : A =>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1 (do
        let g := (agmwGateOpen (1 - x.2.1) x.2.2.1 x.2.2.2).getD ([], false)
        let ro ← qAGMWSub x.2.1 (.queryOpen g.1)
        pure (hcomMulCheckOpen ro g.1 g.2)) :=
    oppt_qsub (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt))
  let hCom : IsOraclePPTOn E encBool fun x : A =>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1 (do
        let rc ← qAGMWSub x.2.1 (.queryCommit (agmwSlotShare x.2.2.1))
        pure (hcomMulCheckCommit rc (agmwSlotShare x.2.2.1))) :=
    oppt_qsub (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt))
  refine (IsOraclePPTOn.cond (by realize_ppt : ComputableInPolyTime
      (fun x : A => (agmwAsAnd x.2.2.2).isSome) E encBool)
    hAnd (IsOraclePPTOn.cond (by realize_ppt : ComputableInPolyTime
      (fun x : A => (agmwGateOpen (1 - x.2.1) x.2.2.1 x.2.2.2).isSome) E encBool)
      hOpen hCom)).congr fun x _ _ _ => ?_
  cases ha : agmwAsAnd x.2.2.2 with
  | some p => simp [agmwCheckPeer, ha, hcomMulCheck_eq]
  | none =>
    cases hg : agmwGateOpen (1 - x.2.1) x.2.2.1 x.2.2.2 <;>
      simp [agmwCheckPeer, ha, hg, hcomMulCheck_eq]

private theorem oppt_netStartWire {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
        (encProd (encFinEnum (Fin 2)) (encProd encNat (encAuthGMWWireOp 2))))
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : HybridNetCtx × (Fin 2 × ℕ × AuthGMWWireOp 2) =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
          (netStartWireWord (cap x.1.1.secParam) x.1.1.corrupted x.2.1 x.2.2.1 x.2.2.2 x.1.2) := by
  let A := HybridNetCtx × (Fin 2 × ℕ × AuthGMWWireOp 2)
  let E := encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
    (encProd (encFinEnum (Fin 2)) (encProd encNat (encAuthGMWWireOp 2)))
  let hAnd : IsOraclePPTOn (encProd (encPPTParam 2) encAGMWNetAndCtx)
      (encProd agmwNetPort.reply encAGMW2HybridWordState) fun x =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.replyBound (do
          let _ ← qAGMWSub x.2.party (.commit (agmwSlotLocAnd x.2.wire)
            (agmwStartAndShareVal x.2.state x.2.party x.2.w1 x.2.w2))
          let _ ← qAGMWSub x.2.party (.proveAnd (agmwSlotShare x.2.w1)
            (agmwSlotShare x.2.w2) (agmwSlotLocAnd x.2.wire))
          let _ ← qAGMWSub x.2.party (.reqMul (agmwMulAB x.2.wire)
            (agmwSpecAB x.2.wire x.2.w1 x.2.w2))
          let _ ← qAGMWSub x.2.party (.reqMul (agmwMulBA x.2.wire)
            (agmwSpecBA x.2.wire x.2.w1 x.2.w2))
          pure (AGMWNetR.ack, x.2.state.setParty x.2.party { x.2.state.partyList x.2.party with
            started := x.2.wire :: (x.2.state.partyList x.2.party).started })) := by
    iterate 4 refine oppt_qsub_then (by realize_ppt) (by realize_ppt) (by realize_ppt) ?_
    exact WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)
  let hOther : IsOraclePPTOn (encProd (encPPTParam 2) encAGMWNetOtherCtx)
      (encProd agmwNetPort.reply encAGMW2HybridWordState) fun x =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.replyBound (do
          let sh := agmwLocalShareWord x.2.party (x.2.state.partyList x.2.party) x.2.wire x.2.op
          let _ ← qAGMWSub x.2.party (.commit (agmwSlotShare x.2.wire) sh)
          if (agmwGateOpen x.2.party x.2.wire x.2.op).isSome = true then
            let _ ← qAGMWSub x.2.party (.openLin x.2.ids)
            pure (AGMWNetR.ack, agmwNetUpdateShareState x.2.state x.2.party x.2.wire sh true)
          else pure (AGMWNetR.ack, agmwNetUpdateShareState x.2.state x.2.party x.2.wire sh true)) :=
    oppt_qsub_then (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (hcomMulPartyPort.lowerWith_cond (by realize_ppt) (oppt_qsub_then (by realize_ppt)
        (by realize_ppt) (by realize_ppt) (WordPort.lowerWith_pure hcomMulPartyPort
          (by realize_ppt)))
        (WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)))
  let hBranch := hcomMulPartyPort.lowerWith_cond
    (by realize_ppt : ComputableInPolyTime (fun x : A => (agmwAsAnd x.2.2.2).isSome) E encBool)
    (hAnd.preprocess (input := E) (prepare := fun x : A => (x.1.1, ⟨x.1.2, x.2.1, x.2.2.1,
      ((agmwAsAnd x.2.2.2).getD (0, 0)).1, ((agmwAsAnd x.2.2.2).getD (0, 0)).2⟩))
      (by realize_ppt))
    (hOther.preprocess (input := E) (prepare := fun x : A => (x.1.1, ⟨x.1.2, x.2.1, x.2.2.1,
      x.2.2.2, ((agmwGateOpen x.2.1 x.2.2.1 x.2.2.2).getD ([], false)).1⟩)) (by realize_ppt))
  refine (oppt_guardedNet (cor := fun x : A => x.1.1.corrupted) (party := fun x : A => x.2.1)
    (st := fun x : A => x.1.2) (guard := fun x : A => agmwStartWireGuardWord (cap x.1.1.secParam)
      (x.1.2.partyList x.2.1) x.2.2.1 x.2.2.2 &&
      decide ((x.1.2.partyList x.2.1).wireCmd.lookup x.2.2.1 = some x.2.2.2))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hBranch).congr
    fun x _ _ _ => ?_
  dsimp only [netStartWireWord, agmwStartAndShareVal, agmwNetUpdateShareState]
  by_cases hc : x.2.1 ∈ x.1.1.corrupted
  · simp [hc]
  simp only [hc, ↓reduceIte]
  by_cases hg : (agmwStartWireGuardWord (cap x.1.1.secParam) (x.1.2.partyList x.2.1) x.2.2.1
      x.2.2.2 && decide ((x.1.2.partyList x.2.1).wireCmd.lookup x.2.2.1 = some x.2.2.2)) = true
  · simp only [hg, ↓reduceIte]
    rcases agmwAsAnd x.2.2.2 with _ | ⟨w₁, w₂⟩
    · rcases agmwGateOpen x.2.1 x.2.2.1 x.2.2.2 with _ | ⟨ids, exp⟩ <;> simp
    · simp
  · simp [hg]

private theorem oppt_netFinishAndShare {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
        (encProd (encFinEnum (Fin 2)) encNat))
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : HybridNetCtx × (Fin 2 × ℕ) =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
          (netFinishAndShareWord (cap x.1.1.secParam) x.1.1.corrupted x.2.1 x.2.2 x.1.2) := by
  let A := HybridNetCtx × (Fin 2 × ℕ)
  let E := encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
    (encProd (encFinEnum (Fin 2)) encNat)
  have _ := hcap
  let hBody : IsOraclePPTOn (encProd (encPPTParam 2) encAGMWNetOpenCtx)
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : PPTParam 2 × AGMWNetOpenCtx =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.replyBound (do
          let r1 ← qAGMWSub x.2.party (.queryMul (agmwMulAB x.2.wire))
          let r2 ← qAGMWSub x.2.party (.queryMul (agmwMulBA x.2.wire))
          if ((agmwExtractMulShare r1).isSome && (agmwExtractMulShare r2).isSome) = true then (do
            let _ ← qAGMWSub x.2.party (.commit (agmwSlotShare x.2.wire)
              (agmwFinishAndShareVal x.2.state x.2.party x.2.wire r1 r2))
            let _ ← qAGMWSub x.2.party (.openLin (agmwLinAnd x.2.wire))
            pure (AGMWNetR.ack, agmwNetUpdateShareState x.2.state x.2.party x.2.wire
              (agmwFinishAndShareVal x.2.state x.2.party x.2.wire r1 r2) false))
          else pure (AGMWNetR.ack, x.2.state)) :=
    oppt_qsub (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (oppt_qsub (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (hcomMulPartyPort.lowerWith_cond (by realize_ppt)
          (oppt_qsub_then (by realize_ppt) (by realize_ppt) (by realize_ppt)
            (oppt_qsub_then (by realize_ppt) (by realize_ppt) (by realize_ppt)
              (WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt))))
          (WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt))))
  have hAnd : ComputableInPolyTime
      (fun x : A => agmwFinishAndGuardWord (cap x.1.1.secParam) (x.1.2.partyList x.2.1) x.2.2 &&
        (agmwAsAnd (((x.1.2.partyList x.2.1).wireCmd.lookup x.2.2).getD (.input 0))).isSome)
      E encBool := by realize_ppt
  refine (oppt_guardedNet (cor := fun x : A => x.1.1.corrupted) (party := fun x : A => x.2.1)
    (st := fun x : A => x.1.2)
    (by realize_ppt) (by realize_ppt) hAnd (by realize_ppt)
    (hBody.preprocess (by realize_ppt : ComputableInPolyTime
      (fun x : A => (x.1.1, ⟨x.1.2, x.2.1, x.2.2, 0⟩))
      E (encProd (encPPTParam 2) encAGMWNetOpenCtx)))).congr fun x _ _ _ => ?_
  dsimp only [netFinishAndShareWord, agmwFinishAndShareVal, agmwNetUpdateShareState]
  by_cases hc : x.2.1 ∈ x.1.1.corrupted
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    by_cases hg : agmwFinishAndGuardWord (cap x.1.1.secParam)
        (x.1.2.partyList x.2.1) x.2.2 = true
    · simp only [hg, Bool.true_and, ↓reduceIte]
      cases hcmd : (x.1.2.partyList x.2.1).wireCmd.lookup x.2.2 with
      | none => simp [agmwAsAnd]
      | some op =>
        cases op with
        | input _ => simp [agmwAsAnd]
        | gate g =>
          cases g with
          | const _ | not _ | xor _ _ => simp [agmwAsAnd]
          | and w₁ w₂ =>
            simp only [Option.getD_some, agmwAsAnd, Option.isSome_some, ↓reduceIte]
            congr 2; congr 1; funext r1; congr 1; funext r2
            cases agmwExtractMulShare r1 <;> cases agmwExtractMulShare r2 <;> simp
    · simp [hg]

private theorem oppt_netFinalizeWire {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
        (encProd encNat (encAuthGMWWireOp 2)))
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : HybridNetCtx × (ℕ × AuthGMWWireOp 2) =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
          (netFinalizeWireWord (cap x.1.1.secParam) x.1.1.corrupted x.2.1 x.2.2 x.1.2) := by
  let A := HybridNetCtx × (ℕ × AuthGMWWireOp 2)
  let E := encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
    (encProd encNat (encAuthGMWWireOp 2))
  let net := WordInterface.net hcomMulPartyPort
  have _ := hcap
  let hMaybe (j : Fin 2) : IsOraclePPTOn E encBool fun x : A =>
        ProbOracleComp.lowerWith net x.1.1.replyBound
          (netMaybeCanFinalizeWord (cap x.1.1.secParam) x.1.1.corrupted j
            (x.1.2.partyList j) x.2.1 x.2.2) :=
    have hc1 : ComputableInPolyTime (fun x : A => decide (j ∈ x.1.1.corrupted)) E encBool := by
      realize_ppt
    have hc2 : ComputableInPolyTime
        (fun x : A => agmwFinalizeGuardWord (cap x.1.1.secParam)
          (x.1.2.partyList j) x.2.1 x.2.2) E encBool := by realize_ppt
    (hcomMulPartyPort.lowerWith_cond hc1
      (WordPort.lowerWith_pure (lim := fun x : A => x.1.1.replyBound)
        hcomMulPartyPort (ComputableInPolyTime.const true))
      (hcomMulPartyPort.lowerWith_cond hc2
        (oppt_agmwCheckPeer.preprocess (by
          realize_ppt : ComputableInPolyTime
            (fun x : A => (x.1.1.replyBound, j, x.2.1, x.2.2))
            E (encProd encUnary (encProd (encFinEnum (Fin 2))
              (encProd encNat (encAuthGMWWireOp 2))))))
        (WordPort.lowerWith_pure (lim := fun x : A => x.1.1.replyBound)
          hcomMulPartyPort (ComputableInPolyTime.const false)))).congr
      fun x _ _ _ => by
        dsimp only [netMaybeCanFinalizeWord, net]
        simp only [decide_eq_true_eq]
  exact (WordPort.lowerWith_bind hcomMulPartyPort (hMaybe 0)
    (WordPort.lowerWith_bind hcomMulPartyPort ((hMaybe 1).preprocess (.fst _ _))
      (WordPort.lowerWith_pure (lim := fun x : (A × Bool) × Bool => x.1.1.1.1.replyBound)
        hcomMulPartyPort (by realize_ppt)))).congr
    fun _ _ _ _ => rfl

private theorem oppt_netSendOpen {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
        (encProd encNat (encFinEnum (Fin 2))))
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : HybridNetCtx × (ℕ × Fin 2) =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
          (netSendOpenWord (cap x.1.1.secParam) x.1.1.corrupted x.2.1 x.2.2 x.1.2) := by
  let A := HybridNetCtx × (ℕ × Fin 2)
  let E := encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
    (encProd encNat (encFinEnum (Fin 2)))
  have _ := hcap
  let hBody : IsOraclePPTOn (encProd (encPPTParam 2) encAGMWNetOpenCtx)
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : PPTParam 2 × AGMWNetOpenCtx =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.replyBound (do
          let rm ← qAGMWSub (1 - x.2.role) (.queryMul (agmwMulPad x.2.wire x.2.role))
          if (agmwExtractMulShare rm).isSome = true then (do
            let _ ← qAGMWSub (1 - x.2.role) (.openLin (agmwLinOpen x.2.wire x.2.role))
            pure (AGMWNetR.ack, x.2.state.setParty (1 - x.2.role)
              { x.2.state.partyList (1 - x.2.role) with
                openSent := (x.2.wire, x.2.role) ::
                  (x.2.state.partyList (1 - x.2.role)).openSent }))
          else pure (AGMWNetR.ack, x.2.state)) :=
    oppt_qsub (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (hcomMulPartyPort.lowerWith_cond (by realize_ppt)
        (oppt_qsub_then (by realize_ppt) (by realize_ppt) (by realize_ppt)
          (WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)))
        (WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)))
  refine (oppt_guardedNet (cor := fun x : A => x.1.1.corrupted) (party := fun x : A => 1 - x.2.2)
    (st := fun x : A => x.1.2)
    (by realize_ppt) (by realize_ppt)
    (by realize_ppt : ComputableInPolyTime (fun x : A =>
      agmwSendOpenGuardWord (cap x.1.1.secParam) (x.1.2.partyList (1 - x.2.2)) x.2.1 x.2.2)
      E encBool)
    (by realize_ppt) (hBody.preprocess (by realize_ppt : ComputableInPolyTime
      (fun x : A => (x.1.1, ⟨x.1.2, 0, x.2.1, x.2.2⟩))
      E (encProd (encPPTParam 2) encAGMWNetOpenCtx)))).congr fun x _ _ _ => ?_
  dsimp only [netSendOpenWord]
  split_ifs <;> try rfl
  congr 2; congr 1; funext rm; cases agmwExtractMulShare rm <;> rfl

private theorem oppt_netFinalizeOpen {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
        (encProd encNat (encFinEnum (Fin 2))))
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : HybridNetCtx × (ℕ × Fin 2) =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
          (netFinalizeOpenWord (cap x.1.1.secParam) x.1.1.corrupted x.2.1 x.2.2 x.1.2) := by
  let A := HybridNetCtx × (ℕ × Fin 2)
  let E := encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
    (encProd encNat (encFinEnum (Fin 2)))
  have _ := hcap
  let hBody : IsOraclePPTOn (encProd (encPPTParam 2) encAGMWNetOpenCtx)
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : PPTParam 2 × AGMWNetOpenCtx =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.replyBound (do
          let rm ← qAGMWSub x.2.role (.queryMul (agmwMulPad x.2.wire x.2.role))
          let ro ← qAGMWSub x.2.role (.queryOpen (agmwLinOpen x.2.wire x.2.role))
          if ((agmwExtractMulShare rm).isSome && (agmwExtractOpened ro).isSome) = true then
            pure (AGMWNetR.ack, x.2.state.setParty x.2.role
              { x.2.state.partyList x.2.role with
                opened := (x.2.wire,
                  ((x.2.state.partyList x.2.role).share.lookup x.2.wire).getD false ^^
                    ((agmwExtractOpened ro).getD false ^^
                      (agmwExtractMulShare rm).getD false)) ::
                  (x.2.state.partyList x.2.role).opened })
          else pure (AGMWNetR.ack, x.2.state)) :=
    oppt_qsub (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (oppt_qsub (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (hcomMulPartyPort.lowerWith_cond (by realize_ppt)
          (WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt))
          (WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt))))
  refine (oppt_guardedNet (cor := fun x : A => x.1.1.corrupted) (party := fun x : A => x.2.2)
    (st := fun x : A => x.1.2)
    (by realize_ppt) (by realize_ppt)
    (by realize_ppt : ComputableInPolyTime (fun x : A =>
      agmwFinalizeOpenGuardWord (cap x.1.1.secParam) (x.1.2.partyList x.2.2) x.2.1 x.2.2)
      E encBool)
    (by realize_ppt) (hBody.preprocess (by realize_ppt : ComputableInPolyTime
      (fun x : A => (x.1.1, ⟨x.1.2, 0, x.2.1, x.2.2⟩))
      E (encProd (encPPTParam 2) encAGMWNetOpenCtx)))).congr fun x _ _ _ => ?_
  dsimp only [netFinalizeOpenWord]
  split_ifs <;> try rfl
  congr 2; congr 1; funext rm; congr 1; funext ro
  cases agmwExtractMulShare rm <;> cases agmwExtractOpened ro <;> rfl

private theorem oppt_netInitZero :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState) (encFinEnum (Fin 2)))
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : HybridNetCtx × Fin 2 =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
          (netInitZeroWord x.1.1.corrupted x.2 x.1.2) :=
  let hBody : IsOraclePPTOn (encProd (encPPTParam 2) encAGMWNetOpenCtx)
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : PPTParam 2 × AGMWNetOpenCtx =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.replyBound (do
          let _ ← qAGMWSub x.2.party (.commit agmwSlotZero false)
          pure (AGMWNetR.ack, x.2.state.setParty x.2.party
            { x.2.state.partyList x.2.party with zeroCommitted := true })) :=
    oppt_qsub_then (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt))
  oppt_guardedNet (by realize_ppt) (by realize_ppt)
    (by realize_ppt : ComputableInPolyTime (fun x : HybridNetCtx × Fin 2 =>
      !(x.1.2.partyList x.2).zeroCommitted) _ encBool)
    (by realize_ppt) (hBody.preprocess (by realize_ppt : ComputableInPolyTime
      (fun x : HybridNetCtx × Fin 2 => (x.1.1, ⟨x.1.2, x.2, 0, 0⟩))
      _ (encProd (encPPTParam 2) encAGMWNetOpenCtx)))

private theorem oppt_netStartOpen {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
        (encProd (encFinEnum (Fin 2)) (encProd encNat (encFinEnum (Fin 2)))))
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : HybridNetCtx × (Fin 2 × ℕ × Fin 2) =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
          (netStartOpenWord (cap x.1.1.secParam) x.1.1.corrupted x.2.1 x.2.2.1 x.2.2.2 x.1.2) := by
  have _ := hcap
  let hBody : IsOraclePPTOn (encProd (encPPTParam 2) encAGMWNetOpenCtx)
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : PPTParam 2 × AGMWNetOpenCtx =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.replyBound (do
          let _ ← qAGMWSub x.2.party (.reqMul (agmwMulPad x.2.wire x.2.role)
            (agmwSpecPad x.2.wire x.2.role))
          pure (AGMWNetR.ack, x.2.state.setParty x.2.party
            { x.2.state.partyList x.2.party with
              openStarted := (x.2.wire, x.2.role) ::
                (x.2.state.partyList x.2.party).openStarted })) :=
    oppt_qsub_then (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt))
  exact oppt_guardedNet (by realize_ppt) (by realize_ppt)
    (by realize_ppt : ComputableInPolyTime (fun x : HybridNetCtx × (Fin 2 × ℕ × Fin 2) =>
      agmwStartOpenGuardWord (cap x.1.1.secParam) (x.1.2.partyList x.2.1) x.2.2.1 x.2.2.2 &&
        (x.1.2.partyList x.2.1).openVote.contains (x.2.2.1, x.2.2.2)) _ encBool)
    (by realize_ppt) (hBody.preprocess (by realize_ppt : ComputableInPolyTime
      (fun x : HybridNetCtx × (Fin 2 × ℕ × Fin 2) => (x.1.1, ⟨x.1.2, x.2.1, x.2.2.1, x.2.2.2⟩))
      _ (encProd (encPPTParam 2) encAGMWNetOpenCtx)))

/-- Constructor tag of an outer scheduling query `q : AGMWNetQ`. -/
@[expose] def agmwNetQTag (q : AGMWNetQ) : Fin 8 :=
  encAGMWNetQ_elim q (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3) (fun _ => 4)
    (fun _ => 5) (fun _ => 6) (fun _ => 7)

/-- `agmwNetQTag` is computable in polynomial time. -/
theorem computable_agmwNetQTag :
    ComputableInPolyTime agmwNetQTag agmwNetPort.query (encFinEnum (Fin 8)) :=
  ((encAGMWNetQ_elim_polyTime (encP := encUnit) (encE := encFinEnum (Fin 8))
    (g0 := fun _ => 0) (g1 := fun _ => 1) (g2 := fun _ => 2) (g3 := fun _ => 3)
    (g4 := fun _ => 4) (g5 := fun _ => 5) (g6 := fun _ => 6) (g7 := fun _ => 7)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
      ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun _ => rfl

/-- Uniform argument tuple `(party, wire, op, role)` of an outer scheduling query (unused slots are
`0` / `.input 0`). -/
@[expose] def agmwNetQArgs (q : AGMWNetQ) : Fin 2 × ℕ × AuthGMWWireOp 2 × Fin 2 :=
  encAGMWNetQ_elim q (fun i => (i, 0, .input 0, 0)) (fun ⟨i, w, op⟩ => (i, w, op, 0))
    (fun ⟨i, w⟩ => (i, w, .input 0, 0)) (fun ⟨w, op⟩ => (0, w, op, 0))
    (fun ⟨i, w, r⟩ => (i, w, .input 0, r)) (fun ⟨w, r⟩ => (0, w, .input 0, r))
    (fun ⟨w, r⟩ => (0, w, .input 0, r)) (fun _ => (0, 0, .input 0, 0))

/-- `agmwNetQArgs` is computable in polynomial time. -/
@[fun_prop] theorem computable_agmwNetQArgs :
    ComputableInPolyTime agmwNetQArgs agmwNetPort.query
      (encProd (encFinEnum (Fin 2)) (encProd encNat (encProd (encAuthGMWWireOp 2)
        (encFinEnum (Fin 2))))) := by
  refine ((encAGMWNetQ_elim_polyTime (encP := encUnit)
    (encE := encProd (encFinEnum (Fin 2)) (encProd encNat (encProd (encAuthGMWWireOp 2)
      (encFinEnum (Fin 2)))))
    (g0 := fun p => (p.2, 0, .input 0, 0)) (g1 := fun p => (p.2.1, p.2.2.1, p.2.2.2, 0))
    (g2 := fun p => (p.2.1, p.2.2, .input 0, 0)) (g3 := fun p => (0, p.2.1, p.2.2, 0))
    (g4 := fun p => (p.2.1, p.2.2.1, .input 0, p.2.2.2))
    (g5 := fun p => (0, p.2.1, .input 0, p.2.2)) (g6 := fun p => (0, p.2.1, .input 0, p.2.2))
    (g7 := fun _ => (0, 0, .input 0, 0))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).comp ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq
    fun q => by cases q <;> rfl
  all_goals realize_ppt

/-- `agmwNetHandleWord` is uniform strict oracle PPT over `hcomMulPartyPort`. -/
theorem oppt_agmwNetHandleWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState) agmwNetPort.query)
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : (PPTParam 2 × AGMW2HybridWordState) × AGMWNetQ =>
        let (p, st) := x.1
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) p.replyBound
          (agmwNetHandleWord (cap p.secParam) p.corrupted x.2 st) := by
  let branch : Fin 8 → HybridNetCtx × AGMWNetQ →
      ProbOracleComp _ (AGMWNetR × AGMW2HybridWordState)
    | 0 => fun x => ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
        (netInitZeroWord x.1.1.corrupted (agmwNetQArgs x.2).1 x.1.2)
    | 1 => fun x => ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
        (netStartWireWord (cap x.1.1.secParam) x.1.1.corrupted (agmwNetQArgs x.2).1
          (agmwNetQArgs x.2).2.1 (agmwNetQArgs x.2).2.2.1 x.1.2)
    | 2 => fun x => ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
        (netFinishAndShareWord (cap x.1.1.secParam) x.1.1.corrupted (agmwNetQArgs x.2).1
          (agmwNetQArgs x.2).2.1 x.1.2)
    | 3 => fun x => ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
        (netFinalizeWireWord (cap x.1.1.secParam) x.1.1.corrupted (agmwNetQArgs x.2).2.1
          (agmwNetQArgs x.2).2.2.1 x.1.2)
    | 4 => fun x => ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
        (netStartOpenWord (cap x.1.1.secParam) x.1.1.corrupted (agmwNetQArgs x.2).1
          (agmwNetQArgs x.2).2.1 (agmwNetQArgs x.2).2.2.2 x.1.2)
    | 5 => fun x => ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
        (netSendOpenWord (cap x.1.1.secParam) x.1.1.corrupted (agmwNetQArgs x.2).2.1
          (agmwNetQArgs x.2).2.2.2 x.1.2)
    | 6 => fun x => ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
        (netFinalizeOpenWord (cap x.1.1.secParam) x.1.1.corrupted (agmwNetQArgs x.2).2.1
          (agmwNetQArgs x.2).2.2.2 x.1.2)
    | 7 => fun x => ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
        (.pure (AGMWNetR.ack, agmwSetAbortWord x.1.1.corrupted x.1.2))
  let E := encProd (encProd (encPPTParam 2) encAGMW2HybridWordState) agmwNetPort.query
  refine (IsOraclePPTOn.finite_cases (computable_agmwNetQTag.comp (.snd _ _)) (branch := branch)
    fun choice =>
    ?_).congr fun x _ _ _ => ?_
  · fin_cases choice <;> dsimp only [branch]
    · exact oppt_netInitZero.preprocess (input := E)
        (prepare := fun x => (x.1, (agmwNetQArgs x.2).1)) (by realize_ppt)
    · exact (oppt_netStartWire hcap).preprocess (input := E) (prepare := fun x =>
        (x.1, (agmwNetQArgs x.2).1, (agmwNetQArgs x.2).2.1, (agmwNetQArgs x.2).2.2.1))
        (by realize_ppt)
    · exact (oppt_netFinishAndShare hcap).preprocess (input := E)
        (prepare := fun x => (x.1, (agmwNetQArgs x.2).1, (agmwNetQArgs x.2).2.1)) (by realize_ppt)
    · exact (oppt_netFinalizeWire hcap).preprocess (input := E)
        (prepare := fun x => (x.1, (agmwNetQArgs x.2).2.1, (agmwNetQArgs x.2).2.2.1))
        (by realize_ppt)
    · exact (oppt_netStartOpen hcap).preprocess (input := E) (prepare := fun x =>
        (x.1, (agmwNetQArgs x.2).1, (agmwNetQArgs x.2).2.1, (agmwNetQArgs x.2).2.2.2))
        (by realize_ppt)
    · exact (oppt_netSendOpen hcap).preprocess (input := E)
        (prepare := fun x => (x.1, (agmwNetQArgs x.2).2.1, (agmwNetQArgs x.2).2.2.2))
        (by realize_ppt)
    · exact (oppt_netFinalizeOpen hcap).preprocess (input := E)
        (prepare := fun x => (x.1, (agmwNetQArgs x.2).2.1, (agmwNetQArgs x.2).2.2.2))
        (by realize_ppt)
    · exact WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)
  · rcases x with ⟨⟨p, st⟩, q⟩
    cases q <;> simp [branch, agmwNetHandleWord, agmwNetQTag, agmwNetQArgs, encAGMWNetQ_elim,
      encAGMWNetQ_toSum]

/-! ### Shared encoded-length bounds -/

/-- Replacing party `i`'s word state by one at most `d` bits longer grows the encoded
`AGMW2HybridWordState` by at most `2 * d` bits. -/
theorem length_encAGMWPartyWordState_setParty_le (st : AGMW2HybridWordState) (i : Fin 2)
    (p' : AGMWPartyWordState) {d : ℕ}
    (hp : (encAGMWPartyWordState p').length ≤
      (encAGMWPartyWordState (st.partyList i)).length + d) :
    (encAGMW2HybridWordState (st.setParty i p')).length ≤
      (encAGMW2HybridWordState st).length + 2 * d := by
  fin_cases i
  · change (encAGMWPartyWordState p').length ≤ (encAGMWPartyWordState st.party0).length + d at hp
    change (encAGMW2HybridWordState { st with party0 := p' }).length ≤ _
    enc_len [encAGMW2HybridWordState_apply, encAGMW2HybridWordStateFields]
  · change (encAGMWPartyWordState p').length ≤ (encAGMWPartyWordState st.party1).length + d at hp
    change (encAGMW2HybridWordState { st with party1 := p' }).length ≤ _
    enc_len [encAGMW2HybridWordState_apply, encAGMW2HybridWordStateFields]

private theorem length_encNat_lin_le (a b w : ℕ) :
    (encNat (a * w + b)).length ≤ (encNat a).length + (encNat w).length + b :=
  (length_encNat_add_le _ _).trans (by grw [length_encNat_mul_le])

/-- Binary length of `6 * w + b` is at most `|encNat w| + b + 4`. -/
theorem length_encNat_lin6 (b w : ℕ) :
    (encNat (6 * w + b)).length ≤ (encNat w).length + b + 4 :=
  (length_encNat_lin_le 6 b w).trans (by
    have : (encNat 6).length ≤ 4 := by decide
    omega)

/-- Binary length of `4 * w + b` is at most `|encNat w| + b + 4`. -/
theorem length_encNat_lin4 (b w : ℕ) :
    (encNat (4 * w + b)).length ≤ (encNat w).length + b + 4 :=
  (length_encNat_lin_le 4 b w).trans (by
    have : (encNat 4).length ≤ 4 := by decide
    omega)

/-- An `hcomMulPartyPort` query costs at most `|encHComMulInput x| + 5` bits including the call. -/
theorem length_hcomMulPartyPort_query_le {i : Fin 2} (x : HComMulInput) :
    (hcomMulPartyPort.query (i, x)).length + 1 ≤ (encHComMulInput x).length + 5 := by
  have hi : (encFinEnum (Fin 2) i).length < 2 := by
    simpa only [Nat.card_fin] using length_encFinEnum_lt i
  change (encProd (encFinEnum (Fin 2)) encHComMulInput (i, x)).length + 1 ≤ _
  enc_len

/-- The opened index list of `agmwGateOpen j w op` is linear in `w` and `op`. -/
theorem length_encList_agmwGateOpen_le {j : Fin 2} {w : ℕ} {op : AuthGMWWireOp 2}
    {ids : List ℕ} {exp : Bool} (hgo : agmwGateOpen j w op = some (ids, exp)) :
    (encList encNat ids).length ≤
      8 * (encNat w).length + 4 * (encAuthGMWWireOp 2 op).length + 48 := by
  have hs := length_encNat_lin6 1 w
  cases op with
  | input o =>
    by_cases he : j = o <;>
      simp only [agmwGateOpen, he, ↓reduceIte, reduceCtorEq, Option.some.injEq] at hgo
    obtain ⟨rfl, _⟩ := hgo
    enc_len [agmwSlotShare]
  | gate g =>
    cases g with
    | const _ =>
      simp only [agmwGateOpen, Option.some.injEq] at hgo
      obtain ⟨rfl, _⟩ := hgo
      enc_len [agmwSlotShare]
    | not w₁ =>
      simp only [agmwGateOpen, Option.some.injEq] at hgo
      obtain ⟨rfl, _⟩ := hgo
      have hw1 := (length_encAuthGMWWireOp_gate_le 2 w₁ 0).1
      have hs1 := length_encNat_lin6 1 w₁
      enc_len [agmwSlotShare]
    | xor w₁ w₂ =>
      simp only [agmwGateOpen, Option.some.injEq] at hgo
      obtain ⟨rfl, _⟩ := hgo
      have hw12 := (length_encAuthGMWWireOp_gate_le 2 w₁ w₂).2.1
      have hs1 := length_encNat_lin6 1 w₁
      have hs2 := length_encNat_lin6 1 w₂
      enc_len [agmwSlotShare]
    | and _ _ => simp [agmwGateOpen] at hgo

/-- The operand wires of an AND gate are bounded by its encoding. -/
theorem length_encNat_agmwAsAnd_le {op : AuthGMWWireOp 2} {w₁ w₂ : ℕ}
    (has : agmwAsAnd op = some (w₁, w₂)) :
    (encNat w₁).length + (encNat w₂).length ≤ (encAuthGMWWireOp 2 op).length := by
  cases op with
  | input _ => simp [agmwAsAnd] at has
  | gate g =>
    cases g with
    | and _ _ =>
      simp only [agmwAsAnd, Option.some.injEq, Prod.mk.injEq] at has
      obtain ⟨rfl, rfl⟩ := has
      exact (length_encAuthGMWWireOp_gate_le 2 _ _).2.2
    | const _ | not _ | xor _ _ => simp [agmwAsAnd] at has

end Cslib.Crypto.Protocols.UC

end
