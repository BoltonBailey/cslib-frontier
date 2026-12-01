/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.GateEncoding
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.CompilerParametersSpace
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.WeightGenerator
public import CslibFrontier.Foundations.Data.BitString.List.FinWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FinWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum

/-!
# Bounded queries for online proof-tree replay

These queries decode the fixed-width words on the proof-tree checker’s stack, prepare
the next gate’s kind and ordered AND frames, check a proposed OR edge, and update the
running weight. For a compiled auxiliary pushdown automaton, each query fits in the
workspace covering the compiler parameters and stored words.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

open _root_.Turing
open Cslib.BitString

variable {N : ℕ}

/-- Decode the guessed word and retain its gate ID exactly when it is an OR child. -/
def replayOrChild (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (parent : Fin N) (bits : List Bool) : Option (Fin N) := do
  let child ← decodeFinWord (N := N) bits
  if C.orChild parent child then some child else none

/-- A successful guess encodes the chosen child and follows a circuit edge. -/
theorem replayOrChild_eq_some_iff (C : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel C.orChild] (parent child : Fin N) (bits : List Bool) :
    C.replayOrChild parent bits = some child ↔
      decodeFinWord (N := N) bits = some child ∧ C.orChild parent child := by
  cases h : decodeFinWord (N := N) bits with
  | none => simp [replayOrChild, h]
  | some g =>
    by_cases he : C.orChild parent g <;> simp [replayOrChild, h, he] <;> aesop

/-- Validate an OR choice and reverse its fixed-width word for the stack push. -/
def replayOrFrame (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (parent : Fin N) (bits : List Bool) : Option (List Bool) :=
  (C.replayOrChild parent bits).map (fun _ => bits.reverse)

/-- The buffered answer contains the canonical reversed word of the chosen child. -/
theorem replayOrFrame_eq_map_child (C : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel C.orChild] (parent : Fin N) (bits : List Bool) :
    C.replayOrFrame parent bits = (C.replayOrChild parent bits).map (fun child =>
      (finWord child).reverse) := by
  cases h : C.replayOrChild parent bits with
  | none => simp [replayOrFrame, h]
  | some child =>
    have hc := ((C.replayOrChild_eq_some_iff parent child bits).mp h).1
    simp only [replayOrFrame, h, Option.map_some, Option.some.injEq]
    exact congrArg List.reverse ((decodeFinWord_eq_some_iff _ _).mp hc)

/-- A successful buffered answer identifies the chosen edge and its canonical push word. -/
theorem replayOrFrame_eq_some_iff (C : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel C.orChild] (parent : Fin N) (bits frame : List Bool) :
    C.replayOrFrame parent bits = some frame ↔ ∃ child,
      decodeFinWord (N := N) bits = some child ∧ C.orChild parent child ∧
        frame = (finWord child).reverse := by
  rw [C.replayOrFrame_eq_map_child, Option.map_eq_some_iff]
  simp only [C.replayOrChild_eq_some_iff, and_assoc]
  exact exists_congr (fun _ => and_congr_right (fun _ => and_congr_right (fun _ => eq_comm)))

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Check a guessed OR-child word against the compiled circuit and prepare its reversed
push frame within the common register budget. Invalid words and non-edges yield no frame. -/
private theorem compileAuxPDA_replayOrFrame_inSpace {α ρ : Type} {encA : α ↪ List Bool}
    {encR : ρ ↪ List Bool} {s t budget : ρ × α → ℕ}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    {parent : ∀ p : ρ × α,
      Fin (compiledGateCount mStack mState k (encA p.2).length (s p) (t p))}
    {bits : ρ × α → List Bool}
    (hContext : CoversContext encR encA budget)
    (hs : ComputableInSpace s (encPair encR encA) encNat budget) (hRadius : s ≼ budget)
    (ht : ComputableInSpace t (encPair encR encA) encNat budget)
    (hg : ComputableInSpace (fun p => (parent p).val) (encPair encR encA) encNat budget)
    (hb : ComputableInSpace bits (encPair encR encA) encBits budget) :
    ComputableInSpace (fun p =>
      let count := compiledGateCount mStack mState k (encA p.2).length (s p) (t p)
      let C : LayeredSemiUnboundedCircuit (Fin count) :=
        compileAuxPDA M eStack eState (encA p.2) (s p) (t p)
      @replayOrFrame count C (fun g c => Classical.propDecidable (C.orChild g c))
        (parent p) (bits p))
      (encPair encR encA) (encOption encBits) budget := by
  let count (p : ρ × α) := compiledGateCount mStack mState k (encA p.2).length (s p) (t p)
  let checked (p : ρ × α) := decodeFinWord (N := count p) (bits p)
  let child (p : ρ × α) : Fin (count p) := (checked p).getD ⟨0, Nat.zero_lt_succ _⟩
  have hcount : ComputableInSpace count (encPair encR encA) encNat budget :=
    compiledGateCount_inSpace mStack mState k (budget_inputLength hContext) hs hRadius ht
  have hdecode := decodeFinWord_inSpace hcount hb
  have hchild : ComputableInSpace (fun p => (child p).val) (encPair encR encA) encNat budget :=
    decodeFinWord_getD_inSpace (fun _ => Nat.zero_lt_succ _) hdecode
  have hedge := compileAuxPDA_orChild_inSpace M eStack eState hContext hs hRadius ht hg hchild
  have hframe := budget_comp_linear bitsReverse hb
  refine (budget_ite ((budget_optionIsSome hdecode).of_enc_eq
    (g := fun p => (checked p).isSome) fun p => by simp [checked])
    (budget_ite hedge (budget_optionSome hframe) (budget_const none))
    (budget_const none)).of_enc_eq fun p => congrArg (encOption encBits) ?_
  cases h : checked p with
  | none => simp [replayOrFrame, replayOrChild, checked, h, count]
  | some g =>
    have hc : child p = g := by simp [child, h]
    simp only [checked, count] at h
    rw [hc]
    by_cases he : (compileAuxPDA M eStack eState (encA p.2) (s p) (t p)).orChild (parent p) g <;>
      simp [replayOrFrame, replayOrChild, h, he]

/-- Check the raw parent and child words supplied by the native OR case. A malformed parent
is rejected before testing the chosen edge. -/
def replayOrWords (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (words : List Bool × List Bool) : Option (List Bool) := do
  let parent ← decodeFinWord (N := N) words.1
  C.replayOrFrame parent words.2

/-- For the current gate's canonical frame, the raw query checks just the guessed child. -/
theorem replayOrWords_binaryWord (C : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel C.orChild] (parent : Fin N) (bits : List Bool) :
    C.replayOrWords (finWord parent, bits) =
      C.replayOrFrame parent bits := by
  simp [replayOrWords, (decodeFinWord_eq_some_iff _ parent).mpr rfl]

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- The compiled OR query consumes the popped parent and guessed child as two raw bit words.
It validates both IDs and checks the edge in the common register budget. The stored pair's
first word is framed, followed by the unframed second word. -/
theorem compileAuxPDA_replayOrWords_inSpace {α : Type} {encA : α ↪ List Bool}
    {s t budget : (List Bool × List Bool) × α → ℕ} {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState)
    (hContext : CoversContext (encPair encBits encBits) encA budget)
    (hs : ComputableInSpace s (encPair (encPair encBits encBits) encA) encNat budget)
    (hRadius : s ≼ budget)
    (ht : ComputableInSpace t (encPair (encPair encBits encBits) encA) encNat budget) :
    ComputableInSpace (fun p =>
      let C := compileAuxPDA M eStack eState (encA p.2) (s p) (t p)
      @replayOrWords _ C (fun g c => Classical.propDecidable (C.orChild g c)) p.1)
      (encPair (encPair encBits encBits) encA) (encOption encBits) budget := by
  let count (p : (List Bool × List Bool) × α) :=
    compiledGateCount mStack mState k (encA p.2).length (s p) (t p)
  let checked (p : (List Bool × List Bool) × α) := decodeFinWord (N := count p) p.1.1
  let parent (p : (List Bool × List Bool) × α) := (checked p).getD ⟨0, Nat.zero_lt_succ _⟩
  have hcount : ComputableInSpace count _ encNat budget :=
    compiledGateCount_inSpace mStack mState k (budget_inputLength hContext) hs hRadius ht
  have hregisters := budget_registers hContext
  have hfirst := budget_comp_linear (fst encBits encBits) hregisters
  have hguess := budget_comp_linear (snd encBits encBits) hregisters
  have hdecode := decodeFinWord_inSpace hcount hfirst
  have hparent : ComputableInSpace (fun p => (parent p).val) _ encNat budget :=
    decodeFinWord_getD_inSpace (fun _ => Nat.zero_lt_succ _) hdecode
  have hcheck := compileAuxPDA_replayOrFrame_inSpace M eStack eState
    hContext hs hRadius ht hparent hguess
  refine (budget_ite (budget_optionIsSome hdecode) hcheck (budget_const none)).of_enc_eq
    fun p => congrArg (encOption encBits) ?_
  cases h : checked p with
  | none => simp [replayOrWords, checked, count, h]
  | some g => simp [replayOrWords, parent, checked, count, h]

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem mapGateKind_inSpace {ρ G H : Type} {encR : ρ ↪ List Bool}
    {encG : G ↪ List Bool} {encH : H ↪ List Bool} {f : ρ × G → H}
    (hf : ComputableInSpace f (encPair encR encG) encH
      (fun p => (encPair encR encG p).length)) :
    ComputableInSpace (fun p : ρ × GateKind G => p.2.map (fun g => f (p.1, g)))
      (encPair encR (encGateKind encG)) (encGateKind encH)
      (fun p => (encPair encR (encGateKind encG) p).length) := by
  have hleaf : ComputableInSpace (fun p : ρ × Bool => GateKind.leaf p.2)
      (encPair encR encBool) (encGateKind encH)
      (fun p => (encPair encR encBool p).length) :=
    (budget_sumInl (encC := encSum (encSum encH (encPair encH encH)) encUnit)
      (snd encR encBool)).of_enc_eq fun _ => rfl
  have hunary : ComputableInSpace (fun p : ρ × G => GateKind.and (.unary (f p)))
      (encPair encR encG) (encGateKind encH) (fun p => (encPair encR encG p).length) :=
    (budget_sumInr (encB := encBool) (budget_sumInl (encC := encUnit)
      (budget_sumInl (encC := encPair encH encH) hf))).of_enc_eq fun _ => rfl
  let encChildren := encPair encG encG
  have hleft := budget_comp_linear hf
    (budget_prod (fst encR encChildren) (budget_comp_linear (fst encG encG) (snd encR encChildren)))
  have hright := budget_comp_linear hf
    (budget_prod (fst encR encChildren) (budget_comp_linear (snd encG encG) (snd encR encChildren)))
  have hbinary : ComputableInSpace (fun p : ρ × (G × G) =>
      GateKind.and (.binary (f (p.1, p.2.1)) (f (p.1, p.2.2))))
      (encPair encR encChildren) (encGateKind encH)
      (fun p => (encPair encR encChildren p).length) :=
    (budget_sumInr (encB := encBool) (budget_sumInl (encC := encUnit)
      (budget_sumInr (encB := encH) (budget_prod hleft hright)))).of_enc_eq fun _ => rfl
  have hor : ComputableInSpace (fun _ : ρ × Unit => GateKind.or)
      (encPair encR encUnit) (encGateKind encH)
      (fun p => (encPair encR encUnit p).length) := budget_const (GateKind.or : GateKind H)
  refine ((sumElimSnd hleaf (sumElimSnd (sumElimSnd hunary hbinary) hor)).of_encIn_eq
    (fun p : ρ × GateKind G => (p.1, GateKind.equivSum G p.2)) (fun _ => rfl)).of_enc_eq ?_
  rintro ⟨_, kind⟩
  cases kind with
  | leaf b => rfl
  | or => rfl
  | and inputs => cases inputs <;> rfl

open MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Write a least-significant-bit-first gate word at the width set by the gate count.
The count's binary encoding pays for the full padded word. -/
theorem reversedGateWord_budget {α : Type} {enc : α ↪ List Bool}
    {count value budget : α → ℕ}
    (hcount : ComputableInSpace count enc encNat budget)
    (hvalue : ComputableInSpace value enc encNat budget) :
    ComputableInSpace (fun x => Cslib.BitString.lowBits (count x).size (value x))
      enc encBits budget := by
  have hwidth : (fun x => (count x).size) ≼ budget := by
    simpa only [length_encNat_eq_size] using hcount.length_le
  exact budget_comp_linear listToBits (budget_lowBits (budget_comp_linear natSize hcount)
    hvalue hwidth)

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Inspect a compiled gate and prepare the ordered reversed frames for its AND children.
The tag of the gate kind is retained for native dispatch. -/
private theorem compileAuxPDA_replayKind_inSpace {α : Type} {enc : α ↪ List Bool}
    {s t budget : α → ℕ} {word : α → List Bool} {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    {gate : ∀ x : α, Fin (compiledGateCount mStack mState k (word x).length (s x) (t x))}
    (hn : ComputableInSpace (fun x => (word x).length) enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget)
    (ht : ComputableInSpace t enc encNat budget)
    (hg : ComputableInSpace (fun x => (gate x).val) enc encNat budget) :
    ComputableInSpace (fun x =>
      (((compileAuxPDA M eStack eState (word x) (s x) (t x)).kind (gate x)).map fun g =>
        (finWord g).reverse))
      enc (encGateKind encBits) budget := by
  let count (x : α) := compiledGateCount mStack mState k (word x).length (s x) (t x)
  have hcount : ComputableInSpace count enc encNat budget :=
    compiledGateCount_inSpace mStack mState k hn hs hRadius ht
  have hkind := compileAuxPDA_kind_inSpace M eStack eState hn hs hRadius ht hg
  have hbits := reversedGateWord_budget (fst encNat encNat) (snd encNat encNat)
  refine (budget_comp_linear (mapGateKind_inSpace hbits) (budget_prod hcount hkind)).of_enc_eq
    fun x => congrArg (encGateKind encBits) ?_
  have hframe (g : Fin (count x)) : (finWord g).reverse =
      Cslib.BitString.lowBits (count x).size g.val :=
    Cslib.BitString.binaryWord_reverse_eq_lowBits (g.isLt.trans (Nat.lt_size_self (count x)))
  cases (compileAuxPDA M eStack eState (word x) (s x) (t x)).kind (gate x) with
  | leaf b => rfl
  | or => rfl
  | and inputs => cases inputs <;> simp [GateKind.map, AndInputs.map, hframe, count]

/-- Inspect the fixed-width gate frame popped by the native replay. A malformed frame
selects a false leaf. Child frames are reversed for the left-to-right stack transfer. -/
def replayGateKind (C : LayeredSemiUnboundedCircuit (Fin N)) (bits : List Bool) :
    GateKind (List Bool) :=
  ((decodeFinWord (N := N) bits).map fun g => (C.kind g).map fun child =>
    (finWord child).reverse).getD (.leaf false)

/-- The canonical popped frame selects its gate kind and prepared child words. -/
theorem replayGateKind_binaryWord (C : LayeredSemiUnboundedCircuit (Fin N)) (g : Fin N) :
    C.replayGateKind (finWord g) =
      (C.kind g).map (fun child => (finWord child).reverse) := by
  simp [replayGateKind, (decodeFinWord_eq_some_iff _ g).mpr rfl]

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- The compiler's inspection query accepts the raw popped frame as its stored register.
It checks the gate ID and produces the native controller's gate kind and child words
within the common register budget. -/
theorem compileAuxPDA_replayGateKind_inSpace {α : Type} {encA : α ↪ List Bool}
    {s t budget : List Bool × α → ℕ} {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (hContext : CoversContext encBits encA budget)
    (hs : ComputableInSpace s (encPair encBits encA) encNat budget) (hRadius : s ≼ budget)
    (ht : ComputableInSpace t (encPair encBits encA) encNat budget) :
    ComputableInSpace (fun p =>
      replayGateKind (compileAuxPDA M eStack eState (encA p.2) (s p) (t p)) p.1)
      (encPair encBits encA) (encGateKind encBits) budget := by
  let count (p : List Bool × α) := compiledGateCount mStack mState k (encA p.2).length (s p) (t p)
  let decoded (p : List Bool × α) := decodeFinWord (N := count p) p.1
  let gate (p : List Bool × α) : Fin (count p) := (decoded p).getD ⟨0, Nat.zero_lt_succ _⟩
  have hn := budget_inputLength hContext
  have hcount : ComputableInSpace count (encPair encBits encA) encNat budget :=
    compiledGateCount_inSpace mStack mState k hn hs hRadius ht
  have hdecode := decodeFinWord_inSpace hcount (budget_registers hContext)
  have hgate : ComputableInSpace (fun p => (gate p).val) (encPair encBits encA) encNat budget :=
    decodeFinWord_getD_inSpace (fun _ => Nat.zero_lt_succ _) hdecode
  have hkind := compileAuxPDA_replayKind_inSpace M eStack eState hn hs hRadius ht hgate
  refine (budget_ite (budget_optionIsSome hdecode) hkind (budget_const (.leaf false))).of_enc_eq
    fun p => congrArg (encGateKind encBits) ?_
  cases h : decoded p <;> simp [decoded, count] at h <;>
    simp [replayGateKind, gate, decoded, count, h]

open MultiTapeTM in
/-- The live Justesen seed and accumulated proof-tree weight. -/
structure ReplayWeightState where
  /-- Seed bits in increasing index order. -/
  seed : List Bool
  /-- Total weight of gates already visited, counted with multiplicity. -/
  total : ℕ

open MultiTapeTM in
/-- The framed raw seed followed by the accumulated weight in binary. -/
enc_structure encReplayWeightState : ReplayWeightState where
  seed : encBits, total : encNat

open MultiTapeTM in
/-- The framed popped gate word followed by the encoded seed and running total. -/
abbrev encReplayWeightQuery : List Bool × ReplayWeightState ↪ List Bool :=
  encPair encBits encReplayWeightState

/-- Append the popped gate's contribution to the running total. Invalid gate words
leave the total unchanged, and the seed is preserved on every input. -/
def replayWeightAdvance (C : LayeredSemiUnboundedCircuit (Fin N))
    (p : List Bool × ReplayWeightState) : ReplayWeightState :=
  match decodeFinWord (N := N) p.1 with
  | none => p.2
  | some g =>
    ⟨p.2.seed, p.2.total + WeightGenerator.evalInput
      ⟨⟨N, C.andLevel g, C.isAndGate g, g.val⟩, p.2.seed⟩⟩

/-- A canonical gate word and seed add the same gate weight used in proof-tree replay. -/
theorem replayWeightAdvance_binaryWord (C : LayeredSemiUnboundedCircuit (Fin N))
    (g : Fin N) (seed : Fin (Cslib.Code.JustesenFamily.codeLength N 0) → Bool) (total : ℕ) :
    C.replayWeightAdvance (finWord g, ⟨List.ofFn seed, total⟩) =
      ⟨List.ofFn seed, total + C.generatedGateWeight seed g⟩ := by
  rw [replayWeightAdvance, (decodeFinWord_eq_some_iff _ g).mpr rfl]
  change ReplayWeightState.mk (List.ofFn seed)
    (total + WeightGenerator.evalInput (WeightGenerator.canonicalInput C seed g)) = _
  rw [WeightGenerator.evalInput_canonicalInput]

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem gateKindAnd_inSpace :
    ComputableInSpace (fun kind : GateKind ℕ => match kind with
      | .and _ => true
      | _ => false) (encGateKind encNat) encBool
      (fun kind => (encGateKind encNat kind).length) := by
  let encArgs := encSum encNat (encPair encNat encNat)
  let encTail := encSum encArgs encUnit
  have htail : ComputableInSpace (fun x : (ℕ ⊕ (ℕ × ℕ)) ⊕ Unit => x.isLeft)
      encTail encBool (fun x => (encTail x).length) :=
    of_inO (ComputableInO.isLeft_deg encArgs encUnit).inO_one
  have hleaf : ComputableInSpace (fun _ : Bool => false) encBool encBool
      (fun b => (encBool b).length) := budget_const false
  apply ((sumElim hleaf htail).of_encIn_eq (GateKind.equivSum ℕ) fun _ => rfl).of_enc_eq
  intro kind
  cases kind with
  | leaf b => rfl
  | or => rfl
  | and children => cases children <;> rfl

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Combine the compiled gate's layer and kind queries with the seed to compute its
Justesen weight in the common budget. The same query supplies replay and layer scans. -/
theorem compileAuxPDA_weightAt_inSpace {α : Type} {enc : α ↪ List Bool}
    {word : α → List Bool} {s t budget : α → ℕ}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState)
    {gate : ∀ x : α, Fin (compiledGateCount mStack mState k (word x).length (s x) (t x))}
    {seed : α → List Bool}
    (hn : ComputableInSpace (fun x => (word x).length) enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget)
    (ht : ComputableInSpace t enc encNat budget)
    (hg : ComputableInSpace (fun x => (gate x).val) enc encNat budget)
    (hseed : ComputableInSpace seed enc encBits budget) :
    ComputableInSpace (fun x =>
      let C := compileAuxPDA M eStack eState (word x) (s x) (t x)
      WeightGenerator.evalInput ⟨⟨compiledGateCount mStack mState k (word x).length (s x) (t x),
        C.andLevel (gate x), C.isAndGate (gate x), (gate x).val⟩, seed x⟩)
      enc encNat budget := by
  let circuit (x : α) := compileAuxPDA M eStack eState (word x) (s x) (t x)
  let count (x : α) := compiledGateCount mStack mState k (word x).length (s x) (t x)
  let request (x : α) : WeightGenerator.Input :=
    ⟨⟨count x, (circuit x).andLevel (gate x), (circuit x).isAndGate (gate x), (gate x).val⟩,
      seed x⟩
  have hcount : ComputableInSpace count enc encNat budget :=
    compiledGateCount_inSpace mStack mState k hn hs hRadius ht
  have hlayer := compileAuxPDA_layer_inSpace M eStack eState hn hs hRadius ht hg
  have hlevel : ComputableInSpace (fun x => (circuit x).andLevel (gate x)) enc encNat budget :=
    budget_natDiv hlayer (budget_const 2)
  have hkind := compileAuxPDA_kind_inSpace M eStack eState hn hs hRadius ht hg
  have hand : ComputableInSpace (fun x => (circuit x).isAndGate (gate x)) enc encBool budget :=
    (budget_comp_linear gateKindAnd_inSpace hkind).of_enc_eq fun x => congrArg encBool (by
      unfold isAndGate
      cases (circuit x).kind (gate x) <;> rfl)
  have hrequest : ComputableInSpace request enc WeightGenerator.encInput budget :=
    WeightGenerator.encInput_mk_budget
      (WeightGenerator.encHeader_mk_budget hcount hlevel hand hg) hseed
  have hdepth : (fun x => (request x).header.andLevel + 1) ≼ budget := by
    apply BigOLe.trans (.of_le _) ((compiledRounds_le_budget ht).add (.const 3 _))
    intro x
    change (circuit x).andLevel (gate x) + 1 ≤ (compiledRounds (t x) + 2) + 1
    exact Nat.add_le_add_right
      (compileAuxPDA_andLevel_le M eStack eState (word x) (s x) (t x) (gate x)) 1
  have hrequestBudget : (fun x => (WeightGenerator.encInput (request x)).length +
      (request x).header.andLevel + 1) ≼ budget := by
    simpa only [Nat.add_assoc] using hrequest.length_le.add hdepth
  exact budget_comp WeightGenerator.evalInput_inSpace hrequest hrequestBudget

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- The compiled replay weight update reads its gate and the seed/total registers next to
the original read-only input. The compiler's layer and kind queries supply the Justesen
metadata in the same workspace as the stored registers and the compiler parameters. -/
theorem compileAuxPDA_replayWeightAdvance_inSpace {α : Type} {encA : α ↪ List Bool}
    {s t budget : (List Bool × ReplayWeightState) × α → ℕ}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (hContext : CoversContext encReplayWeightQuery encA budget)
    (hs : ComputableInSpace s (encPair encReplayWeightQuery encA) encNat budget)
    (hRadius : s ≼ budget)
    (ht : ComputableInSpace t (encPair encReplayWeightQuery encA) encNat budget) :
    ComputableInSpace (fun p =>
      replayWeightAdvance (compileAuxPDA M eStack eState (encA p.2) (s p) (t p)) p.1)
      (encPair encReplayWeightQuery encA) encReplayWeightState budget := by
  let count (p : (List Bool × ReplayWeightState) × α) :=
    compiledGateCount mStack mState k (encA p.2).length (s p) (t p)
  let decoded (p : (List Bool × ReplayWeightState) × α) := decodeFinWord (N := count p) p.1.1
  let gate (p : (List Bool × ReplayWeightState) × α) := (decoded p).getD ⟨0, Nat.zero_lt_succ _⟩
  have hn := budget_inputLength hContext
  have hr := budget_registers hContext
  have hcount : ComputableInSpace count (encPair encReplayWeightQuery encA) encNat budget :=
    compiledGateCount_inSpace mStack mState k hn hs hRadius ht
  have hword := budget_comp_linear (fst encBits encReplayWeightState) hr
  have hstate := budget_comp_linear (snd encBits encReplayWeightState) hr
  have hseed := encReplayWeightState_seed_budget hstate
  have htotal := encReplayWeightState_total_budget hstate
  have hdecode := decodeFinWord_inSpace hcount hword
  have hgate : ComputableInSpace (fun p => (gate p).val) _ encNat budget :=
    decodeFinWord_getD_inSpace (fun _ => Nat.zero_lt_succ _) hdecode
  have hweight := compileAuxPDA_weightAt_inSpace M eStack eState hn hs hRadius ht hgate hseed
  have hnext := encReplayWeightState_mk_budget hseed (budget_natAdd htotal hweight)
  apply (budget_ite (budget_optionIsSome hdecode) hnext hstate).of_enc_eq
  intro p
  apply congrArg encReplayWeightState
  cases hd : decoded p with
  | none => simp [replayWeightAdvance, decoded, count, hd]
  | some g => simp [replayWeightAdvance, gate, decoded, count, hd]

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
