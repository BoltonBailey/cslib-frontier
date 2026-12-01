/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.AuxPDACompiler
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.GateEncoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.BalancedCircuitSpace
import CslibFrontier.Computability.Machines.AuxPDA.BoundedSurfaceSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
# Native workspace certificates for the AuxPDA circuit compiler

The circuit dimensions are the number of bounded surfaces and the number of balancing rounds.
They can be obtained directly from the read-only input using the logarithmic space window and
polynomial clock used by the LogCFL circuit-family construction. The indexed circuit also
supports queries for its layers, gate kinds, ordered AND inputs and OR edges.
-/

public section

namespace Cslib.Circuits.Boolean.AuxPDACompiler

open _root_.Turing _root_.Turing.AuxPDA Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

private theorem compiledRounds_eq_width (t : ℕ) :
    compiledRounds t = 6 * (4 * t + 3).size := by
  rw [compiledRounds, roundsForSize, Nat.log2_eq_size_sub_one,
    Nat.sub_add_cancel (Nat.size_pos.mpr (by omega))]

/-- The round count uses the binary width of a positive tree-size bound. -/
theorem compiledRounds_inSpace {α : Type} {enc : α ↪ List Bool} {t budget : α → ℕ}
    (ht : ComputableInSpace t enc encNat budget) :
    ComputableInSpace (fun x => compiledRounds (t x)) enc encNat budget := by
  have hsize := budget_natAdd (budget_natMul (budget_const 4) ht) (budget_const 3)
  have hrounds := budget_natMul (budget_const 6) (budget_comp_linear natSize hsize)
  exact hrounds.of_enc_eq fun x => congrArg encNat (compiledRounds_eq_width (t x))

/-- The numeric round count is linear in any budget that computes the binary clock. -/
theorem compiledRounds_le_budget {α : Type} {enc : α ↪ List Bool}
    {t budget : α → ℕ} (ht : ComputableInSpace t enc encNat budget) :
    (fun x => compiledRounds (t x)) ≼ budget := by
  have htree := budget_natAdd (budget_natMul (budget_const 4) ht) (budget_const 3)
  have hsize : (fun x => (4 * t x + 3).size) ≼ budget := by
    simpa only [length_encNat_eq_size] using htree.length_le
  simpa only [compiledRounds_eq_width] using hsize.const_mul 6

/-- Compute the circuit dimensions from the encoded input for the compiler's logarithmic window
and polynomial clock, within logarithmic workspace. -/
theorem compiledDimensions_inSpace {α : Type} (enc : α ↪ List Bool)
    (stackSize stateCount tapes spaceFactor timeFactor timeDegree : ℕ) :
    ComputableInSpace
      (fun x =>
        let n := (enc x).length
        (compiledSurfaceCount stackSize stateCount tapes n (spaceFactor * (Nat.log2 n + 1)),
          compiledRounds (timeFactor * (n + 1) ^ timeDegree)))
      enc (encPair encNat encNat) (fun x => Nat.log2 (enc x).length + 1) := by
  have hn := inputLength_inSpace enc
  have hwidth := budget_comp_linear natSize hn
  have hlog := budget_natSucc (budget_natPred hwidth)
  have hspace : ComputableInSpace (fun x => spaceFactor * (Nat.log2 (enc x).length + 1))
      enc encNat (fun x => Nat.log2 (enc x).length + 1) :=
    (budget_natMul (budget_const spaceFactor) hlog).of_enc_eq
      fun x => congrArg encNat (by rw [Nat.log2_eq_size_sub_one])
  have hRadius : (fun x => spaceFactor * (Nat.log2 (enc x).length + 1)) ≼
      (fun x => Nat.log2 (enc x).length + 1) := .of_le_linear spaceFactor 0 fun _ => by simp
  have htime := budget_natMul (budget_const timeFactor)
    (budget_natPow (budget_natSucc hn) timeDegree)
  exact budget_prod (AuxPDA.boundedSurfaceCard_inSpace stackSize (stateCount + 1) tapes hn
    hspace hRadius) (compiledRounds_inSpace htime)

/-- The binary gate count of the indexed compiler fits in the workspace used for its parameters
and bounded surfaces. -/
theorem compiledGateCount_inSpace {α : Type} {enc : α ↪ List Bool} {n s t budget : α → ℕ}
    (stackSize stateCount tapes : ℕ)
    (hn : ComputableInSpace n enc encNat budget) (hs : ComputableInSpace s enc encNat budget)
    (hRadius : s ≼ budget) (ht : ComputableInSpace t enc encNat budget) :
    ComputableInSpace (fun x => compiledGateCount stackSize stateCount tapes (n x) (s x) (t x))
      enc encNat budget :=
  balancedGateCount_inSpace (boundedSurfaceCard_inSpace stackSize (stateCount + 1) tapes
    hn hs hRadius) (compiledRounds_inSpace ht)

section Gates

variable {α : Type} {enc : α ↪ List Bool} {s t budget : α → ℕ} {word : α → List Bool}
  {k mStack mState : ℕ} {StackSym State : Type*}
  (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
  {gate : ∀ x : α, Fin (compiledGateCount mStack mState k (word x).length (s x) (t x))}

/-- Read the layer of a compiled gate within the workspace for its ID and compiler parameters. -/
theorem compileAuxPDA_layer_inSpace
    (hn : ComputableInSpace (fun x => (word x).length) enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget)
    (ht : ComputableInSpace t enc encNat budget)
    (hg : ComputableInSpace (fun x => (gate x).val) enc encNat budget) :
    ComputableInSpace (fun x => (compileAuxPDA M eStack eState (word x) (s x) (t x)).layer
      (gate x)) enc encNat budget :=
  balancedCircuitFin_layer_inSpace
    (boundedSurfaceCard_inSpace mStack (mState + 1) k hn hs hRadius)
    (compiledRounds_inSpace ht) hg

/-- Read the kind and ordered AND inputs of a compiled gate in the same workspace. -/
theorem compileAuxPDA_kind_inSpace
    (hn : ComputableInSpace (fun x => (word x).length) enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget)
    (ht : ComputableInSpace t enc encNat budget)
    (hg : ComputableInSpace (fun x => (gate x).val) enc encNat budget) :
    ComputableInSpace (fun x => ((compileAuxPDA M eStack eState (word x) (s x) (t x)).kind
      (gate x)).map Fin.val) enc (encGateKind encNat) budget := by
  let M' := M.withEmptyStackHalt
  let drained := drainStateEquivFin eState
  have hstart : ComputableInSpace (fun x =>
      (drainSurfaceEquivFin eStack eState (word x) (s x)
        (initBoundedSurface M' (word x) (s x))).val)
      enc encNat budget :=
    (boundedSurfaceStartIndex_inSpace mStack (mState + 1) k
      (optionEquivFin drained (some M'.q₀)).val hs hRadius).of_enc_eq fun x =>
        congrArg encNat (boundedSurfaceStartIndex_eq M' eStack drained (word x) (s x)).symm
  exact balancedCircuitFin_kind_inSpace
    (boundedSurfaceCard_inSpace mStack (mState + 1) k hn hs hRadius)
    (compiledRounds_inSpace ht) hstart hg

end Gates

/-- Query an OR edge of the compiled AuxPDA circuit within the common workspace for its stored
gate indices, clock and space window, using the original input as a read-only context. -/
theorem compileAuxPDA_orChild_inSpace {α ρ : Type} {encA : α ↪ List Bool}
    {encR : ρ ↪ List Bool} {s t budget : ρ × α → ℕ}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    {parent child : ∀ p : ρ × α,
      Fin (compiledGateCount mStack mState k (encA p.2).length (s p) (t p))}
    (hContext : CoversContext encR encA budget)
    (hs : ComputableInSpace s (encPair encR encA) encNat budget) (hRadius : s ≼ budget)
    (ht : ComputableInSpace t (encPair encR encA) encNat budget)
    (hg : ComputableInSpace (fun p => (parent p).val) (encPair encR encA) encNat budget)
    (hc : ComputableInSpace (fun p => (child p).val) (encPair encR encA) encNat budget) :
    ComputableInSpace (fun p : ρ × α =>
      let G := Fin (compiledGateCount mStack mState k (encA p.2).length (s p) (t p))
      let C : LayeredSemiUnboundedCircuit G :=
        compileAuxPDA (k := k) (mStack := mStack) (mState := mState) M eStack eState
          (encA p.2) (s p) (t p)
      @decide (@LayeredSemiUnboundedCircuit.orChild G C (parent p) (child p))
        (Classical.propDecidable _)) (encPair encR encA) encBool budget := by
  let : Fintype StackSym := Fintype.ofEquiv _ eStack.symm
  let : Fintype State := Fintype.ofEquiv _ eState.symm
  let M' := M.withEmptyStackHalt
  let drained := drainStateEquivFin eState
  let e (p : ρ × α) := drainSurfaceEquivFin (k := k) eStack eState (encA p.2) (s p)
  let read (p : ρ × α) (i : ℕ) :=
    boundedSurfaceInputSymbol mStack (mState + 1) k (s p) i (encA p.2)
  let accept (p : ρ × α) (v : ℕ) :=
    (boundedSurfaceDigits mStack (mState + 1) k (s p) v).acceptsEmpty
  let stay (p : ρ × α) (u v : ℕ) :=
    boundedStayWithSymbol eStack drained M' (encA p.2).length (s p) u v (read p u)
  let pushPop (p : ρ × α) (u a b v : ℕ) :=
    boundedPushPopWithSymbols eStack drained M' (encA p.2).length (s p) u a b v
      (read p u) (read p b)
  have hread_eq (p : ρ × α) (u : BoundedSurfaceCfg k StackSym (Option State)
      (encA p.2) (s p)) : read p (e p u).val = u.inputSymbol :=
    boundedSurfaceInputSymbol_eq (eStack := eStack) (eState := drained) u
  have hn := budget_inputLength hContext
  have hread {i : ρ × α → ℕ}
      (hi : ComputableInSpace i (encPair encR encA) encNat budget) :
      ComputableInSpace (fun p => read p (i p)) (encPair encR encA)
        (encOption encBool) budget :=
    boundedSurfaceInputSymbol_inSpace mStack (mState + 1) k hContext hi hs hRadius
  refine (@balancedCircuitFin_orChild_inSpace (α := ρ × α)
    (enc := encPair encR encA) (budget := budget)
    (S := fun p => boundedSurfaceCard mStack (mState + 1) k (encA p.2).length (s p))
    (R := fun p => compiledRounds (t p)) (parent := parent) (child := child)
    (start := fun p => e p (initBoundedSurface M' (encA p.2) (s p)))
    (accept := fun p v => ((e p).symm v).IsAcceptingEmpty)
    (stay := fun p u v => M'.BoundedStayStep ((e p).symm u) ((e p).symm v))
    (pushPop := fun p u a b v =>
      M'.BoundedPushPopStep ((e p).symm u) ((e p).symm a) ((e p).symm b) ((e p).symm v))
    (fun _ _ => Classical.propDecidable _)
    (fun _ _ _ => Classical.propDecidable _)
    (fun _ _ _ _ _ => Classical.propDecidable _)
    accept stay pushPop ?_ ?_ ?_ ?_ ?_ ?_
    (boundedSurfaceCard_inSpace mStack (mState + 1) k hn hs hRadius)
    (compiledRounds_inSpace ht) hg hc).of_enc_eq ?_
  · intro p v
    exact boundedSurfaceDigits_acceptsEmpty_iff eStack drained (encA p.2) (s p) v
  · intro p u v
    obtain ⟨u, rfl⟩ := (e p).surjective u
    obtain ⟨v, rfl⟩ := (e p).surjective v
    dsimp only [stay]
    rw [hread_eq p u, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact boundedStayWithSymbol_eq_true eStack drained M' u v
  · intro p u a b v
    obtain ⟨u, rfl⟩ := (e p).surjective u
    obtain ⟨a, rfl⟩ := (e p).surjective a
    obtain ⟨b, rfl⟩ := (e p).surjective b
    obtain ⟨v, rfl⟩ := (e p).surjective v
    dsimp only [pushPop]
    rw [hread_eq p u, hread_eq p b]
    simp only [Equiv.symm_apply_apply]
    exact boundedPushPopWithSymbols_eq_true eStack drained M' u a b v
  · intro v hv
    exact boundedSurfaceDigits_acceptsEmpty_inSpace mStack (mState + 1) k hv hs hRadius
  · intro u v hu hv
    exact boundedStayWithSymbol_inSpace eStack drained M' hn hs hRadius hu hv (hread hu)
  · intro u a b v hu ha hb hv
    exact boundedPushPopWithSymbols_inSpace eStack drained M' hn hs hRadius
      hu ha hb hv (hread hu) (hread hb)
  · intro p
    apply congrArg encBool
    dsimp only [compileAuxPDA, e, M']
    congr 1

end Cslib.Circuits.Boolean.AuxPDACompiler
