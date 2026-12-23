/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.BalancedCircuitSpace
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ReplayQuery
import CslibFrontier.Computability.Machines.AuxPDA.BoundedSurfaceSpace
import CslibFrontier.Computability.Machines.AuxPDA.Counting

/-!
# Tests for the normal-form `AuxPDA → LayeredSemiUnboundedCircuit` compiler

Checked witnesses exercising:
1. Bounded-space surface enumeration (`BoundedSurfaceCfg`, `boundedSurfaceEquivFin`,
   `boundedSurfaceCard_le_surfaceCfgBound`) and the `Turing.window s` boundary for
   `applyBoundedTapes?` (stepping inside `[-1, 1]` returns `some`; stepping to `2 ∉ [-1, 1]`
   returns `none`).
2. Concrete push-pop `AuxPDA` (`dyck1AuxPDA`, recognizing balanced Dyck-1 parentheses with `false`
   = `(` and `true` = `)`):
   * compiled through `compileAuxPDA` to a strictly normal-form `LayeredSemiUnboundedCircuit`
     (`InNormalForm`),
   * `Eval outputGate ↔ Accepts` verified on accepting words (`[]`, `[false, true]`,
     `[false, false, true, true]`) and rejecting words (`[true]`, `[false]`, `[true, false]`),
   * `compileAuxPDA_exists_minIsolating_seed` (Work Package 1) instantiated directly on the
     compiled circuit,
   * computable `DecidableRel (compileAuxPDA …).orChild` exercised directly on `dyck1Circuit`.
3. Direct `compileAuxPDA` size, depth, min-isolation, positive/negative evaluation, and
   `WeightGenerator.generatedGateWeight_certified` witnesses on `dyck1Circuit`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.AuxPDACircuitCompiler

open Turing Turing.AuxPDA Turing.MultiTapeTM
open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.BitString Cslib.Code.JustesenFamily
open Cslib.Circuits.Boolean.AuxPDACompiler

/-! ## 1. Window boundary witness for `BoundedSurfaceCfg` and `applyBoundedTapes?` -/

-- Two ternary tape words, with heads at opposite ends of the radius-one window.
example :
    let d : BoundedSurfaceDigits := ⟨0, 0, 2, 20 * 27 + 4, 0, 0⟩
    d.workHead 2 1 0 = 0 ∧ d.workHead 2 1 1 = 2 ∧
      d.workSymbol 2 1 0 = 2 ∧ d.workSymbol 2 1 1 = 1 ∧
      d.writtenWorkTapeWord 2 1 1 2 = 5 := by decide

private def unitEquivFin1 : Unit ≃ Fin 1 where
  toFun _ := ⟨0, by decide⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := by fin_cases i; rfl

-- Initial work heads occupy the center cell on both radius-one tapes.
example : boundedSurfaceStartIndex 1 1 2 1 1 = 135594 := by decide

-- The same numbered layout reads a data cell and leaves both end cells blank.
example :
    boundedSurfaceInputSymbol 1 1 0 0 0 [true] = none ∧
    boundedSurfaceInputSymbol 1 1 0 0 12 [true] = some true ∧
    boundedSurfaceInputSymbol 1 1 0 0 24 [true] = none := by
  decide

-- The first head sees true and the other sees false, in tape order.
example :
    let d : BoundedSurfaceDigits := ⟨0, 1, 2, 20 * 27 + 4, 1, 0⟩
    let symbols : Fin 2 → Option Bool := fun i => some (i.val == 0)
    d.matchesObservation 1 () (some ()) symbols unitEquivFin1 unitEquivFin1 = true ∧
    d.matchesObservation 1 () (some ()) (fun i => symbols i.rev)
      unitEquivFin1 unitEquivFin1 = false := by
  decide

-- Check clamping and the state, stack and output summaries alongside the boundary write.
example :
    let before : BoundedSurfaceDigits := ⟨2, 1, 2, 0, 0, 0⟩
    let after : BoundedSurfaceDigits := ⟨2, 0, 1, 2, 1, 1⟩
    let act : Turing.Action 1 Bool Unit :=
      ⟨.pos, fun _ => (some (some true), .neg), some true, none⟩
    before.matchesTapeAction after 1 1 act (some ()) unitEquivFin1 unitEquivFin1 = true ∧
    before.matchesTapeAction { after with output := 2 } 1 1 act (some ())
      unitEquivFin1 unitEquivFin1 = false ∧
    before.matchesTapeAction after 1 1
      { act with workTapes := fun _ : Fin 1 => (some (some true), .pos) }
      (some ()) unitEquivFin1 unitEquivFin1 = false := by
  decide

open ComputableInSpaceWithOutput in
example :
    ComputableInSpaceWithOutput (fun id => (boundedSurfaceDigits 1 1 2 1 id).workSymbol 2 1 1)
      encNat encNat (fun id => (encNat id).length) ∧
    ComputableInSpaceWithOutput
      (fun id => (boundedSurfaceDigits 1 1 2 1 id).writtenWorkTapeWord 2 1 1 2)
      encNat encNat (fun id => (encNat id).length) := by
  have hid := budget_id (enc := encNat) (.refl _)
  have hs : ComputableInSpaceWithOutput (fun _ => 1) encNat encNat (fun id => (encNat id).length) :=
    budget_const 1
  have hr : (fun _ : ℕ => 1) ≼ (fun id => (encNat id).length) :=
    .of_le_linear 0 1 fun _ => by simp
  have hd := boundedSurfaceDigits_inSpace 1 1 2 hid hs hr
  exact ⟨BoundedSurfaceDigits.workSymbol_inSpace (1 : Fin 2) hd hs hr,
    BoundedSurfaceDigits.writtenWorkTapeWord_inSpace (1 : Fin 2) hd hs hr (budget_const 2)⟩

/-- A 1-tape bounded surface configuration with head at the right boundary `+1 ∈ window 1`:
moving left stays inside `[-1, 1]` (`isSome`), while moving right leaves `[-1, 1]` (`none`). -/
example :
    let b : BoundedSurfaceCfg 1 Unit Unit [] 1 :=
      { inputPos := ⟨1, by decide⟩
        state := some ()
        workTapes := fun _ _ => none
        workTapePos := fun _ => ⟨1, by decide⟩
        topSym := none
        outputSummary := .empty }
    let moveRight : Turing.Action 1 Bool Unit :=
      { inputTape := 0, workTapes := fun _ => (some (some true), 1), output := none,
        state := some () }
    let moveLeft : Turing.Action 1 Bool Unit :=
      { inputTape := 0, workTapes := fun _ => (some (some true), -1), output := none,
        state := some () }
    applyBoundedTapes? moveRight b none = none ∧
    (applyBoundedTapes? moveLeft b none).isSome = true := by
  intro b moveRight moveLeft
  refine ⟨?_, ?_⟩
  · unfold applyBoundedTapes?
    split_ifs with h
    · exfalso
      have h0 := h 0
      simp [b, moveRight, Turing.mem_window] at h0
    · rfl
  · unfold applyBoundedTapes?
    split_ifs with h
    · rfl
    · exfalso
      apply h
      intro i
      fin_cases i
      simp [b, moveLeft, Turing.mem_window]

/-! ## 2. Concrete Dyck-1 `AuxPDA` compiled to a normal-form semi-unbounded circuit -/

private def dyck1Balance : ℕ → List Bool → Bool
  | depth, [] => depth == 0
  | depth, false :: rest => dyck1Balance (depth + 1) rest
  | 0, true :: _ => false
  | depth + 1, true :: rest => dyck1Balance depth rest

private abbrev pushAct : AuxPDA.Action 0 Bool Unit Unit :=
  ⟨{ inputTape := 1, workTapes := Fin.elim0, output := none, state := some () }, .push ()⟩

private abbrev popAct : AuxPDA.Action 0 Bool Unit Unit :=
  ⟨{ inputTape := 1, workTapes := Fin.elim0, output := none, state := some () }, .pop⟩

private abbrev haltAct (b : Bool) : AuxPDA.Action 0 Bool Unit Unit :=
  ⟨{ inputTape := 0, workTapes := Fin.elim0, output := some b, state := none }, .stay⟩

private def dyck1Tr : Option Bool → Option Unit → List (AuxPDA.Action 0 Bool Unit Unit)
  | some false, _ => [pushAct]
  | some true, some () => [popAct]
  | some true, none => [haltAct false]
  | none, none => [haltAct true]
  | none, some () => [haltAct false]

private def dyck1Counting : CountingAuxPDA 0 Bool Unit Unit where
  q₀ := ()
  tr _ inp _ top := dyck1Tr inp top

private abbrev dyck1AuxPDA : AuxPDA 0 Bool Unit Unit := dyck1Counting.toAuxPDA

private instance (q : Unit) (inp : Option Bool) (work : Fin 0 → Option Bool)
    (top : Option Unit) (act : AuxPDA.Action 0 Bool Unit Unit) :
    Decidable (dyck1AuxPDA.Tr q inp work top act) := by
  change Decidable (act ∈ dyck1Tr inp top)
  infer_instance

-- Reading the push and pop at different positions must restore the original empty top.
example :
    let word := [false, true]
    let src := initBoundedSurface dyck1AuxPDA word 0
    let mid := { src with inputPos := 2, topSym := some () }
    let dst := { src with inputPos := 3 }
    let index := boundedSurfaceEquivFin unitEquivFin1 unitEquivFin1 word 0
    let pushSymbol := boundedSurfaceInputSymbol 1 1 0 0 (index src).val word
    let popSymbol := boundedSurfaceInputSymbol 1 1 0 0 (index mid).val word
    boundedPushPopWithSymbols unitEquivFin1 unitEquivFin1 dyck1AuxPDA word.length 0
        (index src).val (index mid).val (index mid).val (index dst).val
        pushSymbol popSymbol = true ∧
    ¬ boundedPushPopWithSymbols unitEquivFin1 unitEquivFin1 dyck1AuxPDA word.length 0
        (index src).val (index mid).val (index mid).val (index { dst with topSym := some () }).val
        pushSymbol popSymbol = true := by
  dsimp only
  rw [boundedSurfaceInputSymbol_eq, boundedSurfaceInputSymbol_eq]
  rw [boundedPushPopWithSymbols_eq_true, boundedPushPopWithSymbols_eq_true]
  decide

private def dyck1Cfg (w : List Bool) (pos : Fin (w.length + 2)) (stack : List Unit) :
    AuxPDA.Cfg 0 Bool Unit Unit w :=
  ⟨⟨some (), pos, Fin.elim0, Fin.elim0, []⟩, stack⟩

private lemma dyck1Cfg_init (w : List Bool) :
    dyck1AuxPDA.initCfg w = dyck1Cfg w ⟨1, by omega⟩ [] := by
  refine AuxPDA.Cfg.ext (Turing.Cfg.ext_zero_tapes rfl ?_ rfl) rfl
  ext
  change (1 : ℕ) % (w.length + 2) = 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma haltsWithin_singleton_of_eq {w : List Bool} {fuel : ℕ}
    {c c' : AuxPDA.Cfg 0 Bool Unit Unit w} {act : AuxPDA.Action 0 Bool Unit Unit}
    (hact : dyck1Counting.actions c = [act]) (happly : act.apply? c = some c')
    (hnext : dyck1Counting.HaltsWithin fuel c') : dyck1Counting.HaltsWithin (fuel + 1) c := by
  refine .step (by simp [hact]) (fun idx => ?_) (fun idx nextCfg h => ?_)
  · have h0 : idx.val = 0 := by have := idx.isLt; simp [hact] at this; omega
    simp [hact, h0, happly]
  · have h0 : idx.val = 0 := by have := idx.isLt; simp [hact] at this; omega
    simp only [hact, h0, List.getElem_cons_zero, happly, Option.some.injEq] at h
    exact h ▸ hnext

private lemma acceptCount_singleton_of_eq {w : List Bool} {fuel : ℕ}
    {c c' : AuxPDA.Cfg 0 Bool Unit Unit w} {act : AuxPDA.Action 0 Bool Unit Unit}
    (hstate : c.tapes.state = some ()) (hact : dyck1Counting.actions c = [act])
    (happly : act.apply? c = some c') :
    dyck1Counting.acceptCount (fuel + 1) c = dyck1Counting.acceptCount fuel c' := by
  rw [CountingAuxPDA.acceptCount, CountingAuxPDA.branchCount_succ _ _ _ _ () hstate]
  have hlen : (dyck1Counting.actions c).length = 1 := by rw [hact]; rfl
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · have h0 : (dyck1Counting.actions c)[0]'(by omega) = act := by simp [hact]
    rw [h0, happly]
    rfl
  · intro j _ hj; exfalso; apply hj; ext; omega
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma acceptCount_of_halted {w : List Bool} {fuel : ℕ}
    {c : AuxPDA.Cfg 0 Bool Unit Unit w} (hh : c.Halted) :
    dyck1Counting.acceptCount fuel c = if c.tapes.output == [true] then 1 else 0 := by
  rw [CountingAuxPDA.acceptCount, CountingAuxPDA.branchCount,
    dyck1Counting.branches_of_halted hh, Finset.filter_singleton]
  simp only [CountingAuxPDA.runBranch_nil, Option.any_some, beq_iff_eq]
  split_ifs <;> simp

private lemma dyck1_halts_and_count (w : List Bool) :
    ∀ (rest : List Bool) (i : ℕ) (hi : i + rest.length = w.length),
      w.drop i = rest → ∀ (stack : List Unit),
      dyck1Counting.HaltsWithin (rest.length + 1) (dyck1Cfg w ⟨i + 1, by omega⟩ stack) ∧
      dyck1Counting.acceptCount (rest.length + 1) (dyck1Cfg w ⟨i + 1, by omega⟩ stack) =
        if dyck1Balance stack.length rest then 1 else 0 := by
  intro rest
  induction rest with
  | nil =>
    intro i hi _ stack
    have hiEq : i = w.length := by simp only [List.length_nil, add_zero] at hi; exact hi
    have hinp : (dyck1Cfg w ⟨i + 1, by omega⟩ stack).tapes.inputSymbol = none :=
      Turing.inputSymbol_eq_none_of_boundary (.inr (by simp [dyck1Cfg, hiEq]))
    have hact : dyck1Counting.actions (dyck1Cfg w ⟨i + 1, by omega⟩ stack) =
        dyck1Tr none stack.head? := by
      change dyck1Tr (dyck1Cfg w ⟨i + 1, by omega⟩ stack).tapes.inputSymbol stack.head? = _
      rw [hinp]
    cases stack with
    | nil =>
      refine ⟨haltsWithin_singleton_of_eq hact rfl (.halt rfl), ?_⟩
      rw [List.length_nil, acceptCount_singleton_of_eq rfl hact rfl, acceptCount_of_halted rfl]
      rfl
    | cons _ _ =>
      refine ⟨haltsWithin_singleton_of_eq hact rfl (.halt rfl), ?_⟩
      rw [List.length_nil, acceptCount_singleton_of_eq rfl hact rfl, acceptCount_of_halted rfl]
      rfl
  | cons b rest ih =>
    intro i hi hdrop stack
    have hilt : i < w.length := by simp at hi; omega
    have hwi : w[i] = b := by
      have h := congrArg List.head? hdrop
      simpa [List.head?_drop, hilt] using h
    have hinp : (dyck1Cfg w ⟨i + 1, by omega⟩ stack).tapes.inputSymbol = some b := by
      have h := Turing.inputSymbolInner (cfg := (dyck1Cfg w ⟨i + 1, by omega⟩ stack).tapes) i
        (by simp [dyck1Cfg]; omega) hilt
      simpa [hwi] using h
    have hact : dyck1Counting.actions (dyck1Cfg w ⟨i + 1, by omega⟩ stack) =
        dyck1Tr (some b) stack.head? := by
      change dyck1Tr (dyck1Cfg w ⟨i + 1, by omega⟩ stack).tapes.inputSymbol stack.head? = _
      rw [hinp]
    have hmove : Turing.moveInputPos (⟨i + 1, by omega⟩ : Fin (w.length + 2)) 1 =
        ⟨(i + 1) + 1, by omega⟩ := by
      simpa using Turing.moveInputPos_pos_of_ne_right (⟨i + 1, by omega⟩ : Fin (w.length + 2))
        (by simp; omega)
    have hdrop' : w.drop (i + 1) = rest := by
      have := congrArg List.tail hdrop
      simpa [List.tail_drop] using this
    cases b with
    | false =>
      have hnextCfg : pushAct.apply? (dyck1Cfg w ⟨i + 1, by omega⟩ stack) =
          some (dyck1Cfg w ⟨(i + 1) + 1, by omega⟩ (() :: stack)) :=
        AuxPDA.Action.apply?_eq_some_iff.mpr
          ⟨() :: stack, rfl, AuxPDA.Cfg.ext (Turing.Cfg.ext_zero_tapes rfl hmove.symm rfl) rfl⟩
      obtain ⟨hH, hC⟩ := ih (i + 1) (by simp at hi; omega) hdrop' (() :: stack)
      refine ⟨haltsWithin_singleton_of_eq hact hnextCfg hH, ?_⟩
      rw [List.length_cons, acceptCount_singleton_of_eq rfl hact hnextCfg]
      exact hC
    | true =>
      cases stack with
      | nil =>
        refine ⟨haltsWithin_singleton_of_eq hact rfl (.halt rfl), ?_⟩
        rw [List.length_cons, acceptCount_singleton_of_eq rfl hact rfl, acceptCount_of_halted rfl]
        rfl
      | cons _ restStack =>
        have hnextCfg : popAct.apply? (dyck1Cfg w ⟨i + 1, by omega⟩ (() :: restStack)) =
            some (dyck1Cfg w ⟨(i + 1) + 1, by omega⟩ restStack) :=
          AuxPDA.Action.apply?_eq_some_iff.mpr
            ⟨restStack, rfl, AuxPDA.Cfg.ext (Turing.Cfg.ext_zero_tapes rfl hmove.symm rfl) rfl⟩
        obtain ⟨hH, hC⟩ := ih (i + 1) (by simp at hi; omega) hdrop' restStack
        refine ⟨haltsWithin_singleton_of_eq hact hnextCfg hH, ?_⟩
        rw [List.length_cons, acceptCount_singleton_of_eq rfl hact hnextCfg]
        exact hC

private lemma dyck1_decides :
    dyck1AuxPDA.DecidesInTimeAndSpace encBits {w | dyck1Balance 0 w = true}
      (fun _ => 0) (fun w => w.length + 1) := by
  have hcounts : dyck1Counting.CountsInTimeAndSpace encBits
      (fun w => if dyck1Balance 0 w then 1 else 0) (fun _ => 0) (fun w => w.length + 1) := by
    intro w
    obtain ⟨hH, hC⟩ := dyck1_halts_and_count w w 0 (by simp) (by simp) []
    rw [← dyck1Cfg_init w] at hH hC
    exact ⟨AuxPDA.runsInSpace_zero_tapes _ _ _, hH, hC.symm⟩
  exact hcounts.decidesInTimeAndSpace fun w => by
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> simp [*]

/-- Compiled normal-form circuit for `dyck1AuxPDA` on word `w`. -/
private abbrev dyck1Circuit (w : List Bool) :=
  compileAuxPDA dyck1AuxPDA unitEquivFin1 unitEquivFin1 w 0 (w.length + 1)

private abbrev dyck1Out (w : List Bool) :=
  compiledOutputGate 1 1 0 w.length 0 (w.length + 1)

-- Read the two parameters of the Dyck compiler directly from its input.
example : ComputableInSpaceWithOutput
    (fun w : List Bool => (compiledSurfaceCount 1 1 0 w.length 0, compiledRounds (w.length + 1)))
    encBits (encProd encNat encNat) (fun w => Nat.log2 w.length + 1) := by
  simpa only [encBits_apply, Nat.zero_mul, pow_one, one_mul] using
    compiledDimensions_inSpace encBits 1 1 0 0 1 1

private abbrev DyckEmptySurface := Fin (compiledSurfaceCount 1 1 0 0 0)

private abbrev encDyckEmptySurface : DyckEmptySurface ↪ List Bool :=
  Fin.valEmbedding.trans encNat

-- The drain-augmented compiler's accepting endpoints are read from the binary surface ID.
open ComputableInSpaceWithOutput in
example : ComputableInSpaceWithOutput
    (fun v : DyckEmptySurface =>
      decide ((drainSurfaceEquivFin unitEquivFin1 unitEquivFin1 [] 0).symm v).IsAcceptingEmpty)
    encDyckEmptySurface encBool (fun v => (encDyckEmptySurface v).length) := by
  have hi := (budget_id (enc := encDyckEmptySurface) (.refl _)).of_enc_eq
    (g := fun v : DyckEmptySurface => v.val) (encC := encNat) fun _ => rfl
  refine (boundedSurfaceDigits_acceptsEmpty_inSpace 1 2 0 hi
    (budget_const 0) (.of_le fun _ => Nat.zero_le _)).of_enc_eq fun v => congrArg encBool ?_
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact (boundedSurfaceDigits_acceptsEmpty_iff unitEquivFin1
    ((Equiv.optionCongr unitEquivFin1).trans (finSuccEquiv 1).symm) [] 0 v).symm

/-- For every word `w`, the compiled `dyck1AuxPDA` circuit is strictly in `InNormalForm`, agrees
exactly with `dyck1Balance 0 w = true` and `dyck1AuxPDA.Accepts w`, and admits a min-isolating
Justesen seed. -/
private theorem dyck1Circuit_spec (w : List Bool) :
    (dyck1Circuit w).InNormalForm ∧
    ((dyck1Circuit w).Eval (dyck1Out w) ↔ dyck1AuxPDA.Accepts w) ∧
    ((dyck1Circuit w).Eval (dyck1Out w) ↔ dyck1Balance 0 w = true) ∧
    (∃ seed, (dyck1Circuit w).IsMinIsolating ((dyck1Circuit w).generatedGateWeight seed)) := by
  obtain ⟨hs, ht, hacc⟩ := dyck1_decides w
  have heval := compileAuxPDA_eval_iff dyck1AuxPDA unitEquivFin1 unitEquivFin1 w hs ht
  exact ⟨compileAuxPDA_inNormalForm dyck1AuxPDA unitEquivFin1 unitEquivFin1 w 0 (w.length + 1),
    heval, heval.trans hacc.symm,
    compileAuxPDA_exists_minIsolating_seed dyck1AuxPDA unitEquivFin1 unitEquivFin1 w 0
      (w.length + 1)⟩

/-- Concrete accepting and rejecting witnesses through the compiled normal-form circuit:
accepts `[]`, `()`, `(())`, and rejects `)`, `(`, `)(`. -/
example :
    (dyck1Circuit []).Eval (dyck1Out []) ∧
    (dyck1Circuit [false, true]).Eval (dyck1Out [false, true]) ∧
    (dyck1Circuit [false, false, true, true]).Eval (dyck1Out [false, false, true, true]) ∧
    ¬(dyck1Circuit [true]).Eval (dyck1Out [true]) ∧
    ¬(dyck1Circuit [false]).Eval (dyck1Out [false]) ∧
    ¬(dyck1Circuit [true, false]).Eval (dyck1Out [true, false]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (dyck1Circuit_spec []).2.2.1.mpr (by decide)
  · exact (dyck1Circuit_spec [false, true]).2.2.1.mpr (by decide)
  · exact (dyck1Circuit_spec [false, false, true, true]).2.2.1.mpr (by decide)
  · intro h; exact absurd ((dyck1Circuit_spec [true]).2.2.1.mp h) (by decide)
  · intro h; exact absurd ((dyck1Circuit_spec [false]).2.2.1.mp h) (by decide)
  · intro h; exact absurd ((dyck1Circuit_spec [true, false]).2.2.1.mp h) (by decide)

/-- Computable `DecidableRel` on `(dyck1Circuit w).orChild` synthesizes cleanly and agrees with
`(dyck1Circuit w).orChild`. -/
example (w : List Bool)
    (g c : Fin (compiledGateCount 1 1 0 w.length 0 (w.length + 1))) :
    decide ((dyck1Circuit w).orChild g c) = true ↔ (dyck1Circuit w).orChild g c :=
  decide_eq_true_iff

/-! ## 3. Direct `compileAuxPDA` and `WeightGenerator` certification witness on `dyck1` -/

example :
    Cslib.PolynomiallyBounded (fun n => compiledGateCount 1 1 0 n 0 (n + 1)) ∧
    (dyck1Circuit [false, true]).Eval (dyck1Out [false, true]) ∧
    ¬(dyck1Circuit [true, false]).Eval (dyck1Out [true, false]) ∧
    (∀ w, ∃ seed, (dyck1Circuit w).IsMinIsolating ((dyck1Circuit w).generatedGateWeight seed)) ∧
    ∃ (spaceFactor weightDegree : ℕ) (time : WeightGenerator.Input → ℕ) (kw : ℕ)
      (StateW : Type) (_ : Finite StateW) (tm : MultiTapeTM kw Bool StateW),
      ∀ w (seed : Fin (codeLength (compiledGateCount 1 1 0 w.length 0 (w.length + 1)) 0) → Bool)
        (g : Fin (compiledGateCount 1 1 0 w.length 0 (w.length + 1))),
        let C := dyck1Circuit w
        let N := compiledGateCount 1 1 0 w.length 0 (w.length + 1)
        let input := WeightGenerator.canonicalInput C seed g
        C.generatedGateWeight seed g < (2 * (N + 1)) ^ weightDegree ∧
        tm.ComputesInTimeAndSpace (WeightGenerator.encInput input)
          (encNat (C.generatedGateWeight seed g))
          (time input) (spaceFactor * (depthConstant 1 1 + 1) * (Nat.log2 N + 1)) := by
  obtain ⟨_, spf, wdFn, time, kw, StateW, hfinW, tm, hcert⟩ :=
    WeightGenerator.generatedGateWeight_certified
  refine ⟨by simpa only [Nat.zero_mul, one_mul, pow_one] using
      compileAuxPDA_gateCount_polynomiallyBounded 1 1 0 0 1 1,
    (dyck1Circuit_spec [false, true]).2.2.1.mpr (by decide),
    fun h => absurd ((dyck1Circuit_spec [true, false]).2.2.1.mp h) (by decide),
    fun w => compileAuxPDA_exists_minIsolating_seed dyck1AuxPDA unitEquivFin1 unitEquivFin1 w 0
      (w.length + 1),
    spf, wdFn (depthConstant 1 1), time, kw, StateW, hfinW, tm, fun w seed g => ?_⟩
  have hdepth : (dyck1Circuit w).andLevel g ≤
      depthConstant 1 1 * (Nat.log2 (compiledGateCount 1 1 0 w.length 0 (w.length + 1)) + 1) :=
    compileAuxPDA_andLevel_le_log_gateCount dyck1AuxPDA unitEquivFin1 unitEquivFin1 w 0
      (w.length + 1) 1 1 (by simp) g
  obtain ⟨-, hpoly, htm⟩ :=
    (hcert (compiledGateCount 1 1 0 w.length 0 (w.length + 1))).2.2
      (depthConstant 1 1) (dyck1Circuit w) seed g hdepth
  exact ⟨hpoly, htm⟩

-- Even with no surfaces or rounds, the two constants and the output occupy three IDs.
example : (balancedOutputGate 0 0).val = 2 := by
  rw [balancedOutputGate_val]
  decide

-- Both queries on the compiled Dyck circuit use workspace linear in the gate ID length.
open ComputableInSpaceWithOutput in
example :
    ComputableInSpaceWithOutput (fun g => (dyck1Circuit []).layer g)
      (Fin.valEmbedding.trans encNat) encNat (fun g => (encNat g.val).length) ∧
    ComputableInSpaceWithOutput (fun g => ((dyck1Circuit []).kind g).map Fin.val)
      (Fin.valEmbedding.trans encNat) (encGateKind encNat) (fun g => (encNat g.val).length) := by
  have hid := budget_id
    (enc := (Fin.valEmbedding (n := compiledGateCount 1 1 0 0 0 1)).trans encNat) (.refl _)
  have hg := hid.of_enc_eq (encC := encNat) (g := fun g => g.val) fun _ => rfl
  have hRadius : (fun _ : Fin (compiledGateCount 1 1 0 0 0 1) => 0) ≼
      (fun g => (encNat g.val).length) := .of_le fun _ => Nat.zero_le _
  exact ⟨compileAuxPDA_layer_inSpace dyck1AuxPDA unitEquivFin1 unitEquivFin1
      (budget_const 0) (budget_const 0) hRadius (budget_const 1) hg,
    compileAuxPDA_kind_inSpace dyck1AuxPDA unitEquivFin1 unitEquivFin1
      (budget_const 0) (budget_const 0) hRadius (budget_const 1) hg⟩

private abbrev TestGate := Fin (balancedGateCount 2 1)

private abbrev encTestGate : TestGate ↪ List Bool := Fin.valEmbedding.trans encNat

private abbrev testEdgeCircuit : LayeredSemiUnboundedCircuit TestGate :=
  balancedCircuitFin (0 : Fin 2) (· = 1) (fun _ _ => False) (fun _ _ _ _ => False) 1

open ComputableInSpaceWithOutput in
example : ComputableInSpaceWithOutput
    (fun p : TestGate × TestGate => decide (testEdgeCircuit.orChild p.1 p.2))
    (encProd encTestGate encTestGate) encBool
    (fun p => (encProd encTestGate encTestGate p).length) := by
  have hp := (fst encTestGate encTestGate).of_enc_eq
    (g := fun p : TestGate × TestGate => p.1.val) (encC := encNat) fun _ => rfl
  have hc := (snd encTestGate encTestGate).of_enc_eq
    (g := fun p : TestGate × TestGate => p.2.val) (encC := encNat) fun _ => rfl
  unfold testEdgeCircuit
  exact balancedCircuitFin_orChild_inSpace (fun _ v => decide (v = 1))
    (fun _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ v => by simp [Fin.ext_iff])
    (fun _ _ _ => by simp) (fun _ _ _ _ _ => by simp)
    (fun h => budget_natEq h (budget_const 1)) (fun _ _ => budget_const false)
    (fun _ _ _ _ => budget_const false) (budget_const 2) (budget_const 1) hp hc

private abbrev dyckEdgeWord : List Bool := [false, true]

private abbrev dyckGateCount := compiledGateCount 1 1 0 dyckEdgeWord.length 0
  (dyckEdgeWord.length + 1)

private abbrev DyckEdgeGate := Fin dyckGateCount

private abbrev encDyckEdgeGate : DyckEdgeGate ↪ List Bool := Fin.valEmbedding.trans encNat

private def encDyckEdgeInput : Unit ↪ List Bool :=
  ⟨fun _ => dyckEdgeWord, fun _ _ _ => Subsingleton.elim _ _⟩

private abbrev encDyckEdgeRegisters := encProd encDyckEdgeGate encDyckEdgeGate

private abbrev DyckEdgeQuery := (DyckEdgeGate × DyckEdgeGate) × Unit

private abbrev dyckEdgeBudget (p : DyckEdgeQuery) :=
  (encDyckEdgeRegisters p.1).length + Nat.log2 (encDyckEdgeInput p.2).length

-- Both supplied gate IDs live in the registers, next to the read-only input `[false, true]`.
open ComputableInSpaceWithOutput in
example : ComputableInSpaceWithOutput
    (fun p : DyckEdgeQuery =>
      @decide ((dyck1Circuit (encDyckEdgeInput p.2)).orChild p.1.1 p.1.2)
        (Classical.propDecidable _))
    (encProd encDyckEdgeRegisters encDyckEdgeInput) encBool dyckEdgeBudget := by
  have hcontext : CoversContext encDyckEdgeRegisters encDyckEdgeInput dyckEdgeBudget := .refl _
  have registers := budget_registers hcontext
  have hparent := (fst' registers).of_enc_eq
    (g := fun p : DyckEdgeQuery => p.1.1.val) (encC := encNat) fun _ => rfl
  have hchild := (snd' registers).of_enc_eq
    (g := fun p : DyckEdgeQuery => p.1.2.val) (encC := encNat) fun _ => rfl
  exact compileAuxPDA_orChild_inSpace dyck1AuxPDA unitEquivFin1 unitEquivFin1 hcontext
    (budget_const 0) (.of_le fun _ => Nat.zero_le _) (budget_const 3) hparent hchild

-- The round-zero context gate has an edge to true via the matched push and pop on the input.
private def matchedDyckEdge : DyckEdgeGate × DyckEdgeGate :=
  let start := initBoundedSurface dyck1AuxPDA.withEmptyStackHalt dyckEdgeWord 0
  let middle := { start with inputPos := 2, topSym := some () }
  let finish := { start with inputPos := 3 }
  let surface := drainSurfaceEquivFin unitEquivFin1 unitEquivFin1 dyckEdgeWord 0
  let gate := balancedGateEquivFin (compiledSurfaceCount 1 1 0 dyckEdgeWord.length 0)
    (compiledRounds (dyckEdgeWord.length + 1))
  ⟨gate (.orQ 0 (surface start) (surface finish) (surface middle) (surface middle)),
    gate .andTrue⟩

example :
    (dyck1Circuit dyckEdgeWord).orChild matchedDyckEdge.1 matchedDyckEdge.2 := by
  simp only [matchedDyckEdge, compileAuxPDA, balancedCircuitFin,
    LayeredSemiUnboundedCircuit.reindex, Equiv.symm_apply_apply, balancedCircuit,
    BalancedGate.orChild]
  right
  simp only [Equiv.symm_apply_apply]
  decide +kernel

private noncomputable def dyckInspection (p : List Bool × Unit) : GateKind (List Bool) :=
  (dyck1Circuit (encDyckEdgeInput p.2)).replayGateKind p.1

-- An empty register produces a rejecting leaf.
example : dyckInspection ([], ()) = .leaf false := by
  change (dyck1Circuit dyckEdgeWord).replayGateKind [] = .leaf false
  have hbad : decodeFinWord (N := dyckGateCount) [] = none := by decide +kernel
  rw [replayGateKind, hbad]
  rfl

private abbrev DyckReplayQuery := (List Bool × List Bool) × Unit

private noncomputable def dyckReplayAnswer (p : DyckReplayQuery) : Option (List Bool) :=
  let C := dyck1Circuit (encDyckEdgeInput p.2)
  @replayOrWords _ C (fun g c => Classical.propDecidable (C.orChild g c)) p.1

-- A valid child frame cannot make a malformed parent pass the compiled OR query.
example : dyckReplayAnswer (([], finWord matchedDyckEdge.2), ()) = none := by
  have hbad : decodeFinWord (N := dyckGateCount) [] = none := by decide +kernel
  change (decodeFinWord (N := dyckGateCount) []).bind (fun parent =>
    @replayOrFrame _ (dyck1Circuit dyckEdgeWord) (fun _ _ => Classical.propDecidable _) parent
      (finWord matchedDyckEdge.2)) = none
  simp only [hbad, Option.bind]

end CslibFrontierTests.AuxPDACircuitCompiler
