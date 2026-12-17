/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.Dijkstra.ListEncode
import CslibFrontier.Computability.WordRAM.Realization.Backend
import CslibFrontier.Computability.WordRAM.Realization.Bind
import CslibFrontier.Computability.WordRAM.Realization.Client.MemoryStack
import CslibFrontier.Computability.WordRAM.Realization.Glue
import CslibFrontier.Computability.WordRAM.Realization.GlueVector
import CslibFrontier.Computability.WordRAM.Realization.Primitive
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.FinCases

set_option linter.hashCommand false
set_option linter.privateModule false
/-! ## WordRAMRealizationGlueVector -/

section WordRAMRealizationGlueVectorSection

/-!
# Optional-word vector glue regressions

Every coordinate is computed by an actual scalar certificate. `none` uses two zero constants
and remains valid at word width zero; `some v` uses a presence constant and an unshifted word
projection, including the maximal word. Empty results retain the charged neutral-copy case.
-/


namespace Cslib.WordRAM.Realization.Tests

open Cslib.DataStructure

private def unitWords : Unit ↪ (Fin 0 → ℕ) :=
  (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding

private def wordInput : ℕ ↪ (Fin 1 → ℕ) :=
  (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding

private theorem none_realizes :
    Realizes .exact (fun _ : Unit => pure (none : Option ℕ)) unitWords optionWords
      (fun w _ _ => True ∧ ∀ _ : Fin 2, Fits w 0) (fun _ _ => 4) := by
  have hcoord (i : Fin 2) : GlueComputes .exact (fun _ : Fin 0 → ℕ => True)
      (fun _ => 0) (fun _ => 0) 1 := GlueComputes.const 0 (fun _ _ => le_rfl)
  have hresult (d : Unit) (i : Fin 2) : optionWords none i = 0 := by
    fin_cases i <;> rfl
  simpa using Realizes.glueVector unitWords optionWords (fun _ => none)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ => 1) hresult hcoord

private def someCoordinate : Fin 2 → (Fin 1 → ℕ) → ℕ := ![fun _ => 1, fun v => v 0]

private theorem some_realizes :
    Realizes .exact (fun v : ℕ => pure (some v)) wordInput optionWords
      (fun w v _ => True ∧ Fits w 1 ∧ Fits w v) (fun _ _ => 4) := by
  have hcoord (i : Fin 2) : GlueComputes .exact (fun _ : Fin 1 → ℕ => True)
      (someCoordinate i) (someCoordinate i) 1 := by
    fin_cases i
    · exact GlueComputes.const 1 (fun _ _ => le_rfl)
    · exact GlueComputes.proj 0 (fun _ _ => le_rfl)
  have hresult (v : ℕ) (i : Fin 2) : optionWords (some v) i =
      someCoordinate i (wordInput v) := by
    fin_cases i <;> rfl
  simpa [someCoordinate, wordInput, Fin.forall_fin_succ] using
    Realizes.glueVector wordInput optionWords some someCoordinate someCoordinate
      (fun _ => 1) hresult hcoord

private theorem unit_realizes :
    Realizes .exact (fun _ : Unit => pure ()) unitWords unitWords
      (fun _ _ _ => True ∧ True) (fun _ _ => 0) := by
  have hcoord (i : Fin 0) : GlueComputes .exact (fun _ : Fin 0 → ℕ => True)
      (Fin.elim0 i) (Fin.elim0 i) (Fin.elim0 i) := Fin.elim0 i
  have hresult (d : Unit) (i : Fin 0) :
      unitWords () i = (Fin.elim0 i : (Fin 0 → ℕ) → ℕ) (unitWords d) :=
    Fin.elim0 i
  simpa using Realizes.glueVector unitWords unitWords (fun _ => ())
    Fin.elim0 Fin.elim0 Fin.elim0 hresult hcoord

/-- The optional payload is not shifted, so the maximal two-bit word is retained. -/
theorem optionWords_some_max : optionWords (some 3) = ![1, 3] := rfl

example : optionWords none ≠ optionWords (some 0) := by decide
example : ¬Fits 0 (optionWords (some 0) 0) := by decide
example : Fits 2 (optionWords (some 3) 0) ∧ Fits 2 (optionWords (some 3) 1) := by decide

/-- The certified two-coordinate `none` emitter actually executes at width zero. -/
example :
    let n := none_realizes.scratchSize
    let r := (2 + n + 1) + 1
    let frontier : Fin r := ⟨r - 1, by omega⟩
    let src : Fin 0 → Fin r := Fin.elim0
    let tmp : Fin (2 + n + 1) → Fin r := fun i => ⟨i.val, by omega⟩
    let p := (none_realizes.code frontier src tmp).program (tmp 0)
    ∃ steps, Executes 0 p ⟨0, ⟨fun _ => 0, fun _ => 0⟩⟩ 0 steps := by
  let n := none_realizes.scratchSize
  let r := (2 + n + 1) + 1
  let frontier : Fin r := ⟨r - 1, by omega⟩
  let src : Fin 0 → Fin r := Fin.elim0
  let tmp : Fin (2 + n + 1) → Fin r := fun i => ⟨i.val, by omega⟩
  have hi : Function.Injective tmp := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun i : Fin r => i.val) h
  have hf (j : Fin (2 + n + 1)) : tmp j ≠ frontier := by
    intro h
    have hh := congrArg (fun i : Fin r => i.val) h
    dsimp only [tmp, frontier, r] at hh
    omega
  let x : Data r := ⟨fun _ => 0, fun _ => 0⟩
  have hx : x.Bounded 0 := ⟨fun _ => fits_zero 0, fun _ => fits_zero 0⟩
  have hin : x.regs ∘ src = unitWords () := Subsingleton.elim _ _
  obtain ⟨y, ⟨steps, _, hy⟩, _, hout, _⟩ :=
    (none_realizes.code_spec frontier src tmp hi (fun i => Fin.elim0 i) hf
      (fun i => Fin.elim0 i)).2 0 () x hx hin ⟨trivial, fun _ => fits_zero 0⟩ trivial
  have ho : y.regs (tmp 0) = 0 := hout 0
  refine ⟨steps + 1, ?_⟩
  simpa only [ho] using hy.executes (tmp 0)

example : boolWords false = ![0, 0] := rfl
example : Fits 0 (boolWords false 0) ∧ Fits 0 (boolWords false 1) := by decide
example : ¬Fits 0 (boolWords true 0) := by decide

/-- The certified payload emitter returns the maximal two-bit word without incrementing it. -/
example :
    let n := some_realizes.scratchSize
    let r := 1 + (2 + n + 1) + 1
    let frontier : Fin r := ⟨r - 1, by omega⟩
    let src : Fin 1 → Fin r := fun i => ⟨i.val, by omega⟩
    let tmp : Fin (2 + n + 1) → Fin r := fun i => ⟨1 + i.val, by omega⟩
    let out := tmp (Fin.castAdd (n + 1) (1 : Fin 2))
    let p := (some_realizes.code frontier src tmp).program out
    let x : Data r := ⟨fun i => if i = src 0 then 3 else 0, fun _ => 0⟩
    x.Bounded 2 ∧ x.regs out = 0 ∧ ∃ steps, Executes 2 p ⟨0, x⟩ 3 steps := by
  let n := some_realizes.scratchSize
  let r := 1 + (2 + n + 1) + 1
  let frontier : Fin r := ⟨r - 1, by omega⟩
  let src : Fin 1 → Fin r := fun i => ⟨i.val, by omega⟩
  let tmp : Fin (2 + n + 1) → Fin r := fun i => ⟨1 + i.val, by omega⟩
  have hi : Function.Injective tmp := by
    intro i j h
    apply Fin.ext
    have hh := congrArg (fun i : Fin r => i.val) h
    dsimp only [tmp] at hh
    omega
  have hd (i : Fin 1) (j : Fin (2 + n + 1)) : src i ≠ tmp j := by
    intro h
    have hh := congrArg (fun i : Fin r => i.val) h
    dsimp only [src, tmp] at hh
    omega
  have hf (j : Fin (2 + n + 1)) : tmp j ≠ frontier := by
    intro h
    have hh := congrArg (fun i : Fin r => i.val) h
    dsimp only [tmp, frontier, r] at hh
    omega
  have hs (i : Fin 1) : src i ≠ frontier := by
    intro h
    have hh := congrArg (fun i : Fin r => i.val) h
    dsimp only [src, frontier, r] at hh
    omega
  let x : Data r := ⟨fun i => if i = src 0 then 3 else 0, fun _ => 0⟩
  have hx : x.Bounded 2 := by
    refine ⟨fun i => ?_, fun _ => fits_zero 2⟩
    change Fits 2 (if i = src 0 then 3 else 0)
    split_ifs <;> decide
  have hin : x.regs ∘ src = wordInput 3 := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp [x, wordInput]
  obtain ⟨y, ⟨steps, _, hy⟩, _, hout, _⟩ :=
    (some_realizes.code_spec frontier src tmp hi hd hf hs).2 2 3 x hx hin
      ⟨trivial, by decide, by decide⟩ trivial
  let out := tmp (Fin.castAdd (n + 1) (1 : Fin 2))
  have ho : y.regs out = 3 := hout 1
  have hxo : x.regs out = 0 := by
    have hne : out ≠ src 0 := (hd 0 (Fin.castAdd (n + 1) 1)).symm
    simp [x, hne]
  exact ⟨hx, hxo, steps + 1, by simpa only [ho] using hy.executes out⟩

end Cslib.WordRAM.Realization.Tests

end WordRAMRealizationGlueVectorSection

/-! ## WordRAMScalarWitness -/

section WordRAMScalarWitnessSection

/-!
# Specified scalar code through a real Backend

The same supplied scalar additions compute `(cursor + 1, accumulator + value)`. Their
sequential vector emitter shares one auxiliary bank: the original sum placement would use
eleven registers; the maximum placement uses nine. The body allowance is nine instructions,
including two output copies and the final neutral copy. Input delivery and a flat-program halt
are separate calling conventions, not instructions included in this body bound.
-/


namespace Cslib.WordRAM.Realization.Tests.ScalarWitness

open Cslib.DataStructure

def coordinates : Fin 2 → (Fin 3 → ℕ) → ℕ :=
  ![fun v => v 0 + 1, fun v => v 1 + v 2]

def step (v : Fin 3 → ℕ) : Fin 2 → ℕ := fun i => coordinates i v

def incrementScalar : GlueComputes.Witness .exact (fun _ : Fin 3 → ℕ => True)
    (coordinates 0) (coordinates 0) 3 :=
  (GlueComputes.Witness.proj 0 (fun _ _ => Nat.le_add_right _ _)).binExact
    (GlueComputes.Witness.const 1 (fun _ _ => by omega)) .add (fun _ _ => rfl)
    (fun _ _ => le_rfl)

def addScalar : GlueComputes.Witness .exact (fun _ : Fin 3 → ℕ => True)
    (coordinates 1) (coordinates 1) 3 :=
  (GlueComputes.Witness.proj 1 (fun _ _ => Nat.le_add_right _ _)).binExact
    (GlueComputes.Witness.proj 2 (fun _ _ => Nat.le_add_left _ _)) .add
    (fun _ _ => rfl) (fun _ _ => le_rfl)

def scalars (i : Fin 2) :
    GlueComputes.Witness .exact (fun _ : Fin 3 → ℕ => True)
      (coordinates i) (coordinates i) 3 :=
  Fin.cases incrementScalar (fun j => Fin.cases addScalar (fun z => Fin.elim0 z) j) i

theorem scalar_scratch (i : Fin 2) : (scalars i).scratchSize = 2 := by
  fin_cases i
  · change incrementScalar.scratchSize = 2
    unfold incrementScalar
    erw [GlueComputes.Witness.binExact_scratchSize]
    rfl
  · change addScalar.scratchSize = 2
    unfold addScalar
    erw [GlueComputes.Witness.binExact_scratchSize]
    rfl

def vectorWitness := Realizes.Witness.glueVectorOfScalars
  (.refl (Fin 3 → ℕ)) (.refl (Fin 2 → ℕ)) step coordinates coordinates (fun _ => 3)
  (fun _ _ => rfl) scalars

def certificates : Unit → Certificate .exact := fun _ => ⟨vectorWitness⟩

-- These equalities inspect the supplied data, not an existentially selected proof witness.
theorem vector_scratch : vectorWitness.scratchSize = 2 := by
  simp [vectorWitness, Realizes.Witness.glueVectorOfScalars, scalar_scratch,
    Finset.sup_const Finset.univ_nonempty]

example : Backend.registers certificates = 9 := by
  simp [Backend.registers, Backend.argWords, Backend.scratchWords, certificates,
    vectorWitness, Realizes.Witness.glueVectorOfScalars, scalar_scratch,
    Finset.sup_const Finset.univ_nonempty]

example : 3 + (2 + (∑ i : Fin 2, (scalars i).scratchSize) + 1) + 1 = 11 := by
  simp [scalar_scratch]

example : vectorWitness.factor = 1 := rfl

/-- Actual native execution retains the whole memory/frontier and live-register frame. The
single code and register file precede every input, width and initial memory. -/
theorem run {w : ℕ} (v : Fin 3 → ℕ) (x : Data (Backend.registers certificates))
    (hx : x.Bounded w) (hin : x.regs ∘ Backend.src certificates () = v)
    (hfit : ∀ i, Fits w (coordinates i v)) :
    ∃ y n, Exec w (Backend.code certificates ()) x y n ∧ n ≤ 9 ∧
      memoryState (Backend.frontier certificates) y =
        memoryState (Backend.frontier certificates) x ∧
      (∀ i : Fin 2, y.regs (Backend.tmp certificates ()
        (Fin.castAdd (vectorWitness.scratchSize + 1) i)) = step v i) ∧
      y.Bounded w ∧ ∀ j, j ≠ Backend.frontier certificates →
        (∀ a, Backend.tmp certificates () a ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, n, he, hn, hm, ho, hy, hf⟩ :=
    Backend.exists_exec_live certificates () v hx hin ⟨trivial, hfit⟩ (by trivial)
  refine ⟨y, n, he, ?_, hm, ho, hy, hf⟩
  simpa [Backend.factor, certificates, vectorWitness, Realizes.Witness.glueVectorOfScalars,
    memoryCost, StateTransitionSpec.clientHistory, StateTransitionSpec.runClient] using hn

def dirty : ℕ → ℕ := fun a => if a = 100 then 6 else 3

noncomputable def initial (v : Fin 3 → ℕ) : Data (Backend.registers certificates) :=
  Backend.install certificates () v ⟨fun _ => 2, dirty⟩

theorem initial_bounded (v : Fin 3 → ℕ) (hv : ∀ i, Fits 3 (v i)) :
    (initial v).Bounded 3 :=
  Backend.install_bounded certificates () v
    ⟨fun _ => by change Fits 3 2; decide, fun a => by
      dsimp only [dirty]
      split_ifs <;> decide⟩ hv

/-- The largest three-bit output is retained by the same body, with dirty exterior memory. -/
example : ∃ y n, Exec 3 (Backend.code certificates ()) (initial ![0, 7, 0]) y n ∧ n ≤ 9 ∧
    y.mem = dirty ∧ y.regs (Backend.frontier certificates) = 2 ∧
    (∀ i : Fin 2, y.regs (Backend.tmp certificates ()
      (Fin.castAdd (vectorWitness.scratchSize + 1) i)) = ![1, 7] i) := by
  obtain ⟨y, n, he, hn, hm, ho, -, -⟩ := run ![0, 7, 0] (initial ![0, 7, 0])
    (initial_bounded _ (by intro i; fin_cases i <;> decide))
    (Backend.install_src certificates () _ _) (by intro i; fin_cases i <;> decide)
  have hm' : memoryState (Backend.frontier certificates) y = ⟨dirty, 2⟩ := by
    exact hm.trans (Backend.memoryState_install certificates () ![0, 7, 0]
      ⟨fun _ => 2, dirty⟩)
  refine ⟨y, n, he, hn, congrArg Memory.State.mem hm',
    congrArg Memory.State.frontier hm', ?_⟩
  intro i
  fin_cases i
  · simpa [step, coordinates] using ho 0
  · simpa [step, coordinates] using ho 1

/-- A genuinely aliased source placement: both sum operands name register one. -/
def aliasSource : Fin 3 → Fin 8 := ![0, 1, 1]

def aliasTmp (j : Fin (2 + vectorWitness.scratchSize + 1)) : Fin 8 :=
  ⟨2 + j.val, by have := j.isLt; have := vector_scratch; omega⟩

/-- The same retained emitter admits repeated input registers, not only repeated values in
different registers. It retains the two live inputs and all dirty memory. -/
example : ∃ y, ExecWithin 3 (vectorWitness.code (7 : Fin 8) aliasSource aliasTmp)
    ⟨fun i => if i = 1 then 3 else 0, dirty⟩ y 9 ∧ y.mem = dirty ∧
    y.regs 0 = 0 ∧ y.regs 1 = 3 ∧
    (∀ i : Fin 2, y.regs (aliasTmp (Fin.castAdd (vectorWitness.scratchSize + 1) i)) =
      ![1, 6] i) := by
  have hi : Function.Injective aliasTmp := by
    intro a b h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp only [aliasTmp] at this
    omega
  have hs (i : Fin 3) : (aliasSource i).val ≤ 1 := by fin_cases i <;> decide
  have hd (i : Fin 3) (j : Fin (2 + vectorWitness.scratchSize + 1)) :
      aliasSource i ≠ aliasTmp j := by
    intro h
    have hh : (aliasSource i).val = 2 + j.val := congrArg Fin.val h
    have := hs i
    omega
  have hf (j : Fin (2 + vectorWitness.scratchSize + 1)) : aliasTmp j ≠ 7 := by
    intro h
    have hh := congrArg Fin.val h
    have hj := j.isLt
    have := vector_scratch
    dsimp only [aliasTmp] at hh
    omega
  have hsf (i : Fin 3) : aliasSource i ≠ 7 := by
    intro h
    have hh := congrArg Fin.val h
    have := hs i
    change (aliasSource i).val = 7 at hh
    omega
  let x : Data 8 := ⟨fun i => if i = 1 then 3 else 0, dirty⟩
  have hx : x.Bounded 3 := by
    constructor
    · intro i
      change Fits 3 (if i = 1 then 3 else 0)
      split_ifs <;> decide
    · intro a
      dsimp only [x, dirty]
      split_ifs <;> decide
  have hin : x.regs ∘ aliasSource = ![0, 3, 3] := by
    ext i
    fin_cases i <;> rfl
  obtain ⟨y, he, hm, ho, hframe⟩ :=
    (vectorWitness.code_spec 7 aliasSource aliasTmp hi hd hf hsf).2
      3 ![0, 3, 3] x hx hin ⟨trivial, by intro i; fin_cases i <;> decide⟩ (by trivial)
  change (∀ i : Fin 2, y.regs
    (aliasTmp (Fin.castAdd (vectorWitness.scratchSize + 1) i)) = step ![0, 3, 3] i) at ho
  refine ⟨y, ?_, congrArg Memory.State.mem hm, ?_, ?_, ?_⟩
  · simpa [vectorWitness, Realizes.Witness.glueVectorOfScalars] using he
  · exact hframe 0 (by decide) (by
      intro j h
      have hh := congrArg Fin.val h
      change 2 + j.val = 0 at hh
      omega)
  · exact hframe 1 (by decide) (by
      intro j h
      have hh := congrArg Fin.val h
      change 2 + j.val = 1 at hh
      omega)
  · intro i
    fin_cases i
    · simpa [step, coordinates] using ho 0
    · simpa [step, coordinates] using ho 1

/-- A supplied projection needs no positive literal and really runs at width zero. -/
example : ∃ y, ExecWithin 0
    ((GlueComputes.Witness.proj (B := .exact) (P := fun _ : Fin 1 → ℕ => True)
      (bound := fun v => v 0) 0 (fun _ _ => le_rfl)).code
        (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)))
    ⟨fun _ => 0, fun _ => 0⟩ y 1 ∧ y.regs 1 = 0 ∧ y.mem = fun _ => 0 := by
  let h := GlueComputes.Witness.proj (B := .exact) (P := fun _ : Fin 1 → ℕ => True)
    (bound := fun v => v 0) 0 (fun _ _ => le_rfl)
  exact h.code_spec (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
    (show Function.Injective (fun _ : Fin 1 => (1 : Fin 2)) from
      fun i j _ => Subsingleton.elim i j) (by decide) |>.2 0
      ⟨fun _ => 0, fun _ => 0⟩ trivial (fits_zero 0) |>.imp fun y hy =>
        ⟨hy.1, hy.2.1, hy.2.2.1⟩

-- The input fits but its sum does not: no execution is promised by the certificate here.
example : (∀ i : Fin 3, Fits 3 (![0, 7, 1] i)) ∧
    ¬(∀ i : Fin 2, Fits 3 (coordinates i ![0, 7, 1])) := by decide

-- Exact subtraction retains its definedness premise; fitting zero is not enough for 0 - 1.
example : Fits 0 (0 - 1) ∧ BinOp.sub.evalExact 0 1 = none := by decide

end Cslib.WordRAM.Realization.Tests.ScalarWitness

end WordRAMScalarWitnessSection

/-! ## WordRAMRealizationProgram -/

section WordRAMRealizationProgramSection

/-! Nonvacuous flat-program projections with uniform code and clock constants, for both
already installed arguments and an actually charged native list-input prefix. The former
includes width zero; the latter explicitly checks frontier overflow and the empty-input case. -/

namespace CslibFrontierTests.WordRAMRealizationProgram

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

private def word : ℕ ↪ (Fin 1 → ℕ) :=
  ⟨fun d _ => d, fun _ _ h => congrFun h 0⟩

private theorem copy_realizes :
    Realizes .exact (fun d : ℕ => (pure d : Memory.Prog ℕ)) word word
      (fun _ _ _ => True) (fun _ _ => 0) := by
  refine ⟨0, 1, fun _ src tmp => .op (.copy (tmp 0) (src 0)), ?_⟩
  intro r frontier src tmp _ _ hf _
  refine ⟨by simp [Code.ReadsWidth, Op.ReadsWidth], ?_⟩
  intro w d x _ hin _ _
  have harg : x.regs (src 0) = d := congrFun hin 0
  refine ⟨x.set (tmp 0) d, ?_, ?_, ?_, ?_⟩
  · change ExecWithin _ _ _ _ 1
    simpa [harg] using
      (ExecWithin.copy (B := .exact) (w := w) (x := x) (d := tmp 0) (s := src 0))
  · apply Memory.State.ext
    · rfl
    · exact Function.update_of_ne (hf 0).symm _ _
  · intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    change (x.set (tmp 0) d).regs (tmp 0) = d
    simp [Data.set]
  · intro i _ htmp
    exact Function.update_of_ne (htmp 0).symm _ _

private def entry (r d : ℕ) : Data r :=
  ⟨fun i => if i.val = 0 then d else 0, fun _ => 0⟩

-- The register count, program and exchange constant precede every width and argument.
example :
    let n := copy_realizes.scratchSize
    let r := (1 + n + 1) + 2
    let frontier : Fin r := ⟨1, by omega⟩
    let src : Fin 1 → Fin r := fun _ => ⟨0, by omega⟩
    let tmp : Fin (1 + n + 1) → Fin r := fun j => ⟨j.val + 2, by have := j.isLt; omega⟩
    let p := (copy_realizes.code frontier src tmp).program
      (tmp (Fin.castAdd (n + 1) (0 : Fin 1)))
    ∀ w d, Fits w d →
      ∃ t, Executes w p ⟨0, entry r d⟩ d t ∧ t ≤ copy_realizes.factor + 1 := by
  intro n r frontier src tmp p
  have hi : Function.Injective tmp := by
    intro a b h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp [tmp] at this
    omega
  have hd : ∀ i j, src i ≠ tmp j := by
    intro i j h
    have := congrArg Fin.val h
    change 0 = j.val + 2 at this
    omega
  have hf : ∀ j, tmp j ≠ frontier := by
    intro j h
    have := congrArg Fin.val h
    change j.val + 2 = 1 at this
    omega
  have hs : ∀ i, src i ≠ frontier := by
    intro i h
    have := congrArg Fin.val h
    change 0 = 1 at this
    omega
  intro w d hfit
  have hx : (entry r d).Bounded w := by
    constructor
    · intro i
      by_cases h : i.val = 0
      · change Fits w (if i.val = 0 then d else 0)
        rwa [ite_eq_left h]
      · change Fits w (if i.val = 0 then d else 0)
        rw [ite_eq_right h]
        exact fits_zero w
    · intro a
      exact fits_zero w
  have hin : (entry r d).regs ∘ src = word d := by
    funext i
    rfl
  obtain ⟨y, ⟨t, ht, hy⟩, _, hout, _⟩ :=
    (copy_realizes.code_spec frontier src tmp hi hd hf hs).2 w d (entry r d) hx hin
      trivial (by trivial)
  have ho : y.regs (tmp (Fin.castAdd (n + 1) (0 : Fin 1))) = d := hout 0
  refine ⟨t + 1, by simpa only [ho] using hy.executes (tmp (Fin.castAdd (n + 1) (0 : Fin 1))), ?_⟩
  change t ≤ copy_realizes.factor * (0 + 0 + 1) at ht
  omega

-- One fixed flat program now includes actual argument and frontier installation.
example : ∃ (r C : ℕ) (p : Program .exact r),
    ∀ w d, Fits w 2 → Fits w d →
      ∃ t, Executes w p (State.init [d]) d t ∧ t ≤ C + 1 := by
  obtain ⟨r, C, prog, he⟩ := copy_realizes.exists_standard_init_program (fun d => [d]) (by
    intro d i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl) 0
  refine ⟨r, C, prog, ?_⟩
  intro w d h2 hfit
  have hin : InputFits w [d] := by
    refine ⟨h2.of_le (by simp), ?_⟩
    intro v hv
    simp only [List.mem_singleton] at hv
    exact hv.symm ▸ hfit
  obtain ⟨t, ht, htime⟩ := he w d (by simp) h2 hin trivial (by trivial)
  change t ≤ C * (0 + 0 + 1) + 1 at htime
  exact ⟨t, ht, by simpa using htime⟩

private def unitWords : Unit ↪ (Fin 0 → ℕ) :=
  (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding

private def storeZero {r : ℕ} (src ptr : Fin r) : Code .exact r :=
  .seq (.op (.const ptr 0)) (.op (.store ptr src))

-- The client really writes a cell and returns Unit with zero output coordinates.
private theorem write_realizes :
    Realizes .exact (fun d : ℕ => Memory.write 0 d) word unitWords
      (fun _ _ _ => True) (fun _ _ => 0) := by
  refine ⟨0, 1, fun _ src tmp => storeZero (src 0) (tmp 0), ?_⟩
  intro r frontier src tmp _ hd hf _
  refine ⟨by simp [storeZero, Code.ReadsWidth, Op.ReadsWidth], ?_⟩
  intro w d x _ hin _ _
  have harg : x.regs (src 0) = d := congrFun hin 0
  let y := (x.set (tmp 0) 0).write 0 d
  refine ⟨y, ?_, ?_, (fun i => Fin.elim0 i), ?_⟩
  · have e₁ := ExecWithin.const (B := .exact) (x := x) (d := tmp 0) (fits_zero w)
    have e₂ := ExecWithin.store (B := .exact) (w := w) (x := x.set (tmp 0) 0)
      (a := tmp 0) (s := src 0)
    have hs : (x.set (tmp 0) 0).regs (src 0) = d := by
      simpa [hd 0 0] using harg
    rw [hs] at e₂
    change ExecWithin w (storeZero (src 0) (tmp 0)) x y (1 * (1 + 0 + 1))
    simpa [storeZero] using e₁.seq e₂
  · apply Memory.State.ext
    · rfl
    · exact Function.update_of_ne (hf 0).symm _ _
  · intro j _ htmp
    exact Function.update_of_ne (htmp 0).symm _ _

-- The flat Unit write starts at Data.init, not a preinstalled register environment.
example :
    let n := write_realizes.scratchSize
    let r := (0 + n + 1) + 2
    let frontier : Fin r := ⟨1, by omega⟩
    let src : Fin 1 → Fin r := fun _ => ⟨0, by omega⟩
    let tmp : Fin (0 + n + 1) → Fin r := fun j => ⟨j.val + 2, by have := j.isLt; omega⟩
    let p := (Code.seq (inputPrefix frontier (tmp (Fin.last (0 + n))) src)
      (.seq (write_realizes.code frontier src tmp) (.op (.const (tmp 0) 0)))).program (tmp 0)
    ∀ w d, Fits w 2 → Fits w d →
      ∃ t, Executes w p (State.init [d]) 0 t ∧
        t ≤ (write_realizes.factor + (2 * 1 + 5)) * 2 + 2 := by
  intro n r frontier src tmp p
  have hi : Function.Injective tmp := by
    intro a b h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp [tmp] at this
    omega
  have hd : ∀ i j, src i ≠ tmp j := by
    intro i j h
    have := congrArg Fin.val h
    change 0 = j.val + 2 at this
    omega
  have hf : ∀ j, tmp j ≠ frontier := by
    intro j h
    have := congrArg Fin.val h
    change j.val + 2 = 1 at this
    omega
  have hs : ∀ i, src i ≠ frontier := by
    intro i h
    have := congrArg Fin.val h
    change 0 = 1 at this
    omega
  intro w d h2 hfit
  have hin : InputFits w [d] := by
    refine ⟨h2.of_le (by simp), ?_⟩
    intro v hv
    simp only [List.mem_singleton] at hv
    exact hv.symm ▸ hfit
  have hv : (Memory.spec w).ValidHistory (Memory.State.init [d])
      ((Memory.spec w).clientHistory (Memory.State.init [d]) (Memory.write 0 d)) := by
    exact ⟨⟨by simp [Memory.State.init], hfit⟩, trivial⟩
  obtain ⟨x, ex, hx, hm, hwords, _⟩ :=
    inputPrefix_exec frontier (tmp (Fin.last (0 + n))) src [d]
      (fun _ _ _ => Subsingleton.elim _ _) (hf _) (fun j => hd j _) hs (by simp) h2 hin
  have harg : x.regs ∘ src = word d := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact hwords 0
  obtain ⟨y, ⟨t₁, ht₁, hy₁⟩, _, _, _⟩ :=
    (write_realizes.code_spec frontier src tmp hi hd hf hs).2 w d x hx harg
      trivial (hm.symm ▸ hv)
  have ey : ExecWithin w
      (.seq (write_realizes.code frontier src tmp) (.op (.const (tmp 0) 0)))
      x (y.set (tmp 0) 0) (write_realizes.factor * (1 + 0 + 1) + 1) := by
    have hm_cost : memoryCost (Memory.write 0 d) (Memory.State.init [d]) = 1 := rfl
    have ht₁' : t₁ ≤ write_realizes.factor * (1 + 0 + 1) := by
      simpa only [hm, hm_cost] using ht₁
    exact ⟨t₁ + 1, by omega,
      hy₁.seq (Exec.const (fits_zero w) : Exec w (.op (.const (tmp 0) 0)) y (y.set (tmp 0) 0) 1)⟩
  obtain ⟨t, ht, et⟩ := ex.seq ey
  have hset : (y.set (tmp 0) 0).regs (tmp 0) = 0 := by simp [Data.set]
  refine ⟨t + 1, by simpa only [p, State.init, hset] using et.executes (tmp 0), ?_⟩
  have hover := Nat.mul_le_mul_left (2 * 1 + 5) (by decide : 0 < 2)
  rw [Nat.add_mul]
  omega

-- The same Unit observation supports all widths, including zero, for a pure Unit client.
private theorem pure_unit_realizes :
    Realizes .exact (fun _ : Unit => (pure () : Memory.Prog Unit)) unitWords unitWords
      (fun _ _ _ => True) (fun _ _ => 0) := by
  refine ⟨0, 1, fun _ _ tmp => .op (.copy (tmp 0) (tmp 0)), ?_⟩
  intro r frontier src tmp _ _ _ _
  refine ⟨by simp [Code.ReadsWidth, Op.ReadsWidth], ?_⟩
  intro w d x _ _ _ _
  refine ⟨x, ?_, rfl, (fun i => Fin.elim0 i), fun _ _ _ => rfl⟩
  change ExecWithin w (.op (.copy (tmp 0) (tmp 0))) x x 1
  exact ExecWithin.copy_self

example :
    let n := pure_unit_realizes.scratchSize
    let r := (0 + n + 1) + 1
    let frontier : Fin r := ⟨0, by omega⟩
    let src : Fin 0 → Fin r := Fin.elim0
    let tmp : Fin (0 + n + 1) → Fin r := fun j => ⟨j.val + 1, by have := j.isLt; omega⟩
    let p := (Code.seq (pure_unit_realizes.code frontier src tmp)
      (.op (.const (tmp 0) 0))).program (tmp 0)
    ∀ w, ∃ t, Executes w p (State.init []) 0 t ∧ t ≤ pure_unit_realizes.factor + 2 := by
  intro n r frontier src tmp p
  have hi : Function.Injective tmp := by
    intro a b h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp [tmp] at this
    omega
  have hf : ∀ j, tmp j ≠ frontier := by
    intro j h
    have := congrArg Fin.val h
    change j.val + 1 = 0 at this
    omega
  intro w
  have hx : (Data.init [] : Data r).Bounded w :=
    Data.Bounded.init ⟨fits_zero w, by simp⟩
  obtain ⟨y, ⟨t, ht, hy⟩, _, _, _⟩ :=
    (pure_unit_realizes.code_spec frontier src tmp hi (fun i => Fin.elim0 i) hf
      (fun i => Fin.elim0 i)).2 w () (Data.init []) hx (by funext i; exact Fin.elim0 i)
      trivial (by trivial)
  have hy' := hy.seq
    (Exec.const (fits_zero w) : Exec w (.op (.const (tmp 0) 0)) y (y.set (tmp 0) 0) 1)
  have hset : (y.set (tmp 0) 0).regs (tmp 0) = 0 := by simp [Data.set]
  refine ⟨t + 1 + 1, by simpa only [p, State.init, hset] using hy'.executes (tmp 0), ?_⟩
  change t ≤ pure_unit_realizes.factor * (0 + 0 + 1) at ht
  omega

-- The actual prefix, Unit store and scalar-observation instruction preserve the write.
example : ((Code.seq (inputPrefix (r := 4) 1 2 (fun _ : Fin 1 => 0))
    (.seq (storeZero 0 2) (.op (.const 2 0)))).eval 2 30 (Data.init [3])).map
    (fun z => (z.1.mem 0, z.1.regs 1, z.1.regs 2, z.2)) = some (3, 2, 0, 10) := by
  decide

-- The charged prefix really reads memory and installs the frontier before its body.
example : ((inputPrefix (r := 4) 1 2 (fun _ : Fin 1 => 0)).eval 2 20 (Data.init [3])).map
    (fun z => (z.1.regs 0, z.1.regs 1, z.2)) = some (3, 2, 7) := by
  decide

-- With no arguments the real empty-case copy still costs one instruction.
example : ((inputPrefix (r := 2) 0 1 (Fin.elim0 : Fin 0 → Fin 2)).eval 1 20
    (Data.init [])).map (fun z => (z.1.regs 0, z.2)) = some (1, 5) := by
  decide

-- A fitting input word alone is insufficient: the next free address must also fit.
example : (inputPrefix (r := 4) 1 2 (fun _ : Fin 1 => 0)).eval 1 20 (Data.init [1]) = none := by
  decide

-- The frontier cannot fit at width zero, even for empty input.
example : (inputPrefix (r := 2) 0 1 (Fin.elim0 : Fin 0 → Fin 2)).eval 0 20
    (Data.init []) = none := by
  decide

end CslibFrontierTests.WordRAMRealizationProgram

end WordRAMRealizationProgramSection

/-! ## WordRAMRealizationStandardProgram -/

section WordRAMRealizationStandardProgramSection

/-!
# Canonical flat programs for an actual memory client

One fixed program writes a runtime word to an input-memory cell and reads it back. The complete
native post-memory, frontier and encoded result are checked without any register-bank proof in
the client. The empty-input case keeps the actual positive next-free-address premise.
-/


namespace Cslib.WordRAM.Realization.Tests.StandardProgram

open Cslib.DataStructure

private abbrev word : ℕ ↪ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
private abbrev unitWords : Unit ↪ (Fin 0 → ℕ) := (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding
private abbrev arguments : ℕ × ℕ ↪ (Fin 2 → ℕ) := appendWords word word

private def writeRead (d : ℕ × ℕ) : Memory.Prog ℕ := do
  Memory.write d.1 d.2
  Memory.read d.1

private theorem writeRead_realizes :
    Realizes .exact writeRead arguments word (fun _ _ _ => True) (fun _ _ => 1) := by
  have h := (Realizes.write (B := .exact) arguments 0 1).bind
    (Realizes.read (appendWords arguments unitWords) 0)
  exact h.consequence (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => le_rfl)

/-- A uniform flat program preserves the actual final data of a write followed by a read.
There are no caller-written register indices, disjointness conditions or intermediate states. -/
theorem writeRead_native : ∃ r C pc : ℕ, ∃ prog : Program .exact r,
    ∃ frontier result : Fin r, ∀ w v, Fits w 3 → Fits w v →
      ∃ y n, Runs w prog (State.init [1, v]) ⟨pc, y⟩ n ∧
        step w prog ⟨pc, y⟩ = .halt v ∧
        y.mem 1 = v ∧ y.mem 2 = v ∧ y.mem 100 = 0 ∧
        y.regs frontier = 3 ∧ y.regs result = v ∧ n + 1 ≤ C * 4 + 1 := by
  obtain ⟨r, C, pc, prog, frontier, out, he⟩ :=
    writeRead_realizes.exists_standard_init_program_state (fun d => [d.1, d.2])
      (by intro d i; fin_cases i <;> rfl) 0
  refine ⟨r, C, pc, prog, frontier, out 0, ?_⟩
  intro w v h3 hv
  have hin : InputFits w [1, v] := by
    refine ⟨h3.of_le (by change 2 ≤ 3; decide), ?_⟩
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h3.of_le (by decide)
    · exact hv
  have hvalid : (Memory.spec w).ValidHistory (Memory.State.init [1, v])
      ((Memory.spec w).clientHistory (Memory.State.init [1, v]) (writeRead (1, v))) := by
    change (1 < 3 ∧ Fits w v) ∧ 1 < 3 ∧ True
    exact ⟨⟨by decide, hv⟩, by decide, trivial⟩
  obtain ⟨y, n, hr, hh, hm, hout, hn⟩ := he w (1, v)
    (by change 2 ≤ 2; exact le_rfl) h3 hin trivial hvalid
  exact ⟨y, n, hr, hh, congrArg (fun s : Memory.State => s.mem 1) hm,
    congrArg (fun s : Memory.State => s.mem 2) hm,
    congrArg (fun s : Memory.State => s.mem 100) hm,
    congrArg Memory.State.frontier hm, hout 0, hn⟩

-- A concrete maximum-width payload inhabits the uniform memory-client endpoint.
example : ∃ r : ℕ, ∃ prog : Program .exact r, ∃ y : Data r, ∃ pc n : ℕ,
    Runs 4 prog (State.init [1, 15]) ⟨pc, y⟩ n ∧
      step 4 prog ⟨pc, y⟩ = .halt 15 ∧ y.mem 1 = 15 ∧ y.mem 100 = 0 := by
  obtain ⟨r, _, pc, prog, _, _, he⟩ := writeRead_native
  obtain ⟨y, n, hr, hh, hm, _, ht, _⟩ := he 4 15 (by decide) (by decide)
  exact ⟨r, prog, y, pc, n, hr, hh, hm, ht⟩

private theorem zero_realizes :
    Realizes .exact (fun _ : Unit => (pure 0 : Memory.Prog ℕ)) unitWords word
      (fun _ _ _ => True) (fun _ _ => 1) := by
  have h := Realizes.glue unitWords (GlueComputes.const (B := .exact) (P := fun _ => True)
    (bound := fun _ => 0) 0 (fun _ _ => le_rfl))
  exact h.consequence (fun w _ _ _ _ _ => ⟨trivial, fits_zero w⟩) (fun _ _ => le_rfl)

/-- Exchange factor for `emptyInputProg`, absorbing `inputPrefix` installation. -/
noncomputable def emptyInputFactor : ℕ := zero_realizes.factor + 5

/-- Concrete initialized flat program realizing `pure 0` from empty memory. -/
noncomputable def emptyInputProg : Program .exact (1 + (1 + zero_realizes.scratchSize + 1)) :=
  let n := zero_realizes.scratchSize
  let r := 1 + (1 + n + 1)
  let frontier : Fin r := ⟨0, by omega⟩
  let src : Fin 0 → Fin r := Fin.elim0
  let tmp : Fin (1 + n + 1) → Fin r := fun j => ⟨j.val + 1, by have := j.isLt; omega⟩
  (Code.seq (inputPrefix frontier (tmp (Fin.last (1 + n))) src)
    (zero_realizes.code frontier src tmp)).program (tmp 0)

/-- Empty input still installs frontier one on `emptyInputProg`, with its neutral copy and halt
charged. -/
theorem emptyInput_native :
    ∀ w, Fits w 1 → ∃ t, Executes w emptyInputProg (State.init []) 0 t ∧
      t ≤ emptyInputFactor * 2 + 1 := by
  intro w h1
  let n := zero_realizes.scratchSize
  let r := 1 + (1 + n + 1)
  let frontier : Fin r := ⟨0, by omega⟩
  let src : Fin 0 → Fin r := Fin.elim0
  let tmp : Fin (1 + n + 1) → Fin r := fun j => ⟨j.val + 1, by have := j.isLt; omega⟩
  have hi : Function.Injective tmp := by
    intro a b h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp [tmp] at this
    omega
  have hd : ∀ i j, src i ≠ tmp j := fun i => Fin.elim0 i
  have hf : ∀ j, tmp j ≠ frontier := by
    intro j h
    have := congrArg Fin.val h
    change j.val + 1 = 0 at this
    omega
  have hs : ∀ i, src i ≠ frontier := fun i => Fin.elim0 i
  obtain ⟨x, ex, hx, hm, _, _⟩ :=
    inputPrefix_exec frontier (tmp (Fin.last (1 + n))) src []
      (fun i => Fin.elim0 i) (hf _) (fun i => Fin.elim0 i) hs (Nat.zero_le _) h1
      ⟨fits_zero w, by simp⟩
  have hin : x.regs ∘ src = unitWords () := Subsingleton.elim _ _
  obtain ⟨y, ⟨t₂, ht₂, hy₂⟩, _, hout, _⟩ :=
    (zero_realizes.code_spec frontier src tmp hi hd hf hs).2 w () x hx hin trivial trivial
  obtain ⟨t, ht, et⟩ := ex.seq ⟨t₂, ht₂, hy₂⟩
  have ho : y.regs (tmp 0) = 0 := hout 0
  refine ⟨t + 1, by simpa only [emptyInputProg, State.init, ho] using et.executes (tmp 0), ?_⟩
  change t ≤ 2 * 0 + 5 + zero_realizes.factor * (0 + 1 + 1) at ht
  change t + 1 ≤ (zero_realizes.factor + 5) * 2 + 1
  omega

private theorem readHeader_realizes :
    Realizes .exact (fun _ : Unit => Memory.read 1) unitWords word
      (fun w _ _ => Fits w 1) (fun _ _ => 2) := by
  have h := (Realizes.glue unitWords (GlueComputes.const (B := .exact)
    (P := fun _ => True) (bound := fun _ => 1) 1 (fun _ _ => le_rfl))).bind
      (Realizes.read (appendWords unitWords word) 0)
  exact h.consequence (fun _ _ _ _ _ hfit => ⟨⟨trivial, hfit⟩, trivial⟩)
    (fun _ _ => le_rfl)

/-- The graph is runtime memory, while the register argument is only Unit. One fixed program
reads its first header word for every adjacency-list instance, preserving all input memory. -/
theorem graphHeader_native : ∃ r C pc : ℕ, ∃ prog : Program .exact r,
    ∃ frontier result : Fin r,
    ∀ w (G : Cslib.Algorithms.Dijkstra.ListInstance),
      Fits w (G.encode.length + 1) → InputFits w G.encode →
      ∃ y n, Runs w prog (State.init G.encode) ⟨pc, y⟩ n ∧
        step w prog ⟨pc, y⟩ = .halt G.n ∧
        y.mem = (Data.init G.encode : Data 0).mem ∧
        y.regs frontier = G.encode.length + 1 ∧ y.regs result = G.n ∧
        n + 1 ≤ C * 4 + 1 := by
  obtain ⟨r, C, pc, prog, frontier, out, he⟩ :=
    readHeader_realizes.exists_standard_init_program_state_from_words 0
  refine ⟨r, C, pc, prog, frontier, out 0, ?_⟩
  intro w G hw hin
  have hvalid : (Memory.spec w).ValidHistory (Memory.State.init G.encode)
      ((Memory.spec w).clientHistory (Memory.State.init G.encode) (Memory.read 1)) := by
    change 1 < G.encode.length + 1 ∧ True
    rw [G.encode_length]
    exact ⟨by omega, trivial⟩
  obtain ⟨y, n, hr, hh, hm, hout, hn⟩ := he w () G.encode
    (fun j => Fin.elim0 j) (Nat.zero_le _) hw hin (hw.of_le (by omega)) hvalid
  exact ⟨y, n, hr, hh, congrArg Memory.State.mem hm,
    congrArg Memory.State.frontier hm, hout 0, hn⟩

private def isolatedVertex : Cslib.Algorithms.Dijkstra.ListInstance :=
  ⟨1, fun _ => [], 0⟩

private def maximumEdge : Cslib.Algorithms.Dijkstra.ListInstance :=
  ⟨2, fun u => if u.val = 0 then [(1, 15)] else [], 0⟩

-- Two different graph memories share one program; the maximum fitting edge weight survives.
example : ∃ r pc : ℕ, ∃ prog : Program .exact r, ∃ y₁ y₂ : Data r, ∃ n₁ n₂ : ℕ,
    Runs 4 prog (State.init isolatedVertex.encode) ⟨pc, y₁⟩ n₁ ∧
      Runs 4 prog (State.init maximumEdge.encode) ⟨pc, y₂⟩ n₂ ∧
      step 4 prog ⟨pc, y₁⟩ = .halt 1 ∧ step 4 prog ⟨pc, y₂⟩ = .halt 2 ∧
      y₂.mem 7 = 15 := by
  obtain ⟨r, _, pc, prog, _, _, he⟩ := graphHeader_native
  obtain ⟨y₁, n₁, hr₁, hh₁, _⟩ := he 4 isolatedVertex (by decide) (by decide)
  obtain ⟨y₂, n₂, hr₂, hh₂, hm₂, _⟩ := he 4 maximumEdge (by decide) (by decide)
  exact ⟨r, pc, prog, y₁, y₂, n₁, n₂, hr₁, hr₂, hh₁, hh₂,
    congrFun hm₂ 7⟩

-- No initialized width-zero instance is claimed, even on empty input.
example : ¬Fits 0 (([] : List ℕ).length + 1) := by decide

end Cslib.WordRAM.Realization.Tests.StandardProgram

end WordRAMRealizationStandardProgramSection

/-! ## WordRAMRealizationOptionPair -/

section WordRAMRealizationOptionPairSection

/-!
# Optional extract answers retain both full-word payloads

The default encoding prefixes the existing pair encoding with a presence tag. These clients
exercise both optional branches, maximum payloads and a continuation after a supplied extract
certificate. Native staging remains in the existing realization rules; this adds no decoder
judgment or argument-delivery convention.
-/


namespace Cslib.WordRAM.Realization.Tests.OptionPair

open Cslib.DataStructure

private abbrev word : ℕ ↪ (Fin 1 → ℕ) := WordEncoding.encode
private abbrev pairWords : ℕ × ℕ ↪ (Fin 2 → ℕ) := WordEncoding.encode
private abbrev optionalWords : Option (ℕ × ℕ) ↪ (Fin 3 → ℕ) := WordEncoding.encode

-- The scalar instance keeps its original definitional encoding.
example : WordEncoding.encode (α := Option ℕ) = optionWords := rfl

example : optionalWords none = ![0, 0, 0] := by
  funext i
  fin_cases i <;> rfl

example (v k : ℕ) : optionalWords (some (v, k)) = ![1, v, k] := by
  funext i
  fin_cases i <;> rfl

example : optionalWords none ≠ optionalWords (some (0, 0)) := by decide
example : ∀ i, Fits 0 (optionalWords none i) := by decide
example : ∀ i, Fits 8 (optionalWords (some (255, 255)) i) := by decide

/-- An extract-style continuation returns both payload words, or two zeros when absent. -/
theorem match_pair_realizes : Realizes .exact
    (fun e : Option (ℕ × ℕ) => match e with
      | none => (pure (0, 0) : Memory.Prog (ℕ × ℕ))
      | some (v, k) => pure (v, k))
    (WordEncoding.encode (α := Option (ℕ × ℕ))) (WordEncoding.encode (α := ℕ × ℕ))
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- Existing scalar optional clients keep their two-word encoding and split path.
example : Realizes .exact
    (fun e : Option ℕ => match e with
      | none => (pure 0 : Memory.Prog ℕ)
      | some v => pure v)
    optionWords word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- Constructing a present answer explicitly pays its tag fit; neither payload is incremented.
example : Realizes .exact
    (fun p : ℕ × ℕ => (pure (some p) : Memory.Prog (Option (ℕ × ℕ))))
    pairWords optionalWords (fun w _ _ => Fits w 1) (fun _ _ => 0) := by
  realize
  exact h

-- The extract certificate is opaque to this proof. Only its supplied realization is used;
-- the actual result and reached memory feed the checked continuation and bind rule.
example (extract : ℕ → Memory.Prog (Option (ℕ × ℕ)))
    (safe : ℕ → ℕ → Memory.State → Prop) (work : ℕ → Memory.State → ℕ)
    (hExtract : Realizes .exact extract word optionalWords safe work) :
    Realizes .exact (fun d => do
      match ← extract d with
      | none => pure (0, 0)
      | some (v, k) => pure (v, k))
      word pairWords safe (fun d s => work d s + 1) := by
  have hContinue : Realizes .exact
      (fun e : ℕ × Option (ℕ × ℕ) => match e.2 with
        | none => (pure (0, 0) : Memory.Prog (ℕ × ℕ))
        | some (v, k) => pure (v, k))
      (appendWords word optionalWords) pairWords
      (fun _ _ _ => True) (fun _ _ => 0) := by
    realize
  apply (hExtract.bind hContinue).consequence
  · intro w d s _ _ hs
    exact ⟨hs, trivial⟩
  · intro d s
    exact le_rfl

/-- One emitted body handles both branches at different widths and retains both maximal
payload words, while preserving the full initial memory in each execution. -/
theorem same_body_zero_and_max :
    let n := match_pair_realizes.scratchSize
    let r := 4 + (2 + n + 1)
    let frontier : Fin r := ⟨0, by omega⟩
    let src : Fin 3 → Fin r := fun i => ⟨1 + i.val, by omega⟩
    let tmp : Fin (2 + n + 1) → Fin r := fun i => ⟨4 + i.val, by have := i.isLt; omega⟩
    let code := match_pair_realizes.code frontier src tmp
    let C := match_pair_realizes.factor
    let result : Fin 2 → Fin r := fun i => tmp (Fin.castAdd (n + 1) i)
    let x₀ : Data r := ⟨fun _ => 0, fun _ => 0⟩
    let x₁ : Data r := ⟨fun i => if i.val = 1 then 1 else
      if i.val = 2 ∨ i.val = 3 then 255 else 0, fun _ => 7⟩
    x₀.Bounded 0 ∧ x₁.Bounded 8 ∧ (∀ i, x₁.regs (result i) = 0) ∧
      (∃ y₀, ExecWithin 0 code x₀ y₀ C ∧ (∀ i, y₀.regs (result i) = 0) ∧ y₀.mem = x₀.mem) ∧
      (∃ y₁, ExecWithin 8 code x₁ y₁ C ∧ (∀ i, y₁.regs (result i) = 255) ∧ y₁.mem = x₁.mem) := by
  let n := match_pair_realizes.scratchSize
  let r := 4 + (2 + n + 1)
  let frontier : Fin r := ⟨0, by omega⟩
  let src : Fin 3 → Fin r := fun i => ⟨1 + i.val, by omega⟩
  let tmp : Fin (2 + n + 1) → Fin r := fun i => ⟨4 + i.val, by have := i.isLt; omega⟩
  let result : Fin 2 → Fin r := fun i => tmp (Fin.castAdd (n + 1) i)
  have hi : Function.Injective tmp := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp only [tmp] at this
    omega
  have hd (i : Fin 3) (j : Fin (2 + n + 1)) : src i ≠ tmp j := by
    intro h
    have := congrArg Fin.val h
    dsimp only [src, tmp] at this
    have := i.isLt
    omega
  have hf (j : Fin (2 + n + 1)) : tmp j ≠ frontier := by
    intro h
    have := congrArg Fin.val h
    dsimp only [tmp, frontier] at this
    omega
  have hs (i : Fin 3) : src i ≠ frontier := by
    intro h
    have := congrArg Fin.val h
    dsimp only [src, frontier] at this
    omega
  let x₀ : Data r := ⟨fun _ => 0, fun _ => 0⟩
  let x₁ : Data r := ⟨fun i => if i.val = 1 then 1 else
    if i.val = 2 ∨ i.val = 3 then 255 else 0, fun _ => 7⟩
  have hx₀ : x₀.Bounded 0 := ⟨fun _ => fits_zero 0, fun _ => fits_zero 0⟩
  have hx₁ : x₁.Bounded 8 := by
    constructor
    · intro i
      change Fits 8 (if i.val = 1 then 1 else if i.val = 2 ∨ i.val = 3 then 255 else 0)
      split_ifs <;> decide
    · intro a
      change Fits 8 7
      decide
  have hxr : ∀ i, x₁.regs (result i) = 0 := by
    intro i
    fin_cases i <;> rfl
  have hin₀ : x₀.regs ∘ src = optionalWords none := by
    funext i
    fin_cases i <;> rfl
  have hin₁ : x₁.regs ∘ src = optionalWords (some (255, 255)) := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨_, hrun⟩ := match_pair_realizes.code_spec frontier src tmp hi hd hf hs
  obtain ⟨y₀, hy₀, hm₀, ho₀, _⟩ := hrun 0 none x₀ hx₀ hin₀ trivial (by trivial)
  obtain ⟨y₁, hy₁, hm₁, ho₁, _⟩ := hrun 8 (some (255, 255)) x₁ hx₁ hin₁ trivial (by trivial)
  have hy₀' : ExecWithin 0 (match_pair_realizes.code frontier src tmp) x₀ y₀
      match_pair_realizes.factor := by
    simpa only [memoryCost_pure, Nat.zero_add, Nat.add_zero, Nat.mul_one] using hy₀
  have hy₁' : ExecWithin 8 (match_pair_realizes.code frontier src tmp) x₁ y₁
      match_pair_realizes.factor := by
    simpa only [memoryCost_pure, Nat.zero_add, Nat.add_zero, Nat.mul_one] using hy₁
  refine ⟨hx₀, hx₁, hxr, ⟨y₀, hy₀', ?_, congrArg Memory.State.mem hm₀⟩,
    ⟨y₁, hy₁', ?_, congrArg Memory.State.mem hm₁⟩⟩
  · intro i
    have h := ho₀ i
    change y₀.regs (result i) = _ at h
    fin_cases i <;> exact h
  · intro i
    have h := ho₁ i
    change y₁.regs (result i) = _ at h
    fin_cases i <;> exact h

/--
error: realize: optional matches support a word or a pair of words, got
  Option Bool
-/
#guard_msgs in
example : Realizes .exact
    (fun e : Option Bool => match e with
      | none => (pure 0 : Memory.Prog ℕ)
      | some b => pure (if b then 1 else 0))
    (WordEncoding.encode (α := Option Bool)) word
    (fun w _ _ => Fits w 1) (fun _ _ => 0) := by
  realize

end Cslib.WordRAM.Realization.Tests.OptionPair

end WordRAMRealizationOptionPairSection

/-! ## WordRAMRealizationBackendLive -/

section WordRAMRealizationBackendLiveSection

/-!
# Already resident arguments and the common Backend register banks

The two tags have the same five-word input and different result widths, as the queue's count
and count/optional-answer methods do. These query-free fixtures check that native execution
still has its positive per-call allowance, starts from the actual live input, and preserves the
other registers and complete dirty memory. They add no queue dispatcher or initialization claim.
-/


namespace Cslib.WordRAM.Realization.Tests.BackendLive

open Cslib.DataStructure

abbrev Input := Fin 5 → ℕ
abbrev counts : ℕ × ℕ ↪ (Fin 2 → ℕ) := WordEncoding.encode
abbrev answer : (ℕ × ℕ) × Option ℕ ↪ (Fin 4 → ℕ) := WordEncoding.encode

private theorem pure_counts : Realizes .exact
    (fun d : Input => (pure (d 0, d 1) : Memory.Prog (ℕ × ℕ))) (.refl (Fin 5 → ℕ)) counts
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem pure_answer : Realizes .exact
    (fun d : Input => (pure ((d 0, d 1), none) : Memory.Prog ((ℕ × ℕ) × Option ℕ)))
    (.refl (Fin 5 → ℕ)) answer (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- A fixed finite family; the second tag has a larger output bank. -/
noncomputable def certificates : Bool → Certificate .exact
  | false => Certificate.ofRealizes pure_counts
  | true => Certificate.ofRealizes pure_answer

-- Constructor tags use the same resident count/layout coordinates.
example (i : Fin 5) : Backend.src certificates false i = Backend.src certificates true i :=
  Backend.src_eq_of_val_eq certificates false true rfl

-- The dispatcher may consume the first two shared scratch words before the body reclaims them.
example (i : Fin 2) :
    Backend.tmp certificates false ⟨i.val, by
      change i.val < 2 + pure_counts.scratchSize + 1
      have := i.isLt
      omega⟩ =
      Backend.tmp certificates true ⟨i.val, by
        change i.val < 4 + pure_answer.scratchSize + 1
        have := i.isLt
        omega⟩ :=
  Backend.tmp_eq_of_val_eq certificates false true rfl

-- Materializing zero cannot overwrite the delivered constructor tag.
example : Backend.tmp certificates false ⟨0, by
      change 0 < 2 + pure_counts.scratchSize + 1
      omega⟩ ≠
    Backend.tmp certificates false ⟨1, by
      change 1 < 2 + pure_counts.scratchSize + 1
      omega⟩ := by
  intro h
  have h' := Backend.tmp_injective certificates false h
  have := congrArg Fin.val h'
  change 0 = 1 at this
  omega

example (i : Fin 5) (j : Fin (4 + pure_answer.scratchSize + 1)) :
    Backend.src certificates false i ≠ Backend.tmp certificates true j :=
  Backend.src_ne_tmp certificates false true i j

/-- One actual constructor-tag coordinate, shared with the other tag's scratch prefix. -/
noncomputable def tagSlot : Fin (Backend.registers certificates) :=
  Backend.tmp certificates false ⟨0, by
    change 0 < 2 + pure_counts.scratchSize + 1
    omega⟩

/-- A different shared coordinate used for the paid zero materialization. -/
noncomputable def zeroSlot : Fin (Backend.registers certificates) :=
  Backend.tmp certificates true ⟨1, by
    change 1 < 4 + pure_answer.scratchSize + 1
    omega⟩

private theorem tag_ne_zero : tagSlot ≠ zeroSlot := by
  have hz : zeroSlot = Backend.tmp certificates false ⟨1, by
      change 1 < 2 + pure_counts.scratchSize + 1
      omega⟩ := Backend.tmp_eq_of_val_eq certificates true false rfl
  intro h
  have h' := h.trans hz
  have hh := Backend.tmp_injective certificates false h'
  have := congrArg Fin.val hh
  change 0 = 1 at this
  omega

-- The real paid zero instruction retains the delivered tag, resident arguments and memory.
example {w : ℕ} {x : Data (Backend.registers certificates)} (hx : x.Bounded w) :
    ∃ y, Exec (B := .exact) w (.op (.const zeroSlot 0)) x y 1 ∧ y.Bounded w ∧
      y.regs tagSlot = x.regs tagSlot ∧
      (∀ j : Fin 5, y.regs (Backend.src certificates false j) =
        x.regs (Backend.src certificates false j)) ∧
      memoryState (Backend.frontier certificates) y =
        memoryState (Backend.frontier certificates) x := by
  let y := x.set zeroSlot 0
  have he : Exec (B := .exact) w (.op (.const zeroSlot 0)) x y 1 := Exec.const (fits_zero w)
  refine ⟨y, he, he.bounded hx, ?_, ?_, ?_⟩
  · exact Function.update_of_ne tag_ne_zero 0 x.regs
  · intro j
    change Function.update x.regs zeroSlot 0 _ = _
    apply Function.update_of_ne
    exact Backend.src_ne_tmp certificates false true j _
  · apply Memory.State.ext
    · exact Data.set_mem x zeroSlot 0
    · have hf : Backend.frontier certificates ≠ zeroSlot := by
        unfold zeroSlot
        exact (Backend.tmp_ne_frontier certificates true _).symm
      simpa only [memoryState, y, Data.set] using Function.update_of_ne hf 0 x.regs

-- The identity is conditional on the supplied words actually occupying the input bank.
example (x : Data (Backend.registers certificates)) (d : Input)
    (hin : x.regs ∘ Backend.src certificates false = d) :
    Backend.install certificates false d x = x :=
  Backend.install_eq_self certificates false d x hin

-- Raw data with different input words does not meet that entry condition.
example : ¬(fun _ : Fin 5 => 0) = (fun _ : Fin 5 => 1) := by
  intro h
  have := congrFun h 0
  omega

/-- The same fixed `Backend` body runs at zero width and on maximum three-bit input words,
overwriting initial zero output coordinates with `7`. Neither query-free execution is assigned
zero native charge; both use the common exchange factor. -/
theorem live_zero_and_max :
    let code := Backend.code certificates false
    let C := Backend.factor certificates
    let out : Fin 2 → Fin (Backend.registers certificates) := fun j =>
      Backend.tmp certificates false
        (Fin.castAdd ((certificates false).realizes.scratchSize + 1) j)
    let x₀ : Data (Backend.registers certificates) := ⟨fun _ => 0, fun _ => 0⟩
    let x₇ : Data (Backend.registers certificates) :=
      ⟨fun i => if i.val ≤ Backend.argWords certificates then 7 else 0, fun _ => 7⟩
    x₀.Bounded 0 ∧ x₇.Bounded 3 ∧ (∀ j, x₇.regs (out j) = 0) ∧
      (∃ y₀, ExecWithin 0 code x₀ y₀ C ∧ (∀ j, y₀.regs (out j) = 0) ∧ y₀.mem = x₀.mem) ∧
      (∃ y₇, ExecWithin 3 code x₇ y₇ C ∧ (∀ j, y₇.regs (out j) = 7) ∧ y₇.mem = x₇.mem) := by
  let d₀ : Input := fun _ => 0
  let d₇ : Input := fun _ => 7
  let x₀ : Data (Backend.registers certificates) := ⟨fun _ => 0, fun _ => 0⟩
  let x₇ : Data (Backend.registers certificates) :=
    ⟨fun i => if i.val ≤ Backend.argWords certificates then 7 else 0, fun _ => 7⟩
  have hx₀ : x₀.Bounded 0 := ⟨fun _ => fits_zero _, fun _ => fits_zero _⟩
  have hx₇ : x₇.Bounded 3 := by
    refine ⟨fun i => ?_, fun _ => by change Fits 3 7; decide⟩
    change Fits 3 (if i.val ≤ Backend.argWords certificates then 7 else 0)
    split_ifs <;> decide
  have hin₇ : x₇.regs ∘ Backend.src certificates false = d₇ := by
    funext j
    have hj : (Backend.src certificates false j).val ≤ Backend.argWords certificates := by
      have hle := Finset.le_sup (f := fun i => (certificates i).k) (Finset.mem_univ false)
      have hlt := j.isLt
      change j.val + 1 ≤ Backend.argWords certificates
      change (certificates false).k ≤ Backend.argWords certificates at hle
      omega
    change (if (Backend.src certificates false j).val ≤ Backend.argWords certificates then 7
      else 0) = 7
    simp [hj]
  have hx₇Out : ∀ j : Fin 2, x₇.regs (Backend.tmp certificates false
      (Fin.castAdd ((certificates false).realizes.scratchSize + 1) j)) = 0 := by
    intro j
    have hgt : ¬(Backend.tmp certificates false
        (Fin.castAdd ((certificates false).realizes.scratchSize + 1) j)).val ≤
        Backend.argWords certificates := by
      change ¬(Backend.argWords certificates + 1 + j.val ≤ Backend.argWords certificates)
      omega
    change (if _ then 7 else 0) = 0
    simp [hgt]
  obtain ⟨y₀, n₀, he₀, hn₀, hm₀, ho₀, -, _⟩ :=
    Backend.exists_exec_live certificates false d₀ hx₀ rfl trivial (by trivial)
  obtain ⟨y₇, n₇, he₇, hn₇, hm₇, ho₇, -, _⟩ :=
    Backend.exists_exec_live certificates false d₇ hx₇ hin₇ trivial (by trivial)
  have hc₀ : memoryCost ((certificates false).prog d₀)
      (memoryState (Backend.frontier certificates) x₀) = 0 := rfl
  have hc₇ : memoryCost ((certificates false).prog d₇)
      (memoryState (Backend.frontier certificates) x₇) = 0 := rfl
  have hw₀ : (certificates false).work d₀
      (memoryState (Backend.frontier certificates) x₀) = 0 := rfl
  have hw₇ : (certificates false).work d₇
      (memoryState (Backend.frontier certificates) x₇) = 0 := rfl
  have hn₀' : n₀ ≤ Backend.factor certificates := by
    simpa only [hc₀, hw₀, Nat.zero_add, Nat.mul_one] using hn₀
  have hn₇' : n₇ ≤ Backend.factor certificates := by
    simpa only [hc₇, hw₇, Nat.zero_add, Nat.mul_one] using hn₇
  refine ⟨hx₀, hx₇, hx₇Out, ⟨y₀, ⟨n₀, hn₀', he₀⟩, ?_, congrArg Memory.State.mem hm₀⟩,
    ⟨y₇, ⟨n₇, hn₇', he₇⟩, ?_, congrArg Memory.State.mem hm₇⟩⟩
  · intro j
    have h := ho₀ j
    change _ = counts (0, 0) j at h
    fin_cases j <;> exact h
  · intro j
    have h := ho₇ j
    change _ = counts (7, 7) j at h
    fin_cases j <;> exact h

-- The full frame recovers every live source coordinate, including resident layout words.
example {w : ℕ} (d : Input) {x : Data (Backend.registers certificates)} (hx : x.Bounded w)
    (hin : x.regs ∘ Backend.src certificates false = d) :
    ∃ y n, Exec w (Backend.code certificates false) x y n ∧
      (∀ j : Fin 5, y.regs (Backend.src certificates false j) =
        x.regs (Backend.src certificates false j)) := by
  obtain ⟨y, n, he, -, -, -, -, hf⟩ :=
    Backend.exists_exec_live certificates false d hx hin trivial (by trivial)
  refine ⟨y, n, he, fun j => hf _ (Backend.src_ne_frontier certificates false j) ?_⟩
  intro a
  exact (Backend.src_ne_tmp certificates false false j a).symm

-- The larger result retains the same frame; its absent answer is represented by two zero words.
example {w : ℕ} (d : Input) {x : Data (Backend.registers certificates)} (hx : x.Bounded w)
    (hin : x.regs ∘ Backend.src certificates true = d) :
    ∃ y n, Exec w (Backend.code certificates true) x y n ∧ y.mem = x.mem := by
  obtain ⟨y, n, he, -, hm, -, -, -⟩ :=
    Backend.exists_exec_live certificates true d hx hin trivial (by trivial)
  exact ⟨y, n, he, congrArg Memory.State.mem hm⟩

/-- A genuine memory-reading provider, as used by raw-entry layout/counter consumers. -/
noncomputable def sizeCertificate (_ : Unit) : Certificate .exact :=
  Certificate.ofRealizes MemoryStack.realizes_size

-- The live rule also runs a real query and retains all resident layout words.
example {w : ℕ} (L : Stack.Memory.Layout)
    {x : Data (Backend.registers sizeCertificate)} (hx : x.Bounded w)
    (hin : x.regs ∘ Backend.src sizeCertificate () = MemoryStack.layoutWords L)
    (haddr : L.count.base < x.regs (Backend.frontier sizeCertificate)) :
    ∃ y n, Exec w (Backend.code sizeCertificate ()) x y n ∧ y.mem = x.mem ∧
      ∀ j : Fin 4, y.regs (Backend.src sizeCertificate () j) =
        x.regs (Backend.src sizeCertificate () j) := by
  have hv : (Memory.spec w).ValidHistory (memoryState (Backend.frontier sizeCertificate) x)
      ((Memory.spec w).clientHistory (memoryState (Backend.frontier sizeCertificate) x)
        ((sizeCertificate ()).prog L)) := by
    exact ⟨haddr, trivial⟩
  obtain ⟨y, n, he, -, hm, -, -, hf⟩ :=
    Backend.exists_exec_live sizeCertificate () L hx hin trivial hv
  refine ⟨y, n, he, congrArg Memory.State.mem hm, fun j =>
    hf _ (Backend.src_ne_frontier sizeCertificate () j) ?_⟩
  intro a
  exact (Backend.src_ne_tmp sizeCertificate () () j a).symm

section Metadata

variable {B : Basis} {ι ι' : Type} [Fintype ι] [Fintype ι']
  {D : StateTransitionSpec.{0, 0, 0}} {C : ι → Certificate B}

-- Adding a fixed family preserves dependent method arguments, results and observations.
example (S : Backend D C) (extra : ι' → Certificate B) (o : D.Op)
    (a : (C (S.tag o)).Res) : (S.extend extra).answer o a = S.answer o a := rfl

-- This is the extended-bank bound pattern needed by the heap's actual bound_extend caller.
example {w : ℕ} (S : Backend D C) (extra : ι' → Certificate B)
    {R : Refinement D (Memory.spec w)} (hS : S.Implements R)
    {upper : D.State → D.Op → ℕ} (A : R.Amortized Memory.charge upper (fun _ => 0))
    (c : ℕ) (hw : ∀ {e} o, R.inv e → D.valid (R.abs e) o →
      (C (S.tag o)).work (S.arg o) e ≤ c) :
    Bound (Backend.implementation (hS.extend extra)) id
      (fun s o => Backend.factor (Sum.elim C extra) * (upper s o + c + 1)) :=
  Backend.bound (hS.extend extra) A c (fun o hi hv => hw o hi hv)

-- Preparation is the identity only when the selected method's actual words are live.
example (S : Backend D C) (o : D.Op) (x : Data (Backend.registers C))
    (hin : x.regs ∘ Backend.src C (S.tag o) = (C (S.tag o)).input (S.arg o)) :
    S.prepare o x = x :=
  Backend.install_eq_self C (S.tag o) (S.arg o) x hin

-- A real live-input body execution enters the existing operation relation with its decoder.
example (S : Backend D C) (w : ℕ) (o : D.Op) (a : D.Result o)
    (x y : Data (Backend.registers C)) (n : ℕ)
    (hin : x.regs ∘ Backend.src C (S.tag o) = (C (S.tag o)).input (S.arg o))
    (he : Exec w (Backend.code C (S.tag o)) x y n)
    (hout : ∃ b, a = S.answer o b ∧ ∀ j,
      y.regs (Backend.tmp C (S.tag o)
        (Fin.castAdd ((C (S.tag o)).realizes.scratchSize + 1) j)) =
          (C (S.tag o)).output b j) :
    S.exec w x o a y n := by
  have hp : S.prepare o x = x := Backend.install_eq_self C (S.tag o) (S.arg o) x hin
  exact (S.exec_iff w x y o a n).mpr ⟨by simpa only [hp] using he, hout⟩

end Metadata

end Cslib.WordRAM.Realization.Tests.BackendLive

end WordRAMRealizationBackendLiveSection
