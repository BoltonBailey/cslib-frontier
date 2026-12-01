/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.Radix
public import CslibFrontier.Computability.Machines.AuxPDA.Surface
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Data.Fin.Prod

/-!
# Bounded-space surface enumeration and decidable surface transitions

A *bounded-space surface configuration* (`Turing.AuxPDA.BoundedSurfaceCfg`) restricts the work-tape
cells and head positions of a `Turing.AuxPDA.SurfaceCfg` to the symmetric window `[-s, s]`
(`Turing.window s`). This produces a concrete finite type with:

* an exact embedding `BoundedSurfaceCfg.toSurface` onto `{sc | sc.storage.FitsIn (fun _ => s)}`;
* a computable mixed-radix bijection `boundedSurfaceEquivFin` onto `Fin (boundedSurfaceCard …)`,
  giving `input.length + 2 ≤ boundedSurfaceCard … ≤ surfaceCfgBound … (k * s)` and therefore
  polynomial cardinality in `n` for logarithmic space `s(n) = O(log n)`
  (`boundedSurfaceCard_log_polynomiallyBounded`);
* decidable local transition predicates `BoundedStayStep`, `BoundedPushStep`, `BoundedPopStep`, and
  `BoundedPushPopStep` via `applyBoundedTapes?`, together with `Decidable` transport through
  `AuxPDA.withEmptyStackHalt`.

This is original formalization infrastructure for Work Package 4 of cslib-frontier #7920, supplying
the finite surface-configuration indexing consumed by the balanced-depth semi-unbounded circuit
compiler.

## Main definitions

* `Turing.AuxPDA.BoundedSurfaceCfg`: surface configurations restricted to `Turing.window s`.
* `Turing.AuxPDA.BoundedSurfaceCfg.toSurface`, `Turing.AuxPDA.BoundedSurfaceCfg.ofSurface`,
  `Turing.AuxPDA.initBoundedSurface`: bijection with `FitsIn (fun _ => s)` surface configurations.
* `Turing.AuxPDA.boundedSurfaceCard`, `Turing.AuxPDA.boundedSurfaceEquivFin`: explicit computable
  mixed-radix `Fin` indexing.
* `Turing.AuxPDA.applyBoundedTapes?`, `Turing.AuxPDA.BoundedStayStep`,
  `Turing.AuxPDA.BoundedPushStep`, `Turing.AuxPDA.BoundedPopStep`,
  `Turing.AuxPDA.BoundedPushPopStep`: bounded surface transitions with computable `Decidable`
  instances.

## Main results

* `Turing.AuxPDA.BoundedSurfaceCfg.toSurface_fitsIn`,
  `Turing.AuxPDA.BoundedSurfaceCfg.toSurface_injective`: exact correspondence with `FitsIn`.
* `Turing.AuxPDA.input_length_add_two_le_boundedSurfaceCard`,
  `Turing.AuxPDA.boundedSurfaceCard_le_surfaceCfgBound`,
  `Turing.AuxPDA.boundedSurfaceCard_log_polynomiallyBounded`: lower and upper polynomial cardinality
  bounds.
* `Turing.AuxPDA.applyBoundedTapes?_eq_some_iff`: exact agreement between window-checked bounded
  updates and `applySurfaceTapes`.
-/

public section

namespace Turing.AuxPDA

open MultiTapeNTM.ConfigurationGraph (symbolCode)

/-! ### Bounded-space surface configurations -/

/-- A surface configuration of a binary `k`-tape `AuxPDA` on `input` whose work-tape heads and
non-blank cells are restricted to `Turing.window s = [-s, s]`. -/
@[ext]
structure BoundedSurfaceCfg (k : ℕ) (StackSym State : Type*) (input : List Bool) (s : ℕ) where
  /-- Input head position (shifted by one, matching `SurfaceCfg.inputPos`). -/
  inputPos : Fin (input.length + 2)
  /-- Control state (`none` when halted). -/
  state : Option State
  /-- Work-tape contents on the bounded window `[-s, s]`. -/
  workTapes : Fin k → Turing.window s → Option Bool
  /-- Work-tape head positions within `[-s, s]`. -/
  workTapePos : Fin k → Turing.window s
  /-- Top symbol of the pushdown stack, or `none` when empty. -/
  topSym : Option StackSym
  /-- Three-value acceptance summary of the write-only binary output tape. -/
  outputSummary : OutputSummary

namespace BoundedSurfaceCfg

variable {k : ℕ} {StackSym State : Type*} {input : List Bool} {s : ℕ}

instance [DecidableEq StackSym] [DecidableEq State] :
    DecidableEq (BoundedSurfaceCfg k StackSym State input s) := fun a b =>
  if h1 : a.inputPos = b.inputPos then
    if h2 : a.state = b.state then
      if h3 : a.workTapes = b.workTapes then
        if h4 : a.workTapePos = b.workTapePos then
          if h5 : a.topSym = b.topSym then
            if h6 : a.outputSummary = b.outputSummary then
              isTrue (BoundedSurfaceCfg.ext h1 h2 h3 h4 h5 h6)
            else isFalse fun h => h6 (congrArg outputSummary h)
          else isFalse fun h => h5 (congrArg topSym h)
        else isFalse fun h => h4 (congrArg workTapePos h)
      else isFalse fun h => h3 (congrArg workTapes h)
    else isFalse fun h => h2 (congrArg state h)
  else isFalse fun h => h1 (congrArg inputPos h)

/-- Embed a bounded-space surface configuration into `SurfaceCfg`, padding cells outside
`Turing.window s` with blanks (`none`). -/
@[expose] def toSurface (b : BoundedSurfaceCfg k StackSym State input s) :
    SurfaceCfg k StackSym State input where
  inputPos := b.inputPos
  storage :=
    { state := b.state
      workTapes := fun i z => if hz : z ∈ Turing.window s then b.workTapes i ⟨z, hz⟩ else none
      workTapePos := fun i => (b.workTapePos i).val }
  topSym := b.topSym
  outputSummary := b.outputSummary

/-- Every embedded bounded surface configuration fits in the uniform window `fun _ => s`. -/
theorem toSurface_fitsIn (b : BoundedSurfaceCfg k StackSym State input s) :
    b.toSurface.storage.FitsIn (fun _ => s) :=
  ⟨fun j => Turing.mem_window.mp (b.workTapePos j).property, fun _ _ hz => by
    simp only [toSurface, ne_eq, dite_eq_right_iff, Classical.not_forall] at hz
    exact Turing.mem_window.mp hz.1⟩

/-- Embedding into `SurfaceCfg` is injective. -/
theorem toSurface_injective :
    Function.Injective (toSurface (k := k) (StackSym := StackSym) (State := State)
      (input := input) (s := s)) := fun a b hab =>
  BoundedSurfaceCfg.ext (congrArg SurfaceCfg.inputPos hab)
    (congrArg (fun sc => sc.storage.state) hab)
    (funext fun i => funext fun z => by
      simpa only [toSurface, z.property, ↓reduceDIte] using
        congrFun (congrFun (congrArg (fun sc => sc.storage.workTapes) hab) i) z.val)
    (funext fun i => Subtype.ext (congrFun (congrArg (fun sc => sc.storage.workTapePos) hab) i))
    (congrArg SurfaceCfg.topSym hab) (congrArg SurfaceCfg.outputSummary hab)

/-- Restrict a surface configuration fitting in `fun _ => s` to `BoundedSurfaceCfg`. -/
@[expose] def ofSurface (sc : SurfaceCfg k StackSym State input)
    (h : sc.storage.FitsIn (fun _ => s)) :
    BoundedSurfaceCfg k StackSym State input s where
  inputPos := sc.inputPos
  state := sc.storage.state
  workTapes := fun i z => sc.storage.workTapes i z.val
  workTapePos := fun i => ⟨sc.storage.workTapePos i, Turing.mem_window.mpr (h.pos_le i)⟩
  topSym := sc.topSym
  outputSummary := sc.outputSummary

@[simp]
theorem toSurface_ofSurface (sc : SurfaceCfg k StackSym State input)
    (h : sc.storage.FitsIn (fun _ => s)) :
    (ofSurface sc h).toSurface = sc := by
  refine SurfaceCfg.ext rfl (Turing.Storage.ext rfl (funext fun i => funext fun z => ?_) rfl)
    rfl rfl
  dsimp only [toSurface, ofSurface]
  exact dite_eq_left_iff.mpr fun hz =>
    (not_not.mp fun hne => hz (Turing.mem_window.mpr (h.cell_le i z hne))).symm

@[simp]
theorem ofSurface_toSurface (b : BoundedSurfaceCfg k StackSym State input s) :
    ofSurface b.toSurface b.toSurface_fitsIn = b :=
  toSurface_injective (toSurface_ofSurface b.toSurface b.toSurface_fitsIn)

/-- The input symbol under the head of a bounded surface configuration. -/
@[expose] def inputSymbol (b : BoundedSurfaceCfg k StackSym State input s) : Option Bool :=
  b.toSurface.inputSymbol

/-- The work-tape symbols under the heads of a bounded surface configuration. -/
@[expose] def workTapeSymbols (b : BoundedSurfaceCfg k StackSym State input s) (i : Fin k) :
    Option Bool :=
  b.workTapes i (b.workTapePos i)

lemma workTapeSymbols_eq_toSurface (b : BoundedSurfaceCfg k StackSym State input s) :
    b.workTapeSymbols = b.toSurface.workTapeSymbols :=
  funext fun _ => by simp [workTapeSymbols, SurfaceCfg.workTapeSymbols, toSurface]

/-- A bounded surface configuration is accepting when halted with output summary `.accept`. -/
abbrev IsAccepting (b : BoundedSurfaceCfg k StackSym State input s) : Prop :=
  b.state = none ∧ b.outputSummary = .accept

/-- An accepting bounded surface configuration with an empty stack (`topSym = none`). -/
abbrev IsAcceptingEmpty (b : BoundedSurfaceCfg k StackSym State input s) : Prop :=
  b.IsAccepting ∧ b.topSym = none

end BoundedSurfaceCfg

/-- The initial bounded surface configuration of `M` on `input` within window `[-s, s]`. -/
@[expose] def initBoundedSurface {k : ℕ} {StackSym State : Type*}
    (M : AuxPDA k Bool StackSym State) (input : List Bool) (s : ℕ) :
    BoundedSurfaceCfg k StackSym State input s where
  inputPos := ⟨1, by omega⟩
  state := some M.q₀
  workTapes := fun _ _ => none
  workTapePos := fun _ => ⟨0, Turing.mem_window.mpr (Nat.zero_le s)⟩
  topSym := none
  outputSummary := .empty

@[simp]
theorem toSurface_initBoundedSurface {k : ℕ} {StackSym State : Type*}
    (M : AuxPDA k Bool StackSym State) (input : List Bool) (s : ℕ) :
    (initBoundedSurface M input s).toSurface = M.initSurface input := by
  refine SurfaceCfg.ext (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm)
    (Turing.Storage.ext rfl (funext fun _ => funext fun _ => ?_) rfl) rfl rfl
  simp [initBoundedSurface, BoundedSurfaceCfg.toSurface, initSurface, initCfg, Cfg.init,
    Cfg.surface, Turing.Cfg.init, Turing.Cfg.storage]

/-! ### Computable mixed-radix `Fin` indexing and polynomial cardinality bounds -/

/-- Explicit computable bijection between the symmetric window `[-s, s]` and `Fin (2 * s + 1)`. -/
private def windowEquivFin (s : ℕ) : Turing.window s ≃ Fin (2 * s + 1) where
  toFun z := ⟨(z.val + s).toNat, by
    have hz := Finset.mem_Icc.mp z.property
    omega⟩
  invFun i := ⟨(i.val : ℤ) - s, Finset.mem_Icc.mpr (by omega)⟩
  left_inv z := by
    ext
    dsimp only
    have hz := Finset.mem_Icc.mp z.property
    omega
  right_inv i := by
    ext
    dsimp only
    omega

/-- Explicit computable bijection between `OutputSummary` and `Fin 3`. -/
private def outputSummaryEquivFin : OutputSummary ≃ Fin 3 where
  toFun
    | .empty => ⟨0, by decide⟩
    | .accept => ⟨1, by decide⟩
    | .other => ⟨2, by decide⟩
  invFun
    | ⟨0, _⟩ => .empty
    | ⟨1, _⟩ => .accept
    | ⟨2, _⟩ => .other
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Encode a surface state or stack top, with zero for absence and positive codes for values. -/
@[expose] def optionEquivFin {α : Type*} {m : ℕ} (e : α ≃ Fin m) : Option α ≃ Fin (m + 1) where
  toFun
    | none => ⟨0, Nat.succ_pos m⟩
    | some a => ⟨(e a).val + 1, Nat.succ_lt_succ (e a).isLt⟩
  invFun i :=
    match i with
    | ⟨0, _⟩ => none
    | ⟨n + 1, h⟩ => some (e.symm ⟨n, Nat.lt_of_succ_lt_succ h⟩)
  left_inv x := by
    cases x with
    | none => rfl
    | some a => simp
  right_inv i := by
    rcases i with ⟨n, hn⟩
    cases n with
    | zero => rfl
    | succ n => simp

/-- Explicit computable bijection between `Option Bool` and `Fin 3`. -/
private def optionBoolEquivFin : Option Bool ≃ Fin 3 :=
  optionEquivFin
    { toFun := fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
      invFun := fun i => i.val == 1
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }

/-- Pack a tuple with its most significant digit first. -/
private def finFunEquivFin (k m : ℕ) : (Fin k → Fin m) ≃ Fin (m ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin m))).trans finFunctionFinEquiv

private theorem finFunEquivFin_digit {k m : ℕ} (f : Fin k → Fin m) (i : Fin k) :
    Cslib.Radix.digit m (finFunEquivFin k m f).val (k - 1 - i.val) = (f i).val := by
  have hidx : i.rev.val = k - 1 - i.val := by rw [Fin.val_rev]; omega
  change Cslib.Radix.digit m (finFunctionFinEquiv (fun j => f j.rev)).val
    (k - 1 - i.val) = _
  rw [← hidx, Cslib.Radix.digit_finFunctionFinEquiv, Fin.rev_rev]

private theorem finFunEquivFin_succ_val {k m : ℕ} (f : Fin (k + 1) → Fin m) :
    (finFunEquivFin (k + 1) m f).val =
      (finFunEquivFin k m (fun i => f i.succ)).val + m ^ k * (f 0).val := by
  change (finFunctionFinEquiv (fun j : Fin (k + 1) => f j.rev)).val =
    (finFunctionFinEquiv (fun j : Fin k => f j.rev.succ)).val + m ^ k * (f 0).val
  have htail : (fun j : Fin (k + 1) => f j.rev) ∘ Fin.castSucc =
      fun j : Fin k => f j.rev.succ := by
    funext j
    simp only [Function.comp_apply, Fin.rev_castSucc]
  rw [finFunctionFinEquiv_snoc, htail]
  simp only [Fin.rev_last, Nat.mul_comm]

private def workPositionsEquivFin (k s : ℕ) :
    (Fin k → Turing.window s) ≃ Fin ((2 * s + 1) ^ k) :=
  (Equiv.piCongrRight fun _ => windowEquivFin s).trans (finFunEquivFin k (2 * s + 1))

private def workTapeEquivFin (s : ℕ) : (Turing.window s → Option Bool) ≃ Fin (3 ^ (2 * s + 1)) :=
  (Equiv.arrowCongr (windowEquivFin s) optionBoolEquivFin).trans
    (finFunEquivFin (2 * s + 1) 3)

private def workContentsEquivFin (k s : ℕ) :
    (Fin k → Turing.window s → Option Bool) ≃ Fin ((3 ^ (2 * s + 1)) ^ k) :=
  (Equiv.piCongrRight fun _ => workTapeEquivFin s).trans (finFunEquivFin k (3 ^ (2 * s + 1)))

/-- Exact cardinality of `BoundedSurfaceCfg k StackSym State input s` when `|StackSym| = mStack`
and `|State| = mState`. -/
@[expose] def boundedSurfaceCard (mStack mState k n s : ℕ) : ℕ :=
  (((((n + 2) * (mState + 1)) * (2 * s + 1) ^ k) * (3 ^ (2 * s + 1)) ^ k) * (mStack + 1)) * 3

/-- Computable mixed-radix bijection indexing every bounded-space surface configuration by
`Fin (boundedSurfaceCard mStack mState k input.length s)`. -/
def boundedSurfaceEquivFin {k mStack mState : ℕ} {StackSym State : Type*}
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (input : List Bool) (s : ℕ) :
    BoundedSurfaceCfg k StackSym State input s ≃
      Fin (boundedSurfaceCard mStack mState k input.length s) :=
  let toTuple : BoundedSurfaceCfg k StackSym State input s ≃
      (((((Fin (input.length + 2) × Option State) × (Fin k → Turing.window s)) ×
        (Fin k → Turing.window s → Option Bool)) × Option StackSym) × OutputSummary) :=
    { toFun := fun b => (((((b.inputPos, b.state), b.workTapePos), b.workTapes), b.topSym),
        b.outputSummary)
      invFun := fun (((((ip, st), wp), wt), top), out) => ⟨ip, st, wt, wp, top, out⟩
      left_inv := fun b => by cases b; rfl
      right_inv := fun (((((_, _), _), _), _), _) => rfl }
  let eStateOpt : Option State ≃ Fin (mState + 1) := optionEquivFin eState
  let eStackOpt : Option StackSym ≃ Fin (mStack + 1) := optionEquivFin eStack
  let e1 := (Equiv.prodCongr (Equiv.refl _) eStateOpt).trans finProdFinEquiv
  let e2 := (Equiv.prodCongr e1 (workPositionsEquivFin k s)).trans finProdFinEquiv
  let e3 := (Equiv.prodCongr e2 (workContentsEquivFin k s)).trans finProdFinEquiv
  let e4 := (Equiv.prodCongr e3 eStackOpt).trans finProdFinEquiv
  let e5 := (Equiv.prodCongr e4 outputSummaryEquivFin).trans finProdFinEquiv
  toTuple.trans e5


private theorem finFunEquivFin_const_zero {m : ℕ} (a : Fin m) (ha : a.val = 0) (k : ℕ) :
    (finFunEquivFin k m (fun _ => a)).val = 0 := by
  change (finFunctionFinEquiv (fun _ : Fin k => a)).val = _
  simp only [finFunctionFinEquiv_apply, ha, Nat.zero_mul, Finset.sum_const_zero]

private theorem finFunEquivFin_center (k s : ℕ) :
    2 * (finFunEquivFin k (2 * s + 1) (fun _ => ⟨s, by omega⟩)).val + 1 =
      (2 * s + 1) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [finFunEquivFin_succ_val, pow_succ]
    calc
      _ = 2 * (finFunEquivFin k (2 * s + 1) (fun _ => ⟨s, by omega⟩)).val + 1 +
          (2 * s + 1) ^ k * (2 * s) := by ring
      _ = _ := by rw [ih]; ring

/-- Pack the initial input head, initial state, centered work heads and blank contents.
The parameter `stateCode` includes the positive offset of the running state. -/
@[expose] def boundedSurfaceStartIndex (mStack mState k s stateCode : ℕ) : ℕ :=
  let positions := (2 * s + 1) ^ k
  let contents := (3 ^ (2 * s + 1)) ^ k
  (((mState + 1 + stateCode) * positions + (positions - 1) / 2) * contents) * (mStack + 1) * 3

/-- The numeric initial surface is the index assigned by the bounded surface equivalence. -/
theorem boundedSurfaceStartIndex_eq {k mStack mState : ℕ} {StackSym State : Type*}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (input : List Bool) (s : ℕ) :
    boundedSurfaceStartIndex mStack mState k s (optionEquivFin eState (some M.q₀)).val =
      (boundedSurfaceEquivFin eStack eState input s (initBoundedSurface M input s)).val := by
  let head : Turing.window s := ⟨0, Turing.mem_window.mpr (Nat.zero_le s)⟩
  have hhead : windowEquivFin s head = ⟨s, by omega⟩ :=
    Fin.ext (by simp [windowEquivFin, head])
  have hpos : (workPositionsEquivFin k s (fun _ => head)).val =
      ((2 * s + 1) ^ k - 1) / 2 := by
    change (finFunEquivFin k (2 * s + 1) (fun _ => windowEquivFin s head)).val = _
    rw [hhead]
    have h := finFunEquivFin_center k s
    omega
  have hblank : (workTapeEquivFin s (fun _ => none)).val = 0 :=
    finFunEquivFin_const_zero (m := 3) ⟨0, by decide⟩ rfl _
  have hcontents : (workContentsEquivFin k s (fun _ _ => none)).val = 0 :=
    finFunEquivFin_const_zero (workTapeEquivFin s (fun _ => none)) hblank _
  change _ = 0 + 3 * (0 + (mStack + 1) *
    ((workContentsEquivFin k s (fun _ _ => none)).val + (3 ^ (2 * s + 1)) ^ k *
      ((workPositionsEquivFin k s (fun _ => head)).val + (2 * s + 1) ^ k *
        ((optionEquivFin eState (some M.q₀)).val + (mState + 1) * 1))))
  rw [boundedSurfaceStartIndex, hpos, hcontents]
  ring

/-- Numeric fields of a bounded surface index, before unpacking the work tapes. -/
structure BoundedSurfaceDigits where
  /-- Read-only input head position. -/
  inputPos : ℕ
  /-- Optional state code. Zero denotes a halted state. -/
  state : ℕ
  /-- Packed positions of the work-tape heads. -/
  workPositions : ℕ
  /-- Packed ternary work-tape contents. -/
  workContents : ℕ
  /-- Optional top-symbol code. Zero denotes an empty stack. -/
  top : ℕ
  /-- Encoded output summary. -/
  output : ℕ

/-- Extract the numeric fields of a bounded surface index by repeated division and remainder. -/
@[expose] def boundedSurfaceDigits (mStack mState k s index : ℕ) : BoundedSurfaceDigits :=
  let stackPrefix := index / 3
  let contentsPrefix := stackPrefix / (mStack + 1)
  let contentsRadix := (3 ^ (2 * s + 1)) ^ k
  let positionsPrefix := contentsPrefix / contentsRadix
  let positionsRadix := (2 * s + 1) ^ k
  let statePrefix := positionsPrefix / positionsRadix
  ⟨statePrefix / (mState + 1), statePrefix % (mState + 1), positionsPrefix % positionsRadix,
    contentsPrefix % contentsRadix, stackPrefix % (mStack + 1), index % 3⟩

/-- Encode the fields separately using the same radices as the surface index. -/
def BoundedSurfaceCfg.digits {k mStack mState : ℕ} {StackSym State : Type*}
    {input : List Bool} {s : ℕ} (b : BoundedSurfaceCfg k StackSym State input s)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState) : BoundedSurfaceDigits :=
  ⟨b.inputPos.val, (optionEquivFin eState b.state).val,
    (workPositionsEquivFin k s b.workTapePos).val, (workContentsEquivFin k s b.workTapes).val,
    (optionEquivFin eStack b.topSym).val, (outputSummaryEquivFin b.outputSummary).val⟩

/-- The numeric input position reads exactly the bounded surface's input symbol. -/
theorem BoundedSurfaceCfg.digits_readInput {k mStack mState : ℕ} {StackSym State : Type*}
    {input : List Bool} {s : ℕ} (u : BoundedSurfaceCfg k StackSym State input s)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState) :
    Turing.inputAt input (u.digits eStack eState).inputPos = u.inputSymbol :=
  u.toSurface.inputSymbol_eq_inputAt.symm

/-- Decode the head position as an offset from the left boundary of the window. -/
@[expose] def BoundedSurfaceDigits.workHead (d : BoundedSurfaceDigits) (k s tape : ℕ) : ℕ :=
  Cslib.Radix.digit (2 * s + 1) d.workPositions (k - 1 - tape)

/-- Extract one packed work tape from the contents of all the work tapes. -/
@[expose] def boundedWorkTapeWord (k s tape contents : ℕ) : ℕ :=
  Cslib.Radix.digit (3 ^ (2 * s + 1)) contents (k - 1 - tape)

/-- Read the ternary symbol at a work head. The codes are 0 for blank, 1 for false, and 2 for
true. -/
@[expose] def BoundedSurfaceDigits.workSymbol (d : BoundedSurfaceDigits) (k s tape : ℕ) : ℕ :=
  let word := boundedWorkTapeWord k s tape d.workContents
  Cslib.Radix.digit 3 word (2 * s - d.workHead k s tape)

private theorem optionBoolEquivFin_val (value : Option Bool) :
    (optionBoolEquivFin value).val = symbolCode value := by
  rcases value with _ | (_ | _) <;> rfl

/-- Replace the symbol under the selected work head and return that tape's ternary word. -/
@[expose] def BoundedSurfaceDigits.writtenWorkTapeWord
    (d : BoundedSurfaceDigits) (k s tape value : ℕ) : ℕ :=
  Cslib.Radix.replaceDigit 3 (boundedWorkTapeWord k s tape d.workContents)
    (2 * s - d.workHead k s tape) value

/-- The numeric head query recovers the encoded head at the selected tape. -/
theorem BoundedSurfaceCfg.digits_workHead {k mStack mState : ℕ} {StackSym State : Type*}
    {input : List Bool} {s : ℕ} (b : BoundedSurfaceCfg k StackSym State input s)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState) (i : Fin k) :
    (b.digits eStack eState).workHead k s i.val = ((b.workTapePos i).val + s).toNat :=
  finFunEquivFin_digit (fun j => windowEquivFin s (b.workTapePos j)) i

private theorem BoundedSurfaceCfg.digits_workTapeWord {k mStack mState : ℕ} {StackSym State : Type*}
    {input : List Bool} {s : ℕ} (b : BoundedSurfaceCfg k StackSym State input s)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState) (i : Fin k) :
    boundedWorkTapeWord k s i.val (b.digits eStack eState).workContents =
      (workTapeEquivFin s (b.workTapes i)).val :=
  finFunEquivFin_digit (fun j => workTapeEquivFin s (b.workTapes j)) i

/-- The numeric symbol query gives the code of the symbol under the selected head. -/
theorem BoundedSurfaceCfg.digits_workSymbol {k mStack mState : ℕ} {StackSym State : Type*}
    {input : List Bool} {s : ℕ} (b : BoundedSurfaceCfg k StackSym State input s)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState) (i : Fin k) :
    (b.digits eStack eState).workSymbol k s i.val =
      symbolCode (b.workTapeSymbols i) := by
  let tapeCode (j : Fin k) := finFunEquivFin (2 * s + 1) 3
    (fun z => optionBoolEquivFin (b.workTapes j ((windowEquivFin s).symm z)))
  let head := windowEquivFin s (b.workTapePos i)
  change Cslib.Radix.digit 3
    (Cslib.Radix.digit (3 ^ (2 * s + 1)) (finFunEquivFin k _ tapeCode).val (k - 1 - i.val))
    (2 * s - (b.digits eStack eState).workHead k s i.val) = _
  rw [finFunEquivFin_digit, b.digits_workHead, show ((b.workTapePos i).val + s).toNat = head.val
    from rfl]
  have h : (2 * s + 1) - 1 - head.val = 2 * s - head.val := by omega
  rw [← h]
  unfold tapeCode
  rw [finFunEquivFin_digit]
  unfold head
  rw [Equiv.symm_apply_apply]
  exact optionBoolEquivFin_val _

private theorem BoundedSurfaceCfg.digits_writtenWorkTapeWord {k mStack mState : ℕ}
    {StackSym State : Type*} {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State input s)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (i : Fin k) (value : Option Bool) :
    (b.digits eStack eState).writtenWorkTapeWord k s i.val (symbolCode value) =
      (workTapeEquivFin s (Function.update (b.workTapes i) (b.workTapePos i) value)).val := by
  let newTape := Function.update (b.workTapes i) (b.workTapePos i) value
  let head := windowEquivFin s (b.workTapePos i)
  let encodeCells := optionBoolEquivFin ∘ b.workTapes i ∘ (windowEquivFin s).symm
  have hcells : optionBoolEquivFin ∘ newTape ∘ (windowEquivFin s).symm =
      Function.update encodeCells head (optionBoolEquivFin value) := by
    unfold newTape
    rw [← (windowEquivFin s).symm_apply_apply (b.workTapePos i),
      Function.update_comp_eq_of_injective _ (windowEquivFin s).symm.injective,
      Function.comp_update]
  rw [BoundedSurfaceDigits.writtenWorkTapeWord, b.digits_workTapeWord, b.digits_workHead]
  change Cslib.Radix.replaceDigit 3 (finFunEquivFin (2 * s + 1) 3 encodeCells).val
    (2 * s - head.val) (symbolCode value) =
    (finFunEquivFin (2 * s + 1) 3
      (optionBoolEquivFin ∘ newTape ∘ (windowEquivFin s).symm)).val
  rw [hcells, ← optionBoolEquivFin_val]
  have hidx : head.rev.val = 2 * s - head.val := by rw [Fin.val_rev]; omega
  have hrev : (fun j => Function.update encodeCells head (optionBoolEquivFin value) j.rev) =
      Function.update (fun j => encodeCells j.rev) head.rev (optionBoolEquivFin value) := by
    simpa only [Function.comp_def, Fin.rev_rev] using
      Function.update_comp_eq_of_injective encodeCells Fin.rev_injective head.rev
        (optionBoolEquivFin value)
  rw [← hidx]
  change Cslib.Radix.replaceDigit 3 (finFunctionFinEquiv (fun j => encodeCells j.rev)).val
    head.rev.val (optionBoolEquivFin value).val =
      (finFunctionFinEquiv
        (fun j => Function.update encodeCells head (optionBoolEquivFin value) j.rev)).val
  rw [hrev, Cslib.Radix.replaceDigit_finFunctionFinEquiv]

/-- Move a work head in the offset coordinates of its window. A move past the window fails. -/
@[expose] def boundedWorkHeadMove (s head : ℕ) : SignType → Option ℕ
  | .zero => some head
  | .neg => if head = 0 then none else some (head - 1)
  | .pos => if head < 2 * s then some (head + 1) else none

private theorem boundedWorkHeadMove_eq_some_iff {s : ℕ} (u v : Turing.window s) (step : SignType) :
    boundedWorkHeadMove s (u.val + s).toNat step = some (v.val + s).toNat ↔
      v.val = u.val + (step : ℤ) := by
  have hu := Finset.mem_Icc.mp u.property
  have hv := Finset.mem_Icc.mp v.property
  cases step <;>
    simp only [boundedWorkHeadMove, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
      SignType.pos_eq_one, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one] <;>
    (try split_ifs) <;> simp only [Option.some.injEq, false_iff] <;> omega

/-- Test the destination head and contents of a single work tape after a fixed action. -/
@[expose] def BoundedSurfaceDigits.matchesWorkTape (before after : BoundedSurfaceDigits)
    (k s tape : ℕ) (write : Option (Option Bool)) (step : SignType) : Bool :=
  let expected := match write with
    | none => boundedWorkTapeWord k s tape before.workContents
    | some value => before.writtenWorkTapeWord k s tape (symbolCode value)
  decide (boundedWorkHeadMove s (before.workHead k s tape) step =
    some (after.workHead k s tape)) &&
    decide (expected = boundedWorkTapeWord k s tape after.workContents)

/-- The numeric tape-action check agrees with the original work-tape fields. -/
theorem BoundedSurfaceCfg.digits_matchesWorkTape {k mStack mState : ℕ} {StackSym State : Type*}
    {input : List Bool} {s : ℕ} (b c : BoundedSurfaceCfg k StackSym State input s)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (i : Fin k) (write : Option (Option Bool)) (step : SignType) :
    (b.digits eStack eState).matchesWorkTape (c.digits eStack eState) k s i.val write step = true ↔
      (c.workTapePos i).val = (b.workTapePos i).val + (step : ℤ) ∧
        c.workTapes i = match write with
        | none => b.workTapes i
        | some value => Function.update (b.workTapes i) (b.workTapePos i) value := by
  simp only [BoundedSurfaceDigits.matchesWorkTape, Bool.and_eq_true, decide_eq_true_eq,
    digits_workHead, boundedWorkHeadMove_eq_some_iff]
  refine and_congr_right fun _ => ?_
  cases write with
  | none =>
    simp only [digits_workTapeWord, Fin.val_inj, Equiv.apply_eq_iff_eq, eq_comm]
  | some value =>
    simp only [digits_writtenWorkTapeWord, digits_workTapeWord, Fin.val_inj,
      Equiv.apply_eq_iff_eq, eq_comm]

/-- Test the work-tape part of a fixed action against the destination's numeric fields. -/
@[expose] def BoundedSurfaceDigits.matchesWorkTapes (before after : BoundedSurfaceDigits)
    (s : ℕ) {k : ℕ} (action : Fin k → Option (Option Bool) × SignType) : Bool :=
  (List.ofFn fun i => before.matchesWorkTape after k s i.val (action i).1 (action i).2).all id

/-- The test checks each head move and each tape write in the fixed action. -/
theorem BoundedSurfaceCfg.digits_matchesWorkTapes {k mStack mState : ℕ} {StackSym State : Type*}
    {input : List Bool} {s : ℕ} (b c : BoundedSurfaceCfg k StackSym State input s)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (action : Fin k → Option (Option Bool) × SignType) :
    (b.digits eStack eState).matchesWorkTapes (c.digits eStack eState) s action = true ↔
      ∀ i, (c.workTapePos i).val = (b.workTapePos i).val + ((action i).2 : ℤ) ∧
        c.workTapes i = match (action i).1 with
        | none => b.workTapes i
        | some value => Function.update (b.workTapes i) (b.workTapePos i) value := by
  simp only [BoundedSurfaceDigits.matchesWorkTapes, List.all_eq_true, List.mem_ofFn, id_eq,
    forall_exists_index, forall_apply_eq_imp_iff, digits_matchesWorkTape]

/-- Digit extraction agrees with the existing mixed-radix numbering. -/
theorem boundedSurfaceDigits_equivFin {k mStack mState : ℕ} {StackSym State : Type*}
    {input : List Bool} {s : ℕ} (b : BoundedSurfaceCfg k StackSym State input s)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState) :
    boundedSurfaceDigits mStack mState k s (boundedSurfaceEquivFin eStack eState input s b).val =
      b.digits eStack eState := by
  cases b
  simp +instances only [boundedSurfaceDigits, BoundedSurfaceCfg.digits, boundedSurfaceEquivFin,
    boundedSurfaceCard, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Equiv.refl_apply,
    Prod.map_apply, finProdFinEquiv_val_div, finProdFinEquiv_val_mod]

/-- Empty-stack acceptance is a test of three numeric fields. -/
@[expose] def BoundedSurfaceDigits.acceptsEmpty (d : BoundedSurfaceDigits) : Bool :=
  decide (d.state = 0) && decide (d.top = 0) && decide (d.output = 1)

/-- A surface's state code is zero exactly when the machine has halted. -/
theorem BoundedSurfaceCfg.digits_state_eq_zero {k mStack mState : ℕ} {StackSym State : Type*}
    {input : List Bool} {s : ℕ} (u : BoundedSurfaceCfg k StackSym State input s)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState) :
    (u.digits eStack eState).state = 0 ↔ u.state = none := by
  change (optionEquivFin eState u.state).val = (optionEquivFin eState none).val ↔ _
  simp only [Fin.val_inj, Equiv.apply_eq_iff_eq]

/-- Testing the state, stack and output fields agrees with bounded surface acceptance. -/
theorem BoundedSurfaceCfg.digits_acceptsEmpty {k mStack mState : ℕ} {StackSym State : Type*}
    {input : List Bool} {s : ℕ} (b : BoundedSurfaceCfg k StackSym State input s)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState) :
    (b.digits eStack eState).acceptsEmpty = true ↔ b.IsAcceptingEmpty := by
  rcases b with ⟨pos, state, contents, heads, top, output⟩
  cases state <;> cases top <;> cases output <;> simp [digits, BoundedSurfaceDigits.acceptsEmpty,
    IsAcceptingEmpty, IsAccepting, optionEquivFin, outputSummaryEquivFin]

/-- Testing the numeric fields of a valid index recognizes accepting empty-stack surfaces. -/
theorem boundedSurfaceDigits_acceptsEmpty_iff {k mStack mState : ℕ} {StackSym State : Type*}
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (input : List Bool) (s : ℕ) (index : Fin (boundedSurfaceCard mStack mState k input.length s)) :
    (boundedSurfaceDigits mStack mState k s index.val).acceptsEmpty = true ↔
      ((boundedSurfaceEquivFin eStack eState input s).symm index).IsAcceptingEmpty := by
  let layout := boundedSurfaceEquivFin (k := k) eStack eState input s
  let surface := layout.symm index
  have h : layout surface = index := layout.apply_symm_apply index
  change (boundedSurfaceDigits mStack mState k s index.val).acceptsEmpty = true ↔
    surface.IsAcceptingEmpty
  rw [← h, boundedSurfaceDigits_equivFin]
  exact surface.digits_acceptsEmpty eStack eState

noncomputable instance instFintypeBoundedSurfaceCfg {k : ℕ} {StackSym State : Type*}
    [Fintype StackSym] [Fintype State] {input : List Bool} {s : ℕ} :
    Fintype (BoundedSurfaceCfg k StackSym State input s) :=
  Fintype.ofEquiv _
    (boundedSurfaceEquivFin (Fintype.equivFin StackSym) (Fintype.equivFin State) input s).symm

theorem card_boundedSurfaceCfg {k : ℕ} {StackSym State : Type*}
    [Fintype StackSym] [Fintype State] (input : List Bool) (s : ℕ) :
    Fintype.card (BoundedSurfaceCfg k StackSym State input s) =
      boundedSurfaceCard (Fintype.card StackSym) (Fintype.card State) k input.length s :=
  (Fintype.card_congr
    (boundedSurfaceEquivFin (k := k) (Fintype.equivFin StackSym) (Fintype.equivFin State)
      input s)).trans (Fintype.card_fin _)

/-- The bounded surface-configuration count is always at least `n + 2` (from the input head). -/
theorem input_length_add_two_le_boundedSurfaceCard (mStack mState k n s : ℕ) :
    n + 2 ≤ boundedSurfaceCard mStack mState k n s := by
  have heq : boundedSurfaceCard mStack mState k n s =
      (n + 2) * ((mState + 1) * (2 * s + 1) ^ k * (3 ^ (2 * s + 1)) ^ k * (mStack + 1) * 3) := by
    unfold boundedSurfaceCard
    ring
  rw [heq]
  exact Nat.le_mul_of_pos_right _ (by positivity)

/-- The bounded surface-configuration cardinality is at most `surfaceCfgBound … (k * s)`. -/
theorem boundedSurfaceCard_le_surfaceCfgBound {StackSym State : Type*}
    [Fintype StackSym] [Fintype State] (k n s : ℕ) :
    boundedSurfaceCard (Fintype.card StackSym) (Fintype.card State) k n s ≤
      surfaceCfgBound StackSym State k n (k * s) := by
  have hpow : (2 * s + 1) ^ k ≤ (2 * (k * s) + 1) ^ k := by
    rcases k with _ | k'
    · simp
    · refine Nat.pow_le_pow_left ?_ _
      have := Nat.le_mul_of_pos_left s (by omega : 0 < k' + 1)
      omega
  calc boundedSurfaceCard (Fintype.card StackSym) (Fintype.card State) k n s
      = (n + 2) * (Fintype.card StackSym + 1) * 3 * (Fintype.card State + 1) *
          3 ^ (2 * (k * s) + k) * (2 * s + 1) ^ k := by
        unfold boundedSurfaceCard
        rw [← pow_mul]
        ring_nf
    _ ≤ (n + 2) * (Fintype.card StackSym + 1) * 3 * (Fintype.card State + 1) *
          3 ^ (2 * (k * s) + k) * (2 * (k * s) + 1) ^ k := Nat.mul_le_mul_left _ hpow
    _ = surfaceCfgBound StackSym State k n (k * s) := by
        unfold surfaceCfgBound Turing.storageBound
        rw [show Fintype.card Bool + 1 = 3 from rfl]
        ring

/-- **Polynomial bounded-surface cardinality in logarithmic space**: for `s(n) = c * (log₂ n + 1)`,
`boundedSurfaceCard` is polynomially bounded in `n`. -/
theorem boundedSurfaceCard_log_polynomiallyBounded (mStack mState k c : ℕ) :
    Cslib.PolynomiallyBounded fun n =>
      boundedSurfaceCard mStack mState k n (c * (Nat.log2 n + 1)) :=
  (surfaceCfgBound_log_polynomiallyBounded (StackSym := Fin mStack) (State := Fin mState)
    k c).mono_of_le fun n => by
    simpa only [Fintype.card_fin] using
      boundedSurfaceCard_le_surfaceCfgBound (StackSym := Fin mStack) (State := Fin mState) k n _

/-! ### Window-checked tape updates and decidable bounded surface transitions -/

section Transitions

variable {k : ℕ} {StackSym State : Type*} {input : List Bool} {s : ℕ}

/-- Apply a `Turing.Action` to a bounded surface configuration, returning `none` if any work-tape
head steps outside `Turing.window s`. -/
@[expose] def applyBoundedTapes? (act : Turing.Action k Bool State)
    (b : BoundedSurfaceCfg k StackSym State input s) (newTop : Option StackSym) :
    Option (BoundedSurfaceCfg k StackSym State input s) :=
  if h : ∀ i : Fin k, (b.workTapePos i).val + (act.workTapes i).2 ∈ Turing.window s then
    some
      { inputPos := moveInputPos b.inputPos act.inputTape
        state := act.state
        workTapes := fun i z =>
          if z = b.workTapePos i then
            match (act.workTapes i).1 with
            | none => b.workTapes i z
            | some sym => sym
          else b.workTapes i z
        workTapePos := fun i => ⟨(b.workTapePos i).val + (act.workTapes i).2, h i⟩
        topSym := newTop
        outputSummary := b.outputSummary.append act.output }
  else none

/-- The numeric work-tape test supplies the head and content obligations for a bounded action.
The remaining checks are just the scalar input, state, stack top and output fields. -/
private theorem applyBoundedTapes?_eq_some_iff_digits {mStack mState : ℕ}
    (act : Turing.Action k Bool State) (b c : BoundedSurfaceCfg k StackSym State input s)
    (newTop : Option StackSym) (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState) :
    applyBoundedTapes? act b newTop = some c ↔
      c.inputPos = moveInputPos b.inputPos act.inputTape ∧ c.state = act.state ∧
        c.topSym = newTop ∧ c.outputSummary = b.outputSummary.append act.output ∧
        (b.digits eStack eState).matchesWorkTapes (c.digits eStack eState) s act.workTapes =
          true := by
  have hwrite (i : Fin k) :
      (fun z => if z = b.workTapePos i then
        match (act.workTapes i).1 with
        | none => b.workTapes i z
        | some sym => sym
      else b.workTapes i z) =
      match (act.workTapes i).1 with
      | none => b.workTapes i
      | some sym => Function.update (b.workTapes i) (b.workTapePos i) sym := by
    funext z
    cases (act.workTapes i).1 <;> simp [Function.update]
  rw [b.digits_matchesWorkTapes]
  constructor
  · intro h
    unfold applyBoundedTapes? at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst c
    exact ⟨rfl, rfl, rfl, rfl, fun i => ⟨rfl, hwrite i⟩⟩
  · rintro ⟨hpos, hstate, htop, hout, htapes⟩
    have hwin (i : Fin k) : (b.workTapePos i).val + (act.workTapes i).2 ∈ Turing.window s :=
      (htapes i).1 ▸ (c.workTapePos i).property
    simp only [applyBoundedTapes?, dite_eq_left hwin, Option.some.injEq]
    refine BoundedSurfaceCfg.ext hpos.symm hstate.symm ?_ ?_ htop.symm hout.symm
    · funext i
      exact (hwrite i).trans (htapes i).2.symm
    · funext i
      exact Subtype.ext (htapes i).1.symm

/-- Check the control state, stack top and work symbols required by a fixed transition. -/
@[expose] def BoundedSurfaceDigits.matchesObservation {mStack mState : ℕ}
    (d : BoundedSurfaceDigits) (s : ℕ) (state : State) (top : Option StackSym)
    (work : Fin k → Option Bool) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) : Bool :=
  decide (d.state = (optionEquivFin eState (some state)).val) &&
    decide (d.top = (optionEquivFin eStack top).val) &&
    (List.ofFn fun i => decide (d.workSymbol k s i.val = symbolCode (work i))).all id

/-- The observation test compares exactly the source fields read by a transition. -/
theorem BoundedSurfaceCfg.digits_matchesObservation {mStack mState : ℕ}
    (b : BoundedSurfaceCfg k StackSym State input s) (state : State) (top : Option StackSym)
    (work : Fin k → Option Bool) (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState) :
    (b.digits eStack eState).matchesObservation s state top work eStack eState = true ↔
      b.state = some state ∧ b.topSym = top ∧ b.workTapeSymbols = work := by
  simp only [BoundedSurfaceDigits.matchesObservation, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc, List.all_eq_true, List.mem_ofFn, id_eq, forall_exists_index,
    forall_apply_eq_imp_iff, BoundedSurfaceCfg.digits_workSymbol,
    MultiTapeNTM.ConfigurationGraph.symbolCode_injective.eq_iff]
  simp only [BoundedSurfaceCfg.digits, Fin.val_inj, Equiv.apply_eq_iff_eq, funext_iff]

/-- Test a fixed tape action, including the destination's scalar fields and all work tapes. -/
@[expose] def BoundedSurfaceDigits.matchesTapeAction {mStack mState : ℕ}
    (before after : BoundedSurfaceDigits) (n s : ℕ)
    (act : Turing.Action k Bool State) (newTop : Option StackSym)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState) : Bool :=
  let inputPos := MultiTapeNTM.ConfigurationGraph.inputMove n before.inputPos act.inputTape
  let output := MultiTapeNTM.ConfigurationGraph.outputStep before.output act.output
  decide (after.inputPos = inputPos) &&
    decide (after.state = (optionEquivFin eState act.state).val) &&
    decide (after.top = (optionEquivFin eStack newTop).val) &&
    decide (after.output = output) &&
    before.matchesWorkTapes after s act.workTapes

/-- The complete numeric test is exact for the window-checked bounded tape action. -/
theorem BoundedSurfaceCfg.digits_matchesTapeAction {mStack mState : ℕ}
    (act : Turing.Action k Bool State) (b c : BoundedSurfaceCfg k StackSym State input s)
    (newTop : Option StackSym) (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState) :
    (b.digits eStack eState).matchesTapeAction (c.digits eStack eState) input.length s
      act newTop eStack eState = true ↔ applyBoundedTapes? act b newTop = some c := by
  have hout :
      MultiTapeNTM.ConfigurationGraph.outputStep (outputSummaryEquivFin b.outputSummary).val
        act.output = (outputSummaryEquivFin (b.outputSummary.append act.output)).val := by
    cases b.outputSummary <;> rcases act.output with _ | (_ | _) <;> rfl
  rw [applyBoundedTapes?_eq_some_iff_digits act b c newTop eStack eState]
  simp only [BoundedSurfaceDigits.matchesTapeAction, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc]
  simp only [BoundedSurfaceCfg.digits, MultiTapeNTM.ConfigurationGraph.inputMove_eq, hout,
    Fin.val_inj, Equiv.apply_eq_iff_eq]

private lemma toSurface_applyBoundedTapes_some (act : Turing.Action k Bool State)
    (b : BoundedSurfaceCfg k StackSym State input s) (newTop : Option StackSym)
    (hwin : ∀ i : Fin k, (b.workTapePos i).val + (act.workTapes i).2 ∈ Turing.window s) :
    ({ inputPos := moveInputPos b.inputPos act.inputTape
       state := act.state
       workTapes := fun i z =>
         if z = b.workTapePos i then
           match (act.workTapes i).1 with
           | none => b.workTapes i z
           | some sym => sym
         else b.workTapes i z
       workTapePos := fun i => ⟨(b.workTapePos i).val + (act.workTapes i).2, hwin i⟩
       topSym := newTop
       outputSummary := b.outputSummary.append act.output } :
        BoundedSurfaceCfg k StackSym State input s).toSurface =
      applySurfaceTapes act b.toSurface newTop := by
  refine SurfaceCfg.ext rfl (Turing.Storage.ext rfl (funext fun i => funext fun z => ?_) rfl)
    rfl rfl
  dsimp only [BoundedSurfaceCfg.toSurface, applySurfaceTapes]
  cases (act.workTapes i).1 with
  | none =>
    dsimp only
    split_ifs <;> rfl
  | some sym =>
    by_cases hz : z ∈ Turing.window s
    · by_cases heq : z = (b.workTapePos i).val <;>
        simp [hz, heq, Function.update, Subtype.ext_iff]
    · have hne : z ≠ (b.workTapePos i).val := fun h => hz (h ▸ (b.workTapePos i).property)
      simp [hz, hne, Function.update]

/-- Window-checked bounded application agrees identically with `applySurfaceTapes` on embedded
surface configurations. -/
theorem applyBoundedTapes?_eq_some_iff (act : Turing.Action k Bool State)
    (b c : BoundedSurfaceCfg k StackSym State input s) (newTop : Option StackSym) :
    applyBoundedTapes? act b newTop = some c ↔
      c.toSurface = applySurfaceTapes act b.toSurface newTop := by
  unfold applyBoundedTapes?
  split_ifs with hwin
  · simp only [Option.some.injEq]
    exact ⟨fun h => h ▸ toSurface_applyBoundedTapes_some act b newTop hwin,
      fun h => BoundedSurfaceCfg.toSurface_injective
        ((toSurface_applyBoundedTapes_some act b newTop hwin).trans h.symm)⟩
  · refine ⟨by simp, fun h => False.elim (hwin fun i => ?_)⟩
    exact (congrFun (congrArg (fun sc => sc.storage.workTapePos) h) i :
      (c.workTapePos i).val = (b.workTapePos i).val + (act.workTapes i).2) ▸
      (c.workTapePos i).property

/-- Bounded-space height-preserving surface transition (`StayStep` on embedded surfaces). -/
@[expose] def BoundedStayStep (M : AuxPDA k Bool StackSym State)
    (u v : BoundedSurfaceCfg k StackSym State input s) : Prop :=
  M.StayStep u.toSurface v.toSurface

/-- Bounded-space push transition (`PushStep` on embedded surfaces). -/
@[expose] def BoundedPushStep (M : AuxPDA k Bool StackSym State)
    (u : BoundedSurfaceCfg k StackSym State input s) (γ : StackSym)
    (v : BoundedSurfaceCfg k StackSym State input s) : Prop :=
  M.PushStep u.toSurface γ v.toSurface

/-- Bounded-space pop transition (`PopStep` on embedded surfaces). -/
@[expose] def BoundedPopStep (M : AuxPDA k Bool StackSym State)
    (u : BoundedSurfaceCfg k StackSym State input s) (γ : StackSym) (baseTop : Option StackSym)
    (v : BoundedSurfaceCfg k StackSym State input s) : Prop :=
  M.PopStep u.toSurface γ baseTop v.toSurface

/-- Bounded-space matched push-pop pair wrapping `(u', v')` into `(u, v)`. -/
@[expose] def BoundedPushPopStep (M : AuxPDA k Bool StackSym State)
    (u u' v' v : BoundedSurfaceCfg k StackSym State input s) : Prop :=
  ∃ γ : StackSym, M.BoundedPushStep u γ u' ∧ M.BoundedPopStep v' γ u.topSym v

end Transitions

/-! ### Computable finiteness of actions and decidability of bounded surface steps -/

section DecidableTransitions

variable {k : ℕ} {StackSym State : Type} {input : List Bool} {s : ℕ}

instance instFintypeStackOp [Fintype StackSym] : Fintype (StackOp StackSym) :=
  Fintype.ofEquiv (Unit ⊕ StackSym ⊕ Unit)
    { toFun
        | .inl () => .stay
        | .inr (.inl γ) => .push γ
        | .inr (.inr ()) => .pop
      invFun
        | .stay => .inl ()
        | .push γ => .inr (.inl γ)
        | .pop => .inr (.inr ())
      left_inv x := by rcases x with ⟨⟩ | γ | ⟨⟩ <;> rfl
      right_inv x := by cases x <;> rfl }

instance instFintypeTuringAction [Fintype State] :
    Fintype (Turing.Action k Bool State) :=
  Fintype.ofEquiv _
    (Turing.MultiTapeNTM.ConfigurationGraph.actionEquiv (k := k) (State := State)).symm

instance instFintypeAuxPDAAction [Fintype StackSym] [Fintype State] :
    Fintype (AuxPDA.Action k Bool StackSym State) :=
  Fintype.ofEquiv (Turing.Action k Bool State × StackOp StackSym)
    { toFun
        | (t, op) => ⟨t, op⟩
      invFun a := (a.tape, a.stackOp)
      left_inv
        | (_, _) => rfl
      right_inv a := by cases a; rfl }

instance instDecidableEqTuringAction [DecidableEq State] :
    DecidableEq (Turing.Action k Bool State) :=
  letI : DecidableEq (Fin k → Option (Option Bool) × SignType) := inferInstance
  Equiv.decidableEq (Turing.MultiTapeNTM.ConfigurationGraph.actionEquiv (k := k) (State := State))

instance instDecidableEqAuxPDAAction [DecidableEq StackSym] [DecidableEq State] :
    DecidableEq (AuxPDA.Action k Bool StackSym State) := fun a b =>
  decidable_of_iff (a.tape = b.tape ∧ a.stackOp = b.stackOp)
    ⟨fun ⟨h1, h2⟩ => by cases a; cases b; cases h1; cases h2; rfl,
     fun h => by subst h; exact ⟨rfl, rfl⟩⟩

/-- `withEmptyStackHalt.Tr` is decidable whenever `M.Tr` is decidable over finite `StackSym` and
`State`. -/
instance instDecidableWithEmptyStackHaltTr [Fintype StackSym] [Fintype State]
    [DecidableEq StackSym] [DecidableEq State]
    {M : AuxPDA k Bool StackSym State}
    [∀ q inp work top act, Decidable (M.Tr q inp work top act)]
    (q : Option State) (inp : Option Bool) (work : Fin k → Option Bool)
    (top : Option StackSym) (act : AuxPDA.Action k Bool StackSym (Option State)) :
    Decidable (M.withEmptyStackHalt.Tr q inp work top act) := by
  cases q with
  | some q' =>
    dsimp only [withEmptyStackHalt]
    exact Fintype.decidableExistsFintype
  | none =>
    dsimp only [withEmptyStackHalt]
    infer_instance

lemma boundedStayStep_iff {M : AuxPDA k Bool StackSym State}
    {u v : BoundedSurfaceCfg k StackSym State input s} :
    M.BoundedStayStep u v ↔
      (u.state = none ∧ v = u) ∨
        ∃ q act, u.state = some q ∧
          M.Tr q u.inputSymbol u.workTapeSymbols u.topSym act ∧
          act.stackOp = .stay ∧
          applyBoundedTapes? act.tape u u.topSym = some v := by
  simp only [BoundedStayStep, StayStep, BoundedSurfaceCfg.toSurface_injective.eq_iff,
    ← u.workTapeSymbols_eq_toSurface, ← applyBoundedTapes?_eq_some_iff]
  rfl

lemma boundedPushStep_iff {M : AuxPDA k Bool StackSym State}
    {u v : BoundedSurfaceCfg k StackSym State input s} {γ : StackSym} :
    M.BoundedPushStep u γ v ↔
      ∃ q act, u.state = some q ∧
        M.Tr q u.inputSymbol u.workTapeSymbols u.topSym act ∧
        act.stackOp = .push γ ∧
        applyBoundedTapes? act.tape u (some γ) = some v := by
  simp only [BoundedPushStep, PushStep, ← u.workTapeSymbols_eq_toSurface,
    ← applyBoundedTapes?_eq_some_iff]
  rfl

lemma boundedPopStep_iff {M : AuxPDA k Bool StackSym State}
    {u v : BoundedSurfaceCfg k StackSym State input s} {γ : StackSym} {baseTop : Option StackSym} :
    M.BoundedPopStep u γ baseTop v ↔
      u.topSym = some γ ∧
        ∃ q act, u.state = some q ∧
          M.Tr q u.inputSymbol u.workTapeSymbols (some γ) act ∧
          act.stackOp = .pop ∧
          applyBoundedTapes? act.tape u baseTop = some v := by
  simp only [BoundedPopStep, PopStep, ← u.workTapeSymbols_eq_toSurface,
    ← applyBoundedTapes?_eq_some_iff]
  rfl

instance instDecidableBoundedStayStep [Fintype StackSym] [Fintype State]
    [DecidableEq StackSym] [DecidableEq State]
    {M : AuxPDA k Bool StackSym State}
    [∀ q inp work top act, Decidable (M.Tr q inp work top act)]
    (u v : BoundedSurfaceCfg k StackSym State input s) :
    Decidable (M.BoundedStayStep u v) :=
  decidable_of_iff' _ boundedStayStep_iff

instance instDecidableBoundedPushStep [Fintype StackSym] [Fintype State]
    [DecidableEq StackSym] [DecidableEq State]
    {M : AuxPDA k Bool StackSym State}
    [∀ q inp work top act, Decidable (M.Tr q inp work top act)]
    (u : BoundedSurfaceCfg k StackSym State input s) (γ : StackSym)
    (v : BoundedSurfaceCfg k StackSym State input s) :
    Decidable (M.BoundedPushStep u γ v) :=
  decidable_of_iff' _ boundedPushStep_iff

instance instDecidableBoundedPopStep [Fintype StackSym] [Fintype State]
    [DecidableEq StackSym] [DecidableEq State]
    {M : AuxPDA k Bool StackSym State}
    [∀ q inp work top act, Decidable (M.Tr q inp work top act)]
    (u : BoundedSurfaceCfg k StackSym State input s) (γ : StackSym) (baseTop : Option StackSym)
    (v : BoundedSurfaceCfg k StackSym State input s) :
    Decidable (M.BoundedPopStep u γ baseTop v) :=
  decidable_of_iff' _ boundedPopStep_iff

instance instDecidableBoundedPushPopStep [Fintype StackSym] [Fintype State]
    [DecidableEq StackSym] [DecidableEq State]
    {M : AuxPDA k Bool StackSym State}
    [∀ q inp work top act, Decidable (M.Tr q inp work top act)]
    (u u' v' v : BoundedSurfaceCfg k StackSym State input s) :
    Decidable (M.BoundedPushPopStep u u' v' v) :=
  Fintype.decidableExistsFintype

end DecidableTransitions

end Turing.AuxPDA
