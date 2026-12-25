/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Tableau.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Tactic.Space

/-!
# The gates of the uniform tableau within linear work space

The gate with number `g` of the tableau of a multi-tape machine for `T` steps on inputs of length
`n` (`Cslib.Circuits.Boolean.Tableau.gateCode`) is computable within work space linear in
the binary lengths of `n`, `T` and `g` (`Cslib.Circuits.Boolean.Tableau.gateCode_inSpace`): its
position is found by divisions with remainder, its operation and its references by tables of
constant size, and its wires by additions and multiplications. This is the uniformity of the
tableau, used to write the circuit down in logarithmic space.

## Main results

* `Cslib.Circuits.Boolean.Tableau.gateCode_inSpace`: the gate with a given number, within a budget
  covering the binary lengths of `n`, `T` and `g`.

## References

* [R. E. Ladner, *The circuit value problem is log space complete for P*][Ladner1975]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.7][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.Tableau

open Turing MultiTapeTM ComputableInSpaceWithOutput

/-! ### The layout in normal form -/

section Layout

variable {k : ℕ} {State : Type} [Fintype State]

/-- The region of a position: the scan, the global gates, the global features, the column
features. -/
private def Loc.region : Loc k State → Fin 4
  | .scan _ => 0
  | .glob _ => 1
  | .gf .. => 2
  | .col .. => 3

/-- The number of gates of a column in the region of a position, `0` for the global regions. -/
private def Loc.mult : Loc k State → ℕ
  | .scan _ => scanWidth k
  | .col .. => colWidth k
  | _ => 0

/-- The position of a gate within its column or its region. -/
private noncomputable def Loc.lidx : Loc k State → ℕ
  | .scan l => l.idx
  | .glob l => l.idx
  | .gf f b j => gadgetIdx f.idx b j
  | .col f b j => gadgetIdx f.idx b j

variable (k State) in
/-- The start of a region within a block. -/
private def regionStart (T : ℕ) (i : Fin 4) : ℕ :=
  if i = 0 then 0 else if i = 1 then globStart k T else if i = 2 then gfStart k State T
  else colStart k State T

private theorem Loc.offset_eq (T c : ℕ) (l : Loc k State) :
    l.offset T c = regionStart k State T l.region + c * l.mult + l.lidx := by
  rcases l with l | l | ⟨f, b, j⟩ | ⟨f, b, j⟩ <;>
    simp [Loc.offset, Loc.region, Loc.mult, Loc.lidx, regionStart]

/-- The kind of a reference: the constants, the input bit, a position. -/
private def Ref.kind : Ref k State → Fin 4
  | .fls => 0
  | .tru => 1
  | .inp => 2
  | .node .. => 3

/-- Whether a reference reads the previous block. -/
private def Ref.prevOf : Ref k State → Bool
  | .node p _ _ _ => p
  | _ => false

/-- The position read by a reference. -/
private def Ref.locOf : Ref k State → Loc k State
  | .node _ l _ _ => l
  | _ => .scan .nx

/-- The column selection of a reference. -/
private def Ref.csOf : Ref k State → ColSel
  | .node _ _ cs _ => cs
  | _ => .same

/-- The guard of a reference. -/
private def Ref.guardOf : Ref k State → Guard
  | .node _ _ _ g => g
  | _ => .always

/-- A guard from the comparisons `1 ≤ c`, `c + 1 < 2 T + 1`, `c ≤ n`, `c = 0`, `c = n + 1` and
`c ≤ n + 1` of the column. -/
private def Guard.ofTests : Guard × Bool × Bool × Bool × Bool × Bool × Bool → Bool
  | (.always, _) => true
  | (.pos, b₁, _) => b₁
  | (.ltLast, _, b₂, _) => b₂
  | (.inRange, b₁, _, b₃, _) => b₁ && b₃
  | (.outRange, b₁, _, b₃, _) => !(b₁ && b₃)
  | (.isZero, _, _, _, b₄, _) => b₄
  | (.isEnd, _, _, _, _, b₅, _) => b₅
  | (.leEnd, b₁, _, _, _, _, b₆) => b₁ && b₆

private theorem Guard.test_eq (g : Guard) (n T c : ℕ) :
    g.test n T c = Guard.ofTests (g, decide (0 < c), decide (c + 1 < 2 * T + 1),
      decide (c < n + 1), decide (c = 0), decide (c = n + 1), decide (c < n + 2)) := by
  rcases g <;> simp [Guard.test, Guard.ofTests, numCols, Nat.lt_succ_iff, Nat.one_le_iff_ne_zero,
    Nat.pos_iff_ne_zero]

private theorem ColSel.apply_eq (cs : ColSel) (T c : ℕ) :
    cs.apply T c = if cs = .same then c else if cs = .prev then c - 1 else if cs = .next then c + 1
      else 2 * T := by
  rcases cs <;> rfl

/-- The wire of a reference, in normal form. -/
private theorem Ref.resolve_eq (r : Ref k State) (n T t c : ℕ) :
    r.resolve n T t c =
      if r.kind = 0 then n else if r.kind = 1 then n + 1
      else if r.kind = 2 then (if decide (0 < c) && decide (c < n + 1) then c - 1 else n)
      else if Guard.ofTests (r.guardOf, decide (0 < c), decide (c + 1 < 2 * T + 1),
          decide (c < n + 1), decide (c = 0), decide (c = n + 1), decide (c < n + 2)) then
        n + 2 + (if r.prevOf then t - 1 else t) * blockSize k State T +
          (regionStart k State T r.locOf.region + r.csOf.apply T c * r.locOf.mult + r.locOf.lidx)
      else n := by
  rcases r with _ | _ | _ | ⟨p, l, cs, g⟩
  · rfl
  · rfl
  · simp only [Ref.resolve, Ref.kind]
    by_cases h : 1 ≤ c ∧ c ≤ n
    · simp [h, Nat.one_le_iff_ne_zero.mp h.1, Nat.pos_iff_ne_zero]
    · have : ¬(0 < c ∧ c < n + 1) := by omega
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, h, Bool.and_eq_true, decide_eq_true_eq,
        this]
  · simp only [Ref.resolve, Ref.kind, Ref.guardOf, Ref.prevOf, Ref.locOf, Ref.csOf, wire,
      Loc.offset_eq, ← Guard.test_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    cases p <;> rfl

end Layout

/-! ### The gates within a budget -/

section Budget

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
  (tm : MultiTapeTM k Bool State)
variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

section Layout

variable {T : α → ℕ} (hT : ComputableInSpaceWithOutput T encIn encNat Bs)
include hT

omit [DecidableEq State] in
@[local fun_prop]
private theorem numCols_inSpace :
    ComputableInSpaceWithOutput (fun x => numCols (T x)) encIn encNat Bs :=
  budget_natAdd (budget_natMul (budget_const 2) hT) (budget_const 1)

omit [DecidableEq State] in
@[local fun_prop]
private theorem globStart_inSpace :
    ComputableInSpaceWithOutput (fun x => globStart k (T x)) encIn encNat Bs :=
  budget_natMul (numCols_inSpace hT) (budget_const (scanWidth k))

omit [DecidableEq State] in
/-- Computing `gfStart k State (T x)` within space budget `Bs`. -/
@[local fun_prop]
theorem gfStart_inSpace :
    ComputableInSpaceWithOutput (fun x => gfStart k State (T x)) encIn encNat Bs :=
  budget_natAdd (globStart_inSpace (k := k) hT) (budget_const _)

omit [DecidableEq State] in
@[local fun_prop]
private theorem colStart_inSpace :
    ComputableInSpaceWithOutput (fun x => colStart k State (T x)) encIn encNat Bs :=
  budget_natAdd (gfStart_inSpace (k := k) (State := State) hT) (budget_const _)

omit [DecidableEq State] in
/-- Computing `blockSize k State (T x)` within space budget `Bs`. -/
@[local fun_prop]
theorem blockSize_inSpace :
    ComputableInSpaceWithOutput (fun x => blockSize k State (T x)) encIn encNat Bs := by
  space [blockSize]

omit [DecidableEq State] in
/-- Computing the output wire `outWire k State (n x) (T x)` within space budget `Bs`. -/
theorem outWire_inSpace {n : α → ℕ} (hn : ComputableInSpaceWithOutput n encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => outWire k State (n x) (T x)) encIn encNat Bs := by
  space [outWire, wire, Loc.offset]

/-- Explicit finite enumeration of `ColSel`. -/
instance : FinEnum ColSel :=
  FinEnum.ofList [.same, .prev, .next, .last] fun x => by cases x <;> decide

/-- Explicit finite enumeration of `Guard`. -/
instance : FinEnum Guard :=
  FinEnum.ofList [.always, .pos, .ltLast, .inRange, .outRange, .isZero, .isEnd, .leEnd]
    fun x => by cases x <;> decide

omit [DecidableEq State] in
private theorem regionStart_inSpace {i : α → Fin 4}
    (hi : ComputableInSpaceWithOutput i encIn (encFinEnum (Fin 4)) Bs) :
    ComputableInSpaceWithOutput (fun x => regionStart k State (T x) (i x)) encIn encNat Bs := by
  space [regionStart]

end Layout

attribute [local fun_prop] regionStart_inSpace blockSize_inSpace

section Resolve

variable {n T t c : α → ℕ} (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
  (hT : ComputableInSpaceWithOutput T encIn encNat Bs)
  (ht : ComputableInSpaceWithOutput t encIn encNat Bs)
  (hc : ComputableInSpaceWithOutput c encIn encNat Bs)
include hn hT ht hc

omit [DecidableEq State] in
/-- **The wire of a reference**, within a budget. -/
private theorem resolve_inSpace {r : α → Ref k State}
    (hr : ComputableInSpaceWithOutput r encIn (encFinite (Ref k State)) Bs) :
    ComputableInSpaceWithOutput (fun x => (r x).resolve (n x) (T x) (t x) (c x)) encIn encNat Bs :=
      by
  have hk := budget_finite (encC := encFinEnum (Fin 4)) Ref.kind hr
  have hg := budget_finite (encC := encFinEnum Guard) Ref.guardOf hr
  have hl := budget_finite (encC := encFinite (Loc k State)) Ref.locOf hr
  have hcs := budget_finite (encC := encFinEnum ColSel) Ref.csOf hr
  simp only [Ref.resolve_eq, ColSel.apply_eq]
  space

end Resolve

attribute [local fun_prop] resolve_inSpace

/-- Whether an operation is a constant. -/
private def opIsConst : Op → Bool
  | .const _ => true
  | _ => false

private theorem argsOf_eq (op : Op) (a b : ℕ) :
    argsOf op a b = if opIsConst op then [] else if decide (op = .not) then [a] else [a, b] := by
  cases op <;> rfl

/-- The initial value of a column feature from the comparisons `c = 1` and `c = T`. -/
private def colInitOf : ColFeat k × Bool × Bool → Bool
  | (.inPos, b₁, _) => b₁
  | (.head _, _, bT) => bT
  | (.cell _ s, _, _) => decide (s = none)

/-- The initial constant of a position from the comparisons `c = 1` and `c = T`. -/
private def initBitOf : Loc k State × Bool × Bool → Bool
  | (.gf f true j, _, _) => decide (j = 7) && gfInit tm f
  | (.col f true j, b₁, bT) => decide (j = 7) && colInitOf (f, b₁, bT)
  | _ => false

private theorem initBit_eq (T c : ℕ) (l : Loc k State) :
    initBit tm T c l = initBitOf tm (l, decide (c = 1), decide (c = T)) := by
  rcases l with l | l | ⟨f, (_ | _), j⟩ | ⟨f, (_ | _), j⟩ <;> try rfl
  rcases f with _ | i | ⟨i, s⟩ <;> rfl

section Gate

variable {n T t c : α → ℕ} (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
  (hT : ComputableInSpaceWithOutput T encIn encNat Bs)
include hn hT

/-- **The gate at a position**, within a budget. -/
private theorem gateAt_inSpace (ht : ComputableInSpaceWithOutput t encIn encNat Bs)
    (hc : ComputableInSpaceWithOutput c encIn encNat Bs) {l : α → Loc k State}
    (hl : ComputableInSpaceWithOutput l encIn (encFinite (Loc k State)) Bs) :
    ComputableInSpaceWithOutput (fun x => gateAt tm (n x) (T x) (t x) (c x) (l x)) encIn encGate
      Bs := by
  simp only [gateAt, initBit_eq, argsOf_eq]
  space

/-- **The gate with a given number**, within a budget covering `n`, `T` and the number. -/
theorem gateCode_inSpace {g : α → ℕ} (hg : ComputableInSpaceWithOutput g encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => gateCode tm (n x) (T x) (g x)) encIn encGate Bs := by
  let r (x : α) := (g x - 2) % blockSize k State (T x)
  have hgs := globStart_inSpace (k := k) hT
  have hgf := gfStart_inSpace (k := k) (State := State) hT
  have hcs := colStart_inSpace (k := k) (State := State) hT
  have hr : ComputableInSpaceWithOutput r encIn encNat Bs := by space
  have hr₁ := budget_natLt hr hgs
  have hr₂ := budget_natLt hr hgf
  have hr₃ := budget_natLt hr hcs
  have hcol : ComputableInSpaceWithOutput
      (fun x => (posOf (k := k) (State := State) (T x) (r x)).1) encIn encNat Bs := by
    simp only [posOf_fst]
    space
  have hlS := budget_finite (encC := encFinite (Loc k State))
    (Loc.scanOfFin (k := k) (State := State)) (budget_finMod scanWidth_pos hr)
  have hlG := budget_finite (encC := encFinite (Loc k State))
    (Loc.globOfFin (k := k) (State := State)) (budget_finMod globWidth_pos (budget_natSub hr hgs))
  have hlF := budget_finite (encC := encFinite (Loc k State))
    (Loc.gfOfFin (k := k) (State := State)) (budget_finMod gfWidth_pos (budget_natSub hr hgf))
  have hlC := budget_finite (encC := encFinite (Loc k State))
    (Loc.colOfFin (k := k) (State := State)) (budget_finMod colWidth_pos (budget_natSub hr hcs))
  have hloc : ComputableInSpaceWithOutput
      (fun x => (posOf (k := k) (State := State) (T x) (r x)).2)
      encIn (encFinite (Loc k State)) Bs :=
    (budget_ite hr₁ hlS (budget_ite hr₂ hlG (budget_ite hr₃ hlF hlC))).of_enc_eq fun x =>
      congrArg (encFinite (Loc k State)) (by simp only [posOf_snd, decide_eq_true_eq])
  have hgate := gateAt_inSpace tm hn hT (by space : ComputableInSpaceWithOutput
    (fun x => (g x - 2) / blockSize k State (T x)) encIn encNat Bs) hcol hloc
  have hone := budget_finite (encC := encOp) (fun b : Bool => Op.const b)
    (by space : ComputableInSpaceWithOutput (fun x => decide (g x = 1)) encIn encBool Bs)
  refine (budget_ite (c := fun x => decide (g x < 2)) (by space)
    (budget_prod hone (budget_const (encB := encList encNat) [])) hgate).of_enc_eq fun x => ?_
  congr 1
  by_cases hlt : g x < 2 <;> simp [r, gateCode, hlt]

end Gate

end Budget

end Cslib.Circuits.Boolean.Tableau
