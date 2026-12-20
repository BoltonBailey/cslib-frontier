/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.Basis.Connectives
public import CslibFrontier.Logics.Propositional.Semantics
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# 1-Hole Basis Formula Contexts and Spira–Reckhow Decomposition Primitives

This module defines 1-hole contexts over an arbitrary finite connective basis
(`Cslib.Logic.PL.Frege.CtxFrame`, `plugFrame`, `frameSize`, `plugCtx`, `ctxSize`, `evalFrame`,
`evalCtx`), heavy-child path extraction (`heavySplit`), weighted context midpoint splitting
(`midSplitIdx`), and single-step `Proposition` combinators (`propMux`, `applyStdConn`,
`stdTrMaxDepth`) used by the Spira–Reckhow balanced translation in `Frege.Basis`.

## Main definitions

* `Cslib.Logic.PL.Frege.CtxFrame`, `Cslib.Logic.PL.Frege.plugCtx`, `Cslib.Logic.PL.Frege.ctxSize`:
  1-hole formula contexts over a basis.
* `Cslib.Logic.PL.Frege.heavySplit`, `Cslib.Logic.PL.Frege.midSplitIdx`: heavy-child path
  extraction and weighted context midpoint index.
* `Cslib.Logic.PL.Frege.propMux`, `Cslib.Logic.PL.Frege.applyStdConn`,
  `Cslib.Logic.PL.Frege.stdTrMaxDepth`: multiplexer and single-step `Proposition` translation
  combinators.
-/

public section

namespace Cslib.Logic.PL.Frege

open Finset

/-! ### 1. 1-Hole Contexts -/

/-- A single-step 1-hole context frame over `B`: a connective `conn`, a designated hole slot
`hole : Fin (B.arity conn)`, and sibling formulas `args` (where `args hole` is unused). -/
structure CtxFrame (B : ConnectiveBasis) (V : Type*) where
  /-- The connective at this frame. -/
  conn : B.Conn
  /-- The argument slot occupied by the hole. -/
  hole : Fin (B.arity conn)
  /-- Sibling subformulas (only slots `i ≠ hole` are used). -/
  args : Fin (B.arity conn) → BasisFormula B V

/-- Plug a formula `ψ` into a single context frame `F`. -/
@[expose] def plugFrame {B : ConnectiveBasis} {V : Type*} (F : CtxFrame B V)
    (ψ : BasisFormula B V) : BasisFormula B V :=
  .app F.conn (Function.update F.args F.hole ψ)

/-- Size contribution of a single context frame `F`: `1` for the connective plus the sizes of all
non-hole sibling subformulas. -/
@[expose] def frameSize {B : ConnectiveBasis} {V : Type*} (F : CtxFrame B V) : ℕ :=
  1 + ∑ i : Fin (B.arity F.conn), if i = F.hole then 0 else (F.args i).size

theorem frameSize_pos {B : ConnectiveBasis} {V : Type*} (F : CtxFrame B V) : 1 ≤ frameSize F := by
  simp [frameSize]

theorem size_plugFrame {B : ConnectiveBasis} {V : Type*} (F : CtxFrame B V)
    (ψ : BasisFormula B V) : (plugFrame F ψ).size = frameSize F + ψ.size := by
  have hsum : (∑ i : Fin (B.arity F.conn), (Function.update F.args F.hole ψ i).size) =
      ψ.size + ∑ i : Fin (B.arity F.conn), if i = F.hole then 0 else (F.args i).size := by
    rw [show (fun i => (Function.update F.args F.hole ψ i).size) =
          Function.update (fun i => (F.args i).size) F.hole ψ.size from
        Function.comp_update BasisFormula.size F.args F.hole ψ,
      Finset.sum_update_of_mem (Finset.mem_univ F.hole), Finset.sum_ite, Finset.sum_const_zero,
      zero_add]
    congr 2
    ext i
    simp
  simp only [plugFrame, BasisFormula.size_app, frameSize, hsum]
  omega

theorem size_sibling_lt_frameSize {B : ConnectiveBasis} {V : Type*} (F : CtxFrame B V)
    {i : Fin (B.arity F.conn)} (hi : i ≠ F.hole) : (F.args i).size < frameSize F := by
  have hle : (if i = F.hole then 0 else (F.args i).size) ≤
      ∑ j : Fin (B.arity F.conn), if j = F.hole then 0 else (F.args j).size :=
    Finset.single_le_sum (f := fun j => if j = F.hole then 0 else (F.args j).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [hi, ↓reduceIte] at hle
  rw [frameSize]
  omega

/-- Plug a formula `ψ` into a 1-hole context chain `C : List (CtxFrame B V)` (head is outermost). -/
@[expose] def plugCtx {B : ConnectiveBasis} {V : Type*} :
    List (CtxFrame B V) → BasisFormula B V → BasisFormula B V
  | [], ψ => ψ
  | F :: C, ψ => plugFrame F (plugCtx C ψ)

/-- Total size of a 1-hole context chain `C`. -/
@[expose] def ctxSize {B : ConnectiveBasis} {V : Type*} (C : List (CtxFrame B V)) : ℕ :=
  (C.map frameSize).sum

@[simp] theorem plugCtx_nil {B : ConnectiveBasis} {V : Type*} (ψ : BasisFormula B V) :
    plugCtx [] ψ = ψ := rfl

@[simp] theorem plugCtx_cons {B : ConnectiveBasis} {V : Type*} (F : CtxFrame B V)
    (C : List (CtxFrame B V)) (ψ : BasisFormula B V) :
    plugCtx (F :: C) ψ = plugFrame F (plugCtx C ψ) := rfl

@[simp] theorem plugCtx_append {B : ConnectiveBasis} {V : Type*} (C₁ C₂ : List (CtxFrame B V))
    (ψ : BasisFormula B V) : plugCtx (C₁ ++ C₂) ψ = plugCtx C₁ (plugCtx C₂ ψ) := by
  induction C₁ with
  | nil => rfl
  | cons F C₁ ih => simp [ih]

@[simp] theorem ctxSize_nil {B : ConnectiveBasis} {V : Type*} :
    ctxSize ([] : List (CtxFrame B V)) = 0 := rfl

@[simp] theorem ctxSize_cons {B : ConnectiveBasis} {V : Type*} (F : CtxFrame B V)
    (C : List (CtxFrame B V)) : ctxSize (F :: C) = frameSize F + ctxSize C := rfl

@[simp] theorem ctxSize_append {B : ConnectiveBasis} {V : Type*} (C₁ C₂ : List (CtxFrame B V)) :
    ctxSize (C₁ ++ C₂) = ctxSize C₁ + ctxSize C₂ := by
  simp [ctxSize, List.map_append, List.sum_append]

theorem length_le_ctxSize {B : ConnectiveBasis} {V : Type*} (C : List (CtxFrame B V)) :
    C.length ≤ ctxSize C := by
  induction C with
  | nil => simp
  | cons F C ih =>
    have := frameSize_pos F
    simp only [List.length_cons, ctxSize_cons]
    omega

theorem size_plugCtx {B : ConnectiveBasis} {V : Type*} (C : List (CtxFrame B V))
    (ψ : BasisFormula B V) : (plugCtx C ψ).size = ctxSize C + ψ.size := by
  induction C with
  | nil => simp
  | cons F C ih =>
    simp only [plugCtx_cons, size_plugFrame, ctxSize_cons, ih]
    omega

/-- Evaluate a single context frame with Boolean value `b` in its hole. -/
@[expose] def evalFrame {B : ConnectiveBasis} {V : Type*} (σ : V → Bool) (F : CtxFrame B V)
    (b : Bool) : Bool :=
  B.evalConn F.conn (Function.update (fun i => (F.args i).eval σ) F.hole b)

theorem eval_plugFrame {B : ConnectiveBasis} {V : Type*} (σ : V → Bool) (F : CtxFrame B V)
    (ψ : BasisFormula B V) :
    (plugFrame F ψ).eval σ = evalFrame σ F (ψ.eval σ) :=
  congrArg (B.evalConn F.conn) (Function.comp_update (BasisFormula.eval σ) F.args F.hole ψ)

/-- Evaluate a 1-hole context chain `C` with Boolean value `b` in its hole. -/
@[expose] def evalCtx {B : ConnectiveBasis} {V : Type*} (σ : V → Bool) :
    List (CtxFrame B V) → Bool → Bool
  | [], b => b
  | F :: C, b => evalFrame σ F (evalCtx σ C b)

@[simp] theorem evalCtx_nil {B : ConnectiveBasis} {V : Type*} (σ : V → Bool) (b : Bool) :
    evalCtx σ ([] : List (CtxFrame B V)) b = b := rfl

@[simp] theorem evalCtx_cons {B : ConnectiveBasis} {V : Type*} (σ : V → Bool) (F : CtxFrame B V)
    (C : List (CtxFrame B V)) (b : Bool) :
    evalCtx σ (F :: C) b = evalFrame σ F (evalCtx σ C b) := rfl

theorem evalCtx_append {B : ConnectiveBasis} {V : Type*} (σ : V → Bool)
    (C₁ C₂ : List (CtxFrame B V)) (b : Bool) :
    evalCtx σ (C₁ ++ C₂) b = evalCtx σ C₁ (evalCtx σ C₂ b) := by
  induction C₁ with
  | nil => rfl
  | cons F C₁ ih => simp [ih]

theorem eval_plugCtx {B : ConnectiveBasis} {V : Type*} (σ : V → Bool) (C : List (CtxFrame B V))
    (ψ : BasisFormula B V) : (plugCtx C ψ).eval σ = evalCtx σ C (ψ.eval σ) := by
  induction C with
  | nil => rfl
  | cons F C ih => rw [plugCtx_cons, eval_plugFrame, ih, evalCtx_cons]

/-! ### 2. Heavy-child decomposition and weighted context midpoint -/

/-- Find a child of `args` whose size exceeds `bound / 2` (i.e. `2 * (args i).size > bound`). -/
private def findHeavyChild {B : ConnectiveBasis} {V : Type*} (bound : ℕ) (c : B.Conn)
    (args : Fin (B.arity c) → BasisFormula B V) : Option (Fin (B.arity c)) :=
  (List.finRange (B.arity c)).find? fun i => decide (bound < 2 * (args i).size)

private theorem findHeavyChild_some {B : ConnectiveBasis} {V : Type*} {bound : ℕ} {c : B.Conn}
    {args : Fin (B.arity c) → BasisFormula B V} {i : Fin (B.arity c)}
    (h : findHeavyChild bound c args = some i) : bound < 2 * (args i).size := by
  simpa using List.find?_some h

private theorem findHeavyChild_none {B : ConnectiveBasis} {V : Type*} {bound : ℕ} {c : B.Conn}
    {args : Fin (B.arity c) → BasisFormula B V}
    (h : findHeavyChild bound c args = none) (i : Fin (B.arity c)) :
    2 * (args i).size ≤ bound := by
  simpa [not_lt] using List.find?_eq_none.1 h i (List.mem_finRange i)

/-- Walk down the unique heavy child (with `2 * size > bound`) starting from `u`, returning the
context chain `C` and deepest heavy node `u₀` with `plugCtx C u₀ = u`. -/
def heavySplit {B : ConnectiveBasis} {V : Type*} (bound : ℕ) :
    BasisFormula B V → List (CtxFrame B V) × BasisFormula B V
  | .atom v => ([], .atom v)
  | .app c args =>
    match findHeavyChild bound c args with
    | none => ([], .app c args)
    | some i =>
      let res := heavySplit bound (args i)
      (⟨c, i, args⟩ :: res.1, res.2)
termination_by u => u.size
decreasing_by
  exact BasisFormula.size_arg_lt c args i

theorem plugCtx_heavySplit {B : ConnectiveBasis} {V : Type*} (bound : ℕ) (u : BasisFormula B V) :
    plugCtx (heavySplit bound u).1 (heavySplit bound u).2 = u := by
  fun_induction heavySplit bound u with
  | case1 v => rfl
  | case2 c args _ => rfl
  | case3 c args i _ res ih =>
    change plugFrame ⟨c, i, args⟩ (plugCtx res.1 res.2) = BasisFormula.app c args
    rw [ih]
    simp [plugFrame]

theorem heavySplit_size_gt {B : ConnectiveBasis} {V : Type*} {bound : ℕ} {u : BasisFormula B V}
    (hu : bound < 2 * u.size) : bound < 2 * (heavySplit bound u).2.size := by
  fun_induction heavySplit bound u with
  | case1 v => exact hu
  | case2 c args _ => exact hu
  | case3 c args i h res ih => exact ih (findHeavyChild_some h)

theorem heavySplit_children_le {B : ConnectiveBasis} {V : Type*} (bound : ℕ)
    (u : BasisFormula B V) :
    match (heavySplit bound u).2 with
    | .atom _ => True
    | .app _ args => ∀ i, 2 * (args i).size ≤ bound := by
  fun_induction heavySplit bound u with
  | case1 v => trivial
  | case2 c args h => exact findHeavyChild_none h
  | case3 c args i _ res ih => exact ih

/-- Find the first split index `p < C.length` where `2 * ctxSize (C.take (p + 1)) > ctxSize C`. -/
def midSplitIdx {B : ConnectiveBasis} {V : Type*} (C : List (CtxFrame B V)) : ℕ :=
  let s := ctxSize C
  let rec go (acc : ℕ) : List (CtxFrame B V) → ℕ
    | [] => 0
    | [_] => 0
    | F :: rest =>
      if s < 2 * (acc + frameSize F) then 0 else 1 + go (acc + frameSize F) rest
  go 0 C

private theorem midSplitIdx_go_spec {B : ConnectiveBasis} {V : Type*} (s : ℕ) :
    ∀ (acc : ℕ) (C : List (CtxFrame B V)),
      C ≠ [] → 2 * acc ≤ s → s < 2 * (acc + ctxSize C) →
      let p := midSplitIdx.go s acc C
      p < C.length ∧ 2 * (acc + ctxSize (C.take p)) ≤ s ∧
        s < 2 * (acc + ctxSize (C.take (p + 1))) := by
  intro acc C
  induction C generalizing acc with
  | nil => exact fun h => absurd rfl h
  | cons F rest ih =>
    intro _ hacc htot
    cases rest with
    | nil => simpa [midSplitIdx.go] using ⟨hacc, htot⟩
    | cons F₂ rest₂ =>
      simp only [midSplitIdx.go]
      split_ifs with hgt
      · exact ⟨by simp, by simpa using hacc, by simpa [ctxSize] using hgt⟩
      · have htot' : s < 2 * ((acc + frameSize F) + ctxSize (F₂ :: rest₂)) := by
          simp only [ctxSize_cons] at htot ⊢
          omega
        obtain ⟨hlt, hpre, hpost⟩ := ih (acc + frameSize F) (by simp) (by omega) htot'
        set q := midSplitIdx.go s (acc + frameSize F) (F₂ :: rest₂)
        refine ⟨by simp only [List.length_cons] at hlt ⊢; omega, ?_, ?_⟩
        · rw [Nat.add_comm 1 q, List.take_succ_cons, ctxSize_cons]
          omega
        · rw [show 1 + q + 1 = (q + 1) + 1 by omega, List.take_succ_cons, ctxSize_cons]
          omega

theorem midSplitIdx_spec {B : ConnectiveBasis} {V : Type*} {C : List (CtxFrame B V)}
    (hC : C ≠ []) :
    let p := midSplitIdx C
    p < C.length ∧
      2 * ctxSize (C.take p) ≤ ctxSize C ∧
      ctxSize C < 2 * ctxSize (C.take (p + 1)) := by
  have hpos : 0 < ctxSize C :=
    (List.length_pos_of_ne_nil hC).trans_le (length_le_ctxSize C)
  simpa [midSplitIdx] using midSplitIdx_go_spec (ctxSize C) 0 C hC (by omega) (by omega)

theorem ctxSize_drop_midSplitIdx_lt {B : ConnectiveBasis} {V : Type*} {C : List (CtxFrame B V)}
    (hC : C ≠ []) : 2 * ctxSize (C.drop (midSplitIdx C + 1)) < ctxSize C := by
  have hpost := (midSplitIdx_spec hC).2.2
  have hsum : ctxSize (C.take (midSplitIdx C + 1)) + ctxSize (C.drop (midSplitIdx C + 1)) =
      ctxSize C := by
    rw [← ctxSize_append, List.take_append_drop]
  omega

/-! ### 3. Multiplexer and connective-application combinators -/

/-- Multiplexer `(sel ∧ hi) ∨ (¬sel ∧ lo)` in `Proposition V`. -/
@[expose] def propMux {V : Type*} (sel hi lo : Proposition V) : Proposition V :=
  .or (.and sel hi) (.and (Proposition.neg sel) lo)

@[simp] theorem eval_propMux {V : Type*} (σ : V → Bool) (sel hi lo : Proposition V) :
    (propMux sel hi lo).eval σ = if sel.eval σ then hi.eval σ else lo.eval σ := by
  simp only [propMux, Proposition.eval_or_bool, Proposition.eval_and_bool,
    Proposition.eval_imp_bool, Proposition.eval_bot_bool]
  cases sel.eval σ <;> cases hi.eval σ <;> cases lo.eval σ <;> rfl

theorem propDepth_propMux_le {V : Type*} (sel hi lo : Proposition V) :
    propDepth (propMux sel hi lo) ≤
      max (propDepth sel) (max (propDepth hi) (propDepth lo)) + 3 := by
  simp only [propMux, Proposition.neg, propDepth]
  omega

/-- Single-step translation of a connective `c : B.Conn` into `Proposition V` using a fixed
`T : BasisTranslation B stdBasis`. -/
@[expose] def applyStdConn {B : ConnectiveBasis} {V : Type*} (T : BasisTranslation B stdBasis)
    (c : B.Conn) (args : Fin (B.arity c) → Proposition V) : Proposition V :=
  (T.tr c).toProposition.subst args

theorem eval_applyStdConn {B : ConnectiveBasis} {V : Type*} (T : BasisTranslation B stdBasis)
    (σ : V → Bool) (c : B.Conn) (args : Fin (B.arity c) → Proposition V) :
    (applyStdConn T c args).eval σ = B.evalConn c fun i => (args i).eval σ := by
  rw [applyStdConn, ← BasisFormula.eval_ofProposition, BasisFormula.ofProposition_subst,
    BasisFormula.ofProposition_toProposition, BasisFormula.eval_subst, T.eval_tr]
  exact congrArg (B.evalConn c) (funext fun i => BasisFormula.eval_ofProposition σ (args i))

/-- Maximum `propDepth` of any connective definition in `T : BasisTranslation B stdBasis`. -/
@[expose] def stdTrMaxDepth {B : ConnectiveBasis} (T : BasisTranslation B stdBasis) : ℕ :=
  Finset.univ.sup fun c => propDepth (T.tr c).toProposition

theorem propDepth_applyStdConn_le {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (c : B.Conn) (args : Fin (B.arity c) → Proposition V)
    {D : ℕ} (hD : ∀ i, propDepth (args i) ≤ D) :
    propDepth (applyStdConn T c args) ≤ stdTrMaxDepth T + D := by
  have hc : propDepth (T.tr c).toProposition ≤ stdTrMaxDepth T :=
    Finset.le_sup (f := fun c' => propDepth (T.tr c').toProposition) (Finset.mem_univ c)
  exact (propDepth_subst_le hD _).trans (Nat.add_le_add_right hc D)

end Cslib.Logic.PL.Frege
