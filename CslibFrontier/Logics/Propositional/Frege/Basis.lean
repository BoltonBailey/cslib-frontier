/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.Basis.Connectives
public import CslibFrontier.Logics.Propositional.Frege.Basis.Context
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite propositional connective bases and Spira–Reckhow balanced translation

This module formalizes the **Spira–Reckhow balanced formula translation** ([Spira][Spira1971];
[Cook and Reckhow][CookReckhow1979]) (`BasisFormula.bal0`, `BasisFormula.bal1`,
`BasisFormula.balancedTranslate`) on top of the connective-basis and 1-hole context layers
re-exported from `Frege.Basis.Connectives` and `Frege.Basis.Context`. This provides the formula-
balancing component used to translate arbitrary formulas between functionally complete finite
connective bases with logarithmic depth and explicit polynomial size blowup (avoiding the
exponential blowup of naive connective-by-connective translation on unbalanced trees).

## Scope

This module formalizes finite connective bases, functional completeness, and balanced cross-basis
formula translation (`bal0`, `bal1`, `balancedTranslate`); it does not formalize Frege proof
systems over arbitrary bases or proof-level Cook–Reckhow simulation.

## Main definitions

* `Cslib.Logic.PL.Frege.ConnectiveBasis`, `Cslib.Logic.PL.Frege.BasisFormula`,
  `Cslib.Logic.PL.Frege.stdBasis`, `Cslib.Logic.PL.Frege.nandBasis`,
  `Cslib.Logic.PL.Frege.nandBotBasis`, `Cslib.Logic.PL.Frege.BasisTranslation`: connective bases,
  completeness, and naive translation (in `Frege.Basis.Connectives`).
* `Cslib.Logic.PL.Frege.CtxFrame`, `Cslib.Logic.PL.Frege.plugCtx`, `Cslib.Logic.PL.Frege.ctxSize`:
  1-hole formula contexts and split primitives (in `Frege.Basis.Context`).
* `Cslib.Logic.PL.Frege.BasisFormula.bal0`, `Cslib.Logic.PL.Frege.BasisFormula.bal1`: Spira–Reckhow
  balanced translation into `Cslib.Logic.PL.Proposition` with logarithmic depth and polynomial size.
* `Cslib.Logic.PL.Frege.BasisFormula.balancedTranslate`: semantics-preserving polynomial-size,
  logarithmic-depth translation between any two functionally complete finite connective bases.

## Main results

* `Cslib.Logic.PL.Frege.stdBasis_isFunctionallyComplete`,
  `Cslib.Logic.PL.Frege.nandBasis_expresses_pos`,
  `Cslib.Logic.PL.Frege.nandBotBasis_isFunctionallyComplete`: functional completeness of the
  standard and Sheffer-stroke bases (in `Frege.Basis.Connectives`).
* `Cslib.Logic.PL.Frege.BasisFormula.eval_bal0`, `Cslib.Logic.PL.Frege.BasisFormula.eval_bal1`:
  semantic preservation of the Spira–Reckhow balanced translation.
* `Cslib.Logic.PL.Frege.BasisFormula.depth_bal0_le`,
  `Cslib.Logic.PL.Frege.BasisFormula.depth_bal1_le`: explicit logarithmic depth bounds.
* `Cslib.Logic.PL.Frege.BasisFormula.eval_balancedTranslate`,
  `Cslib.Logic.PL.Frege.BasisFormula.depth_balancedTranslate_le`,
  `Cslib.Logic.PL.Frege.BasisFormula.size_balancedTranslate_le`: semantics-preserving logarithmic
  depth and explicit polynomial size translation between arbitrary functionally complete bases.

## References

* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
-/

public section

namespace Cslib.Logic.PL.Frege

/-! ### 1. Spira–Reckhow balanced translation `bal0` and `bal1` -/

private def boolConst {V : Type*} (b : Bool) : Proposition V :=
  if b then ⊤ else ⊥

private theorem eval_boolConst {V : Type*} (σ : V → Bool) (b : Bool) :
    (boolConst b : Proposition V).eval σ = b := by
  cases b <;> rfl

private theorem propDepth_boolConst_le {V : Type*} (b : Bool) :
    propDepth (boolConst b : Proposition V) ≤ 1 := by
  cases b <;> simp [boolConst, propDepth, Top.top, Proposition.verum]

private theorem two_mul_ctxSize_heavySplit_lt {B : ConnectiveBasis} {V : Type*}
    (φ : BasisFormula B V) :
    2 * ctxSize (heavySplit φ.size φ).1 + 1 < 2 * φ.size := by
  have hsz := size_plugCtx (heavySplit φ.size φ).1 (heavySplit φ.size φ).2
  rw [plugCtx_heavySplit] at hsz
  have hpos := φ.size_pos
  have hgt : φ.size < 2 * (heavySplit φ.size φ).2.size := heavySplit_size_gt (by omega)
  omega

private theorem ctxSize_take_midSplitIdx_lt {B : ConnectiveBasis} {V : Type*}
    (F₁ F₂ : CtxFrame B V) (rest : List (CtxFrame B V)) :
    let C := F₁ :: F₂ :: rest
    2 * ctxSize (C.take (midSplitIdx C)) + 1 < 2 * ctxSize C + 1 := by
  intro C
  have hP := (midSplitIdx_spec (C := C) (by simp [C])).2.1
  have hge2 := length_le_ctxSize C
  simp only [C, List.length_cons] at hge2
  dsimp only [C] at hP ⊢
  omega

/-- Combined tagged argument for the mutual Spira–Reckhow recursion (`bal0` on `.inl φ`, `bal1` on
`.inr (C, b)`), ordered by `2 * φ.size` vs `2 * ctxSize C + 1`. -/
private def balMeasure {B : ConnectiveBasis} {V : Type*} :
    BasisFormula B V ⊕ (List (CtxFrame B V) × Bool) → ℕ
  | .inl φ => 2 * φ.size
  | .inr (C, _) => 2 * ctxSize C + 1

private def balRec {B : ConnectiveBasis} {V : Type*} (T : BasisTranslation B stdBasis) :
    BasisFormula B V ⊕ (List (CtxFrame B V) × Bool) → Proposition V
  | .inl (.atom v) => .atom v
  | .inl (.app c args) =>
    let φ : BasisFormula B V := .app c args
    let sp := heavySplit φ.size φ
    match hsp : sp.2 with
    | .atom v => .atom v
    | .app cu argsu =>
      let valU := applyStdConn T cu fun i => balRec T (.inl (argsu i))
      propMux valU (balRec T (.inr (sp.1, true))) (balRec T (.inr (sp.1, false)))
  | .inr ([], b) => boolConst b
  | .inr ([F], b) =>
    applyStdConn T F.conn fun i =>
      if i = F.hole then boolConst b else balRec T (.inl (F.args i))
  | .inr (F₁ :: F₂ :: rest, b) =>
    let C := F₁ :: F₂ :: rest
    let p := midSplitIdx C
    let P := C.take p
    let Q := C.drop (p + 1)
    let F := C.get ⟨p, (midSplitIdx_spec (by simp [C])).1⟩
    let qVal := balRec T (.inr (Q, b))
    let fVal := applyStdConn T F.conn fun i =>
      if i = F.hole then qVal else balRec T (.inl (F.args i))
    propMux fVal (balRec T (.inr (P, true))) (balRec T (.inr (P, false)))
termination_by x => balMeasure x
decreasing_by
  · simp only [balMeasure]
    have hch := heavySplit_children_le φ.size φ
    dsimp only [sp] at hsp
    rw [hsp] at hch
    have hle := hch i
    have hpos : 1 ≤ φ.size := φ.size_pos
    dsimp only [φ] at hle hpos
    omega
  · exact two_mul_ctxSize_heavySplit_lt φ
  · exact two_mul_ctxSize_heavySplit_lt φ
  · simp only [balMeasure, ctxSize_cons, ctxSize_nil, add_zero]
    have hlt := size_sibling_lt_frameSize F (by assumption)
    omega
  · simp only [balMeasure]
    have hQ := ctxSize_drop_midSplitIdx_lt (C := C) (by simp [C])
    dsimp only [C] at hQ
    omega
  · simp only [balMeasure]
    have hlt := size_sibling_lt_frameSize F (by assumption)
    have hF_le : frameSize F ≤ ctxSize C :=
      List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem C _))
    dsimp only [C, F, p] at hlt hF_le
    omega
  · exact ctxSize_take_midSplitIdx_lt F₁ F₂ rest
  · exact ctxSize_take_midSplitIdx_lt F₁ F₂ rest

/-- Spira–Reckhow balanced translation of a formula `φ : BasisFormula B V` into `Proposition V`. -/
def BasisFormula.bal0 {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (φ : BasisFormula B V) : Proposition V :=
  balRec T (.inl φ)

/-- Spira–Reckhow balanced translation of a 1-hole context `C` (evaluated at Boolean hole value `b`)
into `Proposition V`. -/
def BasisFormula.bal1 {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (C : List (CtxFrame B V)) (b : Bool) : Proposition V :=
  balRec T (.inr (C, b))

/-- Unfolding equation for `bal0 (.atom v)`. -/
@[simp] theorem BasisFormula.bal0_atom {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (v : V) : bal0 T (.atom v) = .atom v := by
  simp [bal0, balRec]

/-- Unfolding equation for `bal1 [] b`. -/
@[simp] theorem BasisFormula.bal1_nil {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (b : Bool) :
    bal1 T ([] : List (CtxFrame B V)) b = if b then ⊤ else ⊥ := by
  simp [bal1, balRec, boolConst]

/-- Unfolding equation for `bal1 [F] b`. -/
theorem BasisFormula.bal1_singleton {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (F : CtxFrame B V) (b : Bool) :
    bal1 T [F] b = applyStdConn T F.conn fun i =>
      if i = F.hole then (if b then ⊤ else ⊥) else bal0 T (F.args i) := by
  simp [bal1, bal0, balRec, boolConst]

/-- Unfolding equation for `bal1` on a context of length at least `2`. -/
theorem BasisFormula.bal1_cons_cons {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (F₁ F₂ : CtxFrame B V) (rest : List (CtxFrame B V))
    (b : Bool) :
    let C := F₁ :: F₂ :: rest
    let p := midSplitIdx C
    let P := C.take p
    let Q := C.drop (p + 1)
    let F := C.get ⟨p, (midSplitIdx_spec (by simp [C])).1⟩
    bal1 T C b = propMux
      (applyStdConn T F.conn fun i => if i = F.hole then bal1 T Q b else bal0 T (F.args i))
      (bal1 T P true) (bal1 T P false) := by
  simp [bal1, bal0, balRec]

/-- Unfolding equation for `bal0 (.app c args)`. -/
theorem BasisFormula.bal0_app {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (c : B.Conn) (args : Fin (B.arity c) → BasisFormula B V) :
    let φ : BasisFormula B V := .app c args
    let sp := heavySplit φ.size φ
    bal0 T φ = match sp.2 with
      | .atom v => .atom v
      | .app cu argsu =>
        propMux (applyStdConn T cu fun i => bal0 T (argsu i))
          (bal1 T sp.1 true) (bal1 T sp.1 false) := by
  simp only [bal0, bal1]
  conv_lhs => rw [balRec]
  dsimp only
  cases (heavySplit (BasisFormula.app c args).size (.app c args)).2 <;> rfl

private theorem balRec_inl_app_eq {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) {c : B.Conn} {args : Fin (B.arity c) → BasisFormula B V}
    {cu : B.Conn} {argsu : Fin (B.arity cu) → BasisFormula B V}
    (hsp : (heavySplit (BasisFormula.app c args).size (.app c args)).2 = .app cu argsu) :
    let sp := heavySplit (BasisFormula.app c args).size (.app c args)
    balRec T (.inl (.app c args)) =
      propMux (applyStdConn T cu fun i => balRec T (.inl (argsu i)))
        (balRec T (.inr (sp.1, true))) (balRec T (.inr (sp.1, false))) := by
  intro sp
  conv_lhs => rw [balRec]
  dsimp only [sp]
  rw [hsp]

/-- Semantic soundness of `bal0` and `bal1` simultaneously. -/
private theorem eval_balRec {B : ConnectiveBasis} {V : Type*} (T : BasisTranslation B stdBasis)
    (σ : V → Bool) : ∀ x : BasisFormula B V ⊕ (List (CtxFrame B V) × Bool),
    match x with
    | .inl φ => (balRec T (.inl φ)).eval σ = φ.eval σ
    | .inr (C, b) => (balRec T (.inr (C, b))).eval σ = evalCtx σ C b := by
  intro x
  fun_induction balRec T x with
  | case1 v => simp [balRec]
  | case2 c args φ sp v hsp =>
    have hplug := plugCtx_heavySplit φ.size φ
    have hpos := φ.size_pos
    have hgt : φ.size < 2 * sp.2.size := heavySplit_size_gt (by omega)
    have hsz := size_plugCtx sp.1 sp.2
    rw [hplug, hsp, BasisFormula.size_atom] at hsz
    rw [hsp, BasisFormula.size_atom] at hgt
    have hnil : sp.1 = [] := List.eq_nil_of_length_eq_zero <| by
      have := length_le_ctxSize sp.1
      omega
    rw [hnil, plugCtx_nil, hsp] at hplug
    exact absurd hplug (by simp [φ])
  | case3 c args φ sp cu argsu hsp _ ihArgs ihT ihF =>
    dsimp only at ihArgs ihT ihF ⊢
    rw [balRec_inl_app_eq T hsp]
    simp only [eval_propMux, eval_applyStdConn]
    dsimp only [φ, sp] at hsp ihT ihF ⊢
    rw [ihT, ihF]
    conv_rhs => rw [← plugCtx_heavySplit (BasisFormula.app c args).size (.app c args),
      eval_plugCtx, hsp, BasisFormula.eval_app]
    rw [show (B.evalConn cu fun i => (balRec T (.inl (argsu i))).eval σ) =
        B.evalConn cu fun i => (argsu i).eval σ from congrArg _ (funext ihArgs)]
    cases B.evalConn cu fun i => (argsu i).eval σ <;> rfl
  | case4 b => simp [balRec, eval_boolConst]
  | case5 F b ih =>
    dsimp only at ih ⊢
    conv_lhs => rw [balRec]
    simp only [eval_applyStdConn, evalCtx_cons, evalCtx_nil, evalFrame]
    refine congrArg (B.evalConn F.conn) (funext fun i => ?_)
    split_ifs with h
    · subst h
      simp [eval_boolConst]
    · simp [h, ih i h]
  | case6 F₁ F₂ rest b C p P Q F _ _ ihQ ihArgs ihPT ihPF =>
    dsimp only at ihQ ihArgs ihPT ihPF ⊢
    conv_lhs => rw [balRec]
    simp only [eval_propMux, eval_applyStdConn]
    dsimp only [C, p, P, Q, F] at ihQ ihArgs ihPT ihPF ⊢
    rw [ihPT, ihPF]
    have hC_split : (F₁ :: F₂ :: rest) =
        (F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest)) ++
        (F₁ :: F₂ :: rest).get ⟨midSplitIdx (F₁ :: F₂ :: rest), (midSplitIdx_spec (by simp)).1⟩ ::
        (F₁ :: F₂ :: rest).drop (midSplitIdx (F₁ :: F₂ :: rest) + 1) := by
      have hlt : midSplitIdx (F₁ :: F₂ :: rest) < (F₁ :: F₂ :: rest).length :=
        (midSplitIdx_spec (by simp)).1
      exact ((List.drop_eq_getElem_cons hlt) ▸
        List.take_append_drop (midSplitIdx (F₁ :: F₂ :: rest)) (F₁ :: F₂ :: rest)).symm
    conv_rhs => rw [hC_split, evalCtx_append, evalCtx_cons]
    have harg : (B.evalConn F.conn fun i =>
        (if i = F.hole then balRec T (.inr (Q, b)) else balRec T (.inl (F.args i))).eval σ) =
        evalFrame σ F (evalCtx σ Q b) := by
      refine congrArg (B.evalConn F.conn) (funext fun i => ?_)
      split_ifs with h
      · subst h
        rw [Function.update_self]
        exact ihQ
      · rw [Function.update_of_ne h]
        exact ihArgs i h
    dsimp only [C, p, Q, F] at harg
    rw [harg]
    cases evalFrame σ
        ((F₁ :: F₂ :: rest).get ⟨midSplitIdx (F₁ :: F₂ :: rest), (midSplitIdx_spec (by simp)).1⟩)
        (evalCtx σ ((F₁ :: F₂ :: rest).drop (midSplitIdx (F₁ :: F₂ :: rest) + 1)) b) <;> rfl

/-- `bal0` preserves Boolean semantics. -/
theorem BasisFormula.eval_bal0 {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (σ : V → Bool) (φ : BasisFormula B V) :
    (bal0 T φ).eval σ = φ.eval σ :=
  eval_balRec T σ (.inl φ)

/-- `bal1` preserves Boolean semantics. -/
theorem BasisFormula.eval_bal1 {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (σ : V → Bool) (C : List (CtxFrame B V)) (b : Bool) :
    (bal1 T C b).eval σ = evalCtx σ C b :=
  eval_balRec T σ (.inr (C, b))

/-- Helper: halving shrinks `Nat.clog 2` by at least `1`. -/
private theorem clog_le_pred_of_two_mul_le {m n : ℕ} (hn : 2 ≤ n) (h : 2 * m ≤ n) :
    Nat.clog 2 m + 1 ≤ Nat.clog 2 n := by
  rw [Nat.clog_of_two_le (by decide) hn]
  exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1

/-- Helper: step a `3 * K * Nat.clog 2 _` bound across a `Nat.clog 2 m + 1 ≤ Nat.clog 2 n` drop. -/
private theorem three_mul_clog_add_le {K m n : ℕ} (h : Nat.clog 2 m + 1 ≤ Nat.clog 2 n) :
    3 * K * Nat.clog 2 m + 3 * K ≤ 3 * K * Nat.clog 2 n := by
  simpa [Nat.mul_add] using Nat.mul_le_mul_left (3 * K) h

/-- Simultaneous logarithmic depth bound for `bal0` and `bal1`. -/
private theorem propDepth_balRec_le {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) :
    let K := stdTrMaxDepth T + 5
    ∀ x : BasisFormula B V ⊕ (List (CtxFrame B V) × Bool),
    match x with
    | .inl φ => propDepth (balRec T (.inl φ)) ≤ 3 * K * Nat.clog 2 φ.size + K
    | .inr (C, b) =>
        propDepth (balRec T (.inr (C, b))) ≤ 3 * K * Nat.clog 2 (ctxSize C) + 2 * K := by
  intro K x
  fun_induction balRec T x with
  | case1 v => simp [balRec, propDepth]
  | case2 c args φ sp v hsp =>
    dsimp only
    conv_lhs => rw [balRec]
    dsimp only [φ, sp] at hsp ⊢
    rw [hsp]
    simp [propDepth]
  | case3 c args φ sp cu argsu hsp _ ihArgs ihT ihF =>
    dsimp only at ihArgs ihT ihF ⊢
    rw [balRec_inl_app_eq T hsp]
    have hsz := size_plugCtx sp.1 sp.2
    rw [plugCtx_heavySplit] at hsz
    refine (propDepth_propMux_le _ _ _).trans ?_
    by_cases hφ1 : φ.size ≤ 1
    · have hsp2 := sp.2.size_pos
      have hvalU := propDepth_applyStdConn_le T cu (fun i => balRec T (.inl (argsu i))) (D := 0)
        fun i => by
          have hlt := BasisFormula.size_arg_lt cu argsu i
          have := (argsu i).size_pos
          rw [← hsp] at hlt
          omega
      have hnil : sp.1 = [] := List.eq_nil_of_length_eq_zero <| by
        have := length_le_ctxSize sp.1
        omega
      have hTF (b : Bool) : propDepth (balRec T (.inr (sp.1, b))) ≤ 1 := by
        rw [hnil, balRec]
        exact propDepth_boolConst_le b
      have := hTF true
      have := hTF false
      dsimp only [K, φ, sp] at *
      omega
    · have hgt : φ.size < 2 * sp.2.size := heavySplit_size_gt (by omega)
      have hC_step := three_mul_clog_add_le (K := K)
        (clog_le_pred_of_two_mul_le (m := ctxSize sp.1) (n := φ.size) (by omega) (by omega))
      have hch := heavySplit_children_le φ.size φ
      rw [hsp] at hch
      have hvalU := propDepth_applyStdConn_le T cu (fun i => balRec T (.inl (argsu i)))
        (D := 3 * K * Nat.clog 2 φ.size - 2 * K) fun i => by
          have := three_mul_clog_add_le (K := K) (clog_le_pred_of_two_mul_le (by omega) (hch i))
          have := ihArgs i
          dsimp only [K, φ] at *
          omega
      dsimp only [K, φ, sp] at hC_step hvalU ihT ihF ⊢
      omega
  | case4 b =>
    dsimp only
    rw [balRec]
    have := propDepth_boolConst_le (V := V) b
    dsimp only [K]
    omega
  | case5 F b ih =>
    dsimp only at ih ⊢
    conv_lhs => rw [balRec]
    refine (propDepth_applyStdConn_le T F.conn _
      (D := 3 * K * Nat.clog 2 (ctxSize [F]) + K) fun i => ?_).trans (by dsimp only [K]; omega)
    split_ifs with h
    · have := propDepth_boolConst_le (V := V) b
      dsimp only [K]
      omega
    · have hlt := size_sibling_lt_frameSize F h
      have hmul := Nat.mul_le_mul_left (3 * K)
        (Nat.clog_mono_right 2 (by simpa [ctxSize] using hlt.le : (F.args i).size ≤ ctxSize [F]))
      have := ih i h
      dsimp only [K] at *
      omega
  | case6 F₁ F₂ rest b C p P Q F _ _ ihQ ihArgs ihPT ihPF =>
    dsimp only at ihQ ihArgs ihPT ihPF ⊢
    conv_lhs => rw [balRec]
    refine (propDepth_propMux_le _ _ _).trans ?_
    have hC2 : 2 ≤ ctxSize C :=
      (by simp [C] : 2 ≤ C.length).trans (length_le_ctxSize C)
    have hP_step := three_mul_clog_add_le (K := K)
      (clog_le_pred_of_two_mul_le hC2 (midSplitIdx_spec (C := C) (by simp [C])).2.1)
    have hQ_step := three_mul_clog_add_le (K := K)
      (clog_le_pred_of_two_mul_le hC2
        (Nat.le_of_lt (ctxSize_drop_midSplitIdx_lt (C := C) (by simp [C]))))
    have hfVal := propDepth_applyStdConn_le T F.conn
      (fun i => if i = F.hole then balRec T (.inr (Q, b)) else balRec T (.inl (F.args i)))
      (D := 3 * K * Nat.clog 2 (ctxSize C) + K) fun i => by
        split_ifs with h
        · dsimp only [K, C, p, P, Q, F] at hQ_step ihQ ⊢
          omega
        · have hlt := size_sibling_lt_frameSize F h
          have hF_le : frameSize F ≤ ctxSize C :=
            List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem C _))
          have hmul := Nat.mul_le_mul_left (3 * K)
            (Nat.clog_mono_right 2 (by omega : (F.args i).size ≤ ctxSize C))
          have := ihArgs i h
          dsimp only [K, C, p, P, Q, F] at *
          omega
    dsimp only [K, C, p, P, Q, F] at hP_step hfVal ihPT ihPF ⊢
    omega

/-- Logarithmic depth bound for `bal0`:
`propDepth (bal0 T φ) ≤ 3 * (stdTrMaxDepth T + 5) * Nat.clog 2 φ.size + (stdTrMaxDepth T + 5)`. -/
theorem BasisFormula.depth_bal0_le {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (φ : BasisFormula B V) :
    propDepth (bal0 T φ) ≤
      3 * (stdTrMaxDepth T + 5) * Nat.clog 2 φ.size + (stdTrMaxDepth T + 5) := by
  simpa [bal0] using propDepth_balRec_le T (.inl φ)

/-- Logarithmic depth bound for `bal1`:
`propDepth (bal1 T C b) ≤ 3 * (stdTrMaxDepth T + 5) * Nat.clog 2 (ctxSize C) +`
`2 * (stdTrMaxDepth T + 5)`. -/
theorem BasisFormula.depth_bal1_le {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (C : List (CtxFrame B V)) (b : Bool) :
    propDepth (bal1 T C b) ≤
      3 * (stdTrMaxDepth T + 5) * Nat.clog 2 (ctxSize C) + 2 * (stdTrMaxDepth T + 5) := by
  simpa [bal1] using propDepth_balRec_le T (.inr (C, b))

/-! ### 2. Cross-basis balanced translation (polynomial size and logarithmic depth) -/

/-- Semantics-preserving, logarithmic-depth, polynomial-size translation from `BasisFormula B₁ V`
to `BasisFormula B₂ V` via `T₁ : B₁ → stdBasis` and `T₂ : stdBasis → B₂`. -/
@[expose] def BasisFormula.balancedTranslate {B₁ B₂ : ConnectiveBasis} {V : Type*}
    (T₁ : BasisTranslation B₁ stdBasis) (T₂ : BasisTranslation stdBasis B₂)
    (φ : BasisFormula B₁ V) : BasisFormula B₂ V :=
  translateProp T₂ (bal0 T₁ φ)

/-- `balancedTranslate` preserves Boolean semantics. -/
theorem BasisFormula.eval_balancedTranslate {B₁ B₂ : ConnectiveBasis} {V : Type*}
    (T₁ : BasisTranslation B₁ stdBasis) (T₂ : BasisTranslation stdBasis B₂)
    (σ : V → Bool) (φ : BasisFormula B₁ V) :
    (balancedTranslate T₁ T₂ φ).eval σ = φ.eval σ := by
  rw [balancedTranslate, eval_translateProp, eval_bal0]

/-- Logarithmic depth bound for `balancedTranslate`. -/
theorem BasisFormula.depth_balancedTranslate_le {B₁ B₂ : ConnectiveBasis} {V : Type*}
    (T₁ : BasisTranslation B₁ stdBasis) (T₂ : BasisTranslation stdBasis B₂)
    (φ : BasisFormula B₁ V) :
    (balancedTranslate T₁ T₂ φ).depth ≤
      T₂.maxDepth * (3 * (stdTrMaxDepth T₁ + 5) * Nat.clog 2 φ.size + (stdTrMaxDepth T₁ + 6)) := by
  have h1 := depth_translateProp_le T₂ (bal0 T₁ φ)
  have h2 := depth_bal0_le T₁ φ
  exact h1.trans (Nat.mul_le_mul_left _ (by omega))

/-- Explicit polynomial bound for powers with affine `Nat.clog 2` exponents:
`c ^ (a * Nat.clog 2 n + b) ≤ c ^ b * (2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c)`. -/
private theorem pow_linear_clog_le_poly {c a b n : ℕ} :
    c ^ (a * Nat.clog 2 n + b) ≤ c ^ b * (2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c) := by
  have h5 : c ^ (a * Nat.clog 2 n) ≤ (2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c) := by
    calc c ^ (a * Nat.clog 2 n)
        ≤ ((2 ^ Nat.clog 2 c) ^ Nat.clog 2 n) ^ a := by
          rw [mul_comm a, pow_mul]
          exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) c) _) a
      _ = ((2 ^ Nat.clog 2 n) ^ Nat.clog 2 c) ^ a := by
          congr 1
          rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ((2 * (n + 1)) ^ Nat.clog 2 c) ^ a :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.two_pow_clog_two_le n) _) a
      _ ≤ ((2 * (c + 1)) * (n + 1) ^ Nat.clog 2 c) ^ a := by
          rw [Nat.mul_pow]
          exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.two_pow_clog_two_le c)) a
      _ = (2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c) := by
          rw [Nat.mul_pow, ← pow_mul, mul_comm (Nat.clog 2 c) a]
  calc c ^ (a * Nat.clog 2 n + b)
      = c ^ b * c ^ (a * Nat.clog 2 n) := by rw [pow_add, mul_comm]
    _ ≤ c ^ b * ((2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c)) := Nat.mul_le_mul_left _ h5
    _ = c ^ b * (2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c) := (mul_assoc _ _ _).symm

/-- Polynomial size bound for `balancedTranslate`: `(balancedTranslate T₁ T₂ φ).size` is bounded by
an explicit polynomial `C * (φ.size + 1) ^ e` whose constants depend only on `T₁` and `T₂`. -/
theorem BasisFormula.size_balancedTranslate_le {B₁ B₂ : ConnectiveBasis} {V : Type*}
    (T₁ : BasisTranslation B₁ stdBasis) (T₂ : BasisTranslation stdBasis B₂)
    (φ : BasisFormula B₁ V) :
    let K := stdTrMaxDepth T₁ + 5
    let S := T₂.maxSize
    (balancedTranslate T₁ T₂ φ).size ≤
      S ^ (K + 2) * (2 * (S + 1)) ^ (3 * K) * (φ.size + 1) ^ (3 * K * Nat.clog 2 S) := by
  intro K S
  have h1S : 1 ≤ S := le_trans (by decide) (le_max_left 2 _)
  have h1 : (balancedTranslate T₁ T₂ φ).size ≤ S ^ (propDepth (bal0 T₁ φ) + 2) :=
    size_translateProp_le T₂ (bal0 T₁ φ)
  have h2 : propDepth (bal0 T₁ φ) + 2 ≤ 3 * K * Nat.clog 2 φ.size + (K + 2) := by
    have := depth_bal0_le T₁ φ
    dsimp only [K]
    omega
  exact (h1.trans (Nat.pow_le_pow_right h1S h2)).trans pow_linear_clog_le_poly

end Cslib.Logic.PL.Frege
