/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Defs

/-!
# Reflected Pure-`ℕ` Farkas Certificate Kernel (`NatFarkas.Core`)

This module defines the small kernel-trusted reflection core used by the `nat_farkas` tactic
(`CslibFrontier.Tactic.NatFarkas`) to certify pure-`ℕ` linear inequalities, `Cslib.WordRAM.Fits`
word-size bounds, and linear contradictions without invoking `Int.Linear` (`omega`) certificates.

A certificate consists of an atom table `vs : List ℕ`, a strictly positive scale factor `s : ℕ`,
reflected linear expressions `lhs rhs : LinExpr`, and a weighted list of `≤` hypotheses
`hs : List (ℕ × LinExpr × LinExpr)`. The computable Boolean checker `checkLinLe s lhs rhs hs`
verifies coordinatewise that `s * lhs + ∑ wᵢ * rᵢ ≤ s * rhs + ∑ wᵢ * lᵢ`, which the kernel reduces
by `rfl`. Keeping this checker in a thin non-meta module prevents `Lean.Elab.Tactic` from leaking
into proof-only or downstream environments.

## Main definitions

* `Cslib.Tactic.NatFarkas.LinExpr`, `LinExpr.eval`, `LinExpr.toLin`: reflected pure-`ℕ` linear
  expressions, evaluation against an atom table, and normalization to affine coefficient form.
* `Cslib.Tactic.NatFarkas.vecAdd`, `vecScale`, `vecUnit`, `vecLe`, `linAdd`, `linScale`:
  computable coefficient-vector and affine-form operations.
* `Cslib.Tactic.NatFarkas.HypLe`, `hypsSumL`, `hypsSumR`, `checkLinLe`: weighted hypothesis
  conjunction and decidable Farkas certificate checker.

## Main results

* `Cslib.Tactic.NatFarkas.prove_le`: soundness of a reflected Farkas `≤` certificate over `ℕ`.
* `Cslib.Tactic.NatFarkas.prove_fits`: soundness of a reflected `Cslib.WordRAM.Fits` certificate.
* `Cslib.Tactic.NatFarkas.prove_false`: soundness of a reflected Farkas contradiction certificate.
-/

public section

namespace Cslib.Tactic.NatFarkas

open Cslib.WordRAM

/-- Reflected `ℕ` linear expression over an atom table `vs`. -/
inductive LinExpr where
  /-- Natural-number constant. -/
  | const (n : ℕ)
  /-- Index into the atom table `vs`. -/
  | var (i : ℕ)
  /-- Sum of two linear expressions. -/
  | add (a b : LinExpr)
  /-- Left scalar multiplication by a numeral. -/
  | mulL (c : ℕ) (a : LinExpr)
  /-- Right scalar multiplication by a numeral. -/
  | mulR (a : LinExpr) (c : ℕ)

/-- Direct evaluation of `LinExpr` against `vs` (definitionally equal to the source `ℕ` term). -/
@[expose] def LinExpr.eval (vs : List ℕ) : LinExpr → ℕ
  | .const n => n
  | .var i => vs.getD i 0
  | .add a b => a.eval vs + b.eval vs
  | .mulL c a => c * a.eval vs
  | .mulR a c => a.eval vs * c

/-- Inner product of coefficient vector `cs` and atom table `vs`. -/
private def evalVec : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | c :: cs, v :: vs' => c * v + evalVec cs vs'

/-- Evaluate affine form `(constCoeff, varCoeffs)` against `vs`. -/
private def evalLin (vs : List ℕ) (p : ℕ × List ℕ) : ℕ :=
  p.1 + evalVec p.2 vs

/-- Coordinatewise addition of coefficient vectors. -/
@[expose] def vecAdd : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

/-- Scalar multiplication of a coefficient vector. -/
@[expose] def vecScale (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (k * x) :: vecScale k xs

/-- Unit vector with `c` at index `i`. -/
@[expose] def vecUnit : ℕ → ℕ → List ℕ
  | 0, c => [c]
  | i + 1, c => 0 :: vecUnit i c

/-- Boolean coordinatewise `≤` check between coefficient vectors. -/
@[expose] def vecLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | x :: xs, [] => decide (x = 0) && vecLe xs []
  | x :: xs, y :: ys => decide (x ≤ y) && vecLe xs ys

/-- Add two affine forms. -/
@[expose] def linAdd (p q : ℕ × List ℕ) : ℕ × List ℕ :=
  (p.1 + q.1, vecAdd p.2 q.2)

/-- Scale an affine form by `k`. -/
@[expose] def linScale (k : ℕ) (p : ℕ × List ℕ) : ℕ × List ℕ :=
  (k * p.1, vecScale k p.2)

/-- Normalize a `LinExpr` to its affine coefficient form `(const, coeffs)`. -/
@[expose] def LinExpr.toLin : LinExpr → ℕ × List ℕ
  | .const n => (n, [])
  | .var i => (0, vecUnit i 1)
  | .add a b => linAdd a.toLin b.toLin
  | .mulL c a => linScale c a.toLin
  | .mulR a c => linScale c a.toLin

private theorem evalVec_vecAdd (vs xs ys : List ℕ) :
    evalVec (vecAdd xs ys) vs = evalVec xs vs + evalVec ys vs := by
  induction xs generalizing vs ys with
  | nil => simp only [vecAdd, evalVec, Nat.zero_add]
  | cons x xs ih =>
    cases ys <;> cases vs <;>
      simp only [vecAdd, evalVec, ih, Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_zero]

private theorem evalVec_vecScale (vs : List ℕ) (k : ℕ) (xs : List ℕ) :
    evalVec (vecScale k xs) vs = k * evalVec xs vs := by
  induction xs generalizing vs with
  | nil => simp only [vecScale, evalVec, Nat.mul_zero]
  | cons x xs ih =>
    cases vs <;> simp only [vecScale, evalVec, ih, Nat.mul_add, Nat.mul_assoc, Nat.mul_zero]

private theorem evalVec_vecUnit (vs : List ℕ) (i c : ℕ) :
    evalVec (vecUnit i c) vs = c * vs.getD i 0 := by
  induction i generalizing vs with
  | zero => cases vs <;> simp only [vecUnit, evalVec, List.getD, List.getElem?_nil,
      List.getElem?_cons_zero, Option.getD_none, Option.getD_some, Nat.add_zero, Nat.mul_zero]
  | succ i ih => cases vs <;> simp only [vecUnit, evalVec, ih, List.getD, List.getElem?_nil,
      List.getElem?_cons_succ, Option.getD_none, Nat.zero_mul, Nat.zero_add, Nat.mul_zero]

private theorem evalVec_le_of_vecLe {vs xs ys : List ℕ} (h : vecLe xs ys = true) :
    evalVec xs vs ≤ evalVec ys vs := by
  induction xs generalizing vs ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [vecLe, Bool.and_eq_true, decide_eq_true_eq] at h
      cases vs with
      | nil => exact Nat.zero_le _
      | cons v vs =>
        simp only [evalVec, h.1, Nat.zero_mul, Nat.zero_add]
        exact ih h.2
    | cons y ys =>
      simp only [vecLe, Bool.and_eq_true, decide_eq_true_eq] at h
      cases vs with
      | nil => exact Nat.zero_le _
      | cons v vs => exact Nat.add_le_add (Nat.mul_le_mul_right v h.1) (ih h.2)

private theorem LinExpr.eval_eq_evalLin (vs : List ℕ) (e : LinExpr) :
    e.eval vs = evalLin vs e.toLin := by
  induction e with
  | const n => simp only [LinExpr.eval, LinExpr.toLin, evalLin, evalVec, Nat.add_zero]
  | var i =>
    simp only [LinExpr.eval, LinExpr.toLin, evalLin, evalVec_vecUnit, Nat.zero_add, Nat.one_mul]
  | add a b iha ihb =>
    simp only [LinExpr.eval, LinExpr.toLin, linAdd, evalLin, evalVec_vecAdd, iha, ihb,
      Nat.add_assoc, Nat.add_left_comm]
  | mulL c a ih =>
    simp only [LinExpr.eval, LinExpr.toLin, linScale, evalLin, evalVec_vecScale, ih, Nat.mul_add]
  | mulR a c ih =>
    simp only [LinExpr.eval, LinExpr.toLin, linScale, evalLin, evalVec_vecScale, ih,
      Nat.mul_comm _ c, Nat.mul_add]

/-- Conjunction of weighted `≤` hypotheses over `vs`. -/
@[expose] def HypLe (vs : List ℕ) : List (ℕ × LinExpr × LinExpr) → Prop
  | [] => True
  | (_, l, r) :: hs => l.eval vs ≤ r.eval vs ∧ HypLe vs hs

/-- Weighted sum of left-hand sides of `hs`. -/
@[expose] def hypsSumL : List (ℕ × LinExpr × LinExpr) → ℕ × List ℕ
  | [] => (0, [])
  | (w, l, _) :: hs => linAdd (linScale w l.toLin) (hypsSumL hs)

/-- Weighted sum of right-hand sides of `hs`. -/
@[expose] def hypsSumR : List (ℕ × LinExpr × LinExpr) → ℕ × List ℕ
  | [] => (0, [])
  | (w, _, r) :: hs => linAdd (linScale w r.toLin) (hypsSumR hs)

private theorem hypsSum_le {vs : List ℕ} {hs : List (ℕ × LinExpr × LinExpr)} (h : HypLe vs hs) :
    evalLin vs (hypsSumL hs) ≤ evalLin vs (hypsSumR hs) := by
  induction hs with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    rcases hd with ⟨w, l, r⟩
    rcases h with ⟨hlr, htl⟩
    simp only [hypsSumL, hypsSumR, linAdd, linScale, evalLin, evalVec_vecAdd, evalVec_vecScale]
    have h1 : w * l.toLin.1 + w * evalVec l.toLin.2 vs ≤
        w * r.toLin.1 + w * evalVec r.toLin.2 vs := by
      rw [← Nat.mul_add, ← Nat.mul_add, ← evalLin, ← evalLin, ← LinExpr.eval_eq_evalLin,
        ← LinExpr.eval_eq_evalLin]
      exact Nat.mul_le_mul_left w hlr
    have h2 := ih htl
    simp only [evalLin] at h2
    simpa only [Nat.add_assoc, Nat.add_left_comm] using Nat.add_le_add h1 h2

/-- Decidable certificate check: `s > 0` and `s * lhs + ∑ w_i * r_i ≤ s * rhs + ∑ w_i * l_i`. -/
@[expose] def checkLinLe (s : ℕ) (lhs rhs : LinExpr)
    (hs : List (ℕ × LinExpr × LinExpr)) : Bool :=
  let L := linAdd (linScale s lhs.toLin) (hypsSumR hs)
  let R := linAdd (linScale s rhs.toLin) (hypsSumL hs)
  decide (0 < s) && decide (L.1 ≤ R.1) && vecLe L.2 R.2

/-- Soundness of a reflected Farkas `≤` certificate over `ℕ`. -/
theorem prove_le {vs : List ℕ} {s : ℕ} {lhs rhs : LinExpr} {hs : List (ℕ × LinExpr × LinExpr)}
    (hhyps : HypLe vs hs) (hchk : checkLinLe s lhs rhs hs = true) :
    lhs.eval vs ≤ rhs.eval vs := by
  simp only [checkLinLe, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hs_pos, hc⟩, hv⟩
  have hL : evalLin vs (linAdd (linScale s lhs.toLin) (hypsSumR hs)) ≤
      evalLin vs (linAdd (linScale s rhs.toLin) (hypsSumL hs)) :=
    Nat.add_le_add hc (evalVec_le_of_vecLe hv)
  have hS := hypsSum_le hhyps
  simp only [linAdd, linScale, evalLin, evalVec_vecAdd, evalVec_vecScale] at hL hS
  have hcomb : s * lhs.toLin.1 + s * evalVec lhs.toLin.2 vs +
      ((hypsSumR hs).1 + evalVec (hypsSumR hs).2 vs) ≤
      s * rhs.toLin.1 + s * evalVec rhs.toLin.2 vs +
      ((hypsSumR hs).1 + evalVec (hypsSumR hs).2 vs) :=
    Nat.le_trans (by simpa only [Nat.add_assoc, Nat.add_left_comm] using hL)
      (Nat.add_le_add_left hS _)
  have hmul : s * (lhs.toLin.1 + evalVec lhs.toLin.2 vs) ≤
      s * (rhs.toLin.1 + evalVec rhs.toLin.2 vs) := by
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.le_of_add_le_add_right hcomb
  rw [LinExpr.eval_eq_evalLin, LinExpr.eval_eq_evalLin]
  exact Nat.le_of_mul_le_mul_left hmul hs_pos

/-- Soundness of a reflected `Fits w` certificate derived from `hf : Fits w (rhs.eval vs)`. -/
theorem prove_fits {w : ℕ} {vs : List ℕ} {s : ℕ} {lhs rhs : LinExpr}
    {hs : List (ℕ × LinExpr × LinExpr)}
    (hf : Fits w (rhs.eval vs)) (hhyps : HypLe vs hs) (hchk : checkLinLe s lhs rhs hs = true) :
    Fits w (lhs.eval vs) :=
  hf.of_le (prove_le hhyps hchk)

/-- Soundness of a reflected Farkas contradiction certificate (`1 ≤ 0`). -/
theorem prove_false {vs : List ℕ} {s : ℕ} {hs : List (ℕ × LinExpr × LinExpr)}
    (hhyps : HypLe vs hs) (hchk : checkLinLe s (.const 1) (.const 0) hs = true) :
    False :=
  Nat.not_succ_le_zero 0 (prove_le hhyps hchk)

end Cslib.Tactic.NatFarkas

end
