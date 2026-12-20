/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear.Formula
public import CslibFrontier.Computability.Circuit.Formula
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Division-free Brent formula balancing

Every arithmetic formula `F : Formula (arithSignature C) n` over a commutative semiring can be
rebalanced without division to depth `4 * ⌊log₂ (F.size + 1)⌋ + 1` and quadratic size
(`F.brentBalance.leafCount ≤ F.leafCount ^ 2`,
`F.brentBalance.size + 1 ≤ 2 * (F.size + 1) ^ 2`) while computing the exact same value under any
zero-preserving interpretation (`Formula.eval_brentBalance`, `Formula.depth_brentBalance_le`,
`Formula.leafCount_brentBalance_le`, `Formula.size_brentBalance_le`), and in particular the exact
same formal polynomial in `MvPolynomial (Fin n) K` (`Formula.eval_brentBalance_mvPolynomial`).

Following Brent [Brent1974] (§5 Theorem 2, p. 205) in the division-free centroid form sketched in
[OpenAI2026ValiantHierarchy] (`build/path.tex`, proof of Theorem `thm:full-flat-graph`,
lines 235–245), `Formula.leafCount` counts both input leaves and nullary constant gates
(`1 ≤ F.leafCount ≤ F.size + 1`). Whenever `F.leafCount ≥ 2`, walking down the heavier child at
binary gates locates a proper subformula `g` with
`F.leafCount < 3 * g.leafCount ≤ 2 * F.leafCount`. Decomposing the context around that occurrence
writes `F ≡ a * g + b` (or `g + b` when no multiplication gate lies on the path from `g` to the
root), where `a` multiplies the siblings at multiplication gates along the path and `b` substitutes
`0` for the chosen occurrence with local zero simplification at its parent. Each of `g`, `b`, and
`a` has at most `⌊2 * F.leafCount / 3⌋` leaves, so two recursive stages halve `leafCount` while
adding at most `4` to the depth; meanwhile `a.leafCount + g.leafCount ≤ F.leafCount` and
`b.leafCount + g.leafCount ≤ F.leafCount` together with `F.leafCount < 3 * g.leafCount` keep the
tree leaf count at most `F.leafCount ^ 2`. Unlike Brent's shared-subexpression DAG work bound
(`4 log₂ n + 2(n - 1)/p` over a commutative ring in [Brent1974] §5 Theorem 2, which reuses
subformulas in a circuit to keep total operations linear), this purely tree-structured
division-free formula construction incurs at most quadratic formula-size blowup and preserves
syntactic multilinearity (`Formula.IsSyntacticallyMultilinear.brentBalance`) as a direct corollary
of the centroid decomposition.

## Main definitions

* `Cslib.Circuits.Formula.brentBalance`: division-free recursive centroid balancing of an
  arithmetic formula.

## Main results

* `Cslib.Circuits.Formula.eval_brentBalance`,
  `Cslib.Circuits.Formula.eval_brentBalance_mvPolynomial`: `brentBalance` preserves evaluation in
  every commutative semiring and preserves the computed formal polynomial.
* `Cslib.Circuits.Formula.depth_brentBalance_le_of_leafCount`,
  `Cslib.Circuits.Formula.depth_brentBalance_le`: the balanced formula has depth at most
  `4 * Nat.log 2 F.leafCount + 1 ≤ 4 * Nat.log 2 (F.size + 1) + 1`.
* `Cslib.Circuits.Formula.leafCount_brentBalance_le`,
  `Cslib.Circuits.Formula.size_brentBalance_le`: quadratic leaf-count and formula-size upper bounds
  `F.brentBalance.leafCount ≤ F.leafCount ^ 2` and
  `F.brentBalance.size + 1 ≤ 2 * (F.size + 1) ^ 2`.
* `Cslib.Circuits.Formula.varSupport_brentBalance_subset`: `brentBalance` does not introduce new
  input variables.
* `Cslib.Circuits.Formula.IsSyntacticallyMultilinear.brentBalance`: `brentBalance` preserves
  syntactic multilinearity (original direct corollary of the division-free centroid construction).

## References

* [R. P. Brent, *The parallel evaluation of general arithmetic expressions*][Brent1974]
  (§5 Theorem 2, p. 205; tree-structured quadratic formula size here vs. Brent's shared-DAG linear
  operation bound)
* [OpenAI, *Paths, Trees, and Grids Separate Valiant's Hierarchy*][OpenAI2026ValiantHierarchy]
  (unrefereed preprint; `build/path.tex`, proof of Theorem `thm:full-flat-graph`, lines 235–245)
-/

public section

namespace Cslib.Circuits.Formula

universe v u

variable {C : Type v} {R : Type u} {n : ℕ}

private theorem leafCount_add_gate (args : Fin 2 → Formula (arithSignature C) n) :
    (Formula.gate (σ := arithSignature C) .add args).leafCount =
      (args 0).leafCount + (args 1).leafCount := by
  simp [leafCount_gate, arithSignature, ArithOp.arity, Fin.sum_univ_two]

private theorem leafCount_mul_gate (args : Fin 2 → Formula (arithSignature C) n) :
    (Formula.gate (σ := arithSignature C) .mul args).leafCount =
      (args 0).leafCount + (args 1).leafCount := by
  simp [leafCount_gate, arithSignature, ArithOp.arity, Fin.sum_univ_two]

private theorem leafCount_mkAdd (F G : Formula (arithSignature C) n) :
    (mkAdd F G).leafCount = F.leafCount + G.leafCount :=
  leafCount_add_gate _

private theorem leafCount_mkMul (F G : Formula (arithSignature C) n) :
    (mkMul F G).leafCount = F.leafCount + G.leafCount :=
  leafCount_mul_gate _

private theorem eval_mkAdd [Add R] [Mul R] (constant : C → R)
    (F G : Formula (arithSignature C) n) (x : Fin n → R) :
    (mkAdd F G).eval (arithInterpretationWith C constant) x =
      F.eval (arithInterpretationWith C constant) x +
        G.eval (arithInterpretationWith C constant) x :=
  eval_gate₂ _ _ _ _

private theorem eval_mkMul [Add R] [Mul R] (constant : C → R)
    (F G : Formula (arithSignature C) n) (x : Fin n → R) :
    (mkMul F G).eval (arithInterpretationWith C constant) x =
      F.eval (arithInterpretationWith C constant) x *
        G.eval (arithInterpretationWith C constant) x :=
  eval_gate₂ _ _ _ _

/-- Result of decomposing a formula `F` around a `1/3`–`2/3` leaf centroid `sub`: semantically
`F ≡ mulFactor * sub + rem` (or `sub + rem` when `mulFactor = none`). -/
private structure CentroidSplit (C : Type v) (n : ℕ) where
  sub : Formula (arithSignature C) n
  mulFactor : Option (Formula (arithSignature C) n)
  rem : Formula (arithSignature C) n

private def heavyIdx (args : Fin 2 → Formula (arithSignature C) n) : Fin 2 :=
  if (args 1).leafCount ≤ (args 0).leafCount then 0 else 1

/-- Walk down the heavier child until finding a subformula `sub` with `3 * sub.leafCount ≤ 2 * L`,
accumulating sibling factors at `.mul` gates into `mulFactor` and zero-specialized siblings into
`rem`. -/
private def splitCentroid [Zero C] (L : ℕ) :
    Formula (arithSignature C) n → CentroidSplit C n
  | .input i => ⟨.input i, none, mkZero⟩
  | .gate (.const c) args => ⟨.gate (.const c) args, none, mkZero⟩
  | .gate .add args =>
    let i := heavyIdx args
    let H := args i
    let S := args (1 - i)
    if 3 * H.leafCount ≤ 2 * L then ⟨H, none, S⟩
    else
      let s := splitCentroid L H
      ⟨s.sub, s.mulFactor, mkAdd s.rem S⟩
  | .gate .mul args =>
    let i := heavyIdx args
    let H := args i
    let S := args (1 - i)
    if 3 * H.leafCount ≤ 2 * L then ⟨H, some S, mkZero⟩
    else
      let s := splitCentroid L H
      ⟨s.sub, some (s.mulFactor.elim S (mkMul · S)), mkMul s.rem S⟩

/-- Size invariants of `splitCentroid`: `sub` lies strictly above `L / 3` and at most `2 * L / 3`,
while `rem` and any `mulFactor` have leaf count bounded by `F.leafCount - sub.leafCount`. -/
private abbrev SplitBounds (L : ℕ) (s : CentroidSplit C n) (m : ℕ) : Prop :=
  L < 3 * s.sub.leafCount ∧
    3 * s.sub.leafCount ≤ 2 * L ∧
    s.sub.leafCount ≤ m ∧
    s.rem.leafCount + s.sub.leafCount ≤ m ∧
    ∀ a, s.mulFactor = some a → a.leafCount + s.sub.leafCount ≤ m

private theorem splitCentroid_bounds [Zero C] {L : ℕ} {F : Formula (arithSignature C) n}
    (hL : 2 ≤ L) (hgt : 2 * L < 3 * F.leafCount) :
    SplitBounds L (splitCentroid L F) F.leafCount := by
  induction F with
  | input _ =>
    simp only [leafCount_input] at hgt
    omega
  | gate op args ih =>
    cases op with
    | const c =>
      simp only [leafCount_gate, arithSignature, ArithOp.arity, ↓reduceIte] at hgt
      omega
    | add | mul =>
      simp only [leafCount_add_gate, leafCount_mul_gate] at hgt ⊢
      dsimp only [splitCentroid, SplitBounds]
      set i := heavyIdx args
      have hord : (args (1 - i)).leafCount ≤ (args i).leafCount ∧
          (args i).leafCount + (args (1 - i)).leafCount =
            (args 0).leafCount + (args 1).leafCount := by
        dsimp only [i, heavyIdx]
        split_ifs <;> simp <;> omega
      have := (args i).one_le_leafCount
      have := (args (1 - i)).one_le_leafCount
      split_ifs with hstop <;> dsimp only
      · first
        | exact ⟨by omega, hstop, by omega, by omega, fun _ h => nomatch h⟩
        | exact ⟨by omega, hstop, by omega, show 1 + _ ≤ _ by omega,
            fun _ ha => Option.some.inj ha ▸ by omega⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ih i (by omega)
        first
        | exact ⟨h1, h2, by omega, (leafCount_mkAdd _ _).symm ▸ by omega, fun a ha => by
            have := h5 a ha
            omega⟩
        | (refine ⟨h1, h2, by omega, (leafCount_mkMul _ _).symm ▸ by omega, ?_⟩
           rintro _ ⟨⟩
           cases hm : (splitCentroid L (args i)).mulFactor <;>
             simp only [Option.elim, leafCount_mkMul]
           · omega
           · have := h5 _ hm
             omega)

/-- Algebraic correctness of `splitCentroid` in any commutative semiring. -/
private theorem eval_splitCentroid [Zero C] [CommSemiring R] (constant : C → R)
    (hzero : constant 0 = 0) {L : ℕ} {F : Formula (arithSignature C) n}
    (hL : 2 ≤ L) (hgt : 2 * L < 3 * F.leafCount) (x : Fin n → R) :
    (match (splitCentroid L F).mulFactor with
      | none => (splitCentroid L F).sub.eval (arithInterpretationWith C constant) x
      | some a =>
          a.eval (arithInterpretationWith C constant) x *
            (splitCentroid L F).sub.eval (arithInterpretationWith C constant) x) +
        (splitCentroid L F).rem.eval (arithInterpretationWith C constant) x =
      F.eval (arithInterpretationWith C constant) x := by
  have hheavy (f : R → R → R) (hf : ∀ a b, f a b = f b a)
      (args : Fin 2 → Formula (arithSignature C) n) :
      f ((args (heavyIdx args)).eval (arithInterpretationWith C constant) x)
        ((args (1 - heavyIdx args)).eval (arithInterpretationWith C constant) x) =
        f ((args 0).eval (arithInterpretationWith C constant) x)
          ((args 1).eval (arithInterpretationWith C constant) x) := by
    dsimp only [heavyIdx]
    split_ifs
    · rfl
    · exact hf _ _
  induction F with
  | input _ =>
    simp only [leafCount_input] at hgt
    omega
  | gate op args ih =>
    cases op with
    | const c =>
      simp only [leafCount_gate, arithSignature, ArithOp.arity, ↓reduceIte] at hgt
      omega
    | add =>
      rw [leafCount_add_gate] at hgt
      rw [eval_gate, arithInterpretationWith_add, ← hheavy (· + ·) add_comm args]
      dsimp only [splitCentroid]
      set i := heavyIdx args
      split_ifs with hstop
      · dsimp only
      · dsimp only
        rw [eval_mkAdd, ← add_assoc, ih i (by omega)]
    | mul =>
      rw [leafCount_mul_gate] at hgt
      rw [eval_gate, arithInterpretationWith_mul, ← hheavy (· * ·) mul_comm args]
      dsimp only [splitCentroid]
      set i := heavyIdx args
      split_ifs with hstop <;> dsimp only
      · simp [mkZero, eval_gate, arithInterpretationWith, hzero, mul_comm]
      · rw [← ih i (by omega)]
        cases (splitCentroid L (args i)).mulFactor <;>
          simp only [Option.elim, eval_mkMul] <;> ring

/-- Every piece produced by `splitCentroid F.leafCount F` on a formula with at least two leaves
has at most `⌊2 * F.leafCount / 3⌋` leaves. -/
private theorem splitCentroid_self_pieces [Zero C] {F : Formula (arithSignature C) n}
    (hF : ¬ F.leafCount ≤ 1) :
    3 * (splitCentroid F.leafCount F).sub.leafCount ≤ 2 * F.leafCount ∧
      3 * (splitCentroid F.leafCount F).rem.leafCount ≤ 2 * F.leafCount ∧
      (∀ a, (splitCentroid F.leafCount F).mulFactor = some a →
        3 * a.leafCount ≤ 2 * F.leafCount) := by
  obtain ⟨h1, h2, _, h4, h5⟩ :=
    splitCentroid_bounds (L := F.leafCount) (F := F) (by omega) (by omega)
  exact ⟨h2, by omega, fun a ha => by
    have := h5 a ha
    omega⟩

/-- Division-free recursive centroid balancing of an arithmetic formula ([Brent1974], §5 Theorem 2,
p. 205; [OpenAI2026ValiantHierarchy], `build/path.tex`, proof of Theorem `thm:full-flat-graph`,
lines 235–245). -/
def brentBalance [Zero C] (F : Formula (arithSignature C) n) : Formula (arithSignature C) n :=
  if hF : F.leafCount ≤ 1 then
    F
  else
    have hpieces := splitCentroid_self_pieces hF
    have _hsub : (splitCentroid F.leafCount F).sub.leafCount < F.leafCount := by
      have := hpieces.1
      omega
    have _hrem : (splitCentroid F.leafCount F).rem.leafCount < F.leafCount := by
      have := hpieces.2.1
      omega
    let g' := brentBalance (splitCentroid F.leafCount F).sub
    let b' := brentBalance (splitCentroid F.leafCount F).rem
    match hm : (splitCentroid F.leafCount F).mulFactor with
    | none => mkAdd g' b'
    | some a =>
      have _ha : a.leafCount < F.leafCount := by
        have := hpieces.2.2 a hm
        omega
      mkAdd (mkMul (brentBalance a) g') b'
termination_by F.leafCount

/-- **Division-free Brent evaluation invariance**: `brentBalance` evaluates identically to `F` in
every commutative semiring whenever the constant symbol `0` is interpreted as `0`. -/
theorem eval_brentBalance [Zero C] [CommSemiring R] (constant : C → R) (hzero : constant 0 = 0)
    (F : Formula (arithSignature C) n) (x : Fin n → R) :
    F.brentBalance.eval (arithInterpretationWith C constant) x =
      F.eval (arithInterpretationWith C constant) x := by
  induction hL : F.leafCount using Nat.strongRecOn generalizing F with
  | ind L ih =>
    subst hL
    unfold brentBalance
    split_ifs with hF
    · rfl
    · obtain ⟨hsub, hrem, hmul⟩ := splitCentroid_self_pieces hF
      have hev := eval_splitCentroid constant hzero (L := F.leafCount) (F := F)
        (by omega) (by omega) x
      have ihs := ih (splitCentroid F.leafCount F).sub.leafCount (by omega) _ rfl
      have ihr := ih (splitCentroid F.leafCount F).rem.leafCount (by omega) _ rfl
      dsimp only
      cases hm : (splitCentroid F.leafCount F).mulFactor with
      | none => simp [eval_mkAdd, ihs, ihr, ← hev, hm]
      | some a =>
        have := hmul a hm
        simp [eval_mkAdd, eval_mkMul, ihs, ihr, ih a.leafCount (by omega) a rfl, ← hev, hm]

/-- **Division-free Brent polynomial equivalence**: over any commutative semiring `K`,
`F.brentBalance` computes the exact same formal `MvPolynomial` as `F`. -/
@[simp] theorem eval_brentBalance_mvPolynomial {K : Type u} [CommSemiring K]
    (F : Formula (arithSignature K) n) :
    F.brentBalance.eval (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X =
      F.eval (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X :=
  eval_brentBalance MvPolynomial.C (map_zero _) F MvPolynomial.X

/-- One step of `brentBalance` adds at most `2` to the maximum balanced depth of its pieces. -/
private theorem depth_brentBalance_step_le [Zero C] {F : Formula (arithSignature C) n} {d : ℕ}
    (hF : ¬ F.leafCount ≤ 1)
    (hsub : (splitCentroid F.leafCount F).sub.brentBalance.depth ≤ d)
    (hrem : (splitCentroid F.leafCount F).rem.brentBalance.depth ≤ d)
    (hmul : ∀ a, (splitCentroid F.leafCount F).mulFactor = some a → a.brentBalance.depth ≤ d) :
    F.brentBalance.depth ≤ d + 2 := by
  have hd (op : ArithOp C) (h : (arithSignature C).Arity op = 2)
      (X Y : Formula (arithSignature C) n) :
      (Formula.gate₂ op h X Y).depth = max X.depth Y.depth + 1 := by
    rw [← depthWith_one, depthWith_gate₂, depthWith_one, depthWith_one]
    rfl
  unfold brentBalance
  rw [dite_eq_right hF]
  dsimp only
  cases hm : (splitCentroid F.leafCount F).mulFactor
  · simp only [mkAdd, hd]
    omega
  · have := hmul _ hm
    simp only [mkAdd, mkMul, hd]
    omega

private theorem depth_brentBalance_le_one_of_leafCount_le_one [Zero C]
    {F : Formula (arithSignature C) n} (hF : F.leafCount ≤ 1) :
    F.brentBalance.depth ≤ 1 := by
  rw [brentBalance, dite_eq_left hF]
  cases F with
  | input _ => simp
  | gate op args =>
    cases op with
    | const _ => simp [depth_gate]
    | add | mul =>
      have := (args 0).one_le_leafCount
      have := (args 1).one_le_leafCount
      simp only [leafCount_add_gate, leafCount_mul_gate] at hF
      omega

/-- **Brent depth bound in leaf count** ([Brent1974], §5 Theorem 2, p. 205;
[OpenAI2026ValiantHierarchy], `build/path.tex`, proof of Theorem `thm:full-flat-graph`,
lines 235–245): the rebalanced division-free formula has depth at most
`4 * Nat.log 2 F.leafCount + 1`. -/
theorem depth_brentBalance_le_of_leafCount [Zero C] (F : Formula (arithSignature C) n) :
    F.brentBalance.depth ≤ 4 * Nat.log 2 F.leafCount + 1 := by
  induction hL : F.leafCount using Nat.strongRecOn generalizing F with
  | ind L ih =>
    subst hL
    by_cases h1 : F.leafCount ≤ 1
    · exact (depth_brentBalance_le_one_of_leafCount_le_one h1).trans (by omega)
    · have hlog_pos : 1 ≤ Nat.log 2 F.leafCount :=
        Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 1 ≤ F.leafCount)
      have hpieces := splitCentroid_self_pieces h1
      have hpiece_le (P : Formula (arithSignature C) n) (hP : 3 * P.leafCount ≤ 2 * F.leafCount) :
          P.brentBalance.depth ≤ 4 * (Nat.log 2 F.leafCount - 1) + 3 := by
        by_cases hP1 : P.leafCount ≤ 1
        · exact (depth_brentBalance_le_one_of_leafCount_le_one hP1).trans (by omega)
        · have hpP := splitCentroid_self_pieces hP1
          have hsubpiece (Q : Formula (arithSignature C) n)
              (hQ : 3 * Q.leafCount ≤ 2 * P.leafCount) :
              Q.brentBalance.depth ≤ 4 * (Nat.log 2 F.leafCount - 1) + 1 := by
            have hlogQ :=
              (Nat.log_mono_right (b := 2) (show Q.leafCount ≤ F.leafCount / 2 by omega)).trans_eq
                (Nat.log_div_base 2 F.leafCount)
            exact (ih Q.leafCount (by omega) Q rfl).trans (by omega)
          exact depth_brentBalance_step_le hP1 (hsubpiece _ hpP.1) (hsubpiece _ hpP.2.1)
            fun a ha => hsubpiece _ (hpP.2.2 a ha)
      exact (depth_brentBalance_step_le h1 (hpiece_le _ hpieces.1) (hpiece_le _ hpieces.2.1)
        fun a ha => hpiece_le _ (hpieces.2.2 a ha)).trans (by omega)

/-- **Division-free Brent formula balancing** ([Brent1974], §5 Theorem 2, p. 205, tree-structured
formula variant with quadratic size; [OpenAI2026ValiantHierarchy], `build/path.tex`, proof of
Theorem `thm:full-flat-graph`, lines 235–245): every arithmetic formula `F` has a division-free
balanced counterpart `F.brentBalance` of depth at most `4 * Nat.log 2 (F.size + 1) + 1`. -/
theorem depth_brentBalance_le [Zero C] (F : Formula (arithSignature C) n) :
    F.brentBalance.depth ≤ 4 * Nat.log 2 (F.size + 1) + 1 := by
  have hle : F.leafCount ≤ F.size + 1 := by
    simpa only [Nat.reduceSub, one_mul] using
      F.leafCount_le (r := 2) (fun op => by cases op <;> simp)
  have := Nat.log_mono_right (b := 2) hle
  exact F.depth_brentBalance_le_of_leafCount.trans (by omega)

/-- Every arithmetic formula has at most `2 * F.leafCount - 1` operation nodes. -/
private theorem size_add_one_le_two_mul_leafCount (F : Formula (arithSignature C) n) :
    F.size + 1 ≤ 2 * F.leafCount := by
  induction F with
  | input _ => simp
  | gate op args ih =>
    cases op with
    | const _ => simp [size_gate, leafCount_gate]
    | add | mul =>
      have := ih 0
      have := ih 1
      simp only [size_gate, leafCount_add_gate, leafCount_mul_gate, arithSignature, ArithOp.arity,
        Fin.sum_univ_two]
      omega

/-- **Quadratic leaf-count bound for division-free Brent balancing**: the rebalanced formula
`F.brentBalance` has at most `F.leafCount ^ 2` leaves. -/
theorem leafCount_brentBalance_le [Zero C] (F : Formula (arithSignature C) n) :
    F.brentBalance.leafCount ≤ F.leafCount ^ 2 := by
  induction hL : F.leafCount using Nat.strongRecOn generalizing F with
  | ind L ih =>
    subst hL
    unfold brentBalance
    split_ifs with hF
    · exact Nat.le_self_pow (by decide) _
    · obtain ⟨h1, h2, h3, h4, h5⟩ :=
        splitCentroid_bounds (L := F.leafCount) (F := F) (by omega) (by omega)
      set g := (splitCentroid F.leafCount F).sub.leafCount
      set d := F.leafCount - g
      have hquad : g ^ 2 + d ^ 2 + d ^ 2 ≤ F.leafCount ^ 2 := by
        have hsq : d ^ 2 ≤ 2 * g * d := by
          simpa only [sq] using Nat.mul_le_mul_right d (show d ≤ 2 * g by omega)
        rw [show F.leafCount = g + d by omega, add_sq]
        omega
      have ih_d (P : Formula (arithSignature C) n) (hP : P.leafCount ≤ d) :
          P.brentBalance.leafCount ≤ d ^ 2 :=
        (ih _ (by omega) P rfl).trans (Nat.pow_le_pow_left hP 2)
      have := ih g (by omega) _ rfl
      have := ih_d (splitCentroid F.leafCount F).rem (by omega)
      dsimp only
      cases hm : (splitCentroid F.leafCount F).mulFactor with
      | none =>
        rw [leafCount_mkAdd]
        omega
      | some a =>
        have := h5 a hm
        have := ih_d a (by omega)
        rw [leafCount_mkAdd, leafCount_mkMul]
        omega

/-- **Quadratic formula-size bound for division-free Brent balancing**: the rebalanced formula
`F.brentBalance` has size satisfying `F.brentBalance.size + 1 ≤ 2 * (F.size + 1) ^ 2`. -/
theorem size_brentBalance_le [Zero C] (F : Formula (arithSignature C) n) :
    F.brentBalance.size + 1 ≤ 2 * (F.size + 1) ^ 2 := by
  have hle : F.leafCount ≤ F.size + 1 := by
    simpa only [Nat.reduceSub, one_mul] using
      F.leafCount_le (r := 2) (fun op => by cases op <;> simp)
  exact (size_add_one_le_two_mul_leafCount F.brentBalance).trans
    (Nat.mul_le_mul_left 2 (F.leafCount_brentBalance_le.trans (Nat.pow_le_pow_left hle 2)))

/-- `splitCentroid` never introduces input variables outside `F.varSupport`. -/
private theorem splitCentroid_varSupport_subset [Zero C] (L : ℕ)
    (F : Formula (arithSignature C) n) :
    (splitCentroid L F).sub.varSupport ⊆ F.varSupport ∧
      (splitCentroid L F).rem.varSupport ⊆ F.varSupport ∧
      ∀ a, (splitCentroid L F).mulFactor = some a → a.varSupport ⊆ F.varSupport := by
  induction F with
  | input _ =>
    exact ⟨Finset.Subset.rfl, (varSupport_mkZero (C := C) (n := n)).symm ▸ Finset.empty_subset _,
      fun _ h => nomatch h⟩
  | gate op args ih =>
    have hsub (d : Fin ((arithSignature C).Arity op)) :
        (args d).varSupport ⊆ (Formula.gate op args).varSupport :=
      Finset.subset_biUnion_of_mem (fun j => (args j).varSupport) (Finset.mem_univ d)
    cases op with
    | const _ =>
      exact ⟨Finset.Subset.rfl, (varSupport_mkZero (C := C) (n := n)).symm ▸ Finset.empty_subset _,
        fun _ h => nomatch h⟩
    | add | mul =>
      dsimp only [splitCentroid]
      set i := heavyIdx args
      split_ifs <;> dsimp only
      · first
        | exact ⟨hsub i, hsub (1 - i), fun _ h => nomatch h⟩
        | exact ⟨hsub i, (varSupport_mkZero (C := C) (n := n)).symm ▸ Finset.empty_subset _,
            fun _ ha => Option.some.inj ha ▸ hsub (1 - i)⟩
      · obtain ⟨i1, i2, i3⟩ := ih i
        refine ⟨i1.trans (hsub i), ?_, ?_⟩
        · simp only [varSupport_mkAdd, varSupport_mkMul]
          exact Finset.union_subset (i2.trans (hsub i)) (hsub (1 - i))
        · first
          | exact fun a ha => (i3 a ha).trans (hsub i)
          | (rintro _ ⟨⟩
             cases hm : (splitCentroid L (args i)).mulFactor with
             | none => exact hsub (1 - i)
             | some a₀ =>
               exact (varSupport_mkMul _ _).symm ▸
                 Finset.union_subset ((i3 a₀ hm).trans (hsub i)) (hsub (1 - i)))

/-- `splitCentroid` preserves syntactic multilinearity and keeps `mulFactor` disjoint from `sub`. -/
private theorem splitCentroid_isSyntacticallyMultilinear [Zero C] (L : ℕ)
    {F : Formula (arithSignature C) n} (hF : F.IsSyntacticallyMultilinear) :
    (splitCentroid L F).sub.IsSyntacticallyMultilinear ∧
      (splitCentroid L F).rem.IsSyntacticallyMultilinear ∧
      ∀ a, (splitCentroid L F).mulFactor = some a →
        a.IsSyntacticallyMultilinear ∧
        Disjoint a.varSupport (splitCentroid L F).sub.varSupport := by
  induction F with
  | input _ => exact ⟨hF, isSM_mkZero, fun _ h => nomatch h⟩
  | gate op args ih =>
    obtain ⟨hop, hargs⟩ := hF
    cases op with
    | const _ => exact ⟨⟨hop, hargs⟩, isSM_mkZero, fun _ h => nomatch h⟩
    | add =>
      dsimp only [splitCentroid]
      set i := heavyIdx args
      split_ifs <;> dsimp only
      · exact ⟨hargs i, hargs (1 - i), fun _ h => nomatch h⟩
      · obtain ⟨i1, i2, i3⟩ := ih i (hargs i)
        exact ⟨i1, isSM_mkAdd i2 (hargs (1 - i)), i3⟩
    | mul =>
      dsimp only [splitCentroid]
      set i := heavyIdx args
      have hdisj : Disjoint (args i).varSupport (args (1 - i)).varSupport :=
        hop rfl (by
          dsimp only [i, heavyIdx]
          split_ifs <;> simp)
      split_ifs <;> dsimp only
      · exact ⟨hargs i, isSM_mkZero, fun _ ha => Option.some.inj ha ▸ ⟨hargs (1 - i), hdisj.symm⟩⟩
      · obtain ⟨s1, s2, s3⟩ := splitCentroid_varSupport_subset L (args i)
        obtain ⟨i1, i2, i3⟩ := ih i (hargs i)
        refine ⟨i1, isSM_mkMul i2 (hargs (1 - i)) (Finset.disjoint_of_subset_left s2 hdisj), ?_⟩
        rintro _ ⟨⟩
        cases hm : (splitCentroid L (args i)).mulFactor with
        | none => exact ⟨hargs (1 - i), Finset.disjoint_of_subset_right s1 hdisj.symm⟩
        | some a₀ =>
          obtain ⟨ha_sm, ha_disj⟩ := i3 a₀ hm
          exact ⟨isSM_mkMul ha_sm (hargs (1 - i)) (Finset.disjoint_of_subset_left (s3 a₀ hm) hdisj),
            (varSupport_mkMul _ _).symm ▸
              Finset.disjoint_union_left.mpr
                ⟨ha_disj, Finset.disjoint_of_subset_right s1 hdisj.symm⟩⟩

/-- `brentBalance` never introduces input variables outside `F.varSupport`. -/
theorem varSupport_brentBalance_subset [Zero C] (F : Formula (arithSignature C) n) :
    F.brentBalance.varSupport ⊆ F.varSupport := by
  induction hL : F.leafCount using Nat.strongRecOn generalizing F with
  | ind L ih =>
    subst hL
    unfold Formula.brentBalance
    split_ifs with hF
    · exact Finset.Subset.rfl
    · obtain ⟨hsub, hrem, hmul⟩ := splitCentroid_self_pieces hF
      obtain ⟨hsub_in, hrem_in, hmul_in⟩ := splitCentroid_varSupport_subset F.leafCount F
      have hg_in := (ih _ (by omega) _ rfl).trans hsub_in
      have hb_in := (ih _ (by omega) _ rfl).trans hrem_in
      dsimp only
      cases hm : (splitCentroid F.leafCount F).mulFactor with
      | none => simp [varSupport_mkAdd, hg_in, hb_in]
      | some a =>
        have := hmul a hm
        simp [varSupport_mkAdd, varSupport_mkMul,
          (ih a.leafCount (by omega) a rfl).trans (hmul_in a hm), hg_in, hb_in]

/-- `brentBalance` preserves `IsSyntacticallyMultilinear` (original direct corollary of the
division-free centroid balancing construction). -/
theorem IsSyntacticallyMultilinear.brentBalance [Zero C] {F : Formula (arithSignature C) n}
    (hF : F.IsSyntacticallyMultilinear) :
    F.brentBalance.IsSyntacticallyMultilinear := by
  induction hL : F.leafCount using Nat.strongRecOn generalizing F hF with
  | ind L ih =>
    subst hL
    unfold Formula.brentBalance
    split_ifs with hF1
    · exact hF
    · obtain ⟨hsub, hrem, hmul⟩ := splitCentroid_self_pieces hF1
      obtain ⟨hsub_sm, hrem_sm, hmul_sm⟩ := splitCentroid_isSyntacticallyMultilinear F.leafCount hF
      have hg_sm := ih _ (by omega) hsub_sm rfl
      have hb_sm := ih _ (by omega) hrem_sm rfl
      dsimp only
      cases hm : (splitCentroid F.leafCount F).mulFactor with
      | none => exact isSM_mkAdd hg_sm hb_sm
      | some a =>
        obtain ⟨ha_sm, ha_disj⟩ := hmul_sm a hm
        have := hmul a hm
        exact isSM_mkAdd (isSM_mkMul (ih a.leafCount (by omega) ha_sm rfl) hg_sm
          (Finset.disjoint_of_subset_left (varSupport_brentBalance_subset a)
            (Finset.disjoint_of_subset_right (varSupport_brentBalance_subset _) ha_disj))) hb_sm

private example :
    let x : Fin 4 → Formula (arithSignature ℤ) 4 := Formula.input
    let F : Formula (arithSignature ℤ) 4 := mkAdd (mkMul (x 0) (x 1)) (mkMul (x 2) (x 3))
    F.brentBalance.IsSyntacticallyMultilinear ∧ F.brentBalance.depth ≤ 9 ∧
      F.brentBalance.leafCount ≤ 16 := by
  intro x F
  have hSM : F.IsSyntacticallyMultilinear :=
    isSM_mkAdd (isSM_mkMul trivial trivial (by simp [x, Formula.varSupport]))
      (isSM_mkMul trivial trivial (by simp [x, Formula.varSupport]))
  exact ⟨hSM.brentBalance, F.depth_brentBalance_le_of_leafCount.trans (by decide),
    F.leafCount_brentBalance_le.trans (by decide)⟩

end Cslib.Circuits.Formula
