/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear.RazMatrix
public import CslibFrontier.Computability.Circuit.Formula.NodeCount
public import CslibFrontier.Computability.Circuit.Unfolding
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Foundations.Data.Matrix.Permanent
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Raz's Superpolynomial Lower Bound for Syntactically Multilinear Formulas (`det` and `perm`)

This module proves Ran Raz's unconditional superpolynomial lower bound [Raz2009] (see also
[Saptharishi2026Survey]): over **every** field `K` (characteristic-free, including `ZMod 2`), every
syntactically multilinear arithmetic formula computing the `n × n` generic determinant
`(detFamily K).poly n` or generic permanent `(permFamily K).poly n` has superpolynomial size
`n ^ Ω(log n)`.

## Architecture

1. **Syntactically multilinear formulas and heavy-spine decomposition:**
   * Reuses syntactic multilinearity for formulas (`Formula.IsSyntacticallyMultilinear`, from
     `SyntacticMultilinear.Formula` via `Formula.DecomposesOver`), proving exact equivalence with
     compiled circuits (`Formula.isSyntacticallyMultilinear_iff_toCircuit`) and preservation under
     tree unfolding of syntactically multilinear circuits
     (`Circuit.IsSyntacticallyMultilinear.toFormula`).
   * Decomposes any syntactically multilinear formula `F` along its heavy multiplication spine
     (`heavyBranches`) into at most `F.size + 1` factored branches, independent of passive-input
     specializations. Every branch either omits at least `L = 2 ^ (4 * r)` active variables or
     satisfies the prefix-halving invariant (`PrefixHalving`), from which greedy threshold chunking
     (`splitAtThreshold`, `extractBuckets`) extracts `r` variable-disjoint factor buckets of size
     at least `L`.
   * Applies `exists_balanced_partition_unbalanced_on_families` to obtain a **single** balanced
     partition `(A, Aᶜ)` of the `2 * m` active variables on which `(razMatrix A Aᶜ _).rank ≤
     (F.size + 1) * 2 ^ (m - 2 ^ r)` holds uniformly across **every** constant assignment to all
     remaining passive inputs (`exists_partition_rank_razMatrix_le`).

2. **All-field `{0, 1}` block-permutation routing for `det` and `perm`:**
   * Constructs the `4 × 4` `{0, 1}` gadget `routedBlock4 y z` having determinant `1 - y * z` and
     permanent `1 + y * z` over every commutative ring, lifts `m` copies to `(4 * m) × (4 * m)`,
     conjugates both rows and columns by a single permutation routing the `2 * m` variables to
     fixed entries `activeEntry m n hmn k = (k, 2 * m + k)` independent of the partition `e`, and
     pads with `I_{n - 4 * m}`. This specializes `(detFamily K).poly n` to `pairedProdPoly K (-1) e`
     and `(permFamily K).poly n` to `pairedProdPoly K 1 e`, each of full rank `2 ^ m`.

3. **Quantitative, asymptotic, `VP`-separation, and `Ω((log n) ^ 2)` depth consequences:**
   * Quantitative lower bounds `2 ^ ((Nat.log 2 (n / 4) / 6) ^ 2 / 4) ≤ F.size` for all `2 ^ 62 ≤ n`
     (`two_pow_log_sq_le_size_of_detFamily`, `two_pow_log_sq_le_size_of_permFamily`).
   * Field-uniform asymptotic superpolynomial lower bounds `n ^ d < F.size` and
     `n ^ d < F.nodeCount` (`exists_forall_pow_lt_size_of_detFamily`,
     `exists_forall_pow_lt_size_of_permFamily`,
     `eventually_pow_lt_size_of_syntacticallyMultilinear_detFamily`,
     `eventually_pow_lt_size_of_syntacticallyMultilinear_permFamily`).
   * Unconditional separation of `VP K` from polynomial-size syntactically multilinear formulas over
     every field (`detFamily_mem_VP_and_not_poly_syntacticallyMultilinear_formula`).
   * Unconditional `Ω((log n) ^ 2)` depth lower bounds for **arbitrary-size** syntactically
     multilinear arithmetic circuits computing `det_n` or `perm_n`
     (`log_sq_lt_depth_of_syntacticallyMultilinear_detFamily`,
     `log_sq_lt_depth_of_syntacticallyMultilinear_permFamily`).

## Main definitions

* `Cslib.Circuits.Formula.arithPoly`.
* `Cslib.Circuits.Arithmetic.evalInactive`, `Cslib.Circuits.Arithmetic.evalSub`.
* `Cslib.Circuits.Arithmetic.routedBlock4`, `Cslib.Circuits.Arithmetic.activeEntry`.

## Main results

* `Cslib.Circuits.Formula.isSyntacticallyMultilinear_iff_toCircuit`,
  `Cslib.Circuits.Circuit.IsSyntacticallyMultilinear.toFormula`.
* `Cslib.Circuits.Arithmetic.exists_partition_rank_razMatrix_le`: master partition rank bound.
* `Cslib.Circuits.Arithmetic.exists_passive_specialization_det_perm`: all-field `{0, 1}` routing.
* `Cslib.Circuits.Arithmetic.two_pow_log_sq_le_size_of_detFamily`,
  `Cslib.Circuits.Arithmetic.two_pow_log_sq_le_size_of_permFamily`: quantitative `n ^ Ω(log n)`
  lower bounds over every field.
* `Cslib.Circuits.Arithmetic.detFamily_mem_VP_and_not_poly_syntacticallyMultilinear_formula`:
  `VP K` vs. syntactically multilinear formulas over every field.
* `Cslib.Circuits.Arithmetic.log_sq_lt_depth_of_syntacticallyMultilinear_detFamily`,
  `Cslib.Circuits.Arithmetic.log_sq_lt_depth_of_syntacticallyMultilinear_permFamily`:
  `Ω((log n) ^ 2)` depth lower bounds for arbitrary-size syntactically multilinear circuits.

## References

* [R. Raz, *Multi-Linear Formulas for Permanent and Determinant are of Super-Polynomial
  Size*][Raz2009]
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey]
-/

public section

open Finset Filter MvPolynomial

namespace Cslib.Circuits

/-! ### Section 1A: Syntactically Multilinear Formulas, Compilation, and Unfolding -/

section FormulaSupport

universe v

variable {σ : Signature.{v}} {N M g : ℕ}

private theorem Program.IsDecomposableAt.wireFormula {p : Program σ N g} {product : σ.Op → Prop}
    (hp : p.IsDecomposableAt product) (w : Wire N g) :
    (p.wireFormula w).DecomposesOver product fun i => {i} := by
  induction p with
  | empty =>
    cases w with
    | input _ => trivial
    | gate k => exact k.elim0
  | gate p line ih =>
    rw [Program.isDecomposableAt_gate_iff] at hp
    refine Wire.lastCases ?_ (fun w => ?_) w
    · rw [Program.wireFormula_gate, Program.gateFormula_gate_last]
      refine ⟨fun hop a b hab => ?_, fun a => ih hp.1 (line.wires a)⟩
      dsimp only
      rw [p.eval_wireFormula, p.eval_wireFormula]
      exact hp.2 hop hab
    · rw [Program.wireFormula_gate_castSucc]
      exact ih hp.1 w

/-- An arithmetic formula is syntactically multilinear if and only if its compiled circuit is. -/
theorem Formula.isSyntacticallyMultilinear_iff_toCircuit {K : Type*}
    (F : Formula (arithSignature K) N) :
    F.IsSyntacticallyMultilinear ↔ F.toCircuit.IsSyntacticallyMultilinear :=
  ⟨Formula.DecomposesOver.isDecomposableAt_toCircuit, fun hc => by
    have h := hc.wireFormula (F.toCircuit.outputs 0)
    change (F.toCircuit.toFormula 0).IsSyntacticallyMultilinear at h
    rwa [F.toFormula_toCircuit] at h⟩

/-- Unfolding any output of a syntactically multilinear circuit yields a syntactically multilinear
formula. -/
theorem Circuit.IsSyntacticallyMultilinear.toFormula {K : Type*}
    {c : Circuit (arithSignature K) N M} (hc : c.IsSyntacticallyMultilinear) (j : Fin M) :
    (c.toFormula j).IsSyntacticallyMultilinear :=
  hc.wireFormula (c.outputs j)

/-- Compiling an arithmetic formula to a circuit preserves its formal polynomial. -/
@[simp] theorem Formula.polynomial_toCircuit {K : Type*} [CommSemiring K]
    (F : Formula (arithSignature K) N) :
    F.toCircuit.polynomial 0 = F.arithPoly :=
  F.eval_toCircuit (arithInterpretationWith K C) X 0

/-- Unfolding an output of an arithmetic circuit to a formula preserves its formal polynomial. -/
@[simp] theorem Circuit.arithPoly_toFormula {K : Type*} [CommSemiring K]
    (c : Circuit (arithSignature K) N M) (j : Fin M) :
    (c.toFormula j).arithPoly = c.polynomial j :=
  c.eval_toFormula j (arithInterpretationWith K C) X

end FormulaSupport

namespace Arithmetic

/-! ### Section 1B: Prefix-Halving Greedy Chunking and Heavy-Spine Formula Decomposition -/

section HeavySpine

/-- Prefix-halving invariant with budget `M`: each head weight `wt x` satisfies `2 * wt x ≤ M` and
the tail satisfies `PrefixHalving (M - wt x) wt xs`. -/
private def PrefixHalving {α : Type*} (M : ℕ) (wt : α → ℕ) : List α → Prop
  | [] => True
  | x :: xs => 2 * wt x ≤ M ∧ PrefixHalving (M - wt x) wt xs

private theorem PrefixHalving.sum_le {α : Type*} {M : ℕ} {wt : α → ℕ} {xs : List α}
    (h : PrefixHalving M wt xs) : (xs.map wt).sum ≤ M := by
  induction xs generalizing M with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := h
    have hrest := ih hxs
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Take the shortest prefix of `xs` whose `wt`-sum is at least `t` (or all of `xs` if its total
weight is `< t`). -/
private def splitAtThreshold {α : Type*} (wt : α → ℕ) : ℕ → List α → List α × List α
  | 0, xs => ([], xs)
  | _ + 1, [] => ([], [])
  | t + 1, x :: xs =>
      if t + 1 ≤ wt x then
        ([x], xs)
      else
        let p := splitAtThreshold wt (t + 1 - wt x) xs
        (x :: p.1, p.2)

private theorem splitAtThreshold_append {α : Type*} (wt : α → ℕ) :
    ∀ (t : ℕ) (xs : List α), (splitAtThreshold wt t xs).1 ++ (splitAtThreshold wt t xs).2 = xs
  | 0, xs => by simp [splitAtThreshold]
  | _ + 1, [] => by simp [splitAtThreshold]
  | t + 1, x :: xs => by
    simp only [splitAtThreshold]
    split_ifs
    · rfl
    · simp [splitAtThreshold_append wt (t + 1 - wt x) xs]

private theorem splitAtThreshold_sum_ge {α : Type*} (wt : α → ℕ) :
    ∀ {t : ℕ} {xs : List α}, t ≤ (xs.map wt).sum →
      t ≤ ((splitAtThreshold wt t xs).1.map wt).sum
  | 0, _, _ => Nat.zero_le _
  | _ + 1, [], h => by simp at h
  | t + 1, x :: xs, h => by
    simp only [List.map_cons, List.sum_cons] at h
    simp only [splitAtThreshold]
    split_ifs with hx
    · simpa using hx
    · have hih := splitAtThreshold_sum_ge wt (t := t + 1 - wt x) (xs := xs) (by omega)
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem splitAtThreshold_halving {α : Type*} (wt : α → ℕ) :
    ∀ {M t : ℕ} {xs : List α}, 1 ≤ t → PrefixHalving M wt xs →
      let p := splitAtThreshold wt t xs
      2 * (p.1.map wt).sum ≤ M + t ∧ PrefixHalving (M - (p.1.map wt).sum) wt p.2
  | M, 0, _, ht, _ => absurd ht (by decide)
  | M, _ + 1, [], _, _ => by simp [splitAtThreshold, PrefixHalving]
  | M, t + 1, x :: xs, _, ⟨hx, hxs⟩ => by
    dsimp only [splitAtThreshold]
    split_ifs with htx
    · refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        omega
      · simpa using hxs
    · have ht' : 1 ≤ t + 1 - wt x := by omega
      obtain ⟨h2, hph⟩ := splitAtThreshold_halving wt ht' hxs
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        omega
      · simp only [List.map_cons, List.sum_cons]
        have heq : M - wt x - ((splitAtThreshold wt (t + 1 - wt x) xs).1.map wt).sum =
            M - (wt x + ((splitAtThreshold wt (t + 1 - wt x) xs).1.map wt).sum) := by omega
        rwa [← heq]

/-- Extract `k` consecutive chunks of weight `≥ L` together with the remaining suffix. -/
private def extractBuckets {α : Type*} (wt : α → ℕ) (L : ℕ) : ℕ → List α → List (List α) × List α
  | 0, xs => ([], xs)
  | k + 1, xs =>
      let p := splitAtThreshold wt L xs
      let q := extractBuckets wt L k p.2
      (p.1 :: q.1, q.2)

private theorem extractBuckets_spec {α : Type*} (wt : α → ℕ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ (k : ℕ) {M : ℕ} {xs : List α},
      PrefixHalving M wt xs →
      M ≤ (xs.map wt).sum + L →
      (2 ^ (k + 2) - 1) * L ≤ M →
      let q := extractBuckets wt L k xs
      q.1.length = k ∧ q.1.flatten ++ q.2 = xs ∧ ∀ b ∈ q.1, L ≤ (b.map wt).sum
  | 0, _, xs, _, _, _ => ⟨rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | k + 1, M, xs, hph, hsum, hM => by
    dsimp only [extractBuckets]
    let p := splitAtThreshold wt L xs
    rw [show k + 1 + 2 = k + 3 by omega] at hM
    have hpow_ge : 8 ≤ 2 ^ (k + 3) := by
      have : 2 ^ 3 ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h2L_le_M : 2 * L ≤ M := by
      have : 7 * L ≤ (2 ^ (k + 3) - 1) * L := Nat.mul_le_mul_right L (by omega)
      omega
    have hL_xs : L ≤ (xs.map wt).sum := by omega
    have hb_ge : L ≤ (p.1.map wt).sum := splitAtThreshold_sum_ge wt hL_xs
    have hap : p.1 ++ p.2 = xs := splitAtThreshold_append wt L xs
    have hsum_split : (p.1.map wt).sum + (p.2.map wt).sum = (xs.map wt).sum := by
      rw [← List.sum_append, ← List.map_append, hap]
    have hb_le_M : (p.1.map wt).sum ≤ M := by
      have := hph.sum_le
      omega
    obtain ⟨h2b, hph2⟩ := splitAtThreshold_halving wt hL hph
    change 2 * (p.1.map wt).sum ≤ M + L at h2b
    let M' := M - (p.1.map wt).sum
    change PrefixHalving M' wt p.2 at hph2
    have hM'_sum : M' ≤ (p.2.map wt).sum + L := by
      dsimp only [M']
      omega
    have hM'_ge : (2 ^ (k + 2) - 1) * L ≤ M' := by
      have h2M' : M ≤ 2 * M' + L := by
        dsimp only [M']
        omega
      have hpow2 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by
        rw [show k + 3 = (k + 2) + 1 by omega, pow_succ']
      have hk2_pos : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
      have hcoef : 2 * (2 ^ (k + 2) - 1) + 1 = 2 ^ (k + 3) - 1 := by omega
      have hmul2 : 2 * ((2 ^ (k + 2) - 1) * L) + L = (2 ^ (k + 3) - 1) * L := by
        calc 2 * ((2 ^ (k + 2) - 1) * L) + L
            = (2 * (2 ^ (k + 2) - 1) + 1) * L := by ring
          _ = (2 ^ (k + 3) - 1) * L := by rw [hcoef]
      linarith
    obtain ⟨hlen, hflat, hall⟩ := extractBuckets_spec wt hL k hph2 hM'_sum hM'_ge
    refine ⟨by simp only [List.length_cons]; exact congrArg (· + 1) hlen, ?_, ?_⟩
    · rw [List.flatten_cons, List.append_assoc, hflat, hap]
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hb_ge
      · exact hall b hb'

/-- Active-variable scope of `F` with respect to an active-entry map `w : Fin (2 * m) → Fin N`. -/
private def activeScope {K : Type*} {m N : ℕ} (w : Fin (2 * m) → Fin N)
    (F : Formula (arithSignature K) N) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun k => w k ∈ F.varSupport

/-- Input specialization sending `w k` to `X k` and every passive coordinate `u ∉ Set.range w` to
the constant `C (c u)`. -/
@[expose] noncomputable def evalInactive {K : Type*} [CommSemiring K] {m N : ℕ}
    (w : Fin (2 * m) → Fin N) (c : Fin N → K) (u : Fin N) : MvPolynomial (Fin (2 * m)) K :=
  Function.extend w X (fun v => C (c v)) u

/-- Evaluating `evalInactive` at an active coordinate `w k` returns the variable `X k`. -/
theorem evalInactive_apply_active {K : Type*} [CommSemiring K] {m N : ℕ}
    {w : Fin (2 * m) → Fin N} (hw : Function.Injective w) (c : Fin N → K) (k : Fin (2 * m)) :
    evalInactive w c (w k) = X k :=
  hw.extend_apply X (fun v => C (c v)) k

/-- Evaluating `evalInactive` outside the range of `w` returns the constant `C (c u)`. -/
theorem evalInactive_apply_inactive {K : Type*} [CommSemiring K] {m N : ℕ}
    {w : Fin (2 * m) → Fin N} (c : Fin N → K) {u : Fin N} (hu : ∀ k, w k ≠ u) :
    evalInactive w c u = C (c u) :=
  Function.extend_apply' X (fun v => C (c v)) u (not_exists.2 hu)

/-- Polynomial in `MvPolynomial (Fin (2 * m)) K` computed by `G` after specializing passive inputs
by `c`. -/
@[expose] noncomputable def evalSub {K : Type*} [CommSemiring K] {m N : ℕ}
    (w : Fin (2 * m) → Fin N) (c : Fin N → K) (G : Formula (arithSignature K) N) :
    MvPolynomial (Fin (2 * m)) K :=
  G.eval (arithInterpretationWith K C) (evalInactive w c)

/-- Specializing a formula's inputs via `evalSub` agrees with applying `aeval (evalInactive w c)` to
its formal polynomial `F.arithPoly`. -/
theorem evalSub_eq_aeval_arithPoly {K : Type*} [CommSemiring K] {m N : ℕ}
    (w : Fin (2 * m) → Fin N) (c : Fin N → K) (F : Formula (arithSignature K) N) :
    evalSub w c F = aeval (evalInactive w c) F.arithPoly := by
  rw [← F.polynomial_toCircuit, F.toCircuit.aeval_polynomial_mvPolynomial, F.eval_toCircuit]
  rfl

private theorem activeScope_child_subset {K : Type*} {m N : ℕ} (w : Fin (2 * m) → Fin N)
    (op : (arithSignature K).Op)
    (args : Fin ((arithSignature K).Arity op) → Formula (arithSignature K) N)
    (a : Fin ((arithSignature K).Arity op)) :
    activeScope w (args a) ⊆ activeScope w (.gate op args) := by
  intro k hk
  rw [activeScope, Finset.mem_filter] at hk ⊢
  refine ⟨Finset.mem_univ k, ?_⟩
  simp only [Formula.varSupport, Formula.eval_gate, supportInterpretation, Finset.mem_biUnion]
  exact ⟨a, Finset.mem_univ a, hk.2⟩

private theorem vars_evalSub_subset {K : Type*} [CommSemiring K] {m N : ℕ}
    {w : Fin (2 * m) → Fin N} (hw : Function.Injective w) (c : Fin N → K)
    (G : Formula (arithSignature K) N) :
    (evalSub w c G).vars ⊆ activeScope w G := by
  induction G with
  | input u =>
    simp only [evalSub, Formula.eval_input]
    by_cases hex : ∃ k, w k = u
    · obtain ⟨k, rfl⟩ := hex
      rw [evalInactive_apply_active hw]
      intro v hv
      obtain ⟨d, hd, hvd⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp hv
      rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hd
      by_cases hdeq : Finsupp.single k 1 = d
      · subst hdeq
        have hvk : v = k := by
          by_contra hne
          exact Finsupp.mem_support_iff.mp hvd (by simp [Ne.symm hne])
        subst hvk
        simp [activeScope, Formula.varSupport]
      · rw [ite_eq_right (Ne.symm hdeq)] at hd
        exact absurd rfl hd
    · rw [evalInactive_apply_inactive c fun k hk => hex ⟨k, hk⟩, MvPolynomial.vars_C]
      exact Finset.empty_subset _
  | gate op args ih =>
    cases op with
    | add =>
      exact (MvPolynomial.vars_add_subset _ _).trans
        (Finset.union_subset ((ih 0).trans (activeScope_child_subset w .add args 0))
          ((ih 1).trans (activeScope_child_subset w .add args 1)))
    | mul =>
      exact (MvPolynomial.vars_mul _ _).trans
        (Finset.union_subset ((ih 0).trans (activeScope_child_subset w .mul args 0))
          ((ih 1).trans (activeScope_child_subset w .mul args 1)))
    | const a =>
      simp [evalSub, arithInterpretationWith]

/-- Heavy-spine decomposition of an arithmetic formula `F`: expands `.add` gates and steps into the
heavier child (measured by `activeScope w`) at every `.mul` gate, pushing the lighter child onto
the branch's side-factor list in top-down order. -/
private def heavyBranches {K : Type*} {m N : ℕ} (w : Fin (2 * m) → Fin N) :
    Formula (arithSignature K) N →
      List (Formula (arithSignature K) N × List (Formula (arithSignature K) N))
  | .input u => [(.input u, [])]
  | .gate (.const a) args => [(.gate (.const a) args, [])]
  | .gate .add args => heavyBranches w (args 0) ++ heavyBranches w (args 1)
  | .gate .mul args =>
      if (activeScope w (args 1)).card ≤ (activeScope w (args 0)).card then
        (heavyBranches w (args 0)).map fun b => (b.1, args 1 :: b.2)
      else
        (heavyBranches w (args 1)).map fun b => (b.1, args 0 :: b.2)

private def listScope {K : Type*} {m N : ℕ} (w : Fin (2 * m) → Fin N) :
    List (Formula (arithSignature K) N) → Finset (Fin (2 * m))
  | [] => ∅
  | G :: Gs => activeScope w G ∪ listScope w Gs

private theorem listScope_append {K : Type*} {m N : ℕ} (w : Fin (2 * m) → Fin N)
    (xs ys : List (Formula (arithSignature K) N)) :
    listScope w (xs ++ ys) = listScope w xs ∪ listScope w ys := by
  induction xs with
  | nil => simp [listScope]
  | cons x xs ih => simp [listScope, ih, Finset.union_assoc]

private theorem listScope_mem_subset {K : Type*} {m N : ℕ} (w : Fin (2 * m) → Fin N) :
    ∀ {xs : List (Formula (arithSignature K) N)} {G : Formula (arithSignature K) N},
      G ∈ xs → activeScope w G ⊆ listScope w xs
  | [], _, h => absurd h List.not_mem_nil
  | _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Finset.subset_union_left
    · exact (listScope_mem_subset w h').trans Finset.subset_union_right

private theorem mem_of_mem_listScope {K : Type*} {m N : ℕ} (w : Fin (2 * m) → Fin N) :
    ∀ {xs : List (Formula (arithSignature K) N)} {k : Fin (2 * m)},
      k ∈ listScope w xs → ∃ G ∈ xs, k ∈ activeScope w G
  | [], _, hk => by simp [listScope] at hk
  | X :: Xs, _, hk => by
    rcases Finset.mem_union.mp hk with hx | hxs
    · exact ⟨X, List.mem_cons_self, hx⟩
    · obtain ⟨G, hG, hkG⟩ := mem_of_mem_listScope w hxs
      exact ⟨G, List.mem_cons_of_mem _ hG, hkG⟩

private theorem card_listScope_eq_sum {K : Type*} {m N : ℕ} (w : Fin (2 * m) → Fin N) :
    ∀ {xs : List (Formula (arithSignature K) N)},
      xs.Pairwise (fun G₁ G₂ => Disjoint (activeScope w G₁) (activeScope w G₂)) →
      (listScope w xs).card = (xs.map fun G => (activeScope w G).card).sum
  | [], _ => rfl
  | G :: Gs, hpw => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    have hdisj : Disjoint (activeScope w G) (listScope w Gs) := by
      rw [Finset.disjoint_left]
      intro k hkG hkGs
      obtain ⟨H, hH, hkH⟩ := mem_of_mem_listScope w hkGs
      exact Finset.disjoint_left.mp (hhead H hH) hkG hkH
    simp only [listScope, Finset.card_union_of_disjoint hdisj, List.map_cons, List.sum_cons,
      card_listScope_eq_sum w htail]

private theorem vars_listProd_subset {K : Type*} [CommSemiring K] {m N : ℕ}
    {w : Fin (2 * m) → Fin N} (hw : Function.Injective w) (c : Fin N → K) :
    ∀ xs : List (Formula (arithSignature K) N),
      ((xs.map (evalSub w c)).prod).vars ⊆ listScope w xs
  | [] => by simp [listScope]
  | G :: Gs => by
    simp only [List.map_cons, List.prod_cons, listScope]
    exact (MvPolynomial.vars_mul _ _).trans
      (Finset.union_subset_union (vars_evalSub_subset hw c G) (vars_listProd_subset hw c Gs))

private noncomputable def branchPoly {K : Type*} [CommSemiring K] {m N : ℕ}
    (w : Fin (2 * m) → Fin N) (c : Fin N → K)
    (b : Formula (arithSignature K) N × List (Formula (arithSignature K) N)) :
    MvPolynomial (Fin (2 * m)) K :=
  evalSub w c b.1 * (b.2.map (evalSub w c)).prod

/-- Branch invariant preserved by `heavyBranches`. -/
private def BranchSpec {K : Type*} {m N : ℕ} (w : Fin (2 * m) → Fin N)
    (F : Formula (arithSignature K) N)
    (b : Formula (arithSignature K) N × List (Formula (arithSignature K) N)) : Prop :=
  (activeScope w b.1).card ≤ 1 ∧
  activeScope w b.1 ∪ listScope w b.2 ⊆ activeScope w F ∧
  (b.1 :: b.2).Pairwise (fun G₁ G₂ => Disjoint (activeScope w G₁) (activeScope w G₂)) ∧
  ∀ M : ℕ, (activeScope w F).card ≤ M →
    PrefixHalving M (fun G => (activeScope w G).card) b.2

private theorem sum_map_branchPoly_cons {K : Type*} [CommSemiring K] {m N : ℕ}
    (w : Fin (2 * m) → Fin N) (c : Fin N → K) (G : Formula (arithSignature K) N)
    (xs : List (Formula (arithSignature K) N × List (Formula (arithSignature K) N))) :
    (xs.map fun b => branchPoly w c (b.1, G :: b.2)).sum =
      (xs.map (branchPoly w c)).sum * evalSub w c G := by
  induction xs with
  | nil => simp
  | cons b xs ihs =>
    rw [List.map_cons, List.sum_cons, ihs, List.map_cons, List.sum_cons]
    dsimp only [branchPoly]
    rw [List.map_cons, List.prod_cons]
    ring

private theorem branchSpec_mul_step {K : Type*} {m N : ℕ} (w : Fin (2 * m) → Fin N)
    (args : Fin 2 → Formula (arithSignature K) N) (dH dL : Fin 2)
    (hdisjHL : Disjoint (activeScope w (args dH)) (activeScope w (args dL)))
    (hleHL : (activeScope w (args dL)).card ≤ (activeScope w (args dH)).card)
    (hsumHL : (activeScope w (args dH)).card + (activeScope w (args dL)).card =
      (activeScope w (.gate .mul args)).card)
    {b : Formula (arithSignature K) N × List (Formula (arithSignature K) N)}
    (hb : BranchSpec w (args dH) b) :
    BranchSpec w (.gate .mul args) (b.1, args dL :: b.2) := by
  obtain ⟨hc1, hsc, hpw, hph⟩ := hb
  have hb1_sub : activeScope w b.1 ⊆ activeScope w (args dH) :=
    Finset.subset_union_left.trans hsc
  have hb2_sub : listScope w b.2 ⊆ activeScope w (args dH) :=
    Finset.subset_union_right.trans hsc
  have hmem_sub : ∀ G ∈ b.2, activeScope w G ⊆ activeScope w (args dH) :=
    fun G hG => (listScope_mem_subset w hG).trans hb2_sub
  refine ⟨hc1, ?_, ?_, ?_⟩
  · dsimp only [listScope]
    exact Finset.union_subset (hb1_sub.trans (activeScope_child_subset w .mul args dH))
      (Finset.union_subset (activeScope_child_subset w .mul args dL)
        (hb2_sub.trans (activeScope_child_subset w .mul args dH)))
  · obtain ⟨hpw1, hpw2⟩ := List.pairwise_cons.mp hpw
    rw [List.pairwise_cons]
    refine ⟨fun G hG => ?_, List.pairwise_cons.mpr ⟨fun G hG => ?_, hpw2⟩⟩
    · rcases List.mem_cons.mp hG with rfl | hG2
      · exact Finset.disjoint_of_subset_left hb1_sub hdisjHL
      · exact hpw1 G hG2
    · exact Finset.disjoint_of_subset_right (hmem_sub G hG) hdisjHL.symm
  · intro M hM
    dsimp only [PrefixHalving]
    exact ⟨by omega, hph (M - (activeScope w (args dL)).card) (by omega)⟩

private theorem heavyBranches_spec_mul {K : Type*} [CommSemiring K] {m N : ℕ}
    {w : Fin (2 * m) → Fin N} (args : Fin 2 → Formula (arithSignature K) N)
    (hop : Pairwise fun a b => Disjoint (args a).varSupport (args b).varSupport)
    (ih0 : (heavyBranches w (args 0)).length ≤ (args 0).size + 1 ∧
      (∀ c : Fin N → K,
        evalSub w c (args 0) = ((heavyBranches w (args 0)).map (branchPoly w c)).sum) ∧
      ∀ b ∈ heavyBranches w (args 0), BranchSpec w (args 0) b)
    (ih1 : (heavyBranches w (args 1)).length ≤ (args 1).size + 1 ∧
      (∀ c : Fin N → K,
        evalSub w c (args 1) = ((heavyBranches w (args 1)).map (branchPoly w c)).sum) ∧
      ∀ b ∈ heavyBranches w (args 1), BranchSpec w (args 1) b) :
    (heavyBranches w (.gate .mul args)).length ≤
      (Formula.gate (σ := arithSignature K) .mul args).size + 1 ∧
    (∀ c : Fin N → K,
      evalSub w c (.gate .mul args) =
        ((heavyBranches w (.gate .mul args)).map (branchPoly w c)).sum) ∧
    ∀ b ∈ heavyBranches w (.gate .mul args), BranchSpec w (.gate .mul args) b := by
  obtain ⟨hlen0, heval0, hbr0⟩ := ih0
  obtain ⟨hlen1, heval1, hbr1⟩ := ih1
  have hsize_sum : (∑ j : Fin 2, (args j).size) = (args 0).size + (args 1).size :=
    Fin.sum_univ_two _
  have hdisj01 : Disjoint (activeScope w (args 0)) (activeScope w (args 1)) := by
    have hd := hop (show (0 : Fin 2) ≠ 1 by decide)
    rw [Finset.disjoint_left]
    intro k hk0 hk1
    simp only [activeScope, Finset.mem_filter, Finset.mem_univ, true_and] at hk0 hk1
    exact Finset.disjoint_left.mp hd hk0 hk1
  have hscope_mul :
      activeScope w (.gate .mul args) = activeScope w (args 0) ∪ activeScope w (args 1) := by
    ext k
    simp [activeScope, Formula.varSupport, supportInterpretation, Fin.exists_fin_two]
  have hcard_mul : (activeScope w (.gate .mul args)).card =
      (activeScope w (args 0)).card + (activeScope w (args 1)).card := by
    rw [hscope_mul, Finset.card_union_of_disjoint hdisj01]
  dsimp only [heavyBranches]
  split_ifs with hcmp
  · refine ⟨?_, fun c => ?_, fun b' hb' => ?_⟩
    · simp only [List.length_map, Formula.size_gate, hsize_sum]
      omega
    · rw [List.map_map, Function.comp_def, sum_map_branchPoly_cons, ← heval0 c]
      rfl
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
      exact branchSpec_mul_step w args 0 1 hdisj01 hcmp hcard_mul.symm (hbr0 b hb)
  · refine ⟨?_, fun c => ?_, fun b' hb' => ?_⟩
    · simp only [List.length_map, Formula.size_gate, hsize_sum]
      omega
    · rw [List.map_map, Function.comp_def, sum_map_branchPoly_cons, ← heval1 c,
        mul_comm (evalSub w c (args 1)) (evalSub w c (args 0))]
      rfl
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
      exact branchSpec_mul_step w args 1 0 hdisj01.symm (by omega) (by omega) (hbr1 b hb)

private theorem heavyBranches_spec {K : Type*} [CommSemiring K] {m N : ℕ}
    {w : Fin (2 * m) → Fin N} (hw : Function.Injective w)
    (F : Formula (arithSignature K) N) (hF : F.IsSyntacticallyMultilinear) :
    (heavyBranches w F).length ≤ F.size + 1 ∧
    (∀ c : Fin N → K, evalSub w c F = ((heavyBranches w F).map (branchPoly w c)).sum) ∧
    ∀ b ∈ heavyBranches w F, BranchSpec w F b := by
  induction F with
  | input u =>
    refine ⟨by simp [heavyBranches], fun c => by simp [heavyBranches, branchPoly], ?_⟩
    intro b hb
    rcases List.mem_singleton.mp hb with rfl
    refine ⟨?_, by simp [listScope], by simp, fun _ _ => trivial⟩
    refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
    simp only [activeScope, Formula.varSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Formula.eval_input, Finset.mem_singleton] at hk₁ hk₂
    exact hw (hk₁.trans hk₂.symm)
  | gate op args ih =>
    obtain ⟨hop, hargs⟩ := hF
    cases op with
    | const a =>
      refine ⟨by simp [heavyBranches, Formula.size_gate],
        fun c => by simp [heavyBranches, branchPoly], ?_⟩
      intro b hb
      rcases List.mem_singleton.mp hb with rfl
      have hempty : activeScope w (.gate (.const a) args) = ∅ := by
        ext k
        simp [activeScope, Formula.varSupport, supportInterpretation]
      exact ⟨by simp [hempty], by simp [listScope], by simp, fun _ _ => trivial⟩
    | add =>
      obtain ⟨hlen0, heval0, hbr0⟩ := ih 0 (hargs 0)
      obtain ⟨hlen1, heval1, hbr1⟩ := ih 1 (hargs 1)
      have hsize_sum : (∑ j : Fin 2, (args j).size) = (args 0).size + (args 1).size :=
        Fin.sum_univ_two _
      refine ⟨?_, fun c => ?_, fun b hb => ?_⟩
      · simp only [heavyBranches, List.length_append, Formula.size_gate, hsize_sum]
        omega
      · simp only [heavyBranches, List.map_append, List.sum_append, ← heval0 c, ← heval1 c,
          evalSub, Formula.eval_gate, arithInterpretationWith]
      · simp only [heavyBranches, List.mem_append] at hb
        rcases hb with hb0 | hb1
        · obtain ⟨hc1, hsc, hpw, hph⟩ := hbr0 b hb0
          have hsub := activeScope_child_subset w .add args 0
          exact ⟨hc1, hsc.trans hsub, hpw,
            fun M hM => hph M ((Finset.card_le_card hsub).trans hM)⟩
        · obtain ⟨hc1, hsc, hpw, hph⟩ := hbr1 b hb1
          have hsub := activeScope_child_subset w .add args 1
          exact ⟨hc1, hsc.trans hsub, hpw,
            fun M hM => hph M ((Finset.card_le_card hsub).trans hM)⟩
    | mul =>
      exact heavyBranches_spec_mul args (hop rfl) (ih 0 (hargs 0)) (ih 1 (hargs 1))

private theorem disjoint_listScope_of_pairwise_append {K : Type*} {m N : ℕ}
    (w : Fin (2 * m) → Fin N) {xs ys : List (Formula (arithSignature K) N)}
    (hpw : (xs ++ ys).Pairwise (fun G₁ G₂ => Disjoint (activeScope w G₁) (activeScope w G₂))) :
    Disjoint (listScope w xs) (listScope w ys) := by
  obtain ⟨_, _, hrel⟩ := List.pairwise_append.mp hpw
  rw [Finset.disjoint_left]
  intro k hkx hky
  obtain ⟨G₁, hG₁, hk₁⟩ := mem_of_mem_listScope w hkx
  obtain ⟨G₂, hG₂, hk₂⟩ := mem_of_mem_listScope w hky
  exact Finset.disjoint_left.mp (hrel G₁ hG₁ G₂ hG₂) hk₁ hk₂

private theorem listScope_subset_flatten {K : Type*} {m N : ℕ}
    (w : Fin (2 * m) → Fin N) :
    ∀ {zs : List (List (Formula (arithSignature K) N))} {ch : List (Formula (arithSignature K) N)},
      ch ∈ zs → listScope w ch ⊆ listScope w zs.flatten
  | [], _, hch => absurd hch List.not_mem_nil
  | _ :: _, _, hch => by
    intro x hx
    rw [List.flatten_cons, listScope_append]
    rcases List.mem_cons.mp hch with rfl | hYs
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (listScope_subset_flatten w hYs hx)

private theorem pairwise_of_mem_of_flatten {K : Type*} {m N : ℕ}
    (w : Fin (2 * m) → Fin N) :
    ∀ {zs : List (List (Formula (arithSignature K) N))} {ch : List (Formula (arithSignature K) N)},
      ch ∈ zs →
      zs.flatten.Pairwise (fun G₁ G₂ => Disjoint (activeScope w G₁) (activeScope w G₂)) →
      ch.Pairwise (fun G₁ G₂ => Disjoint (activeScope w G₁) (activeScope w G₂))
  | [], _, hch, _ => absurd hch List.not_mem_nil
  | _ :: _, _, hch, hzs => by
    rw [List.flatten_cons] at hzs
    obtain ⟨hhead, htail, _⟩ := List.pairwise_append.mp hzs
    rcases List.mem_cons.mp hch with rfl | hZs
    · exact hhead
    · exact pairwise_of_mem_of_flatten w hZs htail

private theorem disjoint_listScope_of_lt {K : Type*} {m N : ℕ}
    (w : Fin (2 * m) → Fin N) :
    ∀ (cs : List (List (Formula (arithSignature K) N))),
      cs.flatten.Pairwise (fun G₁ G₂ => Disjoint (activeScope w G₁) (activeScope w G₂)) →
      ∀ (a b : ℕ) (ha : a < cs.length) (hb : b < cs.length), a < b →
        Disjoint (listScope w cs[a]) (listScope w cs[b])
  | [], _, a, _, ha, _, _ => by simp at ha
  | ch :: cs, hcs, a, b, ha, hb, hab => by
    rw [List.flatten_cons] at hcs
    obtain ⟨_, htail, _⟩ := List.pairwise_append.mp hcs
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        have hb' : b' < cs.length := Nat.lt_of_succ_lt_succ hb
        have hdisj_head := disjoint_listScope_of_pairwise_append w hcs
        have hsub_b : listScope w (cs[b']'hb') ⊆ listScope w cs.flatten :=
          listScope_subset_flatten w (List.getElem_mem hb')
        exact Finset.disjoint_of_subset_right hsub_b hdisj_head
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        exact disjoint_listScope_of_lt w cs htail a' b'
          (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
          (Nat.lt_of_succ_lt_succ hab)

private def dummyBucket (L m r : ℕ) (j : Fin r) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun k => j.val * L ≤ k.val ∧ k.val < (j.val + 1) * L

private theorem pairwise_disjoint_dummyBucket (L m r : ℕ) :
    Pairwise fun j₁ j₂ => Disjoint (dummyBucket L m r j₁) (dummyBucket L m r j₂) := by
  intro j₁ j₂ hne
  have hval : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  simp only [dummyBucket, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
  rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
  · have : (j₁.val + 1) * L ≤ j₂.val * L := Nat.mul_le_mul_right L hlt
    omega
  · have : (j₂.val + 1) * L ≤ j₁.val * L := Nat.mul_le_mul_right L hgt
    omega

private theorem card_dummyBucket_ge {L m r : ℕ} (hrL : r * L ≤ 2 * m) (j : Fin r) :
    L ≤ (dummyBucket L m r j).card := by
  let emb : Fin L → Fin (2 * m) := fun t =>
    ⟨j.val * L + t.val, by
      have hj : (j.val + 1) * L ≤ r * L := Nat.mul_le_mul_right L j.isLt
      have : j.val * L + t.val < (j.val + 1) * L := by
        rw [Nat.add_one_mul]
        omega
      omega⟩
  have hemb_maps : ∀ t ∈ (Finset.univ : Finset (Fin L)), emb t ∈ dummyBucket L m r j := by
    intro t _
    simp only [dummyBucket, emb, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.add_one_mul]
    omega
  have hemb_inj : Set.InjOn emb ↑(Finset.univ : Finset (Fin L)) := by
    intro t₁ _ t₂ _ heq
    have hv := congrArg Fin.val heq
    dsimp only [emb] at hv
    exact Fin.ext (by omega)
  simpa using Finset.card_le_card_of_injOn emb hemb_maps hemb_inj

private def isShortBranch {K : Type*} {m N : ℕ} (w : Fin (2 * m) → Fin N) (L : ℕ)
    (b : Formula (arithSignature K) N × List (Formula (arithSignature K) N)) : Bool :=
  decide (L ≤ (Finset.univ \ (activeScope w b.1 ∪ listScope w b.2)).card)

private def branchBucket {K : Type*} {m N : ℕ} (w : Fin (2 * m) → Fin N) (L r : ℕ)
    (b : Formula (arithSignature K) N × List (Formula (arithSignature K) N)) (j : Fin r) :
    Finset (Fin (2 * m)) :=
  if isShortBranch w L b then
    dummyBucket L m r j
  else
    listScope w (((extractBuckets (fun G => (activeScope w G).card) L r b.2).1[j.val]?).getD [])

private theorem extractBuckets_of_not_isShortBranch {K : Type*} {m N L r : ℕ}
    (w : Fin (2 * m) → Fin N) (hL1 : 1 ≤ L) (hbudget : (2 ^ (r + 2) - 1) * L ≤ 2 * m)
    {b : Formula (arithSignature K) N × List (Formula (arithSignature K) N)}
    (hb1 : (activeScope w b.1).card ≤ 1)
    (hpw : (b.1 :: b.2).Pairwise (fun G₁ G₂ => Disjoint (activeScope w G₁) (activeScope w G₂)))
    (hph : PrefixHalving (2 * m) (fun G => (activeScope w G).card) b.2)
    (hnot : isShortBranch w L b = false) :
    let q := extractBuckets (fun G => (activeScope w G).card) L r b.2
    q.1.length = r ∧ q.1.flatten ++ q.2 = b.2 ∧
      ∀ ch ∈ q.1, L ≤ (ch.map fun G => (activeScope w G).card).sum := by
  have hlt_L : (Finset.univ \ (activeScope w b.1 ∪ listScope w b.2)).card < L := by
    simpa [isShortBranch] using hnot
  have huniv_eq : (activeScope w b.1 ∪ listScope w b.2).card +
      (Finset.univ \ (activeScope w b.1 ∪ listScope w b.2)).card = 2 * m := by
    have hd : Disjoint (activeScope w b.1 ∪ listScope w b.2)
        (Finset.univ \ (activeScope w b.1 ∪ listScope w b.2)) :=
      disjoint_sdiff_self_right
    rw [← Finset.card_union_of_disjoint hd, Finset.union_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hcard_u : (activeScope w b.1 ∪ listScope w b.2).card ≤
      (activeScope w b.1).card + (listScope w b.2).card :=
    Finset.card_union_le _ _
  obtain ⟨_, hpw2⟩ := List.pairwise_cons.mp hpw
  have hlist_eq : (listScope w b.2).card = (b.2.map fun G => (activeScope w G).card).sum :=
    card_listScope_eq_sum w hpw2
  have hsum2m : 2 * m ≤ (b.2.map fun G => (activeScope w G).card).sum + L := by omega
  exact extractBuckets_spec (fun G => (activeScope w G).card) hL1 r hph hsum2m hbudget

private theorem branchBucket_eq_of_not_short {K : Type*} {m N L r : ℕ}
    (w : Fin (2 * m) → Fin N)
    {b : Formula (arithSignature K) N × List (Formula (arithSignature K) N)}
    (h1 : ¬ isShortBranch w L b = true)
    {cs : List (List (Formula (arithSignature K) N))} {rem : List (Formula (arithSignature K) N)}
    (hq : extractBuckets (fun G => (activeScope w G).card) L r b.2 = (cs, rem))
    (hlen_r : cs.length = r) (j : Fin r) :
    branchBucket w L r b j = listScope w (cs[j.val]'(j.isLt.trans_eq hlen_r.symm)) := by
  have hj : j.val < cs.length := j.isLt.trans_eq hlen_r.symm
  rw [branchBucket, ite_eq_right h1, hq, List.getElem?_eq_getElem hj, Option.getD_some]

private theorem branchBucket_disjoint_and_card {K : Type*} {m N L r : ℕ}
    (w : Fin (2 * m) → Fin N) (hL1 : 1 ≤ L) (hrL : r * L ≤ 2 * m)
    (hbudget : (2 ^ (r + 2) - 1) * L ≤ 2 * m)
    {b : Formula (arithSignature K) N × List (Formula (arithSignature K) N)}
    (hb1 : (activeScope w b.1).card ≤ 1)
    (hpw : (b.1 :: b.2).Pairwise (fun G₁ G₂ => Disjoint (activeScope w G₁) (activeScope w G₂)))
    (hph : PrefixHalving (2 * m) (fun G => (activeScope w G).card) b.2) :
    (Pairwise fun j₁ j₂ => Disjoint (branchBucket w L r b j₁) (branchBucket w L r b j₂)) ∧
      ∀ j : Fin r, L ≤ (branchBucket w L r b j).card := by
  by_cases h1 : isShortBranch w L b = true
  · refine ⟨fun j₁ j₂ hne => ?_, fun j => ?_⟩
    · simp only [branchBucket, h1, ↓reduceIte]
      exact pairwise_disjoint_dummyBucket L m r hne
    · simp only [branchBucket, h1, ↓reduceIte]
      exact card_dummyBucket_ge hrL j
  · have hex :=
      extractBuckets_of_not_isShortBranch w hL1 hbudget hb1 hpw hph (Bool.eq_false_iff.mpr h1)
    dsimp only at hex
    generalize hq : extractBuckets (fun G => (activeScope w G).card) L r b.2 = q at hex
    obtain ⟨cs, rem⟩ := q
    obtain ⟨hlen_r, hflat, hall⟩ := hex
    obtain ⟨_, hpw2⟩ := List.pairwise_cons.mp hpw
    rw [← hflat] at hpw2
    obtain ⟨hpw_flat, _, _⟩ := List.pairwise_append.mp hpw2
    have hbucket_eq := branchBucket_eq_of_not_short w h1 hq hlen_r
    refine ⟨fun j₁ j₂ hne => ?_, fun j => ?_⟩
    · dsimp only
      rw [hbucket_eq j₁, hbucket_eq j₂]
      have hjne : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hjne with hlt | hgt
      · exact disjoint_listScope_of_lt w cs hpw_flat j₁.val j₂.val
          (j₁.isLt.trans_eq hlen_r.symm) (j₂.isLt.trans_eq hlen_r.symm) hlt
      · exact (disjoint_listScope_of_lt w cs hpw_flat j₂.val j₁.val
          (j₂.isLt.trans_eq hlen_r.symm) (j₁.isLt.trans_eq hlen_r.symm) hgt).symm
    · rw [hbucket_eq j]
      have hj : j.val < cs.length := j.isLt.trans_eq hlen_r.symm
      have hmem_ch : cs[j.val]'hj ∈ cs := List.getElem_mem hj
      have hpw_ch := pairwise_of_mem_of_flatten w hmem_ch hpw_flat
      rw [card_listScope_eq_sum w hpw_ch]
      exact hall _ hmem_ch

private theorem listProd_flatten_eq_fin_prod {K : Type*} [CommSemiring K] {m N : ℕ}
    (w : Fin (2 * m) → Fin N) (c : Fin N → K) :
    ∀ cs : List (List (Formula (arithSignature K) N)),
      (cs.flatten.map (evalSub w c)).prod =
        ∏ idx : Fin cs.length, (cs[idx.val].map (evalSub w c)).prod
  | [] => by simp
  | ch :: cs => by
    rw [List.flatten_cons, List.map_append, List.prod_append, listProd_flatten_eq_fin_prod w c cs]
    exact (Fin.prod_univ_succ fun idx => ((ch :: cs)[idx.val].map (evalSub w c)).prod).symm

private theorem listSum_branchPoly_eq_fin_sum {K : Type*} [CommSemiring K] {m N : ℕ}
    (w : Fin (2 * m) → Fin N) (c : Fin N → K) :
    ∀ xs : List (Formula (arithSignature K) N × List (Formula (arithSignature K) N)),
      (xs.map (branchPoly w c)).sum = ∑ i : Fin xs.length, branchPoly w c xs[i.val]
  | [] => by simp
  | x :: xs => by
    rw [List.map_cons, List.sum_cons, listSum_branchPoly_eq_fin_sum w c xs]
    exact (Fin.sum_univ_succ fun i => branchPoly w c (x :: xs)[i.val]).symm

private theorem vars_branchRem_subset {K : Type*} [CommSemiring K] {m N r : ℕ}
    {w : Fin (2 * m) → Fin N} (hw : Function.Injective w) (c : Fin N → K)
    {b : Formula (arithSignature K) N × List (Formula (arithSignature K) N)}
    {cs : List (List (Formula (arithSignature K) N))} {rem : List (Formula (arithSignature K) N)}
    (hlen_r : cs.length = r) (hflat : cs.flatten ++ rem = b.2)
    (hpw : (b.1 :: b.2).Pairwise (fun G₁ G₂ => Disjoint (activeScope w G₁) (activeScope w G₂))) :
    (evalSub w c b.1 * (rem.map (evalSub w c)).prod).vars ⊆
      Finset.univ \ Finset.univ.biUnion
        (fun j : Fin r => listScope w (cs[j.val]'(j.isLt.trans_eq hlen_r.symm))) := by
  have hh_sub : (evalSub w c b.1 * (rem.map (evalSub w c)).prod).vars ⊆
      activeScope w b.1 ∪ listScope w rem :=
    (MvPolynomial.vars_mul _ _).trans
      (Finset.union_subset_union (vars_evalSub_subset hw c _) (vars_listProd_subset hw c _))
  refine hh_sub.trans fun k hk => Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, ?_⟩
  intro hkU
  obtain ⟨j, -, hkj⟩ := Finset.mem_biUnion.mp hkU
  have hk_flat : k ∈ listScope w cs.flatten :=
    listScope_subset_flatten w (List.getElem_mem _) hkj
  obtain ⟨hpw_head, hpw_tail⟩ := List.pairwise_cons.mp hpw
  rw [← hflat] at hpw_tail
  rcases Finset.mem_union.mp hk with hk1 | hk2
  · obtain ⟨G, hG, hkG⟩ := mem_of_mem_listScope w hk_flat
    have hG_mem : G ∈ b.2 := by
      rw [← hflat]
      exact List.mem_append_left _ hG
    exact Finset.disjoint_left.mp (hpw_head G hG_mem) hk1 hkG
  · exact Finset.disjoint_left.mp (disjoint_listScope_of_pairwise_append w hpw_tail) hk_flat hk2

private theorem rank_razMatrix_branchPoly_le {K : Type*} [Field K] {m N L D r : ℕ}
    {w : Fin (2 * m) → Fin N} (hw : Function.Injective w)
    (hL1 : 1 ≤ L) (h2DL : 2 * D ≤ L) (hrL : r * L ≤ 2 * m)
    (hbudget : (2 ^ (r + 2) - 1) * L ≤ 2 * m)
    (A : Finset (Fin (2 * m)))
    {b : Formula (arithSignature K) N × List (Formula (arithSignature K) N)}
    (hb1 : (activeScope w b.1).card ≤ 1)
    (hpw : (b.1 :: b.2).Pairwise (fun G₁ G₂ => Disjoint (activeScope w G₁) (activeScope w G₂)))
    (hph : PrefixHalving (2 * m) (fun G => (activeScope w G).card) b.2)
    (hunbal : ∃ j₀ : Fin r,
      2 * min (A ∩ branchBucket w L r b j₀).card (Aᶜ ∩ branchBucket w L r b j₀).card + 2 * D ≤
        (branchBucket w L r b j₀).card)
    (c : Fin N → K) :
    (razMatrix A Aᶜ (branchPoly w c b)).rank ≤ 2 ^ (m - D) := by
  by_cases h1 : isShortBranch w L b = true
  · have hcard_un : L ≤ (Finset.univ \ (activeScope w b.1 ∪ listScope w b.2)).card := by
      simpa [isShortBranch] using h1
    have hvars_b : (branchPoly w c b).vars ⊆ activeScope w b.1 ∪ listScope w b.2 :=
      (MvPolynomial.vars_mul _ _).trans
        (Finset.union_subset_union (vars_evalSub_subset hw c _) (vars_listProd_subset hw c _))
    exact rank_razMatrix_le_of_unused_card A hvars_b (h2DL.trans hcard_un)
  · have hdisj := (branchBucket_disjoint_and_card w hL1 hrL hbudget hb1 hpw hph).1
    have hex :=
      extractBuckets_of_not_isShortBranch w hL1 hbudget hb1 hpw hph (Bool.eq_false_iff.mpr h1)
    dsimp only at hex
    generalize hq : extractBuckets (fun G => (activeScope w G).card) L r b.2 = q at hex
    obtain ⟨cs, rem⟩ := q
    obtain ⟨hlen_r, hflat, _⟩ := hex
    obtain ⟨j₀, hj₀⟩ := hunbal
    have hbucket_eq := branchBucket_eq_of_not_short w h1 hq hlen_r
    let f : Fin r → MvPolynomial (Fin (2 * m)) K :=
      fun j => ((cs[j.val]'(j.isLt.trans_eq hlen_r.symm)).map (evalSub w c)).prod
    let hrem : MvPolynomial (Fin (2 * m)) K :=
      evalSub w c b.1 * (rem.map (evalSub w c)).prod
    have hpoly_eq : branchPoly w c b = (∏ j : Fin r, f j) * hrem := by
      dsimp only [branchPoly, hrem]
      rw [← hflat, List.map_append, List.prod_append, listProd_flatten_eq_fin_prod w c cs]
      have hprod_cast : (∏ idx : Fin cs.length, (cs[idx.val].map (evalSub w c)).prod) =
          ∏ j : Fin r, f j := by
        rw [← (finCongr hlen_r).prod_comp]
        rfl
      rw [hprod_cast]
      ring
    have hf_vars : ∀ j : Fin r, (f j).vars ⊆ branchBucket w L r b j := by
      intro j
      rw [hbucket_eq j]
      exact vars_listProd_subset hw c _
    have hh_vars : hrem.vars ⊆ Finset.univ \ Finset.univ.biUnion (branchBucket w L r b) := by
      have hU : Finset.univ.biUnion (branchBucket w L r b) =
          Finset.univ.biUnion
            (fun j : Fin r => listScope w (cs[j.val]'(j.isLt.trans_eq hlen_r.symm))) := by
        refine Finset.biUnion_congr rfl fun j _ => hbucket_eq j
      rw [hU]
      exact vars_branchRem_subset hw c hlen_r hflat hpw
    rw [hpoly_eq]
    exact rank_razMatrix_prod_le_of_unbalanced A hdisj hf_vars hh_vars hj₀

/-- General heavy-spine bucket extraction for syntactically multilinear formulas. -/
private theorem exists_bucket_families_of_smFormula {K : Type*} [Field K] {m N L D r : ℕ}
    (hL1 : 1 ≤ L) (h2DL : 2 * D ≤ L) (hrL : r * L ≤ 2 * m)
    (hbudget : (2 ^ (r + 2) - 1) * L ≤ 2 * m)
    {w : Fin (2 * m) → Fin N} (hw : Function.Injective w)
    {F : Formula (arithSignature K) N} (hF : F.IsSyntacticallyMultilinear) :
    ∃ (S : ℕ) (U : Fin S → Fin r → Finset (Fin (2 * m))),
      S ≤ F.size + 1 ∧
      (∀ i, Pairwise fun j₁ j₂ => Disjoint (U i j₁) (U i j₂)) ∧
      (∀ i j, L ≤ (U i j).card) ∧
      ∀ (A : Finset (Fin (2 * m))),
        (∀ i : Fin S, ∃ j : Fin r,
          2 * min (A ∩ U i j).card (Aᶜ ∩ U i j).card + 2 * D ≤ (U i j).card) →
        ∀ c : Fin N → K,
          (razMatrix A Aᶜ (evalSub w c F)).rank ≤ (F.size + 1) * 2 ^ (m - D) := by
  obtain ⟨hlen, heval, hbr⟩ := heavyBranches_spec hw F hF
  have hF_le : (activeScope w F).card ≤ 2 * m :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hfam : ∀ i : Fin (heavyBranches w F).length,
      (Pairwise fun j₁ j₂ =>
        Disjoint (branchBucket w L r (heavyBranches w F)[i.val] j₁)
          (branchBucket w L r (heavyBranches w F)[i.val] j₂)) ∧
      ∀ j : Fin r, L ≤ (branchBucket w L r (heavyBranches w F)[i.val] j).card := by
    intro i
    obtain ⟨hb1, _, hpw, hph⟩ := hbr (heavyBranches w F)[i.val] (List.getElem_mem _)
    exact branchBucket_disjoint_and_card w hL1 hrL hbudget hb1 hpw (hph (2 * m) hF_le)
  refine ⟨(heavyBranches w F).length, fun i => branchBucket w L r (heavyBranches w F)[i.val],
    hlen, fun i => (hfam i).1, fun i => (hfam i).2, fun A hunbal c => ?_⟩
  rw [heval c, listSum_branchPoly_eq_fin_sum w c (heavyBranches w F)]
  calc (razMatrix A Aᶜ (∑ i : Fin (heavyBranches w F).length,
          branchPoly w c (heavyBranches w F)[i.val])).rank
      ≤ ∑ i : Fin (heavyBranches w F).length,
          (razMatrix A Aᶜ (branchPoly w c (heavyBranches w F)[i.val])).rank :=
        rank_razMatrix_sum_le A Aᶜ _ _
    _ ≤ ∑ _i : Fin (heavyBranches w F).length, 2 ^ (m - D) := by
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨hb1, _, hpw, hph⟩ := hbr (heavyBranches w F)[i.val] (List.getElem_mem _)
        exact rank_razMatrix_branchPoly_le hw hL1 h2DL hrL hbudget A hb1 hpw
          (hph (2 * m) hF_le) (hunbal i) c
    _ = (heavyBranches w F).length * 2 ^ (m - D) := by simp
    _ ≤ (F.size + 1) * 2 ^ (m - D) := Nat.mul_le_mul_right _ hlen

/-- **Master Syntactically-Multilinear Formula Partition Theorem:**
For `10 ≤ r`, `m = 2 ^ (6 * r)`, any injective active-entry map `w : Fin (2 * m) → Fin N`, and any
syntactically multilinear formula `F : Formula (arithSignature K) N` with
`F.size + 1 ≤ 2 ^ (r ^ 2 / 4)`, there exists a **single** balanced subset
`A : Finset (Fin (2 * m))` (`A.card = m`) such that **for every** passive-input constant assignment
`c : Fin N → K`, `(razMatrix A Aᶜ (evalSub w c F)).rank ≤ (F.size + 1) * 2 ^ (m - 2 ^ r)`. -/
theorem exists_partition_rank_razMatrix_le {K : Type*} [Field K] {r m N : ℕ}
    (hr : 10 ≤ r) (hm : m = 2 ^ (6 * r))
    {w : Fin (2 * m) → Fin N} (hw : Function.Injective w)
    {F : Formula (arithSignature K) N} (hF : F.IsSyntacticallyMultilinear)
    (hsize : F.size + 1 ≤ 2 ^ (r ^ 2 / 4)) :
    ∃ A : Finset (Fin (2 * m)), A.card = m ∧
      ∀ c : Fin N → K,
        (razMatrix A Aᶜ (evalSub w c F)).rank ≤ (F.size + 1) * 2 ^ (m - 2 ^ r) := by
  have hL1 : 1 ≤ 2 ^ (4 * r) := Nat.one_le_two_pow
  have h2DL : 2 * 2 ^ r ≤ 2 ^ (4 * r) := by
    rw [show 2 * 2 ^ r = 2 ^ (r + 1) by rw [pow_succ']]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hrL : r * 2 ^ (4 * r) ≤ 2 * m := by
    have hr_lt : r < 2 ^ (2 * r) :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    calc r * 2 ^ (4 * r) ≤ 2 ^ (2 * r) * 2 ^ (4 * r) := Nat.mul_le_mul_right _ hr_lt.le
      _ = m := by rw [← pow_add, show 2 * r + 4 * r = 6 * r by ring, ← hm]
      _ ≤ 2 * m := by omega
  have hbudget : (2 ^ (r + 2) - 1) * 2 ^ (4 * r) ≤ 2 * m := by
    calc (2 ^ (r + 2) - 1) * 2 ^ (4 * r) ≤ 2 ^ (r + 2) * 2 ^ (4 * r) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = 2 ^ (5 * r + 2) := by
          rw [← pow_add]
          ring_nf
      _ ≤ 2 ^ (6 * r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 * m := by rw [pow_succ', ← hm]
  obtain ⟨S, U, hS_le, hU_disj, hU_card, hrank⟩ :=
    exists_bucket_families_of_smFormula (L := 2 ^ (4 * r)) (D := 2 ^ r)
      hL1 h2DL hrL hbudget hw hF
  obtain ⟨A, hA, hunbal⟩ :=
    exists_balanced_partition_unbalanced_on_families hr hm.le (hS_le.trans hsize)
      U hU_disj hU_card
  exact ⟨A, hA, hrank A hunbal⟩

end HeavySpine

/-! ### Section 2: All-Field `{0, 1}` Block-Permutation Routing for `det` and `perm` -/

section Routing

/-- The `4 × 4` `{0, 1}` routing gadget whose determinant is `1 - y * z` and whose permanent is
`1 + y * z` over every commutative ring. -/
@[expose] def routedBlock4 {R : Type*} [Zero R] [One R] (y z : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of
    ![![1, 0, y, 0],
      ![0, 1, 0, z],
      ![0, 1, 1, 0],
      ![1, 0, 0, 1]]

/-- The determinant of `routedBlock4 y z` is `1 - y * z` over every commutative ring. -/
theorem det_routedBlock4 {R : Type*} [CommRing R] (y z : R) :
    (routedBlock4 y z).det = 1 - y * z := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, routedBlock4, Matrix.of_apply]
  dsimp [Fin.succAbove]
  simp
  ring

/-- The permanent of `routedBlock4 y z` is `1 + y * z` over every commutative semiring. -/
theorem permanent_routedBlock4 {R : Type*} [CommSemiring R] (y z : R) :
    (routedBlock4 y z).permanent = 1 + y * z := by
  rw [Matrix.permanent_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.permanent_succ_row_zero, routedBlock4, Matrix.submatrix_apply, Matrix.of_apply]
  dsimp [Fin.succAbove]
  simp [Fin.sum_univ_three, Matrix.permanent_isEmpty]

/-- The permanent of `Matrix.blockDiagonal` over `Fin m` is the product of the block permanents. -/
private theorem permanent_blockDiagonal_fin {R : Type*} [CommSemiring R] :
    ∀ {m : ℕ} {d : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) R),
      (Matrix.blockDiagonal B).permanent = ∏ t : Fin m, (B t).permanent
  | 0, d, B => by
    have : IsEmpty (Fin d × Fin 0) := ⟨fun p => p.2.elim0⟩
    simp [Matrix.permanent_isEmpty]
  | m + 1, d, B => by
    let eqv : (Fin d × Fin m) ⊕ Fin d ≃ Fin d × Fin (m + 1) :=
      { toFun := Sum.elim (fun p => (p.1, p.2.castSucc)) (fun q => (q, Fin.last m))
        invFun := fun ⟨q, t⟩ =>
          if h : t.val < m then .inl (q, ⟨t.val, h⟩) else .inr q
        left_inv := by
          rintro (⟨q, t⟩ | q)
          · simp [t.isLt]
          · simp
        right_inv := by
          rintro ⟨q, t⟩
          by_cases h : t.val < m
          · simp only [h, ↓reduceDIte, Sum.elim_inl, Prod.mk.injEq, true_and]
            exact Fin.ext rfl
          · have ht_lt := t.isLt
            have hlast : t = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
            simp [hlast] }
    have hsub : (Matrix.blockDiagonal B).submatrix eqv eqv =
        Matrix.fromBlocks (Matrix.blockDiagonal fun t : Fin m => B t.castSucc) 0 0
          (B (Fin.last m)) := by
      ext x y
      rcases x with ⟨q₁, t₁⟩ | q₁ <;> rcases y with ⟨q₂, t₂⟩ | q₂
      · by_cases ht : t₁ = t₂
        · subst ht
          simp [eqv, Matrix.blockDiagonal_apply]
        · have hne : t₁.castSucc ≠ t₂.castSucc := fun h => ht (Fin.castSucc_inj.mp h)
          simp [eqv, Matrix.blockDiagonal_apply, ht, hne]
      · have hne : t₁.castSucc ≠ Fin.last m := Fin.castSucc_ne_last t₁
        simp [eqv, Matrix.blockDiagonal_apply, hne]
      · have hne : Fin.last m ≠ t₂.castSucc := (Fin.castSucc_ne_last t₂).symm
        simp [eqv, Matrix.blockDiagonal_apply, hne]
      · simp [eqv, Matrix.blockDiagonal_apply]
    rw [← Cslib.ForMathlib.Matrix.permanent_submatrix_equiv eqv (Matrix.blockDiagonal B), hsub,
      Matrix.permanent_fromBlocks_zero, permanent_blockDiagonal_fin, Fin.prod_univ_castSucc]

/-- Fixed `2 * m` active entries `(k, 2 * m + k)` inside an `n × n` matrix (`4 * m ≤ n`). -/
@[expose] def activeEntry (m n : ℕ) (hmn : 4 * m ≤ n) (k : Fin (2 * m)) : Fin (n * n) :=
  finProdFinEquiv (⟨k.val, by omega⟩, ⟨2 * m + k.val, by omega⟩)

/-- The `2 * m` active matrix entries are pairwise distinct. -/
theorem injective_activeEntry {m n : ℕ} (hmn : 4 * m ≤ n) :
    Function.Injective (activeEntry m n hmn) := by
  intro k₁ k₂ heq
  have hp := finProdFinEquiv.injective heq
  exact Fin.ext (Fin.mk.inj (Prod.mk.inj hp).1)

private def quadEquiv (m : ℕ) : (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m) ≃ Fin 4 × Fin m where
  toFun
    | .inl (.inl t) => (0, t)
    | .inl (.inr t) => (1, t)
    | .inr (.inl t) => (2, t)
    | .inr (.inr t) => (3, t)
  invFun p :=
    match p.1 with
    | ⟨0, _⟩ => .inl (.inl p.2)
    | ⟨1, _⟩ => .inl (.inr p.2)
    | ⟨2, _⟩ => .inr (.inl p.2)
    | ⟨3, _⟩ => .inr (.inr p.2)
  left_inv := by rintro ((t | t) | (t | t)) <;> rfl
  right_inv := by
    rintro ⟨q, t⟩
    fin_cases q <;> rfl

private def routeEquiv {m n : ℕ} (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) (hmn : 4 * m ≤ n) :
    Fin n ≃ (Fin 4 × Fin m) ⊕ Fin (n - 4 * m) :=
  (finCongr (Nat.add_sub_of_le hmn).symm).trans <|
    finSumFinEquiv.symm.trans <|
      Equiv.sumCongr
        ((finCongr (show 4 * m = 2 * m + 2 * m by ring)).trans <|
          finSumFinEquiv.symm.trans <|
            (Equiv.sumCongr e.symm e.symm).trans (quadEquiv m))
        (Equiv.refl _)

private theorem routeEquiv_of_lt_four_mul {m n : ℕ} (e : Fin m ⊕ Fin m ≃ Fin (2 * m))
    (hmn : 4 * m ≤ n) {idx : ℕ} (hidx : idx < 4 * m) :
    routeEquiv e hmn ⟨idx, by omega⟩ =
      .inl (quadEquiv m
        ((Equiv.sumCongr e.symm e.symm)
          (finSumFinEquiv.symm (⟨idx, by omega⟩ : Fin (2 * m + 2 * m))))) := by
  unfold routeEquiv
  simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_mk]
  have h1 : finSumFinEquiv.symm (⟨idx, by omega⟩ : Fin (4 * m + (n - 4 * m))) =
      .inl ⟨idx, hidx⟩ := by
    apply finSumFinEquiv.injective
    exact Fin.ext (by simp)
  rw [h1]
  rfl

private theorem routeEquiv_row {m n : ℕ} (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) (hmn : 4 * m ≤ n)
    (k : Fin (2 * m)) :
    routeEquiv e hmn ⟨k.val, by omega⟩ =
      match e.symm k with
      | .inl t => .inl (0, t)
      | .inr t => .inl (1, t) := by
  rw [routeEquiv_of_lt_four_mul e hmn (by omega)]
  have h2 : finSumFinEquiv.symm (⟨k.val, by omega⟩ : Fin (2 * m + 2 * m)) = .inl k := by
    apply finSumFinEquiv.injective
    exact Fin.ext (by simp)
  rw [h2, Equiv.sumCongr_apply, Sum.map_inl]
  rcases e.symm k with t | t <;> rfl

private theorem routeEquiv_col {m n : ℕ} (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) (hmn : 4 * m ≤ n)
    (k : Fin (2 * m)) :
    routeEquiv e hmn ⟨2 * m + k.val, by omega⟩ =
      match e.symm k with
      | .inl t => .inl (2, t)
      | .inr t => .inl (3, t) := by
  rw [routeEquiv_of_lt_four_mul e hmn (by omega)]
  have h2 : finSumFinEquiv.symm (⟨2 * m + k.val, by omega⟩ : Fin (2 * m + 2 * m)) = .inr k := by
    apply finSumFinEquiv.injective
    exact Fin.ext
      (by simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.val_natAdd])
  rw [h2, Equiv.sumCongr_apply, Sum.map_inr]
  rcases e.symm k with t | t <;> rfl

private noncomputable def routedMatrixPoly (K : Type*) [CommRing K] {m n : ℕ}
    (hmn : 4 * m ≤ n) (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (2 * m)) K) :=
  (Matrix.fromBlocks
    (Matrix.blockDiagonal fun t : Fin m => routedBlock4 (X (e (.inl t))) (X (e (.inr t))))
    0 0 1).submatrix (routeEquiv e hmn) (routeEquiv e hmn)

private def routedMatrixConst (K : Type*) [CommRing K] {m n : ℕ}
    (hmn : 4 * m ≤ n) (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) :
    Matrix (Fin n) (Fin n) K :=
  (Matrix.fromBlocks
    (Matrix.blockDiagonal fun _ : Fin m => routedBlock4 (0 : K) 0)
    0 0 1).submatrix (routeEquiv e hmn) (routeEquiv e hmn)

private theorem routedMatrix_entry_active (K : Type*) [CommRing K] {m n : ℕ}
    (hmn : 4 * m ≤ n) (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) (c : Fin (n * n) → K)
    {i j : Fin n} {k : Fin (2 * m)} (hk : activeEntry m n hmn k = finProdFinEquiv (i, j)) :
    evalInactive (activeEntry m n hmn) c (finProdFinEquiv (i, j)) =
      routedMatrixPoly K hmn e i j := by
  rw [← hk, evalInactive_apply_active (injective_activeEntry hmn)]
  have hij := finProdFinEquiv.injective hk
  have hi_eq : i = ⟨k.val, by omega⟩ := (Prod.mk.inj hij).1.symm
  have hj_eq : j = ⟨2 * m + k.val, by omega⟩ := (Prod.mk.inj hij).2.symm
  rw [hi_eq, hj_eq]
  dsimp only [routedMatrixPoly, Matrix.submatrix_apply]
  rw [routeEquiv_row e hmn k, routeEquiv_col e hmn k]
  rcases he : e.symm k with t | t
  · have hkt : e (.inl t) = k := by rw [← he, e.apply_symm_apply]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.blockDiagonal_apply_eq]
    simp [routedBlock4, hkt]
  · have hkt : e (.inr t) = k := by rw [← he, e.apply_symm_apply]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.blockDiagonal_apply_eq]
    simp [routedBlock4, hkt]

private theorem routedMatrix_entry_inactive (K : Type*) [CommRing K] {m n : ℕ}
    (hmn : 4 * m ≤ n) (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) {i j : Fin n}
    (hnot : ∀ k : Fin (2 * m), activeEntry m n hmn k ≠ finProdFinEquiv (i, j)) :
    C (routedMatrixConst K hmn e i j) = routedMatrixPoly K hmn e i j := by
  dsimp only [routedMatrixPoly, routedMatrixConst, Matrix.submatrix_apply]
  rcases hri : routeEquiv e hmn i with ⟨q₁, t₁⟩ | r₁ <;>
    rcases hrj : routeEquiv e hmn j with ⟨q₂, t₂⟩ | r₂
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.blockDiagonal_apply]
    by_cases ht : t₁ = t₂
    · subst ht
      simp only [↓reduceIte]
      have hnot_slot : ∀ (s : Fin m ⊕ Fin m) (a b : Fin 4),
          routeEquiv e hmn ⟨(e s).val, by omega⟩ = .inl (a, t₁) →
          routeEquiv e hmn ⟨2 * m + (e s).val, by omega⟩ = .inl (b, t₁) →
          ¬(q₁ = a ∧ q₂ = b) := by
        intro s a b hrow hcol ⟨hq₁, hq₂⟩
        subst hq₁ hq₂
        have hi_k : i = ⟨(e s).val, by omega⟩ := (routeEquiv e hmn).injective (hri.trans hrow.symm)
        have hj_k : j = ⟨2 * m + (e s).val, by omega⟩ :=
          (routeEquiv e hmn).injective (hrj.trans hcol.symm)
        exact hnot (e s) (by rw [activeEntry, hi_k, hj_k])
      have hnot02 := hnot_slot (.inl t₁) 0 2
        (by rw [routeEquiv_row, e.symm_apply_apply]) (by rw [routeEquiv_col, e.symm_apply_apply])
      have hnot13 := hnot_slot (.inr t₁) 1 3
        (by rw [routeEquiv_row, e.symm_apply_apply]) (by rw [routeEquiv_col, e.symm_apply_apply])
      fin_cases q₁ <;> fin_cases q₂
      all_goals first
        | exact absurd ⟨rfl, rfl⟩ hnot02
        | exact absurd ⟨rfl, rfl⟩ hnot13
        | simp [routedBlock4]
    · simp [ht]
  · simp
  · simp
  · by_cases hr12 : r₁ = r₂ <;> simp [hr12]

/-- **All-Field `{0, 1}` Routing Theorem for `det` and `perm`:**
For any `[CommRing K]`, `4 * m ≤ n`, and `e : Fin m ⊕ Fin m ≃ Fin (2 * m)`, there exists a `{0, 1}`
constant assignment `c : Fin (n * n) → K` to the passive entries such that specializing
`genericMatrix K n` by `evalInactive (activeEntry m n hmn) c` produces:
* determinant `pairedProdPoly K (-1) e`, and
* permanent `pairedProdPoly K 1 e`. -/
theorem exists_passive_specialization_det_perm (K : Type*) [CommRing K] {m n : ℕ}
    (hmn : 4 * m ≤ n) (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) :
    ∃ c : Fin (n * n) → K,
      aeval (evalInactive (activeEntry m n hmn) c) ((detFamily K).poly n) =
        pairedProdPoly K (-1) e ∧
      aeval (evalInactive (activeEntry m n hmn) c) ((permFamily K).poly n) =
        pairedProdPoly K 1 e := by
  let c : Fin (n * n) → K := fun u =>
    let ij := finProdFinEquiv.symm u
    routedMatrixConst K hmn e ij.1 ij.2
  have hmat : (genericMatrix K n).map (aeval (evalInactive (activeEntry m n hmn) c)) =
      routedMatrixPoly K hmn e := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, genericMatrix, Matrix.of_apply, aeval_X]
    by_cases hact : ∃ k : Fin (2 * m), activeEntry m n hmn k = finProdFinEquiv (i, j)
    · obtain ⟨k, hk⟩ := hact
      exact routedMatrix_entry_active K hmn e c hk
    · have hnot : ∀ k : Fin (2 * m), activeEntry m n hmn k ≠ finProdFinEquiv (i, j) :=
        fun k hk => hact ⟨k, hk⟩
      rw [evalInactive_apply_inactive c hnot]
      dsimp only [c]
      rw [finProdFinEquiv.symm_apply_apply (i, j)]
      exact routedMatrix_entry_inactive K hmn e hnot
  refine ⟨c, ?_, ?_⟩
  · change aeval (evalInactive (activeEntry m n hmn) c) (genericMatrix K n).det = _
    rw [AlgHom.map_det]
    change ((genericMatrix K n).map (aeval (evalInactive (activeEntry m n hmn) c))).det = _
    rw [hmat, routedMatrixPoly, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one, Matrix.det_blockDiagonal]
    unfold pairedProdPoly
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [det_routedBlock4, map_neg, map_one]
    ring
  · change aeval (evalInactive (activeEntry m n hmn) c) (genericMatrix K n).permanent = _
    rw [AlgHom.map_permanent, hmat, routedMatrixPoly,
      Cslib.ForMathlib.Matrix.permanent_submatrix_equiv,
      Matrix.permanent_fromBlocks_zero, Matrix.permanent_one, mul_one, permanent_blockDiagonal_fin]
    unfold pairedProdPoly
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [permanent_routedBlock4, map_one]
    ring

private noncomputable def finsetEquivFin {α : Type*} (s : Finset α) {k : ℕ}
    (hk : s.card = k) : Fin k ≃ s :=
  (Fintype.equivFinOfCardEq (by simp [hk])).symm

/-- Bijection `Fin m ⊕ Fin m ≃ Fin (2 * m)` realizing any balanced partition `(A, Aᶜ)` with
`A.card = m`. -/
private noncomputable def partitionEquiv {m : ℕ} {A : Finset (Fin (2 * m))} (hA : A.card = m) :
    Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  let eL : Fin m ≃ A := finsetEquivFin A hA
  let eR : Fin m ≃ (Aᶜ : Finset (Fin (2 * m))) :=
    finsetEquivFin Aᶜ (by
      rw [Finset.card_compl, Fintype.card_fin, hA]
      omega)
  { toFun := Sum.elim (fun t => (eL t).val) (fun t => (eR t).val)
    invFun := fun k =>
      if hk : k ∈ A then .inl (eL.symm ⟨k, hk⟩) else .inr (eR.symm ⟨k, Finset.mem_compl.mpr hk⟩)
    left_inv := by
      rintro (t | t)
      · simp [(eL t).property]
      · have hnot : (eR t).val ∉ A := Finset.mem_compl.mp (eR t).property
        simp [hnot]
    right_inv := fun k => by
      by_cases hk : k ∈ A <;> simp [hk] }

private theorem image_finsetEquivFin_val {α : Type*} [DecidableEq α] (s : Finset α) {k : ℕ}
    (hk : s.card = k) :
    (Finset.univ.image fun t : Fin k => (finsetEquivFin s hk t).val) = s := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨t, ht⟩ => ht ▸ (finsetEquivFin s hk t).property,
    fun hx => ⟨(finsetEquivFin s hk).symm ⟨x, hx⟩,
      congrArg Subtype.val ((finsetEquivFin s hk).apply_symm_apply ⟨x, hx⟩)⟩⟩

private theorem image_inl_partitionEquiv {m : ℕ} {A : Finset (Fin (2 * m))} (hA : A.card = m) :
    (Finset.univ.image fun t : Fin m => partitionEquiv hA (.inl t)) = A :=
  image_finsetEquivFin_val A hA

private theorem image_inr_partitionEquiv {m : ℕ} {A : Finset (Fin (2 * m))} (hA : A.card = m) :
    (Finset.univ.image fun t : Fin m => partitionEquiv hA (.inr t)) = Aᶜ :=
  image_finsetEquivFin_val Aᶜ (by
    rw [Finset.card_compl, Fintype.card_fin, hA]
    omega)

end Routing

/-! ### Section 3: Quantitative `n ^ Ω(log n)` Bounds, `VP` Separation, and `Ω((log n)^2)` Depth -/

section LowerBounds

universe u

private theorem sq_div_four_lt_two_pow : ∀ {r : ℕ}, 10 ≤ r → r ^ 2 / 4 < 2 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have hstep : (r + 1) ^ 2 / 4 ≤ r ^ 2 / 4 + r := by
      have : (r + 1) ^ 2 ≤ r ^ 2 + 4 * r := by nlinarith
      omega
    have hr_lt : r < 2 ^ r := Nat.lt_two_pow_self
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := Nat.pow_succ'
    omega

/-- **Scale-`r` Syntactically Multilinear Formula Lower Bound (Shared Engine for `det` & `perm`):**
If `10 ≤ r`, `4 * 2 ^ (6 * r) ≤ n`, and `P : MvPolynomial (Fin (n * n)) K` specializes via some
passive assignment on `activeEntry (2 ^ (6 * r)) n hmn` to `pairedProdPoly K sgn e` (`sgn ≠ 0`)
for every `e`, then every syntactically multilinear formula computing `P` has
`2 ^ (r ^ 2 / 4) ≤ F.size`. -/
theorem two_pow_sq_div_four_le_size_of_pairedProd_specialization {K : Type u} [Field K]
    {r n : ℕ} (hr : 10 ≤ r) (hmn : 4 * 2 ^ (6 * r) ≤ n)
    {P : MvPolynomial (Fin (n * n)) K} {sgn : K} (hsgn : sgn ≠ 0)
    (hspec : ∀ e : Fin (2 ^ (6 * r)) ⊕ Fin (2 ^ (6 * r)) ≃ Fin (2 * 2 ^ (6 * r)),
      ∃ c : Fin (n * n) → K,
        aeval (evalInactive (activeEntry (2 ^ (6 * r)) n hmn) c) P = pairedProdPoly K sgn e)
    {F : Formula (arithSignature K) (n * n)} (hF : F.IsSyntacticallyMultilinear)
    (hFP : F.arithPoly = P) :
    2 ^ (r ^ 2 / 4) ≤ F.size := by
  by_contra hlt
  have hsize : F.size + 1 ≤ 2 ^ (r ^ 2 / 4) := by omega
  set m := 2 ^ (6 * r)
  obtain ⟨A, hA, hrank_le⟩ :=
    exists_partition_rank_razMatrix_le hr rfl (injective_activeEntry hmn) hF hsize
  let e := partitionEquiv hA
  obtain ⟨c, hc⟩ := hspec e
  have heval_eq : evalSub (activeEntry m n hmn) c F = pairedProdPoly K sgn e := by
    rw [evalSub_eq_aeval_arithPoly, hFP, hc]
  have hfull : (razMatrix A Aᶜ (evalSub (activeEntry m n hmn) c F)).rank = 2 ^ m := by
    have h := rank_razMatrix_pairedProdPoly hsgn e
    dsimp only at h
    rwa [image_inl_partitionEquiv hA, image_inr_partitionEquiv hA, ← heval_eq] at h
  have hup := hrank_le c
  rw [hfull] at hup
  have hDm : 2 ^ r ≤ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hprod_le : (F.size + 1) * 2 ^ (m - 2 ^ r) ≤ 2 ^ (r ^ 2 / 4 + (m - 2 ^ r)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hsize
  have hexp_lt : r ^ 2 / 4 + (m - 2 ^ r) < m := by
    have := sq_div_four_lt_two_pow hr
    omega
  have hlt_pow : 2 ^ (r ^ 2 / 4 + (m - 2 ^ r)) < 2 ^ m :=
    Nat.pow_lt_pow_right (by decide) hexp_lt
  exact absurd (hup.trans hprod_le) (not_le_of_gt hlt_pow)

private theorem two_pow_log_sq_le_size_of_specialization {K : Type u} [Field K] {n : ℕ}
    (hn : 2 ^ 62 ≤ n) {P : MvPolynomial (Fin (n * n)) K} {sgn : K} (hsgn : sgn ≠ 0)
    (hspec : ∀ (hmn : 4 * 2 ^ (6 * (Nat.log 2 (n / 4) / 6)) ≤ n)
      (e : Fin (2 ^ (6 * (Nat.log 2 (n / 4) / 6))) ⊕ Fin (2 ^ (6 * (Nat.log 2 (n / 4) / 6))) ≃
        Fin (2 * 2 ^ (6 * (Nat.log 2 (n / 4) / 6)))),
      ∃ c : Fin (n * n) → K,
        aeval (evalInactive (activeEntry (2 ^ (6 * (Nat.log 2 (n / 4) / 6))) n hmn) c) P =
          pairedProdPoly K sgn e)
    {F : Formula (arithSignature K) (n * n)} (hF : F.IsSyntacticallyMultilinear)
    (hFP : F.arithPoly = P) :
    2 ^ ((Nat.log 2 (n / 4) / 6) ^ 2 / 4) ≤ F.size := by
  set r := Nat.log 2 (n / 4) / 6
  have hn4 : 2 ^ 60 ≤ n / 4 := by omega
  have hlog60 : 60 ≤ Nat.log 2 (n / 4) := Nat.le_log_of_pow_le (by decide) hn4
  have hr : 10 ≤ r := by omega
  have h6r : 6 * r ≤ Nat.log 2 (n / 4) := Nat.mul_div_le _ 6
  have hmn : 4 * 2 ^ (6 * r) ≤ n := by
    have hpow : 2 ^ (6 * r) ≤ n / 4 :=
      (Nat.pow_le_pow_right (by decide) h6r).trans (Nat.pow_log_le_self 2 (by omega))
    omega
  exact two_pow_sq_div_four_le_size_of_pairedProd_specialization hr hmn hsgn (hspec hmn) hF hFP

/-- **Raz's Theorem (Quantitative Form for the Determinant, [Raz2009]):**
Over **every** field `K` and for every `n ≥ 2 ^ 62`, every syntactically multilinear arithmetic
formula `F` computing `(detFamily K).poly n` satisfies
`2 ^ ((Nat.log 2 (n / 4) / 6) ^ 2 / 4) ≤ F.size`. -/
theorem two_pow_log_sq_le_size_of_detFamily {K : Type u} [Field K] {n : ℕ} (hn : 2 ^ 62 ≤ n)
    {F : Formula (arithSignature K) (n * n)} (hF : F.IsSyntacticallyMultilinear)
    (hFP : F.arithPoly = (detFamily K).poly n) :
    2 ^ ((Nat.log 2 (n / 4) / 6) ^ 2 / 4) ≤ F.size :=
  two_pow_log_sq_le_size_of_specialization hn (sgn := (-1 : K)) (neg_ne_zero.mpr one_ne_zero)
    (fun hmn e => let ⟨c, hdet, _⟩ := exists_passive_specialization_det_perm K hmn e; ⟨c, hdet⟩)
    hF hFP

/-- **Raz's Theorem (Quantitative Form for the Permanent, [Raz2009]):**
Over **every** field `K` (including `ZMod 2`) and for every `n ≥ 2 ^ 62`, every syntactically
multilinear arithmetic formula `F` computing `(permFamily K).poly n` satisfies
`2 ^ ((Nat.log 2 (n / 4) / 6) ^ 2 / 4) ≤ F.size`. -/
theorem two_pow_log_sq_le_size_of_permFamily {K : Type u} [Field K] {n : ℕ} (hn : 2 ^ 62 ≤ n)
    {F : Formula (arithSignature K) (n * n)} (hF : F.IsSyntacticallyMultilinear)
    (hFP : F.arithPoly = (permFamily K).poly n) :
    2 ^ ((Nat.log 2 (n / 4) / 6) ^ 2 / 4) ≤ F.size :=
  two_pow_log_sq_le_size_of_specialization hn (sgn := (1 : K)) one_ne_zero
    (fun hmn e => let ⟨c, _, hperm⟩ := exists_passive_specialization_det_perm K hmn e; ⟨c, hperm⟩)
    hF hFP

private theorem pow_lt_two_pow_log_sq (d : ℕ) :
    ∃ n₀ : ℕ, 2 ^ 62 ≤ n₀ ∧ ∀ n ≥ n₀, n ^ d < 2 ^ ((Nat.log 2 (n / 4) / 6) ^ 2 / 4) := by
  let R₀ := max 10 (32 * d + 10)
  refine ⟨2 ^ (6 * R₀ + 6), ?_, fun n hn => ?_⟩
  · have : 62 ≤ 6 * R₀ + 6 := by
      have : 10 ≤ R₀ := le_max_left _ _
      omega
    exact Nat.pow_le_pow_right (by decide) this
  · set k := Nat.log 2 n
    have hk_ge : 6 * R₀ + 6 ≤ k := Nat.le_log_of_pow_le (by decide) hn
    have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hn_ne : n ≠ 0 := by
      have : 0 < 2 ^ (6 * R₀ + 6) := by positivity
      omega
    have hn_ge_pow : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn_ne
    have hn4_ge : 2 ^ (k - 2) ≤ n / 4 := by
      have hk2 : 2 ^ k = 4 * 2 ^ (k - 2) := by
        conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
        ring
      omega
    have hlog4 : k - 2 ≤ Nat.log 2 (n / 4) := Nat.le_log_of_pow_le (by decide) hn4_ge
    set r := Nat.log 2 (n / 4) / 6
    have hr_ge : R₀ ≤ r := by omega
    have hr10 : 10 ≤ r := (le_max_left _ _).trans hr_ge
    have hr32 : 32 * d + 10 ≤ r := (le_max_right _ _).trans hr_ge
    have hk_le : k ≤ 6 * r + 7 := by omega
    have hdk_lt : (k + 1) * d < r ^ 2 / 4 := by
      have h12 : (k + 1) * d ≤ 7 * d * r := by nlinarith
      have h3 : 4 * (7 * d * r) + 40 ≤ r ^ 2 := by nlinarith
      omega
    calc n ^ d ≤ (2 ^ (k + 1)) ^ d := Nat.pow_le_pow_left hn_lt.le d
      _ = 2 ^ ((k + 1) * d) := (pow_mul 2 (k + 1) d).symm
      _ < 2 ^ (r ^ 2 / 4) := Nat.pow_lt_pow_right (by decide) hdk_lt

/-- **Field-Uniform Superpolynomial Lower Bound for Determinant Formulas:**
For every degree `d : ℕ`, there is a field-independent threshold `n₀ : ℕ` such that over **every**
field `K`, for all `n ≥ n₀`, every syntactically multilinear arithmetic formula computing
`(detFamily K).poly n` satisfies `n ^ d < F.size` (and `n ^ d < F.nodeCount`). -/
theorem exists_forall_pow_lt_size_of_detFamily (d : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K], ∀ n ≥ n₀,
      ∀ F : Formula (arithSignature K) (n * n),
        F.IsSyntacticallyMultilinear → F.arithPoly = (detFamily K).poly n →
        n ^ d < F.size ∧ n ^ d < F.nodeCount := by
  obtain ⟨n₀, hn62, hlt⟩ := pow_lt_two_pow_log_sq d
  refine ⟨n₀, fun K _ n hn F hF hFP => ?_⟩
  have h1 : n ^ d < F.size :=
    (hlt n hn).trans_le (two_pow_log_sq_le_size_of_detFamily (hn62.trans hn) hF hFP)
  exact ⟨h1, h1.trans_le (Nat.le_add_right F.size F.leafSize)⟩

/-- **Field-Uniform Superpolynomial Lower Bound for Permanent Formulas:**
For every degree `d : ℕ`, there is a field-independent threshold `n₀ : ℕ` such that over **every**
field `K` (including `ZMod 2`), for all `n ≥ n₀`, every syntactically multilinear arithmetic
formula computing `(permFamily K).poly n` satisfies `n ^ d < F.size` (and `n ^ d < F.nodeCount`). -/
theorem exists_forall_pow_lt_size_of_permFamily (d : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K], ∀ n ≥ n₀,
      ∀ F : Formula (arithSignature K) (n * n),
        F.IsSyntacticallyMultilinear → F.arithPoly = (permFamily K).poly n →
        n ^ d < F.size ∧ n ^ d < F.nodeCount := by
  obtain ⟨n₀, hn62, hlt⟩ := pow_lt_two_pow_log_sq d
  refine ⟨n₀, fun K _ n hn F hF hFP => ?_⟩
  have h1 : n ^ d < F.size :=
    (hlt n hn).trans_le (two_pow_log_sq_le_size_of_permFamily (hn62.trans hn) hF hFP)
  exact ⟨h1, h1.trans_le (Nat.le_add_right F.size F.leafSize)⟩

/-- Asymptotic `atTop` superpolynomial lower bound for syntactically multilinear formulas computing
`(detFamily K).poly n` over any field `K`. -/
theorem eventually_pow_lt_size_of_syntacticallyMultilinear_detFamily (K : Type u) [Field K]
    (d : ℕ) :
    ∀ᶠ n in atTop, ∀ F : Formula (arithSignature K) (n * n),
      F.IsSyntacticallyMultilinear → F.arithPoly = (detFamily K).poly n → n ^ d < F.size := by
  obtain ⟨n₀, h⟩ := exists_forall_pow_lt_size_of_detFamily.{u} d
  exact Filter.eventually_atTop.mpr ⟨n₀, fun n hn F hF hFP => (h K n hn F hF hFP).1⟩

/-- Asymptotic `atTop` superpolynomial lower bound for syntactically multilinear formulas computing
`(permFamily K).poly n` over any field `K`. -/
theorem eventually_pow_lt_size_of_syntacticallyMultilinear_permFamily (K : Type u) [Field K]
    (d : ℕ) :
    ∀ᶠ n in atTop, ∀ F : Formula (arithSignature K) (n * n),
      F.IsSyntacticallyMultilinear → F.arithPoly = (permFamily K).poly n → n ^ d < F.size := by
  obtain ⟨n₀, h⟩ := exists_forall_pow_lt_size_of_permFamily.{u} d
  exact Filter.eventually_atTop.mpr ⟨n₀, fun n hn F hF hFP => (h K n hn F hF hFP).1⟩

/-- **Unconditional Separation of `VP K` from Polynomial-Size Syntactically Multilinear Formulas**
[Raz2009]: over **every** field `K` (of any characteristic), `detFamily K ∈ VP K`, yet no
family of polynomial-size syntactically multilinear arithmetic formulas computes `detFamily K`. -/
theorem detFamily_mem_VP_and_not_poly_syntacticallyMultilinear_formula (K : Type u) [Field K] :
    detFamily K ∈ VP K ∧
      ¬∃ F : ∀ n, Formula (arithSignature K) ((detFamily K).vars n),
        (∀ n, (F n).IsSyntacticallyMultilinear) ∧
        PolynomiallyBounded (fun n => (F n).size) ∧
        ∀ n, (F n).toCircuit.polynomial 0 = (detFamily K).poly n := by
  refine ⟨detFamily_mem_VP, ?_⟩
  rintro ⟨F, hml, ⟨d, hd⟩, hpoly⟩
  have hev := eventually_pow_lt_size_of_syntacticallyMultilinear_detFamily K d
  obtain ⟨n, hle, hlt⟩ := (hd.and hev).exists
  have hFP : (F n).arithPoly = (detFamily K).poly n := by
    rw [← (F n).polynomial_toCircuit]
    exact hpoly n
  exact lt_irrefl _ (hle.trans_lt (hlt (F n) (hml n) hFP))

private theorem log_sq_lt_depth_of_size_bound {K : Type u} {n : ℕ}
    {c : Circuit (arithSignature K) (n * n) 1}
    (hsize_ge : 2 ^ ((Nat.log 2 (n / 4) / 6) ^ 2 / 4) ≤ (c.toFormula 0).size) :
    (Nat.log 2 (n / 4) / 6) ^ 2 / 4 < c.depth := by
  have hfan : c.FanInAtMost 2 :=
    Circuit.fanInAtMost_of_arity_le (fun op => by cases op <;> simp) c
  have hsize_lt : (c.toFormula 0).size < 2 ^ c.depth := c.size_toFormula_lt 0 hfan (by decide)
  exact (Nat.pow_lt_pow_iff_right (by decide)).mp (hsize_ge.trans_lt hsize_lt)

/-- **Unconditional `Ω((log n) ^ 2)` Depth Lower Bound for Arbitrary-Size Syntactically Multilinear
Circuits Computing `det_n`:**
Over **every** field `K` and for every `n ≥ 2 ^ 62`, every syntactically multilinear arithmetic
circuit `c : Circuit (arithSignature K) (n * n) 1` (of **arbitrary** gate count!) computing
`(detFamily K).poly n` satisfies `(Nat.log 2 (n / 4) / 6) ^ 2 / 4 < c.depth`. -/
theorem log_sq_lt_depth_of_syntacticallyMultilinear_detFamily {K : Type u} [Field K]
    {n : ℕ} (hn : 2 ^ 62 ≤ n) {c : Circuit (arithSignature K) (n * n) 1}
    (hc : c.IsSyntacticallyMultilinear) (hcp : c.polynomial 0 = (detFamily K).poly n) :
    (Nat.log 2 (n / 4) / 6) ^ 2 / 4 < c.depth :=
  log_sq_lt_depth_of_size_bound <|
    two_pow_log_sq_le_size_of_detFamily hn (hc.toFormula 0) ((c.arithPoly_toFormula 0).trans hcp)

/-- **Unconditional `Ω((log n) ^ 2)` Depth Lower Bound for Arbitrary-Size Syntactically Multilinear
Circuits Computing `perm_n`:**
Over **every** field `K` (including `ZMod 2`) and for every `n ≥ 2 ^ 62`, every syntactically
multilinear arithmetic circuit `c : Circuit (arithSignature K) (n * n) 1` (of **arbitrary** gate
count!) computing `(permFamily K).poly n` satisfies
`(Nat.log 2 (n / 4) / 6) ^ 2 / 4 < c.depth`. -/
theorem log_sq_lt_depth_of_syntacticallyMultilinear_permFamily {K : Type u} [Field K]
    {n : ℕ} (hn : 2 ^ 62 ≤ n) {c : Circuit (arithSignature K) (n * n) 1}
    (hc : c.IsSyntacticallyMultilinear) (hcp : c.polynomial 0 = (permFamily K).poly n) :
    (Nat.log 2 (n / 4) / 6) ^ 2 / 4 < c.depth :=
  log_sq_lt_depth_of_size_bound <|
    two_pow_log_sq_le_size_of_permFamily hn (hc.toFormula 0) ((c.arithPoly_toFormula 0).trans hcp)

end LowerBounds

end Arithmetic

end Cslib.Circuits
