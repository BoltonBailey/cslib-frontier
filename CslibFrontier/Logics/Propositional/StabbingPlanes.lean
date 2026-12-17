/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.CuttingPlanes.CoefficientSize
public import CslibFrontier.Logics.Propositional.Resolution.SizeWidth
public import CslibFrontier.Logics.Propositional.Tseitin
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Tseitin
import CslibFrontier.Logics.Propositional.CuttingPlanes.Resolution
import CslibFrontier.Logics.Propositional.Resolution.Tseitin
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stabbing Planes (`SP`) Proof System

This module formalizes the **Stabbing Planes** (`SP`) propositional proof system introduced by
Beame, Fleming, Impagliazzo, Kolokolova, Pankratov, Pitassi, and Robere
[BeameEtAl2018StabbingPlanes].

A Stabbing Planes refutation of a CNF `φ` over variable type `V` is a binary decision tree
(`StabbingPlanes.Tree φ ctx`) whose internal nodes branch on an integer linear hyperplane slab
`a · x ≤ b - 1` (left child, accumulating `-a · x ≥ 1 - b`) versus `a · x ≥ b` (right child,
accumulating `a · x ≥ b`), and whose leaves carry an explicit algebraic `[0, 1]^V`-Farkas
infeasibility certificate (`FarkasCert`) combining nonnegative integer multiples of arbitrarily
many clause inequalities `φ[i].toIneq` (`clauseMul : Fin φ.length → ℕ`), the path inequalities
`ctx`, and box axioms `x_v ≥ 0` and `-x_v ≥ -1` to obtain `0 ≥ B` with `1 ≤ B`. This matches
the full LP-emptiness leaf rule of [BeameEtAl2018StabbingPlanes] (every integer-coefficient LP
over `[0, 1]^V` that is infeasible over `ℝ` has a rational, hence cleared-denominator integer,
Farkas witness) without requiring external simplex axioms.

Every 0/1 assignment reaching a leaf falsifies the weighted clause sum
(`FarkasCert.not_holds_clauseSum`) and hence some active clause `φ[i]` (`0 < cert.clauseMul i`,
`FarkasCert.falsifies_of_holds`). The companion module
`CslibFrontier.Logics.Propositional.StabbingPlanes.LowerBounds` compiles general multi-clause
trees into real and deterministic communication protocols.

## Main definitions

* `Cslib.Logic.PL.StabbingPlanes.FarkasCert`: full multi-clause algebraic `[0, 1]^V`-Farkas leaf
  certificate in `ℤ`.
* `Cslib.Logic.PL.StabbingPlanes.FarkasCert.maxClauseMul`: maximum clause multiplier in a leaf
  certificate.
* `Cslib.Logic.PL.StabbingPlanes.Tree`: Stabbing Planes derivation tree parameterized by the
  accumulated path inequalities `ctx`.
* `Cslib.Logic.PL.StabbingPlanes.Tree.size`, `Tree.depth`, `Tree.maxCoeff`, `Tree.maxLeafMul`:
  node count, depth, maximum `ℓ_∞` internal hyperplane coefficient (reusing `Ineq.maxCoeff`), and
  maximum leaf clause multiplier.

## Main results

* `Cslib.Logic.PL.StabbingPlanes.FarkasCert.not_holds_clauseSum`,
  `Cslib.Logic.PL.StabbingPlanes.FarkasCert.falsifies_of_holds`,
  `Cslib.Logic.PL.StabbingPlanes.Tree.exists_falsified_clause`,
  `Cslib.Logic.PL.StabbingPlanes.Tree.not_satisfiable`: soundness and falsified-clause extraction.
* `Cslib.Logic.PL.StabbingPlanes.of_cuttingPlanes`: linear node bound from Cutting Planes
  for right-comb trees (`T.size ≤ 2 * ls.length + 1`, `T.depth ≤ ls.length`, preserving
  `maxCoeff`) [BeameEtAl2018StabbingPlanes].
* `Cslib.Logic.PL.StabbingPlanes.of_resolution`: node bound from Resolution via
  `CNF.RefutableInSize.cuttingPlanes` and `of_cuttingPlanes`.
* `Cslib.Logic.PL.StabbingPlanes.exists_tseitin_quasipoly`: unit-coefficient (`maxCoeff ≤ 1`)
  `SP` refutations of `CNF.tseitinFormula` for odd total charge [BeameEtAl2018StabbingPlanes].
  The node bound is quasi-polynomial in the vertex count for bounded non-loop degree and
  polynomially many edges.
* `Cslib.Logic.PL.StabbingPlanes.exists_tseitinExpander_sp_quasipoly_vs_pc_and_res`: explicit
  separation on `Tseitin.exists_expander_tseitinFormula` between unit-coefficient quasi-polynomial
  `SP` and linear `PC` degree (over every field of characteristic `≠ 2`), linear Resolution width,
  and exponential Resolution size.

## References

* [P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova, D. Pankratov, T. Pitassi, R. Robere,
  *Stabbing Planes*, ITCS 2018, LIPIcs vol. 94, pp. 10:1–10:20][BeameEtAl2018StabbingPlanes].
-/

public section

open Finset

namespace Cslib.Logic.PL.StabbingPlanes

noncomputable section

/-! ### Part 1: Algebraic `[0, 1]^V`-Farkas certificates and Stabbing Planes trees -/

/-- An algebraic `[0, 1]^V`-Farkas infeasibility witness for the full leaf polytope defined by
`φ` and the path inequalities `ctx` [BeameEtAl2018StabbingPlanes]: nonnegative integer multipliers
on the clause inequalities `φ[i].toIneq`, the path inequalities `ctx`, and the box axioms
`x_v ≥ 0` and `-x_v ≥ -1` sum to an inequality `0 ≥ B` with `1 ≤ B`.

When `clauseMul = 0`, the certificate witnesses that `ctx` alone is unsatisfiable over `[0, 1]^V`
(so no 0/1 assignment can reach this leaf). In general, every 0/1 assignment satisfying `ctx`
falsifies the weighted clause sum and therefore at least one clause `φ[i]` with
`0 < clauseMul i`. -/
structure FarkasCert (V : Type*) [DecidableEq V] (φ : CNF V) (ctx : List (Ineq V)) where
  /-- Nonnegative integer multipliers on the clause inequalities `φ[i].toIneq`. -/
  clauseMul : Fin φ.length → ℕ
  /-- Nonnegative integer multipliers on the accumulated path inequalities `ctx`. -/
  ctxMul : Fin ctx.length → ℕ
  /-- Nonnegative integer multipliers on the box axioms `x_v ≥ 0`. -/
  nonnegMul : V →₀ ℕ
  /-- Nonnegative integer multipliers on the box axioms `-x_v ≥ -1`. -/
  leOneMul : V →₀ ℕ
  /-- The combined inequality has zero coefficients and right-hand bound at least `1`. -/
  cert_sound :
    let tot : Ineq V :=
      (∑ i : Fin φ.length, clauseMul i • φ[i].toIneq) +
      (∑ i : Fin ctx.length, ctxMul i • ctx[i]) +
      nonnegMul.sum (fun v m => m • Ineq.nonneg v) +
      leOneMul.sum (fun v m => m • Ineq.leOne v)
    tot.coeff = 0 ∧ 1 ≤ tot.bound

/-- Maximum nonnegative integer multiplier placed on any clause inequality in `cert`. -/
@[expose] def FarkasCert.maxClauseMul {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} (cert : FarkasCert V φ ctx) : ℕ :=
  Finset.univ.sup cert.clauseMul

/-- A **Stabbing Planes** (`SP`) derivation tree for a CNF `φ` under accumulated path inequalities
`ctx` [BeameEtAl2018StabbingPlanes]: leaves carry `[0, 1]^V`-Farkas certificates, and internal nodes
branch on the integer slab `a · x ≤ b - 1` (`-a · x ≥ 1 - b`) versus `a · x ≥ b`. -/
inductive Tree {V : Type*} [DecidableEq V] (φ : CNF V) : List (Ineq V) → Type _ where
  /-- Leaf closed by a `[0, 1]^V`-Farkas infeasibility certificate. -/
  | leaf {ctx : List (Ineq V)} (cert : FarkasCert V φ ctx) : Tree φ ctx
  /-- Internal slab query branching on `a · x ≤ b - 1` (left) vs. `a · x ≥ b` (right). -/
  | branch {ctx : List (Ineq V)} (a : V →₀ ℤ) (b : ℤ)
      (left : Tree φ (Ineq.mk (-a) (1 - b) :: ctx))
      (right : Tree φ (Ineq.mk a b :: ctx)) : Tree φ ctx

/-- Total number of nodes (leaves plus internal slab queries) in a Stabbing Planes tree. -/
@[expose] def Tree.size {V : Type*} [DecidableEq V] {φ : CNF V} {ctx : List (Ineq V)} :
    Tree φ ctx → ℕ
  | .leaf _ => 1
  | .branch _ _ l r => 1 + l.size + r.size

/-- Maximum number of internal slab queries along any root-to-leaf path. -/
@[expose] def Tree.depth {V : Type*} [DecidableEq V] {φ : CNF V} {ctx : List (Ineq V)} :
    Tree φ ctx → ℕ
  | .leaf _ => 0
  | .branch _ _ l r => 1 + max l.depth r.depth

/-- Maximum `ℓ_∞` magnitude of any coefficient appearing in an internal slab query, reusing
`Ineq.maxCoeff`. -/
@[expose] def Tree.maxCoeff {V : Type*} [DecidableEq V] {φ : CNF V} {ctx : List (Ineq V)} :
    Tree φ ctx → ℕ
  | .leaf _ => 0
  | .branch a b l r => max (Ineq.mk a b).maxCoeff (max l.maxCoeff r.maxCoeff)

/-- Maximum clause multiplier occurring in any leaf certificate of `T`. -/
@[expose] def Tree.maxLeafMul {V : Type*} [DecidableEq V] {φ : CNF V} {ctx : List (Ineq V)} :
    Tree φ ctx → ℕ
  | .leaf cert => cert.maxClauseMul
  | .branch _ _ l r => max l.maxLeafMul r.maxLeafMul

/-- Every Stabbing Planes tree has at least `1` node. -/
theorem Tree.one_le_size {V : Type*} [DecidableEq V] {φ : CNF V} {ctx : List (Ineq V)}
    (T : Tree φ ctx) : 1 ≤ T.size := by
  cases T
  · simp [Tree.size]
  · simp [Tree.size]; omega

/-! ### Part 2: Soundness and falsified-clause extraction -/

private theorem holds_finsupp_sum {V : Type*} {σ : V → Bool} {f : V →₀ ℕ} {g : V → Ineq V}
    (hg : ∀ v, (g v).Holds σ) :
    (f.sum fun v m => m • g v).Holds σ := by
  rw [Finsupp.sum]
  have hsum : ∀ (s : Finset V), (∑ v ∈ s, f v • g v).Holds σ := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp [Ineq.Holds]
    | insert v s hv ih =>
      rw [Finset.sum_insert hv]
      exact ((hg v).nsmul (f v)).add ih
  exact hsum f.support

private theorem holds_fin_sum_of_active {V : Type*} {σ : V → Bool} {ctx : List (Ineq V)}
    {mul : Fin ctx.length → ℕ} (hctx : ∀ i : Fin ctx.length, 0 < mul i → ctx[i].Holds σ) :
    (∑ i : Fin ctx.length, mul i • ctx[i]).Holds σ := by
  have hterm : ∀ i : Fin ctx.length, (mul i • ctx[i]).Holds σ := fun i => by
    rcases Nat.eq_zero_or_pos (mul i) with hz | hpos
    · simp [hz, Ineq.Holds]
    · exact (hctx i hpos).nsmul (mul i)
  have hsum : ∀ (s : Finset (Fin ctx.length)), (∑ i ∈ s, mul i • ctx[i]).Holds σ := by
    intro s
    induction s using Finset.induction with
    | empty => simp [Ineq.Holds]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hterm i).add ih
  exact hsum Finset.univ

private theorem not_holds_of_coeff_zero_bound_ge_one {V : Type*} {σ : V → Bool} {I : Ineq V}
    (hcoeff : I.coeff = 0) (hbound : 1 ≤ I.bound) : ¬ I.Holds σ := by
  intro h
  have hlhs : I.lhs σ = 0 := by
    rw [Ineq.lhs_eq_finsuppSum, hcoeff, Finsupp.sum_zero_index]
  rw [Ineq.Holds, hlhs] at h
  omega

/-- Any 0/1 assignment `σ` satisfying every active path inequality (`0 < cert.ctxMul i`) in `ctx`
violates the nonnegative weighted sum of clause inequalities in a `FarkasCert V φ ctx`. -/
theorem FarkasCert.not_holds_clauseSum_of_active {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} (cert : FarkasCert V φ ctx) {σ : V → Bool}
    (hctx : ∀ i : Fin ctx.length, 0 < cert.ctxMul i → ctx[i].Holds σ) :
    ¬ (∑ i : Fin φ.length, cert.clauseMul i • φ[i].toIneq).Holds σ := by
  rcases cert with ⟨cmul, ctxMul, nnMul, loMul, hsound⟩
  intro hcl
  have hbase :
      ((∑ i : Fin ctx.length, ctxMul i • ctx[i]) +
        nnMul.sum (fun v m => m • Ineq.nonneg v) +
        loMul.sum (fun v m => m • Ineq.leOne v)).Holds σ :=
    ((holds_fin_sum_of_active hctx).add (holds_finsupp_sum (Ineq.holds_nonneg σ))).add
      (holds_finsupp_sum (Ineq.holds_leOne σ))
  have htot :
      ((∑ i : Fin φ.length, cmul i • φ[i].toIneq) +
        (∑ i : Fin ctx.length, ctxMul i • ctx[i]) +
        nnMul.sum (fun v m => m • Ineq.nonneg v) +
        loMul.sum (fun v m => m • Ineq.leOne v)).Holds σ := by
    simpa only [add_assoc] using hcl.add hbase
  exact not_holds_of_coeff_zero_bound_ge_one hsound.1 hsound.2 htot

/-- Any 0/1 assignment `σ` satisfying every path inequality in `ctx` violates the nonnegative
weighted sum of clause inequalities in a `FarkasCert V φ ctx`. -/
theorem FarkasCert.not_holds_clauseSum {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} (cert : FarkasCert V φ ctx) {σ : V → Bool}
    (hctx : ∀ I ∈ ctx, I.Holds σ) :
    ¬ (∑ i : Fin φ.length, cert.clauseMul i • φ[i].toIneq).Holds σ :=
  cert.not_holds_clauseSum_of_active fun i _ => hctx ctx[i] (List.getElem_mem i.isLt)

/-- **Active-context leaf soundness and falsified-clause extraction**: if a 0/1 assignment `σ`
satisfies every active path inequality (`0 < cert.ctxMul i`) in `ctx`, then any
`FarkasCert V φ ctx` has some active clause `φ[i]` (`0 < cert.clauseMul i`) falsified by `σ`. -/
theorem FarkasCert.falsifies_of_active {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} (cert : FarkasCert V φ ctx) {σ : V → Bool}
    (hctx : ∀ i : Fin ctx.length, 0 < cert.ctxMul i → ctx[i].Holds σ) :
    ∃ i : Fin φ.length, 0 < cert.clauseMul i ∧ φ[i].eval σ = false := by
  by_contra hall
  push Not at hall
  apply cert.not_holds_clauseSum_of_active hctx
  have hterm : ∀ i : Fin φ.length, (cert.clauseMul i • φ[i].toIneq).Holds σ := fun i => by
    rcases Nat.eq_zero_or_pos (cert.clauseMul i) with hz | hpos
    · simp [hz, Ineq.Holds]
    · have htrue : φ[i].eval σ = true := Bool.eq_true_of_not_eq_false (hall i hpos)
      exact ((Clause.holds_toIneq_iff σ φ[i]).2 htrue).nsmul (cert.clauseMul i)
  have hsum : ∀ s : Finset (Fin φ.length),
      (∑ i ∈ s, cert.clauseMul i • φ[i].toIneq).Holds σ := by
    intro s
    induction s using Finset.induction with
    | empty => simp [Ineq.Holds]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hterm i).add ih
  exact hsum Finset.univ

/-- **Leaf soundness and falsified-clause extraction**: if a 0/1 assignment `σ` satisfies every
inequality in `ctx`, then any `FarkasCert V φ ctx` has some active clause `φ[i]`
(`0 < cert.clauseMul i`) falsified by `σ`. In particular, a leaf with `clauseMul = 0` is
unreachable by any 0/1 assignment. -/
theorem FarkasCert.falsifies_of_holds {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} (cert : FarkasCert V φ ctx) {σ : V → Bool}
    (hctx : ∀ I ∈ ctx, I.Holds σ) :
    ∃ i : Fin φ.length, 0 < cert.clauseMul i ∧ φ[i].eval σ = false :=
  cert.falsifies_of_active fun i _ => hctx ctx[i] (List.getElem_mem i.isLt)

/-- Every 0/1 assignment `σ` satisfying `ctx` follows a root-to-leaf path of `T` to a clause
`c ∈ φ` falsified by `σ`. -/
theorem Tree.exists_falsified_clause {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} (T : Tree φ ctx) {σ : V → Bool}
    (hctx : ∀ I ∈ ctx, I.Holds σ) :
    ∃ c ∈ φ, c.eval σ = false := by
  induction T with
  | leaf cert =>
    obtain ⟨i, -, hfalse⟩ := cert.falsifies_of_holds hctx
    exact ⟨φ[i], List.getElem_mem i.isLt, hfalse⟩
  | branch a b l r ihl ihr =>
    by_cases hge : b ≤ (Ineq.mk a b).lhs σ
    · refine ihr fun I hI => ?_
      rcases List.mem_cons.1 hI with rfl | hmem
      · exact hge
      · exact hctx I hmem
    · refine ihl fun I hI => ?_
      rcases List.mem_cons.1 hI with rfl | hmem
      · have hneg : (Ineq.mk (-a) (1 - b)).lhs σ = (-1 : ℤ) * (Ineq.mk a b).lhs σ :=
          Ineq.lhs_of_coeff_eq_smul σ (by simp)
        rw [Ineq.Holds, hneg]
        change 1 - b ≤ (-1 : ℤ) * (Ineq.mk a b).lhs σ
        omega
      · exact hctx I hmem

/-- **Soundness of Stabbing Planes**: any Stabbing Planes refutation `Tree φ []` certifies that
`φ` is unsatisfiable [BeameEtAl2018StabbingPlanes]. -/
theorem Tree.not_satisfiable {V : Type*} [DecidableEq V] {φ : CNF V}
    (T : Tree φ []) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨c, hc, hfalse⟩ := T.exists_falsified_clause (σ := σ) (by simp)
  have htrue : c.eval σ = true := (CNF.eval_eq_true_iff σ φ).1 hσ c hc
  rw [hfalse] at htrue
  exact Bool.noConfusion htrue

/-! ### Part 3: Positive linear derivation calculus (`Derives`) for algebraic leaves -/

/-- A positive integer linear combination of `ctx` and the box axioms `x_v ≥ 0`, `-x_v ≥ -1`
deriving an inequality `I` (same coefficients, bound at least `I.bound`). Internal helper for
constructing `FarkasCert` leaves cleanly across both Cutting Planes simulation and Tseitin
refutations. -/
private structure Derives {V : Type*} [DecidableEq V] (ctx : List (Ineq V)) (I : Ineq V) where
  ctxMul : Fin ctx.length → ℕ
  nonnegMul : V →₀ ℕ
  leOneMul : V →₀ ℕ
  sound :
    let tot : Ineq V :=
      (∑ i : Fin ctx.length, ctxMul i • ctx[i]) +
      nonnegMul.sum (fun v m => m • Ineq.nonneg v) +
      leOneMul.sum (fun v m => m • Ineq.leOne v)
    tot.coeff = I.coeff ∧ I.bound ≤ tot.bound

private theorem exists_fin_getElem_of_mem {α : Type*} {l : List α} {a : α} (h : a ∈ l) :
    ∃ i : Fin l.length, l[i] = a := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 h
  exact ⟨⟨k, hk⟩, hget⟩

private theorem Derives.sound_zero {V : Type*} (ctx : List (Ineq V)) :
    let tot : Ineq V :=
      (∑ i : Fin ctx.length, (0 : ℕ) • ctx[i]) +
      (0 : V →₀ ℕ).sum (fun v m => m • Ineq.nonneg v) +
      (0 : V →₀ ℕ).sum (fun v m => m • Ineq.leOne v)
    tot.coeff = (0 : Ineq V).coeff ∧ (0 : Ineq V).bound ≤ tot.bound := by
  simp

private def Derives.zero {V : Type*} [DecidableEq V] (ctx : List (Ineq V)) :
    Derives ctx (0 : Ineq V) where
  ctxMul := fun _ => 0
  nonnegMul := 0
  leOneMul := 0
  sound := Derives.sound_zero ctx

private theorem Derives.sound_ofIdx {V : Type*} {ctx : List (Ineq V)}
    (i : Fin ctx.length) :
    let tot : Ineq V :=
      (∑ j : Fin ctx.length, (if j = i then 1 else 0) • ctx[j]) +
      (0 : V →₀ ℕ).sum (fun v m => m • Ineq.nonneg v) +
      (0 : V →₀ ℕ).sum (fun v m => m • Ineq.leOne v)
    tot.coeff = ctx[i].coeff ∧ ctx[i].bound ≤ tot.bound := by
  constructor <;> simp

private def Derives.ofIdx {V : Type*} [DecidableEq V] {ctx : List (Ineq V)}
    (i : Fin ctx.length) : Derives ctx ctx[i] where
  ctxMul := fun j => if j = i then 1 else 0
  nonnegMul := 0
  leOneMul := 0
  sound := Derives.sound_ofIdx i

private theorem Derives.sound_ofMem {V : Type*} {ctx : List (Ineq V)} {I : Ineq V}
    (hI : I ∈ ctx) :
    let idx : Fin ctx.length := Classical.choose (exists_fin_getElem_of_mem hI)
    let tot : Ineq V :=
      (∑ j : Fin ctx.length, (if j = idx then 1 else 0) • ctx[j]) +
      (0 : V →₀ ℕ).sum (fun v m => m • Ineq.nonneg v) +
      (0 : V →₀ ℕ).sum (fun v m => m • Ineq.leOne v)
    tot.coeff = I.coeff ∧ I.bound ≤ tot.bound := by
  intro idx
  have hget : ctx[idx.val] = I := Classical.choose_spec (exists_fin_getElem_of_mem hI)
  constructor <;> simp [hget]

private def Derives.ofMem {V : Type*} [DecidableEq V] {ctx : List (Ineq V)} {I : Ineq V}
    (hI : I ∈ ctx) : Derives ctx I :=
  let idx : Fin ctx.length := Classical.choose (exists_fin_getElem_of_mem hI)
  { ctxMul := fun j => if j = idx then 1 else 0
    nonnegMul := 0
    leOneMul := 0
    sound := Derives.sound_ofMem hI }

private theorem Derives.sound_nonneg {V : Type*} (ctx : List (Ineq V)) (v : V) :
    let tot : Ineq V :=
      (∑ i : Fin ctx.length, (0 : ℕ) • ctx[i]) +
      (Finsupp.single v (1 : ℕ)).sum (fun w m => m • Ineq.nonneg w) +
      (0 : V →₀ ℕ).sum (fun w m => m • Ineq.leOne w)
    tot.coeff = (Ineq.nonneg v).coeff ∧ (Ineq.nonneg v).bound ≤ tot.bound := by
  simp [Finsupp.sum_single_index]

private def Derives.nonneg {V : Type*} [DecidableEq V] (ctx : List (Ineq V)) (v : V) :
    Derives ctx (Ineq.nonneg v) where
  ctxMul := fun _ => 0
  nonnegMul := Finsupp.single v 1
  leOneMul := 0
  sound := Derives.sound_nonneg ctx v

private theorem Derives.sound_leOne {V : Type*} (ctx : List (Ineq V)) (v : V) :
    let tot : Ineq V :=
      (∑ i : Fin ctx.length, (0 : ℕ) • ctx[i]) +
      (0 : V →₀ ℕ).sum (fun w m => m • Ineq.nonneg w) +
      (Finsupp.single v (1 : ℕ)).sum (fun w m => m • Ineq.leOne w)
    tot.coeff = (Ineq.leOne v).coeff ∧ (Ineq.leOne v).bound ≤ tot.bound := by
  simp [Finsupp.sum_single_index]

private def Derives.leOne {V : Type*} [DecidableEq V] (ctx : List (Ineq V)) (v : V) :
    Derives ctx (Ineq.leOne v) where
  ctxMul := fun _ => 0
  nonnegMul := 0
  leOneMul := Finsupp.single v 1
  sound := Derives.sound_leOne ctx v

private theorem finsupp_sum_add_nsmul {V : Type*} (f g : V →₀ ℕ) (h : V → Ineq V) :
    (f + g).sum (fun v m => m • h v) =
      f.sum (fun v m => m • h v) + g.sum (fun v m => m • h v) :=
  Finsupp.sum_add_index' (fun _ => zero_nsmul _) (fun _ _ _ => add_nsmul _ _ _)

private theorem finsupp_sum_smul_nsmul {V : Type*} (c : ℕ) (f : V →₀ ℕ) (h : V → Ineq V) :
    (c • f).sum (fun v m => m • h v) = c • f.sum (fun v m => m • h v) := by
  rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · have hsup : (c • f).support = f.support := by
      ext v
      simp [Finsupp.mem_support_iff, hc.ne']
    rw [hsup]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [smul_smul]

private theorem Derives.sound_add {V : Type*} [DecidableEq V] {ctx : List (Ineq V)} {I J : Ineq V}
    (dI : Derives ctx I) (dJ : Derives ctx J) :
    let tot : Ineq V :=
      (∑ i : Fin ctx.length, (dI.ctxMul i + dJ.ctxMul i) • ctx[i]) +
      (dI.nonnegMul + dJ.nonnegMul).sum (fun v m => m • Ineq.nonneg v) +
      (dI.leOneMul + dJ.leOneMul).sum (fun v m => m • Ineq.leOne v)
    tot.coeff = (I + J).coeff ∧ (I + J).bound ≤ tot.bound := by
  have hsum : (∑ i : Fin ctx.length, (dI.ctxMul i + dJ.ctxMul i) • ctx[i]) =
      (∑ i : Fin ctx.length, dI.ctxMul i • ctx[i]) +
      (∑ i : Fin ctx.length, dJ.ctxMul i • ctx[i]) := by
    simp_rw [add_nsmul, Finset.sum_add_distrib]
  have hnn := finsupp_sum_add_nsmul dI.nonnegMul dJ.nonnegMul Ineq.nonneg
  have hlo := finsupp_sum_add_nsmul dI.leOneMul dJ.leOneMul Ineq.leOne
  have hI := dI.sound
  have hJ := dJ.sound
  constructor
  · simp only [Ineq.coeff_add, hsum, hnn, hlo]
    have hcI := hI.1
    have hcJ := hJ.1
    simp only [Ineq.coeff_add] at hcI hcJ
    rw [← hcI, ← hcJ]
    abel
  · simp only [Ineq.bound_add, hsum, hnn, hlo]
    have hbI := hI.2
    have hbJ := hJ.2
    simp only [Ineq.bound_add] at hbI hbJ
    linarith

private def Derives.add {V : Type*} [DecidableEq V] {ctx : List (Ineq V)} {I J : Ineq V}
    (dI : Derives ctx I) (dJ : Derives ctx J) : Derives ctx (I + J) where
  ctxMul := fun i => dI.ctxMul i + dJ.ctxMul i
  nonnegMul := dI.nonnegMul + dJ.nonnegMul
  leOneMul := dI.leOneMul + dJ.leOneMul
  sound := Derives.sound_add dI dJ

private theorem Derives.sound_nsmul {V : Type*} [DecidableEq V] {ctx : List (Ineq V)} {I : Ineq V}
    (c : ℕ) (dI : Derives ctx I) :
    let tot : Ineq V :=
      (∑ i : Fin ctx.length, (c * dI.ctxMul i) • ctx[i]) +
      (c • dI.nonnegMul).sum (fun v m => m • Ineq.nonneg v) +
      (c • dI.leOneMul).sum (fun v m => m • Ineq.leOne v)
    tot.coeff = (c • I).coeff ∧ (c • I).bound ≤ tot.bound := by
  have hsum : (∑ i : Fin ctx.length, (c * dI.ctxMul i) • ctx[i]) =
      c • (∑ i : Fin ctx.length, dI.ctxMul i • ctx[i]) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, mul_nsmul]
  have hnn := finsupp_sum_smul_nsmul c dI.nonnegMul Ineq.nonneg
  have hlo := finsupp_sum_smul_nsmul c dI.leOneMul Ineq.leOne
  have hI := dI.sound
  have htot :
      (∑ i : Fin ctx.length, (c * dI.ctxMul i) • ctx[i]) +
        (c • dI.nonnegMul).sum (fun v m => m • Ineq.nonneg v) +
        (c • dI.leOneMul).sum (fun v m => m • Ineq.leOne v) =
      c • ((∑ i : Fin ctx.length, dI.ctxMul i • ctx[i]) +
        dI.nonnegMul.sum (fun v m => m • Ineq.nonneg v) +
        dI.leOneMul.sum (fun v m => m • Ineq.leOne v)) := by
    rw [hsum, hnn, hlo, smul_add, smul_add]
  dsimp only
  rw [htot]
  constructor
  · simp only [Ineq.coeff_nsmul, hI.1]
  · simp only [Ineq.bound_nsmul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hI.2 (Int.natCast_nonneg c)

private def Derives.nsmul {V : Type*} [DecidableEq V] {ctx : List (Ineq V)} {I : Ineq V}
    (c : ℕ) (dI : Derives ctx I) : Derives ctx (c • I) where
  ctxMul := fun i => c * dI.ctxMul i
  nonnegMul := c • dI.nonnegMul
  leOneMul := c • dI.leOneMul
  sound := Derives.sound_nsmul c dI

private theorem Derives.sound_weaken {V : Type*} [DecidableEq V] {ctx ctx' : List (Ineq V)}
    {I : Ineq V} (d : Derives ctx I) (hsub : ∀ J ∈ ctx, J ∈ ctx') :
    let mapIdx (i : Fin ctx.length) : Fin ctx'.length :=
      Classical.choose (exists_fin_getElem_of_mem (hsub ctx[i] (List.getElem_mem i.isLt)))
    let tot : Ineq V :=
      (∑ j : Fin ctx'.length,
        (∑ i : Fin ctx.length, if mapIdx i = j then d.ctxMul i else 0) • ctx'[j]) +
      d.nonnegMul.sum (fun v m => m • Ineq.nonneg v) +
      d.leOneMul.sum (fun v m => m • Ineq.leOne v)
    tot.coeff = I.coeff ∧ I.bound ≤ tot.bound := by
  intro mapIdx
  have hsum : (∑ j : Fin ctx'.length,
      (∑ i : Fin ctx.length, if mapIdx i = j then d.ctxMul i else 0) • ctx'[j]) =
      ∑ i : Fin ctx.length, d.ctxMul i • ctx[i] := by
    have h1 : ∀ j : Fin ctx'.length,
        (∑ i : Fin ctx.length, if mapIdx i = j then d.ctxMul i else 0) • ctx'[j] =
        ∑ i : Fin ctx.length, (if mapIdx i = j then d.ctxMul i else 0) • ctx'[j] :=
      fun j => Finset.sum_smul ..
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (mapIdx i)]
    · have hget : ctx'[mapIdx i] = ctx[i] :=
        Classical.choose_spec (exists_fin_getElem_of_mem (hsub ctx[i] (List.getElem_mem i.isLt)))
      simp [hget]
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ (mapIdx i)) h
  dsimp only
  rw [hsum]
  exact d.sound

private def Derives.weaken {V : Type*} [DecidableEq V] {ctx ctx' : List (Ineq V)} {I : Ineq V}
    (d : Derives ctx I) (hsub : ∀ J ∈ ctx, J ∈ ctx') : Derives ctx' I :=
  let mapIdx (i : Fin ctx.length) : Fin ctx'.length :=
    Classical.choose (exists_fin_getElem_of_mem (hsub ctx[i] (List.getElem_mem i.isLt)))
  { ctxMul := fun j => ∑ i : Fin ctx.length, if mapIdx i = j then d.ctxMul i else 0
    nonnegMul := d.nonnegMul
    leOneMul := d.leOneMul
    sound := Derives.sound_weaken d hsub }

private def Derives.castIneq {V : Type*} [DecidableEq V] {ctx : List (Ineq V)} {I J : Ineq V}
    (d : Derives ctx I) (hcoeff : I.coeff = J.coeff) (hbound : J.bound ≤ I.bound) :
    Derives ctx J where
  ctxMul := d.ctxMul
  nonnegMul := d.nonnegMul
  leOneMul := d.leOneMul
  sound := ⟨d.sound.1.trans hcoeff, hbound.trans d.sound.2⟩

private theorem Derives.cert_sound_toFarkasCertNone {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} {I : Ineq V} (d : Derives ctx I)
    (hcoeff : I.coeff = 0) (hbound : 1 ≤ I.bound) :
    let tot : Ineq V :=
      (∑ i : Fin φ.length, (0 : ℕ) • φ[i].toIneq) +
      (∑ i : Fin ctx.length, d.ctxMul i • ctx[i]) +
      d.nonnegMul.sum (fun v m => m • Ineq.nonneg v) +
      d.leOneMul.sum (fun v m => m • Ineq.leOne v)
    tot.coeff = 0 ∧ 1 ≤ tot.bound := by
  dsimp only
  simp only [zero_nsmul, Finset.sum_const_zero, zero_add]
  exact ⟨d.sound.1.trans hcoeff, hbound.trans d.sound.2⟩

private def Derives.toFarkasCertNone {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} {I : Ineq V} (d : Derives ctx I)
    (hcoeff : I.coeff = 0) (hbound : 1 ≤ I.bound) : FarkasCert V φ ctx where
  clauseMul := fun _ => 0
  ctxMul := d.ctxMul
  nonnegMul := d.nonnegMul
  leOneMul := d.leOneMul
  cert_sound := Derives.cert_sound_toFarkasCertNone d hcoeff hbound

private theorem Derives.maxClauseMul_toFarkasCertNone {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} {I : Ineq V} (d : Derives ctx I)
    (hcoeff : I.coeff = 0) (hbound : 1 ≤ I.bound) :
    (d.toFarkasCertNone (φ := φ) hcoeff hbound).maxClauseMul = 0 := by
  simp [FarkasCert.maxClauseMul, Derives.toFarkasCertNone]

private theorem Derives.cert_sound_toFarkasCertClause {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} {c : Clause V} (hc : c ∈ φ) (k : ℕ) {I : Ineq V} (d : Derives ctx I)
    (hcoeff : (k • c.toIneq + I).coeff = 0) (hbound : 1 ≤ (k • c.toIneq + I).bound) :
    let idx : Fin φ.length := Classical.choose (exists_fin_getElem_of_mem hc)
    let tot : Ineq V :=
      (∑ i : Fin φ.length, (if i = idx then k else 0) • φ[i].toIneq) +
      (∑ i : Fin ctx.length, d.ctxMul i • ctx[i]) +
      d.nonnegMul.sum (fun v m => m • Ineq.nonneg v) +
      d.leOneMul.sum (fun v m => m • Ineq.leOne v)
    tot.coeff = 0 ∧ 1 ≤ tot.bound := by
  intro idx
  have hget : φ[idx] = c := Classical.choose_spec (exists_fin_getElem_of_mem hc)
  have hsum : (∑ i : Fin φ.length, (if i = idx then k else 0) • φ[i].toIneq) =
      k • c.toIneq := by
    rw [Finset.sum_eq_single idx]
    · simp [hget]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ idx) h
  dsimp only
  rw [hsum]
  have hd := d.sound
  constructor
  · simp only [Ineq.coeff_add] at hcoeff ⊢
    have hc' := hd.1
    simp only [Ineq.coeff_add] at hc'
    rw [← hcoeff, ← hc']
    abel
  · simp only [Ineq.bound_add] at hbound ⊢
    have hb := hd.2
    simp only [Ineq.bound_add] at hb
    linarith

private def Derives.toFarkasCertClause {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} {c : Clause V} (hc : c ∈ φ) (k : ℕ) {I : Ineq V} (d : Derives ctx I)
    (hcoeff : (k • c.toIneq + I).coeff = 0) (hbound : 1 ≤ (k • c.toIneq + I).bound) :
    FarkasCert V φ ctx :=
  let idx : Fin φ.length := Classical.choose (exists_fin_getElem_of_mem hc)
  { clauseMul := fun i => if i = idx then k else 0
    ctxMul := d.ctxMul
    nonnegMul := d.nonnegMul
    leOneMul := d.leOneMul
    cert_sound := Derives.cert_sound_toFarkasCertClause hc k d hcoeff hbound }

private theorem Derives.maxClauseMul_toFarkasCertClause_le {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} {c : Clause V} (hc : c ∈ φ) (k : ℕ) {I : Ineq V} (d : Derives ctx I)
    (hcoeff : (k • c.toIneq + I).coeff = 0) (hbound : 1 ≤ (k • c.toIneq + I).bound) :
    (d.toFarkasCertClause hc k hcoeff hbound).maxClauseMul ≤ k := by
  refine Finset.sup_le fun i _ => ?_
  change (if i = _ then k else 0) ≤ k
  split_ifs <;> omega

private def Derives.listSum {V ι : Type*} [DecidableEq V] {ctx : List (Ineq V)} :
    ∀ (l : List ι) (f : ι → Ineq V), (∀ i ∈ l, Derives ctx (f i)) →
      Derives ctx (l.map f).sum
  | [], _, _ => Derives.zero ctx
  | a :: l, f, hf =>
    (hf a (List.mem_cons_self ..)).add
      (Derives.listSum l f fun i hi => hf i (List.mem_cons_of_mem a hi))

private theorem listSum_toList_eq_sum {V ι : Type*} (s : Finset ι) (f : ι → Ineq V) :
    (s.toList.map f).sum = ∑ i ∈ s, f i := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

private def Derives.sum {V ι : Type*} [DecidableEq V] {ctx : List (Ineq V)}
    (s : Finset ι) (f : ι → Ineq V) (hf : ∀ i ∈ s, Derives ctx (f i)) :
    Derives ctx (∑ i ∈ s, f i) :=
  (Derives.listSum s.toList f fun i hi => hf i (Finset.mem_toList.1 hi)).castIneq
    (congrArg Ineq.coeff (listSum_toList_eq_sum s f))
    (congrArg Ineq.bound (listSum_toList_eq_sum s f)).ge

/-! ### Part 4: Linear node bound from Cutting Planes (`BeameEtAl2018StabbingPlanes`) -/

private theorem tree_of_isProof_step {V : Type*} [DecidableEq V] {φ : CNF V}
    {ls ctx : List (Ineq V)} (I : Ineq V) (hcont : Tree φ ((I :: ls) ++ ctx))
    (cert : FarkasCert V φ (Ineq.mk (-I.coeff) (1 - I.bound) :: (ls ++ ctx)))
    (hcert : cert.maxClauseMul ≤ 1)
    (ih : ∀ (Tmid : Tree φ (ls ++ ctx)),
      ∃ T : Tree φ ctx,
        T.size ≤ 2 * ls.length + Tmid.size ∧
        T.depth ≤ ls.length + Tmid.depth ∧
        T.maxCoeff ≤ max (ls.foldr (fun J m => max J.maxCoeff m) 0) Tmid.maxCoeff ∧
        T.maxLeafMul ≤ max 1 Tmid.maxLeafMul) :
    ∃ T : Tree φ ctx,
      T.size ≤ 2 * (I :: ls).length + hcont.size ∧
      T.depth ≤ (I :: ls).length + hcont.depth ∧
      T.maxCoeff ≤ max ((I :: ls).foldr (fun J m => max J.maxCoeff m) 0) hcont.maxCoeff ∧
      T.maxLeafMul ≤ max 1 hcont.maxLeafMul := by
  let Tmid : Tree φ (ls ++ ctx) := Tree.branch I.coeff I.bound (Tree.leaf cert) hcont
  obtain ⟨T, hsz, hdp, hmc, hlm⟩ := ih Tmid
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · simp only [Tmid, Tree.size, List.length_cons] at hsz ⊢; omega
  · simp only [Tmid, Tree.depth, List.length_cons] at hdp ⊢; omega
  · simp only [Tmid, Tree.maxCoeff, List.foldr_cons] at hmc ⊢
    have h0 : (Ineq.mk I.coeff I.bound).maxCoeff = I.maxCoeff := rfl
    rw [h0] at hmc
    omega
  · simp only [Tmid, Tree.maxLeafMul] at hlm; omega

private theorem tree_of_isProof_derives {V : Type*} [DecidableEq V] {φ : CNF V}
    {ls ctx : List (Ineq V)} (I : Ineq V) (hcont : Tree φ ((I :: ls) ++ ctx))
    (dI : Derives (Ineq.mk (-I.coeff) (1 - I.bound) :: (ls ++ ctx)) I)
    (ih : ∀ (Tmid : Tree φ (ls ++ ctx)),
      ∃ T : Tree φ ctx,
        T.size ≤ 2 * ls.length + Tmid.size ∧
        T.depth ≤ ls.length + Tmid.depth ∧
        T.maxCoeff ≤ max (ls.foldr (fun J m => max J.maxCoeff m) 0) Tmid.maxCoeff ∧
        T.maxLeafMul ≤ max 1 Tmid.maxLeafMul) :
    ∃ T : Tree φ ctx,
      T.size ≤ 2 * (I :: ls).length + hcont.size ∧
      T.depth ≤ (I :: ls).length + hcont.depth ∧
      T.maxCoeff ≤ max ((I :: ls).foldr (fun J m => max J.maxCoeff m) 0) hcont.maxCoeff ∧
      T.maxLeafMul ≤ max 1 hcont.maxLeafMul := by
  let negI : Ineq V := Ineq.mk (-I.coeff) (1 - I.bound)
  have d : Derives (negI :: (ls ++ ctx)) (I + negI) :=
    dI.add (Derives.ofIdx ⟨0, by simp⟩)
  exact tree_of_isProof_step I hcont
    (d.toFarkasCertNone (by simp [negI]) (by simp [negI]))
    (by rw [d.maxClauseMul_toFarkasCertNone]; exact Nat.zero_le 1) ih

private theorem tree_of_isProof {V : Type*} [DecidableEq V] {φ : CNF V} {ls : List (Ineq V)}
    (hproof : CuttingPlanes.IsProof φ.toIneqs ls)
    {ctx : List (Ineq V)} (hcont : Tree φ (ls ++ ctx)) :
    ∃ T : Tree φ ctx,
      T.size ≤ 2 * ls.length + hcont.size ∧
      T.depth ≤ ls.length + hcont.depth ∧
      T.maxCoeff ≤ max (ls.foldr (fun I m => max I.maxCoeff m) 0) hcont.maxCoeff ∧
      T.maxLeafMul ≤ max 1 hcont.maxLeafMul := by
  induction hproof generalizing ctx with
  | nil =>
    exact ⟨hcont, by simp, by simp, by simp, le_max_right _ _⟩
  | hyp h hI ih =>
    rename_i ls I
    obtain ⟨c, hc, rfl⟩ := hI
    let negI : Ineq V := Ineq.mk (-c.toIneq.coeff) (1 - c.toIneq.bound)
    have d0 : Derives (negI :: (ls ++ ctx)) negI := Derives.ofIdx ⟨0, by simp⟩
    exact tree_of_isProof_step c.toIneq hcont
      (d0.toFarkasCertClause hc 1 (by simp [negI]) (by simp [negI]))
      (d0.maxClauseMul_toFarkasCertClause_le hc 1 _ _) ih
  | nonneg h v ih =>
    exact tree_of_isProof_derives (Ineq.nonneg v) hcont (Derives.nonneg _ v) ih
  | leOne h v ih =>
    exact tree_of_isProof_derives (Ineq.leOne v) hcont (Derives.leOne _ v) ih
  | add h hA hB ih =>
    rename_i ls A B
    exact tree_of_isProof_derives (A + B) hcont
      ((Derives.ofMem (List.mem_cons_of_mem _ (List.mem_append_left ctx hA))).add
        (Derives.ofMem (List.mem_cons_of_mem _ (List.mem_append_left ctx hB)))) ih
  | smul h c hc hA ih =>
    rename_i ls A
    exact tree_of_isProof_derives (c • A) hcont
      ((Derives.ofMem (List.mem_cons_of_mem _ (List.mem_append_left ctx hA))).nsmul c) ih
  | div h c hc hdvd hA ih =>
    rename_i ls A
    let I : Ineq V := A.div c
    let negI : Ineq V := Ineq.mk (-I.coeff) (1 - I.bound)
    have dA : Derives (negI :: (ls ++ ctx)) A :=
      Derives.ofMem (List.mem_cons_of_mem _ (List.mem_append_left ctx hA))
    have d0 : Derives (negI :: (ls ++ ctx)) negI := Derives.ofIdx ⟨0, by simp⟩
    have hcoeff_zero : (A + c • negI).coeff = 0 := by
      simp only [Ineq.coeff_add, Ineq.coeff_nsmul, negI, smul_neg, I]
      have hsmul : c • (A.div c).coeff = A.coeff := by
        simpa only [← Nat.cast_smul_eq_nsmul ℤ] using Ineq.smul_coeff_div hdvd
      rw [hsmul, add_neg_cancel]
    have hbound_ge : 1 ≤ (A + c • negI).bound := by
      simp only [Ineq.bound_add, Ineq.bound_nsmul, nsmul_eq_mul, negI, I]
      have hnot : ¬ (A.div c).bound ≤ (A.div c).bound - 1 := by omega
      have hlt : (c : ℤ) * ((A.div c).bound - 1) < A.bound := by
        by_contra hle
        push Not at hle
        exact hnot ((Ineq.bound_div_le_iff hc).2 hle)
      linarith
    exact tree_of_isProof_step I hcont
      ((dA.add (d0.nsmul c)).toFarkasCertNone hcoeff_zero hbound_ge)
      (by rw [Derives.maxClauseMul_toFarkasCertNone]; exact Nat.zero_le 1) ih

/-- **Linear node bound from Cutting Planes to Stabbing Planes**
[BeameEtAl2018StabbingPlanes]: every `s`-line Cutting Planes refutation `ls` of `φ.toIneqs`
compiles to a right-comb Stabbing Planes tree of size at most `2 * ls.length + 1` and depth at
most `ls.length`, using only `{0, 1}` leaf clause multipliers (`T.maxLeafMul ≤ 1`) and without
increasing maximum internal coefficient magnitude. The four bounds leave thresholds and path
and box multipliers uncharged. They do not bound the encoding length of a tree or the running
time of a proof translator. -/
theorem of_cuttingPlanes {V : Type*} [DecidableEq V] {φ : CNF V} {ls : List (Ineq V)}
    (hproof : CuttingPlanes.IsProof φ.toIneqs ls) (hcontra : Ineq.contra ∈ ls) :
    ∃ T : Tree φ [],
      T.size ≤ 2 * ls.length + 1 ∧
      T.depth ≤ ls.length ∧
      T.maxCoeff ≤ ls.foldr (fun I m => max I.maxCoeff m) 0 ∧
      T.maxLeafMul ≤ 1 := by
  have dContra : Derives (ls ++ []) Ineq.contra :=
    Derives.ofMem (by simpa using hcontra)
  let hcont : Tree φ (ls ++ []) :=
    Tree.leaf (dContra.toFarkasCertNone rfl le_rfl)
  obtain ⟨T, hsz, hdp, hmc, hlm⟩ := tree_of_isProof hproof hcont
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · simpa [hcont, Tree.size] using hsz
  · simpa [hcont, Tree.depth] using hdp
  · simpa [hcont, Tree.maxCoeff] using hmc
  · have h0 : hcont.maxLeafMul = 0 := dContra.maxClauseMul_toFarkasCertNone rfl le_rfl
    omega

/-- The node and depth bounds from Resolution depend only on the number of distinct
variables occurring in the formula, even for an infinite ambient type of variable names. -/
theorem of_resolution {V : Type*} [DecidableEq V] {φ : CNF V} {s : ℕ}
    (hres : φ.RefutableInSize s) :
    ∃ T : Tree φ [],
      T.size ≤ 2 * ((8 * #φ.vars.toFinset + 1) * s) + 1 ∧
      T.depth ≤ (8 * #φ.vars.toFinset + 1) * s := by
  obtain ⟨ls, hproof, hcontra, hlen⟩ := hres.cuttingPlanes
  obtain ⟨T, hsz, hdp, -, -⟩ := of_cuttingPlanes hproof hcontra
  exact ⟨T, hsz.trans (by omega), hdp.trans hlen⟩

/-! ### Part 5: Unit-coefficient `Tseitin` refutations -/

private def indVec {E : Type*} (A : Finset E) : E →₀ ℤ :=
  ∑ e ∈ A, Finsupp.single e (1 : ℤ)

private theorem indVec_apply {E : Type*} [DecidableEq E] (A : Finset E) (e : E) :
    indVec A e = if e ∈ A then 1 else 0 := by
  induction A using Finset.induction with
  | empty => simp [indVec]
  | insert a s ha ih =>
    rw [indVec, Finset.sum_insert ha, add_apply, Finsupp.single_apply]
    change (if e = a then (1 : ℤ) else 0) + indVec s e = _
    rw [ih]
    by_cases h : a = e
    · subst h; simp [ha]
    · have h' : e ≠ a := Ne.symm h
      simp [h']

private theorem maxCoeff_indVec_le_one {E : Type*} (A : Finset E) (b : ℤ) :
    (Ineq.mk (indVec A) b).maxCoeff ≤ 1 := by
  classical
  rw [Ineq.maxCoeff_le_iff]
  intro e
  rw [indVec_apply]
  split_ifs <;> simp

private theorem indVec_union {E : Type*} [DecidableEq E] {A B : Finset E} (h : Disjoint A B) :
    indVec (A ∪ B) = indVec A + indVec B := by
  simp only [indVec, Finset.sum_union h]

private theorem indVec_empty {E : Type*} :
    indVec (∅ : Finset E) = 0 := by
  simp [indVec]

private theorem sum_nonneg_coeff_eq_indVec {E : Type*} (A : Finset E) :
    (∑ e ∈ A, Ineq.nonneg e).coeff = indVec A := by
  simp [indVec, Ineq.nonneg]

private theorem sum_nonneg_bound_eq_zero {E : Type*} (A : Finset E) :
    (∑ e ∈ A, Ineq.nonneg e).bound = 0 := by
  simp [Ineq.nonneg]

private def derives_indVec_ge_zero {E : Type*} [DecidableEq E] (ctx : List (Ineq E))
    (A : Finset E) : Derives ctx (Ineq.mk (indVec A) 0) :=
  (Derives.sum A (fun e => Ineq.nonneg e) (fun e _ => Derives.nonneg ctx e)).castIneq
    (sum_nonneg_coeff_eq_indVec A) (sum_nonneg_bound_eq_zero A).ge

private theorem sum_leOne_coeff_eq_neg_indVec {E : Type*} (A : Finset E) :
    (∑ e ∈ A, Ineq.leOne e).coeff = -indVec A := by
  classical
  simp only [Ineq.coeff_sum, Ineq.coeff_leOne, indVec, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ext x; simp [Finsupp.single_apply]

private theorem sum_leOne_bound_eq_neg_card {E : Type*} (A : Finset E) :
    (∑ e ∈ A, Ineq.leOne e).bound = -(#A : ℤ) := by
  simp [Ineq.leOne]

private def derives_neg_indVec_ge_neg_card {E : Type*} [DecidableEq E] (ctx : List (Ineq E))
    (A : Finset E) : Derives ctx (Ineq.mk (-indVec A) (-(#A : ℤ))) :=
  (Derives.sum A (fun e => Ineq.leOne e) (fun e _ => Derives.leOne ctx e)).castIneq
    (sum_leOne_coeff_eq_neg_indVec A) (sum_leOne_bound_eq_neg_card A).ge

/-- Binary-search slab branching over `[lo, hi]` for the sum `∑_{e ∈ A} x_e`, using exclusively
`{0, 1}` hyperplane coefficients (`maxCoeff ≤ 1`). Produces total node count satisfying
`T.size + 1 ≤ (hi - lo + 1) * (S + 1)` and depth at most `Nat.clog 2 (hi - lo + 1) + D`. -/
private theorem branchSumEq {E : Type*} [DecidableEq E] {φ : CNF E}
    (A : Finset E) {S D W : ℕ}
    (L : ℕ) (hLpos : 1 ≤ L) :
    ∀ {ctx : List (Ineq E)} (lo hi : ℤ),
      (hi - lo + 1 : ℤ) = (L : ℤ) →
      Derives ctx (Ineq.mk (indVec A) lo) →
      Derives ctx (Ineq.mk (-indVec A) (-hi)) →
      (∀ (val : ℤ), lo ≤ val → val ≤ hi →
        ∀ (ctx' : List (Ineq E)), (∀ I ∈ ctx, I ∈ ctx') →
          Derives ctx' (Ineq.mk (indVec A) val) →
          Derives ctx' (Ineq.mk (-indVec A) (-val)) →
          ∃ T : Tree φ ctx', T.size ≤ S ∧ T.depth ≤ D ∧ T.maxCoeff ≤ W) →
      ∃ T : Tree φ ctx,
        T.size + 1 ≤ L * (S + 1) ∧
        T.depth ≤ Nat.clog 2 L + D ∧
        T.maxCoeff ≤ max 1 W := by
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro ctx lo hi hlen dLo dHi cont
    by_cases hL1 : L = 1
    · subst hL1
      have heq : lo = hi := by omega
      subst heq
      obtain ⟨T, hsz, hdp, hmc⟩ := cont lo le_rfl le_rfl ctx (fun _ h => h) dLo dHi
      refine ⟨T, ?_, ?_, ?_⟩
      · simpa using hsz
      · simpa using hdp
      · exact hmc.trans (le_max_right 1 W)
    · have hL2 : 2 ≤ L := by omega
      set L₁ : ℕ := L / 2
      set L₂ : ℕ := L - L / 2
      have hL₁_pos : 1 ≤ L₁ := by omega
      have hL₂_pos : 1 ≤ L₂ := by omega
      have hL₁_lt : L₁ < L := by omega
      have hL₂_lt : L₂ < L := by omega
      have hL₁_le : L₁ ≤ (L + 1) / 2 := by omega
      have hL₂_le : L₂ ≤ (L + 1) / 2 := by omega
      let mid : ℤ := lo + (L₁ : ℤ)
      let ctxL : List (Ineq E) := Ineq.mk (-indVec A) (1 - mid) :: ctx
      let ctxR : List (Ineq E) := Ineq.mk (indVec A) mid :: ctx
      have dLoL : Derives ctxL (Ineq.mk (indVec A) lo) :=
        dLo.weaken (fun _ h => List.mem_cons_of_mem _ h)
      have dHiL : Derives ctxL (Ineq.mk (-indVec A) (-(mid - 1))) :=
        (Derives.ofIdx (ctx := ctxL) ⟨0, by simp [ctxL]⟩).castIneq rfl (by simp [ctxL])
      have dLoR : Derives ctxR (Ineq.mk (indVec A) mid) :=
        Derives.ofIdx (ctx := ctxR) ⟨0, by simp [ctxR]⟩
      have dHiR : Derives ctxR (Ineq.mk (-indVec A) (-hi)) :=
        dHi.weaken (fun _ h => List.mem_cons_of_mem _ h)
      obtain ⟨Tl, hszL, hdpL, hmcL⟩ := ih L₁ hL₁_lt hL₁_pos lo (mid - 1) (by omega) dLoL dHiL
        (fun val hv1 hv2 ctx' hsub => cont val hv1 (by omega) ctx'
          (fun I hI => hsub I (List.mem_cons_of_mem _ hI)))
      obtain ⟨Tr, hszR, hdpR, hmcR⟩ := ih L₂ hL₂_lt hL₂_pos mid hi (by omega) dLoR dHiR
        (fun val hv1 hv2 ctx' hsub => cont val (by omega) hv2 ctx'
          (fun I hI => hsub I (List.mem_cons_of_mem _ hI)))
      refine ⟨Tree.branch (indVec A) mid Tl Tr, ?_, ?_, ?_⟩
      · simp only [Tree.size]
        have hadd : L₁ + L₂ = L := by omega
        calc (1 + Tl.size + Tr.size) + 1
            = (Tl.size + 1) + (Tr.size + 1) := by ring
          _ ≤ L₁ * (S + 1) + L₂ * (S + 1) := Nat.add_le_add hszL hszR
          _ = (L₁ + L₂) * (S + 1) := by ring
          _ = L * (S + 1) := by rw [hadd]
      · simp only [Tree.depth]
        have hc₁ : Nat.clog 2 L₁ + 1 ≤ Nat.clog 2 L :=
          Nat.clog_add_one_le_of_le_div (by decide) (by omega) (by omega)
        have hc₂ : Nat.clog 2 L₂ + 1 ≤ Nat.clog 2 L :=
          Nat.clog_add_one_le_of_le_div (by decide) (by omega) (by omega)
        omega
      · simp only [Tree.maxCoeff]
        have hmcA := maxCoeff_indVec_le_one A mid
        omega

/-- Branching on every edge `e` in a duplicate-free list `es` via unit queries `x_e ≤ 0` vs.
`x_e ≥ 1` (`maxCoeff ≤ 1`), closing every leaf via `cont`. -/
private theorem branchAssign {E : Type*} [DecidableEq E] {φ : CNF E} :
    ∀ (es : List E), es.Nodup →
      ∀ {ctx : List (Ineq E)},
      (∀ (y : E → Bool) (ctx' : List (Ineq E)), (∀ I ∈ ctx, I ∈ ctx') →
        (∀ e ∈ es, Derives ctx'
          (if y e then Ineq.mk (Finsupp.single e 1) 1 else Ineq.mk (Finsupp.single e (-1)) 0)) →
        FarkasCert E φ ctx') →
      ∃ T : Tree φ ctx,
        T.size + 1 ≤ 2 ^ es.length * 2 ∧
        T.depth ≤ es.length ∧
        T.maxCoeff ≤ 1 := by
  intro es hnd
  induction es with
  | nil =>
    intro ctx cont
    exact ⟨Tree.leaf (cont (fun _ => false) ctx (fun _ h => h) (fun _ h => nomatch h)),
      by simp [Tree.size], by simp [Tree.depth], by simp [Tree.maxCoeff]⟩
  | cons e rest ih =>
    intro ctx cont
    obtain ⟨he_not_mem, hrest_nd⟩ := List.nodup_cons.1 hnd
    let ctxL : List (Ineq E) := Ineq.mk (-Finsupp.single e (1 : ℤ)) (1 - 1) :: ctx
    let ctxR : List (Ineq E) := Ineq.mk (Finsupp.single e (1 : ℤ)) 1 :: ctx
    have hneg_eq : Ineq.mk (-Finsupp.single e (1 : ℤ)) (1 - 1) =
        Ineq.mk (Finsupp.single e (-1 : ℤ)) 0 := by
      ext v
      · simp [Finsupp.single_apply]
      · simp
    obtain ⟨Tl, hszL, hdpL, hmcL⟩ := ih hrest_nd (ctx := ctxL)
      fun y ctx' hsub hy =>
        cont (Function.update y e false) ctx'
          (fun I hI => hsub I (List.mem_cons_of_mem _ hI)) fun x hx => by
            by_cases hxe : x = e
            · subst hxe
              simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
              have hd0 : Derives ctxL (Ineq.mk (Finsupp.single x (-1 : ℤ)) 0) :=
                hneg_eq ▸ Derives.ofIdx (ctx := ctxL) ⟨0, by simp [ctxL]⟩
              exact hd0.weaken hsub
            · have hmem : x ∈ rest := (List.mem_cons.1 hx).resolve_left hxe
              simpa only [Function.update_of_ne hxe] using hy x hmem
    obtain ⟨Tr, hszR, hdpR, hmcR⟩ := ih hrest_nd (ctx := ctxR)
      fun y ctx' hsub hy =>
        cont (Function.update y e true) ctx'
          (fun I hI => hsub I (List.mem_cons_of_mem _ hI)) fun x hx => by
            by_cases hxe : x = e
            · subst hxe
              simp only [Function.update_self, ↓reduceIte]
              exact (Derives.ofIdx (ctx := ctxR) ⟨0, by simp [ctxR]⟩).weaken hsub
            · have hmem : x ∈ rest := (List.mem_cons.1 hx).resolve_left hxe
              simpa only [Function.update_of_ne hxe] using hy x hmem
    refine ⟨Tree.branch (Finsupp.single e 1) 1 Tl Tr, ?_, ?_, ?_⟩
    · simp only [Tree.size, List.length_cons, pow_succ]
      calc (1 + Tl.size + Tr.size) + 1
          = (Tl.size + 1) + (Tr.size + 1) := by ring
        _ ≤ 2 ^ rest.length * 2 + 2 ^ rest.length * 2 := Nat.add_le_add hszL hszR
        _ = 2 ^ rest.length * 2 * 2 := by ring
    · simp only [Tree.depth, List.length_cons]; omega
    · simp only [Tree.maxCoeff]
      have hmc : (Ineq.mk (Finsupp.single e (1 : ℤ)) 1).maxCoeff ≤ 1 := by
        rw [Ineq.maxCoeff_le_iff]
        intro x; simp [Finsupp.single_apply]; split_ifs <;> simp
      omega

private theorem edgeCut_univ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) : Multigraph.edgeCut ends univ = ∅ := by
  ext e
  simp [Multigraph.mem_edgeCut]

private def betweenCut {V E : Type*} [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (U₁ U₂ : Finset V) : Finset E :=
  univ.filter fun e => ∃ u ∈ U₁, ∃ v ∈ U₂, ends e = s(u, v)

private theorem mem_betweenCut {V E : Type*} [Fintype E] [DecidableEq V]
    {ends : E → Sym2 V} {U₁ U₂ : Finset V} {e : E} :
    e ∈ betweenCut ends U₁ U₂ ↔ ∃ u ∈ U₁, ∃ v ∈ U₂, ends e = s(u, v) := by
  simp [betweenCut]

private theorem cut_partition_union {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (ends : E → Sym2 V) {U₁ U₂ : Finset V} (hdisj : Disjoint U₁ U₂) :
    Multigraph.edgeCut ends (U₁ ∪ U₂) =
      (Multigraph.edgeCut ends (U₁ ∪ U₂) ∩ Multigraph.edgeCut ends U₁) ∪
      (Multigraph.edgeCut ends (U₁ ∪ U₂) ∩ Multigraph.edgeCut ends U₂) ∧
    Disjoint
      (Multigraph.edgeCut ends (U₁ ∪ U₂) ∩ Multigraph.edgeCut ends U₁)
      (Multigraph.edgeCut ends (U₁ ∪ U₂) ∩ Multigraph.edgeCut ends U₂) := by
  constructor
  · ext e
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro heU
      obtain ⟨x, hx, y, hy, he⟩ := Multigraph.mem_edgeCut.1 heU
      simp only [Finset.mem_compl] at hy
      rcases Finset.mem_union.1 hx with hx₁ | hx₂
      · exact Or.inl ⟨heU, Multigraph.mem_edgeCut.2
          ⟨x, hx₁, y, Finset.mem_compl.2 (fun h => hy (Finset.mem_union_left _ h)), he⟩⟩
      · exact Or.inr ⟨heU, Multigraph.mem_edgeCut.2
          ⟨x, hx₂, y, Finset.mem_compl.2 (fun h => hy (Finset.mem_union_right _ h)), he⟩⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨heU, h1⟩ := Finset.mem_inter.1 he₁
    obtain ⟨-, h2⟩ := Finset.mem_inter.1 he₂
    obtain ⟨x, hx, y, hy, he⟩ := Multigraph.mem_edgeCut.1 heU
    obtain ⟨a, ha, b, hb, he'⟩ := Multigraph.mem_edgeCut.1 h1
    obtain ⟨c, hc, d, hd, he''⟩ := Multigraph.mem_edgeCut.1 h2
    simp only [Finset.mem_compl] at hy hb hd
    rcases Sym2.eq_iff.1 (he.symm.trans he') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases Sym2.eq_iff.1 (he.symm.trans he'') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.disjoint_left.1 hdisj ha hc
      · exact hy (Finset.mem_union_right _ hc)
    · exact hy (Finset.mem_union_left _ ha)

private theorem cut_partition_left {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (ends : E → Sym2 V) {U₁ U₂ : Finset V} (hdisj : Disjoint U₁ U₂) :
    Multigraph.edgeCut ends U₁ =
      (Multigraph.edgeCut ends (U₁ ∪ U₂) ∩ Multigraph.edgeCut ends U₁) ∪
      betweenCut ends U₁ U₂ ∧
    Disjoint
      (Multigraph.edgeCut ends (U₁ ∪ U₂) ∩ Multigraph.edgeCut ends U₁)
      (betweenCut ends U₁ U₂) := by
  constructor
  · ext e
    simp only [Finset.mem_union, Finset.mem_inter, mem_betweenCut]
    constructor
    · intro h1
      obtain ⟨x, hx, y, hy, he⟩ := Multigraph.mem_edgeCut.1 h1
      simp only [Finset.mem_compl] at hy
      by_cases hy₂ : y ∈ U₂
      · exact Or.inr ⟨x, hx, y, hy₂, he⟩
      · refine Or.inl ⟨Multigraph.mem_edgeCut.2
          ⟨x, Finset.mem_union_left _ hx, y, Finset.mem_compl.2 ?_, he⟩, h1⟩
        intro hyu
        rcases Finset.mem_union.1 hyu with h | h
        · exact hy h
        · exact hy₂ h
    · rintro (⟨-, h⟩ | ⟨x, hx, y, hy, he⟩)
      · exact h
      · exact Multigraph.mem_edgeCut.2
          ⟨x, hx, y, Finset.mem_compl.2 (fun h => Finset.disjoint_left.1 hdisj h hy), he⟩
  · rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨heU, -⟩ := Finset.mem_inter.1 he₁
    obtain ⟨x, hx, y, hy, he⟩ := Multigraph.mem_edgeCut.1 heU
    obtain ⟨a, ha, b, hb, he'⟩ := mem_betweenCut.1 he₂
    simp only [Finset.mem_compl] at hy
    rcases Sym2.eq_iff.1 (he.symm.trans he') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hy (Finset.mem_union_right _ hb)
    · exact hy (Finset.mem_union_left _ ha)

private theorem cut_partition_right {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (ends : E → Sym2 V) {U₁ U₂ : Finset V} (hdisj : Disjoint U₁ U₂) :
    Multigraph.edgeCut ends U₂ =
      (Multigraph.edgeCut ends (U₁ ∪ U₂) ∩ Multigraph.edgeCut ends U₂) ∪
      betweenCut ends U₁ U₂ ∧
    Disjoint
      (Multigraph.edgeCut ends (U₁ ∪ U₂) ∩ Multigraph.edgeCut ends U₂)
      (betweenCut ends U₁ U₂) := by
  have hcomm : betweenCut ends U₁ U₂ = betweenCut ends U₂ U₁ := by
    ext e
    simp only [mem_betweenCut]
    exact ⟨fun ⟨u, hu, v, hv, h⟩ => ⟨v, hv, u, hu, h.trans Sym2.eq_swap⟩,
      fun ⟨u, hu, v, hv, h⟩ => ⟨v, hv, u, hu, h.trans Sym2.eq_swap⟩⟩
  rw [hcomm, Finset.union_comm U₁ U₂]
  exact cut_partition_left ends hdisj.symm

private theorem sum_toInt_mod_two {ι : Type*} (A : Finset ι) (f : ι → Bool) :
    (∑ i ∈ A, (f i).toInt) % 2 = (parityOn A f).toInt := by
  classical
  induction A using Finset.induction with
  | empty => simp [parityOn]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, parityOn_insert ha]
    have h1 : ((f a).toInt + ∑ i ∈ s, (f i).toInt) % 2 =
        ((f a).toInt + (∑ i ∈ s, (f i).toInt) % 2) % 2 := by omega
    rw [h1, ih]
    cases f a <;> cases parityOn s f <;> decide

private theorem tseitin_base_case {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (ends : E → Sym2 V) (χ : V → Bool) (v : V) {t : ℤ}
    (hodd : t % 2 ≠ (χ v).toInt)
    {ctx : List (Ineq E)}
    (dGe : Derives ctx (Ineq.mk (indVec (Multigraph.incidence ends v)) t))
    (dLe : Derives ctx (Ineq.mk (-indVec (Multigraph.incidence ends v)) (-t))) :
    ∃ T : Tree (CNF.tseitinFormula ends χ) ctx,
      T.size + 1 ≤ 2 ^ #(Multigraph.incidence ends v) * 2 ∧
      T.depth ≤ #(Multigraph.incidence ends v) ∧
      T.maxCoeff ≤ 1 := by
  set B := Multigraph.incidence ends v
  obtain ⟨T, hsz, hdp, hmc⟩ := branchAssign (φ := CNF.tseitinFormula ends χ)
    B.toList (Finset.nodup_toList B) (ctx := ctx) fun y ctx' hsub hy => by
      let S : ℤ := ∑ e ∈ B, (y e).toInt
      have dEdgeGe (e : E) (he : e ∈ B) :
          Derives ctx' (Ineq.mk (Finsupp.single e 1) (y e).toInt) := by
        cases hye : y e
        · exact (Derives.nonneg ctx' e).castIneq rfl (by simp)
        · have h := hy e (Finset.mem_toList.2 he)
          simp only [hye, ↓reduceIte] at h
          exact h
      have dEdgeLe (e : E) (he : e ∈ B) :
          Derives ctx' (Ineq.mk (Finsupp.single e (-1)) (-(y e).toInt)) := by
        cases hye : y e
        · have h := hy e (Finset.mem_toList.2 he)
          simp only [hye, Bool.false_eq_true, ↓reduceIte] at h
          exact h.castIneq rfl (by simp)
        · exact (Derives.leOne ctx' e).castIneq rfl (by simp)
      have dSGe : Derives ctx' (Ineq.mk (indVec B) S) :=
        (Derives.sum B (fun e => Ineq.mk (Finsupp.single e 1) (y e).toInt) dEdgeGe).castIneq
          (by simp [indVec]) (by simp [S])
      have dSLe : Derives ctx' (Ineq.mk (-indVec B) (-S)) :=
        (Derives.sum B (fun e => Ineq.mk (Finsupp.single e (-1)) (-(y e).toInt)) dEdgeLe).castIneq
          (by
            simp only [Ineq.coeff_sum, indVec, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            ext x; simp [Finsupp.single_apply])
          (by simp [S])
      by_cases hSt : S = t
      · let A : Finset E := B.filter fun e => y e = true
        let yA : E → Bool := fun e => decide (e ∈ A)
        have hyA : ∀ e ∈ B, yA e = y e := fun e he => by
          cases hye : y e <;> simp [yA, A, he, hye]
        have hpar_ne : parityOn B yA ≠ χ v := by
          rw [parityOn_congr hyA]
          intro heq
          have hmod := sum_toInt_mod_two B y
          rw [heq] at hmod
          exact hodd (hSt ▸ hmod)
        let c : Clause E := Clause.exclude B yA
        have hc_mem : c ∈ CNF.tseitinFormula ends χ := by
          rw [CNF.mem_tseitinFormula]
          refine ⟨v, ?_⟩
          simp only [CNF.parityOnEq, List.mem_map, Finset.mem_toList, Finset.mem_filter,
            Finset.mem_powerset]
          exact ⟨A, ⟨Finset.filter_subset _ _, hpar_ne⟩, rfl⟩
        have hc_toFinset : c.toFinset = B.image (fun e => (e, !y e)) := by
          ext ⟨e, b⟩
          simp only [List.mem_toFinset, c, Clause.mem_exclude, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨he, rfl⟩
            exact ⟨e, he, rfl, congrArg Bool.not (hyA e he).symm⟩
          · rintro ⟨e', he', rfl, rfl⟩
            exact ⟨he', congrArg Bool.not (hyA e' he').symm⟩
        have hc_toIneq : c.toIneq =
            Ineq.contra + ∑ e ∈ B, Literal.toIneq (e, !y e) := by
          rw [Clause.toIneq, hc_toFinset, Finset.sum_image]
          intro a _ b _ h
          exact (Prod.mk.inj h).1
        let dComp : Derives ctx' (∑ e ∈ B,
            if y e then Ineq.mk (Finsupp.single e 1) 1 else Ineq.mk (Finsupp.single e (-1)) 0) :=
          Derives.sum B _ fun e he => hy e (Finset.mem_toList.2 he)
        have hsum_cancel : (1 • c.toIneq + ∑ e ∈ B,
            if y e then Ineq.mk (Finsupp.single e 1) 1 else Ineq.mk (Finsupp.single e (-1)) 0) =
            Ineq.contra := by
          rw [one_nsmul, hc_toIneq, add_assoc, ← Finset.sum_add_distrib]
          have hzero : ∑ e ∈ B, (Literal.toIneq (e, !y e) +
              if y e then Ineq.mk (Finsupp.single e 1) 1
              else Ineq.mk (Finsupp.single e (-1)) 0) = 0 := by
            refine Finset.sum_eq_zero fun e _ => ?_
            cases y e
            · ext x
              · simp [Literal.toIneq, Ineq.nonneg]
              · simp [Literal.toIneq, Ineq.nonneg]
            · ext x
              · simp [Literal.toIneq, Ineq.leOne]
              · simp [Literal.toIneq, Ineq.leOne]
          rw [hzero, add_zero]
        exact dComp.toFarkasCertClause hc_mem 1
          (by rw [hsum_cancel]; rfl) (by rw [hsum_cancel]; simp)
      · by_cases hlt : S < t
        · exact (dSLe.add (dGe.weaken hsub)).toFarkasCertNone
            (by simp) (by simp; omega)
        · exact (dSGe.add (dLe.weaken hsub)).toFarkasCertNone
            (by simp) (by simp; omega)
  refine ⟨T, ?_, ?_, hmc⟩
  · simpa [Finset.length_toList] using hsz
  · simpa [Finset.length_toList] using hdp

private theorem parity_sub_add_ne_of_eq {t a b : ℤ} {p₁ p₂ : Bool}
    (hodd : t % 2 ≠ (p₁ ^^ p₂).toInt) (heq : (a + b) % 2 = p₁.toInt) :
    (t - a + b) % 2 ≠ p₂.toInt := by
  intro h2
  apply hodd
  have h1 : (a + b + (t - a + b)) % 2 = t % 2 := by
    rw [show a + b + (t - a + b) = t + 2 * b by ring]
    omega
  have h2' : ((a + b) % 2 + (t - a + b) % 2) % 2 = t % 2 := by omega
  rw [heq, h2] at h2'
  cases p₁ <;> cases p₂ <;> simp at h2' ⊢ <;> omega

private theorem tseitin_rec_weaken {E : Type*} [DecidableEq E] {φ : CNF E} {ctx : List (Ineq E)}
    {T : Tree φ ctx} {M ki C Δ : ℕ} (hM : 1 ≤ M) (hC : Nat.clog 2 ki ≤ C)
    (hs : T.size + 1 ≤ M ^ (2 * Nat.clog 2 ki) * 2 ^ (Δ + 1))
    (hd : T.depth ≤ 2 * Nat.clog 2 ki * Nat.clog 2 M + Δ) (hm : T.maxCoeff ≤ 1) :
    T.size ≤ M ^ (2 * C) * 2 ^ (Δ + 1) - 1 ∧ T.depth ≤ 2 * C * Nat.clog 2 M + Δ ∧
      T.maxCoeff ≤ 1 := by
  have hsz : T.size + 1 ≤ M ^ (2 * C) * 2 ^ (Δ + 1) :=
    hs.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hM (by omega)))
  have hdp : 2 * Nat.clog 2 ki * Nat.clog 2 M ≤ 2 * C * Nat.clog 2 M :=
    Nat.mul_le_mul_right _ (by omega)
  exact ⟨by omega, by omega, hm⟩

private theorem branchSumPair {E : Type*} [Fintype E] [DecidableEq E] {φ : CNF E}
    (A B : Finset E) {S D : ℕ} {ctx : List (Ineq E)}
    (cont : ∀ (a b : ℤ) (ctx' : List (Ineq E)), (∀ I ∈ ctx, I ∈ ctx') →
      Derives ctx' (Ineq.mk (indVec A) a) → Derives ctx' (Ineq.mk (-indVec A) (-a)) →
      Derives ctx' (Ineq.mk (indVec B) b) → Derives ctx' (Ineq.mk (-indVec B) (-b)) →
      ∃ T : Tree φ ctx', T.size ≤ S ∧ T.depth ≤ D ∧ T.maxCoeff ≤ 1) :
    ∃ T : Tree φ ctx,
      T.size + 1 ≤ (Fintype.card E + 1) ^ 2 * (S + 1) ∧
      T.depth ≤ 2 * Nat.clog 2 (Fintype.card E + 1) + D ∧
      T.maxCoeff ≤ 1 := by
  set M := Fintype.card E + 1
  have hA : #A + 1 ≤ M := Nat.add_le_add_right (Finset.card_le_univ A) 1
  have hB : #B + 1 ≤ M := Nat.add_le_add_right (Finset.card_le_univ B) 1
  set S_mid : ℕ := M * (S + 1) - 1
  have hS_mid : S_mid + 1 = M * (S + 1) := Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))
  obtain ⟨T, hsz, hdp, hmc⟩ := branchSumEq (φ := φ) A
    (S := S_mid) (D := Nat.clog 2 M + D) (W := 1) (#A + 1) (by omega)
    (ctx := ctx) (0 : ℤ) (#A : ℤ) (by omega)
    (derives_indVec_ge_zero ctx A) (derives_neg_indVec_ge_neg_card ctx A)
    fun a _ _ ctx₁ hsub₁ daGe daLe => by
      obtain ⟨T₁, hsz₁, hdp₁, hmc₁⟩ := branchSumEq (φ := φ) B
        (S := S) (D := D) (W := 1) (#B + 1) (by omega)
        (ctx := ctx₁) (0 : ℤ) (#B : ℤ) (by omega)
        (derives_indVec_ge_zero ctx₁ B) (derives_neg_indVec_ge_neg_card ctx₁ B)
        fun b _ _ ctx₂ hsub₂ dbGe dbLe =>
          cont a b ctx₂ (fun I hI => hsub₂ I (hsub₁ I hI))
            (daGe.weaken hsub₂) (daLe.weaken hsub₂) dbGe dbLe
      have hle : T₁.size + 1 ≤ S_mid + 1 :=
        hS_mid ▸ hsz₁.trans (Nat.mul_le_mul_right _ hB)
      exact ⟨T₁, by omega, hdp₁.trans (Nat.add_le_add_right (Nat.clog_mono_right 2 hB) D),
        by simpa using hmc₁⟩
  refine ⟨T, ?_, ?_, by simpa using hmc⟩
  · calc T.size + 1
        ≤ (#A + 1) * (S_mid + 1) := hsz
      _ ≤ M * (M * (S + 1)) := hS_mid ▸ Nat.mul_le_mul_right _ hA
      _ = M ^ 2 * (S + 1) := by rw [pow_two]; ring
  · have hclog := Nat.clog_mono_right 2 hA
    omega

private theorem tseitin_rec {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (χ : V → Bool) (Δ : ℕ)
    (hdeg : ∀ v : V, #(Multigraph.incidence ends v) ≤ Δ) :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (U : Finset V), #U = k →
        ∀ {t : ℤ} (_hodd : t % 2 ≠ (parityOn U χ).toInt) {ctx : List (Ineq E)},
          Derives ctx (Ineq.mk (indVec (Multigraph.edgeCut ends U)) t) →
          Derives ctx (Ineq.mk (-indVec (Multigraph.edgeCut ends U)) (-t)) →
          ∃ T : Tree (CNF.tseitinFormula ends χ) ctx,
            T.size + 1 ≤ (Fintype.card E + 1) ^ (2 * Nat.clog 2 k) * 2 ^ (Δ + 1) ∧
            T.depth ≤ 2 * Nat.clog 2 k * Nat.clog 2 (Fintype.card E + 1) + Δ ∧
            T.maxCoeff ≤ 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 U hUk t hodd ctx dGe dLe
    by_cases hk_one : k = 1
    · subst hk_one
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hUk
      have hpar1 : parityOn {v} χ = χ v := by
        rw [show ({v} : Finset V) = insert v ∅ from rfl, parityOn_insert (by simp)]
        simp [parityOn]
      rw [Multigraph.edgeCut_singleton] at dGe dLe
      obtain ⟨T, hsz, hdp, hmc⟩ := tseitin_base_case ends χ v (hpar1 ▸ hodd) dGe dLe
      refine ⟨T, ?_, ?_, hmc⟩
      · simp only [Nat.clog_one_right, mul_zero, pow_zero, one_mul, pow_succ]
        exact hsz.trans (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by norm_num) (hdeg v)))
      · simp only [Nat.clog_one_right, mul_zero, zero_mul, zero_add]
        exact hdp.trans (hdeg v)
    · have hk2 : 2 ≤ k := by omega
      set k₁ : ℕ := k / 2
      set k₂ : ℕ := k - k / 2
      obtain ⟨U₁, hU₁_sub, hU₁_card⟩ :=
        Finset.exists_subset_card_eq (s := U) (n := k₁) (by omega)
      set U₂ : Finset V := U \ U₁
      have hdisj : Disjoint U₁ U₂ := Finset.disjoint_sdiff
      have hunion : U₁ ∪ U₂ = U := Finset.union_sdiff_of_subset hU₁_sub
      have hU₂_card : #U₂ = k₂ := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 hU₁_sub, hUk, hU₁_card]
      set ext₁ : Finset E := Multigraph.edgeCut ends (U₁ ∪ U₂) ∩ Multigraph.edgeCut ends U₁
      set ext₂ : Finset E := Multigraph.edgeCut ends (U₁ ∪ U₂) ∩ Multigraph.edgeCut ends U₂
      set btw : Finset E := betweenCut ends U₁ U₂
      obtain ⟨hpu, hdpu⟩ := cut_partition_union ends hdisj
      obtain ⟨hpl, hdpl⟩ := cut_partition_left ends hdisj
      obtain ⟨hpr, hdpr⟩ := cut_partition_right ends hdisj
      have hindU : indVec (Multigraph.edgeCut ends U) = indVec ext₁ + indVec ext₂ := by
        rw [← hunion, hpu, indVec_union hdpu]
      have hind₁ : indVec (Multigraph.edgeCut ends U₁) = indVec ext₁ + indVec btw := by
        rw [hpl, indVec_union hdpl]
      have hind₂ : indVec (Multigraph.edgeCut ends U₂) = indVec ext₂ + indVec btw := by
        rw [hpr, indVec_union hdpr]
      have hclog_k₁ : Nat.clog 2 k₁ + 1 ≤ Nat.clog 2 k :=
        Nat.clog_add_one_le_of_le_div (by decide) (by omega) (by omega)
      have hclog_k₂ : Nat.clog 2 k₂ + 1 ≤ Nat.clog 2 k :=
        Nat.clog_add_one_le_of_le_div (by decide) (by omega) (by omega)
      set C := Nat.clog 2 k - 1
      have hC_succ : C + 1 = Nat.clog 2 k := by omega
      set M := Fintype.card E + 1
      set S_rec : ℕ := M ^ (2 * C) * 2 ^ (Δ + 1) - 1
      set D_rec : ℕ := 2 * C * Nat.clog 2 M + Δ
      have hS_rec_add : S_rec + 1 = M ^ (2 * C) * 2 ^ (Δ + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) Nat.one_le_two_pow)
      obtain ⟨T, hsz, hdp, hmc⟩ := branchSumPair (φ := CNF.tseitinFormula ends χ) ext₁ btw
        (S := S_rec) (D := D_rec) (ctx := ctx)
        fun a b ctx₂ hsub12 daGe daLe dbGe dbLe => by
          have hparU : parityOn U χ = (parityOn U₁ χ ^^ parityOn U₂ χ) := by
            rw [← hunion, parityOn_union hdisj]
          by_cases hodd₁ : (a + b) % 2 ≠ (parityOn U₁ χ).toInt
          · have dU₁Ge : Derives ctx₂ (Ineq.mk (indVec (Multigraph.edgeCut ends U₁)) (a + b)) :=
              (daGe.add dbGe).castIneq (by simp [hind₁]) (by simp)
            have dU₁Le : Derives ctx₂
                (Ineq.mk (-indVec (Multigraph.edgeCut ends U₁)) (-(a + b))) :=
              (daLe.add dbLe).castIneq (by simp [hind₁]; abel) (by simp)
            obtain ⟨Trec, hs, hd, hm⟩ :=
              ih k₁ (by omega) (by omega) U₁ hU₁_card hodd₁ dU₁Ge dU₁Le
            exact ⟨Trec, tseitin_rec_weaken (by omega) (by omega) hs hd hm⟩
          · push Not at hodd₁
            have hodd₂ : (t - a + b) % 2 ≠ (parityOn U₂ χ).toInt :=
              parity_sub_add_ne_of_eq (hparU ▸ hodd) hodd₁
            have dU₂Ge : Derives ctx₂
                (Ineq.mk (indVec (Multigraph.edgeCut ends U₂)) (t - a + b)) :=
              (((dGe.weaken hsub12).add daLe).add dbGe).castIneq
                (by simp [hindU, hind₂]) (by simp)
            have dU₂Le : Derives ctx₂
                (Ineq.mk (-indVec (Multigraph.edgeCut ends U₂)) (-(t - a + b))) :=
              (((dLe.weaken hsub12).add daGe).add dbLe).castIneq
                (by simp [hindU, hind₂]; abel) (by simp)
            obtain ⟨Trec, hs, hd, hm⟩ :=
              ih k₂ (by omega) (by omega) U₂ hU₂_card hodd₂ dU₂Ge dU₂Le
            exact ⟨Trec, tseitin_rec_weaken (by omega) (by omega) hs hd hm⟩
      refine ⟨T, ?_, ?_, hmc⟩
      · calc T.size + 1
            ≤ M ^ 2 * (S_rec + 1) := hsz
          _ = M ^ (2 * (C + 1)) * 2 ^ (Δ + 1) := by rw [hS_rec_add, mul_add, pow_add]; ring
          _ = M ^ (2 * Nat.clog 2 k) * 2 ^ (Δ + 1) := by rw [hC_succ]
      · calc T.depth
            ≤ 2 * Nat.clog 2 M + (2 * C * Nat.clog 2 M + Δ) := hdp
          _ = 2 * (C + 1) * Nat.clog 2 M + Δ := by ring
          _ = 2 * Nat.clog 2 k * Nat.clog 2 M + Δ := by rw [hC_succ]

/-- **Unit-coefficient Stabbing Planes refutations of Tseitin formulas**
[BeameEtAl2018StabbingPlanes]: for every nonempty finite multigraph `ends : E → Sym2 V` of maximum
non-loop degree `Δ` and every odd-charge function `χ : V → Bool` (`parityOn univ χ = true`),
`CNF.tseitinFormula ends χ` admits a Stabbing Planes refutation with all internal hyperplane
coefficients in `{-1, 0, 1}` (`T.maxCoeff ≤ 1`), depth
`≤ 2 * Nat.clog 2 |V| * Nat.clog 2 (|E| + 1) + Δ`, and size
`≤ (|E| + 1) ^ (2 * Nat.clog 2 |V|) * 2 ^ (Δ + 1)`. For bounded `Δ` and polynomially many edges
in `|V|`, this gives quasi-polynomially many nodes and depth `O(log² |V|)`. -/
theorem exists_tseitin_quasipoly {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Nonempty V] (ends : E → Sym2 V) {χ : V → Bool}
    (hodd : parityOn univ χ = true) {Δ : ℕ}
    (hdeg : ∀ v : V, #(Multigraph.incidence ends v) ≤ Δ) :
    ∃ T : Tree (CNF.tseitinFormula ends χ) [],
      T.maxCoeff ≤ 1 ∧
      T.depth ≤ 2 * Nat.clog 2 (Fintype.card V) * Nat.clog 2 (Fintype.card E + 1) + Δ ∧
      T.size ≤ (Fintype.card E + 1) ^ (2 * Nat.clog 2 (Fintype.card V)) * 2 ^ (Δ + 1) := by
  have hodd' : (0 : ℤ) % 2 ≠ (parityOn univ χ).toInt := by simp [hodd]
  have dZero : Derives ([] : List (Ineq E)) (Ineq.mk (indVec (Multigraph.edgeCut ends univ)) 0) :=
    (Derives.zero []).castIneq (by rw [edgeCut_univ, indVec_empty]; rfl) (by simp)
  have dZeroNeg :
      Derives ([] : List (Ineq E)) (Ineq.mk (-indVec (Multigraph.edgeCut ends univ)) (-0)) :=
    (Derives.zero []).castIneq (by rw [edgeCut_univ, indVec_empty]; simp) (by simp)
  obtain ⟨T, hsz, hdp, hmc⟩ := tseitin_rec ends χ Δ hdeg (Fintype.card V) Fintype.card_pos
    univ (Finset.card_univ) hodd' dZero dZeroNeg
  exact ⟨T, hmc, hdp, Nat.le_of_succ_le hsz⟩

/-! ### Part 6: Explicit separation from Polynomial Calculus (`char ≠ 2`) and Resolution -/

/-- **Explicit quasi-polynomial `SP` vs. Polynomial Calculus (`char ≠ 2`) and Resolution
separation** [BeameEtAl2018StabbingPlanes]: instantiating `exists_tseitin_quasipoly` on the
expander Tseitin family (`Tseitin.exists_expander_tseitinFormula`) yields, for every `n ≥ 2`, an
unsatisfiable constant-width CNF `φ` on `m ≤ 120 * n` variables with `≤ 2 ^ 120 * n` clauses of
width `≤ 120` such that:
1. `φ` admits a unit-coefficient (`maxCoeff ≤ 1`) Stabbing Planes refutation of depth
   `≤ 2 * Nat.clog 2 n * Nat.clog 2 (120 * n + 1) + 120` and quasi-polynomial size
   `≤ (120 * n + 1) ^ (2 * Nat.clog 2 n) * 2 ^ 121`;
2. over every field `K` of characteristic other than `2`, every Polynomial Calculus refutation of
   `φ` has degree at least `n / 36000`; and
3. every Resolution refutation of `φ` has width at least `n / 18000` (and for `n ≥ 4392000`, size
   at least `Real.exp (n / (960 * 36000 ^ 2))`). -/
theorem exists_tseitinExpander_sp_quasipoly_vs_pc_and_res.{u} (n : ℕ) (hn : 2 ≤ n) :
    ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧
      (∀ c ∈ φ, c.length ≤ 120) ∧
      ¬ φ.Satisfiable ∧
      (∃ T : Tree φ [],
        T.maxCoeff ≤ 1 ∧
        T.depth ≤ 2 * Nat.clog 2 n * Nat.clog 2 (120 * n + 1) + 120 ∧
        T.size ≤ (120 * n + 1) ^ (2 * Nat.clog 2 n) * 2 ^ 121) ∧
      (∀ (K : Type u) [Field K], (2 : K) ≠ 0 → ∀ d,
        PC.RefutableInDegree (φ.toBoolPolys K ++ Algebraic.boolAxioms (Fin m) K) d →
          n ≤ 36000 * d) ∧
      (∀ w, φ.RefutableInWidth w → n ≤ 18000 * w) ∧
      (4392000 ≤ n → ∀ s, φ.RefutableInSize s →
        Real.exp ((n : ℝ) / (960 * 36000 ^ 2)) ≤ s) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨m, hm, ends, χ, hdeg, hG, he, hlen, hwid, -, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n hn
  have hodd : parityOn univ χ = true := by
    by_contra hne
    have hfalse : parityOn univ χ = false := Bool.eq_false_of_not_eq_true hne
    exact hunsat ((CNF.satisfiable_tseitinFormula_iff hG).2 hfalse)
  obtain ⟨T, hmc, hdp, hsz⟩ := exists_tseitin_quasipoly ends hodd hdeg
  rw [Fintype.card_fin, Fintype.card_fin] at hdp hsz
  have hdp' : T.depth ≤ 2 * Nat.clog 2 n * Nat.clog 2 (120 * n + 1) + 120 :=
    hdp.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega))) 120)
  have hsz' : T.size ≤ (120 * n + 1) ^ (2 * Nat.clog 2 n) * 2 ^ 121 :=
    hsz.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
  refine ⟨m, hm, CNF.tseitinFormula ends χ, hlen, hwid, hunsat, ⟨T, hmc, hdp', hsz'⟩,
    fun K _ h2 d hd => ?_, fun w hw => ?_, fun hn4 s hs => ?_⟩
  · have hpc := Tseitin.minBalancedCut_le_two_mul_of_pc_refutableInDegree h2 hG
      (by simpa using hn) hd
    have hmul : (n : ℕ∞) ≤ 18000 * (2 * (d : ℕ∞)) := he.trans (by gcongr)
    have hnat : n ≤ 18000 * (2 * d) := by exact_mod_cast hmul
    omega
  · have hw' := Tseitin.minBalancedCut_le_of_refutableInWidth hG (by simpa using hn) hw
    have hle : (n : ℕ∞) ≤ ((18000 * w : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using he.trans (by gcongr)
    exact Nat.cast_le.1 hle
  · exact Tseitin.exp_div_le_of_refutableInSize hn4 hm hG hdeg he hs

end

end Cslib.Logic.PL.StabbingPlanes
