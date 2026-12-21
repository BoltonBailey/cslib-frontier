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
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Tseitin
import CslibFrontier.Logics.Propositional.CuttingPlanes.Resolution
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander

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
  cases T <;> simp only [Tree.size] <;> omega

/-! ### Part 2: Soundness and falsified-clause extraction -/

private theorem holds_sum_nsmul {V ι : Type*} {σ : V → Bool} {s : Finset ι}
    {mul : ι → ℕ} {f : ι → Ineq V} (hf : ∀ i ∈ s, 0 < mul i → (f i).Holds σ) :
    (∑ i ∈ s, mul i • f i).Holds σ := by
  simpa only [Ineq.Holds, Ineq.bound_sum, Ineq.lhs_sum] using Finset.sum_le_sum fun i hi =>
    (Nat.eq_zero_or_pos (mul i)).elim (fun hz => by simp [hz]) fun hp => (hf i hi hp).nsmul _

private theorem not_holds_of_coeff_zero_bound_ge_one {V : Type*} {σ : V → Bool} {I : Ineq V}
    (hcoeff : I.coeff = 0) (hbound : 1 ≤ I.bound) : ¬ I.Holds σ := fun h => by
  simp only [Ineq.Holds, Ineq.lhs_eq_finsuppSum, hcoeff, Finsupp.sum_zero_index] at h
  omega

/-- Any 0/1 assignment `σ` satisfying every active path inequality (`0 < cert.ctxMul i`) in `ctx`
violates the nonnegative weighted sum of clause inequalities in a `FarkasCert V φ ctx`. -/
theorem FarkasCert.not_holds_clauseSum_of_active {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} (cert : FarkasCert V φ ctx) {σ : V → Bool}
    (hctx : ∀ i : Fin ctx.length, 0 < cert.ctxMul i → ctx[i].Holds σ) :
    ¬ (∑ i : Fin φ.length, cert.clauseMul i • φ[i].toIneq).Holds σ := fun hcl =>
  not_holds_of_coeff_zero_bound_ge_one cert.cert_sound.1 cert.cert_sound.2 <|
    ((hcl.add (holds_sum_nsmul fun i _ hp => hctx i hp)).add
      (holds_sum_nsmul (s := cert.nonnegMul.support) fun v _ _ => Ineq.holds_nonneg σ v)).add
      (holds_sum_nsmul (s := cert.leOneMul.support) fun v _ _ => Ineq.holds_leOne σ v)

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
  by_contra! hall
  exact cert.not_holds_clauseSum_of_active hctx <| holds_sum_nsmul fun i _ hp =>
    (Clause.holds_toIneq_iff σ φ[i]).2 (Bool.eq_true_of_not_eq_false (hall i hp))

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
    · exact ihr (List.forall_mem_cons.2 ⟨hge, hctx⟩)
    · exact ihl (List.forall_mem_cons.2 ⟨by
        have hneg : (Ineq.mk (-a) (1 - b)).lhs σ = (-1 : ℤ) * (Ineq.mk a b).lhs σ :=
          Ineq.lhs_of_coeff_eq_smul σ (by simp)
        simp only [Ineq.Holds, hneg]
        omega, hctx⟩)

/-- **Soundness of Stabbing Planes**: any Stabbing Planes refutation `Tree φ []` certifies that
`φ` is unsatisfiable [BeameEtAl2018StabbingPlanes]. -/
theorem Tree.not_satisfiable {V : Type*} [DecidableEq V] {φ : CNF V}
    (T : Tree φ []) : ¬ φ.Satisfiable := fun ⟨σ, hσ⟩ =>
  let ⟨c, hc, hfalse⟩ := T.exists_falsified_clause (σ := σ) (by simp)
  Bool.false_ne_true (hfalse ▸ (CNF.eval_eq_true_iff σ φ).1 hσ c hc)

/-! ### Part 3: Positive linear derivation calculus (`Derives`) for algebraic leaves -/

private def linComb {V : Type*} (ctx : List (Ineq V)) (ctxMul : Fin ctx.length → ℕ)
    (nonnegMul leOneMul : V →₀ ℕ) : Ineq V :=
  (∑ i : Fin ctx.length, ctxMul i • ctx[i]) +
  nonnegMul.sum (fun v m => m • Ineq.nonneg v) +
  leOneMul.sum (fun v m => m • Ineq.leOne v)

/-- A positive integer linear combination of `ctx` and the box axioms `x_v ≥ 0`, `-x_v ≥ -1`
deriving an inequality `I` (same coefficients, bound at least `I.bound`). Internal helper for
constructing `FarkasCert` leaves cleanly across both Cutting Planes simulation and Tseitin
refutations. -/
private structure Derives {V : Type*} [DecidableEq V] (ctx : List (Ineq V)) (I : Ineq V) where
  ctxMul : Fin ctx.length → ℕ
  nonnegMul : V →₀ ℕ
  leOneMul : V →₀ ℕ
  sound :
    let tot := linComb ctx ctxMul nonnegMul leOneMul
    tot.coeff = I.coeff ∧ I.bound ≤ tot.bound

private def finIdxOfMem {α : Type*} {l : List α} {a : α} (h : a ∈ l) : Fin l.length :=
  ⟨(List.mem_iff_getElem.1 h).choose, (List.mem_iff_getElem.1 h).choose_spec.1⟩

private theorem getElem_finIdxOfMem {α : Type*} {l : List α} {a : α} (h : a ∈ l) :
    l[finIdxOfMem h] = a :=
  (List.mem_iff_getElem.1 h).choose_spec.2

private def Derives.zero {V : Type*} [DecidableEq V] (ctx : List (Ineq V)) :
    Derives ctx (0 : Ineq V) :=
  ⟨fun _ => 0, 0, 0, by simp [linComb]⟩

private def Derives.ofIdx {V : Type*} [DecidableEq V] {ctx : List (Ineq V)}
    (i : Fin ctx.length) : Derives ctx ctx[i] :=
  ⟨fun j => if j = i then 1 else 0, 0, 0, by constructor <;> simp [linComb]⟩

private def Derives.ofMem {V : Type*} [DecidableEq V] {ctx : List (Ineq V)} {I : Ineq V}
    (hI : I ∈ ctx) : Derives ctx I :=
  getElem_finIdxOfMem hI ▸ Derives.ofIdx (finIdxOfMem hI)

private def Derives.nonneg {V : Type*} [DecidableEq V] (ctx : List (Ineq V)) (v : V) :
    Derives ctx (Ineq.nonneg v) :=
  ⟨fun _ => 0, Finsupp.single v 1, 0, by simp [linComb, Finsupp.sum_single_index]⟩

private def Derives.leOne {V : Type*} [DecidableEq V] (ctx : List (Ineq V)) (v : V) :
    Derives ctx (Ineq.leOne v) :=
  ⟨fun _ => 0, 0, Finsupp.single v 1, by simp [linComb, Finsupp.sum_single_index]⟩

private theorem linComb_add {V : Type*} (ctx : List (Ineq V)) (m₁ m₂ : Fin ctx.length → ℕ)
    (n₁ n₂ l₁ l₂ : V →₀ ℕ) :
    linComb ctx (fun i => m₁ i + m₂ i) (n₁ + n₂) (l₁ + l₂) =
      linComb ctx m₁ n₁ l₁ + linComb ctx m₂ n₂ l₂ := by
  simp only [linComb, add_nsmul, Finset.sum_add_distrib]
  rw [Finsupp.sum_add_index' (fun v => zero_nsmul (Ineq.nonneg v)) (fun v => add_nsmul _),
    Finsupp.sum_add_index' (fun v => zero_nsmul (Ineq.leOne v)) (fun v => add_nsmul _)]
  abel

private def Derives.add {V : Type*} [DecidableEq V] {ctx : List (Ineq V)} {I J : Ineq V}
    (dI : Derives ctx I) (dJ : Derives ctx J) : Derives ctx (I + J) :=
  ⟨fun i => dI.ctxMul i + dJ.ctxMul i, dI.nonnegMul + dJ.nonnegMul, dI.leOneMul + dJ.leOneMul, by
    dsimp only
    rw [linComb_add]
    exact ⟨by simp [dI.sound.1, dJ.sound.1], by simpa using add_le_add dI.sound.2 dJ.sound.2⟩⟩

private theorem linComb_nsmul {V : Type*} (ctx : List (Ineq V)) (c : ℕ)
    (m : Fin ctx.length → ℕ) (n l : V →₀ ℕ) :
    linComb ctx (fun i => c * m i) (c • n) (c • l) = c • linComb ctx m n l := by
  have hsum (f : V → Ineq V) (g : V →₀ ℕ) :
      (c • g).sum (fun v k => k • f v) = c • g.sum (fun v k => k • f v) := by
    rw [Finsupp.sum_of_support_subset (c • g) Finsupp.support_smul (fun v k => k • f v)
        (fun _ _ => zero_nsmul _),
      Finsupp.sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ => by simp only [smul_apply, smul_eq_mul, mul_nsmul']
  simp only [linComb, smul_add, hsum, Finset.smul_sum, mul_nsmul']

private def Derives.nsmul {V : Type*} [DecidableEq V] {ctx : List (Ineq V)} {I : Ineq V}
    (c : ℕ) (dI : Derives ctx I) : Derives ctx (c • I) :=
  ⟨fun i => c * dI.ctxMul i, c • dI.nonnegMul, c • dI.leOneMul, by
    dsimp only
    rw [linComb_nsmul]
    exact ⟨by simp [dI.sound.1],
      by simpa using mul_le_mul_of_nonneg_left dI.sound.2 (Int.natCast_nonneg c)⟩⟩

private theorem sum_reindex_weaken {V : Type*} {ctx ctx' : List (Ineq V)}
    (m : Fin ctx.length → ℕ) (hsub : ∀ J ∈ ctx, J ∈ ctx') :
    ∑ j : Fin ctx'.length,
      (∑ i : Fin ctx.length, if finIdxOfMem (hsub ctx[i] (List.getElem_mem i.isLt)) = j
        then m i else 0) • ctx'[j] =
      ∑ i : Fin ctx.length, m i • ctx[i] := by
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact congrArg (m i • ·) (getElem_finIdxOfMem _)

private def Derives.weaken {V : Type*} [DecidableEq V] {ctx ctx' : List (Ineq V)} {I : Ineq V}
    (d : Derives ctx I) (hsub : ∀ J ∈ ctx, J ∈ ctx') : Derives ctx' I :=
  ⟨fun j => ∑ i : Fin ctx.length,
      if finIdxOfMem (hsub ctx[i] (List.getElem_mem i.isLt)) = j then d.ctxMul i else 0,
    d.nonnegMul, d.leOneMul, by
      dsimp only [linComb]
      rw [sum_reindex_weaken d.ctxMul hsub]
      exact d.sound⟩

private def Derives.castIneq {V : Type*} [DecidableEq V] {ctx : List (Ineq V)} {I J : Ineq V}
    (d : Derives ctx I) (hcoeff : I.coeff = J.coeff) (hbound : J.bound ≤ I.bound) :
    Derives ctx J :=
  ⟨d.ctxMul, d.nonnegMul, d.leOneMul, ⟨d.sound.1.trans hcoeff, hbound.trans d.sound.2⟩⟩

private def Derives.toFarkasCertNone {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} {I : Ineq V} (d : Derives ctx I)
    (hcoeff : I.coeff = 0) (hbound : 1 ≤ I.bound) : FarkasCert V φ ctx :=
  ⟨fun _ => 0, d.ctxMul, d.nonnegMul, d.leOneMul, by
    simp only [zero_nsmul, Finset.sum_const_zero, zero_add]
    exact ⟨d.sound.1.trans hcoeff, hbound.trans d.sound.2⟩⟩

private theorem Derives.maxClauseMul_toFarkasCertNone {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} {I : Ineq V} (d : Derives ctx I)
    (hcoeff : I.coeff = 0) (hbound : 1 ≤ I.bound) :
    (d.toFarkasCertNone (φ := φ) hcoeff hbound).maxClauseMul = 0 := by
  simp [FarkasCert.maxClauseMul, Derives.toFarkasCertNone]

private theorem Derives.cert_sound_toFarkasCertClause {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} {c : Clause V} (hc : c ∈ φ) (k : ℕ) {I : Ineq V} (d : Derives ctx I)
    (hcoeff : (k • c.toIneq + I).coeff = 0) (hbound : 1 ≤ (k • c.toIneq + I).bound) :
    let tot : Ineq V :=
      (∑ i : Fin φ.length, (if i = finIdxOfMem hc then k else 0) • φ[i].toIneq) +
      (∑ i : Fin ctx.length, d.ctxMul i • ctx[i]) +
      d.nonnegMul.sum (fun v m => m • Ineq.nonneg v) +
      d.leOneMul.sum (fun v m => m • Ineq.leOne v)
    tot.coeff = 0 ∧ 1 ≤ tot.bound := by
  have hsum : (∑ i : Fin φ.length, (if i = finIdxOfMem hc then k else 0) • φ[i].toIneq) =
      k • c.toIneq := by
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact congrArg (k • ·.toIneq) (getElem_finIdxOfMem hc)
  have ⟨h1, h2⟩ := d.sound
  simp only [linComb, Ineq.coeff_add, Ineq.bound_add] at h1 h2 hcoeff hbound ⊢
  rw [hsum, ← hcoeff, ← h1]
  exact ⟨by abel, by linarith⟩

private def Derives.toFarkasCertClause {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} {c : Clause V} (hc : c ∈ φ) (k : ℕ) {I : Ineq V} (d : Derives ctx I)
    (hcoeff : (k • c.toIneq + I).coeff = 0) (hbound : 1 ≤ (k • c.toIneq + I).bound) :
    FarkasCert V φ ctx :=
  ⟨fun i => if i = finIdxOfMem hc then k else 0, d.ctxMul, d.nonnegMul, d.leOneMul,
    Derives.cert_sound_toFarkasCertClause hc k d hcoeff hbound⟩

private theorem Derives.maxClauseMul_toFarkasCertClause_le {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} {c : Clause V} (hc : c ∈ φ) (k : ℕ) {I : Ineq V} (d : Derives ctx I)
    (hcoeff : (k • c.toIneq + I).coeff = 0) (hbound : 1 ≤ (k • c.toIneq + I).bound) :
    (d.toFarkasCertClause hc k hcoeff hbound).maxClauseMul ≤ k :=
  Finset.sup_le fun _ _ => by
    dsimp [Derives.toFarkasCertClause]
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
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private def Derives.sum {V ι : Type*} [DecidableEq V] {ctx : List (Ineq V)}
    (s : Finset ι) (f : ι → Ineq V) (hf : ∀ i ∈ s, Derives ctx (f i)) :
    Derives ctx (∑ i ∈ s, f i) :=
  (Derives.listSum s.toList f fun i hi => hf i (Finset.mem_toList.1 hi)).castIneq
    (congrArg Ineq.coeff (listSum_toList_eq_sum s f))
    (congrArg Ineq.bound (listSum_toList_eq_sum s f)).ge

/-! ### Part 4: Linear node bound from Cutting Planes (`BeameEtAl2018StabbingPlanes`) -/

private abbrev TreeStepSpec {V : Type*} [DecidableEq V] {φ : CNF V}
    (ls ctx : List (Ineq V)) (hcont : Tree φ (ls ++ ctx)) : Prop :=
  ∃ T : Tree φ ctx,
    T.size ≤ 2 * ls.length + hcont.size ∧
    T.depth ≤ ls.length + hcont.depth ∧
    T.maxCoeff ≤ max (ls.foldr (fun J m => max J.maxCoeff m) 0) hcont.maxCoeff ∧
    T.maxLeafMul ≤ max 1 hcont.maxLeafMul

private theorem tree_of_isProof_step {V : Type*} [DecidableEq V] {φ : CNF V}
    {ls ctx : List (Ineq V)} (I : Ineq V) (hcont : Tree φ ((I :: ls) ++ ctx))
    (cert : FarkasCert V φ (Ineq.mk (-I.coeff) (1 - I.bound) :: (ls ++ ctx)))
    (hcert : cert.maxClauseMul ≤ 1)
    (ih : ∀ Tmid : Tree φ (ls ++ ctx), TreeStepSpec ls ctx Tmid) :
    TreeStepSpec (I :: ls) ctx hcont := by
  obtain ⟨T, hsz, hdp, hmc, hlm⟩ := ih (Tree.branch I.coeff I.bound (Tree.leaf cert) hcont)
  have hI : (Ineq.mk I.coeff I.bound).maxCoeff = I.maxCoeff := rfl
  simp only [TreeStepSpec, Tree.size, Tree.depth, Tree.maxCoeff, Tree.maxLeafMul, List.length_cons,
    List.foldr_cons, hI] at hsz hdp hmc hlm ⊢
  exact ⟨T, by omega, by omega, by omega, by omega⟩

private theorem tree_of_isProof_derives {V : Type*} [DecidableEq V] {φ : CNF V}
    {ls ctx : List (Ineq V)} (I : Ineq V) (hcont : Tree φ ((I :: ls) ++ ctx))
    (dI : Derives (Ineq.mk (-I.coeff) (1 - I.bound) :: (ls ++ ctx)) I)
    (ih : ∀ Tmid : Tree φ (ls ++ ctx), TreeStepSpec ls ctx Tmid) :
    TreeStepSpec (I :: ls) ctx hcont :=
  let d := dI.add (Derives.ofIdx ⟨0, by simp⟩)
  tree_of_isProof_step I hcont (d.toFarkasCertNone (by simp) (by simp))
    (d.maxClauseMul_toFarkasCertNone (φ := φ) _ _ ▸ Nat.zero_le 1) ih

private theorem tree_of_isProof {V : Type*} [DecidableEq V] {φ : CNF V} {ls : List (Ineq V)}
    (hproof : CuttingPlanes.IsProof φ.toIneqs ls)
    {ctx : List (Ineq V)} (hcont : Tree φ (ls ++ ctx)) :
    TreeStepSpec ls ctx hcont := by
  induction hproof generalizing ctx with
  | nil => exact ⟨hcont, by simp, by simp, by simp, le_max_right _ _⟩
  | @hyp ls _ _ hI ih =>
    obtain ⟨c, hc, rfl⟩ := hI
    let d0 := Derives.ofIdx (ctx := Ineq.mk (-c.toIneq.coeff) (1 - c.toIneq.bound) :: (ls ++ ctx))
      ⟨0, by simp⟩
    exact tree_of_isProof_step c.toIneq hcont (d0.toFarkasCertClause hc 1 (by simp) (by simp))
      (d0.maxClauseMul_toFarkasCertClause_le hc 1 _ _) ih
  | nonneg _ v ih => exact tree_of_isProof_derives _ hcont (Derives.nonneg _ v) ih
  | leOne _ v ih => exact tree_of_isProof_derives _ hcont (Derives.leOne _ v) ih
  | @add _ A B _ hA hB ih =>
    exact tree_of_isProof_derives (A + B) hcont
      ((Derives.ofMem (.tail _ (List.mem_append_left ctx hA))).add
        (Derives.ofMem (.tail _ (List.mem_append_left ctx hB)))) ih
  | @smul _ A _ c _ hA ih =>
    exact tree_of_isProof_derives (c • A) hcont
      ((Derives.ofMem (.tail _ (List.mem_append_left ctx hA))).nsmul c) ih
  | @div ls A _ c hc hdvd hA ih =>
    let negI : Ineq V := Ineq.mk (-(A.div c).coeff) (1 - (A.div c).bound)
    let d := (Derives.ofMem (ctx := negI :: (ls ++ ctx))
        (.tail _ (List.mem_append_left ctx hA))).add
      ((Derives.ofIdx ⟨0, by simp⟩).nsmul c)
    have hcoeff : (A + c • negI).coeff = 0 := by
      rw [Ineq.coeff_add, Ineq.coeff_nsmul, ← Nat.cast_smul_eq_nsmul ℤ]
      simp only [negI, smul_neg, Ineq.smul_coeff_div hdvd, add_neg_cancel]
    have hbound : 1 ≤ (A + c • negI).bound := by
      have hlt : (c : ℤ) * ((A.div c).bound - 1) < A.bound := not_le.1 fun hle =>
        (by omega : ¬ (A.div c).bound ≤ (A.div c).bound - 1) ((Ineq.bound_div_le_iff hc).2 hle)
      simp only [Ineq.bound_add, Ineq.bound_nsmul, nsmul_eq_mul, negI]
      linarith
    exact tree_of_isProof_step (A.div c) hcont (d.toFarkasCertNone hcoeff hbound)
      ((d.maxClauseMul_toFarkasCertNone (φ := φ) hcoeff hbound).trans_le (Nat.zero_le 1)) ih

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
  have dContra : Derives (ls ++ []) Ineq.contra := Derives.ofMem (by simpa using hcontra)
  obtain ⟨T, hsz, hdp, hmc, hlm⟩ :=
    tree_of_isProof hproof (Tree.leaf (dContra.toFarkasCertNone rfl le_rfl))
  simp only [Tree.size, Tree.depth, Tree.maxCoeff, Tree.maxLeafMul,
    dContra.maxClauseMul_toFarkasCertNone (φ := φ) rfl le_rfl] at hsz hdp hmc hlm
  exact ⟨T, hsz, by omega, by omega, by omega⟩

/-- The node and depth bounds from Resolution depend only on the number of distinct
variables occurring in the formula, even for an infinite ambient type of variable names. -/
theorem of_resolution {V : Type*} [DecidableEq V] {φ : CNF V} {s : ℕ}
    (hres : φ.RefutableInSize s) :
    ∃ T : Tree φ [],
      T.size ≤ 2 * ((8 * #φ.vars.toFinset + 1) * s) + 1 ∧
      T.depth ≤ (8 * #φ.vars.toFinset + 1) * s :=
  let ⟨_, hproof, hcontra, hlen⟩ := hres.cuttingPlanes
  (of_cuttingPlanes hproof hcontra).imp fun _ ⟨hsz, hdp, _, _⟩ =>
    ⟨hsz.trans (by omega), hdp.trans hlen⟩

/-! ### Part 5: Unit-coefficient `Tseitin` refutations -/

private def indVec {E : Type*} (A : Finset E) : E →₀ ℤ :=
  ∑ e ∈ A, Finsupp.single e (1 : ℤ)

@[local simp] private theorem indVec_apply {E : Type*} [DecidableEq E] (A : Finset E) (e : E) :
    indVec A e = if e ∈ A then 1 else 0 := by
  simp [indVec, sum_apply, Finsupp.single_apply]

private theorem maxCoeff_indVec_le_one {E : Type*} (A : Finset E) (b : ℤ) :
    (Ineq.mk (indVec A) b).maxCoeff ≤ 1 := by
  classical
  refine Ineq.maxCoeff_le_iff.2 fun e => ?_
  by_cases h : e ∈ A <;> simp [h]

private def derives_indVec_ge_zero {E : Type*} [DecidableEq E] (ctx : List (Ineq E))
    (A : Finset E) : Derives ctx (Ineq.mk (indVec A) 0) :=
  (Derives.sum A Ineq.nonneg fun e _ => Derives.nonneg ctx e).castIneq
    (by simp [indVec, Ineq.nonneg]) (by simp [Ineq.nonneg])

private theorem sum_single_neg_eq_neg_indVec {E : Type*} (A : Finset E) :
    (∑ e ∈ A, Finsupp.single e (-1 : ℤ)) = -indVec A := by
  simp [indVec, ← Finset.sum_neg_distrib]

private def derives_neg_indVec_ge_neg_card {E : Type*} [DecidableEq E] (ctx : List (Ineq E))
    (A : Finset E) : Derives ctx (Ineq.mk (-indVec A) (-(#A : ℤ))) :=
  (Derives.sum A Ineq.leOne fun e _ => Derives.leOne ctx e).castIneq
    (by simpa [Ineq.leOne] using sum_single_neg_eq_neg_indVec A) (by simp [Ineq.leOne])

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
      obtain rfl : lo = hi := by omega
      obtain ⟨T, hsz, hdp, hmc⟩ := cont lo le_rfl le_rfl ctx (fun _ h => h) dLo dHi
      exact ⟨T, by simpa using hsz, by simpa using hdp, hmc.trans (le_max_right 1 W)⟩
    · set L₁ := L / 2
      set L₂ := L - L / 2
      let mid : ℤ := lo + L₁
      obtain ⟨Tl, hszL, hdpL, hmcL⟩ := ih L₁ (by omega) (by omega)
        (ctx := Ineq.mk (-indVec A) (1 - mid) :: ctx) lo (mid - 1) (by omega)
        (dLo.weaken fun _ => List.mem_cons_of_mem _)
        ((Derives.ofIdx ⟨0, by simp⟩).castIneq rfl (by simp))
        fun val hv1 _ ctx' hsub => cont val hv1 (by omega) ctx' fun I hI => hsub I (.tail _ hI)
      obtain ⟨Tr, hszR, hdpR, hmcR⟩ := ih L₂ (by omega) (by omega) mid hi (by omega)
        (Derives.ofIdx ⟨0, by simp⟩) (dHi.weaken fun _ => List.mem_cons_of_mem _)
        fun val _ hv2 ctx' hsub => cont val (by omega) hv2 ctx' fun I hI => hsub I (.tail _ hI)
      have hc₁ := Nat.clog_add_one_le_of_le_div (b := 2) (t := L₁) (n := L) (by decide)
        (by omega) (by omega)
      have hc₂ := Nat.clog_add_one_le_of_le_div (b := 2) (t := L₂) (n := L) (by decide)
        (by omega) (by omega)
      have hmcA := maxCoeff_indVec_le_one A mid
      have hmul : L₁ * (S + 1) + L₂ * (S + 1) = L * (S + 1) :=
        (add_mul L₁ L₂ (S + 1)).symm.trans (congrArg (· * (S + 1)) (by omega))
      exact ⟨Tree.branch (indVec A) mid Tl Tr, by dsimp only [Tree.size]; omega,
        by dsimp only [Tree.depth]; omega, by dsimp only [Tree.maxCoeff]; omega⟩

/-- Branching on every edge `e` in a duplicate-free list `es` via unit queries `x_e ≤ 0` vs.
`x_e ≥ 1` (`maxCoeff ≤ 1`), closing every leaf via `cont`. -/
private theorem branchAssign {E : Type*} [DecidableEq E] {φ : CNF E}
    (es : List E) (hnd : es.Nodup) :
      ∀ {ctx : List (Ineq E)},
      (∀ (y : E → Bool) (ctx' : List (Ineq E)), (∀ I ∈ ctx, I ∈ ctx') →
        (∀ e ∈ es, Derives ctx'
          (if y e then Ineq.mk (Finsupp.single e 1) 1 else Ineq.mk (Finsupp.single e (-1)) 0)) →
        FarkasCert E φ ctx') →
      ∃ T : Tree φ ctx,
        T.size + 1 ≤ 2 ^ es.length * 2 ∧
        T.depth ≤ es.length ∧
        T.maxCoeff ≤ 1 := by
  induction es with
  | nil =>
    intro ctx cont
    exact ⟨Tree.leaf (cont (fun _ => false) ctx (fun _ h => h) (fun _ h => nomatch h)),
      by simp [Tree.size], by simp [Tree.depth], by simp [Tree.maxCoeff]⟩
  | cons e rest ih =>
    intro ctx cont
    have hside (b : Bool) {I₀ : Ineq E}
        (hd₀ : Derives (I₀ :: ctx)
          (if b then Ineq.mk (Finsupp.single e 1) 1 else Ineq.mk (Finsupp.single e (-1)) 0)) :=
      ih (List.nodup_cons.1 hnd).2 fun y ctx' hsub hy =>
        cont (Function.update y e b) ctx' (fun I hI => hsub I (List.mem_cons_of_mem _ hI))
          fun x hx => by
            by_cases hxe : x = e
            · subst hxe
              simpa using hd₀.weaken hsub
            · simpa [hxe] using hy x ((List.mem_cons.1 hx).resolve_left hxe)
    obtain ⟨Tl, hszL, hdpL, hmcL⟩ := hside false
      (I₀ := Ineq.mk (-Finsupp.single e 1) (1 - 1))
      ((Derives.ofIdx ⟨0, by simp⟩).castIneq (by ext v; simp [Finsupp.single_apply]) (by simp))
    obtain ⟨Tr, hszR, hdpR, hmcR⟩ := hside true
      (I₀ := Ineq.mk (Finsupp.single e 1) 1) (Derives.ofIdx ⟨0, by simp⟩)
    have hmc : (Ineq.mk (Finsupp.single e (1 : ℤ)) 1).maxCoeff ≤ 1 := by
      simpa [indVec] using maxCoeff_indVec_le_one {e} 1
    exact ⟨Tree.branch (Finsupp.single e 1) 1 Tl Tr,
      by simp only [Tree.size, List.length_cons, pow_succ]; omega,
      by simp only [Tree.depth, List.length_cons]; omega,
      by simp only [Tree.maxCoeff]; omega⟩

private theorem indVec_edgeCut_split {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (ends : E → Sym2 V) {U₁ U₂ : Finset V} (hdisj : Disjoint U₁ U₂) :
    indVec (Multigraph.edgeCut ends (U₁ ∪ U₂)) =
      indVec (Multigraph.edgeCut ends (U₁ ∪ U₂) ∩ Multigraph.edgeCut ends U₁) +
      indVec (Multigraph.edgeCut ends (U₁ ∪ U₂) ∩ Multigraph.edgeCut ends U₂) ∧
    indVec (Multigraph.edgeCut ends U₁) =
      indVec (Multigraph.edgeCut ends (U₁ ∪ U₂) ∩ Multigraph.edgeCut ends U₁) +
      indVec (Multigraph.edgeCut ends U₁ ∩ Multigraph.edgeCut ends U₂) ∧
    indVec (Multigraph.edgeCut ends U₂) =
      indVec (Multigraph.edgeCut ends (U₁ ∪ U₂) ∩ Multigraph.edgeCut ends U₂) +
      indVec (Multigraph.edgeCut ends U₁ ∩ Multigraph.edgeCut ends U₂) := by
  have hmem (S : Finset V) (e : E) (x y : V) (hxy : ends e = s(x, y)) :
      e ∈ Multigraph.edgeCut ends S ↔ (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S) := by
    simp only [Multigraph.mem_edgeCut, hxy, Sym2.eq_iff, Finset.mem_compl]
    grind
  refine ⟨Finsupp.ext fun e => ?_, Finsupp.ext fun e => ?_, Finsupp.ext fun e => ?_⟩ <;>
  · induction hxy : ends e using Sym2.ind with | _ x y =>
    have hx : x ∈ U₁ → x ∉ U₂ := fun h => Finset.disjoint_left.1 hdisj h
    have hy : y ∈ U₁ → y ∉ U₂ := fun h => Finset.disjoint_left.1 hdisj h
    simp only [add_apply, indVec_apply, Finset.mem_inter, hmem _ e x y hxy, Finset.mem_union]
    by_cases x ∈ U₁ <;> by_cases x ∈ U₂ <;> by_cases y ∈ U₁ <;> by_cases y ∈ U₂ <;> simp_all

private theorem sum_toInt_mod_two {ι : Type*} (A : Finset ι) (f : ι → Bool) :
    (∑ i ∈ A, (f i).toInt) % 2 = (parityOn A f).toInt := by
  classical
  induction A using Finset.induction with
  | empty => simp [parityOn]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, parityOn_insert ha, Int.add_emod, ih]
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
      have dSGe : Derives ctx' (Ineq.mk (indVec B) S) :=
        (Derives.sum B (fun e => Ineq.mk (Finsupp.single e 1) (y e).toInt) fun e he =>
          match hye : y e with
          | false => (Derives.nonneg ctx' e).castIneq rfl (by simp)
          | true => by simpa [hye] using hy e (Finset.mem_toList.2 he)).castIneq
          (by simp [indVec]) (by simp [S])
      have dSLe : Derives ctx' (Ineq.mk (-indVec B) (-S)) :=
        (Derives.sum B (fun e => Ineq.mk (Finsupp.single e (-1)) (-(y e).toInt)) fun e he =>
          match hye : y e with
          | false => by simpa [hye] using hy e (Finset.mem_toList.2 he)
          | true => (Derives.leOne ctx' e).castIneq rfl (by simp)).castIneq
          (by simpa using sum_single_neg_eq_neg_indVec B) (by simp [S])
      by_cases hSt : S = t
      · let A : Finset E := B.filter fun e => y e = true
        let yA : E → Bool := fun e => decide (e ∈ A)
        have hyA : ∀ e ∈ B, yA e = y e := fun e he => by cases hye : y e <;> simp [yA, A, he, hye]
        have hc_mem : Clause.exclude B yA ∈ CNF.tseitinFormula ends χ :=
          CNF.mem_tseitinFormula.2 ⟨v, List.mem_map.2 ⟨A, Finset.mem_toList.2
            (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), fun heq =>
              hodd <| hSt ▸ (sum_toInt_mod_two B y).trans (by rw [← parityOn_congr hyA, heq])⟩),
            rfl⟩⟩
        have hc_toFinset : (Clause.exclude B yA).toFinset = B.image fun e => (e, !y e) := by
          ext ⟨e, b⟩
          simp only [List.mem_toFinset, Clause.mem_exclude, Finset.mem_image, Prod.mk.injEq]
          grind
        have hsum_cancel : (1 • (Clause.exclude B yA).toIneq + ∑ e ∈ B,
            if y e then Ineq.mk (Finsupp.single e 1) 1 else Ineq.mk (Finsupp.single e (-1)) 0) =
            Ineq.contra := by
          rw [one_nsmul, Clause.toIneq, hc_toFinset,
            Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1), add_assoc,
            ← Finset.sum_add_distrib]
          simpa using congrArg (Ineq.contra + ·) (Finset.sum_eq_zero (s := B) fun e _ => by
            cases y e <;> ext <;> simp [Literal.toIneq, Ineq.nonneg, Ineq.leOne])
        exact (Derives.sum B _ fun e he => hy e (Finset.mem_toList.2 he)).toFarkasCertClause
          hc_mem 1 (congrArg Ineq.coeff hsum_cancel) (congrArg Ineq.bound hsum_cancel).ge
      · by_cases hlt : S < t
        · exact (dSLe.add (dGe.weaken hsub)).toFarkasCertNone (by simp) (by simp; omega)
        · exact (dSGe.add (dLe.weaken hsub)).toFarkasCertNone (by simp) (by simp; omega)
  exact ⟨T, by simpa [Finset.length_toList] using hsz,
    by simpa [Finset.length_toList] using hdp, hmc⟩

private theorem parity_sub_add_ne_of_eq {t a b : ℤ} {p₁ p₂ : Bool}
    (hodd : t % 2 ≠ (p₁ ^^ p₂).toInt) (heq : (a + b) % 2 = p₁.toInt) :
    (t - a + b) % 2 ≠ p₂.toInt := by
  cases p₁ <;> cases p₂ <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
    Bool.toInt_false, Bool.toInt_true] at hodd heq ⊢ <;> omega

private theorem tseitin_rec_weaken {E : Type*} [DecidableEq E] {φ : CNF E} {ctx : List (Ineq E)}
    {T : Tree φ ctx} {M ki C Δ : ℕ} (hM : 1 ≤ M) (hC : Nat.clog 2 ki ≤ C)
    (hs : T.size + 1 ≤ M ^ (2 * Nat.clog 2 ki) * 2 ^ (Δ + 1))
    (hd : T.depth ≤ 2 * Nat.clog 2 ki * Nat.clog 2 M + Δ) (hm : T.maxCoeff ≤ 1) :
    T.size ≤ M ^ (2 * C) * 2 ^ (Δ + 1) - 1 ∧ T.depth ≤ 2 * C * Nat.clog 2 M + Δ ∧
      T.maxCoeff ≤ 1 := by
  have hpow :=
    Nat.mul_le_mul_right (2 ^ (Δ + 1)) (Nat.pow_le_pow_right hM (Nat.mul_le_mul_left 2 hC))
  exact ⟨by omega, hd.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _), hm⟩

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
  have hS_mid : M * (S + 1) - 1 + 1 = M * (S + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))
  obtain ⟨T, hsz, hdp, hmc⟩ := branchSumEq (φ := φ) A
    (S := M * (S + 1) - 1) (D := Nat.clog 2 M + D) (W := 1) (#A + 1) (by omega)
    (0 : ℤ) (#A : ℤ) (by omega)
    (derives_indVec_ge_zero ctx A) (derives_neg_indVec_ge_neg_card ctx A)
    fun a _ _ ctx₁ hsub₁ daGe daLe =>
      (branchSumEq (φ := φ) B (S := S) (D := D) (W := 1) (#B + 1) (by omega)
        (0 : ℤ) (#B : ℤ) (by omega) (derives_indVec_ge_zero ctx₁ B)
        (derives_neg_indVec_ge_neg_card ctx₁ B) fun b _ _ ctx₂ hsub₂ dbGe dbLe =>
          cont a b ctx₂ (fun I hI => hsub₂ I (hsub₁ I hI))
            (daGe.weaken hsub₂) (daLe.weaken hsub₂) dbGe dbLe).imp fun _ ⟨hsz₁, hdp₁, hmc₁⟩ =>
        ⟨Nat.le_sub_of_add_le (hsz₁.trans (Nat.mul_le_mul_right _ hB)),
          hdp₁.trans (Nat.add_le_add_right (Nat.clog_mono_right 2 hB) D), by simpa using hmc₁⟩
  have hclog := Nat.clog_mono_right 2 hA
  exact ⟨T, (hS_mid ▸ hsz).trans ((Nat.mul_le_mul_right _ hA).trans_eq (by ring)),
    by omega, by simpa using hmc⟩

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
      rw [Multigraph.edgeCut_singleton] at dGe dLe
      exact (tseitin_base_case ends χ v (parityOn_singleton v χ ▸ hodd) dGe dLe).imp
        fun _ ⟨hsz, hdp, hmc⟩ =>
          ⟨by simpa [pow_succ] using hsz.trans (Nat.mul_le_mul_right 2
              (Nat.pow_le_pow_right (by norm_num) (hdeg v))),
            by simpa using hdp.trans (hdeg v), hmc⟩
    · obtain ⟨U₁, hU₁_sub, hU₁_card⟩ :=
        Finset.exists_subset_card_eq (s := U) (n := k / 2) (by omega)
      set U₂ := U \ U₁
      have hunion : U₁ ∪ U₂ = U := Finset.union_sdiff_of_subset hU₁_sub
      have hU₂_card : #U₂ = k - k / 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 hU₁_sub, hUk, hU₁_card]
      obtain ⟨hindU, hind₁, hind₂⟩ := indVec_edgeCut_split ends (U₂ := U₂) Finset.disjoint_sdiff
      rw [hunion] at hindU hind₁ hind₂
      have hc₁ := Nat.clog_add_one_le_of_le_div (b := 2) (t := k / 2) (n := k) (by decide)
        (by omega) (by omega)
      have hc₂ := Nat.clog_add_one_le_of_le_div (b := 2) (t := k - k / 2) (n := k) (by decide)
        (by omega) (by omega)
      set C := Nat.clog 2 k - 1
      have hC_succ : C + 1 = Nat.clog 2 k := by omega
      set M := Fintype.card E + 1
      have hS_rec : M ^ (2 * C) * 2 ^ (Δ + 1) - 1 + 1 = M ^ (2 * C) * 2 ^ (Δ + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) Nat.one_le_two_pow)
      obtain ⟨T, hsz, hdp, hmc⟩ := branchSumPair (φ := CNF.tseitinFormula ends χ) (ctx := ctx)
        (Multigraph.edgeCut ends U ∩ Multigraph.edgeCut ends U₁)
        (Multigraph.edgeCut ends U₁ ∩ Multigraph.edgeCut ends U₂)
        (S := M ^ (2 * C) * 2 ^ (Δ + 1) - 1) (D := 2 * C * Nat.clog 2 M + Δ)
        fun a b ctx₂ hsub12 daGe daLe dbGe dbLe => by
          by_cases hodd₁ : (a + b) % 2 ≠ (parityOn U₁ χ).toInt
          · exact (ih (k / 2) (by omega) (by omega) U₁ hU₁_card hodd₁
              ((daGe.add dbGe).castIneq (by simp [hind₁]) (by simp))
              ((daLe.add dbLe).castIneq (by rw [Ineq.coeff_add, hind₁, neg_add]) (by simp))).imp
              fun _ ⟨hs, hd, hm⟩ => tseitin_rec_weaken (by omega) (by omega) hs hd hm
          · exact (ih (k - k / 2) (by omega) (by omega) U₂ hU₂_card
              (parity_sub_add_ne_of_eq (by rwa [← hunion, parityOn_union Finset.disjoint_sdiff]
                at hodd) (not_ne_iff.1 hodd₁))
              ((((dGe.weaken hsub12).add daLe).add dbGe).castIneq (by simp [hindU, hind₂])
                (by simp))
              ((((dLe.weaken hsub12).add daGe).add dbLe).castIneq
                (by simp [hindU, hind₂, add_assoc, add_comm]) (by simp))).imp
              fun _ ⟨hs, hd, hm⟩ => tseitin_rec_weaken (by omega) (by omega) hs hd hm
      refine ⟨T, (hS_rec ▸ hsz).trans_eq ?_, by rw [← hC_succ]; linarith, hmc⟩
      rw [← hC_succ, mul_add, pow_add]
      ring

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
  have hcut : Multigraph.edgeCut ends univ = ∅ :=
    Finset.eq_empty_iff_forall_notMem.2 fun _ => by simp [Multigraph.mem_edgeCut]
  exact (tseitin_rec ends χ Δ hdeg (Fintype.card V) Fintype.card_pos
    univ Finset.card_univ (t := 0) (by simp [hodd])
    ((Derives.zero []).castIneq (by simp [hcut, indVec]) (by simp))
    ((Derives.zero []).castIneq (by simp [hcut, indVec]) (by simp))).imp
    fun _ ⟨hsz, hdp, hmc⟩ => ⟨hmc, hdp, Nat.le_of_succ_le hsz⟩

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
  have hodd : parityOn univ χ = true :=
    Bool.eq_true_of_not_eq_false fun hfalse =>
      hunsat ((CNF.satisfiable_tseitinFormula_iff hG).2 hfalse)
  obtain ⟨T, hmc, hdp, hsz⟩ := exists_tseitin_quasipoly ends hodd hdeg
  rw [Fintype.card_fin, Fintype.card_fin] at hdp hsz
  have hcast {x : ℕ} (hx : Multigraph.minBalancedCut ends ≤ x) : n ≤ 18000 * x :=
    Nat.cast_le.1 (show (n : ℕ∞) ≤ ((18000 * x : ℕ) : ℕ∞) by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using he.trans (by gcongr))
  exact ⟨m, hm, CNF.tseitinFormula ends χ, hlen, hwid, hunsat,
    ⟨T, hmc,
      hdp.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega))) 120),
      hsz.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))⟩,
    fun K _ h2 d hd => (hcast (x := 2 * d) (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        Tseitin.minBalancedCut_le_two_mul_of_pc_refutableInDegree h2 hG
          (by simpa using hn) hd)).trans (by omega),
    fun w hw => hcast (Tseitin.minBalancedCut_le_of_refutableInWidth hG (by simpa using hn) hw),
    fun hn4 s hs => Tseitin.exp_div_le_of_refutableInSize hn4 hm hG hdeg he hs⟩

end

end Cslib.Logic.PL.StabbingPlanes
