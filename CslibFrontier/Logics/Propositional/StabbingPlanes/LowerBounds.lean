/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Logics.Propositional.SemanticDerivation
public import CslibFrontier.Logics.Propositional.StabbingPlanes
import CslibFrontier.Computability.Communication.Lifting.BitStringLifting
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Logics.Propositional.CNF.Parity
import CslibFrontier.Logics.Propositional.Resolution.Tseitin
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Communication Extraction and Depth Lower Bounds for Stabbing Planes

This module develops two-party communication extraction and unconditional depth lower bounds for
full multi-clause-leaf Stabbing Planes (`StabbingPlanes.Tree`), combining:

1. **Library-original clause-search real communication extraction (related to, but strictly weaker
   than, [BeameEtAl2018StabbingPlanes], ITCS 2018 §5.1 Defs. 15–16, Lemma 17 p. 10:13, and §5.2
   Corollary 23 p. 10:17; arXiv:1710.03219 §6):**
   - `RealProtocol`: deterministic real communication protocols (Alice evaluates `f : X → ℝ`,
     Bob evaluates `g : Y → ℝ`, and the players branch on `f x < g y`, with strictly local access).
   - `exists_realProtocol_of_tree`: every `StabbingPlanes.Tree φ []` over bipartition `X ⊕ Y`
     compiles—via binary search over all clauses of `φ` weighted by each leaf's multi-clause
     Farkas multipliers—to a `RealProtocol` solving `SearchCNF φ` of depth
     `≤ T.depth + Nat.clog 2 φ.length` and leaf count `≤ T.size * φ.length` (with no bound on
     internal coefficient magnitudes or leaf multipliers). Because leaf search is over all `|φ|`
     clauses rather than a Carathéodory `(n + 1)`-support subset, this bound is weaker than the
     `O(T.depth + log n)` depth / `O(T.size * n)` leaf bound of [BeameEtAl2018StabbingPlanes]
     ITCS 2018 Lemma 17 (exponentially worse when `|φ| = 2^{Θ(n)}`).
   - `exists_realProtocol_of_tree_support`: library-original contextual real-communication
     extraction searching only the strictly positive clause multipliers at each leaf
     (`T.maxClauseSupport`), yielding depth `≤ T.depth + Nat.clog 2 T.maxClauseSupport` and leaf
     count `≤ T.size * max 1 T.maxClauseSupport` whenever the path inequalities `ctx` hold
     (specializing to `exists_realProtocol_of_tree` at `ctx = []` via
     `Tree.maxClauseSupport_le_length`; compressing arbitrary dense leaf certificates to
     Carathéodory `(n + 1)`-support subsets remains open).
   - `exists_realProtocol_exceedsAt_of_stabbingPlanes`: mixed-assignment monotone-interpolation
     `RealProtocol` extraction solving `ExceedsAt` on split CNFs `ΓA(x, y) ∪ ΓB(x, z)` under both
     the clause-count binary-search overhead (`Nat.clog 2 ΓA.length` depth / `max 1 ΓA.length`
     leaf factor) and the **single-shared-variable hypothesis `hunit`** requiring every clause
     `c ∈ ΓA` to mention at most one shared variable `x_i` (`∀ i₁ i₂, c.toIneq.coeff (.inl i₁)`
     `≠ 0 → c.toIneq.coeff (.inl i₂) ≠ 0 → i₁ = i₂`, excluding multi-shared-variable clauses such
     as `x₀ ∨ x₁ ∨ ¬y`). Strictly more restricted than [BeameEtAl2018StabbingPlanes] ITCS 2018
     Corollary 23.
2. **Original bounded-weight deterministic protocol extraction and inner-product gadget lifting
   (`Communication.Lifting.BitStringLifting` and `Resolution.Tseitin`):**
   - `exists_protocol_of_tree` / `ecomplexity_searchCNF_le`: library-original bounded-weight
     deterministic extraction (not the unrestricted real-communication bound of
     [BeameEtAl2018StabbingPlanes] Lemma 17). Every `StabbingPlanes.Tree φ []` with bounded
     internal slab coefficients (`T.maxCoeff ≤ W`) and bounded leaf clause multipliers
     (`T.maxLeafMul ≤ M`) compiles to a canonical deterministic `Cslib.Communication.Protocol`
     solving `SearchCNF φ` of depth at most
     `T.depth * (Nat.clog 2 (2 * Fintype.card X * W + 1) + 1) +`
     `Nat.clog 2 φ.length * (Nat.clog 2 (2 * Fintype.card X * φ.length * M + 1) + 1)`.
     The leaf-multiplier bound `M` is explicit because unrestricted LP Farkas multipliers can grow
     exponentially by Cramer/Hadamard even when internal hyperplane coefficients are small.
   - `minBalancedCut_le_decisionTree_depth_tseitin`: any `DecisionTree` solving the clause-search
     problem of `CNF.tseitinFormula ends χ` on a connected multigraph has depth at least
     `Multigraph.minBalancedCut ends` (proved via `Tseitin.Implies` and
     `Tseitin.exists_mem_of_mem_edgeCut`).
   - `liftCNF`: exact semantic inner-product gadget lifting of any base CNF `ψ : CNF (Fin m)` into
     a CNF over `(Fin m × Fin b) ⊕ (Fin m × Fin b)` (no auxiliary variables; clause count
     `≤ ψ.length * 2 ^ (2 * w * b)` for width-`w` base CNFs), together with client specs
     `mem_liftCNF`, `length_mem_liftCNF_le`, and `eval_liftCNF_eq_true_iff`.
   - `boundedCoeff_spDepth_lowerBound_of_decisionTree_search`: generic lifting lower bound from any
     base search-query lower bound `q` via `Communication.Lifting.exists_decisionTree_bitString`
     and `Communication.discrepancy_dotProduct_sq_mul_two_pow_le`.
   - `exists_liftedTseitin_boundedCoeff_spDepth_lb`: library-original bounded-weight depth lower
     bound for full multi-clause Stabbing Planes with bounded internal coefficients `W` and leaf
     clause multipliers `M` on `O(log n)`-width IP-lifted expander Tseitin CNFs
     (`n - 1 ≤ m ≤ 120 * n`, `b = Θ(log n)`, `φ.length = poly(n)`), yielding `T.depth = Ω(n)`
     whenever `W = poly(n)` and `M = 2 ^ o(n / log n)`. This does not formalize
     [BeameEtAl2018StabbingPlanes] ITCS 2018 §5.2 Theorem 21 (which proves an unrestricted SP rank
     lower bound without `W`/`M` bounds on constant-width `Tseitin ∘ VER^n`).

## Scope and Open Problems

Unrestricted-depth, unrestricted-coefficient Stabbing Planes **size** lower bounds remain a major
open problem in proof complexity, and the full Carathéodory `O(T.depth + log n)` / `O(T.size * n)`
real-protocol extraction (ITCS 2018 Lemma 17) and unrestricted-shared-support monotone
interpolation (ITCS 2018 Corollary 23) also remain open here. All lower bounds proved here apply to:
- clause-count binary-search `RealProtocol` extraction (unrestricted internal coefficients and leaf
  multipliers, with `|φ|` binary-search overhead and, for monotone interpolation, the `hunit`
  single-shared-variable restriction on `ΓA`), and
- `StabbingPlanes.Tree` depth under explicit internal-coefficient (`W`) and leaf-multiplier (`M`)
  bounds.

## Main definitions

* `Cslib.Logic.PL.StabbingPlanes.SearchCNF`: the CNF falsified-clause search relation over `X ⊕ Y`.
* `Cslib.Logic.PL.StabbingPlanes.RealProtocol`, `RealProtocol.run`, `RealProtocol.depth`,
  `RealProtocol.leafCount`, `RealProtocol.Solves`: strictly local real communication protocols.
* `Cslib.Logic.PL.StabbingPlanes.Tree.maxClauseSupport`: maximum number of strictly positive
  clause multipliers across all leaves of a Stabbing Planes tree.
* `Cslib.Logic.PL.StabbingPlanes.liftClause`, `Cslib.Logic.PL.StabbingPlanes.liftCNF`:
  inner-product gadget lifting of clauses and CNFs.

## Main results

* `Cslib.Logic.PL.StabbingPlanes.Tree.maxClauseSupport_le_length`,
  `Cslib.Logic.PL.StabbingPlanes.exists_realProtocol_of_tree_support`,
  `Cslib.Logic.PL.StabbingPlanes.exists_realProtocol_of_tree`,
  `Cslib.Logic.PL.StabbingPlanes.exists_realProtocol_exceedsAt_of_stabbingPlanes`
* `Cslib.Logic.PL.StabbingPlanes.exists_protocol_of_tree`,
  `Cslib.Logic.PL.StabbingPlanes.ecomplexity_searchCNF_le`
* `Cslib.Logic.PL.StabbingPlanes.minBalancedCut_le_decisionTree_depth_tseitin`
* `Cslib.Logic.PL.StabbingPlanes.mem_liftCNF`,
  `Cslib.Logic.PL.StabbingPlanes.length_mem_liftCNF_le`,
  `Cslib.Logic.PL.StabbingPlanes.eval_liftCNF_eq_true_iff`
* `Cslib.Logic.PL.StabbingPlanes.boundedCoeff_spDepth_lowerBound_of_decisionTree_search`
* `Cslib.Logic.PL.StabbingPlanes.exists_liftedTseitin_boundedCoeff_spDepth_lb`

## References

* [P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova, D. Pankratov, T. Pitassi, R. Robere,
  *Stabbing Planes*, ITCS 2018, LIPIcs vol. 94, pp. 10:1–10:20][BeameEtAl2018StabbingPlanes].
* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001].
-/

public section

open Finset Cslib.Communication

namespace Cslib.Logic.PL.StabbingPlanes

noncomputable section

/-! ### Part 1: `SearchCNF` and local real communication protocols (`RealProtocol`) -/

/-- The canonical two-party CNF falsified-clause search relation on a variable bipartition
`X ⊕ Y`: given Alice's assignment `x : X → Bool` and Bob's assignment `y : Y → Bool`, output a
clause `c ∈ φ` falsified by `Sum.elim x y`. -/
@[expose] def SearchCNF {X Y : Type*} (φ : CNF (X ⊕ Y))
    (x : X → Bool) (y : Y → Bool) (c : Clause (X ⊕ Y)) : Prop :=
  c ∈ φ ∧ c.eval (Sum.elim x y) = false

/-- A deterministic two-party **real communication protocol** ([Krajicek1998];
[BeameEtAl2018StabbingPlanes], ITCS 2018 §5.1 Def. 15 p. 10:13; arXiv:1710.03219 §6): at each
internal node, Alice privately computes `alice x : ℝ`, Bob privately computes `bob y : ℝ`, and the
players branch on `alice x < bob y`. -/
inductive RealProtocol (X Y Z : Type*) where
  /-- Leaf outputting `z : Z`. -/
  | output (z : Z)
  /-- Strictly local real comparison branching on `alice x < bob y`. -/
  | query (alice : X → ℝ) (bob : Y → ℝ) (ltBranch geBranch : RealProtocol X Y Z)

namespace RealProtocol

variable {X Y Z : Type*}

/-- Execute a real communication protocol on `(x, y)`. -/
@[expose] def run : RealProtocol X Y Z → X → Y → Z
  | .output z, _, _ => z
  | .query alice bob ltB geB, x, y =>
      if alice x < bob y then ltB.run x y else geB.run x y

/-- Maximum number of real comparison rounds along any root-to-leaf path. -/
@[expose] def depth : RealProtocol X Y Z → ℕ
  | .output _ => 0
  | .query _ _ ltB geB => 1 + max ltB.depth geB.depth

/-- Total number of leaves in the protocol tree. -/
@[expose] def leafCount : RealProtocol X Y Z → ℕ
  | .output _ => 1
  | .query _ _ ltB geB => ltB.leafCount + geB.leafCount

/-- A real protocol solves a relation `R` on `A × B` when its output satisfies `R x y` on every
input pair `(x, y) ∈ A × B`. -/
@[expose] def Solves (P : RealProtocol X Y Z) (R : X → Y → Z → Prop)
    (A : Set X) (B : Set Y) : Prop :=
  Communication.Solves P.run R A B

end RealProtocol

/-! ### Part 2: Local linear splitting and protocol extraction -/

private def RealProtocol.comap {X Y X' Y' Z : Type*} (fa : X' → X) (fb : Y' → Y) :
    RealProtocol X Y Z → RealProtocol X' Y' Z
  | .output z => .output z
  | .query a b l r => .query (a ∘ fa) (b ∘ fb) (l.comap fa fb) (r.comap fa fb)

private theorem RealProtocol.run_comap {X Y X' Y' Z : Type*} (fa : X' → X) (fb : Y' → Y)
    (P : RealProtocol X Y Z) (x' : X') (y' : Y') :
    (P.comap fa fb).run x' y' = P.run (fa x') (fb y') := by
  induction P with
  | output _ => rfl
  | query a b l r ihl ihr =>
    dsimp only [RealProtocol.comap, RealProtocol.run, Function.comp_apply]
    split_ifs <;> [exact ihl; exact ihr]

private theorem RealProtocol.depth_comap {X Y X' Y' Z : Type*} (fa : X' → X) (fb : Y' → Y)
    (P : RealProtocol X Y Z) : (P.comap fa fb).depth = P.depth := by
  induction P with
  | output _ => rfl
  | query _ _ _ _ ihl ihr =>
    dsimp only [RealProtocol.comap, RealProtocol.depth]
    rw [ihl, ihr]

private theorem RealProtocol.leafCount_comap {X Y X' Y' Z : Type*} (fa : X' → X) (fb : Y' → Y)
    (P : RealProtocol X Y Z) : (P.comap fa fb).leafCount = P.leafCount := by
  induction P with
  | output _ => rfl
  | query _ _ _ _ ihl ihr =>
    dsimp only [RealProtocol.comap, RealProtocol.leafCount]
    rw [ihl, ihr]

/-- Alice's local partial sum of the linear form `a` under bipartition `e : V → X ⊕ Y`. -/
private def aliceSumOn {V X Y : Type*} (e : V → X ⊕ Y) (a : V →₀ ℤ) (x : X → Bool) : ℤ :=
  a.sum fun v c => match e v with | .inl u => c * (x u).toInt | .inr _ => 0

/-- Bob's local partial sum of the linear form `a` under bipartition `e : V → X ⊕ Y`. -/
private def bobSumOn {V X Y : Type*} (e : V → X ⊕ Y) (a : V →₀ ℤ) (y : Y → Bool) : ℤ :=
  a.sum fun v c => match e v with | .inl _ => 0 | .inr w => c * (y w).toInt

/-- Decomposition of `(Ineq.mk a b).lhs (Sum.elim x y ∘ e)` into Alice's and Bob's local partial
sums. -/
private theorem lhs_comp_eq_aliceSumOn_add_bobSumOn {V X Y : Type*} (e : V → X ⊕ Y)
    (a : V →₀ ℤ) (b : ℤ) (x : X → Bool) (y : Y → Bool) :
    (Ineq.mk a b).lhs (Sum.elim x y ∘ e) = aliceSumOn e a x + bobSumOn e a y := by
  rw [Ineq.lhs_eq_finsuppSum, aliceSumOn, bobSumOn, Finsupp.sum, Finsupp.sum, Finsupp.sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases h : e v <;> simp [Function.comp_apply, h]

private theorem aliceSumOn_eq_sum {V X Y : Type*} [Fintype X] (e : V ≃ X ⊕ Y)
    (a : V →₀ ℤ) (x : X → Bool) :
    aliceSumOn e a x = ∑ u : X, a (e.symm (.inl u)) * (x u).toInt := by
  classical
  rw [aliceSumOn, Finsupp.sum]
  let inlV : X → V := fun u => e.symm (.inl u)
  have hinj : Function.Injective inlV := e.symm.injective.comp Sum.inl_injective
  set sX : Finset X := a.support.preimage inlV hinj.injOn
  have hfilt : a.support.filter (fun v => (e v).isLeft = true) = sX.image inlV := by
    ext v
    constructor
    · intro hv
      obtain ⟨hmem, hl⟩ := Finset.mem_filter.mp hv
      cases hev : e v with
      | inl u =>
        have hv_eq : inlV u = v := by dsimp only [inlV]; rw [← hev, e.symm_apply_apply]
        exact Finset.mem_image.mpr ⟨u, Finset.mem_preimage.mpr (hv_eq.symm ▸ hmem), hv_eq⟩
      | inr _ => rw [hev] at hl; cases hl
    · intro hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hu, ?_⟩
      simp [inlV]
  have hsplit : ∑ v ∈ a.support,
      (match e v with | Sum.inl u => a v * (x u).toInt | Sum.inr _ => 0) =
      ∑ v ∈ a.support.filter (fun v => (e v).isLeft = true),
      (match e v with | Sum.inl u => a v * (x u).toInt | Sum.inr _ => 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not a.support (fun v => (e v).isLeft = true)]
    have hzero : ∑ v ∈ a.support.filter (fun v => ¬ ((e v).isLeft = true)),
        (match e v with | Sum.inl u => a v * (x u).toInt | Sum.inr _ => 0) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      cases hev : e v with
      | inl _ => exfalso; exact (Finset.mem_filter.mp hv).2 (by simp [hev])
      | inr _ => rfl
    rw [hzero, add_zero]
  rw [hsplit, hfilt, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  refine (Finset.sum_subset (Finset.subset_univ sX) fun u _ hu => ?_).trans ?_
  · have hnotmem : inlV u ∉ a.support := fun hmem => hu (Finset.mem_preimage.mpr hmem)
    simp [inlV, Finsupp.notMem_support_iff.mp hnotmem]
  · refine Finset.sum_congr rfl fun u _ => ?_
    simp [inlV]

/-- Magnitude bound `|aliceSumOn e a x| ≤ |X| * (Ineq.mk a b).maxCoeff` over finite `X`. -/
private theorem abs_aliceSumOn_le {V X Y : Type*} [Fintype X] (e : V ≃ X ⊕ Y)
    (a : V →₀ ℤ) (b : ℤ) (x : X → Bool) :
    |aliceSumOn e a x| ≤ (Fintype.card X : ℤ) * ((Ineq.mk a b).maxCoeff : ℤ) := by
  rw [aliceSumOn_eq_sum e]
  calc |∑ u : X, a (e.symm (.inl u)) * (x u).toInt|
      ≤ ∑ u : X, |a (e.symm (.inl u)) * (x u).toInt| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u : X, ((Ineq.mk a b).maxCoeff : ℤ) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hcoeff : |a (e.symm (.inl u))| ≤ ((Ineq.mk a b).maxCoeff : ℤ) := by
          have := (Ineq.mk a b).natAbs_coeff_le_maxCoeff (e.symm (.inl u))
          simpa only [Int.natCast_natAbs] using (Int.ofNat_le.2 this)
        cases x u
        · simp
        · simpa using hcoeff
    _ = (Fintype.card X : ℤ) * ((Ineq.mk a b).maxCoeff : ℤ) := by simp

/-- If an integer linear form violates `a · σ ≥ b`, then it satisfies the complementary slab
inequality `-a · σ ≥ 1 - b`. -/
private theorem holds_neg_of_lt {V : Type*} (a : V →₀ ℤ) (b : ℤ)
    (σ : V → Bool) (hlt : (Ineq.mk a b).lhs σ < b) :
    (Ineq.mk (-a) (1 - b)).Holds σ := by
  have hneg : (Ineq.mk (-a) (1 - b)).lhs σ = (-1 : ℤ) * (Ineq.mk a b).lhs σ :=
    Ineq.lhs_of_coeff_eq_smul _ (by simp)
  rw [Ineq.Holds, hneg]
  change 1 - b ≤ (-1 : ℤ) * (Ineq.mk a b).lhs σ
  omega

private theorem holds_neg_of_aliceSumOn_lt {V X Y : Type*} (e : V → X ⊕ Y)
    (a : V →₀ ℤ) (b : ℤ) (x : X → Bool) (y : Y → Bool)
    (hlt : (aliceSumOn e a x : ℝ) < (b : ℝ) - (bobSumOn e a y : ℝ)) :
    (Ineq.mk (-a) (1 - b)).Holds (Sum.elim x y ∘ e) :=
  holds_neg_of_lt a b _ (by rw [lhs_comp_eq_aliceSumOn_add_bobSumOn]; cast_linarith)

private theorem holds_of_not_aliceSumOn_lt {V X Y : Type*} (e : V → X ⊕ Y)
    (a : V →₀ ℤ) (b : ℤ) (x : X → Bool) (y : Y → Bool)
    (hge : ¬ (aliceSumOn e a x : ℝ) < (b : ℝ) - (bobSumOn e a y : ℝ)) :
    (Ineq.mk a b).Holds (Sum.elim x y ∘ e) := by
  rw [Ineq.Holds, lhs_comp_eq_aliceSumOn_add_bobSumOn]
  change b ≤ _
  cast_linarith

private def clauseSlice (n lo len : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => lo ≤ i.val ∧ i.val < lo + len

/-- Partial weighted sum `∑_{lo ≤ i < lo + len} cert.clauseMul i • φ[i].toIneq` over a contiguous
slice of clauses in a Stabbing Planes leaf certificate. -/
private def clauseSliceSum {V : Type*} [DecidableEq V] {φ : CNF V} {ctx : List (Ineq V)}
    (cert : FarkasCert V φ ctx) (lo len : ℕ) : Ineq V :=
  ∑ i ∈ clauseSlice φ.length lo len, cert.clauseMul i • φ[i].toIneq

/-- A length-`1` clause slice sum equals the single weighted clause inequality at `lo`. -/
private theorem clauseSliceSum_singleton {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} (cert : FarkasCert V φ ctx) {lo : ℕ} (hlo : lo < φ.length) :
    clauseSliceSum cert lo 1 = cert.clauseMul ⟨lo, hlo⟩ • φ[lo].toIneq := by
  have hs : clauseSlice φ.length lo 1 = {⟨lo, hlo⟩} := by
    ext i; simp only [clauseSlice, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [clauseSliceSum, hs, Finset.sum_singleton]
  rfl

/-- Splitting a clause slice sum into two adjacent sub-slices. -/
private theorem clauseSliceSum_split {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} (cert : FarkasCert V φ ctx) (lo len₁ len₂ : ℕ) :
    clauseSliceSum cert lo (len₁ + len₂) =
      clauseSliceSum cert lo len₁ + clauseSliceSum cert (lo + len₁) len₂ := by
  have hu : clauseSlice φ.length lo (len₁ + len₂) =
      clauseSlice φ.length lo len₁ ∪ clauseSlice φ.length (lo + len₁) len₂ := by
    ext i; simp only [clauseSlice, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]; omega
  have hd : Disjoint (clauseSlice φ.length lo len₁) (clauseSlice φ.length (lo + len₁) len₂) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [clauseSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    omega
  rw [clauseSliceSum, hu, Finset.sum_union hd, ← clauseSliceSum, ← clauseSliceSum]

/-- Violating a length-`1` clause slice sum certifies that `φ[lo]` is falsified by `σ`. -/
private theorem eval_false_of_not_holds_clauseSliceSum_one {V : Type*} [DecidableEq V]
    {φ : CNF V} {ctx : List (Ineq V)} (cert : FarkasCert V φ ctx) {lo : ℕ} (hlo : lo < φ.length)
    {σ : V → Bool} (hnot : ¬ (clauseSliceSum cert lo 1).Holds σ) :
    φ[lo].eval σ = false := by
  rw [clauseSliceSum_singleton cert hlo] at hnot
  by_contra hne
  have htrue : φ[lo].eval σ = true := Bool.eq_true_of_not_eq_false hne
  exact hnot (((Clause.holds_toIneq_iff σ φ[lo]).2 htrue).nsmul _)

/-- Every variable coefficient of a clause inequality `c.toIneq` has absolute value at most `1`. -/
private theorem natAbs_coeff_toIneq_le_one {V : Type*} [DecidableEq V] (c : Clause V) (v : V) :
    (c.toIneq.coeff v).natAbs ≤ 1 := by
  have hc : c.toIneq.coeff v = ∑ l ∈ c.toFinset, l.toIneq.coeff v := by
    simp [Clause.toIneq, Ineq.coeff_sum]
  have hsum : ∑ l ∈ c.toFinset, l.toIneq.coeff v =
      ∑ l ∈ ({(v, true), (v, false)} : Finset (Literal V)),
        if l ∈ c.toFinset then l.toIneq.coeff v else 0 := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_subset (fun l hl => (Finset.mem_filter.1 hl).2) fun l hl hnot => ?_).symm
    rcases l with ⟨u, b⟩
    have hne : u ≠ v := by
      rintro rfl
      cases b <;> exact hnot (Finset.mem_filter.2 ⟨by simp, hl⟩)
    cases b <;> simp [Literal.toIneq, Ineq.nonneg, Ineq.leOne, hne]
  rw [hc, hsum, Finset.sum_pair (by simp)]
  simp only [Literal.toIneq_true, Literal.toIneq_false, Ineq.coeff_nonneg, Ineq.coeff_leOne,
    Finsupp.single_eq_same]
  split_ifs <;> decide

/-- Maximum coefficient magnitude of a clause slice sum is bounded by `φ.length * M` when
`cert.maxClauseMul ≤ M`. -/
private theorem maxCoeff_clauseSliceSum_le {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} (cert : FarkasCert V φ ctx) {M : ℕ}
    (hM : cert.maxClauseMul ≤ M) (lo len : ℕ) :
    (clauseSliceSum cert lo len).maxCoeff ≤ φ.length * M := by
  rw [Ineq.maxCoeff_le_iff]
  intro v
  rw [clauseSliceSum, Ineq.coeff_sum, FunLike.coe_sum, Finset.sum_apply]
  suffices h : |∑ i ∈ clauseSlice φ.length lo len,
      (cert.clauseMul i • φ[i].toIneq).coeff v| ≤ ((φ.length * M : ℕ) : ℤ) by
    exact Int.ofNat_le.1 (by simpa only [Int.natCast_natAbs] using h)
  calc |∑ i ∈ clauseSlice φ.length lo len, (cert.clauseMul i • φ[i].toIneq).coeff v|
      ≤ ∑ i ∈ clauseSlice φ.length lo len, |(cert.clauseMul i • φ[i].toIneq).coeff v| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ clauseSlice φ.length lo len, (M : ℤ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Ineq.coeff_nsmul, smul_apply, nsmul_eq_mul, abs_mul,
          abs_of_nonneg (Int.natCast_nonneg _)]
        have hc : |φ[i].toIneq.coeff v| ≤ 1 := by
          simpa [Int.natCast_natAbs] using Int.ofNat_le.2 (natAbs_coeff_toIneq_le_one φ[i] v)
        have hm : (cert.clauseMul i : ℤ) ≤ (M : ℤ) :=
          Int.ofNat_le.2 ((Finset.le_sup (f := cert.clauseMul) (Finset.mem_univ i)).trans hM)
        calc (cert.clauseMul i : ℤ) * |φ[i].toIneq.coeff v|
            ≤ (cert.clauseMul i : ℤ) * 1 :=
              mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg _)
          _ ≤ (M : ℤ) := by linarith
    _ = (#(clauseSlice φ.length lo len) : ℤ) * (M : ℤ) := by simp
    _ ≤ (φ.length : ℤ) * (M : ℤ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _)
        exact_mod_cast (Finset.card_le_univ (clauseSlice φ.length lo len)).trans_eq
          (Fintype.card_fin φ.length)
    _ = ((φ.length * M : ℕ) : ℤ) := by push_cast; ring

/-- One-round bounded-integer comparison protocol: Alice sends `fa x ∈ [-B, B]` in
`Nat.clog 2 (2 * B + 1)` bits and Bob replies with `1` bit testing `fa x < fb y`. -/
private def aliceSendCompareInt {X Y Z : Type*} (fa : X → ℤ) (fb : Y → ℤ) (B : ℕ)
    (hB : ∀ x, |fa x| ≤ (B : ℤ)) (ltP geP : Protocol X Y Z) : Protocol X Y Z :=
  let k : ℕ := Nat.clog 2 (2 * B + 1)
  have hpow : 2 * B + 1 ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) _
  let msg (x : X) : BitString k :=
    (BitString.equivFin k).symm ⟨(fa x + (B : ℤ)).toNat, by
      have ⟨h1, h2⟩ := abs_le.1 (hB x); omega⟩
  let dec (m : BitString k) : ℤ := ((BitString.equivFin k m : ℕ) : ℤ) - (B : ℤ)
  Protocol.aliceSend k msg fun m =>
    Protocol.bob (fun y => decide (fb y ≤ dec m)) ltP geP

/-- Execution semantics of `aliceSendCompareInt`: branches on `fa x < fb y`. -/
private theorem run_aliceSendCompareInt {X Y Z : Type*} (fa : X → ℤ) (fb : Y → ℤ) (B : ℕ)
    (hB : ∀ x, |fa x| ≤ (B : ℤ)) (ltP geP : Protocol X Y Z) (x : X) (y : Y) :
    (aliceSendCompareInt fa fb B hB ltP geP).run x y =
      if fa x < fb y then ltP.run x y else geP.run x y := by
  simp only [aliceSendCompareInt, Protocol.run_aliceSend, Protocol.run_bob, Equiv.apply_symm_apply]
  have hnn : 0 ≤ fa x + (B : ℤ) := by have := (abs_le.1 (hB x)).1; omega
  rw [Int.toNat_of_nonneg hnn, show fa x + (B : ℤ) - (B : ℤ) = fa x by ring]
  by_cases hlt : fa x < fb y
  · have hnot : ¬ (fb y ≤ fa x) := by omega
    simp [hlt, hnot]
  · have hge : fb y ≤ fa x := by omega
    simp [hlt, hge]

/-- Communication-depth upper bound for `aliceSendCompareInt`. -/
private theorem depth_aliceSendCompareInt_le {X Y Z : Type*} (fa : X → ℤ) (fb : Y → ℤ) (B : ℕ)
    (hB : ∀ x, |fa x| ≤ (B : ℤ)) (ltP geP : Protocol X Y Z) :
    (aliceSendCompareInt fa fb B hB ltP geP).depth ≤
      (Nat.clog 2 (2 * B + 1) + 1) + max ltP.depth geP.depth := by
  have h : (aliceSendCompareInt fa fb B hB ltP geP).depth ≤
      Nat.clog 2 (2 * B + 1) + (max ltP.depth geP.depth + 1) :=
    Protocol.depth_aliceSend_le fun _ => by simp
  omega

/-- Tracks simultaneous deterministic `Protocol` bit-depth simulation of a `RealProtocol`,
distinguishing 1-bit local Alice/Bob checks from bounded-integer cross-party comparisons. -/
private inductive RealProtocol.BitSimulable {X Y Z : Type*} : RealProtocol X Y Z → ℕ → Prop
  /-- Output leaf simulated in `0` bits. -/
  | output (z : Z) : BitSimulable (.output z) 0
  /-- Local 1-bit Alice check. -/
  | aliceBit {f : X → Bool} {ltB geB : RealProtocol X Y Z} {d₁ d₂ : ℕ}
      (hlt : BitSimulable ltB d₁) (hge : BitSimulable geB d₂) :
      BitSimulable (.query (fun x => if f x then (1 : ℝ) else 0) (fun _ => (1 : ℝ)) ltB geB)
        (1 + max d₁ d₂)
  /-- Local 1-bit Bob check. -/
  | bobBit {g : Y → Bool} {ltB geB : RealProtocol X Y Z} {d₁ d₂ : ℕ}
      (hlt : BitSimulable ltB d₁) (hge : BitSimulable geB d₂) :
      BitSimulable (.query (fun _ => (0 : ℝ)) (fun y => if g y then (0 : ℝ) else 1) ltB geB)
        (1 + max d₁ d₂)
  /-- Bounded-integer cross-party comparison `fa x < fb y` with `|fa x| ≤ B`. -/
  | intCompare {alice : X → ℝ} {bob : Y → ℝ} {ltB geB : RealProtocol X Y Z} {B d₁ d₂ : ℕ}
      (fa : X → ℤ) (fb : Y → ℤ)
      (ha : ∀ x, alice x = (fa x : ℝ)) (hb : ∀ y, bob y = (fb y : ℝ))
      (hB : ∀ x, |fa x| ≤ (B : ℤ))
      (hlt : BitSimulable ltB d₁) (hge : BitSimulable geB d₂) :
      BitSimulable (.query alice bob ltB geB) ((Nat.clog 2 (2 * B + 1) + 1) + max d₁ d₂)

/-- Every `RealProtocol` satisfying `P.BitSimulable d` compiles to an observationally identical
deterministic `Protocol` of depth at most `d`. -/
private theorem RealProtocol.BitSimulable.exists_protocol {X Y Z : Type*}
    {P : RealProtocol X Y Z} {d : ℕ} (h : P.BitSimulable d) :
    ∃ Q : Protocol X Y Z, (∀ x y, Q.run x y = P.run x y) ∧ Q.depth ≤ d := by
  induction h with
  | output z => exact ⟨.output z, fun _ _ => rfl, le_rfl⟩
  | @aliceBit f _ _ _ _ _ _ ihl ihr =>
    obtain ⟨Ql, hQl, hdQl⟩ := ihl
    obtain ⟨Qr, hQr, hdQr⟩ := ihr
    refine ⟨Protocol.alice f Ql Qr, fun x y => ?_, by simp only [Protocol.depth_alice]; omega⟩
    simp only [Protocol.run_alice, RealProtocol.run]
    by_cases hf : f x = true
    · simp only [hf, Bool.cond_true, ↓reduceIte, lt_self_iff_false]
      exact hQr x y
    · have hf' : f x = false := Bool.eq_false_iff.2 hf
      simp only [hf', Bool.cond_false, Bool.false_eq_true, ↓reduceIte, zero_lt_one]
      exact hQl x y
  | @bobBit g _ _ _ _ _ _ ihl ihr =>
    obtain ⟨Ql, hQl, hdQl⟩ := ihl
    obtain ⟨Qr, hQr, hdQr⟩ := ihr
    refine ⟨Protocol.bob g Ql Qr, fun x y => ?_, by simp only [Protocol.depth_bob]; omega⟩
    simp only [Protocol.run_bob, RealProtocol.run]
    by_cases hg : g y = true
    · simp only [hg, Bool.cond_true, ↓reduceIte, lt_self_iff_false]
      exact hQr x y
    · have hg' : g y = false := Bool.eq_false_iff.2 hg
      simp only [hg', Bool.cond_false, Bool.false_eq_true, ↓reduceIte, zero_lt_one]
      exact hQl x y
  | intCompare fa fb ha hb hB _ _ ihl ihr =>
    obtain ⟨Ql, hQl, hdQl⟩ := ihl
    obtain ⟨Qr, hQr, hdQr⟩ := ihr
    refine ⟨aliceSendCompareInt fa fb _ hB Ql Qr, fun x y => ?_,
      (depth_aliceSendCompareInt_le fa fb _ hB Ql Qr).trans (by omega)⟩
    simp only [run_aliceSendCompareInt, RealProtocol.run, ha, hb, Int.cast_lt]
    split_ifs <;> [exact hQl x y; exact hQr x y]

/-- Binary-search `RealProtocol` extraction over a contiguous slice `[lo, lo + len)` of leaf
Farkas clause multipliers, simultaneously tracking `RealProtocol.BitSimulable` bit depth. -/
private theorem exists_realProtocol_of_cert_slice {V X Y Z : Type*} [DecidableEq V]
    (e : V ≃ X ⊕ Y) {φ : CNF V} {L : ℕ} (hL : L ≤ φ.length) (outFn : Fin L → Z)
    {ctx : List (Ineq V)} (cert : FarkasCert V φ ctx) :
    ∀ (len lo : ℕ), 1 ≤ len → lo + len ≤ L →
      ∃ P : RealProtocol (X → Bool) (Y → Bool) Z,
        (∀ x y, ¬ (clauseSliceSum cert lo len).Holds (Sum.elim x y ∘ e) →
          ∃ idx : Fin L, P.run x y = outFn idx ∧
            φ[idx.val].eval (Sum.elim x y ∘ e) = false) ∧
        P.depth ≤ Nat.clog 2 len ∧
        P.leafCount ≤ len ∧
        (∀ [Fintype X] {M : ℕ}, cert.maxClauseMul ≤ M →
          ∃ d ≤ Nat.clog 2 len * (Nat.clog 2 (2 * Fintype.card X * φ.length * M + 1) + 1),
            P.BitSimulable d) := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro lo hlen1 hhi
    by_cases h1 : len = 1
    · subst h1
      have hloL : lo < L := by omega
      have hlo : lo < φ.length := by omega
      refine ⟨RealProtocol.output (outFn ⟨lo, hloL⟩), fun x y hnot =>
          ⟨⟨lo, hloL⟩, rfl, eval_false_of_not_holds_clauseSliceSum_one cert hlo hnot⟩,
        by simp [RealProtocol.depth], by simp [RealProtocol.leafCount],
        fun _ => ⟨0, Nat.zero_le _, .output _⟩⟩
    · have hlen2 : 2 ≤ len := by omega
      set len₁ : ℕ := len / 2
      set len₂ : ℕ := len - len / 2
      obtain ⟨Pl, hPl, hdPl, hlPl, hsimPl⟩ := ih len₁ (by omega) lo (by omega) (by omega)
      obtain ⟨Pr, hPr, hdPr, hlPr, hsimPr⟩ := ih len₂ (by omega) (lo + len₁) (by omega) (by omega)
      let I₁ : Ineq V := clauseSliceSum cert lo len₁
      have hc₁ := Nat.clog_add_one_le_of_le_div (b := 2) (by decide) (by omega)
        (show len₁ ≤ (len + 2 - 1) / 2 by omega)
      have hc₂ := Nat.clog_add_one_le_of_le_div (b := 2) (by decide) (by omega)
        (show len₂ ≤ (len + 2 - 1) / 2 by omega)
      refine ⟨RealProtocol.query (fun x => (aliceSumOn e I₁.coeff x : ℝ))
          (fun y => (I₁.bound : ℝ) - (bobSumOn e I₁.coeff y : ℝ)) Pl Pr,
        fun x y hnot => ?_, ?_, ?_, ?_⟩
      · simp only [RealProtocol.run]
        by_cases hlt : (aliceSumOn e I₁.coeff x : ℝ) <
            (I₁.bound : ℝ) - (bobSumOn e I₁.coeff y : ℝ)
        · simp only [hlt, ↓reduceIte]
          apply hPl x y
          intro hhold
          have hge : I₁.bound ≤ aliceSumOn e I₁.coeff x + bobSumOn e I₁.coeff y := by
            have := lhs_comp_eq_aliceSumOn_add_bobSumOn e I₁.coeff I₁.bound x y
            rw [Ineq.Holds] at hhold
            change I₁.bound ≤ (Ineq.mk I₁.coeff I₁.bound).lhs (Sum.elim x y ∘ e) at hhold
            linarith
          cast_linarith
        · simp only [hlt, ↓reduceIte]
          apply hPr x y
          intro hhold₂
          have hgeZ : I₁.bound ≤ aliceSumOn e I₁.coeff x + bobSumOn e I₁.coeff y := by
            have : (I₁.bound : ℝ) ≤
                ((aliceSumOn e I₁.coeff x + bobSumOn e I₁.coeff y : ℤ) : ℝ) := by
              cast_linarith
            exact Int.cast_le.1 this
          have hhold₁ : I₁.Holds (Sum.elim x y ∘ e) := by
            change I₁.bound ≤ (Ineq.mk I₁.coeff I₁.bound).lhs (Sum.elim x y ∘ e)
            rw [lhs_comp_eq_aliceSumOn_add_bobSumOn]
            exact hgeZ
          have hsplit : clauseSliceSum cert lo len = I₁ + clauseSliceSum cert (lo + len₁) len₂ := by
            rw [show len = len₁ + len₂ by omega]
            exact clauseSliceSum_split cert lo len₁ len₂
          exact hnot (hsplit ▸ hhold₁.add hhold₂)
      · simp only [RealProtocol.depth]; omega
      · simp only [RealProtocol.leafCount]; omega
      · intro _ M hM
        obtain ⟨dl, hdl, hsl⟩ := hsimPl hM
        obtain ⟨dr, hdr, hsr⟩ := hsimPr hM
        set B : ℕ := Fintype.card X * (φ.length * M)
        have h2B : 2 * B + 1 = 2 * Fintype.card X * φ.length * M + 1 := by simp only [B]; ring
        have hbound (x : X → Bool) : |aliceSumOn e I₁.coeff x| ≤ (B : ℤ) :=
          (abs_aliceSumOn_le e I₁.coeff I₁.bound x).trans (by
            exact_mod_cast Nat.mul_le_mul_left (Fintype.card X)
              (maxCoeff_clauseSliceSum_le cert hM lo len₁))
        refine ⟨(Nat.clog 2 (2 * B + 1) + 1) + max dl dr, ?_,
          .intCompare (aliceSumOn e I₁.coeff) (fun y => I₁.bound - bobSumOn e I₁.coeff y)
            (fun _ => rfl) (fun _ => by push_cast; rfl) hbound hsl hsr⟩
        set step := Nat.clog 2 (2 * Fintype.card X * φ.length * M + 1) + 1
        have hmax : max dl dr ≤ (Nat.clog 2 len - 1) * step := by
          rw [max_le_iff]
          exact ⟨hdl.trans (Nat.mul_le_mul_right step (by omega)),
            hdr.trans (Nat.mul_le_mul_right step (by omega))⟩
        calc (Nat.clog 2 (2 * B + 1) + 1) + max dl dr
            ≤ step + (Nat.clog 2 len - 1) * step := by
              rw [h2B]; exact Nat.add_le_add_left hmax step
          _ = (1 + (Nat.clog 2 len - 1)) * step := by ring
          _ = Nat.clog 2 len * step := by
              rw [show 1 + (Nat.clog 2 len - 1) = Nat.clog 2 len by omega]

private theorem exists_realProtocol_of_cert_prefix {V X Y Z : Type*} [DecidableEq V]
    (e : V ≃ X ⊕ Y) {φ : CNF V} {L : ℕ} (hL : L ≤ φ.length) (z₀ : Z) (outFn : Fin L → Z)
    {ctx : List (Ineq V)} (cert : FarkasCert V φ ctx) :
    ∃ P : RealProtocol (X → Bool) (Y → Bool) Z,
      (∀ x y, (∀ I ∈ ctx, I.Holds (Sum.elim x y ∘ e)) →
        (∀ idx : Fin φ.length, L ≤ idx.val → φ[idx].eval (Sum.elim x y ∘ e) = true) →
        ∃ idx : Fin L, P.run x y = outFn idx ∧
          φ[idx.val].eval (Sum.elim x y ∘ e) = false) ∧
      P.depth ≤ Nat.clog 2 L ∧
      P.leafCount ≤ max 1 L ∧
      (∀ [Fintype X] {M : ℕ}, cert.maxClauseMul ≤ M →
        ∃ d ≤ Nat.clog 2 L * (Nat.clog 2 (2 * Fintype.card X * φ.length * M + 1) + 1),
          P.BitSimulable d) := by
  have hLeftNot : ∀ x y, (∀ I ∈ ctx, I.Holds (Sum.elim x y ∘ e)) →
      (∀ idx : Fin φ.length, L ≤ idx.val → φ[idx].eval (Sum.elim x y ∘ e) = true) →
      ¬ (clauseSliceSum cert 0 L).Holds (Sum.elim x y ∘ e) := by
    intro x y hctx hsuf hhL
    let σ : V → Bool := Sum.elim x y ∘ e
    have hnotTot := cert.not_holds_clauseSum hctx
    have hSplitTot : (∑ idx : Fin φ.length, cert.clauseMul idx • φ[idx].toIneq) =
        clauseSliceSum cert 0 L +
          ∑ idx ∈ univ.filter (fun idx : Fin φ.length => L ≤ idx.val),
            cert.clauseMul idx • φ[idx].toIneq := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun idx : Fin φ.length => idx.val < L)]
      congr 1
      · rw [clauseSliceSum]
        congr 1
        ext idx
        simp only [clauseSlice, Finset.mem_filter, Finset.mem_univ, true_and, zero_le, zero_add]
      · congr 1
        ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    have hRightHolds : (∑ idx ∈ univ.filter (fun idx : Fin φ.length => L ≤ idx.val),
        cert.clauseMul idx • φ[idx].toIneq).Holds σ := by
      rw [Ineq.Holds, Ineq.bound_sum, Ineq.lhs_sum]
      refine Finset.sum_le_sum fun idx hidx => ?_
      have htrue := hsuf idx (Finset.mem_filter.mp hidx).2
      exact ((Clause.holds_toIneq_iff σ φ[idx]).mpr htrue).nsmul _
    exact hnotTot (hSplitTot ▸ hhL.add hRightHolds)
  rcases Nat.eq_zero_or_pos L with rfl | hpos
  · refine ⟨RealProtocol.output z₀, fun x y hctx hsuf => ?_, by simp [RealProtocol.depth],
      by simp [RealProtocol.leafCount], fun _ => ⟨0, Nat.zero_le _, .output _⟩⟩
    have hnot := hLeftNot x y hctx hsuf
    have hempty : clauseSlice φ.length 0 0 = ∅ := by
      ext i
      simp only [clauseSlice, add_zero, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      omega
    rw [clauseSliceSum, hempty, Finset.sum_empty] at hnot
    exact absurd (by simp [Ineq.Holds] : (0 : Ineq V).Holds _) hnot
  · obtain ⟨P, hP, hd, hl, hsim⟩ :=
      exists_realProtocol_of_cert_slice e hL outFn cert L 0 hpos (by omega)
    exact ⟨P, fun x y hctx hsuf => hP x y (hLeftNot x y hctx hsuf),
      hd, hl.trans (le_max_right 1 _), hsim⟩

private theorem exists_realProtocol_of_tree_prefix {V X Y Z : Type*} [DecidableEq V]
    (e : V ≃ X ⊕ Y) {φ : CNF V} {L : ℕ} (hL : L ≤ φ.length) (z₀ : Z) (outFn : Fin L → Z)
    {ctx : List (Ineq V)} (T : Tree φ ctx) :
    ∃ P : RealProtocol (X → Bool) (Y → Bool) Z,
      (∀ x y, (∀ I ∈ ctx, I.Holds (Sum.elim x y ∘ e)) →
        (∀ idx : Fin φ.length, L ≤ idx.val → φ[idx].eval (Sum.elim x y ∘ e) = true) →
        ∃ idx : Fin L, P.run x y = outFn idx ∧
          φ[idx.val].eval (Sum.elim x y ∘ e) = false) ∧
      P.depth ≤ T.depth + Nat.clog 2 L ∧
      P.leafCount ≤ T.size * max 1 L ∧
      (∀ [Fintype X] {W M : ℕ}, T.maxCoeff ≤ W → T.maxLeafMul ≤ M →
        ∃ d ≤ T.depth * (Nat.clog 2 (2 * Fintype.card X * W + 1) + 1) +
            Nat.clog 2 L * (Nat.clog 2 (2 * Fintype.card X * φ.length * M + 1) + 1),
          P.BitSimulable d) := by
  induction T with
  | leaf cert =>
    obtain ⟨P, hP, hd, hl, hsim⟩ := exists_realProtocol_of_cert_prefix e hL z₀ outFn cert
    exact ⟨P, hP, by simpa only [Tree.depth, zero_add] using hd,
      by simpa only [Tree.size, one_mul] using hl,
      fun _ hM => by
        obtain ⟨d, hds, hs⟩ := hsim hM
        exact ⟨d, by simpa only [Tree.depth, zero_mul, zero_add] using hds, hs⟩⟩
  | branch a b l r ihl ihr =>
    obtain ⟨Pl, hPl, hdPl, hlPl, hsimPl⟩ := ihl
    obtain ⟨Pr, hPr, hdPr, hlPr, hsimPr⟩ := ihr
    refine ⟨RealProtocol.query (fun x => (aliceSumOn e a x : ℝ))
        (fun y => (b : ℝ) - (bobSumOn e a y : ℝ)) Pl Pr,
      fun x y hctx hsuf => ?_, ?_, ?_, ?_⟩
    · simp only [RealProtocol.run]
      split_ifs with hlt
      · exact hPl x y
          (List.forall_mem_cons.mpr ⟨holds_neg_of_aliceSumOn_lt e a b x y hlt, hctx⟩) hsuf
      · exact hPr x y
          (List.forall_mem_cons.mpr ⟨holds_of_not_aliceSumOn_lt e a b x y hlt, hctx⟩) hsuf
    · simp only [RealProtocol.depth, Tree.depth]; omega
    · simp only [RealProtocol.leafCount, Tree.size]
      calc Pl.leafCount + Pr.leafCount
          ≤ l.size * max 1 L + r.size * max 1 L := Nat.add_le_add hlPl hlPr
        _ = (l.size + r.size) * max 1 L := by ring
        _ ≤ (1 + l.size + r.size) * max 1 L := Nat.mul_le_mul_right _ (by omega)
    · intro _ W M hW hM
      simp only [Tree.maxCoeff, max_le_iff] at hW
      simp only [Tree.maxLeafMul, max_le_iff] at hM
      obtain ⟨dl, hdl, hsl⟩ := hsimPl hW.2.1 hM.1
      obtain ⟨dr, hdr, hsr⟩ := hsimPr hW.2.2 hM.2
      let B : ℕ := Fintype.card X * W
      have hbound (x : X → Bool) : |aliceSumOn e a x| ≤ (B : ℤ) :=
        (abs_aliceSumOn_le e a b x).trans
          (by exact_mod_cast Nat.mul_le_mul_left (Fintype.card X) hW.1)
      set k : ℕ := Nat.clog 2 (2 * Fintype.card X * W + 1)
      set leafBits : ℕ :=
        Nat.clog 2 L * (Nat.clog 2 (2 * Fintype.card X * φ.length * M + 1) + 1)
      refine ⟨(Nat.clog 2 (2 * B + 1) + 1) + max dl dr, ?_,
        .intCompare (aliceSumOn e a) (fun y => b - bobSumOn e a y)
          (fun _ => rfl) (fun _ => by push_cast; rfl) hbound hsl hsr⟩
      have hmax : max dl dr ≤ max l.depth r.depth * (k + 1) + leafBits := by
        rw [max_le_iff]
        exact ⟨hdl.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_left _ _)) _),
          hdr.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_right _ _)) _)⟩
      simp only [Tree.depth]
      calc (Nat.clog 2 (2 * B + 1) + 1) + max dl dr
          ≤ (k + 1) + (max l.depth r.depth * (k + 1) + leafBits) := by
            rw [show 2 * B + 1 = 2 * Fintype.card X * W + 1 by simp only [B]; ring]
            exact Nat.add_le_add_left hmax _
        _ = (1 + max l.depth r.depth) * (k + 1) + leafBits := by ring

/-- Maximum number of strictly positive clause multipliers across all leaves of a Stabbing
Planes tree `T`. -/
@[expose] def Tree.maxClauseSupport {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} : Tree φ ctx → ℕ
  | .leaf c => (univ.filter fun i => 0 < c.clauseMul i).card
  | .branch _ _ l r => max l.maxClauseSupport r.maxClauseSupport

/-- Every leaf uses at most `φ.length` active clauses, so `T.maxClauseSupport ≤ φ.length`. -/
theorem Tree.maxClauseSupport_le_length {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} (T : Tree φ ctx) : T.maxClauseSupport ≤ φ.length := by
  induction T with
  | leaf c => exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin φ.length)
  | branch _ _ _ _ ihl ihr => exact max_le ihl ihr

/-- Restrict a leaf Farkas certificate to its strictly positive clause multipliers, preserving
all context and box terms. -/
private theorem exists_active_subformula {V : Type*} [DecidableEq V] {φ : CNF V}
    {ctx : List (Ineq V)} (c : FarkasCert V φ ctx) :
    ∃ (ψ : CNF V) (_ : FarkasCert V ψ ctx),
      ψ.length = (univ.filter fun i => 0 < c.clauseMul i).card ∧
      ∀ d ∈ ψ, d ∈ φ := by
  let S := univ.filter fun i => 0 < c.clauseMul i
  let e : Fin S.card ≃ ↥S := S.equivFin.symm
  let ψ : CNF V := List.ofFn fun i => φ[(e i).val]
  have hlen : ψ.length = S.card := List.length_ofFn
  let j : Fin ψ.length ≃ ↥S := (finCongr hlen).trans e
  have hj (i : Fin ψ.length) : ψ[i] = φ[(j i).val] := by
    simp only [ψ, j, Fin.getElem_fin, List.getElem_ofFn, Equiv.trans_apply, finCongr_apply]
    rfl
  let t (i : Fin φ.length) := c.clauseMul i • φ[i].toIneq
  have hs : (∑ i : Fin ψ.length, c.clauseMul (j i).val • ψ[i].toIneq) =
      ∑ i : Fin φ.length, c.clauseMul i • φ[i].toIneq := by
    calc
      _ = ∑ i : ↥S, t i.val := Fintype.sum_equiv j _ _ fun i => by simp only [hj, t]
      _ = ∑ i ∈ S, t i := by rw [univ_eq_attach, sum_attach S t]
      _ = ∑ i, t i := sum_subset (subset_univ S) fun i hi h => by
        simp only [t, Nat.eq_zero_of_not_pos fun hp => h (mem_filter.mpr ⟨hi, hp⟩), zero_nsmul]
  exact ⟨ψ, ⟨fun i => c.clauseMul (j i).val, c.ctxMul, c.nonnegMul, c.leOneMul,
    hs.symm ▸ c.cert_sound⟩, hlen, fun _ hd =>
      let ⟨_, h⟩ := List.mem_ofFn.1 hd
      h ▸ List.getElem_mem _⟩

/-- **Library-original support-sensitive real communication protocol extraction** (related to,
but strictly weaker than, [BeameEtAl2018StabbingPlanes] ITCS 2018 §5.1 Lemma 17 p. 10:13, which
additionally compresses dense leaf certificates to Carathéodory `(n + 1)`-support subsets): every
Stabbing Planes derivation `T : Tree φ ctx` over bipartition `X ⊕ Y` yields a strictly local
`RealProtocol` outputting a falsified clause of `φ` on every input satisfying `ctx`, with depth
at most `T.depth + Nat.clog 2 T.maxClauseSupport` and leaf count at most
`T.size * max 1 T.maxClauseSupport`. Leaves with empty clause support (unreachable under `ctx`)
contribute `0` comparison rounds and `1` leaf. -/
theorem exists_realProtocol_of_tree_support {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {φ : CNF (X ⊕ Y)} {ctx : List (Ineq (X ⊕ Y))} (T : Tree φ ctx) :
    ∃ P : RealProtocol (X → Bool) (Y → Bool) (Clause (X ⊕ Y)),
      (∀ x y, (∀ I ∈ ctx, I.Holds (Sum.elim x y)) → SearchCNF φ x y (P.run x y)) ∧
      P.depth ≤ T.depth + Nat.clog 2 T.maxClauseSupport ∧
      P.leafCount ≤ T.size * max 1 T.maxClauseSupport := by
  let e := Equiv.refl (X ⊕ Y)
  induction T with
  | leaf c =>
    obtain ⟨ψ, cert, hlen, hsub⟩ := exists_active_subformula c
    obtain ⟨P, hP, hd, hl, -⟩ := exists_realProtocol_of_cert_prefix e le_rfl
      ([] : Clause (X ⊕ Y)) (fun i => ψ[i.val]) cert
    refine ⟨P, fun x y hctx => ?_,
      by simpa only [Tree.depth, zero_add, Tree.maxClauseSupport, hlen] using hd,
      by simpa only [Tree.size, one_mul, Tree.maxClauseSupport, hlen] using hl⟩
    obtain ⟨i, hi, hf⟩ := hP x y hctx (fun i h => (not_le_of_gt i.isLt h).elim)
    exact ⟨hi ▸ hsub _ (List.getElem_mem i.isLt), hi ▸ hf⟩
  | branch a b l r ihl ihr =>
    obtain ⟨L, hL, hdL, hlL⟩ := ihl
    obtain ⟨R, hR, hdR, hlR⟩ := ihr
    refine ⟨.query (fun x => (aliceSumOn e a x : ℝ))
      (fun y => (b : ℝ) - bobSumOn e a y) L R, fun x y hctx => ?_, ?_, ?_⟩
    · simp only [RealProtocol.run]
      split_ifs with hlt
      · exact hL x y (List.forall_mem_cons.mpr ⟨holds_neg_of_aliceSumOn_lt e a b x y hlt, hctx⟩)
      · exact hR x y (List.forall_mem_cons.mpr ⟨holds_of_not_aliceSumOn_lt e a b x y hlt, hctx⟩)
    · have hcl := Nat.clog_mono_right 2 (le_max_left l.maxClauseSupport r.maxClauseSupport)
      have hcr := Nat.clog_mono_right 2 (le_max_right l.maxClauseSupport r.maxClauseSupport)
      simp only [RealProtocol.depth, Tree.depth, Tree.maxClauseSupport]
      omega
    · simp only [RealProtocol.leafCount, Tree.size, Tree.maxClauseSupport]
      have hl := hlL.trans (Nat.mul_le_mul_left l.size
        (max_le_max le_rfl (le_max_left l.maxClauseSupport r.maxClauseSupport)))
      have hr := hlR.trans (Nat.mul_le_mul_left r.size
        (max_le_max le_rfl (le_max_right l.maxClauseSupport r.maxClauseSupport)))
      have hstep := Nat.mul_le_mul_right (max 1 (max l.maxClauseSupport r.maxClauseSupport))
        (show l.size + r.size ≤ 1 + l.size + r.size by omega)
      rw [Nat.add_mul] at hstep
      omega

/-- **Library-original clause-search real communication protocol extraction** (related to, but
strictly weaker than, [BeameEtAl2018StabbingPlanes] ITCS 2018 §5.1 Lemma 17 p. 10:13 and §5.2
Corollary 23 p. 10:17; arXiv:1710.03219 §6): every Stabbing Planes refutation `T : Tree φ []` (with
general multi-clause LP-emptiness leaves) over bipartition `X ⊕ Y` yields a strictly local
`RealProtocol` solving `SearchCNF φ` of depth at most `T.depth + Nat.clog 2 φ.length` and leaf
count at most `T.size * φ.length`, with no restriction on internal coefficient magnitudes or leaf
Farkas multipliers. Because leaf search binary-searches over all `|φ|` clauses rather than a
Carathéodory `(n + 1)`-support subset, this bound is exponentially worse than Carathéodory
`O(T.depth + log n)` / `O(T.size * n)` when `|φ| = 2^{Θ(n)}`. -/
theorem exists_realProtocol_of_tree {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {φ : CNF (X ⊕ Y)} (T : Tree φ []) :
    ∃ P : RealProtocol (X → Bool) (Y → Bool) (Clause (X ⊕ Y)),
      P.Solves (SearchCNF φ) Set.univ Set.univ ∧
      P.depth ≤ T.depth + Nat.clog 2 φ.length ∧
      P.leafCount ≤ T.size * φ.length := by
  obtain ⟨c, hc, -⟩ := T.exists_falsified_clause (σ := fun _ => false) (by simp)
  have hpos : 1 ≤ φ.length := List.length_pos_of_mem hc
  have hsup : T.maxClauseSupport ≤ φ.length := T.maxClauseSupport_le_length
  obtain ⟨P, hP, hd, hl⟩ := exists_realProtocol_of_tree_support T
  exact ⟨P, fun x _ y _ => hP x y (fun _ h => nomatch h),
    hd.trans (Nat.add_le_add_left (Nat.clog_mono_right 2 hsup) _),
    hl.trans (Nat.mul_le_mul_left _ (max_le hpos hsup))⟩

/-- **Library-original bounded-weight deterministic communication protocol extraction** (not the
unrestricted real-communication result of [BeameEtAl2018StabbingPlanes] ITCS 2018 Lemma 17): every
full multi-clause Stabbing Planes refutation `T : Tree φ []` over bipartition `X ⊕ Y` with internal
coefficients bounded by `W` (`T.maxCoeff ≤ W`) and leaf clause multipliers bounded by `M`
(`T.maxLeafMul ≤ M`) yields a canonical deterministic `Cslib.Communication.Protocol` solving
`SearchCNF φ` of depth at most
`T.depth * (Nat.clog 2 (2 * Fintype.card X * W + 1) + 1) +`
`Nat.clog 2 φ.length * (Nat.clog 2 (2 * Fintype.card X * φ.length * M + 1) + 1)`.
Setting `M = W` handles uniformly `W`-bounded internal and leaf weights. -/
theorem exists_protocol_of_tree {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    {φ : CNF (X ⊕ Y)} {W M : ℕ} (T : Tree φ [])
    (hW : T.maxCoeff ≤ W) (hM : T.maxLeafMul ≤ M) :
    ∃ P : Protocol (X → Bool) (Y → Bool) (Clause (X ⊕ Y)),
      P.Solves (SearchCNF φ) Set.univ Set.univ ∧
      P.depth ≤ T.depth * (Nat.clog 2 (2 * Fintype.card X * W + 1) + 1) +
        Nat.clog 2 φ.length * (Nat.clog 2 (2 * Fintype.card X * φ.length * M + 1) + 1) := by
  obtain ⟨P, hP, -, -, hsim⟩ := exists_realProtocol_of_tree_prefix (Equiv.refl (X ⊕ Y)) le_rfl
    ([] : Clause (X ⊕ Y)) (fun idx => φ[idx.val]) T
  obtain ⟨d, hd, hs⟩ := hsim hW hM
  obtain ⟨Q, hQrun, hQd⟩ := hs.exists_protocol
  refine ⟨Q, fun x _ y _ => ?_, hQd.trans hd⟩
  obtain ⟨idx, hrun, hfalse⟩ := hP x y (fun _ h => nomatch h)
    (fun idx hge => absurd idx.isLt (not_lt_of_ge hge))
  rw [hQrun x y, hrun]
  exact ⟨List.getElem_mem idx.isLt, hfalse⟩

/-- Deterministic communication-complexity upper bound from bounded-weight Stabbing Planes depth. -/
theorem ecomplexity_searchCNF_le {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    {φ : CNF (X ⊕ Y)} {W M : ℕ} (T : Tree φ [])
    (hW : T.maxCoeff ≤ W) (hM : T.maxLeafMul ≤ M) :
    Protocol.ecomplexity (SearchCNF φ) Set.univ Set.univ ≤
      (T.depth * (Nat.clog 2 (2 * Fintype.card X * W + 1) + 1) +
        Nat.clog 2 φ.length * (Nat.clog 2 (2 * Fintype.card X * φ.length * M + 1) + 1) : ℕ) := by
  obtain ⟨P, hP, hd⟩ := exists_protocol_of_tree T hW hM
  exact (Protocol.ecomplexity_le_depth hP).trans (Nat.cast_le.2 hd)

private def spSplitEquiv (m : ℕ) (Y Z : Type*) :
    (Fin m ⊕ (Y ⊕ Z)) ≃ (Y ⊕ (Fin m ⊕ Z)) where
  toFun
    | .inl i => .inr (.inl i)
    | .inr (.inl y) => .inl y
    | .inr (.inr z) => .inr (.inr z)
  invFun
    | .inl y => .inr (.inl y)
    | .inr (.inl i) => .inl i
    | .inr (.inr z) => .inr (.inr z)
  left_inv := fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl
  right_inv := fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl

private theorem sp_exceedsAt_of_unit_clause {m : ℕ} {Y : Type*} [DecidableEq Y]
    {c : Clause (Fin m ⊕ Y)}
    (hpos : ∀ i : Fin m, 0 ≤ c.toIneq.coeff (.inl i))
    (hunit : ∀ i₁ i₂ : Fin m,
      c.toIneq.coeff (.inl i₁) ≠ 0 → c.toIneq.coeff (.inl i₂) ≠ 0 → i₁ = i₂)
    {u v : Fin m → Bool} {q : Y → Bool}
    (hu : c.eval (Sum.elim u q) = true) (hv : c.eval (Sum.elim v q) = false) :
    ∃ i₀ : Fin m, c.toIneq.coeff (.inl i₀) ≠ 0 ∧ ExceedsAt u v i₀ := by
  have hHoldU : c.toIneq.Holds (Sum.elim u q) := (Clause.holds_toIneq_iff _ c).mpr hu
  have hNotV : ¬ c.toIneq.Holds (Sum.elim v q) := by
    intro hh
    have htrue := (Clause.holds_toIneq_iff _ c).mp hh
    rw [hv] at htrue
    exact Bool.noConfusion htrue
  have hex : ∃ i₀ : Fin m, c.toIneq.coeff (.inl i₀) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have heq : c.toIneq.lhs (Sum.elim u q) = c.toIneq.lhs (Sum.elim v q) := by
      rw [Ineq.lhs_eq_finsuppSum, Ineq.lhs_eq_finsuppSum, Finsupp.sum, Finsupp.sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      cases w with
      | inl i =>
        have hi0 : c.toIneq.coeff (.inl i) = 0 := hnone i
        rw [hi0, zero_mul, zero_mul]
      | inr _ => rfl
    exact hNotV (by rw [Ineq.Holds, ← heq]; exact hHoldU)
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos₀ : 0 < c.toIneq.coeff (.inl i₀) := lt_of_le_of_ne (hpos i₀) (Ne.symm hi₀)
  have hdiff : c.toIneq.lhs (Sum.elim u q) - c.toIneq.lhs (Sum.elim v q) =
      c.toIneq.coeff (.inl i₀) * ((u i₀).toInt - (v i₀).toInt) := by
    rw [Ineq.lhs_eq_finsuppSum, Ineq.lhs_eq_finsuppSum, Finsupp.sum, Finsupp.sum,
      ← Finset.sum_sub_distrib]
    by_cases hmem : (Sum.inl i₀ : Fin m ⊕ Y) ∈ c.toIneq.coeff.support
    · rw [Finset.sum_eq_single (.inl i₀)]
      · simp only [Sum.elim_inl]; ring
      · intro w _ hw
        cases w with
        | inl j =>
          have hne_j : j ≠ i₀ := fun h => hw (congrArg Sum.inl h)
          have hj0 : c.toIneq.coeff (.inl j) = 0 := by
            by_contra hcj
            exact hne_j (hunit j i₀ hcj hi₀)
          rw [hj0, zero_mul, zero_mul, sub_self]
        | inr _ => simp only [Sum.elim_inr, sub_self]
      · intro hn; exact absurd hmem hn
    · exfalso
      exact hi₀ (Finsupp.notMem_support_iff.mp hmem)
  have hgt : c.toIneq.lhs (Sum.elim v q) < c.toIneq.lhs (Sum.elim u q) := by
    rw [Ineq.Holds] at hHoldU hNotV
    omega
  refine ⟨i₀, hi₀, ?_⟩
  rw [ExceedsAt]
  cases hu0 : u i₀ <;> cases hv0 : v i₀
  · rw [hu0, hv0, Bool.toInt_false, sub_self, mul_zero] at hdiff; omega
  · rw [hu0, hv0, Bool.toInt_false, Bool.toInt_true] at hdiff
    have : c.toIneq.coeff (.inl i₀) * (0 - 1) ≤ 0 := by nlinarith
    omega
  · exact ⟨rfl, rfl⟩
  · rw [hu0, hv0, Bool.toInt_true, sub_self, mul_zero] at hdiff; omega

/-- **Library-original restricted monotone-interpolation `RealProtocol` extraction from
unrestricted `StabbingPlanes.Tree`** (related to, but strictly more restricted than,
[BeameEtAl2018StabbingPlanes] ITCS 2018 §5.2 Corollary 23 p. 10:17): for `1 ≤ m`, every
unrestricted `StabbingPlanes.Tree` refutation of a split CNF `ΓA(x, y) ∪ ΓB(x, z)` compiles to a
`RealProtocol` solving `ExceedsAt` on `Models ΓA × Models ΓB` with
`P.depth ≤ T.depth + Nat.clog 2 ΓA.length` and `P.leafCount ≤ T.size * max 1 ΓA.length`, under two
explicit restrictions beyond Corollary 23: (a) leaf search is binary search over all `|ΓA|` clauses
rather than Carathéodory `O(log n)` / `O(n)` sparsification, and (b) `hunit` requires every clause
`c ∈ ΓA` to have nonzero coefficient on at most one shared variable `x_i` (excluding e.g.
`x₀ ∨ x₁ ∨ ¬y`). -/
theorem exists_realProtocol_exceedsAt_of_stabbingPlanes {m : ℕ} (hm : 1 ≤ m)
    {Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    (ΓA : CNF (Fin m ⊕ Y)) (ΓB : CNF (Fin m ⊕ Z))
    (hpos : ∀ c ∈ ΓA, ∀ i : Fin m, 0 ≤ c.toIneq.coeff (.inl i))
    (hunit : ∀ c ∈ ΓA, ∀ i₁ i₂ : Fin m,
      c.toIneq.coeff (.inl i₁) ≠ 0 → c.toIneq.coeff (.inl i₂) ≠ 0 → i₁ = i₂)
    (T : Tree
      (CNF.relabel (Sum.map id Sum.inl) ΓA ++ CNF.relabel (Sum.map id Sum.inr) ΓB) []) :
    ∃ P : RealProtocol
        ((Fin m → Bool) × (Y → Bool)) ((Fin m → Bool) × (Z → Bool)) (Fin m),
      P.depth ≤ T.depth + Nat.clog 2 ΓA.length ∧
      P.leafCount ≤ T.size * max 1 ΓA.length ∧
      P.Solves (fun a b e => ExceedsAt a.fst b.fst e)
        (SemanticDerivation.Models ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ΓA}))
        (SemanticDerivation.Models ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ΓB})) := by
  classical
  let φ := CNF.relabel (Sum.map id Sum.inl) ΓA ++ CNF.relabel (Sum.map id Sum.inr) ΓB
  have hlenA : (CNF.relabel (Sum.map id (Sum.inl : Y → Y ⊕ Z)) ΓA).length = ΓA.length := by
    simp only [CNF.relabel, List.length_map]
  have hlenB : (CNF.relabel (Sum.map id (Sum.inr : Z → Y ⊕ Z)) ΓB).length = ΓB.length := by
    simp only [CNF.relabel, List.length_map]
  have hL : ΓA.length ≤ φ.length := by
    dsimp only [φ]; rw [List.length_append, hlenA]; omega
  let coordOfClause (c : Clause (Fin m ⊕ Y)) : Fin m :=
    if hex : ∃ i₀ : Fin m, c.toIneq.coeff (.inl i₀) ≠ 0 then hex.choose else ⟨0, hm⟩
  obtain ⟨P₀, hP₀, hd₀, hl₀, -⟩ := exists_realProtocol_of_tree_prefix (spSplitEquiv m Y Z) hL
    ⟨0, hm⟩ (fun idx => coordOfClause ΓA[idx.val]) T
  let P := P₀.comap (fun a : (Fin m → Bool) × (Y → Bool) => a.snd)
    (fun b : (Fin m → Bool) × (Z → Bool) => Sum.elim b.fst b.snd)
  refine ⟨P, (P₀.depth_comap _ _).trans_le hd₀, (P₀.leafCount_comap _ _).trans_le hl₀, ?_⟩
  intro a ha b hb
  have hσ : (Sum.elim a.snd (Sum.elim b.fst b.snd) ∘ spSplitEquiv m Y Z) =
      Sum.elim b.fst (Sum.elim a.snd b.snd) :=
    funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl
  have hsuf : ∀ idx : Fin φ.length, ΓA.length ≤ idx.val →
      φ[idx].eval (Sum.elim a.snd (Sum.elim b.fst b.snd) ∘ spSplitEquiv m Y Z) = true := by
    intro idx hge
    have hltB : idx.val - ΓA.length < ΓB.length := by
      have hlenφ : φ.length = ΓA.length + ΓB.length := by
        dsimp only [φ]; rw [List.length_append, hlenA, hlenB]
      omega
    let cB := ΓB[idx.val - ΓA.length]
    have hget : φ[idx] = cB.relabel (Sum.map id Sum.inr) := by
      change (CNF.relabel (Sum.map id Sum.inl) ΓA ++
        CNF.relabel (Sum.map id Sum.inr) ΓB)[idx.val] = _
      rw [List.getElem_append_right (by rw [hlenA]; omega)]
      simp only [CNF.relabel, List.length_map, List.getElem_map]
      rfl
    rw [hσ, hget, Clause.eval_relabel]
    have hcomp : (Sum.elim b.fst (Sum.elim a.snd b.snd)) ∘ Sum.map id Sum.inr =
        Sum.elim b.fst b.snd := funext fun | .inl _ | .inr _ => rfl
    rw [hcomp]
    exact hb {τ | cB.eval τ = true} ⟨cB, List.getElem_mem hltB, rfl⟩
  obtain ⟨idx, hrun, hfalse⟩ := hP₀ a.snd (Sum.elim b.fst b.snd) (fun _ h => nomatch h) hsuf
  rw [P₀.run_comap, hrun]
  let c := ΓA[idx.val]
  have hc_mem : c ∈ ΓA := List.getElem_mem idx.isLt
  have hu_true : c.eval (Sum.elim a.fst a.snd) = true :=
    ha {σ | c.eval σ = true} ⟨c, hc_mem, rfl⟩
  have hgetA : φ[idx.val]'(Nat.lt_of_lt_of_le idx.isLt hL) = c.relabel (Sum.map id Sum.inl) := by
    dsimp only [φ]
    rw [List.getElem_append_left (by rw [hlenA]; exact idx.isLt)]
    simp only [CNF.relabel, List.getElem_map]
    rfl
  have hv_false : c.eval (Sum.elim b.fst a.snd) = false := by
    rw [hσ, hgetA, Clause.eval_relabel] at hfalse
    have hcomp : (Sum.elim b.fst (Sum.elim a.snd b.snd)) ∘ Sum.map id Sum.inl =
        Sum.elim b.fst a.snd := funext fun | .inl _ | .inr _ => rfl
    rwa [hcomp] at hfalse
  obtain ⟨i₀, hi₀, hex0⟩ := sp_exceedsAt_of_unit_clause (hpos c hc_mem) (hunit c hc_mem)
    hu_true hv_false
  dsimp only [coordOfClause]
  rw [dite_eq_left ⟨i₀, hi₀⟩]
  have heq_i : (⟨i₀, hi₀⟩ : ∃ i : Fin m, c.toIneq.coeff (.inl i) ≠ 0).choose = i₀ :=
    hunit c hc_mem _ i₀ (⟨i₀, hi₀⟩ : ∃ i : Fin m, c.toIneq.coeff (.inl i) ≠ 0).choose_spec hi₀
  rwa [heq_i]

/-! ### Part 3: Unconditional Tseitin decision-tree clause-search lower bound -/

private noncomputable def dtMu {V E : Type*} [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (χ : V → Bool) (c : Clause E) : ℕ :=
  sInf {k | ∃ S : Finset V, #S = k ∧ Tseitin.Implies ends χ S c}

private theorem dtMu_le {V E : Type*} [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} {χ : V → Bool} {S : Finset V} {c : Clause E}
    (h : Tseitin.Implies ends χ S c) : dtMu ends χ c ≤ #S :=
  Nat.sInf_le ⟨S, rfl, h⟩

private theorem exists_card_eq_dtMu {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} {χ : V → Bool} {c : Clause E}
    (h : Tseitin.Implies ends χ univ c) :
    ∃ S : Finset V, #S = dtMu ends χ c ∧ Tseitin.Implies ends χ S c :=
  Nat.sInf_mem (s := {k | ∃ S : Finset V, #S = k ∧ Tseitin.Implies ends χ S c}) ⟨_, univ, rfl, h⟩

private theorem implies_of_cons_true_false {V E : Type*} [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} {χ : V → Bool} {S₀ S₁ : Finset V} {e : E} {path : Clause E}
    (h₀ : Tseitin.Implies ends χ S₀ ((e, true) :: path))
    (h₁ : Tseitin.Implies ends χ S₁ ((e, false) :: path)) :
    Tseitin.Implies ends χ (S₀ ∪ S₁) path := by
  intro σ hσ
  cases he : σ e
  · have h := h₀ σ fun v hv => hσ v (Finset.mem_union_left _ hv)
    simpa [Clause.eval, Literal.eval, he] using h
  · have h := h₁ σ fun v hv => hσ v (Finset.mem_union_right _ hv)
    simpa [Clause.eval, Literal.eval, he] using h

private theorem dt_path_mu_aux {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {ends : E → Sym2 V} {χ : V → Bool} (hn : 2 ≤ Fintype.card V) :
    ∀ (sub : DecisionTree E (Clause E)) (path : Clause E),
      (∀ z : E → Bool, path.eval z = false →
        sub.eval z ∈ CNF.tseitinFormula ends χ ∧ (sub.eval z).eval z = false) →
      Tseitin.Implies ends χ univ path ∧
      (3 * dtMu ends χ path ≤ Fintype.card V ∨
        ∃ q : Clause E, q.length ≤ path.length + sub.depth ∧
          Tseitin.Implies ends χ univ q ∧
          Fintype.card V < 3 * dtMu ends χ q ∧
          3 * dtMu ends χ q ≤ 2 * Fintype.card V) := by
  intro sub
  induction sub with
  | leaf c =>
    intro path hpath
    by_cases hex : ∃ z : E → Bool, path.eval z = false
    · obtain ⟨z₀, hz₀⟩ := hex
      have hc_mem : c ∈ CNF.tseitinFormula ends χ := (hpath z₀ hz₀).1
      obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc_mem
      have himp : Tseitin.Implies ends χ {v} path := by
        intro σ hσ
        by_contra hne
        have hfalse : path.eval σ = false := Bool.eq_false_of_not_eq_true hne
        have hc_false : c.eval σ = false := (hpath σ hfalse).2
        have hc_true : c.eval σ = true := (CNF.eval_eq_true_iff σ _).1
          ((CNF.eval_parityOnEq_eq_true_iff _ _ σ).2 (hσ v (Finset.mem_singleton_self v))) c hv
        rw [hc_false] at hc_true
        exact Bool.noConfusion hc_true
      have huniv : Tseitin.Implies ends χ univ path := himp.mono (Finset.subset_univ _)
      have hmu1 : dtMu ends χ path ≤ 1 := (dtMu_le himp).trans (by simp)
      refine ⟨huniv, ?_⟩
      by_cases h3 : 3 * dtMu ends χ path ≤ Fintype.card V
      · exact Or.inl h3
      · exact Or.inr ⟨path, by simp, huniv, by omega, by omega⟩
    · push Not at hex
      have himp : Tseitin.Implies ends χ ∅ path := fun σ _ =>
        Bool.eq_true_of_not_eq_false (hex σ)
      have huniv : Tseitin.Implies ends χ univ path := himp.mono (Finset.subset_univ _)
      have hmu0 : dtMu ends χ path = 0 := Nat.eq_zero_of_le_zero ((dtMu_le himp).trans (by simp))
      exact ⟨huniv, Or.inl (by omega)⟩
  | node e t₀ t₁ ih₀ ih₁ =>
    intro path hpath
    have h0 : ∀ z : E → Bool, Clause.eval z ((e, true) :: path) = false →
        t₀.eval z ∈ CNF.tseitinFormula ends χ ∧ (t₀.eval z).eval z = false := by
      intro z hz
      have hze : z e = false ∧ path.eval z = false := by
        simp only [Clause.eval, List.any_cons, Bool.or_eq_false_iff, Literal.eval] at hz
        cases h : z e
        · exact ⟨rfl, hz.2⟩
        · simp [h] at hz
      have hsub := hpath z hze.2
      simpa [DecisionTree.eval, hze.1] using hsub
    have h1 : ∀ z : E → Bool, Clause.eval z ((e, false) :: path) = false →
        t₁.eval z ∈ CNF.tseitinFormula ends χ ∧ (t₁.eval z).eval z = false := by
      intro z hz
      have hze : z e = true ∧ path.eval z = false := by
        simp only [Clause.eval, List.any_cons, Bool.or_eq_false_iff, Literal.eval] at hz
        cases h : z e
        · simp [h] at hz
        · exact ⟨rfl, hz.2⟩
      have hsub := hpath z hze.2
      simpa [DecisionTree.eval, hze.1] using hsub
    obtain ⟨hu₀, hres₀⟩ := ih₀ ((e, true) :: path) h0
    obtain ⟨hu₁, hres₁⟩ := ih₁ ((e, false) :: path) h1
    have huniv : Tseitin.Implies ends χ univ path := by
      simpa only [Finset.union_self] using implies_of_cons_true_false hu₀ hu₁
    refine ⟨huniv, ?_⟩
    rcases hres₀ with hle₀ | ⟨q, hql, hqu, hqlo, hqhi⟩
    · rcases hres₁ with hle₁ | ⟨q, hql, hqu, hqlo, hqhi⟩
      · obtain ⟨S₀, hS₀c, hS₀i⟩ := exists_card_eq_dtMu hu₀
        obtain ⟨S₁, hS₁c, hS₁i⟩ := exists_card_eq_dtMu hu₁
        have hmu_le : dtMu ends χ path ≤ dtMu ends χ ((e, true) :: path) +
            dtMu ends χ ((e, false) :: path) := by
          calc dtMu ends χ path
              ≤ #(S₀ ∪ S₁) := dtMu_le (implies_of_cons_true_false hS₀i hS₁i)
            _ ≤ #S₀ + #S₁ := Finset.card_union_le S₀ S₁
            _ = _ := by rw [hS₀c, hS₁c]
        by_cases h3 : 3 * dtMu ends χ path ≤ Fintype.card V
        · exact Or.inl h3
        · exact Or.inr ⟨path, by simp, huniv, by omega, by omega⟩
      · refine Or.inr ⟨q, ?_, hqu, hqlo, hqhi⟩
        simp only [List.length_cons, DecisionTree.depth_node] at hql ⊢
        omega
    · refine Or.inr ⟨q, ?_, hqu, hqlo, hqhi⟩
      simp only [List.length_cons, DecisionTree.depth_node] at hql ⊢
      omega

/-- **Tseitin decision-tree clause-search lower bound**: on any connected multigraph with at least
two vertices, every `DecisionTree` solving the falsified-clause search problem of
`CNF.tseitinFormula ends χ` has depth at least `Multigraph.minBalancedCut ends`. -/
theorem minBalancedCut_le_decisionTree_depth_tseitin {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (Multigraph.toSimpleGraph ends).Connected) (hn : 2 ≤ Fintype.card V)
    (t : DecisionTree E (Clause E))
    (ht : ∀ z : E → Bool, t.eval z ∈ CNF.tseitinFormula ends χ ∧ (t.eval z).eval z = false) :
    Multigraph.minBalancedCut ends ≤ t.depth := by
  obtain ⟨hu_nil, hcase⟩ := dt_path_mu_aux hn t [] (fun z _ => ht z)
  have hmu_nil : dtMu ends χ [] = Fintype.card V := by
    obtain ⟨S, hSc, hSi⟩ := exists_card_eq_dtMu hu_nil
    have hSuniv : S = univ := by
      by_contra hne
      obtain ⟨σ, hσ⟩ := Tseitin.exists_forall_mem_parityOn_incidence_eq hG χ hne
      exact Bool.false_ne_true (hSi σ hσ)
    rw [← hSc, hSuniv, Finset.card_univ]
  rcases hcase with hbad | ⟨q, hql, hqu, hqlo, hqhi⟩
  · omega
  · obtain ⟨S, hSc, hSi⟩ := exists_card_eq_dtMu hqu
    have hmin : ∀ v ∈ S, ¬ Tseitin.Implies ends χ (S.erase v) q := by
      intro v hv hsub
      have hle : dtMu ends χ q ≤ #(S.erase v) := dtMu_le hsub
      have hcard : #(S.erase v) < #S := Finset.card_erase_lt_of_mem hv
      omega
    have hcut_le : #(Multigraph.edgeCut ends S) ≤ q.width := by
      choose! b hb using fun e (he : e ∈ Multigraph.edgeCut ends S) =>
        Tseitin.exists_mem_of_mem_edgeCut hSi hmin he
      exact Finset.card_le_card_of_injOn (fun e => (e, b e))
        (fun e he => List.mem_toFinset.2 (hb e he))
        fun _ _ _ _ heq => congrArg Prod.fst heq
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    have hbal : Multigraph.minBalancedCut ends ≤ #(Multigraph.edgeCut ends S) :=
      Multigraph.minBalancedCut_le_card_edgeCut ends hSne (by omega) (by omega)
    have hwid : q.width ≤ q.length := List.toFinset_card_le q
    simp only [List.length_nil, zero_add] at hql
    exact hbal.trans (Nat.cast_le.2 (hcut_le.trans (hwid.trans (by omega))))

/-! ### Part 4: Inner-product gadget CNF lifting (`liftCNF`) and `BitStringLifting` lower bounds -/

private def clauseVarSet {m : ℕ} (c : Clause (Fin m)) : Finset (Fin m) :=
  (c.map Prod.fst).toFinset

private def liftVars {m : ℕ} (c : Clause (Fin m)) (b : ℕ) :
    Finset ((Fin m × Fin b) ⊕ (Fin m × Fin b)) :=
  (clauseVarSet c ×ˢ (univ : Finset (Fin b))).image Sum.inl ∪
  (clauseVarSet c ×ˢ (univ : Finset (Fin b))).image Sum.inr

/-- Exact semantic inner-product lifting of a single base clause `c : Clause (Fin m)` with a
`b`-bit inner-product gadget: produces one `Clause.exclude` clause over the lifted variables of `c`
for every partial gadget assignment falsifying `c`. -/
def liftClause {m : ℕ} (c : Clause (Fin m)) (b : ℕ) :
    CNF ((Fin m × Fin b) ⊕ (Fin m × Fin b)) :=
  ((liftVars c b).powerset.filter fun A =>
      c.eval (fun i =>
        (fun j => decide (Sum.inl (i, j) ∈ A)) ⬝ᵥ
        (fun j => decide (Sum.inr (i, j) ∈ A))) = false).toList.map fun A =>
    Clause.exclude (liftVars c b) (fun v => decide (v ∈ A))

/-- Exact semantic inner-product lifting of a base CNF `ψ : CNF (Fin m)` into a CNF over
`(Fin m × Fin b) ⊕ (Fin m × Fin b)`. Every clause `d ∈ liftCNF ψ b` arises from a base clause
`c ∈ ψ`, so falsifying `d` on `(x, y)` certifies falsification of `c` on `z i = x i ⬝ᵥ y i`. -/
def liftCNF {m : ℕ} (ψ : CNF (Fin m)) (b : ℕ) :
    CNF ((Fin m × Fin b) ⊕ (Fin m × Fin b)) :=
  ψ.flatMap fun c => liftClause c b

private theorem card_liftVars_le {m : ℕ} (c : Clause (Fin m)) (b : ℕ) :
    #(liftVars c b) ≤ 2 * c.length * b := by
  have hS : #(clauseVarSet c) ≤ c.length := by
    simpa [clauseVarSet] using List.toFinset_card_le (c.map Prod.fst)
  calc #(liftVars c b)
      ≤ #((clauseVarSet c ×ˢ (univ : Finset (Fin b))).image Sum.inl) +
        #((clauseVarSet c ×ˢ (univ : Finset (Fin b))).image Sum.inr) := Finset.card_union_le _ _
    _ ≤ #(clauseVarSet c ×ˢ (univ : Finset (Fin b))) +
        #(clauseVarSet c ×ˢ (univ : Finset (Fin b))) :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (#(clauseVarSet c) * b) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; ring
    _ ≤ 2 * (c.length * b) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right b hS)
    _ = 2 * c.length * b := by ring

/-- Upper bound on the number of clauses produced by lifting a single clause `c` with a `b`-bit
inner-product gadget. -/
theorem length_liftClause_le {m : ℕ} (c : Clause (Fin m)) (b : ℕ) :
    (liftClause c b).length ≤ 2 ^ (2 * c.length * b) := by
  rw [liftClause, List.length_map, Finset.length_toList]
  calc #((liftVars c b).powerset.filter _)
      ≤ #(liftVars c b).powerset := Finset.card_filter_le _ _
    _ = 2 ^ #(liftVars c b) := Finset.card_powerset _
    _ ≤ 2 ^ (2 * c.length * b) := Nat.pow_le_pow_right (by norm_num) (card_liftVars_le c b)

/-- Clause-width bound for every clause in `liftClause c b`. -/
theorem length_mem_liftClause_le {m : ℕ} {c : Clause (Fin m)} {b : ℕ}
    {d : Clause ((Fin m × Fin b) ⊕ (Fin m × Fin b))} (hd : d ∈ liftClause c b) :
    d.length ≤ 2 * c.length * b := by
  rw [liftClause] at hd
  obtain ⟨A, -, rfl⟩ := List.mem_map.1 hd
  rw [Clause.length_exclude]
  exact card_liftVars_le c b

/-- Upper bound on the clause count of `liftCNF ψ b` when every clause of `ψ` has width `≤ w`. -/
theorem length_liftCNF_le {m w : ℕ} {ψ : CNF (Fin m)} (hw : ∀ c ∈ ψ, c.length ≤ w) (b : ℕ) :
    (liftCNF ψ b).length ≤ ψ.length * 2 ^ (2 * w * b) := by
  rw [liftCNF, List.length_flatMap]
  have hle : ∀ c ∈ ψ, (liftClause c b).length ≤ 2 ^ (2 * w * b) := fun c hc =>
    (length_liftClause_le c b).trans
      (Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 (hw c hc))))
  induction ψ with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hle c (List.mem_cons_self ..)
    have h2 := ih (fun d hd => hw d (List.mem_cons_of_mem c hd))
      (fun d hd => hle d (List.mem_cons_of_mem c hd))
    calc (liftClause c b).length + (rest.map fun c => (liftClause c b).length).sum
        ≤ 2 ^ (2 * w * b) + rest.length * 2 ^ (2 * w * b) := Nat.add_le_add h1 h2
      _ = (rest.length + 1) * 2 ^ (2 * w * b) := by ring

private theorem clause_eval_congr_on_vars {m : ℕ} (c : Clause (Fin m)) (z₁ z₂ : Fin m → Bool)
    (heq : ∀ i ∈ clauseVarSet c, z₁ i = z₂ i) :
    c.eval z₁ = c.eval z₂ := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨⟨i, s⟩, hl, hsat⟩
    refine ⟨⟨i, s⟩, hl, ?_⟩
    have hi : i ∈ clauseVarSet c :=
      List.mem_toFinset.2 (List.mem_map.2 ⟨(i, s), hl, rfl⟩)
    simpa [Literal.eval, heq i hi] using hsat
  · rintro ⟨⟨i, s⟩, hl, hsat⟩
    refine ⟨⟨i, s⟩, hl, ?_⟩
    have hi : i ∈ clauseVarSet c :=
      List.mem_toFinset.2 (List.mem_map.2 ⟨(i, s), hl, rfl⟩)
    simpa [Literal.eval, heq i hi] using hsat

/-- Membership specification of `liftCNF`: a clause belongs to `liftCNF ψ b` iff it belongs to
`liftClause c b` for some base clause `c ∈ ψ`. -/
theorem mem_liftCNF {m b : ℕ} {ψ : CNF (Fin m)}
    {d : Clause ((Fin m × Fin b) ⊕ (Fin m × Fin b))} :
    d ∈ liftCNF ψ b ↔ ∃ c ∈ ψ, d ∈ liftClause c b := by
  simp [liftCNF]

/-- Clause-width bound for `liftCNF`: if every clause of `ψ` has length at most `w`, then every
clause of `liftCNF ψ b` has length at most `2 * w * b`. -/
theorem length_mem_liftCNF_le {m w b : ℕ} {ψ : CNF (Fin m)}
    (hw : ∀ c ∈ ψ, c.length ≤ w)
    {d : Clause ((Fin m × Fin b) ⊕ (Fin m × Fin b))} (hd : d ∈ liftCNF ψ b) :
    d.length ≤ 2 * w * b := by
  obtain ⟨c, hc, hd_in⟩ := mem_liftCNF.1 hd
  exact (length_mem_liftClause_le hd_in).trans
    (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 (hw c hc)))

private theorem clause_eval_dotProduct_congr {m b : ℕ} (c : Clause (Fin m))
    (A : Finset ((Fin m × Fin b) ⊕ (Fin m × Fin b))) (x y : Fin m → BitString b)
    (h : ∀ v ∈ liftVars c b,
      decide (v ∈ A) = Sum.elim (Function.uncurry x) (Function.uncurry y) v) :
    c.eval (fun i =>
      (fun j => decide (Sum.inl (i, j) ∈ A)) ⬝ᵥ
      (fun j => decide (Sum.inr (i, j) ∈ A))) =
      c.eval (fun i => x i ⬝ᵥ y i) := by
  refine clause_eval_congr_on_vars c _ _ fun i hi => ?_
  congr 1
  · funext j
    exact h _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, mem_univ j⟩, rfl⟩))
  · funext j
    exact h _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, mem_univ j⟩, rfl⟩))

/-- Semantic soundness of `liftClause`: `(liftClause c b).eval (Sum.elim x y) = true` iff
`c.eval (fun i => x i ⬝ᵥ y i) = true`. -/
theorem eval_liftClause_eq_true_iff {m b : ℕ} (c : Clause (Fin m))
    (x y : Fin m → BitString b) :
    (liftClause c b).eval (Sum.elim (Function.uncurry x) (Function.uncurry y)) = true ↔
      c.eval (fun i => x i ⬝ᵥ y i) = true := by
  set σ : (Fin m × Fin b) ⊕ (Fin m × Fin b) → Bool :=
    Sum.elim (Function.uncurry x) (Function.uncurry y)
  simp only [liftClause, CNF.eval_map_eq_true_iff, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_powerset, Clause.eval_exclude_eq_true_iff, and_imp]
  constructor
  · intro h
    by_contra hne
    have hfalse : c.eval (fun i => x i ⬝ᵥ y i) = false := Bool.eq_false_of_not_eq_true hne
    let A : Finset ((Fin m × Fin b) ⊕ (Fin m × Fin b)) :=
      (liftVars c b).filter fun v => σ v = true
    have hA_sub : A ⊆ liftVars c b := Finset.filter_subset _ _
    have hA_eq : ∀ v ∈ liftVars c b, decide (v ∈ A) = σ v := fun v hv => by
      cases hσv : σ v <;> simp [A, hv, hσv]
    have hA_false : c.eval (fun i =>
        (fun j => decide (Sum.inl (i, j) ∈ A)) ⬝ᵥ
        (fun j => decide (Sum.inr (i, j) ∈ A))) = false :=
      (clause_eval_dotProduct_congr c A x y hA_eq).trans hfalse
    obtain ⟨v, hv, hdiff⟩ := h A hA_sub hA_false
    exact hdiff (hA_eq v hv).symm
  · intro htrue A _ hA_false
    by_contra h
    push Not at h
    have heq_eval := clause_eval_dotProduct_congr c A x y fun v hv => (h v hv).symm
    rw [heq_eval, htrue] at hA_false
    exact Bool.noConfusion hA_false

/-- Semantic specification of `liftCNF`: `(liftCNF ψ b).eval (Sum.elim x y) = true` iff
`ψ.eval (fun i => x i ⬝ᵥ y i) = true`. -/
theorem eval_liftCNF_eq_true_iff {m b : ℕ} (ψ : CNF (Fin m))
    (x y : Fin m → BitString b) :
    (liftCNF ψ b).eval (Sum.elim (Function.uncurry x) (Function.uncurry y)) = true ↔
      ψ.eval (fun i => x i ⬝ᵥ y i) = true := by
  simp only [CNF.eval_eq_true_iff, mem_liftCNF]
  constructor
  · intro h c hc
    rw [← eval_liftClause_eq_true_iff c x y, CNF.eval_eq_true_iff]
    exact fun d hd => h d ⟨c, hc, hd⟩
  · rintro h d ⟨c, hc, hd⟩
    exact (CNF.eval_eq_true_iff _ _).1 ((eval_liftClause_eq_true_iff c x y).2 (h c hc)) d hd

/-- Inner-product gadget lifting preserves unsatisfiability of a base CNF. -/
theorem not_satisfiable_liftCNF {m b : ℕ} {ψ : CNF (Fin m)} (hunsat : ¬ ψ.Satisfiable) :
    ¬ (liftCNF ψ b).Satisfiable := by
  rintro ⟨σ, hσ⟩
  let x : Fin m → BitString b := fun i j => σ (Sum.inl (i, j))
  let y : Fin m → BitString b := fun i j => σ (Sum.inr (i, j))
  have hσeq : Sum.elim (Function.uncurry x) (Function.uncurry y) = σ := by
    funext v; rcases v with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
  exact hunsat ⟨fun i => x i ⬝ᵥ y i, (eval_liftCNF_eq_true_iff ψ x y).1 (hσeq ▸ hσ)⟩

/-- **Inner-product gadget lifting lower bound on deterministic protocol depth**: if every
`DecisionTree` solving the clause-search problem of `ψ : CNF (Fin m)` (`2 ≤ m`) has depth at least
`q`, then for `b := 2048 * Nat.clog 2 m`, every deterministic `Protocol` `P` solving
`SearchCNF (liftCNF ψ b)` satisfies `q * b ≤ 768 * P.depth`. -/
theorem mul_le_protocol_depth_liftCNF_of_decisionTree_search {m q : ℕ} (hm : 2 ≤ m)
    {ψ : CNF (Fin m)}
    (hquery : ∀ t : DecisionTree (Fin m) (Clause (Fin m)),
      (∀ z : Fin m → Bool, t.eval z ∈ ψ ∧ (t.eval z).eval z = false) → q ≤ t.depth)
    (P : Protocol (Fin m × Fin (2048 * Nat.clog 2 m) → Bool)
      (Fin m × Fin (2048 * Nat.clog 2 m) → Bool)
      (Clause ((Fin m × Fin (2048 * Nat.clog 2 m)) ⊕ (Fin m × Fin (2048 * Nat.clog 2 m)))))
    (hP : P.Solves (SearchCNF (liftCNF ψ (2048 * Nat.clog 2 m))) Set.univ Set.univ) :
    let b := 2048 * Nat.clog 2 m
    q * b ≤ 768 * P.depth := by
  intro b
  let parentOf (d : Clause ((Fin m × Fin b) ⊕ (Fin m × Fin b))) : Clause (Fin m) :=
    if h : ∃ c ∈ ψ, d ∈ liftClause c b then Classical.choose h else []
  let P' : Protocol (Fin m → BitString b) (Fin m → BitString b) (Clause (Fin m)) :=
    (P.comap Function.uncurry Function.uncurry).map parentOf
  have hP'_solves : ∀ x y : Fin m → BitString b,
      P'.run x y ∈ ψ ∧ (P'.run x y).eval (fun i => x i ⬝ᵥ y i) = false := by
    intro x y
    obtain ⟨hd_mem, hd_false⟩ := hP (Function.uncurry x) trivial (Function.uncurry y) trivial
    have hex : ∃ c ∈ ψ, P.run (Function.uncurry x) (Function.uncurry y) ∈ liftClause c b :=
      mem_liftCNF.1 hd_mem
    have hpar : P'.run x y = Classical.choose hex := by
      simp only [P', Protocol.run_map, Protocol.run_comap, parentOf, hex, ↓reduceDIte]
    rw [hpar]
    obtain ⟨hc_mem, hd_in_c⟩ := Classical.choose_spec hex
    refine ⟨hc_mem, ?_⟩
    by_contra hne
    have htrue : (Classical.choose hex).eval (fun i => x i ⬝ᵥ y i) = true :=
      Bool.eq_true_of_not_eq_false hne
    have hlc := (eval_liftClause_eq_true_iff (Classical.choose hex) x y).2 htrue
    have hd_true := (CNF.eval_eq_true_iff _ _).1 hlc _ hd_in_c
    rw [hd_false] at hd_true
    exact Bool.noConfusion hd_true
  have hb_pow : m ^ (2048 * 1 ^ 2) ≤ 2 ^ b := by
    have h1 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
    have hgen : ∀ e : ℕ, m ^ (e * 1 ^ 2) ≤ 2 ^ (e * Nat.clog 2 m) := fun e => by
      rw [one_pow, mul_one, mul_comm e, pow_mul]
      exact Nat.pow_le_pow_left h1 e
    exact hgen 2048
  have hdisc : discrepancy (Cslib.Probability.PMF.uniformOfFintype (BitString b × BitString b))
      (fun x y : BitString b => x ⬝ᵥ y) ≤ ((2 : ℝ) ^ b) ^ (-(1 / 2 : ℝ)) := by
    have hsq : discrepancy (Cslib.Probability.PMF.uniformOfFintype (BitString b × BitString b))
        (fun x y : BitString b => x ⬝ᵥ y) ^ 2 ≤ ((2 : ℝ) ^ b)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      exact discrepancy_dotProduct_sq_mul_two_pow_le b
    calc _ ≤ Real.sqrt ((2 : ℝ) ^ b)⁻¹ := Real.le_sqrt_of_sq_le hsq
      _ = ((2 : ℝ) ^ b) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  obtain ⟨dt, hdt_solves, hdt_cost⟩ :=
    Lifting.exists_decisionTree_bitString (k := 1) (η := 1 / 2)
      le_rfl (by norm_num) hm hb_pow (fun x y => x ⬝ᵥ y) hdisc
      (fun z c => c ∈ ψ ∧ c.eval z = false) P' hP'_solves
  have hq_le : q ≤ dt.depth := hquery dt hdt_solves
  have hP'_depth : P'.depth = P.depth := by
    simp only [P', Protocol.depth_map, Protocol.depth_comap]
  calc q * b
      ≤ dt.depth * b := Nat.mul_le_mul_right b hq_le
    _ ≤ 768 * 1 * P'.depth := hdt_cost
    _ = 768 * P.depth := by rw [hP'_depth, mul_one]

/-- **Inner-product gadget lifting lower bound on `Protocol.ecomplexity`**: if every `DecisionTree`
solving the clause-search problem of `ψ : CNF (Fin m)` (`2 ≤ m`) has depth at least `q`, then for
`b := 2048 * Nat.clog 2 m`,
`(((q * b) / 768 : ℕ) : ℕ∞) ≤ Protocol.ecomplexity (SearchCNF (liftCNF ψ b)) Set.univ Set.univ`. -/
theorem ecomplexity_liftCNF_ge_of_decisionTree_search {m q : ℕ} (hm : 2 ≤ m)
    {ψ : CNF (Fin m)}
    (hquery : ∀ t : DecisionTree (Fin m) (Clause (Fin m)),
      (∀ z : Fin m → Bool, t.eval z ∈ ψ ∧ (t.eval z).eval z = false) → q ≤ t.depth) :
    let b := 2048 * Nat.clog 2 m
    (((q * b) / 768 : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity (SearchCNF (liftCNF ψ b)) Set.univ Set.univ := by
  intro b
  rw [Protocol.le_ecomplexity_iff]
  intro P hP
  exact Nat.cast_le.2
    (Nat.div_le_of_le_mul (mul_le_protocol_depth_liftCNF_of_decisionTree_search hm hquery P hP))

/-- **Generic lifted depth lower bound for bounded-weight Stabbing Planes** (via
`Communication.Lifting.exists_decisionTree_bitString`): if every `DecisionTree` solving the
clause-search problem of `ψ : CNF (Fin m)` (`2 ≤ m`) has depth at least `q`, then setting
`b := 2048 * Nat.clog 2 m`, every full multi-clause `StabbingPlanes.Tree` refutation `T` of
`liftCNF ψ b` with internal coefficients `T.maxCoeff ≤ W` and leaf clause multipliers
`T.maxLeafMul ≤ M` satisfies
`q * b ≤ 768 * (T.depth * (Nat.clog 2 (2 * (m * b) * W + 1) + 1) +`
`Nat.clog 2 φ.length * (Nat.clog 2 (2 * (m * b) * φ.length * M + 1) + 1))` where
`φ := liftCNF ψ b`. -/
theorem boundedCoeff_spDepth_lowerBound_of_decisionTree_search {m q W M : ℕ} (hm : 2 ≤ m)
    {ψ : CNF (Fin m)}
    (hquery : ∀ t : DecisionTree (Fin m) (Clause (Fin m)),
      (∀ z : Fin m → Bool, t.eval z ∈ ψ ∧ (t.eval z).eval z = false) → q ≤ t.depth)
    (T : Tree (liftCNF ψ (2048 * Nat.clog 2 m)) [])
    (hW : T.maxCoeff ≤ W) (hM : T.maxLeafMul ≤ M) :
    let b := 2048 * Nat.clog 2 m
    let φ := liftCNF ψ b
    q * b ≤ 768 *
      (T.depth * (Nat.clog 2 (2 * (m * b) * W + 1) + 1) +
        Nat.clog 2 φ.length * (Nat.clog 2 (2 * (m * b) * φ.length * M + 1) + 1)) := by
  intro b φ
  obtain ⟨P, hP_solves, hP_depth⟩ := exists_protocol_of_tree T hW hM
  have hcardX : Fintype.card (Fin m × Fin b) = m * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hcardX] at hP_depth
  exact (mul_le_protocol_depth_liftCNF_of_decisionTree_search hm hquery P hP_solves).trans
    (Nat.mul_le_mul_left 768 hP_depth)

/-- **Lifted expander Tseitin CNF with linear-in-`n` deterministic communication lower bound**: for
every `n ≥ 18000`, there exist `m` (`n - 1 ≤ m ≤ 120 * n`) and an unsatisfiable CNF `φ` over
`(Fin m × Fin b) ⊕ (Fin m × Fin b)` (`b = 2048 * Nat.clog 2 m`, clause count
`≤ 2 ^ 120 * n * 2 ^ (240 * b)`, clause width `≤ 240 * b`) such that every deterministic `Protocol`
`P` solving `SearchCNF φ` satisfies `n * b ≤ 18000 * 768 * P.depth`. -/
theorem exists_liftedTseitin_protocol_depth_lb (n : ℕ) (hn : 18000 ≤ n) :
    ∃ m, n - 1 ≤ m ∧ m ≤ 120 * n ∧
      let b := 2048 * Nat.clog 2 m
      ∃ φ : CNF ((Fin m × Fin b) ⊕ (Fin m × Fin b)),
        ¬ φ.Satisfiable ∧
        φ.length ≤ 2 ^ 120 * n * 2 ^ (240 * b) ∧
        (∀ d ∈ φ, d.length ≤ 240 * b) ∧
        ∀ P : Protocol (Fin m × Fin b → Bool) (Fin m × Fin b → Bool)
            (Clause ((Fin m × Fin b) ⊕ (Fin m × Fin b))),
          P.Solves (SearchCNF φ) Set.univ Set.univ →
          n * b ≤ 18000 * 768 * P.depth := by
  obtain ⟨m, hm_le, ends, χ, hdeg, hG, he, hlen, hwid, -, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  have hm_ge : n - 1 ≤ m := by
    have hrank := Multigraph.finrank_cutSpace_add_one hG
    have hle : Module.finrank (ZMod 2) (Multigraph.cutSpace ends) ≤ m := by
      simpa [Module.finrank_fintype_fun_eq_card] using
        Submodule.finrank_le (Multigraph.cutSpace ends)
    rw [Fintype.card_fin] at hrank
    omega
  have hm2 : 2 ≤ m := by omega
  set b := 2048 * Nat.clog 2 m
  refine ⟨m, hm_ge, hm_le, liftCNF (CNF.tseitinFormula ends χ) b,
    not_satisfiable_liftCNF hunsat, ?_, ?_, fun P hP => ?_⟩
  · have h1 := length_liftCNF_le hwid b
    have h240 : 2 * 120 = 240 := by norm_num
    rw [h240] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hlen)
  · intro d hd
    simpa only [show 2 * 120 = 240 by norm_num] using length_mem_liftCNF_le hwid hd
  · have hV : 2 ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      omega
    obtain ⟨S, -, -, hS⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut ends hV
    have hlb := mul_le_protocol_depth_liftCNF_of_decisionTree_search hm2
      (q := #(Multigraph.edgeCut ends S))
      (fun dt hdt => Nat.cast_le.1
        (hS.trans_le (minBalancedCut_le_decisionTree_depth_tseitin hG hV dt hdt)))
      P hP
    have hn_le : n ≤ 18000 * #(Multigraph.edgeCut ends S) := by
      rw [← hS] at he
      exact_mod_cast he
    calc n * b
        ≤ (18000 * #(Multigraph.edgeCut ends S)) * b := Nat.mul_le_mul_right b hn_le
      _ = 18000 * (#(Multigraph.edgeCut ends S) * b) := by ring
      _ ≤ 18000 * (768 * P.depth) := Nat.mul_le_mul_left 18000 hlb
      _ = 18000 * 768 * P.depth := by ring

/-- **Library-original bounded-weight Stabbing Planes depth lower bound on IP-lifted expander
Tseitin CNFs** (does not formalize [BeameEtAl2018StabbingPlanes] ITCS 2018 §5.2 Theorem 21, which
proves an unrestricted SP rank lower bound on constant-width `Tseitin ∘ VER^n` without `W`/`M`
bounds): for every `n ≥ 18000`, there exists an unsatisfiable CNF `φ` over `2 * m * b` variables
with `n - 1 ≤ m ≤ 120 * n`, `b = 2048 * Nat.clog 2 m = Θ(log n)`, clause width
`≤ 240 * b = O(log n)`, and polynomial clause count `φ.length ≤ 2 ^ 120 * n * 2 ^ (240 * b)` such
that every full multi-clause `StabbingPlanes.Tree` refutation `T` of `φ` with internal coefficients
`T.maxCoeff ≤ W` and leaf clause multipliers `T.maxLeafMul ≤ M` satisfies
`n * b ≤ 18000 * 768 * (T.depth * (Nat.clog 2 (2 * (m * b) * W + 1) + 1) +`
`Nat.clog 2 φ.length * (Nat.clog 2 (2 * (m * b) * φ.length * M + 1) + 1))`.

Because `n - 1 ≤ m ≤ 120 * n`, we have `b = Θ(log n)` and `φ.length = poly(n)`, so the leaf
binary-search term is `O(log n * (log n + log M))`. In particular, for polynomial internal
coefficients `W = poly(n)` and polynomial leaf multipliers `M = poly(n)` (even
`M = 2 ^ o(n / log n)`), the leaf term is `o(n * b)` and `T.depth = Ω(n)`. Unrestricted-depth,
unrestricted-coefficient Stabbing Planes rank and size lower bounds remain open. -/
theorem exists_liftedTseitin_boundedCoeff_spDepth_lb (n : ℕ) (hn : 18000 ≤ n) :
    ∃ m, n - 1 ≤ m ∧ m ≤ 120 * n ∧
      let b := 2048 * Nat.clog 2 m
      ∃ φ : CNF ((Fin m × Fin b) ⊕ (Fin m × Fin b)),
        ¬ φ.Satisfiable ∧
        φ.length ≤ 2 ^ 120 * n * 2 ^ (240 * b) ∧
        (∀ d ∈ φ, d.length ≤ 240 * b) ∧
        ∀ (W M : ℕ) (T : Tree φ []), T.maxCoeff ≤ W → T.maxLeafMul ≤ M →
          n * b ≤ 18000 * 768 *
            (T.depth * (Nat.clog 2 (2 * (m * b) * W + 1) + 1) +
              Nat.clog 2 φ.length * (Nat.clog 2 (2 * (m * b) * φ.length * M + 1) + 1)) := by
  obtain ⟨m, hm_ge, hm_le, φ, hunsat, hlen, hwid, hlb⟩ :=
    exists_liftedTseitin_protocol_depth_lb n hn
  refine ⟨m, hm_ge, hm_le, φ, hunsat, hlen, hwid, fun W M T hW hM => ?_⟩
  obtain ⟨P, hP_solves, hP_depth⟩ := exists_protocol_of_tree T hW hM
  have hcardX : Fintype.card (Fin m × Fin (2048 * Nat.clog 2 m)) = m * (2048 * Nat.clog 2 m) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hcardX] at hP_depth
  exact (hlb P hP_solves).trans (Nat.mul_le_mul_left (18000 * 768) hP_depth)

end

end Cslib.Logic.PL.StabbingPlanes
