/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.Regular.BinaryStone
public import CslibFrontier.Logics.Propositional.Resolution.Regular.DecisionDAG
public import CslibFrontier.Logics.Propositional.Resolution.Regular.Pyramid
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Logics.Propositional.Resolution.Regular.Internal.LowerBound
import CslibFrontier.Tactic.NatLog

/-!
# Regular Resolution, Read-Once Decision DAGs, and Proof Complexity Separations

Use `Regular.DAG` for the proof representation, `Regular.DecisionDAG` for clause search,
`Regular.Pyramid` for the tree-like separation, and `Regular.BinaryStone` for the XOR-DAG
binary Stone CNF family and General Resolution upper bound. This module re-exports all four
and proves the exponential regular Resolution lower bound and combined Resolution hierarchy.

The development treats **Regular Resolution** as a DAG-based refutation system in which no
root-to-leaf path resolves any propositional variable more than once, proves the exact size
equivalence with **Read-Once Decision DAGs** (Read-Once Branching Programs, ROBPs) solving the
falsified-clause search problem `Search(φ)`, and establishes the strict superpolynomial
(and quantitatively exponential) proof-complexity hierarchy

`Tree-Like Resolution ⊊ Regular Resolution ⊊ General Resolution`:

* **`Tree-Like ⊊ Regular`** (originally due to [Urquhart1995]): here mechanized via the
  XOR-pebbling pyramid space-vs-tree-size argument combining Ben-Sasson–Nordström and Klawe
  ([Nordstrom2013]; [Nordstrom2015Survey]; [BussNordstrom2021]; [Klawe1985];
  `le_clauseSpace_xorPebbling_pyramid` in `PebblingSpace.lean`) with Esteban–Torán's tree-size
  lower bound ([EstebanToran2001]; [Toran2004]; `CNF.Derivation.two_pow_le_size_add_one` in
  `TreeLikeSpace.lean`), giving regular size `≤ 13 * V + 5` and tree-like lower bound
  `2 ^ ((h - 5) / 4)` on `xorPebbling (pyramid h) (.top h)`.
* **`Regular ⊊ General`** (following the stone-formula paradigm of Alekhnovich, Johannsen,
  Pitassi, and Urquhart [AlekhnovichJohannsenPitassiUrquhart2007]): here formalized using
  a concrete variant `binaryStoneCNF` on `XorDagVertex r` (`xorPreds`, `xorSink`) with binary
  stone-index variables `StoneVar` (in place of unary vertex-stone indicators
  `P_{v,j}` and "some stone on every vertex" clauses), bespoke XOR-grid-tree DAGs `xorPreds r`
  (in place of pebbling-hard graphs), `2 ^ stoneBits r ≥ 256 * (N + 2) ^ 4` stones, general
  Resolution upper bound `8 * V ^ 4`, and an original regular Resolution lower bound
  `2 ^ (2 ^ (r - 7))` (`2 ^ Θ̃(V ^ (1 / 8))`).

## Main definitions

* `Cslib.Logic.PL.DAGStep`, `Cslib.Logic.PL.CNF.ResolutionDAG`: explicit DAG-indexed Resolution
  refutations where step `i` derives an axiom clause or resolves two earlier steps `< i`.
* `Cslib.Logic.PL.CNF.ResolutionDAG.IsRegular`, `Cslib.Logic.PL.CNF.RegularRefutableInSize`:
  Regular Resolution refutations (no path from `root` to an axiom resolves any variable twice).
* `Cslib.Logic.PL.DecisionStep`, `Cslib.Logic.PL.DecisionDAG`,
  `Cslib.Logic.PL.DecisionDAG.IsReadOnce`, `Cslib.Logic.PL.DecisionDAG.FindsFalsifiedClause`:
  decision DAGs and read-once search DAGs solving `Search(φ)`.
* `Cslib.Logic.PL.XorDagVertex`, `Cslib.Logic.PL.xorPreds`, `Cslib.Logic.PL.xorSink`,
  `Cslib.Logic.PL.stoneBits`, `Cslib.Logic.PL.StoneVar`, `Cslib.Logic.PL.stoneNeq`,
  `Cslib.Logic.PL.stoneSourceClause`, `Cslib.Logic.PL.stoneInternalClause`,
  `Cslib.Logic.PL.stoneSinkClause`, `Cslib.Logic.PL.binaryStoneCNF`: the XOR-grid-tree DAG and
  its binary Stone CNF formula family.

## Main results

* `Cslib.Logic.PL.CNF.ResolutionDAG.isRegular_of_decreasing`: rank-decreasing DAGs are regular.
* `Cslib.Logic.PL.CNF.RegularRefutableInSize.refutableInSize`: `Regular ⊆ General` in size.
* `Cslib.Logic.PL.CNF.refutableInSize_iff_exists_resolutionDAG`: exact size equivalence between
  `CNF.RefutableInSize` and `ResolutionDAG`.
* `Cslib.Logic.PL.CNF.regularRefutableInSize_iff_exists_readOnce_decisionDAG`: exact size
  equivalence between Regular Resolution refutations and Read-Once Decision DAGs for `Search(φ)`.
* `Cslib.Logic.PL.CNF.Derivation.exists_regularRefutableInSize`: `Tree-Like ⊆ Regular` in size.
* `Cslib.Logic.PL.treeLike_ssubset_regular`: strict superpolynomial separation
  `Tree-Like ⊊ Regular` via XOR-pebbling formulas on pyramids (quantitative `2 ^ ((h - 5) / 4)`
  lower bound in `two_pow_le_size_add_one_xorPebbling_pyramid`).
* `Cslib.Logic.PL.mem_binaryStoneCNF_iff`, `Cslib.Logic.PL.binaryStoneCNF_length_le`,
  `Cslib.Logic.PL.length_le_of_mem_binaryStoneCNF`,
  `Cslib.Logic.PL.refutableInSize_binaryStoneCNF_of_height`,
  `Cslib.Logic.PL.refutableInSize_binaryStoneCNF_xorDag`: membership, clause-count/width bounds,
  and `8 * V ^ 4` General Resolution upper bound on `binaryStoneCNF`.
* `Cslib.Logic.PL.two_pow_le_size_decisionDAG_binaryStoneCNF`,
  `Cslib.Logic.PL.two_pow_le_regularRefutableInSize_binaryStoneCNF`: `2 ^ 2 ^ (r - 7)` Regular
  Resolution lower bound on `binaryStoneCNF`.
* `Cslib.Logic.PL.regular_ssubset_general`: strict superpolynomial separation
  `Regular ⊊ General` (quantitative `2 ^ (2 ^ (r - 7))` lower bound in
  `two_pow_le_regularRefutableInSize_binaryStoneCNF`).
* `Cslib.Logic.PL.resolution_hierarchy`: combined Resolution hierarchy summary
  `Tree-Like ⊆ Regular ⊆ General` with both strict superpolynomial separations.
-/

public section

namespace Cslib.Logic.PL

/-- **Read-once `DecisionDAG` exponential lower bound on XOR-DAG binary stone formulas**: for every
`r ≥ 10`, any read-once search `DecisionDAG` solving `Search(binaryStoneCNF ...)` on
`XorDagVertex r` has size at least `2 ^ (2 ^ (r - 7))`. -/
theorem two_pow_le_size_decisionDAG_binaryStoneCNF {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause
      (binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r))) :
    2 ^ (2 ^ (r - 7)) ≤ D.size :=
  Regular.Internal.two_pow_le_size_decisionDAG_binaryStoneCNF_aux hr10 hro hfind

/-- **Regular Resolution exponential lower bound on XOR-DAG binary stone formulas**: for every
`r ≥ 10`, any Regular Resolution refutation of `binaryStoneCNF` on `XorDagVertex r` has size at
least `2 ^ 2 ^ (r - 7)`. -/
theorem two_pow_le_regularRefutableInSize_binaryStoneCNF {r s : ℕ} (hr10 : 10 ≤ r)
    (h : (binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r)).RegularRefutableInSize
      s) :
    2 ^ (2 ^ (r - 7)) ≤ s := by
  obtain ⟨D, hro, hfind, hle⟩ :=
    (CNF.regularRefutableInSize_iff_exists_readOnce_decisionDAG _ _).1 h
  exact (two_pow_le_size_decisionDAG_binaryStoneCNF hr10 hro hfind).trans hle

/-- **`Regular ⊊ General`** (following the stone-formula paradigm of
Alekhnovich–Johannsen–Pitassi–Urquhart [AlekhnovichJohannsenPitassiUrquhart2007]): the
variant `binaryStoneCNF` on `XorDagVertex` has `8 * V ^ 4`-size General Resolution refutations
(`PolynomiallyBounded` in the number of variables `V`), while every polynomial bound on `V` is
eventually strictly violated by every Regular Resolution refutation. Unlike the source's unary
`P_{v,j}` Stone encoding on pebbling-hard graphs, this formalization uses binary stone variables
`StoneVar` on the bespoke XOR-grid-tree `xorPreds` with `2 ^ stoneBits r` stones
(`≥ 256 * (N + 2) ^ 4`) and an original regular lower bound `2 ^ (2 ^ (r - 7))`
(`2 ^ Θ̃(V ^ (1 / 8))`). -/
theorem regular_ssubset_general :
    (∀ r, (binaryStoneCNF (xorPreds (r + 1)) (xorSink (r + 1) (Nat.succ_pos r))
        (stoneBits (r + 1))).RefutableInSize
      (8 * Fintype.card (StoneVar (XorDagVertex (r + 1)) (stoneBits (r + 1))) ^ 4)) ∧
    PolynomiallyBounded (fun n => 8 * n ^ 4) ∧
    ∀ {p : ℕ → ℕ}, PolynomiallyBounded p →
      ∀ᶠ r in Filter.atTop,
        ∀ P : CNF.ResolutionDAG
            (binaryStoneCNF (xorPreds (r + 1)) (xorSink (r + 1) (Nat.succ_pos r))
              (stoneBits (r + 1))),
          P.IsRegular →
            p (Fintype.card (StoneVar (XorDagVertex (r + 1)) (stoneBits (r + 1)))) < P.size := by
  refine ⟨fun r => refutableInSize_binaryStoneCNF_xorDag (r + 1) (Nat.succ_pos r),
    by fun_prop, ?_⟩
  intro p hp
  obtain ⟨c, d, hpb⟩ := polynomiallyBounded_iff_le.1 hp
  let cLog := Nat.clog 2 (c + 1)
  have hc_le : c ≤ 2 ^ cLog := (Nat.le_succ c).trans (Nat.le_pow_clog one_lt_two (c + 1))
  have hdom : PolynomiallyBounded fun k => cLog + d * (12 * (k + 7) + 10) + 1 := by fun_prop
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hdom.eventually_lt_two_pow
  refine Filter.eventually_atTop.2 ⟨K + 9, fun r hr P hreg => ?_⟩
  have hr10 : 10 ≤ r + 1 := by omega
  let r' := r + 1
  let k := r' - 7
  have hlt := hK k (by omega)
  let N := Fintype.card (XorDagVertex r')
  let q := stoneBits r'
  let V := Fintype.card (StoneVar (XorDagVertex r') q)
  have hN_le : N ≤ 2 ^ (3 * r') := by
    have := Regular.Internal.card_xorDagVertex_le r' hr10
    omega
  have hq_le : q ≤ 12 * r' + 8 := Regular.Internal.stoneBits_le r' hr10
  have hq_pow : q ≤ 2 ^ (r' + 2) := by
    have : r' - 4 < 2 ^ (r' - 4) := Nat.lt_two_pow_self
    have : 2 ^ (r' + 2) = 64 * 2 ^ (r' - 4) := by
      rw [show r' + 2 = (r' - 4) + 6 by omega, pow_add, mul_comm]
      norm_num
    omega
  have hV_le : V ≤ 2 ^ (12 * r' + 9) := by
    rw [show V = N * q + 2 ^ q by
      simp only [V, N, q, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]]
    nat_log
  have hV1 : V + 1 ≤ 2 ^ (12 * (k + 7) + 10) := by
    rw [← show r' = k + 7 by omega]
    nat_log
  have hp_lt : p V < 2 ^ (2 ^ k) := by
    have := hpb V
    nat_log
  exact hp_lt.trans_le (two_pow_le_regularRefutableInSize_binaryStoneCNF hr10 ⟨P, hreg, le_rfl⟩)

open Cslib.Pebbling CNF.PebblingSpace in
/-- **The strict Resolution proof complexity hierarchy**:
`Tree-Like ⊆ Regular ⊆ General`, with strict superpolynomial separations `Tree-Like ⊊ Regular`
(originally [Urquhart1995], proved here on `xorPebbling (pyramid h) (.top h)` via
[Nordstrom2013], [Klawe1985], [EstebanToran2001], [Toran2004]) and `Regular ⊊ General`
(adapted from [AlekhnovichJohannsenPitassiUrquhart2007] via the `binaryStoneCNF` variant
on `xorPreds` with binary `StoneVar` variables and `2 ^ (2 ^ (r - 7))` lower bound). -/
theorem resolution_hierarchy :
    (∀ {V : Type*} [DecidableEq V] {φ : CNF V} (d : φ.Derivation []),
      φ.RegularRefutableInSize d.size) ∧
    ((∀ h, (xorPebbling (pyramid h) (PyramidVertex.top h)).RegularRefutableInSize
        (13 * Fintype.card (PyramidVertex h × Bool) + 5)) ∧
      PolynomiallyBounded (fun n => 13 * n + 5) ∧
      ∀ {p : ℕ → ℕ}, PolynomiallyBounded p →
        ∀ᶠ h in Filter.atTop,
          ∀ d : (xorPebbling (pyramid h) (PyramidVertex.top h)).Derivation [],
            p (Fintype.card (PyramidVertex h × Bool)) < d.size) ∧
    (∀ {V : Type*} [DecidableEq V] {φ : CNF V} {s : ℕ},
      φ.RegularRefutableInSize s → φ.RefutableInSize s) ∧
    ((∀ r, (binaryStoneCNF (xorPreds (r + 1)) (xorSink (r + 1) (Nat.succ_pos r))
          (stoneBits (r + 1))).RefutableInSize
        (8 * Fintype.card (StoneVar (XorDagVertex (r + 1)) (stoneBits (r + 1))) ^ 4)) ∧
      PolynomiallyBounded (fun n => 8 * n ^ 4) ∧
      ∀ {p : ℕ → ℕ}, PolynomiallyBounded p →
        ∀ᶠ r in Filter.atTop,
          ∀ P : CNF.ResolutionDAG
              (binaryStoneCNF (xorPreds (r + 1)) (xorSink (r + 1) (Nat.succ_pos r))
                (stoneBits (r + 1))),
            P.IsRegular →
              p (Fintype.card (StoneVar (XorDagVertex (r + 1)) (stoneBits (r + 1)))) < P.size) :=
  ⟨fun d => d.exists_regularRefutableInSize, treeLike_ssubset_regular,
    fun h => h.refutableInSize, regular_ssubset_general⟩

end Cslib.Logic.PL
