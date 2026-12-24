/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Ordered.Problems.CNF
public import CslibFrontier.Logics.FirstOrder.Ordered.Problems.SizedGraph
import CslibFrontier.Logics.FirstOrder.Ordered.Projection.Tagged
import CslibFrontier.Tactic.FirstOrder

/-!
# Quantifier-free projection from ordered `SAT` to `IndependentSet`, `Clique`, and `VertexCover`

On unordered finite structures, `FO.cnf.SAT` cannot reduce to `FO.sizedGraph.IndependentSet` on all
inputs because singleton structures collapse (`FO.cnf.not_reduces_SAT_IndependentSet`). On
canonically ordered structures (`2 ≤ n`), the endpoint constants `0` and `max` in
`qfNumericLanguage` (without `BIT`) suffice to build a **quantifier-free projection** of dimension
`4` from `Ordered.SAT` to `Ordered.IndependentSet`.

Although the `FO.sizedGraph` queries `Ordered.IndependentSet`, `Ordered.Clique`, and
`Ordered.VertexCover` accept arbitrary binary `adj` relations (ignoring self-loops and not
requiring symmetry), `satToIndependentSetInterpretation` emits a simple (irreflexive, symmetric)
graph on every ordered `FO.cnf` structure (`irrefl_adj_satToIndependentSetInterpretation`,
`symm_adj_satToIndependentSetInterpretation`).

Each vertex tuple `u : Fin 4 → Fin n` has coordinates `(role, c, x, s)`:
* For each clause `c : Fin n`, the block `{u | u 0 = 0 ∧ u 1 = c}` is a loopless clique of
  candidate literal occurrences `(0, c, x, s)`, where `s = 0` represents positive occurrence
  `pos(c, x)` and `s = max` represents negative occurrence `neg(c, x)`.
* The remaining tuples `{u | u 0 ≠ 0}` form one additional loopless clique containing the
  distinguished anchor `anchor = (max, 0, 0, 0)`. Every non-anchor tuple in `{u | u 0 ≠ 0}` is
  joined symmetrically to all clause-block vertices, while `anchor` is joined symmetrically to
  `(0, c, x, 0)` iff `¬ pos(c, x)`, to `(0, c, x, max)` iff `¬ neg(c, x)`, and to `(0, c, x, s)`
  unconditionally for `s ∉ {0, max}`.
* Between distinct clause blocks, `(0, c₁, x, 0)` and `(0, c₂, x, max)` are joined symmetrically to
  forbid assigning complementary truth values to variable `x`.
* The unary `size` relation holds on `(0, c, 0, 0)` for all `c : Fin n` and on `anchor`, asking for
  an independent set of cardinality `n + 1`. Any independent set of size `n + 1` meets each of the
  `n + 1` cliques in exactly one vertex, forcing `anchor` into the set (since `n ≥ 2`) and selecting
  one satisfied literal from every clause consistently.

Composing with the dimension-1 `sizedGraph` projections yields `SAT ≤_qfp Clique` and
`SAT ≤_qfp VertexCover` (both `complementEdgesInterpretation` and `complementSizeInterpretation`
preserve irreflexivity and symmetry on simple inputs).

## Main definitions

* `Cslib.Logic.FO.Ordered.satToIndependentSetFormula`,
  `Cslib.Logic.FO.Ordered.satToIndependentSetInterpretation`: dimension-4 `BIT`-free quantifier-free
  projection from `Ordered.SAT` to `Ordered.IndependentSet`.

## Main results

* `Cslib.Logic.FO.Ordered.isQFProjection_satToIndependentSetInterpretation`:
  `satToIndependentSetInterpretation` is a quantifier-free projection (`IsQFProjection`).
* `Cslib.Logic.FO.Ordered.irrefl_adj_satToIndependentSetInterpretation`,
  `Cslib.Logic.FO.Ordered.symm_adj_satToIndependentSetInterpretation`: every image of
  `satToIndependentSetInterpretation` is an irreflexive, symmetric (simple) graph.
* `Cslib.Logic.FO.Ordered.mem_IndependentSet_satToIndependentSetInterpretation`,
  `Cslib.Logic.FO.Ordered.sat_qfProjectionReduces_IndependentSet`: `Ordered.SAT` quantifier-free
  projection reduces to `Ordered.IndependentSet`.
* `Cslib.Logic.FO.Ordered.sat_qfProjectionReduces_Clique`,
  `Cslib.Logic.FO.Ordered.sat_qfProjectionReduces_VertexCover`: transitive `≤_qfp` reductions to
  `Ordered.Clique` and `Ordered.VertexCover`.

## References

* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972]
* [N. Immerman, *Descriptive Complexity*][Immerman1999]
* [N. Immerman and S. Landau, *The Complexity of Iterated Multiplication*][ImmermanLandau1995],
  Definition 3.6 and Proposition 3.7.
-/

public section

namespace Cslib.Logic.FO.Ordered

open FirstOrder Language Structure CategoryTheory

section SatToIndependentSet

private def tupleEqGuard : qfNumericLanguage.Formula (Fin 2 × Fin 4) :=
  QFNumeric.varEq (0, 0) (1, 0) ⊓
    (QFNumeric.varEq (0, 1) (1, 1) ⊓
      (QFNumeric.varEq (0, 2) (1, 2) ⊓ QFNumeric.varEq (0, 3) (1, 3)))

private def isAnchorAt {r : ℕ} (i : Fin r) : qfNumericLanguage.Formula (Fin r × Fin 4) :=
  QFNumeric.isMax (i, 0) ⊓
    (QFNumeric.isZero (i, 1) ⊓ (QFNumeric.isZero (i, 2) ⊓ QFNumeric.isZero (i, 3)))

private def conflictGuard : qfNumericLanguage.Formula (Fin 2 × Fin 4) :=
  QFNumeric.varEq (0, 2) (1, 2) ⊓
    ((QFNumeric.isZero (0, 3) ⊓ QFNumeric.isMax (1, 3)) ⊔
      (QFNumeric.isMax (0, 3) ⊓ QFNumeric.isZero (1, 3)))

private def sizeClauseGuard : qfNumericLanguage.Formula (Fin 1 × Fin 4) :=
  QFNumeric.isZero (0, 0) ⊓ (QFNumeric.isZero (0, 2) ⊓ QFNumeric.isZero (0, 3))

private def anchorToClauseFormula (i : Fin 2) :
    ProjectionFormula qfNumericLanguage FO.cnf (Fin 2 × Fin 4) :=
  .branch (QFNumeric.isZero (i, 3))
    (.negLit FO.cnf.pos ![(i, 1), (i, 2)])
    (.branch (QFNumeric.isMax (i, 3))
      (.negLit FO.cnf.neg ![(i, 1), (i, 2)])
      (.const true))

/-- Quantifier-free projection formulas for the dimension-4 `SAT → IndependentSet` reduction. -/
def satToIndependentSetFormula :
    ∀ {r : ℕ}, FO.sizedGraph.Relations r →
      ProjectionFormula qfNumericLanguage FO.cnf (Fin r × Fin 4)
  | _, .adj =>
    .branch (QFNumeric.isZero (0, 0))
      (.branch (QFNumeric.isZero (1, 0))
        (.branch (QFNumeric.varEq (0, 1) (1, 1))
          (.branch tupleEqGuard (.const false) (.const true))
          (.guardAnd conflictGuard (.const true)))
        (.branch (isAnchorAt (1 : Fin 2)) (anchorToClauseFormula 0) (.const true)))
      (.branch (QFNumeric.isZero (1, 0))
        (.branch (isAnchorAt (0 : Fin 2)) (anchorToClauseFormula 1) (.const true))
        (.branch tupleEqGuard (.const false) (.const true)))
  | _, .size =>
    .branch sizeClauseGuard (.const true) (.guardAnd (isAnchorAt (0 : Fin 1)) (.const true))

/-- Dimension-4 full-tuple interpretation reducing `Ordered.SAT` to `Ordered.IndependentSet`
without `BIT`. -/
noncomputable def satToIndependentSetInterpretation :
    FullTupleInterpretation FO.cnf FO.sizedGraph 4 :=
  FullTupleInterpretation.ofQFProjection satToIndependentSetFormula

theorem isQFProjection_satToIndependentSetInterpretation :
    satToIndependentSetInterpretation.IsQFProjection := by
  fo_qf [satToIndependentSetInterpretation, satToIndependentSetFormula, tupleEqGuard, isAnchorAt,
    conflictGuard, sizeClauseGuard, anchorToClauseFormula]

/-! ### Tuple-level structure and clique-partition proof -/

private def anchorTuple (n : ℕ) [Fact (2 ≤ n)] : Fin 4 → Fin n :=
  ![QFNumeric.maxFin n, 0, 0, 0]

private def sizeRep {n : ℕ} [Fact (2 ≤ n)] : Option (Fin n) → (Fin 4 → Fin n)
  | some c => ![0, c, 0, 0]
  | none => anchorTuple n

private def blockOf {n : ℕ} [Fact (2 ≤ n)] (u : Fin 4 → Fin n) : Option (Fin n) :=
  if u 0 = 0 then some (u 1) else none

private theorem tuple4_ext {α : Type*} {u v : Fin 4 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

private theorem realize_tupleEqGuard {n : ℕ} [Fact (2 ≤ n)] (u v : Fin 4 → Fin n) :
    tupleEqGuard.Realize (fun p : Fin 2 × Fin 4 => (![u, v] p.1) p.2) ↔ u = v := by
  fo_simp [tupleEqGuard]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ => tuple4_ext h0 h1 h2 h3, fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem eq_anchorTuple_iff {n : ℕ} [Fact (2 ≤ n)] (u : Fin 4 → Fin n) :
    (u 0 = QFNumeric.maxFin n ∧ (u 1 = 0 ∧ (u 2 = 0 ∧ u 3 = 0))) ↔ u = anchorTuple n :=
  ⟨fun ⟨h0, h1, h2, h3⟩ => tuple4_ext h0 h1 h2 h3, fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem realize_isAnchorAt {n r : ℕ} [Fact (2 ≤ n)] (i : Fin r)
    (u : Fin r → Fin 4 → Fin n) :
    (isAnchorAt i).Realize (fun p : Fin r × Fin 4 => u p.1 p.2) ↔ u i = anchorTuple n := by
  fo_simp [isAnchorAt, eq_anchorTuple_iff]

private theorem realize_anchorToClause {n : ℕ} [Fact (2 ≤ n)] [FO.cnf.Structure (Fin n)]
    (i : Fin 2) (w : Fin 2 → Fin 4 → Fin n) :
    (anchorToClauseFormula i).toFormula.Realize (fun p : Fin 2 × Fin 4 => w p.1 p.2) ↔
      (w i 3 = 0 ∧ ¬ RelMap FO.cnf.pos ![w i 1, w i 2]) ∨
        (w i 3 ≠ 0 ∧ ((w i 3 = QFNumeric.maxFin n ∧ ¬ RelMap FO.cnf.neg ![w i 1, w i 2]) ∨
          w i 3 ≠ QFNumeric.maxFin n)) := by
  fo_simp [anchorToClauseFormula]

private theorem relMap_size_iff (M : Structure FO.cnf) (u : Fin 4 → Fin M.size) :
    (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.size ![u] ↔
      (u 0 = 0 ∧ u 2 = 0 ∧ u 3 = 0) ∨ u = anchorTuple M.size := by
  fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, sizeClauseGuard,
    isAnchorAt, eq_anchorTuple_iff]
  exact ⟨fun h => h.imp_right And.right,
    fun h => h.elim .inl fun h => .inr ⟨fun hc => QFNumeric.zero_ne_maxFin (h ▸ hc.1).symm, h⟩⟩

private theorem ncard_size_satToIndependentSet (M : Structure FO.cnf) :
    {u : Fin 4 → Fin M.size |
      (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.size ![u]}.ncard =
      Nat.card (Option (Fin M.size)) := by
  have hne : (anchorTuple M.size) 0 ≠ 0 := QFNumeric.zero_ne_maxFin.symm
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun x => blockOf x.val
      invFun := fun o => ⟨sizeRep o, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [Set.mem_ofPred_eq, relMap_size_iff]
    cases o with
    | some c => exact .inl ⟨rfl, rfl, rfl⟩
    | none => exact .inr rfl
  · rintro ⟨u, hu⟩
    rw [Set.mem_ofPred_eq, relMap_size_iff] at hu
    apply Subtype.ext
    rcases hu with ⟨h0, h2, h3⟩ | rfl
    · simp only [blockOf, h0, ↓reduceIte, sizeRep]
      exact tuple4_ext h0.symm rfl h2.symm h3.symm
    · simp [blockOf, hne, sizeRep]
  · rintro (_ | c) <;> simp [blockOf, sizeRep, hne]

private theorem irrefl_adj_tupleStructure (M : Structure FO.cnf) (u : Fin 4 → Fin M.size) :
    ¬ (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj ![u, u] := by
  by_cases hu0 : u 0 = 0 <;>
    fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, hu0,
      realize_tupleEqGuard]

private theorem symm_adj_tupleStructure (M : Structure FO.cnf) {u v : Fin 4 → Fin M.size}
    (h : (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj ![u, v]) :
    (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj ![v, u] := by
  by_cases hu0 : u 0 = 0 <;> by_cases hv0 : v 0 = 0
  · fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, conflictGuard,
      hu0, hv0, realize_tupleEqGuard] at h ⊢
    rcases h with ⟨h1, hne⟩ | ⟨h1, h2, h3 | h3⟩
    · exact .inl ⟨h1.symm, fun heq => hne heq.symm⟩
    · exact .inr ⟨fun heq => h1 heq.symm, h2.symm, .inr ⟨h3.2, h3.1⟩⟩
    · exact .inr ⟨fun heq => h1 heq.symm, h2.symm, .inl ⟨h3.2, h3.1⟩⟩
  · fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, hu0, hv0,
      realize_isAnchorAt (1 : Fin 2) ![u, v], realize_isAnchorAt (0 : Fin 2) ![v, u],
      realize_anchorToClause (0 : Fin 2) ![u, v],
      realize_anchorToClause (1 : Fin 2) (![v, u])] at h ⊢
    exact h
  · fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, hu0, hv0,
      realize_isAnchorAt (0 : Fin 2) ![u, v], realize_isAnchorAt (1 : Fin 2) ![v, u],
      realize_anchorToClause (1 : Fin 2) ![u, v],
      realize_anchorToClause (0 : Fin 2) (![v, u])] at h ⊢
    exact h
  · fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, hu0, hv0,
      realize_tupleEqGuard] at h ⊢
    exact fun heq => h heq.symm

private theorem adj_same_clause (M : Structure FO.cnf) {u v : Fin 4 → Fin M.size}
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) (h1 : u 1 = v 1) (huv : u ≠ v) :
    (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj ![u, v] := by
  fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, hu0, hv0, h1,
    realize_tupleEqGuard, huv]

private theorem adj_top_block (M : Structure FO.cnf) {u v : Fin 4 → Fin M.size}
    (hu0 : u 0 ≠ 0) (hv0 : v 0 ≠ 0) (huv : u ≠ v) :
    (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj ![u, v] := by
  fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, hu0, hv0,
    realize_tupleEqGuard, huv]

private theorem adj_junk_to_clause (M : Structure FO.cnf) {u v : Fin 4 → Fin M.size}
    (hu0 : u 0 ≠ 0) (huan : u ≠ anchorTuple M.size) (hv0 : v 0 = 0) :
    (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj ![u, v] := by
  fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, hu0, hv0,
    realize_isAnchorAt (0 : Fin 2) ![u, v], huan]

private theorem adj_anchor_to_clause_iff (M : Structure FO.cnf) {v : Fin 4 → Fin M.size}
    (hv0 : v 0 = 0) :
    (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj
        ![anchorTuple M.size, v] ↔
      (v 3 = 0 ∧ ¬ RelMap (M := M) FO.cnf.pos ![v 1, v 2]) ∨
        (v 3 ≠ 0 ∧ ((v 3 = QFNumeric.maxFin M.size ∧ ¬ RelMap (M := M) FO.cnf.neg ![v 1, v 2]) ∨
          v 3 ≠ QFNumeric.maxFin M.size)) := by
  have han0 : (anchorTuple M.size) 0 ≠ 0 := QFNumeric.zero_ne_maxFin.symm
  fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, han0, hv0,
    realize_isAnchorAt (0 : Fin 2) ![anchorTuple M.size, v],
    realize_anchorToClause (1 : Fin 2) (![anchorTuple M.size, v])]

private theorem adj_clause_to_clause_iff (M : Structure FO.cnf) {u v : Fin 4 → Fin M.size}
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) :
    (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj ![u, v] ↔
      (u 1 = v 1 ∧ u ≠ v) ∨
        (u 1 ≠ v 1 ∧ u 2 = v 2 ∧
          ((u 3 = 0 ∧ v 3 = QFNumeric.maxFin M.size) ∨
            (u 3 = QFNumeric.maxFin M.size ∧ v 3 = 0))) := by
  fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, conflictGuard,
    hu0, hv0, realize_tupleEqGuard]

private def pickTuple {n : ℕ} [Fact (2 ≤ n)] (b : Fin n → Bool) (x : Fin n → Fin n) :
    Option (Fin n) → (Fin 4 → Fin n)
  | some c => ![0, c, x c, if b c then 0 else QFNumeric.maxFin n]
  | none => anchorTuple n

private theorem blockOf_pickTuple {n : ℕ} [Fact (2 ≤ n)] (b : Fin n → Bool) (x : Fin n → Fin n)
    (o : Option (Fin n)) : blockOf (pickTuple b x o) = o := by
  cases o with
  | some c => simp [pickTuple, blockOf]
  | none => simp [pickTuple, blockOf, anchorTuple, QFNumeric.zero_ne_maxFin.symm]

private theorem pickTuple_spec {M : Structure FO.cnf} {A : Fin M.size → Prop}
    {b : Fin M.size → Bool} {x : Fin M.size → Fin M.size}
    (hlit : ∀ c, RelMap (M := M) (FO.cnf.lit (b c)) ![c, x c])
    (htrue : ∀ c, A (x c) ↔ b c = true) (c : Fin M.size) :
    ((pickTuple b x (some c)) 3 = 0 ∧
        RelMap (M := M) FO.cnf.pos ![c, (pickTuple b x (some c)) 2] ∧
        A ((pickTuple b x (some c)) 2)) ∨
      ((pickTuple b x (some c)) 3 = QFNumeric.maxFin M.size ∧
        RelMap (M := M) FO.cnf.neg ![c, (pickTuple b x (some c)) 2] ∧
        ¬ A ((pickTuple b x (some c)) 2)) := by
  have hl := hlit c
  cases hbc : b c
  · rw [hbc, FO.cnf.lit_false] at hl
    exact .inr ⟨by simp [pickTuple, hbc], hl,
      fun hAx => Bool.false_ne_true (hbc ▸ (htrue c).mp hAx)⟩
  · rw [hbc, FO.cnf.lit_true] at hl
    exact .inl ⟨by simp [pickTuple, hbc], hl, (htrue c).mpr hbc⟩

private theorem mem_independentSet_tupleStructure_iff (M : Structure FO.cnf) :
    (letI := satToIndependentSetInterpretation.tupleStructure M;
      Bundled.of (c := FO.sizedGraph.Structure) (Fin 4 → Fin M.size) ∈
        FO.sizedGraph.IndependentSet) ↔
      ∃ s : Set (Fin 4 → Fin M.size), s.ncard = Nat.card (Option (Fin M.size)) ∧
        s.Pairwise fun u v =>
          ¬ (satToIndependentSetInterpretation.tupleStructure M).RelMap
            FO.sizedGraph.adj ![u, v] := by
  change (∃ s : Set (Fin 4 → Fin M.size),
    s.ncard = {u | (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.size
      ![u]}.ncard ∧
    s.Pairwise fun u v =>
      ¬ (satToIndependentSetInterpretation.tupleStructure M).RelMap
        FO.sizedGraph.adj ![u, v]) ↔ _
  rw [ncard_size_satToIndependentSet M]

private theorem independentSet_tupleStructure_of_satisfiable (M : Structure FO.cnf)
    (hM : FO.cnf.Satisfiable M) :
    letI := satToIndependentSetInterpretation.tupleStructure M
    Bundled.of (c := FO.sizedGraph.Structure) (Fin 4 → Fin M.size) ∈
      FO.sizedGraph.IndependentSet := by
  obtain ⟨A, hA⟩ := hM
  choose b x hlit htrue using
    fun c => Prod.exists.mp ((FO.cnf.clauseSatisfied_iff A c).mp (hA c))
  have hf_inj : Function.Injective (pickTuple b x) :=
    Function.LeftInverse.injective (blockOf_pickTuple b x)
  rw [mem_independentSet_tupleStructure_iff]
  refine ⟨Set.range (pickTuple b x),
    by rw [← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ], ?_⟩
  have hno_anchor (c : Fin M.size)
      (hadj : (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj
        ![anchorTuple M.size, pickTuple b x (some c)]) : False := by
    rw [adj_anchor_to_clause_iff M (v := pickTuple b x (some c)) rfl] at hadj
    rcases pickTuple_spec (b := b) (x := x) hlit htrue c with ⟨hs, hpos, _⟩ | ⟨hs, hneg, _⟩
    · exact hadj.elim (fun h => h.2 hpos) (fun h => h.1 hs)
    · rcases hadj with ⟨hz, _⟩ | ⟨_, ⟨_, hnneg⟩ | hnemax⟩
      · exact QFNumeric.zero_ne_maxFin (hz.symm.trans hs)
      · exact hnneg hneg
      · exact hnemax hs
  have hno_conflict {c₁ c₂ : Fin M.size}
      (hx_eq : (pickTuple b x (some c₁)) 2 = (pickTuple b x (some c₂)) 2)
      (hs1 : (pickTuple b x (some c₁)) 3 = 0)
      (hs2 : (pickTuple b x (some c₂)) 3 = QFNumeric.maxFin M.size) : False := by
    rcases pickTuple_spec (b := b) (x := x) hlit htrue c₁ with ⟨_, _, hA1⟩ | ⟨hbad, _, _⟩
    · rcases pickTuple_spec (b := b) (x := x) hlit htrue c₂ with ⟨hbad, _, _⟩ | ⟨_, _, hnA2⟩
      · exact QFNumeric.zero_ne_maxFin (hbad.symm.trans hs2)
      · exact hnA2 (hx_eq ▸ hA1)
    · exact QFNumeric.zero_ne_maxFin (hs1.symm.trans hbad)
  rintro _ ⟨o₁, rfl⟩ _ ⟨o₂, rfl⟩ hne hadj
  have ho_ne : o₁ ≠ o₂ := fun h => hne (congrArg (pickTuple b x) h)
  cases o₁ with
  | some c₁ =>
    cases o₂ with
    | some c₂ =>
      have hc_ne : c₁ ≠ c₂ := fun h => ho_ne (congrArg some h)
      rw [adj_clause_to_clause_iff M rfl rfl] at hadj
      obtain ⟨_, hx_eq, ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩⟩ := hadj.resolve_left fun h => hc_ne h.1
      · exact hno_conflict hx_eq hs1 hs2
      · exact hno_conflict hx_eq.symm hs2 hs1
    | none => exact hno_anchor c₁ (symm_adj_tupleStructure M hadj)
  | none =>
    cases o₂ with
    | none => exact ho_ne rfl
    | some c₂ => exact hno_anchor c₂ hadj

private theorem blockOf_injective_on_indep (M : Structure FO.cnf)
    {s : Set (Fin 4 → Fin M.size)}
    (hind : s.Pairwise fun u v =>
      ¬ (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj ![u, v]) :
    Function.Injective (fun a : s => blockOf a.val) := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩ hblk
  by_contra hne
  have huv : u ≠ v := fun h => hne (Subtype.ext h)
  dsimp only [blockOf] at hblk
  by_cases hu0 : u 0 = 0 <;> by_cases hv0 : v 0 = 0
  · simp only [hu0, hv0, ↓reduceIte, Option.some.injEq] at hblk
    exact hind hu hv huv (adj_same_clause M hu0 hv0 hblk huv)
  · simp [hu0, hv0] at hblk
  · simp [hu0, hv0] at hblk
  · exact hind hu hv huv (adj_top_block M hu0 hv0 huv)

private theorem satisfiable_of_independentSet_tupleStructure (M : Structure FO.cnf)
    (h : letI := satToIndependentSetInterpretation.tupleStructure M;
      Bundled.of (c := FO.sizedGraph.Structure) (Fin 4 → Fin M.size) ∈
        FO.sizedGraph.IndependentSet) :
    FO.cnf.Satisfiable M := by
  rw [mem_independentSet_tupleStructure_iff] at h
  obtain ⟨s, hs_card, hind⟩ := h
  obtain ⟨-, hsurj⟩ := (blockOf_injective_on_indep M hind).bijective_of_nat_card_le
    (by rw [Nat.card_coe_set_eq, hs_card])
  obtain ⟨⟨uTop, huTop⟩, hTopBlk⟩ := hsurj none
  have huTop0 : uTop 0 ≠ 0 := fun hz => by simp [blockOf, hz] at hTopBlk
  obtain ⟨⟨uZero, huZero⟩, hZeroBlk⟩ := hsurj (some 0)
  have huZero0 : uZero 0 = 0 := of_not_not fun hnz => by simp [blockOf, hnz] at hZeroBlk
  have han_mem : anchorTuple M.size ∈ s :=
    (of_not_not fun huan => hind huTop huZero (fun h => huTop0 (h ▸ huZero0))
      (adj_junk_to_clause M huTop0 huan huZero0) : uTop = anchorTuple M.size) ▸ huTop
  refine ⟨fun x => ∃ u ∈ s, u 0 = 0 ∧ u 2 = x ∧ u 3 = 0, fun c => ?_⟩
  obtain ⟨⟨v, hv⟩, hvBlk⟩ := hsurj (some c)
  have hv0 : v 0 = 0 := of_not_not fun hnz => by simp [blockOf, hnz] at hvBlk
  have hv1 : v 1 = c := by simpa [blockOf, hv0] using hvBlk
  have hnadj_an : ¬ (satToIndependentSetInterpretation.tupleStructure M).RelMap
      FO.sizedGraph.adj ![anchorTuple M.size, v] :=
    hind han_mem hv (fun h => QFNumeric.zero_ne_maxFin (hv0 ▸ congrFun h 0).symm)
  rw [adj_anchor_to_clause_iff M hv0, hv1] at hnadj_an
  by_cases hv3_zero : v 3 = 0
  · exact ⟨v 2, .inl ⟨of_not_not fun hnpos => hnadj_an (.inl ⟨hv3_zero, hnpos⟩),
      ⟨v, hv, hv0, rfl, hv3_zero⟩⟩⟩
  · by_cases hv3_max : v 3 = QFNumeric.maxFin M.size
    · refine ⟨v 2, .inr ⟨of_not_not fun hnneg => hnadj_an (.inr ⟨hv3_zero, .inl ⟨hv3_max, hnneg⟩⟩),
        fun ⟨u, hu, hu0, hu2, hu3⟩ => ?_⟩⟩
      have huv : u ≠ v :=
        fun h => QFNumeric.zero_ne_maxFin (hu3.symm.trans ((congrFun h 3).trans hv3_max))
      exact hind hu hv huv ((adj_clause_to_clause_iff M hu0 hv0).mpr
        ((em (u 1 = v 1)).imp (fun hc => ⟨hc, huv⟩) fun hc => ⟨hc, hu2, .inl ⟨hu3, hv3_max⟩⟩))
    · exact False.elim (hnadj_an (.inr ⟨hv3_zero, .inr hv3_max⟩))

/-- Concrete `n = 2` witness checking irreflexivity and bidirectional edges (inter-clause conflict,
junk-to-clause, and input-dependent anchor-to-clause) on `satToIndependentSetInterpretation`. -/
private example :
    let M : Structure FO.cnf :=
      { size := 2
        size_ge_two := by decide
        input :=
          { funMap := fun f => isEmptyElim f
            RelMap
              | .pos, x => (x 0 == 0 && x 1 == 0) = true
              | .neg, x => (x 0 == 1 && x 1 == 0) = true } }
    let T := satToIndependentSetInterpretation.tupleStructure M
    let v0000 : Fin 4 → Fin M.size := ![0, 0, 0, 0]
    let v0100 : Fin 4 → Fin M.size := ![0, 1, 0, 0]
    let v0101 : Fin 4 → Fin M.size := ![0, 1, 0, 1]
    let vAnc : Fin 4 → Fin M.size := ![1, 0, 0, 0]
    let vJunk : Fin 4 → Fin M.size := ![1, 1, 0, 0]
    ¬ T.RelMap FO.sizedGraph.adj ![v0000, v0000] ∧
    ¬ T.RelMap FO.sizedGraph.adj ![vAnc, vAnc] ∧
    T.RelMap FO.sizedGraph.adj ![v0000, v0101] ∧
    T.RelMap FO.sizedGraph.adj ![v0101, v0000] ∧
    T.RelMap FO.sizedGraph.adj ![vJunk, v0000] ∧
    T.RelMap FO.sizedGraph.adj ![v0000, vJunk] ∧
    T.RelMap FO.sizedGraph.adj ![vAnc, v0100] ∧
    T.RelMap FO.sizedGraph.adj ![v0100, vAnc] ∧
    ¬ T.RelMap FO.sizedGraph.adj ![vAnc, v0000] ∧
    ¬ T.RelMap FO.sizedGraph.adj ![v0000, vAnc] := by
  intro M T v0000 v0100 v0101 vAnc vJunk
  have : Fact (2 ≤ M.size) := ⟨M.size_ge_two⟩
  have hAnc : vAnc = anchorTuple M.size := rfl
  have h01 : T.RelMap FO.sizedGraph.adj ![v0000, v0101] :=
    (adj_clause_to_clause_iff M rfl rfl).mpr (.inr ⟨by decide, rfl, .inl ⟨rfl, rfl⟩⟩)
  have hjunk : T.RelMap FO.sizedGraph.adj ![vJunk, v0000] :=
    adj_junk_to_clause M (by decide) (fun h => absurd (congrFun h 1) (by decide)) rfl
  have hAncPos : T.RelMap FO.sizedGraph.adj ![vAnc, v0100] :=
    hAnc ▸ (adj_anchor_to_clause_iff M (v := v0100) rfl).mpr (.inl ⟨rfl, Bool.false_ne_true⟩)
  have hAncNeg : ¬ T.RelMap FO.sizedGraph.adj ![vAnc, v0000] := by
    rw [hAnc, adj_anchor_to_clause_iff M (v := v0000) rfl]
    rintro (⟨_, hn⟩ | ⟨h0, _⟩)
    · exact hn rfl
    · exact h0 rfl
  exact ⟨irrefl_adj_tupleStructure M v0000, irrefl_adj_tupleStructure M vAnc,
    h01, symm_adj_tupleStructure M h01,
    hjunk, symm_adj_tupleStructure M hjunk,
    hAncPos, symm_adj_tupleStructure M hAncPos,
    hAncNeg, fun h => hAncNeg (symm_adj_tupleStructure M h)⟩

end SatToIndependentSet

/-- **Every image of `satToIndependentSetInterpretation` is irreflexive** (loopless) on all ordered
`FO.cnf` structures `M`. -/
theorem irrefl_adj_satToIndependentSetInterpretation
    {hI : satToIndependentSetInterpretation.toDomainInterpretation.Admissible}
    (M : Structure FO.cnf)
    (x : satToIndependentSetInterpretation.toDomainInterpretation.map hI M) :
    ¬ RelMap FO.sizedGraph.adj ![x, x] := by
  let _ := satToIndependentSetInterpretation.tupleStructure M
  let e := satToIndependentSetInterpretation.tupleEquiv (by decide) (hI := hI) M
  intro h
  have h' : (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj
      ![e.symm x, e.symm x] := by
    rwa [← relMap_pair_equiv e, e.apply_symm_apply]
  exact irrefl_adj_tupleStructure M (e.symm x) h'

/-- **Every image of `satToIndependentSetInterpretation` has a symmetric adjacency relation** on
all ordered `FO.cnf` structures `M`. -/
theorem symm_adj_satToIndependentSetInterpretation
    {hI : satToIndependentSetInterpretation.toDomainInterpretation.Admissible}
    (M : Structure FO.cnf)
    {x y : satToIndependentSetInterpretation.toDomainInterpretation.map hI M}
    (h : RelMap FO.sizedGraph.adj ![x, y]) :
    RelMap FO.sizedGraph.adj ![y, x] := by
  let _ := satToIndependentSetInterpretation.tupleStructure M
  let e := satToIndependentSetInterpretation.tupleEquiv (by decide) (hI := hI) M
  have h' : (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj
      ![e.symm x, e.symm y] := by
    rwa [← relMap_pair_equiv e, e.apply_symm_apply, e.apply_symm_apply]
  have hs := symm_adj_tupleStructure M h'
  rwa [← relMap_pair_equiv e, e.apply_symm_apply, e.apply_symm_apply] at hs

/-- **Exact `IndependentSet` preservation of `satToIndependentSetInterpretation`**: on every ordered
`FO.cnf` structure `M`, the dimension-4 image belongs to `Ordered.IndependentSet` if and only if
`M ∈ Ordered.SAT`. -/
theorem mem_IndependentSet_satToIndependentSetInterpretation
    {hI : satToIndependentSetInterpretation.toDomainInterpretation.Admissible}
    (M : Structure FO.cnf) :
    satToIndependentSetInterpretation.toDomainInterpretation.map hI M ∈ IndependentSet ↔
      M ∈ SAT := by
  rw [satToIndependentSetInterpretation.mem_query_iff_tupleStructure
    FO.sizedGraph.isoClosed_IndependentSet (fun _ => Iff.rfl) (by decide) M, mem_SAT]
  exact ⟨satisfiable_of_independentSet_tupleStructure M,
    independentSet_tupleStructure_of_satisfiable M⟩

/-- **`Ordered.SAT` quantifier-free projection reduces to `Ordered.IndependentSet`**
(without `BIT`). -/
theorem sat_qfProjectionReduces_IndependentSet : QFProjectionReduces SAT IndependentSet :=
  QFProjectionReduces.of_qfProjection isQFProjection_satToIndependentSetInterpretation (by decide)
    fun M => (mem_IndependentSet_satToIndependentSetInterpretation M).symm

/-- **`Ordered.SAT` quantifier-free projection reduces to `Ordered.Clique`** (without `BIT`). -/
theorem sat_qfProjectionReduces_Clique : QFProjectionReduces SAT Clique :=
  sat_qfProjectionReduces_IndependentSet.trans independentSet_qfProjectionReduces_Clique

/-- **`Ordered.SAT` quantifier-free projection reduces to `Ordered.VertexCover`**
(without `BIT`). -/
theorem sat_qfProjectionReduces_VertexCover : QFProjectionReduces SAT VertexCover :=
  sat_qfProjectionReduces_IndependentSet.trans independentSet_qfProjectionReduces_VertexCover

end Cslib.Logic.FO.Ordered
