/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.BoundedDepthTseitin.Grid
public import CslibFrontier.Logics.Propositional.Frege.TreeKEval
public import CslibFrontier.Logics.Propositional.Tseitin
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Logics.Propositional.Frege.BoundedDepthTseitin.DMReduction
import CslibFrontier.Logics.Propositional.Frege.TseitinUpperBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stretched-exponential `AC⁰`-Frege lower bounds and superpolynomial `AC⁰`-Frege vs. `Frege`
separation on bounded-width Tseitin formulas

This module establishes unconditional stretched-exponential bounded-depth Frege (`AC⁰`-Frege)
lower bounds (`2 ^ (n ^ Ω(1 / 4 ^ d))`) and matching polynomial-size ordinary non-extended `Frege`
upper bounds on **bounded-width** unsatisfiable `CNF.tseitinFormula`
families over the planar `(2n + 1) × (2n + 1)` 2D grid (`4-CNF`) and the degree-3 vertex-split
2-layer grid (`3-CNF`), closing the bounded-width CNF gap above `BoundedDepthPHP.lean` and
`BoundedDepthCountTwo.lean` (cf. [BenSasson2002], [BeameEtAl1996], [Tseitin1983]):

1. **The `(2n + 1) × (2n + 1)` 2D grid Tseitin family (`gridTseitinCNF n`, `4-CNF`):**
   - `gridEnds m` is the standard `m × m` 2D grid graph (`Fin m × Fin m`, max degree `≤ 4`), with
     odd diagonal charge `gridCharge n (r, c) := decide (r = c)` (`2n + 1` odd-charged vertices),
     so every clause of `gridTseitinCNF n` has width `≤ 4` (`width_le_four_gridTseitinCNF`).
2. **The degree-3 subdivided grid Tseitin family (`grid3TseitinCNF n`, `3-CNF`):**
   - `grid3Ends m` splits every vertex `(r, c)` of the `m × m` grid into a horizontal vertex
     `(r, c, false)` and a vertical vertex `(r, c, true)` linked by a bridge edge, giving a
     simple graph of max degree `≤ 3` (`card_incidence_grid3Ends_le`) whose Tseitin CNF
     `grid3TseitinCNF n` is an unsatisfiable **`3-CNF`** (`width_le_three_grid3TseitinCNF`).
3. **Depth-1 `OR` diagonal L-routing reduction from `Count₂(2n + 1)`:**
   - Routing every `CountEdge (2n + 1)` edge `{u, v}` (`u < v`) along the L-path
     `(u, u) → (u, v) → (v, v)` assigns each horizontal edge `(r, c)` (`r ≤ c`) the depth-1
     disjunction `H(r, c) = ⋁_{v > c} x_{r, v}` and each vertical edge `(r, c)` (`r < c`) the
     depth-1 disjunction `V(r, c) = ⋁_{u ≤ r} x_{u, c}` (and `⊥` in the lower triangle).
   - Every substituted Tseitin clause follows in constant alternation depth and polynomial symbol
     size from `CNF.countTwo (2 * n + 1)`: at strictly upper-triangle vertices `(r, c)` (`r < c`),
     `atMostOne` at `r` and `c` implies `((x ∨ A) ⊕ A) ⊕ (B ⊕ (x ∨ B)) = x ⊕ x = 0`, while at
     diagonal vertices `(u, u)`, `atLeastOne u` and `atMostOne u` yield `H(u, u) ⊕ V(u - 1, u) = 1`.
   - Crucially, `Frege.altDepth_subst_le` shows substituting depth-`≤ 1` formulas increases
     `Formula.altDepth` by at most `+1` globally (independent of depth `d`), and structural
     `DMFormula` substitution preserves `PHP.DMFrege.IsProof` with exact depth overhead `+2`.
4. **Unconditional stretched-exponential lower bounds and `3-CNF` / `4-CNF` separations:**
   - **Unbounded-fan-in `DMFrege`:** `2 ^ (⌊n ^ (1 / (2 * 4 ^ (d + 2)))⌋ / 512) ≤ proofSize L`
     for both `gridTseitinCNF n` and `grid3TseitinCNF n`.
   - **Canonical Hilbert `Frege`:** `∃ K₀, ∀ d, ∃ n₀, ∀ n ≥ n₀`,
     `2 ^ (⌊n ^ (1 / (2 * 4 ^ (d + K₀)))⌋ / 512) ≤ Frege.proofSize L` for both `gridTseitinCNF n`
     and `grid3TseitinCNF n`, transferred directly from the `DMFrege` bounds at `K₀ = 4` via the
     depth-preserving, quadratic-size `Frege.IsProof.toDMFrege_of_cnf` simulation in
     `TreeKEval.lean`.
   - **Polynomial ordinary `Frege` upper bounds (`TseitinUpperBound.lean`):** both
     `gridTseitinCNF n` and `grid3TseitinCNF n` admit polynomial total-symbol-size `Frege`
     refutations (`exists_polynomiallyBounded_frege_gridTseitin`,
     `exists_polynomiallyBounded_frege_grid3Tseitin`), yielding the unconditional
     non-polynomial-simulation separation between bounded-depth `AC⁰`-Frege and ordinary `Frege`
     (derived from the stretched-exponential `2 ^ (⌊n ^ (1 / (2 * 4 ^ (d + K₀)))⌋ / 512)` lower
     bounds, witnessed internally at `K₀ = 4`) on a **`3-CNF`** family
     (`not_exists_polynomiallyBounded_bdFrege_simulates_grid3Tseitin`) and on the `4-CNF` 2D grid
     (`not_exists_polynomiallyBounded_bdFrege_simulates_gridTseitin`).

## Scope note

The stretched-exponential lower bounds proved here have exponent `1 / (2 * 4 ^ (d + O(1)))`
(matching the single-switching `1 / (2 * 4 ^ d)` exponent of `BoundedDepthCountTwo.lean`,
following Ben-Sasson's constant-depth reduction approach [BenSasson2002]). Sharpening the
depth dependence on grids to Håstad's linear-in-`1/d` exponent `2 ^ (n ^ Ω(1 / d))` via a direct
grid multi-switching lemma remains an open future enhancement.

## Main definitions

* `Cslib.Logic.PL.Tseitin.GridVertex`, `.GridEdge`, `.gridEnds`, `.gridCharge`, `.gridTseitinCNF`:
  `(2n + 1) × (2n + 1)` 2D grid graph and its unsatisfiable `4-CNF` Tseitin formula.
* `Cslib.Logic.PL.Tseitin.Grid3Vertex`, `.Grid3Edge`, `.grid3Ends`, `.grid3Charge`,
  `.grid3TseitinCNF`: degree-3 subdivided grid graph and its unsatisfiable `3-CNF` Tseitin formula.

## Main results

* `Cslib.Logic.PL.Tseitin.width_le_four_gridTseitinCNF`,
  `Cslib.Logic.PL.Tseitin.width_le_three_grid3TseitinCNF`: constant clause widths `≤ 4` and `≤ 3`.
* `Cslib.Logic.PL.Tseitin.two_pow_le_proofSize_of_gridTseitin_dmFrege_refutation`,
  `Cslib.Logic.PL.Tseitin.two_pow_le_proofSize_of_grid3Tseitin_dmFrege_refutation`:
  stretched-exponential `DMFrege` lower bounds at exact depth `d + 2`.
* `Cslib.Logic.PL.Frege.altDepth_subst_le`: substituting depth-`≤ 1` formulas increases
  `Formula.altDepth` by at most `1`.
* `Cslib.Logic.PL.Frege.exists_two_pow_le_symbolSize_of_gridTseitin_refutation`,
  `Cslib.Logic.PL.Frege.exists_two_pow_le_symbolSize_of_grid3Tseitin_refutation`:
  stretched-exponential canonical bounded-depth `Frege` lower bounds.
* `Cslib.Logic.PL.Frege.exists_polynomiallyBounded_frege_gridTseitin`,
  `Cslib.Logic.PL.Frege.exists_polynomiallyBounded_frege_grid3Tseitin`:
  polynomial total-symbol-size ordinary `Frege` refutations.
* `Cslib.Logic.PL.Frege.not_exists_polynomiallyBounded_bdFrege_simulates_gridTseitin`,
  `Cslib.Logic.PL.Frege.not_exists_polynomiallyBounded_bdFrege_simulates_grid3Tseitin`:
  unconditional non-polynomial-simulation separations between bounded-depth `AC⁰`-Frege and ordinary
  `Frege` (from stretched-exponential lower bounds and polynomial `Frege` upper bounds) on `4-CNF`
  2D grid and `3-CNF` subdivided grid Tseitin formulas.

## References

* [E. Ben-Sasson, *Hard Examples for the Bounded Depth Frege Proof System*][BenSasson2002]
* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*][BeameEtAl1996]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset Cslib.Logic.PL Cslib.Logic.PL.PHP

/-- **Stretched-exponential `AC⁰`-Frege (`DMFrege`) lower bound on the `4-CNF` `(2n + 1) × (2n + 1)`
2D grid Tseitin formula** [BenSasson2002], [BeameEtAl1996]: every depth-`≤ d` unbounded-fan-in De
Morgan Frege refutation of `gridTseitinCNF n` requires size at least
`2 ^ (⌊n ^ (1 / (2 * 4 ^ (d + 2)))⌋ / 512)` for all sufficiently large `n`. -/
theorem two_pow_le_proofSize_of_gridTseitin_dmFrege_refutation (d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (DMFormula (GridEdge (2 * n + 1))),
      PHP.DMFrege.IsProof ((gridTseitinCNF n).map DMFormula.ofClause) L →
      .or [] ∈ L → (∀ f ∈ L, f.depth ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512) ≤
        PHP.DMFrege.proofSize L :=
  dm_tseitin_lb_of_routing
    { k := 4
      vertexConst := 1
      ends := fun n => gridEnds (2 * n + 1)
      χ := gridCharge
      edgeList := gridEdgeList
      hcardV := fun n => by simp [Fintype.card_prod, Fintype.card_fin, pow_two]
      hdeg := fun n v => card_incidence_gridEnds_le (2 * n + 1) v
      hlen := length_gridEdgeList_le
      hpar := grid_routing_hpar } d

/-- **Stretched-exponential `AC⁰`-Frege (`DMFrege`) lower bound on the `3-CNF` degree-3 subdivided
grid Tseitin formula** [BenSasson2002], [BeameEtAl1996]: every depth-`≤ d` unbounded-fan-in De
Morgan Frege refutation of `grid3TseitinCNF n` requires size at least
`2 ^ (⌊n ^ (1 / (2 * 4 ^ (d + 2)))⌋ / 512)` for all sufficiently large `n`. -/
theorem two_pow_le_proofSize_of_grid3Tseitin_dmFrege_refutation (d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (DMFormula (Grid3Edge (2 * n + 1))),
      PHP.DMFrege.IsProof ((grid3TseitinCNF n).map DMFormula.ofClause) L →
      .or [] ∈ L → (∀ f ∈ L, f.depth ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512) ≤
        PHP.DMFrege.proofSize L :=
  dm_tseitin_lb_of_routing
    { k := 3
      vertexConst := 2
      ends := fun n => grid3Ends (2 * n + 1)
      χ := grid3Charge
      edgeList := grid3EdgeList
      hcardV := fun n => by
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        exact le_of_eq (by ring)
      hdeg := fun n v => card_incidence_grid3Ends_le (2 * n + 1) v
      hlen := length_grid3EdgeList_le
      hpar := grid3_routing_hpar } d

end Cslib.Logic.PL.Tseitin

/-! ### Part 5: `altDepth` under depth-1 substitution and canonical Hilbert `Frege` lower bounds -/

namespace Cslib.Logic.PL.Frege

open Finset Cslib.Logic.PL Cslib.Logic.PL.PHP Cslib.Logic.PL.Frege.Formula Cslib.Logic.PL.Tseitin

private def substNorm {α β : Type*} (g : α → DMFormula β) : DMFormula α → DMFormula β
  | .lit v true => g v
  | .lit v false => (g v).neg
  | .or fs => DMFormula.mkOr (fs.map (substNorm g))
  | .and fs => DMFormula.mkAnd (fs.map (substNorm g))

private theorem isNormal_substNorm {α β : Type*} (g : α → DMFormula β)
    (hg : ∀ a, (g a).IsNormal) (f : DMFormula α) : (substNorm g f).IsNormal := by
  induction f using DMFormula.ind with
  | lit v b => cases b <;> simp [substNorm, hg v, (hg v).neg]
  | or fs ih =>
    rw [substNorm]
    exact DMFormula.IsNormal.mkOr (by grind)
  | and fs ih =>
    rw [substNorm]
    exact DMFormula.IsNormal.mkAnd (by grind)

private theorem substNorm_neg {α β : Type*} (g : α → DMFormula β) (f : DMFormula α) :
    substNorm g f.neg = (substNorm g f).neg := by
  induction f using DMFormula.ind with
  | lit v b => cases b <;> simp [substNorm]
  | or fs ih =>
    simp only [DMFormula.neg_or, substNorm, DMFormula.mkAnd, List.map_map]
    exact congrArg (fun l => (DMFormula.mkOr l).neg)
      (List.map_congr_left fun x hx => by simp [ih x hx])
  | and fs ih =>
    simp only [DMFormula.neg_and, substNorm, DMFormula.mkAnd, DMFormula.neg_neg, List.map_map]
    exact congrArg DMFormula.mkOr (List.map_congr_left ih)

private theorem flattenOr_map_substNorm {α β : Type*} (g : α → DMFormula β)
    (hg : ∀ a, (g a).IsNormal) (fs : List (DMFormula α)) :
    DMFormula.flattenOr (fs.map (substNorm g)) =
      DMFormula.flattenOr ((DMFormula.flattenOr fs).map (substNorm g)) := by
  simp only [DMFormula.flattenOr_eq_flatMap, List.flatMap_map, List.flatMap_assoc]
  refine List.flatMap_congr fun f _ => ?_
  cases f with
  | lit _ _ | and _ => simp [DMFormula.disjuncts]
  | or gs =>
    change (substNorm g (.or gs)).disjuncts = gs.flatMap fun a => (substNorm g a).disjuncts
    rw [substNorm, DMFormula.disjuncts_mkOr_of_isNormal (by grind [isNormal_substNorm]),
      DMFormula.flattenOr_eq_flatMap, List.flatMap_map]

private theorem substNorm_mkOr {α β : Type*} (g : α → DMFormula β)
    (hg : ∀ a, (g a).IsNormal) (fs : List (DMFormula α)) :
    substNorm g (DMFormula.mkOr fs) = DMFormula.mkOr (fs.map (substNorm g)) := by
  unfold DMFormula.mkOr
  rw [flattenOr_map_substNorm g hg fs]
  cases DMFormula.flattenOr fs with
  | nil => simp [substNorm, DMFormula.mkOr, DMFormula.flattenOr]
  | cons a l =>
    cases l with
    | nil =>
      simp only [List.map_cons, List.map_nil, DMFormula.flattenOr, List.append_nil]
      have hnorm := isNormal_substNorm g hg a
      generalize substNorm g a = x at hnorm ⊢
      cases hnorm with
      | lit _ _ | and _ _ _ => rfl
      | @or gs hlen _ _ => rcases gs with _ | ⟨_, _ | _⟩ <;> simp_all [DMFormula.disjuncts]
    | cons _ _ => simp [substNorm, DMFormula.mkOr]

private theorem toDM_subst {α β : Type*} (f : α → Formula β) (φ : Formula α) :
    Formula.toDM (Proposition.subst f φ) = substNorm (Formula.toDM ∘ f) (Formula.toDM φ) := by
  have hnorm : ∀ a, (Formula.toDM (f a)).IsNormal := fun a => Formula.isNormal_toDM (f a)
  induction φ with
  | atom _ | falsum =>
    simp [Proposition.subst, Formula.toDM, substNorm, DMFormula.mkOr, DMFormula.flattenOr]
  | or _ _ iha ihb =>
    change DMFormula.mkOr [_, _] = substNorm _ (DMFormula.mkOr [_, _])
    simp [iha, ihb, substNorm_mkOr (Formula.toDM ∘ f) hnorm]
  | and _ _ iha ihb =>
    change (DMFormula.mkOr [_, _]).neg = substNorm _ (DMFormula.mkOr [_, _]).neg
    simp [iha, ihb, substNorm_neg, substNorm_mkOr (Formula.toDM ∘ f) hnorm]
  | imp _ _ iha ihb =>
    change DMFormula.mkOr [_, _] = substNorm _ (DMFormula.mkOr [_, _])
    simp [iha, ihb, substNorm_mkOr (Formula.toDM ∘ f) hnorm, substNorm_neg]

private theorem depth_mkOr_le {V : Type*} {fs : List (DMFormula V)} {k : ℕ}
    (h : ∀ f ∈ fs, f.depth ≤ k) : (DMFormula.mkOr fs).depth ≤ k + 1 := by
  have hfl_le : ∀ x ∈ DMFormula.flattenOr fs, x.depth ≤ k := fun x hx => by
    rw [DMFormula.flattenOr_eq_flatMap, List.mem_flatMap] at hx
    obtain ⟨f, hf, hxf⟩ := hx
    cases f with
    | lit _ _ | and _ =>
      rw [List.mem_singleton.mp hxf]
      exact h _ hf
    | or _ => exact (DMFormula.depth_lt_of_mem_or hxf).le.trans (h _ hf)
  unfold DMFormula.mkOr
  split
  · rename_i a hfl
    exact (hfl_le a (hfl ▸ List.mem_cons_self)).trans (Nat.le_succ k)
  · exact DMFormula.depth_or_le hfl_le

private theorem depth_substNorm_le {α β : Type*} (g : α → DMFormula β)
    (hg : ∀ a, (g a).depth ≤ 1) (f : DMFormula α) : (substNorm g f).depth ≤ f.depth + 1 := by
  induction f using DMFormula.ind with
  | lit v b => cases b <;> simp [substNorm, hg v]
  | or fs ih =>
    cases fs with
    | nil => simp [substNorm, DMFormula.mkOr, DMFormula.flattenOr]
    | cons a fs =>
      rw [substNorm]
      refine depth_mkOr_le fun _ hx => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (ih y hy).trans (DMFormula.depth_lt_of_mem_or hy)
  | and fs ih =>
    cases fs with
    | nil => simp [substNorm, DMFormula.mkAnd, DMFormula.mkOr, DMFormula.flattenOr]
    | cons a fs =>
      rw [substNorm, DMFormula.mkAnd, DMFormula.depth_neg]
      refine depth_mkOr_le fun _ hx => ?_
      simp only [List.mem_map] at hx
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx
      rw [DMFormula.depth_neg, DMFormula.depth_and_cons, add_comm]
      exact (ih z hz).trans (Nat.add_le_add_right (DMFormula.depth_le_listDepth hz) 1)

/-- **Depth stability under depth-1 substitution**: substituting depth-`≤ 1` formulas into any
`Frege.Formula` increases its alternation depth `Formula.altDepth` by at most `1` globally. -/
theorem altDepth_subst_le {α β : Type*} (f : α → Formula β)
    (hf : ∀ a, Formula.altDepth (f a) ≤ 1) (φ : Formula α) :
    Formula.altDepth (Proposition.subst f φ) ≤ Formula.altDepth φ + 1 := by
  unfold Formula.altDepth at hf ⊢
  rw [toDM_subst]
  exact depth_substNorm_le (Formula.toDM ∘ f) hf (Formula.toDM φ)

/-- Transfer a `d + 2` stretched-exponential `DMFrege` lower bound on a bounded-width CNF family
to canonical Hilbert `Frege` at depth offset `K₀ = 4` via `IsProof.toDMFrege_of_cnf`. -/
private theorem frege_tseitin_lb_of_dmFrege {E : ℕ → Type} [∀ n, DecidableEq (E n)]
    (cnf : ∀ n, CNF (E n)) (W : ℕ) (hw : ∀ n, ∀ c ∈ cnf n, c.length ≤ W)
    (hdm : ∀ d : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (DMFormula (E n)),
      PHP.DMFrege.IsProof ((cnf n).map DMFormula.ofClause) L →
      .or [] ∈ L → (∀ f ∈ L, f.depth ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512) ≤ PHP.DMFrege.proofSize L) :
    ∃ K₀ : ℕ, ∀ d : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (Formula (E n)),
      IsProof ((cnf n).map Clause.toFormula) L → ⊥ ∈ L →
      (∀ φ ∈ L, Formula.altDepth φ ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + K₀) : ℝ))) / 512) ≤ proofSize L := by
  refine ⟨4, fun d => ?_⟩
  obtain ⟨n_dm, hn_dm⟩ := hdm (d + 1)
  set M : ℕ := 512 * (65536 * (W + 1) + 2)
  set k : ℕ := 2 * 4 ^ (d + 4)
  refine ⟨max n_dm (M ^ k), fun n hn L hL hbot hdep => ?_⟩
  obtain ⟨L', hL', hbot', hdep', hsz'⟩ := hL.toDMFrege_of_cnf hbot hdep (hw n)
  have hlb : 2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 3) : ℝ))) / 512) ≤
      65536 * (W + 1) * (proofSize L) ^ 2 := by
    have h1 := hn_dm n ((le_max_left ..).trans hn) L' hL' hbot' hdep'
    simpa only [show d + 1 + 2 = d + 3 by omega] using h1.trans hsz'
  set m : ℕ := Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 4) : ℝ)))
  set s : ℕ := m / 512
  set t : ℕ := Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 3) : ℝ))) / 512
  have hMle : M ≤ m := Nat.le_floor <| by
    rw [show (2 * 4 ^ (d + 4) : ℝ) = (k : ℝ) by norm_cast, one_div,
      Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg M) (Nat.cast_nonneg n) (by positivity),
      Real.rpow_natCast]
    exact_mod_cast (le_max_right ..).trans hn
  have hm4 : m ^ 4 ≤ Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 3) : ℝ))) := Nat.le_floor <| by
    calc ((m ^ 4 : ℕ) : ℝ)
        ≤ ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 4) : ℝ))) ^ (4 : ℕ) := by
          push_cast
          exact pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.floor_le (by positivity)) 4
      _ = (n : ℝ) ^ (1 / (2 * 4 ^ (d + 3) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
          congr 1
          rw [show d + 4 = (d + 3) + 1 by omega, pow_succ]
          push_cast
          field_simp
  have h3s_le_t : 3 * s ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr <| by
    have h3 : (3 * s) * 512 ≤ (512 * s) ^ 4 := by
      rw [mul_pow]
      have : s ≤ s ^ 4 := Nat.le_self_pow (by decide) s
      nlinarith
    exact h3.trans ((Nat.pow_le_pow_left (Nat.mul_div_le m 512) 4).trans hm4)
  by_contra hlt
  have hprod_lt : 65536 * (W + 1) * (proofSize L) ^ 2 < 2 ^ s * (2 ^ s) ^ 2 :=
    Nat.mul_lt_mul_of_lt_of_lt ((by omega : 65536 * (W + 1) < s).trans Nat.lt_two_pow_self)
      (Nat.pow_lt_pow_left (not_le.mp hlt) (by decide))
  have h3s_eq : 2 ^ s * (2 ^ s) ^ 2 = 2 ^ (3 * s) := by
    rw [sq, ← pow_add, ← pow_add, show s + (s + s) = 3 * s by omega]
  have hpow_le : 2 ^ (3 * s) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) h3s_le_t
  omega

/-- **Stretched-exponential canonical bounded-depth `Frege` lower bound on the `4-CNF`
`(2n + 1) × (2n + 1)` 2D grid Tseitin formula** [BenSasson2002], [BeameEtAl1996]. -/
theorem exists_two_pow_le_symbolSize_of_gridTseitin_refutation :
    ∃ K₀ : ℕ, ∀ d : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (Formula (GridEdge (2 * n + 1))),
      IsProof ((gridTseitinCNF n).map Clause.toFormula) L → ⊥ ∈ L →
      (∀ φ ∈ L, Formula.altDepth φ ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + K₀) : ℝ))) / 512) ≤ proofSize L :=
  frege_tseitin_lb_of_dmFrege gridTseitinCNF 4 (fun _ _ hc => width_le_four_gridTseitinCNF hc)
    two_pow_le_proofSize_of_gridTseitin_dmFrege_refutation

/-- **Stretched-exponential canonical bounded-depth `Frege` lower bound on the `3-CNF` degree-3
subdivided grid Tseitin formula** [BenSasson2002], [BeameEtAl1996]. -/
theorem exists_two_pow_le_symbolSize_of_grid3Tseitin_refutation :
    ∃ K₀ : ℕ, ∀ d : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (Formula (Grid3Edge (2 * n + 1))),
      IsProof ((grid3TseitinCNF n).map Clause.toFormula) L → ⊥ ∈ L →
      (∀ φ ∈ L, Formula.altDepth φ ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + K₀) : ℝ))) / 512) ≤ proofSize L :=
  frege_tseitin_lb_of_dmFrege grid3TseitinCNF 3 (fun _ _ hc => width_le_three_grid3TseitinCNF hc)
    two_pow_le_proofSize_of_grid3Tseitin_dmFrege_refutation

/-! ### Part 6: Polynomial `Frege` upper bounds and bounded-depth `Frege` separations -/

private theorem exists_polynomiallyBounded_frege_of_grid_ub
    {V E : ℕ → Type} [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (E n)] [∀ n, Fintype (E n)]
    (ends : ∀ n, E n → Sym2 (V n)) (χ : ∀ n, V n → Bool) (d aV aE : ℕ)
    (hdeg : ∀ n v, #(Multigraph.incidence (ends n) v) ≤ d)
    (hpar : ∀ n, parityOn Finset.univ (χ n) = true)
    (hV : ∀ n, Fintype.card (V n) = aV * (2 * n + 1) ^ 2)
    (hE : ∀ n, Fintype.card (E n) ≤ aE * (2 * n + 1) ^ 2) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n,
      ∃ L, IsProof ((CNF.tseitinFormula (ends n) (χ n)).map Clause.toFormula) L ∧
        ⊥ ∈ L ∧ proofSize L ≤ p n := by
  obtain ⟨C, hC⟩ := exists_isProof_bot_tseitinFormula
  refine ⟨fun n => C * (aV * (2 * n + 1) ^ 2 + 1) * (2 ^ d * (d + 1) + 1) *
      (aE * (2 * n + 1) ^ 2 + 1) ^ 4, by fun_prop, fun n => ?_⟩
  obtain ⟨L, hL, hbot, -, hsym⟩ := hC (ends n) (χ n) (hdeg n) (hpar n)
  refine ⟨L, hL, hbot, hsym.trans ?_⟩
  rw [hV n]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hE n) 1) 4)

/-- **Polynomial-size non-extended `Frege` upper bound on the `4-CNF` 2D grid Tseitin family**
(via `TseitinUpperBound.lean`). -/
theorem exists_polynomiallyBounded_frege_gridTseitin :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n,
      ∃ L, IsProof ((gridTseitinCNF n).map Clause.toFormula) L ∧
        ⊥ ∈ L ∧ proofSize L ≤ p n :=
  exists_polynomiallyBounded_frege_of_grid_ub (fun n => gridEnds (2 * n + 1)) gridCharge 4 1 2
    (fun n => card_incidence_gridEnds_le (2 * n + 1)) parityOn_gridCharge
    (fun n => by simp [Fintype.card_prod, Fintype.card_fin, pow_two])
    (fun n => by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.add_sub_cancel, sq]
      nlinarith)

/-- **Polynomial-size non-extended `Frege` upper bound on the `3-CNF` degree-3 subdivided grid
Tseitin family** (via `TseitinUpperBound.lean`). -/
theorem exists_polynomiallyBounded_frege_grid3Tseitin :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n,
      ∃ L, IsProof ((grid3TseitinCNF n).map Clause.toFormula) L ∧
        ⊥ ∈ L ∧ proofSize L ≤ p n :=
  exists_polynomiallyBounded_frege_of_grid_ub (fun n => grid3Ends (2 * n + 1)) grid3Charge 3 2 3
    (fun n => card_incidence_grid3Ends_le (2 * n + 1)) parityOn_grid3Charge
    (fun n => by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_two]
      ring)
    (fun n => by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.add_sub_cancel, sq]
      nlinarith)

/-- Helper converting a stretched-exponential lower bound plus polynomial upper bound into
non-existence of any polynomially bounded bounded-depth simulation. -/
private theorem not_simulates_of_stretched_lb_and_poly_ub {E : ℕ → Type} [∀ n, DecidableEq (E n)]
    {cnf : ∀ n, CNF (E n)} {d : ℕ}
    (hlb : ∃ K₀ : ℕ, ∀ d' : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (Formula (E n)),
      IsProof ((cnf n).map Clause.toFormula) L → ⊥ ∈ L →
      (∀ φ ∈ L, Formula.altDepth φ ≤ d') →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d' + K₀) : ℝ))) / 512) ≤ proofSize L)
    (hub : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n,
      ∃ L, IsProof ((cnf n).map Clause.toFormula) L ∧ ⊥ ∈ L ∧ proofSize L ≤ p n) :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n s,
      (∃ L, IsProof ((cnf n).map Clause.toFormula) L ∧ ⊥ ∈ L ∧ proofSize L ≤ s) →
      ∃ L', IsProof ((cnf n).map Clause.toFormula) L' ∧ ⊥ ∈ L' ∧
        (∀ φ ∈ L', Formula.altDepth φ ≤ d) ∧ proofSize L' ≤ f s := by
  rintro ⟨f, hf, hsim⟩
  obtain ⟨p, hp, hpf⟩ := hub
  obtain ⟨K₀, hK₀⟩ := hlb
  obtain ⟨n_lb, hn_lb⟩ := hK₀ d
  obtain ⟨c, k, hck⟩ := polynomiallyBounded_iff_le.mp (hf.comp hp)
  obtain ⟨n_dom, _, hdom⟩ := Frege.exists_forall_pow_lt_two_pow_floor_div (C := 512) (by omega)
    (d + K₀) (2 * k + 1)
  let N := max n_lb (max n_dom (max c 2))
  obtain ⟨L', hL', hbot', hdep', hsz'⟩ := hsim N (p N) (hpf N)
  have h1 := hn_lb N (by omega) L' hL' hbot' hdep'
  have h2 := hdom N (by omega)
  have h3 := hsz'.trans (hck N)
  have hN2 : 2 ≤ N := by omega
  have hdom_ck : c * (N + 1) ^ k ≤ N ^ (2 * k + 1) := calc
    c * (N + 1) ^ k ≤ N * (N ^ 2) ^ k :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by nlinarith) k)
    _ = N ^ (2 * k + 1) := by rw [← pow_mul, ← pow_succ']
  omega

/-- **Unconditional non-polynomial-simulation separation between bounded-depth `AC⁰`-Frege and
ordinary `Frege` on the `4-CNF` 2D grid Tseitin family** [BenSasson2002], [BeameEtAl1996]: for every
fixed alternation depth `d`, no polynomially bounded function simulates ordinary `Frege` in
depth-`d` `Frege` on `gridTseitinCNF n` (established by combining the stretched-exponential
lower bound `exists_two_pow_le_symbolSize_of_gridTseitin_refutation` with the polynomial `Frege`
upper bound `exists_polynomiallyBounded_frege_gridTseitin`). -/
theorem not_exists_polynomiallyBounded_bdFrege_simulates_gridTseitin (d : ℕ) :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n s,
      (∃ L, IsProof ((gridTseitinCNF n).map Clause.toFormula) L ∧ ⊥ ∈ L ∧ proofSize L ≤ s) →
      ∃ L', IsProof ((gridTseitinCNF n).map Clause.toFormula) L' ∧ ⊥ ∈ L' ∧
        (∀ φ ∈ L', Formula.altDepth φ ≤ d) ∧ proofSize L' ≤ f s :=
  not_simulates_of_stretched_lb_and_poly_ub exists_two_pow_le_symbolSize_of_gridTseitin_refutation
    exists_polynomiallyBounded_frege_gridTseitin

/-- **Unconditional non-polynomial-simulation separation between bounded-depth `AC⁰`-Frege and
ordinary `Frege` on a bounded-width `3-CNF` Tseitin family** [BenSasson2002], [BeameEtAl1996]: for
every fixed alternation depth `d`, no polynomially bounded function simulates ordinary `Frege` in
depth-`d` `Frege` on the `3-CNF` family `grid3TseitinCNF n` (`∀ c ∈ grid3TseitinCNF n,
c.length ≤ 3`), combining `exists_two_pow_le_symbolSize_of_grid3Tseitin_refutation` and
`exists_polynomiallyBounded_frege_grid3Tseitin`. -/
theorem not_exists_polynomiallyBounded_bdFrege_simulates_grid3Tseitin (d : ℕ) :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n s,
      (∃ L, IsProof ((grid3TseitinCNF n).map Clause.toFormula) L ∧ ⊥ ∈ L ∧ proofSize L ≤ s) →
      ∃ L', IsProof ((grid3TseitinCNF n).map Clause.toFormula) L' ∧ ⊥ ∈ L' ∧
        (∀ φ ∈ L', Formula.altDepth φ ≤ d) ∧ proofSize L' ≤ f s :=
  not_simulates_of_stretched_lb_and_poly_ub exists_two_pow_le_symbolSize_of_grid3Tseitin_refutation
    exists_polynomiallyBounded_frege_grid3Tseitin

end Cslib.Logic.PL.Frege
