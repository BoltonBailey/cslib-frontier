/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Computability.Complexity.FineGrained.CountingEncodings
public import CslibFrontier.Computability.Complexity.Problems.SharpTwoSAT
public meta import CslibFrontier.Computability.Complexity.Problems.SharpTwoSAT
public meta import CslibFrontier.Computability.Complexity.Problems.SharpTwoSATParity
public import CslibFrontier.Foundations.Data.Polynomial.FiniteDifference

/-!
# Tests for counting CNF encodings, finite-difference interpolation and a `#2SAT` gadget

Strict-`module` examples and concrete evaluations exercising:

1. Univariate polynomial finite-difference zero-evaluation identity over `ℤ` (`degree ≤ 2`).
2. All six bounded-width CNF counting encodings:
   * Row 1: `Graph.toIndepSetCNF` on the 3-vertex path `0 — 1 — 2` (`5` independent sets,
     width `2`).
   * Row 2: `Graph.toColoringCNF 3` on `K₂` (`6` proper `3`-colourings, `6` variables, width `3`).
   * Row 3: `Graph.toPerfectMatchingCNF` exact width `3` on `C₄`, exact model counts on empty and
     isolated-vertex graphs, and concrete circuit evaluation on `C₄`'s two perfect matchings.
   * Row 4: `CSP.toOneHotCNF` / `CSP.toOneHotDeclaredCNF` on a concrete ternary inequality CSP
     over `Fin 3` (`6` solutions, `6` variables, width `≤ 3`).
   * Row 5: `SetSplittingInstance` with `k = 3` on `{0, 1, 2}` (`6` ordered splitting bipartitions,
     width `≤ 3`).
   * Row 6: `LocalMap.toDeclaredCNF` + `LocalMap.preimageDeclaredEquiv` on a 2-local map.
3. The `clauseWeightTwoSAT` width-`2` gadget reduction recovering `#SAT = 7` on a `3`-clause via
   `2 * P(1) - P(2) = 2 * 8 - 9 = 7`.
4. Both parity queries evaluated on an empty clause and a repeated literal with a sparse label.
-/

public section

namespace Cslib.Complexity.Tests.CountingReductions

open Cslib.Logic.PL Polynomial

/-! ### 1. Polynomial finite-difference identity at `0` -/

/-- Concrete quadratic `P(X) = 5 - 3 X + 2 X^2 ∈ ℤ[X]` has `P(0) = 5` recovered from
`P(1) = 4`, `P(2) = 7`, `P(3) = 14` via `3 * 4 - 3 * 7 + 1 * 14 = 5`. -/
example :
    let P : ℤ[X] := C 5 - C 3 * X + C 2 * X ^ 2
    P.eval 0 =
      ∑ j ∈ Finset.range 3,
        (-1 : ℤ) ^ j * (Nat.choose 3 (j + 1) : ℤ) * P.eval ((j + 1 : ℕ) : ℤ) := by
  intro P
  refine Polynomial.eval_zero_eq_sum_neg_one_pow_choose_eval_succ (n := 2) ?_
  dsimp only [P]
  compute_degree!

/-! ### 2. Row 1: Independent sets (`n = |V|`, width `2`) -/

/-- Path graph `0 — 1 — 2` has `5` independent sets (`∅, {0}, {1}, {2}, {0, 2}`). -/
def path3 : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩

example : path3.toIndepSetCNF.numVars = 3 := by decide

example : path3.toIndepSetCNF.all (fun c => decide (c.length = 2)) = true := by decide

example : path3.toIndepSetCNF.modelCount = 5 := by decide

example :
    Nat.card {S : Finset {v : ℕ // v ∈ path3.vertices} //
      path3.induced.IsIndepSet (S : Set {v : ℕ // v ∈ path3.vertices})} = 5 := by
  rw [← Graph.modelCount_toIndepSetCNF]
  decide

/-! ### 3. Row 2: Proper `q`-colourings (`n = q * |V|`, width `≤ max q 2`) -/

/-- Single edge `K₂` has `3 * 2 = 6` proper `3`-colourings on `6` Boolean variables. -/
def edgeGraph : Graph := ⟨[0, 1], [(0, 1)]⟩

example : (edgeGraph.toColoringCNF 3).numVars = 6 := by decide

example : (edgeGraph.toColoringCNF 3).all (fun c => decide (c.length ≤ 3)) = true := by decide

example : (edgeGraph.toColoringCNF 3).modelCount = 6 := by decide

example : Nat.card (edgeGraph.induced.Coloring (Fin 3)) = 6 := by
  rw [← Graph.modelCount_toColoringCNF]
  decide

/-! ### 4. Row 3: Perfect matchings via sequential `O(degree)` circuit (`width = 3`) -/

/-- Four-cycle `C₄` compiles to an exact `3`-CNF formula on linear wires. -/
def cycle4 : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]⟩

example : cycle4.toPerfectMatchingCNF.all (fun c => decide (c.length = 3)) = true := by decide

example :
    CNF.validDeclaredInput 3
      (cycle4.edgeList.length + cycle4.perfectMatchingCircuit.gates.length)
      cycle4.toPerfectMatchingCNF = true :=
  Graph.validDeclaredInput_toPerfectMatchingCNF cycle4

/-- `C₄`'s sequential exact-one circuit accepts both opposite-edge matchings `[true, false, true,
false]` and `[false, true, false, true]` and rejects adjacent edges `[true, true, false, false]`. -/
example :
    Circuits.Boolean.evalOutput [true, false, true, false]
      cycle4.perfectMatchingCircuit.gates cycle4.perfectMatchingCircuit.outWire = true := by
  decide

example :
    Circuits.Boolean.evalOutput [false, true, false, true]
      cycle4.perfectMatchingCircuit.gates cycle4.perfectMatchingCircuit.outWire = true := by
  decide

example :
    Circuits.Boolean.evalOutput [true, true, false, false]
      cycle4.perfectMatchingCircuit.gates cycle4.perfectMatchingCircuit.outWire = false := by
  decide

/-- Single isolated vertex `[0]` has `0` perfect matchings (`5` Tseitin wires, checked by
`decide`), while the empty graph `[]` has `1` perfect matching (`1` Tseitin wire). -/
def isolated1 : Graph := ⟨[0], []⟩
def emptyGraph : Graph := ⟨[], []⟩

example : Nat.card {M : isolated1.induced.Subgraph // M.IsPerfectMatching} = 0 := by
  rw [← Graph.modelCountOn_toPerfectMatchingCNF]
  decide

example : Nat.card {M : emptyGraph.induced.Subgraph // M.IsPerfectMatching} = 1 := by
  rw [← Graph.modelCountOn_toPerfectMatchingCNF]
  decide

/-! ### 5. Row 4: Fixed-arity finite-domain `#CSP` via one-hot encoding -/

/-- Concrete binary disequality relation over `Fin 3` on `2` variables (`3 * 2 = 6` solutions). -/
def neqSem3 (_ : Unit) (ts : List (Fin 3)) : Bool :=
  match ts with
  | [a, b] => decide (a ≠ b)
  | _ => false

def ternaryNeqCSP : CSP Unit ℕ := [⟨(), [0, 1]⟩]

example : (CSP.toOneHotCNF 3 2 ternaryNeqCSP neqSem3).numVars = 6 := by decide

example :
    (CSP.toOneHotCNF 3 2 ternaryNeqCSP neqSem3).all (fun c => decide (c.length ≤ 3)) = true := by
  decide

example : (CSP.toOneHotCNF 3 2 ternaryNeqCSP neqSem3).modelCount = 6 := by decide

example :
    (CSP.toOneHotDeclaredCNF 3 2 neqSem3 ⟨2, ternaryNeqCSP⟩).formula.modelCountOn
        (Finset.range 6) =
      6 := by
  decide

-- Semantic equivalence (`CSP.eval_toOneHotCNF_iff`) on `ternaryNeqCSP` (`0 < 3`, vars `< 2`):
example :
    (CSP.toOneHotCNF 3 2 ternaryNeqCSP neqSem3).eval
        (fun x => decide (x = 0 ∨ x = 4)) = true ∧
      (∀ τ : ℕ → Fin 1,
        CSP.eval (Rel := Unit) (fun _ _ => false) τ [⟨(), [0]⟩] = false) ∧
      (CSP.toOneHotCNF 1 0 ([⟨(), [0]⟩] : CSP Unit ℕ) fun _ _ => false).eval
        (fun _ => false) = true := by
  refine ⟨?_, fun τ => rfl, ?_⟩
  · refine (CSP.eval_toOneHotCNF_iff (by decide) ternaryNeqCSP neqSem3
      (by decide) _).mpr ⟨fun v => if v = 0 then 0 else 1, by decide, fun v hv a => ?_⟩
    fin_cases a <;> interval_cases v <;> decide
  · rw [CSP.eval_toOneHotCNF]
    refine ⟨fun v hv => False.elim (Nat.not_lt_zero _ hv), fun c hc ts hlen _ => ?_⟩
    simp only [List.mem_singleton] at hc
    subst hc
    rcases ts with _ | ⟨a, _ | _⟩ <;> simp at hlen
    have : a = 0 := Subsingleton.elim _ _
    subst this
    decide

/-! ### 6. Row 5: Set splitting with subsets of size `≤ k` -/

/-- Ground `{0, 1, 2}` with single hyperedge `[0, 1, 2]` (`k = 3`) has `2^3 - 2 = 6` ordered
splitting bipartitions. -/
def split3 : SetSplittingInstance :=
  { ground := [0, 1, 2], sets := [[0, 1, 2]] }

example : split3.maxSetSizeBool 3 = true := by decide

example : split3.toDeclaredCNF.numVars = 3 := by decide

example : split3.toDeclaredCNF.formula.all (fun c => decide (c.length ≤ 3)) = true := by decide

example : split3.toDeclaredCNF.formula.modelCountOn (Finset.range 3) = 6 := by decide

example : split3.count = 6 := by
  have hv : split3.Valid := (split3.validBool_eq_true_iff).mp (by decide)
  rw [← SetSplittingInstance.modelCountOn_toDeclaredCNF hv]
  decide

-- `SetSplitting.check` enforces `A ⊆ x.ground`: accepts valid ground subsets, rejects out-of-ground
-- witnesses on NO-instances and on YES-instances, and rejects nonempty witnesses on empty ground.
example :
    SetSplitting.check split3 [0] = true ∧
      SetSplitting.verifier (split3, [true, false, false]) = true ∧
      SetSplitting.check ⟨[1], [[1, 2]]⟩ [2] = false ∧
      SetSplitting.check split3 [0, 99] = false ∧
      SetSplitting.check ⟨[], []⟩ [0] = false ∧
      SetSplitting.check ⟨[], []⟩ [] = true := by
  decide

example : (⟨[1], [[1, 2]]⟩ : SetSplittingInstance) ∉ SetSplitting := by
  rintro ⟨A, hAU, hsp⟩
  obtain ⟨⟨u, hu, huA⟩, ⟨v, hv, hvU, hvA⟩⟩ := hsp [1, 2] (by simp)
  have hu1 : u = 1 := by simpa using hAU u huA
  have hv1 : v = 1 := by simpa using hvU
  exact hvA (hv1 ▸ hu1 ▸ huA)

-- Universal out-of-ground rejection and unconditional soundness for `SetSplitting.check`.
example (x : SetSplittingInstance) (A : List ℕ) {u : ℕ} (hu : u ∈ A) (hnot : u ∉ x.ground) :
    SetSplitting.check x A = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [SetSplitting.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact hnot (h.1 u hu)

example (x : SetSplittingInstance) (A : List ℕ) (h : SetSplitting.check x A = true) :
    x ∈ SetSplitting := by
  simp only [SetSplitting.check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  exact ⟨A.toFinset, fun v hv => h.1 v (List.mem_toFinset.mp hv), fun s hs => by
    obtain ⟨⟨u, hu, huA⟩, ⟨v, hv, hvU, hvA⟩⟩ := h.2 s hs
    exact ⟨⟨u, hu, List.mem_toFinset.mpr huA⟩, ⟨v, hv, hvU, mt List.mem_toFinset.mp hvA⟩⟩⟩

/-! ### 7. Row 6: Constant-locality Boolean map preimage bijection -/

/-- `2`-local map `(x₀, x₁) ↦ [x₀ && x₁]` targeting `[false]` (`3` preimages out of `4`). -/
def andLocalMap : LocalMap :=
  ⟨2, [⟨[0, 1], [[true, true]]⟩]⟩

example : andLocalMap.Valid 2 = true := by decide

example :
    (LocalMap.toDeclaredCNF 2 (andLocalMap, [false])).formula.modelCountOn (Finset.range 2) =
      3 := by
  decide

noncomputable example :
    {σ : Finset.range 2 → Bool //
      (LocalMap.toDeclaredCNF 2 (andLocalMap, [false])).formula.eval
        (fun v => if hv : v ∈ Finset.range 2 then σ ⟨v, hv⟩ else false) = true} ≃
      {σ : Finset.range 2 → Bool //
        andLocalMap.eval (fun v => if hv : v ∈ Finset.range 2 then σ ⟨v, hv⟩ else false) =
          [false]} :=
  LocalMap.preimageDeclaredEquiv (k := 2) (q := (andLocalMap, [false])) (by decide)

/-! ### 8. General `#2SAT` `#P`-completeness and runtime transfer endpoints -/

/-- A concrete `3`-clause `(x₀ ∨ x₁ ∨ x₂)` compiles via `clauseWeightTwoSAT` to pure width-`≤ 2`
formulas with `P(1) = SharpTwoSAT (clauseWeightTwoSAT φ 0) = 8` and
`P(2) = SharpTwoSAT (clauseWeightTwoSAT φ 1) = 9`, recovering
`P(0) = 2 * 8 - 9 = 7 = φ.modelCount`. -/
def single3Clause : CNF ℕ := [[(0, true), (1, true), (2, true)]]

example : (clauseWeightTwoSAT single3Clause 0).all (fun c => decide (c.length ≤ 2)) = true := by
  decide

example : (clauseWeightTwoSAT single3Clause 1).all (fun c => decide (c.length ≤ 2)) = true := by
  decide

-- The queried formulas are not monotone: they contain negated literals, so this reduction does
-- not give hardness of monotone `#2SAT`.
example :
    (clauseWeightTwoSAT single3Clause 0).any (fun c => c.any fun l => !l.2) = true := by
  decide

example : SharpTwoSAT (clauseWeightTwoSAT single3Clause 0) = 8 := by decide

example : SharpTwoSAT (clauseWeightTwoSAT single3Clause 1) = 9 := by decide

example :
    2 * SharpTwoSAT (clauseWeightTwoSAT single3Clause 0) -
      SharpTwoSAT (clauseWeightTwoSAT single3Clause 1) = single3Clause.modelCount := by
  decide

-- An empty clause makes the two counts equal, even with no source variables.
/-- info: (2, 2) -/
#guard_msgs in
#eval
  let φ : CNF ℕ := [[]]
  (SharpTwoSAT (SharpTwoSATParity.parityQuery φ false),
    SharpTwoSAT (SharpTwoSATParity.parityQuery φ true))

-- The two occurrences of variable 7 still represent one assignment bit.
/-- info: (4, 3) -/
#guard_msgs in
#eval
  let φ : CNF ℕ := [[(7, true), (7, true)]]
  (SharpTwoSAT (SharpTwoSATParity.parityQuery φ false),
    SharpTwoSAT (SharpTwoSATParity.parityQuery φ true))

-- Strict `module`-boundary evaluation checks for the three `CNF` graph counting bijections:
section GraphCountingEquivChecks

example {V : Type*} [DecidableEq V] {vs : List V} {es : List (V × V)}
    {G : SimpleGraph {v : V // v ∈ vs}}
    (hG : ∀ (u w : {v : V // v ∈ vs}), G.Adj u w ↔
      u.val ≠ w.val ∧ ((u.val, w.val) ∈ es ∨ (w.val, u.val) ∈ es))
    (σ : {σ : vs.toFinset → Bool //
      (CNF.indepSetCNF vs es).eval (fun v => if hv : v ∈ vs.toFinset then σ ⟨v, hv⟩ else false) =
        true})
    (S : {S : Finset {v : V // v ∈ vs} // G.IsIndepSet (S : Set {v : V // v ∈ vs})})
    (u : {v : V // v ∈ vs}) (v : vs.toFinset) :
    (u ∈ (CNF.indepSetCNFEquiv hG σ).val ↔
        σ.val ⟨u.val, List.mem_toFinset.mpr u.property⟩ = true) ∧
      (((CNF.indepSetCNFEquiv hG).symm S).val v = true ↔
        ⟨v.val, List.mem_toFinset.mp v.property⟩ ∈ S.val) := by
  simp

example {V : Type*} [DecidableEq V] {q : ℕ} {vs : List V} {es : List (V × V)}
    {G : SimpleGraph {v : V // v ∈ vs}}
    (hG : ∀ (u w : {v : V // v ∈ vs}), G.Adj u w ↔
      u.val ≠ w.val ∧ ((u.val, w.val) ∈ es ∨ (w.val, u.val) ∈ es))
    (σ : {σ : (vs.toFinset ×ˢ Finset.range q : Finset (V × ℕ)) → Bool //
      (CNF.coloringCNF q vs es).eval
        (fun p => if hp : p ∈ vs.toFinset ×ˢ Finset.range q then σ ⟨p, hp⟩ else false) =
          true})
    (C : G.Coloring (Fin q)) (u : {v : V // v ∈ vs}) (c : ℕ) (hc : c < q)
    (p : (vs.toFinset ×ˢ Finset.range q : Finset (V × ℕ))) :
    ((CNF.coloringCNFEquiv hG σ u).val = c ↔
        σ.val ⟨(u.val, c),
          Finset.mem_product.mpr ⟨List.mem_toFinset.mpr u.property, Finset.mem_range.mpr hc⟩⟩ =
          true) ∧
      (((CNF.coloringCNFEquiv hG).symm C).val p = true ↔
        p.val.2 =
          (C ⟨p.val.1, List.mem_toFinset.mp (Finset.mem_product.mp p.property).1⟩).val) :=
  ⟨by simpa [Fin.ext_iff] using CNF.coloringCNFEquiv_apply_eq_iff hG σ u ⟨c, hc⟩, by simp⟩

example {V : Type*} [DecidableEq V] (U : Finset V) (sets : List (List V))
    (hsets : ∀ s ∈ sets, ∀ x ∈ s, x ∈ U)
    (σ : {σ : U → Bool //
      (CNF.setSplittingCNF sets).eval (fun v => if hv : v ∈ U then σ ⟨v, hv⟩ else false) = true})
    (P : {P : Finset V × Finset V //
      P.1 ∪ P.2 = U ∧ Disjoint P.1 P.2 ∧
        ∀ s ∈ sets, (∃ x ∈ s, x ∈ P.1) ∧ (∃ y ∈ s, y ∈ P.2)})
    {v w : V} (hv : v ∈ U) (hw : w ∉ U) (x : U) :
    (v ∈ (CNF.setSplittingCNFEquiv U sets hsets σ).val.1 ↔ σ.val ⟨v, hv⟩ = true) ∧
      (v ∈ (CNF.setSplittingCNFEquiv U sets hsets σ).val.2 ↔ σ.val ⟨v, hv⟩ = false) ∧
      (w ∉ (CNF.setSplittingCNFEquiv U sets hsets σ).val.1 ∧
        w ∉ (CNF.setSplittingCNFEquiv U sets hsets σ).val.2) ∧
      (((CNF.setSplittingCNFEquiv U sets hsets).symm P).val x = true ↔ x.val ∈ P.val.1) := by
  simp [hv, hw]

/-- External `module` checks for `Graph.indepSetCNFEquiv`: forward membership
(`mem_indepSetCNFEquiv_val`) and inverse evaluation (`indepSetCNFEquiv_symm_apply_val`) on
`path3`. -/
example :
    let σ : {σ : path3.vertices.toFinset → Bool //
        path3.toIndepSetCNF.eval
          (fun v => if hv : v ∈ path3.vertices.toFinset then σ ⟨v, hv⟩ else false) = true} :=
      ⟨fun v => decide (v.val = 0 ∨ v.val = 2), by decide⟩
    let S₁ : {S : Finset {v : ℕ // v ∈ path3.vertices} //
        path3.induced.IsIndepSet (S : Set {v : ℕ // v ∈ path3.vertices})} :=
      ⟨{⟨1, by decide⟩}, by simp⟩
    (⟨0, by decide⟩ ∈ (path3.indepSetCNFEquiv σ).val ∧
      ⟨1, by decide⟩ ∉ (path3.indepSetCNFEquiv σ).val ∧
      ⟨2, by decide⟩ ∈ (path3.indepSetCNFEquiv σ).val) ∧
    (((path3.indepSetCNFEquiv).symm S₁).val ⟨1, by decide⟩ = true ∧
      ((path3.indepSetCNFEquiv).symm S₁).val ⟨0, by decide⟩ = false) := by
  intro σ S₁
  exact ⟨by simp [σ], by simp [S₁]⟩

/-- External `module` checks for `Graph.coloringCNFEquiv`: forward colouring decoding
(`coloringCNFEquiv_apply_eq_iff`) and inverse one-hot encoding (`coloringCNFEquiv_symm_apply_val`)
on `edgeGraph` with `3` colours. -/
example :
    let σ : {σ : Finset.range (3 * edgeGraph.distinctVertices.length) → Bool //
        (edgeGraph.toColoringCNF 3).eval
          (fun k =>
            if hk : k ∈ Finset.range (3 * edgeGraph.distinctVertices.length) then σ ⟨k, hk⟩
            else false) = true} :=
      ⟨fun k => decide (k.val = 1 ∨ k.val = 5), by decide⟩
    let C : edgeGraph.induced.Coloring (Fin 3) :=
      SimpleGraph.Coloring.mk (fun v => if v.val = 0 then 1 else 2) fun {u v} h => by
        have huv := (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mp h
        rcases u with ⟨u, hu⟩
        rcases v with ⟨v, hv⟩
        simp only [edgeGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact False.elim (huv.1 rfl)
        · simp
        · simp
        · exact False.elim (huv.1 rfl)
    (edgeGraph.coloringCNFEquiv 3 σ ⟨0, by decide⟩ = 1 ∧
      edgeGraph.coloringCNFEquiv 3 σ ⟨1, by decide⟩ = 2) ∧
    (((edgeGraph.coloringCNFEquiv 3).symm C).val ⟨1, by decide⟩ = true ∧
      ((edgeGraph.coloringCNFEquiv 3).symm C).val ⟨0, by decide⟩ = false ∧
      ((edgeGraph.coloringCNFEquiv 3).symm C).val ⟨5, by decide⟩ = true) := by
  intro σ C
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [Graph.coloringCNFEquiv_apply_eq_iff, σ]
    decide
  · simp only [Graph.coloringCNFEquiv_apply_eq_iff, σ]
    decide
  · simp only [Graph.coloringCNFEquiv_symm_apply_val]
    decide
  · simp only [Graph.coloringCNFEquiv_symm_apply_val]
    decide
  · simp only [Graph.coloringCNFEquiv_symm_apply_val]
    decide

/-- Non-tautological external `module` checks for `Graph.perfectMatchingCNFEquiv` on `cycle4`:
an explicit standalone CNF model `σ` from `[true, false, true, false]` decodes to matching
`{(0, 1), (2, 3)}` (positive and negative adjacency), and an independent matching
`M = {(1, 2), (3, 0)}` encodes both selected (`true`) and unselected (`false`) edge wires. -/
example :
    let σ : {σ : Finset.range
        (cycle4.edgeList.length + cycle4.perfectMatchingCircuit.gates.length) → Bool //
        cycle4.toPerfectMatchingCNF.eval
          (fun w =>
            if hw : w ∈ Finset.range
                (cycle4.edgeList.length + cycle4.perfectMatchingCircuit.gates.length) then
              σ ⟨w, hw⟩
            else false) = true} :=
      ⟨fun w => (Circuits.evalCode Circuits.Boolean.interpretation false
          [true, false, true, false] cycle4.perfectMatchingCircuit.gates).getD w.val false,
        by decide⟩
    let Msub : cycle4.induced.Subgraph :=
      { verts := Set.univ
        Adj := fun u v =>
          (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) ∨
          (u.val = 3 ∧ v.val = 0) ∨ (u.val = 0 ∧ v.val = 3)
        adj_sub := by
          intro u v h
          refine (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr ⟨?_, ?_⟩
          · intro heq
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              simp [cycle4, h1, h2]
        edge_vert := fun {_ _} _ => Set.mem_univ _
        symm := ⟨fun u v h => by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]⟩ }
    let hM : Msub.IsPerfectMatching := by
      refine SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun u => ?_
      rcases u with ⟨u, hu⟩
      have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by simpa [cycle4] using hu
      rcases hu' with rfl | rfl | rfl | rfl
      · refine ⟨⟨3, by decide⟩, by simp [Msub], fun w hw => Subtype.ext ?_⟩
        rcases w with ⟨w, _⟩; dsimp only [Msub] at hw; simp only at hw ⊢; omega
      · refine ⟨⟨2, by decide⟩, by simp [Msub], fun w hw => Subtype.ext ?_⟩
        rcases w with ⟨w, _⟩; dsimp only [Msub] at hw; simp only at hw ⊢; omega
      · refine ⟨⟨1, by decide⟩, by simp [Msub], fun w hw => Subtype.ext ?_⟩
        rcases w with ⟨w, _⟩; dsimp only [Msub] at hw; simp only at hw ⊢; omega
      · refine ⟨⟨0, by decide⟩, by simp [Msub], fun w hw => Subtype.ext ?_⟩
        rcases w with ⟨w, _⟩; dsimp only [Msub] at hw; simp only at hw ⊢; omega
    let M : {M : cycle4.induced.Subgraph // M.IsPerfectMatching} := ⟨Msub, hM⟩
    have h0 : 0 < cycle4.edgeList.length := by decide
    have h1 : 1 < cycle4.edgeList.length := by decide
    ((cycle4.perfectMatchingCNFEquiv σ).val.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
      ¬ (cycle4.perfectMatchingCNFEquiv σ).val.Adj ⟨1, by decide⟩ ⟨2, by decide⟩) ∧
    (((cycle4.perfectMatchingCNFEquiv).symm M).val
        ⟨1, Finset.mem_range.mpr (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))⟩ = true ∧
      ((cycle4.perfectMatchingCNFEquiv).symm M).val
        ⟨0, Finset.mem_range.mpr (Nat.lt_of_lt_of_le h0 (Nat.le_add_right _ _))⟩ = false) := by
  intro σ Msub hM M h0 h1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [σ, Graph.perfectMatchingCNFEquiv_apply_adj]
    refine ⟨(Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr (by decide),
      0, by decide, Or.inl (by decide), by decide⟩
  · simp only [σ, Graph.perfectMatchingCNFEquiv_apply_adj, not_and, not_exists]
    intro _ i hi hpair hbit
    have hil : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      have : i < 4 := hi
      omega
    rcases hil with rfl | rfl | rfl | rfl <;> revert hpair hbit <;> decide
  · rw [Graph.perfectMatchingCNFEquiv_symm_apply_lt cycle4 M h1,
      show cycle4.edgeList.getD 1 (0, 0) = (1, 2) by decide]
    exact ⟨by decide, by decide, by simp [M, Msub]⟩
  · rw [Bool.eq_false_iff, ne_eq, Graph.perfectMatchingCNFEquiv_symm_apply_lt cycle4 M h0,
      show cycle4.edgeList.getD 0 (0, 0) = (0, 1) by decide]
    rintro ⟨_, _, h⟩
    simp [M, Msub] at h

end GraphCountingEquivChecks

end Cslib.Complexity.Tests.CountingReductions
