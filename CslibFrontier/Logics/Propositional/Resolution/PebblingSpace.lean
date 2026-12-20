/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Pebbling.BlackWhitePyramid
public import CslibFrontier.Logics.Propositional.Resolution.Space
public import CslibFrontier.Logics.Propositional.Resolution.SpaceWidth
public import Mathlib.Data.Fintype.Prod
import CslibFrontier.Foundations.Relation.TopologicalOrder
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Combinatorics.Hall.Finite

/-!
# Resolution clause space vs. width via XOR-pebbling contradictions

For a finite directed graph `G : Digraph V` with distinguished sink `t : V`, the **XOR-pebbling
contradiction** `Cslib.Logic.PL.CNF.PebblingSpace.xorPebbling G t` (`Peb_G[⊕_2]`) introduces two
Boolean variables `(v, false)` and `(v, true)` per vertex `v`, representing the vertex value
`xorVal σ v := xor (σ (v, false)) (σ (v, true))`. Its clauses encode:

* for every vertex `v`, if every predecessor `u` of `v` has `xorVal σ u = true`, then
  `xorVal σ v = true` (in particular, every source has `xorVal σ v = true`);
* the sink `t` has `xorVal σ t = false`.

Following Ben-Sasson and Nordström ([BenSassonNordstrom2011]; [Nordstrom2013];
[Nordstrom2015Survey]; [BussNordstrom2021]),
this file proves that Resolution clause space on `xorPebbling G t` is lower-bounded linearly by the
visiting black-white pebbling price `Cslib.Pebbling.blackWhitePebblingPrice G t`, and combines this
directly with Klawe's exact pyramid black-white pebbling price ([Klawe1985],
`CslibFrontier.Computability.Pebbling.BlackWhitePyramid`) to separate Resolution clause space from
Resolution width and size unconditionally (showing Atserias–Dalmau's inequality
`Cslib.Logic.PL.CNF.RefutableInSpace.refutableInWidth` [AtseriasDalmau2008] cannot be reversed):

1. **Constant-width, linear-size refutations**
   (`Cslib.Logic.PL.CNF.PebblingSpace.refutableInWidth_xorPebbling`,
   `Cslib.Logic.PL.CNF.PebblingSpace.refutableInSize_xorPebbling`): on every finite well-founded
   digraph `G` of maximum in-degree at most `d`, `xorPebbling G t` has a Resolution refutation of
   width at most `2 * (d + 1)` and at most `(8 * 2 ^ d - 6) * |V| + 5` lines (`width ≤ 6` and
   `≤ 26 * |V| + 5` lines for fan-in `≤ 2`, such as `Cslib.Pebbling.pyramid h`).
2. **Hall-support variable-space bound** (`supportVars_card_le`): for any clause configuration `M`
   over `V × Bool`, the maximum-excess vertex support `supportVars M` satisfies
   `(supportVars M).card ≤ M.card` and determines realizability (`realizes_iff_core`), proved
   directly via Hall's marriage theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`).
3. **Clause space to black-white pebbling**
   (`Cslib.Logic.PL.CNF.PebblingSpace.blackWhitePebblable_of_refutableInSpace_xorPebbling`,
   `Cslib.Logic.PL.CNF.PebblingSpace.blackWhitePebblingPrice_le_of_refutableInSpace_xorPebbling`):
   combining the Hall projection with a three-rule non-tautological Horn extraction along the
   refutation and a time-reversed active-set simulation produces a visiting black-white pebbling of
   `(G, t)` using at most `2 * s + d + 2` pebbles from any clause-space-`s` Resolution refutation
   of `xorPebbling G t`.
4. **Unconditional `Ω(√N)` clause-space vs. width-`6` and linear-size separation on pyramids**
   (`Cslib.Logic.PL.CNF.PebblingSpace.le_clauseSpace_xorPebbling_pyramid`,
   `Cslib.Logic.PL.CNF.PebblingSpace.exists_resolution_width_size_space_separation`): on
   `Cslib.Pebbling.pyramid h` (`N = (h + 1) * (h + 2)` variables), `xorPebbling` is a `6`-CNF
   refutable in Resolution width `6` and at most `13 * N + 5` lines, yet every Resolution
   refutation requires clause space `s` satisfying `(h + 1) / 2 ≤ 2 * s + 2` (and hence
   `h ≤ 4 * s + 4` and `N ≤ (4 * s + 6) ^ 2`).

## Main definitions

* `Cslib.Logic.PL.CNF.RefutableInSpaceAndTime`: simultaneous clause-space and length refutability.
* `Cslib.Pebbling.BWMove.vertex`, `Cslib.Pebbling.ChunkedBWPebbling`: footprint-bounded chunked
  visiting black-white pebbling.
* `Cslib.Logic.PL.CNF.PebblingSpace.xorVal`: the XOR value `xor (σ (v, false)) (σ (v, true))`.
* `Cslib.Logic.PL.CNF.PebblingSpace.xorPebbling`: the XOR-pebbling contradiction `Peb_G[⊕_2]`.

## Main results

* `Cslib.Logic.PL.CNF.PebblingSpace.eval_xorPebbling_eq_true_iff`,
  `Cslib.Logic.PL.CNF.PebblingSpace.not_satisfiable_xorPebbling`: semantics and unsatisfiability.
* `Cslib.Logic.PL.CNF.PebblingSpace.width_le_of_mem_xorPebbling`,
  `Cslib.Logic.PL.CNF.PebblingSpace.refutableInWidth_xorPebbling`,
  `Cslib.Logic.PL.CNF.PebblingSpace.refutableInSize_xorPebbling`,
  `Cslib.Logic.PL.CNF.PebblingSpace.refutableInSpace_xorPebbling_of_blackPebblable`: bounded-width,
  linear-size, and black-pebbling-space Resolution upper bounds on bounded-in-degree DAGs.
* `Cslib.Logic.PL.CNF.PebblingSpace.chunkedBWPebbling_of_refutableInSpaceAndTime_xorPebbling`,
  `Cslib.Logic.PL.CNF.PebblingSpace.blackWhitePebblable_of_refutableInSpace_xorPebbling`,
  `Cslib.Logic.PL.CNF.PebblingSpace.blackWhitePebblingPrice_le_of_refutableInSpace_xorPebbling`:
  footprint-bounded chunked and linear reductions from Resolution clause space of `Peb_G[⊕_2]` to
  black-white pebbling of `(G, t)`.
* `Cslib.Logic.PL.CNF.PebblingSpace.le_clauseSpace_xorPebbling_pyramid`,
  `Cslib.Logic.PL.CNF.PebblingSpace.exists_resolution_width_size_space_separation`: unconditional
  `Ω(√N)` clause-space vs. width-`6` and linear-size separation on pyramids.

## References

* [A. Atserias, V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
* [E. Ben-Sasson, J. Nordström, *Understanding Space in Proof Complexity: Separations and
  Trade-offs via Substitutions*][BenSassonNordstrom2011]
* [S. R. Buss, J. Nordström, *Proof complexity and SAT solving*][BussNordstrom2021]
* [J. L. Esteban, J. Torán, *Space bounds for resolution*][EstebanToran2001]
* [M. M. Klawe, *A tight bound for black and white pebbles on the pyramid*][Klawe1985]
* [J. Nordström, *Pebble games, proof complexity, and time-space trade-offs*][Nordstrom2013]
* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey]
-/

public section

namespace Cslib.Logic.PL.CNF

open Cslib.Logic.PL

section SpaceAndTime

variable {V : Type*} [DecidableEq V]

/-- `φ` admits a Resolution refutation in clause space at most `s` and configuration-move length at
most `L`. -/
@[expose] def RefutableInSpaceAndTime (φ : CNF V) (s L : ℕ) : Prop :=
  ∃ (ms : List (ConfigMove V)) (M : Finset (Clause V)),
    (φ.configLTS s).MTr ∅ ms M ∧ [] ∈ M ∧ ms.length ≤ L

/-- A space-and-time bounded Resolution refutation forgets its length bound to yield
`RefutableInSpace`. -/
theorem RefutableInSpaceAndTime.refutableInSpace {φ : CNF V} {s L : ℕ}
    (h : φ.RefutableInSpaceAndTime s L) : φ.RefutableInSpace s :=
  let ⟨ms, M, hrun, hnil, _⟩ := h
  ⟨ms, M, hrun, hnil⟩

/-- Monotonicity of `RefutableInSpaceAndTime` in both clause space `s` and length `L`. -/
theorem RefutableInSpaceAndTime.mono {φ : CNF V} {s₁ s₂ L₁ L₂ : ℕ} (hs : s₁ ≤ s₂) (hl : L₁ ≤ L₂)
    (h : φ.RefutableInSpaceAndTime s₁ L₁) : φ.RefutableInSpaceAndTime s₂ L₂ := by
  obtain ⟨ms, M, hrun, hnil, hlen⟩ := h
  exact ⟨ms, M, configLTS_mTr_mono hs hrun, hnil, hlen.trans hl⟩

end SpaceAndTime

end Cslib.Logic.PL.CNF

namespace Cslib.Pebbling

section ChunkedPebbling

/-- Vertex touched by a single black-white pebbling move. -/
@[expose] def BWMove.vertex {V : Type*} : BWMove V → V
  | .placeBlack v | .removeBlack v | .placeWhite v | .removeWhite v => v

/-- Visiting black-white pebbling partitioned into at most `chunkCount` contiguous chunks where
each chunk only touches vertices from a set of cardinality at most `chunkSupport`. -/
@[expose] def ChunkedBWPebbling {V : Type*} [DecidableEq V] (G : Digraph V)
    (pebbleBudget chunkSupport chunkCount : ℕ) (t : V) : Prop :=
  ∃ chunks : List (List (BWMove V)),
    chunks.length ≤ chunkCount ∧
    (∀ ch ∈ chunks, ∃ S : Finset V, S.card ≤ chunkSupport ∧ ∀ m ∈ ch, m.vertex ∈ S) ∧
    ∃ (ms₁ ms₂ : List (BWMove V)) (C : BWConfig V),
      ms₁ ++ ms₂ = chunks.flatten ∧
      (blackWhitePebbleGame G pebbleBudget).MTr .empty ms₁ C ∧
      t ∈ C.pebbles ∧
      (blackWhitePebbleGame G pebbleBudget).MTr C ms₂ .empty

end ChunkedPebbling

end Cslib.Pebbling

namespace Cslib.Logic.PL.CNF.PebblingSpace

open Cslib.Pebbling Cslib.Logic.PL
open Cslib.ForMathlib.Relation.Acyclic (exists_maximal_mem)

/-! ### 1. XOR-pebbling contradictions `Peb_G[⊕_2]` -/

section Definition

variable {V : Type*}

/-- Vertex XOR value `σ (v, false) ⊕ σ (v, true)`. -/
@[expose] def xorVal (σ : V × Bool → Bool) (v : V) : Bool :=
  xor (σ (v, false)) (σ (v, true))

/-- Two-literal clause `[((u, false), !a), ((u, true), a)]`, falsified iff
`σ (u, false) = a` and `σ (u, true) = !a` (one of the two realizations of `xorVal σ u = true`). -/
@[expose] def xorTrueClause (u : V) (a : Bool) : Clause (V × Bool) :=
  [((u, false), !a), ((u, true), a)]

/-- Two-literal clause `[((v, false), !b), ((v, true), !b)]`, falsified iff
`σ (v, false) = b` and `σ (v, true) = b` (one of the two realizations of `xorVal σ v = false`). -/
@[expose] def xorFalseClause (v : V) (b : Bool) : Clause (V × Bool) :=
  [((v, false), !b), ((v, true), !b)]

/-- CNF expansion of `(∀ u ∈ us, xorVal σ u = true) → tail`: prepends both choices
`xorTrueClause u false` and `xorTrueClause u true` for each `u ∈ us`. -/
@[expose] def xorFan : List V → Clause (V × Bool) → CNF (V × Bool)
  | [], tail => [tail]
  | u :: us, tail =>
      xorFan us (xorTrueClause u false ++ tail) ++
      xorFan us (xorTrueClause u true ++ tail)

/-- Propagation (or source, when `us = []`) clauses for vertex `v` with predecessor list `us`. -/
private def vertexClauses (us : List V) (v : V) : CNF (V × Bool) :=
  xorFan us (xorFalseClause v false) ++ xorFan us (xorFalseClause v true)

/-- Sink clauses forcing `xorVal σ t = false`. -/
private def sinkClauses (t : V) : CNF (V × Bool) :=
  [xorTrueClause t false, xorTrueClause t true]

/-- The **XOR-pebbling contradiction** `Peb_G[⊕_2]` on a finite digraph `G : Digraph V` with
distinguished sink `t : V`. -/
noncomputable def xorPebbling [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (t : V) : CNF (V × Bool) :=
  sinkClauses t ++
    (Finset.univ : Finset V).toList.flatMap fun v =>
      vertexClauses (Finset.univ.filter (G.Adj · v)).toList v

/-- Both sink clauses `xorTrueClause t b` belong to `xorPebbling G t`. -/
theorem xorTrueClause_mem_xorPebbling [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (t : V) (b : Bool) : xorTrueClause t b ∈ xorPebbling G t := by
  cases b
  · exact List.mem_append_left _ List.mem_cons_self
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Every clause of `xorFan us (xorFalseClause v b)`, where `us` is the predecessor list of `v`,
belongs to `xorPebbling G t`. -/
theorem mem_xorPebbling_of_mem_xorFan [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (t v : V) (b : Bool) {c : Clause (V × Bool)}
    (hc : c ∈ xorFan (Finset.univ.filter (G.Adj · v)).toList (xorFalseClause v b)) :
    c ∈ xorPebbling G t :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨v, Finset.mem_toList.2 (Finset.mem_univ v),
    match b with
    | false => List.mem_append_left _ hc
    | true => List.mem_append_right _ hc⟩)

private theorem mem_xorTrueClause_fst {u : V} {a : Bool} {l : Literal (V × Bool)}
    (hl : l ∈ xorTrueClause u a) : l.1.1 = u := by
  simp only [xorTrueClause, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> rfl

private theorem mem_xorFalseClause_fst {v : V} {b : Bool} {l : Literal (V × Bool)}
    (hl : l ∈ xorFalseClause v b) : l.1.1 = v := by
  simp only [xorFalseClause, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> rfl

private theorem eval_xorTrueClause_both {σ : V × Bool → Bool} {u : V} :
    ((xorTrueClause u false).eval σ = true ∧ (xorTrueClause u true).eval σ = true) ↔
      xorVal σ u = false := by
  simp only [xorTrueClause, xorVal, Clause.eval, Literal.eval, List.any_cons, List.any_nil,
    Bool.or_false]
  cases σ (u, false) <;> cases σ (u, true) <;> decide

private theorem eval_xorFalseClause_both {σ : V × Bool → Bool} {v : V} :
    ((xorFalseClause v false).eval σ = true ∧ (xorFalseClause v true).eval σ = true) ↔
      xorVal σ v = true := by
  simp only [xorFalseClause, xorVal, Clause.eval, Literal.eval, List.any_cons, List.any_nil,
    Bool.or_false]
  cases σ (v, false) <;> cases σ (v, true) <;> decide

private theorem eval_xorTrueClause_of_false {σ : V × Bool → Bool} {u : V} (a : Bool)
    (h : xorVal σ u = false) : (xorTrueClause u a).eval σ = true := by
  have hb := eval_xorTrueClause_both.2 h
  cases a <;> simp [hb]

private theorem exists_eval_xorTrueClause_false {σ : V × Bool → Bool} {u : V}
    (h : xorVal σ u = true) : ∃ a : Bool, (xorTrueClause u a).eval σ = false := by
  cases h0 : (xorTrueClause u false).eval σ
  · exact ⟨false, h0⟩
  · cases h1 : (xorTrueClause u true).eval σ
    · exact ⟨true, h1⟩
    · exact absurd (eval_xorTrueClause_both.1 ⟨h0, h1⟩) (by rw [h]; decide)

private theorem eval_xorFan_eq_true_iff {σ : V × Bool → Bool} :
    ∀ (us : List V) (tail : Clause (V × Bool)),
      (xorFan us tail).eval σ = true ↔
        ((∀ u ∈ us, xorVal σ u = true) → tail.eval σ = true)
  | [], tail => by simp [xorFan, CNF.eval]
  | u :: us, tail => by
    rw [xorFan, CNF.eval_append, Bool.and_eq_true, eval_xorFan_eq_true_iff, eval_xorFan_eq_true_iff]
    constructor
    · rintro ⟨hf, ht⟩ hprev
      obtain ⟨a, ha⟩ := exists_eval_xorTrueClause_false (hprev u List.mem_cons_self)
      have hus := fun w hw => hprev w (List.mem_cons_of_mem _ hw)
      have hfan : (xorTrueClause u a ++ tail).eval σ = true := by
        cases a
        · exact hf hus
        · exact ht hus
      simpa [Clause.eval_append, ha] using hfan
    · intro himp
      have hbranch (a : Bool) (hus : ∀ w ∈ us, xorVal σ w = true) :
          (xorTrueClause u a ++ tail).eval σ = true := by
        rw [Clause.eval_append]
        cases hu : xorVal σ u
        · rw [eval_xorTrueClause_of_false a hu, Bool.true_or]
        · rw [himp (List.forall_mem_cons.2 ⟨hu, hus⟩), Bool.or_true]
      exact ⟨hbranch false, hbranch true⟩

private theorem eval_vertexClauses_eq_true_iff {σ : V × Bool → Bool} (us : List V) (v : V) :
    (vertexClauses us v).eval σ = true ↔
      ((∀ u ∈ us, xorVal σ u = true) → xorVal σ v = true) := by
  rw [vertexClauses, CNF.eval_append, Bool.and_eq_true, eval_xorFan_eq_true_iff,
    eval_xorFan_eq_true_iff, ← eval_xorFalseClause_both]
  grind

/-- **Exact semantics of `xorPebbling G t`**: an assignment `σ` satisfies `xorPebbling G t` iff
`xorVal σ t = false` and `xorVal σ` is upward-closed along edges of `G`. -/
theorem eval_xorPebbling_eq_true_iff [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (t : V)
    (σ : V × Bool → Bool) :
    (xorPebbling G t).eval σ = true ↔
      xorVal σ t = false ∧ ∀ v, (∀ u, G.Adj u v → xorVal σ u = true) → xorVal σ v = true := by
  rw [xorPebbling, CNF.eval_append, Bool.and_eq_true]
  have hsink : (sinkClauses t).eval σ = true ↔ xorVal σ t = false := by
    simp [sinkClauses, CNF.eval, eval_xorTrueClause_both]
  rw [hsink, CNF.eval_eq_true_iff]
  constructor
  · rintro ⟨ht, hall⟩
    refine ⟨ht, fun v hv =>
      (eval_vertexClauses_eq_true_iff (Finset.univ.filter (G.Adj · v)).toList v).1 ?_ fun u hu =>
        hv u (Finset.mem_filter.1 (Finset.mem_toList.1 hu)).2⟩
    exact (CNF.eval_eq_true_iff σ _).2 fun c hc =>
      hall c (List.mem_flatMap.2 ⟨v, Finset.mem_toList.2 (Finset.mem_univ v), hc⟩)
  · rintro ⟨ht, hprop⟩
    refine ⟨ht, fun c hc => ?_⟩
    obtain ⟨v, _, hcv⟩ := List.mem_flatMap.1 hc
    have hvc := (eval_vertexClauses_eq_true_iff (Finset.univ.filter (G.Adj · v)).toList v).2
      fun hus => hprop v fun u huv =>
        hus u (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ u, huv⟩))
    exact (CNF.eval_eq_true_iff σ _).1 hvc c hcv

/-- On every finite well-founded digraph (every finite DAG), `xorPebbling G t` is unsatisfiable. -/
theorem not_satisfiable_xorPebbling [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hwf : WellFounded G.Adj) (t : V) : ¬ (xorPebbling G t).Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨ht, hprop⟩ := (eval_xorPebbling_eq_true_iff G t σ).1 hσ
  have hall : ∀ v, xorVal σ v = true := fun v => hwf.induction v fun w ih => hprop w ih
  exact Bool.noConfusion ((hall t).symm.trans ht)

private theorem length_le_of_mem_xorFan :
    ∀ (us : List V) (tail c : Clause (V × Bool)),
      c ∈ xorFan us tail → c.length ≤ 2 * us.length + tail.length
  | [], tail, c, hc => by
    simp only [xorFan, List.mem_singleton] at hc; subst hc; simp
  | u :: us, tail, c, hc => by
    rcases List.mem_append.1 hc with h | h <;>
      · have := length_le_of_mem_xorFan us _ c h
        simp only [xorTrueClause, List.length_append, List.length_cons, List.length_nil] at this ⊢
        omega

/-- Every clause of `xorPebbling G t` has width at most `2 * (d + 1)` when every vertex of `G` has
in-degree at most `d`. -/
theorem width_le_of_mem_xorPebbling [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v, (Finset.univ.filter (G.Adj · v)).card ≤ d)
    (t : V) {c : Clause (V × Bool)} (hc : c ∈ xorPebbling G t) :
    c.width ≤ 2 * (d + 1) := by
  have hlen : c.length ≤ 2 * (d + 1) := by
    rcases List.mem_append.1 hc with hs | hp
    · simp only [sinkClauses, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> simp [xorTrueClause]
    · obtain ⟨v, _, hcv⟩ := List.mem_flatMap.1 hp
      have hcard : (Finset.univ.filter (G.Adj · v)).toList.length ≤ d := by
        rw [Finset.length_toList]; exact hd v
      rcases List.mem_append.1 hcv with h | h <;>
        · have := length_le_of_mem_xorFan _ _ c h
          simp only [xorFalseClause, List.length_cons, List.length_nil] at this; omega
  exact (List.toFinset_card_le c).trans hlen

end Definition

/-! ### 2. Constant-width and linear-size Resolution refutations of `xorPebbling G t` -/

section UpperBound

variable {V : Type*} [DecidableEq V]

/-- Resolve a clause `c_f` having the same literals as `xorTrueClause u false ++ tail` and a clause
`c_t` having the same literals as `xorTrueClause u true ++ tail` with two unit-XOR clauses
`c₀ ~ xorFalseClause u false` and `c₁ ~ xorFalseClause u true` in 3 Resolution steps, deriving a
clause with the exact same literal set as `tail` (assuming `u` does not occur in `tail`). -/
private theorem resolve_xor_pair_specs {u : V} {tail c_f c_t c₀ c₁ : Clause (V × Bool)}
    (hu : ∀ l ∈ tail, l.1.1 ≠ u)
    (hcf : ∀ l, l ∈ c_f ↔ l ∈ xorTrueClause u false ++ tail)
    (hct : ∀ l, l ∈ c_t ↔ l ∈ xorTrueClause u true ++ tail)
    (hc₀ : ∀ l, l ∈ c₀ ↔ l ∈ xorFalseClause u false)
    (hc₁ : ∀ l, l ∈ c₁ ↔ l ∈ xorFalseClause u true) :
    let r₁ := c_f.resolvent c₁ (u, false)
    let r₂ := c₀.resolvent c_t (u, false)
    let r₃ := r₂.resolvent r₁ (u, true)
    ((u, false), true) ∈ c_f ∧ ((u, false), false) ∈ c₁ ∧
      ((u, false), true) ∈ c₀ ∧ ((u, false), false) ∈ c_t ∧
      ((u, true), true) ∈ r₂ ∧ ((u, true), false) ∈ r₁ ∧
      (∀ l, l ∈ r₁ ↔ l = ((u, true), false) ∨ l ∈ tail) ∧
      (∀ l, l ∈ r₂ ↔ l = ((u, true), true) ∨ l ∈ tail) ∧
      (∀ l, l ∈ r₃ ↔ l ∈ tail) := by
  intro r₁ r₂ r₃
  have h1a : ((u, false), true) ∈ c_f := (hcf _).2 (by simp [xorTrueClause])
  have h1b : ((u, false), false) ∈ c₁ := (hc₁ _).2 (by simp [xorFalseClause])
  have h2a : ((u, false), true) ∈ c₀ := (hc₀ _).2 (by simp [xorFalseClause])
  have h2b : ((u, false), false) ∈ c_t := (hct _).2 (by simp [xorTrueClause])
  have hr₁ : ∀ l, l ∈ r₁ ↔ l = ((u, true), false) ∨ l ∈ tail := fun l => by
    have := hu l
    simp only [r₁, Clause.mem_resolvent, hcf, hc₁, xorTrueClause, xorFalseClause,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    grind
  have hr₂ : ∀ l, l ∈ r₂ ↔ l = ((u, true), true) ∨ l ∈ tail := fun l => by
    have := hu l
    simp only [r₂, Clause.mem_resolvent, hc₀, hct, xorTrueClause, xorFalseClause,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    grind
  have hr₃ : ∀ l, l ∈ r₃ ↔ l ∈ tail := fun l => by
    have := hu l
    simp only [r₃, Clause.mem_resolvent, hr₂, hr₁]
    grind
  exact ⟨h1a, h1b, h2a, h2b, (hr₂ _).2 (Or.inl rfl), (hr₁ _).2 (Or.inl rfl), hr₁, hr₂, hr₃⟩

private theorem resolve_xor_pair {φ : CNF (V × Bool)} {ls : List (Clause (V × Bool))}
    (hls : φ.IsProof ls) {u : V} {tail c_f c_t c₀ c₁ : Clause (V × Bool)}
    (hu : ∀ l ∈ tail, l.1.1 ≠ u)
    (hcf_in : c_f ∈ ls) (hct_in : c_t ∈ ls) (hc₀_in : c₀ ∈ ls) (hc₁_in : c₁ ∈ ls)
    (hcf : ∀ l, l ∈ c_f ↔ l ∈ xorTrueClause u false ++ tail)
    (hct : ∀ l, l ∈ c_t ↔ l ∈ xorTrueClause u true ++ tail)
    (hc₀ : ∀ l, l ∈ c₀ ↔ l ∈ xorFalseClause u false)
    (hc₁ : ∀ l, l ∈ c₁ ↔ l ∈ xorFalseClause u true) :
    ∃ r₁ r₂ r₃ : Clause (V × Bool),
      φ.IsProof (r₃ :: r₂ :: r₁ :: ls) ∧
      (∀ l, l ∈ r₃ ↔ l ∈ tail) ∧
      r₁.width ≤ tail.width + 1 ∧ r₂.width ≤ tail.width + 1 ∧ r₃.width ≤ tail.width := by
  obtain ⟨h1a, h1b, h2a, h2b, h3a, h3b, hr₁, hr₂, hr₃⟩ :=
    resolve_xor_pair_specs hu hcf hct hc₀ hc₁
  let r₁ := c_f.resolvent c₁ (u, false)
  let r₂ := c₀.resolvent c_t (u, false)
  let r₃ := r₂.resolvent r₁ (u, true)
  have hp1 : φ.IsProof (r₁ :: ls) := hls.resolvent (u, false) hcf_in hc₁_in h1a h1b
  have hp2 : φ.IsProof (r₂ :: r₁ :: ls) :=
    hp1.resolvent (u, false) (List.mem_cons_of_mem _ hc₀_in)
      (List.mem_cons_of_mem _ hct_in) h2a h2b
  have hp3 : φ.IsProof (r₃ :: r₂ :: r₁ :: ls) :=
    hp2.resolvent (u, true) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) h3a h3b
  exact ⟨r₁, r₂, r₃, hp3, hr₃,
    Clause.width_le_width_add_one fun l hl => ((hr₁ l).1 hl).symm,
    Clause.width_le_width_add_one fun l hl => ((hr₂ l).1 hl).symm,
    Clause.width_le_width fun l hl => (hr₃ l).1 hl⟩

private theorem width_xorTrueClause_append_le (u : V) (a : Bool) (tail : Clause (V × Bool)) :
    (xorTrueClause u a ++ tail).width ≤ 2 + tail.width := by
  have h2 : (xorTrueClause u a).toFinset.card ≤ 2 :=
    (List.toFinset_card_le _).trans (by simp [xorTrueClause])
  have h1 : (xorTrueClause u a ++ tail).toFinset = (xorTrueClause u a).toFinset ∪ tail.toFinset :=
    List.toFinset_append
  change (xorTrueClause u a ++ tail).toFinset.card ≤ 2 + tail.toFinset.card
  finset_card [h1, h2]

/-- Peel `xorFan us tail` in at most `4 * 2 ^ us.length - 3` new Resolution lines and width at most
`2 * us.length + tail.width`, given unit-XOR pairs for every `u ∈ us`. -/
private theorem peel_xorFan {φ : CNF (V × Bool)} :
    ∀ (us : List V) (tail : Clause (V × Bool)) {ls : List (Clause (V × Bool))},
      φ.IsProof ls → us.Nodup → (∀ u ∈ us, ∀ l ∈ tail, l.1.1 ≠ u) →
      (∀ c ∈ xorFan us tail, c ∈ φ) →
      (∀ u ∈ us, ∃ c₀ ∈ ls, ∃ c₁ ∈ ls,
        (∀ l, l ∈ c₀ ↔ l ∈ xorFalseClause u false) ∧
        (∀ l, l ∈ c₁ ↔ l ∈ xorFalseClause u true)) →
      ∃ M c, φ.IsProof (M ++ ls) ∧ c ∈ M ++ ls ∧ (∀ l, l ∈ c ↔ l ∈ tail) ∧
        M.length ≤ 4 * 2 ^ us.length - 3 ∧
        ∀ d ∈ M, d.width ≤ 2 * us.length + tail.width
  | [], tail, ls, hls, _, _, hsub, _ =>
    ⟨[tail], tail, hls.mem (hsub tail (by simp [xorFan])), List.mem_cons_self, fun _ => Iff.rfl,
      by simp, fun d hd => by simp [List.mem_singleton.1 hd]⟩
  | u :: us, tail, ls, hls, hnd, hdisj, hsub, hpre => by
    obtain ⟨hu_not, hnd_us⟩ := List.nodup_cons.1 hnd
    have hdisj' : ∀ a : Bool, ∀ w ∈ us, ∀ l ∈ xorTrueClause u a ++ tail, l.1.1 ≠ w :=
      fun a w hw l hl => (List.mem_append.1 hl).elim
        (fun h heq => hu_not ((heq.symm.trans (mem_xorTrueClause_fst h)) ▸ hw))
        (hdisj w (List.mem_cons_of_mem _ hw) l)
    obtain ⟨M₁, c_f, hM₁, hcf_in, hcf_eq, hM₁_len, hM₁_w⟩ :=
      peel_xorFan us (xorTrueClause u false ++ tail) hls hnd_us (hdisj' false)
        (fun c hc => hsub c (List.mem_append_left _ hc))
        (fun w hw => hpre w (List.mem_cons_of_mem _ hw))
    obtain ⟨M₂, c_t, hM₂, hct_in, hct_eq, hM₂_len, hM₂_w⟩ :=
      peel_xorFan us (xorTrueClause u true ++ tail) hM₁ hnd_us (hdisj' true)
        (fun c hc => hsub c (List.mem_append_right _ hc))
        (fun w hw => by
          obtain ⟨c₀, h0, c₁, h1, e0, e1⟩ := hpre w (List.mem_cons_of_mem _ hw)
          exact ⟨c₀, List.mem_append_right M₁ h0, c₁, List.mem_append_right M₁ h1, e0, e1⟩)
    obtain ⟨c₀, h0, c₁, h1, e0, e1⟩ := hpre u List.mem_cons_self
    obtain ⟨r₁, r₂, r₃, hp3, hr₃, hw1, hw2, hw3⟩ :=
      resolve_xor_pair hM₂ (hdisj u List.mem_cons_self)
        (List.mem_append_right M₂ hcf_in) hct_in
        (List.mem_append_right M₂ (List.mem_append_right M₁ h0))
        (List.mem_append_right M₂ (List.mem_append_right M₁ h1))
        hcf_eq hct_eq e0 e1
    refine ⟨r₃ :: r₂ :: r₁ :: (M₂ ++ M₁), r₃, by simpa [List.append_assoc] using hp3,
      List.mem_cons_self, hr₃, ?_, ?_⟩
    · simp only [List.length_cons, List.length_append, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ us.length := Nat.one_le_two_pow
      omega
    · intro d hd
      simp only [List.mem_cons, List.mem_append, List.length_cons] at hd ⊢
      rcases hd with rfl | rfl | rfl | hd₂ | hd₁
      · omega
      · omega
      · omega
      · have := hM₂_w d hd₂
        have := width_xorTrueClause_append_le u true tail
        omega
      · have := hM₁_w d hd₁
        have := width_xorTrueClause_append_le u false tail
        omega

private theorem build_xor_pairs_step [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hirrefl : ∀ v, ¬ G.Adj v v) {d n : ℕ} (hd : ∀ v, (Finset.univ.filter (G.Adj · v)).card ≤ d)
    (t : V) {S : Finset V} {v : V} (hvS : v ∈ S)
    (hcl : ∀ u w, G.Adj u w → w ∈ S → u ∈ S)
    {ls : List (Clause (V × Bool))} (hls : (xorPebbling G t).IsProof ls)
    (hpre_S : ∀ w ∈ S.erase v, ∃ c₀ ∈ ls, ∃ c₁ ∈ ls,
      (∀ l, l ∈ c₀ ↔ l ∈ xorFalseClause w false) ∧
      (∀ l, l ∈ c₁ ↔ l ∈ xorFalseClause w true))
    (hls_len : ls.length ≤ (8 * 2 ^ d - 6) * n) (hls_w : ∀ c ∈ ls, c.width ≤ 2 * (d + 1)) :
    ∃ ls', (xorPebbling G t).IsProof ls' ∧
      (∀ w ∈ S, ∃ c₀ ∈ ls', ∃ c₁ ∈ ls',
        (∀ l, l ∈ c₀ ↔ l ∈ xorFalseClause w false) ∧
        (∀ l, l ∈ c₁ ↔ l ∈ xorFalseClause w true)) ∧
      ls'.length ≤ (8 * 2 ^ d - 6) * (n + 1) ∧
      ∀ c ∈ ls', c.width ≤ 2 * (d + 1) := by
  let us := (Finset.univ.filter (G.Adj · v)).toList
  have hus_nd : us.Nodup := Finset.nodup_toList _
  have hus_len : us.length ≤ d := by
    rw [Finset.length_toList]
    exact hd v
  have hus_sub : ∀ u ∈ us, u ∈ S.erase v := fun u hu => by
    have huv : G.Adj u v := (Finset.mem_filter.1 (Finset.mem_toList.1 hu)).2
    exact Finset.mem_erase.2 ⟨fun heq => hirrefl v (heq ▸ huv), hcl u v huv hvS⟩
  have hdisj : ∀ b : Bool, ∀ u ∈ us, ∀ l ∈ xorFalseClause v b, l.1.1 ≠ u := fun b u hu l hl h =>
    hirrefl v ((h.symm.trans (mem_xorFalseClause_fst hl)) ▸
      (Finset.mem_filter.1 (Finset.mem_toList.1 hu)).2)
  have hwf_clause : ∀ b : Bool, (xorFalseClause v b).width ≤ 2 := fun b =>
    (List.toFinset_card_le _).trans (by simp [xorFalseClause])
  obtain ⟨M₀, c₀, hM₀, hc₀_in, hc₀_eq, hM₀_len, hM₀_w⟩ :=
    peel_xorFan us (xorFalseClause v false) hls hus_nd (hdisj false)
      (fun _ hc => mem_xorPebbling_of_mem_xorFan G t v false hc)
      (fun u hu => hpre_S u (hus_sub u hu))
  obtain ⟨M₁, c₁, hM₁, hc₁_in, hc₁_eq, hM₁_len, hM₁_w⟩ :=
    peel_xorFan us (xorFalseClause v true) hM₀ hus_nd (hdisj true)
      (fun _ hc => mem_xorPebbling_of_mem_xorFan G t v true hc)
      (fun u hu => by
        obtain ⟨a₀, ha₀, a₁, ha₁, ea₀, ea₁⟩ := hpre_S u (hus_sub u hu)
        exact ⟨a₀, List.mem_append_right M₀ ha₀, a₁, List.mem_append_right M₀ ha₁, ea₀, ea₁⟩)
  refine ⟨M₁ ++ (M₀ ++ ls), hM₁, fun w hw => ?_, ?_, ?_⟩
  · by_cases hwv : w = v
    · subst hwv
      exact ⟨c₀, List.mem_append_right M₁ hc₀_in, c₁, hc₁_in, hc₀_eq, hc₁_eq⟩
    · obtain ⟨a₀, ha₀, a₁, ha₁, ea₀, ea₁⟩ := hpre_S w (Finset.mem_erase.2 ⟨hwv, hw⟩)
      exact ⟨a₀, List.mem_append_right M₁ (List.mem_append_right M₀ ha₀),
        a₁, List.mem_append_right M₁ (List.mem_append_right M₀ ha₁), ea₀, ea₁⟩
  · have hpow : 2 ^ us.length ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hus_len
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hpos' : 1 ≤ 2 ^ us.length := Nat.one_le_two_pow
    simp only [List.length_append, Nat.mul_add, mul_one]
    omega
  · intro c hc
    simp only [List.mem_append] at hc
    rcases hc with h1 | h0 | hl
    · have := hM₁_w c h1
      have := hwf_clause true
      omega
    · have := hM₀_w c h0
      have := hwf_clause false
      omega
    · exact hls_w c hl

private theorem build_xor_pairs_closed [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hwf : WellFounded G.Adj) {d : ℕ} (hd : ∀ v, (Finset.univ.filter (G.Adj · v)).card ≤ d)
    (t : V) :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      (∀ u v, G.Adj u v → v ∈ S → u ∈ S) →
      ∃ ls, (xorPebbling G t).IsProof ls ∧
        (∀ v ∈ S, ∃ c₀ ∈ ls, ∃ c₁ ∈ ls,
          (∀ l, l ∈ c₀ ↔ l ∈ xorFalseClause v false) ∧
          (∀ l, l ∈ c₁ ↔ l ∈ xorFalseClause v true)) ∧
        ls.length ≤ (8 * 2 ^ d - 6) * n ∧
        ∀ c ∈ ls, c.width ≤ 2 * (d + 1)
  | 0, S, hSc, _ => by
    rw [Finset.card_eq_zero.1 hSc]
    exact ⟨[], .nil, by simp, by simp, by simp⟩
  | n + 1, S, hSc, hcl => by
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨v, hvS, hvmax⟩ := exists_maximal_mem hwf.transGen.irrefl hSne
    have hcl' : ∀ u w, G.Adj u w → w ∈ S.erase v → u ∈ S.erase v := fun u w huw hw => by
      obtain ⟨hwv, hwS⟩ := Finset.mem_erase.1 hw
      exact Finset.mem_erase.2 ⟨fun huv => hvmax w hwS (.single (huv ▸ huw)), hcl u w huw hwS⟩
    obtain ⟨ls, hls, hpre_S, hls_len, hls_w⟩ :=
      build_xor_pairs_closed hwf hd t n (S.erase v)
        (by rw [Finset.card_erase_of_mem hvS, hSc]; rfl) hcl'
    exact build_xor_pairs_step (fun w => hwf.irrefl.irrefl w) hd t hvS hcl hls hpre_S hls_len hls_w

/-- Combined constant-width and linear-size Resolution refutation of `xorPebbling G t` on any
finite well-founded digraph `G` with maximum in-degree at most `d`. -/
theorem exists_refutation_xorPebbling [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hwf : WellFounded G.Adj) {d : ℕ} (hd : ∀ v, (Finset.univ.filter (G.Adj · v)).card ≤ d)
    (t : V) :
    ∃ ls, (xorPebbling G t).IsProof ls ∧ [] ∈ ls ∧
      ls.length ≤ (8 * 2 ^ d - 6) * Fintype.card V + 5 ∧
      ∀ c ∈ ls, c.width ≤ 2 * (d + 1) := by
  obtain ⟨ls, hls, hall, hls_len, hls_w⟩ :=
    build_xor_pairs_closed hwf hd t (Fintype.card V) Finset.univ Finset.card_univ
      (fun u _ _ _ => Finset.mem_univ u)
  obtain ⟨c₀, hc₀_in, c₁, hc₁_in, hc₀_eq, hc₁_eq⟩ := hall t (Finset.mem_univ t)
  have hs0 := xorTrueClause_mem_xorPebbling G t false
  have hs1 := xorTrueClause_mem_xorPebbling G t true
  have hls' : (xorPebbling G t).IsProof (xorTrueClause t true :: xorTrueClause t false :: ls) :=
    (hls.mem hs0).mem hs1
  obtain ⟨r₁, r₂, r₃, hp3, hr₃, hw1, hw2, hw3⟩ :=
    resolve_xor_pair hls' (tail := []) (by simp)
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc₀_in))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc₁_in))
      (by simp) (by simp) hc₀_eq hc₁_eq
  have hr₃_nil : r₃ = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    simpa using (hr₃ l).1 hl
  refine ⟨r₃ :: r₂ :: r₁ :: xorTrueClause t true :: xorTrueClause t false :: ls, hp3,
    hr₃_nil ▸ List.mem_cons_self, by simp only [List.length_cons]; omega, fun c hc => ?_⟩
  simp only [List.mem_cons] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | hcl
  · simp only [Clause.width_nil] at hw3; omega
  · simp only [Clause.width_nil] at hw2; omega
  · simp only [Clause.width_nil] at hw1; omega
  · exact width_le_of_mem_xorPebbling hd t hs1
  · exact width_le_of_mem_xorPebbling hd t hs0
  · exact hls_w c hcl

/-- **Constant-width Resolution upper bound**: `xorPebbling G t` is refutable in width
`2 * (d + 1)` on any finite DAG of maximum in-degree at most `d`. -/
theorem refutableInWidth_xorPebbling [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hwf : WellFounded G.Adj) {d : ℕ} (hd : ∀ v, (Finset.univ.filter (G.Adj · v)).card ≤ d)
    (t : V) : (xorPebbling G t).RefutableInWidth (2 * (d + 1)) := by
  obtain ⟨ls, hls, hnil, -, hw⟩ := exists_refutation_xorPebbling hwf hd t
  exact ⟨ls, hls, hnil, hw⟩

/-- **Linear-size Resolution upper bound**: `xorPebbling G t` is refutable in at most
`(8 * 2 ^ d - 6) * Fintype.card V + 5` lines on any finite DAG of maximum in-degree at most `d`. -/
theorem refutableInSize_xorPebbling [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hwf : WellFounded G.Adj) {d : ℕ} (hd : ∀ v, (Finset.univ.filter (G.Adj · v)).card ≤ d)
    (t : V) : (xorPebbling G t).RefutableInSize ((8 * 2 ^ d - 6) * Fintype.card V + 5) := by
  obtain ⟨ls, hls, hnil, hlen, -⟩ := exists_refutation_xorPebbling hwf hd t
  exact ⟨ls, hls, hnil, hlen⟩

end UpperBound

section BlackPebblingUpperBound

private def HasXorPair {V : Type*} (M : Finset (Clause (V × Bool))) (v : V) : Prop :=
  ∃ c₀ ∈ M, ∃ c₁ ∈ M,
    (∀ l, l ∈ c₀ ↔ l ∈ xorFalseClause v false) ∧
    (∀ l, l ∈ c₁ ↔ l ∈ xorFalseClause v true)

private theorem HasXorPair.mono {V : Type*} {M M' : Finset (Clause (V × Bool))} {v : V}
    (hsub : M ⊆ M') (h : HasXorPair M v) : HasXorPair M' v :=
  let ⟨c₀, h0, c₁, h1, e0, e1⟩ := h
  ⟨c₀, hsub h0, c₁, hsub h1, e0, e1⟩

private theorem resolveXorPairInSpace {V : Type*} [DecidableEq V] (φ : CNF (V × Bool))
    {cap : ℕ} {M : Finset (Clause (V × Bool))} (hM : M.card + 3 ≤ cap)
    {u : V} {tail c_f c_t c₀ c₁ : Clause (V × Bool)}
    (hu : ∀ l ∈ tail, l.1.1 ≠ u)
    (hcf_in : c_f ∈ M) (hct_in : c_t ∈ M) (hc₀_in : c₀ ∈ M) (hc₁_in : c₁ ∈ M)
    (hcf : ∀ l, l ∈ c_f ↔ l ∈ xorTrueClause u false ++ tail)
    (hct : ∀ l, l ∈ c_t ↔ l ∈ xorTrueClause u true ++ tail)
    (hc₀ : ∀ l, l ∈ c₀ ↔ l ∈ xorFalseClause u false)
    (hc₁ : ∀ l, l ∈ c₁ ↔ l ∈ xorFalseClause u true) :
    ∃ (r₃ : Clause (V × Bool)) (ms : List (ConfigMove (V × Bool))),
      (φ.configLTS cap).MTr M ms (insert r₃ M) ∧ (∀ l, l ∈ r₃ ↔ l ∈ tail) := by
  obtain ⟨h1a, h1b, h2a, h2b, h3a, h3b, _, _, hr₃⟩ :=
    resolve_xor_pair_specs hu hcf hct hc₀ hc₁
  let r₁ := c_f.resolvent c₁ (u, false)
  let r₂ := c₀.resolvent c_t (u, false)
  let r₃ := r₂.resolvent r₁ (u, true)
  let M₁ := insert r₁ M
  let M₂ := insert r₂ M₁
  let M₃ := insert r₃ M₂
  have hc₁_le : M₁.card ≤ cap := by dsimp only [M₁]; finset_card [hM]
  have hc₂_le : M₂.card ≤ cap := by dsimp only [M₂, M₁]; finset_card [hM]
  have hc₃_le : M₃.card ≤ cap := by dsimp only [M₃, M₂, M₁]; finset_card [hM]
  have hrun₁ : (φ.configLTS cap).MTr M
      [.infer c_f c₁ (u, false), .infer c₀ c_t (u, false), .infer r₂ r₁ (u, true)] M₃ :=
    .stepL ⟨ConfigStep.infer (u, false) hcf_in hc₁_in h1a h1b, hc₁_le⟩
      (.stepL ⟨ConfigStep.infer (u, false) (Finset.mem_insert_of_mem hc₀_in)
          (Finset.mem_insert_of_mem hct_in) h2a h2b, hc₂_le⟩
        (.stepL ⟨ConfigStep.infer (u, true) (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) h3a h3b, hc₃_le⟩ .refl))
  have hsub : insert r₃ M ⊆ M₃ := Finset.insert_subset_insert r₃ fun _ hx =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  obtain ⟨_, hms_er⟩ := CNF.exists_configLTS_mTr_of_subset (φ := φ) hsub hc₃_le
  exact ⟨r₃, _, LTS.MTr.comp _ hrun₁ hms_er, hr₃⟩

/-- Inductive space-bounded peeling of `xorFan us tail`: given `HasXorPair M u` for every
`u ∈ us`, derives a clause equivalent to `tail` in clause space `M.card + 1` (`us = []`) or
`M.card + us.length + 4` (`us ≠ []`), unifying degree-0/1/2 propagation and the sink step. -/
private theorem peelXorFanInSpace {V : Type*} [DecidableEq V] (φ : CNF (V × Bool)) :
    ∀ (us : List V) (tail : Clause (V × Bool)) {M : Finset (Clause (V × Bool))} {cap : ℕ},
      M.card + (if us = [] then 1 else us.length + 4) ≤ cap →
      us.Nodup → (∀ u ∈ us, ∀ l ∈ tail, l.1.1 ≠ u) →
      (∀ c ∈ xorFan us tail, c ∈ φ) →
      (∀ u ∈ us, HasXorPair M u) →
      ∃ (res : Clause (V × Bool)) (ms : List (ConfigMove (V × Bool))),
        (φ.configLTS cap).MTr M ms (insert res M) ∧ (∀ l, l ∈ res ↔ l ∈ tail)
  | [], tail, M, cap, hM, _, _, hfan, _ => by
    simp only [↓reduceIte] at hM
    exact ⟨tail, [.download tail],
      .stepL ⟨ConfigStep.download (hfan tail (by simp [xorFan])), by finset_card [hM]⟩ .refl,
      fun _ => Iff.rfl⟩
  | u :: us, tail, M, cap, hM, hnd, hdisj, hfan, hpre => by
    simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons] at hM
    obtain ⟨hu_not, hnd_us⟩ := List.nodup_cons.1 hnd
    have hdisj' : ∀ a : Bool, ∀ w ∈ us, ∀ l ∈ xorTrueClause u a ++ tail, l.1.1 ≠ w :=
      fun a w hw l hl => (List.mem_append.1 hl).elim
        (fun h heq => hu_not ((heq.symm.trans (mem_xorTrueClause_fst h)) ▸ hw))
        (hdisj w (List.mem_cons_of_mem _ hw) l)
    have hbud₀ : M.card + (if us = [] then 1 else us.length + 4) ≤ cap := by split_ifs <;> omega
    obtain ⟨rf, _, hms_f, hrf⟩ := peelXorFanInSpace φ us (xorTrueClause u false ++ tail) hbud₀
      hnd_us (hdisj' false) (fun c hc => hfan c (List.mem_append_left _ hc))
      (fun w hw => hpre w (List.mem_cons_of_mem _ hw))
    let M₁ := insert rf M
    have hM₁_card : M₁.card ≤ M.card + 1 := Finset.card_insert_le _ _
    have hbud₁ : M₁.card + (if us = [] then 1 else us.length + 4) ≤ cap := by split_ifs <;> omega
    obtain ⟨rt, _, hms_t, hrt⟩ := peelXorFanInSpace φ us (xorTrueClause u true ++ tail) hbud₁
      hnd_us (hdisj' true) (fun c hc => hfan c (List.mem_append_right _ hc))
      (fun w hw => (hpre w (List.mem_cons_of_mem _ hw)).mono (Finset.subset_insert _ _))
    let M₂ := insert rt M₁
    have hM₂ : M₂.card + 3 ≤ cap := by
      dsimp only [M₂, M₁]
      finset_card [hM]
    obtain ⟨c₀, hc₀_in, c₁, hc₁_in, hc₀, hc₁⟩ := hpre u List.mem_cons_self
    obtain ⟨res, _, hms_r, hres⟩ := resolveXorPairInSpace φ hM₂ (hdisj u List.mem_cons_self)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc₀_in))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc₁_in))
      hrf hrt hc₀ hc₁
    let M₃ := insert res M₂
    have hM₃ : M₃.card ≤ cap := by dsimp only [M₃]; finset_card [hM₂]
    have hsub : insert res M ⊆ M₃ := Finset.insert_subset_insert res fun _ hx =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    obtain ⟨_, hms_er⟩ := CNF.exists_configLTS_mTr_of_subset (φ := φ) hsub hM₃
    exact ⟨res, _, LTS.MTr.comp _ hms_f (LTS.MTr.comp _ hms_t (LTS.MTr.comp _ hms_r hms_er)), hres⟩

private theorem deriveXfDeg2 {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hirrefl : ∀ v, ¬ G.Adj v v)
    (hd : ∀ v, (Finset.univ.filter (G.Adj · v)).card ≤ 2) (t v : V)
    {M : Finset (Clause (V × Bool))} {cap : ℕ} (hM : M.card + 6 ≤ cap)
    (hpre : ∀ u, G.Adj u v → HasXorPair M u) (b : Bool) :
    ∃ (res : Clause (V × Bool)) (ms : List (ConfigMove (V × Bool))),
      ((xorPebbling G t).configLTS cap).MTr M ms (insert res M) ∧
        (∀ l, l ∈ res ↔ l ∈ xorFalseClause v b) := by
  let us := (Finset.univ.filter (G.Adj · v)).toList
  have hlen : us.length ≤ 2 := by rw [Finset.length_toList]; exact hd v
  exact peelXorFanInSpace (xorPebbling G t) us (xorFalseClause v b)
    (by split_ifs <;> omega) (Finset.nodup_toList _)
    (fun u hu l hl h => hirrefl v ((h.symm.trans (mem_xorFalseClause_fst hl)) ▸
      (Finset.mem_filter.1 (Finset.mem_toList.1 hu)).2))
    (fun _ hc => mem_xorPebbling_of_mem_xorFan G t v b hc)
    (fun u hu => hpre u (Finset.mem_filter.1 (Finset.mem_toList.1 hu)).2)

private theorem prune_xor_pairs {V : Type*}
    {C : Finset V} {M : Finset (Clause (V × Bool))} (hMp : ∀ w ∈ C, HasXorPair M w) :
    ∃ keep : Finset (Clause (V × Bool)),
      keep ⊆ M ∧ keep.card ≤ 2 * C.card ∧ ∀ w ∈ C, HasXorPair keep w := by
  classical
  choose g₀ hg₀ g₁ hg₁ he₀ he₁ using fun w : { w // w ∈ C } => hMp w.val w.property
  let keep : Finset (Clause (V × Bool)) := C.attach.image g₀ ∪ C.attach.image g₁
  have hkeep_sub : keep ⊆ M := Finset.union_subset
    (Finset.image_subset_iff.2 fun w _ => hg₀ w)
    (Finset.image_subset_iff.2 fun w _ => hg₁ w)
  have hkeep_card : keep.card ≤ 2 * C.card := by
    have h1 : (C.attach.image g₀).card ≤ C.card :=
      Finset.card_image_le.trans (by rw [Finset.card_attach])
    have h2 : (C.attach.image g₁).card ≤ C.card :=
      Finset.card_image_le.trans (by rw [Finset.card_attach])
    dsimp only [keep]
    finset_card [h1, h2]
  exact ⟨keep, hkeep_sub, hkeep_card, fun w hw =>
    ⟨g₀ ⟨w, hw⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)),
     g₁ ⟨w, hw⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)),
     he₀ ⟨w, hw⟩, he₁ ⟨w, hw⟩⟩⟩

private theorem sim_blackPebble_place {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hirrefl : ∀ v, ¬ G.Adj v v)
    (hd : ∀ v, (Finset.univ.filter (G.Adj · v)).card ≤ 2) {p : ℕ} (t v : V)
    {C₁ : Finset V} {M : Finset (Clause (V × Bool))}
    (hv : ∀ u, G.Adj u v → u ∈ C₁) (hC₂ : (insert v C₁).card ≤ p)
    (hMc : M.card ≤ 2 * C₁.card) (hMp : ∀ w ∈ C₁, HasXorPair M w) :
    ∃ keep : Finset (Clause (V × Bool)),
      keep.card ≤ 2 * (insert v C₁).card ∧ (∀ w ∈ insert v C₁, HasXorPair keep w) ∧
      ∃ ms, ((xorPebbling G t).configLTS (2 * p + 6)).MTr M ms keep := by
  classical
  by_cases hvC : v ∈ C₁
  · have heq : insert v C₁ = C₁ := Finset.insert_eq_of_mem hvC
    exact ⟨M, by rw [heq]; exact hMc, fun w hw => hMp w (heq ▸ hw), [], .refl⟩
  · have hC₁_ins : (insert v C₁).card = C₁.card + 1 := Finset.card_insert_of_notMem hvC
    obtain ⟨r₀, _, hms₀, hr₀⟩ := deriveXfDeg2 hirrefl hd t v (cap := 2 * p + 6) (by omega)
      (fun u hu => hMp u (hv u hu)) false
    let M₁ := insert r₀ M
    have hM₁_le : M₁.card + 6 ≤ 2 * p + 6 := by dsimp only [M₁]; finset_card [hMc, hC₁_ins, hC₂]
    obtain ⟨r₁, _, hms₁, hr₁⟩ := deriveXfDeg2 hirrefl hd t v hM₁_le
      (fun u hu => (hMp u (hv u hu)).mono (Finset.subset_insert _ _)) true
    let M₂ := insert r₁ M₁
    have hMp₂ : ∀ w ∈ insert v C₁, HasXorPair M₂ w := fun w hw =>
      (Finset.mem_insert.1 hw).elim
        (fun h => h ▸ ⟨r₀, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), r₁,
          Finset.mem_insert_self _ _, hr₀, hr₁⟩)
        (fun hw' => (hMp w hw').mono
          ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
    obtain ⟨keep, hkeep_sub, hkeep_card, hkp⟩ := prune_xor_pairs hMp₂
    have hM₂_cap : M₂.card ≤ 2 * p + 6 := by dsimp only [M₂]; finset_card [hM₁_le]
    obtain ⟨_, hms_er⟩ :=
      CNF.exists_configLTS_mTr_of_subset (φ := xorPebbling G t) hkeep_sub hM₂_cap
    exact ⟨keep, hkeep_card, hkp, _, LTS.MTr.comp _ hms₀ (LTS.MTr.comp _ hms₁ hms_er)⟩

private theorem sim_blackPebble_mTr {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hirrefl : ∀ v, ¬ G.Adj v v)
    (hd : ∀ v, (Finset.univ.filter (G.Adj · v)).card ≤ 2) {p : ℕ} (t : V)
    {C D : Finset V} {xs : List (Move V)} (hr : (blackPebbleGame G p).MTr C xs D)
    (hC : C.card ≤ p) {M : Finset (Clause (V × Bool))} (hMc : M.card ≤ 2 * C.card)
    (hMp : ∀ v ∈ C, HasXorPair M v) :
    ∃ M' : Finset (Clause (V × Bool)), M'.card ≤ 2 * D.card ∧ (∀ v ∈ D, HasXorPair M' v) ∧
      ∃ ms_res, ((xorPebbling G t).configLTS (2 * p + 6)).MTr M ms_res M' := by
  induction hr generalizing M with
  | refl => exact ⟨M, hMc, hMp, [], .refl⟩
  | @stepL C₁ m C₂ _ C₃ htr _ ih =>
    rcases htr with ⟨hstep, hC₂⟩
    cases hstep with
    | @place v hv =>
      obtain ⟨keep, hkeep_card, hkp, ms_p, hms_p⟩ :=
        sim_blackPebble_place hirrefl hd t v hv hC₂ hMc hMp
      obtain ⟨M_fin, hMfin_card, hMfin_p, ms_rest, hms_rest⟩ := ih hC₂ hkeep_card hkp
      exact ⟨M_fin, hMfin_card, hMfin_p, ms_p ++ ms_rest, LTS.MTr.comp _ hms_p hms_rest⟩
    | @remove v =>
      obtain ⟨keep, hkeep_sub, hkeep_card, hkp⟩ :=
        prune_xor_pairs (fun w hw => hMp w (Finset.mem_of_mem_erase hw))
      obtain ⟨ms_er, hms_er⟩ :=
        CNF.exists_configLTS_mTr_of_subset (φ := xorPebbling G t) (s := 2 * p + 6)
          hkeep_sub (by omega)
      obtain ⟨M_fin, hMfin_card, hMfin_p, ms_rest, hms_rest⟩ := ih hC₂ hkeep_card hkp
      exact ⟨M_fin, hMfin_card, hMfin_p, ms_er ++ ms_rest, LTS.MTr.comp _ hms_er hms_rest⟩

/-- **Clause-space upper bound from black pebbling**: on any finite loopless digraph `G` with
in-degree at most `2`, any `p`-pebble black pebbling of `t` yields a Resolution refutation of
`xorPebbling G t` in clause space at most `2 * p + 6`. -/
theorem refutableInSpace_xorPebbling_of_blackPebblable {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hirrefl : ∀ v, ¬ G.Adj v v)
    (hd : ∀ v, (Finset.univ.filter (G.Adj · v)).card ≤ 2) {p : ℕ} {t : V}
    (h : BlackPebblable G p t) : (xorPebbling G t).RefutableInSpace (2 * p + 6) := by
  classical
  have hp : 1 ≤ p := h.one_le
  obtain ⟨_, C_end, hrun, ht_end⟩ := h
  obtain ⟨M_end, hMe_card, hMe_p, _, hms_to_end⟩ :=
    sim_blackPebble_mTr hirrefl hd t hrun (by simp) (M := ∅) (by simp) (by simp)
  obtain ⟨c₀, hc₀_in, c₁, hc₁_in, hc₀, hc₁⟩ := hMe_p t ht_end
  let M_pair : Finset (Clause (V × Bool)) := {c₀, c₁}
  have hMp_sub : M_pair ⊆ M_end :=
    Finset.insert_subset hc₀_in (Finset.singleton_subset_iff.2 hc₁_in)
  have hMe_cap : M_end.card ≤ 2 * p + 6 := by
    have := card_le_of_blackPebbleGame_mTr hrun (by simp); omega
  obtain ⟨_, hms_er⟩ := CNF.exists_configLTS_mTr_of_subset (φ := xorPebbling G t) hMp_sub hMe_cap
  have htwo : M_pair.card ≤ 2 := Finset.card_le_two
  obtain ⟨nil_c, _, hbot, hnil_eq⟩ := peelXorFanInSpace (xorPebbling G t) [t] []
    (M := M_pair) (cap := 2 * p + 6) (by simp; omega) (List.nodup_singleton t) (by simp)
    (fun c hc => by
      simp only [xorFan, List.append_nil, List.mem_append, List.mem_singleton] at hc
      rcases hc with rfl | rfl <;> exact xorTrueClause_mem_xorPebbling G t _)
    (fun _ hu => by
      rw [List.mem_singleton.1 hu]
      exact ⟨c₀, Finset.mem_insert_self _ _, c₁,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hc₀, hc₁⟩)
  have hnil : nil_c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    simpa using (hnil_eq l).1 hl
  exact ⟨_, insert nil_c M_pair, LTS.MTr.comp _ hms_to_end (LTS.MTr.comp _ hms_er hbot),
    hnil ▸ Finset.mem_insert_self _ _⟩

end BlackPebblingUpperBound

/-! ### 3. Hall's marriage projection bound for `⊕_2` -/

section HallProjection

variable {V : Type*} [DecidableEq V]

/-- Vertices of `V` mentioned by a single clause `C` over `V × Bool`. -/
private def clauseVerts (C : Clause (V × Bool)) : Finset V :=
  C.toFinset.image fun l => l.1.1

/-- For any vertex `u` mentioned by `C` and any target XOR bit `b`, there is a bit-pair `(x₀, x₁)`
with `xor x₀ x₁ = b` that satisfies `C` regardless of all other vertices. -/
private theorem exists_xor_pair_satisfies {C : Clause (V × Bool)} {u : V}
    (hu : u ∈ clauseVerts C) (b : Bool) :
    ∃ x₀ x₁ : Bool, xor x₀ x₁ = b ∧
      ∀ σ : V × Bool → Bool, σ (u, false) = x₀ → σ (u, true) = x₁ → C.eval σ = true := by
  obtain ⟨⟨⟨v, bit⟩, pol⟩, hmem, hvu⟩ := Finset.mem_image.1 hu
  dsimp only at hvu; subst hvu
  have hmem' : ((v, bit), pol) ∈ C := List.mem_toFinset.1 hmem
  cases bit
  · refine ⟨pol, xor pol b, by cases pol <;> cases b <;> rfl, fun σ h0 _ => ?_⟩
    exact (Clause.eval_eq_true_iff σ C).2 ⟨((v, false), pol), hmem', by simp [h0]⟩
  · refine ⟨xor b pol, pol, by cases pol <;> cases b <;> rfl, fun σ _ h1 => ?_⟩
    exact (Clause.eval_eq_true_iff σ C).2 ⟨((v, true), pol), hmem', by simp [h1]⟩

/-- Maximum-excess subset `S* ⊆ M` maximizing `|S| - |S.biUnion clauseVerts|`. -/
private noncomputable def excessCore (M : Finset (Clause (V × Bool))) :
    Finset (Clause (V × Bool)) :=
  open Classical in
  (Finset.exists_max_image M.powerset
    (fun S => (S.card : ℤ) - ((S.biUnion clauseVerts).card : ℤ))
    ⟨∅, Finset.empty_mem_powerset M⟩).choose

/-- Vertex support induced by `excessCore M`. -/
private noncomputable def supportVars (M : Finset (Clause (V × Bool))) : Finset V :=
  (excessCore M).biUnion clauseVerts

/-- A vertex XOR profile `β` is realized by an assignment satisfying every clause in `M`. -/
private def Realizes (M : Finset (Clause (V × Bool))) (β : V → Bool) : Prop :=
  ∃ σ : V × Bool → Bool, xorVal σ = β ∧ ∀ C ∈ M, C.eval σ = true

private theorem excessCore_spec (M : Finset (Clause (V × Bool))) :
    excessCore M ⊆ M ∧
      ∀ T ⊆ M, (T.card : ℤ) - ((T.biUnion clauseVerts).card : ℤ) ≤
        ((excessCore M).card : ℤ) - ((supportVars M).card : ℤ) := by
  classical
  let score : Finset (Clause (V × Bool)) → ℤ := fun S =>
    (S.card : ℤ) - ((S.biUnion clauseVerts).card : ℤ)
  have hspec :=
    (Finset.exists_max_image M.powerset score ⟨∅, Finset.empty_mem_powerset M⟩).choose_spec
  exact ⟨Finset.mem_powerset.1 hspec.1, fun T hT => hspec.2 T (Finset.mem_powerset.2 hT)⟩

private theorem excessCore_subset (M : Finset (Clause (V × Bool))) : excessCore M ⊆ M :=
  (excessCore_spec M).1

/-- **Hall-support variable-space bound**: for any clause configuration `M` over `V × Bool`,
`(supportVars M).card ≤ M.card`. -/
private theorem supportVars_card_le (M : Finset (Clause (V × Bool))) :
    (supportVars M).card ≤ M.card := by
  have hge := (excessCore_spec M).2 ∅ (Finset.empty_subset M)
  have hSc : (excessCore M).card ≤ M.card := Finset.card_le_card (excessCore_subset M)
  simp only [Finset.card_empty, Finset.biUnion_empty, sub_self] at hge
  omega

private theorem excessCore_hall_cond (M : Finset (Clause (V × Bool))) :
    ∀ A : Finset { C // C ∈ M \ excessCore M },
      A.card ≤ (A.biUnion fun C => clauseVerts C.val \ supportVars M).card := by
  classical
  intro A
  let S := excessCore M
  let U := supportVars M
  let t : { C // C ∈ M \ S } → Finset V := fun C => clauseVerts C.val \ U
  let T : Finset (Clause (V × Bool)) := A.image Subtype.val
  have hTdisj : Disjoint S T := Finset.disjoint_right.2 fun C hC => by
    obtain ⟨⟨_, hC'⟩, _, rfl⟩ := Finset.mem_image.1 hC
    exact (Finset.mem_sdiff.1 hC').2
  have hSTsub : S ∪ T ⊆ M := Finset.union_subset (excessCore_subset M) fun C hC => by
    obtain ⟨⟨_, hC'⟩, _, rfl⟩ := Finset.mem_image.1 hC
    exact (Finset.mem_sdiff.1 hC').1
  have hsc := (excessCore_spec M).2 (S ∪ T) hSTsub
  have hcard_union : (S ∪ T).card = S.card + A.card := by
    rw [Finset.card_union_of_disjoint hTdisj,
      Finset.card_image_of_injective _ Subtype.coe_injective]
  have hbi_eq : (S ∪ T).biUnion clauseVerts = U ∪ A.biUnion t := by
    ext v
    simp only [U, supportVars, S, T, t, Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_image, Subtype.exists]
    grind
  have hdisj_U : Disjoint U (A.biUnion t) := Finset.disjoint_right.2 fun _ hv => by
    obtain ⟨_, _, hvC⟩ := Finset.mem_biUnion.1 hv
    exact (Finset.mem_sdiff.1 hvC).2
  have hcard_U : ((S ∪ T).biUnion clauseVerts).card = U.card + (A.biUnion t).card := by
    rw [hbi_eq, Finset.card_union_of_disjoint hdisj_U]
  rw [hcard_union, hcard_U] at hsc
  change ((S.card + A.card : ℕ) : ℤ) - ((U.card + (A.biUnion t).card : ℕ) : ℤ) ≤
    (S.card : ℤ) - (U.card : ℤ) at hsc
  push_cast at hsc
  change A.card ≤ (A.biUnion t).card
  omega

/-- **Cylinder realization theorem**: `β : V → Bool` is realized by an assignment satisfying `M`
iff some assignment agreeing with `β` on `supportVars M` satisfies `excessCore M`. -/
private theorem realizes_iff_core (M : Finset (Clause (V × Bool))) (β : V → Bool) :
    Realizes M β ↔
      ∃ σ₀ : V × Bool → Bool,
        (∀ u ∈ supportVars M, xorVal σ₀ u = β u) ∧ ∀ C ∈ excessCore M, C.eval σ₀ = true := by
  classical
  constructor
  · rintro ⟨σ, rfl, hσ⟩
    exact ⟨σ, fun _ _ => rfl, fun C hC => hσ C (excessCore_subset M hC)⟩
  · rintro ⟨σ₀, hσ₀_xor, hσ₀⟩
    let S := excessCore M
    let U := supportVars M
    let rem := M \ S
    let t : { C // C ∈ rem } → Finset V := fun C => clauseVerts C.val \ U
    obtain ⟨f, hfinj, hft⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t).1 (excessCore_hall_cond M)
    choose px₀ px₁ hpxor hpsat using fun C : { C // C ∈ rem } =>
      exists_xor_pair_satisfies (Finset.mem_sdiff.1 (hft C)).1 (β (f C))
    let σ' : V × Bool → Bool := fun p =>
      if hp : p.1 ∈ U then σ₀ p
      else if hex : ∃ C : { C // C ∈ rem }, f C = p.1 then
        if p.2 then px₁ hex.choose else px₀ hex.choose
      else if p.2 then β p.1 else false
    refine ⟨σ', funext fun v => ?_, fun C hC => ?_⟩
    · by_cases hvU : v ∈ U
      · simp only [xorVal, σ', hvU, ↓reduceDIte]
        exact hσ₀_xor v hvU
      · simp only [xorVal, σ', hvU, ↓reduceDIte]
        by_cases hex : ∃ C : { C // C ∈ rem }, f C = v
        · simp only [hex, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          rw [hpxor hex.choose, hex.choose_spec]
        · simp only [hex, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          cases β v <;> rfl
    · by_cases hCS : C ∈ S
      · have heq : C.eval σ' = C.eval σ₀ := Clause.eval_congr fun l hl => by
          have hlU : l.1.1 ∈ U :=
            Finset.mem_biUnion.2 ⟨C, hCS, Finset.mem_image.2 ⟨l, List.mem_toFinset.2 hl, rfl⟩⟩
          simp only [σ', hlU, ↓reduceDIte]
        rw [heq]
        exact hσ₀ C hCS
      · let Cr : { C // C ∈ rem } := ⟨C, Finset.mem_sdiff.2 ⟨hC, hCS⟩⟩
        have hfnot : f Cr ∉ U := (Finset.mem_sdiff.1 (hft Cr)).2
        have hex : ∃ C' : { C // C ∈ rem }, f C' = f Cr := ⟨Cr, rfl⟩
        refine hpsat Cr σ' ?_ ?_ <;>
          simp only [σ', hfnot, ↓reduceDIte, hex, Bool.false_eq_true, ↓reduceIte,
            hfinj hex.choose_spec]

end HallProjection

/-! ### 4. Horn extraction and backward black-white pebbling simulation -/

section SpaceToPebbling

variable {V : Type*} [DecidableEq V]

/-- A Horn clause over `V`: `(none, W)` encodes `⋀_{w ∈ W} w → ⊥`, and `(some v, W)` encodes
`⋀_{w ∈ W} w → v`. -/
private abbrev HornClause (V : Type*) := Option V × Finset V

/-- Semantic satisfaction of a Horn clause under `β : V → Bool`. -/
private def HornClause.eval (β : V → Bool) (hc : HornClause V) : Prop :=
  (∀ w ∈ hc.2, β w = true) → match hc.1 with | none => False | some v => β v = true

/-- Non-tautological Horn clause: if `hc.1 = some v` then `v ∉ hc.2`. -/
private def HornClause.NonTaut (hc : HornClause V) : Prop :=
  ∀ v, hc.1 = some v → v ∉ hc.2

/-- Vertices occurring in a Horn clause. -/
private def HornClause.verts (hc : HornClause V) : Finset V :=
  match hc.1 with | none => hc.2 | some v => insert v hc.2

private theorem HornClause.snd_subset_verts (hc : HornClause V) : hc.2 ⊆ hc.verts := by
  rcases hc with ⟨_ | v, W⟩
  · exact le_rfl
  · exact Finset.subset_insert v W

/-- A non-tautological Horn set `H` supported in `supportVars M` whose models realize `M`. -/
private def HornModel (M : Finset (Clause (V × Bool))) (H : Finset (HornClause V)) : Prop :=
  (∀ hc ∈ H, hc.NonTaut) ∧ (∀ hc ∈ H, hc.verts ⊆ supportVars M) ∧
    (∀ β : V → Bool, (∀ hc ∈ H, hc.eval β) → Realizes M β)

/-- Three-rule non-tautological Horn derivation bounded within vertex set `S`. -/
private inductive HornDerives (S : Finset V) (H : Finset (HornClause V)) :
    Option V → Finset V → Prop where
  | mem {h W} : (h, W) ∈ H → HornDerives S H h W
  | weaken {h W W'} : HornDerives S H h W → W ⊆ W' → W' ⊆ S →
      (∀ v, h = some v → v ∉ W') → HornDerives S H h W'
  | cut {u h W₁ W₂} : u ∈ S → HornDerives S H (some u) W₁ → HornDerives S H h (insert u W₂) →
      (∀ v, h = some v → v ∉ W₁ ∪ W₂) → HornDerives S H h (W₁ ∪ W₂)

/-- Auxiliary repeated-cut lemma for `HornDerives`. -/
private theorem hornDerives_cut_finset {S : Finset V} {H : Finset (HornClause V)}
    {h : Option V} {W_D : Finset V} (hW_D : W_D ⊆ S) :
    ∀ (B_rem A : Finset V),
      B_rem ⊆ S → A ⊆ S →
      HornDerives S H h (B_rem ∪ A) →
      (∀ u ∈ B_rem, HornDerives S H (some u) W_D) →
      (∀ v, h = some v → v ∉ B_rem ∪ A ∪ W_D) →
      HornDerives S H h (W_D ∪ A) := by
  intro B_rem
  induction B_rem using Finset.induction with
  | empty =>
    intro A _ hA hder _ hnt
    rw [Finset.empty_union] at hder hnt
    exact .weaken hder Finset.subset_union_right (Finset.union_subset hW_D hA)
      fun v hv hmem => hnt v hv (by simpa [Finset.union_comm] using hmem)
  | @insert u B_rem hu ih =>
    intro A hBu hA hder hcut hnt
    have hstep : HornDerives S H h (W_D ∪ (B_rem ∪ A)) :=
      .cut (hBu (Finset.mem_insert_self u B_rem)) (hcut u (Finset.mem_insert_self u B_rem))
        (by simpa [Finset.insert_union] using hder) fun v hv hmem =>
          hnt v hv (by simp only [Finset.mem_union, Finset.mem_insert] at hmem ⊢; grind)
    have hfin := ih (W_D ∪ A) (fun _ hx => hBu (Finset.mem_insert_of_mem hx))
      (Finset.union_subset hW_D hA) (by rwa [Finset.union_left_comm] at hstep)
      (fun w hw => hcut w (Finset.mem_insert_of_mem hw)) fun v hv hmem =>
        hnt v hv (by simp only [Finset.mem_union, Finset.mem_insert] at hmem ⊢; grind)
    rwa [← Finset.union_assoc, Finset.union_self] at hfin

/-- **Completeness of three-rule non-tautological `HornDerives`**: if a non-tautological Horn set
`H` (with all vertices in `S`) semantically entails a non-tautological clause `(W_D → ⋁ H_D)` with
`W_D ⊆ S`, then `H` derives either `(none, W_D)` or `(some v, W_D)` for some `v ∈ H_D`. -/
private theorem hornDerives_of_entails_clause {S : Finset V} {H : Finset (HornClause V)}
    (hH_nt : ∀ hc ∈ H, hc.NonTaut) (hH_S : ∀ hc ∈ H, hc.verts ⊆ S)
    {W_D H_D : Finset V} (hdisj : Disjoint W_D H_D) (hW_S : W_D ⊆ S)
    (hent : ∀ β : V → Bool, (∀ hc ∈ H, hc.eval β) → (∀ w ∈ W_D, β w = true) →
      ∃ v ∈ H_D, β v = true) :
    HornDerives S H none W_D ∨ ∃ v ∈ H_D, HornDerives S H (some v) W_D := by
  classical
  by_cases hbot : HornDerives S H none W_D
  · exact Or.inl hbot
  · right
    let β : V → Bool := fun v => decide (v ∈ W_D ∨ HornDerives S H (some v) W_D)
    have hβ_H : ∀ hc ∈ H, hc.eval β := by
      rintro ⟨h', W'⟩ hmem hW'
      let A := W' ∩ W_D
      let B := W' \ W_D
      have hW'_sub : W' ⊆ S := (HornClause.snd_subset_verts (h', W')).trans (hH_S (h', W') hmem)
      have hBA : B ∪ A = W' := Finset.sdiff_union_inter W' W_D
      have hBcut : ∀ u ∈ B, HornDerives S H (some u) W_D := fun u hu =>
        (of_decide_eq_true (hW' u (Finset.mem_sdiff.1 hu).1)).resolve_left (Finset.mem_sdiff.1 hu).2
      have hWDA : W_D ∪ A = W_D := Finset.union_eq_left.2 Finset.inter_subset_right
      have hcut_of (hnt : ∀ v, h' = some v → v ∉ B ∪ A ∪ W_D) : HornDerives S H h' W_D :=
        hWDA ▸ hornDerives_cut_finset hW_S B A (Finset.sdiff_subset.trans hW'_sub)
          (Finset.inter_subset_left.trans hW'_sub) (hBA.symm ▸ .mem hmem) hBcut hnt
      cases h' with
      | none => exact hbot (hcut_of (by simp))
      | some v' =>
        by_cases hv'W : v' ∈ W_D
        · exact decide_eq_true (Or.inl hv'W)
        · exact decide_eq_true (Or.inr (hcut_of fun v hv hmem' => by
            cases hv; rw [hBA] at hmem'
            exact (Finset.mem_union.1 hmem').elim (hH_nt _ hmem v' rfl) hv'W))
    obtain ⟨v, hvH, hvβ⟩ := hent β hβ_H (fun w hw => decide_eq_true (Or.inl hw))
    exact ⟨v, hvH, (of_decide_eq_true hvβ).resolve_left (Finset.disjoint_right.1 hdisj hvH)⟩

private theorem realizes_of_eval_satPairs {H : Finset (HornClause V)}
    (M' : Finset (Clause (V × Bool)))
    (hent : ∀ β : V → Bool, (∀ hc ∈ H, hc.eval β) → Realizes M' β)
    (satPairs : Finset (Finset V × Finset V))
    (hsat : ∀ p, p ∈ satPairs ↔ p.1 ⊆ supportVars M' ∧ p.2 ⊆ supportVars M' ∧ Disjoint p.1 p.2 ∧
      ∀ β : V → Bool, (∀ hc ∈ H, hc.eval β) → (∀ w ∈ p.1, β w = true) → ∃ v ∈ p.2, β v = true)
    (f : ∀ p ∈ satPairs, Option V)
    (hf_spec : ∀ p hp, f p hp = none ∨ ∃ v ∈ p.2, f p hp = some v)
    (β : V → Bool)
    (hβ : ∀ hc ∈ satPairs.attach.image (fun p => (f p.val p.property, p.val.1)),
      HornClause.eval β hc) :
    Realizes M' β := by
  classical
  let U := supportVars M'
  by_contra hno
  let W_D := U.filter fun u => β u
  let H_D := U.filter fun u => !β u
  have hdisj : Disjoint W_D H_D := Finset.disjoint_left.2 fun v hv1 hv2 => by
    simp only [W_D, H_D, Finset.mem_filter] at hv1 hv2; grind
  have hpair_in : (W_D, H_D) ∈ satPairs := by
    refine (hsat _).2 ⟨Finset.filter_subset _ _, Finset.filter_subset _ _, hdisj,
      fun γ hγ hγW => ?_⟩
    by_contra! hnoγ
    have hagree : ∀ u ∈ U, γ u = β u := fun u hu => by
      cases hbu : β u
      · exact Bool.eq_false_iff.2 (hnoγ u (Finset.mem_filter.2 ⟨hu, by simp [hbu]⟩))
      · exact hγW u (Finset.mem_filter.2 ⟨hu, hbu⟩)
    obtain ⟨σ, rfl, hσ⟩ := hent γ hγ
    exact hno ((realizes_iff_core M' β).2
      ⟨σ, hagree, fun C hC => hσ C (excessCore_subset M' hC)⟩)
  have hev := hβ _ (Finset.mem_image.2 ⟨⟨(W_D, H_D), hpair_in⟩, Finset.mem_attach _ _, rfl⟩)
    fun _ hw => (Finset.mem_filter.1 hw).2
  dsimp only at hev
  rcases hf_spec (W_D, H_D) hpair_in with h0 | ⟨v, hvH, hv_eq⟩
  · rw [h0] at hev; exact hev.elim
  · rw [hv_eq] at hev
    have hbf := (Finset.mem_filter.1 hvH).2
    rw [hev] at hbf; exact Bool.noConfusion hbf

/-- Extract a non-tautological Horn set `H'` over `supportVars M'` from a Horn set `H` over `S`
whenever every `β` satisfying `H` lies in `Sat(M')`. -/
private theorem exists_horn_of_entails_sat {S : Finset V} {H : Finset (HornClause V)}
    (hH_nt : ∀ hc ∈ H, hc.NonTaut) (hH_S : ∀ hc ∈ H, hc.verts ⊆ S)
    (M' : Finset (Clause (V × Bool)))
    (hS_sub : supportVars M' ⊆ S)
    (hent : ∀ β : V → Bool, (∀ hc ∈ H, hc.eval β) → Realizes M' β) :
    ∃ H' : Finset (HornClause V),
      HornModel M' H' ∧ ∀ hc ∈ H', HornDerives S H hc.1 hc.2 := by
  classical
  let U := supportVars M'
  let satPairs := (U.powerset ×ˢ U.powerset).filter fun p =>
    Disjoint p.1 p.2 ∧
      ∀ β : V → Bool, (∀ hc ∈ H, hc.eval β) → (∀ w ∈ p.1, β w = true) → ∃ v ∈ p.2, β v = true
  have hpick : ∀ p ∈ satPairs, ∃ h : Option V,
      (h = none ∨ ∃ v ∈ p.2, h = some v) ∧ HornDerives S H h p.1 := fun p hp => by
    obtain ⟨hp_all, hdisj, hp_ent⟩ := Finset.mem_filter.1 hp
    have hp1 : p.1 ⊆ U := Finset.mem_powerset.1 (Finset.mem_product.1 hp_all).1
    rcases hornDerives_of_entails_clause hH_nt hH_S hdisj (hp1.trans hS_sub) hp_ent with
      h0 | ⟨v, hv, hd⟩
    · exact ⟨none, Or.inl rfl, h0⟩
    · exact ⟨some v, Or.inr ⟨v, hv, rfl⟩, hd⟩
  choose f hf_spec hf_der using hpick
  let H' : Finset (HornClause V) := satPairs.attach.image fun p => (f p.val p.property, p.val.1)
  have hsat_mem : ∀ p, p ∈ satPairs ↔ p.1 ⊆ U ∧ p.2 ⊆ U ∧ Disjoint p.1 p.2 ∧
      ∀ β : V → Bool, (∀ hc ∈ H, hc.eval β) → (∀ w ∈ p.1, β w = true) → ∃ v ∈ p.2, β v = true :=
    fun _ => by
      simp only [satPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, and_assoc]
  refine ⟨H', ⟨?_, ?_, fun β hβ =>
      realizes_of_eval_satPairs M' hent satPairs hsat_mem f hf_spec β hβ⟩, ?_⟩
  · intro hc hcmem v hv
    obtain ⟨⟨⟨W_D, H_D⟩, hp⟩, _, rfl⟩ := Finset.mem_image.1 hcmem
    rcases hf_spec (W_D, H_D) hp with h0 | ⟨w, hw, hw_eq⟩
    · simp only [h0] at hv
      cases hv
    · simp only [hw_eq] at hv
      cases hv
      exact Finset.disjoint_right.1 (Finset.mem_filter.1 hp).2.1 hw
  · intro hc hcmem
    obtain ⟨⟨⟨W_D, H_D⟩, hp⟩, _, rfl⟩ := Finset.mem_image.1 hcmem
    obtain ⟨hp1, hp2, -, -⟩ := (hsat_mem (W_D, H_D)).1 hp
    rcases hf_spec (W_D, H_D) hp with h0 | ⟨w, hw, hw_eq⟩
    · simp only [HornClause.verts, h0]
      exact hp1
    · simp only [HornClause.verts, hw_eq]
      exact Finset.insert_subset (hp2 hw) hp1
  · intro hc hcmem
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.1 hcmem
    exact hf_der p hp

/-! #### Active-set black-white pebbling simulation -/

/-- Heads (`some v`) of an active set of Horn clauses: these carry white pebbles. -/
private def activeHeads (A : Finset (HornClause V)) : Finset V :=
  A.biUnion fun hc => match hc.1 with | none => ∅ | some v => {v}

/-- Supports (`hc.2`) of an active set of Horn clauses. -/
private def activeSupports (A : Finset (HornClause V)) : Finset V :=
  A.biUnion Prod.snd

@[local simp, local grind =]
private theorem mem_activeHeads {A : Finset (HornClause V)} {x : V} :
    x ∈ activeHeads A ↔ ∃ W, (some x, W) ∈ A := by
  simp only [activeHeads, Finset.mem_biUnion, Prod.exists]
  constructor
  · rintro ⟨h, W, hmem, hx⟩
    cases h with
    | none => simp at hx
    | some v => rw [Finset.mem_singleton.1 hx]; exact ⟨W, hmem⟩
  · rintro ⟨W, hmem⟩
    exact ⟨some x, W, hmem, Finset.mem_singleton_self x⟩

@[local simp, local grind =]
private theorem mem_activeSupports {A : Finset (HornClause V)} {x : V} :
    x ∈ activeSupports A ↔ ∃ h W, (h, W) ∈ A ∧ x ∈ W := by
  simp only [activeSupports, Finset.mem_biUnion, Prod.exists]

/-- The disjoint black-white pebble configuration associated with an active Horn set `A`. -/
private def bwOf (A : Finset (HornClause V)) : BWConfig V :=
  ⟨activeSupports A \ activeHeads A, activeHeads A⟩

private theorem bwOf_pebbles (A : Finset (HornClause V)) :
    (bwOf A).pebbles = activeSupports A ∪ activeHeads A := by
  ext x
  simp only [bwOf, BWConfig.pebbles, Finset.mem_union, Finset.mem_sdiff]
  tauto

private theorem bwOf_card_eq (A : Finset (HornClause V)) :
    (bwOf A).card = (activeSupports A ∪ activeHeads A).card := by
  rw [bwOf, BWConfig.card, ← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
    Finset.sdiff_union_self_eq_union]

private theorem bwOf_pebbles_subset {A : Finset (HornClause V)} {S : Finset V}
    (hA : ∀ hc ∈ A, hc.verts ⊆ S) : (bwOf A).pebbles ⊆ S := by
  rw [bwOf_pebbles]
  intro x hx
  rcases Finset.mem_union.1 hx with hs | hh
  · obtain ⟨h, W, hmem, hxW⟩ := mem_activeSupports.1 hs
    exact hA (h, W) hmem (HornClause.snd_subset_verts (h, W) hxW)
  · obtain ⟨W, hmem⟩ := mem_activeHeads.1 hh
    exact hA (some x, W) hmem (Finset.mem_insert_self x W)

private theorem bwOf_card_le {A : Finset (HornClause V)} {S : Finset V}
    (hA : ∀ hc ∈ A, hc.verts ⊆ S) : (bwOf A).card ≤ S.card := by
  rw [bwOf_card_eq, ← bwOf_pebbles]
  exact Finset.card_le_card (bwOf_pebbles_subset hA)

/-- Removing a subset of black pebbles is always legal, never increases pebble count, and only
touches vertices in `S`. -/
private theorem exists_mTr_removeBlack_subset {G : Digraph V} {S : Finset V} {K : ℕ}
    {B B' W : Finset V} (hBB' : B' ⊆ B) (hBS : B ⊆ S)
    (hcard : (⟨B, W⟩ : BWConfig V).card ≤ K) :
    ∃ ms, (blackWhitePebbleGame G K).MTr ⟨B, W⟩ ms ⟨B', W⟩ ∧
      ∀ mv ∈ ms, mv.vertex ∈ S := by
  induction h : (B \ B').card generalizing B with
  | zero =>
    have heq : B = B' :=
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h)).antisymm hBB'
    subst heq
    exact ⟨[], .refl, by simp⟩
  | succ m ih =>
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < (B \ B').card)
    obtain ⟨hxB, hxB'⟩ := Finset.mem_sdiff.1 hx
    have hcard' : (⟨B.erase x, W⟩ : BWConfig V).card ≤ K := by
      have := Finset.card_le_card (Finset.erase_subset x B)
      simp only [BWConfig.card] at hcard ⊢
      omega
    obtain ⟨ms, hms, hmv⟩ := ih
      (fun y hy => Finset.mem_erase.2 ⟨fun heq => by subst heq; exact hxB' hy, hBB' hy⟩)
      ((Finset.erase_subset x B).trans hBS) hcard'
      (by rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hx, h]; rfl)
    refine ⟨.removeBlack x :: ms, .stepL ⟨.removeBlack, hcard'⟩ hms, fun mv hmv' => ?_⟩
    exact (List.mem_cons.1 hmv').elim (fun h => h ▸ hBS hxB) (hmv mv)

private theorem bwOf_removeBlack_of_heads_eq {G : Digraph V} {S : Finset V} {K : ℕ}
    (hSK : S.card ≤ K) {A A' : Finset (HornClause V)} (hAS : ∀ hc ∈ A, hc.verts ⊆ S)
    (hheads_eq : activeHeads A' = activeHeads A)
    (hsup_sub : activeSupports A' ⊆ activeSupports A) :
    ∃ ms, (blackWhitePebbleGame G (K + 1)).MTr (bwOf A) ms (bwOf A') ∧
      ∀ mv ∈ ms, mv.vertex ∈ S := by
  have hB_sub : (bwOf A').black ⊆ (bwOf A).black := by
    simp only [bwOf, hheads_eq]
    exact Finset.sdiff_subset_sdiff hsup_sub le_rfl
  have hBS : (bwOf A).black ⊆ S := fun _ hx => bwOf_pebbles_subset hAS (Finset.mem_union_left _ hx)
  obtain ⟨ms, hms, hmv⟩ := exists_mTr_removeBlack_subset (G := G) hB_sub hBS
    ((bwOf_card_le hAS).trans (hSK.trans (Nat.le_succ K)))
  have heq : (⟨(bwOf A').black, (bwOf A).white⟩ : BWConfig V) = bwOf A' := by
    ext <;> simp [bwOf, hheads_eq]
  exact ⟨ms, heq ▸ hms, hmv⟩

private theorem bw_step_weaken_setup {G : Digraph V} {S : Finset V} {K : ℕ} (hSK : S.card ≤ K)
    {h : Option V} {W W' : Finset V} (hWW' : W ⊆ W') (hW'S : W' ⊆ S)
    {A : Finset (HornClause V)} (hin : (h, W') ∈ A) (hAS : ∀ hc ∈ A, hc.verts ⊆ S) :
    let A₁ := insert (h, W) (A.erase (h, W'))
    (∀ hc ∈ A₁, hc.verts ⊆ S) ∧
    ((∃ W₀, (none, W₀) ∈ A) → ∃ W₀, (none, W₀) ∈ A₁) ∧
    ∃ ms, (blackWhitePebbleGame G (K + 1)).MTr (bwOf A) ms (bwOf A₁) ∧
      ∀ mv ∈ ms, mv.vertex ∈ S := by
  intro A₁
  have hA₁_S : ∀ hc ∈ A₁, hc.verts ⊆ S := by
    intro hc hhc
    dsimp only [A₁] at hhc
    rcases Finset.mem_insert.1 hhc with rfl | hhc'
    · rcases h with _ | v
      · exact hWW'.trans hW'S
      · exact Finset.insert_subset
          (hAS (some v, W') hin (Finset.mem_insert_self v W')) (hWW'.trans hW'S)
    · exact hAS hc (Finset.mem_of_mem_erase hhc')
  have hheads_eq : activeHeads A₁ = activeHeads A := by
    ext x
    grind
  have hsup_sub : activeSupports A₁ ⊆ activeSupports A := fun x hx => by
    simp only [A₁, mem_activeSupports, Finset.mem_insert, Finset.mem_erase] at hx ⊢
    rcases hx with ⟨h', W'', (h'eq | ⟨_, hmem⟩), hxW⟩
    · cases h'eq
      exact ⟨h, W', hin, hWW' hxW⟩
    · exact ⟨h', W'', hmem, hxW⟩
  have hnone₁ : (∃ W₀, (none, W₀) ∈ A) → ∃ W₀, (none, W₀) ∈ A₁ := fun ⟨W₀, hW₀⟩ => by
    simp only [A₁, Finset.mem_insert, Finset.mem_erase]
    grind
  exact ⟨hA₁_S, hnone₁, bwOf_removeBlack_of_heads_eq (G := G) hSK hAS hheads_eq hsup_sub⟩

private theorem bw_step_cut_activeSets {u : V} {h : Option V} {W₁ W₂ : Finset V}
    {A : Finset (HornClause V)} (hin : (h, W₁ ∪ W₂) ∈ A) :
    let A₁ := insert (some u, W₁) (insert (h, insert u W₂) (A.erase (h, W₁ ∪ W₂)))
    activeHeads A₁ = insert u (activeHeads A) ∧
      activeSupports A₁ = insert u (activeSupports A) := by
  intro A₁
  refine ⟨?_, ?_⟩
  · ext x
    grind
  · ext x
    grind

private theorem bw_step_cut_setup {G : Digraph V} {S : Finset V} {K : ℕ} (hSK : S.card ≤ K)
    {u : V} {h : Option V} {W₁ W₂ : Finset V} (huS : u ∈ S)
    {A : Finset (HornClause V)} (hin : (h, W₁ ∪ W₂) ∈ A) (hAS : ∀ hc ∈ A, hc.verts ⊆ S) :
    let A₁ := insert (some u, W₁) (insert (h, insert u W₂) (A.erase (h, W₁ ∪ W₂)))
    (∀ hc ∈ A₁, hc.verts ⊆ S) ∧
    ((∃ W₀, (none, W₀) ∈ A) → ∃ W₀, (none, W₀) ∈ A₁) ∧
    (blackWhitePebbleGame G (K + 1)).MTr (bwOf A) [.placeWhite u, .removeBlack u] (bwOf A₁) := by
  intro A₁
  have hW12 : W₁ ∪ W₂ ⊆ S := (HornClause.snd_subset_verts (h, W₁ ∪ W₂)).trans (hAS _ hin)
  have hA₁_S : ∀ hc ∈ A₁, hc.verts ⊆ S := by
    intro hc hhc
    dsimp only [A₁] at hhc
    rcases Finset.mem_insert.1 hhc with rfl | hhc'
    · exact Finset.insert_subset huS (Finset.subset_union_left.trans hW12)
    · rcases Finset.mem_insert.1 hhc' with rfl | hhc''
      · rcases h with _ | v
        · exact Finset.insert_subset huS (Finset.subset_union_right.trans hW12)
        · exact Finset.insert_subset
            (hAS (some v, W₁ ∪ W₂) hin (Finset.mem_insert_self v _))
            (Finset.insert_subset huS (Finset.subset_union_right.trans hW12))
      · exact hAS hc (Finset.mem_of_mem_erase hhc'')
  obtain ⟨hheads₁, hsup₁⟩ := bw_step_cut_activeSets (u := u) hin
  have hcardA : (bwOf A).card ≤ K := (bwOf_card_le hAS).trans hSK
  have hmid_card : (⟨(bwOf A).black, insert u (bwOf A).white⟩ : BWConfig V).card ≤ K + 1 := by
    have := Finset.card_insert_le u (bwOf A).white
    simp only [BWConfig.card] at hcardA ⊢; omega
  have hfin_eq : (⟨(bwOf A).black.erase u, insert u (bwOf A).white⟩ : BWConfig V) = bwOf A₁ := by
    ext x
    · simp only [A₁, bwOf, hheads₁, hsup₁, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
      tauto
    · simp only [A₁, bwOf, hheads₁]
  have hnone₁ : (∃ W₀, (none, W₀) ∈ A) → ∃ W₀, (none, W₀) ∈ A₁ := fun ⟨W₀, hW₀⟩ => by
    simp only [A₁, Finset.mem_insert, Finset.mem_erase]; grind
  exact ⟨hA₁_S, hnone₁, .stepL ⟨.placeWhite, hmid_card⟩
    (.stepL ⟨hfin_eq ▸ .removeBlack, (bwOf_card_le hA₁_S).trans (hSK.trans (Nat.le_succ K))⟩ .refl)⟩

/-- Replacing a single element `e = (h, W)` of an active set `A` along a `HornDerives S H h W`
derivation yields an active set `A' ⊆ A.erase e ∪ H` reachable in `blackWhitePebbleGame G (K + 1)`
by moves supported in `S`, preserving `∃ W₀, (none, W₀) ∈ A`. -/
private theorem bw_step_of_hornDerives {G : Digraph V} {S : Finset V} {K : ℕ} (hSK : S.card ≤ K)
    {H : Finset (HornClause V)} :
    ∀ {h : Option V} {W : Finset V}, HornDerives S H h W →
      ∀ (A : Finset (HornClause V)), (h, W) ∈ A → (∀ hc ∈ A, hc.verts ⊆ S) →
        ∃ A' : Finset (HornClause V),
          (∀ hc ∈ A', hc ∈ A.erase (h, W) ∨ hc ∈ H) ∧
          (∀ hc ∈ A', hc.verts ⊆ S) ∧
          ((∃ W₀, (none, W₀) ∈ A) → (∃ W₀, (none, W₀) ∈ A')) ∧
          ∃ ms, (blackWhitePebbleGame G (K + 1)).MTr (bwOf A) ms (bwOf A') ∧
            ∀ mv ∈ ms, mv.vertex ∈ S := by
  intro h W hder
  induction hder with
  | @mem h W hmem =>
    intro A hin hAS
    refine ⟨A, fun hc hhc => ?_, hAS, id, [], .refl, by simp⟩
    by_cases heq : hc = (h, W)
    · exact Or.inr (heq ▸ hmem)
    · exact Or.inl (Finset.mem_erase.2 ⟨heq, hhc⟩)
  | @weaken h W W' _ hWW' hW'S _ ih =>
    intro A hin hAS
    obtain ⟨hA₁_S, hnone₁, ms₁, hms₁, hmv₁⟩ := bw_step_weaken_setup (G := G) hSK hWW' hW'S hin hAS
    obtain ⟨A', hA'_mem, hA'_S, hA'_none, ms₂, hms₂, hmv₂⟩ :=
      ih _ (Finset.mem_insert_self _ _) hA₁_S
    refine ⟨A', fun hc hhc => ?_, hA'_S, fun hn => hA'_none (hnone₁ hn),
      ms₁ ++ ms₂, LTS.MTr.comp _ hms₁ hms₂,
      fun mv hmv => (List.mem_append.1 hmv).elim (hmv₁ mv) (hmv₂ mv)⟩
    rcases hA'_mem hc hhc with h1 | h2
    · exact Or.inl ((Finset.mem_insert.1 (Finset.mem_erase.1 h1).2).resolve_left
        (Finset.mem_erase.1 h1).1)
    · exact Or.inr h2
  | @cut u h W₁ W₂ huS _ _ _ ih₁ ih₂ =>
    intro A hin hAS
    obtain ⟨hA₁_S, hnone₁, hms₁⟩ := bw_step_cut_setup (G := G) hSK huS hin hAS
    have hmv₁ : ∀ mv ∈ ([BWMove.placeWhite u, BWMove.removeBlack u] : List (BWMove V)),
        mv.vertex ∈ S := fun mv hmv => by
      rcases List.mem_cons.1 hmv with rfl | hmv'
      · exact huS
      · rw [List.mem_singleton.1 hmv']
        exact huS
    obtain ⟨A₂, hA₂_mem, hA₂_S, hA₂_none, ms₂, hms₂, hmv₂⟩ :=
      ih₁ _ (Finset.mem_insert_self _ _) hA₁_S
    have hmem_from_A₂ : ∀ hc ∈ A₂, hc ≠ (h, insert u W₂) → hc ∈ A.erase (h, W₁ ∪ W₂) ∨ hc ∈ H :=
      fun hc hhc hne₂ => (hA₂_mem hc hhc).elim (fun h3 => by
        obtain ⟨hne₁, hhc₁⟩ := Finset.mem_erase.1 h3
        exact Or.inl (((Finset.mem_insert.1 hhc₁).resolve_left hne₁ |>
          Finset.mem_insert.1).resolve_left hne₂)) Or.inr
    by_cases he₂ : (h, insert u W₂) ∈ A₂
    · obtain ⟨A₃, hA₃_mem, hA₃_S, hA₃_none, ms₃, hms₃, hmv₃⟩ := ih₂ A₂ he₂ hA₂_S
      refine ⟨A₃, fun hc hhc => (hA₃_mem hc hhc).elim (fun h1 =>
          hmem_from_A₂ hc (Finset.mem_erase.1 h1).2 (Finset.mem_erase.1 h1).1) Or.inr,
        hA₃_S, fun hn => hA₃_none (hA₂_none (hnone₁ hn)),
        [BWMove.placeWhite u, BWMove.removeBlack u] ++ ms₂ ++ ms₃,
        LTS.MTr.comp _ (LTS.MTr.comp _ hms₁ hms₂) hms₃, fun mv hmv => ?_⟩
      simp only [List.mem_append] at hmv
      rcases hmv with (hm1 | hm2) | hm3
      · exact hmv₁ mv hm1
      · exact hmv₂ mv hm2
      · exact hmv₃ mv hm3
    · exact ⟨A₂, fun hc hhc => hmem_from_A₂ hc hhc fun h => he₂ (h ▸ hhc), hA₂_S,
        fun hn => hA₂_none (hnone₁ hn),
        [BWMove.placeWhite u, BWMove.removeBlack u] ++ ms₂, LTS.MTr.comp _ hms₁ hms₂,
        fun mv hmv => (List.mem_append.1 hmv).elim (hmv₁ mv) (hmv₂ mv)⟩

/-- Iteratively reduce every element of `A \ H` into `H` via `bw_step_of_hornDerives`, touching
only vertices in `S`. -/
private theorem bw_step_all_le {G : Digraph V} {S : Finset V} {K : ℕ} (hSK : S.card ≤ K)
    {H : Finset (HornClause V)} :
    ∀ (n : ℕ) (A : Finset (HornClause V)),
      (A \ H).card ≤ n → (∀ hc ∈ A, hc.verts ⊆ S) →
      (∀ hc ∈ A, HornDerives S H hc.1 hc.2) →
      ∃ A' : Finset (HornClause V), A' ⊆ H ∧
        ((∃ W₀, (none, W₀) ∈ A) → (∃ W₀, (none, W₀) ∈ A')) ∧
        ∃ ms, (blackWhitePebbleGame G (K + 1)).MTr (bwOf A) ms (bwOf A') ∧
          ∀ mv ∈ ms, mv.vertex ∈ S := by
  intro n
  induction n with
  | zero =>
    intro A hcard _ _
    exact ⟨A, Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)),
      id, [], .refl, by simp⟩
  | succ n ih =>
    intro A hcard hAS hAder
    by_cases hemp : A \ H = ∅
    · exact ⟨A, Finset.sdiff_eq_empty_iff_subset.1 hemp, id, [], .refl, by simp⟩
    · obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.1 hemp
      obtain ⟨heA, _⟩ := Finset.mem_sdiff.1 he
      obtain ⟨A₁, hA₁_mem, hA₁_S, hA₁_none, ms₁, hms₁, hmv₁⟩ :=
        bw_step_of_hornDerives (G := G) hSK (hAder e heA) A heA hAS
      have hdiff_sub : A₁ \ H ⊆ (A \ H).erase e := fun x hx => by
        obtain ⟨hxA₁, hxH⟩ := Finset.mem_sdiff.1 hx
        rcases hA₁_mem x hxA₁ with h1 | h2
        · obtain ⟨hne, hxA⟩ := Finset.mem_erase.1 h1
          exact Finset.mem_erase.2 ⟨hne, Finset.mem_sdiff.2 ⟨hxA, hxH⟩⟩
        · exact absurd h2 hxH
      have hcard_le : (A₁ \ H).card ≤ n := by finset_card [hdiff_sub, he, hcard]
      have hA₁_der : ∀ hc ∈ A₁, HornDerives S H hc.1 hc.2 := fun hc hhc => by
        rcases hA₁_mem hc hhc with h1 | h2
        · exact hAder hc (Finset.mem_of_mem_erase h1)
        · exact .mem h2
      obtain ⟨A', hA'_sub, hA'_none, ms₂, hms₂, hmv₂⟩ := ih A₁ hcard_le hA₁_S hA₁_der
      exact ⟨A', hA'_sub, fun hn => hA'_none (hA₁_none hn),
        ms₁ ++ ms₂, LTS.MTr.comp _ hms₁ hms₂,
        fun mv hmv => (List.mem_append.1 hmv).elim (hmv₁ mv) (hmv₂ mv)⟩

private theorem bw_erase_prop_notMem_heads {G : Digraph V} {S : Finset V} {K : ℕ}
    (v : V) {A A' : Finset (HornClause V)} (hvS : v ∈ S)
    (hpred : ∀ u, G.Adj u v → u ∈ (bwOf A).pebbles) (hcardA : (bwOf A).card ≤ K)
    (hsup_sub : activeSupports A' ⊆ activeSupports A) (hBS : (bwOf A).black ⊆ S)
    (hheads_eq : activeHeads A' = (activeHeads A).erase v) :
    ∃ ms, (blackWhitePebbleGame G (K + 1)).MTr (bwOf A) ms (bwOf A') ∧
      ∀ mv ∈ ms, mv.vertex ∈ S := by
  have hmid1_card : (⟨insert v (bwOf A).black, (bwOf A).white⟩ : BWConfig V).card ≤ K + 1 := by
    have := Finset.card_insert_le v (bwOf A).black
    simp only [BWConfig.card] at hcardA ⊢
    omega
  have hstep1 : (blackWhitePebbleGame G (K + 1)).Tr (bwOf A) (.placeBlack v)
      ⟨insert v (bwOf A).black, (bwOf A).white⟩ := ⟨.placeBlack hpred, hmid1_card⟩
  have hpred1 : ∀ u, G.Adj u v →
      u ∈ (⟨insert v (bwOf A).black, (bwOf A).white⟩ : BWConfig V).pebbles := fun u huv => by
    rcases Finset.mem_union.1 (hpred u huv) with hb | hw
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hb)
    · exact Finset.mem_union_right _ hw
  have hmid2_card :
      (⟨insert v (bwOf A).black, (bwOf A).white.erase v⟩ : BWConfig V).card ≤ K + 1 := by
    have := Finset.card_le_card (Finset.erase_subset v (bwOf A).white)
    simp only [BWConfig.card] at hmid1_card ⊢
    omega
  have hstep2 : (blackWhitePebbleGame G (K + 1)).Tr
      ⟨insert v (bwOf A).black, (bwOf A).white⟩ (.removeWhite v)
      ⟨insert v (bwOf A).black, (bwOf A).white.erase v⟩ := ⟨.removeWhite hpred1, hmid2_card⟩
  have hB_sub : (bwOf A').black ⊆ insert v (bwOf A).black := fun x hx => by
    simp only [bwOf, hheads_eq, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert] at hx ⊢
    by_cases hxv : x = v
    · exact Or.inl hxv
    · exact Or.inr ⟨hsup_sub hx.1, fun hh => hx.2 ⟨hxv, hh⟩⟩
  obtain ⟨ms₃, hms₃, hmv₃⟩ := exists_mTr_removeBlack_subset (G := G) hB_sub
    (Finset.insert_subset hvS hBS) hmid2_card
  have heq : (⟨(bwOf A').black, (bwOf A).white.erase v⟩ : BWConfig V) = bwOf A' := by
    ext <;> simp [bwOf, hheads_eq]
  rw [heq] at hms₃
  refine ⟨.placeBlack v :: .removeWhite v :: ms₃, .stepL hstep1 (.stepL hstep2 hms₃),
    fun mv hmv => ?_⟩
  rcases List.mem_cons.1 hmv with rfl | hmv'
  · exact hvS
  · rcases List.mem_cons.1 hmv' with rfl | hmv''
    · exact hvS
    · exact hmv₃ mv hmv''

/-- Removing a propagation axiom `(some v, pred(v))` from an active set `A` is simulated by
placing a black pebble on `v` (all predecessors are already pebbled in `bwOf A`), removing `v`'s
white pebble if no other clause has head `v`, and removing no-longer-needed black pebbles, touching
only vertices in `S`. -/
private theorem bw_erase_prop_axiom [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {S : Finset V} {K : ℕ} (hSK : S.card ≤ K) (v : V) (A : Finset (HornClause V))
    (hAS : ∀ hc ∈ A, hc.verts ⊆ S)
    (hin : (some v, Finset.univ.filter (G.Adj · v)) ∈ A) :
    ∃ ms, (blackWhitePebbleGame G (K + 1)).MTr (bwOf A) ms
      (bwOf (A.erase (some v, Finset.univ.filter (G.Adj · v)))) ∧
      ∀ mv ∈ ms, mv.vertex ∈ S := by
  let e : HornClause V := (some v, Finset.univ.filter (G.Adj · v))
  let A' := A.erase e
  have hvS : v ∈ S := hAS e hin (Finset.mem_insert_self v _)
  have hpred : ∀ u, G.Adj u v → u ∈ (bwOf A).pebbles := fun u huv => by
    rw [bwOf_pebbles]
    exact Finset.mem_union_left _ (mem_activeSupports.2
      ⟨some v, _, hin, Finset.mem_filter.2 ⟨Finset.mem_univ u, huv⟩⟩)
  have hsup_sub : activeSupports A' ⊆ activeSupports A :=
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset e A)
  by_cases hvH : v ∈ activeHeads A'
  · have hheads_eq : activeHeads A' = activeHeads A := by
      ext x
      grind
    exact bwOf_removeBlack_of_heads_eq (G := G) hSK hAS hheads_eq hsup_sub
  · have hheads_eq : activeHeads A' = (activeHeads A).erase v := by
      ext x
      grind
    exact bw_erase_prop_notMem_heads v hvS hpred ((bwOf_card_le hAS).trans hSK) hsup_sub
      (fun _ hx => bwOf_pebbles_subset hAS (Finset.mem_union_left _ hx)) hheads_eq

/-- Removing the sink axiom `(none, {t})` from an active set `A`: `t` is already pebbled in
`bwOf A`, and erasing `(none, {t})` removes at most black pebbles within `S`. -/
private theorem bw_erase_sink_axiom {G : Digraph V} {S : Finset V} {K : ℕ}
    (hSK : S.card ≤ K) (t : V) (A : Finset (HornClause V))
    (hAS : ∀ hc ∈ A, hc.verts ⊆ S) (hin : (none, {t}) ∈ A) :
    t ∈ (bwOf A).pebbles ∧
      ∃ ms, (blackWhitePebbleGame G (K + 1)).MTr (bwOf A) ms (bwOf (A.erase (none, {t}))) ∧
        ∀ mv ∈ ms, mv.vertex ∈ S :=
  ⟨bwOf_pebbles A ▸ Finset.mem_union_left _
      (mem_activeSupports.2 ⟨none, {t}, hin, Finset.mem_singleton_self t⟩),
    bwOf_removeBlack_of_heads_eq (G := G) hSK hAS
      (by
        ext x
        grind)
      (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ A))⟩

private abbrev BWStepResult (G : Digraph V) (K : ℕ) (t : V)
    (H A₂ : Finset (HornClause V)) (S : Finset V) : Prop :=
  (∃ ms₁ ms₂ C, (blackWhitePebbleGame G (K + 1)).MTr (bwOf A₂) ms₁ C ∧
      t ∈ C.pebbles ∧ (∀ mv ∈ ms₁, mv.vertex ∈ S) ∧
      ∃ A₁ : Finset (HornClause V), A₁ ⊆ H ∧
        (blackWhitePebbleGame G (K + 1)).MTr C ms₂ (bwOf A₁) ∧
        (∀ mv ∈ ms₂, mv.vertex ∈ S)) ∨
  (∃ A₁ : Finset (HornClause V), A₁ ⊆ H ∧
      ((∃ W₀, (none, W₀) ∈ A₂) → (∃ W₀, (none, W₀) ∈ A₁)) ∧
      ∃ ms₀, (blackWhitePebbleGame G (K + 1)).MTr (bwOf A₂) ms₀ (bwOf A₁) ∧
        ∀ mv ∈ ms₀, mv.vertex ∈ S)

private abbrev BWChunksResult (G : Digraph V) (K : ℕ) (t : V)
    (H A' : Finset (HornClause V)) (chunks : List (List (BWMove V))) : Prop :=
  (∃ ms₁ ms₂ C, ms₁ ++ ms₂ = chunks.flatten ∧
      (blackWhitePebbleGame G (K + 1)).MTr (bwOf A') ms₁ C ∧ t ∈ C.pebbles ∧
      ∃ A : Finset (HornClause V), A ⊆ H ∧
        (blackWhitePebbleGame G (K + 1)).MTr C ms₂ (bwOf A)) ∨
  (∃ A : Finset (HornClause V), A ⊆ H ∧
      ((∃ W₀, (none, W₀) ∈ A') → (∃ W₀, (none, W₀) ∈ A)) ∧
      (blackWhitePebbleGame G (K + 1)).MTr (bwOf A') chunks.flatten (bwOf A))

private theorem space_step_pure_to_bw {G : Digraph V} {d s : ℕ} (t : V)
    {M₁ M₂ : Finset (Clause (V × Bool))} (hM₁card : M₁.card ≤ s) (hM₂card : M₂.card ≤ s)
    (hM₂_ent : ∀ σ : V × Bool → Bool, (∀ C ∈ M₁, C.eval σ = true) → ∀ C ∈ M₂, C.eval σ = true)
    (H : Finset (HornClause V)) (hH : HornModel M₁ H) :
    ∃ H₂ : Finset (HornClause V), HornModel M₂ H₂ ∧
      ∀ A₂ : Finset (HornClause V), A₂ ⊆ H₂ →
        ∃ S : Finset V, S.card ≤ 2 * s + d + 1 ∧ BWStepResult G (2 * s + d + 1) t H A₂ S := by
  let K := 2 * s + d + 1
  let S := supportVars M₁ ∪ supportVars M₂
  have hSK : S.card ≤ K := by
    have h1 := supportVars_card_le M₁; have h2 := supportVars_card_le M₂
    dsimp only [S, K]; finset_card [h1, h2, hM₁card, hM₂card]
  obtain ⟨H₂, hH₂, hH₂_der⟩ := exists_horn_of_entails_sat hH.1
    (fun hc hhc => (hH.2.1 hc hhc).trans Finset.subset_union_left)
    M₂ Finset.subset_union_right fun β hβ => by
      obtain ⟨σ, rfl, hσ⟩ := hH.2.2 β hβ
      exact ⟨σ, rfl, hM₂_ent σ hσ⟩
  refine ⟨H₂, hH₂, fun A₂ hA₂ => ⟨S, hSK, ?_⟩⟩
  obtain ⟨A₁, hA₁_sub, hA₁_none, ms₁, hms₁, hmv₁⟩ := bw_step_all_le (G := G) hSK
    (A₂ \ H).card A₂ le_rfl
    (fun hc hhc => (hH₂.2.1 hc (hA₂ hhc)).trans Finset.subset_union_right)
    (fun hc hhc => hH₂_der hc (hA₂ hhc))
  exact Or.inr ⟨A₁, hA₁_sub, hA₁_none, ms₁, hms₁, hmv₁⟩

omit [DecidableEq V] in
private theorem mem_xorPebbling_horn [Fintype V] {G : Digraph V} [DecidableRel G.Adj] {t : V}
    {c : Clause (V × Bool)} (hc : c ∈ xorPebbling G t) :
    (c ∈ sinkClauses t ∧ ∀ σ, xorVal σ t = false → c.eval σ = true) ∨
      (∃ v : V, ∀ σ, ((∀ u, G.Adj u v → xorVal σ u = true) → xorVal σ v = true) →
        c.eval σ = true) := by
  rcases List.mem_append.1 hc with hs | hp
  · refine Or.inl ⟨hs, fun σ hst => ?_⟩
    simp only [sinkClauses, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact eval_xorTrueClause_of_false _ hst
  · obtain ⟨v, _, hcv⟩ := List.mem_flatMap.1 hp
    refine Or.inr ⟨v, fun σ hprop => ?_⟩
    have hvc := (eval_vertexClauses_eq_true_iff
      (Finset.univ.filter (G.Adj · v)).toList v).2 fun hus =>
        hprop fun u huv => hus u (Finset.mem_toList.2
          (Finset.mem_filter.2 ⟨Finset.mem_univ u, huv⟩))
    exact (CNF.eval_eq_true_iff σ _).1 hvc c hcv

private theorem space_step_download_to_bw {G : Digraph V} {d s : ℕ} (t : V)
    {M₁ : Finset (Clause (V × Bool))} {c : Clause (V × Bool)}
    (hM₁card : M₁.card ≤ s) (hM₂card : (insert c M₁).card ≤ s)
    (H : Finset (HornClause V)) (hH : HornModel M₁ H)
    (hax : HornClause V) (hax_nt : hax.NonTaut) (hax_card : hax.verts.card ≤ d + 1)
    (hax_ent : ∀ σ : V × Bool → Bool, hax.eval (xorVal σ) → c.eval σ = true)
    (hax_erase : ∀ (S : Finset V), S.card ≤ 2 * s + d + 1 →
      ∀ (A₂ A₁' : Finset (HornClause V)), A₁'.erase hax ⊆ H →
      (∀ hc ∈ A₁', hc.verts ⊆ S) → hax ∈ A₁' →
      ((∃ W₀, (none, W₀) ∈ A₂) → (∃ W₀, (none, W₀) ∈ A₁')) →
      ∀ ms₁, (blackWhitePebbleGame G (2 * s + d + 2)).MTr (bwOf A₂) ms₁ (bwOf A₁') →
      (∀ mv ∈ ms₁, mv.vertex ∈ S) → BWStepResult G (2 * s + d + 1) t H A₂ S) :
    ∃ H₂ : Finset (HornClause V), HornModel (insert c M₁) H₂ ∧
      ∀ A₂ : Finset (HornClause V), A₂ ⊆ H₂ →
        ∃ S : Finset V, S.card ≤ 2 * s + d + 1 ∧ BWStepResult G (2 * s + d + 1) t H A₂ S := by
  let K := 2 * s + d + 1
  let H₁' := insert hax H
  let S := supportVars M₁ ∪ supportVars (insert c M₁) ∪ hax.verts
  have hSK : S.card ≤ K := by
    have h1 := supportVars_card_le M₁; have h2 := supportVars_card_le (insert c M₁)
    dsimp only [S, K]; finset_card [h1, h2, hM₁card, hM₂card, hax_card]
  have hH₁'_S : ∀ hc ∈ H₁', hc.verts ⊆ S := fun hc hhc =>
    (Finset.mem_insert.1 hhc).elim (fun h => h ▸ Finset.subset_union_right)
      (fun h => (hH.2.1 hc h).trans (Finset.subset_union_left.trans Finset.subset_union_left))
  obtain ⟨H₂, hH₂, hH₂_der⟩ := exists_horn_of_entails_sat
    (fun hc hhc => (Finset.mem_insert.1 hhc).elim (fun h => h ▸ hax_nt) (hH.1 hc))
    hH₁'_S (insert c M₁) (Finset.subset_union_right.trans Finset.subset_union_left) fun β hβ => by
      obtain ⟨σ, rfl, hσ⟩ := hH.2.2 β fun hc hhc => hβ hc (Finset.mem_insert_of_mem hhc)
      exact ⟨σ, rfl, fun C hC => (Finset.mem_insert.1 hC).elim
        (fun h => h ▸ hax_ent σ (hβ hax (Finset.mem_insert_self _ _))) (hσ C)⟩
  refine ⟨H₂, hH₂, fun A₂ hA₂ => ⟨S, hSK, ?_⟩⟩
  obtain ⟨A₁', hA₁'_sub, hA₁'_none, ms₁, hms₁, hmv₁⟩ := bw_step_all_le (G := G) hSK
    (A₂ \ H₁').card A₂ le_rfl
    (fun hc hhc => (hH₂.2.1 hc (hA₂ hhc)).trans
      (Finset.subset_union_right.trans Finset.subset_union_left))
    (fun hc hhc => hH₂_der hc (hA₂ hhc))
  by_cases hhax : hax ∈ A₁'
  · exact hax_erase S hSK A₂ A₁'
      (fun hc hhc => (Finset.mem_insert.1 (hA₁'_sub (Finset.mem_erase.1 hhc).2)).resolve_left
        (Finset.mem_erase.1 hhc).1)
      (fun hc hhc => hH₁'_S hc (hA₁'_sub hhc)) hhax hA₁'_none ms₁ hms₁ hmv₁
  · exact Or.inr ⟨A₁', fun hc hhc =>
      (Finset.mem_insert.1 (hA₁'_sub hhc)).resolve_left fun h => hhax (h ▸ hhc),
      hA₁'_none, ms₁, hms₁, hmv₁⟩

/-- Single-step Horn extraction and footprint-bounded backward black-white pebbling simulation. -/
private theorem space_step_to_bw [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hirrefl : ∀ v, ¬ G.Adj v v)
    {d s : ℕ} (hd : ∀ v, (Finset.univ.filter (G.Adj · v)).card ≤ d) (t : V)
    {M₁ M₂ : Finset (Clause (V × Bool))} {m : ConfigMove (V × Bool)}
    (htr : ((xorPebbling G t).configLTS s).Tr M₁ m M₂) (hM₁card : M₁.card ≤ s)
    (H : Finset (HornClause V)) (hH : HornModel M₁ H) :
    ∃ H₂ : Finset (HornClause V), HornModel M₂ H₂ ∧
      ∀ A₂ : Finset (HornClause V), A₂ ⊆ H₂ →
        ∃ S : Finset V, S.card ≤ 2 * s + d + 1 ∧ BWStepResult G (2 * s + d + 1) t H A₂ S := by
  obtain ⟨hstep, hM₂card⟩ := htr
  cases hstep with
  | @download c hc =>
    rcases mem_xorPebbling_horn hc with ⟨_, hc_sink⟩ | ⟨v, hc_prop⟩
    · refine space_step_download_to_bw t hM₁card hM₂card H hH
        (none, {t}) (fun _ h => by cases h) (by simp [HornClause.verts])
        (fun σ hax => hc_sink σ (by
          cases ht : xorVal σ t
          · rfl
          · exact (hax fun _ hw => by rw [Finset.mem_singleton.1 hw]; exact ht).elim))
        (fun S hSK A₂ A₁' hsubH hA₁'_S hhax _ ms₁ hms₁ hmv₁ => ?_)
      obtain ⟨ht_peb, ms₂, hms₂, hmv₂⟩ := bw_erase_sink_axiom (G := G) hSK t A₁' hA₁'_S hhax
      exact Or.inl ⟨ms₁, ms₂, bwOf A₁', hms₁, ht_peb, hmv₁, A₁'.erase _, hsubH, hms₂, hmv₂⟩
    · refine space_step_download_to_bw t hM₁card hM₂card H hH
        (some v, Finset.univ.filter (G.Adj · v))
        (fun w hw hmem => by cases hw; exact hirrefl v (Finset.mem_filter.1 hmem).2)
        (by have := Finset.card_insert_le v (Finset.univ.filter (G.Adj · v)); have := hd v
            dsimp only [HornClause.verts]; omega)
        (fun σ hax => hc_prop σ fun hpred => hax fun u hu => hpred u (Finset.mem_filter.1 hu).2)
        (fun S hSK A₂ A₁' hsubH hA₁'_S hhax hA₁'_none ms₁ hms₁ hmv₁ => ?_)
      obtain ⟨ms₂, hms₂, hmv₂⟩ := bw_erase_prop_axiom (G := G) hSK v A₁' hA₁'_S hhax
      have hnone' : (∃ W₀, (none, W₀) ∈ A₂) →
          ∃ W₀, (none, W₀) ∈ A₁'.erase (some v, Finset.univ.filter (G.Adj · v)) := fun hn₂ => by
        obtain ⟨W₀, hW₀⟩ := hA₁'_none hn₂
        exact ⟨W₀, Finset.mem_erase.2 ⟨fun heq => (by cases congrArg Prod.fst heq), hW₀⟩⟩
      exact Or.inr ⟨A₁'.erase _, hsubH, hnone', ms₁ ++ ms₂, LTS.MTr.comp _ hms₁ hms₂,
        fun mv hmv => (List.mem_append.1 hmv).elim (hmv₁ mv) (hmv₂ mv)⟩
  | @infer c₁ c₂ v h₁ h₂ _ _ =>
    exact space_step_pure_to_bw t hM₁card hM₂card (fun σ hσ C hC =>
      (Finset.mem_insert.1 hC).elim (fun h => h ▸ Clause.eval_resolvent v (hσ c₁ h₁) (hσ c₂ h₂))
        (hσ C)) H hH
  | erase c =>
    exact space_step_pure_to_bw t hM₁card hM₂card
      (fun σ hσ C hC => hσ C (Finset.mem_of_mem_erase hC)) H hH

/-- Compose an existing chunk sequence `chunks₂` (`A₃ ⇝ A₂ ⊆ H₂`) with one backward step
`H₂ ⇝ H₁` of support `S₁`. -/
private theorem bwChunks_append_step {G : Digraph V} {K : ℕ} {t : V}
    {H₁ H₂ A₃ : Finset (HornClause V)} {chunks₂ : List (List (BWMove V))}
    (hres₂ : BWChunksResult G K t H₂ A₃ chunks₂)
    (hback₁ : ∀ A₂ ⊆ H₂, ∃ S₁ : Finset V, S₁.card ≤ K ∧ BWStepResult G K t H₁ A₂ S₁) :
    ∃ (ch₁ : List (BWMove V)) (S₁ : Finset V), S₁.card ≤ K ∧
      (∀ mv ∈ ch₁, mv.vertex ∈ S₁) ∧ BWChunksResult G K t H₁ A₃ (chunks₂ ++ [ch₁]) := by
  have hflat (ch₁ : List (BWMove V)) : (chunks₂ ++ [ch₁]).flatten = chunks₂.flatten ++ ch₁ := by
    simp
  rcases hres₂ with ⟨ms₁, ms₂, C, hflat₂, h1, htC, A₂, hA₂, h2⟩ | ⟨A₂, hA₂, hn₂, h0⟩
  · obtain ⟨S₁, hS₁, hstep₁⟩ := hback₁ A₂ hA₂
    rcases hstep₁ with
      ⟨ms₃, ms₄, _, h3, _, hmv₃, A₁, hA₁, h4, hmv₄⟩ | ⟨A₁, hA₁, _, ms₃, h3, hmv₃⟩
    · exact ⟨ms₃ ++ ms₄, S₁, hS₁, fun mv hmv => (List.mem_append.1 hmv).elim (hmv₃ mv) (hmv₄ mv),
        Or.inl ⟨ms₁, ms₂ ++ (ms₃ ++ ms₄), C, by rw [hflat, ← hflat₂, List.append_assoc],
          h1, htC, A₁, hA₁, LTS.MTr.comp _ h2 (LTS.MTr.comp _ h3 h4)⟩⟩
    · exact ⟨ms₃, S₁, hS₁, hmv₃, Or.inl ⟨ms₁, ms₂ ++ ms₃, C,
        by rw [hflat, ← hflat₂, List.append_assoc], h1, htC, A₁, hA₁, LTS.MTr.comp _ h2 h3⟩⟩
  · obtain ⟨S₁, hS₁, hstep₁⟩ := hback₁ A₂ hA₂
    rcases hstep₁ with
      ⟨ms₁, ms₂, C, h1, htC, hmv₁, A₁, hA₁, h2, hmv₂⟩ | ⟨A₁, hA₁, hn₁, ms₁, h1, hmv₁⟩
    · exact ⟨ms₁ ++ ms₂, S₁, hS₁, fun mv hmv => (List.mem_append.1 hmv).elim (hmv₁ mv) (hmv₂ mv),
        Or.inl ⟨chunks₂.flatten ++ ms₁, ms₂, C, by rw [hflat, List.append_assoc],
          LTS.MTr.comp _ h0 h1, htC, A₁, hA₁, h2⟩⟩
    · exact ⟨ms₁, S₁, hS₁, hmv₁,
        Or.inr ⟨A₁, hA₁, fun hn₃ => hn₁ (hn₂ hn₃), by rw [hflat]; exact LTS.MTr.comp _ h0 h1⟩⟩

/-- **Main inductive footprint-bounded space-to-pebbling simulation** along any run of
`(xorPebbling G t).configLTS s`. -/
private theorem space_mTr_to_bw [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hirrefl : ∀ v, ¬ G.Adj v v)
    {d s : ℕ} (hd : ∀ v, (Finset.univ.filter (G.Adj · v)).card ≤ d) (t : V)
    {M M' : Finset (Clause (V × Bool))} {ms : List (ConfigMove (V × Bool))}
    (hrun : ((xorPebbling G t).configLTS s).MTr M ms M') (hMcard : M.card ≤ s)
    (H : Finset (HornClause V)) (hH : HornModel M H) :
    ∃ H' : Finset (HornClause V), HornModel M' H' ∧
      ∀ A' : Finset (HornClause V), A' ⊆ H' →
        ∃ chunks : List (List (BWMove V)),
          chunks.length ≤ ms.length ∧
          (∀ ch ∈ chunks, ∃ S : Finset V, S.card ≤ 2 * s + d + 1 ∧ ∀ mv ∈ ch, mv.vertex ∈ S) ∧
          BWChunksResult G (2 * s + d + 1) t H A' chunks := by
  induction hrun generalizing H with
  | refl =>
    exact ⟨H, hH, fun A' hA' => ⟨[], by simp, by simp, Or.inr ⟨A', hA', id, .refl⟩⟩⟩
  | @stepL M₁ m M₂ ms M₃ htr hrest ih =>
    obtain ⟨H₂, hH₂, hback₁⟩ := space_step_to_bw hirrefl hd t htr hMcard H hH
    obtain ⟨H₃, hH₃, hback₂⟩ := ih htr.2 H₂ hH₂
    refine ⟨H₃, hH₃, fun A₃ hA₃ => ?_⟩
    obtain ⟨chunks₂, hlen₂, hsupp₂, hres₂⟩ := hback₂ A₃ hA₃
    obtain ⟨ch₁, S₁, hS₁, hch₁, hres⟩ := bwChunks_append_step hres₂ hback₁
    refine ⟨chunks₂ ++ [ch₁], ?_, fun ch hch => (List.mem_append.1 hch).elim (hsupp₂ ch)
      fun h => ⟨S₁, hS₁, List.mem_singleton.1 h ▸ hch₁⟩, hres⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- Shared chunked black-white pebbling simulation from any clause-space-`s` Resolution refutation
run of `xorPebbling G t` on a loopless digraph of maximum in-degree `≤ d`. -/
private theorem chunked_bw_of_mTr [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hirrefl : ∀ v, ¬ G.Adj v v) {d s : ℕ}
    (hd : ∀ v, (Finset.univ.filter (G.Adj · v)).card ≤ d) {t : V}
    {ms : List (ConfigMove (V × Bool))} {M : Finset (Clause (V × Bool))}
    (hrun : ((xorPebbling G t).configLTS s).MTr ∅ ms M) (hnil : [] ∈ M) :
    ChunkedBWPebbling G (2 * s + d + 2) (2 * s + d + 1) (ms.length + 1) t := by
  obtain ⟨H', hH', hback⟩ := space_mTr_to_bw hirrefl hd t hrun (by simp) ∅
    ⟨by simp, by simp, fun β _ =>
      ⟨fun p => if p.2 then β p.1 else false, funext fun v => by simp [xorVal], by simp⟩⟩
  let S := supportVars M
  have hMcard : M.card ≤ s := by
    have hgen : ∀ {A B : Finset (Clause (V × Bool))} {ms' : List (ConfigMove (V × Bool))},
        ((xorPebbling G t).configLTS s).MTr A ms' B → A.card ≤ s → B.card ≤ s := by
      intro A B ms' htr
      induction htr with
      | refl => exact id
      | stepL hstep _ ih => exact fun _ => ih hstep.2
    exact hgen hrun (by simp)
  have hS_le : S.card ≤ 2 * s + d + 1 := by have := supportVars_card_le M; dsimp only [S]; omega
  have hder_bot : HornDerives S H' none ∅ := by
    rcases hornDerives_of_entails_clause hH'.1 hH'.2.1 (W_D := ∅) (H_D := ∅)
        (by simp) (Finset.empty_subset _) fun β hβ _ => by
      obtain ⟨σ, _, hσ⟩ := hH'.2.2 β hβ
      simpa using hσ [] hnil with hbot | ⟨_, hmem, _⟩
    · exact hbot
    · simp at hmem
  have hinit_bw : bwOf ({(none, ∅)} : Finset (HornClause V)) = .empty := by
    ext x <;> simp [bwOf]
  obtain ⟨A', hA'_sub, hA'_none, ms₀, hms₀, hmv₀⟩ := bw_step_all_le (G := G) hS_le
    ({(none, ∅)} \ H').card {(none, ∅)} le_rfl
    (fun hc hhc => by rw [Finset.mem_singleton.1 hhc]; simp [HornClause.verts])
    (fun hc hhc => by rw [Finset.mem_singleton.1 hhc]; exact hder_bot)
  rw [hinit_bw] at hms₀
  obtain ⟨chunks, hclen, hcsupp, hres⟩ := hback A' hA'_sub
  rcases hres with ⟨ms₁, ms₂, C, hflat, h1, htC, A₀, hA₀, h2⟩ | ⟨A₀, hA₀, hn₀, _⟩
  · have hbw₀ : bwOf A₀ = .empty := by
      rw [Finset.subset_empty.1 hA₀]; ext x <;> simp [bwOf]
    rw [hbw₀] at h2
    exact ⟨ms₀ :: chunks, by simp only [List.length_cons]; omega,
      fun ch hch => (List.mem_cons.1 hch).elim (fun h => h ▸ ⟨S, hS_le, hmv₀⟩) (hcsupp ch),
      ms₀ ++ ms₁, ms₂, C, by simp only [List.flatten_cons, List.append_assoc, ← hflat],
      LTS.MTr.comp _ hms₀ h1, htC, h2⟩
  · obtain ⟨W₀, hW₀⟩ := hn₀ (hA'_none ⟨∅, Finset.mem_singleton_self _⟩)
    exact absurd (hA₀ hW₀) (Finset.notMem_empty _)

/-- **Footprint-bounded black-white simulation of space-and-time Resolution**: on any finite
loopless digraph `G` of maximum in-degree at most `d`, any Resolution refutation of
`xorPebbling G t` in clause space `s` and configuration-move length `L` yields a
`ChunkedBWPebbling G (2 * s + d + 2) (2 * s + d + 1) (L + 1) t`. -/
theorem chunkedBWPebbling_of_refutableInSpaceAndTime_xorPebbling [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hirrefl : ∀ v, ¬ G.Adj v v) {d s L : ℕ}
    (hd : ∀ v, (Finset.univ.filter (G.Adj · v)).card ≤ d) {t : V}
    (h : (xorPebbling G t).RefutableInSpaceAndTime s L) :
    ChunkedBWPebbling G (2 * s + d + 2) (2 * s + d + 1) (L + 1) t := by
  obtain ⟨ms, M, hrun, hnil, hlen⟩ := h
  obtain ⟨chunks, hclen, hcsupp, ms₁, ms₂, C, hflat, h1, htC, h2⟩ :=
    chunked_bw_of_mTr hirrefl hd hrun hnil
  exact ⟨chunks, hclen.trans (Nat.add_le_add_right hlen 1), hcsupp, ms₁, ms₂, C, hflat, h1, htC, h2⟩

/-- **Ben-Sasson–Nordström clause-space to black-white pebbling theorem**: on any finite loopless
digraph `G` of maximum in-degree at most `d`, every Resolution refutation of `xorPebbling G t` in
clause space `s` yields a visiting black-white pebbling of `(G, t)` using at most `2 * s + d + 2`
pebbles. -/
theorem blackWhitePebblable_of_refutableInSpace_xorPebbling [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hirrefl : ∀ v, ¬ G.Adj v v) {d s : ℕ}
    (hd : ∀ v, (Finset.univ.filter (G.Adj · v)).card ≤ d) {t : V}
    (h : (xorPebbling G t).RefutableInSpace s) :
    BlackWhitePebblable G (2 * s + d + 2) t := by
  obtain ⟨_, _, hrun, hnil⟩ := h
  obtain ⟨_, _, _, ms₁, ms₂, C, _, h1, htC, h2⟩ := chunked_bw_of_mTr hirrefl hd hrun hnil
  exact ⟨ms₁, ms₂, C, h1, htC, h2⟩

/-- **Resolution clause-space lower bound from visiting black-white pebbling price**: on any finite
loopless digraph `G` of maximum in-degree at most `d`, every Resolution refutation of
`xorPebbling G t` in clause space `s` satisfies `blackWhitePebblingPrice G t ≤ 2 * s + d + 2`. -/
theorem blackWhitePebblingPrice_le_of_refutableInSpace_xorPebbling [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hirrefl : ∀ v, ¬ G.Adj v v) {d s : ℕ}
    (hd : ∀ v, (Finset.univ.filter (G.Adj · v)).card ≤ d) {t : V}
    (h : (xorPebbling G t).RefutableInSpace s) :
    blackWhitePebblingPrice G t ≤ 2 * s + d + 2 := by
  exact_mod_cast
    blackWhitePebblingPrice_le (blackWhitePebblable_of_refutableInSpace_xorPebbling hirrefl hd h)

end SpaceToPebbling

/-! ### 5. Unconditional `Ω(√N)` clause-space vs. width-`6` and linear-size separation -/

section PyramidSeparation

private theorem pyramid_wellFounded (h : ℕ) : WellFounded (pyramid h).Adj :=
  Subrelation.wf (r := InvImage (· < ·) PyramidVertex.level)
    (fun {u v} huv => by simp only [InvImage, pyramid_adj] at huv ⊢; omega)
    (measure PyramidVertex.level).wf

/-- Every vertex of `pyramid h` has in-degree at most `2`. -/
theorem pyramid_inDeg_le_two (h : ℕ) (v : PyramidVertex h) :
    (Finset.univ.filter ((pyramid h).Adj · v)).card ≤ 2 := by
  by_cases hv : v.level = 0
  · have hemp : Finset.univ.filter ((pyramid h).Adj · v) = ∅ := by
      ext u; simp [pyramid_adj, hv]
    rw [hemp]; simp
  · let y : PyramidVertex h := ⟨v.level - 1, v.pos, by have := v.le; omega⟩
    let z : PyramidVertex h := ⟨v.level - 1, v.pos + 1, by have := v.le; omega⟩
    have hsub : Finset.univ.filter ((pyramid h).Adj · v) ⊆ {y, z} := fun u hu => by
      have hadj := (Finset.mem_filter.1 hu).2
      simp only [pyramid_adj] at hadj
      simp only [Finset.mem_insert, Finset.mem_singleton, PyramidVertex.ext_iff, y, z]
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

/-- Every clause of `xorPebbling (pyramid h) (PyramidVertex.top h)` has width at most `6`. -/
private theorem width_le_six_xorPebbling_pyramid (h : ℕ) {c : Clause (PyramidVertex h × Bool)}
    (hc : c ∈ xorPebbling (pyramid h) (PyramidVertex.top h)) : c.width ≤ 6 :=
  width_le_of_mem_xorPebbling (pyramid_inDeg_le_two h) (PyramidVertex.top h) hc

/-- `xorPebbling (pyramid h) (PyramidVertex.top h)` has a constant-width (`≤ 6`) Resolution
refutation for every `h`. -/
theorem refutableInWidth_xorPebbling_pyramid (h : ℕ) :
    (xorPebbling (pyramid h) (PyramidVertex.top h)).RefutableInWidth 6 :=
  refutableInWidth_xorPebbling (pyramid_wellFounded h) (pyramid_inDeg_le_two h)
    (PyramidVertex.top h)

private theorem card_pyramidVertex_prod_bool (h : ℕ) :
    Fintype.card (PyramidVertex h × Bool) = (h + 1) * (h + 2) := by
  rw [Fintype.card_prod, PyramidVertex.card h, Fintype.card_bool]
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self (h + 1)
  have hm' : (h + 1) * (h + 2) = 2 * m := by
    rw [show h + 2 = h + 1 + 1 by omega, hm, Nat.two_mul]
  rw [hm', Nat.mul_div_cancel_left m (by decide), Nat.mul_comm]

/-- `xorPebbling (pyramid h) (PyramidVertex.top h)` has a linear-size Resolution refutation of at
most `13 * (h + 1) * (h + 2) + 5` lines (`13 * N + 5`, where `N = (h + 1) * (h + 2)` is the number
of propositional variables). -/
theorem refutableInSize_xorPebbling_pyramid (h : ℕ) :
    (xorPebbling (pyramid h) (PyramidVertex.top h)).RefutableInSize
      (13 * (h + 1) * (h + 2) + 5) := by
  have h1 := refutableInSize_xorPebbling (pyramid_wellFounded h) (pyramid_inDeg_le_two h)
    (PyramidVertex.top h)
  have hN := card_pyramidVertex_prod_bool h
  rw [Fintype.card_prod, Fintype.card_bool] at hN
  exact h1.mono (by rw [Nat.mul_assoc 13, ← hN]; omega)

/-- **Pyramid clause-space lower bound** (Ben-Sasson–Nordström + Klawe): for every `h ≥ 1`, any
Resolution refutation of `xorPebbling (pyramid h) (PyramidVertex.top h)` in clause space `s`
satisfies `(h + 1) / 2 ≤ 2 * s + 2` (and hence `h ≤ 4 * s + 4`). -/
theorem le_clauseSpace_xorPebbling_pyramid {h s : ℕ} (hh : h ≠ 0)
    (hsp : (xorPebbling (pyramid h) (PyramidVertex.top h)).RefutableInSpace s) :
    (h + 1) / 2 ≤ 2 * s + 2 := by
  have hlb := blackWhitePebblingPrice_le_of_refutableInSpace_xorPebbling
    (fun v hv => by simp [pyramid_adj] at hv) (pyramid_inDeg_le_two h) hsp
  rw [blackWhitePebblingPrice_pyramid_top hh] at hlb
  have hlb' : (h + 1) / 2 + 2 ≤ 2 * s + 2 + 2 := by exact_mod_cast hlb
  omega

/-- **Unconditional `Ω(√N)` clause-space vs. constant-width (`≤ 6`) and linear-size (`O(N)`)
Resolution separation (Atserias–Dalmau cannot be reversed)**: for every height `h ≥ 1`, letting
`φ := xorPebbling (pyramid h) (PyramidVertex.top h)` over `N = (h + 1) * (h + 2)` variables:
1. every clause of `φ` has width at most `6`;
2. `φ` has a single Resolution refutation of simultaneous width at most `6` and at most
   `13 * N + 5` lines;
3. every Resolution refutation of `φ` in clause space `s` satisfies `h ≤ 4 * s + 4` and
   `N ≤ (4 * s + 6) ^ 2` (equivalently `Nat.sqrt N ≤ 4 * s + 6`). -/
theorem exists_resolution_width_size_space_separation (h : ℕ) (hh : h ≠ 0) :
    let φ := xorPebbling (pyramid h) (PyramidVertex.top h)
    let N := Fintype.card (PyramidVertex h × Bool)
    N = (h + 1) * (h + 2) ∧
    (∀ c ∈ φ, c.width ≤ 6) ∧
    (∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 13 * N + 5 ∧ ∀ c ∈ ls, c.width ≤ 6) ∧
    ∀ s, φ.RefutableInSpace s → h ≤ 4 * s + 4 ∧ N ≤ (4 * s + 6) ^ 2 := by
  have hN := card_pyramidVertex_prod_bool h
  refine ⟨hN, fun c hc => width_le_six_xorPebbling_pyramid h hc, ?_, fun s hsp => ?_⟩
  · obtain ⟨ls, hls, hnil, hlen, hw⟩ :=
      exists_refutation_xorPebbling (pyramid_wellFounded h) (pyramid_inDeg_le_two h)
        (PyramidVertex.top h)
    refine ⟨ls, hls, hnil, ?_, hw⟩
    rw [Fintype.card_prod, Fintype.card_bool]
    omega
  · have h1 := le_clauseSpace_xorPebbling_pyramid hh hsp
    have hh_le : h ≤ 4 * s + 4 := by omega
    refine ⟨hh_le, ?_⟩
    rw [hN, sq]
    exact Nat.mul_le_mul (by omega) (by omega)

end PyramidSeparation

end Cslib.Logic.PL.CNF.PebblingSpace

