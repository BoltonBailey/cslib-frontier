/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Logics.Propositional.CNF.ExactThree
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Push

/-!
# Circle-Graph `[1, 2]`-Domination Gadget Construction

Intermediate step toward Theorem 2 (`NP`-completeness of `[1, 2]`-domination on circle graphs) of
[Alambardar Meybodi and Poureidi][AlambardarMeybodiPoureidi2024] (§3, pp. 18–22, Figs. 10–13),
not Theorem 2 itself. This module defines discrete circle-chord graphs, `[1, 2]`-dominating sets,
canonical `[0, 2|V|)` endpoint compression, and the circle-graph gadget construction mapping an
`IsExactThreeDistinct` formula `φ` (`m = φ.length` clauses, `t = repetitionCount φ` variable
repetitions) to a circle graph `reductionGraph φ` and target size
`reductionBound φ = 7 * m + 2 * t`.
Its companion `CslibFrontier.Computability.Complexity.Problems.CircleOneTwoDomination.Proofs`
proves the two combinatorial correctness directions (after §3, Lemmas 12–13).

**Scope and model boundary.** This module formalizes the combinatorial circle-graph gadget
construction and realization (§3, pp. 18–21, Figs. 10–13) on `CNF ℕ` and `Graph`. The encoded
decision problem, polynomial-time computability certificates, `NP` membership, and Theorem 2
(`NP`-completeness) live in
`CslibFrontier.Computability.Complexity.Problems.CircleOneTwoDomination.NPComplete`.

## Source mapping (§3, pp. 18–21)

* **Clause intervals (Fig. 10, p. 18):** clause `j < φ.length` occupies chord endpoints in
  `[128 * j, 128 * j + 128)` with 34 vertices `34 * j + g` (`g : Fin 34`) placed at
  `(baseL g, baseR g)`.
* **Literal blocks (Fig. 11, pp. 18–19):** for each literal position `r ∈ {0, 1, 2}`
  (corresponding to `l = r + 1` in clause `C_j`), `6 * r + 0` is the truth chord `t_j^l`,
  `6 * r + 1, 6 * r + 2` are the pair `a_j^l`, `6 * r + 3, 6 * r + 4` are the pair `p_j^l`, and
  `6 * r + 5` is the false chord `f_j^l`. The 10-point truth and false intervals at
  `slotBase r true` and `slotBase r false` lie inside `t_j^l` before `a_j^l` and inside `f_j^l`
  after `p_j^l`.
* **Selection and guard chords (Fig. 12, pp. 19–20):** `18, 19, 20` are the three independent claw
  leaves of center `c_1 = 21`; `22` is guard `g_1`; `23, 24, 25, 26, 27, 28` realize
  `u_{13}, u_{12}, u_{23}, w_{12}, w_{23}, w_{13}`; `29` is guard `g_2`; `30` is claw center `c_2`;
  and `31, 32, 33` are its three independent claw leaves.
* **Consistency blocks (Fig. 13, pp. 20–21):** each occurrence `idx < 3 * φ.length` with a next
  same-variable occurrence `nextOcc φ idx = some idx'` spawns two 5-vertex blocks (`b = 0` from the
  truth interval and `b = 1` from the false interval): vertex `q = 0` is the connection chord
  (`tf`/`ft` for matching polarities, `tt`/`ff` for opposite polarities), `q = 1` is the claw
  center `s_e` anchored at its left endpoint, and `q ∈ {2, 3, 4}` are its three independent claw
  leaves.

## Main definitions

* `Cslib.Complexity.CircleOneTwoDomination.ChordsAlternate`,
  `Cslib.Complexity.CircleOneTwoDomination.IsCircleChordPlacement`,
  `Cslib.Complexity.CircleOneTwoDomination.IsCircleChordGraph`: discrete circle-chord graphs.
* `Cslib.Complexity.CircleOneTwoDomination.IsOneTwoDominatingSet`: `[1, 2]`-dominating sets on
  `Cslib.Complexity.Graph` (§1.1, p. 2).
* `Cslib.Complexity.CircleOneTwoDomination.reductionGraph`,
  `Cslib.Complexity.CircleOneTwoDomination.reductionBound`: the circle-graph reduction instance and
  bound `7m + 2t`.

## Main results

* `Cslib.Complexity.CircleOneTwoDomination.exists_canonical_circleChordPlacement`: canonical
  compression of any finite circle-chord placement into `[0, 2|V|)`.
* `Cslib.Complexity.CircleOneTwoDomination.isOneTwoDominatingSet_iff_toSimpleGraph`:
  characterization of `IsOneTwoDominatingSet` in terms of `Graph.toSimpleGraph.Adj`.
* `Cslib.Complexity.CircleOneTwoDomination.reductionGraph_isCircleChordGraph`: circle-graph
  realization step toward Theorem 2 (§3, pp. 18–21): every `IsExactThreeDistinct` formula maps to a
  circle graph.

## References

* [M. Alambardar Meybodi and A. Poureidi, *On $[1, 2]$-Domination in Interval and Circle Graphs*,
  DMTCS 26:3 #6 (2024)][AlambardarMeybodiPoureidi2024], §1.1 (pp. 2–3) and §3 (pp. 18–22).
-/

public section

namespace Cslib.Complexity.CircleOneTwoDomination

open Cslib.Logic.PL Cslib.Complexity

/-! ### 1. Discrete Circle-Chord Graphs and `[1, 2]`-Domination -/

/-- Two chords `(a, b)` and `(c, d)` (with `a < b`, `c < d`) alternate around a circle iff
`a < c < b < d` or `c < a < d < b`. -/
@[expose]
def ChordsAlternate (a b c d : ℕ) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)

/-- Executable Boolean test for `ChordsAlternate`. -/
@[expose]
def chordsAlternateBool (a b c d : ℕ) : Bool :=
  (decide (a < c) && decide (c < b) && decide (b < d)) ||
  (decide (c < a) && decide (a < d) && decide (d < b))

/-- `chordsAlternateBool` decides `ChordsAlternate`. -/
theorem chordsAlternateBool_eq_true_iff (a b c d : ℕ) :
    chordsAlternateBool a b c d = true ↔ ChordsAlternate a b c d := by
  simp [chordsAlternateBool, ChordsAlternate, and_assoc]

theorem chordsAlternate_symm {a b c d : ℕ} :
    ChordsAlternate a b c d ↔ ChordsAlternate c d a b :=
  or_comm

theorem chordsAlternate_irrefl (a b : ℕ) : ¬ ChordsAlternate a b a b := by
  rintro (⟨h, _, _⟩ | ⟨h, _, _⟩) <;> exact lt_irrefl _ h

private theorem chordsAlternate_add_left (k a b c d : ℕ) :
    ChordsAlternate (k + a) (k + b) (k + c) (k + d) ↔ ChordsAlternate a b c d := by
  simp only [ChordsAlternate, Nat.add_lt_add_iff_left]

/-- A discrete circle-chord placement of `G` in `[0, M)`: every vertex `v` gets a chord
`(l v, r v)` with `l v < r v < M`, all `2 |V|` endpoints are pairwise distinct, and distinct
vertices are adjacent iff their chords alternate. -/
@[expose]
def IsCircleChordPlacement {V : Type*} (G : SimpleGraph V) (l r : V → ℕ) (M : ℕ) : Prop :=
  (∀ v : V, l v < r v ∧ r v < M) ∧
  (∀ u v : V, u ≠ v → l u ≠ l v ∧ l u ≠ r v ∧ r u ≠ l v ∧ r u ≠ r v) ∧
  (∀ u v : V, u ≠ v → (G.Adj u v ↔ ChordsAlternate (l u) (r u) (l v) (r v)))

/-- A simple graph is a **circle graph** if it admits a discrete circle-chord placement
([Alambardar Meybodi and Poureidi][AlambardarMeybodiPoureidi2024], §1.1, pp. 2–3). -/
@[expose]
def IsCircleChordGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (M : ℕ) (l r : V → ℕ), IsCircleChordPlacement G l r M

/-- Every finite circle graph admits a canonical placement into `[0, 2 * |V|)`. -/
theorem exists_canonical_circleChordPlacement {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsCircleChordGraph G) :
    ∃ l r : V → ℕ, IsCircleChordPlacement G l r (2 * Fintype.card V) := by
  classical
  obtain ⟨M, l, r, hlr, hdisj, hadj⟩ := hG
  let S : Finset ℕ := (Finset.univ.image l) ∪ (Finset.univ.image r)
  have hdisj_img : Disjoint (Finset.univ.image l) (Finset.univ.image r) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hx2
    by_cases huv : u = v
    · subst huv; exact ne_of_lt (hlr u).1 hv.symm
    · exact (hdisj u v huv).2.1 hv.symm
  have hScard : S.card = 2 * Fintype.card V := by
    rw [Finset.card_union_of_disjoint hdisj_img,
      Finset.card_image_of_injective _ (fun u v h ↦ by
        by_contra hne; exact (hdisj u v hne).1 h),
      Finset.card_image_of_injective _ (fun u v h ↦ by
        by_contra hne; exact (hdisj u v hne).2.2.2 h),
      Finset.card_univ, two_mul]
  let e : S ≃o Fin (2 * Fintype.card V) := (S.orderIsoOfFin hScard).symm
  have hlS : ∀ v, l v ∈ S := fun v ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hrS : ∀ v, r v ∈ S := fun v ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hlt_iff (x y : S) : (e x : ℕ) < (e y : ℕ) ↔ (x : ℕ) < (y : ℕ) := e.lt_iff_lt
  have hne_of_ne {x y : S} (h : (x : ℕ) ≠ (y : ℕ)) : (e x : ℕ) ≠ (e y : ℕ) :=
    fun heq ↦ h (congrArg Subtype.val (e.injective (Fin.ext heq)))
  refine ⟨fun v ↦ (e ⟨l v, hlS v⟩ : ℕ), fun v ↦ (e ⟨r v, hrS v⟩ : ℕ),
    fun v ↦ ⟨(hlt_iff ⟨l v, hlS v⟩ ⟨r v, hrS v⟩).mpr (hlr v).1, (e ⟨r v, hrS v⟩).isLt⟩,
    fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · have hd := hdisj u v huv
    exact ⟨hne_of_ne hd.1, hne_of_ne hd.2.1, hne_of_ne hd.2.2.1, hne_of_ne hd.2.2.2⟩
  · rw [hadj u v huv]
    simp only [ChordsAlternate, hlt_iff]

/-- A finite set `D` of declared vertices of `G` is a **`[1, 2]`-dominating set**
([Alambardar Meybodi and Poureidi][AlambardarMeybodiPoureidi2024], §1.1, p. 2) if every declared
vertex outside `D` has at least one and at most two neighbors in `D`. Because `D` contains only
declared vertices and `Graph.adjBool` checks distinctness and undirected edge membership,
self-loops, duplicate or reversed edges, edges with undeclared endpoints, and repeated entries in
`G.vertices` have no effect. -/
@[expose]
def IsOneTwoDominatingSet (G : Graph) (D : Finset ℕ) : Prop :=
  (∀ v ∈ D, v ∈ G.vertices) ∧
  ∀ v ∈ G.vertices, v ∉ D →
    1 ≤ (D.filter fun u ↦ G.adjBool v u = true).card ∧
    (D.filter fun u ↦ G.adjBool v u = true).card ≤ 2

instance instDecidableIsOneTwoDominatingSet (G : Graph) (D : Finset ℕ) :
    Decidable (IsOneTwoDominatingSet G D) :=
  inferInstanceAs <| Decidable <|
    (∀ v ∈ D, v ∈ G.vertices) ∧
    ∀ v ∈ G.vertices, v ∉ D →
      1 ≤ (D.filter fun u ↦ G.adjBool v u = true).card ∧
      (D.filter fun u ↦ G.adjBool v u = true).card ≤ 2

/-- Characterization of `IsOneTwoDominatingSet` in terms of `G.toSimpleGraph.Adj`. -/
theorem isOneTwoDominatingSet_iff_toSimpleGraph (G : Graph) (D : Finset ℕ) :
    IsOneTwoDominatingSet G D ↔
      (∀ v ∈ D, v ∈ G.vertices) ∧
      ∀ v ∈ G.vertices, v ∉ D →
        letI := Classical.propDecidable
        1 ≤ (D.filter (G.toSimpleGraph.Adj v)).card ∧
        (D.filter (G.toSimpleGraph.Adj v)).card ≤ 2 := by
  classical
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ imp_congr_right fun _ ↦ ?_
  have hfilt : (D.filter fun u ↦ G.adjBool v u = true) =
      D.filter (G.toSimpleGraph.Adj v) :=
    Finset.filter_congr fun u _ ↦ Graph.adjBool_eq_true_iff G v u
  rw [hfilt]

/-! ### 2. The 34-Vertex Clause Gadget (128-Slot Block) -/

/-- Left endpoints of the 34 vertices of a clause gadget inside `[0, 128)`. -/
@[expose]
def baseL (g : Fin 34) : ℕ :=
  match g.val with
  | 0 => 0   | 1 => 11  | 2 => 12  | 3 => 13  | 4 => 14  | 5 => 15
  | 6 => 30  | 7 => 41  | 8 => 42  | 9 => 43  | 10 => 44 | 11 => 45
  | 12 => 60 | 13 => 71 | 14 => 72 | 15 => 73 | 16 => 74 | 17 => 75
  | 18 => 90 | 19 => 91 | 20 => 92 | 21 => 93 | 22 => 97 | 23 => 99
  | 24 => 100 | 25 => 103 | 26 => 105 | 27 => 106 | 28 => 110
  | 29 => 113 | 30 => 119 | 31 => 121 | 32 => 122 | _ => 123

/-- Right endpoints of the 34 vertices of a clause gadget inside `[0, 128)`. -/
@[expose]
def baseR (g : Fin 34) : ℕ :=
  match g.val with
  | 0 => 16  | 1 => 102 | 2 => 101 | 3 => 18  | 4 => 17  | 5 => 29
  | 6 => 46  | 7 => 109 | 8 => 108 | 9 => 48  | 10 => 47 | 11 => 59
  | 12 => 76 | 13 => 116 | 14 => 115 | 15 => 78 | 16 => 77 | 17 => 89
  | 18 => 96 | 19 => 95 | 20 => 94 | 21 => 98 | 22 => 104 | 23 => 107
  | 24 => 114 | 25 => 117 | 26 => 111 | 27 => 112 | 28 => 118
  | 29 => 120 | 30 => 124 | 31 => 127 | 32 => 126 | _ => 125

/-- Adjacency inside the 34-vertex clause gadget. -/
def clauseAdj (g h : Fin 34) : Bool :=
  chordsAlternateBool (baseL g) (baseR g) (baseL h) (baseR h)

/-- Start offset of the 10-point truth or false interval for literal `r ∈ {0, 1, 2}`. -/
@[expose]
def slotBase (r : ℕ) (isTrue : Bool) : ℕ :=
  30 * r + (if isTrue then 1 else 19)

/-- Canonical size-7 `[1, 2]`-dominating set of a clause gadget for `(b0, b1, b2) ≠ (0, 0, 0)`. -/
def clauseDomList (b0 b1 b2 : Bool) : List (Fin 34) :=
  let lit0 : Fin 34 := if b0 then 0 else 5
  let lit1 : Fin 34 := if b1 then 6 else 11
  let lit2 : Fin 34 := if b2 then 12 else 17
  let uw : List (Fin 34) :=
    if b1 then [23, 28]
    else if b0 then [25, 26]
    else [24, 27]
  [lit0, lit1, lit2, 21, 30] ++ uw

theorem clauseAdj_irrefl (g : Fin 34) : clauseAdj g g = false := by
  revert g; decide

private theorem baseL_lt_baseR (g : Fin 34) : baseL g < baseR g ∧ baseR g < 128 := by
  revert g; decide

theorem clauseDomList_valid (b0 b1 b2 : Bool) (hsat : b0 = true ∨ b1 = true ∨ b2 = true) :
    (clauseDomList b0 b1 b2).Nodup ∧
    (clauseDomList b0 b1 b2).length = 7 ∧
    ∀ v : Fin 34, v ∉ clauseDomList b0 b1 b2 →
      let c := ((clauseDomList b0 b1 b2).filter (clauseAdj v)).length
      1 ≤ c ∧ c ≤ 2 := by
  revert b0 b1 b2 hsat; decide

theorem clauseDomList_no_a (b0 b1 b2 : Bool) (s : Fin 3) (q : Fin 2) :
    (⟨6 * s.val + 1 + q.val, by omega⟩ : Fin 34) ∉ clauseDomList b0 b1 b2 := by
  revert b0 b1 b2 s q; decide

theorem clauseDomList_tf_mem (b0 b1 b2 : Bool) (r : Fin 3) (fl' : Bool) :
    (⟨6 * r.val + (if fl' then 0 else 5), by
      have := r.isLt
      cases fl' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩ : Fin 34) ∈
      clauseDomList b0 b1 b2 ↔
      (match r.val with | 0 => b0 | 1 => b1 | _ => b2) = fl' := by
  revert b0 b1 b2 r fl'; decide

theorem clause_no_single_dom_uw :
    ∀ g : Fin 34,
      ∃ u ∈ ([23, 24, 25, 26, 27, 28] : List (Fin 34)), u ≠ g ∧ clauseAdj u g = false := by
  decide

theorem clause_uw_neighbors_in_B5 :
    ∀ u ∈ ([23, 24, 25, 26, 27, 28] : List (Fin 34)), ∀ g : Fin 34,
      clauseAdj u g = true →
      g ∈ ([1, 2, 7, 8, 13, 14, 22, 23, 24, 25, 26, 27, 28, 29] : List (Fin 34)) := by
  decide

theorem clause_p_neighbors (r : Fin 3) (q : Fin 2) (g : Fin 34) :
    clauseAdj ⟨6 * r.val + 3 + q.val, by omega⟩ g = true →
      g.val = 6 * r.val ∨ g.val = 6 * r.val + 5 := by
  revert r q g; decide

theorem clause_c_leaves_only :
    (∀ l ∈ ([18, 19, 20] : List (Fin 34)), ∀ g : Fin 34, clauseAdj l g = true ↔ g = 21) ∧
    (∀ l ∈ ([31, 32, 33] : List (Fin 34)), ∀ g : Fin 34, clauseAdj l g = true ↔ g = 30) := by
  decide

theorem clause_all_false_forces_a1 :
    let B5 : List (Fin 34) := [1, 2, 7, 8, 13, 14, 22, 23, 24, 25, 26, 27, 28, 29]
    ∀ x ∈ B5, ∀ y ∈ B5,
      (∀ v : Fin 34, v ∉ ([5, 11, 17, 21, 30, x, y] : List (Fin 34)) →
        let c := (([5, 11, 17, 21, 30, x, y] : List (Fin 34)).filter (clauseAdj v)).length
        1 ≤ c ∧ c ≤ 2) →
      x = 7 ∨ x = 8 ∨ y = 7 ∨ y = 8 := by
  decide

private theorem base_contains_slot_point (g : Fin 34) (r : Fin 3) (isTrue : Bool) (b : Bool) :
    let pos := slotBase r.val isTrue + (if b then 8 else 0)
    (baseL g < pos ∧ pos < baseR g) ↔
      (g.val = 6 * r.val + (if isTrue then 0 else 5)) ∨
      ∃ s : Fin 3, (if isTrue then s.val < r.val else s.val ≤ r.val) ∧
        (g.val = 6 * s.val + 1 ∨ g.val = 6 * s.val + 2) := by
  revert g r isTrue b; decide

private theorem base_not_in_claw (g : Fin 34) (r : Fin 3) (isTrue : Bool) :
    ¬ (slotBase r.val isTrue + 1 ≤ baseL g ∧ baseL g ≤ slotBase r.val isTrue + 9) ∧
    ¬ (slotBase r.val isTrue + 1 ≤ baseR g ∧ baseR g ≤ slotBase r.val isTrue + 9) := by
  revert g r isTrue; decide

private theorem slotBase_sep (r1 r2 : Fin 3) (b1 b2 : Bool) (h : r1 ≠ r2 ∨ b1 ≠ b2) :
    slotBase r1.val b1 + 9 < slotBase r2.val b2 ∨
      slotBase r2.val b2 + 9 < slotBase r1.val b1 := by
  revert r1 r2 b1 b2 h; decide

private theorem slotBase_lt_128 (r : Fin 3) (b : Bool) (o : Fin 10) :
    slotBase r.val b + o.val < 128 := by
  revert r b o; decide

/-! ### 3. Full Reduction Graph `G(φ)` for `EUThreeSAT` -/

/-- Literal `(var, pol)` at occurrence `idx = 3 * j + r` of `φ`. -/
@[expose]
def literalAt (φ : CNF ℕ) (idx : ℕ) : Literal ℕ :=
  (φ.getD (idx / 3) []).getD (idx % 3) (0, false)

/-- Next occurrence index `idx' > idx` (`idx' < 3 * φ.length`) of the same variable as `idx`. -/
@[expose]
def nextOcc (φ : CNF ℕ) (idx : ℕ) : Option ℕ :=
  (List.range (3 * φ.length)).find? fun idx' ↦
    decide (idx < idx') && decide ((literalAt φ idx').1 = (literalAt φ idx).1)

/-- Number of variable repetitions `t = ∑_x (occ(x) - 1)` in `φ`. -/
@[expose]
def repetitionCount (φ : CNF ℕ) : ℕ :=
  (List.range (3 * φ.length)).countP fun idx ↦ (nextOcc φ idx).isSome

/-- Target `[1, 2]`-domination bound `k = 7m + 2t`. -/
@[expose]
def reductionBound (φ : CNF ℕ) : ℕ :=
  7 * φ.length + 2 * repetitionCount φ

/-- Active vertex IDs of `G(φ)`. -/
@[expose]
def redVertices (φ : CNF ℕ) : List ℕ :=
  let m := φ.length
  List.range (34 * m) ++
    ((List.range (3 * m)).filter fun idx ↦ (nextOcc φ idx).isSome).flatMap fun idx ↦
      [0, 1].flatMap fun b ↦
        let s := 2 * idx + b
        (List.range 5).map fun q ↦ 34 * m + 5 * s + q

/-- Left endpoint of vertex `v` in `G(φ)` (within `[0, 128 * m)`). -/
@[expose]
def chordL (φ : CNF ℕ) (v : ℕ) : ℕ :=
  let m := φ.length
  if v < 34 * m then
    128 * (v / 34) + baseL ⟨v % 34, Nat.mod_lt _ (by decide)⟩
  else
    let off := v - 34 * m
    let s := off / 5
    let q := off % 5
    let idx := s / 2
    let isTrue := decide (s % 2 = 0)
    let sb := 128 * (idx / 3) + slotBase (idx % 3) isTrue
    match q with
    | 0 => sb + 8
    | 1 => sb + 4
    | 2 => sb + 1
    | 3 => sb + 2
    | _ => sb + 3

/-- Right endpoint of vertex `v` in `G(φ)` (within `[0, 128 * m)`). -/
@[expose]
def chordR (φ : CNF ℕ) (v : ℕ) : ℕ :=
  let m := φ.length
  if v < 34 * m then
    128 * (v / 34) + baseR ⟨v % 34, Nat.mod_lt _ (by decide)⟩
  else
    let off := v - 34 * m
    let s := off / 5
    let q := off % 5
    let idx := s / 2
    let isTrue := decide (s % 2 = 0)
    let sb := 128 * (idx / 3) + slotBase (idx % 3) isTrue
    match q with
    | 0 =>
      match nextOcc φ idx with
      | some idx' =>
        let samePol := decide ((literalAt φ idx).2 = (literalAt φ idx').2)
        let isTrue' := if samePol then !isTrue else isTrue
        128 * (idx' / 3) + slotBase (idx' % 3) isTrue'
      | none => sb + 9
    | 1 => sb + 9
    | 2 => sb + 7
    | 3 => sb + 6
    | _ => sb + 5

/-- Edges of `G(φ)`: all pairs `(u, v)` with `u, v ∈ redVertices φ`, `u < v`, and alternating
chords. -/
@[expose]
def redEdges (φ : CNF ℕ) : List (ℕ × ℕ) :=
  let V := redVertices φ
  V.flatMap fun u ↦
    (V.filter fun v ↦
      decide (u < v) && chordsAlternateBool (chordL φ u) (chordR φ u) (chordL φ v) (chordR φ v)).map
      fun v ↦ (u, v)

/-- The circle graph `G(φ)` of the reduction (`Cslib.Complexity.Graph`). -/
@[expose]
def reductionGraph (φ : CNF ℕ) : Graph :=
  ⟨redVertices φ, redEdges φ⟩

/-! ### 4. Structural Properties & Circle-Chord Placement -/

theorem mem_redVertices_iff {φ : CNF ℕ} {v : ℕ} :
    v ∈ redVertices φ ↔
      v < 34 * φ.length ∨
      ∃ idx < 3 * φ.length, (nextOcc φ idx).isSome ∧
        ∃ b < 2, ∃ q < 5, v = 34 * φ.length + 5 * (2 * idx + b) + q := by
  simp only [redVertices, List.mem_append, List.mem_range, List.mem_flatMap, List.mem_filter,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | ⟨idx, ⟨hidx, hnext⟩, b, hb, q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨idx, hidx, hnext, b, by rcases hb with rfl | rfl <;> omega, q, hq, rfl⟩
  · rintro (h | ⟨idx, hidx, hnext, b, hb, q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨idx, ⟨hidx, hnext⟩, b, by omega, q, hq, rfl⟩

private theorem reductionGraph_adj_iff {φ : CNF ℕ} {u v : ℕ}
    (hu : u ∈ redVertices φ) (hv : v ∈ redVertices φ) (hne : u ≠ v) :
    (reductionGraph φ).toSimpleGraph.Adj u v ↔
      ChordsAlternate (chordL φ u) (chordR φ u) (chordL φ v) (chordR φ v) := by
  rw [Graph.toSimpleGraph_adj]
  simp only [reductionGraph, redEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, chordsAlternateBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨a, _, b, ⟨_, _, halt⟩, rfl, rfl⟩ | ⟨a, _, b, ⟨_, _, halt⟩, rfl, rfl⟩⟩
    · exact halt
    · exact chordsAlternate_symm.mp halt
  · intro halt
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨u, hu, v, ⟨hv, hlt, halt⟩, rfl, rfl⟩
    · exact Or.inr ⟨v, hv, u, ⟨hu, hgt, chordsAlternate_symm.mp halt⟩, rfl, rfl⟩

/-- Exact characterization of `nextOcc` on an `IsExactThreeDistinct` formula. -/
theorem nextOcc_spec {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) {idx idx' : ℕ}
    (h : nextOcc φ idx = some idx') :
    idx < idx' ∧ idx' < 3 * φ.length ∧
    (literalAt φ idx').1 = (literalAt φ idx).1 ∧
    idx / 3 < idx' / 3 ∧
    (∀ mid, idx < mid → mid < idx' → (literalAt φ mid).1 ≠ (literalAt φ idx).1) := by
  unfold nextOcc at h
  obtain ⟨hpred, hmem, hlt_none⟩ := List.find?_range_eq_some.mp h
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hmem hpred
  have hfirst : ∀ mid, idx < mid → mid < idx' → (literalAt φ mid).1 ≠ (literalAt φ idx).1 := by
    intro mid h1 h2 heq
    have hbf := hlt_none mid h2
    simp [h1, heq] at hbf
  have hclause_lt : idx / 3 < idx' / 3 := by
    have hle : idx / 3 ≤ idx' / 3 := Nat.div_le_div_right hpred.1.le
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hj : idx / 3 < φ.length := by omega
      have hc := hφ (φ[idx / 3]) (List.getElem_mem hj)
      have hlen : (φ[idx / 3]).length = 3 := hc.1
      have hnd : ((φ[idx / 3]).map Prod.fst).Nodup := hc.2
      have hget1 : literalAt φ idx = (φ[idx / 3])[idx % 3]'(by omega) := by
        simp [literalAt, hj, hlen, Nat.mod_lt idx (by decide : 0 < 3)]
      have hget2 : literalAt φ idx' = (φ[idx / 3])[idx' % 3]'(by omega) := by
        simp [literalAt, heq.symm, hj, hlen, Nat.mod_lt idx' (by decide : 0 < 3)]
      have hmod_ne : idx % 3 ≠ idx' % 3 := by omega
      have hvar_eq : ((φ[idx / 3]).map Prod.fst)[idx' % 3]'(by simp [hlen]; omega) =
          ((φ[idx / 3]).map Prod.fst)[idx % 3]'(by simp [hlen]; omega) := by
        simp only [List.getElem_map, ← hget1, ← hget2, hpred.2]
      exact hmod_ne.symm ((List.Nodup.getElem_inj_iff hnd).mp hvar_eq)
  exact ⟨hpred.1, hmem, hpred.2, hclause_lt, hfirst⟩

private theorem nextOcc_injective {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) {a b c : ℕ}
    (ha : nextOcc φ a = some c) (hb : nextOcc φ b = some c) : a = b := by
  obtain ⟨hac, _, hva, _, hfa⟩ := nextOcc_spec hφ ha
  obtain ⟨hbc, _, hvb, _, hfb⟩ := nextOcc_spec hφ hb
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd (hvb.symm.trans hva) (hfa b hlt hbc)
  · rfl
  · exact absurd (hva.symm.trans hvb) (hfb a hgt hac)

private def connOff (s : Bool) (q : ℕ) : ℕ :=
  if s then match q with | 0 => 8 | 1 => 4 | 2 => 1 | 3 => 2 | _ => 3
  else match q with | 0 => 0 | 1 => 9 | 2 => 7 | 3 => 6 | _ => 5

private lemma connOff_lt_10 (s : Bool) (q : ℕ) : connOff s q < 10 := by
  cases s <;> (rcases q with _ | _ | _ | _ | _ <;>
    simp only [connOff, Bool.false_eq_true, ↓reduceIte] <;> omega)

private lemma connOff_claw_bounds {q : ℕ} (hq1 : 1 ≤ q) (hq5 : q < 5) :
    1 ≤ connOff true q ∧ connOff true q < connOff false q ∧ connOff false q ≤ 9 := by
  rcases (show q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl | rfl | rfl | rfl <;> decide

private lemma chordL_clause (φ : CNF ℕ) {j : ℕ} (hj : j < φ.length) (g : Fin 34) :
    chordL φ (34 * j + g.val) = 128 * j + baseL g := by
  simp [chordL, show 34 * j + g.val < 34 * φ.length by omega,
    show (34 * j + g.val) / 34 = j by omega, show (34 * j + g.val) % 34 = g.val by omega]

private lemma chordR_clause (φ : CNF ℕ) {j : ℕ} (hj : j < φ.length) (g : Fin 34) :
    chordR φ (34 * j + g.val) = 128 * j + baseR g := by
  simp [chordR, show 34 * j + g.val < 34 * φ.length by omega,
    show (34 * j + g.val) / 34 = j by omega, show (34 * j + g.val) % 34 = g.val by omega]

private lemma conn_index_parts (m idx b q : ℕ) (hb : b < 2) (hq : q < 5) :
    ¬ (34 * m + 5 * (2 * idx + b) + q < 34 * m) ∧
    (34 * m + 5 * (2 * idx + b) + q - 34 * m) / 5 = 2 * idx + b ∧
    (34 * m + 5 * (2 * idx + b) + q - 34 * m) % 5 = q ∧
    (2 * idx + b) / 2 = idx ∧
    decide ((2 * idx + b) % 2 = 0) = decide (b = 0) :=
  ⟨by omega, by omega, by omega, by omega, by by_cases hb0 : b = 0 <;> simp [hb0]; omega⟩

private lemma chordL_conn (φ : CNF ℕ) {idx b q : ℕ} (hb : b < 2) (hq : q < 5) :
    chordL φ (34 * φ.length + 5 * (2 * idx + b) + q) =
      128 * (idx / 3) + slotBase (idx % 3) (decide (b = 0)) + connOff true q := by
  obtain ⟨hge, hoff, hmod5, hdiv2, hmod2⟩ := conn_index_parts φ.length idx b q hb hq
  simp only [chordL, hge, ↓reduceIte, hoff, hmod5, hdiv2, hmod2, connOff]
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    rfl

private lemma chordR_conn_claw (φ : CNF ℕ) {idx b q : ℕ} (hb : b < 2) (hq1 : 1 ≤ q) (hq5 : q < 5) :
    chordR φ (34 * φ.length + 5 * (2 * idx + b) + q) =
      128 * (idx / 3) + slotBase (idx % 3) (decide (b = 0)) + connOff false q := by
  obtain ⟨hge, hoff, hmod5, hdiv2, hmod2⟩ := conn_index_parts φ.length idx b q hb hq5
  simp only [chordR, hge, ↓reduceIte, hoff, hmod5, hdiv2, hmod2, connOff]
  rcases (show q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl | rfl | rfl | rfl <;> rfl

private lemma chordR_conn_zero {φ : CNF ℕ} {idx idx' b : ℕ} (hb : b < 2)
    (hnext : nextOcc φ idx = some idx') :
    chordR φ (34 * φ.length + 5 * (2 * idx + b) + 0) =
      128 * (idx' / 3) + slotBase (idx' % 3)
        (if decide ((literalAt φ idx).2 = (literalAt φ idx').2)
         then !decide (b = 0) else decide (b = 0)) := by
  obtain ⟨hge, hoff, hmod5, hdiv2, hmod2⟩ := conn_index_parts φ.length idx b 0 hb (by decide)
  simp only [chordR, hge, ↓reduceIte, hoff, hmod5, hdiv2, hmod2, hnext]

/-- Within one clause block, a point belongs to a base chord or to one of the six
literal slots. Both endpoints of every connector retain their connector index and side. -/
private inductive ClauseEndpoint where
  | base (g : Fin 34) (left : Bool)
  | slot (r : Fin 3) (truth : Bool) (q : Fin 5) (left : Bool)

private def ClauseEndpoint.offset : ClauseEndpoint → Fin 128
  | .base g left => ⟨if left then baseL g else baseR g, by
      have := baseL_lt_baseR g
      cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
  | .slot r truth q left => ⟨slotBase r truth + connOff left q,
      slotBase_lt_128 r truth ⟨_, connOff_lt_10 left q⟩⟩

private theorem ClauseEndpoint.offset_injective : Function.Injective ClauseEndpoint.offset := by
  intro a b
  cases a <;> cases b <;>
    simp only [ClauseEndpoint.base.injEq, ClauseEndpoint.slot.injEq, reduceCtorEq] <;>
    decide +revert

private def ClauseEndpoint.point : ℕ × ClauseEndpoint ↪ ℕ :=
  ((Function.Embedding.refl ℕ).prodMap ⟨_, ClauseEndpoint.offset_injective⟩).trans
    (Nat.divModEquiv 128).symm.toEmbedding

/-- Exact chord endpoint bounds and pairwise disjointness for `reductionGraph φ`. -/
private theorem reductionGraph_isCircleChordPlacement {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) :
    IsCircleChordPlacement (reductionGraph φ).induced
      (fun v ↦ chordL φ v.val) (fun v ↦ chordR φ v.val) (128 * φ.length) := by
  have hbounds : ∀ v ∈ redVertices φ, chordL φ v < chordR φ v ∧ chordR φ v < 128 * φ.length := by
    intro v hv
    rcases mem_redVertices_iff.mp hv with hcl | ⟨idx, hidx, hnext, b, hb, q, hq, rfl⟩
    · simp only [chordL, chordR, hcl, ↓reduceIte]
      have hlt := baseL_lt_baseR ⟨v % 34, Nat.mod_lt _ (by decide)⟩
      have hdiv : v / 34 < φ.length := by omega
      omega
    · rw [chordL_conn φ hb hq]
      have hsb9 : slotBase (idx % 3) (decide (b = 0)) + 9 < 128 :=
        slotBase_lt_128 ⟨idx % 3, Nat.mod_lt _ (by decide)⟩ (decide (b = 0)) 9
      have hj_lt : idx / 3 < φ.length := by omega
      rcases (show q = 0 ∨ 1 ≤ q by omega) with rfl | hq1
      · obtain ⟨idx', hnext_eq⟩ := Option.isSome_iff_exists.mp hnext
        rw [chordR_conn_zero hb hnext_eq]
        obtain ⟨_, hidx', _, hcl_lt, _⟩ := nextOcc_spec hφ hnext_eq
        have hj'_lt : idx' / 3 < φ.length := by omega
        have hsb'0 : slotBase (idx' % 3)
            (if decide ((literalAt φ idx).2 = (literalAt φ idx').2)
             then !decide (b = 0) else decide (b = 0)) + 0 < 128 :=
          slotBase_lt_128 ⟨idx' % 3, Nat.mod_lt _ (by decide)⟩ _ 0
        simp only [connOff, ↓reduceIte] at *; omega
      · rw [chordR_conn_claw φ hb hq1 hq]
        have := connOff_claw_bounds hq1 hq
        omega
  -- Recover the owner of a point. Only the right endpoint of connector zero lives
  -- in the next occurrence, so its owner must be read from the unique predecessor.
  let prev (i : ℕ) := Function.invFun (nextOcc φ) (some i)
  have hprev {i j} (h : nextOcc φ i = some j) : prev j = i :=
    nextOcc_injective hφ (Function.invFun_eq ⟨i, h⟩) h
  let flip (i j : ℕ) (b : Bool) :=
    if (literalAt φ i).2 = (literalAt φ j).2 then !b else b
  have hflip (i j : ℕ) (b : Bool) : flip i j (flip i j b) = b := by
    simp only [flip]; split <;> simp
  let owner : ℕ × ClauseEndpoint → ℕ
    | (j, .base g _) => 34 * j + g
    | (j, .slot r truth q left) =>
      let i := 3 * j + r
      let (source, sign) := if left = false ∧ q = 0 then (prev i, flip (prev i) i truth)
        else (i, truth)
      34 * φ.length + 5 * (2 * source + (if sign then 0 else 1)) + q
  have : Nonempty ClauseEndpoint := ⟨.base 0 true⟩
  let decode := owner ∘ Function.invFun ClauseEndpoint.point
  have hdecode (p : ℕ × ClauseEndpoint) : decode (ClauseEndpoint.point p) = owner p :=
    congrArg owner (Function.leftInverse_invFun ClauseEndpoint.point.injective p)
  have howner (v) (hv : v ∈ redVertices φ) (left : Bool) :
      decode (if left then chordL φ v else chordR φ v) = v := by
    rcases mem_redVertices_iff.mp hv with hcl | ⟨i, _, hn, b, hb, q, hq, rfl⟩
    · let g : Fin 34 := ⟨v % 34, Nat.mod_lt _ (by decide)⟩
      convert hdecode (v / 34, .base g left) using 1
      · congr 1
        cases left <;> simp only [chordL, chordR, hcl, ↓reduceIte] <;>
          simp [ClauseEndpoint.point, ClauseEndpoint.offset, Nat.divModEquiv, g, Nat.mul_comm]
      · dsimp only [owner, g]
        omega
    · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hn
      let p (i : ℕ) (t : Bool) := (i / 3, ClauseEndpoint.slot
        ⟨i % 3, Nat.mod_lt _ (by decide)⟩ t ⟨q, hq⟩ left)
      have hp (i : ℕ) (t : Bool) : ClauseEndpoint.point (p i t) =
          128 * (i / 3) + slotBase (i % 3) t + connOff left q := by
        simp [p, ClauseEndpoint.point, ClauseEndpoint.offset, Nat.divModEquiv,
          Nat.mul_comm, Nat.add_assoc]
      have hb' : (if b = 0 then 0 else 1) = b := by split <;> omega
      by_cases moved : left = false ∧ q = 0
      · obtain ⟨rfl, rfl⟩ := moved
        have h := hdecode (p j (flip i j (decide (b = 0))))
        rw [hp] at h
        simp only [Bool.false_eq_true, ↓reduceIte, chordR_conn_zero hb hj]
        simpa [connOff, p, owner, Nat.div_add_mod, hprev hj, hflip, hb', flip]
          using h
      · have h := hdecode (p i (decide (b = 0)))
        rw [hp] at h
        have howner' : owner (p i (decide (b = 0))) =
            34 * φ.length + 5 * (2 * i + b) + q := by
          simp [owner, p, Nat.div_add_mod, moved, hb']
        rw [howner'] at h
        cases left
        · have hq1 : 1 ≤ q := by simp at moved; omega
          simpa only [Bool.false_eq_true, ↓reduceIte, chordR_conn_claw φ hb hq1 hq] using h
        · simpa only [↓reduceIte, chordL_conn φ hb hq] using h
  refine ⟨fun v ↦ hbounds v.val v.property, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · have disj (a b : Bool) :
        (if a then chordL φ u.val else chordR φ u.val) ≠
          (if b then chordL φ v.val else chordR φ v.val) := by
      intro h
      exact huv (Subtype.ext ((howner _ u.property a).symm.trans
        ((congrArg decode h).trans (howner _ v.property b))))
    exact ⟨disj true true, disj true false, disj false true, disj false false⟩
  · rw [Graph.induced_adj,
      reductionGraph_adj_iff u.property v.property (Subtype.coe_ne_coe.mpr huv)]

/-- Intermediate step toward Theorem 2 of
[Alambardar Meybodi and Poureidi][AlambardarMeybodiPoureidi2024] (§3, pp. 18–21, Figs. 10–13), not
Theorem 2 (`NP`-completeness) itself: for every `IsExactThreeDistinct` formula `φ`, the reduction
graph `reductionGraph φ` is a circle graph. Combinatorial model only; makes no claim about
encodings, running time, or `NP` membership. -/
theorem reductionGraph_isCircleChordGraph {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) :
    IsCircleChordGraph (reductionGraph φ).induced :=
  ⟨128 * φ.length, fun v ↦ chordL φ v.val, fun v ↦ chordR φ v.val,
    reductionGraph_isCircleChordPlacement hφ⟩

/-! ### 5. Adjacency Characterization Lemmas -/

lemma adj_clause_clause {φ : CNF ℕ} {j1 j2 : ℕ} (hj1 : j1 < φ.length) (hj2 : j2 < φ.length)
    (g1 g2 : Fin 34) (hne : 34 * j1 + g1.val ≠ 34 * j2 + g2.val) :
    (reductionGraph φ).toSimpleGraph.Adj (34 * j1 + g1.val) (34 * j2 + g2.val) ↔
      j1 = j2 ∧ clauseAdj g1 g2 = true := by
  have hu : 34 * j1 + g1.val ∈ redVertices φ := mem_redVertices_iff.mpr (Or.inl (by omega))
  have hv : 34 * j2 + g2.val ∈ redVertices φ := mem_redVertices_iff.mpr (Or.inl (by omega))
  rw [reductionGraph_adj_iff hu hv hne, chordL_clause φ hj1 g1, chordR_clause φ hj1 g1,
    chordL_clause φ hj2 g2, chordR_clause φ hj2 g2]
  have hb1 := baseL_lt_baseR g1; have hb2 := baseL_lt_baseR g2
  constructor
  · intro halt
    have hjeq : j1 = j2 := by
      rcases halt with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
    subst hjeq
    exact ⟨rfl, (chordsAlternateBool_eq_true_iff _ _ _ _).mpr
      ((chordsAlternate_add_left _ _ _ _ _).mp halt)⟩
  · rintro ⟨rfl, hca⟩
    exact (chordsAlternate_add_left _ _ _ _ _).mpr
      ((chordsAlternateBool_eq_true_iff _ _ _ _).mp hca)

/-- A claw vertex (`s_e` or `l1, l2, l3`) at `(idx, b)` has its endpoints strictly inside
`[sb + 1, sb + 9]` and therefore crosses only the other vertices of its own connection block. -/
lemma claw_adj_iff {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {idx b q : ℕ} (hidx : idx < 3 * φ.length) (hnext : (nextOcc φ idx).isSome)
    (hb : b < 2) (hq1 : 1 ≤ q) (hq5 : q < 5) {u : ℕ} (hu : u ∈ redVertices φ) :
    let v := 34 * φ.length + 5 * (2 * idx + b) + q
    (reductionGraph φ).toSimpleGraph.Adj u v ↔
      (if q = 1 then u = 34 * φ.length + 5 * (2 * idx + b) + 0 ∨
          u = 34 * φ.length + 5 * (2 * idx + b) + 2 ∨
          u = 34 * φ.length + 5 * (2 * idx + b) + 3 ∨
          u = 34 * φ.length + 5 * (2 * idx + b) + 4
       else u = 34 * φ.length + 5 * (2 * idx + b) + 1) := by
  intro v
  have hv : v ∈ redVertices φ :=
    mem_redVertices_iff.mpr (Or.inr ⟨idx, hidx, hnext, b, hb, q, hq5, rfl⟩)
  let sb := 128 * (idx / 3) + slotBase (idx % 3) (decide (b = 0))
  have hLv : chordL φ v = sb + connOff true q := chordL_conn φ hb hq5
  have hRv : chordR φ v = sb + connOff false q := chordR_conn_claw φ hb hq1 hq5
  have hsb9 := slotBase_lt_128 ⟨idx % 3, Nat.mod_lt _ (by decide)⟩ (decide (b = 0)) 9
  dsimp at hsb9
  constructor
  · intro hadj
    have hne : u ≠ v := (reductionGraph φ).toSimpleGraph.ne_of_adj hadj
    have halt := (reductionGraph_adj_iff hu hv hne).mp hadj
    rw [hLv, hRv] at halt
    rcases mem_redVertices_iff.mp hu with hu_cl | ⟨iu, _, hnu, bu, hbu, qu, hqu, rfl⟩
    · exfalso
      have hLu : chordL φ u = 128 * (u / 34) + baseL ⟨u % 34, Nat.mod_lt _ (by decide)⟩ := by
        simp [chordL, hu_cl]
      have hRu : chordR φ u = 128 * (u / 34) + baseR ⟨u % 34, Nat.mod_lt _ (by decide)⟩ := by
        simp [chordR, hu_cl]
      rw [hLu, hRu] at halt
      have hnot := base_not_in_claw ⟨u % 34, Nat.mod_lt _ (by decide)⟩
        ⟨idx % 3, Nat.mod_lt _ (by decide)⟩ (decide (b = 0))
      have hb_lt := baseL_lt_baseR ⟨u % 34, Nat.mod_lt _ (by decide)⟩
      have hcb := connOff_claw_bounds hq1 hq5
      dsimp at hnot hb_lt
      rcases halt with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
    · rw [chordL_conn φ hbu hqu] at halt
      by_cases hsame : iu = idx ∧ bu = b
      · rcases hsame with ⟨rfl, rfl⟩
        rcases (show qu = 0 ∨ 1 ≤ qu by omega) with rfl | hqu1
        · obtain ⟨idx', hnext_eq⟩ := Option.isSome_iff_exists.mp hnu
          obtain ⟨_, _, _, hcl_lt, _⟩ := nextOcc_spec hφ hnext_eq
          rw [chordR_conn_zero hbu hnext_eq] at halt
          rcases (show q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl | rfl | rfl | rfl
          · simp
          all_goals
            exfalso; simp only [connOff, Bool.false_eq_true, ↓reduceIte, sb] at halt
            rcases halt with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
        · rw [chordR_conn_claw φ hbu hqu1 hqu] at halt
          rcases (show q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl | rfl | rfl | rfl <;>
          rcases (show qu = 1 ∨ qu = 2 ∨ qu = 3 ∨ qu = 4 by omega) with rfl | rfl | rfl | rfl <;>
            simp_all [ChordsAlternate, connOff, sb]
      · exfalso
        let sbu := 128 * (iu / 3) + slotBase (iu % 3) (decide (bu = 0))
        have hsbu_lt := slotBase_lt_128 ⟨iu % 3, Nat.mod_lt _ (by decide)⟩ (decide (bu = 0)) 9
        have hcb := connOff_claw_bounds hq1 hq5
        dsimp at hsbu_lt
        have hdisj_slot : sbu + 9 < sb ∨ sb + 9 < sbu := by
          by_cases hcl_eq : iu / 3 = idx / 3
          · have hne1 : (⟨iu % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) ≠
                ⟨idx % 3, Nat.mod_lt _ (by decide)⟩ ∨ decide (bu = 0) ≠ decide (b = 0) := by
              by_contra hc; push Not at hc
              have hm := congrArg Fin.val hc.1; dsimp at hm
              have hbd := hc.2
              have hbeq : bu = b := by
                by_cases hbu0 : bu = 0 <;> by_cases hb0 : b = 0 <;>
                  simp [hbu0, hb0] at hbd <;> omega
              exact hsame ⟨by omega, hbeq⟩
            have h1 := slotBase_sep _ _ _ _ hne1
            dsimp [sbu, sb, Fin.val] at h1 ⊢; omega
          · dsimp [sbu, sb]; omega
        rcases (show qu = 0 ∨ 1 ≤ qu by omega) with rfl | hqu1
        · obtain ⟨idx', hnext_eq⟩ := Option.isSome_iff_exists.mp hnu
          obtain ⟨_, _, _, hcl_lt, _⟩ := nextOcc_spec hφ hnext_eq
          rw [chordR_conn_zero hbu hnext_eq] at halt
          let isTrue' := if decide ((literalAt φ iu).2 = (literalAt φ idx').2)
            then !decide (bu = 0) else decide (bu = 0)
          have hsb'9 := slotBase_lt_128 ⟨idx' % 3, Nat.mod_lt _ (by decide)⟩ isTrue' 0
          dsimp at hsb'9
          have hRu_out : 128 * (idx' / 3) + slotBase (idx' % 3) isTrue' ≤ sb ∨
              sb + 9 < 128 * (idx' / 3) + slotBase (idx' % 3) isTrue' := by
            by_cases hcl' : idx' / 3 = idx / 3
            · by_cases hsame' : idx' % 3 = idx % 3 ∧ isTrue' = decide (b = 0)
              · left; dsimp [sb]; rw [hcl', hsame'.1, hsame'.2]
              · have hne' : (⟨idx' % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) ≠
                    ⟨idx % 3, Nat.mod_lt _ (by decide)⟩ ∨ isTrue' ≠ decide (b = 0) := by
                  by_contra hc; push Not at hc; exact hsame' ⟨congrArg Fin.val hc.1, hc.2⟩
                have h1 := slotBase_sep _ _ _ _ hne'
                dsimp [sb, Fin.val] at h1 ⊢; omega
            · dsimp [sb]; omega
          rw [show connOff true 0 = 8 from rfl] at halt
          change ChordsAlternate (sbu + 8) _ _ _ at halt
          dsimp only [isTrue'] at hRu_out
          rcases halt with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
        · rw [chordR_conn_claw φ hbu hqu1 hqu] at halt
          have hcbu := connOff_claw_bounds hqu1 hqu
          change ChordsAlternate (sbu + connOff true qu) (sbu + connOff false qu) _ _ at halt
          rcases halt with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  · intro hu_eq
    have hne : u ≠ v := by split_ifs at hu_eq <;> rcases hu_eq with rfl | rfl | rfl | rfl <;> omega
    rw [reductionGraph_adj_iff hu hv hne, hLv, hRv]
    split_ifs at hu_eq with hq_eq
    · subst hq_eq
      rcases hu_eq with rfl | rfl | rfl | rfl
      · obtain ⟨idx', hnext_eq⟩ := Option.isSome_iff_exists.mp hnext
        obtain ⟨_, _, _, hcl_lt, _⟩ := nextOcc_spec hφ hnext_eq
        rw [chordL_conn φ hb (by decide), chordR_conn_zero hb hnext_eq]
        simp only [connOff, Bool.false_eq_true, ↓reduceIte, sb]
        exact Or.inr ⟨by omega, by omega, by omega⟩
      all_goals
        rw [chordL_conn φ hb (by decide), chordR_conn_claw φ hb (by decide) (by decide)]
        simp only [connOff, Bool.false_eq_true, ↓reduceIte, sb]
        exact Or.inl ⟨by omega, by omega, by omega⟩
    · subst hu_eq
      rw [chordL_conn φ hb (by decide), chordR_conn_claw φ hb (by decide) (by decide)]
      rcases (show q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl | rfl | rfl <;>
        (simp only [connOff, Bool.false_eq_true, ↓reduceIte, sb];
          exact Or.inr ⟨by omega, by omega, by omega⟩)

/-- Adjacency between a connection chord `e` (from `(idx, b)` to `(idx', isTrue')`) and a clause
vertex `34 * j + g`. -/
lemma adj_conn_clause_iff {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {idx b idx' j : ℕ} (hidx : idx < 3 * φ.length) (hnext : nextOcc φ idx = some idx')
    (hb : b < 2) (hj : j < φ.length) (g : Fin 34) :
    let e := 34 * φ.length + 5 * (2 * idx + b) + 0
    let isTrue := decide (b = 0)
    let isTrue' := if decide ((literalAt φ idx).2 = (literalAt φ idx').2) then !isTrue else isTrue
    (reductionGraph φ).toSimpleGraph.Adj e (34 * j + g.val) ↔
      (j = idx / 3 ∧
        (g.val = 6 * (idx % 3) + (if isTrue then 0 else 5) ∨
          ∃ s : Fin 3, (if isTrue then s.val < idx % 3 else s.val ≤ idx % 3) ∧
            (g.val = 6 * s.val + 1 ∨ g.val = 6 * s.val + 2))) ∨
      (j = idx' / 3 ∧
        (g.val = 6 * (idx' % 3) + (if isTrue' then 0 else 5) ∨
          ∃ s : Fin 3, (if isTrue' then s.val < idx' % 3 else s.val ≤ idx' % 3) ∧
            (g.val = 6 * s.val + 1 ∨ g.val = 6 * s.val + 2))) := by
  intro e isTrue isTrue'
  have he : e ∈ redVertices φ :=
    mem_redVertices_iff.mpr (Or.inr ⟨idx, hidx, by simp [hnext], b, hb, 0, by decide, rfl⟩)
  have hv : 34 * j + g.val ∈ redVertices φ := mem_redVertices_iff.mpr (Or.inl (by omega))
  have hne : e ≠ 34 * j + g.val := by omega
  rw [reductionGraph_adj_iff he hv hne, chordL_conn φ hb (by decide), chordR_conn_zero hb hnext,
    chordL_clause φ hj g, chordR_clause φ hj g]
  simp only [connOff, ↓reduceIte]
  obtain ⟨_, _, _, hcl_lt, _⟩ := nextOcc_spec hφ hnext
  have hbg := baseL_lt_baseR g
  have hsb := slotBase_lt_128 ⟨idx % 3, Nat.mod_lt _ (by decide)⟩ isTrue 8
  have hsb' := slotBase_lt_128 ⟨idx' % 3, Nat.mod_lt _ (by decide)⟩ isTrue' 0
  dsimp at hsb hsb'
  have hcross : ChordsAlternate (128 * (idx / 3) + slotBase (idx % 3) isTrue + 8)
      (128 * (idx' / 3) + slotBase (idx' % 3) isTrue') (128 * j + baseL g) (128 * j + baseR g) ↔
      (j = idx / 3 ∧ baseL g < slotBase (idx % 3) isTrue + 8 ∧
        slotBase (idx % 3) isTrue + 8 < baseR g) ∨
      (j = idx' / 3 ∧ baseL g < slotBase (idx' % 3) isTrue' ∧
        slotBase (idx' % 3) isTrue' < baseR g) := by
    constructor
    · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩)
      · right; refine ⟨by omega, ?_, ?_⟩ <;> omega
      · left; refine ⟨by omega, ?_, ?_⟩ <;> omega
    · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
      · exact Or.inr ⟨by omega, by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega, by omega⟩
  change ChordsAlternate (128 * (idx / 3) + slotBase (idx % 3) isTrue + 8)
      (128 * (idx' / 3) + slotBase (idx' % 3) isTrue') (128 * j + baseL g) (128 * j + baseR g) ↔ _
  rw [hcross]
  have h1 := base_contains_slot_point g ⟨idx % 3, Nat.mod_lt _ (by decide)⟩ isTrue true
  have h2 := base_contains_slot_point g ⟨idx' % 3, Nat.mod_lt _ (by decide)⟩ isTrue' false
  dsimp at h1 h2
  rw [h1, h2]

/-- Indexing `literalAt` at `3 * j + r` recovers `(φ[j])[r]`. -/
theorem literalAt_getElem (φ : CNF ℕ) {j r : ℕ} (hj : j < φ.length) (hr3 : r < 3)
    (hr : r < (φ[j]).length) :
    literalAt φ (3 * j + r) = (φ[j])[r] := by
  simp only [literalAt, show (3 * j + r) / 3 = j by omega, show (3 * j + r) % 3 = r by omega,
    List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hr]

/-- Cardinality of active indices equals `repetitionCount φ`. -/
theorem repetitionCount_eq_card_filter (φ : CNF ℕ) :
    repetitionCount φ =
      ((Finset.range (3 * φ.length)).filter fun idx ↦ (nextOcc φ idx).isSome).card := by
  simp only [repetitionCount, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1; ext x; simp

end Cslib.Complexity.CircleOneTwoDomination
