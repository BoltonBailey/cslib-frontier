/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.AssignmentConsistency
public import CslibFrontier.Computability.PCP.Approximation.IndependentSet
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Tactic.LinarithCast

/-!
# The assignment graph of a 3CNF formula

Arora and Barak [Lemma 18.16][AroraBarak07] turn a 3CNF formula `φ` with `m` clauses into a
graph on `n = 7 m` vertices whose largest independent set has `val(φ) m = val(φ) n / 7` vertices,
where `val(φ)` is the largest proportion of the clauses an assignment satisfies. Each clause gets a
cluster of seven vertices, one for each assignment to its three variables that satisfies it; two
vertices are adjacent when they lie in the same cluster or their partial assignments disagree on a
shared variable. An assignment gives an independent set with one vertex in each satisfied cluster,
and an independent set gives consistent partial assignments, in distinct clusters, that extend to
one assignment satisfying all their clauses.

Here a partial assignment is a list of literals `(x, b)`, read as `x := b`
(`Cslib.Complexity.SAT.consistentLits`). The local satisfying assignments of a clause
(`Cslib.Complexity.SAT.clauseAssignments`) give values to the variables of its literals position by
position and keep those that are consistent and satisfy the clause. There are at most seven
(`Cslib.Complexity.SAT.length_clauseAssignments_le`), exactly seven when the three variables are
distinct; with fewer, the first one is repeated, as the draft does when it "treats one of them as
repeated". The draft does not treat clauses without literals: their seven vertices are adjacent to
every other vertex, and a formula all of whose clauses are empty (including the formula without
clauses) maps to the empty graph, as the lemma requires.

## Main definitions

* `Cslib.Complexity.SAT.assignmentGraph`: the assignment graph of a formula.

## Main results

* `Cslib.Complexity.SAT.card_toFinset_vertices_assignmentGraph`: seven vertices per clause.
* `Cslib.Complexity.SAT.length_sub_countUnsat_le_indepNum_assignmentGraph`,
  `Cslib.Complexity.SAT.exists_card_add_countUnsat_le_of_assignmentGraph`: assignments and
  independent sets of the assignment graph give each other.
* `Cslib.Complexity.SAT.indepNum_assignmentGraph`: the independence number is `val(φ) n / 7`.
* `Cslib.Complexity.SAT.computableInPolyTime_assignmentGraph`: the graph is polynomial-time.
* `Cslib.Complexity.SAT.exists_computableInPolyTime_indepNum_eq`: Arora–Barak Lemma 18.16.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak07]
-/

@[expose] public section

namespace Cslib.Complexity.SAT

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- The partial assignment that gives the variables of the literals of `c` the values `bs`,
position by position. -/
def assignLits (c : Clause ℕ) (bs : List Bool) : List (Literal ℕ) :=
  (c.map Prod.fst).zip bs

/-- The **local satisfying assignments** of a clause: the values of the variables of its (at most
three) literals, as consistent partial assignments that satisfy the clause. The values are drawn
for three positions, so a clause with fewer literals lists each of them several times. -/
def clauseAssignments (c : Clause ℕ) : List (List (Literal ℕ)) :=
  ((BitString.enumList 3).filter fun bs =>
      consistentLits (assignLits c bs) (assignLits c bs) && c.any (assignLits c bs).contains).map
    (assignLits c)

/-- The partial assignment of the `k`-th vertex of the cluster of a clause: the `k`-th local
satisfying assignment, repeating the first one when there are fewer. -/
def clusterLabel (c : Clause ℕ) (k : ℕ) : List (Literal ℕ) :=
  ((clauseAssignments c).drop k ++ clauseAssignments c).headD []

/-- A vertex record of the assignment graph: the vertex at position `pos` of the cluster of the
clause `lits` with index `clause`, labelled by the partial assignment `label`. -/
@[ext]
structure AssignmentRecord where
  /-- The index of the clause. -/
  clause : ℕ
  /-- The position of the vertex in the cluster of the clause. -/
  pos : ℕ
  /-- The clause. -/
  lits : Clause ℕ
  /-- The partial assignment of the vertex. -/
  label : List (Literal ℕ)
  deriving DecidableEq, Inhabited, Repr

/-- Unary indices, then the clause and the label as lists of binary literals. -/
enc_structure encAssignmentRecord : AssignmentRecord where
  clause : encUnary, pos : encUnary, lits : (encList (encProd encNat encBool)),
  label : (encList (encProd encNat encBool))

attribute [fun_prop] encAssignmentRecord_clause_polyTime encAssignmentRecord_pos_polyTime
  encAssignmentRecord_lits_polyTime encAssignmentRecord_label_polyTime
  encAssignmentRecord_mk_polyTime

/-- The vertex records of the assignment graph: seven per clause. -/
def assignmentRecords (φ : CNF ℕ) : List AssignmentRecord :=
  φ.zipIdx.flatMap fun p => (List.range 7).map fun k => ⟨p.2, k, p.1, clusterLabel p.1 k⟩

/-- The vertex of a record. -/
def recordVertex (r : AssignmentRecord) : ℕ := Nat.pair r.clause r.pos

/-- Two records are joined in the assignment graph when they lie in the same cluster, when one of
them belongs to an empty clause, or when their partial assignments are inconsistent. -/
def recordConflict (r r' : AssignmentRecord) : Bool :=
  (r.clause == r'.clause && !(r.pos == r'.pos)) || r.lits.isEmpty || r'.lits.isEmpty ||
    !consistentLits r.label r'.label

/-- The **assignment graph** of a formula [Arora and Barak, Lemma 18.16][AroraBarak07]: seven
vertices per clause, labelled by its local satisfying assignments, joined inside clusters and
across inconsistent labels. A formula all of whose clauses are empty gives the empty graph. -/
def assignmentGraph (φ : CNF ℕ) : Graph :=
  if φ.all List.isEmpty then ⟨[], []⟩ else
    ⟨(assignmentRecords φ).map recordVertex,
      (assignmentRecords φ).flatMap fun r =>
        ((assignmentRecords φ).filter (recordConflict r)).map fun r' =>
          (recordVertex r, recordVertex r')⟩

/-! ### Local satisfying assignments -/

private theorem assignLits_map_append (c : Clause ℕ) (f : Literal ℕ → Bool) (t : List Bool) :
    assignLits c (c.map f ++ t) = c.map fun l => (l.1, f l) :=
  List.ext_getElem (by simp [assignLits]) fun i hi _ => by
    simp [assignLits,
      List.getElem_append_left (show i < (c.map f).length by simpa [assignLits] using hi)]

private theorem mem_clauseAssignments {c : Clause ℕ} {ρ : List (Literal ℕ)} :
    ρ ∈ clauseAssignments c ↔ ∃ bs : List Bool, bs.length = 3 ∧
      consistentLits (assignLits c bs) (assignLits c bs) = true ∧
      (∃ l ∈ c, l ∈ assignLits c bs) ∧ assignLits c bs = ρ := by
  simp only [clauseAssignments, List.mem_map, List.mem_filter, BitString.mem_enumList,
    Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem, and_assoc]

/-- Restrictions of one assignment are consistent. -/
private theorem consistentLits_map_map (σ : ℕ → Bool) (c c' : Clause ℕ) :
    consistentLits (c.map fun l => (l.1, σ l.1)) (c'.map fun l => (l.1, σ l.1)) = true := by
  simp +contextual [consistentLits_eq_true_iff]

/-- The restriction of an assignment satisfying a clause of at most three literals is a local
satisfying assignment. -/
theorem map_mem_clauseAssignments {c : Clause ℕ} (hc : c.length ≤ 3) {σ : ℕ → Bool}
    (hσ : c.eval σ = true) : (c.map fun l => (l.1, σ l.1)) ∈ clauseAssignments c := by
  obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff _ _).1 hσ
  exact mem_clauseAssignments.2 ⟨c.map (fun l => σ l.1) ++ List.replicate (3 - c.length) false,
    by simp [Nat.add_sub_of_le hc], assignLits_map_append .. ▸ consistentLits_map_map σ c c,
    ⟨l, hl, assignLits_map_append .. ▸ List.mem_map.2 ⟨l, hl, by simp [hσl]⟩⟩,
    assignLits_map_append ..⟩

/-- A clause of at most three literals has at most seven local satisfying assignments: the values
falsifying every literal are excluded. -/
theorem length_clauseAssignments_le {c : Clause ℕ} (hc : c.length ≤ 3) :
    (clauseAssignments c).length ≤ 7 := by
  refine Nat.le_of_lt_succ ?_
  rw [show Nat.succ 7 = (BitString.enumList 3).length by simp, clauseAssignments, List.length_map,
    List.length_filter_lt_length_iff_exists]
  refine ⟨c.map (fun l => !l.2) ++ List.replicate (3 - c.length) false,
    BitString.mem_enumList.2 (by simp [Nat.add_sub_of_le hc]), ?_⟩
  simp only [assignLits_map_append, Bool.and_eq_true, List.any_eq_true,
    List.contains_iff_mem, consistentLits_eq_true_iff, not_and, not_exists]
  intro hcons l hl hmem
  simpa using hcons l hmem (l.1, !l.2) (List.mem_map.2 ⟨l, hl, rfl⟩) rfl

private theorem clusterLabel_mem {c : Clause ℕ} (hc : c.length ≤ 3) (hne : c ≠ []) (k : ℕ) :
    clusterLabel c k ∈ clauseAssignments c := by
  obtain ⟨l, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hne' := List.ne_nil_of_mem <| map_mem_clauseAssignments hc (σ := fun _ => l.2)
    ((Clause.eval_eq_true_iff _ _).2 ⟨l, List.mem_cons_self, by simp⟩)
  rcases h : (clauseAssignments (l :: t)).drop k ++ clauseAssignments (l :: t) with _ | ⟨a, u⟩
  · simp [hne'] at h
  · simpa [clusterLabel, h] using
      (List.mem_append.1 (h ▸ List.mem_cons_self)).elim List.mem_of_mem_drop id

/-! ### The graph -/

/-- The records of the assignment graph: a clause index, a position below seven, the clause and
the label. -/
theorem mem_assignmentRecords {φ : CNF ℕ} {r : AssignmentRecord} :
    r ∈ assignmentRecords φ ↔
      ∃ (i : ℕ) (hi : i < φ.length), ∃ k < 7, r = ⟨i, k, φ[i], clusterLabel φ[i] k⟩ := by
  simp only [assignmentRecords, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff, Prod.exists]
  grind

private theorem eq_of_recordVertex_eq {φ : CNF ℕ} {r r' : AssignmentRecord}
    (hr : r ∈ assignmentRecords φ) (hr' : r' ∈ assignmentRecords φ)
    (h : recordVertex r = recordVertex r') : r = r' := by
  obtain ⟨i, hi, k, -, rfl⟩ := mem_assignmentRecords.1 hr
  obtain ⟨i', hi', k', -, rfl⟩ := mem_assignmentRecords.1 hr'
  obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 h
  rfl

private theorem recordConflict_comm (r r' : AssignmentRecord) :
    recordConflict r r' = recordConflict r' r := by
  have hcons : consistentLits r.label r'.label = consistentLits r'.label r.label := by
    rw [Bool.eq_iff_iff, consistentLits_eq_true_iff, consistentLits_eq_true_iff]
    grind
  simp only [recordConflict, hcons, Bool.beq_comm (a := r.clause), Bool.beq_comm (a := r.pos)]
  cases r.lits.isEmpty <;> cases r'.lits.isEmpty <;> simp

private theorem assignmentGraph_of_not_all {φ : CNF ℕ} (hφ : ¬φ.all List.isEmpty = true) :
    assignmentGraph φ = ⟨(assignmentRecords φ).map recordVertex,
      (assignmentRecords φ).flatMap fun r =>
        ((assignmentRecords φ).filter (recordConflict r)).map fun r' =>
          (recordVertex r, recordVertex r')⟩ :=
  ite_eq_right hφ

/-- Two vertices of the assignment graph are adjacent exactly when their records are distinct
and conflict. -/
theorem adj_assignmentGraph_iff {φ : CNF ℕ} (hφ : ¬φ.all List.isEmpty = true)
    {r r' : AssignmentRecord} (hr : r ∈ assignmentRecords φ)
    (hr' : r' ∈ assignmentRecords φ) :
    (assignmentGraph φ).toSimpleGraph.Adj (recordVertex r) (recordVertex r') ↔
      r ≠ r' ∧ recordConflict r r' = true := by
  have hedge {q q'} (hq : q ∈ assignmentRecords φ) (hq' : q' ∈ assignmentRecords φ) :
      (recordVertex q, recordVertex q') ∈ (assignmentGraph φ).edges ↔
        recordConflict q q' = true := by
    simp only [assignmentGraph_of_not_all hφ, List.mem_flatMap, List.mem_map, List.mem_filter,
      Prod.mk.injEq]
    exact ⟨fun ⟨p, hp, p', ⟨hp', hc⟩, h₁, h₂⟩ =>
      eq_of_recordVertex_eq hp hq h₁ ▸ eq_of_recordVertex_eq hp' hq' h₂ ▸ hc,
      fun hc => ⟨q, hq, q', ⟨hq', hc⟩, rfl, rfl⟩⟩
  rw [Graph.toSimpleGraph_adj, hedge hr hr', hedge hr' hr, recordConflict_comm r' r, or_self]
  exact and_congr_left fun _ => ⟨mt (congrArg recordVertex), mt (eq_of_recordVertex_eq hr hr')⟩

/-- The assignment graph of a formula with a nonempty clause has seven vertices per clause. -/
theorem card_toFinset_vertices_assignmentGraph {φ : CNF ℕ} (hφ : ¬φ.all List.isEmpty = true) :
    (assignmentGraph φ).vertices.toFinset.card = 7 * φ.length := by
  have hset : (assignmentGraph φ).vertices.toFinset =
      (Finset.range φ.length ×ˢ Finset.range 7).image Nat.pairEquiv := by
    ext v
    simp only [assignmentGraph_of_not_all hφ, List.mem_toFinset, Finset.mem_image, List.mem_map,
      mem_assignmentRecords, Finset.mem_product, Finset.mem_range, Prod.exists,
      Nat.pairEquiv_apply, recordVertex]
    exact ⟨fun ⟨_, ⟨i, hi, k, hk, rfl⟩, hv⟩ => ⟨i, k, ⟨hi, hk⟩, hv⟩,
      fun ⟨i, k, ⟨hi, hk⟩, hv⟩ => ⟨_, ⟨i, hi, k, hk, rfl⟩, hv⟩⟩
  rw [hset, Finset.card_image_of_injective _ Nat.pairEquiv.injective, Finset.card_product,
    Finset.card_range, Finset.card_range, Nat.mul_comm]

/-- The clauses an assignment satisfies, counted by index. -/
private theorem card_filter_eval_eq (φ : CNF ℕ) (σ : ℕ → Bool) :
    (Finset.univ.filter fun j : Fin φ.length => φ[j].eval σ = true).card =
      φ.length - φ.countUnsat σ := by
  rw [CNF.countUnsat_eq_card, Finset.card_filter_eq_sub, Finset.card_univ, Fintype.card_fin]
  simp only [Bool.not_eq_true]

/-- **An assignment gives an independent set with a vertex for each clause it satisfies**: the
vertex of the clause labelled by the restriction of the assignment. -/
theorem length_sub_countUnsat_le_indepNum_assignmentGraph {φ : CNF ℕ}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) (σ : ℕ → Bool) :
    φ.length - φ.countUnsat σ ≤ (assignmentGraph φ).indepNum := by
  by_cases hφ : φ.all List.isEmpty = true
  · suffices φ.countUnsat σ = φ.length by omega
    rw [CNF.countUnsat, List.countP_eq_length]
    exact fun c hc => by simp [List.isEmpty_iff.1 (List.all_eq_true.1 hφ c hc), Clause.eval]
  let loc (c : Clause ℕ) : List (Literal ℕ) := c.map fun l => (l.1, σ l.1)
  let K (i : Fin φ.length) : ℕ := (clauseAssignments φ[i.val]).idxOf (loc φ[i.val])
  let r (i : Fin φ.length) : AssignmentRecord := ⟨i, K i, φ[i.val], clusterLabel φ[i.val] (K i)⟩
  have hr {i : Fin φ.length} (hi : φ[i.val].eval σ = true) :
      r i ∈ assignmentRecords φ ∧ clusterLabel φ[i.val] (K i) = loc φ[i.val] := by
    have hkl := List.idxOf_lt_length_of_mem
      (map_mem_clauseAssignments (h3 _ (List.getElem_mem i.isLt)) hi)
    exact ⟨mem_assignmentRecords.2
        ⟨i, i.isLt, K i,
          hkl.trans_le (length_clauseAssignments_le (h3 _ (List.getElem_mem i.isLt))), rfl⟩,
      by rw [clusterLabel, List.drop_eq_getElem_cons hkl, List.cons_append, List.headD_cons,
        List.getElem_idxOf]⟩
  set T : Finset (Fin φ.length) := Finset.univ.filter fun j : Fin φ.length => φ[j].eval σ = true
  rw [← card_filter_eval_eq,
    ← Finset.card_image_of_injective T (fun i j h => Fin.ext (Nat.pair_eq_pair.1 h).1),
    Graph.le_indepNum_iff, mem_IndependentSet_iff_mk]
  refine ⟨T.image fun i => recordVertex (r i), fun v hv => ?_, ⟨fun u hu w hw huw hadj => ?_, rfl⟩⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    exact assignmentGraph_of_not_all hφ ▸ List.mem_map.2 ⟨_, (hr (Finset.mem_filter.1 hi).2).1, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hne {i : Fin φ.length} (h : φ[i.val].eval σ = true) : φ[i.val] ≠ [] :=
      fun hc => by simp [hc, Clause.eval] at h
    have hc := ((adj_assignmentGraph_iff hφ (hr hi).1 (hr hj).1).1 hadj).2
    simp [recordConflict, r, (hr hi).2, (hr hj).2, loc, consistentLits_map_map, hne hi, hne hj,
      beq_eq_false_iff_ne.2 (show (i : ℕ) ≠ j from fun h => huw (by rw [Fin.ext h]))] at hc

/-- **An independent set of the assignment graph gives an assignment satisfying as many clauses**:
the vertices lie in distinct clusters, and their consistent labels extend to one assignment. -/
theorem exists_card_add_countUnsat_le_of_assignmentGraph {φ : CNF ℕ}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) {S : Finset ℕ}
    (hSV : ∀ v ∈ S, v ∈ (assignmentGraph φ).vertices)
    (hS : (assignmentGraph φ).toSimpleGraph.IsIndepSet (S : Set ℕ)) :
    ∃ σ : ℕ → Bool, S.card + φ.countUnsat σ ≤ φ.length := by
  classical
  by_cases hφ : φ.all List.isEmpty = true
  · have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
      simpa [assignmentGraph, hφ] using hSV v hv
    exact ⟨fun _ => false, by simpa [hS0] using CNF.countUnsat_le_length (fun _ => false) φ⟩
  choose! R hR hRv using fun v (hv : v ∈ S) =>
    List.mem_map.1 (by simpa only [assignmentGraph_of_not_all hφ] using hSV v hv)
  have hnc {u v} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) : recordConflict (R u) (R v) = false := by
    have hadj := hS hu hv huv
    rw [← hRv u hu, ← hRv v hv, adj_assignmentGraph_iff hφ (hR u hu) (hR v hv)] at hadj
    simpa [show R u ≠ R v from fun h => huv (hRv u hu ▸ hRv v hv ▸ congrArg recordVertex h)]
      using hadj
  by_cases hE : ∃ v ∈ S, (R v).lits = []
  · obtain ⟨v, hv, hvE⟩ := hE
    have hS1 : S.card ≤ 1 := (Finset.card_le_card (t := {v}) fun w hw =>
      Finset.mem_singleton.2 <| by_contra fun hwv => by
        simpa [recordConflict, hvE] using hnc hv hw (Ne.symm hwv)).trans_eq
      (Finset.card_singleton v)
    obtain ⟨c, hc, hce⟩ : ∃ c ∈ φ, c ≠ [] := by simpa [List.all_eq_true, List.isEmpty_iff] using hφ
    obtain ⟨l, t, rfl⟩ := List.exists_cons_of_ne_nil hce
    have hlt : φ.countUnsat (fun _ => l.2) < φ.length := by
      rw [CNF.countUnsat, List.countP_eq_length_filter]
      exact List.length_filter_lt_length_iff_exists.2 ⟨_, hc, by simp [Clause.eval, Literal.eval]⟩
    exact ⟨fun _ => l.2, by omega⟩
  push Not at hE
  have hlab {v} (hv : v ∈ S) : ∃ hi : (R v).clause < φ.length,
      consistentLits (R v).label (R v).label = true ∧
      ∃ l ∈ φ[(R v).clause], l ∈ (R v).label := by
    obtain ⟨i, hi, k, -, hRe⟩ := mem_assignmentRecords.1 (hR v hv)
    obtain ⟨_, -, hc, hsat, hρ⟩ := mem_clauseAssignments.1 <|
      clusterLabel_mem (h3 _ (List.getElem_mem hi)) (by simpa [hRe] using hE v hv) k
    exact ⟨hRe ▸ hi, by simpa [hRe, ← hρ] using hc, by simpa [hRe, ← hρ] using hsat⟩
  let σ : ℕ → Bool := fun x => decide (∃ v ∈ S, (x, true) ∈ (R v).label)
  have hagree {v} (hv : v ∈ S) {l} (hl : l ∈ (R v).label) : σ l.1 = l.2 := by
    rcases l with ⟨x, _ | _⟩
    · refine decide_eq_false fun ⟨w, hw, hwx⟩ => ?_
      have hc : consistentLits (R v).label (R w).label = true :=
        (eq_or_ne v w).elim (fun h => h ▸ (hlab hv).2.1)
          fun hvw => (Bool.not_eq_false' _).mp (Bool.or_eq_false_iff.1 (hnc hv hw hvw)).2
      simpa using consistentLits_eq_true_iff.1 hc _ hl _ hwx rfl
    · exact decide_eq_true ⟨v, hv, hl⟩
  have hinj : Set.InjOn (fun v => (R v).clause) S := fun u hu v hv h => by_contra fun huv => by
    have hk : (R u).pos ≠ (R v).pos := fun hk => huv <|
      (hRv u hu).symm.trans ((congrArg₂ Nat.pair h hk).trans (hRv v hv))
    simpa [recordConflict, h, hk] using hnc hu hv huv
  refine ⟨σ, ?_⟩
  have hle := Finset.card_le_card_of_injOn (fun v => (R v).clause) (t :=
    (Finset.univ.filter fun j : Fin φ.length => φ[j].eval σ = true).map Fin.valEmbedding)
    (fun v hv => by
      obtain ⟨hi, -, l, hl, hlρ⟩ := hlab hv
      exact Finset.mem_map.2 ⟨⟨(R v).clause, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, hagree hv hlρ⟩⟩, rfl⟩) hinj
  rw [Finset.card_map, card_filter_eval_eq] at hle
  have := CNF.countUnsat_le_length σ φ
  omega

/-- **The independence number of the assignment graph.** For a formula `φ` with at most three
literals per clause, the assignment graph on `n` vertices has independence number `val(φ) n / 7`,
where `val(φ) = 1 - unsatVal φ` is the largest proportion of the clauses of `φ` that an assignment
satisfies. -/
theorem indepNum_assignmentGraph {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length ≤ 3) :
    ((assignmentGraph φ).indepNum : ℝ) =
      (1 - φ.unsatVal) * (assignmentGraph φ).vertices.toFinset.card / 7 := by
  by_cases hφ : φ.all List.isEmpty = true
  · have h0 := Graph.indepNum_le_card (assignmentGraph φ)
    simp [assignmentGraph, hφ] at h0 ⊢
    omega
  rw [card_toFinset_vertices_assignmentGraph hφ]
  have hm' : (0 : ℝ) < φ.length := mod_cast List.length_pos_iff.2 fun h => by simp [h] at hφ
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hSV, hS⟩ := mem_IndependentSet_iff.1 (assignmentGraph φ).indepNum_mem_IndependentSet
    obtain ⟨σ, hσ⟩ := exists_card_add_countUnsat_le_of_assignmentGraph h3 hSV hS.isIndepSet
    have hle := (le_div_iff₀ hm').1 (φ.unsatVal_le σ)
    cast_nlinarith [hS.card_eq]
  · obtain ⟨σ, hσ⟩ := φ.exists_countUnsat_div_eq_unsatVal
    have h := length_sub_countUnsat_le_indepNum_assignmentGraph h3 σ
    have hmul : φ.unsatVal * φ.length = φ.countUnsat σ := by rw [← hσ, div_mul_cancel₀ _ hm'.ne']
    have hsub := Nat.sub_add_cancel (CNF.countUnsat_le_length σ φ)
    cast_nlinarith

/-! ### Polynomial time -/

/-- Encoding of a literal `(x, b)` over `ℕ`: the variable index `x` in little-endian binary
(`encNat`), framed, followed by the polarity bit `b` (`encBool`). -/
private abbrev encLit : Literal ℕ ↪ List Bool :=
  encProd encNat encBool

/-- The assignment graph is polynomial-time: it lists seven records per clause, each with a
label among the local satisfying assignments of the clause, and tests every pair of records. -/
@[fun_prop]
theorem computableInPolyTime_assignmentGraph :
    ComputableInPolyTime assignmentGraph encCNF encGraph := by
  have hal (bs : List Bool) :
      ComputableInPolyTime (fun c : Clause ℕ => assignLits c bs) (encList encLit)
        (encList encLit) := by fun_prop [assignLits]
  have hcl (k : ℕ) :
      ComputableInPolyTime (fun c => clusterLabel c k) (encList encLit) (encList encLit) := by
    fun_prop [clusterLabel, clauseAssignments]
  have har : ComputableInPolyTime assignmentRecords encCNF (encList encAssignmentRecord) := by
    fun_prop [assignmentRecords]
  have hrv : ComputableInPolyTime recordVertex encAssignmentRecord encNat :=
    unary_to_binary.comp (by fun_prop [recordVertex])
  fun_prop [assignmentGraph, recordConflict]

/-! ### Arora–Barak Lemma 18.16 -/

/-- **Arora–Barak Lemma 18.16** [Arora and Barak, Lemma 18.16][AroraBarak07]. There is a
polynomial-time transformation `f` of formulas into graphs such that, for every 3CNF formula `φ`
with `m` clauses, `f φ` is a graph on `n` vertices whose largest independent set has
`val(φ) n / 7` vertices, and `n = 7 m` as in the draft's construction. Here the 3CNF formulas are
those with at most three literals per clause, `val(φ) = 1 - unsatVal φ` is the largest proportion
of the clauses, counted with multiplicity, that an assignment satisfies, and `n` is the number of
distinct declared vertices. The vertex count `7 m` holds when some clause is nonempty; a formula
all of whose clauses are empty (including the formula without clauses), which the draft's proof
does not treat, gives the graph without vertices, as the value equation then requires. The
transformation is `Cslib.Complexity.SAT.assignmentGraph`. -/
theorem exists_computableInPolyTime_indepNum_eq :
    ∃ f : CNF ℕ → Graph, ComputableInPolyTime f encCNF encGraph ∧
      ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ 3) →
        ((∃ c ∈ φ, c ≠ []) → (f φ).vertices.toFinset.card = 7 * φ.length) ∧
        ((∀ c ∈ φ, c = []) → (f φ).vertices = []) ∧
        ((f φ).indepNum : ℝ) = (1 - φ.unsatVal) * (f φ).vertices.toFinset.card / 7 := by
  refine ⟨assignmentGraph, computableInPolyTime_assignmentGraph, fun φ h3 =>
    ⟨fun hne => card_toFinset_vertices_assignmentGraph (by simpa [List.isEmpty_iff] using hne),
      fun hall => by
        simp [assignmentGraph,
          show φ.all List.isEmpty = true by simpa [List.isEmpty_iff] using hall],
      indepNum_assignmentGraph h3⟩⟩

end Cslib.Complexity.SAT
