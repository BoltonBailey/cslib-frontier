/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ExplicitTables
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Boole
import CslibFrontier.Foundations.Data.List.SumIndicator
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.List.GetD

/-!
# The clause network of a CNF formula

The explicit Boolean tensor network of the fixed-density case of Theorem 1.1 of [OpenAI2026ETH]
(Appendix D.2): its contraction is the number of satisfying assignments of the formula, it is
bipartite with its rows first, and its degree is bounded by the clause width.

Number the literal occurrences of a formula `φ` with `m` clauses `0, …, N - 1` in order
(`Cslib.Logic.PL.occurrences`). Occurrence `u` has three edges, `3 u`, `3 u + 1` and `3 u + 2`.

* **Rows.** Clause `i` is a vertex whose ports are the edges `3 u` of its occurrences `u`; its
  tensor is one except at the single assignment that falsifies every literal of the clause
  (`ClauseNetwork.clauseEntry`). Occurrence `u` has a *link* vertex with the two ports `3 u + 1`
  and `3 u + 2` and the equality tensor.
* **Columns.** Occurrence `u` has an *equality* vertex with the ports `3 u` and `3 u + 1`, and
  `3 w + 2` for every occurrence `w` whose previous occurrence of the same variable is `u`
  (`ClauseNetwork.prev`, which is `w` itself at a first occurrence). Its tensor is equality
  (`ClauseNetwork.eqEntry`).

So the occurrences of a variable form a chain of equality vertices, subdivided by the link
vertices, and every edge joins a row to a column. The links and equality vertices force the three
edges of every occurrence to carry the value of its variable, so for any row tables the
contraction is the sum, over the assignments of the variables, of the product of the row entries
at the words the assignment puts on the rows (`ClauseNetwork.contraction_network`); the ports of
a row carry the literals of its clause in order (`ClauseNetwork.map_clausePorts_occurrences`).
With the clause tables (`ClauseNetwork.clauseRow`), a row entry is one exactly when the clause has
a true literal, so the contraction is the model count (`ClauseNetwork.contraction_clauseNetwork`).
Weighted tables give the constraint network of a weighted CSP
(`Cslib.Circuits.Frontier.ClauseNetwork.cspNetwork`).
This is the network of Appendix D.2 with equality chains in place of equality trees: its
equality vertices have degree at most four (`ClauseNetwork.length_qPorts_le`), which is all that
Theorem D.1 needs, and the subdivision is built in. It does not merge repeated variables of a
clause; their edges are joined by the chain.

The tables are listed from the first `2 ^ B` numbers (`ExplicitTensorNetwork.boundedTable`), for
a bound `B` on the degrees, so that the network is computed from constant-length lists; for the
clause network of width `k` formulas, `B = max k 4` (`ClauseNetwork.clauseNetwork`).

## Main definitions

* `Cslib.Circuits.Frontier.ClauseNetwork.prev`: the previous occurrence of the same variable.
* `Cslib.Circuits.Frontier.ClauseNetwork.clausePorts`,
  `Cslib.Circuits.Frontier.ClauseNetwork.qPorts`: the ports of the clause and equality vertices.
* `Cslib.Circuits.Frontier.ClauseNetwork.rowVertex`,
  `Cslib.Circuits.Frontier.ClauseNetwork.network`: the row vertices and the network of an
  occurrence list, for any row tables.
* `Cslib.Circuits.Frontier.ClauseNetwork.clauseRow`: the clause tables.
* `Cslib.Circuits.Frontier.ClauseNetwork.clauseNetwork`: the clause network of a formula, with
  its number of rows.

## Main results

* `Cslib.Circuits.Frontier.ClauseNetwork.map_clausePorts_occurrences`: the ports of a clause carry
  its literals in order.
* `Cslib.Circuits.Frontier.ClauseNetwork.contraction_network`: the contraction of the network with
  any row tables is a weighted sum over the assignments of the variables.
* `Cslib.Circuits.Frontier.ClauseNetwork.contraction_clauseNetwork`: the contraction of the clause
  network is the model count.
* `Cslib.Circuits.Frontier.ClauseNetwork.isRowsFirstBipartite_clauseNetwork`: the bipartition.
* `Cslib.Circuits.Frontier.ClauseNetwork.maxDegree_clauseNetwork_le`: degree at most `max k 4`.
* `Cslib.Circuits.Frontier.ClauseNetwork.numEdges_clauseNetwork`,
  `Cslib.Circuits.Frontier.ClauseNetwork.length_vertices_clauseNetwork`,
  `Cslib.Circuits.Frontier.ClauseNetwork.length_table_clauseNetwork`: its size and full tables.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix D.2 (p. 54).
-/

public section

namespace Cslib.Circuits.Frontier.ClauseNetwork

open ExplicitTensorNetwork (boundedTable length_boundedTable entry_boundedTable)

open Cslib.Logic.PL

/-! ### Occurrence data -/

variable (os : List (Occurrence ℕ))

/-- Occurrence `u`: its clause, its position in the clause and its literal, with a default past the
end. -/
@[expose] def occ (u : ℕ) : Occurrence ℕ := os.getD u ⟨0, 0, (0, false)⟩

/-- The variable of occurrence `u`. -/
@[expose] def var (u : ℕ) : ℕ := (occ os u).lit.1

/-- The polarity of occurrence `u`. -/
@[expose] def pol (u : ℕ) : Bool := (occ os u).lit.2

/-- The literal of occurrence `u`. -/
@[expose] def lit (u : ℕ) : Literal ℕ := (occ os u).lit

/-- The clause of occurrence `u`. -/
@[expose] def clauseOf (u : ℕ) : ℕ := (occ os u).clause

/-- The previous occurrence of the variable of occurrence `u`, or `u` itself if there is none. -/
@[expose] def prev (u : ℕ) : ℕ :=
  ((List.range u).reverse.find? fun w => decide (var os w = var os u)).getD u

/-! ### The network -/

/-- The equality tensor on `w` ports: one at the all-`false` and the all-`true` words. -/
@[expose] def eqEntry (w idx : ℕ) : ℕ := if idx = 0 ∨ idx + 1 = 2 ^ w then 1 else 0

/-- The clause tensor: zero at the one word `z` that falsifies every literal, one elsewhere. -/
@[expose] def clauseEntry (z idx : ℕ) : ℕ := if idx = z then 0 else 1

/-- The ports of clause `i`: the edges `3 u` of its occurrences `u`. -/
@[expose] def clausePorts (i : ℕ) : List ℕ :=
  ((List.range os.length).filter fun u => clauseOf os u = i).map fun u => 3 * u

/-- The ports of the equality vertex of occurrence `w`: `3 w`, `3 w + 1`, and `3 u + 2` for the
occurrences `u` whose previous occurrence is `w`. -/
@[expose] def qPorts (w : ℕ) : List ℕ :=
  [3 * w, 3 * w + 1] ++
    ((List.range os.length).filter fun u => prev os u = w).map fun u => 3 * u + 2

/-- The falsifying word of a clause vertex with the ports `ps`, as a number. -/
@[expose] def falsifier (ps : List ℕ) : ℕ := BitString.lsbValue (ps.map fun j => !pol os (j / 3))

/-- The row vertex `i` with the row tables `row`: its ports are those of clause `i`, and its entry
at a word of value `idx` is `row i idx`. -/
@[expose] def rowVertex (B : ℕ) (row : ℕ → ℕ → ℕ) (i : ℕ) : List ℕ × List ℕ :=
  (clausePorts os i, boundedTable B (clausePorts os i).length (row i))

/-- The clause tables: the table of clause `i` is zero exactly at its falsifying word. -/
@[expose] def clauseRow (i : ℕ) : ℕ → ℕ := clauseEntry (falsifier os (clausePorts os i))

/-- The link vertex of occurrence `u`. -/
@[expose] def linkVertex (u : ℕ) : List ℕ × List ℕ := ([3 * u + 1, 3 * u + 2], [1, 0, 0, 1])

/-- The equality vertex of occurrence `w`. -/
@[expose] def qVertex (B w : ℕ) : List ℕ × List ℕ :=
  (qPorts os w, boundedTable B (qPorts os w).length (eqEntry (qPorts os w).length))

/-- **The network of an occurrence list** with `m` row vertices, row tables `row` and degree bound
`B`, with its number of rows `m + N`: the row vertices, the link vertices, and then the equality
vertices. -/
@[expose] def network (B m : ℕ) (row : ℕ → ℕ → ℕ) : ℕ × ExplicitTensorNetwork ℕ :=
  (m + os.length, ⟨3 * os.length,
    (List.range m).map (rowVertex os B row) ++ (List.range os.length).map linkVertex ++
      (List.range os.length).map (qVertex os B)⟩)

/-- **The clause network** of a formula, for clause width at most `k`. -/
@[expose] def clauseNetwork (k : ℕ) (φ : CNF ℕ) : ℕ × ExplicitTensorNetwork ℕ :=
  network (occurrences φ) (max k 4) φ.length (clauseRow (occurrences φ))

/-! ### The occurrence data -/

theorem occ_eq_getElem {u : ℕ} (hu : u < os.length) : occ os u = os[u] :=
  List.getD_eq_getElem _ _ hu

/-- The occurrence with a given number, as a member of the list. -/
theorem occ_mem {u : ℕ} (hu : u < os.length) : occ os u ∈ os := by
  rw [occ_eq_getElem os hu]
  exact List.getElem_mem hu

/-- **The previous occurrence.** Either `prev u < u` is an occurrence of the same variable with no
occurrence of that variable strictly between, or `u` is the first occurrence of its variable. -/
theorem prev_spec (u : ℕ) :
    (prev os u < u ∧ var os (prev os u) = var os u ∧
        ∀ w, prev os u < w → w < u → var os w ≠ var os u) ∨
      (prev os u = u ∧ ∀ w < u, var os w ≠ var os u) := by
  unfold prev
  cases h : (List.range u).reverse.find? fun w => decide (var os w = var os u) with
  | none =>
    exact Or.inr ⟨rfl, fun w hw => by simpa using List.find?_eq_none.mp h w (by simpa using hw)⟩
  | some b =>
    obtain ⟨hb, i, hi, rfl, hlt⟩ := List.find?_eq_some_iff_getElem.mp h
    simp only [List.length_reverse, List.length_range, Option.getD_some, List.getElem_reverse,
      List.getElem_range, decide_eq_true_eq] at hi hb ⊢
    refine Or.inl ⟨by omega, hb, fun w hbw hwu => ?_⟩
    simpa [show u - 1 - (u - 1 - w) = w by omega] using hlt (u - 1 - w) (by omega)

theorem prev_le (u : ℕ) : prev os u ≤ u := by
  rcases prev_spec os u with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

theorem var_prev (u : ℕ) : var os (prev os u) = var os u := by
  rcases prev_spec os u with ⟨-, h, -⟩ | ⟨h, -⟩ <;> simp [h]

/-- Two occurrences `u < u'` whose previous occurrence is the same `w` include `w` itself. -/
theorem eq_of_prev_eq {w u u' : ℕ} (hu : prev os u = w) (hu' : prev os u' = w) (hne : u ≠ w)
    (hne' : u' ≠ w) : u = u' := by
  by_contra hne''
  rcases prev_spec os u with ⟨_, _, hu3⟩ | ⟨_, -⟩ <;>
    rcases prev_spec os u' with ⟨_, _, hu'3⟩ | ⟨_, -⟩
  · rcases lt_or_gt_of_ne hne'' with h | h
    · exact hu'3 u (by omega) h (by grind)
    · exact hu3 u' (by omega) h (by grind)
  all_goals omega

/-! ### Tables -/

/-- The equality tensor at a word: one exactly when all its bits are equal. -/
theorem eqEntry_lsbValue (bs : List Bool) :
    eqEntry bs.length (BitString.lsbValue bs) = if ∀ a ∈ bs, ∀ b ∈ bs, a = b then 1 else 0 := by
  refine if_congr ⟨?_, fun h => ?_⟩ rfl rfl
  · have h0 : BitString.lsbValue bs = 0 → bs = List.replicate bs.length false := fun h =>
      BitString.lsbValue_injective (by simp) (by simpa [BitString.lsbValue_replicate_false] using h)
    have h1 : BitString.lsbValue bs + 1 = 2 ^ bs.length → bs = List.replicate bs.length true :=
      fun h => BitString.lsbValue_injective (by simp)
        (by have := BitString.lsbValue_replicate_true bs.length; omega)
    grind
  · cases bs with
    | nil => exact Or.inl rfl
    | cons a bs =>
      rw [List.eq_replicate_iff.mpr ⟨rfl, fun b hb => h b hb a List.mem_cons_self⟩]
      cases a <;> simp [BitString.lsbValue_replicate_false, BitString.lsbValue_replicate_true]

/-- The clause tensor at a word of the length of its falsifying word: zero exactly at that
word. -/
theorem clauseEntry_lsbValue {bs zs : List Bool} (h : bs.length = zs.length) :
    clauseEntry (BitString.lsbValue zs) (BitString.lsbValue bs) = if bs = zs then 0 else 1 :=
  if_congr ⟨BitString.lsbValue_injective h, congrArg _⟩ rfl rfl

/-! ### Ports -/

variable {os}

theorem mem_clausePorts {i j : ℕ} :
    j ∈ clausePorts os i ↔ ∃ u < os.length, clauseOf os u = i ∧ 3 * u = j := by
  simp [clausePorts, and_assoc]

theorem nodup_clausePorts (i : ℕ) : (clausePorts os i).Nodup :=
  (List.nodup_range.filter _).map fun _ _ h => by omega

theorem mem_qPorts {w j : ℕ} :
    j ∈ qPorts os w ↔
      j = 3 * w ∨ j = 3 * w + 1 ∨ ∃ u < os.length, prev os u = w ∧ 3 * u + 2 = j := by
  simp [qPorts, and_assoc]

theorem nodup_qPorts (w : ℕ) : (qPorts os w).Nodup :=
  List.Nodup.append (by simp) ((List.nodup_range.filter _).map fun _ _ h => by omega)
    fun a ha hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ha hb
      obtain ⟨_, -, rfl⟩ := hb
      omega

/-- The number of ports of clause `i` is its number of occurrences. -/
theorem length_clausePorts (i : ℕ) :
    (clausePorts os i).length = (os.map Occurrence.clause).count i := by
  simpa only [clausePorts, List.length_map, clauseOf, occ, List.count_eq_length_filter,
    List.filter_map, Function.comp_def, Bool.beq_eq_decide_eq] using!
    List.length_filter_range_getD os ⟨0, 0, (0, false)⟩ (fun o => decide (o.clause = i))

private theorem filter_flatMap_zipIdx (φ : CNF ℕ) (s i : ℕ) :
    ((((φ.zipIdx s).flatMap fun c =>
        c.1.zipIdx.map fun l => (⟨c.2, l.2, l.1⟩ : Occurrence ℕ)).filter
          fun o => decide (o.clause = i)).map Occurrence.lit) =
      if s ≤ i then φ.getD (i - s) [] else [] := by
  induction φ generalizing s with
  | nil => simp
  | cons c φ ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.filter_append, List.map_append, ih,
      List.filter_map, List.map_map]
    split_ifs with h1 h2
    · rw [show i - s = (i - (s + 1)) + 1 by omega]
      simp [Function.comp_def, show s ≠ i by omega]
    · omega
    · obtain rfl : s = i := by omega
      simp [Function.comp_def]
    · simp [Function.comp_def, show s ≠ i by omega]

/-- **The ports of a clause carry its literals in order**: reading the literal of the occurrence
of each port of clause `i` gives back the clause. -/
theorem map_clausePorts_occurrences (φ : CNF ℕ) (i : ℕ) :
    (clausePorts (occurrences φ) i).map (fun j => lit (occurrences φ) (j / 3)) =
      φ.getD i [] := by
  have h := filter_flatMap_zipIdx φ 0 i
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h
  change (((occurrences φ).filter fun o => decide (o.clause = i)).map Occurrence.lit) = _ at h
  rw [← h, clausePorts, List.map_map]
  conv_rhs => rw [← List.map_getD_range (occurrences φ) ⟨0, 0, (0, false)⟩]
  rw [List.filter_map, List.map_map]
  exact List.map_congr_left fun u _ => by simp [lit, occ, Nat.mul_div_right _ (by decide : 0 < 3)]

/-- An equality vertex has at most four ports. -/
theorem length_qPorts_le (w : ℕ) : (qPorts os w).length ≤ 4 := by
  classical
  set l := (List.range os.length).filter fun u => prev os u = w
  have hnd : l.Nodup := List.nodup_range.filter _
  have hsplit : l.toFinset ⊆ {w} ∪ (l.toFinset.filter (· ≠ w)) := by grind
  have hcard : (l.toFinset.filter (· ≠ w)).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    simp only [Finset.mem_filter, List.mem_toFinset, l, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at ha hb
    exact eq_of_prev_eq os ha.1.2 hb.1.2 ha.2 hb.2
  have hq : (qPorts os w).length = 2 + l.length := by simp [qPorts, l]; omega
  finset_card [List.toFinset_card_of_nodup hnd]

/-! ### The network: sizes and bipartition -/

variable (os)

variable (row : ℕ → ℕ → ℕ)

@[simp] theorem fst_network (B m : ℕ) : (network os B m row).1 = m + os.length := rfl

@[simp] theorem numEdges_network (B m : ℕ) : (network os B m row).2.numEdges = 3 * os.length :=
  rfl

theorem vertices_network (B m : ℕ) : (network os B m row).2.vertices =
    (List.range m).map (rowVertex os B row) ++ (List.range os.length).map linkVertex ++
      (List.range os.length).map (qVertex os B) := rfl

@[simp] theorem length_vertices_network (B m : ℕ) :
    (network os B m row).2.vertices.length = m + 2 * os.length := by
  simp only [vertices_network, List.length_append, List.length_map, List.length_range]
  omega

/-- **The network is rows-first bipartite** when every occurrence names one of the `m`
clauses. -/
theorem isRowsFirstBipartite_network (B m : ℕ) (hcl : ∀ o ∈ os, o.clause < m) :
    (network os B m row).2.IsRowsFirstBipartite (network os B m row).1 := by
  refine ⟨?_, fun j hj => ⟨?_, ?_⟩⟩
  · intro v hv i hi
    simp only [vertices_network, List.mem_append, List.mem_map, List.mem_range,
      numEdges_network] at hv ⊢
    rcases hv with (⟨_, -, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
      grind [rowVertex, qVertex, mem_clausePorts, mem_qPorts, linkVertex]
  · simp only [numEdges_network] at hj
    have h1 (i) : (clausePorts os i).count j =
        if j % 3 = 0 ∧ i = clauseOf os (j / 3) then 1 else 0 := by
      rw [List.Nodup.count (nodup_clausePorts i)]
      exact if_congr ⟨by grind [mem_clausePorts],
        fun ⟨_, h⟩ => mem_clausePorts.mpr ⟨j / 3, by omega, h.symm, by omega⟩⟩ rfl rfl
    have h2 (u) : (linkVertex u).1.count j = if j % 3 ≠ 0 ∧ u = j / 3 then 1 else 0 := by
      rw [List.Nodup.count (by simp [linkVertex])]
      exact if_congr (by simp [linkVertex]; omega) rfl rfl
    rw [fst_network, vertices_network, List.take_left' (by simp), List.map_append, List.sum_append,
      List.map_map, List.map_map]
    simp only [Function.comp_def, rowVertex, h1, h2, List.sum_map_ite_and,
      List.sum_map_range_ite_eq]
    by_cases h0 : j % 3 = 0 <;>
      simp [h0, show clauseOf os (j / 3) < m from hcl _ (occ_mem os (by omega)),
        show j / 3 < os.length by omega]
  · simp only [numEdges_network] at hj
    have h3 (w) : (qPorts os w).count j =
        if w = (if j % 3 = 2 then prev os (j / 3) else j / 3) then 1 else 0 := by
      rw [List.Nodup.count (nodup_qPorts w)]
      refine if_congr ⟨by grind [mem_qPorts], fun h => mem_qPorts.mpr ?_⟩ rfl rfl
      split_ifs at h
      · exact .inr (.inr ⟨j / 3, by omega, h.symm, by omega⟩)
      · omega
    rw [fst_network, vertices_network, List.drop_left' (by simp), List.map_map]
    simp only [Function.comp_def, qVertex, h3, List.sum_map_range_ite_eq]
    simp [show (if j % 3 = 2 then prev os (j / 3) else j / 3) < os.length by
      split_ifs <;> have := prev_le os (j / 3) <;> omega]

/-! ### Degrees -/

/-- **The degree bound**: if every clause has at most `B` occurrences, every vertex has at most
`max B 4` ports. -/
theorem maxDegree_network_le (B m : ℕ) (hB : ∀ i, (os.map Occurrence.clause).count i ≤ B) :
    (network os (max B 4) m row).2.maxDegree ≤ max B 4 := by
  refine (ExplicitTensorNetwork.maxDegree_le_iff _).mpr fun v hv => ?_
  simp only [vertices_network, List.mem_append, List.mem_map, List.mem_range] at hv
  rcases hv with (⟨i, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨w, -, rfl⟩
  · exact (length_clausePorts i).trans_le ((hB i).trans (le_max_left _ _))
  · simp [linkVertex]
  · exact (length_qPorts_le w).trans (le_max_right _ _)

/-- **Full tables**: under the degree bound, every table lists `2 ^ (number of ports)` values. -/
theorem length_table_network (B m : ℕ) (hB : ∀ i, (os.map Occurrence.clause).count i ≤ B) :
    ∀ v ∈ (network os (max B 4) m row).2.vertices, v.2.length = 2 ^ v.1.length := by
  intro v hv
  have hdeg := ((network os (max B 4) m row).2.length_le_maxDegree hv).trans
    (maxDegree_network_le os row B m hB)
  simp only [vertices_network, List.mem_append, List.mem_map, List.mem_range] at hv
  rcases hv with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;>
    first | exact length_boundedTable _ hdeg | rfl

/-! ### The contraction -/

/-- The bits on the edges, read as a function of the edge numbers. -/
private def bitAt {E : ℕ} (x : Fin E → Bool) (j : ℕ) : Bool :=
  if h : j < E then x ⟨j, h⟩ else false

private theorem bitAt_eq {E : ℕ} (x : Fin E → Bool) {j : ℕ} (hj : j < E) :
    bitAt x j = x ⟨j, hj⟩ := by
  simp [bitAt, hj]

/-- The consistency conditions of an assignment: every link vertex and every equality vertex sees
equal bits. -/
private def Consistent (X : ℕ → Bool) : Prop :=
  (∀ u < os.length, X (3 * u + 1) = X (3 * u + 2)) ∧
    ∀ w < os.length, ∀ a ∈ qPorts os w, ∀ b ∈ qPorts os w, X a = X b

private instance (X : ℕ → Bool) : Decidable (Consistent os X) := by
  unfold Consistent
  infer_instance

/-- The contraction sums the products of the row entries over the consistent assignments. -/
private theorem contraction_network_eq (B m : ℕ) (row : ℕ → ℕ → ℕ)
    (hB : ∀ i, (os.map Occurrence.clause).count i ≤ B) :
    (network os (max B 4) m row).2.contraction =
      ∑ x : Fin (3 * os.length) → Bool, if Consistent os (bitAt x) then
        ((List.range m).map fun i => row i (BitString.lsbValue
          ((clausePorts os i).map (bitAt x)))).prod else 0 := by
  rw [ExplicitTensorNetwork.contraction]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 (i) : ExplicitTensorNetwork.entry (rowVertex os (max B 4) row i).2
      ((rowVertex os (max B 4) row i).1.map (bitAt x)) =
      row i (BitString.lsbValue ((clausePorts os i).map (bitAt x))) := by
    rw [rowVertex, ← List.length_map (f := bitAt x),
      entry_boundedTable _ (by simpa [length_clausePorts] using (hB i).trans (le_max_left _ _))]
  have h2 (u) : ExplicitTensorNetwork.entry (linkVertex u).2 ((linkVertex u).1.map (bitAt x)) =
      if bitAt x (3 * u + 1) = bitAt x (3 * u + 2) then 1 else 0 := by
    simp only [linkVertex, List.map_cons, List.map_nil, ExplicitTensorNetwork.entry,
      BitString.lsbValue]
    cases bitAt x (3 * u + 1) <;> cases bitAt x (3 * u + 2) <;> rfl
  have h3 (w) : ExplicitTensorNetwork.entry (qVertex os (max B 4) w).2
      ((qVertex os (max B 4) w).1.map (bitAt x)) =
      if ∀ a ∈ qPorts os w, ∀ b ∈ qPorts os w, bitAt x a = bitAt x b then 1 else 0 := by
    rw [qVertex, ← List.length_map (f := bitAt x),
      entry_boundedTable _ (by simpa using (length_qPorts_le w).trans (le_max_right _ _)),
      eqEntry_lsbValue]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  change (((List.range m).map (rowVertex os (max B 4) row) ++
      (List.range os.length).map linkVertex ++
      (List.range os.length).map (qVertex os (max B 4))).map
      fun v => ExplicitTensorNetwork.entry v.2 (v.1.map (bitAt x))).prod = _
  simp only [List.map_append, List.prod_append, List.map_map, Function.comp_def, h1, h2, h3,
    List.prod_map_boole, List.mem_range, Consistent]
  split_ifs <;> first | (simp; done) | tauto

/-- Under the consistency conditions, the three edges of an occurrence carry equal bits, equal to
the bit on the row edge of the previous occurrence. -/
private theorem consistent_edges {X : ℕ → Bool} (h : Consistent os X) {u : ℕ}
    (hu : u < os.length) :
    X (3 * u) = X (3 * u + 1) ∧ X (3 * u + 1) = X (3 * u + 2) ∧
      X (3 * u + 2) = X (3 * prev os u) :=
  ⟨h.2 u hu _ (by simp [qPorts]) _ (by simp [qPorts]), h.1 u hu,
    h.2 (prev os u) ((prev_le os u).trans_lt hu) _
      (mem_qPorts.mpr (.inr (.inr ⟨u, hu, rfl, rfl⟩))) _
      (mem_qPorts.mpr (.inl rfl))⟩

/-- Under the consistency conditions, occurrences of the same variable carry equal bits on their
row edges. -/
private theorem eq_of_var_eq {X : ℕ → Bool} (h : Consistent os X) {u w : ℕ}
    (hu : u < os.length) (hw : w < os.length) (huw : var os u = var os w) :
    X (3 * u) = X (3 * w) := by
  suffices ∀ w < os.length, ∀ u ≤ w, var os u = var os w → X (3 * u) = X (3 * w) from
    (le_total u w).elim (this w hw u · huw) (fun h' => (this u hu w h' huw.symm).symm)
  intro w
  induction w using Nat.strong_induction_on with | _ w ih =>
  intro hw u huw hv
  rcases huw.eq_or_lt with rfl | hlt
  · rfl
  rcases prev_spec os w with ⟨hp, hpv, hbetween⟩ | ⟨-, hfirst⟩
  · obtain ⟨h1, h2, h3⟩ := consistent_edges os h hw
    rw [ih (prev os w) hp (by omega) u (by grind) (hv.trans hpv.symm), h1, h2, h3]
  · exact (hfirst u hlt hv).elim

private theorem var_mem {u : ℕ} (hu : u < os.length) : var os u ∈ os.map fun o => o.lit.1 :=
  List.mem_map.mpr ⟨_, occ_mem os hu, rfl⟩

/-- The assignment of the edges induced by an assignment of the variables: the three edges of an
occurrence carry the value of its variable. -/
private def edgeAssignment (σ : ℕ → Bool) : Fin (3 * os.length) → Bool :=
  fun j => σ (var os (j.val / 3))

/-- **The consistent assignments are the induced ones.** -/
private theorem consistent_iff (x : Fin (3 * os.length) → Bool) :
    Consistent os (bitAt x) ↔ ∃ σ : ℕ → Bool, edgeAssignment os σ = x := by
  constructor
  · intro h
    refine ⟨fun v => bitAt x (3 * (os.map fun o => o.lit.1).idxOf v), funext fun j => ?_⟩
    have hu : j.val / 3 < os.length := by omega
    have hlt := List.idxOf_lt_length_of_mem (var_mem os hu)
    have h1 := List.getElem_idxOf hlt
    rw [List.length_map] at hlt
    rw [List.getElem_map] at h1
    obtain ⟨he1, he2, -⟩ := consistent_edges os h hu
    rw [edgeAssignment, ← bitAt_eq x j.isLt,
      eq_of_var_eq os h hlt hu (by rw [var, occ_eq_getElem os hlt]; exact h1)]
    grind
  · rintro ⟨σ, rfl⟩
    refine ⟨fun u hu => by
      rw [bitAt_eq _ (by omega), bitAt_eq _ (by omega)]; grind [edgeAssignment],
      fun w hw a ha b hb => ?_⟩
    have hval : ∀ c ∈ qPorts os w, bitAt (edgeAssignment os σ) c = σ (var os w) := fun c hc => by
      rcases mem_qPorts.mp hc with rfl | rfl | ⟨u, hu, hpu, rfl⟩ <;>
        rw [bitAt_eq _ (by omega)] <;> grind [edgeAssignment, var_prev]
    rw [hval a ha, hval b hb]

/-- **The contraction of a network is its weighted sum over assignments.** For the set `S` of the
variables of the occurrences, the contraction is the sum, over the assignments `τ` of `S`, of the
product of the row entries at the values of the words that `τ` puts on the ports of the rows. -/
theorem contraction_network (B m : ℕ) (row : ℕ → ℕ → ℕ)
    (hB : ∀ i, (os.map Occurrence.clause).count i ≤ B) {S : Finset ℕ}
    (hS : (os.map fun o => o.lit.1).toFinset = S) :
    (network os (max B 4) m row).2.contraction =
      ∑ τ : S → Bool, ((List.range m).map fun i => row i (BitString.lsbValue
        ((clausePorts os i).map fun j =>
          if h : var os (j / 3) ∈ S then τ ⟨var os (j / 3), h⟩ else false))).prod := by
  subst hS
  set S := (os.map fun o => o.lit.1).toFinset
  let ext : (S → Bool) → ℕ → Bool := fun τ v => if h : v ∈ S then τ ⟨v, h⟩ else false
  rw [contraction_network_eq os B m row hB, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun τ _ => edgeAssignment os (ext τ))
    (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (consistent_iff os _).mpr ⟨_, rfl⟩⟩)
    (fun τ₁ _ τ₂ _ h => funext fun ⟨v, hv⟩ => ?_)
    (fun x hx => ?_) (fun τ _ => congrArg List.prod (List.map_congr_left fun i _ =>
      congrArg (row i) (congrArg _ (List.map_congr_left fun j hj => by
        obtain ⟨u, hu, -, rfl⟩ := mem_clausePorts.mp hj
        exact (bitAt_eq (edgeAssignment os (ext τ)) (by omega)).symm))))
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp ho
    simpa [edgeAssignment, ext, var, occ_eq_getElem os hu, show 3 * u / 3 = u by omega, hv] using
      congrFun h ⟨3 * u, by omega⟩
  · obtain ⟨σ, rfl⟩ := (consistent_iff os x).mp (Finset.mem_filter.mp hx).2
    exact ⟨fun v => σ v.val, Finset.mem_univ _, funext fun j => by
      simp [edgeAssignment, ext,
        show var os (j.val / 3) ∈ S from List.mem_toFinset.mpr (var_mem os (by omega))]⟩

/-! ### The contraction of the clause network -/

variable {φ : CNF ℕ}

/-- The table of a clause at the word an assignment puts on its ports: one exactly when the
assignment satisfies the clause. -/
private theorem clauseRow_eq (σ : ℕ → Bool) (i : ℕ) :
    clauseRow (occurrences φ) i (BitString.lsbValue ((clausePorts (occurrences φ) i).map
      fun j => σ (var (occurrences φ) (j / 3)))) = if (φ.getD i []).eval σ then 1 else 0 := by
  rw [clauseRow, falsifier, clauseEntry_lsbValue (by simp),
    show ((clausePorts (occurrences φ) i).map fun j => σ (var (occurrences φ) (j / 3))) =
      (φ.getD i []).map fun l => σ l.1 by rw [← map_clausePorts_occurrences, List.map_map]; rfl,
    show ((clausePorts (occurrences φ) i).map fun j => !pol (occurrences φ) (j / 3)) =
      (φ.getD i []).map fun l => !l.2 by rw [← map_clausePorts_occurrences, List.map_map]; rfl]
  refine (if_congr (show _ ↔ ¬ (φ.getD i []).eval σ = true by
    rw [List.map_inj_left, Clause.eval_eq_true_iff]
    push Not
    exact forall_congr' fun l => imp_congr_right fun _ => by cases σ l.1 <;> cases l.2 <;> decide)
    rfl rfl).trans ?_
  split_ifs <;> rfl

private theorem count_le_of_width {k : ℕ} (hk : ∀ c ∈ φ, c.length ≤ k) (i : ℕ) :
    ((occurrences φ).map Occurrence.clause).count i ≤ k := by
  rw [count_map_clause_occurrences]
  by_cases hi : i < φ.length
  · exact List.getD_eq_getElem _ _ hi ▸ hk _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

/-- **The contraction of the clause network is the model count**, for formulas whose clauses have
at most `k` literals. -/
theorem contraction_clauseNetwork {k : ℕ} (hk : ∀ c ∈ φ, c.length ≤ k) :
    (clauseNetwork k φ).2.contraction = φ.modelCount := by
  rw [clauseNetwork, contraction_network _ k _ _ (count_le_of_width hk)
    (congrArg List.toFinset (map_occurrences φ)), CNF.modelCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine (congrArg List.prod (List.map_congr_left fun i _ =>
    clauseRow_eq (φ.extendAssignment τ) i)).trans ?_
  rw [List.prod_map_boole]
  refine if_congr ?_ rfl rfl
  rw [CNF.eval_eq_true_iff]
  exact ⟨fun h c hc => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      simpa [hi] using h i (List.mem_range.mpr hi),
    fun h i hi => by
      simpa [List.mem_range.mp hi] using h _ (List.getElem_mem (List.mem_range.mp hi))⟩

/-- **The clause network is rows-first bipartite.** -/
theorem isRowsFirstBipartite_clauseNetwork (k : ℕ) (φ : CNF ℕ) :
    (clauseNetwork k φ).2.IsRowsFirstBipartite (clauseNetwork k φ).1 :=
  isRowsFirstBipartite_network _ _ _ _ fun _ ho => (mem_occurrences.mp ho).1

/-- **The degree bound**: for clauses of at most `k` literals, every vertex has at most `max k 4`
ports. -/
theorem maxDegree_clauseNetwork_le {k : ℕ} (hk : ∀ c ∈ φ, c.length ≤ k) :
    (clauseNetwork k φ).2.maxDegree ≤ max k 4 :=
  maxDegree_network_le _ _ k _ (count_le_of_width hk)

/-- **Full tables**, for clauses of at most `k` literals. -/
theorem length_table_clauseNetwork {k : ℕ} (hk : ∀ c ∈ φ, c.length ≤ k) :
    ∀ v ∈ (clauseNetwork k φ).2.vertices, v.2.length = 2 ^ v.1.length :=
  length_table_network _ _ k _ (count_le_of_width hk)

/-- The clause network has three edges per literal occurrence. -/
theorem numEdges_clauseNetwork (k : ℕ) (φ : CNF ℕ) :
    (clauseNetwork k φ).2.numEdges = 3 * φ.vars.length :=
  congrArg (3 * ·) (length_occurrences φ)

/-- The clause network has one vertex per clause and two per literal occurrence. -/
theorem length_vertices_clauseNetwork (k : ℕ) (φ : CNF ℕ) :
    (clauseNetwork k φ).2.vertices.length = φ.length + 2 * φ.vars.length := by
  rw [← length_occurrences, clauseNetwork, length_vertices_network]

end Cslib.Circuits.Frontier.ClauseNetwork
