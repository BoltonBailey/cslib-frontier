/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Three-Dimensional Matching

An instance of *3-Dimensional Matching* (`ThreeDM`; [Karp1972], [GareyJohnson1979]) consists of a
common cardinality `size` for three disjoint sets `W`, `X`, `Y` (represented by
`{0, ..., size - 1}`) and a list of candidate triples `triples` in `W × X × Y`
(`Cslib.Complexity.ThreeDMTriple`). It is a yes-instance when every candidate triple lies in
`{0, ..., size - 1}³` and some sublist `M` of `triples` covers every element of `W`, `X`, and `Y`
exactly once (`Cslib.Complexity.IsThreeDM`).

Instances are encoded in unary (`Cslib.Complexity.encThreeDM`) so that `ThreeDM` is NP-complete even
with unary coordinates, which makes subsequent reductions to strongly NP-complete numerical problems
direct.

Membership in NP (`Cslib.Complexity.ThreeDM_mem_NP`) selects a subset of `triples` via a mask
witness and verifies that each coordinate in `{0, ..., size - 1}` occurs exactly once. NP-hardness
(`Cslib.Complexity.ThreeDM_npHard`) reduces from positive exact-three exact-one satisfiability with
at most three occurrences per variable (`Cslib.Complexity.PositiveOneInExactThreeSATThree`) using
cyclic variable gadgets and garbage collection slots in the third coordinate.

## Main definitions

* `Cslib.Complexity.ThreeDMTriple`: a candidate triple `(w, x, y)` in `W × X × Y`.
* `Cslib.Complexity.encThreeDMTriple`: unary encoding of `ThreeDMTriple`.
* `Cslib.Complexity.ThreeDMInstance`: an instance `(size, triples)` of 3-Dimensional Matching.
* `Cslib.Complexity.encThreeDM`: unary encoding of `ThreeDMInstance`.
* `Cslib.Complexity.IsThreeDM`: predicate for a valid 3-dimensional matching.
* `Cslib.Complexity.ThreeDM`: the 3-Dimensional Matching decision problem.
* `Cslib.Complexity.ThreeDM.reduce`: polynomial-time reduction from
  `PositiveOneInExactThreeSATThree` to `ThreeDM`.

## Main results

* `Cslib.Complexity.IsThreeDM.length_eq`, `Cslib.Complexity.IsThreeDM.nodup`,
  `Cslib.Complexity.IsThreeDM.lt_size`, `Cslib.Complexity.isThreeDM_iff_nodup`: structural
  properties and duplicate-free characterization of 3-dimensional matchings.
* `Cslib.Complexity.ThreeDM_mem_NP`: `ThreeDM` belongs to NP under `encThreeDM`.
* `Cslib.Complexity.ThreeDM.computableInPolyTime_reduce`: the reduction is polynomial-time.
* `Cslib.Complexity.ThreeDM.reduce_mem_iff`: correctness of the reduction.
* `Cslib.Complexity.polyTimeReducible_PositiveOneInExactThreeSATThree_ThreeDM`:
  polynomial-time reducibility from `PositiveOneInExactThreeSATThree` to `ThreeDM`.
* `Cslib.Complexity.ThreeDM_npHard`, `Cslib.Complexity.ThreeDM_npComplete`:
  `ThreeDM` is NP-complete under unary encoding ([Karp1972], [GareyJohnson1979]).

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*][GareyJohnson1979]
* [R. M. Karp, *Reducibility Among Combinatorial Problems*][Karp1972]
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- A candidate triple `(w, x, y)` in `W × X × Y` for 3-Dimensional Matching. -/
@[ext]
structure ThreeDMTriple where
  /-- First coordinate in `W`. -/
  w : ℕ
  /-- Second coordinate in `X`. -/
  x : ℕ
  /-- Third coordinate in `Y`. -/
  y : ℕ
  deriving DecidableEq, Repr

/-- Unary encoding of a `ThreeDMTriple`: the three coordinates `(w, x, y)` in unary. -/
enc_structure encThreeDMTriple : ThreeDMTriple where
  w : encUnary,
  x : encUnary,
  y : encUnary

/-- An instance of 3-Dimensional Matching: a common cardinality `size` of three disjoint sets
`W`, `X`, `Y` (represented by `{0, ..., size - 1}`) and a list of candidate triples. -/
@[ext]
structure ThreeDMInstance where
  /-- The common size `q` of the three coordinate sets `{0, ..., q - 1}`. -/
  size : ℕ
  /-- The list of candidate triples `(w, x, y)`. -/
  triples : List ThreeDMTriple
  deriving DecidableEq, Repr

/-- Unary encoding of a `ThreeDMInstance`: the size in unary paired with the framed list of
unary coordinate triples. -/
enc_structure encThreeDM : ThreeDMInstance where
  size : encUnary,
  triples : (encList encThreeDMTriple)

end Cslib.Complexity

end

public section

namespace Cslib.Complexity

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- A list `M` of triples is a 3-dimensional matching for `inst` if every triple of `M` belongs
to `inst.triples` and each of the three coordinate projections of `M` is a permutation of
`List.range inst.size`. -/
structure IsThreeDM (inst : ThreeDMInstance) (M : List ThreeDMTriple) : Prop where
  /-- Every triple of `M` belongs to the instance's candidate list. -/
  subset_triples : ∀ t ∈ M, t ∈ inst.triples
  /-- The first-coordinate projection of `M` permutes `List.range inst.size`. -/
  perm_w : (M.map ThreeDMTriple.w).Perm (List.range inst.size)
  /-- The second-coordinate projection of `M` permutes `List.range inst.size`. -/
  perm_x : (M.map ThreeDMTriple.x).Perm (List.range inst.size)
  /-- The third-coordinate projection of `M` permutes `List.range inst.size`. -/
  perm_y : (M.map ThreeDMTriple.y).Perm (List.range inst.size)

/-- A 3-dimensional matching has length equal to `inst.size`. -/
theorem IsThreeDM.length_eq {inst : ThreeDMInstance} {M : List ThreeDMTriple}
    (h : IsThreeDM inst M) : M.length = inst.size := by
  simpa only [List.length_map, List.length_range] using h.perm_w.length_eq

/-- A 3-dimensional matching is duplicate-free. -/
theorem IsThreeDM.nodup {inst : ThreeDMInstance} {M : List ThreeDMTriple}
    (h : IsThreeDM inst M) : M.Nodup :=
  List.Nodup.of_map _ (h.perm_w.nodup_iff.mpr List.nodup_range)

/-- Every coordinate of a triple in a 3-dimensional matching is strictly less than `inst.size`. -/
theorem IsThreeDM.lt_size {inst : ThreeDMInstance} {M : List ThreeDMTriple}
    (h : IsThreeDM inst M) {t : ThreeDMTriple} (ht : t ∈ M) :
    t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size :=
  ⟨List.mem_range.mp (h.perm_w.subset (List.mem_map.mpr ⟨t, ht, rfl⟩)),
    List.mem_range.mp (h.perm_x.subset (List.mem_map.mpr ⟨t, ht, rfl⟩)),
    List.mem_range.mp (h.perm_y.subset (List.mem_map.mpr ⟨t, ht, rfl⟩))⟩

private theorem perm_range_iff_count {l : List ℕ} {q : ℕ} :
    l.Perm (List.range q) ↔ (∀ x ∈ l, x < q) ∧ ∀ u < q, l.count u = 1 :=
  ⟨fun h => ⟨fun _ hx => List.mem_range.mp (h.subset hx), fun u hu => by
      simpa [List.count_range, hu] using List.perm_iff_count.mp h u⟩,
   fun ⟨hlt, hcnt⟩ => List.perm_iff_count.mpr fun u => by
    rw [List.count_range]
    split_ifs with hu
    · exact hcnt u hu
    · exact List.count_eq_zero.mpr fun hm => hu (hlt u hm)⟩

/-- Characterization of `IsThreeDM` in terms of duplicate-freeness, length, and coordinate
bounds. -/
theorem isThreeDM_iff_nodup {inst : ThreeDMInstance} {M : List ThreeDMTriple} :
    IsThreeDM inst M ↔
      M.Nodup ∧ (∀ t ∈ M, t ∈ inst.triples) ∧ M.length = inst.size ∧
      (M.map ThreeDMTriple.w).Nodup ∧ (M.map ThreeDMTriple.x).Nodup ∧
      (M.map ThreeDMTriple.y).Nodup ∧
      ∀ t ∈ M, t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size := by
  refine ⟨fun h => ⟨h.nodup, h.subset_triples, h.length_eq,
      h.perm_w.nodup_iff.mpr List.nodup_range, h.perm_x.nodup_iff.mpr List.nodup_range,
      h.perm_y.nodup_iff.mpr List.nodup_range, fun _ ht => h.lt_size ht⟩,
    fun ⟨_, hsub, hlen, hndw, hndx, hndy, hlt⟩ => ?_⟩
  have perm_of {f : ThreeDMTriple → ℕ} (hnd : (M.map f).Nodup) (hf : ∀ t ∈ M, f t < inst.size) :
      (M.map f).Perm (List.range inst.size) :=
    (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun x =>
      ⟨fun hx => (List.mem_map.mp hx).elim fun t ⟨ht, h⟩ => h ▸ List.mem_range.mpr (hf t ht),
       fun hx => hnd.mem_of_subset_of_card_le_length
        (fun _ hy => (List.mem_map.mp hy).elim fun t ⟨ht, h⟩ => h ▸ Finset.mem_range.mpr (hf t ht))
        (by rw [Finset.card_range, List.length_map, hlen])
        (Finset.mem_range.mpr (List.mem_range.mp hx))⟩
  exact ⟨hsub, perm_of hndw fun t ht => (hlt t ht).1,
    perm_of hndx fun t ht => (hlt t ht).2.1, perm_of hndy fun t ht => (hlt t ht).2.2⟩

/-- **3-Dimensional Matching (3DM)**: instances whose candidate triples all lie in
`{0, ..., size - 1}³` and have a 3-dimensional matching. -/
@[expose] def ThreeDM : Set ThreeDMInstance :=
  {inst | (∀ t ∈ inst.triples, t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) ∧
    ∃ M, IsThreeDM inst M}

namespace ThreeDM

/-! ### Membership in NP -/

private def check (x : ThreeDMInstance × List ThreeDMTriple) : Bool :=
  (x.1.triples.all fun t =>
    decide (t.w < x.1.size) && decide (t.x < x.1.size) && decide (t.y < x.1.size)) &&
  (List.range x.1.size).all (fun u => decide (x.2.countP (fun t => t.w == u) = 1)) &&
  (List.range x.1.size).all (fun u => decide (x.2.countP (fun t => t.x == u) = 1)) &&
  (List.range x.1.size).all (fun u => decide (x.2.countP (fun t => t.y == u) = 1))

private theorem countP_eq_card_filter_toFinset {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (f : α → ℕ) (u : ℕ) :
    l.countP (fun t => f t == u) = (l.toFinset.filter fun t => f t = u).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hl.filter fun t => f t == u), List.toFinset_filter]
  simp

private theorem count_map_eq_card_filter_toFinset {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (f : α → ℕ) (u : ℕ) :
    (l.map f).count u = (l.toFinset.filter fun t => f t = u).card := by
  rw [List.count_eq_countP, List.countP_map]
  exact countP_eq_card_filter_toFinset hl f u

private theorem check_iff (inst : ThreeDMInstance) (l : List ThreeDMTriple) (hl : l.Nodup) :
    check (inst, l) = true ↔
      (∀ t ∈ inst.triples, t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) ∧
      (∀ u < inst.size, (l.toFinset.filter fun t => t.w = u).card = 1) ∧
      (∀ u < inst.size, (l.toFinset.filter fun t => t.x = u).card = 1) ∧
      (∀ u < inst.size, (l.toFinset.filter fun t => t.y = u).card = 1) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    countP_eq_card_filter_toFinset hl, and_assoc]

private theorem computableInPolyTime_check :
    ComputableInPolyTime check (encProd encThreeDM (encList encThreeDMTriple)) encBool := by
  polytime [check]

/-! ### Reduction from `PositiveOneInExactThreeSATThree` -/

private def occVar (φ : CNF ℕ) (o : ℕ) : ℕ :=
  ((φ.getD (o / 3) []).getD (o % 3) (0, false)).1

private def varOccs (φ : CNF ℕ) (v : ℕ) : List ℕ :=
  (List.range (3 * φ.length)).filter fun o => occVar φ o == v

private def trueTriples (O : List ℕ) : List ThreeDMTriple :=
  O.map fun o => ⟨o, o, o / 3⟩

private def falseTriples (m : ℕ) (O : List ℕ) : List ThreeDMTriple :=
  (List.range O.length).flatMap fun j =>
    (List.range (2 * m)).map fun g =>
      ⟨O.getD j 0, O.getD ((j + 1) % O.length) 0, m + g⟩

private def varGadget (φ : CNF ℕ) (v : ℕ) : List ThreeDMTriple :=
  trueTriples (varOccs φ v) ++ falseTriples φ.length (varOccs φ v)

private def noInstance : ThreeDMInstance := ⟨1, []⟩

/-- The polynomial-time reduction from `PositiveOneInExactThreeSATThree` to `ThreeDM`. -/
def reduce (φ : CNF ℕ) : ThreeDMInstance :=
  if PositiveOneInExactThreeSATThree.syntaxCheck φ then
    ⟨3 * φ.length, φ.distinctVars.flatMap (varGadget φ)⟩
  else noInstance

@[fun_prop]
private theorem computableInPolyTime_occVar {β : Type} {encIn : β ↪ List Bool}
    {fφ : β → CNF ℕ} {fo : β → ℕ}
    (hφ : ComputableInPolyTime fφ encIn encCNF) (ho : ComputableInPolyTime fo encIn encUnary) :
    ComputableInPolyTime (fun b => occVar (fφ b) (fo b)) encIn encNat := by
  polytime [occVar]

@[fun_prop]
private theorem computableInPolyTime_varOccs {β : Type} {encIn : β ↪ List Bool}
    {fφ : β → CNF ℕ} {fv : β → ℕ}
    (hφ : ComputableInPolyTime fφ encIn encCNF) (hv : ComputableInPolyTime fv encIn encNat) :
    ComputableInPolyTime (fun b => varOccs (fφ b) (fv b)) encIn (encList encUnary) := by
  polytime [varOccs]

@[fun_prop]
private theorem computableInPolyTime_trueTriples {β : Type} {encIn : β ↪ List Bool}
    {fO : β → List ℕ} (hO : ComputableInPolyTime fO encIn (encList encUnary)) :
    ComputableInPolyTime (fun b => trueTriples (fO b)) encIn (encList encThreeDMTriple) := by
  polytime [trueTriples]

@[fun_prop]
private theorem computableInPolyTime_falseTriples {β : Type} {encIn : β ↪ List Bool}
    {fm : β → ℕ} {fO : β → List ℕ}
    (hm : ComputableInPolyTime fm encIn encUnary)
    (hO : ComputableInPolyTime fO encIn (encList encUnary)) :
    ComputableInPolyTime (fun b => falseTriples (fm b) (fO b)) encIn
      (encList encThreeDMTriple) := by
  polytime [falseTriples]

@[fun_prop]
private theorem computableInPolyTime_varGadget {β : Type} {encIn : β ↪ List Bool}
    {fφ : β → CNF ℕ} {fv : β → ℕ}
    (hφ : ComputableInPolyTime fφ encIn encCNF) (hv : ComputableInPolyTime fv encIn encNat) :
    ComputableInPolyTime (fun b => varGadget (fφ b) (fv b)) encIn (encList encThreeDMTriple) := by
  polytime [varGadget]

/-- The reduction from `PositiveOneInExactThreeSATThree` to `ThreeDM` is computable in
polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_reduce : ComputableInPolyTime reduce encCNF encThreeDM := by
  polytime [reduce]

/-! ### Structural properties of the reduction -/

private theorem mem_varOccs {φ : CNF ℕ} {v o : ℕ} :
    o ∈ varOccs φ v ↔ o < 3 * φ.length ∧ occVar φ o = v := by
  simp [varOccs]

private theorem nodup_varOccs (φ : CNF ℕ) (v : ℕ) : (varOccs φ v).Nodup :=
  List.nodup_range.filter _

private theorem occVar_eq {φ : CNF ℕ}
    (hcl : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup)
    {o i p : ℕ} (hi : i < φ.length) (hp : p < 3) (ho : o = 3 * i + p) :
    occVar φ o = (φ[i][p]'(by rw [(hcl _ (List.getElem_mem hi)).1]; exact hp)).1 := by
  subst ho
  simp only [occVar, show (3 * i + p) / 3 = i by omega, show (3 * i + p) % 3 = p by omega,
    List.getD_eq_getElem φ [] hi,
    List.getD_eq_getElem φ[i] (0, false) (by rw [(hcl _ (List.getElem_mem hi)).1]; exact hp)]

private theorem mem_distinctVars_of_occVar {φ : CNF ℕ}
    (hcl : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup) {o : ℕ} (ho : o < 3 * φ.length) :
    occVar φ o ∈ φ.distinctVars := by
  have hi : o / 3 < φ.length := by omega
  have hlen : φ[o / 3].length = 3 := (hcl _ (List.getElem_mem hi)).1
  rw [occVar_eq hcl hi (p := o % 3) (by omega) (by omega), CNF.mem_distinctVars]
  exact CNF.mem_vars.mpr ⟨_, List.getElem_mem hi, _, List.getElem_mem (by omega)⟩

private theorem one_le_length_varOccs {φ : CNF ℕ}
    (hcl : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup) {v : ℕ} (hv : v ∈ φ.distinctVars) :
    1 ≤ (varOccs φ v).length := by
  obtain ⟨c, hc, b, hlb⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨p, hp, hlp⟩ := List.getElem_of_mem hlb
  have h3 : φ[i].length = 3 := (hcl _ (List.getElem_mem hi)).1
  exact List.length_pos_of_mem <| (mem_varOccs (o := 3 * i + p)).mpr
    ⟨by omega, by rw [occVar_eq hcl hi (by omega) rfl, hlp]⟩

private theorem perm_flatten_varOccs {φ : CNF ℕ}
    (hcl : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup) :
    ((φ.distinctVars.map (varOccs φ)).flatten).Perm (List.range (3 * φ.length)) := by
  have hnd : ((φ.distinctVars.map (varOccs φ)).flatten).Nodup :=
    List.nodup_flatten.mpr ⟨by simp [nodup_varOccs],
      List.pairwise_map.mpr ((CNF.nodup_distinctVars φ).imp_of_mem fun _ _ hvw =>
        List.disjoint_left.mpr fun _ hvo hwo =>
          hvw ((mem_varOccs.mp hvo).2.symm.trans (mem_varOccs.mp hwo).2))⟩
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun o => ?_
  simp only [List.mem_flatten, List.mem_map, List.mem_range]
  exact ⟨fun ⟨_, ⟨_, _, rfl⟩, ho⟩ => (mem_varOccs.mp ho).1,
    fun ho => ⟨varOccs φ (occVar φ o), ⟨_, mem_distinctVars_of_occVar hcl ho, rfl⟩,
      mem_varOccs.mpr ⟨ho, rfl⟩⟩⟩

private theorem mem_trueTriples {O : List ℕ} {t : ThreeDMTriple} :
    t ∈ trueTriples O ↔ ∃ o ∈ O, t = ⟨o, o, o / 3⟩ := by
  simp only [trueTriples, List.mem_map, eq_comm]

private theorem mem_falseTriples {m : ℕ} {O : List ℕ} {t : ThreeDMTriple} :
    t ∈ falseTriples m O ↔
      ∃ j < O.length, ∃ g < 2 * m,
        t = ⟨O.getD j 0, O.getD ((j + 1) % O.length) 0, m + g⟩ := by
  simp only [falseTriples, List.mem_flatMap, List.mem_map, List.mem_range, eq_comm]

private theorem reduce_of_syntaxCheck {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) :
    reduce φ = ⟨3 * φ.length, φ.distinctVars.flatMap (varGadget φ)⟩ := by
  simp [reduce, hs]

private theorem lt_size_of_mem_reduce {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    {t : ThreeDMTriple} (ht : t ∈ (reduce φ).triples) :
    t.w < 3 * φ.length ∧ t.x < 3 * φ.length ∧ t.y < 3 * φ.length := by
  obtain ⟨hcl, -, -⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  obtain ⟨v, hv, htv⟩ := List.mem_flatMap.mp (by rwa [reduce_of_syntaxCheck hs] at ht)
  have hd : 1 ≤ (varOccs φ v).length := one_le_length_varOccs hcl hv
  rcases List.mem_append.mp htv with htr | hfl
  · obtain ⟨o, ho, rfl⟩ := mem_trueTriples.mp htr
    have := (mem_varOccs.mp ho).1
    exact ⟨this, this, by dsimp only; omega⟩
  · obtain ⟨j, hj, g, hg, rfl⟩ := mem_falseTriples.mp hfl
    have hnext := Nat.mod_lt (j + 1) (by omega : 0 < (varOccs φ v).length)
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hnext]
    exact ⟨(mem_varOccs.mp (List.getElem_mem hj)).1,
      (mem_varOccs.mp (List.getElem_mem hnext)).1, by dsimp only; omega⟩

/-! ### Correctness of the reduction -/

private theorem mem_varGadget_of_w_mem {φ : CNF ℕ} {t : ThreeDMTriple} {v : ℕ}
    (ht : t ∈ φ.distinctVars.flatMap (varGadget φ)) (htO : t.w ∈ varOccs φ v) :
    t ∈ varGadget φ v := by
  obtain ⟨w, _, htw⟩ := List.mem_flatMap.mp ht
  have htw1 : t.w ∈ varOccs φ w := (List.mem_append.mp htw).elim
    (fun htr => let ⟨_, ho, h⟩ := mem_trueTriples.mp htr; h ▸ ho)
    (fun hfl => let ⟨k, hk, _, _, h⟩ := mem_falseTriples.mp hfl
      h ▸ (List.getD_eq_getElem _ _ hk).symm ▸ List.getElem_mem hk)
  exact ((mem_varOccs.mp htw1).2.symm.trans (mem_varOccs.mp htO).2) ▸ htw

private theorem mem_trueTriples_of_y_lt {φ : CNF ℕ} {v : ℕ} {t : ThreeDMTriple}
    (htg : t ∈ varGadget φ v) (hlt : t.y < φ.length) : t ∈ trueTriples (varOccs φ v) := by
  rcases List.mem_append.mp htg with htr | hfl
  · exact htr
  · obtain ⟨_, _, _, _, rfl⟩ := mem_falseTriples.mp hfl
    dsimp only at hlt
    omega

private theorem subset_varGadget_of_isThreeDM {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    {M : List ThreeDMTriple} (hM : IsThreeDM (reduce φ) M) {t : ThreeDMTriple} (ht : t ∈ M) :
    t ∈ φ.distinctVars.flatMap (varGadget φ) := by
  simpa only [reduce_of_syntaxCheck hs] using hM.subset_triples t ht

private theorem exists_occ_of_mem_clause_vars {φ : CNF ℕ}
    (hcl : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup)
    {i v : ℕ} (hi : i < φ.length) (hv : v ∈ φ[i].map Prod.fst) :
    ∃ p, ∃ hp : p < 3, 3 * i + p < 3 * φ.length ∧ occVar φ (3 * i + p) = v ∧
      (φ[i][p]'(by rw [(hcl _ (List.getElem_mem hi)).1]; exact hp)).1 = v := by
  have hcl3 : φ[i].length = 3 := (hcl _ (List.getElem_mem hi)).1
  obtain ⟨_, hl, rfl⟩ := List.mem_map.mp hv
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hl
  exact ⟨p, by omega, by omega, occVar_eq hcl hi (by omega) rfl, rfl⟩

/-- In any 3-dimensional matching of `reduce φ`, the occurrences of a variable `v` are either all
matched by TRUE triples (`t.y < φ.length`) or all matched by FALSE triples (`φ.length ≤ t.y`). -/
private theorem all_false_of_exists_false {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    {M : List ThreeDMTriple} (hM : IsThreeDM (reduce φ) M)
    {v : ℕ} {t : ThreeDMTriple} (htM : t ∈ M) (htv : t.w ∈ varOccs φ v) (hty : φ.length ≤ t.y)
    {t' : ThreeDMTriple} (ht'M : t' ∈ M) (ht'v : t'.w ∈ varOccs φ v) :
    φ.length ≤ t'.y := by
  set O := varOccs φ v
  obtain ⟨j, hj, hOj⟩ := List.getElem_of_mem htv
  obtain ⟨j', hj', hOj'⟩ := List.getElem_of_mem ht'v
  have hsz : (reduce φ).size = 3 * φ.length := by rw [reduce_of_syntaxCheck hs]
  have hgw {u : ThreeDMTriple} (huM : u ∈ M) (huw : u.w ∈ O) :=
    mem_varGadget_of_w_mem (subset_varGadget_of_isThreeDM hs hM huM) huw
  have hiter (r : ℕ) : ∀ s ∈ M, s.w = O[(j + r) % O.length]'(Nat.mod_lt _ (by omega)) →
      φ.length ≤ s.y := by
    induction r with
    | zero =>
      intro s hsM hsw
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hj] at hsw
      exact List.inj_on_of_nodup_map (hM.perm_w.nodup_iff.mpr List.nodup_range)
        htM hsM (hOj.symm.trans hsw.symm) ▸ hty
    | succ r ih =>
      intro s' hs'M hs'w
      have hkr : (j + r) % O.length < O.length := Nat.mod_lt _ (by omega)
      obtain ⟨s, hsM, hsw⟩ := List.mem_map.mp (hM.perm_w.symm.subset
        (List.mem_range.mpr (hsz ▸ (mem_varOccs.mp (List.getElem_mem hkr)).1)))
      have hsy := ih s hsM hsw
      obtain ⟨j₀, hj₀, g, _, rfl⟩ := mem_falseTriples.mp <|
        (List.mem_append.mp (hgw hsM (hsw ▸ List.getElem_mem hkr))).resolve_left fun htr => by
          obtain ⟨o, ho, rfl⟩ := mem_trueTriples.mp htr
          have := (mem_varOccs.mp ho).1
          dsimp only at hsy
          omega
      have hj₀j : j₀ = (j + r) % O.length := (nodup_varOccs φ v).getElem_inj_iff.mp <|
        (List.getD_eq_getElem O 0 hj₀).symm.trans hsw
      by_contra hlt
      obtain ⟨o', _, rfl⟩ := mem_trueTriples.mp <| mem_trueTriples_of_y_lt
        (hgw hs'M (hs'w ▸ List.getElem_mem (Nat.mod_lt _ (by omega)))) (by omega)
      have hx : O.getD ((j₀ + 1) % O.length) 0 = o' := by
        rw [hj₀j, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
          List.getD_eq_getElem O 0 (Nat.mod_lt _ (by omega)), ← hs'w]
      have hy := congrArg ThreeDMTriple.y
        (List.inj_on_of_nodup_map (hM.perm_x.nodup_iff.mpr List.nodup_range) hsM hs'M hx)
      dsimp only at hy hlt
      omega
  exact hiter (O.length - j + j') t' ht'M (by
    simpa only [show (j + (O.length - j + j')) % O.length = j' by
      rw [show j + (O.length - j + j') = O.length + j' by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt hj']] using hOj'.symm)

/-- **3-dimensional matchings give exact-one assignments.** -/
private theorem oneSatisfiable_of_mem {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    (h : reduce φ ∈ ThreeDM) : φ.OneSatisfiable := by
  classical
  obtain ⟨hcl, hpos, -⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  rw [OneSAT.positiveCheck_iff] at hpos
  obtain ⟨-, M, hM⟩ := h
  set m := φ.length
  have hsz : (reduce φ).size = 3 * m := by rw [reduce_of_syntaxCheck hs]
  have htrue_y {t : ThreeDMTriple} (htM : t ∈ M) (hlt : t.y < m) : t.y = t.w / 3 :=
    let ⟨_, _, htg⟩ := List.mem_flatMap.mp (subset_varGadget_of_isThreeDM hs hM htM)
    let ⟨_, _, ht⟩ := mem_trueTriples.mp (mem_trueTriples_of_y_lt htg hlt)
    ht ▸ rfl
  let σ : ℕ → Bool := fun v => decide (∃ t ∈ M, t.y < m ∧ occVar φ t.w = v)
  refine ⟨σ, List.all_eq_true.mpr fun c hc => ?_⟩
  simp only [Clause.evalOne, beq_iff_eq, OneSAT.countP_eval_eq (hpos c hc)]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hcl3 : φ[i].length = 3 := (hcl _ hc).1
  obtain ⟨t₀, ht₀M, ht₀3⟩ :=
    List.mem_map.mp (hM.perm_y.symm.subset (List.mem_range.mpr (by omega : i < (reduce φ).size)))
  have ht₀_div : t₀.w / 3 = i := (htrue_y ht₀M (by omega)).symm.trans ht₀3
  have hv₀_mem : occVar φ t₀.w ∈ φ[i].map Prod.fst :=
    occVar_eq hcl hi (o := t₀.w) (p := t₀.w % 3) (by omega) (by omega) ▸
      List.mem_map.mpr ⟨φ[i][t₀.w % 3]'(by omega), List.getElem_mem (by omega), rfl⟩
  refine List.countP_eq_one_of_unique (hcl _ hc).2 hv₀_mem
    (decide_eq_true ⟨t₀, ht₀M, by omega, rfl⟩) fun v hv hσv => ?_
  obtain ⟨t', ht'M, ht'lt, ht'var⟩ := of_decide_eq_true hσv
  obtain ⟨p', hp', ho_lt, ho_var, -⟩ := exists_occ_of_mem_clause_vars hcl hi hv
  obtain ⟨t_o, ht_oM, ht_ow⟩ :=
    List.mem_map.mp (hM.perm_w.symm.subset (List.mem_range.mpr (hsz ▸ ho_lt)))
  have ht_o_lt : t_o.y < m := by_contra fun hge =>
    absurd (all_false_of_exists_false hs hM ht_oM (ht_ow ▸ mem_varOccs.mpr ⟨ho_lt, ho_var⟩)
      (by omega) ht'M (mem_varOccs.mpr ⟨hsz ▸ (hM.lt_size ht'M).1, ht'var⟩)) (by omega)
  have ht_o3 : t_o.y = i :=
    (htrue_y ht_oM ht_o_lt).trans (ht_ow ▸ (show (3 * i + p') / 3 = i by omega))
  rw [← ho_var, ← ht_ow, List.inj_on_of_nodup_map (hM.perm_y.nodup_iff.mpr List.nodup_range)
    ht_oM ht₀M (ht_o3.trans ht₀3.symm)]

private theorem perm_cycle_succ (O : List ℕ) :
    ((List.range O.length).map fun j => O.getD ((j + 1) % O.length) 0).Perm O := by
  cases O with
  | nil => simp
  | cons a t =>
    rw [List.length_cons, List.range_succ, List.map_append, List.map_singleton,
      Nat.mod_self, List.getD_cons_zero,
      show (List.range t.length).map (fun j => (a :: t).getD ((j + 1) % (t.length + 1)) 0) = t from
        List.ext_getElem (by simp) fun j hj _ => by
          simp only [List.length_map, List.length_range] at hj
          rw [List.getElem_map, List.getElem_range, Nat.mod_eq_of_lt (by omega),
            List.getD_eq_getElem (a :: t) 0 (by simp; omega), List.getElem_cons_succ]]
    simpa only [List.singleton_append] using List.perm_append_comm (l₁ := t) (l₂ := [a])

/-- Under an assignment `σ` satisfying exactly one variable per clause of a distinct-variable
exact-`3`-CNF `φ`, dividing true occurrence indices by `3` permutes `List.range φ.length`. -/
private theorem trueOccs_map_div_three_perm {φ : CNF ℕ} (σ : ℕ → Bool)
    (hcl : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup)
    (hone : ∀ i (hi : i < φ.length), (φ[i].map Prod.fst).countP σ = 1) :
    (((List.range (3 * φ.length)).filter fun o => σ (occVar φ o)).map (· / 3)).Perm
      (List.range φ.length) := by
  refine perm_range_iff_count.mpr ⟨fun x hx => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp (List.mem_filter.mp ho).1
    omega, fun i hi => ?_⟩
  have hcl3 : φ[i].length = 3 := (hcl _ (List.getElem_mem hi)).1
  obtain ⟨v, ⟨hv, hσv⟩, huniq⟩ := List.existsUnique_mem_of_countP_eq_one (hone i hi)
  obtain ⟨p, hp, ho₀_lt, ho₀_var, hvp⟩ := exists_occ_of_mem_clause_vars hcl hi hv
  rw [List.count_eq_countP, List.countP_map]
  refine List.countP_eq_one_of_unique (List.nodup_range.filter _)
    (List.mem_filter.mpr ⟨List.mem_range.mpr ho₀_lt, ho₀_var.symm ▸ hσv⟩)
    (by simp [show (3 * i + p) / 3 = i by omega]) fun o ho hdiv => ?_
  have ho_lt := List.mem_range.mp (List.mem_filter.mp ho).1
  simp only [Function.comp_def, beq_iff_eq] at hdiv
  have heq := occVar_eq hcl hi (by omega : o % 3 < 3) (by omega : o = 3 * i + o % 3)
  have hveq := huniq _ ⟨heq ▸ List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩,
    (List.mem_filter.mp ho).2⟩
  have hmod_eq : o % 3 = p := ((hcl _ (List.getElem_mem hi)).2.getElem_inj_iff
    (hi := by simp [hcl3]; omega) (hj := by simp [hcl3]; omega)).mp <| by
      simpa only [List.getElem_map] using heq.symm.trans (hveq.trans hvp.symm)
  omega

private def varMatch (φ : CNF ℕ) (σ : ℕ → Bool) (F_occ : List ℕ) (v : ℕ) : List ThreeDMTriple :=
  let O := varOccs φ v
  if σ v then trueTriples O
  else (List.range O.length).map fun j =>
    ⟨O.getD j 0, O.getD ((j + 1) % O.length) 0, φ.length + F_occ.idxOf (O.getD j 0)⟩

private theorem varMatch_subset_varGadget {φ : CNF ℕ} {σ : ℕ → Bool}
    (hF_len : ((List.range (3 * φ.length)).filter fun o => !σ (occVar φ o)).length =
      2 * φ.length)
    {v : ℕ} {t : ThreeDMTriple}
    (ht : t ∈ varMatch φ σ ((List.range (3 * φ.length)).filter fun o => !σ (occVar φ o)) v) :
    t ∈ varGadget φ v := by
  dsimp only [varMatch] at ht
  split_ifs at ht with hσv
  · exact List.mem_append_left _ ht
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    have hj_lt := List.mem_range.mp hj
    have hOj := mem_varOccs.mp ((List.getD_eq_getElem _ 0 hj_lt).symm ▸ List.getElem_mem hj_lt)
    exact List.mem_append_right _ <| mem_falseTriples.mpr ⟨j, hj_lt, _, hF_len ▸
      List.idxOf_lt_length_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hOj.1, by
        simp only [hOj.2, Bool.not_eq_true', Bool.eq_false_iff.mpr hσv]⟩), rfl⟩

private theorem varMatch_map_y_eq (φ : CNF ℕ) (σ : ℕ → Bool) (F_occ : List ℕ) (v : ℕ) :
    (varMatch φ σ F_occ v).map ThreeDMTriple.y =
      (varOccs φ v).map fun o => if σ (occVar φ o) then o / 3 else φ.length + F_occ.idxOf o := by
  dsimp only [varMatch]
  split_ifs with hσv
  · simp only [trueTriples, List.map_map, Function.comp_def]
    exact List.map_congr_left fun o ho => by simp [(mem_varOccs.mp ho).2, hσv]
  · simp only [List.map_map, Function.comp_def]
    conv_rhs => rw [← List.map_getD_range (varOccs φ v) 0, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hmem := mem_varOccs.mp ((List.getD_eq_getElem _ 0 (List.mem_range.mp hj)).symm ▸
      List.getElem_mem (List.mem_range.mp hj))
    simp only [Function.comp_def, hmem.2, Bool.eq_false_iff.mpr hσv, Bool.false_eq_true, ↓reduceIte]

private theorem varMatch_map_w_eq (φ : CNF ℕ) (σ : ℕ → Bool) (F_occ : List ℕ) (v : ℕ) :
    (varMatch φ σ F_occ v).map ThreeDMTriple.w = varOccs φ v := by
  dsimp only [varMatch]
  split_ifs
  · simp [trueTriples, List.map_map, Function.comp_def]
  · simp only [List.map_map, Function.comp_def, List.map_getD_range]

private theorem varMatch_map_x_perm (φ : CNF ℕ) (σ : ℕ → Bool) (F_occ : List ℕ) (v : ℕ) :
    ((varMatch φ σ F_occ v).map ThreeDMTriple.x).Perm (varOccs φ v) := by
  dsimp only [varMatch]
  split_ifs
  · simp [trueTriples, List.map_map, Function.comp_def]
  · simpa only [List.map_map, Function.comp_def] using perm_cycle_succ (varOccs φ v)

/-- **Exact-one assignments give 3-dimensional matchings.** -/
private theorem mem_of_oneSatisfiable {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) (h : φ.OneSatisfiable) :
    reduce φ ∈ ThreeDM := by
  obtain ⟨hcl, hpos, -⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  rw [OneSAT.positiveCheck_iff] at hpos
  obtain ⟨σ, hσ⟩ := h
  set m := φ.length
  let T_occ := (List.range (3 * m)).filter fun o => σ (occVar φ o)
  let F_occ := (List.range (3 * m)).filter fun o => !σ (occVar φ o)
  have hT_map_perm : (T_occ.map (· / 3)).Perm (List.range m) :=
    trueOccs_map_div_three_perm σ hcl fun i hi => by
      simpa [Clause.evalOne, OneSAT.countP_eval_eq (hpos _ (List.getElem_mem hi))] using
        List.all_eq_true.mp hσ _ (List.getElem_mem hi)
  have hF_len : F_occ.length = 2 * m := by
    have h1 := (List.filter_append_perm (fun o => σ (occVar φ o)) (List.range (3 * m))).length_eq
    have h2 := hT_map_perm.length_eq
    simp only [List.length_append, List.length_map, List.length_range] at h1 h2
    change T_occ.length + F_occ.length = 3 * m at h1
    omega
  have hF_nd : F_occ.Nodup := List.nodup_range.filter _
  have hF_map_eq : (F_occ.map fun o => m + F_occ.idxOf o) = (List.range (2 * m)).map (m + ·) :=
    List.ext_getElem (by simp [hF_len]) fun j hj _ => by simp [hF_nd.idxOf_getElem]
  let M := φ.distinctVars.flatMap (varMatch φ σ F_occ)
  refine ⟨fun t ht => by simpa only [reduce_of_syntaxCheck hs] using lt_size_of_mem_reduce hs ht,
    M, ?_⟩
  rw [reduce_of_syntaxCheck hs]
  refine ⟨fun t ht =>
      let ⟨v, hv, htv⟩ := List.mem_flatMap.mp ht
      List.mem_flatMap.mpr ⟨v, hv, varMatch_subset_varGadget hF_len htv⟩,
    ?_, ?_, ?_⟩
  · rw [List.map_flatMap, List.flatMap_congr fun v _ => varMatch_map_w_eq φ σ F_occ v]
    simpa only [List.flatten_eq_flatMap, List.flatMap_map, id_eq] using perm_flatten_varOccs hcl
  · rw [List.map_flatMap]
    refine (List.Perm.flatMap_left φ.distinctVars fun v _ =>
      varMatch_map_x_perm φ σ F_occ v).trans ?_
    simpa only [List.flatten_eq_flatMap, List.flatMap_map, id_eq] using perm_flatten_varOccs hcl
  · let yOf : ℕ → ℕ := fun o => if σ (occVar φ o) then o / 3 else m + F_occ.idxOf o
    rw [List.map_flatMap, List.flatMap_congr fun v _ => varMatch_map_y_eq φ σ F_occ v,
      show (φ.distinctVars.flatMap fun v => (varOccs φ v).map yOf) =
          ((φ.distinctVars.map (varOccs φ)).flatten).map yOf by
        simp only [List.flatten_eq_flatMap, List.flatMap_map, List.map_flatMap, id_eq]]
    refine (((perm_flatten_varOccs hcl).map yOf).trans
      ((List.filter_append_perm (fun o => σ (occVar φ o))
        (List.range (3 * m))).symm.map yOf)).trans ?_
    rw [List.map_append,
      List.map_congr_left (l := T_occ) (g := (· / 3)) fun o ho => by
        simp [yOf, (List.mem_filter.mp ho).2],
      List.map_congr_left (l := F_occ) (g := fun o => m + F_occ.idxOf o) fun o ho => by
        simp [yOf, (by simpa using (List.mem_filter.mp ho).2 : σ (occVar φ o) = false)],
      hF_map_eq, show 3 * m = m + 2 * m by omega, List.range_add]
    exact hT_map_perm.append (List.Perm.refl _)

private theorem noInstance_notMem : noInstance ∉ ThreeDM := fun ⟨_, _, hM⟩ =>
  let ⟨t, ht⟩ := List.exists_mem_of_length_pos (hM.length_eq.symm ▸ Nat.zero_lt_one)
  List.not_mem_nil (hM.subset_triples t ht)

/-- **Correctness of the reduction from `PositiveOneInExactThreeSATThree` to `ThreeDM`.** -/
theorem reduce_mem_iff (φ : CNF ℕ) :
    reduce φ ∈ ThreeDM ↔ φ ∈ PositiveOneInExactThreeSATThree := by
  rw [PositiveOneInExactThreeSATThree.mem_iff_syntaxCheck]
  by_cases hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true
  · exact ⟨fun h => ⟨hs, oneSatisfiable_of_mem hs h⟩, fun h => mem_of_oneSatisfiable hs h.2⟩
  · simpa [reduce, hs] using noInstance_notMem

end ThreeDM

/-- `ThreeDM` belongs to NP under unary encoding. -/
theorem ThreeDM_mem_NP : ThreeDM ∈ NP encThreeDM := by
  classical
  convert mem_NP_of_subsetWitness (enc := encThreeDM) (encγ := encThreeDMTriple)
    (vs := ThreeDMInstance.triples) (check := ThreeDM.check)
    (P := fun inst S => (∀ t ∈ inst.triples, t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) ∧
      (∀ u < inst.size, (S.filter fun t => t.w = u).card = 1) ∧
      (∀ u < inst.size, (S.filter fun t => t.x = u).card = 1) ∧
      (∀ u < inst.size, (S.filter fun t => t.y = u).card = 1))
    (encThreeDM_triples_polyTime id') ThreeDM.computableInPolyTime_check
    (fun inst l hl _ => ThreeDM.check_iff inst l hl) using 1
  ext inst
  simp only [ThreeDM, Set.mem_ofPred_eq]
  have perm_of {S : Finset ThreeDMTriple} {f : ThreeDMTriple → ℕ}
      (hb : ∀ t ∈ S, f t < inst.size) (hc : ∀ u < inst.size, (S.filter fun t => f t = u).card = 1) :
      (S.toList.map f).Perm (List.range inst.size) :=
    perm_range_iff_count.mpr ⟨fun _ hx =>
        (List.mem_map.mp hx).elim fun t ⟨ht, h⟩ => h ▸ hb t (Finset.mem_toList.mp ht),
      fun u hu => by
        simpa [ThreeDM.count_map_eq_card_filter_toFinset S.nodup_toList] using hc u hu⟩
  have hc_of {M : List ThreeDMTriple} (hnd : M.Nodup) {f : ThreeDMTriple → ℕ}
      (hp : (M.map f).Perm (List.range inst.size)) u (hu : u < inst.size) :=
    (ThreeDM.count_map_eq_card_filter_toFinset hnd f u).symm.trans
      ((perm_range_iff_count.mp hp).2 u hu)
  exact ⟨fun ⟨hbounds, M, hM⟩ =>
      ⟨M.toFinset, fun t ht => hM.subset_triples t (List.mem_toFinset.mp ht), hbounds,
        hc_of hM.nodup hM.perm_w, hc_of hM.nodup hM.perm_x, hc_of hM.nodup hM.perm_y⟩,
    fun ⟨S, hS, hbounds, hc1, hc2, hc3⟩ =>
      ⟨hbounds, S.toList, fun t ht => hS t (Finset.mem_toList.mp ht),
        perm_of (fun t ht => (hbounds t (hS t ht)).1) hc1,
        perm_of (fun t ht => (hbounds t (hS t ht)).2.1) hc2,
        perm_of (fun t ht => (hbounds t (hS t ht)).2.2) hc3⟩⟩

/-- `PositiveOneInExactThreeSATThree` reduces to `ThreeDM` in polynomial time. -/
theorem polyTimeReducible_PositiveOneInExactThreeSATThree_ThreeDM :
    PolyTimeReducible encCNF encThreeDM PositiveOneInExactThreeSATThree ThreeDM :=
  ⟨ThreeDM.reduce, ThreeDM.computableInPolyTime_reduce,
    fun φ => (ThreeDM.reduce_mem_iff φ).symm⟩

/-- `ThreeDM` is NP-hard under unary encoding. -/
theorem ThreeDM_npHard : NPHard encThreeDM ThreeDM :=
  PositiveOneInExactThreeSATThree_npHard.trans
    polyTimeReducible_PositiveOneInExactThreeSATThree_ThreeDM

/-- **3-Dimensional Matching is NP-complete** under unary encoding. -/
theorem ThreeDM_npComplete : NPComplete encThreeDM ThreeDM :=
  ⟨ThreeDM_mem_NP, ThreeDM_npHard⟩

end Cslib.Complexity
