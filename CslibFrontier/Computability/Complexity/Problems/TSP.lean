/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Undirected
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD
import CslibFrontier.Tactic.EncLen

/-!
# The traveling salesman problem

`TSP` is the decision version of the traveling salesman problem
[Papadimitriou, Section 9.3][Papadimitriou94]: an instance `x : TSPInstance` is a distance matrix
`x.dist`, given as a list of rows (row `i` lists the distances from city `i`), together with a
budget `x.bound`, and it belongs to `TSP` when some closed tour visiting every city exactly once
has length at most `x.bound`. The conventions are the following.

* The cities are the row indices `0, …, D.length - 1`. Rows may have any length: an entry missing
  from a ragged or short matrix reads `0` (`TSP.dist`).
* Distances need not be symmetric, and the diagonal entries are only used by the tour of a single
  city, which costs `TSP.dist D 0 0`. The matrix without rows is a yes-instance, through the empty
  tour of length `0`.
* A tour is a permutation `p` of the cities, and its length `TSP.tourLength D p` is the sum of the
  distances from each city of `p` to the next one, the last city returning to the first.
* Distances and the budget are binary (`encTSP`).

`TSP` is in `NP`. As for the Hamiltonian problems, a certificate names an ordering of the cities,
decoded by `Graph.decodeVertexList` from the list `0, …, D.length - 1` of cities; it has length
`m ^ 2` for instances of encoded length `m`. The verifier checks that the ordering lists every city
exactly once, and compares the length of its tour with the budget using the binary arithmetic of
`CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/Binary.lean`, so
distances and budgets of any size are handled without unary
expansion.

The reduction `HamCycle.toTSP` from `HamCycle` takes the distinct declared vertices of a graph as
cities, at distance `1` when they are adjacent and `2` otherwise, with the number `n` of cities as
the budget. A closed tour has `n` steps of length at least `1`, so it has length at most `n`
exactly when every step joins adjacent vertices, that is, when it is a Hamiltonian cycle. Graphs
with fewer than three vertices have no Hamiltonian cycle and are mapped to a fixed no-instance.

## Main definitions

* `Cslib.Complexity.TSPInstance`, `Cslib.Complexity.encTSP`: traveling salesman instances and their
  binary encoding.
* `Cslib.Complexity.TSP.dist`, `Cslib.Complexity.TSP.tourLength`, `Cslib.Complexity.TSP`.
* `Cslib.Complexity.TSP.verifier`.
* `Cslib.Complexity.HamCycle.toTSP`.

## Main results

* `Cslib.Complexity.TSP.tourLength_eq_sum`: the tour length as a sum over the positions of the
  tour.
* `Cslib.Complexity.TSP.computableInPolyTime_tourLength`: tour lengths are polynomial-time.
* `Cslib.Complexity.TSP.isVerifier`, `Cslib.Complexity.TSP.mem_NP`: `TSP ∈ NP encTSP`.
* `Cslib.Complexity.HamCycle.toTSP_mem_iff`: `toTSP G ∈ TSP ↔ G ∈ HamCycle`.
* `Cslib.Complexity.HamCycle.computableInPolyTime_toTSP`: the reduction is polynomial-time.
* `Cslib.Complexity.polyTimeReducible_HamCycle_TSP`, `Cslib.Complexity.TSP_npHard`: `HamCycle`
  reduces to `TSP` in polynomial time, so `TSP` is `NP`-hard.
* `Cslib.Complexity.TSP_npComplete`: `TSP` is `NP`-complete.

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability*][GareyJohnson1979]
* [C. H. Papadimitriou, *Computational Complexity*][Papadimitriou94]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

/-- An instance of the traveling salesman problem: a distance matrix `dist` given by its rows and
a closed-tour budget `bound`. -/
structure TSPInstance where
  /-- The distance matrix, where row `i` entry `j` gives the distance from city `i` to city `j`. -/
  dist : List (List ℕ)
  /-- The maximum allowed total tour length. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Instances of the traveling salesman problem, encoded as framed lists of binary distances and a
binary budget. -/
enc_structure encTSP : TSPInstance where
  dist : (encList (encList encNat)), bound : encNat

namespace TSP

/-- The distance from city `i` to city `j` in the matrix `D`: entry `j` of row `i`. Entries missing
from a ragged or short matrix read `0`. -/
@[expose] def dist (D : List (List ℕ)) (i j : ℕ) : ℕ := (D.getD i []).getD j 0

/-- The length of the closed tour visiting the cities of `p` in order: the sum of the distances
from each city of `p` to the next one, the last city returning to the first. A tour of one city
`c` has length `dist D c c`, and the empty tour has length `0`. -/
@[expose] def tourLength (D : List (List ℕ)) (p : List ℕ) : ℕ :=
  (List.zipWith (dist D) p (p.rotate 1)).sum

end TSP

/-- The traveling salesman problem: the instances `x : TSPInstance` such that some closed tour
visiting each city `0, …, x.dist.length - 1` exactly once has length at most `x.bound`
[Papadimitriou, Section 9.3][Papadimitriou94]. -/
@[expose] def TSP : Set TSPInstance :=
  {x | ∃ p : List ℕ, p.Perm (List.range x.dist.length) ∧ TSP.tourLength x.dist p ≤ x.bound}

namespace TSP

/-- The tour length as a sum over the positions of the tour: with `q = p ++ p.take 1`, the tour
with its first city repeated at the end, position `k` pays the distance from entry `k` of `q` to
entry `k + 1`. -/
theorem tourLength_eq_sum (D : List (List ℕ)) (p : List ℕ) :
    tourLength D p = ((List.range p.length).map fun k =>
      dist D ((p ++ p.take 1).getD k 0) ((p ++ p.take 1).getD (k + 1) 0)).sum := by
  refine congrArg List.sum (List.ext_getElem (by simp) fun k hk hk' => ?_)
  simp only [List.length_zipWith, List.length_rotate, Nat.min_self] at hk
  rw [List.getElem_zipWith, List.getElem_rotate, List.getElem_map, List.getElem_range,
    List.getD_append _ _ _ _ hk, List.getD_eq_getElem _ _ hk]
  congr 1
  by_cases h : k + 1 < p.length
  · simp only [List.getD_append _ _ _ _ h, List.getD_eq_getElem _ _ h, Nat.mod_eq_of_lt h]
  · have hk1 : k + 1 = p.length := by omega
    cases p with
    | nil => simp at hk
    | cons a l => simp [hk1]

/-! ### Membership in `NP` -/

private theorem listGetD_binary {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {l : γ → List α} {i : γ → ℕ} (d : α)
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => (l x).getD (i x) d) encIn encA := by
  have heq : (fun x => (l x).getD (i x) d) = fun x => (l x).getD (min (l x).length (i x)) d :=
    funext fun x => by rcases le_total (l x).length (i x) with h | h <;> simp [h]
  exact heq ▸ listGetDWithInput hl (binary_min_unary' ((length_list encA).comp hl) hi) d

/-- The length of a tour is polynomial-time in the distance matrix and the tour, both with binary
entries: it is a binary sum over the positions of the tour, and a city beyond the matrix is looked
up at an index capped by the number of rows. -/
@[fun_prop]
theorem computableInPolyTime_tourLength :
    ComputableInPolyTime (fun x : List (List ℕ) × List ℕ => tourLength x.1 x.2)
      (encPair (encList (encList encNat)) (encList encNat)) encNat := by
  have heq : (fun x : List (List ℕ) × List ℕ => tourLength x.1 x.2) = fun x =>
      ((List.range x.2.length).map fun k =>
        dist x.1 ((x.2 ++ [x.2.headD 0]).getD k 0)
          ((x.2 ++ [x.2.headD 0]).getD (k + 1) 0)).sum := by
    funext ⟨D, p⟩
    cases p <;> rw [tourLength_eq_sum] <;> rfl
  rw [heq]
  have hsum : ComputableInPolyTime List.sum (encList encNat) encNat := by fun_prop
  refine hsum.comp (mapWithInput (range.comp ((length_list encNat).comp (snd _ _))) ?_)
  have hq : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.2 ++ [q.1.2.headD 0])
      (encPair (encPair (encList (encList encNat)) (encList encNat)) encUnary)
      (encList encNat) := by fun_prop
  have hrow : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ =>
        q.1.1.getD ((q.1.2 ++ [q.1.2.headD 0]).getD q.2 0) [])
      (encPair (encPair (encList (encList encNat)) (encList encNat)) encUnary)
      (encList encNat) :=
    listGetD_binary [] (by fun_prop) ((listGetD 0).comp (hq.prod (snd _ _)))
  exact listGetD_binary 0 hrow
    ((listGetD 0).comp (hq.prod (unary_add.comp ((snd _ _).prod (const 1)))))

/-- The verifier for `TSP`: decode a list of cities from the certificate (`Graph.decodeVertexList`
applied to the cities `0, …, n - 1`) and check that it lists every city exactly once and that the
closed tour visiting the cities in this order has length at most the budget. -/
@[expose] def verifier : TSPInstance × List Bool → Bool :=
  Graph.verifyOrdering (fun x => List.range x.dist.length)
    fun x p => decide (tourLength x.dist p ≤ x.bound)

/-- `TSP.verifier` verifies `TSP` with certificates of length `n ^ 2` for instances of encoded
length `n`. -/
theorem isVerifier : IsVerifier encTSP (Polynomial.X ^ 2) verifier TSP := by
  rintro ⟨D, b⟩
  have hmem : (⟨D, b⟩ : TSPInstance) ∈ TSP ↔
      ∃ p : List ℕ, p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ List.range D.length) ∧ tourLength D p ≤ b :=
    exists_congr fun p => (and_congr_left fun _ =>
      ⟨fun h => ⟨h.nodup_iff.2 List.nodup_range, fun _ => h.mem_iff⟩,
        fun h => (List.perm_ext_iff_of_nodup h.1 List.nodup_range).2 h.2⟩).trans and_assoc
  rw [hmem]
  refine Graph.isVerifier_verifyOrdering (V := fun x : TSPInstance => List.range x.dist.length)
    (P := fun x p => tourLength x.dist p ≤ x.bound) (fun x => ?_)
    (fun _ _ => decide_eq_true_iff) ⟨D, b⟩
  rw [List.length_range, encTSP_apply]
  exact (length_le_length_encList (encList encNat) x.dist).trans (by enc_len)

/-- The `TSP` verifier is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_verifier :
    ComputableInPolyTime verifier (encPair encTSP encBits) encBool := by
  have hV : ComputableInPolyTime (fun x : TSPInstance => List.range x.dist.length) encTSP
      (encList encNat) := by
    exact (range.comp ((length_list (encList encNat)).comp
      (by fun_prop : ComputableInPolyTime TSPInstance.dist encTSP (encList (encList encNat)))))
      |>.reencodeList unary_to_binary
  have hD : ComputableInPolyTime (fun q : TSPInstance × List ℕ => q.1.dist)
      (encPair encTSP (encList encNat)) (encList (encList encNat)) := by fun_prop
  have hb : ComputableInPolyTime (fun q : TSPInstance × List ℕ => q.1.bound)
      (encPair encTSP (encList encNat)) encNat := by fun_prop
  have hlen := computableInPolyTime_tourLength.comp (hD.prod (snd _ (encList encNat)))
  exact Graph.computableInPolyTime_verifyOrdering hV (binary_le' hlen hb)

/-- `TSP` belongs to `NP`. -/
theorem mem_NP : TSP ∈ NP encTSP :=
  ⟨_, verifier, computableInPolyTime_verifier, isVerifier⟩

end TSP

namespace HamCycle

/-! ### The reduction from Hamiltonian cycles -/

/-- The reduction from `HamCycle` to `TSP` [Papadimitriou, Section 9.3][Papadimitriou94]: the
cities are the distinct declared vertices, at distance `1` when they are adjacent and `2`
otherwise, and the budget is the number `n` of cities. When `n < 3` the graph has no Hamiltonian
cycle, and the reduction returns the no-instance of one city at distance `1` from itself with
budget `0`. -/
@[expose] def toTSP (G : Graph) : TSPInstance :=
  if G.distinctVertices.length < 3 then ⟨[[1]], 0⟩
  else
    ⟨G.distinctVertices.map fun u =>
      G.distinctVertices.map fun v => if G.adjBool u v then 1 else 2,
    G.distinctVertices.length⟩

private theorem dist_map {V : List ℕ} {G : Graph} {i j : ℕ} (hi : i < V.length)
    (hj : j < V.length) :
    TSP.dist (V.map fun u => V.map fun v => if G.adjBool u v then 1 else 2) i j =
      if G.adjBool V[i] V[j] then 1 else 2 := by
  simp only [TSP.dist, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]

private theorem chain_iff {R : ℕ → ℕ → Prop} {q : List ℕ} :
    (q : Cycle ℕ).Chain R ↔
      ∀ k < q.length, R ((q ++ q.take 1).getD k 0) ((q ++ q.take 1).getD (k + 1) 0) := by
  rw [Cycle.chain_coe_iff_isChain_append_take_one, List.isChain_iff_getElem]
  by_cases hq : q = []
  · simp [hq]
  · have hlen : (q ++ q.take 1).length = q.length + 1 := by
      have := List.length_pos_iff.2 hq
      enc_len [List.length_take]
    refine ⟨fun h k hk => ?_, fun h k hk => ?_⟩ <;> have := h k (by omega)
    · rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    · rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this

private theorem eq_one_of_sum_le {l : List ℕ} (h1 : ∀ a ∈ l, 1 ≤ a) (h : l.sum ≤ l.length) :
    ∀ a ∈ l, a = 1 := by
  rintro a ha
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  have hs := List.length_le_sum_of_one_le s fun x hx => h1 x (by simp [hx])
  have ht := List.length_le_sum_of_one_le t fun x hx => h1 x (by simp [hx])
  have ha1 := h1 a (by simp)
  simp only [List.sum_append, List.sum_cons, List.length_append, List.length_cons] at h
  omega

private theorem getD_map_of_lt {l : List ℕ} {f : ℕ → ℕ} {j : ℕ} (hj : j < l.length) :
    (l.map f).getD j 0 = f (l.getD j 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

/-- **Correctness of the reduction to `TSP`.** A graph has a Hamiltonian cycle exactly when its
distance matrix has a closed tour of length at most the number of cities. -/
theorem toTSP_mem_iff (G : Graph) : toTSP G ∈ TSP ↔ G ∈ HamCycle := by
  rw [mem_HamCycle_iff]
  have hVnd := G.nodup_distinctVertices
  have hmemV : ∀ v, v ∈ G.distinctVertices ↔ v ∈ G.vertices := fun _ => Graph.mem_distinctVertices
  have hlenV (q : List ℕ) (hq : q.Nodup) (hcov : ∀ v, v ∈ q ↔ v ∈ G.vertices) :
      q.length = G.distinctVertices.length :=
    ((List.perm_ext_iff_of_nodup hq hVnd).2 fun v => (hcov v).trans (hmemV v).symm).length_eq
  unfold toTSP
  generalize G.distinctVertices = V at hVnd hmemV hlenV ⊢
  split_ifs with hn
  · refine ⟨fun ⟨p, hp, hlen⟩ => ?_, fun ⟨q, hq, hcov, h3, _⟩ =>
      absurd (hlenV q hq hcov) (by omega)⟩
    simp [List.perm_singleton.1 hp, TSP.tourLength, TSP.dist] at hlen
  · push Not at hn
    simp only [TSP, Set.mem_ofPred_eq, List.length_map]
    constructor
    · rintro ⟨p, hp, hlen⟩
      have hn0 : 0 < V.length := by omega
      have hplen : p.length = V.length := by rw [hp.length_eq, List.length_range]
      have hplt : ∀ a ∈ p, a < V.length := fun a ha => List.mem_range.1 (hp.subset ha)
      have hget (j : ℕ) : (p ++ p.take 1).getD j 0 < V.length :=
        (List.getD_mem_or (p ++ p.take 1) j 0).elim
          (fun ha => (List.mem_append.1 ha).elim (hplt _)
            fun ha => hplt _ (List.mem_of_mem_take ha))
          fun h0 => by rw [h0]; exact hn0
      -- Every step of the tour costs `1`, so it joins adjacent vertices.
      rw [TSP.tourLength_eq_sum] at hlen
      have hone : ∀ k < V.length, G.adjBool (V.getD ((p ++ p.take 1).getD k 0) 0)
          (V.getD ((p ++ p.take 1).getD (k + 1) 0) 0) = true := by
        intro k hk
        rw [List.getD_eq_getElem _ _ (hget k), List.getD_eq_getElem _ _ (hget (k + 1))]
        have h := eq_one_of_sum_le (l := (List.range p.length).map fun k =>
          TSP.dist (V.map fun u => V.map fun v => if G.adjBool u v then 1 else 2)
            ((p ++ p.take 1).getD k 0) ((p ++ p.take 1).getD (k + 1) 0)) ?_
          (by rw [List.length_map, List.length_range]; exact hlen.trans hplen.ge) _
          (List.mem_map.2 ⟨k, List.mem_range.2 (hplen ▸ hk), rfl⟩)
        · rw [dist_map (hget k) (hget (k + 1))] at h
          exact of_not_not fun hna => absurd ((ite_eq_right hna).symm.trans h) (by decide)
        · intro a ha
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
          rw [dist_map (hget j) (hget (j + 1))]
          split_ifs <;> omega
      refine ⟨p.map fun i => V.getD i 0, ?_, fun v => ?_, by rw [List.length_map, hplen]; exact hn,
        ?_⟩
      · refine (hp.nodup_iff.2 List.nodup_range).map_on fun i hi j hj hij => ?_
        rw [List.getD_eq_getElem _ _ (hplt i hi), List.getD_eq_getElem _ _ (hplt j hj)] at hij
        exact hVnd.getElem_inj_iff.1 hij
      · rw [← hmemV, List.mem_map]
        exact ⟨fun ⟨i, hi, hv⟩ =>
          hv ▸ (List.getD_eq_getElem _ _ (hplt i hi) ▸ List.getElem_mem _), fun hv =>
          ⟨V.idxOf v, hp.mem_iff.2 (List.mem_range.2 (List.idxOf_lt_length_iff.2 hv)),
            (List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hv)).trans
              (List.getElem_idxOf _)⟩⟩
      · have hp'len : (p ++ p.take 1).length = V.length + 1 := by
          enc_len [List.length_take, hplen]
        refine chain_iff.2 fun k hk => ?_
        rw [List.length_map, hplen] at hk
        rw [← List.map_take, ← List.map_append, getD_map_of_lt (by omega),
          getD_map_of_lt (by omega)]
        exact (Graph.adjBool_eq_true_iff _ _ _).1 (hone k hk)
    · rintro ⟨q, hq, hcov, h3, hch⟩
      have hqlen := hlenV q hq hcov
      have hqV : ∀ v ∈ q, v ∈ V := fun v hv => (hmemV v).2 ((hcov v).1 hv)
      refine ⟨q.map V.idxOf, ?_, ?_⟩
      · exact ((hq.map_on fun u hu _ _ h => (List.idxOf_inj (hqV u hu)).1 h).subperm fun i hi => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hi
          exact List.mem_range.2 (List.idxOf_lt_length_iff.2 (hqV v hv))).perm_of_length_le
          (by simp [hqlen])
      · rw [TSP.tourLength_eq_sum]
        refine (List.sum_le_length_nsmul _ 1 fun a ha => ?_).trans (by simp [hqlen])
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
        rw [List.mem_range, List.length_map] at hk
        have hq'len : (q ++ q.take 1).length = q.length + 1 := by
          enc_len [List.length_take]
        have hmem : ∀ j < q.length + 1, (q ++ q.take 1).getD j 0 ∈ V := fun j hj => by
          have hj' : j < (q ++ q.take 1).length := by omega
          rw [List.getD_eq_getElem _ _ hj']
          exact (List.mem_append.1 (List.getElem_mem hj')).elim (hqV _)
            fun h => hqV _ (List.mem_of_mem_take h)
        rw [← List.map_take, ← List.map_append, getD_map_of_lt (by omega),
          getD_map_of_lt (by omega)]
        have h₁ := List.idxOf_lt_length_iff.2 (hmem k (by omega))
        have h₂ := List.idxOf_lt_length_iff.2 (hmem (k + 1) (by omega))
        rw [dist_map h₁ h₂, List.getElem_idxOf, List.getElem_idxOf,
          ite_eq_left ((Graph.adjBool_eq_true_iff _ _ _).2 (chain_iff.1 hch k hk))]

/-- The reduction `toTSP` is polynomial-time: the cities are selected from the declared vertices,
and the distances and the budget are written in binary. -/
@[fun_prop]
theorem computableInPolyTime_toTSP : ComputableInPolyTime toTSP encGraph encTSP := by
  have hV := Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph
      encUnary := (length_list _).comp hV
  have hrow : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.distinctVertices.map fun v => if p.1.adjBool p.2 v then 1 else 2)
      (encPair encGraph encNat) (encList encNat) :=
    mapWithInput (hV.comp (fst _ _))
      (Graph.computableInPolyTime_adjBool.ite (const 1) (const 2))
  exact (unary_lt' hn (const 3)).ite_decide (const _)
    (encTSP_mk_polyTime (mapWithInput hV hrow) (unary_to_binary.comp hn))

end HamCycle

/-- `HamCycle` reduces to `TSP` in polynomial time via `HamCycle.toTSP`. -/
theorem polyTimeReducible_HamCycle_TSP : PolyTimeReducible encGraph encTSP HamCycle TSP :=
  ⟨HamCycle.toTSP, HamCycle.computableInPolyTime_toTSP,
    fun G => (HamCycle.toTSP_mem_iff G).symm⟩

/-- `TSP` is `NP`-hard. -/
theorem TSP_npHard : NPHard encTSP TSP :=
  HamCycle_npHard.trans polyTimeReducible_HamCycle_TSP

/-- **`TSP` is NP-complete** [Papadimitriou, Section 9.3][Papadimitriou94]. -/
theorem TSP_npComplete : NPComplete encTSP TSP :=
  ⟨TSP.mem_NP, TSP_npHard⟩

end Cslib.Complexity
