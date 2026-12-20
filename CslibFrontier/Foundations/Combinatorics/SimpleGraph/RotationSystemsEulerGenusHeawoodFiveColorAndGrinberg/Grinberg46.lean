/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.RotationSystems
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.CycleCover
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.EulerPoincare
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.GrinbergIdentity
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.HeawoodColoring
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Lemma

/-!
# E. J. Grinberg's (1968) `46`-Vertex Cubic `3`-Connected Planar Non-Hamiltonian Graph

Constructs Grinberg's `46`-vertex `3`-fold rotationally symmetric cubic planar map
(`grinberg46Graph`, `grinberg46Rot`) with `25` faces (`21` pentagons, `3` octagons, and `1`
nonagon), verifies `3`-connectivity via explicit internally vertex-disjoint Menger path triples,
and proves non-Hamiltonicity by reducing `grinberg_hamiltonian_face_identity` modulo `3`.

## Main definitions

* `Cslib.Combinatorics.PlanarAndRotationSystems.grinberg46Graph`: E. J. Grinberg's `46`-vertex
  cubic planar graph on `Fin 46`.
* `Cslib.Combinatorics.PlanarAndRotationSystems.grinberg46Rot`: explicit planar (`eulerGenus = 0`)
  rotation system on `grinberg46Graph`.

## Main results

* `PlanarAndRotationSystems.grinberg46_cubic_threeConnected_planar_not_hamiltonian`:
  certifies connectedness, `3`-connectivity, `3`-regularity, `69` edges, `eulerGenus = 0`, `25`
  faces (`21` pentagons, `3` octagons, `1` nonagon), `5`-colorability (via Heawood), and
  non-Hamiltonicity (via Grinberg modulo `3`).

## Implementation notes

The adjacency table verification is packaged in a `Prop`-valued structure `CubicTableSpec`,
eliminating deep conjunction-projection chains when constructing `grinberg46Graph` and
`grinberg46Rot`. `3`-connectivity exploits the `ℤ_3`-shift automorphism `grinbergShift` to verify
`3` internally disjoint paths from every vertex to the core `{0, 15, 30, 45}` and between all
core pairs.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PlanarAndRotationSystems

universe u

section Grinberg46

private def grinbergShift (s : Fin 3) (x : Fin 46) : Fin 46 :=
  if h : x.val < 45 then
    ⟨((x.val / 15 + s.val) % 3) * 15 + x.val % 15, by omega⟩
  else
    ⟨45, by decide⟩

private def grinbergBase15 (r : Fin 15) : List (Fin 46) :=
  match r.val with
  | 0 => [1, 3, 32]
  | 1 => [2, 9, 0]
  | 2 => [15, 20, 1]
  | 3 => [0, 10, 4]
  | 4 => [3, 6, 5]
  | 5 => [32, 4, 8]
  | 6 => [4, 11, 7]
  | 7 => [6, 12, 8]
  | 8 => [5, 7, 39]
  | 9 => [1, 23, 10]
  | 10 => [3, 9, 11]
  | 11 => [6, 10, 13]
  | 12 => [7, 13, 14]
  | 13 => [12, 11, 29]
  | _ => [43, 12, 45]

private def grinberg46Tbl (u : Fin 46) : List (Fin 46) :=
  if h : u.val < 45 then
    (grinbergBase15 ⟨u.val % 15, by omega⟩).map (grinbergShift ⟨u.val / 15, by omega⟩)
  else
    [29, 44, 14]

private def matchTripleBool {α : Type*} (l : List α) (p : α → α → α → Bool) : Bool :=
  match l with
  | [a, b, c] => p a b c
  | _ => false

private lemma exists_triple_of_match {α : Type*} {l : List α} {p : α → α → α → Bool}
    (h : matchTripleBool l p = true) :
    ∃ a b c, l = [a, b, c] ∧ p a b c = true := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp_all [matchTripleBool]

private def checkCubicTblBool {n : ℕ} (tbl : Fin n → List (Fin n)) : Bool :=
  (List.finRange n).all fun u =>
    matchTripleBool (tbl u) fun a b c =>
      decide (a ≠ b) && decide (b ≠ c) && decide (a ≠ c) &&
      decide (u ≠ a) && decide (u ≠ b) && decide (u ≠ c) &&
      (tbl a).any (fun x => decide (x = u)) &&
      (tbl b).any (fun x => decide (x = u)) &&
      (tbl c).any (fun x => decide (x = u))

/-- Structured specification of a valid cubic cyclic adjacency table on `Fin n`. -/
private structure CubicTableSpec {n : ℕ} (tbl : Fin n → List (Fin n)) : Prop where
  symm : ∀ u v : Fin n, v ∈ tbl u → u ∈ tbl v
  irrefl : ∀ u : Fin n, u ∉ tbl u
  nodup : ∀ u : Fin n, (tbl u).Nodup
  length_eq_three : ∀ u : Fin n, (tbl u).length = 3
  next_mem : ∀ u v : Fin n, v ∈ tbl u → listCyclicNext (tbl u) v ∈ tbl u
  prev_mem : ∀ u v : Fin n, v ∈ tbl u → listCyclicPrev (tbl u) v ∈ tbl u
  prev_next : ∀ u v : Fin n, v ∈ tbl u → listCyclicPrev (tbl u) (listCyclicNext (tbl u) v) = v
  next_prev : ∀ u v : Fin n, v ∈ tbl u → listCyclicNext (tbl u) (listCyclicPrev (tbl u) v) = v
  orbit_lt_three : ∀ u v w : Fin n, v ∈ tbl u → w ∈ tbl u →
    ∃ k < 3, (listCyclicNext (tbl u))^[k] v = w

private lemma cubicTbl_props {n : ℕ} (tbl : Fin n → List (Fin n))
    (hchk : checkCubicTblBool tbl = true) : CubicTableSpec tbl := by
  have hrow (u : Fin n) : ∃ a b c : Fin n,
      tbl u = [a, b, c] ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ∈ tbl a ∧ u ∈ tbl b ∧ u ∈ tbl c := by
    obtain ⟨a, b, c, htu, hu⟩ :=
      exists_triple_of_match ((List.all_eq_true.mp hchk) u (List.mem_finRange u))
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hu
    rcases hu with ⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, hac⟩, hua⟩, hub⟩, huc⟩, ⟨_, ha, rfl⟩⟩,
      ⟨_, hb, rfl⟩⟩, ⟨_, hc, rfl⟩⟩
    exact ⟨a, b, c, htu, hab, hbc, hac, hua, hub, huc, ha, hb, hc⟩
  have hcyc (u v : Fin n) (hv : v ∈ tbl u) :
      listCyclicNext (tbl u) v ∈ tbl u ∧ listCyclicPrev (tbl u) v ∈ tbl u ∧
      listCyclicPrev (tbl u) (listCyclicNext (tbl u) v) = v ∧
      listCyclicNext (tbl u) (listCyclicPrev (tbl u) v) = v ∧
      ∀ w ∈ tbl u, ∃ k < 3, (listCyclicNext (tbl u))^[k] v = w := by
    obtain ⟨a, b, c, htu, hab, hbc, hac, -⟩ := hrow u
    rw [htu] at hv ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    refine ⟨?_, ?_, ?_, ?_, fun w hw => ?_⟩ <;> try
      (rcases hv with rfl | rfl | rfl <;>
        simp [listCyclicPrev, listCyclicNext, listNextElem, hab, hbc, hac,
          hab.symm, hbc.symm, hac.symm])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have hstep : v = w ∨ listCyclicNext [a, b, c] v = w ∨
        listCyclicNext [a, b, c] (listCyclicNext [a, b, c] v) = w := by
      rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        simp [listCyclicNext, listNextElem, hab, hbc, hac, hab.symm, hbc.symm, hac.symm]
    rcases hstep with rfl | h | h
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
  refine
    { symm := fun u v hv => by
        obtain ⟨a, b, c, htu, -, -, -, -, -, -, ha, hb, hc⟩ := hrow u
        simp only [htu, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      irrefl := fun u hu => by
        obtain ⟨a, b, c, htu, -, -, -, hua, hub, huc, -⟩ := hrow u
        simp_all
      nodup := fun u => by
        obtain ⟨a, b, c, htu, hab, hbc, hac, -⟩ := hrow u
        simp [htu, hab, hbc, hac]
      length_eq_three := fun u => by
        obtain ⟨a, b, c, htu, -⟩ := hrow u
        simp [htu]
      next_mem := fun u v hv => (hcyc u v hv).1
      prev_mem := fun u v hv => (hcyc u v hv).2.1
      prev_next := fun u v hv => (hcyc u v hv).2.2.1
      next_prev := fun u v hv => (hcyc u v hv).2.2.2.1
      orbit_lt_three := fun u v w hv hw => (hcyc u v hv).2.2.2.2 w hw }

private lemma grinberg46Tbl_valid : checkCubicTblBool grinberg46Tbl = true := by decide

/-- E. J. Grinberg's (1968) `46`-vertex `3`-connected cubic planar non-Hamiltonian graph. -/
def grinberg46Graph : SimpleGraph (Fin 46) where
  Adj u v := v ∈ grinberg46Tbl u
  symm := ⟨(cubicTbl_props grinberg46Tbl grinberg46Tbl_valid).symm⟩
  loopless := ⟨(cubicTbl_props grinberg46Tbl grinberg46Tbl_valid).irrefl⟩

/-- Computable adjacency decidability for `grinberg46Graph`. -/
@[no_expose] instance instDecidableRelGrinberg46GraphAdj : DecidableRel grinberg46Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (v ∈ grinberg46Tbl u))

/-- Explicit planar (`eulerGenus = 0`) combinatorial rotation system on `grinberg46Graph` with
`25` faces (`21` pentagons, `3` octagons, and `1` nonagon). -/
def grinberg46Rot : GraphRotationSystem grinberg46Graph :=
  let hp := cubicTbl_props grinberg46Tbl grinberg46Tbl_valid
  rotOfNext (G := grinberg46Graph)
    (fun u v => listCyclicNext (grinberg46Tbl u) v)
    (fun u v => listCyclicPrev (grinberg46Tbl u) v)
    hp.next_mem hp.prev_mem hp.prev_next hp.next_prev
    (fun u v w huv huw => let ⟨k, _, hk⟩ := hp.orbit_lt_three u v w huv huw; ⟨k, hk⟩)

private def grinberg46Faces : List (List (Fin 46)) :=
  [[0, 1, 2, 15, 16, 17, 30, 31, 32],
   [0, 3, 10, 9, 1], [0, 32, 5, 4, 3], [1, 9, 23, 20, 2], [2, 20, 19, 18, 15],
   [3, 4, 6, 11, 10], [4, 5, 8, 7, 6], [5, 32, 31, 39, 8], [6, 7, 12, 13, 11],
   [7, 8, 39, 40, 41, 43, 14, 12], [9, 10, 11, 13, 29, 27, 22, 23],
   [12, 14, 45, 29, 13], [14, 43, 42, 44, 45], [15, 18, 25, 24, 16],
   [16, 24, 38, 35, 17], [17, 35, 34, 33, 30], [18, 19, 21, 26, 25],
   [19, 20, 23, 22, 21], [21, 22, 27, 28, 26], [24, 25, 26, 28, 44, 42, 37, 38],
   [27, 29, 45, 44, 28], [30, 33, 40, 39, 31], [33, 34, 36, 41, 40],
   [34, 35, 38, 37, 36], [36, 37, 42, 43, 41]]

private def grinbergDartFaceIdx (u : Fin 46) : List (Fin 25) :=
  match u.val with
  | 0 => [0, 1, 2] | 1 => [0, 3, 1] | 2 => [0, 4, 3] | 3 => [2, 1, 5] | 4 => [2, 5, 6]
  | 5 => [7, 2, 6] | 6 => [6, 5, 8] | 7 => [6, 8, 9] | 8 => [7, 6, 9] | 9 => [1, 3, 10]
  | 10 => [5, 1, 10] | 11 => [8, 5, 10] | 12 => [9, 8, 11] | 13 => [11, 8, 10]
  | 14 => [12, 9, 11] | 15 => [0, 13, 4] | 16 => [0, 14, 13] | 17 => [0, 15, 14]
  | 18 => [4, 13, 16] | 19 => [4, 16, 17] | 20 => [3, 4, 17] | 21 => [17, 16, 18]
  | 22 => [17, 18, 10] | 23 => [3, 17, 10] | 24 => [13, 14, 19] | 25 => [16, 13, 19]
  | 26 => [18, 16, 19] | 27 => [10, 18, 20] | 28 => [20, 18, 19] | 29 => [11, 10, 20]
  | 30 => [0, 21, 15] | 31 => [0, 7, 21] | 32 => [0, 2, 7] | 33 => [15, 21, 22]
  | 34 => [15, 22, 23] | 35 => [14, 15, 23] | 36 => [23, 22, 24] | 37 => [23, 24, 19]
  | 38 => [14, 23, 19] | 39 => [21, 7, 9] | 40 => [22, 21, 9] | 41 => [24, 22, 9]
  | 42 => [19, 24, 12] | 43 => [12, 24, 9] | 44 => [20, 19, 12] | _ => [11, 20, 12]

private def checkGrinbergFacesValidBool : Bool :=
  let facePair : Fin 46 × Fin 46 → Fin 46 × Fin 46 :=
    fun pr => (pr.snd, listCyclicNext (grinberg46Tbl pr.snd) pr.fst)
  grinberg46Faces.all fun c =>
    validFaceCycleBool facePair c &&
    (cyclePairs c).all (fun pr => (grinberg46Tbl pr.fst).any fun x => decide (x = pr.snd))

private def checkGrinbergFacesCoverBool : Bool :=
  (List.finRange 46).all fun u =>
    decide ((grinberg46Tbl u).length = (grinbergDartFaceIdx u).length) &&
    ((grinberg46Tbl u).zip (grinbergDartFaceIdx u)).all fun vf =>
      (cyclePairs (grinberg46Faces.getD vf.2.val [])).any fun pr => decide (pr = (u, vf.1))

private def isValidPathBool (p : List (Fin 46)) : Bool :=
  match p with
  | [] => false
  | _ :: [] => true
  | x :: y :: rest =>
    (grinberg46Tbl x).any (fun z => decide (z = y)) && isValidPathBool (y :: rest)

private def listsDisjointBool (l₁ l₂ : List (Fin 46)) : Bool :=
  l₁.all fun x => l₂.all fun y => decide (x ≠ y)

private def isCoreBool (x : Fin 46) : Bool :=
  decide (x ∈ ([0, 15, 30, 45] : List (Fin 46)))

private def grinbergPair45_0 : List (List (Fin 46)) :=
  [[45, 29, 13, 11, 10, 3, 0],
   [45, 44, 28, 27, 22, 23, 9, 1, 0],
   [45, 14, 12, 7, 8, 5, 32, 0]]

private def grinbergPair0_15 : List (List (Fin 46)) :=
  [[0, 1, 2, 15],
   [0, 3, 10, 9, 23, 20, 19, 18, 15],
   [0, 32, 31, 30, 17, 16, 15]]

private def grinbergBasePaths (r : Fin 14) : List (List (Fin 46)) :=
  match r.val with
  | 0 => [[1, 2, 15], [1, 9, 23, 22, 27, 29, 45], [1, 0]]
  | 1 => [[2, 15], [2, 20, 23, 22, 27, 29, 45], [2, 1, 0]]
  | 2 => [[3, 0], [3, 10, 9, 1, 2, 15], [3, 4, 5, 32, 31, 30]]
  | 3 => [[4, 3, 0], [4, 6, 11, 13, 29, 45], [4, 5, 32, 31, 30]]
  | 4 => [[5, 32, 0], [5, 4, 6, 11, 13, 29, 45], [5, 8, 39, 31, 30]]
  | 5 => [[6, 4, 3, 0], [6, 11, 13, 29, 45], [6, 7, 8, 39, 31, 30]]
  | 6 => [[7, 6, 4, 3, 0], [7, 12, 14, 45], [7, 8, 39, 31, 30]]
  | 7 => [[8, 5, 32, 0], [8, 7, 12, 14, 45], [8, 39, 31, 30]]
  | 8 => [[9, 1, 0], [9, 23, 20, 2, 15], [9, 10, 11, 13, 29, 45]]
  | 9 => [[10, 3, 0], [10, 9, 1, 2, 15], [10, 11, 13, 29, 45]]
  | 10 => [[11, 6, 4, 5, 32, 31, 30], [11, 10, 3, 0], [11, 13, 29, 45]]
  | 11 => [[12, 7, 8, 39, 31, 30], [12, 13, 11, 6, 4, 3, 0], [12, 14, 45]]
  | 12 => [[13, 12, 7, 8, 39, 31, 30], [13, 11, 10, 3, 0], [13, 29, 45]]
  | _ => [[14, 43, 41, 40, 33, 30], [14, 12, 7, 6, 4, 3, 0], [14, 45]]

private def checkDisjointTripleBool (f : List (Fin 46) → List (Fin 46))
    (P : List (Fin 46) → Bool) (ps : List (List (Fin 46))) : Bool :=
  matchTripleBool ps fun p₁ p₂ p₃ =>
    P p₁ && P p₂ && P p₃ &&
    listsDisjointBool (f p₁) (f p₂) &&
    listsDisjointBool (f p₁) (f p₃) &&
    listsDisjointBool (f p₂) (f p₃)

private def checkPairTripleBool (src dst : Fin 46) (ps : List (List (Fin 46))) : Bool :=
  checkDisjointTripleBool (fun p => p.tail.dropLast)
    (fun p => isValidPathBool p && decide (p.head? = some src) && decide (p.getLast? = some dst))
    ps

private def checkBasePathsBool : Bool :=
  (List.finRange 14).all fun r =>
    checkDisjointTripleBool List.tail
      (fun p => isValidPathBool p && decide (p.head? = some ⟨r.val + 1, by omega⟩) &&
        p.getLast?.any isCoreBool)
      (grinbergBasePaths r)

private def checkShiftAutomBool : Bool :=
  (List.finRange 3).all fun s =>
    (List.finRange 46).all fun u =>
      (grinberg46Tbl u).all fun v =>
        (grinberg46Tbl (grinbergShift s u)).any fun w => decide (w = grinbergShift s v)

private lemma grinbergShift_adj (s : Fin 3) {u v : Fin 46} (h : grinberg46Graph.Adj u v) :
    grinberg46Graph.Adj (grinbergShift s u) (grinbergShift s v) := by
  have hchk : checkShiftAutomBool = true := by decide
  simp only [checkShiftAutomBool, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨w, hw, rfl⟩ := hchk s (List.mem_finRange s) u (List.mem_finRange u) v h
  exact hw

private lemma grinbergShift_left_inv (s : Fin 3) (x : Fin 46) :
    grinbergShift ⟨(3 - s.val) % 3, by omega⟩ (grinbergShift s x) = x := by
  revert s x
  decide

private lemma grinbergShift_injective (s : Fin 3) : Function.Injective (grinbergShift s) := by
  intro x y hxy
  rw [← grinbergShift_left_inv s x, ← grinbergShift_left_inv s y, hxy]

private lemma isValidPathBool_map_shift (s : Fin 3) :
    ∀ {p : List (Fin 46)},
      isValidPathBool p = true → isValidPathBool (p.map (grinbergShift s)) = true
  | [], hp => by simp [isValidPathBool] at hp
  | [_], _ => rfl
  | x :: y :: rest, hp => by
    simp only [isValidPathBool, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hp
    obtain ⟨_, hz, hzy⟩ := hp.1
    simp only [List.map_cons, isValidPathBool, Bool.and_eq_true, List.any_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨grinbergShift s y, grinbergShift_adj s (hzy ▸ hz), rfl⟩,
      isValidPathBool_map_shift s hp.2⟩

private lemma reachable_induce_of_validPath {a b : Fin 46} :
    ∀ (p : List (Fin 46)) {u v : Fin 46},
      isValidPathBool p = true →
      (hhd : p.head? = some u) → (hlt : p.getLast? = some v) →
      (havoid : ∀ x ∈ p, x ≠ a ∧ x ≠ b) →
      (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
        ⟨u, havoid u (List.mem_of_head? hhd)⟩ ⟨v, havoid v (List.mem_of_getLast? hlt)⟩
  | [], _, _, hp, _, _, _ => by simp [isValidPathBool] at hp
  | [x], u, v, _, hhd, hlt, _ => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhd hlt
    subst hhd
    subst hlt
    exact SimpleGraph.Reachable.refl _
  | x :: y :: rest, u, v, hp, hhd, hlt, havoid => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    simp only [isValidPathBool, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hp
    obtain ⟨_, hz, hzy⟩ := hp.1
    have hstep : (grinberg46Graph.induce {w : Fin 46 | w ≠ a ∧ w ≠ b}).Adj
        ⟨x, havoid x List.mem_cons_self⟩
        ⟨y, havoid y (List.mem_cons_of_mem _ List.mem_cons_self)⟩ := hzy ▸ hz
    exact hstep.reachable.trans (reachable_induce_of_validPath (y :: rest) hp.2 rfl
      (by simpa [List.getLast?_cons_cons] using hlt)
      (fun z hz => havoid z (List.mem_cons_of_mem _ hz)))

private lemma mem_interior_of_mem_ne_ends {α : Type*} {p : List α} {u v z : α}
    (hhd : p.head? = some u) (hlt : p.getLast? = some v) (hz : z ∈ p)
    (hzu : z ≠ u) (hzv : z ≠ v) : z ∈ p.tail.dropLast := by
  cases p with
  | nil => cases hhd
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    have hz_rest : z ∈ rest := (List.mem_cons.mp hz).resolve_left hzu
    cases rest with
    | nil => cases hz_rest
    | cons b rest' =>
      have hlt' : (b :: rest').getLast? = some v := by simpa [List.getLast?_cons_cons] using hlt
      exact List.mem_dropLast_of_mem_of_ne_getLast? hz_rest (by simpa [hlt'] using hzv)

private lemma exists_shifted_path_of_triple {a b : Fin 46} (s : Fin 3)
    {f : List (Fin 46) → List (Fin 46)} {P : List (Fin 46) → Bool} {ps : List (List (Fin 46))}
    (h : checkDisjointTripleBool f P ps = true) :
    ∃ p, P p = true ∧ a ∉ (f p).map (grinbergShift s) ∧ b ∉ (f p).map (grinbergShift s) := by
  obtain ⟨p₁, p₂, p₃, -, h⟩ := exists_triple_of_match h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hP1, hP2⟩, hP3⟩, hd12⟩, hd13⟩, hd23⟩
  have hdisj : ∀ {l₁ l₂ : List (Fin 46)}, listsDisjointBool l₁ l₂ = true →
      ∀ z, z ∈ l₁.map (grinbergShift s) → z ∉ l₂.map (grinbergShift s) := by
    intro l₁ l₂ hd z hz1 hz2
    simp only [listsDisjointBool, List.all_eq_true, decide_eq_true_eq] at hd
    rcases List.mem_map.mp hz1 with ⟨x₁, hx₁, rfl⟩
    rcases List.mem_map.mp hz2 with ⟨x₂, hx₂, heq⟩
    exact hd x₁ hx₁ x₂ hx₂ (grinbergShift_injective s heq).symm
  have h12 := hdisj hd12
  have h13 := hdisj hd13
  have h23 := hdisj hd23
  grind

private lemma grinberg46_threeConnected (a b u v : Fin 46)
    (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
      ⟨u, ⟨hua, hub⟩⟩ ⟨v, ⟨hva, hvb⟩⟩ := by
  have hchk45 : checkPairTripleBool 45 0 grinbergPair45_0 = true := by decide
  have hchk015 : checkPairTripleBool 0 15 grinbergPair0_15 = true := by decide
  have hchkBase : checkBasePathsBool = true := by decide
  have hpair_reach (s : Fin 3) (src dst : Fin 46) (ps : List (List (Fin 46)))
      (hchk : checkPairTripleBool src dst ps = true)
      (hsa : grinbergShift s src ≠ a) (hsb : grinbergShift s src ≠ b)
      (hda : grinbergShift s dst ≠ a) (hdb : grinbergShift s dst ≠ b) :
      (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
        ⟨grinbergShift s src, ⟨hsa, hsb⟩⟩ ⟨grinbergShift s dst, ⟨hda, hdb⟩⟩ := by
    obtain ⟨p, hp, hna, hnb⟩ := exists_shifted_path_of_triple (a := a) (b := b) s hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hhq : (p.map (grinbergShift s)).head? = some (grinbergShift s src) := by
      simp [List.head?_map, hp.1.2]
    have hlq : (p.map (grinbergShift s)).getLast? = some (grinbergShift s dst) := by
      simp [List.getLast?_map, hp.2]
    have havoid : ∀ z ∈ p.map (grinbergShift s), z ≠ a ∧ z ≠ b := fun z hz => by
      rw [List.map_dropLast, List.map_tail] at hna hnb
      exact ⟨fun hza => hna (mem_interior_of_mem_ne_ends hhq hlq (hza ▸ hz) hsa.symm hda.symm),
        fun hzb => hnb (mem_interior_of_mem_ne_ends hhq hlq (hzb ▸ hz) hsb.symm hdb.symm)⟩
    exact reachable_induce_of_validPath (p.map (grinbergShift s))
      (isValidPathBool_map_shift s hp.1.1) hhq hlq havoid
  have hcore_edge : ∀ x ∈ ([0, 15, 30, 45] : List (Fin 46)),
      ∀ y ∈ ([0, 15, 30, 45] : List (Fin 46)), x ≠ y →
      ∃ s : Fin 3,
        ((grinbergShift s 0 = x ∧ grinbergShift s 15 = y) ∨
         (grinbergShift s 0 = y ∧ grinbergShift s 15 = x)) ∨
        ((grinbergShift s 45 = x ∧ grinbergShift s 0 = y) ∨
         (grinbergShift s 45 = y ∧ grinbergShift s 0 = x)) := by decide
  have hcore_reach (x y : Fin 46) (hx : isCoreBool x = true) (hy : isCoreBool y = true)
      (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) :
      (grinberg46Graph.induce {z : Fin 46 | z ≠ a ∧ z ≠ b}).Reachable
        ⟨x, ⟨hxa, hxb⟩⟩ ⟨y, ⟨hya, hyb⟩⟩ := by
    by_cases hxy : x = y
    · subst hxy
      exact SimpleGraph.Reachable.refl _
    · rcases hcore_edge x (of_decide_eq_true hx) y (of_decide_eq_true hy) hxy with
          ⟨s, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact hpair_reach s 0 15 grinbergPair0_15 hchk015 hxa hxb hya hyb
      · exact (hpair_reach s 0 15 grinbergPair0_15 hchk015 hya hyb hxa hxb).symm
      · exact hpair_reach s 45 0 grinbergPair45_0 hchk45 hxa hxb hya hyb
      · exact (hpair_reach s 45 0 grinbergPair45_0 hchk45 hya hyb hxa hxb).symm
  have hshift_core : ∀ (s : Fin 3), ∀ x ∈ ([0, 15, 30, 45] : List (Fin 46)),
      isCoreBool (grinbergShift s x) = true := by decide
  have hdecomp : ∀ w : Fin 46,
      if h : w.val < 45 ∧ 0 < w.val % 15 then
        grinbergShift ⟨w.val / 15, by omega⟩ ⟨w.val % 15 - 1 + 1, by omega⟩ = w
      else isCoreBool w = true := by decide
  have hto_core (w : Fin 46) (hwa : w ≠ a) (hwb : w ≠ b) :
      ∃ x : Fin 46, isCoreBool x = true ∧ ∃ (hxa : x ≠ a) (hxb : x ≠ b),
        (grinberg46Graph.induce {z : Fin 46 | z ≠ a ∧ z ≠ b}).Reachable
          ⟨w, ⟨hwa, hwb⟩⟩ ⟨x, ⟨hxa, hxb⟩⟩ := by
    by_cases hw : w.val < 45 ∧ 0 < w.val % 15
    · let s : Fin 3 := ⟨w.val / 15, by omega⟩
      let r : Fin 14 := ⟨w.val % 15 - 1, by omega⟩
      have hsw : grinbergShift s ⟨r.val + 1, by omega⟩ = w := by simpa [s, r, hw] using hdecomp w
      obtain ⟨p, hp, hna, hnb⟩ := exists_shifted_path_of_triple (a := a) (b := b) s
        ((List.all_eq_true.mp hchkBase) r (List.mem_finRange r))
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at hp
      obtain ⟨⟨hpv, hph⟩, x, hpl, hcx⟩ := hp
      let q := p.map (grinbergShift s)
      have hhq : q.head? = some w := by simp [q, List.head?_map, hph, hsw]
      have hlq : q.getLast? = some (grinbergShift s x) := by simp [q, List.getLast?_map, hpl]
      have hmem_tl {z : Fin 46} (hz : z ∈ q) (hzw : z ≠ w) : z ∈ p.tail.map (grinbergShift s) := by
        rw [List.map_tail]
        cases hq : q with
        | nil => simp [hq] at hhq
        | cons hd tl =>
          rw [hq] at hhq hz
          simp_all [q]
      have havoid : ∀ z ∈ q, z ≠ a ∧ z ≠ b := fun z hz =>
        ⟨fun hza => hna (hmem_tl (hza ▸ hz) hwa.symm),
         fun hzb => hnb (hmem_tl (hzb ▸ hz) hwb.symm)⟩
      have hx_av := havoid (grinbergShift s x) (List.mem_of_getLast? hlq)
      exact ⟨grinbergShift s x, hshift_core s x (of_decide_eq_true hcx), hx_av.1, hx_av.2,
        reachable_induce_of_validPath q (isValidPathBool_map_shift s hpv) hhq hlq havoid⟩
    · exact ⟨w, by simpa [hw] using hdecomp w, hwa, hwb, SimpleGraph.Reachable.refl _⟩
  obtain ⟨x, hxc, hxa, hxb, hux⟩ := hto_core u hua hub
  obtain ⟨y, hyc, hya, hyb, hvy⟩ := hto_core v hva hvb
  exact (hux.trans (hcore_reach x y hxc hyc hxa hxb hya hyb)).trans hvy.symm

/-- E. J. Grinberg's (1968) `46`-vertex graph is connected, `3`-connected, cubic (`degree = 3`),
has `69` edges, is planar (`eulerGenus = 0`) with `25` faces (`21` pentagons, `3` octagons,
`1` nonagon), is `5`-colorable (via `heawood_planar_five_colorable`), and is NOT Hamiltonian
(via `grinberg_hamiltonian_face_identity` modulo `3`). -/
theorem grinberg46_cubic_threeConnected_planar_not_hamiltonian :
    grinberg46Graph.Connected ∧
    (∀ (a b u v : Fin 46), a ≠ b →
      ∀ (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b),
      (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
        ⟨u, ⟨hua, hub⟩⟩ ⟨v, ⟨hva, hvb⟩⟩) ∧
    (∀ v : Fin 46, grinberg46Graph.degree v = 3) ∧
    grinberg46Graph.edgeFinset.card = 69 ∧
    eulerGenus grinberg46Rot = 0 ∧
    faceCount grinberg46Rot = 25 ∧
    ((dartFaceSet grinberg46Rot).filter fun O => O.card = 5).card = 21 ∧
    ((dartFaceSet grinberg46Rot).filter fun O => O.card = 8).card = 3 ∧
    ((dartFaceSet grinberg46Rot).filter fun O => O.card = 9).card = 1 ∧
    grinberg46Graph.Colorable 5 ∧
    ¬ grinberg46Graph.IsHamiltonian := by
  have hconn : grinberg46Graph.Connected := ⟨fun u v => by
    have ⟨a, hua, hva⟩ : ∃ a : Fin 46, u ≠ a ∧ v ≠ a :=
      if h0 : u ≠ 0 ∧ v ≠ 0 then ⟨0, h0⟩
      else if h1 : u ≠ 1 ∧ v ≠ 1 then ⟨1, h1⟩
      else ⟨2, by grind, by grind⟩
    obtain ⟨w⟩ := grinberg46_threeConnected a a u v hua hua hva hva
    exact ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩⟩
  have htbl := cubicTbl_props grinberg46Tbl grinberg46Tbl_valid
  have hdeg (v : Fin 46) : grinberg46Graph.degree v = 3 := by
    rw [degree_eq_card_filter_adj,
      show (Finset.univ.filter fun w : Fin 46 => grinberg46Graph.Adj v w) =
        (grinberg46Tbl v).toFinset from Finset.ext fun w => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
          rfl,
      List.toFinset_card_of_nodup (htbl.nodup v), htbl.length_eq_three v]
  have hcardD : Fintype.card grinberg46Graph.Dart = 138 := by
    simp only [SimpleGraph.dart_card_eq_sum_degrees, hdeg, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hE69 : grinberg46Graph.edgeFinset.card = 69 := by
    have h2E := grinberg46Graph.dart_card_eq_sum_degrees.trans
      grinberg46Graph.sum_degrees_eq_twice_card_edges
    omega
  have hchkV : checkGrinbergFacesValidBool = true := by decide
  simp only [checkGrinbergFacesValidBool, List.all_eq_true, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hchkV
  have hchkC : checkGrinbergFacesCoverBool = true := by decide
  have hcover (d : grinberg46Graph.Dart) : ∃ c ∈ grinberg46Faces, d.toProd ∈ cyclePairs c := by
    simp only [checkGrinbergFacesCoverBool, List.all_eq_true, Bool.and_eq_true, List.any_eq_true,
      decide_eq_true_eq] at hchkC
    obtain ⟨hlen, hall⟩ := hchkC d.fst (List.mem_finRange _)
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem d.adj
    have hiz : i < ((grinberg46Tbl d.fst).zip (grinbergDartFaceIdx d.fst)).length := by
      simp only [List.length_zip]
      omega
    obtain ⟨pr, hpr, heq⟩ := hall ((grinberg46Tbl d.fst).zip (grinbergDartFaceIdx d.fst))[i]
      (List.getElem_mem hiz)
    simp only [List.getElem_zip, hget] at hpr heq
    let f := (grinbergDartFaceIdx d.fst)[i]'(by omega)
    have hfl : f.val < grinberg46Faces.length := by
      have := f.isLt
      exact this
    refine ⟨grinberg46Faces[f.val]'hfl, List.getElem_mem _, ?_⟩
    rw [List.getD_eq_getElem grinberg46Faces [] hfl] at hpr
    exact (heq.trans (Prod.eta d.toProd)) ▸ hpr
  have hsumF : (grinberg46Faces.map List.length).sum = Fintype.card grinberg46Graph.Dart := by
    rw [hcardD]
    decide
  have hcov := faceSet_of_cycle_cover grinberg46Rot
    (fun pr => (pr.snd, listCyclicNext (grinberg46Tbl pr.snd) pr.fst)) (fun _ => rfl)
    grinberg46Faces (fun c hc => (hchkV c hc).1)
    (fun c hc pr hpr => by
      obtain ⟨_, hx, hxe⟩ := (hchkV c hc).2 pr hpr
      exact hxe ▸ hx) hcover hsumF
  have hF25 : faceCount grinberg46Rot = 25 := by
    rw [faceCount, hcov.orbit_count,
      isoCount_eq_zero_of_pos_degree grinberg46Graph fun u => hdeg u ▸ by decide]
    decide
  have hg0 : eulerGenus grinberg46Rot = 0 := by
    have heul := (euler_poincare_and_deleteEdge_laws grinberg46Rot).2.2.1
    rw [(rotationSystem_basic_and_bridge_laws grinberg46Graph).2.1.mpr hconn,
      Fintype.card_fin] at heul
    omega
  have hf9 : ((dartFaceSet grinberg46Rot).filter fun O => O.card = 9).card = 1 :=
    (hcov.card_filter_eq 9).trans (by decide)
  have hnotHam : ¬ grinberg46Graph.IsHamiltonian := by
    intro hHam
    obtain ⟨v₀, w, hw⟩ := hHam (by decide)
    obtain ⟨Fin_set, Fout_set, hdisj, hunion, -, -, -, -, hZ⟩ :=
      grinberg_hamiltonian_face_identity grinberg46Rot hconn hg0 hw
    have himg_eq : (dartFaceSet grinberg46Rot).image Finset.card = {5, 8, 9} := by
      have hmem_c : ∀ c ∈ grinberg46Faces, c.length = 5 ∨ c.length = 8 ∨ c.length = 9 := by decide
      ext k
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨O, hO, hk⟩ => ?_, fun h => ?_⟩
      · obtain ⟨c, hc, -, hclen⟩ := hcov.face_eq O hO
        exact hk ▸ hclen ▸ hmem_c c hc
      · have hpos : 0 < ((dartFaceSet grinberg46Rot).filter fun O => O.card = k).card := by
          rw [hcov.card_filter_eq]
          rcases h with rfl | rfl | rfl <;> decide
        obtain ⟨O, hO⟩ := Finset.card_pos.mp hpos
        exact ⟨O, (Finset.mem_filter.mp hO).1, (Finset.mem_filter.mp hO).2⟩
    rw [himg_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hZ
    have h9_sum : (Fin_set.filter fun O => O.card = 9).card +
        (Fout_set.filter fun O => O.card = 9).card = 1 := by
      rw [← Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ← Finset.filter_union, hunion, hf9]
    have hmod (a5 b5 a8 b8 a9 b9 : ℕ)
        (h1 : ((5 : ℤ) - 2) * (a5 - b5) + (((8 : ℤ) - 2) * (a8 - b8) +
          ((9 : ℤ) - 2) * (a9 - b9)) = 0)
        (h2 : a9 + b9 = 1) : False := by omega
    exact hmod _ _ _ _ _ _ hZ h9_sum
  exact ⟨hconn, fun a b u v _ => grinberg46_threeConnected a b u v, hdeg, hE69, hg0, hF25,
    (hcov.card_filter_eq 5).trans (by decide), (hcov.card_filter_eq 8).trans (by decide), hf9,
    heawood_planar_five_colorable grinberg46Graph ⟨grinberg46Rot, hg0⟩, hnotHam⟩

end Grinberg46

end Cslib.Combinatorics.PlanarAndRotationSystems
