/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.TSP.HeldKarp
public import CslibFrontier.Computability.Complexity.Problems.TSP
public import CslibFrontier.Computability.Complexity.FineGrained
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deciding `TSP` by the Bellman–Held–Karp algorithm

This file connects the Bellman–Held–Karp dynamic program
`Cslib.Algorithms.Lean.TSP.heldKarp` [Bellman1962] [HeldKarp1962] to the decision problem
`Cslib.Complexity.TSP` on instances `x : TSPInstance` and certifies its exponential running time
on deterministic multi-tape Turing machines.

An instance `x` with `x.dist.length = n + 1` has the cities `0, …, n` at distances
`TSP.dist x.dist i j`, and it belongs to `TSP` when some ordering of all cities has closed tour
length at most `x.bound`. The tour length is the closed-walk cost `cycleCost (dist x.dist)`
(`TSP.tourLength_eq_cycleCost`), which is invariant under rotation (`cycleCost_append_comm`), so
such a tour can be taken to start at city `0`, which is the normal form `heldKarp` optimizes over.

For the multi-tape Turing-machine realization, the DP table of `2 ^ n` subset rows (each row
holding `n + 1` optional binary tour costs `List (Option ℕ)`) is processed in streaming passes
via a cyclic bit-rotation butterfly (`evens table ++ passOdds row i table`): each pass pairs
adjacent even/odd entries (`i ∉ S` vs. `i ∈ S`), relaxes `S` from `S \ {i}`, and moves bit `i`
to the back of the table ordering so that `n` passes restore the original order and complete one
Bellman–Held–Karp stage, repeated `n` times (`O(2 ^ n · poly(|encTSP x|))` total steps, with zero
quadratic `4 ^ n` table-copying overhead). Composing with the polynomial-time reduction
`HamCycle.toTSP` decides `HamCycle` within `2 ^ (n - 1) · poly(|encGraph G|)` multi-tape steps.

## Main definitions

* `Cslib.Complexity.TSP.heldKarpDecide`: run `heldKarp` on the distance matrix and compare the
  optimal tour length with the budget.

## Main results

* `Cslib.Complexity.TSP.tourLength_eq_cycleCost`: tour length is the cost of the closed walk.
* `Cslib.Complexity.TSP.mem_TSP_iff_heldKarp_le`: `x ∈ TSP` exactly when the Bellman–Held–Karp
  optimum is at most `x.bound`.
* `Cslib.Complexity.TSP.heldKarpDecide_eq_true_iff`: `heldKarpDecide` decides `TSP`.
* `Cslib.Complexity.TSP.exists_computableInO_heldKarpDecide`,
  `Cslib.Complexity.TSP.decidableInExpTime`: `TSP` is decidable on multi-tape Turing machines in
  time `2 ^ (n - 1) · poly(|encTSP x|)`.
* `Cslib.Complexity.HamCycle.heldKarpDecide_toTSP_eq_true_iff`,
  `Cslib.Complexity.HamCycle.exists_computableInO_heldKarpDecide_toTSP`,
  `Cslib.Complexity.HamCycle.decidableInExpTime`: `HamCycle` is decidable on multi-tape Turing
  machines in time `2 ^ (n - 1) · poly(|encGraph G|)` through `HamCycle.toTSP`.

## References

* [R. Bellman, *Dynamic programming treatment of the travelling salesman problem*][Bellman1962]
* [M. Held and R. M. Karp, *A dynamic programming approach to sequencing
  problems*][HeldKarp1962]
* [F. V. Fomin and D. Kratsch, *Exact Exponential Algorithms*][FominKratsch2010], Section 1.2
-/

public section

namespace Cslib.Complexity.TSP

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TSP

/-- The length of a tour is the cost of the closed walk through its cities under `dist D`. -/
theorem tourLength_eq_cycleCost (D : List (List ℕ)) (p : List ℕ) :
    tourLength D p = cycleCost (dist D) p :=
  rfl

private theorem walkCost_succ_eq_tourLength (D : List (List ℕ)) {n : ℕ} (L : List (Fin n)) :
    walkCost (fun i j : Fin (n + 1) => dist D i j) 0 (L.map Fin.succ) 0 =
      tourLength D (0 :: L.map fun i : Fin n => (i : ℕ) + 1) := by
  rw [tourLength_eq_cycleCost, cycleCost_cons,
    ← walkCost_map Fin.val (dist D) (0 : Fin (n + 1)) (L.map Fin.succ) 0]
  simp only [List.map_map, Function.comp_def, Fin.val_succ, Fin.val_zero]

/-- **`TSP` by the Bellman–Held–Karp algorithm.** An instance with `n + 1` cities belongs to
`TSP` exactly when the optimal tour computed by `heldKarp` has length at most the budget. -/
theorem mem_TSP_iff_heldKarp_le {x : TSPInstance} {n : ℕ} (hn : x.dist.length = n + 1) :
    x ∈ TSP ↔ heldKarp (fun i j : Fin (n + 1) => dist x.dist i j) ≤ x.bound := by
  set d : Fin (n + 1) → Fin (n + 1) → ℕ := fun i j => dist x.dist i j
  constructor
  · rintro ⟨p, hp, hb⟩
    rw [hn] at hp
    obtain ⟨A, B, rfl⟩ := List.append_of_mem (hp.symm.subset (List.mem_range.2 (Nat.succ_pos n)))
    have hp' : (0 :: (B ++ A)).Perm (List.range (n + 1)) := List.perm_append_comm.symm.trans hp
    have hnd := List.nodup_cons.1 (hp'.nodup_iff.2 List.nodup_range)
    have hR : ∀ v ∈ B ++ A, v - 1 < n := fun v hv => by
      have := List.mem_range.1 (hp'.subset (List.mem_cons_of_mem _ hv))
      have : v ≠ 0 := fun h => hnd.1 (h ▸ hv)
      omega
    set L : List (Fin n) := (B ++ A).pmap (fun v hv => ⟨v - 1, hv⟩) hR
    have hLmap : L.map (fun i : Fin n => (i : ℕ) + 1) = B ++ A := by
      rw [List.map_pmap]
      exact List.pmap_eq_self.2 fun v hv =>
        Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h => hnd.1 (h ▸ hv))
    have hLuniv : L.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun i => by
      obtain ⟨j, hj, hji⟩ := List.mem_map.1 (hLmap.symm ▸ (List.mem_cons.1
        (hp'.symm.subset (List.mem_range.2 (Nat.succ_lt_succ i.isLt)))).resolve_left
          (Nat.succ_ne_zero i))
      exact List.mem_toFinset.2 ((Fin.ext (by omega) : j = i) ▸ hj)
    calc heldKarp d ≤ walkCost d 0 (L.map Fin.succ) 0 :=
          (isLeast_heldKarp d).2 ⟨L, (hLmap ▸ hnd.2 : (L.map _).Nodup).of_map _, hLuniv, rfl⟩
      _ = tourLength x.dist (A ++ 0 :: B) := by
          rw [walkCost_succ_eq_tourLength, hLmap, tourLength_eq_cycleCost, tourLength_eq_cycleCost,
            ← List.cons_append, cycleCost_append_comm]
      _ ≤ x.bound := hb
  · intro h
    obtain ⟨⟨L, hnd, hL, hc⟩, -⟩ := isLeast_heldKarp d
    refine ⟨0 :: L.map fun i : Fin n => (i : ℕ) + 1, ?_,
      walkCost_succ_eq_tourLength x.dist L ▸ hc ▸ h⟩
    rw [hn]
    refine (List.perm_ext_iff_of_nodup
      (List.nodup_cons.2 ⟨by simp, hnd.map fun _ _ h => Fin.ext (by simpa using h)⟩)
      List.nodup_range).2 fun v => ?_
    cases v with
    | zero => simp
    | succ v =>
      simp only [List.mem_cons, Nat.succ_ne_zero, false_or, List.mem_map, Nat.succ.injEq,
        List.mem_range, Nat.succ_lt_succ_iff]
      exact ⟨fun ⟨i, _, hi⟩ => hi ▸ i.isLt, fun hv =>
        ⟨⟨v, hv⟩, List.mem_toFinset.1 (hL.symm ▸ Finset.mem_univ _), rfl⟩⟩

/-- Decide `TSP` by the Bellman–Held–Karp algorithm [HeldKarp1962]: run `heldKarp` on the
distance matrix and compare the optimal tour length with the budget. The empty matrix is a
yes-instance, witnessed by the empty tour. -/
@[expose] def heldKarpDecide (x : TSPInstance) : Bool :=
  match x.dist.length with
  | 0 => true
  | n + 1 => decide (heldKarp (fun i j : Fin (n + 1) => dist x.dist i j) ≤ x.bound)

/-- `heldKarpDecide` decides `TSP`. -/
theorem heldKarpDecide_eq_true_iff (x : TSPInstance) :
    heldKarpDecide x = true ↔ x ∈ TSP := by
  unfold heldKarpDecide
  split
  · exact iff_of_true rfl ⟨[], by simp [*], by simp [tourLength]⟩
  · exact decide_eq_true_iff.trans (mem_TSP_iff_heldKarp_le ‹_›).symm

/-! ## Multi-tape Turing-machine exponential-time realization -/

section TuringRealization

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev Row := List (Option ℕ)

private abbrev encRow : Row ↪ List Bool := encList (encSilentOption encNat)

private def optMin (a b : Option ℕ) : Option ℕ :=
  match a, b with
  | none, b => b
  | a, none => a
  | some x, some y => some (min x y)

private def relaxRow (distRow : List ℕ) (u : Option ℕ) (r : Row) : Row :=
  match u with
  | none => r
  | some base =>
      r.zipIdx.map fun p => optMin p.1 (some (base + distRow.getD p.2 0))

private theorem length_relaxRow (distRow : List ℕ) (u : Option ℕ) (r : Row) :
    (relaxRow distRow u r).length = r.length := by
  cases u <;> simp [relaxRow]

private theorem getD_relaxRow (distRow : List ℕ) (u : Option ℕ) (r : Row) {t : ℕ}
    (ht : t < r.length) :
    (relaxRow distRow u r).getD t none =
      match u with
      | none => r.getD t none
      | some base => optMin (r.getD t none) (some (base + distRow.getD t 0)) := by
  cases u with
  | none => rfl
  | some base => simp [relaxRow, List.getElem?_eq_getElem ht]

private abbrev evens {α : Type*} : List α → List α := Turing.MultiTapeTM.streamEvens

private abbrev passOddsList {α : Type*} (f : α → α → α) : List α → List α :=
  Turing.MultiTapeTM.pairAdjacent f

private def setOfMask (n i k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => k.testBit (if i ≤ j.val then j.val - i else j.val + n - i)

private theorem foldl_last_eq_getLast?_getD {α : Type*} (L : List α) (d : α) :
    L.foldl (fun _ x => x) d = L.getLast?.getD d := by
  induction L generalizing d with
  | nil => rfl
  | cons a t ih => cases t <;> simp [ih, List.getLast?_eq_some_getLast]

/-! ### Streaming list-pass combinator and DP correctness -/

/-- Parameters for one odd-entry relaxation pass: the active distance row and vertex index. -/
private structure OddParams where
  /-- Distance matrix row for `vertex + 1`. -/
  row : List ℕ
  /-- Active city index (zero-based among non-start cities). -/
  vertex : ℕ

/-- Frame the binary distance row before the unary vertex index. -/
private enc_structure encOddParams : OddParams where
  row : (encList encNat),
  vertex : encUnary

private theorem computableInPolyTime_optMin :
    ComputableInPolyTime (fun p : Option ℕ × Option ℕ => optMin p.1 p.2)
      (encProd (encSilentOption encNat) (encSilentOption encNat)) (encSilentOption encNat) := by
  have heq : (fun p : Option ℕ × Option ℕ => optMin p.1 p.2) = fun p =>
      p.1.elim p.2 fun x => p.2.elim (some x) fun y => some (if x ≤ y then x else y) := by
    funext ⟨a, b⟩
    cases a <;> cases b <;> simp [optMin, Nat.min_def]
  rw [heq]
  polytime

private theorem computableInPolyTime_relaxRow :
    ComputableInPolyTime (fun p : (List ℕ × Option ℕ) × Row => relaxRow p.1.1 p.1.2 p.2)
      (encProd (encProd (encList encNat) (encSilentOption encNat)) encRow) encRow := by
  have heq : (fun p : (List ℕ × Option ℕ) × Row => relaxRow p.1.1 p.1.2 p.2) = fun p =>
      p.1.2.elim p.2 fun base => p.2.zipIdx.map fun q =>
        optMin q.1 (some (base + p.1.1.getD q.2 0)) := by
    funext ⟨⟨d, u⟩, r⟩
    cases u <;> rfl
  rw [heq]
  have hopt := computableInPolyTime_optMin
  polytime [encRow]

private theorem computableInO_passOdds :
    ∃ d, ComputableInOWithOutput
      (fun p : OddParams × List Row =>
        passOddsList (fun r₀ r₁ => relaxRow p.1.row (r₀.getD (p.1.vertex + 1) none) r₁) p.2)
      (encProd encOddParams (encList encRow)) (encList encRow)
      (fun p => (encProd encOddParams (encList encRow) p).length +
        (p.2.length + 1) *
          ((encOddParams p.1).length + listMax (fun r => (encRow r).length) p.2 + 1) ^ d)
      (fun p => (encProd encOddParams (encList encRow) p).length +
        (p.2.length + 1) *
          ((encOddParams p.1).length + listMax (fun r => (encRow r).length) p.2 + 1) ^ d) := by
  have hstep : ComputableInPolyTime
      (fun q : (OddParams × Row) × Row =>
        relaxRow q.1.1.row (q.1.2.getD (q.1.1.vertex + 1) none) q.2)
      (encProd (encProd encOddParams encRow) encRow) encRow := by
    have hrelax := computableInPolyTime_relaxRow
    polytime
  exact ComputableInOWithOutput.streamPairAdjacentWith
    (f := fun (p : OddParams) r₀ r₁ => relaxRow p.row (r₀.getD (p.vertex + 1) none) r₁) hstep

private theorem length_encRow_foldl_last_le (L : List Row) (acc : Row) :
    (encRow (L.foldl (fun _ r => r) acc)).length ≤
      max (encRow acc).length (listMax (fun r => (encRow r).length) L) := by
  rw [foldl_last_eq_getLast?_getD]
  cases h : L.getLast? with
  | none => exact le_max_left _ _
  | some r =>
    exact (le_listMax (f := fun r => (encRow r).length) (List.mem_of_getLast? h)).trans
      (le_max_right _ _)

private theorem computableInO_lastRowHead :
    ∃ d,
      ComputableInOWithOutput (fun L : List Row => ((L.foldl (fun _ r => r) []).headD none).getD 0)
      (encList encRow) encNat
      (fun L => (encList encRow L).length +
        (L.length + 1) * (listMax (fun r => (encRow r).length) L + 1) ^ d)
      (fun L => (encList encRow L).length +
        (listMax (fun r => (encRow r).length) L + 1) ^ d) := by
  let lMax : Row × List Row → ℕ :=
    fun p => max (encRow p.1).length (listMax (fun r => (encRow r).length) p.2)
  obtain ⟨d, hsf⟩ := ComputableInOWithOutput.streamFold_pair_final (encA := encRow) (encS := encRow)
    (encOut := encNat) (next := Prod.snd) (finish := fun r : Row => (r.headD none).getD 0)
    (by fun_prop) (by polytime [encRow]) (lMax := lMax)
    (fun p j _ => (length_encRow_foldl_last_le (p.2.take j) p.1).trans
      (max_le_max_left _ (listMax_le fun r hr =>
        le_listMax (f := fun r => (encRow r).length) (List.take_subset j p.2 hr))))
    (fun p j hj => (le_listMax (f := fun r => (encRow r).length) (List.getElem_mem hj)).trans
      (le_max_right _ _))
  refine ⟨d, (hsf.comp (((ComputableInOWithOutput.constZero ([] : Row)).prod
    ComputableInOWithOutput.id').weaken
      (T' := fun L => (encList encRow L).length) (S' := fun L => (encList encRow L).length)
      (by bigO) (by bigO))).mono_le (fun L => ?_) (fun L => ?_)⟩
  all_goals simp [lMax, encRow]

/-! ### Full DP iteration and semantic equivalence -/

private def row0 (D : List (List ℕ)) : Row :=
  (List.range D.length).map fun t => some (dist D 0 t)

private def noneRow (len : ℕ) : Row :=
  List.replicate len none

private def doubleStep (p : List Row × List Row) : List Row × List Row :=
  (p.1 ++ p.2, p.2 ++ p.2)

private def initTable (D : List (List ℕ)) : List Row :=
  (doubleStep^[D.length - 1] ([row0 D], [noneRow D.length])).1

private theorem iterate_doubleStep (a b : Row) (k : ℕ) :
    (doubleStep^[k] ([a], [b])).1 = [a] ++ List.replicate (2 ^ k - 1) b ∧
      (doubleStep^[k] ([a], [b])).2 = List.replicate (2 ^ k) b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', doubleStep, ih.1, ih.2]
    have := @Nat.one_le_two_pow k
    refine ⟨?_, by rw [← List.replicate_add, Nat.pow_succ, Nat.mul_two]⟩
    rw [List.append_assoc, ← List.replicate_add, show 2 ^ k - 1 + 2 ^ k = 2 ^ (k + 1) - 1 by
      rw [Nat.pow_succ, Nat.mul_two]
      omega]

/-- Distance matrix and active pass-vertex counter retained across Held–Karp passes. -/
private structure HKParam where
  /-- Distance matrix of the TSP instance. -/
  dist : List (List ℕ)
  /-- Current pass vertex index modulo `n`. -/
  vertex : ℕ

/-- Frame the binary distance matrix before the unary vertex counter. -/
private enc_structure encHKParam : HKParam where
  dist : (encList (encList encNat)),
  vertex : encUnary

/-- Full Held–Karp streaming-loop state pairing fixed/counter parameters with the DP table. -/
private structure HKState where
  /-- Distance matrix and active vertex counter. -/
  param : HKParam
  /-- Current DP table of `2 ^ n` subset rows. -/
  table : List Row

private instance : Inhabited HKState := ⟨⟨[], 0⟩, []⟩

/-- Frame the loop parameter header before the encoded DP table. -/
private enc_structure encHKState : HKState where
  param : encHKParam,
  table : (encList encRow)

private def hkInit (x : TSPInstance) : HKState :=
  ⟨⟨x.dist, 0⟩, initTable x.dist⟩

private def hkStep (st : HKState) : HKState :=
  let D := st.param.dist
  let i := st.param.vertex
  let L := st.table
  let n := D.length - 1
  let iNext := if i + 1 = n then 0 else i + 1
  let row := D.getD (i + 1) []
  let LNext := evens L ++ passOddsList (fun r₀ r₁ => relaxRow row (r₀.getD (i + 1) none) r₁) L
  ⟨⟨D, iNext⟩, LNext⟩

private def tmOptCost (x : TSPInstance) : ℕ :=
  let n := x.dist.length - 1
  let fin := (hkStep^[n * n] (hkInit x)).table
  let last := fin.foldl (fun _ r => r) []
  (last.headD none).getD 0

private def tmDecide (x : TSPInstance) : Bool :=
  match x.dist.length with
  | 0 => true
  | _ + 1 => decide (tmOptCost x ≤ x.bound)

private def maxDist (D : List (List ℕ)) : ℕ :=
  listMax (listMax id) D

private theorem dist_le_maxDist (D : List (List ℕ)) (i j : ℕ) :
    dist D i j ≤ maxDist D := by
  unfold dist maxDist
  simp_rw [List.getD_eq_getElem?_getD]
  rcases h1 : D[i]? with _ | row
  · simp
  · rcases h2 : row[j]? with _ | a
    · simp [h2]
    · simpa [h2] using (le_listMax (f := id) (List.mem_of_getElem? h2)).trans
        (le_listMax (f := listMax id) (List.mem_of_getElem? h1))

private theorem maxDist_lt_two_pow (x : TSPInstance) :
    maxDist x.dist < 2 ^ (encTSP x).length := by
  have hpos : 0 < 2 ^ (encTSP x).length := Nat.two_pow_pos _
  suffices h : maxDist x.dist ≤ 2 ^ (encTSP x).length - 1 by omega
  refine listMax_le fun row hrow => listMax_le fun a ha => Nat.le_sub_one_of_lt ?_
  have hlen : (encNat a).length ≤ (encTSP x).length :=
    (length_le_encList_of_mem encNat ha).trans
      ((length_le_encList_of_mem (encList encNat) hrow).trans (encTSP_dist_length_le x))
  have hlt : a < 2 ^ (encNat a).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.lt_size_self a
  exact hlt.trans_le (Nat.pow_le_pow_right (by decide) hlen)

private theorem walkCost_le_mul_maxDist (D : List (List ℕ)) {n : ℕ}
    (a : Fin (n + 1)) (L : List (Fin (n + 1))) (b : Fin (n + 1)) :
    walkCost (fun i j : Fin (n + 1) => dist D i j) a L b ≤ (L.length + 1) * maxDist D := by
  induction L generalizing a with
  | nil => simpa [walkCost] using dist_le_maxDist D a b
  | cons x L ih =>
    simp only [walkCost, List.length_cons]
    nlinarith only [dist_le_maxDist D a x, ih x]

private def ValidFun (D : List (List ℕ)) (n : ℕ) (G : Finset (Fin n) → Row) : Prop :=
  ∀ S : Finset (Fin n), (G S).length = n + 1 ∧
    ∀ t : Fin (n + 1), ∀ v, (G S).getD t.val none = some v →
      v ∈ walkCosts (fun i j : Fin (n + 1) => dist D i j) S t

private def StageComplete (D : List (List ℕ)) (n r : ℕ) (G : Finset (Fin n) → Row) : Prop :=
  ValidFun D n G ∧ ∀ S : Finset (Fin n), S.card ≤ r → ∀ t : Fin (n + 1),
    ∃ v, (G S).getD t.val none = some v ∧
      IsLeast (walkCosts (fun i j : Fin (n + 1) => dist D i j) S t) v

private theorem validFun_pass {D : List (List ℕ)} {n i : ℕ} (hi : i < n)
    {G : Finset (Fin n) → Row} (hG : ValidFun D n G) :
    let G' : Finset (Fin n) → Row := fun S =>
      if ⟨i, hi⟩ ∈ S then
        relaxRow (D.getD (i + 1) []) ((G (S.erase ⟨i, hi⟩)).getD (i + 1) none) (G S)
      else G S
    ValidFun D n G' ∧
      (∀ S : Finset (Fin n), ∀ t : ℕ, ∀ u, (G S).getD t none = some u →
        ∃ v, (G' S).getD t none = some v ∧ v ≤ u) ∧
      (∀ S : Finset (Fin n), ⟨i, hi⟩ ∈ S → ∀ t : Fin (n + 1), ∀ u,
        (G (S.erase ⟨i, hi⟩)).getD (i + 1) none = some u →
        ∃ v, (G' S).getD t.val none = some v ∧ v ≤ u + dist D (i + 1) t.val) := by
  intro G'
  refine ⟨fun S => ?_, fun S t u hu => ?_, fun S hmem t u hu => ?_⟩
  · by_cases hmem : (⟨i, hi⟩ : Fin n) ∈ S
    · simp only [G', hmem, ↓reduceIte]
      refine ⟨(length_relaxRow _ _ _).trans (hG S).1, fun t v hv => ?_⟩
      rw [getD_relaxRow _ _ _ (by rw [(hG S).1]; exact t.isLt)] at hv
      cases hu : (G (S.erase ⟨i, hi⟩)).getD (i + 1) none with
      | none =>
        rw [hu] at hv
        exact (hG S).2 t v hv
      | some u =>
        rw [hu] at hv
        obtain ⟨L', hnd', hL', hu_eq⟩ := (hG (S.erase ⟨i, hi⟩)).2 (⟨i, hi⟩ : Fin n).succ u hu
        have hcand : u + (D.getD (i + 1) []).getD t.val 0 ∈
            walkCosts (fun i j : Fin (n + 1) => dist D i j) S t := by
          refine ⟨L' ++ [⟨i, hi⟩], List.nodup_append.2 ⟨hnd', List.nodup_singleton _,
            fun x hx y hy he => ?_⟩, ?_, ?_⟩
          · rw [he, List.mem_singleton.1 hy] at hx
            exact Finset.notMem_erase _ S (hL' ▸ List.mem_toFinset.2 hx)
          · simp [hL', Finset.insert_erase hmem]
          · rw [List.map_append, List.map_singleton, walkCost_append_singleton, hu_eq]
            rfl
        cases hcur : (G S).getD t.val none with
        | none =>
          rw [hcur] at hv
          exact Option.some.inj hv ▸ hcand
        | some cur =>
          rw [hcur] at hv
          obtain rfl := Option.some.inj hv
          rcases min_cases cur (u + (D.getD (i + 1) []).getD t.val 0) with ⟨he, -⟩ | ⟨he, -⟩
          · exact he.symm ▸ (hG S).2 t cur hcur
          · exact he.symm ▸ hcand
    · simpa only [G', hmem, ↓reduceIte] using hG S
  · by_cases hmem : (⟨i, hi⟩ : Fin n) ∈ S
    · simp only [G', hmem, ↓reduceIte]
      by_cases ht : t < (G S).length
      · rw [getD_relaxRow _ _ _ ht, hu]
        cases (G (S.erase ⟨i, hi⟩)).getD (i + 1) none <;> simp [optMin]
      · rw [List.getD_eq_default _ _ (by omega)] at hu
        cases hu
    · exact ⟨u, by simpa only [G', hmem, ↓reduceIte] using hu, le_rfl⟩
  · simp only [G', hmem, ↓reduceIte]
    rw [getD_relaxRow _ _ _ (by rw [(hG S).1]; exact t.isLt), hu]
    cases (G S).getD t.val none <;> simp [optMin, dist]

private theorem stage_correct {D : List (List ℕ)} {n : ℕ} (hn_eq : D.length = n + 1) (hn : 0 < n)
    (G₀ : Finset (Fin n) → Row) (hG₀ : ValidFun D n G₀)
    (st₀ : HKState) (hst_p : st₀.param = ⟨D, 0⟩)
    (hst_t : st₀.table = List.ofFn fun k : Fin (2 ^ n) => G₀ (setOfMask n 0 k.val))
    (i : ℕ) (hi : i ≤ n) :
    ∃ G : Finset (Fin n) → Row,
      (hkStep^[i] st₀).param = ⟨D, if i = n then 0 else i⟩ ∧
      (hkStep^[i] st₀).table = List.ofFn (fun k : Fin (2 ^ n) => G (setOfMask n i k.val)) ∧
      ValidFun D n G ∧
      (∀ S : Finset (Fin n), ∀ t : ℕ, ∀ u, (G₀ S).getD t none = some u →
        ∃ v, (G S).getD t none = some v ∧ v ≤ u) ∧
      (∀ j < i, ∀ (hj : j < n), ∀ S : Finset (Fin n), ⟨j, hj⟩ ∈ S → ∀ t : Fin (n + 1), ∀ u,
        (G₀ (S.erase ⟨j, hj⟩)).getD (j + 1) none = some u →
          ∃ v, (G S).getD t.val none = some v ∧ v ≤ u + dist D (j + 1) t.val) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  induction i with
  | zero => exact ⟨G₀, by simpa using hst_p, hst_t, hG₀, fun _ _ u hu => ⟨u, hu, le_rfl⟩,
      fun j hj => absurd hj (by omega)⟩
  | succ i ih =>
    obtain ⟨G, hfst, hsnd, hVG, hmono, hdone⟩ := ih (by omega)
    obtain ⟨hVG', hstep_mono, hstep_relax⟩ := validFun_pass hi hVG
    rw [Function.iterate_succ_apply', hkStep]
    simp only [hfst, show i ≠ m + 1 by omega, ↓reduceIte, hsnd, hn_eq, Nat.succ_sub_one]
    refine ⟨_, trivial, ?_, hVG', fun S t u hu => (hmono S t u hu).elim fun _ ⟨hv₁, hle₁⟩ =>
        (hstep_mono S t _ hv₁).imp fun _ h => ⟨h.1, h.2.trans hle₁⟩, fun j hj hjn S hS t u hu => ?_⟩
    · have hpass (t : ℕ) (f : Row → Row → Row) : ∀ g : ℕ → Row,
          evens (List.ofFn fun k : Fin (2 * t) => g k.val) =
            List.ofFn (fun k : Fin t => g (2 * k.val)) ∧
          passOddsList f (List.ofFn fun k : Fin (2 * t) => g k.val) =
            List.ofFn fun k : Fin t => f (g (2 * k.val)) (g (2 * k.val + 1)) :=
        Nat.rec (fun _ => ⟨rfl, rfl⟩) (fun _ iht g => by
          simpa [List.ofFn_succ, evens, streamEvens, passOddsList, pairAdjacent, Nat.mul_add] using
            iht (fun k => g (k + 2))) t
      let g : ℕ → Row := fun k => G (setOfMask (m + 1) i k)
      rw [show List.ofFn (fun k : Fin (2 ^ (m + 1)) => g k.val) =
          List.ofFn (fun k : Fin (2 * 2 ^ m) => g k.val) from
          List.ext_getElem (by simp [pow_succ']) fun _ _ _ => by simp,
        (hpass (2 ^ m) (fun _ _ => []) g).1, (hpass (2 ^ m) _ g).2]
      have hbit (j : Fin (m + 1)) (hj : j.val ≠ i) :
          (if i < j.val then j.val - (i + 1) else j.val + (m + 1) - (i + 1)) < m ∧
          (if i ≤ j.val then j.val - i else j.val + (m + 1) - i) =
            (if i < j.val then j.val - (i + 1) else j.val + (m + 1) - (i + 1)) + 1 := by
        split_ifs <;> omega
      have hmask (b : Bool) (k : ℕ) (hk : k < 2 ^ m) :
          setOfMask (m + 1) i (2 * k + b.toNat) =
            setOfMask (m + 1) (i + 1) (if b then 2 ^ m + k else k) := Finset.ext fun j => by
        by_cases hj : j.val = i
        · cases b <;> simp [setOfMask, hj, show i + (m + 1) - (i + 1) = m by omega,
            Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hk]
        · cases b <;> simp [setOfMask, (hbit j hj).2, Nat.testBit_add_one,
            show (2 * k + 1) / 2 = k by omega, Nat.testBit_two_pow_add_gt (hbit j hj).1]
      refine List.ext_getElem (by simp [pow_succ', Nat.two_mul]) fun k hk₁ hk₂ => ?_
      simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn]
      by_cases hlt : k < 2 ^ m <;> simp only [hlt, ↓reduceDIte]
      · rw [← show setOfMask (m + 1) i (2 * k) = setOfMask (m + 1) (i + 1) k by
          simpa using hmask false k hlt]
        simp [setOfMask, g]
      · set k' := k - 2 ^ m
        rw [← show setOfMask (m + 1) i (2 * k' + 1) = setOfMask (m + 1) (i + 1) k by
            simpa [show 2 ^ m + k' = k by omega] using hmask true k'
              (by simp only [List.length_ofFn, pow_succ', two_mul] at hk₂; omega),
          show (setOfMask (m + 1) i (2 * k' + 1)).erase ⟨i, hi⟩ = setOfMask (m + 1) i (2 * k') from
            Finset.ext fun j => by
              by_cases hj : j.val = i
              · simp [setOfMask, hj, Fin.ext_iff]
              · simp [setOfMask, hj, Fin.ext_iff, (hbit j hj).2, Nat.testBit_add_one,
                  show (2 * k' + 1) / 2 = k' by omega]]
        simp [setOfMask, g]
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hjlt | rfl
      · exact (hdone j hjlt hjn S hS t u hu).elim fun _ ⟨hv₁, hle₁⟩ =>
          (hstep_mono S t.val _ hv₁).imp fun _ h => ⟨h.1, h.2.trans hle₁⟩
      · exact (hmono (S.erase ⟨j, hjn⟩) (j + 1) u hu).elim fun _ ⟨hu₁, hle₁⟩ =>
          (hstep_relax S hS t _ hu₁).imp fun _ h => ⟨h.1, h.2.trans (Nat.add_le_add_right hle₁ _)⟩

private theorem stage_complete_succ {D : List (List ℕ)} {n r : ℕ} (_hn : 0 < n)
    (G₀ : Finset (Fin n) → Row) (hG₀ : StageComplete D n r G₀)
    (G_end : Finset (Fin n) → Row) (hVG : ValidFun D n G_end)
    (hmono : ∀ S : Finset (Fin n), ∀ t : ℕ, ∀ u, (G₀ S).getD t none = some u →
      ∃ v, (G_end S).getD t none = some v ∧ v ≤ u)
    (hdone : ∀ j < n, ∀ (hj : j < n), ∀ S : Finset (Fin n), ⟨j, hj⟩ ∈ S → ∀ t : Fin (n + 1), ∀ u,
      (G₀ (S.erase ⟨j, hj⟩)).getD (j + 1) none = some u →
        ∃ v, (G_end S).getD t.val none = some v ∧ v ≤ u + dist D (j + 1) t.val) :
    StageComplete D n (r + 1) G_end := by
  refine ⟨hVG, fun S hS t => ?_⟩
  rcases Nat.lt_or_eq_of_le hS with hlt | heq
  · obtain ⟨u, hu, hu_least⟩ := hG₀.2 S (Nat.lt_succ_iff.1 hlt) t
    obtain ⟨v, hv, hvu⟩ := hmono S t.val u hu
    exact ⟨v, hv, (hVG S).2 t v hv, fun w hw => hvu.trans (hu_least.2 hw)⟩
  · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    obtain ⟨u₀, hu₀, -⟩ := hG₀.2 (S.erase a₀) (by simp [Finset.card_erase_of_mem ha₀, heq]) a₀.succ
    obtain ⟨v, hv, -⟩ := hdone a₀.val a₀.isLt a₀.isLt S ha₀ t u₀ hu₀
    refine ⟨v, hv, (hVG S).2 t v hv, ?_⟩
    rintro w ⟨L, hLnd, hLset, rfl⟩
    have hLne : L ≠ [] := fun h => Finset.ne_empty_of_mem ha₀ (by simpa [h] using hLset.symm)
    let j := L.getLast hLne
    have hLsplit : L = L.dropLast ++ [j] := (List.dropLast_append_getLast hLne).symm
    have hnd_split := List.nodup_append.1 (hLsplit ▸ hLnd)
    have hj_mem : j ∈ S := hLset ▸ List.mem_toFinset.2 (List.getLast_mem hLne)
    have hL'_set : L.dropLast.toFinset = S.erase j := by
      rw [← hLset, hLsplit]
      simp [Finset.erase_insert (mt List.mem_toFinset.1
        fun h => hnd_split.2.2 j h j List.mem_cons_self rfl)]
    have hcard_er' : (S.erase j).card ≤ r := by simp [Finset.card_erase_of_mem hj_mem, heq]
    obtain ⟨u, hu, hu_least⟩ := hG₀.2 (S.erase j) hcard_er' j.succ
    obtain ⟨v', hv', hle_v'⟩ := hdone j.val j.isLt j.isLt S hj_mem t u hu
    obtain rfl := Option.some.inj (hv.symm.trans hv')
    conv_rhs => rw [hLsplit]
    simp only [List.map_append, List.map_cons, List.map_nil, walkCost_append_singleton,
      Fin.val_succ]
    exact hle_v'.trans (Nat.add_le_add_right (hu_least.2 ⟨L.dropLast, hnd_split.1, hL'_set, rfl⟩) _)

private theorem hkStep_invariant (x : TSPInstance) {n : ℕ} (hn_eq : x.dist.length = n + 1) :
    (∃ G_end : Finset (Fin n) → Row,
      (hkStep^[n * n] (hkInit x)).table =
        List.ofFn (fun k : Fin (2 ^ n) => G_end (setOfMask n 0 k.val)) ∧
      StageComplete x.dist n n G_end) ∧
    (∀ k ≤ n * n, ∃ G : Finset (Fin n) → Row,
      (hkStep^[k] (hkInit x)).param = ⟨x.dist, k % n⟩ ∧
      (hkStep^[k] (hkInit x)).table =
        List.ofFn (fun m : Fin (2 ^ n) => G (setOfMask n (k % n) m.val)) ∧
      ValidFun x.dist n G) := by
  let G₀ : Finset (Fin n) → Row := fun S => if S = ∅ then row0 x.dist else noneRow (n + 1)
  have hrow0 (t : Fin (n + 1)) : (row0 x.dist).getD t.val none = some (dist x.dist 0 t.val) := by
    simp [row0, List.getD_eq_getElem?_getD,
      List.getElem?_range (show t.val < x.dist.length by omega)]
  have hStage0 : StageComplete x.dist n 0 G₀ := by
    refine ⟨fun S => ⟨by by_cases hS : S = ∅ <;> simp [G₀, hS, row0, noneRow, hn_eq],
      fun t v hv => ?_⟩, fun S hS t => ?_⟩
    · rcases eq_or_ne S ∅ with rfl | hS
      · simp only [G₀, ↓reduceIte, hrow0, Option.some.injEq] at hv
        exact hv ▸ ⟨[], List.nodup_nil, rfl, rfl⟩
      · simp [G₀, hS, noneRow, List.getD_eq_getElem?_getD, t.isLt] at hv
    · obtain rfl : S = ∅ := Finset.card_eq_zero.1 (by omega)
      exact ⟨dist x.dist 0 t.val, by simp only [G₀, ↓reduceIte, hrow0], isLeast_walkCosts_empty _ t⟩
  have hinit :
      hkInit x = ⟨⟨x.dist, 0⟩, List.ofFn fun k : Fin (2 ^ n) => G₀ (setOfMask n 0 k.val)⟩ := by
    rw [hkInit, initTable, hn_eq, Nat.succ_sub_one, (iterate_doubleStep _ _ n).1]
    refine congrArg (HKState.mk _) (List.ext_getElem (by
      simp [Nat.sub_add_cancel (@Nat.one_le_two_pow n)]) fun k hk₁ hk₂ => ?_)
    cases k with
    | zero => simp [G₀, setOfMask]
    | succ k =>
      have hne : setOfMask n 0 (k + 1) ≠ ∅ := fun h =>
        Nat.succ_ne_zero k (Nat.eq_of_testBit_eq fun j => by
          by_cases hj : j < n
          · simpa [setOfMask] using show (⟨j, hj⟩ : Fin n) ∉ setOfMask n 0 (k + 1) by simp [h]
          · rw [Nat.testBit_lt_two_pow ((List.length_ofFn ▸ hk₂).trans_le
              (Nat.pow_le_pow_right (by decide) (by omega))), Nat.zero_testBit])
      simp [G₀, hne]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨⟨G₀, congrArg HKState.table hinit, hStage0⟩, fun k hk => ?_⟩
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact ⟨G₀, congrArg HKState.param hinit, congrArg HKState.table hinit, hStage0.1⟩
  · have hstage : ∀ r ≤ n, ∃ G_r : Finset (Fin n) → Row,
        (hkStep^[r * n] (hkInit x)).param = ⟨x.dist, 0⟩ ∧
        (hkStep^[r * n] (hkInit x)).table =
          List.ofFn (fun m : Fin (2 ^ n) => G_r (setOfMask n 0 m.val)) ∧
        StageComplete x.dist n r G_r := by
      intro r hr
      induction r with
      | zero => exact ⟨G₀, by simpa using congrArg HKState.param hinit,
          by simpa using congrArg HKState.table hinit, hStage0⟩
      | succ r ih =>
        obtain ⟨G_r, h1, h2, hSr⟩ := ih (by omega)
        obtain ⟨G_end, hp, ht, hVG, hmono, hdone⟩ :=
          stage_correct hn_eq hn_pos G_r hSr.1 _ h1 h2 n le_rfl
        simp only [↓reduceIte, show ∀ k, setOfMask n n k = setOfMask n 0 k from fun _ =>
          Finset.ext fun j => by simp [setOfMask, Nat.not_le.2 j.isLt]] at hp ht
        rw [show (r + 1) * n = n + r * n by ring, Function.iterate_add_apply]
        exact ⟨G_end, hp, ht, stage_complete_succ hn_pos G_r hSr G_end hVG hmono hdone⟩
    refine ⟨let ⟨G_end, _, h2, hSn⟩ := hstage n le_rfl; ⟨G_end, h2, hSn⟩, fun k hk => ?_⟩
    have hi_lt : k % n < n := Nat.mod_lt k hn_pos
    have hdiv_mod : k % n + k / n * n = k :=
      (Nat.add_comm _ _).trans (Nat.mul_comm n (k / n) ▸ Nat.div_add_mod k n)
    have hr_le : k / n ≤ n :=
      Nat.le_of_mul_le_mul_right ((Nat.le_add_left _ (k % n)).trans (hdiv_mod.symm ▸ hk)) hn_pos
    obtain ⟨G_r, h1, h2, hSr⟩ := hstage (k / n) hr_le
    obtain ⟨G, hp, ht, hVG, -⟩ :=
      stage_correct hn_eq hn_pos G_r hSr.1 _ h1 h2 (k % n) hi_lt.le
    simp only [hi_lt.ne, ↓reduceIte] at hp
    rw [show hkStep^[k] (hkInit x) = hkStep^[k % n] (hkStep^[k / n * n] (hkInit x)) by
      rw [← Function.iterate_add_apply, hdiv_mod]]
    exact ⟨G, hp, ht, hVG⟩

private theorem tmOptCost_eq_heldKarp (x : TSPInstance) {n : ℕ} (hn : x.dist.length = n + 1) :
    tmOptCost x = heldKarp (fun i j : Fin (n + 1) => dist x.dist i j) := by
  dsimp only [tmOptCost]
  rw [hn, Nat.succ_sub_one]
  obtain ⟨⟨G, h2, hSn⟩, -⟩ := hkStep_invariant x hn
  rw [h2, foldl_last_eq_getLast?_getD, List.getLast?_eq_getElem?]
  have hlt : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos
  have huniv : setOfMask n 0 (2 ^ n - 1) = Finset.univ := by
    ext j
    simp [setOfMask]
  rw [List.length_ofFn, List.getElem?_eq_getElem (by simp), List.getElem_ofFn,
    Option.getD_some, huniv]
  obtain ⟨v, hv, hv_least⟩ := hSn.2 Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]) 0
  rw [Fin.val_zero, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?] at hv
  rw [List.headD_eq_head?_getD, hv, Option.getD_some]
  exact hv_least.unique (isLeast_heldKarp _)

private theorem tmDecide_eq_heldKarpDecide (x : TSPInstance) :
    tmDecide x = heldKarpDecide x := by
  unfold tmDecide heldKarpDecide
  cases h : x.dist.length with
  | zero => rfl
  | succ n =>
    simp only [tmOptCost_eq_heldKarp x h]

private theorem length_dist_le (x : TSPInstance) : x.dist.length ≤ (encTSP x).length :=
  (length_le_length_encList _ _).trans (encTSP_dist_length_le x)

private theorem computableInO_weaken_symm {α β : Type*} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {T T' : α → ℕ}
    (h : ComputableInOWithOutput f encIn encOut T T) (hT : T ≼ T') :
    ComputableInOWithOutput f encIn encOut T' T' :=
  h.weaken hT hT

/-- Exponential-polynomial resource bound `2 ^ (n - 1) * (|encTSP x| + 1) ^ e`. -/
private abbrev expPoly (e : ℕ) (x : TSPInstance) : ℕ :=
  2 ^ (x.dist.length - 1) * ((encTSP x).length + 1) ^ e

private theorem expPoly_pos (e : ℕ) (x : TSPInstance) : 1 ≤ expPoly e x :=
  Nat.mul_le_mul Nat.one_le_two_pow (Nat.one_le_pow _ _ (Nat.succ_pos _))

/-- The bounds `expPoly a` grow with the exponent `a`. -/
private theorem bigO_expPoly_mono {a b : ℕ} (h : a ≤ b) : expPoly a ≼ expPoly b :=
  .of_le fun _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)

/-- A polynomial `(|x| + 1) ^ a` is within `expPoly b` for `a ≤ b`. -/
private theorem bigO_pow_expPoly {a b : ℕ} (h : a ≤ b) :
    (fun x : TSPInstance => ((encTSP x).length + 1) ^ a) ≼ expPoly b :=
  (BigOLe.of_le fun _ => Nat.le_mul_of_pos_left _ Nat.one_le_two_pow).trans (bigO_expPoly_mono h)

/-- The input length `|x|` is within `expPoly e` for `1 ≤ e`. -/
private theorem bigO_length_expPoly {e : ℕ} (he : 1 ≤ e) :
    (fun x : TSPInstance => (encTSP x).length) ≼ expPoly e :=
  (BigOLe.of_le fun _ => by simp).trans (bigO_pow_expPoly he)

/-- A product `p x * (f x) ^ d` with `p x ≤ kp * 2 ^ (n - 1)` and `f x ≤ kf * (|x| + 1) ^ a`
is within `expPoly e` whenever `a * d ≤ e`. -/
private theorem bigO_mul_pow_expPoly_of_le {p f : TSPInstance → ℕ} {kp kf a d e : ℕ}
    (hp : ∀ x, p x ≤ kp * 2 ^ (x.dist.length - 1))
    (hf : ∀ x, f x ≤ kf * ((encTSP x).length + 1) ^ a) (h : a * d ≤ e) :
    (fun x => p x * (f x) ^ d) ≼ expPoly e :=
  ⟨kp * kf ^ d, fun x => by
    calc p x * (f x) ^ d
        ≤ kp * 2 ^ (x.dist.length - 1) * (kf * ((encTSP x).length + 1) ^ a) ^ d :=
          Nat.mul_le_mul (hp x) (Nat.pow_le_pow_left (hf x) d)
      _ = kp * kf ^ d * (2 ^ (x.dist.length - 1) * ((encTSP x).length + 1) ^ (a * d)) := by
          rw [mul_pow, ← pow_mul]
          ring
      _ ≤ kp * kf ^ d * (expPoly e x + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ_of_le
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)))⟩

/-- A power `(f x) ^ d` with `f x ≤ k * (|x| + 1) ^ a` is within `expPoly e` for `a * d ≤ e`. -/
private theorem bigO_pow_expPoly_of_le {f : TSPInstance → ℕ} {k a d e : ℕ}
    (hf : ∀ x, f x ≤ k * ((encTSP x).length + 1) ^ a) (h : a * d ≤ e) :
    (fun x => (f x) ^ d) ≼ expPoly e := by
  simpa only [one_mul] using bigO_mul_pow_expPoly_of_le (p := fun _ => 1) (kp := 1)
    (fun _ => by simpa using Nat.one_le_two_pow) hf h

/-- Iterate a `ComputableInOWithOutput` step function `cnt x` times on a `TSPInstance` when the
iteration count is polynomially bounded (`cnt x + 1 ≤ (|encTSP x| + 1) ^ a`) and the per-step cost
and intermediate state encodings are bounded by `expPoly`. -/
private theorem computableInO_iterate_expPoly {β : Type} [Inhabited β] {encB : β ↪ List Bool}
    {cnt : TSPInstance → ℕ} {init : TSPInstance → β} {step : β → β}
    {Tn Ti R B : TSPInstance → ℕ} {Ts : β → ℕ} {e₀ a : ℕ}
    (hcnt : ComputableInOWithOutput cnt encTSP encNat Tn Tn)
    (hinit : ComputableInOWithOutput init encTSP encB Ti Ti)
    (hstep : ComputableInOWithOutput step encB encB Ts Ts)
    (hTn : Tn ≼ expPoly e₀) (hTi : Ti ≼ expPoly e₀)
    (hR_bigO : R ≼ expPoly e₀) (hB_bigO : B ≼ expPoly e₀)
    (hcnt_le : ∀ x, cnt x + 1 ≤ ((encTSP x).length + 1) ^ a)
    (hround : ∀ x, ∀ k ≤ cnt x, Ts (step^[k] (init x)) ≤ R x)
    (hstate : ∀ x, ∀ k ≤ cnt x, (encB (step^[k] (init x))).length ≤ B x) :
    ∃ e, ComputableInOWithOutput (fun x => step^[cnt x] (init x)) encTSP encB
      (expPoly e) (expPoly e) := by
  let e := max e₀ (2 * a)
  have he0 := bigO_expPoly_mono (a := e₀) (b := e) (by omega)
  have he0' := bigO_expPoly_mono (a := e₀) (b := e + a) (by omega)
  have hMN := bigO_expPoly_mono (a := e) (b := e + a) (by omega)
  have hnat (x : TSPInstance) : (encNat (cnt x)).length ≤ ((encTSP x).length + 1) ^ a :=
    (length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self).trans ((Nat.le_succ _).trans (hcnt_le x))
  have hcnt_len : (fun x => (encNat (cnt x)).length) ≼ expPoly e :=
    (BigOLe.of_le hnat).trans (bigO_pow_expPoly (by omega))
  have hcnt_sq : (fun x => ((encNat (cnt x)).length + 1) ^ 2) ≼ expPoly e :=
    bigO_pow_expPoly_of_le (k := 2) (a := a) (d := 2)
      (fun x => by
        linarith only [hnat x, Nat.one_le_pow a ((encTSP x).length + 1) (Nat.succ_pos _)])
      (by omega)
  have hprod : (fun x => (cnt x + 1) * (R x + B x + ((encNat (cnt x)).length + 1) ^ 2)) ≼
      expPoly (e + a) :=
    (BigOLe.mul_left (fun x => cnt x + 1) (by bigO : _ ≼ expPoly e) (expPoly_pos e)).trans_le
      fun x => (Nat.mul_le_mul_right _ (hcnt_le x)).trans (by
        simp only [expPoly]
        rw [← mul_assoc, mul_comm (((encTSP x).length + 1) ^ a), mul_assoc, ← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  exact ⟨e + a, (ComputableInOWithOutput.iterate hcnt hinit hstep hround hround hstate).weaken
    (by bigO) (by bigO)⟩

private theorem mod_le_encTSP_length {x : TSPInstance} {n k : ℕ} (hx : x.dist.length = n + 1)
    (hk : k ≤ n * n) : k % n ≤ (encTSP x).length := by
  have := hx ▸ length_dist_le x
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [Nat.eq_zero_of_le_zero hk]
  · exact (Nat.mod_lt k hn_pos).le.trans (by omega)

/-- Uniform size bounds on an intermediate state of the Held–Karp Turing-machine loop. -/
private structure HKIterBound (x : TSPInstance) (st : HKState) : Prop where
  tableLen : st.table.length ≤ 2 ^ (x.dist.length - 1)
  rowLen : ∀ r ∈ st.table, (encRow r).length ≤ 4 * ((encTSP x).length + 1) ^ 2
  distLen : (encList (encList encNat) st.param.dist).length ≤ (encTSP x).length
  idxLen : (encUnary st.param.vertex).length ≤ (encTSP x).length
  stateLen : (encHKState st).length ≤ 16 * expPoly 2 x

private theorem hkIterBound (x : TSPInstance) {k : ℕ}
    (hk : k ≤ (x.dist.length - 1) * (x.dist.length - 1)) :
    HKIterBound x (hkStep^[k] (hkInit x)) := by
  cases hx : x.dist.length with
  | zero =>
    obtain rfl : k = 0 := by simpa [hx] using hk
    rw [Function.iterate_zero_apply, show hkInit x = ⟨⟨[], 0⟩, [[]]⟩ by
      simp [hkInit, initTable, List.length_eq_zero_iff.1 hx, row0]]
    have hlen : (encHKState ⟨⟨[], 0⟩, ([[]] : List Row)⟩).length ≤ 12 := by
      simp [encHKState_apply, encHKStateFields, encHKParam_apply, encHKParamFields, encProd_apply,
        encList_cons, encList_nil, encUnary_apply, Cslib.Encoding.delimit, encRow]
    exact ⟨by simp [hx], fun r hr => by simp [List.mem_singleton.1 hr, encRow], by simp,
      by simp [encUnary_apply], by linarith only [hlen, expPoly_pos 2 x]⟩
  | succ n =>
    rw [hx, Nat.add_sub_cancel] at hk
    set st := hkStep^[k] (hkInit x)
    obtain ⟨G, h1, h2, hVG⟩ := (hkStep_invariant x hx).2 k hk
    have hlen_st2 : st.table.length = 2 ^ n := by rw [h2, List.length_ofFn]
    have hrow_len : ∀ r ∈ st.table, (encRow r).length ≤ 4 * ((encTSP x).length + 1) ^ 2 := by
      intro r hr
      obtain ⟨idx, rfl⟩ := List.mem_ofFn.1 (h2 ▸ hr)
      obtain ⟨hGS_len, hGS_val⟩ := hVG (setOfMask n (k % n) idx.val)
      have hn_le_L : n + 1 ≤ (encTSP x).length := hx ▸ length_dist_le x
      have hrow := hGS_len ▸ length_encList_le (encSilentOption encNat)
        (G (setOfMask n (k % n) idx.val)) (b := 2 * (encTSP x).length + 1) fun o ho => by
          rcases o with _ | v
          · simp
          · obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.1 ho
            obtain ⟨L, hLnd, hLset, rfl⟩ :=
              hGS_val ⟨j, hGS_len ▸ hj⟩ v (by rw [List.getD_eq_getElem _ _ hj, hj_eq])
            have hL_len : L.length ≤ n :=
              ((List.toFinset_card_of_nodup hLnd).symm.trans (congrArg Finset.card hLset)).trans_le
                ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
            have := length_encNat_le_of_lt_two_pow (p := 2 * (encTSP x).length) (by
              rw [two_mul, pow_add]
              exact ((walkCost_le_mul_maxDist x.dist 0 (L.map Fin.succ) ⟨j, hGS_len ▸ hj⟩).trans
                (Nat.mul_le_mul_right _ (by simp only [List.length_map]; omega))).trans_lt
                (Nat.mul_lt_mul_of_lt_of_lt (hn_le_L.trans_lt Nat.lt_two_pow_self)
                  (maxDist_lt_two_pow x)))
            enc_len
      nlinarith only [hrow, hn_le_L]
    have htab_len : (encList encRow st.table).length ≤
        2 ^ n * (8 * ((encTSP x).length + 1) ^ 2 + 2) + 1 :=
      (hlen_st2 ▸ length_encList_le encRow st.table hrow_len).trans
        (by nlinarith only [@Nat.one_le_two_pow n])
    have hdist_le := encTSP_dist_length_le x
    have hmod_le := mod_le_encTSP_length hx hk
    refine ⟨by rw [hx, Nat.add_sub_cancel]; exact hlen_st2.le, hrow_len,
      by rw [h1]; exact hdist_le, by enc_len [st, h1], ?_⟩
    have hst_len : (encHKState st).length ≤
        2 ^ n * (8 * ((encTSP x).length + 1) ^ 2 + 2) + 6 * ((encTSP x).length + 1) := by
      enc_len [encHKState_apply, encHKStateFields, encHKParam_apply, encHKParamFields, st, h1]
        at htab_len ⊢
    simp only [expPoly, hx, Nat.add_sub_cancel]
    nlinarith only [hst_len, Nat.le_self_pow two_ne_zero ((encTSP x).length + 1),
      Nat.one_le_pow 2 ((encTSP x).length + 1) (Nat.succ_pos _), @Nat.one_le_two_pow n]

private theorem computableInPolyTime_citiesSubOne :
    ComputableInPolyTime (fun x : TSPInstance => x.dist.length - 1) encTSP encNat := by
  polytime

private theorem computableInO_hkInit :
    ∃ d, ComputableInOWithOutput hkInit encTSP encHKState (expPoly d) (expPoly d) := by
  obtain ⟨di, hi⟩ := ((by polytime [row0, dist, encRow] : ComputableInPolyTime
      (fun x : TSPInstance => [row0 x.dist]) encTSP (encList encRow)).prod
    (by polytime [noneRow, encRow] : ComputableInPolyTime
      (fun x : TSPInstance => [noneRow x.dist.length]) encTSP
        (encList encRow))).exists_computableInO_pow
  obtain ⟨dn, hn⟩ := computableInPolyTime_citiesSubOne.exists_computableInO_pow
  obtain ⟨dd, hd_inO⟩ := (by fun_prop : ComputableInPolyTime TSPInstance.dist encTSP
    (encList (encList encNat))).exists_computableInO_pow
  have hstep : ComputableInOWithOutput doubleStep
      (encProd (encList encRow) (encList encRow)) (encProd (encList encRow) (encList encRow))
      (fun p => (encProd (encList encRow) (encList encRow) p).length)
      (fun p => (encProd (encList encRow) (encList encRow) p).length) :=
    computableInO_weaken_symm (by unfold doubleStep; fun_prop) ⟨4, fun p => by enc_len⟩
  let B : TSPInstance → ℕ := fun x => 64 * expPoly 2 x
  have hB : ∀ x k, k ≤ x.dist.length - 1 →
      (encProd (encList encRow) (encList encRow)
        (doubleStep^[k] ([row0 x.dist], [noneRow x.dist.length]))).length ≤ B x := by
    intro x k hk
    have hrow0_len : (encRow (row0 x.dist)).length ≤ 3 * ((encTSP x).length + 1) ^ 2 := by
      have h1 := length_encList_le (encSilentOption encNat) (row0 x.dist)
        (b := (encTSP x).length + 1) fun o ho => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 ho
        have := length_encNat_le_of_lt_two_pow
          ((dist_le_maxDist x.dist 0 t).trans_lt (maxDist_lt_two_pow x))
        enc_len
      simp only [row0, List.length_map, List.length_range] at h1
      dsimp only [encRow, row0]
      nlinarith only [h1, length_dist_le x]
    have hnone_len : (encRow (noneRow x.dist.length)).length ≤ (encTSP x).length := by
      simpa [encRow, noneRow, length_encList, encSilentOption_none] using length_dist_le x
    have hbd (L : List Row) (hlen : L.length = 2 ^ k)
        (hmem : ∀ r ∈ L, r = row0 x.dist ∨ r = noneRow x.dist.length) :
        (encList encRow L).length ≤ 7 * expPoly 2 x :=
      (hlen ▸ length_encList_le encRow L fun r hr =>
        (hmem r hr).elim (· ▸ hrow0_len) (fun h => h ▸ hnone_len.trans (by
          nlinarith only [Nat.le_self_pow two_ne_zero ((encTSP x).length + 1)]))).trans
        ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk)
          (by linarith only [Nat.one_le_pow 2 ((encTSP x).length + 1) (Nat.succ_pos _)] :
            _ ≤ 7 * ((encTSP x).length + 1) ^ 2)).trans_eq (mul_left_comm _ 7 _))
    set p := doubleStep^[k] ([row0 x.dist], [noneRow x.dist.length])
    have h1 := hbd p.1 (by rw [(iterate_doubleStep _ _ k).1, List.length_append,
        List.length_singleton, List.length_replicate, Nat.add_comm,
        Nat.sub_add_cancel (@Nat.one_le_two_pow k)])
      fun r hr => (by simpa [p, (iterate_doubleStep _ _ k).1] using hr :
        r = row0 x.dist ∨ _ ∧ r = noneRow x.dist.length).imp_right And.right
    have h2 := hbd p.2 (by rw [(iterate_doubleStep _ _ k).2, List.length_replicate])
      fun r hr => Or.inr (List.eq_of_mem_replicate ((iterate_doubleStep _ _ k).2 ▸ hr))
    rw [length_encProd]
    dsimp only [B]
    linarith only [h1, h2, expPoly_pos 2 x]
  let e₀ := max (max di dn) 2
  have hB_bigO : B ≼ expPoly e₀ := (by bigO : B ≼ expPoly 2).trans (bigO_expPoly_mono (by omega))
  obtain ⟨e₁, hit⟩ := computableInO_iterate_expPoly hn hi hstep
    (bigO_pow_expPoly (a := dn) (b := e₀) (by omega))
    (bigO_pow_expPoly (a := di) (b := e₀) (by omega)) hB_bigO hB_bigO
    (a := 1) (fun x => by simpa only [pow_one] using
      Nat.add_le_add_right ((Nat.sub_le _ 1).trans (length_dist_le x)) 1) hB hB
  let e := max (max dd e₁) 1
  have hdd := bigO_pow_expPoly (a := dd) (b := e) (by omega)
  have he1 := bigO_expPoly_mono (a := e₁) (b := e) (by omega)
  have hlen := bigO_length_expPoly (e := e) (by omega)
  exact ⟨e, (encHKState_mk_inO (encHKParam_mk_inO hd_inO (ComputableInOWithOutput.const 0))
    ((ComputableInOWithOutput.fst _ _).comp_linear hit)).weaken (by bigO) (by bigO)⟩

private theorem computableInO_hkStep :
    ∃ d, ComputableInOWithOutput hkStep encHKState encHKState
      (fun st => (encHKState st).length +
        (st.table.length + 1) * ((encList (encList encNat) st.param.dist).length +
          (encUnary st.param.vertex).length +
          listMax (fun r => (encRow r).length) st.table + 1) ^ d)
      (fun st => (encHKState st).length +
        (st.table.length + 1) * ((encList (encList encNat) st.param.dist).length +
          (encUnary st.param.vertex).length +
          listMax (fun r => (encRow r).length) st.table + 1) ^ d) := by
  obtain ⟨de, hev₀⟩ := ComputableInOWithOutput.streamEvens encRow
  have hev := hev₀.mono_le (fun _ => le_rfl)
    (fun L => Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos L.length)) _)
  obtain ⟨do_, hodds⟩ := computableInO_passOdds
  obtain ⟨d₁, hP₁⟩ := (encHKParam_mk_polyTime (by fun_prop)
    (((ComputableInDegree.eq encUnary).computableInPolyTime.comp
      (by fun_prop : ComputableInPolyTime (fun p : HKParam => (p.vertex + 1, p.dist.length - 1))
        encHKParam (encProd encUnary encUnary))).ite_decide (const 0) (by fun_prop)) :
    ComputableInPolyTime
      (fun p : HKParam => ⟨p.dist, if p.vertex + 1 = p.dist.length - 1 then 0 else p.vertex + 1⟩)
      encHKParam encHKParam).exists_computableInO_pow
  obtain ⟨d₂, hP₂⟩ := (encOddParams_mk_polyTime (listGetDWithInput (by fun_prop) (by fun_prop) [])
    (by fun_prop) :
    ComputableInPolyTime
      (fun p : HKParam => (⟨p.dist.getD (p.vertex + 1) [], p.vertex⟩ : OddParams))
      encHKParam encOddParams).exists_computableInO_pow
  have hfull := encHKState_mk_inO (hP₁.comp encHKState_param_inO)
    (ComputableInOWithOutput.listAppend' (hev.comp encHKState_table_inO)
      (hodds.comp ((hP₂.comp encHKState_param_inO).prod encHKState_table_inO)))
  let d := max (max d₁ d₂) (max de do_) + 1
  let M : HKState → ℕ := fun st =>
    (encList (encList encNat) st.param.dist).length + (encUnary st.param.vertex).length +
      listMax (fun r => (encRow r).length) st.table + 1
  let Q : HKState → ℕ := fun st => (encHKState st).length + (st.table.length + 1) * M st ^ d
  have hE : (fun st : HKState => (encHKState st).length) ≼ Q := .of_le fun _ => Nat.le_add_right _ _
  have hL : (fun st : HKState => (encList encRow st.table).length) ≼ Q :=
    (BigOLe.of_le fun st => encHKState_table_length_le st).trans hE
  have hpow {a : HKState → ℕ} {e : ℕ} (he : e ≤ d) (ha : ∀ st, a st ≤ 4 * M st) :
      (fun st => (st.table.length + 1) * (a st) ^ e) ≼ Q :=
    ⟨4 ^ d, fun st =>
      ((Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (ha st) e).trans
        ((Nat.pow_le_pow_right (by simp only [M]; omega) he).trans_eq (mul_pow _ _ _)))).trans_eq
        (mul_left_comm _ _ _)).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ_of_le (Nat.le_add_left _ _)))⟩
  have hpow' {a : HKState → ℕ} {e : ℕ} (he : e ≤ d) (ha : ∀ st, a st ≤ 4 * M st) :
      (fun st => (a st) ^ e) ≼ Q :=
    (BigOLe.of_le fun st => Nat.le_mul_of_pos_left _ (Nat.succ_pos st.table.length)).trans
      (hpow he ha)
  have hodd_le (st : HKState) :
      (encOddParams ⟨st.param.dist.getD (st.param.vertex + 1) [], st.param.vertex⟩).length ≤
        3 * M st := by
    have hg : (encList encNat (st.param.dist.getD (st.param.vertex + 1) [])).length ≤
        (encList (encList encNat) st.param.dist).length := by
      rw [List.getD_eq_getElem?_getD]
      rcases hget : st.param.dist[st.param.vertex + 1]? with _ | row
      · simp
      · exact length_le_encList_of_mem _ (List.mem_of_getElem? hget)
    enc_len [encOddParams_apply, encOddParamsFields, M]
  have hpar (st : HKState) : (encHKParam st.param).length + 1 ≤ 4 * M st := by
    enc_len [encHKParam_apply, encHKParamFields, M]
  have h1 := hpow' (e := d₁) (by omega) hpar
  have h2 := hpow' (e := d₂) (by omega) hpar
  have hev' := hpow (a := fun st => listMax (fun r => (encRow r).length) st.table + 1) (e := de)
    (by omega) fun st => by simp only [M]; omega
  have hodd_pair : (fun st : HKState => (encProd encOddParams (encList encRow)
      (⟨st.param.dist.getD (st.param.vertex + 1) [], st.param.vertex⟩, st.table)).length) ≼ Q :=
    ⟨7, fun st => by
      have := hodd_le st
      have := encHKState_table_length_le st
      have := (Nat.le_self_pow (by omega : d ≠ 0) (M st)).trans
        (Nat.le_mul_of_pos_left _ (by omega : 0 < st.table.length + 1))
      enc_len [Q]⟩
  have hodds' := hpow (a := fun st =>
      (encOddParams ⟨st.param.dist.getD (st.param.vertex + 1) [], st.param.vertex⟩).length +
        listMax (fun r => (encRow r).length) st.table + 1) (e := do_) (by omega) fun st => by
    have := hodd_le st
    simp only [M] at this ⊢
    omega
  exact ⟨d, computableInO_weaken_symm hfull (by dsimp only [Function.comp_def]; bigO)⟩

private theorem computableInO_tmOptCost :
    ∃ e, ComputableInOWithOutput tmOptCost encTSP encNat (expPoly e) (expPoly e) := by
  obtain ⟨dc, hcnt⟩ :=
    (binary_mul' computableInPolyTime_citiesSubOne
      computableInPolyTime_citiesSubOne).exists_computableInO_pow
  obtain ⟨d₀, hinit⟩ := computableInO_hkInit
  obtain ⟨ds, hstep⟩ := computableInO_hkStep
  obtain ⟨dl, hlastHead⟩ := computableInO_lastRowHead
  let B : TSPInstance → ℕ := fun x => 16 * expPoly 2 x
  let R : TSPInstance → ℕ := fun x => B x + 2 * 8 ^ ds * expPoly (2 * ds) x
  have hstep_cost (x : TSPInstance) (k : ℕ) (hk : k ≤ (x.dist.length - 1) * (x.dist.length - 1)) :
      let st := hkStep^[k] (hkInit x)
      (encHKState st).length + (st.table.length + 1) *
        ((encList (encList encNat) st.param.dist).length + (encUnary st.param.vertex).length +
          listMax (fun r => (encRow r).length) st.table + 1) ^ ds ≤ R x := by
    have hb := hkIterBound x hk
    refine Nat.add_le_add hb.stateLen ((Nat.mul_le_mul
      (by linarith only [hb.tableLen, @Nat.one_le_two_pow (x.dist.length - 1)] :
        _ ≤ 2 * 2 ^ (x.dist.length - 1))
      (Nat.pow_le_pow_left (by
          linarith only [hb.distLen, hb.idxLen, listMax_le hb.rowLen,
            Nat.le_self_pow two_ne_zero ((encTSP x).length + 1)] :
        _ ≤ 8 * ((encTSP x).length + 1) ^ 2) ds)).trans_eq ?_)
    simp only [expPoly, Nat.mul_pow, ← pow_mul]
    ring
  let e₀ := max (max dc d₀) (max (2 * ds) 2)
  have h2₀ := bigO_expPoly_mono (a := 2) (b := e₀) (by omega)
  have hds₀ := bigO_expPoly_mono (a := 2 * ds) (b := e₀) (by omega)
  obtain ⟨e₁, hit⟩ := computableInO_iterate_expPoly hcnt hinit hstep
    (bigO_pow_expPoly (a := dc) (b := e₀) (by omega))
    (bigO_expPoly_mono (a := d₀) (b := e₀) (by omega)) (by bigO : R ≼ expPoly e₀)
    (by bigO : B ≼ expPoly e₀) (a := 2)
    (fun x => by
      have : x.dist.length - 1 ≤ (encTSP x).length := (Nat.sub_le _ _).trans (length_dist_le x)
      nlinarith only [this])
    hstep_cost (fun x k hk => (hkIterBound x hk).stateLen)
  let e := max e₁ (max (2 * dl) 2)
  let fin (x : TSPInstance) : HKState :=
    hkStep^[(x.dist.length - 1) * (x.dist.length - 1)] (hkInit x)
  have he1 := bigO_expPoly_mono (a := e₁) (b := e) (by omega)
  have h2 := bigO_expPoly_mono (a := 2) (b := e) (by omega)
  have hst : (fun x => (encHKState (fin x)).length) ≼ expPoly e :=
    (BigOLe.of_le fun x => (hkIterBound x le_rfl).stateLen).trans (by bigO)
  have htab : (fun x => (encList encRow (fin x).table).length) ≼ expPoly e :=
    (BigOLe.of_le fun x => encHKState_table_length_le (fin x)).trans hst
  have hrows : (fun x => ((fin x).table.length + 1) *
      (listMax (fun r => (encRow r).length) (fin x).table + 1) ^ dl) ≼ expPoly e :=
    bigO_mul_pow_expPoly_of_le (kp := 2) (kf := 5) (a := 2)
      (fun x => by
        linarith only [(hkIterBound x le_rfl).tableLen, @Nat.one_le_two_pow (x.dist.length - 1)])
      (fun x => by linarith only [listMax_le (hkIterBound x le_rfl).rowLen,
        Nat.one_le_pow 2 ((encTSP x).length + 1) (Nat.succ_pos _)]) (by omega)
  have hmaxPow : (fun x => (listMax (fun r => (encRow r).length) (fin x).table + 1) ^ dl) ≼
      expPoly e := (BigOLe.of_le fun x => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hrows
  exact ⟨e, (hlastHead.comp (encHKState_table_inO.comp hit)).weaken
    (by dsimp only [Function.comp_def]; bigO) (by dsimp only [Function.comp_def]; bigO)⟩

private theorem length_encNat_tmOptCost_le (x : TSPInstance) :
    (encNat (tmOptCost x)).length ≤ 4 * ((encTSP x).length + 1) ^ 2 + 2 := by
  dsimp only [tmOptCost]
  set fin := (hkStep^[(x.dist.length - 1) * (x.dist.length - 1)] (hkInit x)).table
  have hlast_max :
      (encRow (fin.foldl (fun _ r => r) [])).length ≤ 4 * ((encTSP x).length + 1) ^ 2 :=
    (by simpa [encRow] using length_encRow_foldl_last_le fin [] :
      (encRow (fin.foldl (fun _ r => r) [])).length ≤ _).trans
      (listMax_le (hkIterBound x le_rfl).rowLen)
  rcases hlast : fin.foldl (fun _ r => r) [] with _ | ⟨_ | v, _⟩
  · simp [encNat_apply]
  · simp [encNat_apply]
  · rw [hlast] at hlast_max
    enc_len [encRow, List.headD_cons, Option.getD_some] at hlast_max ⊢

private theorem computableInO_tmDecide :
    ∃ e, ComputableInOWithOutput tmDecide encTSP encBool (expPoly e) (expPoly e) := by
  obtain ⟨dz, hzero⟩ := (ComputableInDegree.unary_isZero.computableInPolyTime.comp
    ((length_list _).comp (by fun_prop : ComputableInPolyTime TSPInstance.dist encTSP
      (encList (encList encNat))))).exists_computableInO_pow
  obtain ⟨e₀, hopt⟩ := computableInO_tmOptCost
  obtain ⟨db, hbound⟩ :=
    (by fun_prop : ComputableInPolyTime TSPInstance.bound encTSP encNat).exists_computableInO_pow
  obtain ⟨dle, hle⟩ := ComputableInPolyTime.binary_le.exists_computableInO_pow
  let e := max (max dz db) (max e₀ (2 * dle)) + 1
  have hz := bigO_pow_expPoly (a := dz) (b := e) (by omega)
  have hb := bigO_pow_expPoly (a := db) (b := e) (by omega)
  have ho := bigO_expPoly_mono (a := e₀) (b := e) (by omega)
  have hL := bigO_length_expPoly (e := e) (by omega)
  have hcmp : (fun x => ((encProd encNat encNat (tmOptCost x, x.bound)).length + 1) ^ dle) ≼
      expPoly e :=
    bigO_pow_expPoly_of_le (k := 15) (a := 2) (d := dle) (fun x => by
      rw [length_encProd]
      linarith only [length_encNat_tmOptCost_le x, encTSP_bound_length_le x,
        Nat.le_self_pow two_ne_zero ((encTSP x).length + 1),
        Nat.one_le_pow 2 ((encTSP x).length + 1) (Nat.succ_pos _)]) (by omega)
  exact ⟨e, computableInO_weaken_symm
    ((hzero.ite (ComputableInOWithOutput.const true) (hle.comp (hopt.prod hbound))).of_enc_eq
      (g := tmDecide) (encC := encBool) fun x => by
        cases hx : x.dist.length <;> simp [tmDecide, hx])
    (by bigO)⟩

end TuringRealization

/-- **`TSP` in exponential time `2 ^ (n - 1) · poly(|encTSP x|)` on multi-tape Turing machines.**
`heldKarpDecide` is computable within time and space
`O(2 ^ (x.dist.length - 1) · (|encTSP x| + 1) ^ e)` for some polynomial exponent `e`. -/
theorem exists_computableInO_heldKarpDecide :
    ∃ e : ℕ,
      Turing.MultiTapeTM.ComputableInOWithOutput heldKarpDecide encTSP Turing.MultiTapeTM.encBool
      (fun x => 2 ^ (x.dist.length - 1) * ((encTSP x).length + 1) ^ e)
      (fun x => 2 ^ (x.dist.length - 1) * ((encTSP x).length + 1) ^ e) := by
  obtain ⟨e, h⟩ := computableInO_tmDecide
  exact ⟨e, h.of_enc_eq fun x =>
    congrArg Turing.MultiTapeTM.encBool (tmDecide_eq_heldKarpDecide x).symm⟩

/-- **`TSP` is in `DTIME(2 ^ (n - 1) · poly(|encTSP x|))`** on multi-tape Turing machines, where
`n = x.dist.length` is the number of cities (`μ x = x.dist.length - 1`, `δ = 1`). -/
theorem decidableInExpTime :
    DecidableInExpTime TSP encTSP (fun x => x.dist.length - 1) 1 := by
  obtain ⟨e, h⟩ := exists_computableInO_heldKarpDecide
  exact DecidableInExpTime.of_computableInO h (fun x => (heldKarpDecide_eq_true_iff x).symm) 1 e
    fun _ => by simp [Real.rpow_natCast]

end Cslib.Complexity.TSP

namespace Cslib.Complexity.HamCycle

open Turing.MultiTapeTM

/-- Deciding `HamCycle` by reducing to `TSP` via `HamCycle.toTSP` and running
`TSP.heldKarpDecide`. -/
theorem heldKarpDecide_toTSP_eq_true_iff (G : Graph) :
    TSP.heldKarpDecide (toTSP G) = true ↔ G ∈ HamCycle :=
  (TSP.heldKarpDecide_eq_true_iff (toTSP G)).trans (toTSP_mem_iff G)

/-- **`HamCycle` in exponential time `2 ^ (n - 1) · poly(|encGraph G|)` on multi-tape Turing
machines**, where `n = G.distinctVertices.length`. -/
theorem exists_computableInO_heldKarpDecide_toTSP :
    ∃ e : ℕ, ComputableInOWithOutput (fun G => TSP.heldKarpDecide (toTSP G)) encGraph encBool
      (fun G => 2 ^ (G.distinctVertices.length - 1) * ((encGraph G).length + 1) ^ e)
      (fun G => 2 ^ (G.distinctVertices.length - 1) * ((encGraph G).length + 1) ^ e) := by
  obtain ⟨e₀, hHK⟩ := TSP.exists_computableInO_heldKarpDecide
  obtain ⟨d, e₁, hdeg⟩ := computableInPolyTime_toTSP.exists_degree
  obtain ⟨c, hlen⟩ := hdeg.2
  refine ⟨d + e₁ * e₀, TSP.computableInO_weaken_symm (hHK.comp hdeg.inO)
    ⟨(c + 1) ^ e₀ + 1, fun G => ?_⟩⟩
  dsimp only
  set L := (encGraph G).length + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hpow2 : 2 ^ ((toTSP G).dist.length - 1) ≤ 2 ^ (G.distinctVertices.length - 1) :=
    Nat.pow_le_pow_right (by decide) (by unfold toTSP; split_ifs <;> simp)
  have hM : (encTSP (toTSP G)).length + 1 ≤ (c + 1) * L ^ e₁ := by
    have h1 : (encTSP (toTSP G)).length ≤ c * L ^ e₁ := hlen G
    nlinarith only [h1, Nat.one_le_pow e₁ L hL]
  set M := 2 ^ (G.distinctVertices.length - 1) * L ^ (d + e₁ * e₀)
  have hexp : 2 ^ ((toTSP G).dist.length - 1) * ((encTSP (toTSP G)).length + 1) ^ e₀ ≤
      (c + 1) ^ e₀ * M :=
    (Nat.mul_le_mul hpow2 (Nat.pow_le_pow_left hM e₀)).trans <|
      (by rw [mul_pow, ← pow_mul, mul_left_comm] :
        _ = (c + 1) ^ e₀ * (2 ^ (G.distinctVertices.length - 1) * L ^ (e₁ * e₀))).trans_le
        (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (Nat.le_add_left _ _))))
  have hd : L ^ d ≤ M :=
    (Nat.pow_le_pow_right hL (Nat.le_add_right _ _)).trans
      (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
  exact ((Nat.add_le_add hd hexp).trans_eq
    (by ring : M + (c + 1) ^ e₀ * M = ((c + 1) ^ e₀ + 1) * M)).trans
    (Nat.mul_le_mul_left _ (Nat.le_succ M))

/-- **`HamCycle` is in `DTIME(2 ^ (n - 1) · poly(|encGraph G|))`** on multi-tape Turing machines,
where `n = G.distinctVertices.length` (`μ G = G.distinctVertices.length - 1`, `δ = 1`). -/
theorem decidableInExpTime :
    DecidableInExpTime HamCycle encGraph (fun G => G.distinctVertices.length - 1) 1 := by
  obtain ⟨e, h⟩ := exists_computableInO_heldKarpDecide_toTSP
  exact DecidableInExpTime.of_computableInO h (fun G => (heldKarpDecide_toTSP_eq_true_iff G).symm)
    1 e fun _ => by simp [Real.rpow_natCast]

end Cslib.Complexity.HamCycle
