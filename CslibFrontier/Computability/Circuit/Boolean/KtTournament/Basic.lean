/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.NotCost
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Foundations.Data.BitString
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coupled ancestor-upset saturation and single-edge tournament cliff

This module defines topologically ordered directed acyclic graphs (`TopoDAG`), the coupled
ancestor-upset saturation capacity `TopoDAG.phiCap`, the degree-only extremal bound `phiDegStar`,
and the direct monotone-only negation-dependency DAG (`directNotDAG`) for canonical De Morgan
programs (`Cslib.Circuits.Program Boolean.signature n g`) and circuits
(`Cslib.Circuits.Circuit Boolean.signature n m`).

## Main definitions

* `Cslib.Circuits.Boolean.KtTournament.TopoDAG`: topologically ordered DAG on `Fin t`
  (`edge j i → j < i`).
* `Cslib.Circuits.Boolean.KtTournament.completeDAG`: the complete transitive tournament `K_t`.
* `Cslib.Circuits.Boolean.KtTournament.deleteEdgeDAG`: `K_t` with one directed edge `(j₀, i₀)`
  deleted.
* `Cslib.Circuits.Boolean.KtTournament.starDAG`: the star DAG on `Fin t` with edges `(j, t - 1)`.
* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.anc`: computable strict transitive ancestor
  predicate.
* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.capAt`,
  `Cslib.Circuits.Boolean.KtTournament.TopoDAG.phiCap`: coupled ancestor-upset saturation capacity.
* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.phiChain`: total number of chains in the transitive
  closure.
* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.phiDeg`: degree-only upset bound `1 + ∑ 2 ^ dᵢ`.
* `Cslib.Circuits.Boolean.KtTournament.phiDegStar`: exact greedy top-heavy maximum of
  `1 + ∑ 2 ^ dᵢ`.
* `Cslib.Circuits.Boolean.KtTournament.directNotDAG`: direct monotone-only negation-dependency DAG
  `G_dir(p)` of a canonical De Morgan program `p : Program Boolean.signature n g`.
* `Cslib.Circuits.Boolean.KtTournament.MonoChain`,
  `Cslib.Circuits.Boolean.KtTournament.StrictMonoChain`: monotone and strictly increasing chains
  in the Boolean hypercube `{0, 1} ^ n`.

## Main results

* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.phiCap_le_min_phiChain_phiDeg`: `phiCap`
  simultaneously dominates both chain count and degree-only upset saturation.
* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.phiCap_completeDAG`:
  `phiCap (completeDAG t) = 2 ^ t`.
* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.phiCap_deleteEdgeDAG`: uniform `25%` single-edge
  cliff `phiCap (deleteEdgeDAG t j₀ i₀) = 3 * 2 ^ (t - 2)` for every `t ≥ 2` and `j₀ < i₀`.
* `Cslib.Circuits.Boolean.KtTournament.sum_two_pow_le_phiDegStar`: exact upper bound for degree
  sequences.
* `Cslib.Circuits.Boolean.KtTournament.exists_degSeq_phiDegStar`: exact attainment of `phiDegStar`.
* `Cslib.Circuits.Boolean.KtTournament.one_add_trChain_le_phiCap`: universal circuit transition
  upper bound `1 + trChain p X ≤ (directNotDAG p).phiCap`.
* `Cslib.Circuits.Boolean.KtTournament.card_dropSteps_le_inNbrs`: direct-predecessor drop bound
  for `1 → 0` transitions of each negation gate.
* `Cslib.Circuits.Boolean.KtTournament.directNotDAG_eq_completeDAG_of_decrease`,
  `Cslib.Circuits.Boolean.KtTournament.circuit_directNotDAG_eq_completeDAG_of_decrease`: any
  `t`-NOT canonical De Morgan program or circuit (`t ≥ 2`) computing a single-output function with
  decrease `≥ 3 * 2 ^ (t - 2)` forces `directNotDAG p = completeDAG t`.

## References

* [R. Beals, T. Nishino, and K. Tanaka, *On the complexity of negation-limited Boolean
  networks*][BealsNishinoTanaka1998]
* [M. J. Fischer, *The complexity of negation-limited networks — a brief survey*][Fischer1975]
* [A. A. Markov, *On the inversion complexity of a system of functions* (Doklady)][Markov1957]
* [A. A. Markov, *On the inversion complexity of a system of functions* (J. ACM)][Markov1958]
-/

public section

namespace Cslib.Circuits.Boolean.KtTournament

open Finset

/-! ### Topologically ordered DAGs -/

/-- A topologically ordered directed acyclic graph on `Fin t`: every edge `(j, i)` obeys `j < i`. -/
@[ext]
structure TopoDAG (t : ℕ) where
  /-- Adjacency predicate: `edge j i = true` represents the directed edge `j → i`. -/
  edge : Fin t → Fin t → Bool
  /-- Topological ordering invariant: all edges point strictly upward. -/
  edge_lt : ∀ j i : Fin t, edge j i = true → j.val < i.val

/-- The edgeless topological DAG on `t` vertices. -/
@[expose] def emptyDAG (t : ℕ) : TopoDAG t where
  edge _ _ := false
  edge_lt _ _ h := by cases h

instance (t : ℕ) : Inhabited (TopoDAG t) := ⟨emptyDAG t⟩

/-- The complete transitive tournament `K_t` on `Fin t`. -/
@[expose] def completeDAG (t : ℕ) : TopoDAG t where
  edge j i := decide (j.val < i.val)
  edge_lt _ _ h := of_decide_eq_true h

/-- `K_t` with the single directed edge `(j₀, i₀)` removed. -/
@[expose] def deleteEdgeDAG (t : ℕ) (j₀ i₀ : Fin t) : TopoDAG t where
  edge j i := decide (j.val < i.val ∧ ¬(j = j₀ ∧ i = i₀))
  edge_lt _ _ h := (of_decide_eq_true h).1

/-- The star DAG on `Fin t` whose edges connect every `j < t - 1` to the top vertex `t - 1`. -/
@[expose] def starDAG (t : ℕ) : TopoDAG t where
  edge j i := decide (i.val + 1 = t ∧ j.val < i.val)
  edge_lt _ _ h := (of_decide_eq_true h).2

/-- Build a `TopoDAG t` from a list of `(src, dst)` pairs, retaining only pairs with `src < dst`. -/
@[expose] def ofEdgeList (t : ℕ) (edges : List (ℕ × ℕ)) : TopoDAG t where
  edge j i := decide (j.val < i.val ∧ (j.val, i.val) ∈ edges)
  edge_lt _ _ h := (of_decide_eq_true h).1

namespace TopoDAG

variable {t : ℕ}

/-- Helper lemma relating a `List.finRange k` sum to a filtered `Finset.univ` sum over `Fin t`. -/
private theorem list_finRange_sum_eq_filter_sum {k : ℕ} (hk : k ≤ t) (f : Fin t → ℕ) :
    ((List.finRange k).map (fun m : Fin k => f ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩)).sum =
      ∑ j ∈ Finset.univ.filter (fun j : Fin t => j.val < k), f j := by
  induction k with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, List.sum_nil, Nat.not_lt_zero,
      Finset.filter_false, Finset.sum_empty]
  | succ k ih =>
    have hk' : k ≤ t := Nat.le_of_succ_le hk
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, List.map_map]
    dsimp only [Function.comp_def, Fin.val_castSucc]
    rw [ih hk']
    have hsplit : Finset.univ.filter (fun j : Fin t => j.val < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin t => j.val < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hsplit, Finset.sum_insert]
    · simp only [Fin.val_last]; ring
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false,
        not_false_eq_true]

/-- Direct predecessors of `i` in `G`. -/
def inNbrs (G : TopoDAG t) (i : Fin t) : Finset (Fin t) :=
  Finset.univ.filter (fun j => G.edge j i = true)

@[simp]
theorem mem_inNbrs {G : TopoDAG t} {j i : Fin t} : j ∈ G.inNbrs i ↔ G.edge j i = true := by
  simp only [inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Direct in-degree of `i`, computed along `List.finRange i.1` for fast kernel reduction. -/
@[expose] def inDeg (G : TopoDAG t) (i : Fin t) : ℕ :=
  ((List.finRange i.val).map (fun m : Fin i.val =>
    if G.edge ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩ i = true then 1 else 0)).sum

theorem inDeg_eq_card_inNbrs (G : TopoDAG t) (i : Fin t) : G.inDeg i = (G.inNbrs i).card := by
  unfold inDeg
  rw [list_finRange_sum_eq_filter_sum (Nat.le_of_lt i.isLt)
    (fun j => if G.edge j i = true then 1 else 0)]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_inNbrs, and_iff_right_iff_imp]
  exact fun h => G.edge_lt j i h

theorem inDeg_le (G : TopoDAG t) (i : Fin t) : G.inDeg i ≤ i.val := by
  rw [inDeg_eq_card_inNbrs]
  have hsub : G.inNbrs i ⊆ Finset.univ.filter (fun j : Fin t => j.val < i.val) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, G.edge_lt j i (mem_inNbrs.mp hj)⟩
  calc (G.inNbrs i).card
      ≤ (Finset.univ.filter (fun j : Fin t => j.val < i.val)).card := Finset.card_le_card hsub
    _ = ((List.finRange i.val).map (fun _ : Fin i.val => (1 : ℕ))).sum := by
        rw [list_finRange_sum_eq_filter_sum (Nat.le_of_lt i.isLt) (fun _ => 1),
          Finset.sum_const, smul_eq_mul, mul_one]
    _ = i.val := by simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one,
        List.length_finRange]

theorem inDeg_mono {G₁ G₂ : TopoDAG t} (h : ∀ j i, G₁.edge j i = true → G₂.edge j i = true)
    (i : Fin t) : G₁.inDeg i ≤ G₂.inDeg i := by
  rw [inDeg_eq_card_inNbrs, inDeg_eq_card_inNbrs]
  exact Finset.card_le_card (fun j hj => mem_inNbrs.mpr (h j i (mem_inNbrs.mp hj)))

@[simp]
theorem inDeg_completeDAG (i : Fin t) : (completeDAG t).inDeg i = i.val := by
  apply le_antisymm (inDeg_le _ i)
  rw [inDeg_eq_card_inNbrs]
  have heq : (completeDAG t).inNbrs i = Finset.univ.filter (fun j : Fin t => j.val < i.val) := by
    ext j
    simp only [mem_inNbrs, completeDAG, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ,
      true_and]
  rw [heq]
  have hsum : (Finset.univ.filter (fun j : Fin t => j.val < i.val)).card = i.val := by
    have := list_finRange_sum_eq_filter_sum (t := t) (Nat.le_of_lt i.isLt) (fun _ => 1)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, List.length_finRange,
      Finset.sum_const] at this
    exact this.symm
  omega

/-- Total number of directed edges in `G`. -/
@[expose] def edgeCount (G : TopoDAG t) : ℕ :=
  ((List.finRange t).map (fun i => G.inDeg i)).sum

theorem edgeCount_eq_sum_inDeg (G : TopoDAG t) : G.edgeCount = ∑ i : Fin t, G.inDeg i := by
  unfold edgeCount
  rw [list_finRange_sum_eq_filter_sum le_rfl G.inDeg]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, i.isLt, and_self]

/-- Identity `∑ i : Fin t, i.1 = Nat.choose t 2`. -/
theorem sum_fin_val_eq_choose_two (n : ℕ) : (∑ i : Fin n, i.val) = Nat.choose n 2 := by
  induction n with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.choose_zero_succ]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

@[simp]
theorem edgeCount_completeDAG (n : ℕ) : (completeDAG n).edgeCount = Nat.choose n 2 := by
  rw [edgeCount_eq_sum_inDeg]
  simp only [inDeg_completeDAG, sum_fin_val_eq_choose_two]

theorem edgeCount_le_choose (G : TopoDAG t) : G.edgeCount ≤ Nat.choose t 2 := by
  rw [edgeCount_eq_sum_inDeg, ← sum_fin_val_eq_choose_two]
  exact Finset.sum_le_sum (fun i _ => G.inDeg_le i)

theorem eq_completeDAG_of_edgeCount_eq (G : TopoDAG t) (h : G.edgeCount = Nat.choose t 2) :
    G = completeDAG t := by
  rw [edgeCount_eq_sum_inDeg, ← sum_fin_val_eq_choose_two] at h
  have hall : ∀ i : Fin t, G.inDeg i = i.val := by
    intro i
    by_contra hne
    have hlt : G.inDeg i < i.val := lt_of_le_of_ne (G.inDeg_le i) hne
    have hsumlt : ∑ k : Fin t, G.inDeg k < ∑ k : Fin t, k.val :=
      Finset.sum_lt_sum (fun k _ => G.inDeg_le k) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  ext j i
  simp only [completeDAG]
  by_cases hji : j.val < i.val
  · simp only [hji, decide_true]
    have hsub : G.inNbrs i ⊆ (completeDAG t).inNbrs i := by
      intro u hu
      exact mem_inNbrs.mpr (decide_eq_true (G.edge_lt u i (mem_inNbrs.mp hu)))
    have hcard : (G.inNbrs i).card = ((completeDAG t).inNbrs i).card := by
      rw [← inDeg_eq_card_inNbrs, ← inDeg_eq_card_inNbrs, hall i, inDeg_completeDAG]
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem : j ∈ (completeDAG t).inNbrs i := mem_inNbrs.mpr (decide_eq_true hji)
    rw [← heq] at hmem
    exact mem_inNbrs.mp hmem
  · simp only [hji, decide_false]
    cases hval : G.edge j i with
    | false => rfl
    | true => exact absurd (G.edge_lt j i hval) hji

/-! ### Computable strict transitive ancestors -/

/-- Structural-fuel helper defining strict transitive ancestry along topological order. -/
private def ancFuel (G : TopoDAG t) (j : Fin t) : ℕ → Fin t → Bool
  | 0, i => G.edge j i
  | fuel + 1, i =>
    G.edge j i ||
      (List.finRange i.val).any (fun m : Fin i.val =>
        let u : Fin t := ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩
        G.edge u i && ancFuel G j fuel u)

private theorem ancFuel_eq_of_ge (G : TopoDAG t) (j : Fin t) :
    ∀ (f₁ f₂ : ℕ) (i : Fin t), i.val ≤ f₁ → i.val ≤ f₂ → ancFuel G j f₁ i = ancFuel G j f₂ i
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, ⟨iv, hiv⟩, h1, _ => by
    have hi0 : iv = 0 := Nat.eq_zero_of_le_zero h1
    subst hi0
    simp only [ancFuel, List.finRange_zero, List.any_nil, Bool.or_false]
  | _ + 1, 0, ⟨iv, hiv⟩, _, h2 => by
    have hi0 : iv = 0 := Nat.eq_zero_of_le_zero h2
    subst hi0
    simp only [ancFuel, List.finRange_zero, List.any_nil, Bool.or_false]
  | f₁ + 1, f₂ + 1, i, h1, h2 => by
    simp only [ancFuel]
    congr 1
    refine List.any_congr rfl fun m => ?_
    congr 1
    exact ancFuel_eq_of_ge G j f₁ f₂ ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩
      (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le m.isLt h1))
      (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le m.isLt h2))

/-- Strict transitive ancestor predicate: `G.anc j i = true` iff `j` reaches `i` by a nonempty
directed path in `G`. -/
def anc (G : TopoDAG t) (j i : Fin t) : Bool :=
  ancFuel G j i.val i

theorem anc_iff {G : TopoDAG t} {j i : Fin t} :
    G.anc j i = true ↔
      G.edge j i = true ∨ ∃ m : Fin t, m.val < i.val ∧ G.edge m i = true ∧ G.anc j m = true := by
  unfold anc
  rw [ancFuel_eq_of_ge G j i.val (i.val + 1) i le_rfl (Nat.le_succ _)]
  simp only [ancFuel, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true]
  constructor
  · rintro (h | ⟨m, h1, h2⟩)
    · exact Or.inl h
    · refine Or.inr ⟨⟨m.val, Nat.lt_trans m.isLt i.isLt⟩, m.isLt, h1, ?_⟩
      rwa [ancFuel_eq_of_ge G j i.val m.val ⟨m.val,
          Nat.lt_trans m.isLt i.isLt⟩ (Nat.le_of_lt m.isLt) le_rfl] at h2
  · rintro (h | ⟨m, hlt, h1, h2⟩)
    · exact Or.inl h
    · refine Or.inr ⟨⟨m.val, hlt⟩, h1, ?_⟩
      rwa [ancFuel_eq_of_ge G j i.val m.val ⟨m.val,
          Nat.lt_trans hlt i.isLt⟩ (Nat.le_of_lt hlt) le_rfl]

theorem anc_of_edge {G : TopoDAG t} {j i : Fin t} (h : G.edge j i = true) : G.anc j i = true :=
  anc_iff.mpr (Or.inl h)

theorem anc_lt {G : TopoDAG t} {j i : Fin t} : G.anc j i = true → j.val < i.val := by
  induction hk : i.val using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    subst hk
    intro h
    rcases anc_iff.mp h with hedge | ⟨m, hlt, _, hanc⟩
    · exact G.edge_lt j i hedge
    · exact Nat.lt_trans (ih m.val hlt rfl hanc) hlt

theorem anc_trans {G : TopoDAG t} {a b c : Fin t} :
    G.anc a b = true → G.anc b c = true → G.anc a c = true := by
  induction hk : c.val using Nat.strong_induction_on generalizing c with
  | _ k ih =>
    subst hk
    intro hab hbc
    rcases anc_iff.mp hbc with hedge | ⟨m, hlt, hm, hbm⟩
    · exact anc_iff.mpr (Or.inr ⟨b, G.edge_lt b c hedge, hedge, hab⟩)
    · exact anc_iff.mpr (Or.inr ⟨m, hlt, hm, ih m.val hlt rfl hab hbm⟩)

theorem anc_mono {G₁ G₂ : TopoDAG t} (h : ∀ a b, G₁.edge a b = true → G₂.edge a b = true)
    {j i : Fin t} : G₁.anc j i = true → G₂.anc j i = true := by
  induction hk : i.val using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    subst hk
    intro ha
    rcases anc_iff.mp ha with hedge | ⟨m, hlt, hm, hjm⟩
    · exact anc_of_edge (h j i hedge)
    · exact anc_iff.mpr (Or.inr ⟨m, hlt, h m i hm, ih m.val hlt rfl hjm⟩)

/-- Finset of strict transitive ancestors of `i` in `G`. -/
def ancFinset (G : TopoDAG t) (i : Fin t) : Finset (Fin t) :=
  Finset.univ.filter (fun j => G.anc j i = true)

@[simp]
theorem mem_ancFinset {G : TopoDAG t} {j i : Fin t} : j ∈ G.ancFinset i ↔ G.anc j i = true := by
  simp only [ancFinset, Finset.mem_filter, Finset.mem_univ, true_and]

theorem inNbrs_subset_ancFinset (G : TopoDAG t) (i : Fin t) : G.inNbrs i ⊆ G.ancFinset i :=
  fun _ hj => mem_ancFinset.mpr (anc_of_edge (mem_inNbrs.mp hj))

/-! ### Coupled ancestor-upset saturation `phiCap`, chain count `phiChain`, and `phiDeg` -/

/-- Structural-fuel helper for `capAt`. -/
private def capAtFuel (G : TopoDAG t) : ℕ → Fin t → ℕ
  | 0, i => min (2 ^ G.inDeg i) 1
  | fuel + 1, i =>
    let ancSum := ((List.finRange i.val).map fun m : Fin i.val =>
      let u : Fin t := ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩
      if G.anc u i = true then capAtFuel G fuel u else 0).sum
    min (2 ^ G.inDeg i) (1 + ancSum)

private theorem capAtFuel_eq_of_ge (G : TopoDAG t) :
    ∀ (f₁ f₂ : ℕ) (i : Fin t), i.val ≤ f₁ → i.val ≤ f₂ → capAtFuel G f₁ i = capAtFuel G f₂ i
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, ⟨iv, hiv⟩, h1, _ => by
    have hi0 : iv = 0 := Nat.eq_zero_of_le_zero h1
    subst hi0
    simp only [capAtFuel, List.finRange_zero, List.map_nil, List.sum_nil, add_zero]
  | _ + 1, 0, ⟨iv, hiv⟩, _, h2 => by
    have hi0 : iv = 0 := Nat.eq_zero_of_le_zero h2
    subst hi0
    simp only [capAtFuel, List.finRange_zero, List.map_nil, List.sum_nil, add_zero]
  | f₁ + 1, f₂ + 1, i, h1, h2 => by
    simp only [capAtFuel]
    congr 2
    congr 1
    refine List.map_congr_left fun m _ => ?_
    split_ifs
    · exact capAtFuel_eq_of_ge G f₁ f₂ ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le m.isLt h1))
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le m.isLt h2))
    · rfl

/-- Coupled ancestor-upset saturation contribution `c_G(i)` at vertex `i`. -/
def capAt (G : TopoDAG t) (i : Fin t) : ℕ :=
  capAtFuel G i.val i

theorem capAt_eq (G : TopoDAG t) (i : Fin t) :
    G.capAt i = min (2 ^ G.inDeg i) (1 + ∑ j ∈ G.ancFinset i, G.capAt j) := by
  unfold capAt
  rw [capAtFuel_eq_of_ge G i.val (i.val + 1) i le_rfl (Nat.le_succ _)]
  simp only [capAtFuel]
  congr 2
  have hmap : ((List.finRange i.val).map fun m : Fin i.val =>
      if G.anc ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩ i = true then
        capAtFuel G i.val ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩ else 0) =
      ((List.finRange i.val).map fun m : Fin i.val =>
        if G.anc ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩ i = true then
          capAtFuel G m.val ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩ else 0) := by
    refine List.map_congr_left fun m _ => ?_
    split_ifs
    · exact capAtFuel_eq_of_ge G i.val m.val ⟨m.val,
        Nat.lt_trans m.isLt i.isLt⟩ (Nat.le_of_lt m.isLt) le_rfl
    · rfl
  rw [hmap, list_finRange_sum_eq_filter_sum (Nat.le_of_lt i.isLt)
    (fun j => if G.anc j i = true then capAtFuel G j.val j else 0), ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_ancFinset, and_iff_right_iff_imp]
  exact fun h => anc_lt h

/-- Total coupled ancestor-upset saturation capacity `Φ_cap(G) = 1 + ∑ i, c_G(i)`. -/
def phiCap (G : TopoDAG t) : ℕ :=
  1 + ((List.finRange t).map (fun i => G.capAt i)).sum

theorem phiCap_eq_one_add_sum (G : TopoDAG t) : G.phiCap = 1 + ∑ i : Fin t, G.capAt i := by
  unfold phiCap
  rw [list_finRange_sum_eq_filter_sum le_rfl G.capAt]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, i.isLt, and_self]

/-- Structural-fuel helper for `chainAt`. -/
private def chainAtFuel (G : TopoDAG t) : ℕ → Fin t → ℕ
  | 0, _ => 1
  | fuel + 1, i =>
    1 + ((List.finRange i.val).map fun m : Fin i.val =>
      let u : Fin t := ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩
      if G.anc u i = true then chainAtFuel G fuel u else 0).sum

private theorem chainAtFuel_eq_of_ge (G : TopoDAG t) :
    ∀ (f₁ f₂ : ℕ) (i : Fin t), i.val ≤ f₁ → i.val ≤ f₂ → chainAtFuel G f₁ i = chainAtFuel G f₂ i
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, ⟨iv, hiv⟩, h1, _ => by
    have hi0 : iv = 0 := Nat.eq_zero_of_le_zero h1
    subst hi0
    simp only [chainAtFuel, List.finRange_zero, List.map_nil, List.sum_nil, add_zero]
  | _ + 1, 0, ⟨iv, hiv⟩, _, h2 => by
    have hi0 : iv = 0 := Nat.eq_zero_of_le_zero h2
    subst hi0
    simp only [chainAtFuel, List.finRange_zero, List.map_nil, List.sum_nil, add_zero]
  | f₁ + 1, f₂ + 1, i, h1, h2 => by
    simp only [chainAtFuel]
    congr 2
    refine List.map_congr_left fun m _ => ?_
    split_ifs
    · exact chainAtFuel_eq_of_ge G f₁ f₂ ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le m.isLt h1))
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le m.isLt h2))
    · rfl

/-- Number of nonempty chains in the transitive closure of `G` ending at `i`. -/
def chainAt (G : TopoDAG t) (i : Fin t) : ℕ :=
  chainAtFuel G i.val i

theorem chainAt_eq (G : TopoDAG t) (i : Fin t) :
    G.chainAt i = 1 + ∑ j ∈ G.ancFinset i, G.chainAt j := by
  unfold chainAt
  rw [chainAtFuel_eq_of_ge G i.val (i.val + 1) i le_rfl (Nat.le_succ _)]
  simp only [chainAtFuel]
  congr 1
  have hmap : ((List.finRange i.val).map fun m : Fin i.val =>
      if G.anc ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩ i = true then
        chainAtFuel G i.val ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩ else 0) =
      ((List.finRange i.val).map fun m : Fin i.val =>
        if G.anc ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩ i = true then
          chainAtFuel G m.val ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩ else 0) := by
    refine List.map_congr_left fun m _ => ?_
    split_ifs
    · exact chainAtFuel_eq_of_ge G i.val m.val ⟨m.val,
        Nat.lt_trans m.isLt i.isLt⟩ (Nat.le_of_lt m.isLt) le_rfl
    · rfl
  rw [hmap, list_finRange_sum_eq_filter_sum (Nat.le_of_lt i.isLt)
    (fun j => if G.anc j i = true then chainAtFuel G j.val j else 0), ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_ancFinset, and_iff_right_iff_imp]
  exact fun h => anc_lt h

/-- Total number of chains (including the empty chain) in the transitive closure of `G`. -/
def phiChain (G : TopoDAG t) : ℕ :=
  1 + ((List.finRange t).map (fun i => G.chainAt i)).sum

theorem phiChain_eq_one_add_sum (G : TopoDAG t) : G.phiChain = 1 + ∑ i : Fin t, G.chainAt i := by
  unfold phiChain
  rw [list_finRange_sum_eq_filter_sum le_rfl G.chainAt]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, i.isLt, and_self]

/-- Degree-only upset saturation bound `1 + ∑ i, 2 ^ dᵢ`. -/
@[expose] def phiDeg (G : TopoDAG t) : ℕ :=
  1 + ((List.finRange t).map (fun i => 2 ^ G.inDeg i)).sum

theorem phiDeg_eq_one_add_sum (G : TopoDAG t) : G.phiDeg = 1 + ∑ i : Fin t, 2 ^ G.inDeg i := by
  unfold phiDeg
  rw [list_finRange_sum_eq_filter_sum le_rfl (fun i => 2 ^ G.inDeg i)]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, i.isLt, and_self]

theorem capAt_le_two_pow_inDeg (G : TopoDAG t) (i : Fin t) : G.capAt i ≤ 2 ^ G.inDeg i := by
  rw [capAt_eq]
  exact Nat.min_le_left _ _

theorem capAt_le_one_add_sum_anc (G : TopoDAG t) (i : Fin t) :
    G.capAt i ≤ 1 + ∑ j ∈ G.ancFinset i, G.capAt j := by
  rw [capAt_eq]
  exact Nat.min_le_right _ _

theorem capAt_pos (G : TopoDAG t) (i : Fin t) : 1 ≤ G.capAt i := by
  rw [capAt_eq]
  exact le_min Nat.one_le_two_pow (Nat.le_add_right 1 _)

theorem capAt_le_chainAt (G : TopoDAG t) (i : Fin t) : G.capAt i ≤ G.chainAt i := by
  induction hk : i.val using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    subst hk
    rw [capAt_eq, chainAt_eq]
    refine le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left ?_ 1)
    exact Finset.sum_le_sum fun j hj => ih j.val (anc_lt (mem_ancFinset.mp hj)) j rfl

theorem phiCap_le_phiChain (G : TopoDAG t) : G.phiCap ≤ G.phiChain := by
  rw [phiCap_eq_one_add_sum, phiChain_eq_one_add_sum]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => G.capAt_le_chainAt i) 1

theorem phiCap_le_phiDeg (G : TopoDAG t) : G.phiCap ≤ G.phiDeg := by
  rw [phiCap_eq_one_add_sum, phiDeg_eq_one_add_sum]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => G.capAt_le_two_pow_inDeg i) 1

/-- Coupled saturation dominates both chain count and degree-only upset saturation. -/
theorem phiCap_le_min_phiChain_phiDeg (G : TopoDAG t) :
    G.phiCap ≤ min G.phiChain G.phiDeg :=
  le_min G.phiCap_le_phiChain G.phiCap_le_phiDeg

theorem capAt_mono {G₁ G₂ : TopoDAG t} (h : ∀ j i, G₁.edge j i = true → G₂.edge j i = true)
    (i : Fin t) : G₁.capAt i ≤ G₂.capAt i := by
  induction hk : i.val using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    subst hk
    rw [capAt_eq, capAt_eq]
    refine min_le_min (Nat.pow_le_pow_right (by omega) (inDeg_mono h i)) ?_
    refine Nat.add_le_add_left ?_ 1
    have hsub : G₁.ancFinset i ⊆ G₂.ancFinset i :=
      fun j hj => mem_ancFinset.mpr (anc_mono h (mem_ancFinset.mp hj))
    calc ∑ j ∈ G₁.ancFinset i, G₁.capAt j
        ≤ ∑ j ∈ G₁.ancFinset i, G₂.capAt j :=
          Finset.sum_le_sum fun j hj => ih j.val (anc_lt (mem_ancFinset.mp hj)) j rfl
      _ ≤ ∑ j ∈ G₂.ancFinset i, G₂.capAt j := Finset.sum_le_sum_of_subset hsub

theorem phiCap_mono {G₁ G₂ : TopoDAG t} (h : ∀ j i, G₁.edge j i = true → G₂.edge j i = true) :
    G₁.phiCap ≤ G₂.phiCap := by
  rw [phiCap_eq_one_add_sum, phiCap_eq_one_add_sum]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => capAt_mono h i) 1

/-! ### Prefix sums, `K_t`, and the uniform `25%` single-edge cliff -/

/-- Prefix saturation sum `S_k(G) = 1 + ∑_{i < k} c_G(i)`. -/
def prefixSum (G : TopoDAG t) (k : ℕ) : ℕ :=
  1 + ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < k), G.capAt i

theorem prefixSum_eq (G : TopoDAG t) (k : ℕ) :
    G.prefixSum k = 1 + ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < k), G.capAt i := by
  unfold prefixSum
  rfl

@[simp]
theorem prefixSum_zero (G : TopoDAG t) : G.prefixSum 0 = 1 := by
  simp only [prefixSum, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero]

theorem prefixSum_succ (G : TopoDAG t) {k : ℕ} (hk : k < t) :
    G.prefixSum (k + 1) = G.prefixSum k + G.capAt ⟨k, hk⟩ := by
  unfold prefixSum
  have hsplit : Finset.univ.filter (fun i : Fin t => i.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin t => i.val < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hsplit, Finset.sum_insert]
  · ring
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, not_false_eq_true]

theorem prefixSum_self (G : TopoDAG t) : G.prefixSum t = G.phiCap := by
  rw [prefixSum, phiCap_eq_one_add_sum]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, i.isLt, and_self]

theorem capAt_le_prefixSum (G : TopoDAG t) (i : Fin t) : G.capAt i ≤ G.prefixSum i.val := by
  rw [capAt_eq, prefixSum]
  refine le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left ?_ 1)
  refine Finset.sum_le_sum_of_subset ?_
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, anc_lt (mem_ancFinset.mp hj)⟩

theorem prefixSum_succ_le (G : TopoDAG t) {k : ℕ} (hk : k < t) :
    G.prefixSum (k + 1) ≤ G.prefixSum k + min (2 ^ G.inDeg ⟨k, hk⟩) (G.prefixSum k) := by
  rw [prefixSum_succ G hk]
  exact Nat.add_le_add_left
    (le_min (G.capAt_le_two_pow_inDeg ⟨k, hk⟩) (G.capAt_le_prefixSum ⟨k, hk⟩)) _

theorem capAt_completeDAG (i : Fin t) : (completeDAG t).capAt i = 2 ^ i.val := by
  induction hk : i.val using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    subst hk
    rw [capAt_eq, inDeg_completeDAG]
    have hanc : (completeDAG t).ancFinset i = Finset.univ.filter (fun j : Fin t => j.val < i.val) :=
        by
      ext j
      simp only [mem_ancFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨anc_lt, fun h => anc_of_edge (decide_eq_true h)⟩
    rw [hanc]
    have hsum : 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin t => j.val < i.val),
        (completeDAG t).capAt j = 2 ^ i.val := by
      rw [← list_finRange_sum_eq_filter_sum (Nat.le_of_lt i.isLt)]
      have hmap : ((List.finRange i.val).map fun m : Fin i.val =>
          (completeDAG t).capAt ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩) =
          (List.finRange i.val).map (fun m : Fin i.val => 2 ^ m.val) :=
        List.map_congr_left fun m _ => ih m.val m.isLt ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩ rfl
      rw [hmap]
      clear ih hanc
      generalize i.val = n
      induction n with
      | zero => simp only [List.finRange_zero, List.map_nil, List.sum_nil, add_zero, pow_zero]
      | succ n ihn =>
        rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, List.map_map]
        dsimp only [Function.comp_def, Fin.val_castSucc, Fin.val_last]
        rw [pow_succ]
        omega
    rw [hsum, min_self]

/-- Exact coupled saturation capacity of the complete transitive tournament `K_t`. -/
@[simp]
theorem phiCap_completeDAG (n : ℕ) : (completeDAG n).phiCap = 2 ^ n := by
  rw [← prefixSum_self]
  suffices h : ∀ k (hk : k ≤ n), (completeDAG n).prefixSum k = 2 ^ k from h n le_rfl
  intro k hk
  induction k with
  | zero => simp only [prefixSum_zero, pow_zero]
  | succ k ih =>
    rw [prefixSum_succ _ hk, ih (Nat.le_of_succ_le hk), capAt_completeDAG]
    ring

private theorem inDeg_deleteEdgeDAG_ne {j₀ i₀ m : Fin t} (hm : m ≠ i₀) :
    (deleteEdgeDAG t j₀ i₀).inDeg m = m.val := by
  rw [inDeg_eq_card_inNbrs]
  have heq : (deleteEdgeDAG t j₀ i₀).inNbrs m = (completeDAG t).inNbrs m := by
    ext u
    simp only [mem_inNbrs, deleteEdgeDAG, completeDAG, hm, and_false, not_false_eq_true, and_true]
  rw [heq, ← inDeg_eq_card_inNbrs, inDeg_completeDAG]

private theorem inDeg_deleteEdgeDAG_eq {j₀ i₀ : Fin t} (hji : j₀.val < i₀.val) :
    (deleteEdgeDAG t j₀ i₀).inDeg i₀ = i₀.val - 1 := by
  rw [inDeg_eq_card_inNbrs]
  have heq : (deleteEdgeDAG t j₀ i₀).inNbrs i₀ = ((completeDAG t).inNbrs i₀).erase j₀ := by
    ext u
    simp only [mem_inNbrs, deleteEdgeDAG, completeDAG, Finset.mem_erase, decide_eq_true_eq,
      and_true, ne_eq]
    tauto
  rw [heq, Finset.card_erase_of_mem (mem_inNbrs.mpr (decide_eq_true hji)),
    ← inDeg_eq_card_inNbrs, inDeg_completeDAG]

private theorem capAt_deleteEdgeDAG_lt {j₀ i₀ m : Fin t} (hm : m.val < i₀.val) :
    (deleteEdgeDAG t j₀ i₀).capAt m = 2 ^ m.val := by
  induction hk : m.val using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    subst hk
    rw [capAt_eq, inDeg_deleteEdgeDAG_ne (fun h => by subst h; exact lt_irrefl _ hm)]
    have hanc : (deleteEdgeDAG t j₀ i₀).ancFinset m =
        Finset.univ.filter (fun u : Fin t => u.val < m.val) := by
      ext u
      simp only [mem_ancFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨anc_lt, fun hu => anc_of_edge ?_⟩
      simp only [deleteEdgeDAG, decide_eq_true_eq]
      exact ⟨hu, fun ⟨_, hmi⟩ => by subst hmi; exact lt_irrefl _ hm⟩
    rw [hanc]
    have hsum : 1 + ∑ u ∈ Finset.univ.filter (fun u : Fin t => u.val < m.val),
        (deleteEdgeDAG t j₀ i₀).capAt u = 2 ^ m.val := by
      have hcongr : ∑ u ∈ Finset.univ.filter (fun u : Fin t => u.val < m.val),
          (deleteEdgeDAG t j₀ i₀).capAt u =
          ∑ u ∈ Finset.univ.filter (fun u : Fin t => u.val < m.val), (completeDAG t).capAt u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hum : u.val < m.val := (Finset.mem_filter.mp hu).2
        rw [ih u.val hum (Nat.lt_trans hum hm) rfl, capAt_completeDAG]
      rw [hcongr]
      have hpref : (completeDAG t).prefixSum m.val = 2 ^ m.val := by
        clear ih hanc hcongr hm
        have hlt : m.val ≤ t := Nat.le_of_lt m.isLt
        generalize m.val = s at hlt
        induction s with
        | zero => simp only [prefixSum_zero, pow_zero]
        | succ s ihs =>
          rw [prefixSum_succ _ hlt, ihs (Nat.le_of_succ_le hlt), capAt_completeDAG]
          ring
      exact hpref
    rw [hsum, min_self]

/-- **Uniform `25%` single-edge cliff.** Deleting any directed edge `(j₀, i₀)` from the complete
transitive tournament `K_t` (`t ≥ 2`) drops `phiCap` from `2 ^ t` to `3 * 2 ^ (t - 2)`. -/
theorem phiCap_deleteEdgeDAG {n : ℕ} (hn : 2 ≤ n) (j₀ i₀ : Fin n) (hji : j₀.val < i₀.val) :
    (deleteEdgeDAG n j₀ i₀).phiCap = 3 * 2 ^ (n - 2) := by
  let G := deleteEdgeDAG n j₀ i₀
  have hpref_lt : ∀ k (hk : k ≤ i₀.val), G.prefixSum k = 2 ^ k := by
    intro k hk
    induction k with
    | zero => simp only [prefixSum_zero, pow_zero]
    | succ k ih =>
      have hkn : k < n := Nat.lt_of_lt_of_le hk (Nat.le_of_lt i₀.isLt)
      rw [prefixSum_succ G hkn, ih (Nat.le_of_succ_le hk),
        capAt_deleteEdgeDAG_lt (show (⟨k, hkn⟩ : Fin n).val < i₀.val from hk)]
      ring
  have hcap_i₀ : G.capAt i₀ = 2 ^ (i₀.val - 1) := by
    rw [capAt_eq, inDeg_deleteEdgeDAG_eq hji]
    apply min_eq_left
    have hsub : (Finset.univ.filter (fun u : Fin n => u.val < i₀.val)).erase j₀ ⊆ G.ancFinset i₀ :=
        by
      intro u hu
      rcases Finset.mem_erase.mp hu with ⟨hne, hfilt⟩
      have hui : u.val < i₀.val := (Finset.mem_filter.mp hfilt).2
      exact mem_ancFinset.mpr (anc_of_edge (decide_eq_true ⟨hui, fun ⟨huj, _⟩ => hne huj⟩))
    have hsum_le : ∑ u ∈ (Finset.univ.filter (fun u : Fin n => u.val < i₀.val)).erase j₀,
        G.capAt u ≤
        ∑ u ∈ G.ancFinset i₀, G.capAt u := Finset.sum_le_sum_of_subset hsub
    have hmem_j₀ : j₀ ∈ Finset.univ.filter (fun u : Fin n => u.val < i₀.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hji⟩
    have herase := Finset.add_sum_erase (Finset.univ.filter (fun u : Fin n => u.val < i₀.val))
      G.capAt hmem_j₀
    have htot := hpref_lt i₀.val le_rfl
    unfold prefixSum at htot
    have hcj : G.capAt j₀ = 2 ^ j₀.val := capAt_deleteEdgeDAG_lt hji
    have hpow_j : 2 ^ j₀.val ≤ 2 ^ (i₀.val - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_i : 2 ^ i₀.val = 2 * 2 ^ (i₀.val - 1) := by
      cases hi : i₀.val with
      | zero => omega
      | succ s => simp only [Nat.add_sub_cancel, pow_succ]; ring
    omega
  have hpref_ge : ∀ k (hk1 : i₀.val + 1 ≤ k) (hk2 : k ≤ n), G.prefixSum k = 3 * 2 ^ (k - 2) := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases heq : k = i₀.val
      · subst heq
        rw [prefixSum_succ G i₀.isLt, hpref_lt i₀.val le_rfl]
        change 2 ^ i₀.val + G.capAt i₀ = 3 * 2 ^ (i₀.val + 1 - 2)
        rw [hcap_i₀]
        have hi1 : 1 ≤ i₀.val := by omega
        have hpow : 2 ^ i₀.val = 2 * 2 ^ (i₀.val - 1) := by
          cases hi : i₀.val with
          | zero => omega
          | succ s => simp only [Nat.add_sub_cancel, pow_succ]; ring
        have hsub : i₀.val + 1 - 2 = i₀.val - 1 := by omega
        rw [hsub, hpow]
        ring
      · have hk1' : i₀.val + 1 ≤ k := by omega
        have hkn : k < n := hk2
        have hih := ih hk1' (Nat.le_of_succ_le hk2)
        rw [prefixSum_succ G hkn, hih]
        have hanc : G.ancFinset ⟨k, hkn⟩ = Finset.univ.filter (fun u : Fin n => u.val < k) := by
          ext u
          simp only [mem_ancFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨anc_lt, fun hu => anc_of_edge (decide_eq_true ⟨hu, fun ⟨_, hki⟩ => ?_⟩)⟩
          have : k = i₀.val := congrArg Fin.val hki
          omega
        have hcapk : G.capAt ⟨k, hkn⟩ = 3 * 2 ^ (k - 2) := by
          have hne_i : (⟨k, hkn⟩ : Fin n) ≠ i₀ := fun h => by
            have hv : k = i₀.val := congrArg Fin.val h
            omega
          rw [capAt_eq, inDeg_deleteEdgeDAG_ne hne_i, hanc]
          change min (2 ^ k) (G.prefixSum k) = 3 * 2 ^ (k - 2)
          rw [hih]
          apply min_eq_right
          have hk2' : 2 ≤ k := by omega
          have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
            rcases k with _ | _ | s
            · omega
            · omega
            · have hs : s + 1 + 1 - 2 = s := by omega
              rw [hs, pow_succ, pow_succ]; ring
          omega
        rw [hcapk]
        have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
        rw [hsub, pow_succ]
        ring
  rw [← prefixSum_self]
  have hsub_add : n - 2 + 2 = n := Nat.sub_add_cancel hn
  exact hpref_ge n (by omega) (by omega)

/-- Any topological DAG missing at least one edge `(j₀, i₀)` satisfies `phiCap G ≤ 3 * 2 ^ (t - 2)`.
-/
theorem phiCap_le_of_missing_edge {n : ℕ} (hn : 2 ≤ n) (G : TopoDAG n) (j₀ i₀ : Fin n)
    (hji : j₀.val < i₀.val) (hmiss : G.edge j₀ i₀ = false) : G.phiCap ≤ 3 * 2 ^ (n - 2) := by
  calc G.phiCap
      ≤ (deleteEdgeDAG n j₀ i₀).phiCap := by
        refine phiCap_mono fun j i h => ?_
        simp only [deleteEdgeDAG, decide_eq_true_eq]
        refine ⟨G.edge_lt j i h, ?_⟩
        rintro ⟨rfl, rfl⟩
        rw [hmiss] at h
        cases h
    _ = 3 * 2 ^ (n - 2) := phiCap_deleteEdgeDAG hn j₀ i₀ hji

/-- Any topological DAG on `n ≥ 2` vertices with `phiCap G > 3 * 2 ^ (n - 2)` is `completeDAG n`.
-/
theorem eq_completeDAG_of_phiCap_gt {n : ℕ} (hn : 2 ≤ n) (G : TopoDAG n)
    (hgt : 3 * 2 ^ (n - 2) < G.phiCap) : G = completeDAG n := by
  ext j i
  simp only [completeDAG]
  by_cases hji : j.val < i.val
  · simp only [hji, decide_true]
    cases hval : G.edge j i with
    | true => rfl
    | false =>
      have hle := phiCap_le_of_missing_edge hn G j i hji hval
      omega
  · simp only [hji, decide_false]
    cases hval : G.edge j i with
    | false => rfl
    | true => exact absurd (G.edge_lt j i hval) hji

/-! ### Star DAG properties (the star trap) -/

theorem inDeg_starDAG {n : ℕ} (i : Fin n) :
    (starDAG n).inDeg i = if i.val + 1 = n then n - 1 else 0 := by
  rw [inDeg_eq_card_inNbrs]
  by_cases htop : i.val + 1 = n
  · simp only [htop, ↓reduceIte]
    have heq : (starDAG n).inNbrs i = (completeDAG n).inNbrs i := by
      ext j
      simp only [mem_inNbrs, starDAG, completeDAG, htop, true_and]
    rw [heq, ← inDeg_eq_card_inNbrs, inDeg_completeDAG]
    omega
  · simp only [htop, ↓reduceIte]
    have heq : (starDAG n).inNbrs i = ∅ := by
      ext j
      simp only [mem_inNbrs, starDAG, htop, false_and, decide_false, Bool.false_eq_true,
        Finset.notMem_empty]
    rw [heq, Finset.card_empty]

theorem edgeCount_starDAG {n : ℕ} (hn : 1 ≤ n) : (starDAG n).edgeCount = n - 1 := by
  rw [edgeCount_eq_sum_inDeg]
  have hcongr : ∑ i : Fin n, (starDAG n).inDeg i =
      ∑ i : Fin n, if i = ⟨n - 1, by omega⟩ then n - 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inDeg_starDAG]
    congr 1
    exact propext ⟨fun h => Fin.ext (show i.val = n - 1 by omega),
      fun h => by have hv : i.val = n - 1 := congrArg Fin.val h; omega⟩
  rw [hcongr, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

theorem phiDeg_starDAG {n : ℕ} (hn : 1 ≤ n) : (starDAG n).phiDeg = n + 2 ^ (n - 1) := by
  rw [phiDeg_eq_one_add_sum]
  let top : Fin n := ⟨n - 1, by omega⟩
  have htop_val : top.val = n - 1 := rfl
  rw [← Finset.add_sum_erase Finset.univ (fun i => 2 ^ (starDAG n).inDeg i) (Finset.mem_univ top)]
  have htop : (starDAG n).inDeg top = n - 1 := by
    rw [inDeg_starDAG, htop_val]
    have : n - 1 + 1 = n := by omega
    simp only [this, ↓reduceIte]
  have hrest : ∑ i ∈ Finset.univ.erase top, 2 ^ (starDAG n).inDeg i = n - 1 := by
    have hc : ∑ i ∈ Finset.univ.erase top, 2 ^ (starDAG n).inDeg i =
        ∑ _i ∈ Finset.univ.erase top, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ top := (Finset.mem_erase.mp hi).1
      rw [inDeg_starDAG]
      have : ¬(i.val + 1 = n) := fun h => hne (Fin.ext (by omega))
      simp only [this, ↓reduceIte, pow_zero]
    rw [hc, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin]
  rw [htop, hrest]
  omega

theorem phiChain_starDAG {n : ℕ} (hn : 2 ≤ n) : (starDAG n).phiChain = 2 * n := by
  rw [phiChain_eq_one_add_sum]
  let top : Fin n := ⟨n - 1, by omega⟩
  have htop_val : top.val = n - 1 := rfl
  have hnon : ∀ i : Fin n, i ≠ top → (starDAG n).chainAt i = 1 := by
    intro i hne
    rw [chainAt_eq]
    have heq : (starDAG n).ancFinset i = ∅ := by
      ext j
      simp only [mem_ancFinset, Finset.notMem_empty, iff_false, Bool.not_eq_true]
      by_contra htrue
      have hne' : ¬(i.val + 1 = n) := fun h => hne (Fin.ext (by omega))
      rcases anc_iff.mp (Bool.eq_true_of_not_eq_false htrue) with h | ⟨_, _, h, _⟩ <;>
        exact hne' (of_decide_eq_true h).1
    rw [heq, Finset.sum_empty, add_zero]
  have hrest : ∑ j ∈ Finset.univ.erase top, (starDAG n).chainAt j = n - 1 := by
    have hc : ∑ j ∈ Finset.univ.erase top, (starDAG n).chainAt j =
        ∑ _j ∈ Finset.univ.erase top, (1 : ℕ) :=
      Finset.sum_congr rfl fun j hj => hnon j (Finset.mem_erase.mp hj).1
    rw [hc, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin]
  have htop : (starDAG n).chainAt top = n := by
    rw [chainAt_eq]
    have hanc : (starDAG n).ancFinset top = Finset.univ.erase top := by
      ext j
      simp only [mem_ancFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro h heq
        subst heq
        exact lt_irrefl _ (anc_lt h)
      · intro hne
        exact anc_of_edge (decide_eq_true ⟨by omega, by
          have : j.val ≠ n - 1 := fun h => hne (Fin.ext h)
          omega⟩)
    rw [hanc, hrest]
    omega
  rw [← Finset.add_sum_erase Finset.univ (fun i => (starDAG n).chainAt i) (Finset.mem_univ top),
    htop, hrest]
  omega

theorem phiCap_starDAG {n : ℕ} (hn : 2 ≤ n) : (starDAG n).phiCap = 2 * n := by
  apply le_antisymm
  · exact le_trans (phiCap_le_phiChain _) (le_of_eq (phiChain_starDAG hn))
  · rw [phiCap_eq_one_add_sum]
    let top : Fin n := ⟨n - 1, by omega⟩
    have htop_val : top.val = n - 1 := rfl
    rw [← Finset.add_sum_erase Finset.univ (fun i => (starDAG n).capAt i) (Finset.mem_univ top)]
    have hnon : ∀ i ∈ Finset.univ.erase top, 1 ≤ (starDAG n).capAt i :=
      fun i _ => capAt_pos _ i
    have hrest : n - 1 ≤ ∑ i ∈ Finset.univ.erase top, (starDAG n).capAt i := by
      calc n - 1 = ∑ _i ∈ Finset.univ.erase top, (1 : ℕ) := by
            rw [Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        _ ≤ ∑ i ∈ Finset.univ.erase top, (starDAG n).capAt i := Finset.sum_le_sum hnon
    have htop : n ≤ (starDAG n).capAt top := by
      rw [capAt_eq, inDeg_starDAG]
      have htop_eq : top.val + 1 = n := by omega
      simp only [htop_eq, ↓reduceIte]
      have hpow : n ≤ 2 ^ (n - 1) := by
        have haux : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ 2 ^ k := by
          intro k hk
          induction k with
          | zero => omega
          | succ m ihm =>
            by_cases hm : m = 0
            · subst hm; decide
            · have := ihm (by omega); rw [pow_succ]; omega
        have := haux (n - 1) (by omega)
        omega
      refine le_min hpow ?_
      have hanc : Finset.univ.erase top ⊆ (starDAG n).ancFinset top := by
        intro j hj
        have hne : j ≠ top := (Finset.mem_erase.mp hj).1
        exact mem_ancFinset.mpr (anc_of_edge (decide_eq_true ⟨htop_eq, by
          have : j.val ≠ n - 1 := fun h => hne (Fin.ext h)
          omega⟩))
      have := Finset.sum_le_sum_of_subset (f := (starDAG n).capAt) hanc
      omega
    omega

end TopoDAG

/-! ### Exact degree-only closed form `phiDegStar` -/

/-- Auxiliary bounded search returning the least `q ≥ cur` with `m ≤ Nat.choose q 2`. -/
private def triCeilAux (m cur : ℕ) : ℕ → ℕ
  | 0 => cur
  | fuel + 1 => if m ≤ Nat.choose cur 2 then cur else triCeilAux m (cur + 1) fuel

/-- Least `q ≥ 1` such that `m ≤ Nat.choose q 2`. -/
def triCeil (m : ℕ) : ℕ :=
  triCeilAux m 1 (m + 2)

private theorem choose_two_ge_sub_one (q : ℕ) (hq : 2 ≤ q) : q - 1 ≤ Nat.choose q 2 := by
  rcases q with _ | _ | k
  · omega
  · omega
  · simp only [Nat.add_sub_cancel]
    induction k with
    | zero => decide
    | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      omega

private theorem triCeilAux_spec (m cur fuel : ℕ) (hcur : 1 ≤ cur)
    (hprev : ∀ p, 1 ≤ p → p < cur → Nat.choose p 2 < m)
    (hfuel : m ≤ Nat.choose (cur + fuel) 2) :
    let q := triCeilAux m cur fuel
    1 ≤ q ∧ m ≤ Nat.choose q 2 ∧ (∀ p, 1 ≤ p → p < q → Nat.choose p 2 < m) := by
  induction fuel generalizing cur with
  | zero =>
    simp only [triCeilAux, add_zero] at hfuel ⊢
    exact ⟨hcur, hfuel, hprev⟩
  | succ fuel ih =>
    simp only [triCeilAux]
    split_ifs with hle
    · exact ⟨hcur, hle, hprev⟩
    · refine ih (cur + 1) (by omega) ?_ (by rwa [Nat.add_right_comm])
      intro p hp1 hp2
      by_cases heq : p = cur
      · subst heq; omega
      · exact hprev p hp1 (by omega)

theorem triCeil_spec (m : ℕ) :
    let q := triCeil m
    1 ≤ q ∧ m ≤ Nat.choose q 2 ∧ (∀ p, 1 ≤ p → p < q → Nat.choose p 2 < m) := by
  refine triCeilAux_spec m 1 (m + 2) le_rfl (fun p hp1 hp2 => by omega) ?_
  have := choose_two_ge_sub_one (1 + (m + 2)) (by omega)
  omega

theorem triCeil_zero : triCeil 0 = 1 := by decide

theorem triCeil_eq_of_bounds {m q : ℕ} (hq : 1 ≤ q) (hle : m ≤ Nat.choose q 2)
    (hlt : ∀ p, 1 ≤ p → p < q → Nat.choose p 2 < m) : triCeil m = q := by
  rcases triCeil_spec m with ⟨h1, h2, h3⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd (hlt (triCeil m) h1 h) (not_lt_of_ge h2)
  · exact absurd (h3 q hq h) (not_lt_of_ge hle)

theorem triCeil_le_of_le_choose {m t : ℕ} (ht : 1 ≤ t) (h : m ≤ Nat.choose t 2) :
    triCeil m ≤ t := by
  rcases triCeil_spec m with ⟨_, _, h3⟩
  by_contra hgt
  exact absurd (h3 t ht (by omega)) (not_lt_of_ge h)

/-- Exact greedy top-heavy maximum of `1 + ∑_{i < t} 2 ^ dᵢ` over `0 ≤ dᵢ ≤ i` and `∑ dᵢ = E`. -/
@[expose] def phiDegStar (t E : ℕ) : ℕ :=
  let mMiss := Nat.choose t 2 - E
  let q := triCeil mMiss
  let r := Nat.choose q 2 - mMiss
  2 ^ t + 2 ^ r + q - 2 ^ q

@[simp]
theorem phiDegStar_choose (t : ℕ) : phiDegStar t (Nat.choose t 2) = 2 ^ t := by
  unfold phiDegStar
  have hc : Nat.choose 1 2 = 0 := by decide
  have hp : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  simp only [Nat.sub_self, triCeil_zero, hc, pow_zero, pow_one]
  omega

theorem phiDegStar_of_le_sub_one {t E : ℕ} (ht : 1 ≤ t) (hE : E ≤ t - 1) :
    phiDegStar t E = t + 2 ^ E := by
  unfold phiDegStar
  dsimp only
  by_cases ht1 : t = 1
  · subst ht1
    have hE0 : E = 0 := by omega
    subst hE0
    decide
  · have hstep : Nat.choose t 2 = Nat.choose (t - 1) 2 + (t - 1) := by
      cases t with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right]
        ring
    by_cases hEtop : E = t - 1
    · subst hEtop
      have hmiss : Nat.choose t 2 - (t - 1) = Nat.choose (t - 1) 2 := by omega
      have hq : triCeil (Nat.choose t 2 - (t - 1)) = t - 1 := by
        rw [hmiss]
        by_cases ht2 : t = 2
        · subst ht2; decide
        · refine triCeil_eq_of_bounds (by omega) le_rfl fun p _ hp => ?_
          have hstep' : Nat.choose (t - 1) 2 = Nat.choose (t - 2) 2 + (t - 2) := by
            rcases t with _ | _ | k
            · omega
            · omega
            · have h1 : k + 1 + 1 - 1 = k + 1 := by omega
              have h2 : k + 1 + 1 - 2 = k := by omega
              rw [h1, h2, Nat.choose_succ_succ, Nat.choose_one_right]; ring
          have hmono := Nat.choose_le_choose 2 (show p ≤ t - 2 by omega)
          omega
      rw [hq, hmiss, Nat.sub_self, pow_zero]
      have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
        cases t with
        | zero => omega
        | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
      omega
    · have hq : triCeil (Nat.choose t 2 - E) = t := by
        refine triCeil_eq_of_bounds ht (Nat.sub_le _ _) ?_
        intro p _ hp
        have hchoose : Nat.choose p 2 ≤ Nat.choose (t - 1) 2 :=
          Nat.choose_le_choose 2 (by omega)
        omega
      have hle : E ≤ Nat.choose t 2 := le_trans hE (choose_two_ge_sub_one t (by omega))
      have hr : Nat.choose t 2 - (Nat.choose t 2 - E) = E := Nat.sub_sub_self hle
      simp only [hq, hr]
      rw [Nat.add_assoc (2 ^ t), Nat.add_sub_cancel_left, add_comm]

/-- Greedy top-heavy degree sequence attaining `phiDegStar t E`. -/
def greedyDegSeq (t E : ℕ) (i : Fin t) : ℕ :=
  let mMiss := Nat.choose t 2 - E
  let q := triCeil mMiss
  let r := Nat.choose q 2 - mMiss
  if i.val + 1 < q then 0
  else if i.val + 1 = q then r
  else i.val

private theorem greedy_rem_lt {t E : ℕ} :
    let mMiss := Nat.choose t 2 - E
    let q := triCeil mMiss
    Nat.choose q 2 - mMiss ≤ q - 1 := by
  intro mMiss q
  rcases triCeil_spec mMiss with ⟨hq1, hq2, hq3⟩
  change 1 ≤ q at hq1
  change mMiss ≤ Nat.choose q 2 at hq2
  by_cases hm0 : mMiss = 0
  · have hqeq : q = 1 := by change triCeil mMiss = 1; rw [hm0]; exact triCeil_zero
    rw [hqeq, hm0]
    decide
  · have hq2' : 2 ≤ q := by
      by_contra hlt
      have hq1' : q = 1 := by omega
      rw [hq1'] at hq2
      have hc : Nat.choose 1 2 = 0 := by decide
      omega
    have hprev := hq3 (q - 1) (by omega) (by omega)
    have hstep : Nat.choose q 2 = Nat.choose (q - 1) 2 + (q - 1) := by
      cases hq_eq : q with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right]
        ring
    omega

private theorem greedyDegSeq_spec {t E : ℕ} (hE : E ≤ Nat.choose t 2) :
    (∀ i : Fin t, greedyDegSeq t E i ≤ i.val) ∧
    (∑ i : Fin t, greedyDegSeq t E i = E) ∧
    (1 + ∑ i : Fin t, 2 ^ greedyDegSeq t E i = phiDegStar t E) := by
  cases t with
  | zero =>
    simp only [Nat.choose_zero_succ, Nat.le_zero] at hE
    subst hE
    refine ⟨fun i => i.elim0, ?_, ?_⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      decide
  | succ t' =>
    set t := t' + 1
    have ht : 1 ≤ t := by omega
    set mMiss := Nat.choose t 2 - E
    set q := triCeil mMiss
    set r := Nat.choose q 2 - mMiss
    rcases triCeil_spec mMiss with ⟨hq1, hq2, _⟩
    have hqt : q ≤ t := triCeil_le_of_le_choose ht (Nat.sub_le _ _)
    have hr : r ≤ q - 1 := greedy_rem_lt
    have hbd : ∀ i : Fin t, greedyDegSeq t E i ≤ i.val := by
      intro i
      change (if i.val + 1 < q then 0 else if i.val + 1 = q then r else i.val) ≤ i.val
      split_ifs with h1 h2
      · exact Nat.zero_le _
      · omega
      · exact le_rfl
    have hdiff : ∑ i : Fin t, (i.val - greedyDegSeq t E i) = mMiss := by
      have hcongr : ∑ i : Fin t, (i.val - greedyDegSeq t E i) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < q - 1), i.val) + (q - 1 - r) := by
        let qIdx : Fin t := ⟨q - 1, by omega⟩
        have hsplit : ∑ i : Fin t, (i.val - greedyDegSeq t E i) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < q - 1),
              (i.val - greedyDegSeq t E i)) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin t => ¬(i.val < q - 1)),
              (i.val - greedyDegSeq t E i)) := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hsplit]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hilt : i.val < q - 1 := (Finset.mem_filter.mp hi).2
          have hltq : i.val + 1 < q := by omega
          change i.val - (if i.val + 1 < q then 0 else if i.val + 1 = q then r else i.val) = i.val
          simp only [hltq, ↓reduceIte, Nat.sub_zero]
        · have hmem : qIdx ∈ Finset.univ.filter (fun i : Fin t => ¬(i.val < q - 1)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, show ¬(q - 1 < q - 1) by omega⟩
          rw [← Finset.add_sum_erase _ (fun i : Fin t => i.val - greedyDegSeq t E i) hmem]
          have hqval : qIdx.val - greedyDegSeq t E qIdx = q - 1 - r := by
            have h1 : ¬(q - 1 + 1 < q) := by omega
            have h2 : q - 1 + 1 = q := by omega
            change q - 1 - (if q - 1 + 1 < q then 0 else if q - 1 + 1 = q then r else q - 1) =
              q - 1 - r
            rw [ite_eq_right_iff.mpr (fun hc => absurd hc h1),
              ite_eq_left_iff.mpr (fun hc => absurd h2 hc)]
          have hzero : ∑ i ∈ (Finset.univ.filter (fun i : Fin t => ¬(i.val < q - 1))).erase qIdx,
              (i.val - greedyDegSeq t E i) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            rcases Finset.mem_erase.mp hi with ⟨hne, hf⟩
            have hge := (Finset.mem_filter.mp hf).2
            have hgt : q - 1 < i.val := by
              have : i.val ≠ q - 1 := fun h => hne (Fin.ext h)
              omega
            have h1 : ¬(i.val + 1 < q) := by omega
            have h2 : ¬(i.val + 1 = q) := by omega
            change i.val - (if i.val + 1 < q then 0 else if i.val + 1 = q then r else i.val) = 0
            simp only [h1, h2, ↓reduceIte, Nat.sub_self]
          rw [hqval, hzero, add_zero]
      rw [hcongr]
      have htri : ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < q - 1), i.val =
          Nat.choose (q - 1) 2 := by
        rw [← TopoDAG.list_finRange_sum_eq_filter_sum (by omega) (fun i : Fin t => i.val)]
        have hsum_q := TopoDAG.list_finRange_sum_eq_filter_sum (t := q - 1) le_rfl
          (fun i : Fin (q - 1) => i.val)
        have hfilt_univ :
            Finset.univ.filter (fun j : Fin (q - 1) => j.val < q - 1) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, i.isLt, and_self]
        rw [hfilt_univ, TopoDAG.sum_fin_val_eq_choose_two] at hsum_q
        exact hsum_q
      rw [htri]
      have hstep : Nat.choose q 2 = Nat.choose (q - 1) 2 + (q - 1) := by
        cases hq_eq : q with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right]
          ring
      change Nat.choose (q - 1) 2 + (q - 1 - r) = mMiss
      have hq1' : 1 ≤ q := hq1
      have hq2' : mMiss ≤ Nat.choose q 2 := hq2
      omega
    have hsumE : ∑ i : Fin t, greedyDegSeq t E i = E := by
      have hadd : (∑ i : Fin t, greedyDegSeq t E i) + ∑ i : Fin t, (i.val - greedyDegSeq t E i) =
          ∑ i : Fin t, i.val := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hbd i)
      rw [hdiff, TopoDAG.sum_fin_val_eq_choose_two] at hadd
      omega
    have hpow : 1 + ∑ i : Fin t, 2 ^ greedyDegSeq t E i = phiDegStar t E := by
      have hgeom : ∀ s (hs : s ≤ t),
          1 + ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < s), 2 ^ i.val = 2 ^ s := by
        intro s hs
        induction s with
        | zero =>
          simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero, pow_zero]
        | succ s ihs =>
          have hsp : Finset.univ.filter (fun i : Fin t => i.val < s + 1) =
              insert ⟨s, hs⟩ (Finset.univ.filter (fun i : Fin t => i.val < s)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          rw [hsp, Finset.sum_insert]
          · have := ihs (Nat.le_of_succ_le hs)
            change 1 + (2 ^ s + ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < s),
                2 ^ i.val) = _
            rw [pow_succ]; omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false,
              not_false_eq_true]
      have hfull : 1 + ∑ i : Fin t, 2 ^ i.val = 2 ^ t := by
        have := hgeom t le_rfl
        have heq : Finset.univ.filter (fun i : Fin t => i.val < t) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, i.isLt, and_self]
        rwa [heq] at this
      have hqgeom := hgeom q hqt
      have hsplit1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin t => i.val < q) (fun i : Fin t => 2 ^ greedyDegSeq t E i)).symm
      have hsplit2 := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin t => i.val < q) (fun i : Fin t => 2 ^ i.val)).symm
      have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin t => ¬(i.val < q)),
            2 ^ greedyDegSeq t E i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin t => ¬(i.val < q)), 2 ^ i.val := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hge := (Finset.mem_filter.mp hi).2
        have h1 : ¬(i.val + 1 < q) := by omega
        have h2 : ¬(i.val + 1 = q) := by omega
        change 2 ^ (if i.val + 1 < q then 0 else if i.val + 1 = q then r else i.val) = 2 ^ i.val
        simp only [h1, h2, ↓reduceIte]
      have hhead : ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < q),
            2 ^ greedyDegSeq t E i = (q - 1) + 2 ^ r := by
        let qIdx : Fin t := ⟨q - 1, by omega⟩
        have hmem : qIdx ∈ Finset.univ.filter (fun i : Fin t => i.val < q) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show q - 1 < q by omega⟩
        rw [← Finset.add_sum_erase _ (fun i : Fin t => 2 ^ greedyDegSeq t E i) hmem]
        have hqval : 2 ^ greedyDegSeq t E qIdx = 2 ^ r := by
          have h1 : ¬(q - 1 + 1 < q) := by omega
          have h2 : q - 1 + 1 = q := by omega
          change 2 ^ (if q - 1 + 1 < q then 0 else if q - 1 + 1 = q then r else q - 1) = 2 ^ r
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc h1),
            ite_eq_left_iff.mpr (fun hc => absurd h2 hc)]
        have hones : ∑ i ∈ (Finset.univ.filter (fun i : Fin t => i.val < q)).erase qIdx,
            2 ^ greedyDegSeq t E i = q - 1 := by
          have hc : ∑ i ∈ (Finset.univ.filter (fun i : Fin t => i.val < q)).erase qIdx,
              2 ^ greedyDegSeq t E i =
              ∑ _i ∈ (Finset.univ.filter (fun i : Fin t => i.val < q)).erase qIdx, (1 : ℕ) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rcases Finset.mem_erase.mp hi with ⟨hne, hf⟩
            have hlt := (Finset.mem_filter.mp hf).2
            have hltq : i.val + 1 < q := by
              have : i.val ≠ q - 1 := fun h => hne (Fin.ext h)
              omega
            change 2 ^ (if i.val + 1 < q then 0 else if i.val + 1 = q then r else i.val) = 1
            simp only [hltq, ↓reduceIte, pow_zero]
          rw [hc, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hmem]
          have hcard := TopoDAG.list_finRange_sum_eq_filter_sum hqt (fun _ : Fin t => (1 : ℕ))
          simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one,
            List.length_finRange, Finset.sum_const] at hcard
          omega
        rw [hqval, hones]
        ring
      have hpowle : 2 ^ q ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hqt
      unfold phiDegStar
      change 1 + ∑ i : Fin t, 2 ^ greedyDegSeq t E i = 2 ^ t + 2 ^ r + q - 2 ^ q
      omega
    exact ⟨hbd, hsumE, hpow⟩

/-- Exact attainment of `phiDegStar t E` for every `0 ≤ E ≤ Nat.choose t 2`. -/
theorem exists_degSeq_phiDegStar {t E : ℕ} (hE : E ≤ Nat.choose t 2) :
    ∃ d : Fin t → ℕ, (∀ i : Fin t, d i ≤ i.val) ∧ (∑ i : Fin t, d i = E) ∧
      1 + ∑ i : Fin t, 2 ^ d i = phiDegStar t E :=
  ⟨greedyDegSeq t E, greedyDegSeq_spec hE⟩

/-- **Degree-only edge-density law.** Every valid topological degree sequence
`0 ≤ dᵢ ≤ i` satisfies `1 + ∑ 2 ^ dᵢ ≤ phiDegStar t (∑ dᵢ)`. -/
theorem sum_two_pow_le_phiDegStar {t : ℕ} (d : Fin t → ℕ) (hd : ∀ i : Fin t, d i ≤ i.val) :
    1 + ∑ i : Fin t, 2 ^ d i ≤ phiDegStar t (∑ i : Fin t, d i) := by
  set E := ∑ i : Fin t, d i
  have hE : E ≤ Nat.choose t 2 := by
    rw [← TopoDAG.sum_fin_val_eq_choose_two]
    exact Finset.sum_le_sum fun i _ => hd i
  let B := t * t + 1
  let score (f : Fin t → Fin t) : ℕ :=
    (∑ i : Fin t, 2 ^ (f i).val) * (t * t * t + 1) + ∑ i : Fin t, (i.val + 1) * (f i).val
  let valid : Finset (Fin t → Fin t) :=
    Finset.univ.filter (fun f => (∀ i : Fin t, (f i).val ≤ i.val) ∧ ∑ i : Fin t, (f i).val = E)
  let df : Fin t → Fin t := fun i => ⟨d i, Nat.lt_of_le_of_lt (hd i) i.isLt⟩
  have hdf : df ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, rfl⟩
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image valid score ⟨df, hdf⟩
  rcases (Finset.mem_filter.mp hf).2 with ⟨hf_bd, hf_sum⟩
  have hno_gap : ∀ j i : Fin t, j.val < i.val → ¬(0 < (f j).val ∧ (f i).val < i.val) := by
    intro j i hji ⟨hjpos, hilt⟩
    by_cases hcmp : (f j).val ≤ (f i).val
    · let g : Fin t → Fin t := fun k =>
        if k = j then ⟨(f j).val - 1, by omega⟩
        else if k = i then ⟨(f i).val + 1, by omega⟩
        else f k
      have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hji
      have hg_bd : ∀ k : Fin t, (g k).val ≤ k.val := by
        intro k
        simp only [g]
        split_ifs with h1 h2
        · subst h1; exact le_trans (Nat.sub_le _ 1) (hf_bd k)
        · subst h2; exact Nat.succ_le_of_lt hilt
        · exact hf_bd k
      have hg_sum : ∑ k : Fin t, (g k).val = E := by
        rw [← hf_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i⟩)]
        conv_rhs =>
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase j).erase i, (g k).val =
            ∑ k ∈ (Finset.univ.erase j).erase i, (f k).val := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp only [g, hkj, hki, ↓reduceIte]
        have hgj : (g j).val = (f j).val - 1 := by simp only [g, ↓reduceIte]
        have hgi : (g i).val = (f i).val + 1 := by simp only [g, hne.symm, ↓reduceIte]
        omega
      have hg_mem : g ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_bd, hg_sum⟩
      have hle_sc := hmax g hg_mem
      have hpow_inc : ∑ k : Fin t, 2 ^ (f k).val < ∑ k : Fin t, 2 ^ (g k).val := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i⟩)]
        conv_rhs =>
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase j).erase i, 2 ^ (g k).val =
            ∑ k ∈ (Finset.univ.erase j).erase i, 2 ^ (f k).val := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp only [g, hkj, hki, ↓reduceIte]
        have hgj : (g j).val = (f j).val - 1 := by simp only [g, ↓reduceIte]
        have hgi : (g i).val = (f i).val + 1 := by simp only [g, hne.symm, ↓reduceIte]
        rw [hrest, hgj, hgi]
        have hpair : 2 ^ (f j).val + 2 ^ (f i).val < 2 ^ ((f j).val - 1) + 2 ^ ((f i).val + 1) := by
          nat_log
        rw [← add_assoc, ← add_assoc]
        exact Nat.add_lt_add_right hpair _
      have hwt_bd : ∑ k : Fin t, (k.val + 1) * (f k).val ≤ t * t * t := by
        calc ∑ k : Fin t, (k.val + 1) * (f k).val
            ≤ ∑ _k : Fin t, t * t :=
              Finset.sum_le_sum fun k _ => Nat.mul_le_mul k.isLt (le_of_lt (f k).isLt)
          _ = t * (t * t) := by rw [Finset.sum_const, smul_eq_mul, Finset.card_fin]
          _ = t * t * t := by ring
      have : score f < score g := by
        dsimp only [score]
        have hmul : (∑ k : Fin t, 2 ^ (f k).val + 1) * (t * t * t + 1) ≤
            (∑ k : Fin t, 2 ^ (g k).val) * (t * t * t + 1) :=
          Nat.mul_le_mul_right _ hpow_inc
        rw [Nat.add_mul, one_mul] at hmul
        omega
      omega
    · have hgt : (f i).val < (f j).val := by omega
      let g : Fin t → Fin t := fun k => if k = j then f i else if k = i then f j else f k
      have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hji
      have hg_bd : ∀ k : Fin t, (g k).val ≤ k.val := by
        intro k
        simp only [g]
        split_ifs with h1 h2
        · subst h1; have := hf_bd k; omega
        · subst h2; have := hf_bd j; omega
        · exact hf_bd k
      have hg_sum : ∑ k : Fin t, (g k).val = E := by
        rw [← hf_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i⟩)]
        conv_rhs =>
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase j).erase i, (g k).val =
            ∑ k ∈ (Finset.univ.erase j).erase i, (f k).val := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp only [g, hkj, hki, ↓reduceIte]
        have hgj : g j = f i := by simp only [g, ↓reduceIte]
        have hgi : g i = f j := by simp only [g, hne.symm, ↓reduceIte]
        rw [hrest, hgj, hgi]
        ring
      have hg_mem : g ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_bd, hg_sum⟩
      have hle_sc := hmax g hg_mem
      have hpow_eq : ∑ k : Fin t, 2 ^ (g k).val = ∑ k : Fin t, 2 ^ (f k).val := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i⟩)]
        conv_rhs =>
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase j).erase i, 2 ^ (g k).val =
            ∑ k ∈ (Finset.univ.erase j).erase i, 2 ^ (f k).val := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp only [g, hkj, hki, ↓reduceIte]
        have hgj : g j = f i := by simp only [g, ↓reduceIte]
        have hgi : g i = f j := by simp only [g, hne.symm, ↓reduceIte]
        rw [hrest, hgj, hgi]
        ring
      have hwt_inc : ∑ k : Fin t, (k.val + 1) * (f k).val < ∑ k : Fin t,
          (k.val + 1) * (g k).val := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i⟩)]
        conv_rhs =>
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase j).erase i, (k.val + 1) * (g k).val =
            ∑ k ∈ (Finset.univ.erase j).erase i, (k.val + 1) * (f k).val := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp only [g, hkj, hki, ↓reduceIte]
        have hgj : g j = f i := by simp only [g, ↓reduceIte]
        have hgi : g i = f j := by simp only [g, hne.symm, ↓reduceIte]
        rw [hrest, hgj, hgi]
        have : (j.val + 1) * (f j).val + (i.val + 1) * (f i).val <
            (j.val + 1) * (f i).val + (i.val + 1) * (f j).val := by nlinarith
        omega
      have : score f < score g := by dsimp only [score]; rw [hpow_eq]; omega
      omega
  -- Prove `f` agrees pointwise with `greedyDegSeq t E`.
  have hfeq : ∀ k : Fin t, (f k).val = greedyDegSeq t E k := by
    by_contra hne
    push Not at hne
    obtain ⟨k₀, hk₀⟩ := hne
    have hgre := greedyDegSeq_spec hE
    rcases lt_or_gt_of_ne hk₀ with hlt | hgt
    · have hle_all : ∀ m : Fin t, (f m).val ≤ greedyDegSeq t E m := by
        intro m
        rcases lt_trichotomy m.val k₀.val with hmk | hmk | hmk
        · have hklt : (f k₀).val < k₀.val := lt_of_lt_of_le hlt (hgre.1 k₀)
          have hfm0 : (f m).val = 0 := by
            by_contra hmpos
            exact hno_gap m k₀ hmk ⟨by omega, hklt⟩
          rw [hfm0]; exact Nat.zero_le _
        · have : m = k₀ := Fin.ext hmk; subst this; exact le_of_lt hlt
        · have hgkpos : 0 < greedyDegSeq t E k₀ := by omega
          have hgm : greedyDegSeq t E m = m.val := by
            simp only [greedyDegSeq] at hgkpos ⊢
            split_ifs at hgkpos with h1 h2
            · omega
            · have ha : ¬(m.val + 1 < triCeil (Nat.choose t 2 - E)) := by omega
              have hb : ¬(m.val + 1 = triCeil (Nat.choose t 2 - E)) := by omega
              simp only [ha, hb, ↓reduceIte]
            · have ha : ¬(m.val + 1 < triCeil (Nat.choose t 2 - E)) := by omega
              have hb : ¬(m.val + 1 = triCeil (Nat.choose t 2 - E)) := by omega
              simp only [ha, hb, ↓reduceIte]
          rw [hgm]; exact hf_bd m
      have hsumlt : ∑ m : Fin t, (f m).val < ∑ m : Fin t, greedyDegSeq t E m :=
        Finset.sum_lt_sum (fun m _ => hle_all m) ⟨k₀, Finset.mem_univ k₀, hlt⟩
      rw [hf_sum, hgre.2.1] at hsumlt
      exact lt_irrefl _ hsumlt
    · have hge_all : ∀ m : Fin t, greedyDegSeq t E m ≤ (f m).val := by
        intro m
        rcases lt_trichotomy m.val k₀.val with hmk | hmk | hmk
        · have hgklt : greedyDegSeq t E k₀ < k₀.val := lt_of_lt_of_le hgt (hf_bd k₀)
          have hgm0 : greedyDegSeq t E m = 0 := by
            simp only [greedyDegSeq] at hgklt ⊢
            split_ifs at hgklt with h1 h2
            · have : m.val + 1 < triCeil (Nat.choose t 2 - E) := by omega
              simp only [this, ↓reduceIte]
            · have : m.val + 1 < triCeil (Nat.choose t 2 - E) := by omega
              simp only [this, ↓reduceIte]
            · omega
          rw [hgm0]; exact Nat.zero_le _
        · have : m = k₀ := Fin.ext hmk; subst this; exact le_of_lt hgt
        · have hfkpos : 0 < (f k₀).val := by omega
          have hfm : (f m).val = m.val := by
            by_contra hmlt
            exact hno_gap k₀ m hmk ⟨hfkpos, lt_of_le_of_ne (hf_bd m) hmlt⟩
          rw [hfm]; exact hgre.1 m
      have hsumlt : ∑ m : Fin t, greedyDegSeq t E m < ∑ m : Fin t, (f m).val :=
        Finset.sum_lt_sum (fun m _ => hge_all m) ⟨k₀, Finset.mem_univ k₀, hgt⟩
      rw [hf_sum, hgre.2.1] at hsumlt
      exact lt_irrefl _ hsumlt
  have hsc := hmax df hdf
  have hpow_le : ∑ i : Fin t, 2 ^ (df i).val ≤ ∑ i : Fin t, 2 ^ (f i).val := by
    by_contra hlt
    push Not at hlt
    have hwt_bd : ∑ k : Fin t, (k.val + 1) * (f k).val ≤ t * t * t := by
      calc ∑ k : Fin t, (k.val + 1) * (f k).val
          ≤ ∑ _k : Fin t, t * t :=
            Finset.sum_le_sum fun k _ => Nat.mul_le_mul k.isLt (le_of_lt (f k).isLt)
        _ = t * (t * t) := by rw [Finset.sum_const, smul_eq_mul, Finset.card_fin]
        _ = t * t * t := by ring
    dsimp only [score] at hsc
    have hmul : (∑ k : Fin t, 2 ^ (f k).val + 1) * (t * t * t + 1) ≤
        (∑ k : Fin t, 2 ^ (df k).val) * (t * t * t + 1) := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have hgr := (greedyDegSeq_spec hE).2.2
  have heq_sum : ∑ i : Fin t, 2 ^ (f i).val = ∑ i : Fin t, 2 ^ greedyDegSeq t E i :=
    Finset.sum_congr rfl fun i _ => by rw [hfeq i]
  change 1 + ∑ i : Fin t, 2 ^ (df i).val ≤ phiDegStar t E
  omega

theorem TopoDAG.phiDeg_le_phiDegStar {t : ℕ} (G : TopoDAG t) :
    G.phiDeg ≤ phiDegStar t G.edgeCount := by
  rw [phiDeg_eq_one_add_sum, edgeCount_eq_sum_inDeg]
  exact sum_two_pow_le_phiDegStar G.inDeg G.inDeg_le

/-! ### Monotone chains and negation-dependency DAGs of canonical De Morgan programs -/

/-- A monotone chain `x₀ ≤ x₁ ≤ ⋯ ≤ xₘ` in `{0, 1} ^ n`. -/
structure MonoChain (n m : ℕ) where
  /-- Points of the chain. -/
  pts : Fin (m + 1) → (Fin n → Bool)
  /-- Coordinatewise monotonicity at every step. -/
  mono : ∀ r : Fin m, ∀ i : Fin n, pts r.castSucc i ≤ pts r.succ i

/-- A strictly increasing chain `x₀ < x₁ < ⋯ < xₘ` in `{0, 1} ^ n`. -/
structure StrictMonoChain (n m : ℕ) extends MonoChain n m where
  /-- Strict increase at every step. -/
  strict : ∀ r : Fin m, pts r.castSucc ≠ pts r.succ

/-- Canonical strictly increasing chain of length `n` flipping coordinates `0, 1, ..., n - 1`. -/
@[expose] def canonicalChain (n : ℕ) : StrictMonoChain n n where
  pts r i := decide (i.val < r.val)
  mono r i := by
    by_cases h : i.val < r.val
    · have h' : i.val < r.val + 1 := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, h, h', decide_true, Bool.le_refl]
    · simp only [Fin.val_castSucc, h, decide_false, Bool.false_le]
  strict r h := by
    have hval := congrFun h ⟨r.val, r.isLt⟩
    simp only [Fin.val_castSucc, Fin.val_succ, lt_self_iff_false, decide_false,
      Nat.lt_succ_self, decide_true] at hval
    cases hval

instance (n : ℕ) : Inhabited (StrictMonoChain n n) := ⟨canonicalChain n⟩
instance (n : ℕ) : Inhabited (MonoChain n n) := ⟨(canonicalChain n).toMonoChain⟩

theorem MonoChain.mono_le {n m : ℕ} (X : MonoChain n m) {a b : Fin (m + 1)} (hab : a.val ≤ b.val)
    (i : Fin n) : X.pts a i ≤ X.pts b i := by
  induction hb : b.val generalizing b with
  | zero =>
    have ha0 : a = b := Fin.ext (by omega)
    subst ha0
    exact Bool.le_refl _
  | succ k ih =>
    by_cases heq : a.val = k + 1
    · have hab' : a = b := Fin.ext (by omega)
      subst hab'
      exact Bool.le_refl _
    · have hk : k < m := by omega
      have h1 : X.pts a i ≤ X.pts ⟨k, by omega⟩ i :=
        ih (b := ⟨k, by omega⟩) (show a.val ≤ k by omega) rfl
      have h2 : X.pts (Fin.castSucc ⟨k, hk⟩) i ≤ X.pts (Fin.succ ⟨k, hk⟩) i := X.mono ⟨k, hk⟩ i
      have hsucc : Fin.succ ⟨k, hk⟩ = b := Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [hsucc] at h2
      exact le_trans h1 h2

variable {n g : ℕ}

/-- Value of the `i`-th negation gate of `p` on input `x`. -/
@[expose] def evalNot (p : Program Boolean.signature n g) (x : BitString n)
    (i : Fin p.notCount) : Bool :=
  p.eval Boolean.interpretation x (p.notGate i)

/-- Negation-gate output profile `ν(x) ∈ {0, 1} ^ t`. -/
@[expose] def nu (p : Program Boolean.signature n g) (x : BitString n) : Fin p.notCount → Bool :=
  evalNot p x

/-- Single-pass bottom-up pass for `(p, target)`: returns `(wireReach, notArgReach)` where
`wireReach : Vector Bool g` records monotone reachability from gate `target` to every gate of `p`,
and `notArgReach : List Bool` records monotone reachability from `target` to the input wire of
each `.not` gate of `p` in topological order. -/
@[expose] def reachMonPass {n : ℕ} :
    {g : ℕ} → Program Boolean.signature n g → ℕ → Vector Bool g × List Bool
  | _, .empty, _ => (#v[], [])
  | g + 1, .gate p line, target =>
    let res := reachMonPass p target
    let prior := res.1
    let wireVal : Wire n g → Bool := Wire.elim (fun _ => false) (fun j => prior[j])
    match line.op, line.wires with
    | .const _, _ => (prior.push false, res.2)
    | .not, ws => (prior.push (decide (g = target)), res.2 ++ [wireVal (ws 0)])
    | .and, ws => (prior.push (wireVal (ws 0) || wireVal (ws 1)), res.2)
    | .or, ws => (prior.push (wireVal (ws 0) || wireVal (ws 1)), res.2)

/-- Length of the `.not`-argument reachability list returned by `reachMonPass` equals `p.notCount`.
-/
@[simp, scoped grind =] theorem length_reachMonPass_snd (p : Program Boolean.signature n g)
    (target : ℕ) : (reachMonPass p target).2.length = p.notCount := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    rcases line with ⟨op, ws⟩
    cases op <;> simp [reachMonPass, ih]

/-- Whether gate index `target` reaches wire `w` of `p` along a monotone-only path. -/
private def reachMonWire (p : Program Boolean.signature n g) (target : ℕ) : Wire n g → Bool :=
  Wire.elim (fun _ => false) (fun k => (reachMonPass p target).1[k])

/-- No negation gate reaches a primary input wire along a monotone-only path. -/
@[local simp] private theorem reachMonWire_input (p : Program Boolean.signature n g)
    (target : ℕ) (i : Fin n) : reachMonWire p target (.input i) = false := rfl

/-- Appending a gate preserves monotone reachability on all prior wires. -/
@[local simp] private theorem reachMonWire_gate_castSucc (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) (target : ℕ) (w : Wire n g) :
    reachMonWire (p.gate line) target w.castSucc = reachMonWire p target w := by
  cases w with
  | input _ => rfl
  | gate j =>
    rcases line with ⟨op, ws⟩
    cases op <;> simp [reachMonWire, reachMonPass]

/-- Monotone reachability at the newly appended last gate. -/
@[local simp] private theorem reachMonWire_gate_last (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) (target : ℕ) :
    reachMonWire (p.gate line) target (.gate (Fin.last g)) =
      match line.op, line.wires with
      | .const _, _ => false
      | .not, _ => decide (g = target)
      | .and, ws => reachMonWire p target (ws 0) || reachMonWire p target (ws 1)
      | .or, ws => reachMonWire p target (ws 0) || reachMonWire p target (ws 1) := by
  rcases line with ⟨op, ws⟩
  cases op <;> simp [reachMonWire, reachMonPass]

/-- If gate `target` reaches gate `k` along a monotone-only path, then `target ≤ k`. -/
private theorem reachMonWire_le (p : Program Boolean.signature n g) {target : ℕ} {k : Fin g} :
    reachMonWire p target (.gate k) = true → target ≤ k.val := by
  induction p with
  | empty => exact Fin.elim0 k
  | @gate g p line ih =>
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · rcases line with ⟨op, ws⟩
      cases op with
      | const _ => simp
      | not => simp only [reachMonWire_gate_last, decide_eq_true_eq, Fin.val_last]; omega
      | and | or =>
        simp only [reachMonWire_gate_last, Bool.or_eq_true, Fin.val_last]
        rintro (h | h)
        · cases hw : ws 0 with
          | input _ => simp [hw] at h
          | gate j => rw [hw] at h; exact le_trans (ih h) (Nat.le_of_lt j.isLt)
        · cases hw : ws 1 with
          | input _ => simp [hw] at h
          | gate j => rw [hw] at h; exact le_trans (ih h) (Nat.le_of_lt j.isLt)
    · intro h
      have h' : reachMonWire p target (.gate k') = true := by
        simpa only [← Wire.castSucc_gate, reachMonWire_gate_castSucc] using h
      exact ih h'

private theorem mapWires_castSucc_eq_not {n g : ℕ} {l : Line Boolean.signature n g}
    {ws : Fin 1 → Wire n (g + 1)} (hl : l.mapWires Wire.Renaming.castSucc = ⟨.not, ws⟩) :
    ∃ ws₀ : Fin 1 → Wire n g, l = ⟨.not, ws₀⟩ ∧ ws 0 = (ws₀ 0).castSucc := by
  rcases l with ⟨op₀, ws₀⟩
  have hop₀ : op₀ = .not := by simpa [Line.mapWires] using congrArg Line.op hl
  subst hop₀
  refine ⟨ws₀, rfl, ?_⟩
  have := congrArg (fun l : Line Boolean.signature n (g + 1) =>
    match l with | ⟨.not, w⟩ => w 0 | _ => .gate (Fin.last g)) hl
  simpa [Line.mapWires] using this.symm

private theorem getElem_reachMonPass_snd (p : Program Boolean.signature n g) (target : ℕ)
    (i : Fin p.notCount) {ws : Fin 1 → Wire n g} (hl : p.lines (p.notGate i) = ⟨.not, ws⟩) :
    (reachMonPass p target).2[i.val]'(by rw [length_reachMonPass_snd]; exact i.isLt) =
      reachMonWire p target (ws 0) := by
  induction p with
  | empty => exact Fin.elim0 i
  | @gate g p line ih =>
    rcases line with ⟨op, ws'⟩
    cases op with
    | const c | and | or =>
      have hgate : (p.gate ⟨_, ws'⟩).notGate i = (p.notGate i).castSucc := by
        simp [Program.notGate, Program.notList]
      rw [hgate, Program.lines_gate_castSucc] at hl
      obtain ⟨ws₀, hl₀, hw0⟩ := mapWires_castSucc_eq_not hl
      rw [hw0, reachMonWire_gate_castSucc]
      exact ih i hl₀
    | not =>
      by_cases hlt : i.val < p.notCount
      · let i' : Fin p.notCount := ⟨i.val, hlt⟩
        have hgate : (p.gate ⟨.not, ws'⟩).notGate i = (p.notGate i').castSucc := by
          simp only [Program.notGate, Program.notList]
          rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
        rw [hgate, Program.lines_gate_castSucc] at hl
        obtain ⟨ws₀, hl₀, hw0⟩ := mapWires_castSucc_eq_not hl
        rw [hw0, reachMonWire_gate_castSucc]
        simp only [reachMonPass]
        rw [List.getElem_append_left (by rw [length_reachMonPass_snd]; exact hlt)]
        exact ih i' hl₀
      · have hi_eq : i.val = p.notCount := by
          have := i.isLt
          simp only [Program.notCount_gate, Boolean.notCost_not] at this
          omega
        have hgate : (p.gate ⟨.not, ws'⟩).notGate i = Fin.last g := by
          simp only [Program.notGate, Program.notList]
          rw [List.getElem_append_right (by simp [hi_eq])]
          simp [hi_eq]
        rw [hgate, Program.lines_gate_last] at hl
        obtain ⟨_, hl₀, hw0⟩ := mapWires_castSucc_eq_not hl
        cases hl₀
        rw [hw0, reachMonWire_gate_castSucc]
        simp only [reachMonPass]
        rw [List.getElem_append_right (by rw [length_reachMonPass_snd]; omega)]
        simp [hi_eq, reachMonWire]

/-- Direct monotone-only negation-dependency DAG `G_dir(p)` of a De Morgan program `p`. -/
@[expose] def directNotDAG (p : Program Boolean.signature n g) : TopoDAG p.notCount where
  edge j i :=
    (reachMonPass p (p.notGate j).val).2[i.val]'(by rw [length_reachMonPass_snd]; exact i.isLt)
  edge_lt j i h := by
    have his := p.op_lines_notGate i
    rcases hline : p.lines (p.notGate i) with ⟨op, ws⟩
    rw [hline] at his
    cases his
    rw [getElem_reachMonPass_snd p (p.notGate j).val i hline] at h
    cases hw : ws 0 with
    | input _ => simp [hw] at h
    | gate k =>
      rw [hw] at h
      have hle : (p.notGate j).val ≤ k.val := reachMonWire_le p h
      have hlt_k : k.val < (p.notGate i).val := by
        have hlt' := p.lt_of_lines_wires_eq_gate (p.notGate i)
        rw [hline] at hlt'
        exact hlt' 0 k hw
      have hlt : (p.notGate j).val < (p.notGate i).val := Nat.lt_of_le_of_lt hle hlt_k
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
      · have : i = j := Fin.ext heq; subst this; exact lt_irrefl _ hlt
      · exact lt_irrefl _ (Nat.lt_trans hlt (p.notGate_strictMono hgt))

private theorem bool_and_le_and {a b c d : Bool} (hac : a ≤ c) (hbd : b ≤ d) :
    (a && b) ≤ (c && d) := by
  revert hac hbd; cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem bool_or_le_or {a b c d : Bool} (hac : a ≤ c) (hbd : b ≤ d) :
    (a || b) ≤ (c || d) := by
  revert hac hbd; cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem bool_not_le_not {a b : Bool} (hab : a ≤ b) : (!b) ≤ (!a) := by
  revert hab; cases a <;> cases b <;> decide

private theorem trace_mono_of_reachMon_aux (p : Program Boolean.signature n g)
    {x y : BitString n} (hxy : ∀ k : Fin n, x k ≤ y k) {w : Wire n g}
    (hnu : ∀ k : Fin g, (p.lines k).op = .not → reachMonWire p k.val w = true →
      p.eval Boolean.interpretation x k ≤ p.eval Boolean.interpretation y k) :
    p.trace Boolean.interpretation x w ≤ p.trace Boolean.interpretation y w := by
  induction p with
  | empty =>
    cases w with
    | input i => exact hxy i
    | gate j => exact Fin.elim0 j
  | @gate g p line ih =>
    induction w using Wire.lastCases with
    | castSucc w' =>
      rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      refine ih fun k hk hreach => ?_
      have h := hnu k.castSucc
        (by simpa only [Program.lines_gate_castSucc, Line.mapWires_op] using hk)
        (by simpa only [reachMonWire_gate_castSucc, Fin.val_castSucc] using hreach)
      simpa only [Program.eval_gate_castSucc] using h
    | last =>
      change (p.gate line).eval Boolean.interpretation x (Fin.last g) ≤
        (p.gate line).eval Boolean.interpretation y (Fin.last g)
      rcases line with ⟨op, ws⟩
      cases op with
      | const b =>
        simp only [Program.eval_gate_last, Line.eval, Boolean.interpretation, Bool.le_refl]
      | not =>
        exact hnu (Fin.last g) (by simp) (by simp)
      | and | or =>
        have harg (w' : Wire n g) (hw' : w' = ws 0 ∨ w' = ws 1) :
            p.trace Boolean.interpretation x w' ≤ p.trace Boolean.interpretation y w' :=
          ih fun k hk hr => by
            have h := hnu k.castSucc
              (by simpa only [Program.lines_gate_castSucc, Line.mapWires_op] using hk)
              (by rcases hw' with rfl | rfl <;> simp [hr])
            simpa only [Program.eval_gate_castSucc] using h
        first
          | simpa only [Program.eval_gate_last, Line.eval, Boolean.interpretation,
              Function.comp_apply, Program.trace] using
              bool_and_le_and (harg _ (Or.inl rfl)) (harg _ (Or.inr rfl))
          | simpa only [Program.eval_gate_last, Line.eval, Boolean.interpretation,
              Function.comp_apply, Program.trace] using
              bool_or_le_or (harg _ (Or.inl rfl)) (harg _ (Or.inr rfl))

private theorem trace_mono_of_reachMon (p : Program Boolean.signature n g) {x y : BitString n}
    (hxy : ∀ k : Fin n, x k ≤ y k) {w : Wire n g}
    (hnu : ∀ q : Fin p.notCount, reachMonWire p (p.notGate q).val w = true →
      evalNot p x q ≤ evalNot p y q) :
    p.trace Boolean.interpretation x w ≤ p.trace Boolean.interpretation y w :=
  trace_mono_of_reachMon_aux p hxy fun k hk hreach => by
    obtain ⟨q, rfl⟩ := p.exists_notGate_of_op_eq_not hk
    exact hnu q hreach

/-- Joint anti-monotonicity of each negation gate in `(x, bᵢ(x))`. -/
theorem evalNot_anti_of_inNbrs (p : Program Boolean.signature n g) {x y : BitString n}
    (hxy : ∀ k : Fin n, x k ≤ y k) {i : Fin p.notCount}
    (hb : ∀ u : Fin p.notCount, (directNotDAG p).edge u i = true →
      evalNot p x u ≤ evalNot p y u) :
    evalNot p y i ≤ evalNot p x i := by
  have his := p.op_lines_notGate i
  rcases hl : p.lines (p.notGate i) with ⟨op, ws⟩
  rw [hl] at his
  cases his
  have hchild : p.trace Boolean.interpretation x (ws 0) ≤
      p.trace Boolean.interpretation y (ws 0) :=
    trace_mono_of_reachMon p hxy fun u hu => hb u (by
      change (reachMonPass p (p.notGate u).val).2[i.val]'(by
        rw [length_reachMonPass_snd]; exact i.isLt) = true
      rw [getElem_reachMonPass_snd p (p.notGate u).val i hl, hu])
  unfold evalNot
  rw [p.eval_of_lines_not hl x, p.eval_of_lines_not hl y]
  exact bool_not_le_not hchild

/-- Number of `ν`-transitions of `p` along a monotone chain `X`. -/
def trChain (p : Program Boolean.signature n g) {m : ℕ} (X : MonoChain n m) : ℕ :=
  (Finset.univ.filter (fun r : Fin m => nu p (X.pts r.castSucc) ≠ nu p (X.pts r.succ))).card

/-- Unfolding lemma for `trChain`. -/
theorem trChain_eq (p : Program Boolean.signature n g) {m : ℕ} (X : MonoChain n m) :
    trChain p X =
      (Finset.univ.filter (fun r : Fin m =>
        nu p (X.pts r.castSucc) ≠ nu p (X.pts r.succ))).card := by
  unfold trChain
  rfl

/-- Steps `r` where `vᵢ` flips while all strict transitive ancestors of `vᵢ` stay constant. -/
def minFlipSteps (p : Program Boolean.signature n g) {m : ℕ} (X : MonoChain n m)
    (i : Fin p.notCount) : Finset (Fin m) :=
  Finset.univ.filter (fun r : Fin m =>
    evalNot p (X.pts r.castSucc) i ≠ evalNot p (X.pts r.succ) i ∧
    ∀ u : Fin p.notCount, (directNotDAG p).anc u i = true →
      evalNot p (X.pts r.castSucc) u = evalNot p (X.pts r.succ) u)

/-- Membership characterization for `minFlipSteps`. -/
@[simp, scoped grind =]
theorem mem_minFlipSteps {p : Program Boolean.signature n g} {m : ℕ} {X : MonoChain n m}
    {i : Fin p.notCount} {r : Fin m} :
    r ∈ minFlipSteps p X i ↔
      evalNot p (X.pts r.castSucc) i ≠ evalNot p (X.pts r.succ) i ∧
      ∀ u : Fin p.notCount, (directNotDAG p).anc u i = true →
        evalNot p (X.pts r.castSucc) u = evalNot p (X.pts r.succ) u := by
  simp only [minFlipSteps, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Steps `r` where `vᵢ` drops from `true` to `false`. -/
def dropSteps (p : Program Boolean.signature n g) {m : ℕ} (X : MonoChain n m)
    (i : Fin p.notCount) : Finset (Fin m) :=
  Finset.univ.filter (fun r : Fin m =>
    evalNot p (X.pts r.castSucc) i = true ∧ evalNot p (X.pts r.succ) i = false)

/-- Membership characterization for `dropSteps`. -/
@[simp, scoped grind =]
theorem mem_dropSteps {p : Program Boolean.signature n g} {m : ℕ} {X : MonoChain n m}
    {i : Fin p.notCount} {r : Fin m} :
    r ∈ dropSteps p X i ↔
      evalNot p (X.pts r.castSucc) i = true ∧ evalNot p (X.pts r.succ) i = false := by
  simp only [dropSteps, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every minimal flip step of negation gate `i` is a `true → false` drop step. -/
theorem minFlipSteps_subset_dropSteps (p : Program Boolean.signature n g) {m : ℕ}
    (X : MonoChain n m) (i : Fin p.notCount) : minFlipSteps p X i ⊆ dropSteps p X i := by
  intro r hr
  rcases (Finset.mem_filter.mp hr).2 with ⟨hne, hanc⟩
  have hanti : evalNot p (X.pts r.succ) i ≤ evalNot p (X.pts r.castSucc) i :=
    evalNot_anti_of_inNbrs p (X.mono r) fun u hu => by
      rw [hanc u (TopoDAG.anc_of_edge hu)]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
  cases h1 : evalNot p (X.pts r.castSucc) i <;> cases h2 : evalNot p (X.pts r.succ) i <;>
    rw [h1, h2] at hne hanti
  · exact absurd rfl hne
  · exact absurd (hanti rfl) Bool.noConfusion
  · exact ⟨rfl, rfl⟩
  · exact absurd rfl hne

/-- The number of minimal flip steps of `i` is at most its number of drop steps. -/
theorem card_minFlipSteps_le_dropSteps (p : Program Boolean.signature n g) {m : ℕ}
    (X : MonoChain n m) (i : Fin p.notCount) :
    (minFlipSteps p X i).card ≤ (dropSteps p X i).card :=
  Finset.card_le_card (minFlipSteps_subset_dropSteps p X i)

/-- Every `ν`-transition belongs to `minFlipSteps` of its least flipping negation gate. -/
theorem trChain_le_sum_minFlipSteps (p : Program Boolean.signature n g) {m : ℕ}
    (X : MonoChain n m) :
    trChain p X ≤ ∑ i : Fin p.notCount, (minFlipSteps p X i).card := by
  have hsub : Finset.univ.filter (fun r : Fin m => nu p (X.pts r.castSucc) ≠ nu p (X.pts r.succ)) ⊆
      Finset.univ.biUnion (minFlipSteps p X) := by
    intro r hr
    have hne : nu p (X.pts r.castSucc) ≠ nu p (X.pts r.succ) := (Finset.mem_filter.mp hr).2
    have hex : ∃ k : ℕ, ∃ hk : k < p.notCount,
        evalNot p (X.pts r.castSucc) ⟨k, hk⟩ ≠ evalNot p (X.pts r.succ) ⟨k, hk⟩ := by
      by_contra hall
      push Not at hall
      exact hne (funext fun q => hall q.val q.isLt)
    classical
    let k₀ := Nat.find hex
    obtain ⟨hk₀, hflip⟩ := Nat.find_spec hex
    refine Finset.mem_biUnion.mpr ⟨⟨k₀, hk₀⟩, Finset.mem_univ _, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, hflip, fun u hu => ?_⟩
    have hult : u.val < k₀ := TopoDAG.anc_lt hu
    have hmin := Nat.find_min hex hult
    push Not at hmin
    exact hmin u.isLt
  calc trChain p X
      ≤ (Finset.univ.biUnion (minFlipSteps p X)).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin p.notCount, (minFlipSteps p X i).card := Finset.card_biUnion_le

/-- Helper counting bound: if every consecutive pair `a < b` in `S : Finset (Fin m)` admits an
element `s ∈ T` with `a < s < b`, then `S.card ≤ 1 + T.card`. -/
private theorem card_le_one_add_of_between {m : ℕ} (S T : Finset (Fin m))
    (hbet : ∀ a ∈ S, ∀ b ∈ S, a.val < b.val → ∃ s ∈ T, a.val < s.val ∧ s.val < b.val) :
    S.card ≤ 1 + T.card := by
  by_cases h0 : S.card ≤ 1
  · omega
  · classical
    let emb : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
    have hex : ∀ j : Fin (S.card - 1),
        ∃ s ∈ T, (emb ⟨j.val, by omega⟩).val < s.val ∧ s.val < (emb ⟨j.val + 1, by omega⟩).val := by
      intro j
      refine hbet _ (S.orderEmbOfFin_mem rfl ⟨j.val, by omega⟩)
        _ (S.orderEmbOfFin_mem rfl ⟨j.val + 1, by omega⟩) ?_
      exact emb.strictMono (show (⟨j.val, by omega⟩ : Fin S.card) < ⟨j.val + 1, by omega⟩ by
        simp only [Fin.lt_def]; omega)
    let pick : Fin (S.card - 1) → Fin m := fun j => Classical.choose (hex j)
    have hpick_mem : ∀ j, pick j ∈ T := fun j => (Classical.choose_spec (hex j)).1
    have hpick_bd : ∀ j,
        (emb ⟨j.val, by omega⟩).val < (pick j).val ∧ (pick j).val < (emb ⟨j.val + 1,
            by omega⟩).val :=
      fun j => (Classical.choose_spec (hex j)).2
    have hinj : Function.Injective pick := by
      intro j₁ j₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
      · have h1 := (hpick_bd j₁).2
        have h2 := (hpick_bd j₂).1
        have h3 : (emb ⟨j₁.val + 1, by omega⟩).val ≤ (emb ⟨j₂.val, by omega⟩).val :=
          emb.monotone (show (⟨j₁.val + 1, by omega⟩ : Fin S.card) ≤ ⟨j₂.val, by omega⟩ by
            simp only [Fin.le_def]; omega)
        rw [heq] at h1
        omega
      · have h1 := (hpick_bd j₂).2
        have h2 := (hpick_bd j₁).1
        have h3 : (emb ⟨j₂.val + 1, by omega⟩).val ≤ (emb ⟨j₁.val, by omega⟩).val :=
          emb.monotone (show (⟨j₂.val + 1, by omega⟩ : Fin S.card) ≤ ⟨j₁.val, by omega⟩ by
            simp only [Fin.le_def]; omega)
        rw [← heq] at h1
        omega
    have hcard : S.card - 1 ≤ T.card := by
      calc S.card - 1 = (Finset.univ : Finset (Fin (S.card - 1))).card := (Finset.card_fin _).symm
        _ = (Finset.univ.image pick).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ T.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun j _ => hpick_mem j)
    omega

/-- Between any `r₁ < r₂` with `evalNot (r₁ + 1) i = false` and `evalNot r₂ i = true`, some step
`s` with `r₁ < s < r₂` sees a `0 → 1` rise of `vᵢ`. -/
theorem exists_rise_between (p : Program Boolean.signature n g) {m : ℕ} (X : MonoChain n m)
    (i : Fin p.notCount) {r₁ r₂ : Fin m} (hlt : r₁.val < r₂.val)
    (hf : evalNot p (X.pts r₁.succ) i = false) (ht : evalNot p (X.pts r₂.castSucc) i = true) :
    ∃ s : Fin m, r₁.val < s.val ∧ s.val < r₂.val ∧
      evalNot p (X.pts s.castSucc) i = false ∧ evalNot p (X.pts s.succ) i = true := by
  have hex : ∃ d : ℕ, ∃ hd : r₁.val + 1 + d < m + 1,
      evalNot p (X.pts ⟨r₁.val + 1 + d, hd⟩) i = true :=
    ⟨r₂.val - (r₁.val + 1), by omega, by
      have heq : (⟨r₁.val + 1 + (r₂.val - (r₁.val + 1)), by omega⟩ : Fin (m + 1)) = r₂.castSucc :=
        Fin.ext (by simp only [Fin.val_castSucc]; omega)
      rwa [heq]⟩
  classical
  let d₀ := Nat.find hex
  obtain ⟨hd₀, htrue⟩ := Nat.find_spec hex
  have hd₀_pos : 0 < d₀ := by
    by_contra h0
    have hd0 : d₀ = 0 := by omega
    have heq : (⟨r₁.val + 1 + d₀, hd₀⟩ : Fin (m + 1)) = r₁.succ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [heq, hf] at htrue
    cases htrue
  have hle_r₂ : r₁.val + 1 + d₀ ≤ r₂.val := by
    by_contra hgt
    have hmin := Nat.find_min hex (show r₂.val - (r₁.val + 1) < d₀ by omega)
    push Not at hmin
    have heq : (⟨r₁.val + 1 + (r₂.val - (r₁.val + 1)), by omega⟩ : Fin (m + 1)) = r₂.castSucc :=
      Fin.ext (by simp only [Fin.val_castSucc]; omega)
    exact absurd ht (by rw [← heq]; exact hmin (by omega))
  let s : Fin m := ⟨r₁.val + d₀, by omega⟩
  have hprev := Nat.find_min hex (show d₀ - 1 < d₀ by omega)
  push Not at hprev
  have hfalse : evalNot p (X.pts s.castSucc) i = false := by
    have heq : (⟨r₁.val + 1 + (d₀ - 1), by omega⟩ : Fin (m + 1)) = s.castSucc :=
      Fin.ext (by simp only [Fin.val_castSucc, s]; omega)
    exact Bool.eq_false_iff.mpr (heq ▸ hprev (by omega))
  have hsucc : s.succ = ⟨r₁.val + 1 + d₀, hd₀⟩ := Fin.ext (by simp only [Fin.val_succ, s]; omega)
  exact ⟨s, by simp only [s]; omega, by simp only [s]; omega, hfalse, hsucc ▸ htrue⟩

/-- Each minimal flip of `i` is separated from the next by a minimal flip of a strict ancestor. -/
theorem card_minFlipSteps_le_anc (p : Program Boolean.signature n g) {m : ℕ} (X : MonoChain n m)
    (i : Fin p.notCount) :
    (minFlipSteps p X i).card ≤
      1 + ∑ u ∈ (directNotDAG p).ancFinset i, (minFlipSteps p X u).card := by
  calc (minFlipSteps p X i).card
      ≤ 1 + (((directNotDAG p).ancFinset i).biUnion (minFlipSteps p X)).card := by
        refine card_le_one_add_of_between _ _ fun r₁ hr₁ r₂ hr₂ hlt => ?_
        have hd₁ := (Finset.mem_filter.mp (minFlipSteps_subset_dropSteps p X i hr₁)).2.2
        have hd₂ := (Finset.mem_filter.mp (minFlipSteps_subset_dropSteps p X i hr₂)).2.1
        obtain ⟨s, hs1, hs2, hsf, hst⟩ := exists_rise_between p X i hlt hd₁ hd₂
        have hex : ∃ k : ℕ, ∃ hk : k < p.notCount,
            (directNotDAG p).anc ⟨k, hk⟩ i = true ∧
            evalNot p (X.pts s.castSucc) ⟨k, hk⟩ ≠ evalNot p (X.pts s.succ) ⟨k, hk⟩ := by
          by_contra hall
          push Not at hall
          have hanti := evalNot_anti_of_inNbrs p (X.mono s) (i := i) fun u hu => by
            rw [hall u.val u.isLt (TopoDAG.anc_of_edge hu)]
          rw [hst, hsf] at hanti
          exact absurd (hanti rfl) Bool.noConfusion
        classical
        let k₀ := Nat.find hex
        obtain ⟨hk₀, hanc_k₀, hflip_k₀⟩ := Nat.find_spec hex
        refine ⟨s, Finset.mem_biUnion.mpr ⟨⟨k₀, hk₀⟩, TopoDAG.mem_ancFinset.mpr hanc_k₀, ?_⟩,
          hs1, hs2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, hflip_k₀, fun u hu => ?_⟩
        have hult : u.val < k₀ := TopoDAG.anc_lt hu
        have hmin := Nat.find_min hex hult
        push Not at hmin
        exact hmin u.isLt (TopoDAG.anc_trans hu hanc_k₀)
    _ ≤ 1 + ∑ u ∈ (directNotDAG p).ancFinset i, (minFlipSteps p X u).card :=
        Nat.add_le_add_left Finset.card_biUnion_le 1

/-- **Direct-predecessor drop bound.** Every `0 → 1` rise of `vᵢ` forces at least one direct
predecessor `u ∈ N_dir(vᵢ)` to drop `1 → 0`, yielding `|D_X(vᵢ)| ≤ 1 + ∑_{u ∈ N_dir(vᵢ)} |D_X(u)|`.
-/
theorem card_dropSteps_le_inNbrs (p : Program Boolean.signature n g) {m : ℕ} (X : MonoChain n m)
    (i : Fin p.notCount) :
    (dropSteps p X i).card ≤ 1 + ∑ u ∈ (directNotDAG p).inNbrs i, (dropSteps p X u).card := by
  calc (dropSteps p X i).card
      ≤ 1 + (((directNotDAG p).inNbrs i).biUnion (dropSteps p X)).card := by
        refine card_le_one_add_of_between _ _ fun r₁ hr₁ r₂ hr₂ hlt => ?_
        have hd₁ := (Finset.mem_filter.mp hr₁).2.2
        have hd₂ := (Finset.mem_filter.mp hr₂).2.1
        obtain ⟨s, hs1, hs2, hsf, hst⟩ := exists_rise_between p X i hlt hd₁ hd₂
        have hex : ∃ u ∈ (directNotDAG p).inNbrs i,
            evalNot p (X.pts s.castSucc) u = true ∧ evalNot p (X.pts s.succ) u = false := by
          by_contra hall
          push Not at hall
          have hanti := evalNot_anti_of_inNbrs p (X.mono s) (i := i) fun u hu => by
            cases h1 : evalNot p (X.pts s.castSucc) u with
            | false => exact Bool.false_le _
            | true =>
              have h2 := hall u (TopoDAG.mem_inNbrs.mpr hu) h1
              rw [Bool.eq_true_of_not_eq_false h2]
          rw [hst, hsf] at hanti
          exact absurd (hanti rfl) Bool.noConfusion
        obtain ⟨u, hu, hdrop⟩ := hex
        exact ⟨s, Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hdrop⟩⟩,
          hs1, hs2⟩
    _ ≤ 1 + ∑ u ∈ (directNotDAG p).inNbrs i, (dropSteps p X u).card :=
        Nat.add_le_add_left Finset.card_biUnion_le 1

/-- Joint `(x, b)` anti-monotonicity separates any two steps `r₁ < r₂` in `minFlipSteps p X i`: we
cannot have `bᵢ(x_{r₁}) ≤ bᵢ(x_{r₂})` coordinatewise. -/
theorem not_inNbrs_le_of_minFlipSteps_lt (p : Program Boolean.signature n g) {m : ℕ}
    (X : MonoChain n m) (i : Fin p.notCount) {r₁ r₂ : Fin m}
    (hr₁ : r₁ ∈ minFlipSteps p X i) (hr₂ : r₂ ∈ minFlipSteps p X i) (hlt : r₁.val < r₂.val) :
    ¬(∀ u : Fin p.notCount, (directNotDAG p).edge u i = true →
      evalNot p (X.pts r₁.castSucc) u ≤ evalNot p (X.pts r₂.castSucc) u) := by
  intro hble
  have hanc₁ := (Finset.mem_filter.mp hr₁).2.2
  have hd₁ := (Finset.mem_filter.mp (minFlipSteps_subset_dropSteps p X i hr₁)).2.2
  have hd₂ := (Finset.mem_filter.mp (minFlipSteps_subset_dropSteps p X i hr₂)).2.1
  have hanti : evalNot p (X.pts r₂.castSucc) i ≤ evalNot p (X.pts r₁.succ) i :=
    evalNot_anti_of_inNbrs p (X.mono_le (Nat.succ_le_of_lt hlt))
      fun u hu => by
        rw [← hanc₁ u (TopoDAG.anc_of_edge hu)]
        exact hble u hu
  rw [hd₂, hd₁] at hanti
  exact absurd (hanti rfl) Bool.noConfusion

/-- Each negation gate has at most `2 ^ inDeg i` minimal flip steps. -/
theorem card_minFlipSteps_le_two_pow (p : Program Boolean.signature n g) {m : ℕ}
    (X : MonoChain n m) (i : Fin p.notCount) :
    (minFlipSteps p X i).card ≤ 2 ^ ((directNotDAG p).inDeg i) := by
  classical
  let code : Fin m → ({u : Fin p.notCount // u ∈ (directNotDAG p).inNbrs i} → Bool) :=
    fun r u => evalNot p (X.pts r.castSucc) u.val
  have hinj : Set.InjOn code (minFlipSteps p X i : Set (Fin m)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
    · exact not_inNbrs_le_of_minFlipSteps_lt p X i hr₁ hr₂ hlt fun u hu => by
        have := congrFun heq ⟨u, TopoDAG.mem_inNbrs.mpr hu⟩
        simp only [code] at this
        rw [this]
    · exact not_inNbrs_le_of_minFlipSteps_lt p X i hr₂ hr₁ hgt fun u hu => by
        have := congrFun heq ⟨u, TopoDAG.mem_inNbrs.mpr hu⟩
        simp only [code] at this
        rw [this]
  calc (minFlipSteps p X i).card
      = ((minFlipSteps p X i).image code).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card ({u : Fin p.notCount // u ∈ (directNotDAG p).inNbrs i} → Bool) :=
        Finset.card_le_univ _
    _ = 2 ^ ((directNotDAG p).inNbrs i).card := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    _ = 2 ^ ((directNotDAG p).inDeg i) := by rw [TopoDAG.inDeg_eq_card_inNbrs]

/-- Minimal flip steps at gate `i` are bounded by `(directNotDAG p).capAt i`. -/
theorem card_minFlipSteps_le_capAt (p : Program Boolean.signature n g) {m : ℕ}
    (X : MonoChain n m) (i : Fin p.notCount) :
    (minFlipSteps p X i).card ≤ (directNotDAG p).capAt i := by
  induction hk : i.val using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    subst hk
    rw [TopoDAG.capAt_eq]
    refine le_min (card_minFlipSteps_le_two_pow p X i) ?_
    refine le_trans (card_minFlipSteps_le_anc p X i) (Nat.add_le_add_left ?_ 1)
    exact Finset.sum_le_sum fun u hu =>
      ih u.val (TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu)) u rfl

/-- **Universal coupled ancestor-upset saturation bound.** For every De Morgan program `p`
and every monotone chain `X`, `1 + trChain p X ≤ (directNotDAG p).phiCap`. -/
theorem one_add_trChain_le_phiCap (p : Program Boolean.signature n g) {m : ℕ}
    (X : MonoChain n m) :
    1 + trChain p X ≤ (directNotDAG p).phiCap := by
  rw [TopoDAG.phiCap_eq_one_add_sum]
  exact Nat.add_le_add_left
    (le_trans (trChain_le_sum_minFlipSteps p X)
      (Finset.sum_le_sum fun i _ => card_minFlipSteps_le_capAt p X i)) 1

/-! ### Decrease and single-output `K_t` necessity -/

/-- Number of `true → false` drops of a Boolean function `f` along a monotone chain `X`. -/
def decreaseOn (f : BitString n → Bool) {m : ℕ} (X : MonoChain n m) : ℕ :=
  (Finset.univ.filter (fun r : Fin m =>
    f (X.pts r.castSucc) = true ∧ f (X.pts r.succ) = false)).card

/-- Any function computed at wire `out` of `p` has at most `trChain p X` decreases along `X`. -/
theorem decreaseOn_le_trChain (p : Program Boolean.signature n g) {out : Wire n g}
    {f : BitString n → Bool} (hcomp : ∀ x, p.trace Boolean.interpretation x out = f x)
    {m : ℕ} (X : MonoChain n m) : decreaseOn f X ≤ trChain p X := by
  refine Finset.card_le_card fun r hr => ?_
  rcases (Finset.mem_filter.mp hr).2 with ⟨ht, hf⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun heq => ?_⟩
  have hmono := trace_mono_of_reachMon p (X.mono r) (w := out) fun q _ => by
    have := congrFun heq q
    simp only [nu] at this
    rw [this]
  rw [hcomp, hcomp, ht, hf] at hmono
  exact absurd (hmono rfl) Bool.noConfusion

/-- **Single-output `K_t` necessity.** Any `t`-NOT De Morgan program (`t ≥ 2`, arbitrary size)
computing a single-output Boolean function `f` on wire `out` whose decrease along some monotone
chain is at least `3 * 2 ^ (t - 2)` must satisfy `directNotDAG p = completeDAG t`. -/
theorem directNotDAG_eq_completeDAG_of_decrease (p : Program Boolean.signature n g)
    (ht : 2 ≤ p.notCount) {out : Wire n g} {f : BitString n → Bool}
    (hcomp : ∀ x, p.trace Boolean.interpretation x out = f x)
    {m : ℕ} (X : MonoChain n m) (hdec : 3 * 2 ^ (p.notCount - 2) ≤ decreaseOn f X) :
    directNotDAG p = completeDAG p.notCount := by
  have h1 := decreaseOn_le_trChain p hcomp X
  have h2 := one_add_trChain_le_phiCap p X
  exact TopoDAG.eq_completeDAG_of_phiCap_gt ht (directNotDAG p) (by omega)

/-- **Single-output `K_t` necessity for canonical `Cslib.Circuits.Circuit Boolean.signature`.**
Any canonical De Morgan circuit `c` with `t = c.notCount ≥ 2` computing a single-output
Boolean function `f` whose decrease along some monotone chain `X` is at least `3 * 2 ^ (t - 2)`
forces `directNotDAG c.program = completeDAG c.notCount`. -/
theorem circuit_directNotDAG_eq_completeDAG_of_decrease {n m : ℕ}
    (c : Circuit Boolean.signature n 1) (ht : 2 ≤ c.notCount)
    {f : BitString n → Bool} (hcomp : c.Computes Boolean.interpretation (single f))
    (X : MonoChain n m) (hdec : 3 * 2 ^ (c.notCount - 2) ≤ decreaseOn f X) :
    directNotDAG c.program = completeDAG c.notCount :=
  directNotDAG_eq_completeDAG_of_decrease c.program ht (out := c.outputs 0)
    (fun x => by simpa [Circuit.eval] using congrFun (hcomp x) 0) X hdec

end Cslib.Circuits.Boolean.KtTournament
