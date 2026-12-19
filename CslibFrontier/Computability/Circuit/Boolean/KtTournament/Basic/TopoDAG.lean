/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.Finset.OrderedFilter
import CslibFrontier.Foundations.Data.Nat.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-!
# Topologically ordered DAGs, coupled saturation, `25%` cliff, and star trap

Defines topologically ordered DAGs (`TopoDAG`) on `Fin t`, standard constructors (`emptyDAG`,
`completeDAG`, `deleteEdgeDAG`, `starDAG`, `ofEdgeList`), direct degrees (`inNbrs`, `inDeg`,
`edgeCount`), strict transitive ancestors (`anc`, `ancFinset`), saturation functionals (`phiCap`,
`phiChain`, `phiDeg`, `prefixSum`), exact capacities on `completeDAG`, the uniform `25%`
single-edge cliff on `deleteEdgeDAG`, and the star-trap separation on `starDAG`.

## Main definitions

* `Cslib.Circuits.Boolean.KtTournament.TopoDAG`: topologically ordered DAG on `Fin t`
  (`edge j i → j < i`).
* `Cslib.Circuits.Boolean.KtTournament.emptyDAG`, `completeDAG`, `deleteEdgeDAG`, `starDAG`,
  `ofEdgeList`: standard topological DAG constructors.
* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.anc`, `capAt`, `phiCap`, `chainAt`, `phiChain`,
  `phiDeg`, `prefixSum`: strict transitive ancestry and saturation functionals.

## Main results

* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.phiCap_le_min_phiChain_phiDeg`: `phiCap`
  simultaneously dominates both chain count and degree-only upset saturation.
* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.phiCap_completeDAG`:
  `phiCap (completeDAG t) = 2 ^ t`.
* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.phiCap_deleteEdgeDAG`,
  `eq_completeDAG_of_phiCap_gt`: uniform `25%` single-edge cliff and extremal uniqueness.
* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.phiDeg_starDAG`, `phiChain_starDAG`,
  `phiCap_starDAG`: star-trap separation.

## References

* [R. Beals, T. Nishino, and K. Tanaka, *On the complexity of negation-limited Boolean
  networks*][BealsNishinoTanaka1998]
* [M. J. Fischer, *The complexity of negation-limited networks — a brief survey*][Fischer1975]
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

private theorem list_finRange_sum_eq_filter_sum {k : ℕ} (hk : k ≤ t) (f : Fin t → ℕ) :
    ((List.finRange k).map (fun m : Fin k => f ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩)).sum =
      ∑ j ∈ Finset.univ.filter (fun j : Fin t => j.val < k), f j := by
  rw [Fin.sum_filter_lt_eq_sum_fin hk f, Fin.sum_univ_def]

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
    (fun j => if G.edge j i = true then 1 else 0), ← Finset.sum_filter]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_inNbrs, and_iff_right_iff_imp]
  exact G.edge_lt j i

theorem inDeg_le (G : TopoDAG t) (i : Fin t) : G.inDeg i ≤ i.val := by
  rw [inDeg_eq_card_inNbrs, ← Fin.card_filter_lt (Nat.le_of_lt i.isLt)]
  exact Finset.card_le_card fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, G.edge_lt j i (mem_inNbrs.mp hj)⟩

theorem inDeg_mono {G₁ G₂ : TopoDAG t} (h : ∀ j i, G₁.edge j i = true → G₂.edge j i = true)
    (i : Fin t) : G₁.inDeg i ≤ G₂.inDeg i := by
  rw [inDeg_eq_card_inNbrs, inDeg_eq_card_inNbrs]
  exact Finset.card_le_card fun j hj => mem_inNbrs.mpr (h j i (mem_inNbrs.mp hj))

@[simp]
theorem inDeg_completeDAG (i : Fin t) : (completeDAG t).inDeg i = i.val := by
  rw [inDeg_eq_card_inNbrs, ← Fin.card_filter_lt (Nat.le_of_lt i.isLt)]
  congr 1

/-- Total number of directed edges in `G`. -/
@[expose] def edgeCount (G : TopoDAG t) : ℕ :=
  ((List.finRange t).map (fun i => G.inDeg i)).sum

theorem edgeCount_eq_sum_inDeg (G : TopoDAG t) : G.edgeCount = ∑ i : Fin t, G.inDeg i :=
  (Fin.sum_univ_def G.inDeg).symm

/-- Identity `∑ i : Fin t, i.1 = Nat.choose t 2`. -/
theorem sum_fin_val_eq_choose_two (n : ℕ) : (∑ i : Fin n, i.val) = Nat.choose n 2 := by
  simp only [Fin.sum_univ_eq_sum_range (fun k => k) n, Finset.sum_range_id, Nat.choose_two_right]

@[simp]
theorem edgeCount_completeDAG (n : ℕ) : (completeDAG n).edgeCount = Nat.choose n 2 := by
  simp only [edgeCount_eq_sum_inDeg, inDeg_completeDAG, sum_fin_val_eq_choose_two]

theorem edgeCount_le_choose (G : TopoDAG t) : G.edgeCount ≤ Nat.choose t 2 := by
  rw [edgeCount_eq_sum_inDeg, ← sum_fin_val_eq_choose_two]
  exact Finset.sum_le_sum fun i _ => G.inDeg_le i

theorem eq_completeDAG_of_edgeCount_eq (G : TopoDAG t) (h : G.edgeCount = Nat.choose t 2) :
    G = completeDAG t := by
  rw [edgeCount_eq_sum_inDeg, ← sum_fin_val_eq_choose_two] at h
  have hall : ∀ i : Fin t, G.inDeg i = i.val := fun i =>
    (Finset.sum_eq_sum_iff_of_le (fun k _ => G.inDeg_le k)).mp h i (Finset.mem_univ i)
  ext j i
  simp only [completeDAG]
  by_cases hji : j.val < i.val
  · simp only [hji, decide_true]
    have hsub : G.inNbrs i ⊆ (completeDAG t).inNbrs i := fun u hu =>
      mem_inNbrs.mpr (decide_eq_true (G.edge_lt u i (mem_inNbrs.mp hu)))
    have hcard : (G.inNbrs i).card = ((completeDAG t).inNbrs i).card := by
      rw [← inDeg_eq_card_inNbrs, ← inDeg_eq_card_inNbrs, hall i, inDeg_completeDAG]
    exact mem_inNbrs.mp ((Finset.eq_of_subset_of_card_le hsub hcard.ge) ▸
      mem_inNbrs.mpr (decide_eq_true hji))
  · simp only [hji, decide_false]
    cases hval : G.edge j i with
    | false => rfl
    | true => exact absurd (G.edge_lt j i hval) hji

/-! ### Computable strict transitive ancestors -/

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
  | 0, _ + 1, ⟨iv, _⟩, h1, _ => by
    obtain rfl := Nat.eq_zero_of_le_zero h1
    simp [ancFuel]
  | _ + 1, 0, ⟨iv, _⟩, _, h2 => by
    obtain rfl := Nat.eq_zero_of_le_zero h2
    simp [ancFuel]
  | f₁ + 1, f₂ + 1, i, h1, h2 => by
    simp only [ancFuel]
    refine congrArg (G.edge j i || ·) (List.any_congr rfl fun m => congrArg (G.edge _ i && ·) ?_)
    exact ancFuel_eq_of_ge G j f₁ f₂ ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩
      (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le m.isLt h1))
      (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le m.isLt h2))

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
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨m, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨m.val, Nat.lt_trans m.isLt i.isLt⟩, m.isLt, h1,
        (ancFuel_eq_of_ge G j i.val m.val ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩
          (Nat.le_of_lt m.isLt) le_rfl).symm.trans h2⟩
  · rintro (h | ⟨m, hlt, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨m.val, hlt⟩, h1,
        (ancFuel_eq_of_ge G j i.val m.val ⟨m.val, Nat.lt_trans hlt i.isLt⟩
          (Nat.le_of_lt hlt) le_rfl).trans h2⟩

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

/-- Generic structural-fuel topological recursion aggregating strict transitive ancestors. -/
private def ancRecFuel (G : TopoDAG t) (step : Fin t → ℕ → ℕ) : ℕ → Fin t → ℕ
  | 0, i => step i 0
  | fuel + 1, i =>
    step i ((List.finRange i.val).map fun m : Fin i.val =>
      let u : Fin t := ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩
      if G.anc u i = true then ancRecFuel G step fuel u else 0).sum

private theorem ancRecFuel_eq_of_ge (G : TopoDAG t) (step : Fin t → ℕ → ℕ) :
    ∀ (f₁ f₂ : ℕ) (i : Fin t), i.val ≤ f₁ → i.val ≤ f₂ →
      ancRecFuel G step f₁ i = ancRecFuel G step f₂ i
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, ⟨iv, _⟩, h1, _ => by
    obtain rfl := Nat.eq_zero_of_le_zero h1
    simp [ancRecFuel]
  | _ + 1, 0, ⟨iv, _⟩, _, h2 => by
    obtain rfl := Nat.eq_zero_of_le_zero h2
    simp [ancRecFuel]
  | f₁ + 1, f₂ + 1, i, h1, h2 => by
    simp only [ancRecFuel]
    congr 2
    refine List.map_congr_left fun m _ => ?_
    split_ifs
    · exact ancRecFuel_eq_of_ge G step f₁ f₂ ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩
        (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le m.isLt h1))
        (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le m.isLt h2))
    · rfl

private theorem ancRec_eq (G : TopoDAG t) (step : Fin t → ℕ → ℕ) (i : Fin t) :
    ancRecFuel G step i.val i =
      step i (∑ j ∈ G.ancFinset i, ancRecFuel G step j.val j) := by
  rw [ancRecFuel_eq_of_ge G step i.val (i.val + 1) i le_rfl (Nat.le_succ _)]
  simp only [ancRecFuel]
  congr 1
  rw [List.map_congr_left (g := fun m : Fin i.val =>
      if G.anc ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩ i = true then
        ancRecFuel G step m.val ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩ else 0)
    fun m _ => by
      split_ifs
      · exact ancRecFuel_eq_of_ge G step i.val m.val ⟨m.val, Nat.lt_trans m.isLt i.isLt⟩
          (Nat.le_of_lt m.isLt) le_rfl
      · rfl]
  rw [list_finRange_sum_eq_filter_sum (Nat.le_of_lt i.isLt)
    (fun j => if G.anc j i = true then ancRecFuel G step j.val j else 0), ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_ancFinset, and_iff_right_iff_imp]
  exact anc_lt

/-- Coupled ancestor-upset saturation contribution `c_G(i)` at vertex `i`. -/
def capAt (G : TopoDAG t) (i : Fin t) : ℕ :=
  ancRecFuel G (fun u s => min (2 ^ G.inDeg u) (1 + s)) i.val i

theorem capAt_eq (G : TopoDAG t) (i : Fin t) :
    G.capAt i = min (2 ^ G.inDeg i) (1 + ∑ j ∈ G.ancFinset i, G.capAt j) :=
  ancRec_eq G (fun u s => min (2 ^ G.inDeg u) (1 + s)) i

/-- Total coupled ancestor-upset saturation capacity `Φ_cap(G) = 1 + ∑ i, c_G(i)`. -/
def phiCap (G : TopoDAG t) : ℕ :=
  1 + ((List.finRange t).map (fun i => G.capAt i)).sum

theorem phiCap_eq_one_add_sum (G : TopoDAG t) : G.phiCap = 1 + ∑ i : Fin t, G.capAt i :=
  congrArg (1 + ·) (Fin.sum_univ_def G.capAt).symm

/-- Number of nonempty chains in the transitive closure of `G` ending at `i`. -/
def chainAt (G : TopoDAG t) (i : Fin t) : ℕ :=
  ancRecFuel G (fun _ s => 1 + s) i.val i

theorem chainAt_eq (G : TopoDAG t) (i : Fin t) :
    G.chainAt i = 1 + ∑ j ∈ G.ancFinset i, G.chainAt j :=
  ancRec_eq G (fun _ s => 1 + s) i

/-- Total number of chains (including the empty chain) in the transitive closure of `G`. -/
def phiChain (G : TopoDAG t) : ℕ :=
  1 + ((List.finRange t).map (fun i => G.chainAt i)).sum

theorem phiChain_eq_one_add_sum (G : TopoDAG t) : G.phiChain = 1 + ∑ i : Fin t, G.chainAt i :=
  congrArg (1 + ·) (Fin.sum_univ_def G.chainAt).symm

/-- Degree-only upset saturation bound `1 + ∑ i, 2 ^ dᵢ`. -/
@[expose] def phiDeg (G : TopoDAG t) : ℕ :=
  1 + ((List.finRange t).map (fun i => 2 ^ G.inDeg i)).sum

theorem phiDeg_eq_one_add_sum (G : TopoDAG t) : G.phiDeg = 1 + ∑ i : Fin t, 2 ^ G.inDeg i :=
  congrArg (1 + ·) (Fin.sum_univ_def (fun i => 2 ^ G.inDeg i)).symm

theorem capAt_le_two_pow_inDeg (G : TopoDAG t) (i : Fin t) : G.capAt i ≤ 2 ^ G.inDeg i :=
  (capAt_eq G i).le.trans (Nat.min_le_left _ _)

theorem capAt_le_one_add_sum_anc (G : TopoDAG t) (i : Fin t) :
    G.capAt i ≤ 1 + ∑ j ∈ G.ancFinset i, G.capAt j :=
  (capAt_eq G i).le.trans (Nat.min_le_right _ _)

theorem capAt_pos (G : TopoDAG t) (i : Fin t) : 1 ≤ G.capAt i :=
  (le_min Nat.one_le_two_pow (Nat.le_add_right 1 _)).trans (capAt_eq G i).ge

theorem capAt_le_chainAt (G : TopoDAG t) (i : Fin t) : G.capAt i ≤ G.chainAt i := by
  induction hk : i.val using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    subst hk
    rw [capAt_eq, chainAt_eq]
    exact (Nat.min_le_right _ _).trans (Nat.add_le_add_left
      (Finset.sum_le_sum fun j hj => ih j.val (anc_lt (mem_ancFinset.mp hj)) j rfl) 1)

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
    refine min_le_min (Nat.pow_le_pow_right (by omega) (inDeg_mono h i)) (Nat.add_le_add_left ?_ 1)
    exact (Finset.sum_le_sum fun j hj => ih j.val (anc_lt (mem_ancFinset.mp hj)) j rfl).trans
      (Finset.sum_le_sum_of_subset fun j hj => mem_ancFinset.mpr (anc_mono h (mem_ancFinset.mp hj)))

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
  rfl

@[simp]
theorem prefixSum_zero (G : TopoDAG t) : G.prefixSum 0 = 1 := by
  simp only [prefixSum, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero]

theorem prefixSum_succ (G : TopoDAG t) {k : ℕ} (hk : k < t) :
    G.prefixSum (k + 1) = G.prefixSum k + G.capAt ⟨k, hk⟩ := by
  rw [prefixSum, prefixSum, Finset.filter_fin_lt_succ hk, Finset.sum_insert (by simp)]
  omega

theorem prefixSum_self (G : TopoDAG t) : G.prefixSum t = G.phiCap := by
  simp [prefixSum, phiCap_eq_one_add_sum]

theorem capAt_le_prefixSum (G : TopoDAG t) (i : Fin t) : G.capAt i ≤ G.prefixSum i.val := by
  rw [capAt_eq, prefixSum]
  exact (Nat.min_le_right _ _).trans (Nat.add_le_add_left
    (Finset.sum_le_sum_of_subset fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, anc_lt (mem_ancFinset.mp hj)⟩) 1)

theorem prefixSum_succ_le (G : TopoDAG t) {k : ℕ} (hk : k < t) :
    G.prefixSum (k + 1) ≤ G.prefixSum k + min (2 ^ G.inDeg ⟨k, hk⟩) (G.prefixSum k) := by
  rw [prefixSum_succ G hk]
  exact Nat.add_le_add_left
    (le_min (G.capAt_le_two_pow_inDeg ⟨k, hk⟩) (G.capAt_le_prefixSum ⟨k, hk⟩)) _

private theorem one_add_sum_two_pow_lt {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    1 + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), 2 ^ j.val = 2 ^ k := by
  rw [Fin.sum_filter_lt_eq_sum_fin hk (fun j : Fin n => 2 ^ j.val), Nat.sum_fin_two_pow,
    Nat.add_sub_of_le Nat.one_le_two_pow]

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
    rw [hanc, Finset.sum_congr rfl fun j hj => ih j.val (Finset.mem_filter.mp hj).2 j rfl,
      one_add_sum_two_pow_lt i.val (Nat.le_of_lt i.isLt), min_self]

/-- Exact coupled saturation capacity of the complete transitive tournament `K_t`. -/
@[simp]
theorem phiCap_completeDAG (n : ℕ) : (completeDAG n).phiCap = 2 ^ n := by
  rw [phiCap_eq_one_add_sum]
  simp only [capAt_completeDAG, Nat.sum_fin_two_pow, Nat.add_sub_of_le Nat.one_le_two_pow]

private theorem inDeg_deleteEdgeDAG_ne {j₀ i₀ m : Fin t} (hm : m ≠ i₀) :
    (deleteEdgeDAG t j₀ i₀).inDeg m = m.val := by
  rw [inDeg_eq_card_inNbrs, ← inDeg_completeDAG m, inDeg_eq_card_inNbrs]
  congr 1
  ext u
  simp [deleteEdgeDAG, completeDAG, hm]

private theorem inDeg_deleteEdgeDAG_eq {j₀ i₀ : Fin t} (hji : j₀.val < i₀.val) :
    (deleteEdgeDAG t j₀ i₀).inDeg i₀ = i₀.val - 1 := by
  rw [inDeg_eq_card_inNbrs, ← inDeg_completeDAG i₀, inDeg_eq_card_inNbrs,
    ← Finset.card_erase_of_mem (mem_inNbrs.mpr (decide_eq_true hji))]
  congr 1
  ext u
  simp only [mem_inNbrs, deleteEdgeDAG, completeDAG, Finset.mem_erase, decide_eq_true_eq,
    and_true, ne_eq]
  tauto

private theorem ancFinset_deleteEdgeDAG_ne {j₀ i₀ m : Fin t} (hm : m ≠ i₀) :
    (deleteEdgeDAG t j₀ i₀).ancFinset m = Finset.univ.filter (fun u : Fin t => u.val < m.val) := by
  ext u
  simp only [mem_ancFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨anc_lt, fun hu => anc_of_edge (decide_eq_true ⟨hu, fun ⟨_, hmi⟩ => hm hmi⟩)⟩

private theorem capAt_deleteEdgeDAG_lt {j₀ i₀ m : Fin t} (hm : m.val < i₀.val) :
    (deleteEdgeDAG t j₀ i₀).capAt m = 2 ^ m.val := by
  induction hk : m.val using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    subst hk
    have hne : m ≠ i₀ := fun h => lt_irrefl _ (h ▸ hm)
    rw [capAt_eq, inDeg_deleteEdgeDAG_ne hne, ancFinset_deleteEdgeDAG_ne hne,
      Finset.sum_congr rfl fun u hu => by
        have hum := (Finset.mem_filter.mp hu).2
        exact ih u.val hum (Nat.lt_trans hum hm) rfl,
      one_add_sum_two_pow_lt m.val (Nat.le_of_lt m.isLt), min_self]

/-- **Uniform `25%` single-edge cliff.** Deleting any directed edge `(j₀, i₀)` from the complete
transitive tournament `K_t` (`t ≥ 2`) drops `phiCap` from `2 ^ t` to `3 * 2 ^ (t - 2)`. -/
theorem phiCap_deleteEdgeDAG {n : ℕ} (hn : 2 ≤ n) (j₀ i₀ : Fin n) (hji : j₀.val < i₀.val) :
    (deleteEdgeDAG n j₀ i₀).phiCap = 3 * 2 ^ (n - 2) := by
  let G := deleteEdgeDAG n j₀ i₀
  have hpow_pred : 2 ^ i₀.val = 2 * 2 ^ (i₀.val - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpref_lt : ∀ k (hk : k ≤ i₀.val), G.prefixSum k = 2 ^ k := fun k hk => by
    rw [prefixSum_eq, Finset.sum_congr rfl fun u hu =>
        capAt_deleteEdgeDAG_lt (lt_of_lt_of_le (Finset.mem_filter.mp hu).2 hk),
      one_add_sum_two_pow_lt k (le_trans hk (Nat.le_of_lt i₀.isLt))]
  have hcap_i₀ : G.capAt i₀ = 2 ^ (i₀.val - 1) := by
    rw [capAt_eq, inDeg_deleteEdgeDAG_eq hji]
    apply min_eq_left
    have hsum_le : ∑ u ∈ (Finset.univ.filter (fun u : Fin n => u.val < i₀.val)).erase j₀,
        G.capAt u ≤ ∑ u ∈ G.ancFinset i₀, G.capAt u :=
      Finset.sum_le_sum_of_subset fun u hu => by
        rcases Finset.mem_erase.mp hu with ⟨hne, hfilt⟩
        exact mem_ancFinset.mpr
          (anc_of_edge (decide_eq_true ⟨(Finset.mem_filter.mp hfilt).2, fun ⟨huj, _⟩ => hne huj⟩))
    have herase := Finset.add_sum_erase (Finset.univ.filter (fun u : Fin n => u.val < i₀.val))
      G.capAt (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hji⟩)
    have htot := hpref_lt i₀.val le_rfl
    rw [prefixSum_eq] at htot
    have hcj : G.capAt j₀ = 2 ^ j₀.val := capAt_deleteEdgeDAG_lt hji
    have hpow_j : 2 ^ j₀.val ≤ 2 ^ (i₀.val - 1) := Nat.pow_le_pow_right (by omega) (by omega)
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
        rw [hcap_i₀, show i₀.val + 1 - 2 = i₀.val - 1 by omega, hpow_pred]
        omega
      · have hih := ih (by omega) (Nat.le_of_succ_le hk2)
        have hne_i : (⟨k, hk2⟩ : Fin n) ≠ i₀ := fun h => heq (congrArg Fin.val h)
        have hcapk : G.capAt ⟨k, hk2⟩ = 3 * 2 ^ (k - 2) := by
          rw [capAt_eq, inDeg_deleteEdgeDAG_ne hne_i, ancFinset_deleteEdgeDAG_ne hne_i]
          dsimp only
          rw [← prefixSum_eq G k, hih]
          apply min_eq_right
          have hpow4 : 2 ^ k = 4 * 2 ^ (k - 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, Nat.add_sub_cancel' (by omega)]
          omega
        rw [prefixSum_succ G hk2, hih, hcapk, show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
        omega
  rw [← prefixSum_self]
  exact (fun _ => hpref_ge n (by omega) le_rfl) hn

/-- Any topological DAG missing at least one edge `(j₀, i₀)` satisfies `phiCap G ≤ 3 * 2 ^ (t - 2)`.
-/
theorem phiCap_le_of_missing_edge {n : ℕ} (hn : 2 ≤ n) (G : TopoDAG n) (j₀ i₀ : Fin n)
    (hji : j₀.val < i₀.val) (hmiss : G.edge j₀ i₀ = false) : G.phiCap ≤ 3 * 2 ^ (n - 2) :=
  (phiCap_mono fun j i h => decide_eq_true ⟨G.edge_lt j i h, by
    rintro ⟨rfl, rfl⟩
    rw [hmiss] at h
    cases h⟩).trans_eq (phiCap_deleteEdgeDAG hn j₀ i₀ hji)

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
      have := phiCap_le_of_missing_edge hn G j i hji hval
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
      simp [starDAG, completeDAG, htop]
    rw [heq, ← inDeg_eq_card_inNbrs, inDeg_completeDAG]
    omega
  · simp only [htop, ↓reduceIte]
    have heq : (starDAG n).inNbrs i = ∅ := by
      ext j
      simp [starDAG, htop]
    rw [heq, Finset.card_empty]

private theorem eq_top_iff {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    i = ⟨n - 1, by omega⟩ ↔ i.val + 1 = n := by
  simp only [Fin.ext_iff]
  omega

theorem edgeCount_starDAG {n : ℕ} (hn : 1 ≤ n) : (starDAG n).edgeCount = n - 1 := by
  rw [edgeCount_eq_sum_inDeg,
    Finset.sum_congr (g := fun i : Fin n => if i = ⟨n - 1, by omega⟩ then n - 1 else 0) rfl
      fun i _ => by simp only [inDeg_starDAG, eq_top_iff hn]]
  simp

private theorem ancFinset_starDAG_top {n : ℕ} (hn : 1 ≤ n) :
    (starDAG n).ancFinset ⟨n - 1, by omega⟩ = Finset.univ.erase ⟨n - 1, by omega⟩ := by
  ext j
  simp only [mem_ancFinset, Finset.mem_erase, Finset.mem_univ, and_true]
  refine ⟨fun h heq => lt_irrefl _ (heq ▸ anc_lt h), fun hne => anc_of_edge (decide_eq_true ?_)⟩
  have := (eq_top_iff hn j).not.mp hne
  dsimp only
  omega

theorem phiDeg_starDAG {n : ℕ} (hn : 1 ≤ n) : (starDAG n).phiDeg = n + 2 ^ (n - 1) := by
  rw [phiDeg_eq_one_add_sum]
  let top : Fin n := ⟨n - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ (fun i => 2 ^ (starDAG n).inDeg i) (Finset.mem_univ top)]
  have htop : (starDAG n).inDeg top = n - 1 := by
    simp [inDeg_starDAG, top, show n - 1 + 1 = n by omega]
  have hrest : ∑ i ∈ Finset.univ.erase top, 2 ^ (starDAG n).inDeg i = n - 1 := by
    rw [Finset.sum_congr (g := fun _ => (1 : ℕ)) rfl fun i hi => by
      simp [inDeg_starDAG, (eq_top_iff hn i).not.mp (Finset.mem_erase.mp hi).1]]
    simp
  rw [htop, hrest]
  omega

theorem phiChain_starDAG {n : ℕ} (hn : 2 ≤ n) : (starDAG n).phiChain = 2 * n := by
  rw [phiChain_eq_one_add_sum]
  let top : Fin n := ⟨n - 1, by omega⟩
  have hrest : ∑ j ∈ Finset.univ.erase top, (starDAG n).chainAt j = n - 1 := by
    rw [Finset.sum_congr (g := fun _ => (1 : ℕ)) rfl fun i hi => by
      rw [chainAt_eq]
      have hne' : i.val + 1 ≠ n := (eq_top_iff (by omega) i).not.mp (Finset.mem_erase.mp hi).1
      have heq : (starDAG n).ancFinset i = ∅ := by
        ext j
        simp only [mem_ancFinset, Finset.notMem_empty, iff_false, Bool.not_eq_true]
        by_contra htrue
        rcases anc_iff.mp (Bool.eq_true_of_not_eq_false htrue) with h | ⟨_, _, h, _⟩ <;>
          exact hne' (of_decide_eq_true h).1
      simp [heq]]
    simp
  have htop : (starDAG n).chainAt top = n := by
    rw [chainAt_eq, ancFinset_starDAG_top (by omega), hrest]
    omega
  rw [← Finset.add_sum_erase Finset.univ (fun i => (starDAG n).chainAt i) (Finset.mem_univ top),
    htop, hrest]
  omega

theorem phiCap_starDAG {n : ℕ} (hn : 2 ≤ n) : (starDAG n).phiCap = 2 * n := by
  apply le_antisymm ((phiCap_le_phiChain _).trans_eq (phiChain_starDAG hn))
  rw [phiCap_eq_one_add_sum]
  let top : Fin n := ⟨n - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ (fun i => (starDAG n).capAt i) (Finset.mem_univ top)]
  have hrest : n - 1 ≤ ∑ i ∈ Finset.univ.erase top, (starDAG n).capAt i :=
    (by simp : n - 1 = ∑ _i ∈ Finset.univ.erase top, (1 : ℕ)).trans_le
      (Finset.sum_le_sum fun i _ => capAt_pos _ i)
  have htop : n ≤ (starDAG n).capAt top := by
    rw [capAt_eq, inDeg_starDAG, show (starDAG n).ancFinset top = Finset.univ.erase top from
      ancFinset_starDAG_top (by omega)]
    simp only [show top.val + 1 = n by simp only [top]; omega, ↓reduceIte]
    have := Nat.lt_two_pow_self (n := n - 1)
    exact le_min (by omega) (by omega)
  omega

end TopoDAG

end Cslib.Circuits.Boolean.KtTournament
