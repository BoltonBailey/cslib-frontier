/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Ramsey.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Clique
import CslibFrontier.Foundations.Combinatorics.SetFamily.Oddtown
import Mathlib.Data.Nat.Choose.Central

/-!
# Ramsey numbers of graphs

The Ramsey number `R(k, l)` is the least `n` such that every simple graph on `n` vertices has a
clique of size `k` or an independent set of size `l`. A graph on `Fin n` is the same thing as a
red/blue colouring of the edges of the complete graph `K_n` (red edges are the adjacencies), so this
is the classical two-colour Ramsey number.

The upper bound is the induction of Erdős and Szekeres. To find an `(a + 2)`-clique or a
`(b + 1)`-independent set in a set of `C(a + b + 1, a + 1)` vertices, fix a vertex `v`: it has at
least `C(a + b, a)` neighbours or at least `C(a + b, a + 1)` non-neighbours in the set. An
`(a + 1)`-clique among the neighbours, or a `b`-independent set among the non-neighbours, extends
by `v`. Hence `R(a + 1, b + 1) ≤ C(a + b, a)`, that is `R(k, l) ≤ C(k + l - 2, k - 1)` for
`k, l ≥ 1`, and `R(k, k) ≤ 4 ^ (k - 1)` [ErdosSzekeres1935, pp. 466–467].

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.ramseyNumber k l`: the Ramsey number `R(k, l)`.
* `Cslib.ForMathlib.SimpleGraph.nagyGraph α`: Nagy's explicit Ramsey graph on the `3`-subsets of
  `α`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.exists_isNClique_or_isNIndepSet_of_choose_le`: every set of at
  least `C(a + b, a)` vertices contains an `(a + 1)`-clique or a `(b + 1)`-independent set.
* `Cslib.ForMathlib.SimpleGraph.ramseyNumber_le_card_iff`,
  `Cslib.ForMathlib.SimpleGraph.card_lt_ramseyNumber_iff`: the Ramsey number in terms of graphs on
  an arbitrary finite vertex type.
* `Cslib.ForMathlib.SimpleGraph.ramseyNumber_comm`: `R(k, l) = R(l, k)`.
* `Cslib.ForMathlib.SimpleGraph.ramseyNumber_succ_succ_le`: `R(a + 1, b + 1) ≤ C(a + b, a)`.
* `Cslib.ForMathlib.SimpleGraph.ramseyNumber_le_four_pow`: `R(k, k) ≤ 4 ^ (k - 1)`.
* `Cslib.ForMathlib.SimpleGraph.cliqueFree_nagyGraph`,
  `Cslib.ForMathlib.SimpleGraph.indepSetFree_nagyGraph`: Nagy's graph has no clique or independent
  set of size `|α| + 1`.
* `Cslib.ForMathlib.SimpleGraph.choose_three_lt_ramseyNumber`: `C(t, 3) < R(t + 1, t + 1)`
  [Nagy1972].

## References

* [P. Erdős, G. Szekeres, *A combinatorial problem in geometry*][ErdosSzekeres1935]
* [S. Jukna, *Extremal Combinatorics*][Jukna2011]
* [Zs. Nagy, *A constructive estimation of the Ramsey numbers*][Nagy1972]
-/

public section

open Finset _root_.SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*}

/-- **Erdős–Szekeres**: in any graph, every set of at least `C(a + b, a)` vertices contains a
clique of size `a + 1` or an independent set of size `b + 1` [ErdosSzekeres1935, pp. 466–467]. -/
theorem exists_isNClique_or_isNIndepSet_of_choose_le (G : SimpleGraph V) :
    ∀ (a b : ℕ) (s : Finset V), (a + b).choose a ≤ #s →
      (∃ t ⊆ s, G.IsNClique (a + 1) t) ∨ ∃ t ⊆ s, G.IsNIndepSet (b + 1) t := by
  classical
  intro a
  induction a with
  | zero =>
    intro b s hs
    obtain ⟨v, hv⟩ : s.Nonempty := card_pos.1 (by simpa using hs)
    exact .inl ⟨{v}, by simpa using hv, by simp⟩
  | succ a iha =>
    intro b
    induction b with
    | zero =>
      intro s hs
      obtain ⟨v, hv⟩ : s.Nonempty := card_pos.1 (by simpa using hs)
      exact .inr ⟨{v}, by simpa using hv, by simp [isNIndepSet_iff]⟩
    | succ b ihb =>
      intro s hs
      obtain ⟨v, hv⟩ : s.Nonempty := card_pos.1 (lt_of_lt_of_le (Nat.choose_pos (by omega)) hs)
      set N := (s.erase v).filter (G.Adj v) with hN
      set M := (s.erase v).filter (fun w => ¬ G.Adj v w) with hM
      have hcard : #N + #M + 1 = #s := by
        have := card_pos.2 ⟨v, hv⟩
        rw [hN, hM, card_filter_add_card_filter_not, card_erase_of_mem hv]; omega
      have hpascal : (a + 1 + (b + 1)).choose (a + 1) =
          (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
        rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega, Nat.choose_succ_succ',
          show a + (b + 1) = a + 1 + b by omega]
      have hNs : N ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      have hMs : M ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      by_cases hNc : (a + (b + 1)).choose a ≤ #N
      · exact (iha (b + 1) N hNc).imp
          (fun ⟨t, ht, hcl⟩ => ⟨insert v t, insert_subset hv (ht.trans hNs),
            hcl.insert fun _ hw => (mem_filter.1 (ht hw)).2⟩)
          fun ⟨t, ht, hind⟩ => ⟨t, ht.trans hNs, hind⟩
      · exact (ihb M (by omega)).imp (fun ⟨t, ht, hcl⟩ => ⟨t, ht.trans hMs, hcl⟩)
          fun ⟨t, ht, hind⟩ => ⟨insert v t, insert_subset hv (ht.trans hMs),
            (G.isNClique_compl).1 <| ((G.isNClique_compl).2 hind).insert fun w hw => by
              obtain ⟨hw1, hw2⟩ := mem_filter.1 (ht hw)
              exact (compl_adj G v w).2 ⟨fun h => (mem_erase.1 hw1).1 h.symm, hw2⟩⟩

/-- A clique or an independent set of a pulled-back graph maps to one of the original graph. -/
private theorem exists_of_comap {W : Type*} (G : SimpleGraph W) (f : V ↪ W) {k l : ℕ}
    (h : (∃ s, (G.comap f).IsNClique k s) ∨ ∃ s, (G.comap f).IsNIndepSet l s) :
    (∃ s, G.IsNClique k s) ∨ ∃ s, G.IsNIndepSet l s := by
  classical
  rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
  · refine .inl ⟨s.map f, ⟨?_, by rw [card_map, hs.card_eq]⟩⟩
    rw [coe_map, IsClique, f.injective.injOn.pairwise_image]
    exact hs.isClique
  · refine .inr ⟨s.map f, ⟨?_, by rw [card_map, hs.card_eq]⟩⟩
    rw [coe_map, IsIndepSet, f.injective.injOn.pairwise_image]
    exact hs.isIndepSet

/-- The **Ramsey number** `R(k, l)`: the least `n` such that every simple graph on `Fin n` has a
clique of size `k` or an independent set of size `l`. Equivalently, every red/blue colouring of the
edges of `K_n` has a red `K_k` or a blue `K_l`. The set of such `n` is nonempty by
`Cslib.ForMathlib.SimpleGraph.exists_isNClique_or_isNIndepSet_of_choose_le`, so the infimum is
attained, and `Cslib.ForMathlib.SimpleGraph.ramseyNumber_le_card_iff` characterizes it on every
finite vertex type. -/
noncomputable def ramseyNumber (k l : ℕ) : ℕ :=
  sInf {n | ∀ G : SimpleGraph (Fin n), (∃ s, G.IsNClique k s) ∨ ∃ s, G.IsNIndepSet l s}

private theorem ramseyNumber_set_nonempty (k l : ℕ) :
    {n | ∀ G : SimpleGraph (Fin n), (∃ s, G.IsNClique k s) ∨ ∃ s, G.IsNIndepSet l s}.Nonempty := by
  rcases k with _ | a
  · exact ⟨0, fun G => .inl ⟨∅, by simp⟩⟩
  rcases l with _ | b
  · exact ⟨0, fun G => .inr ⟨∅, by simp [isNIndepSet_iff]⟩⟩
  refine ⟨(a + b).choose a, fun G => ?_⟩
  rcases exists_isNClique_or_isNIndepSet_of_choose_le G a b univ (by simp) with
    ⟨t, -, ht⟩ | ⟨t, -, ht⟩
  · exact .inl ⟨t, ht⟩
  · exact .inr ⟨t, ht⟩

/-- `R(k, l) ≤ |V|` exactly when every graph on `V` has a `k`-clique or an `l`-independent set. -/
theorem ramseyNumber_le_card_iff {k l : ℕ} [Fintype V] :
    ramseyNumber k l ≤ Fintype.card V ↔
      ∀ G : SimpleGraph V, (∃ s, G.IsNClique k s) ∨ ∃ s, G.IsNIndepSet l s :=
  ⟨fun h G => exists_of_comap G ((Fin.castLEEmb h).trans (Fintype.equivFin V).symm.toEmbedding)
      (Nat.sInf_mem (ramseyNumber_set_nonempty k l) _),
    fun h => Nat.sInf_le fun G => exists_of_comap G (Fintype.equivFin V).toEmbedding (h _)⟩

/-- `|V| < R(k, l)` exactly when some graph on `V` has no `k`-clique and no `l`-independent set.
This is how lower bounds on Ramsey numbers are proved. -/
theorem card_lt_ramseyNumber_iff {k l : ℕ} [Fintype V] :
    Fintype.card V < ramseyNumber k l ↔ ∃ G : SimpleGraph V, G.CliqueFree k ∧ G.IndepSetFree l := by
  simp only [← not_le, ramseyNumber_le_card_iff, not_forall, not_or, not_exists, CliqueFree,
    IndepSetFree]

/-- A graph with at least `R(k, l)` vertices has a `k`-clique or an `l`-independent set. -/
theorem exists_isNClique_or_isNIndepSet {k l : ℕ} [Fintype V] (G : SimpleGraph V)
    (h : ramseyNumber k l ≤ Fintype.card V) :
    (∃ s, G.IsNClique k s) ∨ ∃ s, G.IsNIndepSet l s :=
  ramseyNumber_le_card_iff.1 h G

/-- Ramsey numbers are symmetric: pass to the complement graph. -/
theorem ramseyNumber_comm (k l : ℕ) : ramseyNumber k l = ramseyNumber l k := by
  have key : ∀ k l n, (∀ G : SimpleGraph (Fin n), (∃ s, G.IsNClique k s) ∨
      ∃ s, G.IsNIndepSet l s) → ∀ G : SimpleGraph (Fin n), (∃ s, G.IsNClique l s) ∨
      ∃ s, G.IsNIndepSet k s := by
    intro k l n h G
    rcases h Gᶜ with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact .inr ⟨s, (isNClique_compl G).1 hs⟩
    · exact .inl ⟨s, (isNIndepSet_compl G).1 hs⟩
  unfold ramseyNumber
  congr 1
  ext n
  exact ⟨key k l n, key l k n⟩

/-- **Erdős–Szekeres**: `R(a + 1, b + 1) ≤ C(a + b, a)`, that is, `R(k, l) ≤ C(k + l - 2, k - 1)`
for `k, l ≥ 1` [ErdosSzekeres1935, pp. 466–467]. -/
theorem ramseyNumber_succ_succ_le (a b : ℕ) :
    ramseyNumber (a + 1) (b + 1) ≤ (a + b).choose a := by
  rw [← Fintype.card_fin ((a + b).choose a), ramseyNumber_le_card_iff]
  exact fun G => (exists_isNClique_or_isNIndepSet_of_choose_le G a b univ (by simp)).imp
    (fun ⟨t, _, ht⟩ => ⟨t, ht⟩) fun ⟨t, _, ht⟩ => ⟨t, ht⟩

/-- The diagonal upper bound `R(k, k) ≤ C(2k - 2, k - 1) ≤ 4 ^ (k - 1)`. -/
theorem ramseyNumber_le_four_pow (k : ℕ) : ramseyNumber k k ≤ 4 ^ (k - 1) := by
  rcases k with _ | m
  · exact ((Fintype.card_fin 0 ▸ ramseyNumber_le_card_iff (V := Fin 0)).2
      fun _ => .inl ⟨∅, by simp⟩).trans (Nat.zero_le _)
  · refine (ramseyNumber_succ_succ_le m m).trans ?_
    rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose, Nat.add_sub_cancel]
    exact Nat.centralBinom_le_four_pow m

/-! ### Nagy's explicit Ramsey graph -/

section Nagy

/-- **Nagy's graph**: the `3`-element subsets of `α`, two of them adjacent when they meet in
exactly one point [Nagy1972] [Jukna2011, §13.7]. -/
def nagyGraph (α : Type*) [DecidableEq α] : SimpleGraph {s : Finset α // #s = 3} where
  Adj s s' := #(s.val ∩ s'.val) = 1
  symm := ⟨fun s s' h => by rwa [inter_comm]⟩
  loopless := ⟨fun s h => by rw [inter_self, s.property] at h; omega⟩

variable {α : Type*} [DecidableEq α]

theorem nagyGraph_adj {s s' : {s : Finset α // #s = 3}} :
    (nagyGraph α).Adj s s' ↔ #(s.val ∩ s'.val) = 1 := Iff.rfl

variable [Fintype α]

/-- Nagy's graph has no clique of size `|α| + 1`, by the uniform Fisher inequality. -/
theorem cliqueFree_nagyGraph : (nagyGraph α).CliqueFree (Fintype.card α + 1) := by
  intro t ht
  have h := Fintype.card_le_of_card_eq_of_card_inter_eq (ι := t) (fun s => s.val.val)
    (d := 3) (c := 1) (by omega) (fun s => s.val.property) (fun i j hij => ?_)
  · rw [Fintype.card_coe, ht.card_eq] at h
    omega
  · exact ht.isClique i.property j.property (fun h => hij (Subtype.ext h))

/-- Nagy's graph has no independent set of size `|α| + 1`, by the oddtown theorem. -/
theorem indepSetFree_nagyGraph : (nagyGraph α).IndepSetFree (Fintype.card α + 1) := by
  intro t ht
  have h := Fintype.card_le_of_odd_card_of_even_card_inter (ι := t) (fun s => s.val.val)
    (fun s => by rw [s.val.property]; decide) (fun i j hij => ?_)
  · rw [Fintype.card_coe, ht.card_eq] at h
    omega
  · have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have hna : #(i.val.val ∩ j.val.val) ≠ 1 := ht.isIndepSet i.property j.property hne
    have hle : #(i.val.val ∩ j.val.val) ≤ 3 :=
      (card_le_card inter_subset_left).trans_eq i.val.property
    have hne3 : #(i.val.val ∩ j.val.val) ≠ 3 := by
      intro h3
      have hsub : i.val.val ⊆ j.val.val :=
        inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left (by rw [h3, i.val.property]))
      exact hne (Subtype.ext
        (eq_of_subset_of_card_le hsub (by rw [i.val.property, j.val.property])))
    rcases (by omega : #(i.val.val ∩ j.val.val) = 0 ∨ #(i.val.val ∩ j.val.val) = 2) with h0 | h2
    · rw [h0]; exact Even.zero
    · rw [h2]; exact even_two

/-- **Nagy's bound**: `C(t, 3) < R(t + 1, t + 1)`, witnessed by
`Cslib.ForMathlib.SimpleGraph.nagyGraph (Fin t)` [Nagy1972] [Jukna2011, §13.7]. -/
theorem choose_three_lt_ramseyNumber (t : ℕ) : t.choose 3 < ramseyNumber (t + 1) (t + 1) := by
  have h := card_lt_ramseyNumber_iff (k := t + 1) (l := t + 1)
    (V := {s : Finset (Fin t) // #s = 3})
  rw [Fintype.card_finset_len, Fintype.card_fin] at h
  refine h.2 ⟨nagyGraph (Fin t), ?_, ?_⟩
  · simpa only [Fintype.card_fin] using cliqueFree_nagyGraph (α := Fin t)
  · simpa only [Fintype.card_fin] using indepSetFree_nagyGraph (α := Fin t)

end Nagy

end Cslib.ForMathlib.SimpleGraph

end
