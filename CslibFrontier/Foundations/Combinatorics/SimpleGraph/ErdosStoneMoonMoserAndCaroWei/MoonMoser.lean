/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import CslibFrontier.Foundations.Data.Fin.CardFilter
import Mathlib.Tactic.Ring

/-!
# Moon–Moser Maximal Clique and Independent Set Bounds

Strictly zero-`Real`, zero-`Complex` formalization of J. W. Moon and L. Moser's (1965) sharp
all-`n` `moonMoserBound n` upper bound on the number of inclusion-maximal cliques (and maximal
independent sets) in an `n`-vertex simple graph (equal to `3 ^ (n / 3)` when `3 ∣ n`, attaining
`4` at `n = 4`), all-`n` attainment via canonical complete multipartite graphs, exact uniqueness
`iff` for `n = 3 * k`, and non-uniqueness at `n = 4`.

## Main definitions

* `moonMoserBound`: the Moon–Moser bound `1, 1, 2, 3, 4, 6, 9, 12, 18, 27, …`.
* `maximalCliquesFinset`, `maximalIndepFinset`: computable finsets of maximal cliques and maximal
  independent sets, bridged to Mathlib's `Maximal G.IsClique` and `Maximal G.IsIndepSet`.
* `moonMoserPart`, `moonMoserExtremalGraph`, `moonMoserIndepGraph`: canonical extremal graphs for
  every `n : ℕ`.

## Main results

* `mem_maximalCliquesFinset_iff`, `mem_maximalIndepFinset_iff`: membership bridges to Mathlib.
* `card_maximalCliquesFinset_le`, `card_maximalIndepFinset_le`: universal Moon–Moser upper bounds.
* `card_maximalCliquesFinset_extremal`: exact sharpness for every `n : ℕ`.
* `card_maximalCliquesFinset_eq_iff_iso`: exact `n = 3 * k` uniqueness characterization.
* `exists_noniso_moonMoser_four`: non-uniqueness at `n = 4` (`E_4` vs. `turanGraph 4 2`).

## References

* J. W. Moon and L. Moser, *On cliques in graphs*, Israel J. Math. 3, 1965.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.SimpleGraph.ErdosStoneMoonMoser

open scoped BigOperators _root_.SimpleGraph

universe u v

/-- Moon–Moser (1965) sharp bound `1, 1, 2, 3, 4, 6, 9, 12, 18, 27, 36, …` on the number of
maximal cliques (and maximal independent sets) in an `n`-vertex simple graph. -/
@[expose] def moonMoserBound (n : ℕ) : ℕ :=
  if n ≤ 1 then 1
  else if n % 3 = 0 then 3 ^ (n / 3)
  else if n % 3 = 1 then 4 * 3 ^ (n / 3 - 1)
  else 2 * 3 ^ (n / 3)

/-- Computable finset of all inclusion-maximal cliques of `G`. -/
@[expose] def maximalCliquesFinset {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.filter fun S : Finset V =>
    G.IsClique (S : Set V) ∧ ∀ v : V, v ∉ S → ¬ G.IsClique ((insert v S : Finset V) : Set V)

/-- Computable finset of all inclusion-maximal independent sets of `G`. -/
@[expose] def maximalIndepFinset {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.filter fun S : Finset V =>
    G.IsIndepSet (S : Set V) ∧ ∀ v : V, v ∉ S → ¬ G.IsIndepSet ((insert v S : Finset V) : Set V)

/-- Bridge between computable `maximalCliquesFinset G` and Mathlib's `Maximal G.IsClique`. -/
theorem mem_maximalCliquesFinset_iff {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    S ∈ maximalCliquesFinset G ↔ Maximal G.IsClique (S : Set V) := by
  simp only [maximalCliquesFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.isMaximalClique_iff]
  refine ⟨fun ⟨hS, hmax⟩ => ⟨hS, fun t ht hSt v hvt => by_contra fun hvS =>
      hmax v hvS (ht.subset fun x hx => by
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        exact hx.elim (· ▸ hvt) (fun hxS => hSt hxS))⟩,
    fun ⟨hS, hmax⟩ => ⟨hS, fun v hvS hins => hvS <|
      hmax ((insert v S : Finset V) : Set V) hins (Finset.coe_subset.mpr (Finset.subset_insert v S))
        (Finset.mem_coe.mpr (Finset.mem_insert_self v S))⟩⟩

/-- Bridge between computable `maximalIndepFinset G` and Mathlib's `Maximal G.IsIndepSet`. -/
theorem mem_maximalIndepFinset_iff {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    S ∈ maximalIndepFinset G ↔ Maximal G.IsIndepSet (S : Set V) := by
  let _ : DecidableRel Gᶜ.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))
  have heq : maximalIndepFinset G = maximalCliquesFinset Gᶜ := by
    ext T
    simp only [maximalIndepFinset, maximalCliquesFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, SimpleGraph.isClique_compl]
  rw [heq, mem_maximalCliquesFinset_iff, SimpleGraph.isMaximalClique_compl]

/-- Canonical part index partitioning `Fin n` into parts of size `3` (with one part of size `4`
when `n ≡ 1 (mod 3)` and `n ≥ 4`, one part of size `2` when `n ≡ 2 (mod 3)`, one part of size `1`
at `n = 1`, and `0` parts at `n = 0`). -/
@[expose] def moonMoserPart (n : ℕ) (u : Fin n) : ℕ :=
  if n % 3 = 1 ∧ 4 ≤ n then
    if u.val < 4 then 0 else (u.val - 4) / 3 + 1
  else u.val / 3

/-- Canonical complete multipartite Moon–Moser graph achieving `moonMoserBound n` maximal cliques
for every `n : ℕ` (for `n = 3 * k`, the complete `k`-partite graph `K_{3, …, 3}`). -/
@[expose] def moonMoserExtremalGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := moonMoserPart n u ≠ moonMoserPart n v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Computable decidability of adjacency in `moonMoserExtremalGraph n`. -/
instance instDecidableRelMoonMoserExtremalGraph (n : ℕ) :
    DecidableRel (moonMoserExtremalGraph n).Adj :=
  fun u v => inferInstanceAs (Decidable (moonMoserPart n u ≠ moonMoserPart n v))

/-- Complement of `moonMoserExtremalGraph n` (disjoint union of cliques; for `n = 3 * k`, `k`
disjoint triangles `k K_3`), achieving `moonMoserBound n` maximal independent sets for all `n`. -/
@[expose] def moonMoserIndepGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ moonMoserPart n u = moonMoserPart n v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Computable decidability of adjacency in `moonMoserIndepGraph n`. -/
instance instDecidableRelMoonMoserIndepGraph (n : ℕ) :
    DecidableRel (moonMoserIndepGraph n).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ moonMoserPart n u = moonMoserPart n v))

/-! ### Arithmetic properties of `moonMoserBound` -/

private theorem moonMoserBound_add_three_eq {m : ℕ} (hm : 2 ≤ m) :
    moonMoserBound (m + 3) = 3 * moonMoserBound m := by
  unfold moonMoserBound
  have h1 : ¬ m ≤ 1 := by omega
  have h2 : ¬ m + 3 ≤ 1 := by omega
  have hmod : (m + 3) % 3 = m % 3 := by omega
  have hdiv : (m + 3) / 3 = m / 3 + 1 := by omega
  simp only [h1, h2, hmod, hdiv, ↓reduceIte]
  split_ifs with h0 h1'
  · rw [pow_succ']
  · have hsub : m / 3 + 1 - 1 = (m / 3 - 1) + 1 := by omega
    rw [hsub, pow_succ']
    ring
  · rw [pow_succ']
    ring

private theorem moonMoserBound_add_three (m : ℕ) :
    3 * moonMoserBound m ≤ moonMoserBound (m + 3) := by
  match m with
  | 0 | 1 => decide
  | m' + 2 => exact le_of_eq (moonMoserBound_add_three_eq (by omega)).symm

private theorem moonMoserBound_pos : ∀ n : ℕ, 1 ≤ moonMoserBound n
  | 0 | 1 | 2 | 3 | 4 => by decide
  | m + 5 => by
    have h1 := moonMoserBound_add_three_eq (m := m + 2) (by omega)
    have h2 := moonMoserBound_pos (m + 2)
    rw [show m + 5 = m + 2 + 3 by omega, h1]
    omega

private theorem moonMoserBound_lt_succ : ∀ {m : ℕ}, 1 ≤ m →
    moonMoserBound m < moonMoserBound (m + 1)
  | 0, hm => by omega
  | 1, _ | 2, _ | 3, _ | 4, _ => by decide
  | m + 5, _ => by
    have h1 := moonMoserBound_add_three_eq (m := m + 2) (by omega)
    have h2 := moonMoserBound_add_three_eq (m := m + 3) (by omega)
    have ih := moonMoserBound_lt_succ (m := m + 2) (by omega)
    rw [show m + 5 = m + 2 + 3 by omega, show m + 2 + 3 + 1 = m + 3 + 3 by omega, h1, h2]
    rw [show m + 2 + 1 = m + 3 by omega] at ih
    omega

private theorem moonMoserBound_mono {a b : ℕ} (h : a ≤ b) :
    moonMoserBound a ≤ moonMoserBound b := by
  induction b with
  | zero => exact (Nat.le_zero.mp h) ▸ le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · refine le_trans (ih (by omega)) ?_
      match b with
      | 0 => decide
      | b' + 1 => exact le_of_lt (moonMoserBound_lt_succ (by omega))

private theorem moonMoserBound_mul_le_step {s m : ℕ} (hs : s + 2 ≤ m)
    (ih : s * moonMoserBound (m - s) ≤ moonMoserBound m) :
    s * moonMoserBound (m + 3 - s) ≤ moonMoserBound (m + 3) := by
  have h1 := moonMoserBound_add_three_eq (m := m - s) (by omega)
  have h2 := moonMoserBound_add_three_eq (m := m) (by omega)
  rw [show m + 3 - s = (m - s) + 3 by omega, h1, h2, Nat.mul_left_comm]
  exact Nat.mul_le_mul_left 3 ih

private theorem moonMoserBound_two_mul : ∀ n : ℕ, 2 ≤ n →
    2 * moonMoserBound (n - 2) ≤ moonMoserBound n
  | 0, hn | 1, hn => by omega
  | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => by decide
  | n + 7, _ =>
    moonMoserBound_mul_le_step (s := 2) (m := n + 4) (by omega)
      (moonMoserBound_two_mul (n + 4) (by omega))

private theorem moonMoserBound_four_mul : ∀ n : ℕ, 4 ≤ n →
    4 * moonMoserBound (n - 4) ≤ moonMoserBound n
  | 0, hn | 1, hn | 2, hn | 3, hn => by omega
  | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => by decide
  | n + 9, _ =>
    moonMoserBound_mul_le_step (s := 4) (m := n + 6) (by omega)
      (moonMoserBound_four_mul (n + 6) (by omega))

private theorem moonMoserBound_branch : ∀ (s n : ℕ), 1 ≤ s → s ≤ n →
    s * moonMoserBound (n - s) ≤ moonMoserBound n := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro n hs hsn
    match s with
    | 0 => omega
    | 1 => rw [one_mul]; exact moonMoserBound_mono (by omega)
    | 2 => exact moonMoserBound_two_mul n (by omega)
    | 3 =>
      have h := moonMoserBound_add_three (n - 3)
      rwa [show n - 3 + 3 = n by omega] at h
    | 4 => exact moonMoserBound_four_mul n (by omega)
    | s' + 5 =>
      have hstep : 3 * moonMoserBound (n - (s' + 5)) ≤ moonMoserBound (n - (s' + 2)) := by
        have h := moonMoserBound_add_three (n - (s' + 5))
        rwa [show n - (s' + 5) + 3 = n - (s' + 2) by omega] at h
      calc
        (s' + 5) * moonMoserBound (n - (s' + 5))
            ≤ 3 * (s' + 2) * moonMoserBound (n - (s' + 5)) := Nat.mul_le_mul_right _ (by omega)
        _ = (s' + 2) * (3 * moonMoserBound (n - (s' + 5))) := by ring
        _ ≤ (s' + 2) * moonMoserBound (n - (s' + 2)) := Nat.mul_le_mul_left _ hstep
        _ ≤ moonMoserBound n := ih (s' + 2) (by omega) n (by omega) (by omega)

private theorem moonMoserBound_mul_lt_three_mul {s : ℕ} (hs : s + 2 ≤ 6)
    (hbase : s * moonMoserBound (6 - s) < moonMoserBound 6) :
    ∀ k : ℕ, 2 ≤ k → s * moonMoserBound (3 * k - s) < moonMoserBound (3 * k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k' ih =>
    by_cases hk1 : k' = 1
    · subst hk1
      exact hbase
    · have h1 := moonMoserBound_add_three_eq (m := 3 * k' - s) (by omega)
      have h2 := moonMoserBound_add_three_eq (m := 3 * k') (by omega)
      have hih := ih (by omega)
      rw [show 3 * (k' + 1) - s = (3 * k' - s) + 3 by omega,
        show 3 * (k' + 1) = 3 * k' + 3 by omega, h1, h2, Nat.mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left hih (by omega)

private theorem moonMoserBound_branch_lt_three_mul {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hsn : s ≤ 3 * k) (hs3 : s ≠ 3) :
    s * moonMoserBound (3 * k - s) < moonMoserBound (3 * k) := by
  match s with
  | 0 => omega
  | 1 =>
    rw [one_mul]
    have hlt := moonMoserBound_lt_succ (m := 3 * k - 1) (by omega)
    rwa [show 3 * k - 1 + 1 = 3 * k by omega] at hlt
  | 2 =>
    by_cases hk1 : k = 1
    · subst hk1
      decide
    · exact moonMoserBound_mul_lt_three_mul (s := 2) (by omega) (by decide) k (by omega)
  | 3 => exact (hs3 rfl).elim
  | 4 => exact moonMoserBound_mul_lt_three_mul (s := 4) (by omega) (by decide) k (by omega)
  | s' + 5 =>
    have hstep : 3 * moonMoserBound (3 * k - (s' + 5)) ≤ moonMoserBound (3 * k - (s' + 2)) := by
      have h := moonMoserBound_add_three (3 * k - (s' + 5))
      rwa [show 3 * k - (s' + 5) + 3 = 3 * k - (s' + 2) by omega] at h
    calc
      (s' + 5) * moonMoserBound (3 * k - (s' + 5))
          < 3 * (s' + 2) * moonMoserBound (3 * k - (s' + 5)) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (moonMoserBound_pos _)
      _ = (s' + 2) * (3 * moonMoserBound (3 * k - (s' + 5))) := by ring
      _ ≤ (s' + 2) * moonMoserBound (3 * k - (s' + 2)) := Nat.mul_le_mul_left _ hstep
      _ ≤ moonMoserBound (3 * k) := moonMoserBound_branch (s' + 2) (3 * k) (by omega) (by omega)

/-! ### Universal Moon–Moser upper bound -/

private theorem exists_maximalIndepFinset_superset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    ∃ I ∈ maximalIndepFinset G, S ⊆ I := by
  let C : Finset (Finset V) :=
    Finset.univ.filter fun T : Finset V => G.IsIndepSet (T : Set V) ∧ S ⊆ T
  obtain ⟨I, hI, hImax⟩ := Finset.exists_max_image C Finset.card
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS, Finset.Subset.refl S⟩⟩
  obtain ⟨hI_ind, hSI⟩ := (Finset.mem_filter.mp hI).2
  refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI_ind, fun v hv hins => ?_⟩, hSI⟩
  have hle := hImax (insert v I) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hins, Finset.Subset.trans hSI (Finset.subset_insert v I)⟩)
  rw [Finset.card_insert_of_notMem hv] at hle
  omega

private theorem card_filter_mem_maximalIndepFinset_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    [DecidableRel
      (G.induce ((Finset.univ \ insert u (G.neighborFinset u) : Finset V) : Set V)).Adj] :
    ((maximalIndepFinset G).filter fun I => u ∈ I).card ≤
      (maximalIndepFinset
        (G.induce ((Finset.univ \ insert u (G.neighborFinset u) : Finset V) : Set V))).card := by
  let W : Finset V := Finset.univ \ insert u (G.neighborFinset u)
  let φ : Finset V → Finset {x : V // x ∈ W} := fun I => (I.erase u).subtype (· ∈ W)
  have hmemW : ∀ {I : Finset V}, G.IsIndepSet (I : Set V) → u ∈ I →
      ∀ {x : V}, x ∈ I → x ≠ u → x ∈ W := fun {_} hI huI {x} hxI hxu => by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or]
    exact ⟨hxu, hI huI hxI hxu.symm⟩
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro I hI
    obtain ⟨hI_mem, huI⟩ := Finset.mem_filter.mp hI
    obtain ⟨hI_ind, hI_max⟩ := (Finset.mem_filter.mp hI_mem).2
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun a ha b hb hab hadj => ?_, fun w hw hins => ?_⟩
    · exact hI_ind (Finset.mem_erase.mp (Finset.mem_subtype.mp ha)).2
        (Finset.mem_erase.mp (Finset.mem_subtype.mp hb)).2 (fun h => hab (Subtype.ext h)) hadj
    · have hw_not_nb : w.val ≠ u ∧ ¬ G.Adj u w.val := by
        simpa only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] using
          (Finset.mem_sdiff.mp w.property).2
      have hw_notI : w.val ∉ I := fun hwI =>
        hw (Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hw_not_nb.1, hwI⟩))
      have hno : ∀ z ∈ I, ¬ G.Adj w.val z := fun z hzI hadj => by
        by_cases hzu : z = u
        · exact hw_not_nb.2 (hzu ▸ hadj).symm
        · have hzφ : (⟨z, hmemW hI_ind huI hzI hzu⟩ : {x : V // x ∈ W}) ∈ φ I :=
            Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hzu, hzI⟩)
          exact hins (Finset.mem_coe.mpr (Finset.mem_insert_self w _))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hzφ))
            (fun h => (G.ne_of_adj hadj) (congrArg Subtype.val h)) hadj
      refine hI_max w.val hw_notI fun x hx y hy hxy hadj => ?_
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
      · exact hxy rfl
      · exact hno y hyI hadj
      · exact hno x hxI hadj.symm
      · exact hI_ind hxI hyI hxy hadj
  · intro I₁ hI₁ I₂ hI₂ heq
    have hsub : ∀ {A B : Finset V}, A ∈ (maximalIndepFinset G).filter (u ∈ ·) →
        B ∈ (maximalIndepFinset G).filter (u ∈ ·) → φ A = φ B → A ⊆ B := by
      intro A B hA hB hφ x hxA
      obtain ⟨hAm, huA⟩ := Finset.mem_filter.mp hA
      obtain ⟨_, huB⟩ := Finset.mem_filter.mp hB
      by_cases hxu : x = u
      · exact hxu ▸ huB
      · have hmem : (⟨x, hmemW (Finset.mem_filter.mp hAm).2.1 huA hxA hxu⟩ : {z : V // z ∈ W}) ∈
            φ B := hφ ▸ Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hxu, hxA⟩)
        exact (Finset.mem_erase.mp (Finset.mem_subtype.mp hmem)).2
    exact Finset.Subset.antisymm (hsub hI₁ hI₂ heq) (hsub hI₂ hI₁ heq.symm)

private theorem maximalIndepFinset_eq_biUnion_closedNb {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    maximalIndepFinset G =
      (insert v (G.neighborFinset v)).biUnion fun u =>
        (maximalIndepFinset G).filter fun I => u ∈ I := by
  ext I
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert,
    SimpleGraph.mem_neighborFinset]
  refine ⟨fun hI => ?_, fun ⟨_, _, hI, _⟩ => hI⟩
  obtain ⟨hI_ind, hI_max⟩ := (Finset.mem_filter.mp hI).2
  by_cases hvI : v ∈ I
  · exact ⟨v, Or.inl rfl, hI, hvI⟩
  · by_contra hnone
    push Not at hnone
    refine hI_max v hvI fun x hx y hy hxy hadj => ?_
    simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
    · exact hxy rfl
    · exact hnone y (Or.inr hadj) hI hyI
    · exact hnone x (Or.inr hadj.symm) hI hxI
    · exact hI_ind hxI hyI hxy hadj

private theorem card_compl_closedNb {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (Finset.univ \ insert u (G.neighborFinset u)).card = Fintype.card V - (G.degree u + 1) := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
    SimpleGraph.card_neighborFinset_eq_degree]

private theorem card_filter_mem_le_of_induce {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {B : ℕ}
    (hB : ∀ (W : Finset V) [DecidableRel (G.induce (W : Set V)).Adj],
      Fintype.card (W : Set V) = Fintype.card V - (G.degree u + 1) →
      (maximalIndepFinset (G.induce (W : Set V))).card ≤ B) :
    ((maximalIndepFinset G).filter fun I => u ∈ I).card ≤ B := by
  let W : Finset V := Finset.univ \ insert u (G.neighborFinset u)
  let _ : DecidableRel (G.induce (W : Set V)).Adj :=
    fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
  have hW : Fintype.card (W : Set V) = Fintype.card V - (G.degree u + 1) := by
    change Fintype.card {x : V // x ∈ W} = _
    rw [Fintype.card_coe, card_compl_closedNb G u]
  exact le_trans (card_filter_mem_maximalIndepFinset_le G u) (hB W hW)

private lemma exists_min_degree_vertex {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpos : 0 < Fintype.card V) :
    ∃ v : V, ∀ w : V, G.degree v ≤ G.degree w := by
  have : Nonempty V := Fintype.card_pos_iff.mp hpos
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image (Finset.univ : Finset V)
    (fun w => G.degree w) Finset.univ_nonempty
  exact ⟨v, fun w => hv w (Finset.mem_univ w)⟩

private theorem card_maximalIndepFinset_le_aux : ∀ (n : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → (maximalIndepFinset G).card ≤ moonMoserBound n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ G _ hn
    by_cases hn0 : n = 0
    · subst hn0
      have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      have hsub : maximalIndepFinset G ⊆ {∅} := fun S _ =>
        Finset.mem_singleton.mpr (Finset.eq_empty_of_isEmpty S)
      calc
        (maximalIndepFinset G).card ≤ ({∅} : Finset (Finset V)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton ∅
        _ = moonMoserBound 0 := by decide
    · obtain ⟨v, hv_min⟩ := exists_min_degree_vertex G (by omega)
      let Nv : Finset V := insert v (G.neighborFinset v)
      have hNv_card : Nv.card = G.degree v + 1 :=
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)
      have hterm : ∀ u ∈ Nv, ((maximalIndepFinset G).filter fun I => u ∈ I).card ≤
          moonMoserBound (n - (G.degree v + 1)) := fun u _ =>
        card_filter_mem_le_of_induce G u fun W _ hW =>
          have hdeg : G.degree v ≤ G.degree u := hv_min u
          le_trans (ih (n - (G.degree u + 1)) (by omega) (G.induce (W : Set V)) (hn ▸ hW))
            (moonMoserBound_mono (by omega))
      have hsn : G.degree v + 1 ≤ n := hNv_card ▸ hn ▸ Finset.card_le_univ Nv
      calc
        (maximalIndepFinset G).card
            = (Nv.biUnion fun u => (maximalIndepFinset G).filter fun I => u ∈ I).card := by
              rw [← maximalIndepFinset_eq_biUnion_closedNb G v]
        _ ≤ ∑ u ∈ Nv, ((maximalIndepFinset G).filter fun I => u ∈ I).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ Nv, moonMoserBound (n - (G.degree v + 1)) := Finset.sum_le_sum hterm
        _ = (G.degree v + 1) * moonMoserBound (n - (G.degree v + 1)) := by
              rw [Finset.sum_const, smul_eq_mul, hNv_card]
        _ ≤ moonMoserBound n := moonMoserBound_branch (G.degree v + 1) n (by omega) hsn

/-- Dual Moon–Moser upper bound on maximal independent sets (for all `n ≥ 0`). -/
theorem card_maximalIndepFinset_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (maximalIndepFinset G).card ≤ moonMoserBound (Fintype.card V) :=
  card_maximalIndepFinset_le_aux (Fintype.card V) G rfl

private theorem maximalIndepFinset_compl_eq {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    maximalIndepFinset Gᶜ = maximalCliquesFinset G := by
  ext S
  simp only [maximalIndepFinset, maximalCliquesFinset, Finset.mem_filter, Finset.mem_univ,
    true_and, SimpleGraph.isIndepSet_compl]

/-- J. W. Moon and L. Moser's (1965) universal upper bound on maximal cliques (for all `n ≥ 0`,
including `n = 0` and `n = 1`). -/
theorem card_maximalCliquesFinset_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (maximalCliquesFinset G).card ≤ moonMoserBound (Fintype.card V) := by
  let _ : DecidableRel Gᶜ.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))
  rw [← maximalIndepFinset_compl_eq G]
  exact card_maximalIndepFinset_le Gᶜ

/-! ### All-`n` attainment -/

private theorem card_maximalCliquesFinset_of_part {n : ℕ} (p : Fin n → ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ∀ u v : Fin n, G.Adj u v ↔ p u ≠ p v) :
    (maximalCliquesFinset G).card =
      ∏ c ∈ Finset.univ.image p, (Finset.univ.filter fun u : Fin n => p u = c).card := by
  let C : Finset ℕ := Finset.univ.image p
  let P : Finset (∀ c : {c : ℕ // c ∈ C}, Fin n) :=
    Fintype.piFinset fun c => Finset.univ.filter fun u : Fin n => p u = c.val
  have hP_card : P.card = ∏ c ∈ C, (Finset.univ.filter fun u : Fin n => p u = c).card := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_coe_sort C (fun c => (Finset.univ.filter fun u : Fin n => p u = c).card)
  rw [← hP_card]
  symm
  refine Finset.card_bij (fun f _ => Finset.univ.image f) ?_ ?_ ?_
  · intro f hf
    have hfp : ∀ c : {c : ℕ // c ∈ C}, p (f c) = c.val := fun c =>
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf c)).2
    simp only [maximalCliquesFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun u hu v hv huv => ?_, fun w hw hins => ?_⟩
    · obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      rw [hG, hfp c₁, hfp c₂]
      exact fun heq => huv (congrArg f (Subtype.ext heq))
    · let cw : {c : ℕ // c ∈ C} := ⟨p w, Finset.mem_image_of_mem p (Finset.mem_univ w)⟩
      have hfc_mem : f cw ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ cw)
      have hadj := hins (Finset.mem_coe.mpr (Finset.mem_insert_self w _))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hfc_mem)) (fun heq => hw (heq ▸ hfc_mem))
      exact (hG _ _).mp hadj (hfp cw).symm
  · intro f₁ hf₁ f₂ hf₂ heq
    funext c
    obtain ⟨c', _, hc'⟩ :=
      Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ c))
    have h1 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf₁ c)).2
    have h2 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf₂ c')).2
    have hceq : c' = c := Subtype.ext (h2.symm.trans (hc'.symm ▸ h1))
    rw [← hc', hceq]
  · intro S hS
    simp only [maximalCliquesFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hS_cl, hS_max⟩ := hS
    have hex : ∀ c : {c : ℕ // c ∈ C}, ∃ u ∈ S, p u = c.val := fun c => by
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp c.property
      by_cases hwS : w ∈ S
      · exact ⟨w, hwS, hw⟩
      · by_contra hnone
        push Not at hnone
        refine hS_max w hwS fun x hx y hy hxy => ?_
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
        · exact (hxy rfl).elim
        · exact (hG _ _).mpr (hw.symm ▸ (hnone y hyS).symm)
        · exact (hG _ _).mpr (hw.symm ▸ hnone x hxS)
        · exact hS_cl hxS hyS hxy
    let f : ∀ c : {c : ℕ // c ∈ C}, Fin n := fun c => Classical.choose (hex c)
    have hf_spec : ∀ c, f c ∈ S ∧ p (f c) = c.val := fun c => Classical.choose_spec (hex c)
    refine ⟨f, Fintype.mem_piFinset.mpr fun c =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf_spec c).2⟩, ?_⟩
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨c, hc⟩ => hc ▸ (hf_spec c).1, fun huS => ?_⟩
    let cu : {c : ℕ // c ∈ C} := ⟨p u, Finset.mem_image_of_mem p (Finset.mem_univ u)⟩
    exact ⟨cu, by_contra fun hne => (hG _ _).mp (hS_cl (hf_spec cu).1 huS hne) (hf_spec cu).2⟩

private theorem card_moonMoserPart_fiber_div3 (n c : ℕ) (hnot : ¬ (n % 3 = 1 ∧ 4 ≤ n))
    (hc : c < n / 3) :
    (Finset.univ.filter fun u : Fin n => moonMoserPart n u = c).card = 3 := by
  rw [← Nat.add_sub_cancel_left (3 * c) 3, ← Fin.card_filter_val_Ico (n := n) (by omega)]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, moonMoserPart, hnot, ↓reduceIte]
  omega

/-- Exact sharpness of `moonMoserBound n` for EVERY `n : ℕ`, for both maximal cliques
(`moonMoserExtremalGraph n`) and maximal independent sets (`moonMoserIndepGraph n = ·ᶜ`). -/
theorem card_maximalCliquesFinset_extremal (n : ℕ) :
    (maximalCliquesFinset (moonMoserExtremalGraph n)).card = moonMoserBound n ∧
    (maximalIndepFinset (moonMoserIndepGraph n)).card = moonMoserBound n ∧
    moonMoserIndepGraph n = (moonMoserExtremalGraph n)ᶜ := by
  have hcompl : moonMoserIndepGraph n = (moonMoserExtremalGraph n)ᶜ := by
    ext u v
    simp only [moonMoserIndepGraph, moonMoserExtremalGraph, SimpleGraph.compl_adj, ne_eq, not_not]
  have hcl : (maximalCliquesFinset (moonMoserExtremalGraph n)).card = moonMoserBound n := by
    rw [card_maximalCliquesFinset_of_part (moonMoserPart n) (moonMoserExtremalGraph n)
      (fun _ _ => Iff.rfl)]
    match n with
    | 0 | 1 => decide
    | n' + 2 =>
      set n := n' + 2
      have hn1 : ¬ n ≤ 1 := by omega
      have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hrem with h0 | h1 | h2
      · have hnot : ¬ (n % 3 = 1 ∧ 4 ≤ n) := by omega
        have himg : Finset.univ.image (moonMoserPart n) = Finset.range (n / 3) := by
          ext c
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range,
            moonMoserPart, hnot, ↓reduceIte]
          exact ⟨fun ⟨u, hu⟩ => by omega, fun hc => ⟨⟨3 * c, by omega⟩, by dsimp only; omega⟩⟩
        rw [himg, Finset.prod_congr rfl fun c hc =>
          card_moonMoserPart_fiber_div3 n c hnot (Finset.mem_range.mp hc),
          Finset.prod_const, Finset.card_range]
        unfold moonMoserBound
        simp only [hn1, h0, ↓reduceIte]
      · have hcond : n % 3 = 1 ∧ 4 ≤ n := by omega
        have hpart1 : ∀ u : Fin n,
            moonMoserPart n u = if u.val < 4 then 0 else (u.val - 4) / 3 + 1 := fun u => by
          simp only [moonMoserPart, hcond, and_self, ↓reduceIte]
        have himg : Finset.univ.image (moonMoserPart n) = Finset.range (n / 3) := by
          ext c
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, hpart1]
          refine ⟨fun ⟨u, hu⟩ => by have := u.isLt; split_ifs at hu <;> omega, fun hc => ?_⟩
          by_cases hc0 : c = 0
          · exact ⟨⟨0, by omega⟩, by simp [hc0]⟩
          · exact ⟨⟨4 + 3 * (c - 1), by omega⟩, by dsimp only; split_ifs <;> omega⟩
        have hfib0 : (Finset.univ.filter fun u : Fin n => moonMoserPart n u = 0).card = 4 := by
          rw [← Fin.card_filter_val_lt_of_le (n := n) (m := 4) (by omega)]
          congr 1
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart1]
          split_ifs with hlt <;> simp [hlt]
        have hfib_pos : ∀ c ∈ Finset.Ico 1 (n / 3),
            (Finset.univ.filter fun u : Fin n => moonMoserPart n u = c).card = 3 := fun c hc => by
          obtain ⟨hc1, hck⟩ := Finset.mem_Ico.mp hc
          rw [← Nat.add_sub_cancel_left (4 + 3 * (c - 1)) 3,
            ← Fin.card_filter_val_Ico (n := n) (by omega)]
          congr 1
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart1]
          split_ifs <;> omega
        have hrange : Finset.range (n / 3) = insert 0 (Finset.Ico 1 (n / 3)) := by
          ext c
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [himg, hrange, Finset.prod_insert (by simp only [Finset.mem_Ico]; omega),
          hfib0, Finset.prod_congr rfl hfib_pos, Finset.prod_const, Nat.card_Ico]
        unfold moonMoserBound
        simp only [hn1, h1, ↓reduceIte, (by decide : (1 : ℕ) ≠ 0)]
      · have hnot : ¬ (n % 3 = 1 ∧ 4 ≤ n) := by omega
        have himg : Finset.univ.image (moonMoserPart n) = Finset.range (n / 3 + 1) := by
          ext c
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range,
            moonMoserPart, hnot, ↓reduceIte]
          exact ⟨fun ⟨u, hu⟩ => by omega, fun hc => ⟨⟨3 * c, by omega⟩, by dsimp only; omega⟩⟩
        have hfib_last :
            (Finset.univ.filter fun u : Fin n => moonMoserPart n u = n / 3).card = 2 := by
          rw [← Nat.add_sub_cancel_left (3 * (n / 3)) 2,
            ← Fin.card_filter_val_Ico (n := n) (by omega)]
          congr 1
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, moonMoserPart, hnot, ↓reduceIte]
          omega
        rw [himg, Finset.prod_range_succ, hfib_last,
          Finset.prod_congr rfl fun c hc =>
            card_moonMoserPart_fiber_div3 n c hnot (Finset.mem_range.mp hc),
          Finset.prod_const, Finset.card_range, mul_comm]
        unfold moonMoserBound
        simp only [hn1, h2, ↓reduceIte, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)]
  have hind : (maximalIndepFinset (moonMoserIndepGraph n)).card = moonMoserBound n := by
    let _ : DecidableRel (moonMoserExtremalGraph n)ᶜ.Adj :=
      fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ (moonMoserExtremalGraph n).Adj u v))
    have heq : maximalIndepFinset (moonMoserIndepGraph n) =
        maximalIndepFinset (moonMoserExtremalGraph n)ᶜ := by
      ext S
      simp only [maximalIndepFinset, Finset.mem_filter, Finset.mem_univ, true_and, hcompl]
    rw [heq, maximalIndepFinset_compl_eq, hcl]
  exact ⟨hcl, hind, hcompl⟩

/-! ### Exact `n = 3 * k` uniqueness and `n = 4` non-uniqueness -/

private theorem card_maximalIndepFinset_of_iso {V : Type u} {W : Type v} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (maximalIndepFinset G).card = (maximalIndepFinset H).card := by
  have hind_map : ∀ S : Finset V,
      G.IsIndepSet (S : Set V) ↔
        H.IsIndepSet ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) := fun S => by
    refine ⟨fun h u hu v hv huv hadj => ?_, fun h a ha b hb hab hadj => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
      exact h ha hb (fun hab => huv (congrArg e hab)) (e.map_adj_iff.mp hadj)
    · exact h (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_coe.mp ha)))
        (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_coe.mp hb)))
        (fun heq => hab (e.injective heq)) (e.map_adj_iff.mpr hadj)
  have hmem_map : ∀ S : Finset V, S ∈ maximalIndepFinset G →
      S.map e.toEquiv.toEmbedding ∈ maximalIndepFinset H := fun S hS => by
    obtain ⟨hS_ind, hS_max⟩ := (Finset.mem_filter.mp hS).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hind_map S).mp hS_ind, fun w hw hins => ?_⟩
    have hnot : e.symm w ∉ S := fun hm =>
      hw (e.apply_symm_apply w ▸ Finset.mem_map_of_mem e.toEquiv.toEmbedding hm)
    refine hS_max (e.symm w) hnot ((hind_map _).mpr ?_)
    have heq : (insert (e.symm w) S).map e.toEquiv.toEmbedding =
        insert w (S.map e.toEquiv.toEmbedding) := by
      rw [Finset.map_insert]
      exact congrArg (insert · _) (e.apply_symm_apply w)
    rwa [heq]
  refine Finset.card_bij (fun S _ => S.map e.toEquiv.toEmbedding) hmem_map
    (fun _ _ _ _ h => Finset.map_injective e.toEquiv.toEmbedding h) fun T hT => ?_
  have hST : (T.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = T := by
    ext w
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨?_, fun hw => ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
    rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
    change e (e.symm b) ∈ T
    rwa [e.apply_symm_apply]
  refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, hST⟩
  obtain ⟨hT_ind, hT_max⟩ := (Finset.mem_filter.mp hT).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hind_map _).mpr (hST.symm ▸ hT_ind),
    fun v hv hins => ?_⟩
  have hev : e v ∉ T := fun hm =>
    hv (e.symm_apply_apply v ▸ Finset.mem_map_of_mem e.symm.toEquiv.toEmbedding hm)
  have hins' := (hind_map _).mp hins
  rw [Finset.map_insert, hST] at hins'
  exact hT_max (e v) hev hins'

private theorem card_biUnion_lt_sum_of_overlap {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    {x : β} (hxa : x ∈ f a) (hxb : x ∈ f b) :
    (s.biUnion f).card < ∑ i ∈ s, (f i).card := by
  let _ : DecidableEq α := Classical.decEq α
  let t : Finset α := (s.erase a).erase b
  have hs_eq : s = insert a (insert b t) := by
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hb⟩), Finset.insert_erase ha]
  have ha_not : a ∉ insert b t := by
    simp only [t, Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨hab, fun h => h.2.1 rfl⟩
  have hlt_ab : (f a ∪ f b).card < (f a).card + (f b).card := by
    have hcard := Finset.card_union_add_card_inter (f a) (f b)
    have hpos : 0 < (f a ∩ f b).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩
    omega
  rw [hs_eq, Finset.biUnion_insert, Finset.biUnion_insert, ← Finset.union_assoc,
    Finset.sum_insert ha_not, Finset.sum_insert (Finset.notMem_erase b _), ← add_assoc]
  have h1 := Finset.card_union_le (f a ∪ f b) (t.biUnion f)
  have h2 : (t.biUnion f).card ≤ ∑ i ∈ t, (f i).card := Finset.card_biUnion_le
  change (f a ∪ f b ∪ t.biUnion f).card < (f a).card + (f b).card + ∑ i ∈ t, (f i).card
  omega

private theorem iso_moonMoserIndepGraph_of_isolated_triangle {V : Type u} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {T : Finset V}
    (hT_card : T.card = 3)
    (hT_cl : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y)
    (hT_iso : ∀ x ∈ T, ∀ y, y ∉ T → ¬ G.Adj x y)
    (eW : G.induce ((Finset.univ \ T : Finset V) : Set V) ≃g moonMoserIndepGraph (3 * k)) :
    Nonempty (G ≃g moonMoserIndepGraph (3 * (k + 1))) := by
  let W : Finset V := Finset.univ \ T
  have hnotW : ∀ x : V, x ∉ W ↔ x ∈ T := fun x => by
    simp only [W, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  have hcard_notW : Fintype.card {x : V // x ∉ W} = 3 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hnotW), Fintype.card_coe, hT_card]
  have eT : {x : V // x ∉ W} ≃ Fin 3 := Fintype.equivOfCardEq (by rw [hcard_notW, Fintype.card_fin])
  let e : V ≃ Fin (3 * (k + 1)) :=
    (Equiv.sumCompl (· ∈ W)).symm.trans ((eW.toEquiv.sumCongr eT).trans finSumFinEquiv)
  have hpart : ∀ (m : ℕ) (i : Fin (3 * m)), moonMoserPart (3 * m) i = i.val / 3 := fun m i => by
    have hnot : ¬ ((3 * m) % 3 = 1 ∧ 4 ≤ 3 * m) := by omega
    simp only [moonMoserPart, hnot, ↓reduceIte]
  have he_W : ∀ (x : V) (hx : x ∈ W), (e x).val = (eW ⟨x, hx⟩).val := fun x hx => by
    simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply,
      Sum.map_inl]
    exact Fin.val_castAdd 3 (eW ⟨x, hx⟩)
  have he_T : ∀ (x : V) (hx : x ∉ W), (e x).val = 3 * k + (eT ⟨x, hx⟩).val := fun x hx => by
    simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx, Equiv.sumCongr_apply,
      Sum.map_inr]
    exact Fin.val_natAdd (3 * k) (eT ⟨x, hx⟩)
  refine ⟨⟨e, fun {a b} => ?_⟩⟩
  change (e a ≠ e b ∧ moonMoserPart (3 * (k + 1)) (e a) = moonMoserPart (3 * (k + 1)) (e b)) ↔
    G.Adj a b
  rw [hpart (k + 1), hpart (k + 1), ne_eq, e.injective.eq_iff]
  by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W
  · have hWadj : G.Adj a b ↔ (moonMoserIndepGraph (3 * k)).Adj (eW ⟨a, haW⟩) (eW ⟨b, hbW⟩) :=
      (eW.map_adj_iff (v := ⟨a, haW⟩) (w := ⟨b, hbW⟩)).symm
    rw [hWadj]
    change (a ≠ b ∧ (e a).val / 3 = (e b).val / 3) ↔
      eW ⟨a, haW⟩ ≠ eW ⟨b, hbW⟩ ∧
        moonMoserPart (3 * k) (eW ⟨a, haW⟩) = moonMoserPart (3 * k) (eW ⟨b, hbW⟩)
    rw [hpart k, hpart k, he_W a haW, he_W b hbW]
    have hne_iff : eW ⟨a, haW⟩ ≠ eW ⟨b, hbW⟩ ↔ a ≠ b := by
      rw [ne_eq, eW.injective.eq_iff, Subtype.mk.injEq]
    rw [hne_iff]
  · have hlt : (e a).val / 3 < k := by rw [he_W a haW]; omega
    have hge : (e b).val / 3 = k := by rw [he_T b hbW]; omega
    exact iff_of_false (fun h => by omega)
      (fun hadj => hT_iso b ((hnotW b).mp hbW) a ((Finset.mem_sdiff.mp haW).2) hadj.symm)
  · have hge : (e a).val / 3 = k := by rw [he_T a haW]; omega
    have hlt : (e b).val / 3 < k := by rw [he_W b hbW]; omega
    exact iff_of_false (fun h => by omega)
      (fun hadj => hT_iso a ((hnotW a).mp haW) b ((Finset.mem_sdiff.mp hbW).2) hadj)
  · have hdiv : (e a).val / 3 = (e b).val / 3 := by rw [he_T a haW, he_T b hbW]; omega
    rw [hdiv]
    simp only [and_true]
    exact ⟨hT_cl a ((hnotW a).mp haW) b ((hnotW b).mp hbW), G.ne_of_adj⟩

private theorem card_maximalIndepFinset_eq_three_mul_iso : ∀ (k : ℕ)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = 3 * k →
    (maximalIndepFinset G).card = moonMoserBound (3 * k) →
    Nonempty (G ≃g moonMoserIndepGraph (3 * k))
  | 0, V, _, _, G, _, hn, _ => by
    have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    exact ⟨⟨Equiv.equivOfIsEmpty V (Fin 0), fun {a} => hemp.elim a⟩⟩
  | k' + 1, V, _, _, G, _, hn, hcard => by
    obtain ⟨v, hv_min⟩ := exists_min_degree_vertex G (by omega)
    let Nv : Finset V := insert v (G.neighborFinset v)
    have hNv_card : Nv.card = G.degree v + 1 :=
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)
    have hsn : G.degree v + 1 ≤ 3 * (k' + 1) := hNv_card ▸ hn ▸ Finset.card_le_univ Nv
    have hfib_bound : ∀ u : V, ((maximalIndepFinset G).filter fun I => u ∈ I).card ≤
        moonMoserBound (3 * (k' + 1) - (G.degree u + 1)) := fun u =>
      card_filter_mem_le_of_induce G u fun W _ hW =>
        (hn ▸ hW) ▸ card_maximalIndepFinset_le (G.induce (W : Set V))
    have hfib_le : ∀ u ∈ Nv, ((maximalIndepFinset G).filter fun I => u ∈ I).card ≤
        moonMoserBound (3 * (k' + 1) - (G.degree v + 1)) := fun u _ =>
      le_trans (hfib_bound u) (moonMoserBound_mono (by have := hv_min u; omega))
    have hbiUnion_le : (maximalIndepFinset G).card ≤
        ∑ u ∈ Nv, ((maximalIndepFinset G).filter fun I => u ∈ I).card := by
      conv_lhs => rw [maximalIndepFinset_eq_biUnion_closedNb G v]
      exact Finset.card_biUnion_le
    have hsum_le : ∑ u ∈ Nv, ((maximalIndepFinset G).filter fun I => u ∈ I).card ≤
        (G.degree v + 1) * moonMoserBound (3 * (k' + 1) - (G.degree v + 1)) :=
      (Finset.sum_le_sum hfib_le).trans_eq (by rw [Finset.sum_const, smul_eq_mul, hNv_card])
    have hs3 : G.degree v + 1 = 3 := by_contra fun hne3 => by
      have := moonMoserBound_branch_lt_three_mul (k := k' + 1) (by omega) (by omega) hsn hne3
      omega
    have h3eq : 3 * moonMoserBound (3 * k') = moonMoserBound (3 * (k' + 1)) := by
      have hle := moonMoserBound_branch 3 (3 * (k' + 1)) (by omega) (by omega)
      rw [show 3 * (k' + 1) - 3 = 3 * k' by omega] at hle
      rw [hs3, show 3 * (k' + 1) - 3 = 3 * k' by omega] at hsum_le
      omega
    have hfib_le3 : ∀ u ∈ Nv,
        ((maximalIndepFinset G).filter fun I => u ∈ I).card ≤ moonMoserBound (3 * k') :=
      fun u hu => by simpa only [hs3, show 3 * (k' + 1) - 3 = 3 * k' by omega] using hfib_le u hu
    have hconst : ∑ _u ∈ Nv, moonMoserBound (3 * k') = moonMoserBound (3 * (k' + 1)) := by
      rw [Finset.sum_const, smul_eq_mul, hNv_card, hs3, h3eq]
    have hsum_eq : ∑ u ∈ Nv, ((maximalIndepFinset G).filter fun I => u ∈ I).card =
        ∑ _u ∈ Nv, moonMoserBound (3 * k') := by
      have hle2 := Finset.sum_le_sum hfib_le3
      omega
    have hfib_eq : ∀ u ∈ Nv,
        ((maximalIndepFinset G).filter fun I => u ∈ I).card = moonMoserBound (3 * k') :=
      fun u hu => (Finset.sum_eq_sum_iff_of_le hfib_le3).mp hsum_eq u hu
    have hNv_cl : ∀ x ∈ Nv, ∀ y ∈ Nv, x ≠ y → G.Adj x y := fun x hx y hy hxy =>
      by_contra fun hna => by
        have hind : G.IsIndepSet (({x, y} : Finset V) : Set V) := by
          intro a ha b hb hab hadj
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact hab rfl
          · exact hna hadj
          · exact hna hadj.symm
          · exact hab rfl
        obtain ⟨I, hI, hsub⟩ := exists_maximalIndepFinset_superset G hind
        have hlt := card_biUnion_lt_sum_of_overlap Nv
          (fun u => (maximalIndepFinset G).filter (u ∈ ·)) hx hy hxy
          (Finset.mem_filter.mpr ⟨hI, hsub (Finset.mem_insert_self _ _)⟩)
          (Finset.mem_filter.mpr
            ⟨hI, hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)
        rw [← maximalIndepFinset_eq_biUnion_closedNb G v] at hlt
        omega
    have hdeg_Nv : ∀ u ∈ Nv, G.degree u = 2 := fun u hu => by
      have hge : 2 ≤ G.degree u := by have := hv_min u; omega
      by_cases hk0 : k' = 0
      · have := G.degree_lt_card_verts u; omega
      · by_contra hne2
        have hlt_mm : moonMoserBound (3 * (k' + 1) - 4) < moonMoserBound (3 * k') := by
          simpa only [show 3 * (k' + 1) - 4 + 1 = 3 * k' by omega] using
            moonMoserBound_lt_succ (m := 3 * (k' + 1) - 4) (by omega)
        have hle1 := hfib_eq u hu ▸ hfib_bound u
        have hle2 := moonMoserBound_mono (a := 3 * (k' + 1) - (G.degree u + 1))
          (b := 3 * (k' + 1) - 4) (by omega)
        omega
    have hNv_iso : ∀ x ∈ Nv, ∀ y, y ∉ Nv → ¬ G.Adj x y := fun x hx y hy hadj => by
      have hsub : Nv.erase x ⊆ G.neighborFinset x := fun z hz =>
        (G.mem_neighborFinset x z).mpr (hNv_cl x hx z (Finset.mem_erase.mp hz).2
          (Finset.mem_erase.mp hz).1.symm)
      have heq : Nv.erase x = G.neighborFinset x := Finset.eq_of_subset_of_card_le hsub <| by
        rw [Finset.card_erase_of_mem hx, hNv_card, hs3, SimpleGraph.card_neighborFinset_eq_degree,
          hdeg_Nv x hx]
      exact hy (Finset.mem_erase.mp (heq ▸ (G.mem_neighborFinset x y).mpr hadj)).2
    let W : Finset V := Finset.univ \ Nv
    let _ : DecidableRel (G.induce (W : Set V)).Adj :=
      fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
    have hW_card : Fintype.card (W : Set V) = 3 * k' := by
      change Fintype.card {x : V // x ∈ W} = _
      rw [Fintype.card_coe, card_compl_closedNb G v, hn]
      omega
    have hW_eq : (maximalIndepFinset (G.induce (W : Set V))).card = moonMoserBound (3 * k') := by
      have h1 : ((maximalIndepFinset G).filter fun I => v ∈ I).card ≤
          (maximalIndepFinset (G.induce (W : Set V))).card :=
        card_filter_mem_maximalIndepFinset_le G v
      have h2 := hW_card ▸ card_maximalIndepFinset_le (G.induce (W : Set V))
      have hv_eq := hfib_eq v (Finset.mem_insert_self v _)
      omega
    obtain ⟨eW⟩ := card_maximalIndepFinset_eq_three_mul_iso k' (G.induce (W : Set V)) hW_card hW_eq
    exact iso_moonMoserIndepGraph_of_isolated_triangle (hNv_card.trans hs3) hNv_cl hNv_iso eW

/-- Moon–Moser exact uniqueness (`iff`) for `n = 3 * k` (`1 ≤ k`): a graph on `3 * k` vertices
has `3 ^ k` maximal cliques iff it is isomorphic to `moonMoserExtremalGraph (3 * k)` (`K_{3,…,3}`),
and has `3 ^ k` maximal independent sets iff it is isomorphic to `moonMoserIndepGraph (3 * k)`
(`k` disjoint triangles `k K_3`). -/
theorem card_maximalCliquesFinset_eq_iff_iso {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hn : Fintype.card V = 3 * k) :
    ((maximalCliquesFinset G).card = moonMoserBound (3 * k) ↔
      Nonempty (G ≃g moonMoserExtremalGraph (3 * k))) ∧
    ((maximalIndepFinset G).card = moonMoserBound (3 * k) ↔
      Nonempty (G ≃g moonMoserIndepGraph (3 * k))) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨_, hind_ext, hcompl⟩ := card_maximalCliquesFinset_extremal (3 * (k' + 1))
  have hind : (maximalIndepFinset G).card = moonMoserBound (3 * (k' + 1)) ↔
      Nonempty (G ≃g moonMoserIndepGraph (3 * (k' + 1))) :=
    ⟨card_maximalIndepFinset_eq_three_mul_iso (k' + 1) G hn, fun ⟨e⟩ => by
      rw [card_maximalIndepFinset_of_iso e, hind_ext]⟩
  refine ⟨?_, hind⟩
  let _ : DecidableRel Gᶜ.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))
  rw [← maximalIndepFinset_compl_eq G]
  refine ⟨fun hcard => ?_, fun ⟨e⟩ => ?_⟩
  · obtain ⟨e⟩ := card_maximalIndepFinset_eq_three_mul_iso (k' + 1) Gᶜ hn hcard
    refine ⟨⟨e.toEquiv, fun {a b} => ?_⟩⟩
    have h : (moonMoserExtremalGraph (3 * (k' + 1)))ᶜ.Adj (e a) (e b) ↔ Gᶜ.Adj a b :=
      hcompl ▸ e.map_adj_iff
    by_cases hab : a = b
    · subst hab
      simp
    · simp only [SimpleGraph.compl_adj, ne_eq, hab, e.injective.eq_iff, not_false_eq_true,
        true_and, not_iff_not] at h
      exact h
  · have ec : Gᶜ ≃g moonMoserIndepGraph (3 * (k' + 1)) :=
      { toEquiv := e.toEquiv
        map_rel_iff' := fun {a b} => by
          rw [hcompl, SimpleGraph.compl_adj, SimpleGraph.compl_adj]
          change e a ≠ e b ∧ ¬ (moonMoserExtremalGraph (3 * (k' + 1))).Adj (e a) (e b) ↔
            a ≠ b ∧ ¬ G.Adj a b
          rw [e.map_adj_iff, ne_eq, e.injective.eq_iff] }
    rw [card_maximalIndepFinset_of_iso ec, hind_ext]

/-- Sharp non-uniqueness at `n = 4`: both `moonMoserExtremalGraph 4` (`E_4`) and
`SimpleGraph.turanGraph 4 2` (`C_4 = K_{2, 2}`) have `4 = moonMoserBound 4` maximal cliques and
are non-isomorphic. -/
theorem exists_noniso_moonMoser_four :
    (maximalCliquesFinset (moonMoserExtremalGraph 4)).card = moonMoserBound 4 ∧
    (maximalCliquesFinset (SimpleGraph.turanGraph 4 2)).card = moonMoserBound 4 ∧
    IsEmpty (moonMoserExtremalGraph 4 ≃g SimpleGraph.turanGraph 4 2) := by
  refine ⟨(card_maximalCliquesFinset_extremal 4).1, ?_, ⟨fun e => ?_⟩⟩
  · rw [card_maximalCliquesFinset_of_part (fun u : Fin 4 => u.val % 2)
      (SimpleGraph.turanGraph 4 2) (fun _ _ => Iff.rfl)]
    decide
  · have hadj : (SimpleGraph.turanGraph 4 2).Adj 0 1 := by decide
    have hadj' : (moonMoserExtremalGraph 4).Adj (e.symm 0) (e.symm 1) := by
      rw [← e.map_adj_iff, e.apply_symm_apply, e.apply_symm_apply]
      exact hadj
    have hpart : ∀ u : Fin 4, moonMoserPart 4 u = 0 := fun u => by fin_cases u <;> decide
    exact hadj' (by rw [hpart, hpart])

end Cslib.SimpleGraph.ErdosStoneMoonMoser
