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
      hmax v hvS (ht.subset (by simpa [Set.insert_subset_iff, hvt] using hSt))⟩,
    fun ⟨hS, hmax⟩ => ⟨hS, fun v hvS hins => hvS <|
      hmax _ hins (Finset.coe_subset.mpr (Finset.subset_insert v S)) (by simp)⟩⟩

/-- Bridge between computable `maximalIndepFinset G` and Mathlib's `Maximal G.IsIndepSet`. -/
theorem mem_maximalIndepFinset_iff {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    S ∈ maximalIndepFinset G ↔ Maximal G.IsIndepSet (S : Set V) := by
  let _ : DecidableRel Gᶜ.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))
  rw [← SimpleGraph.isMaximalClique_compl, ← mem_maximalCliquesFinset_iff]
  simp [maximalIndepFinset, maximalCliquesFinset, SimpleGraph.isClique_compl]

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
  simp only [moonMoserBound, show ¬ m ≤ 1 by omega, show ¬ m + 3 ≤ 1 by omega,
    show (m + 3) % 3 = m % 3 by omega, show (m + 3) / 3 = m / 3 + 1 by omega, ↓reduceIte]
  split_ifs
  · rw [pow_succ']
  · rw [show m / 3 + 1 - 1 = m / 3 - 1 + 1 by omega, pow_succ', mul_left_comm]
  · rw [pow_succ', mul_left_comm]

private theorem moonMoserBound_add_three : ∀ m : ℕ, 3 * moonMoserBound m ≤ moonMoserBound (m + 3)
  | 0 | 1 => by decide
  | m + 2 => (moonMoserBound_add_three_eq (by omega)).ge

private theorem moonMoserBound_lt_succ : ∀ {m : ℕ}, 1 ≤ m →
    moonMoserBound m < moonMoserBound (m + 1)
  | 0, hm => by omega
  | 1, _ | 2, _ | 3, _ | 4, _ => by decide
  | m + 5, _ => by
    rw [show m + 5 = m + 2 + 3 by omega, show m + 2 + 3 + 1 = m + 3 + 3 by omega,
      moonMoserBound_add_three_eq (by omega), moonMoserBound_add_three_eq (by omega)]
    exact Nat.mul_lt_mul_of_pos_left (moonMoserBound_lt_succ (m := m + 2) (by omega)) (by decide)

private theorem moonMoserBound_mono {a b : ℕ} (h : a ≤ b) :
    moonMoserBound a ≤ moonMoserBound b :=
  monotone_nat_of_le_succ (fun
    | 0 => by decide
    | _ + 1 => (moonMoserBound_lt_succ (by omega)).le) h

private theorem moonMoserBound_branch (s n : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) :
    s * moonMoserBound (n - s) ≤ moonMoserBound n := by
  by_cases hs5 : 5 ≤ s
  · exact (Nat.mul_le_mul_right _ (show s ≤ (s - 3) * 3 by omega)).trans <|
      ((mul_assoc (s - 3) 3 _).symm ▸ Nat.mul_le_mul_left (s - 3)
        ((show n - s + 3 = n - (s - 3) by omega) ▸ moonMoserBound_add_three (n - s))).trans
        (moonMoserBound_branch (s - 3) n (by omega) (by omega))
  · by_cases hn9 : n < 9
    · exact (by decide : ∀ n' : Fin 9, ∀ s' : Fin 5, 1 ≤ s'.val → s'.val ≤ n'.val →
          s'.val * moonMoserBound (n'.val - s'.val) ≤ moonMoserBound n'.val)
        ⟨n, hn9⟩ ⟨s, by omega⟩ hs hsn
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ n by omega)
      rw [show 9 + n' - s = 6 + n' - s + 3 by omega, show 9 + n' = 6 + n' + 3 by omega,
        moonMoserBound_add_three_eq (by omega), moonMoserBound_add_three_eq (by omega),
        Nat.mul_left_comm]
      exact Nat.mul_le_mul_left 3 (moonMoserBound_branch s (6 + n') hs (by omega))
termination_by s + n

private theorem moonMoserBound_branch_lt_three_mul {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hsn : s ≤ 3 * k) (hs3 : s ≠ 3) :
    s * moonMoserBound (3 * k - s) < moonMoserBound (3 * k) := by
  by_cases hs5 : 5 ≤ s
  · exact (Nat.mul_lt_mul_of_pos_right (show s < (s - 3) * 3 by omega)
      ((by decide : 0 < moonMoserBound 0).trans_le (moonMoserBound_mono zero_le))).trans_le <|
      ((mul_assoc (s - 3) 3 _).symm ▸ Nat.mul_le_mul_left (s - 3)
        ((show 3 * k - s + 3 = 3 * k - (s - 3) by omega) ▸
          moonMoserBound_add_three (3 * k - s))).trans
        (moonMoserBound_branch (s - 3) (3 * k) (by omega) (by omega))
  · by_cases hk3 : k < 3
    · exact (by decide : ∀ k' : Fin 3, ∀ s' : Fin 5, 1 ≤ k'.val → 1 ≤ s'.val →
          s'.val ≤ 3 * k'.val → s'.val ≠ 3 →
          s'.val * moonMoserBound (3 * k'.val - s'.val) < moonMoserBound (3 * k'.val))
        ⟨k, hk3⟩ ⟨s, by omega⟩ hk hs hsn hs3
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
      rw [show 3 * (3 + k') - s = 3 * (2 + k') - s + 3 by omega,
        show 3 * (3 + k') = 3 * (2 + k') + 3 by omega,
        moonMoserBound_add_three_eq (by omega), moonMoserBound_add_three_eq (by omega),
        Nat.mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left
        (moonMoserBound_branch_lt_three_mul (by omega) hs (by omega) hs3) (by decide)
termination_by k

/-! ### Universal Moon–Moser upper bound -/

private theorem isIndepSet_insert_iff {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {v : V} {S : Finset V} :
    G.IsIndepSet ((insert v S : Finset V) : Set V) ↔
      G.IsIndepSet (S : Set V) ∧ ∀ w ∈ S, ¬ G.Adj v w := by
  rw [Finset.coe_insert, ← SimpleGraph.isClique_compl, SimpleGraph.isClique_insert,
    SimpleGraph.isClique_compl]
  simp only [Finset.mem_coe, SimpleGraph.compl_adj, ne_eq]
  exact and_congr_right fun _ => forall₂_congr fun _ _ =>
    ⟨fun h ha => (h (G.ne_of_adj ha)).2 ha, fun h hne => ⟨hne, h⟩⟩

private theorem exists_maximalIndepFinset_superset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    ∃ I ∈ maximalIndepFinset G, S ⊆ I := by
  obtain ⟨I, hI, hImax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun T : Finset V => G.IsIndepSet (T : Set V) ∧ S ⊆ T) Finset.card
    ⟨S, by simp [hS]⟩
  obtain ⟨hI_ind, hSI⟩ := (Finset.mem_filter.mp hI).2
  refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI_ind, fun v hv hins => ?_⟩, hSI⟩
  have hle := hImax (insert v I)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins, hSI.trans (Finset.subset_insert v I)⟩)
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
  have hmemW {I} (hI : G.IsIndepSet (I : Set V)) (huI : u ∈ I) {x} (hxI : x ∈ I) (hxu : x ≠ u) :
      x ∈ W := by
    simp [W, hxu, hI huI hxI hxu.symm]
  refine Finset.card_le_card_of_injOn φ (fun I hI => ?_) fun I₁ hI₁ I₂ hI₂ h => ?_
  · obtain ⟨hIm, huI⟩ := Finset.mem_filter.mp hI
    obtain ⟨hI_ind, hI_max⟩ := (Finset.mem_filter.mp hIm).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb hab =>
      hI_ind (Finset.mem_erase.mp (Finset.mem_subtype.mp ha)).2
        (Finset.mem_erase.mp (Finset.mem_subtype.mp hb)).2 (Subtype.coe_ne_coe.mpr hab),
      fun w hw hins => ?_⟩
    have hwW : w.val ≠ u ∧ ¬ G.Adj u w.val := by simpa [W] using w.property
    refine hI_max w.val (fun hwI => hw (by simp [φ, hwW.1, hwI]))
      (isIndepSet_insert_iff.mpr ⟨hI_ind, fun z hzI hadj => ?_⟩)
    by_cases hzu : z = u
    · exact hwW.2 (hzu ▸ hadj).symm
    · exact (isIndepSet_insert_iff.mp hins).2 ⟨z, hmemW hI_ind huI hzI hzu⟩
        (by simp [φ, hzu, hzI]) hadj
  · have hinv {I} (hI : I ∈ (maximalIndepFinset G).filter (u ∈ ·)) :
        insert u ((φ I).map (Function.Embedding.subtype _)) = I := by
      obtain ⟨hIm, huI⟩ := Finset.mem_filter.mp hI
      ext x
      simp only [φ, Finset.mem_insert, Finset.mem_map, Finset.mem_subtype, Finset.mem_erase,
        Function.Embedding.coe_subtype, Subtype.exists]
      exact ⟨by rintro (rfl | ⟨_, _, ⟨_, hx⟩, rfl⟩) <;> assumption, fun hx =>
        (eq_or_ne x u).imp_right fun hne =>
          ⟨x, hmemW (Finset.mem_filter.mp hIm).2.1 huI hx hne, ⟨hne, hx⟩, rfl⟩⟩
    rw [← hinv hI₁, h, hinv hI₂]

private theorem maximalIndepFinset_eq_biUnion_closedNb {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    maximalIndepFinset G =
      (insert v (G.neighborFinset v)).biUnion fun u =>
        (maximalIndepFinset G).filter fun I => u ∈ I := by
  ext I
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert,
    SimpleGraph.mem_neighborFinset]
  refine ⟨fun hI => by_contra fun h => ?_, fun ⟨_, _, hI, _⟩ => hI⟩
  push Not at h
  exact (Finset.mem_filter.mp hI).2.2 v (h v (Or.inl rfl) hI)
    (isIndepSet_insert_iff.mpr ⟨(Finset.mem_filter.mp hI).2.1,
      fun y hy hadj => h y (Or.inr hadj) hI hy⟩)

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
  exact (card_filter_mem_maximalIndepFinset_le G u).trans
    (hB W ((Fintype.card_coe W).trans (card_compl_closedNb G u)))

private lemma exists_min_degree_vertex {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpos : 0 < Fintype.card V) :
    ∃ v : V, ∀ w : V, G.degree v ≤ G.degree w :=
  have : Nonempty V := Fintype.card_pos_iff.mp hpos
  let ⟨v, _, hv⟩ := Finset.exists_min_image Finset.univ (fun w => G.degree w) Finset.univ_nonempty
  ⟨v, fun w => hv w (Finset.mem_univ w)⟩

private theorem card_maximalIndepFinset_le_aux (n : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : Fintype.card V = n) :
    (maximalIndepFinset G).card ≤ moonMoserBound n := by
  match n with
  | 0 =>
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    exact (Finset.card_le_card (t := {∅}) fun S _ =>
      Finset.mem_singleton.mpr (Finset.eq_empty_of_isEmpty S)).trans (by simp [moonMoserBound])
  | n + 1 =>
    obtain ⟨v, hv_min⟩ := exists_min_degree_vertex G (by omega)
    have hNv : (insert v (G.neighborFinset v)).card = G.degree v + 1 :=
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)
    exact (maximalIndepFinset_eq_biUnion_closedNb G v ▸ Finset.card_biUnion_le).trans <|
      (Finset.sum_le_sum fun u _ => card_filter_mem_le_of_induce G u fun W _ hW =>
        (card_maximalIndepFinset_le_aux (n + 1 - (G.degree u + 1)) (G.induce (W : Set V))
          (hn ▸ hW)).trans (moonMoserBound_mono (b := n + 1 - (G.degree v + 1))
            (by have := hv_min u; omega))).trans <| by
      rw [Finset.sum_const, smul_eq_mul, hNv]
      exact moonMoserBound_branch _ (n + 1) (by omega) (hNv ▸ hn ▸ Finset.card_le_univ _)
termination_by n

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
  rw [← Finset.prod_coe_sort C, ← Fintype.card_piFinset]
  refine (Finset.card_bij (fun f _ => Finset.univ.image f) ?_ ?_ ?_).symm
  · intro f hf
    have hfp (c : {c // c ∈ C}) : p (f c) = c.val :=
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf c)).2
    simp only [maximalCliquesFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun u hu v hv huv => ?_, fun w hw hins => ?_⟩
    · obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact (hG _ _).mpr fun heq =>
        huv (congrArg f (Subtype.ext ((hfp c₁).symm.trans (heq.trans (hfp c₂)))))
    · let cw : {c // c ∈ C} := ⟨p w, Finset.mem_image_of_mem p (Finset.mem_univ w)⟩
      have hfc : f cw ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ cw)
      exact (hG _ _).mp (hins (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hfc)) fun heq => hw (heq ▸ hfc)) (hfp cw).symm
  · intro f₁ hf₁ f₂ hf₂ heq
    funext c
    obtain ⟨c', _, hc'⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ c))
    rw [← hc', Subtype.ext ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf₂ c')).2.symm.trans
      (hc'.symm ▸ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf₁ c)).2))]
  · intro S hS
    simp only [maximalCliquesFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hex (c : {c // c ∈ C}) : ∃ u ∈ S, p u = c.val := by
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp c.property
      refine by_contra fun hnone => ?_
      push Not at hnone
      exact hS.2 w (fun hwS => hnone w hwS hw) (Finset.coe_insert w S ▸
        SimpleGraph.isClique_insert.mpr ⟨hS.1, fun y hy _ =>
          (hG _ _).mpr (hw.symm ▸ (hnone y hy).symm)⟩)
    choose f hfS hfp using hex
    refine ⟨f, Fintype.mem_piFinset.mpr fun c => by simp [hfp c], Finset.ext fun u => ?_⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨c, hc⟩ => hc ▸ hfS c, fun huS =>
      ⟨⟨p u, Finset.mem_image_of_mem p (Finset.mem_univ u)⟩,
        by_contra fun hne => (hG _ _).mp (hS.1 (hfS _) huS hne) (hfp _)⟩⟩

private theorem card_filter_eq_of_Ico {n a d c : ℕ} {p : Fin n → ℕ} (hb : a + d ≤ n)
    (h : ∀ u : Fin n, p u = c ↔ a ≤ u.val ∧ u.val < a + d) :
    (Finset.univ.filter fun u : Fin n => p u = c).card = d := by
  rw [← Nat.add_sub_cancel_left a d, ← Fin.card_filter_val_Ico hb]
  exact congrArg Finset.card (Finset.filter_congr fun u _ => h u)

/-- Exact sharpness of `moonMoserBound n` for EVERY `n : ℕ`, for both maximal cliques
(`moonMoserExtremalGraph n`) and maximal independent sets (`moonMoserIndepGraph n = ·ᶜ`). -/
theorem card_maximalCliquesFinset_extremal (n : ℕ) :
    (maximalCliquesFinset (moonMoserExtremalGraph n)).card = moonMoserBound n ∧
    (maximalIndepFinset (moonMoserIndepGraph n)).card = moonMoserBound n ∧
    moonMoserIndepGraph n = (moonMoserExtremalGraph n)ᶜ := by
  have hcompl : moonMoserIndepGraph n = (moonMoserExtremalGraph n)ᶜ :=
    SimpleGraph.ext <| funext₂ fun u v => by simp [moonMoserIndepGraph, moonMoserExtremalGraph]
  have hcl : (maximalCliquesFinset (moonMoserExtremalGraph n)).card = moonMoserBound n := by
    rw [card_maximalCliquesFinset_of_part (moonMoserPart n) _ (fun _ _ => Iff.rfl)]
    match n with
    | 0 | 1 => decide
    | n' + 2 =>
      set n := n' + 2
      by_cases hcond : n % 3 = 1 ∧ 4 ≤ n
      · have himg : Finset.univ.image (moonMoserPart n) = insert 0 (Finset.Ico 1 (n / 3)) := by
          ext c
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_Ico,
            moonMoserPart, hcond, and_self, ↓reduceIte]
          exact ⟨fun ⟨u, hu⟩ => by have := u.isLt; split_ifs at hu <;> omega,
            fun hc => hc.elim (fun h0 => ⟨⟨0, by omega⟩, by simp [h0]⟩)
              fun ⟨_, _⟩ => ⟨⟨4 + 3 * (c - 1), by omega⟩, by dsimp only; split_ifs <;> omega⟩⟩
        rw [himg, Finset.prod_insert (by simp),
          card_filter_eq_of_Ico (a := 0) (d := 4) (by omega) fun u => by
            simp only [moonMoserPart, hcond, and_self, ↓reduceIte]
            split_ifs with hlt <;> simp [hlt],
          Finset.prod_congr rfl fun c hc => card_filter_eq_of_Ico (a := 4 + 3 * (c - 1)) (d := 3)
            (by have := Finset.mem_Ico.mp hc; omega) fun u => by
              have := Finset.mem_Ico.mp hc
              simp only [moonMoserPart, hcond, and_self, ↓reduceIte]
              split_ifs <;> omega,
          Finset.prod_const, Nat.card_Ico]
        simp [moonMoserBound, show ¬ n ≤ 1 by omega, hcond.1]
      · have himg : Finset.univ.image (moonMoserPart n) = Finset.range ((n + 2) / 3) := by
          ext c
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range,
            moonMoserPart, hcond, ↓reduceIte]
          exact ⟨fun ⟨u, _⟩ => by omega, fun hc => ⟨⟨3 * c, by omega⟩, by dsimp only; omega⟩⟩
        have hprod : ∏ c ∈ Finset.range (n / 3),
            (Finset.univ.filter fun u : Fin n => moonMoserPart n u = c).card = 3 ^ (n / 3) := by
          rw [Finset.prod_congr rfl fun c hc => card_filter_eq_of_Ico (a := 3 * c) (d := 3)
              (by have := Finset.mem_range.mp hc; omega) fun u => by
                simp only [moonMoserPart, hcond, ↓reduceIte]
                omega,
            Finset.prod_const, Finset.card_range]
        rw [himg]
        rcases show n % 3 = 0 ∨ n % 3 = 2 by omega with h0 | h2
        · rw [show (n + 2) / 3 = n / 3 by omega, hprod]
          simp [moonMoserBound, show ¬ n ≤ 1 by omega, h0]
        · rw [show (n + 2) / 3 = n / 3 + 1 by omega, Finset.prod_range_succ, hprod,
            card_filter_eq_of_Ico (a := 3 * (n / 3)) (d := 2) (by omega) fun u => by
              simp only [moonMoserPart, hcond, ↓reduceIte]
              omega, mul_comm]
          simp [moonMoserBound, show ¬ n ≤ 1 by omega, h2]
  refine ⟨hcl, ?_, hcompl⟩
  let _ : DecidableRel (moonMoserExtremalGraph n)ᶜ.Adj :=
    fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ (moonMoserExtremalGraph n).Adj u v))
  rw [← hcl, ← maximalIndepFinset_compl_eq]
  exact congrArg Finset.card (Finset.ext fun S => by simp [maximalIndepFinset, hcompl])

/-! ### Exact `n = 3 * k` uniqueness and `n = 4` non-uniqueness -/

private theorem map_mem_maximalIndepFinset {V : Type u} {W : Type v} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) {S : Finset V}
    (hS : S ∈ maximalIndepFinset G) :
    S.map e.toEquiv.toEmbedding ∈ maximalIndepFinset H := by
  have hind (T : Finset V) :
      H.IsIndepSet ((T.map e.toEquiv.toEmbedding : Finset W) : Set W) ↔
        G.IsIndepSet (T : Set V) := by
    simp only [SimpleGraph.isIndepSet_iff, Set.Pairwise, Finset.mem_coe, Finset.mem_map,
      Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    refine ⟨fun h a ha b hb hab => (e.map_adj_iff.not).mp
        (h (x := e a) ⟨a, ha, rfl⟩ (y := e b) ⟨b, hb, rfl⟩ (e.injective.ne hab)), ?_⟩
    rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact (e.map_adj_iff.not).mpr (h ha hb (e.injective.ne_iff.mp hab))
  obtain ⟨hS_ind, hS_max⟩ := (Finset.mem_filter.mp hS).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hind S).mpr hS_ind, fun w hw hins => ?_⟩
  refine hS_max (e.symm w) (fun hm => hw (e.apply_symm_apply w ▸ Finset.mem_map_of_mem _ hm))
    ((hind _).mp ?_)
  rwa [Finset.map_insert, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, e.apply_symm_apply]

private theorem card_maximalIndepFinset_of_iso {V : Type u} {W : Type v} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (maximalIndepFinset G).card = (maximalIndepFinset H).card :=
  Finset.card_nbij' (Finset.map e.toEquiv.toEmbedding) (Finset.map e.toEquiv.symm.toEmbedding)
    (fun _ h => map_mem_maximalIndepFinset e h) (fun _ h => map_mem_maximalIndepFinset e.symm h)
    (fun S _ => Finset.ext fun x => by
      simp only [Finset.mem_map_equiv]
      exact show e.symm (e x) ∈ S ↔ x ∈ S by rw [e.symm_apply_apply])
    (fun T _ => Finset.ext fun x => by simp)

private theorem card_biUnion_lt_sum_of_overlap {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    {x : β} (hxa : x ∈ f a) (hxb : x ∈ f b) :
    (s.biUnion f).card < ∑ i ∈ s, (f i).card := by
  classical
  set t := (s.erase a).erase b
  have hs : s = insert a (insert b t) := by
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hb⟩), Finset.insert_erase ha]
  have hpos : 0 < (f a ∩ f b).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩
  have := Finset.card_union_add_card_inter (f a) (f b)
  have := Finset.card_union_le (f a ∪ f b) (t.biUnion f)
  have := Finset.card_biUnion_le (s := t) (t := f)
  rw [hs, Finset.biUnion_insert, Finset.biUnion_insert, ← Finset.union_assoc,
    Finset.sum_insert (by simp [t, hab]), Finset.sum_insert (Finset.notMem_erase b _), ← add_assoc]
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
  have hnotW (x : V) : x ∉ W ↔ x ∈ T := by simp [W]
  have eT : {x : V // x ∉ W} ≃ Fin 3 := Fintype.equivOfCardEq <| by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hnotW), Fintype.card_coe, hT_card,
      Fintype.card_fin]
  let e : V ≃ Fin (3 * (k + 1)) :=
    (Equiv.sumCompl (· ∈ W)).symm.trans ((eW.toEquiv.sumCongr eT).trans finSumFinEquiv)
  have hpart (m) (i : Fin (3 * m)) : moonMoserPart (3 * m) i = i.val / 3 := by simp [moonMoserPart]
  have he_W (x) (hx : x ∈ W) : (e x).val = (eW ⟨x, hx⟩).val := by
    simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply,
      Sum.map_inl]
    exact Fin.val_castAdd 3 (eW ⟨x, hx⟩)
  have he_T (x) (hx : x ∉ W) : (e x).val = 3 * k + (eT ⟨x, hx⟩).val := by
    simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx, Equiv.sumCongr_apply,
      Sum.map_inr]
    exact Fin.val_natAdd (3 * k) (eT ⟨x, hx⟩)
  refine ⟨⟨e, fun {a b} => ?_⟩⟩
  simp only [moonMoserIndepGraph, hpart, ne_eq, e.injective.eq_iff]
  by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W
  · rw [show G.Adj a b ↔ eW ⟨a, haW⟩ ≠ eW ⟨b, hbW⟩ ∧
        moonMoserPart (3 * k) (eW ⟨a, haW⟩) = moonMoserPart (3 * k) (eW ⟨b, hbW⟩) from
      (eW.map_adj_iff (v := ⟨a, haW⟩) (w := ⟨b, hbW⟩)).symm]
    simp only [hpart, he_W a haW, he_W b hbW, ne_eq, eW.injective.eq_iff, Subtype.mk.injEq]
  · exact iff_of_false (by grind [he_W a haW, he_T b hbW])
      (fun hadj => hT_iso b ((hnotW b).mp hbW) a (Finset.mem_sdiff.mp haW).2 hadj.symm)
  · exact iff_of_false (by grind [he_T a haW, he_W b hbW])
      (fun hadj => hT_iso a ((hnotW a).mp haW) b (Finset.mem_sdiff.mp hbW).2 hadj)
  · simp only [show (e a).val / 3 = (e b).val / 3 by grind [he_T a haW, he_T b hbW], and_true]
    exact ⟨hT_cl a ((hnotW a).mp haW) b ((hnotW b).mp hbW), G.ne_of_adj⟩

private theorem card_maximalIndepFinset_eq_three_mul_iso : ∀ (k : ℕ)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = 3 * k →
    (maximalIndepFinset G).card = moonMoserBound (3 * k) →
    Nonempty (G ≃g moonMoserIndepGraph (3 * k))
  | 0, V, _, _, _, _, hn, _ =>
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    ⟨⟨Equiv.equivOfIsEmpty V (Fin 0), fun {a} => IsEmpty.elim this a⟩⟩
  | k' + 1, V, _, _, G, _, hn, hcard => by
    obtain ⟨v, hv_min⟩ := exists_min_degree_vertex G (by omega)
    let Nv : Finset V := insert v (G.neighborFinset v)
    let f (u : V) : Finset (Finset V) := (maximalIndepFinset G).filter (u ∈ ·)
    have hNv_card : Nv.card = G.degree v + 1 :=
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)
    have hfb (u : V) : (f u).card ≤ moonMoserBound (3 * (k' + 1) - (G.degree u + 1)) :=
      card_filter_mem_le_of_induce G u fun W _ hW => (hn ▸ hW) ▸ card_maximalIndepFinset_le _
    have hbi : moonMoserBound (3 * (k' + 1)) ≤ ∑ u ∈ Nv, (f u).card :=
      hcard ▸ maximalIndepFinset_eq_biUnion_closedNb G v ▸ Finset.card_biUnion_le
    have hsum : ∑ u ∈ Nv, (f u).card ≤
        (G.degree v + 1) * moonMoserBound (3 * (k' + 1) - (G.degree v + 1)) :=
      hNv_card ▸ (Finset.sum_le_card_nsmul Nv _ _ fun u _ =>
        (hfb u).trans (moonMoserBound_mono (by have := hv_min u; omega)))
    have hs3 : G.degree v + 1 = 3 := by_contra fun hne3 => by
      have := moonMoserBound_branch_lt_three_mul (k := k' + 1) (by omega) (by omega)
        (hNv_card ▸ hn ▸ Finset.card_le_univ Nv) hne3
      omega
    have h3eq : 3 * moonMoserBound (3 * k') = moonMoserBound (3 * (k' + 1)) :=
      match k' with | 0 => rfl | _ + 1 => (moonMoserBound_add_three_eq (by omega)).symm
    rw [hs3, show 3 * (k' + 1) - 3 = 3 * k' by omega, h3eq] at hsum
    have hle3 (u) (_ : u ∈ Nv) : (f u).card ≤ moonMoserBound (3 * k') :=
      (hfb u).trans (moonMoserBound_mono (by have := hv_min u; omega))
    have hfeq : ∀ u ∈ Nv, (f u).card = moonMoserBound (3 * k') :=
      (Finset.sum_eq_sum_iff_of_le hle3).mp <| le_antisymm (Finset.sum_le_sum hle3)
        (by simpa [hNv_card, hs3, h3eq] using hbi)
    have hNv_cl : ∀ x ∈ Nv, ∀ y ∈ Nv, x ≠ y → G.Adj x y := fun x hx y hy hxy =>
      by_contra fun hna => by
        obtain ⟨I, hI, hsub⟩ := exists_maximalIndepFinset_superset G
          (isIndepSet_insert_iff (v := x) (S := {y}).mpr
            ⟨by simp [SimpleGraph.isIndepSet_iff], by simp [hna]⟩)
        have hlt := card_biUnion_lt_sum_of_overlap Nv f hx hy hxy
          (Finset.mem_filter.mpr ⟨hI, hsub (by simp)⟩) (Finset.mem_filter.mpr ⟨hI, hsub (by simp)⟩)
        rw [← maximalIndepFinset_eq_biUnion_closedNb G v, hcard] at hlt
        omega
    have hNv_iso : ∀ x ∈ Nv, ∀ y, y ∉ Nv → ¬ G.Adj x y := fun x hx y hy hadj => by
      have hdeg_x : G.degree x = 2 := by_contra fun hne2 => by
        have := hv_min x
        have := G.degree_lt_card_verts x
        have := (show 3 * k' - 1 + 1 = 3 * k' by omega) ▸
          moonMoserBound_lt_succ (m := 3 * k' - 1) (by omega)
        have := (hfeq x hx ▸ hfb x).trans (moonMoserBound_mono (b := 3 * k' - 1) (by omega))
        omega
      have heq : Nv.erase x = G.neighborFinset x := Finset.eq_of_subset_of_card_le
        (fun z hz => (G.mem_neighborFinset x z).mpr
          (hNv_cl x hx z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1.symm))
        (by simp [Finset.card_erase_of_mem hx, hNv_card, hs3, hdeg_x])
      exact hy (Finset.mem_erase.mp (heq ▸ (G.mem_neighborFinset x y).mpr hadj)).2
    let _ : DecidableRel (G.induce ((Finset.univ \ Nv : Finset V) : Set V)).Adj :=
      fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
    have hW_card : Fintype.card ((Finset.univ \ Nv : Finset V) : Set V) = 3 * k' :=
      ((Fintype.card_coe _).trans (card_compl_closedNb G v)).trans (by omega)
    obtain ⟨eW⟩ := card_maximalIndepFinset_eq_three_mul_iso k' _ hW_card <|
      le_antisymm (hW_card ▸ card_maximalIndepFinset_le _)
        ((hfeq v (by simp [Nv])).symm.trans_le (card_filter_mem_maximalIndepFinset_le G v))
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
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨_, hind_ext, hcompl⟩ := card_maximalCliquesFinset_extremal (3 * (k' + 1))
  let compl_iso {G₁ : SimpleGraph V} {G₂ : SimpleGraph (Fin (3 * (k' + 1)))}
      (e : G₁ ≃g G₂) : G₁ᶜ ≃g G₂ᶜ :=
    ⟨e.toEquiv, by simp [SimpleGraph.compl_adj, e.injective.eq_iff, e.map_adj_iff]⟩
  refine ⟨?_, ⟨card_maximalIndepFinset_eq_three_mul_iso (k' + 1) G hn, fun ⟨e⟩ => by
    rw [card_maximalIndepFinset_of_iso e, hind_ext]⟩⟩
  let _ : DecidableRel Gᶜ.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))
  rw [← maximalIndepFinset_compl_eq G]
  refine ⟨fun hcard => ?_, fun ⟨e⟩ => by
    rw [card_maximalIndepFinset_of_iso (hcompl.symm ▸ compl_iso e), hind_ext]⟩
  obtain ⟨e⟩ := card_maximalIndepFinset_eq_three_mul_iso (k' + 1) Gᶜ hn hcard
  have e' := compl_iso (hcompl ▸ e)
  rw [compl_compl, compl_compl] at e'
  exact ⟨e'⟩

/-- Sharp non-uniqueness at `n = 4`: both `moonMoserExtremalGraph 4` (`E_4`) and
`SimpleGraph.turanGraph 4 2` (`C_4 = K_{2, 2}`) have `4 = moonMoserBound 4` maximal cliques and
are non-isomorphic. -/
theorem exists_noniso_moonMoser_four :
    (maximalCliquesFinset (moonMoserExtremalGraph 4)).card = moonMoserBound 4 ∧
    (maximalCliquesFinset (SimpleGraph.turanGraph 4 2)).card = moonMoserBound 4 ∧
    IsEmpty (moonMoserExtremalGraph 4 ≃g SimpleGraph.turanGraph 4 2) := by
  refine ⟨(card_maximalCliquesFinset_extremal 4).1, ?_, ⟨fun e => ?_⟩⟩
  · rw [card_maximalCliquesFinset_of_part (fun u : Fin 4 => u.val % 2) _ (fun _ _ => Iff.rfl)]
    decide
  · have hadj : (moonMoserExtremalGraph 4).Adj (e.symm 0) (e.symm 1) :=
      (e.map_adj_iff.mp (by simpa using (by decide : (SimpleGraph.turanGraph 4 2).Adj 0 1)))
    have hpart : ∀ u : Fin 4, moonMoserPart 4 u = 0 := by decide
    exact hadj (by rw [hpart, hpart])

end Cslib.SimpleGraph.ErdosStoneMoonMoser
