/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Erdős Degree Majorization with Equality Rigidity

Strictly zero-`Real`, zero-`Complex` formalization of P. Erdős's (1970) vertexwise
degree-majorization theorem: every `K_{r+1}`-free finite graph (`1 ≤ r`) is vertexwise
degree-majorized by a complete `r`-partite graph `(⊤ : SimpleGraph (Fin r)).comap c` on the same
vertex set, with vertexwise degree equality forcing graph equality.

## Main results

* `erdos_degree_majorization`: Erdős's (1970) degree-majorization and rigidity theorem.

## References

* P. Erdős, *On the graph theorem of Turán*, Mat. Lapok 21, 1970.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.SimpleGraph.ErdosStoneMoonMoser

open scoped _root_.SimpleGraph

universe u

private theorem degree_split_induce {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) (a : {x : V // x ∈ A})
    [DecidableRel (H.induce (A : Set V)).Adj] :
    H.degree a.val =
      (H.neighborFinset a.val ∩ (Finset.univ \ A)).card + (H.induce (A : Set V)).degree a := by
  have hdisj : Disjoint (H.neighborFinset a.val ∩ (Finset.univ \ A)) (H.neighborFinset a.val ∩ A) :=
    Finset.disjoint_left.mpr fun w hwB hwA =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hwB).2).2 (Finset.mem_inter.mp hwA).2
  have hunion : H.neighborFinset a.val =
      (H.neighborFinset a.val ∩ (Finset.univ \ A)) ∪ (H.neighborFinset a.val ∩ A) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hcard : (H.neighborFinset a.val ∩ A).card = (H.induce (A : Set V)).degree a := by
    have hmap := congrArg Finset.card (H.map_neighborFinset_induce (s := (A : Set V)) a)
    have hto : ∀ {_ : Fintype ↑(A : Set V)}, (A : Set V).toFinset = A :=
      Finset.ext fun _ => Set.mem_toFinset
    rw [Finset.card_map, hto, SimpleGraph.card_neighborFinset_eq_degree] at hmap
    exact hmap.symm.trans (congrArg (@SimpleGraph.degree _ (H.induce (A : Set V)) a)
      (Subsingleton.elim _ _))
  conv_lhs => rw [SimpleGraph.degree, hunion, Finset.card_union_of_disjoint hdisj, hcard]

private theorem cliqueFree_induce_neighborFinset {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (v₀ : V) (hcf : G.CliqueFree (r + 1)) :
    (G.induce (G.neighborFinset v₀ : Set V)).CliqueFree r := by
  classical
  intro s ⟨hs_cl, hs_card⟩
  have hv0_not : v₀ ∉ s.map (Function.Embedding.subtype _) := fun hmem => by
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hmem
    have hadj : G.Adj v₀ a.val := (G.mem_neighborFinset v₀ a.val).mp a.property
    change a.val = v₀ at ha
    rw [ha] at hadj
    exact G.loopless.irrefl v₀ hadj
  refine hcf (insert v₀ (s.map (Function.Embedding.subtype _))) ⟨?_, by
    rw [Finset.card_insert_of_notMem hv0_not, Finset.card_map, hs_card]⟩
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_map,
    Function.Embedding.coe_subtype] at hx hy
  rcases hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | ⟨b, hb, rfl⟩
  · exact (hxy rfl).elim
  · exact (G.mem_neighborFinset _ _).mp b.property
  · exact ((G.mem_neighborFinset _ _).mp a.property).symm
  · exact hs_cl ha hb (fun h => hxy (congrArg Subtype.val h))

private theorem erdos_degree_majorization_aux : ∀ (r' : ℕ) {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree (r' + 2) →
    ∃ c : V → Fin (r' + 1),
      (∀ v : V, G.degree v ≤ ((⊤ : SimpleGraph (Fin (r' + 1))).comap c).degree v) ∧
      ((∀ v : V, G.degree v = ((⊤ : SimpleGraph (Fin (r' + 1))).comap c).degree v) →
        G = (⊤ : SimpleGraph (Fin (r' + 1))).comap c)
  | 0, V, _, G, _, hcf => by
    have hbot : G = ⊥ := SimpleGraph.cliqueFree_two.mp hcf
    refine ⟨fun _ => 0, fun v => hbot ▸ by simp, fun _ => ?_⟩
    ext u v
    simp [hbot]
  | r' + 1, V, _, G, _, hcf => by
    let _ : DecidableEq V := Classical.decEq V
    by_cases hne : Nonempty V
    · obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset V)
        (fun v => G.degree v) Finset.univ_nonempty
      let A : Finset V := G.neighborFinset v₀
      let B : Finset V := Finset.univ \ A
      let _ : DecidableRel (G.induce (A : Set V)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
      obtain ⟨cA, hcA_le, hcA_eq⟩ := erdos_degree_majorization_aux r' (G.induce (A : Set V))
        (cliqueFree_induce_neighborFinset G v₀ hcf)
      let c : V → Fin (r' + 2) := fun v =>
        if h : v ∈ A then (cA ⟨v, h⟩).castSucc else Fin.last (r' + 1)
      let M : SimpleGraph V := (⊤ : SimpleGraph (Fin (r' + 2))).comap c
      let MA : SimpleGraph {x : V // x ∈ (A : Set V)} := (⊤ : SimpleGraph (Fin (r' + 1))).comap cA
      have hMinduce : M.induce (A : Set V) = MA := by
        ext a b
        change c a.val ≠ c b.val ↔ cA a ≠ cA b
        simp only [c, Finset.mem_coe.mp a.property, Finset.mem_coe.mp b.property,
          ↓reduceDIte, ne_eq, Fin.castSucc_inj]
      have hMnbB : ∀ b ∈ B, M.neighborFinset b = A := fun b hb => by
        have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
        ext w
        rw [M.mem_neighborFinset]
        change c b ≠ c w ↔ w ∈ A
        by_cases hwA : w ∈ A
        · simp only [c, hbA, hwA, ↓reduceDIte, iff_true]
          exact (Fin.castSucc_lt_last _).ne'
        · simp only [c, hbA, hwA, ↓reduceDIte, ne_eq, not_true_eq_false]
      have hdegB : ∀ b ∈ B, M.degree b = A.card := fun b hb => by
        rw [SimpleGraph.degree, hMnbB b hb]
      have hdegA_mp : ∀ (a : {x : V // x ∈ A}), M.degree a.val = B.card + MA.degree a := fun a => by
        have hinter : M.neighborFinset a.val ∩ B = B := Finset.inter_eq_right.mpr fun b hb =>
          (M.mem_neighborFinset a.val b).mpr ((M.mem_neighborFinset b a.val).mp
            ((hMnbB b hb).symm ▸ a.property)).symm
        have hdeg_eq : (M.induce (A : Set V)).degree a = MA.degree a :=
          congrArg Finset.card (Finset.ext fun w => by simp only [SimpleGraph.mem_neighborFinset,
            hMinduce])
        have h : M.degree a.val =
            (M.neighborFinset a.val ∩ B).card + (M.induce (A : Set V)).degree a :=
          degree_split_induce M A a
        rw [h, hinter, hdeg_eq]
      have hdegA_G (a : {x : V // x ∈ A}) :
          G.degree a.val = (G.neighborFinset a.val ∩ B).card + (G.induce (A : Set V)).degree a :=
        degree_split_induce G A a
      refine ⟨c, ?_, ?_⟩
      · intro v
        by_cases hvA : v ∈ A
        · rw [hdegA_G ⟨v, hvA⟩, hdegA_mp ⟨v, hvA⟩]
          exact Nat.add_le_add (Finset.card_le_card Finset.inter_subset_right) (hcA_le ⟨v, hvA⟩)
        · rw [hdegB v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩)]
          exact hv₀_max v (Finset.mem_univ v)
      · intro hdeq
        have hGA_deq : ∀ a : {x : V // x ∈ A}, (G.induce (A : Set V)).degree a = MA.degree a := by
          intro a
          have h1 := hdeq a.val
          rw [hdegA_G a, hdegA_mp a] at h1
          have h2 : (G.neighborFinset a.val ∩ B).card ≤ B.card :=
            Finset.card_le_card Finset.inter_subset_right
          have h3 : (G.induce (A : Set V)).degree a ≤ MA.degree a := hcA_le a
          omega
        have hGA_eq : G.induce (A : Set V) = MA := hcA_eq hGA_deq
        have hAB_adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := fun a ha b hb => by
          have h1 := hdeq a
          rw [hdegA_G ⟨a, ha⟩, hdegA_mp ⟨a, ha⟩, hGA_deq ⟨a, ha⟩] at h1
          have heq : G.neighborFinset a ∩ B = B :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (le_of_eq (Nat.add_right_cancel h1).symm)
          exact (G.mem_neighborFinset a b).mp (Finset.mem_inter.mp (heq.symm ▸ hb)).1
        have hB_nb : ∀ b ∈ B, G.neighborFinset b = A := fun b hb =>
          (Finset.eq_of_subset_of_card_le
            (fun a ha => (G.mem_neighborFinset b a).mpr (hAB_adj a ha b hb).symm)
            (le_of_eq (by rw [← SimpleGraph.degree, hdeq b, hdegB b hb]))).symm
        ext u v
        by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
        · have h := congrFun (congrFun (congrArg SimpleGraph.Adj (hGA_eq.trans hMinduce.symm))
            ⟨u, huA⟩) ⟨v, hvA⟩
          exact iff_of_eq h
        · have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩
          exact iff_of_true (hAB_adj u huA v hvB)
            (((M.mem_neighborFinset v u).mp (hMnbB v hvB ▸ huA)).symm)
        · have huB : u ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩
          exact iff_of_true (hAB_adj v hvA u huB).symm
            ((M.mem_neighborFinset u v).mp (hMnbB u huB ▸ hvA))
        · have huB : u ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩
          exact iff_of_false
            (fun hadj => hvA (hB_nb u huB ▸ (G.mem_neighborFinset u v).mpr hadj))
            (fun hadj => hvA (hMnbB u huB ▸ (M.mem_neighborFinset u v).mpr hadj))
    · rw [not_nonempty_iff] at hne
      exact ⟨fun v => hne.elim v, fun v => hne.elim v,
        fun _ => SimpleGraph.ext (funext fun u => hne.elim u)⟩

/-- P. Erdős's (1970) degree-majorization lemma with degree-equality rigidity: every `K_{r+1}`-free
graph (`1 ≤ r`) is vertexwise degree-majorized by a complete `r`-partite graph
`(⊤ : SimpleGraph (Fin r)).comap c` on the same vertex set, and vertexwise degree equality forces
`G = (⊤ : SimpleGraph (Fin r)).comap c`. -/
theorem erdos_degree_majorization {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) :
    ∃ c : V → Fin r,
      (∀ v : V, G.degree v ≤ ((⊤ : SimpleGraph (Fin r)).comap c).degree v) ∧
      ((∀ v : V, G.degree v = ((⊤ : SimpleGraph (Fin r)).comap c).degree v) →
        G = (⊤ : SimpleGraph (Fin r)).comap c) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact erdos_degree_majorization_aux r' G hcf

end Cslib.SimpleGraph.ErdosStoneMoonMoser
