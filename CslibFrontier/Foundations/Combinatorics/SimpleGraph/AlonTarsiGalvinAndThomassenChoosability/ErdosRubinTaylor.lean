/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.AlonTarsi
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Erdős–Rubin–Taylor Bipartite Choosability Separations

Purely combinatorial formalization (zero `Real` dependency) of the Erdős–Rubin–Taylor
`[ErdosRubinTaylor1979]` bipartite list-coloring separations contrasting `χ = 2` with arbitrary
choosability `ch > k`.

## Main results

* `Cslib.Combinatorics.Choosability.bipCompleteGraph_isChoosable_iff_lt_pow`: exact asymmetric
  threshold `IsChoosable (completeBipartiteGraph (Fin k) (Fin r)) k ↔ r < k ^ k`.
* `Cslib.Combinatorics.Choosability.erdos_rubin_taylor_choose_not_isChoosable`: symmetric
  `(2 * k + 1).choose (k + 1)` non-choosability theorem.
* `Cslib.Combinatorics.Choosability.bipCompleteGraph_two_four_and_three_three_exact`: exact
  `ch(K_{2, r}) = 3` (`4 ≤ r`) and `ch(K_{3, 3}) = 3`.

## References

* [ErdosRubinTaylor1979]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Choosability

private lemma completeBipartiteGraph_listColoring_of_left {k r : ℕ}
    (L : Fin k ⊕ Fin r → Finset ℕ) (cL : Fin k → ℕ)
    (hcL : ∀ i : Fin k, cL i ∈ L (Sum.inl i))
    (hR : ∀ j : Fin r, (L (Sum.inr j) \ Finset.univ.image cL).Nonempty) :
    ∃ c : Fin k ⊕ Fin r → ℕ, IsProperListColoring (completeBipartiteGraph (Fin k) (Fin r)) L c := by
  refine ⟨Sum.elim cL (fun j => (hR j).choose),
    fun | Sum.inl i => hcL i | Sum.inr j => (Finset.mem_sdiff.1 (hR j).choose_spec).left,
    fun x y hxy hEq => ?_⟩
  cases x <;> cases y <;> simp [completeBipartiteGraph] at hxy
  · simp only [Sum.elim_inl, Sum.elim_inr] at hEq
    exact (Finset.mem_sdiff.1 (hR _).choose_spec).right
      (hEq ▸ Finset.mem_image_of_mem cL (Finset.mem_univ _))
  · simp only [Sum.elim_inl, Sum.elim_inr] at hEq
    exact (Finset.mem_sdiff.1 (hR _).choose_spec).right
      (hEq.symm ▸ Finset.mem_image_of_mem cL (Finset.mem_univ _))

private lemma bipCompleteGraph_not_isChoosable_of_pow_le {k r : ℕ} (hr : k ^ k ≤ r) :
    ¬ IsChoosable (completeBipartiteGraph (Fin k) (Fin r)) k := by
  intro hch
  let e : Fin (k ^ k) ≃ (Fin k → Fin k) := (Fintype.equivFinOfCardEq (by simp)).symm
  let code (i t : Fin k) : ℕ := (finProdFinEquiv (i, t)).val
  have hcode_inj : Function.Injective (fun p : Fin k × Fin k => (finProdFinEquiv p).val) :=
    Fin.val_injective.comp finProdFinEquiv.injective
  let L : Fin k ⊕ Fin r → Finset ℕ := fun
    | Sum.inl i => Finset.univ.image fun t : Fin k => code i t
    | Sum.inr j =>
        if hj : j.val < k ^ k then
          Finset.univ.image fun i : Fin k => code i (e ⟨j.val, hj⟩ i)
        else Finset.range k
  have hL : ∀ x : Fin k ⊕ Fin r, k ≤ (L x).card := fun
    | Sum.inl i => by
      dsimp only [L]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.ext_iff.1 (hcode_inj h)).right),
        Finset.card_univ, Fintype.card_fin]
    | Sum.inr j => by
      dsimp only [L]
      split_ifs with hj
      · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.ext_iff.1 (hcode_inj h)).left),
          Finset.card_univ, Fintype.card_fin]
      · rw [Finset.card_range]
  obtain ⟨c, hcmem, hcadj⟩ := hch L hL
  have hex_f : ∀ i : Fin k, ∃ t : Fin k, code i t = c (Sum.inl i) := fun i => by
    obtain ⟨t, -, hEq⟩ := Finset.mem_image.1 (hcmem (Sum.inl i))
    exact ⟨t, hEq⟩
  let f : Fin k → Fin k := fun i => (hex_f i).choose
  let j₀ : Fin r := ⟨(e.symm f).val, (e.symm f).isLt.trans_le hr⟩
  have hmem_j₀ := hcmem (Sum.inr j₀)
  simp only [L, j₀, (e.symm f).isLt, ↓reduceDIte, Finset.mem_image, Finset.mem_univ,
    true_and] at hmem_j₀
  obtain ⟨i, hiEq⟩ := hmem_j₀
  have he_eq : e ⟨(e.symm f).val, (e.symm f).isLt⟩ = f := e.apply_symm_apply f
  rw [he_eq] at hiEq
  exact hcadj (Sum.inl i) (Sum.inr j₀) (by simp [completeBipartiteGraph])
    (((hex_f i).choose_spec).symm.trans hiEq)

private lemma bipCompleteGraph_listColoring_of_shared {k r : ℕ}
    {L : Fin k ⊕ Fin r → Finset ℕ} (hL : ∀ x, k ≤ (L x).card)
    {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) {a : ℕ} (ha : a ∈ L (Sum.inl i₁) ∩ L (Sum.inl i₂)) :
    ∃ c : Fin k ⊕ Fin r → ℕ, IsProperListColoring (completeBipartiteGraph (Fin k) (Fin r)) L c := by
  have hneL : ∀ i : Fin k, (L (Sum.inl i)).Nonempty := fun i =>
    Finset.card_pos.1 ((Nat.zero_lt_of_lt i₁.isLt).trans_le (hL (Sum.inl i)))
  let cL : Fin k → ℕ := fun i => if i = i₁ ∨ i = i₂ then a else (hneL i).choose
  have hcL_mem : ∀ i : Fin k, cL i ∈ L (Sum.inl i) := fun i => by
    dsimp only [cL]
    split_ifs with hi
    · exact hi.elim (· ▸ (Finset.mem_inter.1 ha).left) (· ▸ (Finset.mem_inter.1 ha).right)
    · exact (hneL i).choose_spec
  have hU_le : (Finset.univ.image cL).card ≤ k - 1 := by
    have hsub : Finset.univ.image cL ⊆ (Finset.univ.erase i₂).image cL := fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      by_cases hi2 : i = i₂
      · exact Finset.mem_image.2
          ⟨i₁, Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, by simp [cL, hi2]⟩
      · exact Finset.mem_image.2 ⟨i, Finset.mem_erase.2 ⟨hi2, Finset.mem_univ _⟩, rfl⟩
    finset_card [Finset.univ.image cL, (Finset.univ.erase i₂).image cL, {i₂}]
  exact completeBipartiteGraph_listColoring_of_left L cL hcL_mem fun j => by
    finset_card [L (Sum.inr j), Finset.univ.image cL, hL (Sum.inr j)]

private lemma bipCompleteGraph_listColoring_of_disjoint {k r : ℕ} (hr : r < k ^ k)
    {L : Fin k ⊕ Fin r → Finset ℕ} (hL : ∀ x, k ≤ (L x).card)
    (hdisj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → L (Sum.inl i₁) ∩ L (Sum.inl i₂) = ∅) :
    ∃ c : Fin k ⊕ Fin r → ℕ, IsProperListColoring (completeBipartiteGraph (Fin k) (Fin r)) L c := by
  have hsub_k (i : Fin k) := Finset.exists_subset_card_eq (hL (Sum.inl i))
  let L₀ : Fin k → Finset ℕ := fun i => (hsub_k i).choose
  have hL₀_sub (i : Fin k) : L₀ i ⊆ L (Sum.inl i) := (hsub_k i).choose_spec.left
  have hL₀_disj {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) : Disjoint (L₀ i₁) (L₀ i₂) :=
    (Finset.disjoint_iff_inter_eq_empty.2 (hdisj i₁ i₂ hne)).mono (hL₀_sub i₁) (hL₀_sub i₂)
  let T : Finset (Fin k → ℕ) := Fintype.piFinset L₀
  have hT_card : T.card = k ^ k := by
    rw [Fintype.card_piFinset]
    simp [L₀, fun i => (hsub_k i).choose_spec.right]
  let bad (j : Fin r) : Finset (Fin k → ℕ) := T.filter fun f => L (Sum.inr j) ⊆ Finset.univ.image f
  have hbad_le (j : Fin r) : (bad j).card ≤ 1 := Finset.card_le_one.2 fun f₁ hf₁ f₂ hf₂ => by
    have heq (f) (hf : f ∈ bad j) : L (Sum.inr j) = Finset.univ.image f :=
      Finset.eq_of_subset_of_card_le (Finset.mem_filter.1 hf).right
        (Finset.card_image_le.trans (by simpa using hL (Sum.inr j)))
    funext i
    have hmem : f₁ i ∈ Finset.univ.image f₂ :=
      (heq f₂ hf₂) ▸ (heq f₁ hf₁).symm ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ i)
    obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 hmem
    have hi_eq : i' = i := by_contra fun hne =>
      Finset.disjoint_left.1 (hL₀_disj hne)
        (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hf₂).left i')
        (hi'.symm ▸ Fintype.mem_piFinset.1 (Finset.mem_filter.1 hf₁).left i)
    exact hi'.symm.trans (congrArg f₂ hi_eq)
  have hunion_lt : (Finset.univ.biUnion bad).card < T.card :=
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hbad_le j)).trans_lt <| by
      simpa [hT_card] using hr
  obtain ⟨f, hf⟩ := Finset.card_pos.1 (show 0 < (T \ Finset.univ.biUnion bad).card by finset_card)
  have hfT : f ∈ T := (Finset.mem_sdiff.1 hf).left
  exact completeBipartiteGraph_listColoring_of_left L f
    (fun i => hL₀_sub i (Fintype.mem_piFinset.1 hfT i)) fun j =>
    Finset.sdiff_nonempty.2 fun hsub => (Finset.mem_sdiff.1 hf).right
      (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_filter.2 ⟨hfT, hsub⟩⟩)

/-- Unit-exact asymmetric `K_{k, r}` choosability threshold (`[ErdosRubinTaylor1979]`): `K_{k, r}`
is `2`-colorable, and `k`-choosable iff `r < k ^ k`. -/
theorem bipCompleteGraph_isChoosable_iff_lt_pow (k r : ℕ) :
    (completeBipartiteGraph (Fin k) (Fin r)).Colorable 2 ∧
      (IsChoosable (completeBipartiteGraph (Fin k) (Fin r)) k ↔ r < k ^ k) := by
  refine ⟨SimpleGraph.IsBipartite.completeBipartiteGraph (Fin k) (Fin r),
    fun hch => by_contra fun hge =>
      bipCompleteGraph_not_isChoosable_of_pow_le (Nat.le_of_not_lt hge) hch,
    fun hr L hL => ?_⟩
  by_cases hshare : ∃ i₁ i₂ : Fin k, i₁ ≠ i₂ ∧ (L (Sum.inl i₁) ∩ L (Sum.inl i₂)).Nonempty
  · obtain ⟨_, _, hne, _, ha⟩ := hshare
    exact bipCompleteGraph_listColoring_of_shared hL hne ha
  · push Not at hshare
    exact bipCompleteGraph_listColoring_of_disjoint hr hL hshare

/-- Erdős–Rubin–Taylor symmetric bipartite separation (`[ErdosRubinTaylor1979]`): for
`m = (2 * k + 1).choose (k + 1)`, `K_{m, m}` is `2`-colorable yet not `(k + 1)`-choosable. -/
theorem erdos_rubin_taylor_choose_not_isChoosable (k : ℕ) :
    let m := (2 * k + 1).choose (k + 1)
    (completeBipartiteGraph (Fin m) (Fin m)).Colorable 2 ∧
      ¬ IsChoosable (completeBipartiteGraph (Fin m) (Fin m)) (k + 1) := by
  intro m
  refine ⟨SimpleGraph.IsBipartite.completeBipartiteGraph (Fin m) (Fin m), fun hch => ?_⟩
  let 𝒮 : Finset (Finset ℕ) := (Finset.range (2 * k + 1)).powersetCard (k + 1)
  let e : Fin m ≃ 𝒮 := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_range])).symm
  let L : Fin m ⊕ Fin m → Finset ℕ := Sum.elim (fun i => (e i).val) (fun j => (e j).val)
  obtain ⟨c, hcmem, hcadj⟩ := hch L fun
    | Sum.inl i => (Finset.mem_powersetCard.1 (e i).property).right.ge
    | Sum.inr j => (Finset.mem_powersetCard.1 (e j).property).right.ge
  let U : Finset ℕ := Finset.univ.image fun i : Fin m => c (Sum.inl i)
  have hU_sub : U ⊆ Finset.range (2 * k + 1) := fun _ ha => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact (Finset.mem_powersetCard.1 (e i).property).left (hcmem (Sum.inl i))
  by_cases hUk : k + 1 ≤ U.card
  · obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq hUk
    let j : Fin m := e.symm ⟨S, Finset.mem_powersetCard.2 ⟨hSU.trans hU_sub, hScard⟩⟩
    obtain ⟨i, -, hiEq⟩ := Finset.mem_image.1 (hSU (by simpa [L, j] using hcmem (Sum.inr j)))
    exact hcadj (Sum.inl i) (Sum.inr j) (by simp [completeBipartiteGraph]) hiEq
  · have hcompl : k + 1 ≤ (Finset.range (2 * k + 1) \ U).card := by
      rw [Finset.card_sdiff_of_subset hU_sub, Finset.card_range]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcompl
    let i : Fin m := e.symm ⟨S, Finset.mem_powersetCard.2 ⟨hSsub.trans Finset.sdiff_subset, hScard⟩⟩
    exact (Finset.mem_sdiff.1 (hSsub (by simpa [L, i] using hcmem (Sum.inl i)))).right
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private theorem completeBipartiteGraph_two_isChoosable_three (r : ℕ) :
    IsChoosable (completeBipartiteGraph (Fin 2) (Fin r)) 3 := by
  classical
  refine isChoosable_of_degenerate (completeBipartiteGraph (Fin 2) (Fin r))
    (Sum.elim Fin.val fun j => 2 + j.val) ?_ (d := 2) fun
    | Sum.inl i => by
      have hemp : (Finset.univ.filter fun u : Fin 2 ⊕ Fin r =>
          (completeBipartiteGraph (Fin 2) (Fin r)).Adj (Sum.inl i) u ∧
            Sum.elim Fin.val (fun j : Fin r => 2 + j.val) u <
              Sum.elim Fin.val (fun j : Fin r => 2 + j.val) (Sum.inl i)) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun
          | Sum.inl _, _ => by simp [completeBipartiteGraph]
          | Sum.inr _, _ => by
            simp only [Sum.elim_inl, Sum.elim_inr, not_and]
            intro _
            omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le 2
    | Sum.inr j => by
      have hsub : (Finset.univ.filter fun u : Fin 2 ⊕ Fin r =>
          (completeBipartiteGraph (Fin 2) (Fin r)).Adj (Sum.inr j) u ∧
            Sum.elim Fin.val (fun j' => 2 + j'.val) u < 2 + j.val) ⊆
          Finset.univ.image Sum.inl := fun u hu => by
        rcases u with i | j'
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        · exact False.elim (by
            simpa [completeBipartiteGraph] using (Finset.mem_filter.1 hu).right.left)
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  rintro (i | j) (i' | j') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

/-- Exact choosability `ch(K_{2, r}) = 3` (`4 ≤ r`) and `ch(K_{3, 3}) = 3`
(`[ErdosRubinTaylor1979]`). -/
theorem bipCompleteGraph_two_four_and_three_three_exact :
    (∀ r : ℕ, 4 ≤ r → IsChoosable (completeBipartiteGraph (Fin 2) (Fin r)) 3 ∧
      ¬ IsChoosable (completeBipartiteGraph (Fin 2) (Fin r)) 2) ∧
    (IsChoosable (completeBipartiteGraph (Fin 3) (Fin 3)) 3 ∧
      ¬ IsChoosable (completeBipartiteGraph (Fin 3) (Fin 3)) 2) := by
  refine ⟨fun r hr => ⟨completeBipartiteGraph_two_isChoosable_three r, fun h2 => by
      have := (bipCompleteGraph_isChoosable_iff_lt_pow 2 r).right.1 h2
      omega⟩,
    (bipCompleteGraph_isChoosable_iff_lt_pow 3 3).right.2 (by decide), ?_⟩
  exact (erdos_rubin_taylor_choose_not_isChoosable 1).right

end Cslib.Combinatorics.Choosability
