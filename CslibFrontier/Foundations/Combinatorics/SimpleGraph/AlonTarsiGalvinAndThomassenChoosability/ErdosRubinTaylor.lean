/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.AlonTarsi
public import Mathlib.Data.Nat.Choose.Basic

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
    ∃ c : Fin k ⊕ Fin r → ℕ, IsProperListColoring (completeBipartiteGraph (Fin k) (Fin r)) L c :=
  ⟨Sum.elim cL fun j => (hR j).choose,
    fun | .inl i => hcL i | .inr j => (Finset.mem_sdiff.1 (hR j).choose_spec).1, fun
      | .inl i, .inr j, _, h =>
          (Finset.mem_sdiff.1 (hR j).choose_spec).2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h⟩)
      | .inr j, .inl i, _, h =>
          (Finset.mem_sdiff.1 (hR j).choose_spec).2
            (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h.symm⟩)
      | .inl _, .inl _, h, _ | .inr _, .inr _, h, _ => by simp [completeBipartiteGraph] at h⟩

private lemma bipCompleteGraph_not_isChoosable_of_pow_le {k r : ℕ} (hr : k ^ k ≤ r) :
    ¬ IsChoosable (completeBipartiteGraph (Fin k) (Fin r)) k := by
  intro hch
  let e : Fin (k ^ k) ≃ (Fin k → Fin k) := (Fintype.equivFinOfCardEq (by simp)).symm
  let code (i t : Fin k) : ℕ := (finProdFinEquiv (i, t)).val
  have hinj {i₁ t₁ i₂ t₂} (h : code i₁ t₁ = code i₂ t₂) : i₁ = i₂ ∧ t₁ = t₂ :=
    Prod.ext_iff.1 (finProdFinEquiv.injective (Fin.ext h))
  let L : Fin k ⊕ Fin r → Finset ℕ
    | .inl i => Finset.univ.image (code i)
    | .inr j => if hj : j.val < k ^ k then
        Finset.univ.image fun i => code i (e ⟨j.val, hj⟩ i) else Finset.range k
  obtain ⟨c, hcmem, hcadj⟩ := hch L fun
    | .inl i => by
        simpa [L] using
          (Finset.card_image_of_injective Finset.univ fun _ _ h => (hinj h).2).ge
    | .inr j => if hj : j.val < k ^ k then by
        simpa [L, hj] using
          (Finset.card_image_of_injective Finset.univ fun _ _ h => (hinj h).1).ge
      else by simp [L, hj]
  have hf (i : Fin k) : ∃ t, code i t = c (.inl i) := by simpa [L] using hcmem (.inl i)
  let j₀ : Fin r := ⟨(e.symm fun i => (hf i).choose).val, (e.symm _).isLt.trans_le hr⟩
  obtain ⟨i, hi⟩ : ∃ i, code i (hf i).choose = c (.inr j₀) := by
    simpa [L, j₀, (e.symm fun i => (hf i).choose).isLt] using hcmem (.inr j₀)
  exact hcadj (.inl i) (.inr j₀) (by simp [completeBipartiteGraph])
    ((hf i).choose_spec.symm.trans hi)

private lemma bipCompleteGraph_listColoring_of_shared {k r : ℕ}
    {L : Fin k ⊕ Fin r → Finset ℕ} (hL : ∀ x, k ≤ (L x).card)
    {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) {a : ℕ} (ha : a ∈ L (Sum.inl i₁) ∩ L (Sum.inl i₂)) :
    ∃ c : Fin k ⊕ Fin r → ℕ, IsProperListColoring (completeBipartiteGraph (Fin k) (Fin r)) L c :=
  have hneL (i : Fin k) : (L (.inl i)).Nonempty :=
    Finset.card_pos.1 ((Nat.zero_lt_of_lt i₁.isLt).trans_le (hL (.inl i)))
  let cL (i : Fin k) : ℕ := if i = i₁ ∨ i = i₂ then a else (hneL i).choose
  have hU : (Finset.univ.image cL).card < k :=
    (Finset.card_le_card <| Finset.image_subset_iff.2 fun i _ => if hi2 : i = i₂ then
      Finset.mem_image.2 ⟨i₁, Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, by simp [cL, hi2]⟩
    else Finset.mem_image_of_mem cL (Finset.mem_erase.2 ⟨hi2, Finset.mem_univ _⟩)).trans_lt
      (Finset.card_image_le.trans_lt
        (by simpa using Finset.card_erase_lt_of_mem (Finset.mem_univ i₂)))
  completeBipartiteGraph_listColoring_of_left L cL
    (fun i => if hi : i = i₁ ∨ i = i₂ then by
      rcases hi with rfl | rfl <;> simp [cL, Finset.mem_inter.1 ha]
    else by simp [cL, hi, (hneL i).choose_spec])
    fun j => Finset.sdiff_nonempty.2 fun h =>
      (hL (.inr j)).not_gt ((Finset.card_le_card h).trans_lt hU)

private lemma bipCompleteGraph_listColoring_of_disjoint {k r : ℕ} (hr : r < k ^ k)
    {L : Fin k ⊕ Fin r → Finset ℕ} (hL : ∀ x, k ≤ (L x).card)
    (hdisj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → L (Sum.inl i₁) ∩ L (Sum.inl i₂) = ∅) :
    ∃ c : Fin k ⊕ Fin r → ℕ, IsProperListColoring (completeBipartiteGraph (Fin k) (Fin r)) L c := by
  have hsub_k (i : Fin k) := Finset.exists_subset_card_eq (hL (.inl i))
  let L₀ (i : Fin k) : Finset ℕ := (hsub_k i).choose
  let T : Finset (Fin k → ℕ) := Fintype.piFinset L₀
  let bad (j : Fin r) : Finset (Fin k → ℕ) := T.filter fun f => L (.inr j) ⊆ Finset.univ.image f
  have hbad_le (j : Fin r) : (bad j).card ≤ 1 :=
    Finset.card_le_one.2 fun f₁ hf₁ f₂ hf₂ => funext fun i => by
    have heq {f} (hf : f ∈ bad j) : L (.inr j) = Finset.univ.image f :=
      Finset.eq_of_subset_of_card_le (Finset.mem_filter.1 hf).2
        (Finset.card_image_le.trans (by simpa using hL (.inr j)))
    obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 <|
      heq hf₂ ▸ (heq hf₁).symm ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ i)
    exact hi'.symm.trans <| congrArg f₂ <| by_contra fun hne => Finset.disjoint_left.1
      ((Finset.disjoint_iff_inter_eq_empty.2 (hdisj _ _ hne)).mono
        (hsub_k _).choose_spec.1 (hsub_k _).choose_spec.1)
      (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hf₂).1 i')
      (hi'.symm ▸ Fintype.mem_piFinset.1 (Finset.mem_filter.1 hf₁).1 i)
  obtain ⟨f, hf⟩ : (T \ Finset.univ.biUnion bad).Nonempty := Finset.sdiff_nonempty.2 fun h =>
    ((Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hbad_le j)).trans_lt
      (by simpa [T, L₀, fun i => (hsub_k i).choose_spec.2] using hr)).not_ge (Finset.card_le_card h)
  exact completeBipartiteGraph_listColoring_of_left L f
    (fun i => (hsub_k i).choose_spec.1 (Fintype.mem_piFinset.1 (Finset.mem_sdiff.1 hf).1 i))
    fun j => Finset.sdiff_nonempty.2 fun hsub => (Finset.mem_sdiff.1 hf).2
      (Finset.mem_biUnion.2
        ⟨j, Finset.mem_univ j, Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hf).1, hsub⟩⟩)

/-- Unit-exact asymmetric `K_{k, r}` choosability threshold (`[ErdosRubinTaylor1979]`): `K_{k, r}`
is `2`-colorable, and `k`-choosable iff `r < k ^ k`. -/
theorem bipCompleteGraph_isChoosable_iff_lt_pow (k r : ℕ) :
    (completeBipartiteGraph (Fin k) (Fin r)).Colorable 2 ∧
      (IsChoosable (completeBipartiteGraph (Fin k) (Fin r)) k ↔ r < k ^ k) :=
  ⟨SimpleGraph.IsBipartite.completeBipartiteGraph _ _,
    fun hch => by_contra fun hge =>
      bipCompleteGraph_not_isChoosable_of_pow_le (Nat.le_of_not_lt hge) hch,
    fun hr L hL =>
      (Classical.em (∃ i₁ i₂ : Fin k, i₁ ≠ i₂ ∧ (L (.inl i₁) ∩ L (.inl i₂)).Nonempty)).elim
      (fun ⟨_, _, hne, _, ha⟩ => bipCompleteGraph_listColoring_of_shared hL hne ha)
      (fun h => bipCompleteGraph_listColoring_of_disjoint hr hL
        (by simpa [Finset.not_nonempty_iff_eq_empty] using h))⟩

/-- Erdős–Rubin–Taylor symmetric bipartite separation (`[ErdosRubinTaylor1979]`): for
`m = (2 * k + 1).choose (k + 1)`, `K_{m, m}` is `2`-colorable yet not `(k + 1)`-choosable. -/
theorem erdos_rubin_taylor_choose_not_isChoosable (k : ℕ) :
    let m := (2 * k + 1).choose (k + 1)
    (completeBipartiteGraph (Fin m) (Fin m)).Colorable 2 ∧
      ¬ IsChoosable (completeBipartiteGraph (Fin m) (Fin m)) (k + 1) := by
  intro m
  refine ⟨SimpleGraph.IsBipartite.completeBipartiteGraph _ _, fun hch => ?_⟩
  let e : Fin m ≃ (Finset.range (2 * k + 1)).powersetCard (k + 1) :=
    (Fintype.equivFinOfCardEq (by simp [m])).symm
  obtain ⟨c, hcmem, hcadj⟩ :=
    hch (Sum.elim (fun i => (e i).val) fun j => (e j).val) fun x => by
      cases x <;> exact (Finset.mem_powersetCard.1 (e _).property).2.ge
  let U := Finset.univ.image fun i : Fin m => c (.inl i)
  have hU : U ⊆ Finset.range (2 * k + 1) := Finset.image_subset_iff.2 fun i _ =>
    (Finset.mem_powersetCard.1 (e i).property).1 (hcmem (.inl i))
  by_cases hUk : k + 1 ≤ U.card
  · obtain ⟨S, hSU, hSc⟩ := Finset.exists_subset_card_eq hUk
    let j := e.symm ⟨S, Finset.mem_powersetCard.2 ⟨hSU.trans hU, hSc⟩⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hSU (by simpa [j] using hcmem (.inr j)))
    exact hcadj (.inl i) (.inr j) (by simp [completeBipartiteGraph]) hi
  · obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (n := k + 1)
      (s := Finset.range (2 * k + 1) \ U)
      (by simp only [Finset.card_sdiff_of_subset hU, Finset.card_range]; omega)
    let i := e.symm ⟨S, Finset.mem_powersetCard.2 ⟨hS.trans Finset.sdiff_subset, hSc⟩⟩
    exact (Finset.mem_sdiff.1 (hS (by simpa [i] using hcmem (.inl i)))).2
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private theorem completeBipartiteGraph_two_isChoosable_three (r : ℕ) :
    IsChoosable (completeBipartiteGraph (Fin 2) (Fin r)) 3 := fun L hL =>
  completeBipartiteGraph_listColoring_of_left L
    (fun i => (Finset.card_pos.1 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (hL (.inl i)))).choose)
    (fun i =>
      (Finset.card_pos.1 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (hL (.inl i)))).choose_spec)
    fun j => Finset.sdiff_nonempty.2 fun h =>
      (hL (.inr j)).not_gt
        ((Finset.card_le_card h).trans_lt (Finset.card_image_le.trans_lt (by simp)))

/-- Exact choosability `ch(K_{2, r}) = 3` (`4 ≤ r`) and `ch(K_{3, 3}) = 3`
(`[ErdosRubinTaylor1979]`). -/
theorem bipCompleteGraph_two_four_and_three_three_exact :
    (∀ r : ℕ, 4 ≤ r → IsChoosable (completeBipartiteGraph (Fin 2) (Fin r)) 3 ∧
      ¬ IsChoosable (completeBipartiteGraph (Fin 2) (Fin r)) 2) ∧
    (IsChoosable (completeBipartiteGraph (Fin 3) (Fin 3)) 3 ∧
      ¬ IsChoosable (completeBipartiteGraph (Fin 3) (Fin 3)) 2) :=
  ⟨fun r hr => ⟨completeBipartiteGraph_two_isChoosable_three r,
      fun h2 => hr.not_gt ((bipCompleteGraph_isChoosable_iff_lt_pow 2 r).2.1 h2)⟩,
    (bipCompleteGraph_isChoosable_iff_lt_pow 3 3).2.2 (by decide),
    (erdos_rubin_taylor_choose_not_isChoosable 1).2⟩

end Cslib.Combinatorics.Choosability
