/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Pebbling.BlackWhitePyramid.Measure
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Klawe's Limited Hiding Cardinality and Move-4 potential drop on pyramids

Proves Klawe's Limited Hiding Cardinality (`klawe_pyramid_lhc`) and Move-4 potential drop
(`klawe_pyramid_move4`) on `Π_h` ([Klawe1985]; [Nordstrom2015Survey], Section 4, Lemma 4.18) from
a single component-level greedy replacement step (`klawe_reduction_step`).

## Main results

* `Cslib.Pebbling.BlackWhitePyramid.klawe_pyramid_lhc`: Klawe's Limited Hiding Cardinality on
  `Π_h`.
* `Cslib.Pebbling.BlackWhitePyramid.klawe_pyramid_move4`: Klawe's Move-4 potential drop on `Π_h`.
-/

public section

namespace Cslib.Pebbling.BlackWhitePyramid

variable {h : ℕ}

/-- Greedy top-down replacement inside one connected component `compOf (blockedSet (U ∪ W')) v₀`. -/
private theorem greedy_component_replace {U W' B' : Finset (PyramidVertex h)}
    {v₀ : PyramidVertex h} {ℓ_K slack : ℕ} (hdisjUW : Disjoint U W')
    (hmin : ∀ u ∈ compOf (blockedSet (U ∪ W')) v₀, ℓ_K ≤ u.level)
    (hmin_att : (atLevel (compOf (blockedSet (U ∪ W')) v₀) ℓ_K).Nonempty)
    (hslack : (B' ∩ compOf (blockedSet (U ∪ W')) v₀).card +
      (W' ∩ compOf (blockedSet (U ∪ W')) v₀).card + slack ≤
      (U ∩ compOf (blockedSet (U ∪ W')) v₀).card)
    (hsl : slack ≤ 1) :
    ∃ Y : Finset (PyramidVertex h),
      Y ⊆ compOf (blockedSet (U ∪ W')) v₀ ∧
      B' ∩ compOf (blockedSet (U ∪ W')) v₀ ⊆ blockedSet Y ∧
      Y.card ≤ (B' ∩ compOf (blockedSet (U ∪ W')) v₀).card ∧
      (Y = B' ∩ compOf (blockedSet (U ∪ W')) v₀ ∨
        Y.card < (B' ∩ compOf (blockedSet (U ∪ W')) v₀).card) ∧
      klaweMeasure Y ≤ ℓ_K + 2 * (U ∩ compOf (blockedSet (U ∪ W')) v₀).card - slack := by
  set K := compOf (blockedSet (U ∪ W')) v₀
  set B_K := B' ∩ K
  set U_K := U ∩ K
  set W_K := W' ∩ K
  have hX_K_card : ((U ∪ W') ∩ K).card = U_K.card + W_K.card := by
    rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
      (hdisjUW.mono Finset.inter_subset_left Finset.inter_subset_left)]
  have hloop : ∀ n (Y : Finset (PyramidVertex h)), Y.card = n →
      Y ⊆ K → B_K ⊆ blockedSet Y → Y.card ≤ B_K.card → (Y = B_K ∨ Y.card < B_K.card) →
      ∃ Y' : Finset (PyramidVertex h), Y' ⊆ K ∧ B_K ⊆ blockedSet Y' ∧ Y'.card ≤ B_K.card ∧
        (Y' = B_K ∨ Y'.card < B_K.card) ∧ klaweMeasure Y' ≤ ℓ_K + 2 * U_K.card - slack := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Y hYn hYK hBY hYB hYshape
      by_cases hdone : klaweMeasure Y ≤ ℓ_K + 2 * U_K.card - slack
      · exact ⟨Y, hYK, hBY, hYB, hYshape, hdone⟩
      · rw [klaweMeasure_le_iff] at hdone
        push Not at hdone
        obtain ⟨y, hyY, hy_gt⟩ := hdone
        set j := y.level
        have hj_gt : ℓ_K < j := by
          have := hmin y (hYK hyY)
          have := card_geLevel_le Y j
          omega
        let Z := atLevel K j ∪ gtLevel ((U ∪ W') ∩ K) j
        let Y' := ltLevel Y j ∪ Z
        have hZ_lt : Z.card < (geLevel Y j).card := by
          have hspread : (atLevel K j).card + (j - ℓ_K) ≤ (leLevel ((U ∪ W') ∩ K) j).card :=
            compOf_blockedSet_level_spread hmin_att ⟨y, mem_atLevel.2 ⟨hYK hyY, rfl⟩⟩
          have : Z.card ≤ (atLevel K j).card + (gtLevel ((U ∪ W') ∩ K) j).card :=
            Finset.card_union_le _ _
          have := card_leLevel_add_gtLevel ((U ∪ W') ∩ K) j
          have := card_geLevel_le Y j
          omega
        have hY'lt : Y'.card < Y.card := by
          have := card_ltLevel_add_geLevel Y j
          have : Y'.card ≤ (ltLevel Y j).card + Z.card := Finset.card_union_le _ _
          omega
        have hBY' : B_K ⊆ blockedSet Y' := fun w hwB =>
          if hlt : w.level < j then
            mem_blockedSet_of_subset_lt
              (fun u hul huY => Finset.mem_union_left _ (mem_ltLevel.2 ⟨huY, hul⟩)) hlt (hBY hwB)
          else blockedSet_mono Finset.subset_union_right
            (compOf_blockedSet_ge_subset j (Finset.mem_inter.1 hwB).2 (by omega))
        exact ih Y'.card (by omega) Y' rfl (fun _ _ => by grind) hBY' (by omega) (.inr (by omega))
  exact hloop B_K.card B_K rfl Finset.inter_subset_right (subset_blockedSet _) le_rfl (.inl rfl)

/-- Component-level replacement step for `klawe_reduction_step`. -/
private theorem klawe_apply_comp {B W U W' B' : Finset (PyramidVertex h)}
    (hUW'_inter : Disjoint U W')
    (hB'_sub_UW' : B' ⊆ blockedSet (U ∪ W'))
    (hlift : ∀ S : Finset (PyramidVertex h), B' ⊆ blockedSet (S ∪ W') → B ⊆ blockedSet (S ∪ W))
    {v₀ : PyramidVertex h} (hv₀ : v₀ ∈ blockedSet (U ∪ W')) {slack : ℕ} (hsl : slack ≤ 1)
    (hslack : (B' ∩ compOf (blockedSet (U ∪ W')) v₀).card +
        (W' ∩ compOf (blockedSet (U ∪ W')) v₀).card + slack ≤
      (U ∩ compOf (blockedSet (U ∪ W')) v₀).card)
    (hprog : slack = 1 ∨
      (B' = B ∧ (U ∩ compOf (blockedSet (U ∪ W')) v₀) ≠ (B' ∩ compOf (blockedSet (U ∪ W')) v₀))) :
    ∃ U' : Finset (PyramidVertex h),
      B ⊆ blockedSet (U' ∪ W) ∧
      klaweMeasure U' ≤ klaweMeasure U ∧
      (U'.card < U.card ∨ (U'.card = U.card ∧ (U' \ B).card < (U \ B).card)) ∧
      (slack = 1 → klaweMeasurePos U < 2 * U.card → klaweMeasure U' < 2 * U.card) := by
  set K := compOf (blockedSet (U ∪ W')) v₀ with hK
  obtain ⟨w_min, hw_minK, hminK⟩ :=
    Finset.exists_min_image K PyramidVertex.level ⟨v₀, mem_compOf_self hv₀⟩
  obtain ⟨Y_K, hY_KK, hB_KY, hY_KB, hY_shape, hY_Km⟩ := greedy_component_replace hUW'_inter hminK
    ⟨w_min, mem_atLevel.2 ⟨hw_minK, rfl⟩⟩ hslack hsl
  rw [← hK] at hY_KK hB_KY hY_KB hY_shape hY_Km
  set U_K := U ∩ K
  set U' := Y_K ∪ (U \ U_K)
  have hU'hides : B ⊆ blockedSet (U' ∪ W) := hlift U' fun v hvB' => by
    by_cases hvK : v ∈ K
    · exact blockedSet_mono (Finset.subset_union_left.trans' Finset.subset_union_left)
        (hB_KY (Finset.mem_inter.2 ⟨hvB', hvK⟩))
    · have hdisjK : Disjoint K (compOf (blockedSet (U ∪ W')) v) :=
        compOf_disjoint_of_ne fun heq => hvK (by
          change v ∈ compOf (blockedSet (U ∪ W')) v₀
          rw [heq]
          exact mem_compOf_self (hB'_sub_UW' hvB'))
      have hsubK₂ : (U ∪ W') ∩ compOf (blockedSet (U ∪ W')) v ⊆ U' ∪ W' := fun x hx => by
        have hxnotK : x ∉ K := Finset.disjoint_right.1 hdisjK (Finset.mem_inter.1 hx).2
        grind
      exact blockedSet_mono hsubK₂
        (compOf_blockedSet_subset_blockedSet_inter (mem_compOf_self (hB'_sub_UW' hvB')))
  have hmeas_of {M : ℕ} (hposM : klaweMeasurePos U ≤ M) (hcardM : 2 * U.card ≤ M + slack) :
      klaweMeasure U' ≤ M :=
    klaweMeasure_replace_comp_le Finset.inter_subset_left (by omega)
      (fun x hx => hminK x (Finset.mem_inter.1 hx).2) hY_Km hposM hcardM
  have hU'card : U'.card + U_K.card = Y_K.card + U.card := by
    dsimp only [U', U_K]
    finset_card [U, K, Y_K]
  have h2U := two_mul_card_le_klaweMeasure U
  refine ⟨U', hU'hides, hmeas_of (klaweMeasurePos_le_klaweMeasure U) (by omega), ?_,
    fun hs1 hpos => ?_⟩
  · by_cases hlt : U'.card < U.card
    · exact .inl hlt
    · right
      refine ⟨by omega, ?_⟩
      have hY_eq_B : Y_K = B' ∩ K := hY_shape.resolve_right (by omega)
      have hne_K : B' = B ∧ U_K ≠ B' ∩ K := hprog.resolve_left (by omega)
      obtain ⟨x, hxUK, hxnotBK⟩ := Finset.not_subset.1 fun hsub =>
        hne_K.2 (Finset.eq_of_subset_of_card_le hsub (by omega))
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨fun _ _ => by grind, fun heq => by
          have : x ∈ U' \ B := heq ▸ (by grind : x ∈ U \ B)
          grind⟩)
  · have hle := hmeas_of (M := 2 * U.card - 1) (by omega) (by omega)
    have hUpos : 1 ≤ U_K.card := by omega
    have : 1 ≤ U.card := hUpos.trans (Finset.card_le_card Finset.inter_subset_left)
    omega

/-- One-step reduction for Klawe's LHC and Move-4. -/
private theorem klawe_reduction_step {B W U : Finset (PyramidVertex h)}
    (hides : B ⊆ blockedSet (U ∪ W)) (hcard : B.card + W.card ≤ U.card) (hne : U ≠ B) :
    ∃ U' : Finset (PyramidVertex h),
      B ⊆ blockedSet (U' ∪ W) ∧
      klaweMeasure U' ≤ klaweMeasure U ∧
      (U'.card < U.card ∨ (U'.card = U.card ∧ (U' \ B).card < (U \ B).card)) ∧
      (B.card + W.card < U.card → klaweMeasurePos U < 2 * U.card →
        klaweMeasure U' < 2 * U.card) := by
  have hUne : U.Nonempty := Finset.ne_empty_iff_nonempty.1 fun hU0 => by
    simp only [hU0, Finset.card_empty] at hcard
    exact hne (hU0.trans (Finset.card_eq_zero.1 (by omega)).symm)
  obtain ⟨u_min, _, hminU⟩ := Finset.exists_min_image U PyramidVertex.level hUne
  obtain ⟨hW'_card, hB'_sub_UW', hlift⟩ := blockedSet_level_proj hides hminU
  set W' := atLevel (blockedSet W) u_min.level ∪ gtLevel W u_min.level
  set B' := B \ blockedSet W
  by_cases hUW'_inter : ¬ Disjoint U W'
  · obtain ⟨x, hxU, hxW'⟩ := Finset.not_disjoint_iff.1 hUW'_inter
    have hU'lt : (U \ W').card < U.card :=
      (Finset.card_le_card fun _ _ => by grind).trans_lt (Finset.card_erase_lt_of_mem hxU)
    have hU'eq : (U \ W') ∪ W' = U ∪ W' := Finset.sdiff_union_self_eq_union
    refine ⟨U \ W', hlift (U \ W') (hU'eq.symm ▸ hB'_sub_UW'),
      klaweMeasure_mono Finset.sdiff_subset, .inl hU'lt, fun _ hpos =>
        klaweMeasure_eq_max _ ▸ max_lt (by omega)
          ((klaweMeasurePos_mono Finset.sdiff_subset).trans_lt hpos)⟩
  · push Not at hUW'_inter
    set bX := blockedSet (U ∪ W')
    have hU_sub_bX : U ⊆ bX := (subset_blockedSet _).trans' Finset.subset_union_left
    have hW'_sub_bX : W' ⊆ bX := (subset_blockedSet _).trans' Finset.subset_union_right
    have hsumU := card_eq_sum_compsOf hU_sub_bX
    have hsumB' := card_eq_sum_compsOf hB'_sub_UW'
    have hsumW' := card_eq_sum_compsOf hW'_sub_bX
    by_cases hex_lt : ∃ K ∈ compsOf bX, (B' ∩ K).card + (W' ∩ K).card < (U ∩ K).card
    · obtain ⟨_, hKmem, hKlt⟩ := hex_lt
      obtain ⟨v₀, hv₀, rfl⟩ := mem_compsOf.1 hKmem
      dsimp only [bX] at hKlt hv₀
      obtain ⟨U', h1, h2, h3, h4⟩ := klawe_apply_comp (B' := B') hUW'_inter hB'_sub_UW' hlift hv₀
        (slack := 1) le_rfl (by omega) (.inl rfl)
      exact ⟨U', h1, h2, h3, fun _ => h4 rfl⟩
    · push Not at hex_lt
      have hB'le : B'.card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
      have hsum_ge : U.card ≤ B'.card + W'.card := by
        rw [hsumU, hsumB', hsumW', ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hex_lt
      have heq_all : ∀ K ∈ compsOf bX, (B' ∩ K).card + (W' ∩ K).card = (U ∩ K).card :=
        fun K hK => ((Finset.sum_eq_sum_iff_of_le hex_lt).1 (by
          rw [Finset.sum_add_distrib, ← hsumB', ← hsumW', ← hsumU]
          omega) K hK).symm
      have hB'eqB : B' = B := Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
      have hex_ne : ∃ K ∈ compsOf bX, U ∩ K ≠ B' ∩ K := by
        by_contra hall
        push Not at hall
        refine hne (Finset.ext fun x => ?_)
        by_cases hx : x ∈ bX
        · simpa [mem_compOf_self hx, ← hB'eqB] using
            Finset.ext_iff.1 (hall _ (mem_compsOf.2 ⟨x, hx, rfl⟩)) x
        · exact ⟨fun h => absurd (hU_sub_bX h) hx, fun h => absurd (hB'_sub_UW' (hB'eqB ▸ h)) hx⟩
      obtain ⟨_, hKmem, hKne⟩ := hex_ne
      obtain ⟨v₀, hv₀, rfl⟩ := mem_compsOf.1 hKmem
      have hKeq := heq_all _ hKmem
      dsimp only [bX] at hKeq hv₀ hKne
      obtain ⟨U', h1, h2, h3, _⟩ := klawe_apply_comp (B' := B') hUW'_inter hB'_sub_UW' hlift hv₀
        (slack := 0) (by omega) (by omega) (.inr ⟨hB'eqB, hKne⟩)
      exact ⟨U', h1, h2, h3, fun hlt _ => by omega⟩

/-- **Klawe's Limited Hiding Cardinality (LHC) on `Π_h`.** Every hiding set `U` for `(B, W)`
can be replaced without increasing `klaweMeasure` by a hiding set `U*` with either `U* = B` or
`|U*| < |B| + |W|`. -/
theorem klawe_pyramid_lhc {B W U : Finset (PyramidVertex h)}
    (hides : B ⊆ blockedSet (U ∪ W)) :
    ∃ U' : Finset (PyramidVertex h),
      B ⊆ blockedSet (U' ∪ W) ∧ klaweMeasure U' ≤ klaweMeasure U ∧
      (U' = B ∨ U'.card < B.card + W.card) := by
  have haux : ∀ n (U : Finset (PyramidVertex h)),
      U.card * (U.card + 1) + (U \ B).card = n → B ⊆ blockedSet (U ∪ W) →
      ∃ U' : Finset (PyramidVertex h), B ⊆ blockedSet (U' ∪ W) ∧
        klaweMeasure U' ≤ klaweMeasure U ∧ (U' = B ∨ U'.card < B.card + W.card) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hmeas hU
      by_cases hdone : U = B ∨ U.card < B.card + W.card
      · exact ⟨U, hU, le_rfl, hdone⟩
      · push Not at hdone
        obtain ⟨U₁, hU₁, hM₁, hprog, _⟩ := klawe_reduction_step hU hdone.2 hdone.1
        have hlt : U₁.card * (U₁.card + 1) + (U₁ \ B).card < n := by
          have hsdiff : (U₁ \ B).card ≤ U₁.card := Finset.card_le_card Finset.sdiff_subset
          rcases hprog with hlt_c | ⟨heq_c, hlt_d⟩
          · have h1 : (U₁.card + 1) * (U₁.card + 2) ≤ U.card * (U.card + 1) :=
              Nat.mul_le_mul hlt_c (Nat.succ_le_succ hlt_c)
            have h2 : U₁.card * (U₁.card + 1) + U₁.card < (U₁.card + 1) * (U₁.card + 2) := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]
              omega
            omega
          · rw [← hmeas, heq_c]
            omega
        obtain ⟨U', hU', hM', hfin⟩ := ih _ hlt U₁ rfl hU₁
        exact ⟨U', hU', hM'.trans hM₁, hfin⟩
  exact haux _ U rfl hides

/-- **Klawe's Move-4 potential drop on `Π_h`.** If `|B| + |W| < |U|` and
`klaweMeasurePos U < 2 * |U|`, then `klawePot B W < 2 * |U|`. -/
theorem klawe_pyramid_move4 {B W U : Finset (PyramidVertex h)}
    (hides : B ⊆ blockedSet (U ∪ W))
    (hlt : B.card + W.card < U.card) (hpos : klaweMeasurePos U < 2 * U.card) :
    klawePot B W < 2 * U.card := by
  have hne : U ≠ B := fun heq => by
    subst heq
    omega
  obtain ⟨U', hU', _, _, hlt'⟩ := klawe_reduction_step hides (Nat.le_of_lt hlt) hne
  exact (klawePot_le_iff.2 ⟨U', hU', le_rfl⟩).trans_lt (hlt' hlt hpos)

end Cslib.Pebbling.BlackWhitePyramid
