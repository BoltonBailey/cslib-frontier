/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Weighted All-Field Polymatroid Subspace Agreement

This module proves the weighted all-field polymatroid subspace-agreement theorem and constructs
exact tightness witnesses for every dimension `d ≥ 1`, point-set size `L ≥ 1`, and capacity `M ≥ 0`.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.polymatroid_subspace_agreement`: weighted all-field polymatroid
  subspace-agreement bound `∑ α ∈ D, c α * posSub (C α).card 1 ≤ (P.card - 1) * M`.
* `Cslib.Code.FoldedRSProximityGaps.polymatroid_subspace_agreement_tight`: exact tightness witness
  attaining equality for every `d ≥ 1`, `L ≥ 1`, `M ≥ 0` over any field of size at least `L`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Finset

/-- Fiberwise identity for `posSub (·) 1` under any map `π : V → W`. -/
private lemma posSub_one_fiber_decomp {V W : Type*} [DecidableEq W]
    (π : V → W) (C : Finset V) (P' : Finset W) (hCP' : C.image π ⊆ P') :
    posSub C.card 1 =
      posSub (C.image π).card 1 +
      ∑ y ∈ P', posSub (C.filter (fun v => π v = y)).card 1 := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  · have hsplit : ∑ y ∈ P', posSub (C.filter (π · = y)).card 1 =
        ∑ y ∈ C.image π, (((C.filter (π · = y)).card : ℝ) - 1) := by
      rw [← sum_subset hCP' fun y _ hy => by
        simp [filter_eq_empty_iff.2 fun v hv h => hy (mem_image.2 ⟨v, hv, h⟩)]]
      exact sum_congr rfl fun y hy => let ⟨v, hv, hvy⟩ := mem_image.1 hy
        by rw [posSub_eq_sub_of_ge (card_pos.2 ⟨v, mem_filter.2 ⟨hv, hvy⟩⟩), Nat.cast_one]
    simp only [posSub_eq_sub_of_ge hC.card_pos, posSub_eq_sub_of_ge (hC.image π).card_pos,
      Nat.cast_one, hsplit, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
      show (∑ y ∈ C.image π, ((C.filter (π · = y)).card : ℝ)) = C.card by
        exact_mod_cast (card_eq_sum_card_fiberwise fun _ h => mem_image_of_mem π h).symm]
    ring

/-- Rank-nullity identity for quotienting `K ⊓ W` by `Ustar ≤ W`. -/
private lemma finrank_map_mkQ_inf_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (Ustar K W : Submodule F V) (hUW : Ustar ≤ W) :
    Module.finrank F ((K.map Ustar.mkQ ⊓ W.map Ustar.mkQ : Submodule F (V ⧸ Ustar))) +
      Module.finrank F (K ⊓ Ustar : Submodule F V) =
      Module.finrank F (K ⊓ W : Submodule F V) := by
  let φ : (K ⊓ W : Submodule F V) →ₗ[F] (V ⧸ Ustar) := Ustar.mkQ.comp (K ⊓ W).subtype
  have hrange : LinearMap.range φ = K.map Ustar.mkQ ⊓ W.map Ustar.mkQ := Submodule.ext fun _ =>
    ⟨fun ⟨⟨v, hvK, hvW⟩, hz⟩ => ⟨⟨v, hvK, hz⟩, ⟨v, hvW, hz⟩⟩, fun ⟨⟨v, hvK, hzv⟩, ⟨w, hwW, hzw⟩⟩ =>
      ⟨⟨v, hvK, by simpa using W.add_mem (hUW ((Submodule.Quotient.eq Ustar).1
        (hzw.trans hzv.symm).symm)) hwW⟩, hzv⟩⟩
  have hker : (LinearMap.ker φ).map (K ⊓ W).subtype = K ⊓ Ustar := Submodule.ext fun v =>
    ⟨fun ⟨⟨_, hxK, _⟩, hxU, hx⟩ => hx ▸ ⟨hxK, (Submodule.Quotient.mk_eq_zero Ustar).1 hxU⟩,
      fun ⟨hK, hU⟩ => ⟨⟨v, hK, hUW hU⟩, (Submodule.Quotient.mk_eq_zero Ustar).2 hU, rfl⟩⟩
  rw [← hrange, ← hker, Submodule.finrank_map_subtype_eq]
  exact LinearMap.finrank_range_add_finrank_ker φ

/-- Restriction of a hereditarily bounded family to a subspace `Ustar ≤ V`. -/
private lemma isHereditarilyBounded_comap_subtype {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] {D : Finset ι} {K : ι → Submodule F V} {c : ι → ℝ} {M : ℝ}
    (hb : IsHereditarilyBounded D K c M) (Ustar : Submodule F V) :
    IsHereditarilyBounded D (fun α => (K α).comap Ustar.subtype) c M :=
  ⟨hb.1, hb.2.1, fun W => by
    have hdim (α : ι) : Module.finrank F ((K α).comap Ustar.subtype ⊓ W : Submodule F Ustar) =
        Module.finrank F (K α ⊓ W.map Ustar.subtype : Submodule F V) := by
      rw [← Submodule.finrank_map_subtype_eq Ustar,
        show ((K α).comap Ustar.subtype ⊓ W).map Ustar.subtype = K α ⊓ W.map Ustar.subtype from
          Submodule.ext fun _ => by
            simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap,
              Submodule.coe_subtype]
            exact ⟨fun ⟨x, ⟨hxK, hxW⟩, hx⟩ => hx ▸ ⟨hxK, x, hxW, rfl⟩,
              fun ⟨hvK, x, hxW, hx⟩ => ⟨x, ⟨hx ▸ hvK, hxW⟩, hx⟩⟩]
    simpa only [hdim, Submodule.finrank_map_subtype_eq] using hb.2.2 (W.map Ustar.subtype)⟩

/-- Quotient of a hereditarily bounded family by a tight subspace `Ustar ≤ V`. -/
private lemma isHereditarilyBounded_map_mkQ_of_tight {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {D : Finset ι} {K : ι → Submodule F V} {c : ι → ℝ} {M : ℝ}
    (hb : IsHereditarilyBounded D K c M) {Ustar : Submodule F V}
    (htight : ∑ α ∈ D, c α * (Module.finrank F (K α ⊓ Ustar : Submodule F V) : ℝ) =
      M * (Module.finrank F Ustar : ℝ)) :
    IsHereditarilyBounded D (fun α => (K α).map Ustar.mkQ) c M :=
  ⟨hb.1, hb.2.1, fun Wbar => by
    let W := Wbar.comap Ustar.mkQ
    have hdim (K' : Submodule F V) :
        (Module.finrank F (K'.map Ustar.mkQ ⊓ Wbar : Submodule F (V ⧸ Ustar)) : ℝ) =
        (Module.finrank F (K' ⊓ W : Submodule F V) : ℝ) -
          Module.finrank F (K' ⊓ Ustar : Submodule F V) := eq_sub_of_add_eq <| by
      exact_mod_cast Submodule.map_comap_eq_of_surjective Ustar.mkQ_surjective Wbar ▸
        finrank_map_mkQ_inf_eq Ustar K' W fun x hx => by
          simp [W, (Submodule.Quotient.mk_eq_zero Ustar).2 hx]
    have hdimW := hdim ⊤
    rw [← LinearMap.range_eq_map, LinearMap.range_eq_top.2 Ustar.mkQ_surjective, top_inf_eq,
      top_inf_eq, top_inf_eq] at hdimW
    simp_rw [hdim, mul_sub, sum_sub_distrib, htight, hdimW]
    linarith [hb.2.2 W]⟩

/-- Inductive reduction of the polymatroid bound across a tight proper nonzero subspace `Ustar`. -/
private lemma polymatroid_tight_step.{u, v, w} {F : Type u} {V : Type v} {ι : Type w}
    [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {D : Finset ι} {K : ι → Submodule F V} {c : ι → ℝ} {M : ℝ}
    (hb : IsHereditarilyBounded D K c M) {P : Finset V} (hP : P.Nonempty)
    {C : ι → Finset V} (hCP : ∀ α ∈ D, C α ⊆ P)
    (hcos : ∀ α ∈ D, ∃ x : V, ∀ y ∈ C α, y - x ∈ K α)
    {Ustar : Submodule F V} (hU1 : 1 ≤ Module.finrank F Ustar)
    (hUd : Module.finrank F Ustar < Module.finrank F V)
    (htight : ∑ α ∈ D, c α * (Module.finrank F (K α ⊓ Ustar : Submodule F V) : ℝ) =
      M * Module.finrank F Ustar)
    (ih : ∀ {W : Type v} [AddCommGroup W] [Module F W] [FiniteDimensional F W],
      Module.finrank F W < Module.finrank F V →
      ∀ (K' : ι → Submodule F W), IsHereditarilyBounded D K' c M →
      ∀ (P' : Finset W), P'.Nonempty → ∀ (C' : ι → Finset W),
      (∀ α ∈ D, C' α ⊆ P') → (∀ α ∈ D, ∃ x : W, ∀ y ∈ C' α, y - x ∈ K' α) →
      ∑ α ∈ D, c α * posSub (C' α).card 1 ≤ ((P'.card : ℝ) - 1) * M) :
    ∑ α ∈ D, c α * posSub (C α).card 1 ≤ ((P.card : ℝ) - 1) * M := by
  classical
  let π := Ustar.mkQ
  let P' := P.image π
  have hfiber (y : V ⧸ Ustar) (hy : y ∈ P') :
      ∑ α ∈ D, c α * posSub ((C α).filter (π · = y)).card 1 ≤
        (((P.filter (π · = y)).card : ℝ) - 1) * M := by
    obtain ⟨py, hpyP, rfl⟩ := mem_image.1 hy
    let ιy (u : Ustar) : V := (u : V) + py
    have hι : Function.Injective ιy := fun _ _ h => Subtype.ext (add_right_cancel h)
    have hcard (S : Finset V) :
        (S.preimage ιy hι.injOn).card = (S.filter (π · = π py)).card :=
      card_bij (fun u _ => ιy u)
        (fun u hu => mem_filter.2 ⟨mem_preimage.1 hu, by
          simp [π, ιy, map_add, (Submodule.Quotient.mk_eq_zero Ustar).2 u.property]⟩)
        (fun _ _ _ _ h => hι h)
        (fun v hv => ⟨⟨v - py, (Submodule.Quotient.eq Ustar).1 (mem_filter.1 hv).2⟩,
          mem_preimage.2 (by simpa [ιy] using (mem_filter.1 hv).1), sub_add_cancel v py⟩)
    simpa only [hcard] using ih hUd (fun α => (K α).comap Ustar.subtype)
      (isHereditarilyBounded_comap_subtype hb Ustar) (P.preimage ιy hι.injOn)
      ⟨0, mem_preimage.2 (by simpa [ιy] using hpyP)⟩ (fun α => (C α).preimage ιy hι.injOn)
      (fun α hα _ hu => mem_preimage.2 (hCP α hα (mem_preimage.1 hu)))
      (fun α hα => (C α |>.preimage ιy hι.injOn).eq_empty_or_nonempty.elim
        (fun he => ⟨0, by simp [he]⟩) fun ⟨u0, hu0⟩ =>
          let ⟨_, hx0⟩ := hcos α hα
          ⟨u0, fun u hu => by
            simpa [ιy, sub_add_sub_cancel] using
              (K α).sub_mem (hx0 _ (mem_preimage.1 hu)) (hx0 _ (mem_preimage.1 hu0))⟩)
  have hquot := ih (by have := Submodule.finrank_quotient_add_finrank Ustar; omega)
    (fun α => (K α).map π) (isHereditarilyBounded_map_mkQ_of_tight hb htight) P' (hP.image π)
    (fun α => (C α).image π) (fun α hα => image_subset_image (hCP α hα))
    (fun α hα => let ⟨x0, hx0⟩ := hcos α hα
      ⟨π x0, fun _ hz => let ⟨v, hv, hvz⟩ := mem_image.1 hz
        hvz ▸ map_sub π v x0 ▸ Submodule.mem_map_of_mem (hx0 v hv)⟩)
  have hdecomp : ∑ α ∈ D, c α * posSub (C α).card 1 =
      (∑ α ∈ D, c α * posSub ((C α).image π).card 1) +
      ∑ y ∈ P', ∑ α ∈ D, c α * posSub ((C α).filter (π · = y)).card 1 := by
    rw [sum_comm, ← sum_add_distrib]
    exact sum_congr rfl fun α hα => by
      rw [← mul_sum, ← mul_add, posSub_one_fiber_decomp π (C α) P' (image_subset_image (hCP α hα))]
  have hfib_sum : (∑ y ∈ P', ((P.filter (π · = y)).card : ℝ)) = P.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := π) (s := P) (t := P')
      fun _ h => mem_image_of_mem π h).symm
  have hrhs : ((P'.card : ℝ) - 1) * M + ∑ y ∈ P', (((P.filter (π · = y)).card : ℝ) - 1) * M =
      ((P.card : ℝ) - 1) * M := by
    simp only [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hfib_sum]
    ring
  linarith [sum_le_sum hfiber]

/-- Any subspace `U` with `finrank K2 * finrank (K1 ⊓ U) ≠ finrank K1 * finrank (K2 ⊓ U)` is
proper and nonzero (`1 ≤ finrank U < finrank V`). -/
private lemma finrank_bounds_of_cross_ne {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {K1 K2 U : Submodule F V}
    (hne : (Module.finrank F K2 : ℝ) * Module.finrank F (K1 ⊓ U : Submodule F V) -
      (Module.finrank F K1 : ℝ) * Module.finrank F (K2 ⊓ U : Submodule F V) ≠ 0) :
    1 ≤ Module.finrank F U ∧ Module.finrank F U < Module.finrank F V :=
  ⟨Nat.pos_of_ne_zero fun h0 => hne <| by
      rw [Submodule.finrank_eq_zero.1 h0, inf_bot_eq, inf_bot_eq, finrank_bot, Nat.cast_zero,
        mul_zero, mul_zero, sub_self],
    lt_of_le_of_ne (Submodule.finrank_le U) fun heq => hne <| by
      rw [Submodule.eq_top_of_finrank_eq heq, inf_top_eq, inf_top_eq, mul_comm, sub_self]⟩

/-- Theorem 6: Weighted all-field polymatroid subspace-agreement theorem. -/
theorem polymatroid_subspace_agreement {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V]
    (D : Finset ι) (K : ι → Submodule F V) (c : ι → ℝ) (M : ℝ)
    (hb : IsHereditarilyBounded D K c M) (P : Finset V) (hP : P.Nonempty)
    (C : ι → Finset V) (hCP : ∀ α ∈ D, C α ⊆ P)
    (hcos : ∀ α ∈ D, ∃ x : V, ∀ y ∈ C α, y - x ∈ K α) :
    ∑ α ∈ D, c α * posSub (C α).card 1 ≤ ((P.card : ℝ) - 1) * M := by
  classical
  generalize hdim : Module.finrank F V = d
  induction d using Nat.strong_induction_on generalizing V D K c P C with
  | ind d ih =>
    have hpos {α : ι} (hne : K α ≠ ⊥) : (0 : ℝ) < Module.finrank F (K α) :=
      Nat.cast_pos.2 <| Nat.pos_of_ne_zero fun h0 => hne (Submodule.finrank_eq_zero.1 h0)
    generalize hsupp_card : (D.filter fun α => 0 < c α ∧ K α ≠ ⊥).card = s
    induction s using Nat.strong_induction_on generalizing c with
    | ind s ih_s =>
      let supp := D.filter fun α => 0 < c α ∧ K α ≠ ⊥
      by_cases htight : ∃ U : Submodule F V, 1 ≤ Module.finrank F U ∧ Module.finrank F U < d ∧
          ∑ α ∈ D, c α * (Module.finrank F (K α ⊓ U : Submodule F V) : ℝ) = M * Module.finrank F U
      · obtain ⟨U, hU1, hUd, hUt⟩ := htight
        exact polymatroid_tight_step hb hP hCP hcos hU1 (hdim.symm ▸ hUd) hUt
          fun hW K' hb' P' hP' C' hCP' hcos' => ih _ (hdim ▸ hW) D K' c hb' P' hP' C' hCP' hcos' rfl
      rcases lt_or_ge 1 supp.card with hs2 | hs1
      · obtain ⟨a1, ha1, a2, ha2, hne⟩ := one_lt_card.1 hs2
        wlog hord : (Module.finrank F (K a1) : ℝ) * posSub (C a2).card 1 ≤
            (Module.finrank F (K a2) : ℝ) * posSub (C a1).card 1 generalizing a1 a2
        · exact this a2 ha2 a1 ha1 hne.symm (le_of_not_ge hord)
        obtain ⟨⟨ha1D, _, hK1⟩, ⟨ha2D, hc2, hK2⟩⟩ := And.intro (mem_filter.1 ha1) (mem_filter.1 ha2)
        set d1 : ℝ := (Module.finrank F (K a1) : ℝ)
        set d2 : ℝ := (Module.finrank F (K a2) : ℝ)
        let gU (U : Submodule F V) : ℝ := M * Module.finrank F U -
          ∑ α ∈ D, c α * (Module.finrank F (K α ⊓ U : Submodule F V) : ℝ)
        let sU (U : Submodule F V) : ℝ := d2 * Module.finrank F (K a1 ⊓ U : Submodule F V) -
          d1 * Module.finrank F (K a2 ⊓ U : Submodule F V)
        let rk (W : Submodule F V) : Fin (d + 1) :=
          ⟨Module.finrank F W, Nat.lt_succ_of_le (hdim ▸ Submodule.finrank_le W)⟩
        have hfin : {r | ∃ U : Submodule F V, 0 < sU U ∧ r = gU U / sU U}.Finite :=
          (Set.finite_range fun p : Fin (d + 1) × (D → Fin (d + 1)) =>
            (M * (p.1 : ℕ) - ∑ α : D, c α.val * ((p.2 α : ℕ) : ℝ)) /
              (d2 * (p.2 ⟨a1, ha1D⟩ : ℕ) - d1 * (p.2 ⟨a2, ha2D⟩ : ℕ))).subset fun _ ⟨U, _, hr⟩ =>
            ⟨(rk U, fun α => rk (K α.val ⊓ U)), by
              simpa [rk, gU, sU, sum_attach D fun α =>
                c α * (Module.finrank F (K α ⊓ U : Submodule F V) : ℝ)] using hr.symm⟩
        let Svals := insert (c a2 / d1) hfin.toFinset
        let tstar := Svals.min' (insert_nonempty _ _)
        have htstar_nn : 0 ≤ Svals.min' (insert_nonempty _ _) :=
          (mem_insert.1 (min'_mem Svals _)).elim (fun h => h.symm ▸ div_nonneg hc2.le (hpos hK1).le)
            fun h => let ⟨U, hsU, hr⟩ := hfin.mem_toFinset.1 h
              hr.symm ▸ div_nonneg (sub_nonneg.2 (hb.2.2 U)) hsU.le
        let c'' (α : ι) : ℝ :=
          c α + (if α = a1 then tstar * d2 else 0) - if α = a2 then tstar * d1 else 0
        have hc''_sum (g : ι → ℝ) : ∑ α ∈ D, c'' α * g α =
            (∑ α ∈ D, c α * g α) + tstar * (d2 * g a1 - d1 * g a2) := by
          simp only [c'', add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ite_mul, zero_mul,
            sum_ite_eq', ha1D, ha2D, ↓reduceIte]
          ring
        have hhb'' : IsHereditarilyBounded D K c'' M := ⟨fun α hα => by
          by_cases h2 : α = a2
          · simp only [c'', h2, hne.symm, ↓reduceIte, add_zero]
            linarith [(le_div_iff₀ (hpos hK1)).1 (min'_le Svals _ (mem_insert_self _ _))]
          · simp only [c'', h2, ↓reduceIte, sub_zero]
            split_ifs <;> nlinarith [hb.1 α hα, hpos hK2], hb.2.1, fun U =>
          hc''_sum _ ▸ (le_or_gt (sU U) 0).elim (fun _ => by nlinarith [hb.2.2 U]) fun hsl => by
            linarith [(le_div_iff₀ hsl).1 <| min'_le Svals _ <| mem_insert_of_mem <|
              hfin.mem_toFinset.2 ⟨U, hsl, rfl⟩]⟩
        refine (hc''_sum (fun α => posSub (C α).card 1) ▸ by nlinarith :
          ∑ α ∈ D, c α * posSub (C α).card 1 ≤ ∑ α ∈ D, c'' α * posSub (C α).card 1).trans ?_
        rcases mem_insert.1 (min'_mem Svals _) with h | h
        · exact ih_s _ ((card_le_card fun α hα => by
            obtain ⟨hαD, hαpos, hαK⟩ := mem_filter.1 hα
            have hne2 : α ≠ a2 := fun heq => by
              simp [c'', heq, hne.symm, tstar, h,
                div_mul_cancel₀ _ (show d1 ≠ 0 from (hpos hK1).ne')] at hαpos
            exact mem_erase.2 ⟨hne2, if h1 : α = a1 then h1 ▸ ha1 else
              mem_filter.2 ⟨hαD, by simpa [c'', h1, hne2] using hαpos, hαK⟩⟩).trans_lt
            (hsupp_card ▸ card_erase_lt_of_mem ha2)) c'' hhb'' rfl
        · obtain ⟨Ustar, hsU, hr⟩ := hfin.mem_toFinset.1 h
          obtain ⟨hU1, hUd⟩ := finrank_bounds_of_cross_ne hsU.ne'
          exact polymatroid_tight_step hhb'' hP hCP hcos hU1 hUd
            (by linarith [hc''_sum fun α => (Module.finrank F (K α ⊓ Ustar : Submodule F V) : ℝ),
              show tstar * sU Ustar = gU Ustar from
                (congrArg (· * sU Ustar) hr).trans (div_mul_cancel₀ _ hsU.ne')])
            fun hW K' hb' P' hP' C' hCP' hcos' =>
              ih _ (hdim ▸ hW) D K' c'' hb' P' hP' C' hCP' hcos' rfl
      · exact ((sum_subset (s₁ := supp) (filter_subset _ D) fun α hα hnot =>
          (not_and_or.1 fun h => hnot (mem_filter.2 ⟨hα, h⟩)).elim
            (fun hc0 => by rw [le_antisymm (not_lt.1 hc0) (hb.1 α hα), zero_mul]) fun hK0 =>
              let ⟨x, hx⟩ := hcos α hα
              by simp [(card_le_card fun _ hy => mem_singleton.2 <| sub_eq_zero.1 <|
                (Submodule.mem_bot F).1 <| not_ne_iff.1 hK0 ▸ hx _ hy).trans_eq
                (card_singleton x)]).symm.trans_le <|
          (sum_le_sum (g := fun _ => ((P.card : ℝ) - 1) * M) fun α hα => by
            obtain ⟨hαD, _, hK⟩ := mem_filter.1 hα
            have hU := (single_le_sum (fun β hβ =>
              mul_nonneg (hb.1 β hβ) (Nat.cast_nonneg _)) hαD).trans (hb.2.2 (K α))
            rw [inf_idem] at hU
            exact (mul_le_mul (le_of_mul_le_mul_right hU (hpos hK))
              (by simpa [posSub_eq_sub_of_ge hP.card_pos] using
                posSub_le_posSub (b := 1) (card_le_card (hCP α hαD)))
              (posSub_nonneg _ 1) hb.2.1).trans_eq (mul_comm _ _)).trans <| by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_of_le_one_left (mul_nonneg (sub_nonneg.2 (Nat.one_le_cast.2 hP.card_pos))
              hb.2.1) (Nat.cast_le_one.2 hs1))

/-- Theorem 7: Exact tightness witness for Theorem 6 for every `d ≥ 1`, `L ≥ 1`, `M ≥ 0`. -/
theorem polymatroid_subspace_agreement_tight {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V]
    (hdim : 1 ≤ Module.finrank F V) {L : ℕ} (hL : 1 ≤ L)
    (hF : Infinite F ∨ L ≤ Nat.card F) {M : ℝ} (hM : 0 ≤ M) :
    ∃ (P : Finset V) (K : Unit → Submodule F V) (c : Unit → ℝ) (C : Unit → Finset V),
      P.card = L ∧ IsHereditarilyBounded Finset.univ K c M ∧ C () ⊆ P ∧
      (∃ x : V, ∀ y ∈ C (), y - x ∈ K ()) ∧
      c () * posSub (C ()).card 1 = ((L : ℝ) - 1) * M := by
  classical
  obtain ⟨S, hS_card⟩ : ∃ S : Finset F, S.card = L :=
    hF.elim (fun _ => Infinite.exists_subset_card_eq F L) fun hle => by
      have : Finite F := Nat.finite_of_card_ne_zero (by omega)
      let := Fintype.ofFinite F
      obtain ⟨S, _, hSc⟩ := exists_subset_card_eq
        (by rwa [card_univ, ← Nat.card_eq_fintype_card] : L ≤ (univ : Finset F).card)
      exact ⟨S, hSc⟩
  obtain ⟨v0, -, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (⊤ : Submodule F V)) fun h =>
    Nat.not_lt_zero 0 (hdim.trans_eq (by rw [← finrank_top (R := F) (M := V), h, finrank_bot]))
  have hcard : (S.image (· • v0)).card = L :=
    (card_image_of_injective S (smul_left_injective F hv0)).trans hS_card
  exact ⟨S.image (· • v0), fun _ => ⊤, fun _ => M, fun _ => S.image (· • v0), hcard,
    ⟨fun _ _ => hM, hM, fun U => by rw [univ_unique, sum_singleton, top_inf_eq]⟩,
    Subset.rfl, ⟨0, fun _ _ => trivial⟩, by
      rw [hcard, posSub_eq_sub_of_ge hL, Nat.cast_one, mul_comm]⟩

end Cslib.Code.FoldedRSProximityGaps
