/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Finset.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Basic

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GallaiMilgramGallaiRoyRobbinsAndKonig.KonigBirkhoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal König Anti-Correlation on Permuted `Tribes ∧ DualTribes`

This module proves that the anti-correlation barrier for certificate-based `d⁻⁵` improvements is
**universal across every coordinate permutation** `π ∈ S_{m w}` of
`G_π = Tribes_{m, w} ∧ DualTribes_{m, w, π}` (`w ≥ 6`, `m = ⌊(ln 2) 2^w⌋`):

1. **Boolean Harris–FKG inequality (`Cslib.BitString.harris_fkg_bool`)**: for any monotone real
   functions `f, g : (ι → Bool) → ℝ`, `(𝔼 x, f x) * (𝔼 x, g x) ≤ 𝔼 x, f x * g x`.
2. **König–Birkhoff bipartite `w`-edge-coloring (`Cslib.BitString.konig_bipartite_edge_coloring`)**:
   via `Cslib.Combinatorics.GallaiMilgramRobbins.konig_birkhoff_permNatMatrix_sum_iff`, for every
   permutation `π : Equiv.Perm (Fin m × Fin w)` there exists `col : Fin m × Fin w → Fin w`
   assigning every row `R_r` and every permuted block `D_{r'} = π(R_{r'})` each color
   `0, …, w - 1` exactly once.
3. **Universal Harris–FKG mass bounds (`Cslib.BitString.universal_konig_anticorr_mass_bounds`)**:
   for every `w ≥ 6`, `m = ⌊(ln 2) 2^w⌋`, and every `π`, the `1`-set `U = {G_π = true}` and
   interior `0`-set `Z₀ = {Tribes = false ∧ DualTribes_π = true}` satisfy
   `0.24 ≤ ℙ[U]` and `0.20 ≤ ℙ[Z₀]`.
4. **Universal König Anti-Correlation (`Cslib.BitString.universal_konig_anticorr_bound`)**:
   for every `w ≥ 6`, `m = ⌊(ln 2) 2^w⌋`, and every `π : Equiv.Perm (Fin m × Fin w)`, there exist
   valid deterministic certificates `lam, nu : (Fin m × Fin w → Bool) → Fin m × Fin w → ℝ`
   separating `U` from `Z = {G_π = false}` whose marginals `u_e, v_e` satisfy
   `∑ e, √(u_e * v_e) ≤ m w · 2^(-(w + 1) / 2) + 3 √(m w)`.

## Main definitions

* `Cslib.BitString.tribesGrid`: `Tribes_{m, w}` on `Fin m × Fin w → Bool`.
* `Cslib.BitString.dualTribesPerm`: permuted dual tribes `DualTribes_{m, w, π}`.
* `Cslib.BitString.tribesAndDualTribes`: `G_π = Tribes_{m, w} ∧ DualTribes_{m, w, π}`.

## Main results

* `Cslib.BitString.harris_fkg_bool`
* `Cslib.BitString.konig_bipartite_edge_coloring`
* `Cslib.BitString.universal_konig_anticorr_mass_bounds`
* `Cslib.BitString.universal_konig_anticorr_bound`
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

/-! ### Harris–FKG inequality on the Boolean cube -/

/-- **Boolean Harris–FKG Inequality.**
For any finite index type `ι` and any monotone real functions `f, g : (ι → Bool) → ℝ`
(under the standard `false ≤ true` order on `Bool`),
`(𝔼 x, f x) * (𝔼 x, g x) ≤ 𝔼 x, f x * g x`. -/
theorem harris_fkg_bool {ι : Type*} [Fintype ι] [DecidableEq ι] {f g : (ι → Bool) → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    (𝔼 x, f x) * (𝔼 x, g x) ≤ 𝔼 x, f x * g x := by
  suffices hfin : ∀ N : ℕ, ∀ f g : (Fin N → Bool) → ℝ, Monotone f → Monotone g →
      (𝔼 x, f x) * (𝔼 x, g x) ≤ 𝔼 x, f x * g x by
    let e := Fintype.equivFin ι
    have htr (φ : (ι → Bool) → ℝ) :
        𝔼 x : ι → Bool, φ x = 𝔼 y : Fin (Fintype.card ι) → Bool, φ (y ∘ e) :=
      Fintype.expect_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) φ (fun y => φ (y ∘ e))
        fun x => by congr 1; funext i; simp
    rw [htr f, htr g, htr fun x => f x * g x]
    exact hfin (Fintype.card ι) (fun y => f (y ∘ e)) (fun y => g (y ∘ e))
      (fun _ _ h => hf fun i => h (e i)) (fun _ _ h => hg fun i => h (e i))
  intro N; induction N with
  | zero =>
    intro f g _ _
    have huniq (φ : (Fin 0 → Bool) → ℝ) : 𝔼 x, φ x = φ Fin.elim0 := by
      have hc (x : Fin 0 → Bool) : φ x = φ Fin.elim0 := congrArg φ (funext fun i => i.elim0)
      simp_rw [hc, Fintype.expect_const]
    rw [huniq, huniq, huniq]
  | succ N ih =>
    intro f g hf hg
    let e : (Fin (N + 1) → Bool) ≃ (Fin N → Bool) × Bool :=
      ⟨fun x => (Fin.init x, x (Fin.last N)), fun p => Fin.snoc p.1 p.2,
       fun x => Fin.snoc_init_self x,
       fun ⟨z, b⟩ => Prod.ext (funext fun i => by simp [Fin.init, Fin.snoc]) (by simp [Fin.snoc])⟩
    have hsplit (φ : (Fin (N + 1) → Bool) → ℝ) :
        𝔼 x, φ x = (𝔼 z : Fin N → Bool, φ (Fin.snoc z false) +
          𝔼 z : Fin N → Bool, φ (Fin.snoc z true)) / 2 := by
      have h1 := Fintype.expect_equiv e φ (fun p => φ (Fin.snoc p.1 p.2))
        fun x => congrArg φ (Fin.snoc_init_self x).symm
      rw [h1, Fintype.expect_prod_type]
      simp_rw [Fintype.expect_bool, ← expect_div, expect_add_distrib]
    have hmono_b (φ : (Fin (N + 1) → Bool) → ℝ) (hφ : Monotone φ) (b : Bool) :
        Monotone fun z : Fin N → Bool => φ (Fin.snoc z b) := fun z₁ z₂ hz =>
      hφ fun i => Fin.lastCases (by simp) (fun j => by simpa using hz j) i
    have hle_ft (φ : (Fin (N + 1) → Bool) → ℝ) (hφ : Monotone φ) :
        𝔼 z : Fin N → Bool, φ (Fin.snoc z false) ≤ 𝔼 z : Fin N → Bool, φ (Fin.snoc z true) :=
      Finset.expect_le_expect fun z _ => hφ fun i =>
        Fin.lastCases (by simp) (fun j => by simp) i
    have h0 := ih _ _ (hmono_b f hf false) (hmono_b g hg false)
    have h1 := ih _ _ (hmono_b f hf true) (hmono_b g hg true)
    have hf_le := hle_ft f hf
    have hg_le := hle_ft g hg
    rw [hsplit f, hsplit g, hsplit fun x => f x * g x]
    nlinarith

private lemma harris_fkg_bool_antitone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → Bool) → ℝ} (hf : Monotone f) (hg : Antitone g) :
    𝔼 x, f x * g x ≤ (𝔼 x, f x) * (𝔼 x, g x) := by
  have h := harris_fkg_bool hf (fun _ _ hab => neg_le_neg (hg hab))
  simp_rw [mul_neg, expect_neg_distrib] at h
  linarith

/-! ### Permuted `Tribes ∧ DualTribes` and König–Birkhoff `w`-edge-coloring -/

/-- `Tribes_{m, w}` on `Fin m × Fin w → Bool`: `true` iff some row `r` is all-`true`. -/
@[expose] def tribesGrid (m w : ℕ) (x : Fin m × Fin w → Bool) : Bool :=
  decide (∃ r : Fin m, ∀ c : Fin w, x (r, c) = true)

/-- Permuted dual tribes `DualTribes_{m, w, π}`: `true` iff every block `π(r', ·)` has a `true`. -/
@[expose] def dualTribesPerm {m w : ℕ} (π : Equiv.Perm (Fin m × Fin w))
    (x : Fin m × Fin w → Bool) : Bool :=
  decide (∀ r' : Fin m, ∃ c : Fin w, x (π (r', c)) = true)

/-- Combined monotone Boolean function `G_π = Tribes_{m, w} ∧ DualTribes_{m, w, π}`. -/
@[expose] def tribesAndDualTribes {m w : ℕ} (π : Equiv.Perm (Fin m × Fin w))
    (x : Fin m × Fin w → Bool) : Bool :=
  tribesGrid m w x && dualTribesPerm π x

/-- **König–Birkhoff Bipartite `w`-Edge-Coloring.**
For every `m, w : ℕ` and every permutation `π : Equiv.Perm (Fin m × Fin w)`, there exists a
coloring `col : Fin m × Fin w → Fin w` that restricts to a bijection on every row `R_r` and on
every permuted block `D_{r'} = π(R_{r'})`. -/
theorem konig_bipartite_edge_coloring {m w : ℕ} (π : Equiv.Perm (Fin m × Fin w)) :
    ∃ col : Fin m × Fin w → Fin w,
      (∀ r : Fin m, Bijective fun c : Fin w => col (r, c)) ∧
      (∀ r' : Fin m, Bijective fun c : Fin w => col (π (r', c))) := by
  classical
  let fiber (r r' : Fin m) : Finset (Fin w) := univ.filter fun c => (π.symm (r, c)).1 = r'
  let M : Matrix (Fin m) (Fin m) ℕ := fun r r' => (fiber r r').card
  have hrow (r : Fin m) : ∑ r' : Fin m, M r r' = w := by
    have h1 := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin w)))
      (t := (univ : Finset (Fin m))) (f := fun c => (π.symm (r, c)).1) (fun _ _ => mem_univ _)
    simpa [M, fiber] using h1.symm
  have hcol (r' : Fin m) : ∑ r : Fin m, M r r' = w := by
    have h1 : ∑ r : Fin m, (fiber r r').card =
        (univ.filter fun e : Fin m × Fin w => (π.symm e).1 = r').card := by
      have hbi : univ.filter (fun e : Fin m × Fin w => (π.symm e).1 = r') =
          (univ : Finset (Fin m)).biUnion fun r => (fiber r r').image (fun c => (r, c)) := by
        ext ⟨r, c⟩; simp [fiber]
      rw [hbi, card_biUnion]
      · refine sum_congr rfl fun r _ =>
          (card_image_of_injective (fiber r r') (Prod.mk_right_injective r)).symm
      · intro r₁ _ r₂ _ hne
        simp only [Function.onFun, disjoint_left]
        intro e h1 h2
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hEq⟩ := mem_image.mp h2
        exact hne (Prod.mk.inj hEq).1.symm
    rw [show ∑ r : Fin m, M r r' = ∑ r : Fin m, (fiber r r').card from rfl, h1]
    have himg : univ.filter (fun e : Fin m × Fin w => (π.symm e).1 = r') =
        (univ : Finset (Fin w)).image fun c' => π (r', c') := by
      ext e; simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun h => ⟨(π.symm e).2, by rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]⟩,
        fun ⟨c', hc'⟩ => by rw [← hc', Equiv.symm_apply_apply]⟩
    rw [himg, card_image_of_injective _ fun _ _ h => (Prod.mk.inj (π.injective h)).2, card_univ,
      Fintype.card_fin]
  obtain ⟨σ, hM⟩ :=
    (Cslib.Combinatorics.GallaiMilgramRobbins.konig_birkhoff_permNatMatrix_sum_iff M).mpr
      ⟨hrow, hcol⟩
  let colSet (r r' : Fin m) : Finset (Fin w) := univ.filter fun k => σ k r = r'
  have hcard_eq (r r' : Fin m) : (fiber r r').card = (colSet r r').card := by
    have hEntry := congrFun (congrFun hM r) r'
    simp only [M, Matrix.sum_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq] at hEntry
    simpa [colSet, sum_boole, eq_comm] using hEntry
  let φ (r r' : Fin m) : fiber r r' ≃ colSet r r' := Finset.equivOfCardEq (hcard_eq r r')
  let col (e : Fin m × Fin w) : Fin w :=
    (φ e.1 (π.symm e).1 ⟨e.2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩).val
  have hσ_col (e : Fin m × Fin w) : σ (col e) e.1 = (π.symm e).1 :=
    (mem_filter.mp (φ e.1 (π.symm e).1 ⟨e.2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩).property).2
  have hcast : ∀ (a₁ a₂ b₁ b₂ : Fin m) (ha : a₁ = a₂) (hb : b₁ = b₂) (c : Fin w)
      (hc : c ∈ fiber a₁ b₁),
      (φ a₁ b₁ ⟨c, hc⟩).val = (φ a₂ b₂ ⟨c, ha ▸ hb ▸ hc⟩).val := by
    intro _ _ _ _ ha hb _ _; subst ha; subst hb; rfl
  refine ⟨col, fun r => (Finite.injective_iff_bijective.mp fun c₁ c₂ hEq => ?_),
    fun r' => (Finite.injective_iff_bijective.mp fun c₁ c₂ hEq => ?_)⟩
  · have hr' : (π.symm (r, c₁)).1 = (π.symm (r, c₂)).1 := by
      rw [← hσ_col (r, c₁), ← hσ_col (r, c₂), hEq]
    have hsub : (⟨c₁, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩ : fiber r (π.symm (r, c₁)).1) =
        ⟨c₂, mem_filter.mpr ⟨mem_univ _, hr'.symm⟩⟩ := by
      apply (φ r (π.symm (r, c₁)).1).injective; apply Subtype.ext
      have hR : (φ r (π.symm (r, c₁)).1 ⟨c₂, mem_filter.mpr ⟨mem_univ _, hr'.symm⟩⟩).val =
          col (r, c₂) := hcast r r (π.symm (r, c₁)).1 (π.symm (r, c₂)).1 rfl hr' c₂ _
      rw [hR]; exact hEq
    exact congrArg Subtype.val hsub
  · set e₁ := π (r', c₁); set e₂ := π (r', c₂)
    have h1 : (π.symm e₁).1 = r' := by simp [e₁]
    have h2 : (π.symm e₂).1 = r' := by simp [e₂]
    have hr : e₁.1 = e₂.1 := (σ (col e₁)).injective (by rw [hσ_col e₁, hEq, hσ_col e₂, h1, h2])
    have he12 : e₁ = e₂ := by
      apply Prod.ext hr
      have hsub : (⟨e₁.2, mem_filter.mpr ⟨mem_univ _, h1⟩⟩ : fiber e₁.1 r') =
          ⟨e₂.2, mem_filter.mpr ⟨mem_univ _, hr ▸ h2⟩⟩ := by
        apply (φ e₁.1 r').injective; apply Subtype.ext
        have hL : (φ e₁.1 r' ⟨e₁.2, mem_filter.mpr ⟨mem_univ _, h1⟩⟩).val = col e₁ :=
          hcast e₁.1 e₁.1 r' (π.symm e₁).1 rfl h1.symm e₁.2 _
        have hR : (φ e₁.1 r' ⟨e₂.2, mem_filter.mpr ⟨mem_univ _, hr ▸ h2⟩⟩).val = col e₂ :=
          hcast e₁.1 e₂.1 r' (π.symm e₂).1 hr h2.symm e₂.2 _
        rw [hL, hR, hEq]
      exact congrArg Subtype.val hsub
    exact (Prod.mk.inj (π.injective he12)).2

/-! ### Exact probabilities and Harris–FKG mass bounds -/

private lemma expect_prod_bool_blocks {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (φ : α → (β → Bool) → ℝ) :
    (𝔼 x : α × β → Bool, ∏ a : α, φ a fun b => x (a, b)) = ∏ a : α, 𝔼 u : β → Bool, φ a u := by
  have h1 := Fintype.expect_equiv (Equiv.curry α β Bool)
    (fun x => ∏ a : α, φ a fun b => x (a, b)) (fun v => ∏ a : α, φ a (v a)) fun _ => rfl
  rw [h1]
  simp only [expect_eq_sum_div_card, (Fintype.prod_sum φ).symm, card_univ, Fintype.card_fun,
    Nat.cast_pow, prod_div_distrib, prod_const]

private lemma prob_not_all_true (w : ℕ) :
    𝔼 u : Fin w → Bool, (if ∀ c : Fin w, u c = true then (0 : ℝ) else 1) =
      1 - (1 / 2 : ℝ) ^ w := by
  have hrew (u : Fin w → Bool) :
      (if ∀ c : Fin w, u c = true then (0 : ℝ) else 1) =
        1 - if ∀ c : Fin w, u c = true then (1 : ℝ) else 0 := by split_ifs <;> ring
  simp_rw [hrew, expect_sub_distrib, Fintype.expect_const, expect_eq_sum_div_card]
  rw [sum_eq_single (fun _ => true)]
  · simp only [implies_true, ↓reduceIte, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow]
  · intro u _ hu; exact ite_eq_right fun hall => hu (funext hall)
  · intro h; exact absurd (mem_univ _) h

private lemma prob_tribesGrid_false (m w : ℕ) :
    (𝔼 x : Fin m × Fin w → Bool, if tribesGrid m w x = false then (1 : ℝ) else 0) =
      (1 - (1 / 2 : ℝ) ^ w) ^ m := by
  have hpt (x : Fin m × Fin w → Bool) :
      (if tribesGrid m w x = false then (1 : ℝ) else 0) =
        ∏ r : Fin m, if ∀ c : Fin w, x (r, c) = true then (0 : ℝ) else 1 := by
    by_cases hex : ∃ r : Fin m, ∀ c : Fin w, x (r, c) = true
    · obtain ⟨r₀, hr₀⟩ := hex
      have ht : tribesGrid m w x = true := decide_eq_true ⟨r₀, hr₀⟩
      rw [ht, ite_eq_right (by decide)]
      exact (Finset.prod_eq_zero (f := fun r => if ∀ c : Fin w, x (r, c) = true then (0 : ℝ) else 1)
        (mem_univ r₀) (ite_eq_left hr₀)).symm
    · have hf : tribesGrid m w x = false := decide_eq_false hex
      rw [hf, ite_eq_left rfl, prod_eq_one fun r _ => ite_eq_right fun h => hex ⟨r, h⟩]
  simp_rw [hpt]
  rw [expect_prod_bool_blocks (φ := fun _ u => if ∀ c : Fin w, u c = true then (0 : ℝ) else 1)]
  simp_rw [prob_not_all_true, prod_const, card_univ, Fintype.card_fin]

private lemma prob_dualTribesPerm_true {m w : ℕ} (π : Equiv.Perm (Fin m × Fin w)) :
    (𝔼 x : Fin m × Fin w → Bool, if dualTribesPerm π x = true then (1 : ℝ) else 0) =
      (1 - (1 / 2 : ℝ) ^ w) ^ m := by
  let e : (Fin m × Fin w → Bool) ≃ (Fin m × Fin w → Bool) :=
    ⟨fun x p => !x (π p), fun y p => !y (π.symm p),
     fun x => funext fun p => by dsimp only; rw [Equiv.apply_symm_apply, Bool.not_not],
     fun y => funext fun p => by dsimp only; rw [Equiv.symm_apply_apply, Bool.not_not]⟩
  have htr := Fintype.expect_equiv e
    (fun x => if dualTribesPerm π x = true then (1 : ℝ) else 0)
    (fun y => if tribesGrid m w y = false then (1 : ℝ) else 0) fun x => by
      have hiff : (dualTribesPerm π x = true) ↔ (tribesGrid m w (e x) = false) := by
        simp only [dualTribesPerm, tribesGrid, e, decide_eq_true_eq, decide_eq_false_iff_not,
          not_exists, not_forall]
        exact forall_congr' fun r' => exists_congr fun c => by
          cases h : x (π (r', c)) <;> simp [h]
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
  rw [htr, prob_tribesGrid_false]

private lemma exp_le_inv_one_sub {c : ℝ} (hc1 : c < 1) : Real.exp c ≤ 1 / (1 - c) := by
  have h1 : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
  rw [Real.exp_neg] at h1
  have h2 := inv_anti₀ (by linarith : 0 < 1 - c) h1
  rwa [inv_inv, ← one_div] at h2

private lemma one_sub_inv_pow_le_exp {q : ℝ} (hq : 1 < q) (k : ℕ) :
    (1 - 1 / q) ^ k ≤ Real.exp (-(k : ℝ) / q) := by
  have h1q_pos : 0 < 1 - 1 / q := by rw [sub_pos, div_lt_one (by linarith)]; exact hq
  have h1q_exp : 1 - 1 / q ≤ Real.exp (-(1 / q)) := by linarith [Real.add_one_le_exp (-(1 / q))]
  have := pow_le_pow_left₀ h1q_pos.le h1q_exp k
  rw [← Real.exp_natCast_mul] at this
  exact this.trans_eq (congrArg Real.exp (by ring))

private lemma tribes_params_bounds {w : ℕ} (hw : 6 ≤ w) :
    let m := Nat.floor (Real.log 2 * (2 : ℝ) ^ w)
    let p0 := (1 - (1 / 2 : ℝ) ^ w) ^ m
    w ≤ m ∧ (49 / 100 : ℝ) ≤ p0 ∧ p0 ≤ 51 / 100 ∧
      (1 - (1 / 2 : ℝ) ^ w) ^ (m - w) ≤ 32 / 57 := by
  intro m p0
  set q : ℝ := (2 : ℝ) ^ w
  have hq64 : (64 : ℝ) ≤ q := by
    have hnat : (64 : ℕ) ≤ 2 ^ w := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
    simpa [q] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hq_pos : 0 < q := by linarith
  have hlog_lo : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_hi : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hm_le : (m : ℝ) ≤ Real.log 2 * q := Nat.floor_le (by positivity)
  have hm_gt : Real.log 2 * q - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (Real.log 2 * q)]
  have hpow_nat : ∀ k : ℕ, 6 ≤ k → 8 * k ≤ 2 ^ k ∧ 64 * (k + 1) ≤ 7 * 2 ^ k := by
    intro k; induction k with
    | zero => omega
    | succ k ih =>
      intro hk; by_cases hk6 : k = 5
      · subst hk6; norm_num
      · have := ih (by omega); rw [pow_succ]; omega
  have hw_le_q : 8 * (w : ℝ) ≤ q := by
    simpa [q] using (Nat.cast_le (α := ℝ)).mpr (hpow_nat w hw).1
  have hw_le_m : w ≤ m := by exact_mod_cast (by nlinarith : (w : ℝ) ≤ (m : ℝ))
  have h1q_pos : 0 < 1 - 1 / q := by rw [sub_pos, div_lt_one hq_pos]; linarith
  have hp0_eq : p0 = (1 - 1 / q) ^ m := by dsimp only [p0, q]; rw [one_div_pow]
  have hp0_hi : p0 ≤ 51 / 100 := by
    have hpow := one_sub_inv_pow_le_exp (by linarith : 1 < q) m
    have harg : -(m : ℝ) / q ≤ -Real.log 2 + 1 / 64 := by
      have h1 : -(m : ℝ) / q < -(Real.log 2 * q - 1) / q :=
        div_lt_div_of_pos_right (by linarith) hq_pos
      have h2 : -(Real.log 2 * q - 1) / q = -Real.log 2 + 1 / q := by field_simp [hq_pos.ne']; ring
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 64) hq64]
    have hhex : Real.exp (-Real.log 2 + 1 / 64) = (1 / 2 : ℝ) * Real.exp (1 / 64) := by
      rw [Real.exp_add, Real.exp_neg, Real.exp_log zero_lt_two]; ring
    have h64 : Real.exp (1 / 64 : ℝ) ≤ 64 / 63 := by
      have := exp_le_inv_one_sub (c := 1 / 64) (by norm_num); norm_num at this; exact this
    have hle : (1 - 1 / q) ^ m ≤ 51 / 100 :=
      (hpow.trans (Real.exp_le_exp.mpr harg)).trans (by rw [hhex]; linarith)
    rw [hp0_eq]; exact hle
  have hp0_lo : (49 / 100 : ℝ) ≤ p0 := by
    have hge1 : Real.exp (-(1 / (q - 1))) ≤ 1 - 1 / q := by
      have h1 : (1 - 1 / q)⁻¹ ≤ Real.exp (1 / (q - 1)) := by
        rw [show (1 - 1 / q)⁻¹ = 1 + 1 / (q - 1) by
          field_simp [hq_pos.ne', (by linarith : q - 1 ≠ 0)]; ring]
        linarith [Real.add_one_le_exp (1 / (q - 1))]
      have h3 := inv_anti₀ (inv_pos.mpr h1q_pos) h1
      rwa [inv_inv, ← Real.exp_neg] at h3
    have hpow : Real.exp (-(m : ℝ) / (q - 1)) ≤ (1 - 1 / q) ^ m := by
      have := pow_le_pow_left₀ (Real.exp_nonneg _) hge1 m
      rw [← Real.exp_natCast_mul] at this
      exact le_trans (le_of_eq (congrArg Real.exp (by ring))) this
    have harg : -Real.log 2 - 7 / 630 ≤ -(m : ℝ) / (q - 1) := by
      have h1 : (m : ℝ) / (q - 1) ≤ Real.log 2 * q / (q - 1) :=
        div_le_div_of_nonneg_right hm_le (by linarith)
      have h2 : Real.log 2 * q / (q - 1) = Real.log 2 + Real.log 2 / (q - 1) := by
        field_simp [(by linarith : q - 1 ≠ 0)]; ring
      have h3 : Real.log 2 / (q - 1) ≤ (7 / 10 : ℝ) / 63 :=
        div_le_div₀ (by norm_num) hlog_hi.le (by norm_num) (by linarith)
      rw [neg_div]; linarith
    have hexp_lo : (49 / 100 : ℝ) ≤ Real.exp (-Real.log 2 - 7 / 630) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log zero_lt_two]
      linarith [mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (-(7 / 630 : ℝ))] :
          (1 - 7 / 630 : ℝ) ≤ Real.exp (-(7 / 630 : ℝ)))
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    rw [hp0_eq]; exact hexp_lo.trans ((Real.exp_le_exp.mpr harg).trans hpow)
  have htail : (1 - (1 / 2 : ℝ) ^ w) ^ (m - w) ≤ 32 / 57 := by
    rw [show (1 - (1 / 2 : ℝ) ^ w) ^ (m - w) = (1 - 1 / q) ^ (m - w) by
      dsimp only [q]; rw [one_div_pow]]
    have hpow := one_sub_inv_pow_le_exp (by linarith : 1 < q) (m - w)
    have hratio : ((w : ℝ) + 1) / q ≤ 7 / 64 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num)]
      have hreal : ((64 * (w + 1) : ℕ) : ℝ) ≤ ((7 * 2 ^ w : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hpow_nat w hw).2
      push_cast at hreal; dsimp only [q]; linarith
    have harg : -((m - w : ℕ) : ℝ) / q ≤ -Real.log 2 + 7 / 64 := by
      rw [Nat.cast_sub hw_le_m]
      have h1 : -((m : ℝ) - (w : ℝ)) / q < -(Real.log 2 * q - 1 - (w : ℝ)) / q :=
        div_lt_div_of_pos_right (by linarith) hq_pos
      have h2 : -(Real.log 2 * q - 1 - (w : ℝ)) / q = -Real.log 2 + ((w : ℝ) + 1) / q := by
        field_simp [hq_pos.ne']; ring
      linarith
    have hhex : Real.exp (-Real.log 2 + 7 / 64) = (1 / 2 : ℝ) * Real.exp (7 / 64) := by
      rw [Real.exp_add, Real.exp_neg, Real.exp_log zero_lt_two, one_div]
    have h57 : Real.exp (7 / 64 : ℝ) ≤ 64 / 57 := by
      have := exp_le_inv_one_sub (c := 7 / 64) (by norm_num); norm_num at this; exact this
    linarith [hpow.trans (Real.exp_le_exp.mpr harg)]
  exact ⟨hw_le_m, hp0_lo, hp0_hi, htail⟩

private lemma expect_prod_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (f : α → ℝ) :
    (𝔼 p : α × β, f p.1) = 𝔼 a : α, f a := by
  rw [Fintype.expect_prod_type]
  exact expect_congr rfl fun a _ => Fintype.expect_const (f a)

/-- Probability that no row in `goodRows` is all-`true`, on coordinates outside `Dstar`. -/
private lemma expect_goodRows_no_all_true {m w : ℕ} (Dstar : Finset (Fin m × Fin w))
    (goodRows : Finset (Fin m)) (hgood : ∀ r ∈ goodRows, ∀ c : Fin w, (r, c) ∉ Dstar) :
    let rest := {e : Fin m × Fin w // e ∉ Dstar}
    𝔼 b : rest → Bool,
        (if ∀ r : goodRows, ∃ c : Fin w, b ⟨(r.val, c), hgood r.val r.property c⟩ = false
         then (1 : ℝ) else 0) =
      (1 - (1 / 2 : ℝ) ^ w) ^ goodRows.card := by
  classical
  intro rest
  let restOther := {p : rest // p.val.1 ∉ goodRows}
  let eB : (rest → Bool) ≃ (goodRows × Fin w → Bool) × (restOther → Bool) :=
    ⟨fun b => (fun q => b ⟨(q.1.val, q.2), hgood q.1.val q.1.property q.2⟩, fun q => b q.val),
     fun p e => if hp : e.val.1 ∈ goodRows then p.1 (⟨e.val.1, hp⟩, e.val.2) else p.2 ⟨e, hp⟩,
     fun b => funext fun e => by
       by_cases hp : e.val.1 ∈ goodRows
       · simp only [hp, ↓reduceDIte]; rfl
       · simp only [hp, ↓reduceDIte],
     fun ⟨u, v⟩ => Prod.ext
       (funext fun ⟨⟨r, hr⟩, c⟩ => by simp [hr])
       (funext fun ⟨p, hp⟩ => by simp [hp])⟩
  have htr := Fintype.expect_equiv eB
    (fun b => if ∀ r : goodRows, ∃ c : Fin w, b ⟨(r.val, c), hgood r.val r.property c⟩ = false
      then (1 : ℝ) else 0)
    (fun q => ∏ r : goodRows, if ∀ c : Fin w, q.1 (r, c) = true then (0 : ℝ) else 1) fun b => by
      dsimp only [eB]
      by_cases hall : ∀ r : goodRows, ∃ c : Fin w,
          b ⟨(r.val, c), hgood r.val r.property c⟩ = false
      · rw [ite_eq_left hall]; symm
        refine prod_eq_one fun r _ => ite_eq_right fun ht => ?_
        obtain ⟨c, hc⟩ := hall r; have := ht c; simp [hc] at this
      · rw [ite_eq_right hall]; push Not at hall
        obtain ⟨r, hrt⟩ := hall
        symm
        exact Finset.prod_eq_zero
          (f := fun r : goodRows =>
            if ∀ c : Fin w, b ⟨(r.val, c), hgood r.val r.property c⟩ = true then (0 : ℝ) else 1)
          (mem_univ r) (ite_eq_left fun c => by cases hx : b ⟨(r.val, c), _⟩ <;> simp_all)
  rw [htr, expect_prod_fst (f := fun a : goodRows × Fin w → Bool =>
    ∏ r : goodRows, if ∀ c : Fin w, a (r, c) = true then (0 : ℝ) else 1)]
  rw [expect_prod_bool_blocks (φ := fun _ u => if ∀ c : Fin w, u c = true then (0 : ℝ) else 1)]
  simp_rw [prob_not_all_true, prod_const, card_univ, Fintype.card_coe]

private lemma card_goodRows_ge {m w : ℕ} (π : Equiv.Perm (Fin m × Fin w)) (rstar : Fin m) :
    let Dstar : Finset (Fin m × Fin w) := univ.image fun c : Fin w => π (rstar, c)
    m - w ≤ (univ.filter fun r : Fin m => ∀ c : Fin w, (r, c) ∉ Dstar).card := by
  classical
  intro Dstar
  have hbad : (univ.filter fun r : Fin m => ∃ c : Fin w, (r, c) ∈ Dstar).card ≤ w := by
    have hsub : (univ.filter fun r : Fin m => ∃ c : Fin w, (r, c) ∈ Dstar) ⊆
        Dstar.image Prod.fst := fun r hr => by
      obtain ⟨c, hc⟩ := (mem_filter.mp hr).2; exact mem_image.mpr ⟨(r, c), hc, rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by
      rw [card_image_of_injective _ fun _ _ h => (Prod.mk.inj (π.injective h)).2, card_univ,
        Fintype.card_fin]))
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (p := fun r => ∀ c : Fin w, (r, c) ∉ Dstar)
  have hrew : univ.filter (fun r : Fin m => ¬ ∀ c : Fin w, (r, c) ∉ Dstar) =
      univ.filter fun r : Fin m => ∃ c : Fin w, (r, c) ∈ Dstar := by
    ext r; simp only [mem_filter, mem_univ, true_and, not_forall, not_not]
  rw [hrew, card_univ, Fintype.card_fin] at hpart; omega

private lemma mono_anti_bool_ind {α : Type*} {P Q : (α → Bool) → Prop} [DecidablePred P]
    [DecidablePred Q]
    (hP : ∀ x y, x ≤ y → P x → P y) (hQ : ∀ x y, x ≤ y → Q y → Q x) :
    Monotone (fun x => if P x then (1 : ℝ) else 0) ∧
      Antitone (fun x => if Q x then (1 : ℝ) else 0) := by
  constructor
  · intro x y hxy; dsimp only; by_cases hx : P x
    · rw [ite_eq_left hx, ite_eq_left (hP x y hxy hx)]
    · rw [ite_eq_right hx]; split_ifs <;> norm_num
  · intro x y hxy; dsimp only; by_cases hy : Q y
    · rw [ite_eq_left hy, ite_eq_left (hQ x y hxy hy)]
    · rw [ite_eq_right hy]; split_ifs <;> norm_num

/-- Conditioning on the first all-`false` block `E_{r*}`: Harris–FKG on the remaining `(m - 1) w`
coordinates bounds `ℙ[Tribes = false ∧ E_{r*}] ≤ ℙ[E_{r*}] · (1 - 2^{-w})^{m - w}`. -/
private lemma prob_tribes_false_and_firstZeroBlock_le {m w : ℕ}
    (π : Equiv.Perm (Fin m × Fin w)) (rstar : Fin m) :
    let E (x : Fin m × Fin w → Bool) : Prop :=
      (∀ c : Fin w, x (π (rstar, c)) = false) ∧
      (∀ r : Fin m, r.val < rstar.val → ∃ c : Fin w, x (π (r, c)) = true)
    (𝔼 x, if tribesGrid m w x = false ∧ E x then (1 : ℝ) else 0) ≤
      (𝔼 x, if E x then (1 : ℝ) else 0) * (1 - (1 / 2 : ℝ) ^ w) ^ (m - w) := by
  classical
  intro E
  let Dstar : Finset (Fin m × Fin w) := univ.image fun c : Fin w => π (rstar, c)
  let goodRows : Finset (Fin m) := univ.filter fun r => ∀ c : Fin w, (r, c) ∉ Dstar
  have hgood_mem : ∀ r ∈ goodRows, ∀ c : Fin w, (r, c) ∉ Dstar := fun _ hr => (mem_filter.mp hr).2
  have hgood_card : m - w ≤ goodRows.card := card_goodRows_ge π rstar
  let rest := {e : Fin m × Fin w // e ∉ Dstar}
  let eSplit : (Fin m × Fin w → Bool) ≃ (Fin w → Bool) × (rest → Bool) :=
    ⟨fun x => (fun c => x (π (rstar, c)), fun p => x p.val),
     fun p e => if he : e ∈ Dstar then p.1 (π.symm e).2 else p.2 ⟨e, he⟩,
     fun x => funext fun e => by
       by_cases he : e ∈ Dstar
       · simp only [he, ↓reduceDIte]; obtain ⟨c, _, rfl⟩ := mem_image.mp he; simp
       · simp only [he, ↓reduceDIte],
     fun ⟨a, b⟩ => Prod.ext (funext fun c => by
       have hc : π (rstar, c) ∈ Dstar := mem_image.mpr ⟨c, mem_univ c, rfl⟩; simp [hc])
       (funext fun ⟨e, he⟩ => by simp [he])⟩
  have hnotD (r : Fin m) (hr : r.val < rstar.val) (c : Fin w) : π (r, c) ∉ Dstar := fun h => by
    obtain ⟨c', _, hc'⟩ := mem_image.mp h
    have hEq := congrArg Fin.val (Prod.mk.inj (π.injective hc')).1; omega
  let A (b : rest → Bool) : ℝ :=
    if ∀ r : Fin m, (hr : r.val < rstar.val) → ∃ c : Fin w, b ⟨π (r, c), hnotD r hr c⟩ = true
    then 1 else 0
  let B (b : rest → Bool) : ℝ :=
    if ∀ r : goodRows, ∃ c : Fin w, b ⟨(r.val, c), hgood_mem r.val r.property c⟩ = false
    then 1 else 0
  obtain ⟨hA_mono, hB_anti⟩ := mono_anti_bool_ind
    (P := fun b : rest → Bool => ∀ r : Fin m, (hr : r.val < rstar.val) →
      ∃ c : Fin w, b ⟨π (r, c), hnotD r hr c⟩ = true)
    (Q := fun b : rest → Bool => ∀ r : goodRows, ∃ c : Fin w,
      b ⟨(r.val, c), hgood_mem r.val r.property c⟩ = false)
    (fun b₁ b₂ hb h1 r hr => by
      obtain ⟨c, hc⟩ := h1 r hr; refine ⟨c, ?_⟩
      cases h2 : b₂ ⟨π (r, c), hnotD r hr c⟩
      · exact absurd (hc ▸ h2 ▸ hb ⟨π (r, c), hnotD r hr c⟩) (show ¬ (true ≤ false) by decide)
      · rfl)
    (fun b₁ b₂ hb h2 r => by
      obtain ⟨c, hc⟩ := h2 r; refine ⟨c, ?_⟩
      cases h1 : b₁ ⟨(r.val, c), hgood_mem r.val r.property c⟩
      · rfl
      · exact absurd (hc ▸ h1 ▸ hb ⟨(r.val, c), hgood_mem r.val r.property c⟩)
          (show ¬ (true ≤ false) by decide))
  have hpt_le (x : Fin m × Fin w → Bool) :
      (if tribesGrid m w x = false ∧ E x then (1 : ℝ) else 0) ≤
        (if ∀ c : Fin w, (eSplit x).1 c = false then (1 : ℝ) else 0) *
          (A (eSplit x).2 * B (eSplit x).2) := by
    by_cases hTE : tribesGrid m w x = false ∧ E x
    · simp only [eSplit, Equiv.coe_fn_mk]
      rw [ite_eq_left hTE, ite_eq_left hTE.2.1]
      have hA1 : A (fun p => x p.val) = 1 := ite_eq_left fun r hr => hTE.2.2 r hr
      have hB1 : B (fun p => x p.val) = 1 := ite_eq_left fun r => by
        have hnt := hTE.1; simp only [tribesGrid, decide_eq_false_iff_not, not_exists, not_forall,
          Bool.not_eq_true] at hnt; exact hnt r.val
      rw [hA1, hB1]; norm_num
    · rw [ite_eq_right hTE]
      exact mul_nonneg (by split_ifs <;> norm_num)
        (mul_nonneg (by dsimp only [A]; split_ifs <;> norm_num)
          (by dsimp only [B]; split_ifs <;> norm_num))
  have hE_eq (x : Fin m × Fin w → Bool) :
      (if E x then (1 : ℝ) else 0) =
        (if ∀ c : Fin w, (eSplit x).1 c = false then (1 : ℝ) else 0) * A (eSplit x).2 := by
    simp only [eSplit, Equiv.coe_fn_mk, A]
    by_cases hE : E x
    · rw [ite_eq_left hE, ite_eq_left hE.1, one_mul]; exact (ite_eq_left hE.2).symm
    · rw [ite_eq_right hE]; by_cases h1 : ∀ c, x (π (rstar, c)) = false
      · rw [ite_eq_left h1, one_mul]; symm; exact ite_eq_right fun h2 => hE ⟨h1, h2⟩
      · rw [ite_eq_right h1, zero_mul]
  have h1 := Finset.expect_le_expect (s := univ) fun x _ => hpt_le x
  have htr1 := Fintype.expect_equiv eSplit
    (fun x => (if ∀ c : Fin w, (eSplit x).1 c = false then (1 : ℝ) else 0) *
      (A (eSplit x).2 * B (eSplit x).2))
    (fun p => (if ∀ c : Fin w, p.1 c = false then (1 : ℝ) else 0) * (A p.2 * B p.2)) fun _ => rfl
  have htr2 := Fintype.expect_equiv eSplit (fun x => if E x then (1 : ℝ) else 0)
    (fun p => (if ∀ c : Fin w, p.1 c = false then (1 : ℝ) else 0) * A p.2) fun x => hE_eq x
  rw [htr1, Fintype.expect_prod_type] at h1; rw [htr2, Fintype.expect_prod_type]
  have hfac (φ : (rest → Bool) → ℝ) :
      (𝔼 a : Fin w → Bool, 𝔼 b : rest → Bool,
        (if ∀ c : Fin w, a c = false then (1 : ℝ) else 0) * φ b) =
      (𝔼 a : Fin w → Bool, if ∀ c : Fin w, a c = false then (1 : ℝ) else 0) *
        (𝔼 b : rest → Bool, φ b) := by simp_rw [← mul_expect, ← expect_mul]
  rw [hfac fun b => A b * B b] at h1; rw [hfac A]
  have hB_exp : 𝔼 b : rest → Bool, B b = (1 - (1 / 2 : ℝ) ^ w) ^ goodRows.card :=
    expect_goodRows_no_all_true Dstar goodRows hgood_mem
  have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ w := by positivity
  have hhalf1 : (1 / 2 : ℝ) ^ w ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hpow : (1 - (1 / 2 : ℝ) ^ w) ^ goodRows.card ≤ (1 - (1 / 2 : ℝ) ^ w) ^ (m - w) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hgood_card
  have hfkg := harris_fkg_bool_antitone hA_mono hB_anti; rw [hB_exp] at hfkg
  have hc_nn : 0 ≤ 𝔼 a : Fin w → Bool, if ∀ c : Fin w, a c = false then (1 : ℝ) else 0 :=
    expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have hA_nn : 0 ≤ 𝔼 b : rest → Bool, A b :=
    expect_nonneg fun _ _ => by dsimp only [A]; split_ifs <;> norm_num
  exact h1.trans ((mul_le_mul_of_nonneg_left
    (hfkg.trans (mul_le_mul_of_nonneg_left hpow hA_nn)) hc_nn).trans_eq (mul_assoc _ _ _).symm)

private lemma dualTribes_false_firstZero_partition {m w : ℕ}
    (π : Equiv.Perm (Fin m × Fin w)) (x : Fin m × Fin w → Bool) :
    (if dualTribesPerm π x = false then (1 : ℝ) else 0) =
      ∑ rstar : Fin m,
        if (∀ c : Fin w, x (π (rstar, c)) = false) ∧
          (∀ r : Fin m, r.val < rstar.val → ∃ c : Fin w, x (π (r, c)) = true)
        then (1 : ℝ) else 0 := by
  classical
  by_cases hD : dualTribesPerm π x = false
  · rw [ite_eq_left hD]
    have hex : ∃ r : Fin m, ∀ c : Fin w, x (π (r, c)) = false := by simpa [dualTribesPerm] using hD
    let S := univ.filter fun r : Fin m => ∀ c : Fin w, x (π (r, c)) = false
    have hSne : S.Nonempty := by obtain ⟨r, hr⟩ := hex; exact ⟨r, mem_filter.mpr ⟨mem_univ r, hr⟩⟩
    let r0 := S.min' hSne
    have hr0 : (∀ c : Fin w, x (π (r0, c)) = false) ∧
        (∀ r : Fin m, r.val < r0.val → ∃ c : Fin w, x (π (r, c)) = true) :=
      ⟨(mem_filter.mp (min'_mem S hSne)).2, fun r hr => by
        by_contra hnot; push Not at hnot
        have hmem : r ∈ S := mem_filter.mpr
          ⟨mem_univ r, fun c => by cases hx : x (π (r, c)) <;> simp_all⟩
        exact absurd hr (not_lt.mpr (Finset.min'_le S r hmem))⟩
    rw [sum_eq_single r0]
    · exact (ite_eq_left hr0).symm
    · intro r _ hne; refine ite_eq_right fun hr => hne ?_
      apply Fin.ext; by_contra hval
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · obtain ⟨c, hc⟩ := hr0.2 r hlt; have := hr.1 c; simp [hc] at this
      · obtain ⟨c, hc⟩ := hr.2 r0 hgt; have := hr0.1 c; simp [hc] at this
    · intro h; exact absurd (mem_univ _) h
  · rw [ite_eq_right hD]; symm
    refine sum_eq_zero fun r _ => ite_eq_right fun hr => hD ?_
    simp only [dualTribesPerm, decide_eq_false_iff_not, not_forall, not_exists]
    exact ⟨r, fun c => by simp [hr.1 c]⟩

/-- **Universal Harris–FKG Mass Bounds for `G_π`.**
For every `w ≥ 6`, `m = ⌊(ln 2) 2^w⌋`, and every `π : Equiv.Perm (Fin m × Fin w)`,
`0.24 ≤ ℙ[G_π = true]` and `0.20 ≤ ℙ[Tribes = false ∧ DualTribes_π = true]`. -/
theorem universal_konig_anticorr_mass_bounds {w : ℕ} (hw : 6 ≤ w)
    (π : Equiv.Perm (Fin (Nat.floor (Real.log 2 * (2 : ℝ) ^ w)) × Fin w)) :
    let m := Nat.floor (Real.log 2 * (2 : ℝ) ^ w)
    (24 / 100 : ℝ) ≤ (𝔼 x, if tribesAndDualTribes π x = true then (1 : ℝ) else 0) ∧
    (20 / 100 : ℝ) ≤
      (𝔼 x, if tribesGrid m w x = false ∧ dualTribesPerm π x = true then (1 : ℝ) else 0) := by
  classical
  intro m
  obtain ⟨_, hp0_lo, hp0_hi, htail⟩ := tribes_params_bounds hw
  set p0 : ℝ := (1 - (1 / 2 : ℝ) ^ w) ^ m
  have hT_mono : Monotone fun x : Fin m × Fin w → Bool =>
      if tribesGrid m w x = true then (1 : ℝ) else 0 :=
    (mono_anti_bool_ind (P := fun x => tribesGrid m w x = true) (Q := fun _ => True)
      (fun x y hxy hx => by
        simp only [tribesGrid, decide_eq_true_eq] at hx ⊢
        obtain ⟨r, hr⟩ := hx; refine ⟨r, fun c => ?_⟩
        cases hyc : y (r, c)
        · exact absurd (hr c ▸ hyc ▸ hxy (r, c)) (show ¬ (true ≤ false) by decide)
        · rfl) (fun _ _ _ h => h)).1
  have hD_mono : Monotone fun x : Fin m × Fin w → Bool =>
      if dualTribesPerm π x = true then (1 : ℝ) else 0 :=
    (mono_anti_bool_ind (P := fun x => dualTribesPerm π x = true) (Q := fun _ => True)
      (fun x y hxy hx => by
        simp only [dualTribesPerm, decide_eq_true_eq] at hx ⊢
        intro r'; obtain ⟨c, hc⟩ := hx r'; refine ⟨c, ?_⟩
        cases hyc : y (π (r', c))
        · exact absurd (hc ▸ hyc ▸ hxy (π (r', c))) (show ¬ (true ≤ false) by decide)
        · rfl) (fun _ _ _ h => h)).1
  have hT_true : (𝔼 x : Fin m × Fin w → Bool, if tribesGrid m w x = true then (1 : ℝ) else 0) =
      1 - p0 := by
    have hpt (x : Fin m × Fin w → Bool) :
        (if tribesGrid m w x = true then (1 : ℝ) else 0) =
          1 - if tribesGrid m w x = false then (1 : ℝ) else 0 := by
      cases tribesGrid m w x <;> norm_num
    simp_rw [hpt, expect_sub_distrib, Fintype.expect_const, prob_tribesGrid_false]; rfl
  constructor
  · have hprod_eq (x : Fin m × Fin w → Bool) :
        (if tribesAndDualTribes π x = true then (1 : ℝ) else 0) =
          (if tribesGrid m w x = true then (1 : ℝ) else 0) *
            (if dualTribesPerm π x = true then (1 : ℝ) else 0) := by
      dsimp only [tribesAndDualTribes, m]
      by_cases h1 : tribesGrid (Nat.floor (Real.log 2 * (2 : ℝ) ^ w)) w x = true <;>
        by_cases h2 : dualTribesPerm π x = true <;> simp [h1, h2]
    simp_rw [hprod_eq]
    have hfkg := harris_fkg_bool hT_mono hD_mono
    rw [hT_true, prob_dualTribesPerm_true] at hfkg; nlinarith
  · let E (rstar : Fin m) (x : Fin m × Fin w → Bool) : Prop :=
      (∀ c : Fin w, x (π (rstar, c)) = false) ∧
      (∀ r : Fin m, r.val < rstar.val → ∃ c : Fin w, x (π (r, c)) = true)
    have hsplit_T (x : Fin m × Fin w → Bool) :
        (if tribesGrid m w x = false then (1 : ℝ) else 0) =
          (if tribesGrid m w x = false ∧ dualTribesPerm π x = true then (1 : ℝ) else 0) +
            ∑ rstar : Fin m, if tribesGrid m w x = false ∧ E rstar x then (1 : ℝ) else 0 := by
      cases hT : tribesGrid m w x
      · simp only [true_and, ↓reduceIte]
        have hp := dualTribes_false_firstZero_partition π x
        cases hD : dualTribesPerm π x
        · simp only [hD, Bool.false_eq_true, ↓reduceIte, zero_add] at hp ⊢; exact hp
        · simp only [hD, Bool.true_eq_false, ↓reduceIte] at hp ⊢; linarith
      · simp
    have hexp_T := congrArg (fun φ : (Fin m × Fin w → Bool) → ℝ => 𝔼 x, φ x) (funext hsplit_T)
    rw [prob_tribesGrid_false, expect_add_distrib, expect_sum_comm] at hexp_T
    have hsum_le : ∑ rstar : Fin m,
        (𝔼 x, if tribesGrid m w x = false ∧ E rstar x then (1 : ℝ) else 0) ≤
        (1 - p0) * (32 / 57 : ℝ) := by
      calc ∑ rstar : Fin m, (𝔼 x, if tribesGrid m w x = false ∧ E rstar x then (1 : ℝ) else 0)
          ≤ ∑ rstar : Fin m, (𝔼 x, if E rstar x then (1 : ℝ) else 0) *
              (1 - (1 / 2 : ℝ) ^ w) ^ (m - w) :=
            sum_le_sum fun rstar _ => prob_tribes_false_and_firstZeroBlock_le π rstar
        _ = (∑ rstar : Fin m, 𝔼 x, if E rstar x then (1 : ℝ) else 0) *
              (1 - (1 / 2 : ℝ) ^ w) ^ (m - w) := (sum_mul _ _ _).symm
        _ = (1 - p0) * (1 - (1 / 2 : ℝ) ^ w) ^ (m - w) := by
            congr 1; rw [← expect_sum_comm]
            have hsum_eq : (fun x => ∑ rstar : Fin m, if E rstar x then (1 : ℝ) else 0) =
                fun x => 1 - if dualTribesPerm π x = true then (1 : ℝ) else 0 := funext fun x => by
              rw [← dualTribes_false_firstZero_partition π x]
              cases dualTribesPerm π x <;> norm_num
            rw [hsum_eq, expect_sub_distrib, Fintype.expect_const, prob_dualTribesPerm_true]
        _ ≤ (1 - p0) * (32 / 57 : ℝ) := mul_le_mul_of_nonneg_left htail (by linarith)
    linarith

/-! ### Universal König Anti-Correlation -/

private lemma sum_range_half_pow (k : ℕ) :
    ∑ i ∈ range k, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring

/-- Exact probability that cell `e` is the first `true` cell in its color-ordered block `D_{r'}`. -/
private lemma prob_first_true_in_perm_block {m w : ℕ} (π : Equiv.Perm (Fin m × Fin w))
    (col : Fin m × Fin w → Fin w) (hcol : ∀ r', Bijective fun c => col (π (r', c)))
    (e : Fin m × Fin w) :
    let r' := (π.symm e).1
    (𝔼 x : Fin m × Fin w → Bool,
        if x e = true ∧ ∀ c : Fin w, (col (π (r', c))).val < (col e).val → x (π (r', c)) = false
        then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) ^ ((col e).val + 1) := by
  classical
  intro r'
  let S : Finset (Fin m × Fin w) := insert e
    ((univ.filter fun c : Fin w => (col (π (r', c))).val < (col e).val).image fun c => π (r', c))
  have he_not : e ∉ (univ.filter fun c : Fin w => (col (π (r', c))).val < (col e).val).image
      fun c => π (r', c) := by
    intro h; obtain ⟨c, hc, hce⟩ := mem_image.mp h
    have := (mem_filter.mp hc).2; rw [hce] at this; omega
  have hScard : S.card = (col e).val + 1 := by
    rw [card_insert_of_notMem he_not, card_image_of_injective _ fun _ _ h =>
      (Prod.mk.inj (π.injective h)).2]
    let eCol : Fin w ≃ Fin w := Equiv.ofBijective (fun c => col (π (r', c))) (hcol r')
    have hbij : (univ.filter fun c : Fin w => (col (π (r', c))).val < (col e).val).card =
        (univ.filter fun k : Fin w => k.val < (col e).val).card := by
      refine Finset.card_bij (fun c _ => eCol c) (fun c hc => ?_)
        (fun _ _ _ _ h => eCol.injective h) (fun k hk => ?_)
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩
      · refine ⟨eCol.symm k, mem_filter.mpr ⟨mem_univ _, ?_⟩, eCol.apply_symm_apply k⟩
        have hlt : k.val < (col e).val := (mem_filter.mp hk).2
        have hback : col (π (r', eCol.symm k)) = k := eCol.apply_symm_apply k
        rw [hback]; exact hlt
    rw [hbij]
    have himg : (univ.filter fun k : Fin w => k.val < (col e).val).image Fin.val =
        range (col e).val := by
      ext n; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
      exact ⟨fun ⟨k, hk, hkn⟩ => hkn ▸ hk, fun hn => ⟨⟨n, lt_trans hn (col e).isLt⟩, hn, rfl⟩⟩
    rw [← card_image_of_injective _ Fin.val_injective, himg, card_range]
  let target (p : S) : Bool := if p.val = e then true else false
  let eSplit : (Fin m × Fin w → Bool) ≃ (S → Bool) × ({p : Fin m × Fin w // p ∉ S} → Bool) :=
    ⟨fun x => (fun p => x p.val, fun p => x p.val),
     fun p q => if hq : q ∈ S then p.1 ⟨q, hq⟩ else p.2 ⟨q, hq⟩,
     fun x => funext fun q => by by_cases hq : q ∈ S <;> simp [hq],
     fun ⟨a, b⟩ => Prod.ext (funext fun ⟨q, hq⟩ => by simp [hq])
       (funext fun ⟨q, hq⟩ => by simp [hq])⟩
  have htr := Fintype.expect_equiv eSplit
    (fun x => if x e = true ∧ ∀ c : Fin w, (col (π (r', c))).val < (col e).val →
      x (π (r', c)) = false then (1 : ℝ) else 0)
    (fun q => if q.1 = target then (1 : ℝ) else 0) fun x => by
      have hiff : (x e = true ∧ ∀ c : Fin w, (col (π (r', c))).val < (col e).val →
          x (π (r', c)) = false) ↔ (eSplit x).1 = target := by
        constructor
        · rintro ⟨hxe, hall⟩; funext ⟨p, hp⟩; simp only [eSplit, target]
          rcases mem_insert.mp hp with rfl | hp'
          · simp [hxe]
          · obtain ⟨c, hc, rfl⟩ := mem_image.mp hp'
            have hne : π (r', c) ≠ e := fun h0 => he_not (h0 ▸ hp')
            rw [ite_eq_right hne]; exact hall c (mem_filter.mp hc).2
        · intro hq
          refine ⟨?_, fun c hc => ?_⟩
          · have := congrFun hq ⟨e, mem_insert_self e _⟩; simpa [eSplit, target] using this
          · have hmem : π (r', c) ∈ S :=
              mem_insert_of_mem (mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hc⟩, rfl⟩)
            have hne : π (r', c) ≠ e := fun h0 => by rw [h0] at hc; omega
            have := congrFun hq ⟨π (r', c), hmem⟩; simpa [eSplit, target, hne] using this
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
  rw [htr, expect_prod_fst (f := fun a => if a = target then (1 : ℝ) else 0)]
  rw [expect_eq_sum_div_card, sum_eq_single target]
  · simp only [↓reduceIte, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hScard,
      Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow]
  · intro a _ ha; exact ite_eq_right ha
  · intro h; exact absurd (mem_univ _) h

/-- Exact probability that cell `e` is the largest-color `false` cell in its row `R_r`. -/
private lemma prob_last_false_in_row {m w : ℕ}
    (col : Fin m × Fin w → Fin w) (hcol : ∀ r, Bijective fun c => col (r, c))
    (e : Fin m × Fin w) :
    (𝔼 y : Fin m × Fin w → Bool,
        if y e = false ∧ ∀ c : Fin w, (col e).val < (col (e.1, c)).val → y (e.1, c) = true
        then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) ^ (w - (col e).val) := by
  let revCol (p : Fin m × Fin w) : Fin w := ⟨w - 1 - (col p).val, by have := (col p).isLt; omega⟩
  have hrev_bij (r : Fin m) : Bijective fun c : Fin w => revCol (r, c) := by
    refine Finite.injective_iff_bijective.mp fun c₁ c₂ h => (hcol r).1 ?_
    apply Fin.ext
    have hv : w - 1 - (col (r, c₁)).val = w - 1 - (col (r, c₂)).val := congrArg Fin.val h
    have h1 : (col (r, c₁)).val < w := (col (r, c₁)).isLt
    have h2 : (col (r, c₂)).val < w := (col (r, c₂)).isLt
    dsimp only; omega
  let flip : (Fin m × Fin w → Bool) ≃ (Fin m × Fin w → Bool) :=
    ⟨fun y p => !y p, fun y p => !y p, fun y => funext fun p => Bool.not_not _,
     fun y => funext fun p => Bool.not_not _⟩
  have htr := Fintype.expect_equiv flip
    (fun y => if y e = false ∧ ∀ c : Fin w, (col e).val < (col (e.1, c)).val → y (e.1, c) = true
      then (1 : ℝ) else 0)
    (fun x => if x e = true ∧ ∀ c : Fin w, (revCol (e.1, c)).val < (revCol e).val →
      x (e.1, c) = false then (1 : ℝ) else 0) fun y => by
      have hlt (c : Fin w) : (col e).val < (col (e.1, c)).val ↔
          (revCol (e.1, c)).val < (revCol e).val := by
        change (col e).val < (col (e.1, c)).val ↔ w - 1 - (col (e.1, c)).val < w - 1 - (col e).val
        have := (col e).isLt; have := (col (e.1, c)).isLt; omega
      have hiff : (y e = false ∧ ∀ c : Fin w, (col e).val < (col (e.1, c)).val →
            y (e.1, c) = true) ↔
          ((flip y) e = true ∧ ∀ c : Fin w, (revCol (e.1, c)).val < (revCol e).val →
            (flip y) (e.1, c) = false) := by
        change (y e = false ∧ ∀ c : Fin w, (col e).val < (col (e.1, c)).val → y (e.1, c) = true) ↔
          ((!(y e)) = true ∧ ∀ c : Fin w, (revCol (e.1, c)).val < (revCol e).val →
            (!(y (e.1, c))) = false)
        simp only [Bool.not_eq_true', Bool.not_eq_false', hlt]
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
  rw [htr]
  have h1 := prob_first_true_in_perm_block (Equiv.refl (Fin m × Fin w)) revCol hrev_bij e
  simp only [Equiv.refl_symm, Equiv.refl_apply] at h1
  have hpow : (1 / 2 : ℝ) ^ ((revCol e).val + 1) = (1 / 2 : ℝ) ^ (w - (col e).val) := by
    congr 1; change w - 1 - (col e).val + 1 = w - (col e).val; have := (col e).isLt; omega
  rw [← hpow, ← h1]
  exact expect_congr rfl fun _ _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- Validity of the König-colored certificates `(lam, nu)` separating `U` from `Z`. -/
private lemma konig_certs_valid {m w : ℕ} (π : Equiv.Perm (Fin m × Fin w))
    (col : Fin m × Fin w → Fin w)
    (x y : Fin m × Fin w → Bool)
    (hx : tribesAndDualTribes π x = true) (hy : tribesAndDualTribes π y = false) :
    let lamBase (z : Fin m × Fin w → Bool) (e : Fin m × Fin w) : ℝ :=
      if z e = true ∧ ∀ c : Fin w, (col (π ((π.symm e).1, c))).val < (col e).val →
        z (π ((π.symm e).1, c)) = false then 1 else 0
    let lamExtra (z : Fin m × Fin w → Bool) (e : Fin m × Fin w) : ℝ :=
      if h : (univ.filter fun r : Fin m => ∀ c : Fin w, z (r, c) = true).Nonempty then
        if e.1 = (univ.filter fun r : Fin m => ∀ c : Fin w, z (r, c) = true).min' h then 1 else 0
      else 0
    let nuBase (z : Fin m × Fin w → Bool) (e : Fin m × Fin w) : ℝ :=
      if z e = false ∧ ∀ c : Fin w, (col e).val < (col (e.1, c)).val → z (e.1, c) = true
      then 1 else 0
    let nuExtra (z : Fin m × Fin w → Bool) (e : Fin m × Fin w) : ℝ :=
      if h : (univ.filter fun r' : Fin m => ∀ c : Fin w, z (π (r', c)) = false).Nonempty then
        if (π.symm e).1 =
            (univ.filter fun r' : Fin m => ∀ c : Fin w, z (π (r', c)) = false).min' h
        then 1 else 0
      else 0
    1 ≤ ∑ e with x e ≠ y e, (lamBase x e + lamExtra x e) ∧
    1 ≤ ∑ e with x e ≠ y e, (if dualTribesPerm π y = true then nuBase y e else nuExtra y e) := by
  classical
  intro lamBase lamExtra nuBase nuExtra
  have hlam_nn (e : Fin m × Fin w) : 0 ≤ lamBase x e + lamExtra x e :=
    add_nonneg (by dsimp only [lamBase]; split_ifs <;> norm_num)
      (by dsimp only [lamExtra]; split_ifs <;> norm_num)
  have hnu_nn (e : Fin m × Fin w) :
      0 ≤ (if dualTribesPerm π y = true then nuBase y e else nuExtra y e) := by
    dsimp only [nuBase, nuExtra]; split_ifs <;> norm_num
  have hxT : tribesGrid m w x = true := ((Bool.and_eq_true _ _).mp hx).1
  have hxD : dualTribesPerm π x = true := ((Bool.and_eq_true _ _).mp hx).2
  have hSrow : (univ.filter fun r : Fin m => ∀ c : Fin w, x (r, c) = true).Nonempty := by
    simp only [tribesGrid, decide_eq_true_eq] at hxT
    obtain ⟨r, hr⟩ := hxT; exact ⟨r, mem_filter.mpr ⟨mem_univ r, hr⟩⟩
  constructor
  · by_cases hyT : tribesGrid m w y = false
    · let r0 := (univ.filter fun r : Fin m => ∀ c : Fin w, x (r, c) = true).min' hSrow
      have hr0x : ∀ c : Fin w, x (r0, c) = true := (mem_filter.mp (min'_mem _ hSrow)).2
      simp only [tribesGrid, decide_eq_false_iff_not, not_exists, not_forall,
        Bool.not_eq_true] at hyT
      obtain ⟨c0, hc0⟩ := hyT r0
      have hne : x (r0, c0) ≠ y (r0, c0) := by rw [hr0x c0, hc0]; decide
      have h1 : 1 ≤ lamBase x (r0, c0) + lamExtra x (r0, c0) := by
        have hb : 0 ≤ lamBase x (r0, c0) := by dsimp only [lamBase]; split_ifs <;> norm_num
        have he : lamExtra x (r0, c0) = 1 := by simp [lamExtra, hSrow, r0]
        linarith
      exact h1.trans (single_le_sum (fun e _ => hlam_nn e) (mem_filter.mpr ⟨mem_univ _, hne⟩))
    · have hyD : dualTribesPerm π y = false := by
        cases h1 : tribesGrid m w y <;> cases h2 : dualTribesPerm π y <;>
          simp_all [tribesAndDualTribes]
      simp only [dualTribesPerm, decide_eq_false_iff_not, not_forall, not_exists,
        Bool.not_eq_true] at hyD
      obtain ⟨r', hr'y⟩ := hyD
      simp only [dualTribesPerm, decide_eq_true_eq] at hxD
      let Tblk := (univ.filter fun c : Fin w => x (π (r', c)) = true).image fun c => col (π (r', c))
      have hTne : Tblk.Nonempty := by
        obtain ⟨c, hc⟩ := hxD r'
        exact ⟨col (π (r', c)), mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hc⟩, rfl⟩⟩
      obtain ⟨c0, hc0_mem, hc0_eq⟩ := mem_image.mp (min'_mem Tblk hTne)
      have hc0x : x (π (r', c0)) = true := (mem_filter.mp hc0_mem).2
      have hne : x (π (r', c0)) ≠ y (π (r', c0)) := by rw [hc0x, hr'y c0]; decide
      have h1 : 1 ≤ lamBase x (π (r', c0)) + lamExtra x (π (r', c0)) := by
        have he : 0 ≤ lamExtra x (π (r', c0)) := by dsimp only [lamExtra]; split_ifs <;> norm_num
        have hb : lamBase x (π (r', c0)) = 1 := by
          refine ite_eq_left ⟨hc0x, fun c hc => ?_⟩
          rw [Equiv.symm_apply_apply] at hc ⊢
          by_contra hnt; have hct : x (π (r', c)) = true := by cases h : x (π (r', c)) <;> simp_all
          have hle := min'_le Tblk (col (π (r', c)))
            (mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hct⟩, rfl⟩)
          rw [← hc0_eq] at hle; exact absurd hc (not_lt.mpr hle)
        linarith
      exact h1.trans (single_le_sum (fun e _ => hlam_nn e) (mem_filter.mpr ⟨mem_univ _, hne⟩))
  · by_cases hyD : dualTribesPerm π y = true
    · have hyT : tribesGrid m w y = false := by
        cases h1 : tribesGrid m w y <;> simp_all [tribesAndDualTribes]
      obtain ⟨r0, hr0⟩ := hSrow; have hr0x := (mem_filter.mp hr0).2
      simp only [tribesGrid, decide_eq_false_iff_not, not_exists, not_forall,
        Bool.not_eq_true] at hyT
      let Trow := (univ.filter fun c : Fin w => y (r0, c) = false).image fun c => col (r0, c)
      have hTne : Trow.Nonempty := by
        obtain ⟨c, hc⟩ := hyT r0
        exact ⟨col (r0, c), mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hc⟩, rfl⟩⟩
      obtain ⟨c0, hc0_mem, hc0_eq⟩ := mem_image.mp (max'_mem Trow hTne)
      have hc0y : y (r0, c0) = false := (mem_filter.mp hc0_mem).2
      have hne : x (r0, c0) ≠ y (r0, c0) := by rw [hr0x c0, hc0y]; decide
      have h1 : 1 ≤ (if dualTribesPerm π y = true then nuBase y (r0, c0)
          else nuExtra y (r0, c0)) := by
        rw [ite_eq_left hyD]
        refine le_of_eq (ite_eq_left ⟨hc0y, fun c hc => ?_⟩).symm
        by_contra hnf; have hcf : y (r0, c) = false := by cases h : y (r0, c) <;> simp_all
        have hle := le_max' Trow (col (r0, c))
          (mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hcf⟩, rfl⟩)
        rw [← hc0_eq] at hle; exact absurd hc (not_lt.mpr hle)
      exact h1.trans (single_le_sum (fun e _ => hnu_nn e) (mem_filter.mpr ⟨mem_univ _, hne⟩))
    · have hSblk : (univ.filter fun r' : Fin m => ∀ c : Fin w, y (π (r', c)) = false).Nonempty := by
        have hyDf : dualTribesPerm π y = false := by cases h : dualTribesPerm π y <;> simp_all
        simp only [dualTribesPerm, decide_eq_false_iff_not, not_forall, not_exists,
          Bool.not_eq_true] at hyDf
        obtain ⟨r', hr'⟩ := hyDf; exact ⟨r', mem_filter.mpr ⟨mem_univ r', hr'⟩⟩
      let r'0 := (univ.filter fun r' : Fin m => ∀ c : Fin w, y (π (r', c)) = false).min' hSblk
      have hr'0y : ∀ c : Fin w, y (π (r'0, c)) = false := (mem_filter.mp (min'_mem _ hSblk)).2
      simp only [dualTribesPerm, decide_eq_true_eq] at hxD
      obtain ⟨c0, hc0x⟩ := hxD r'0
      have hne : x (π (r'0, c0)) ≠ y (π (r'0, c0)) := by rw [hc0x, hr'0y c0]; decide
      have h1 : 1 ≤ (if dualTribesPerm π y = true then nuBase y (π (r'0, c0))
          else nuExtra y (π (r'0, c0))) := by
        rw [ite_eq_right hyD]; simp [nuExtra, hSblk, r'0]
      exact h1.trans (single_le_sum (fun e _ => hnu_nn e) (mem_filter.mpr ⟨mem_univ _, hne⟩))

/-- Combining marginal upper bounds via Cauchy–Schwarz yields the universal König anti-correlation
upper bound `m w 2^(-(w + 1) / 2) + 3 √(m w)`. -/
private lemma konig_anticorr_combine {m w : ℕ} (hw_le_m : w ≤ m)
    (π : Equiv.Perm (Fin m × Fin w)) (col : Fin m × Fin w → Fin w)
    (hcol_row : ∀ r, Bijective fun c => col (r, c))
    (hcol_blk : ∀ r', Bijective fun c => col (π (r', c)))
    (u v du dv : Fin m × Fin w → ℝ)
    (hv_nn : ∀ e, 0 ≤ v e) (hdu_nn : ∀ e, 0 ≤ du e) (hdv_nn : ∀ e, 0 ≤ dv e)
    (hu_le : ∀ e, u e ≤ (1 / 2 : ℝ) ^ ((col e).val + 1) + du e)
    (hv_le : ∀ e, v e ≤ (1 / 2 : ℝ) ^ (w - (col e).val) + dv e)
    (hsum_du : ∑ e, du e ≤ (w : ℝ)) (hsum_dv : ∑ e, dv e ≤ (w : ℝ)) :
    ∑ e : Fin m × Fin w, Real.sqrt (u e * v e) ≤
      (m : ℝ) * (w : ℝ) * (2 : ℝ) ^ (-(((w : ℝ) + 1) / 2)) + 3 * Real.sqrt ((m : ℝ) * (w : ℝ)) := by
  let a (e : Fin m × Fin w) : ℝ := (1 / 2 : ℝ) ^ ((col e).val + 1)
  let b (e : Fin m × Fin w) : ℝ := (1 / 2 : ℝ) ^ (w - (col e).val)
  have hsum_a : ∑ e : Fin m × Fin w, a e ≤ (m : ℝ) := by
    rw [← Fintype.sum_equiv π (fun p => a (π p)) a fun _ => rfl, Fintype.sum_prod_type]
    calc ∑ r' : Fin m, ∑ c : Fin w, a (π (r', c))
        ≤ ∑ _r' : Fin m, (1 : ℝ) := by
          refine sum_le_sum fun r' _ => ?_
          let eCol : Fin w ≃ Fin w := Equiv.ofBijective (fun c => col (π (r', c))) (hcol_blk r')
          rw [Fintype.sum_equiv eCol (fun c => a (π (r', c)))
            (fun k : Fin w => (1 / 2 : ℝ) ^ (k.val + 1)) fun _ => rfl,
            Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ (k + 1)) w, sum_range_half_pow]
          linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) w]
      _ = (m : ℝ) := by simp
  have hsum_b : ∑ e : Fin m × Fin w, b e ≤ (m : ℝ) := by
    rw [Fintype.sum_prod_type]
    calc ∑ r : Fin m, ∑ c : Fin w, b (r, c)
        ≤ ∑ _r : Fin m, (1 : ℝ) := by
          refine sum_le_sum fun r _ => ?_
          let eCol : Fin w ≃ Fin w := Equiv.ofBijective (fun c => col (r, c)) (hcol_row r)
          let rev : Fin w ≃ Fin w := Equiv.ofBijective
            (fun k : Fin w => ⟨w - 1 - k.val, by have := k.isLt; omega⟩)
            (Finite.injective_iff_bijective.mp fun k₁ k₂ h => Fin.ext (by
              have hv : w - 1 - k₁.val = w - 1 - k₂.val := congrArg Fin.val h
              have := k₁.isLt; have := k₂.isLt; omega))
          rw [Fintype.sum_equiv eCol (fun c => b (r, c))
            (fun k : Fin w => (1 / 2 : ℝ) ^ (w - k.val)) fun _ => rfl,
            Fintype.sum_equiv rev (fun k => (1 / 2 : ℝ) ^ (w - k.val))
            (fun k : Fin w => (1 / 2 : ℝ) ^ (k.val + 1)) fun k => by
              congr 1; change w - k.val = w - 1 - k.val + 1; have := k.isLt; omega,
            Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ (k + 1)) w, sum_range_half_pow]
          linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) w]
      _ = (m : ℝ) := by simp
  have hsqrt_split (p q r s : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
      Real.sqrt ((p + q) * (r + s)) ≤
        Real.sqrt (p * r) + Real.sqrt (p * s) + Real.sqrt (q * r) + Real.sqrt (q * s) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [Real.sq_sqrt (mul_nonneg hp hr), Real.sq_sqrt (mul_nonneg hp hs),
      Real.sq_sqrt (mul_nonneg hq hr), Real.sq_sqrt (mul_nonneg hq hs),
      Real.sqrt_nonneg (p * r), Real.sqrt_nonneg (p * s),
      Real.sqrt_nonneg (q * r), Real.sqrt_nonneg (q * s)]
  have hcs (f g : Fin m × Fin w → ℝ) (hf : ∀ e, 0 ≤ f e) (hg : ∀ e, 0 ≤ g e) :
      ∑ e : Fin m × Fin w, Real.sqrt (f e * g e) ≤ Real.sqrt ((∑ e, f e) * (∑ e, g e)) := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m × Fin w))
      (fun e => Real.sqrt (f e)) (fun e => Real.sqrt (g e))
    simp_rw [← Real.sqrt_mul (hf _), Real.sq_sqrt (hf _), Real.sq_sqrt (hg _)] at h
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _)
      (h.trans_eq (Real.sq_sqrt (mul_nonneg (sum_nonneg fun e _ => hf e)
        (sum_nonneg fun e _ => hg e))).symm)
  have hab_pt (e : Fin m × Fin w) : Real.sqrt (a e * b e) = (2 : ℝ) ^ (-(((w : ℝ) + 1) / 2)) := by
    dsimp only [a, b]
    rw [← pow_add, show (col e).val + 1 + (w - (col e).val) = w + 1 by have := (col e).isLt; omega,
      one_div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ), one_div,
      ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two]
    congr 1; push_cast; ring
  have hstep1 : ∑ e : Fin m × Fin w, Real.sqrt (u e * v e) ≤
      (∑ e, Real.sqrt (a e * b e)) + (∑ e, Real.sqrt (a e * dv e)) +
        (∑ e, Real.sqrt (du e * b e)) + (∑ e, Real.sqrt (du e * dv e)) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    exact (Real.sqrt_le_sqrt (mul_le_mul (hu_le e) (hv_le e) (hv_nn e)
      (add_nonneg (by positivity) (hdu_nn e)))).trans
      (hsqrt_split _ _ _ _ (by positivity) (hdu_nn e) (by positivity) (hdv_nn e))
  have ht1 : ∑ e : Fin m × Fin w, Real.sqrt (a e * b e) =
      (m : ℝ) * (w : ℝ) * (2 : ℝ) ^ (-(((w : ℝ) + 1) / 2)) := by
    simp_rw [hab_pt, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]
  have ht2 := (hcs a dv (fun _ => by positivity) hdv_nn).trans
    (Real.sqrt_le_sqrt (mul_le_mul hsum_a hsum_dv (sum_nonneg fun _ _ => hdv_nn _)
      (Nat.cast_nonneg m)))
  have ht3 := (hcs du b hdu_nn (fun _ => by positivity)).trans
    (Real.sqrt_le_sqrt (mul_le_mul hsum_du hsum_b (sum_nonneg fun _ _ => by positivity)
      (Nat.cast_nonneg w)))
  have ht4 := (hcs du dv hdu_nn hdv_nn).trans
    (Real.sqrt_le_sqrt (mul_le_mul hsum_du hsum_dv (sum_nonneg fun _ _ => hdv_nn _)
      (Nat.cast_nonneg w)))
  have hsq4 : Real.sqrt ((w : ℝ) * (w : ℝ)) ≤ Real.sqrt ((m : ℝ) * (w : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw_le_m) (Nat.cast_nonneg w))
  rw [mul_comm (w : ℝ) (m : ℝ)] at ht3
  linarith

/-- **Universal König Anti-Correlation Bound.**
For every `w ≥ 6`, `m = ⌊(ln 2) 2^w⌋`, and EVERY coordinate permutation
`π : Equiv.Perm (Fin m × Fin w)`, there exist valid deterministic nonnegative certificates
`lam, nu` for `(U, Z)` on `G_π = Tribes_{m, w} ∧ DualTribes_{m, w, π}` whose marginal vectors
`u_e = 𝔼[1_U · lam_e]` and `v_e = 𝔼[1_Z · nu_e]` satisfy
`∑ e, √(u_e * v_e) ≤ m w · 2^(-(w + 1) / 2) + 3 √(m w)`. -/
theorem universal_konig_anticorr_bound {w : ℕ} (hw : 6 ≤ w)
    (π : Equiv.Perm (Fin (Nat.floor (Real.log 2 * (2 : ℝ) ^ w)) × Fin w)) :
    let m := Nat.floor (Real.log 2 * (2 : ℝ) ^ w)
    ∃ lam nu : (Fin m × Fin w → Bool) → Fin m × Fin w → ℝ,
      (∀ x e, 0 ≤ lam x e) ∧ (∀ y e, 0 ≤ nu y e) ∧
      (∀ x y, tribesAndDualTribes π x = true → tribesAndDualTribes π y = false →
        1 ≤ ∑ e with x e ≠ y e, lam x e ∧ 1 ≤ ∑ e with x e ≠ y e, nu y e) ∧
      ∑ e : Fin m × Fin w, Real.sqrt
        ((𝔼 x, if tribesAndDualTribes π x = true then lam x e else 0) *
         (𝔼 y, if tribesAndDualTribes π y = false then nu y e else 0)) ≤
      (m : ℝ) * (w : ℝ) * (2 : ℝ) ^ (-(((w : ℝ) + 1) / 2)) + 3 * Real.sqrt ((m : ℝ) * (w : ℝ)) := by
  classical
  intro m
  obtain ⟨hw_le_m, _, _, _⟩ := tribes_params_bounds hw
  obtain ⟨col, hcol_row, hcol_blk⟩ := konig_bipartite_edge_coloring π
  let lamBase (x : Fin m × Fin w → Bool) (e : Fin m × Fin w) : ℝ :=
    if x e = true ∧ ∀ c : Fin w, (col (π ((π.symm e).1, c))).val < (col e).val →
      x (π ((π.symm e).1, c)) = false then 1 else 0
  let lamExtra (x : Fin m × Fin w → Bool) (e : Fin m × Fin w) : ℝ :=
    if h : (univ.filter fun r : Fin m => ∀ c : Fin w, x (r, c) = true).Nonempty then
      if e.1 = (univ.filter fun r : Fin m => ∀ c : Fin w, x (r, c) = true).min' h then 1 else 0
    else 0
  let lam (x : Fin m × Fin w → Bool) (e : Fin m × Fin w) : ℝ := lamBase x e + lamExtra x e
  let nuBase (y : Fin m × Fin w → Bool) (e : Fin m × Fin w) : ℝ :=
    if y e = false ∧ ∀ c : Fin w, (col e).val < (col (e.1, c)).val → y (e.1, c) = true
    then 1 else 0
  let nuExtra (y : Fin m × Fin w → Bool) (e : Fin m × Fin w) : ℝ :=
    if h : (univ.filter fun r' : Fin m => ∀ c : Fin w, y (π (r', c)) = false).Nonempty then
      if (π.symm e).1 =
          (univ.filter fun r' : Fin m => ∀ c : Fin w, y (π (r', c)) = false).min' h
      then 1 else 0
    else 0
  let nu (y : Fin m × Fin w → Bool) (e : Fin m × Fin w) : ℝ :=
    if dualTribesPerm π y = true then nuBase y e else nuExtra y e
  have hlam_nn (x : Fin m × Fin w → Bool) (e : Fin m × Fin w) : 0 ≤ lam x e :=
    add_nonneg (by dsimp only [lamBase]; split_ifs <;> norm_num)
      (by dsimp only [lamExtra]; split_ifs <;> norm_num)
  have hnu_nn (y : Fin m × Fin w → Bool) (e : Fin m × Fin w) : 0 ≤ nu y e := by
    dsimp only [nu, nuBase, nuExtra]; split_ifs <;> norm_num
  refine ⟨lam, nu, hlam_nn, hnu_nn, fun x y hx hy => konig_certs_valid π col x y hx hy, ?_⟩
  let du (e : Fin m × Fin w) : ℝ :=
    𝔼 x, if tribesAndDualTribes π x = true then lamExtra x e else 0
  let dv (e : Fin m × Fin w) : ℝ :=
    𝔼 y, if tribesAndDualTribes π y = false then nuExtra y e else 0
  have hu_le (e : Fin m × Fin w) :
      (𝔼 x, if tribesAndDualTribes π x = true then lam x e else 0) ≤
        (1 / 2 : ℝ) ^ ((col e).val + 1) + du e := by
    have hpt (x : Fin m × Fin w → Bool) :
        (if tribesAndDualTribes π x = true then lam x e else 0) ≤
          lamBase x e + if tribesAndDualTribes π x = true then lamExtra x e else 0 := by
      dsimp only [lam]; by_cases hG : tribesAndDualTribes π x = true
      · rw [ite_eq_left hG, ite_eq_left hG]
      · rw [ite_eq_right hG, ite_eq_right hG, add_zero]
        dsimp only [lamBase]; split_ifs <;> norm_num
    calc (𝔼 x, if tribesAndDualTribes π x = true then lam x e else 0)
        ≤ 𝔼 x, (lamBase x e + if tribesAndDualTribes π x = true then lamExtra x e else 0) :=
          Finset.expect_le_expect fun x _ => hpt x
      _ = (1 / 2 : ℝ) ^ ((col e).val + 1) + du e := by
          rw [expect_add_distrib, prob_first_true_in_perm_block π col hcol_blk e]
  have hv_le (e : Fin m × Fin w) :
      (𝔼 y, if tribesAndDualTribes π y = false then nu y e else 0) ≤
        (1 / 2 : ℝ) ^ (w - (col e).val) + dv e := by
    have hpt (y : Fin m × Fin w → Bool) :
        (if tribesAndDualTribes π y = false then nu y e else 0) ≤
          nuBase y e + if tribesAndDualTribes π y = false then nuExtra y e else 0 := by
      have hnb : 0 ≤ nuBase y e := by dsimp only [nuBase]; split_ifs <;> norm_num
      have hne : 0 ≤ nuExtra y e := by dsimp only [nuExtra]; split_ifs <;> norm_num
      dsimp only [nu]; by_cases hG : tribesAndDualTribes π y = false
      · rw [ite_eq_left hG, ite_eq_left hG]; split_ifs <;> linarith
      · rw [ite_eq_right hG, ite_eq_right hG, add_zero]; exact hnb
    calc (𝔼 y, if tribesAndDualTribes π y = false then nu y e else 0)
        ≤ 𝔼 y, (nuBase y e + if tribesAndDualTribes π y = false then nuExtra y e else 0) :=
          Finset.expect_le_expect fun y _ => hpt y
      _ = (1 / 2 : ℝ) ^ (w - (col e).val) + dv e := by
          rw [expect_add_distrib, prob_last_false_in_row col hcol_row e]
  refine konig_anticorr_combine hw_le_m π col hcol_row hcol_blk
    (fun e => 𝔼 x, if tribesAndDualTribes π x = true then lam x e else 0)
    (fun e => 𝔼 y, if tribesAndDualTribes π y = false then nu y e else 0) du dv
    (fun e => expect_nonneg fun y _ => by split_ifs <;> [exact hnu_nn y e; exact le_rfl])
    (fun e => expect_nonneg fun x _ => by dsimp only [lamExtra]; split_ifs <;> norm_num)
    (fun e => expect_nonneg fun y _ => by dsimp only [nuExtra]; split_ifs <;> norm_num)
    hu_le hv_le ?_ ?_
  · dsimp only [du]; rw [← expect_sum_comm]
    refine expect_le univ_nonempty fun x _ => ?_
    split_ifs
    · dsimp only [lamExtra]; split_ifs with hne
      · rw [Fintype.sum_prod_type, sum_eq_single
          ((univ.filter fun r : Fin m => ∀ c : Fin w, x (r, c) = true).min' hne)]
        · simp
        · intro r _ hr; exact sum_eq_zero fun _ _ => ite_eq_right hr
        · intro h; exact absurd (mem_univ _) h
      · simp
    · simp
  · dsimp only [dv]; rw [← expect_sum_comm]
    refine expect_le univ_nonempty fun y _ => ?_
    split_ifs
    · dsimp only [nuExtra]; split_ifs with hne
      · rw [← Fintype.sum_equiv π (fun p => if (π.symm (π p)).1 = _ then (1 : ℝ) else 0)
          (fun e => if (π.symm e).1 = _ then (1 : ℝ) else 0) fun _ => rfl, Fintype.sum_prod_type]
        simp_rw [Equiv.symm_apply_apply]
        rw [sum_eq_single
          ((univ.filter fun r' : Fin m => ∀ c : Fin w, y (π (r', c)) = false).min' hne)]
        · simp
        · intro r' _ hr'; exact sum_eq_zero fun _ _ => ite_eq_right hr'
        · intro h; exact absurd (mem_univ _) h
      · simp
    · simp

end Cslib.BitString
