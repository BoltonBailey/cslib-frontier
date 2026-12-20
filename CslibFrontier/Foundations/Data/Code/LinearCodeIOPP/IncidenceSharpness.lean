/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Incidence-Code Sharpness of the Degree-`r` Proximity-Gap Phase Transition

Constructs the explicit incidence-code family witnessing the sharpness of the degree-`r`
proximity-gap phase transition `θ_{r + 2}(δ) = 1 - (1 - δ)^(1 / (r + 2))` and the exact
maximal correlated-agreement ceiling `1 - (1 - θ)^(r + 1)` for general linear codes over finite
fields [BenSassonCarmonIshaiKoppartySaraf2020], [MacWilliamsSloane1977].

Given a finite field `F` of size `q ≥ t + r + 2`, the ambient coordinate space consists of pairs
`(T, v)` where `T ⊆ F` has cardinality `t` and `v : T → F`. Mapping each weight function
`μ : F → F` to the linear evaluation `(T, v) ↦ ∑_{x ∈ T} μ(x) v(x)` yields a linear code `C`
obtained as the image of the degree-`r` Reed–Solomon dual `RSperp`. Exact linear-form counting
(`card_linear_form_ne_zero`) determines the Hamming weight of every codeword from its support
size, yielding exact minimum distance, `100%` curve proximity, and a matching correlated-distance
lower bound (`sharpness_incidenceCode_phaseTransition`).

## Main results

* `Cslib.Code.LinearCodeIOPP.card_linear_form_ne_zero`: exact count of functions `v : T → F` on
  which a nonzero linear form over a finite field `F` does not vanish.
* `Cslib.Code.LinearCodeIOPP.sharpness_incidenceCode_phaseTransition`: explicit incidence-code
  witness matching the degree-`r` proximity-gap phase transition and correlated-agreement ceiling.

## References

* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- For any finite type `T` with a distinguished element `a₀` and nonzero coefficient `c a₀ ≠ 0`,
the number of functions `v : T → F` with `∑ x : T, c x * v x ≠ 0` is exactly
`(Fintype.card F - 1) * (Fintype.card F) ^ (Fintype.card T - 1)`. -/
theorem card_linear_form_ne_zero {F T : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype T] [DecidableEq T] (c : T → F) (a₀ : T) (ha₀ : c a₀ ≠ 0) :
    (Finset.univ.filter (fun v : T → F => ∑ x : T, c x * v x ≠ 0)).card =
      (Fintype.card F - 1) * (Fintype.card F) ^ (Fintype.card T - 1) := by
  classical
  let T' := {x : T // x ≠ a₀}
  let f : (T → F) → F × (T' → F) := fun v => (∑ x : T, c x * v x, fun x => v x.val)
  let g : F × (T' → F) → (T → F) := fun p x =>
    if hx : x = a₀ then (c a₀)⁻¹ * (p.1 - ∑ y : T', c y.val * p.2 y) else p.2 ⟨x, hx⟩
  have hsum : ∀ p, ∑ x : T, c x * g p x = p.1 := fun p => by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ a₀,
      show ∑ y : T', c y.val * g p y.val = ∑ y : T', c y.val * p.2 y from
        Finset.sum_congr rfl fun y _ => by
          rw [show g p y.val = p.2 y from dite_eq_right y.property],
      show g p a₀ = _ from dite_eq_left rfl, mul_inv_cancel_left₀ ha₀, sub_add_cancel]
  have hcard : (Finset.univ.filter fun v : T → F => ∑ x : T, c x * v x ≠ 0).card =
      ((Finset.univ.erase (0 : F)) ×ˢ (Finset.univ : Finset (T' → F))).card :=
    Finset.card_nbij' f g
      (fun _ hv => Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2, Finset.mem_univ _⟩, Finset.mem_univ _⟩)
      (fun p hp => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hsum p).symm ▸ (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1⟩)
      (fun v _ => funext fun x => by
        by_cases hx : x = a₀
        · subst hx
          rw [show g (f v) x = (c x)⁻¹ * (∑ y : T, c y * v y - ∑ y : T', c y.val * v y.val) from
              dite_eq_left rfl,
            Fintype.sum_eq_add_sum_subtype_ne (fun y => c y * v y) x,
            add_sub_cancel_right, inv_mul_cancel_left₀ ha₀]
        · exact dite_eq_right hx)
      (fun p _ => Prod.ext (hsum p) (funext fun y => dite_eq_right y.property))
  have huniq : Fintype.card {x : T // x = a₀} = 1 := Fintype.card_unique
  simpa only [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, T', Fintype.card_subtype_compl, huniq] using hcard

/-- Ambient coordinate space of the `t`-subset incidence code over `F`: pairs `(T, v)` where
`T ⊆ F` has cardinality `t` and `v : T → F`. -/
private abbrev IncidenceDom (F : Type) (t : ℕ) :=
  Σ (T : {s : Finset F // s.card = t}), ({x : F // x ∈ T.val} → F)

private lemma card_incidenceDom {F : Type} [Fintype F] [DecidableEq F] (t : ℕ) :
    Fintype.card (IncidenceDom F t) = Nat.choose (Fintype.card F) t * (Fintype.card F) ^ t := by
  simp only [IncidenceDom, Fintype.card_sigma, Fintype.card_fun, Fintype.card_coe]
  rw [Finset.sum_congr rfl fun T _ => by rw [T.property], Finset.sum_const, Finset.card_univ,
    Fintype.card_finset_len, smul_eq_mul]

private lemma card_incidenceSet_hit {F : Type} [Fintype F] [DecidableEq F] (t : ℕ) (K : Finset F) :
    ((Finset.univ : Finset {s : Finset F // s.card = t}).filter
      (fun T => ¬ Disjoint T.val K)).card =
      Nat.choose (Fintype.card F) t - Nat.choose (Fintype.card F - K.card) t := by
  classical
  have hdisj : ((Finset.univ : Finset {s : Finset F // s.card = t}).filter
      fun T => Disjoint T.val K).card = Nat.choose (Fintype.card F - K.card) t := by
    rw [← Finset.card_compl, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun T _ => T.val)
      (fun T hT => Finset.mem_powersetCard.mpr
        ⟨Finset.subset_compl_iff_disjoint_right.mpr (Finset.mem_filter.mp hT).2, T.property⟩)
      (fun _ _ _ _ h => Subtype.ext h) fun s hs => ?_
    rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
    exact ⟨⟨s, hcard⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.subset_compl_iff_disjoint_right.mp hsub⟩, rfl⟩
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset {s : Finset F // s.card = t})) (p := fun T => Disjoint T.val K)
  rw [Finset.card_univ, Fintype.card_finset_len, hdisj] at hcompl
  omega

private lemma incidence_weight_ratio {q t s : ℕ} (ht : 1 ≤ t) (htq : t ≤ q) :
    (((Nat.choose q t - Nat.choose (q - s) t) * ((q - 1) * q ^ (t - 1)) : ℕ) : ℝ) /
      ((Nat.choose q t * q ^ t : ℕ) : ℝ) =
      (1 - 1 / (q : ℝ)) * (1 - (Nat.choose (q - s) t : ℝ) / (Nat.choose q t : ℝ)) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hch : (0 : ℝ) < Nat.choose q t := Nat.cast_pos.mpr (Nat.choose_pos htq)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (Nat.choose_le_choose t (Nat.sub_le q s)),
    Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Nat.cast_pow, Nat.cast_pow,
    show (q : ℝ) ^ t = q * (q : ℝ) ^ (t - 1) by rw [← pow_succ', Nat.sub_add_cancel ht]]
  field_simp [hq.ne', hch.ne', (pow_pos hq _).ne']

private lemma incidence_weight_ratio_mono {q t a b : ℕ} (hq : 1 ≤ q) (hab : a ≤ b) :
    (1 - 1 / (q : ℝ)) * (1 - (Nat.choose (q - a) t : ℝ) / (Nat.choose q t : ℝ)) ≤
      (1 - 1 / (q : ℝ)) * (1 - (Nat.choose (q - b) t : ℝ) / (Nat.choose q t : ℝ)) := by
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1)
    (sub_nonneg.mpr <| div_le_one_of_le₀ hq1 (by linarith))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr <| Nat.choose_le_choose t (by omega))
    (Nat.cast_nonneg _)

/-- Linear evaluation map sending a field-weight function `μ : F → F` to the incidence codeword
`⟨T, v⟩ ↦ ∑_{x ∈ T} μ(x) v(x)`. -/
private def incidenceMap (F : Type) [Field F] (t : ℕ) : (F → F) →ₗ[F] (IncidenceDom F t → F) where
  toFun μ p := ∑ x : {x : F // x ∈ p.1.val}, μ x.val * p.2 x
  map_add' _ _ := by
    ext ⟨_, _⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext ⟨_, _⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- Exact Hamming weight of `incidenceMap F t μ` in terms of the support size of `μ`. -/
private lemma hammingDist_incidenceMap {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (t : ℕ) (μ : F → F) :
    let K := Finset.univ.filter (fun α : F => μ α ≠ 0)
    hammingDist (incidenceMap F t μ) 0 =
      (Nat.choose (Fintype.card F) t - Nat.choose (Fintype.card F - K.card) t) *
        ((Fintype.card F - 1) * (Fintype.card F) ^ (t - 1)) := by
  classical
  intro K
  rw [hammingDist, Finset.card_filter, Fintype.sum_sigma]
  have hfiber (T : {s : Finset F // s.card = t}) :
      ∑ v : {x : F // x ∈ T.val} → F,
          (if incidenceMap F t μ ⟨T, v⟩ ≠ (0 : IncidenceDom F t → F) ⟨T, v⟩ then 1 else 0) =
        if ¬ Disjoint T.val K then (Fintype.card F - 1) * (Fintype.card F) ^ (t - 1) else 0 := by
    rw [← Finset.card_filter]
    split_ifs with hdisj
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _
      push Not
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx0 : μ x.val = 0 := by_contra fun hne =>
        Finset.disjoint_left.mp hdisj x.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hx0, zero_mul]
    · rcases Finset.not_disjoint_iff.mp hdisj with ⟨α₀, hα₀T, hα₀K⟩
      have hc := card_linear_form_ne_zero (fun x : {x : F // x ∈ T.val} => μ x.val)
        ⟨α₀, hα₀T⟩ (Finset.mem_filter.mp hα₀K).2
      simpa only [incidenceMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Fintype.card_coe,
        T.property] using hc
  simp only [hfiber, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    smul_eq_mul, card_incidenceSet_hit]

/-- Dual of the degree-`≤ r` Reed–Solomon code over `F`: functions `μ : F → F` orthogonal to all
monomials `α ↦ α^j` for `j ≤ r`. -/
private def rsPerp (F : Type) [Field F] [Fintype F] (r : ℕ) : Submodule F (F → F) where
  carrier := {μ | ∀ j : Fin (r + 1), ∑ α : F, μ α * α ^ (j : ℕ) = 0}
  zero_mem' _ := by simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  add_mem' ha hb j := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha j, hb j, add_zero]
  smul_mem' _ _ ha j := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha j, mul_zero]

/-- Every nonzero vector `μ ∈ rsPerp F r` has support cardinality at least `r + 2`. -/
private lemma rsPerp_min_support {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} {μ : F → F} (hμ : μ ∈ rsPerp F r) (hne : μ ≠ 0) :
    r + 2 ≤ (Finset.univ.filter (fun α : F => μ α ≠ 0)).card := by
  set K := Finset.univ.filter (fun α : F => μ α ≠ 0)
  by_contra hlt
  obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp hne
  have hα₀K : α₀ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα₀⟩
  let P : Polynomial F := Lagrange.nodal (K.erase α₀) id
  have hP_deg : P.natDegree < r + 1 := by
    rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem hα₀K]
    omega
  have hsum0 : ∑ α : F, μ α * P.eval α = 0 := by
    rw [show (∑ α : F, μ α * P.eval α) = ∑ α : F, μ α * P.eval (id α) from rfl,
      sum_mul_poly_eval_eq_sum_coeff (k := r + 1) μ id P hP_deg]
    exact Finset.sum_eq_zero fun j _ => by simp only [id_eq, hμ j, mul_zero]
  have hsum_single : ∑ α : F, μ α * P.eval α = μ α₀ * P.eval α₀ := by
    refine Finset.sum_eq_single α₀ (fun α _ hαne => ?_) (fun h => absurd (Finset.mem_univ _) h)
    by_cases hαK : α ∈ K
    · rw [show P.eval α = 0 from Lagrange.eval_nodal_at_node (v := id)
        (Finset.mem_erase.mpr ⟨hαne, hαK⟩), mul_zero]
    · have hμα : μ α = 0 :=
        by_contra fun hnz => hαK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      rw [hμα, zero_mul]
  have hPα₀_ne : P.eval α₀ ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun _ hβ => (Finset.ne_of_mem_erase hβ).symm
  exact mul_ne_zero hα₀ hPα₀_ne (hsum_single ▸ hsum0)

/-- Constructive minimum-support witness `μ₀ ∈ rsPerp F r` whose exact support is any given
`(r + 2)`-element subset `S₀ ⊆ F`. -/
private lemma rsPerp_min_support_witness {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} {S₀ : Finset F} (hS₀ : S₀.card = r + 2) :
    ∃ μ₀ ∈ rsPerp F r, Finset.univ.filter (fun α : F => μ₀ α ≠ 0) = S₀ := by
  obtain ⟨αstar, hαstar⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
  let R₀ := S₀.erase αstar
  have hR₀_card : R₀.card = r + 1 := by
    rw [Finset.card_erase_of_mem hαstar, hS₀]
    omega
  let μ₀ : F → F := fun α =>
    if α = αstar then -1
    else if α ∈ R₀ then (Lagrange.basis R₀ id α).eval αstar
    else 0
  refine ⟨μ₀, fun j => ?_, ?_⟩
  · have hXj : (Polynomial.X ^ (j : ℕ) : Polynomial F).degree < R₀.card := by
      rw [hR₀_card, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr j.isLt
    have hRsum := Lagrange.eval_eq_sum_eval_basis_mul_eval (s := R₀) (v := id) (Set.injOn_id _)
      hXj αstar
    simp only [Polynomial.eval_pow, Polynomial.eval_X, id_eq] at hRsum
    rw [← Finset.sum_subset (Finset.subset_univ S₀) fun α _ hαS => by
        have hnotR : α ∉ R₀ := fun h => hαS (Finset.mem_of_mem_erase h)
        simp only [μ₀, ite_eq_right (ne_of_mem_of_not_mem hαstar hαS).symm,
          ite_eq_right hnotR, zero_mul],
      ← Finset.add_sum_erase _ _ hαstar, show μ₀ αstar = -1 from ite_eq_left rfl, neg_one_mul,
      show ∑ α ∈ S₀.erase αstar, μ₀ α * α ^ (j : ℕ) =
          ∑ α ∈ R₀, (Lagrange.basis R₀ id α).eval αstar * α ^ (j : ℕ) from
        Finset.sum_congr rfl fun α hα => by
          simp only [μ₀, ite_eq_right (Finset.ne_of_mem_erase hα),
            ite_eq_left (show α ∈ R₀ from hα)],
      ← hRsum, neg_add_cancel]
  · ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, μ₀]
    split_ifs with h1 h2
    · exact iff_of_true (neg_ne_zero.mpr one_ne_zero) (h1 ▸ hαstar)
    · exact iff_of_true (Lagrange.eval_basis_ne_zero (Set.injOn_id _) h2
        fun _ hβ _ => (Finset.ne_of_mem_erase hβ).symm) (Finset.mem_of_mem_erase h2)
    · exact iff_of_false (not_not.mpr rfl) fun hS => h2 (Finset.mem_erase.mpr ⟨h1, hS⟩)

/-- Every point `curveEval u β` along the biorthogonal incidence curve lies within relative
Hamming distance `(1 - 1/q)(t / q)` of `(rsPerp F r).map (incidenceMap F t)`. -/
private lemma incidenceCode_curve_proximity {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {r t : ℕ} (ht : 1 ≤ t) (htq : t ≤ Fintype.card F)
    (w_u : Fin (r + 1) → F → F)
    (hw_orth : ∀ s j : Fin (r + 1), ∑ α : F, w_u s α * α ^ (j : ℕ) = if s = j then 1 else 0)
    (β : F) :
    ∃ c ∈ (rsPerp F r).map (incidenceMap F t),
      (hammingDist (curveEval (fun s => incidenceMap F t (w_u s)) β) c : ℝ) /
          (Fintype.card (IncidenceDom F t) : ℝ) ≤
        (1 - 1 / (Fintype.card F : ℝ)) * ((t : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  set q := Fintype.card F
  let δ_β : F → F := fun α => if α = β then 1 else 0
  let μ_β : F → F := (∑ s : Fin (r + 1), β ^ (s : ℕ) • w_u s) - δ_β
  have hμ_β_mem : μ_β ∈ rsPerp F r := fun j => by
    simp only [μ_β, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hw_orth, δ_β, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
  refine ⟨incidenceMap F t μ_β, Submodule.mem_map_of_mem hμ_β_mem, ?_⟩
  have hdiff_eq : curveEval (fun s => incidenceMap F t (w_u s)) β - incidenceMap F t μ_β =
      incidenceMap F t δ_β := by
    rw [show curveEval (fun s => incidenceMap F t (w_u s)) β =
          incidenceMap F t (∑ s : Fin (r + 1), β ^ (s : ℕ) • w_u s) by
        rw [map_sum]
        ext ⟨_, _⟩
        simp only [curveEval, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul],
      ← map_sub, sub_sub_cancel]
  have hsupp_δ : Finset.univ.filter (fun α : F => δ_β α ≠ 0) = {β} := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, δ_β, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  rw [← Cslib.ForMathlib.hammingNorm_sub, ← hammingDist_zero_right, hdiff_eq,
    hammingDist_incidenceMap t δ_β, hsupp_δ, Finset.card_singleton, card_incidenceDom,
    incidence_weight_ratio ht htq]
  have hch_id : 1 - (Nat.choose (q - 1) t : ℝ) / (Nat.choose q t : ℝ) = (t : ℝ) / (q : ℝ) := by
    have hsub : (Nat.choose q t : ℝ) - Nat.choose (q - 1) t = Nat.choose (q - 1) (t - 1) := by
      have : (Nat.choose q t : ℝ) = Nat.choose (q - 1) (t - 1) + Nat.choose (q - 1) t := by
        exact_mod_cast Nat.choose_eq_choose_pred_add (by omega : 0 < q) ht
      linarith
    have habs : (q : ℝ) * Nat.choose (q - 1) (t - 1) = Nat.choose q t * t := by
      have h := Nat.add_one_mul_choose_eq (q - 1) (t - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.sub_add_cancel ht] at h
      exact_mod_cast h
    field_simp [(Nat.cast_pos.mpr (by omega : 0 < q)).ne',
      (Nat.cast_pos.mpr (Nat.choose_pos htq)).ne']
    rw [hsub]
    linarith
  rw [hch_id]

/-- Any family `w_tilde : Fin (r + 1) → F → F` biorthogonal to the first `r + 1` monomials
`1, α, …, α^r` must have joint support of cardinality at least `r + 1`. -/
private lemma biorthog_support_card_ge {F : Type} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}
    (w_tilde : Fin (r + 1) → F → F)
    (hwt_orth : ∀ s j : Fin (r + 1), ∑ α : F, w_tilde s α * α ^ (j : ℕ) = if s = j then 1 else 0) :
    r + 1 ≤ (Finset.univ.filter (fun α : F => ∃ s : Fin (r + 1), w_tilde s α ≠ 0)).card := by
  set K := Finset.univ.filter (fun α : F => ∃ s : Fin (r + 1), w_tilde s α ≠ 0)
  by_contra hlt
  let P : Polynomial F := Lagrange.nodal K id
  have hP_deg : P.natDegree = K.card := Lagrange.natDegree_nodal
  let s : Fin (r + 1) := ⟨P.natDegree, by omega⟩
  have hLHS : ∑ α : F, w_tilde s α * P.eval α = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases hαK : α ∈ K
    · rw [show P.eval α = 0 from Lagrange.eval_nodal_at_node (v := id) hαK, mul_zero]
    · have hws0 : w_tilde s α = 0 :=
        by_contra fun hne => hαK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hne⟩)
      rw [hws0, zero_mul]
  have hRHS : ∑ α : F, w_tilde s α * P.eval α = P.coeff (s : ℕ) := by
    rw [show (∑ α : F, w_tilde s α * P.eval α) = ∑ α : F, w_tilde s α * P.eval (id α) from rfl,
      sum_mul_poly_eval_eq_sum_coeff (k := r + 1) (w_tilde s) id P (by omega)]
    simp only [id_eq, hwt_orth s, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  exact one_ne_zero (Lagrange.nodal_monic.coeff_natDegree.symm.trans (hRHS.symm.trans hLHS))

/-- Correlated-distance lower bound for the biorthogonal incidence curve against every tuple of
codewords `v : Fin (r + 1) → IncidenceDom F t → F` in `(rsPerp F r).map (incidenceMap F t)`. -/
private lemma incidenceCode_corrDist_lower {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {r t : ℕ} (ht : 1 ≤ t) (htq : t ≤ Fintype.card F)
    (w_u : Fin (r + 1) → F → F)
    (hw_orth : ∀ s j : Fin (r + 1), ∑ α : F, w_u s α * α ^ (j : ℕ) = if s = j then 1 else 0)
    (v : Fin (r + 1) → IncidenceDom F t → F)
    (hvC : ∀ j, v j ∈ (rsPerp F r).map (incidenceMap F t)) :
    (1 - 1 / (Fintype.card F : ℝ)) *
        (1 - ((Nat.choose (Fintype.card F - (r + 1)) t : ℝ) /
              (Nat.choose (Fintype.card F) t : ℝ))) ≤
      ((Finset.univ.filter (fun i : IncidenceDom F t =>
          ∃ j : Fin (r + 1), incidenceMap F t (w_u j) i ≠ v j i)).card : ℝ) /
        (Fintype.card (IncidenceDom F t) : ℝ) := by
  classical
  set q := Fintype.card F
  choose μ_v hμ_v_mem hμ_v_eq using hvC
  let w_tilde : Fin (r + 1) → F → F := fun s α => w_u s α - μ_v s α
  have hwt_orth : ∀ s j : Fin (r + 1),
      ∑ α : F, w_tilde s α * α ^ (j : ℕ) = if s = j then 1 else 0 := fun s j => by
    simp only [w_tilde, sub_mul, Finset.sum_sub_distrib, hw_orth s j, hμ_v_mem s j, sub_zero]
  let K := Finset.univ.filter (fun α : F => ∃ s : Fin (r + 1), w_tilde s α ≠ 0)
  have hK_ge : r + 1 ≤ K.card := biorthog_support_card_ge w_tilde hwt_orth
  have hdis_lb_nat : (Nat.choose q t - Nat.choose (q - K.card) t) * ((q - 1) * q ^ (t - 1)) ≤
      (Finset.univ.filter (fun p : IncidenceDom F t =>
        ∃ s : Fin (r + 1), incidenceMap F t (w_u s) p ≠ v s p)).card := by
    conv_rhs => rw [Finset.card_filter, Fintype.sum_sigma]
    rw [← card_incidenceSet_hit t K, ← smul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun T hT => ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
    rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hT).2 with ⟨α₀, hα₀T, hα₀K⟩
    rcases (Finset.mem_filter.mp hα₀K).2 with ⟨s₀, hs₀⟩
    rw [← Finset.card_filter]
    have hc := card_linear_form_ne_zero (fun x : {x : F // x ∈ T.val} => w_tilde s₀ x.val)
      ⟨α₀, hα₀T⟩ hs₀
    rw [Fintype.card_coe, T.property] at hc
    rw [← hc]
    refine Finset.card_le_card fun val hval =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₀, fun heq => (Finset.mem_filter.mp hval).2 ?_⟩
    simpa only [← hμ_v_eq s₀, w_tilde, incidenceMap, LinearMap.coe_mk, AddHom.coe_mk, sub_mul,
      Finset.sum_sub_distrib] using sub_eq_zero.mpr heq
  refine (incidence_weight_ratio_mono (by omega : 1 ≤ q) hK_ge).trans ?_
  rw [card_incidenceDom, ← incidence_weight_ratio ht htq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hdis_lb_nat) (Nat.cast_nonneg _)

/-- **Theorem 8 (Incidence-Code Sharpness of the Degree-`r` Proximity-Gap Phase Transition).**
For every finite field `F` and parameters `r, t ≥ 1` with `t + r + 2 ≤ |F|`, there exists a
finite coordinate space `Ω`, a linear code `C ≤ (Ω → F)`, and a degree-`r` curve `u` whose
relative minimum distance is exactly `(1 - 1/q)(1 - C(q - (r + 2), t) / C(q, t))`, whose every
curve evaluation `curveEval u β` lies within relative distance `(1 - 1/q)(t / q)` of `C`, and
whose joint correlated distance to `C` is at least `(1 - 1/q)(1 - C(q - (r + 1), t) / C(q, t))`. -/
theorem sharpness_incidenceCode_phaseTransition
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {r t : ℕ} (_hr : 1 ≤ r) (ht : 1 ≤ t) (htq : t + r + 2 ≤ Fintype.card F) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω)
      (C : Submodule F (Ω → F)) (u : Fin (r + 1) → Ω → F),
      0 < Fintype.card Ω ∧
      (∀ c ∈ C, c ≠ 0 →
        (1 - 1 / (Fintype.card F : ℝ)) *
          (1 - ((Nat.choose (Fintype.card F - (r + 2)) t : ℝ) /
                (Nat.choose (Fintype.card F) t : ℝ))) ≤
          (hammingDist c 0 : ℝ) / (Fintype.card Ω : ℝ)) ∧
      (∃ c ∈ C, c ≠ 0 ∧
        (hammingDist c 0 : ℝ) / (Fintype.card Ω : ℝ) =
          (1 - 1 / (Fintype.card F : ℝ)) *
            (1 - ((Nat.choose (Fintype.card F - (r + 2)) t : ℝ) /
                  (Nat.choose (Fintype.card F) t : ℝ)))) ∧
      (∀ β : F, ∃ c ∈ C,
        (hammingDist (curveEval u β) c : ℝ) / (Fintype.card Ω : ℝ) ≤
          (1 - 1 / (Fintype.card F : ℝ)) * ((t : ℝ) / (Fintype.card F : ℝ))) ∧
      (∀ v : Fin (r + 1) → Ω → F, (∀ j, v j ∈ C) →
        (1 - 1 / (Fintype.card F : ℝ)) *
          (1 - ((Nat.choose (Fintype.card F - (r + 1)) t : ℝ) /
                (Nat.choose (Fintype.card F) t : ℝ))) ≤
          ((Finset.univ.filter (fun i => ∃ j, u j i ≠ v j i)).card : ℝ) /
            (Fintype.card Ω : ℝ)) := by
  classical
  set q := Fintype.card F
  have ht_le_q : t ≤ q := by omega
  have hcard_univ : (Finset.univ : Finset F).card = q := Finset.card_univ
  obtain ⟨S₀, _, hS₀_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) (by omega : r + 2 ≤ _)
  obtain ⟨R₀, _, hR₀_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) (by omega : r + 1 ≤ _)
  let w_u : Fin (r + 1) → F → F := fun s α =>
    if α ∈ R₀ then (Lagrange.basis R₀ id α).coeff (s : ℕ) else 0
  have hw_orth : ∀ s j : Fin (r + 1), ∑ α : F, w_u s α * α ^ (j : ℕ) = if s = j then 1 else 0 :=
    fun s j => by
      have h := Lagrange.coeff_eq_sum_coeff_basis_smul_eval (R := F) (s := R₀) (v := id)
        (Set.injOn_id _) (q := Polynomial.X ^ (j : ℕ))
        (lt_of_le_of_lt (Polynomial.natDegree_X_pow_le _) (hR₀_card.symm ▸ j.isLt)) (s : ℕ)
      rw [← Finset.sum_subset (Finset.subset_univ R₀) fun α _ hα => by
          simp only [w_u, ite_eq_right hα, zero_mul],
        show ∑ α ∈ R₀, w_u s α * α ^ (j : ℕ) =
            ∑ α ∈ R₀, (Lagrange.basis R₀ id α).coeff (s : ℕ) * α ^ (j : ℕ) from
          Finset.sum_congr rfl fun α hα => by simp only [w_u, ite_eq_left hα]]
      simpa only [Polynomial.coeff_X_pow, Polynomial.eval_pow, Polynomial.eval_X,
        Algebra.algebraMap_self, RingHom.id_apply, id_eq, smul_eq_mul, Fin.ext_iff] using h.symm
  refine ⟨IncidenceDom F t, inferInstance, inferInstance, (rsPerp F r).map (incidenceMap F t),
    fun s => incidenceMap F t (w_u s),
    lt_of_lt_of_eq (mul_pos (Nat.choose_pos ht_le_q) (pow_pos (by omega) t))
      (card_incidenceDom (F := F) t).symm, ?_, ?_,
    fun β => incidenceCode_curve_proximity ht ht_le_q w_u hw_orth β,
    fun v hv => incidenceCode_corrDist_lower ht ht_le_q w_u hw_orth v hv⟩
  · intro c hcC hcne
    rcases hcC with ⟨μ, hμ, rfl⟩
    rw [hammingDist_incidenceMap t μ, card_incidenceDom, incidence_weight_ratio ht ht_le_q]
    exact incidence_weight_ratio_mono (by omega : 1 ≤ q)
      (rsPerp_min_support hμ fun h0 => hcne (by rw [h0, map_zero]))
  · obtain ⟨μ₀, hμ₀_mem, hμ₀_supp⟩ := rsPerp_min_support_witness hS₀_card
    have hwt0 : hammingDist (incidenceMap F t μ₀) 0 =
        (Nat.choose q t - Nat.choose (q - (r + 2)) t) * ((q - 1) * q ^ (t - 1)) := by
      simpa only [hμ₀_supp, hS₀_card] using hammingDist_incidenceMap t μ₀
    have hΦμ₀_ne : incidenceMap F t μ₀ ≠ 0 := by
      rw [← hammingDist_ne_zero, hwt0]
      have := Nat.choose_eq_choose_pred_add (by omega : 0 < q) ht
      have := Nat.choose_pos (show t - 1 ≤ q - 1 by omega)
      have := Nat.choose_le_choose t (show q - (r + 2) ≤ q - 1 by omega)
      exact mul_ne_zero (by omega) (mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
    refine ⟨incidenceMap F t μ₀, Submodule.mem_map_of_mem hμ₀_mem, hΦμ₀_ne, ?_⟩
    rw [hwt0, card_incidenceDom, incidence_weight_ratio ht ht_le_q]

end Cslib.Code.LinearCodeIOPP
