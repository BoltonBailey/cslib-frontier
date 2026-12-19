/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod.Multiplicity
public import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.GridMinProd
public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi

import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.Internal
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives

/-!
# Multiplicity Alon–Füredi / BCPS Grid Nonzero-Locus Lower Bound

Proves `gridMinProd_le_card_not_vanishesToOrder`, a characteristic-free Hasse-multiplicity
extension of the Alon–Füredi (1993) / Bishnoi–Clark–Potukuchi–Schmitt (2018, Section 2 &
Theorem 1.2) lower bound on the number of grid points where a polynomial fails to vanish to order
`t`, over any integral domain.

## Main results

* `Cslib.CombinatorialNullstellensatz.gridMinProd_le_card_not_vanishesToOrder`: Hasse-multiplicity
  extension of the Alon–Füredi / BCPS (2018, §2 & Thm. 1.2) grid nonzero-locus lower bound.
-/

public section

namespace Cslib.CombinatorialNullstellensatz

open Cslib.Combinatorics.Kakeya Finset MvPolynomial
open Cslib.CombinatorialNullstellensatz.Internal
open scoped BigOperators

private theorem vanishesToOrder_add {σ R : Type*} [CommSemiring R]
    {P Q : MvPolynomial σ R} {a : σ → R} {m : ℕ}
    (hP : VanishesToOrder P a m) (hQ : VanishesToOrder Q a m) :
    VanishesToOrder (P + Q) a m := by
  rw [vanishesToOrder_iff_homogeneousComponent_shift] at hP hQ ⊢
  intro k hk
  rw [map_add, map_add, hP k hk, hQ k hk, add_zero]

private noncomputable def lastShiftCoeff {m : ℕ} {R : Type*} [CommSemiring R]
    (b : R) (k : ℕ) (Q : MvPolynomial (Fin (m + 1)) R) : MvPolynomial (Fin m) R :=
  (MvPolynomial.lastVariableEquiv R m (MvPolynomial.shift (Fin.snoc 0 b) Q)).coeff k

private theorem shift_lastShiftCoeff {m : ℕ} {R : Type*} [CommSemiring R]
    (x' : Fin m → R) (b : R) (k : ℕ) (Q : MvPolynomial (Fin (m + 1)) R) :
    MvPolynomial.shift x' (lastShiftCoeff b k Q) =
      (MvPolynomial.lastVariableEquiv R m (MvPolynomial.shift (Fin.snoc x' b) Q)).coeff k := by
  have hcomp : MvPolynomial.shift (Fin.snoc x' 0) (MvPolynomial.shift (Fin.snoc 0 b) Q) =
      MvPolynomial.shift (Fin.snoc x' b) Q := by
    have h : (MvPolynomial.shift (Fin.snoc x' 0)).toRingHom.comp
          (MvPolynomial.shift (Fin.snoc 0 b)).toRingHom =
        (MvPolynomial.shift (Fin.snoc x' b) : MvPolynomial (Fin (m + 1)) R →ₐ[R] _).toRingHom :=
      MvPolynomial.ringHom_ext (fun _ => by simp [MvPolynomial.shift]) fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [MvPolynomial.shift_X]
    exact RingHom.congr_fun h Q
  have h0 : MvPolynomial.lastVariableEquiv R m (MvPolynomial.shift (Fin.snoc x' b) Q) =
      (MvPolynomial.lastVariableEquiv R m (MvPolynomial.shift (Fin.snoc 0 b) Q)).map
        (MvPolynomial.shift x').toRingHom := by
    rw [← hcomp, lastVariableEquiv_shift_snoc]
    simp
  rw [h0, Polynomial.coeff_map]
  rfl

private theorem gridMinProd_snoc_le {m : ℕ} {sizes : Fin (m + 1) → ℕ}
    (hpos : ∀ i, 1 ≤ sizes i) {b D : ℕ} (hb1 : 1 ≤ b) (hble : b ≤ sizes (Fin.last m))
    (hZ : sizes (Fin.last m) - b ≤ D) :
    gridMinProd sizes D ≤
      b * gridMinProd (fun i : Fin m => sizes i.castSucc) (D - (sizes (Fin.last m) - b)) := by
  obtain ⟨c', hc'_bd, hc'_sum, hc'_prod⟩ :=
    (gridMinProd_le_prod_and_attained (fun i : Fin m => sizes i.castSucc)
      (fun i => hpos i.castSucc) (D - (sizes (Fin.last m) - b))).2
  have hopt := (gridMinProd_le_prod_and_attained sizes hpos D).1 (Fin.snoc c' b)
    (fun i => Fin.lastCases (by simpa only [Fin.snoc_last] using ⟨hb1, hble⟩)
      (fun j => by simpa using hc'_bd j) i)
    (by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega)
  rw [Fin.prod_univ_castSucc] at hopt
  simpa only [Fin.snoc_castSucc, Fin.snoc_last, hc'_prod, mul_comm] using hopt

private theorem sum_snoc_equiv {m : ℕ} (α' : Fin m →₀ ℕ) (k : ℕ) :
    (Finsupp.equivFunOnFinite.symm (Fin.snoc α' k)).sum (fun _ c => c) =
      α'.sum (fun _ c => c) + k := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
    Fin.sum_univ_castSucc]
  simp

private theorem vanishesToOrder_snoc_iff_lastShiftCoeff {m : ℕ} {R : Type*} [CommSemiring R]
    (Q : MvPolynomial (Fin (m + 1)) R) (x' : Fin m → R) (b : R) (t : ℕ) :
    VanishesToOrder Q (Fin.snoc x' b) t ↔
      ∀ k < t, VanishesToOrder (lastShiftCoeff b k Q) x' (t - k) := by
  constructor
  · intro hQ k hk α' hα'
    rw [← coeff_shift_eq_eval_mvHasseDeriv, shift_lastShiftCoeff,
      Cslib.ForMathlib.MvPolynomial.coeff_coeff_lastVariableEquiv, coeff_shift_eq_eval_mvHasseDeriv]
    exact hQ _ (by
      rw [sum_snoc_equiv]
      omega)
  · intro h α hα
    let α' : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.init α)
    have hα_eq : α = Finsupp.equivFunOnFinite.symm (Fin.snoc α' (α (Fin.last m))) := by
      ext i
      exact Fin.lastCases (by simp) (fun j => by simp [α']) i
    have hsum : α.sum (fun _ c => c) = α'.sum (fun _ c => c) + α (Fin.last m) := by
      conv_lhs => rw [hα_eq]
      exact sum_snoc_equiv α' (α (Fin.last m))
    rw [← coeff_shift_eq_eval_mvHasseDeriv, hα_eq,
      ← Cslib.ForMathlib.MvPolynomial.coeff_coeff_lastVariableEquiv,
      ← shift_lastShiftCoeff, coeff_shift_eq_eval_mvHasseDeriv]
    exact h (α (Fin.last m)) (by omega) α' (by omega)

private theorem totalDegree_lastShiftCoeff_le {m : ℕ} {R : Type*} [CommSemiring R]
    (b : R) (k : ℕ) (Q : MvPolynomial (Fin (m + 1)) R) :
    (lastShiftCoeff b k Q).totalDegree ≤ Q.totalDegree - k := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro α' hα'
  have hne : (MvPolynomial.shift (Fin.snoc 0 b) Q).coeff
      (Finsupp.equivFunOnFinite.symm (Fin.snoc α' k)) ≠ 0 := by
    rw [← Cslib.ForMathlib.MvPolynomial.coeff_coeff_lastVariableEquiv]
    exact MvPolynomial.mem_support_iff.mp hα'
  have hle := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans
    (MvPolynomial.totalDegree_shift_le (Fin.snoc 0 b) Q)
  rw [sum_snoc_equiv] at hle
  omega

private theorem card_fiber_snoc {m : ℕ} {K : Type*} [DecidableEq K]
    (S : Fin (m + 1) → Finset K) (p : (Fin (m + 1) → K) → Prop) [DecidablePred p] (b : K)
    (hb : b ∈ S (Fin.last m)) :
    ((Fintype.piFinset (fun i : Fin m => S i.castSucc)).filter
        (fun x' => p (Fin.snoc x' b))).card =
      (((Fintype.piFinset S).filter p).filter (fun a => a (Fin.last m) = b)).card := by
  refine Finset.card_bij (fun x' _ => Fin.snoc x' b) ?_ ?_ ?_
  · intro x' hx'
    rw [Finset.mem_filter] at hx'
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Fin.lastCases (by simpa using hb)
        (fun j => by simpa using Fintype.mem_piFinset.mp hx'.1 j) i, hx'.2⟩, by simp⟩
  · intro x₁ _ x₂ _ heq
    exact funext fun j => by simpa using congrFun heq j.castSucc
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_filter] at ha
    refine ⟨Fin.init a, Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp ha.1.1 j.castSucc, ?_⟩, ?_⟩
    · simpa only [← ha.2, Fin.snoc_init_self] using ha.1.2
    · rw [← ha.2, Fin.snoc_init_self]

open scoped Classical in
/-- Quotienting out the full-order zero hyperplanes `X_m = b` (`b ∈ Z = S_last \ B`) drops the
total degree by `|Z|`, preserves non-vanishing on every active slice `b ∈ B`, and forces
`|Z| ≤ P.totalDegree - (t - 1)`. -/
private theorem exists_quotient_zero_slices {m t : ℕ} {K : Type*} [Field K]
    (ht : 1 ≤ t) (S : Fin (m + 1) → Finset K) (hS : ∀ i, (S i).Nonempty)
    (P : MvPolynomial (Fin (m + 1)) K) {u : Fin (m + 1) → K}
    (hu : u ∈ Fintype.piFinset S) (hnu : ¬ VanishesToOrder P u t) :
    let S' : Fin m → Finset K := fun i => S i.castSucc
    let U := (Fintype.piFinset S).filter (fun a => ¬ VanishesToOrder P a t)
    let B := U.image (fun a => a (Fin.last m))
    let Z := S (Fin.last m) \ B
    ∃ Q : MvPolynomial (Fin (m + 1)) K,
      Q.totalDegree + Z.card ≤ P.totalDegree ∧
      Z.card ≤ P.totalDegree - (t - 1) ∧
      ∀ x' ∈ Fintype.piFinset S', ∀ b ∈ B,
        VanishesToOrder P (Fin.snoc x' b) t ↔ VanishesToOrder Q (Fin.snoc x' b) t := by
  intro S' U B Z
  have hvanZ : ∀ x' ∈ Fintype.piFinset S', ∀ b ∈ Z, VanishesToOrder P (Fin.snoc x' b) t := by
    intro x' hx' b hb
    by_contra hnot
    have hmem : Fin.snoc x' b ∈ Fintype.piFinset S := Fintype.mem_piFinset.mpr fun i =>
      Fin.lastCases (by simpa using (Finset.mem_sdiff.mp hb).1)
        (fun j => by simpa using Fintype.mem_piFinset.mp hx' j) i
    exact (Finset.mem_sdiff.mp hb).2
      (Finset.mem_image.mpr ⟨Fin.snoc x' b, Finset.mem_filter.mpr ⟨hmem, hnot⟩, by simp⟩)
  obtain ⟨Q, Rem, hdiv, hRem_S, hQdeg⟩ := exists_divByMonic_prodLastSub_vanishes P Z S' hvanZ
  have hsub_eq : prodLastSub Z * Q = P - Rem := by
    rw [hdiv]
    ring
  have hP_iff_Q : ∀ x' ∈ Fintype.piFinset S', ∀ b ∈ B,
      VanishesToOrder P (Fin.snoc x' b) t ↔ VanishesToOrder Q (Fin.snoc x' b) t :=
    fun x' hx' b hb =>
    ⟨fun hP => vanishesToOrder_of_prodLastSub_mul_of_notMem
      (hsub_eq ▸ vanishesToOrder_sub hP (hRem_S x' hx' b))
      (by
        rw [Fin.snoc_last]
        exact fun hz => (Finset.mem_sdiff.mp hz).2 hb),
      fun hQ => hdiv ▸ vanishesToOrder_add
        (by simpa only [zero_add] using vanishesToOrder_mul (vanishesToOrder_zero _ _) hQ)
        (hRem_S x' hx' b)⟩
  have hQ_ne : Q ≠ 0 := fun hQ0 => hnu <| by
    rw [← Fin.snoc_init_self u, hP_iff_Q (Fin.init u)
      (Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hu i.castSucc)
      (u (Fin.last m)) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, hnu⟩)), hQ0]
    intro α _
    simp
  have hQ_deg_le : Q.totalDegree + Z.card ≤ P.totalDegree := hQdeg hQ_ne
  refine ⟨Q, hQ_deg_le, ?_, hP_iff_Q⟩
  rcases Z.eq_empty_or_nonempty with hZe | ⟨b₀, hb₀⟩
  · simp [hZe]
  · choose x₀ hx₀ using fun i : Fin m => hS i.castSucc
    have hx₀_mem : x₀ ∈ Fintype.piFinset S' := Fintype.mem_piFinset.mpr hx₀
    have hQ_a0 : VanishesToOrder Q (Fin.snoc x₀ b₀) (t - 1) :=
      vanishesToOrder_of_prodLastSub_mul_of_mem ht
        (hsub_eq ▸ vanishesToOrder_sub (hvanZ x₀ hx₀_mem b₀ hb₀) (hRem_S x₀ hx₀_mem b₀))
        (by simpa using hb₀)
    have ht1_le : t - 1 ≤ Q.totalDegree :=
      ((le_vanishingMult_iff hQ_ne _ _).mpr hQ_a0).trans (vanishingMult_le_totalDegree Q _)
    omega

open scoped Classical in
private theorem gridMinProd_le_card_not_vanishesToOrder_field {K : Type*} [Field K] :
    ∀ {n t : ℕ}, 1 ≤ t → ∀ (S : Fin n → Finset K), (∀ i, (S i).Nonempty) →
      ∀ (P : MvPolynomial (Fin n) K),
        (∃ u ∈ Fintype.piFinset S, ¬ VanishesToOrder P u t) →
        gridMinProd (fun i => (S i).card) (P.totalDegree - (t - 1)) ≤
          ((Fintype.piFinset S).filter (fun a => ¬ VanishesToOrder P a t)).card := by
  intro n
  induction n with
  | zero =>
    intro t _ S _ P ⟨u, hu, hnu⟩
    have h0 : (fun i : Fin 0 => (S i).card) = fun _ => 2 := funext fun i => Fin.elim0 i
    rw [h0, gridMinProd_const (by decide : 2 ≤ 2)]
    simpa using Finset.one_le_card.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hnu⟩⟩
  | succ m ih =>
    intro t ht S hS P ⟨u, hu, hnu⟩
    let S' : Fin m → Finset K := fun i => S i.castSucc
    let U := (Fintype.piFinset S).filter (fun a => ¬ VanishesToOrder P a t)
    let B := U.image (fun a => a (Fin.last m))
    let Z := S (Fin.last m) \ B
    have hB_sub : B ⊆ S (Fin.last m) := Finset.image_subset_iff.mpr fun a ha =>
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1 (Fin.last m)
    obtain ⟨Q, hQ_deg_le, hZ_le_D, hP_iff_Q⟩ := exists_quotient_zero_slices ht S hS P hu hnu
    change Q.totalDegree + Z.card ≤ P.totalDegree at hQ_deg_le
    change Z.card ≤ P.totalDegree - (t - 1) at hZ_le_D
    have hslice : ∀ b ∈ B,
        gridMinProd (fun i : Fin m => (S' i).card) (P.totalDegree - (t - 1) - Z.card) ≤
          (U.filter (fun a => a (Fin.last m) = b)).card := by
      intro b hb
      rw [← card_fiber_snoc S (fun a => ¬ VanishesToOrder P a t) b (hB_sub hb)]
      obtain ⟨a, haU, hab⟩ := Finset.mem_image.mp hb
      have hx₀_mem : Fin.init a ∈ Fintype.piFinset S' := Fintype.mem_piFinset.mpr fun i =>
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp haU).1 i.castSucc
      have ha_nv := (Finset.mem_filter.mp haU).2
      rw [← Fin.snoc_init_self a, hab, hP_iff_Q _ hx₀_mem b hb,
        vanishesToOrder_snoc_iff_lastShiftCoeff] at ha_nv
      push Not at ha_nv
      obtain ⟨k, hkt, hnk⟩ := ha_nv
      have hih := ih (by omega : 1 ≤ t - k) S' (fun i => hS i.castSucc) (lastShiftCoeff b k Q)
        ⟨Fin.init a, hx₀_mem, hnk⟩
      have hdeg := totalDegree_lastShiftCoeff_le b k Q
      refine (gridMinProd_antitone_of_pos (fun i => Finset.one_le_card.mpr (hS i.castSucc))
        (by omega : (lastShiftCoeff b k Q).totalDegree - (t - k - 1) ≤
          P.totalDegree - (t - 1) - Z.card)).trans (hih.trans (Finset.card_le_card fun x' hx' =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1, fun hP =>
          (Finset.mem_filter.mp hx').2
            ((vanishesToOrder_snoc_iff_lastShiftCoeff Q x' b t).mp
              ((hP_iff_Q x' (Finset.mem_filter.mp hx').1 b hb).mp hP) k hkt)⟩))
    have hU_ge :
        B.card * gridMinProd (fun i : Fin m => (S' i).card) (P.totalDegree - (t - 1) - Z.card) ≤
          U.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun a => a (Fin.last m)) (s := U) (t := B)
        (fun a ha => Finset.mem_image_of_mem _ ha), ← smul_eq_mul]
      exact Finset.card_nsmul_le_sum B _ _ hslice
    have hZ_card : Z.card = (S (Fin.last m)).card - B.card := Finset.card_sdiff_of_subset hB_sub
    have hB_pos : 1 ≤ B.card := Finset.one_le_card.mpr
      ⟨u (Fin.last m), Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, hnu⟩)⟩
    have hopt := gridMinProd_snoc_le (sizes := fun i => (S i).card)
      (fun i => Finset.one_le_card.mpr (hS i)) hB_pos (Finset.card_le_card hB_sub)
      (hZ_card ▸ hZ_le_D)
    rw [← hZ_card] at hopt
    exact hopt.trans hU_ge

open scoped Classical in
/-- Hasse-multiplicity extension of the Alon–Füredi (1993) / Bishnoi–Clark–Potukuchi–Schmitt
(2018, Section 2 & Theorem 1.2) grid nonzero-locus lower bound over any integral domain `R`
(matching the exact `gridMinProd` bound at `t = 1` and extending to vanishing order `t ≥ 2` via
Hasse derivatives). -/
theorem gridMinProd_le_card_not_vanishesToOrder {R : Type*} [CommRing R] [IsDomain R]
    {n t : ℕ} (S : Fin n → Finset R) (P : MvPolynomial (Fin n) R)
    (hne : ∃ u ∈ Fintype.piFinset S, ¬ VanishesToOrder P u t) :
    gridMinProd (fun i => (S i).card) (P.totalDegree - (t - 1)) ≤
      ((Fintype.piFinset S).filter (fun a => ¬ VanishesToOrder P a t)).card := by
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  let S' : Fin n → Finset K := fun i => (S i).image φ
  have hcard' : ∀ i : Fin n, (S' i).card = (S i).card := fun i =>
    Finset.card_image_of_injective _ hφ
  obtain ⟨u, hu, hnu⟩ := hne
  have ht : 1 ≤ t := Nat.pos_of_ne_zero fun h0 => hnu (h0 ▸ vanishesToOrder_zero P u)
  have hS : ∀ i : Fin n, (S i).Nonempty := fun i => ⟨u i, Fintype.mem_piFinset.mp hu i⟩
  have hlb := gridMinProd_le_card_not_vanishesToOrder_field ht S'
    (fun i => (hS i).image φ) (MvPolynomial.map φ P)
    ⟨φ ∘ u, Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem φ
      (Fintype.mem_piFinset.mp hu i), fun h => hnu ((vanishesToOrder_map_iff hφ P u t).mp h)⟩
  have hgrid : gridMinProd (fun i => (S i).card) (P.totalDegree - (t - 1)) ≤
      gridMinProd (fun i => (S' i).card) ((MvPolynomial.map φ P).totalDegree - (t - 1)) := by
    rw [show (fun i => (S' i).card) = fun i => (S i).card from funext hcard']
    exact gridMinProd_antitone_of_pos (fun i => Finset.one_le_card.mpr (hS i))
      (Nat.sub_le_sub_right (MvPolynomial.totalDegree_map_le φ P) _)
  have hcard_eq :
      ((Fintype.piFinset S').filter (fun a => ¬ VanishesToOrder (MvPolynomial.map φ P) a t)).card =
      ((Fintype.piFinset S).filter (fun a => ¬ VanishesToOrder P a t)).card := by
    symm
    refine Finset.card_bij (fun a _ => φ ∘ a)
      (fun a ha => Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i =>
            Finset.mem_image_of_mem φ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1 i),
          fun h => (Finset.mem_filter.mp ha).2 ((vanishesToOrder_map_iff hφ P a t).mp h)⟩)
      (fun _ _ _ _ heq => funext fun i => hφ (congrFun heq i))
      fun a' ha' => ?_
    choose a ha_mem ha_eq using fun i =>
      Finset.mem_image.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha').1 i)
    have ha_comp : φ ∘ a = a' := funext ha_eq
    exact ⟨a, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ha_mem, fun hvan =>
      (Finset.mem_filter.mp ha').2 (ha_comp ▸ (vanishesToOrder_map_iff hφ P a t).mpr hvan)⟩,
      ha_comp⟩
  exact hgrid.trans (hcard_eq ▸ hlb)

end Cslib.CombinatorialNullstellensatz
