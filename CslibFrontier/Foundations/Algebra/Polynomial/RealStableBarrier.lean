/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealStable
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

import CslibFrontier.Foundations.Algebra.Polynomial.HerglotzPartialFraction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multivariate `1 + ∂_k` Lower-Shift Barrier Lemma

Formalizes the multivariate `1 + ∂_k` lower-shift barrier lemma: for a real-stable polynomial
`p : MvPolynomial (Fin N) ℝ` strictly positive on `[u, ∞)` with logarithmic derivative
`∂_k p(u) / p(u) ≤ (1 - Δ) / (Δ (2 - Δ))`, applying `1 + ∂_k` preserves real-stability,
extends positivity to `[u[k ↦ u_k - Δ], ∞)`, and decreases `∂_j g(u') / g(u') ≤ ∂_j p(u) / p(u)`
for every `j ≠ k`.

## Main definitions

* `Cslib.RealStable.shiftPoly`: affine coordinate shift `p(x + u)` preserving
  `Cslib.ForMathlib.MvPolynomial.IsRealStable`.

## Main results

* `Cslib.RealStable.lower_shift_barrier`: the multivariate `1 + ∂_k` lower-shift barrier theorem.
-/

public section

namespace Cslib.RealStable

open Finset Filter Topology Polynomial MvPolynomial
open Cslib.ForMathlib.MvPolynomial (IsRealStable)
open scoped BigOperators

section ShiftAndLogDeriv

/-- Affine coordinate translation `p(x + u)` on `MvPolynomial (Fin N) ℝ`. -/
@[expose] noncomputable def shiftPoly {N : ℕ} (u : Fin N → ℝ) (p : MvPolynomial (Fin N) ℝ) :
    MvPolynomial (Fin N) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.C (u i)) p

theorem eval_shiftPoly {N : ℕ} (u v : Fin N → ℝ) (p : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.eval v (shiftPoly u p) = MvPolynomial.eval (fun i => v i + u i) p :=
  RingHom.congr_fun (f := (MvPolynomial.eval v).comp
    (MvPolynomial.eval₂Hom MvPolynomial.C fun i => MvPolynomial.X i + MvPolynomial.C (u i)))
    (by ext i <;> simp) p

theorem isRealStable_shiftPoly {N : ℕ} (u : Fin N → ℝ) {p : MvPolynomial (Fin N) ℝ}
    (hp : IsRealStable p) : IsRealStable (shiftPoly u p) :=
  hp.elim (fun h => Or.inl (by rw [h, shiftPoly, map_zero])) fun hp_uh => Or.inr fun z hz =>
    RingHom.congr_fun (f := (MvPolynomial.aeval z).toRingHom.comp
      (MvPolynomial.eval₂Hom MvPolynomial.C fun i => MvPolynomial.X i + MvPolynomial.C (u i)))
      (g := (MvPolynomial.aeval (fun i => z i + (u i : ℂ))).toRingHom)
      (by ext i <;> simp) p ▸ hp_uh _ fun i => by simpa using hz i

theorem pderiv_shiftPoly {N : ℕ} (u : Fin N → ℝ) (k : Fin N) (p : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.pderiv k (shiftPoly u p) = shiftPoly u (MvPolynomial.pderiv k p) := by
  classical
  dsimp only [shiftPoly]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j h =>
    simp only [MvPolynomial.coe_eval₂Hom] at h
    rcases eq_or_ne j k with rfl | hjk
    · simp [h]
    · simp [MvPolynomial.pderiv_X_of_ne hjk, h]

private theorem inv_sub_le_sum_map {s : Multiset ℝ} {t : ℝ} (ht : ∀ y ∈ s, y < t) :
    0 ≤ (s.map fun y => (t - y)⁻¹).sum ∧
      ∀ r ∈ s, (t - r)⁻¹ ≤ (s.map fun y => (t - y)⁻¹).sum := by
  have hnn : ∀ x ∈ s.map fun y => (t - y)⁻¹, 0 ≤ x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    exact inv_nonneg.mpr (by linarith [ht y hy])
  exact ⟨Multiset.sum_nonneg hnn, fun r hr =>
    Multiset.single_le_sum hnn _ (Multiset.mem_map.mpr ⟨r, hr, rfl⟩)⟩

private theorem roots_le_neg_inv {s : Multiset ℝ} {B : ℝ} (hB : 0 < B)
    (hroots : ∀ r ∈ s, r < 0) (hs : (s.map fun r => (0 - r)⁻¹).sum ≤ B⁻¹) :
    ∀ r ∈ s, r ≤ -B := fun r hr => by
  have hle : (-r)⁻¹ ≤ B⁻¹ := (zero_sub r) ▸ ((inv_sub_le_sum_map hroots).2 r hr).trans hs
  linarith [(inv_le_inv₀ (by linarith [hroots r hr]) hB).mp hle]

private theorem mvLine_pos_roots_neg {N : ℕ} {p : MvPolynomial (Fin N) ℝ} (hp : IsRealStable p)
    (i : Fin N) (v : Fin N → ℝ)
    (hv : ∀ t : ℝ, 0 ≤ t → 0 < MvPolynomial.eval (Function.update v i t) p) :
    let q := mvLine p i v
    q ≠ 0 ∧ 0 < q.leadingCoeff ∧ q.roots.card = q.natDegree ∧
      (∀ r ∈ q.roots, r < 0) ∧
      (∀ t : ℝ, (∀ r ∈ q.roots, r < t) → 0 < q.eval t ∧
        q.derivative.eval t / q.eval t = (q.roots.map fun r => (t - r)⁻¹).sum) := by
  intro q
  have hq0 : q ≠ 0 := fun h0 =>
    (hv 0 le_rfl).ne' ((eval_mvLine p i v 0).symm.trans (by simp [q, h0]))
  have hsp : q.Splits := splits_of_upperHalf_ne_zero (mvLine_upperHalf_ne_zero hp i v hq0)
  have hroots : ∀ r ∈ q.roots, r < 0 := fun r hr => not_le.mp fun hle =>
    (hv r hle).ne' ((eval_mvLine p i v r).symm.trans ((Polynomial.mem_roots hq0).mp hr))
  have hprod_pos (t : ℝ) (ht : ∀ r ∈ q.roots, r < t) :
      0 < (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod.eval t := by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    exact Multiset.prod_pos fun x hx => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      simpa using sub_pos.mpr (ht r hr)
  have hev_prod (t : ℝ) : q.eval t =
      q.leadingCoeff * (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod.eval t := by
    simpa only [Polynomial.eval_mul, Polynomial.eval_C] using
      congrArg (Polynomial.eval t) hsp.eq_prod_roots
  have hlc : 0 < q.leadingCoeff := pos_of_mul_pos_left
    (hev_prod 0 ▸ (eval_mvLine p i v 0).symm ▸ hv 0 le_rfl) (hprod_pos 0 hroots).le
  refine ⟨hq0, hlc, Polynomial.splits_iff_card_roots.mp hsp, hroots, fun t ht => ?_⟩
  have hqt : 0 < q.eval t := hev_prod t ▸ mul_pos hlc (hprod_pos t ht)
  exact ⟨hqt, by simpa only [one_div] using hsp.eval_derivative_div_eval_of_ne_zero hqt.ne'⟩

private theorem ray_logDeriv_le {N : ℕ} {p : MvPolynomial (Fin N) ℝ} (hp : IsRealStable p)
    {k : Fin N} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (hvk : v k = 0)
    (hpos : ∀ w, (∀ i, 0 ≤ w i) → 0 < MvPolynomial.eval w p) :
    MvPolynomial.eval v (MvPolynomial.pderiv k p) / MvPolynomial.eval v p ≤
      MvPolynomial.eval 0 (MvPolynomial.pderiv k p) / MvPolynomial.eval 0 p := by
  let w (S : Finset (Fin N)) : Fin N → ℝ := fun i => if i ∈ S then v i else 0
  suffices ∀ S : Finset (Fin N), MvPolynomial.eval (w S) (MvPolynomial.pderiv k p) /
      MvPolynomial.eval (w S) p ≤
        MvPolynomial.eval 0 (MvPolynomial.pderiv k p) / MvPolynomial.eval 0 p by
    simpa only [w, mem_univ, ↓reduceIte] using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [w]
  | @insert j S hj ih =>
    have hins : w (insert j S) = Function.update (w S) j (v j) := by
      ext i
      by_cases h : i = j <;> simp [w, h]
    have h0 : Function.update (w S) j 0 = w S :=
      Function.update_eq_self_iff.mpr (by simp [w, hj])
    rw [hins]
    rcases eq_or_ne j k with rfl | hjk
    · rw [hvk, h0]
      exact ih
    · have hanti := biv_logDeriv_antitone hp (Ne.symm hjk) (w S) fun t ht => hpos _ fun i => by
        by_cases h : i = j <;> by_cases hi : i ∈ S <;> simp [w, h, hi, ht, hv i]
      exact le_trans (by simpa only [h0] using hanti (a := 0) (b := v j) le_rfl (hv j) (hv j)) ih

end ShiftAndLogDeriv

section BarrierProof

private theorem lower_shift_barrier_pos {N : ℕ} {p : MvPolynomial (Fin N) ℝ} (hp : IsRealStable p)
    (k : Fin N) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hpos : ∀ v : Fin N → ℝ, (∀ i, 0 ≤ v i) → 0 < MvPolynomial.eval v p)
    (hs : MvPolynomial.eval 0 (MvPolynomial.pderiv k p) / MvPolynomial.eval 0 p ≤
      (1 - Δ) / (Δ * (2 - Δ)))
    (v : Fin N → ℝ) (hv : ∀ i, Function.update (0 : Fin N → ℝ) k (-Δ) i ≤ v i) :
    0 < MvPolynomial.eval v (p + MvPolynomial.pderiv k p) := by
  let v' := Function.update v k 0
  have hv'0 : ∀ i, 0 ≤ v' i := fun i => by
    rcases eq_or_ne i k with rfl | hik
    · simp [v']
    · simpa only [v', Function.update_of_ne hik, Pi.zero_apply] using hv i
  have hray := ray_logDeriv_le hp hv'0 (Function.update_self k 0 v) hpos
  let q := mvLine p k v'
  obtain ⟨_, _, _, hroots, hq_eval⟩ := mvLine_pos_roots_neg hp k v' fun t ht =>
    hpos _ fun i => by by_cases hik : i = k <;> simp [Function.update, hik, ht, hv'0 i]
  have hq0_le : (q.roots.map fun r => (0 - r)⁻¹).sum ≤ (Δ * (2 - Δ) / (1 - Δ))⁻¹ := by
    rw [← (hq_eval 0 hroots).2, inv_div]
    simpa only [q, v', derivative_mvLine, eval_mvLine, Function.update_idem] using hray.trans hs
  have hΔB : Δ < Δ * (2 - Δ) / (1 - Δ) := (lt_div_iff₀ (by linarith)).mpr (by nlinarith)
  have hroots_lt : ∀ r ∈ q.roots, r < v k := fun r hr => by
    linarith [roots_le_neg_inv (hΔ0.trans hΔB) hroots hq0_le r hr,
      show -Δ ≤ v k by simpa only [Function.update_self] using hv k]
  obtain ⟨hqv_pos, hqv_sum⟩ := hq_eval (v k) hroots_lt
  have hder_nn : 0 ≤ q.derivative.eval (v k) :=
    (div_nonneg_iff.mp (hqv_sum ▸ (inv_sub_le_sum_map hroots_lt).1)).elim
      (·.1) fun h => by linarith [h.2]
  simpa only [q, map_add, derivative_mvLine, eval_mvLine, v', Function.update_idem,
    Function.update_eq_self] using add_pos_of_pos_of_nonneg hqv_pos hder_nn

private theorem herglotz_shift_ratio_ineq {k : ℕ} {α b : Fin k → ℝ} {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hb : ∀ l, 0 < α l ∧ Δ < b l) :
    (∑ l : Fin k, α l / (-Δ + b l)) - (∑ l : Fin k, α l / (0 + b l)) ≤
      -Δ * (-∑ l : Fin k, α l / (-Δ + b l) ^ 2) := by
  rw [neg_mul_neg, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  obtain ⟨hα, hbl⟩ := hb l
  have h1 : 0 < -Δ + b l := by linarith
  have h2 : 0 < b l := by linarith
  rw [zero_add, div_sub_div _ _ h1.ne' h2.ne', mul_div_assoc',
    div_le_div_iff₀ (mul_pos h1 h2) (sq_pos_of_pos h1)]
  nlinarith [mul_pos (mul_pos hΔ0 hα) h1]

private theorem logDeriv_deriv_formula {N : ℕ} {p : MvPolynomial (Fin N) ℝ} {k j : Fin N}
    {w ψ' : ℝ} (hq_pos : 0 < (mvLine p k 0).eval w)
    (hder : HasDerivAt (fun x => (mvLine (MvPolynomial.pderiv j p) k 0).eval x /
      (mvLine p k 0).eval x) ψ' w)
    (hg_pos : 0 < MvPolynomial.eval (Function.update 0 k w) (p + MvPolynomial.pderiv k p)) :
    MvPolynomial.eval (Function.update 0 k w)
        (MvPolynomial.pderiv j (p + MvPolynomial.pderiv k p)) /
      MvPolynomial.eval (Function.update 0 k w) (p + MvPolynomial.pderiv k p) =
      (mvLine (MvPolynomial.pderiv j p) k 0).eval w / (mvLine p k 0).eval w +
        ψ' / (1 + (mvLine p k 0).derivative.eval w / (mvLine p k 0).eval w) := by
  set q₀ := mvLine p k 0
  set r₀ := mvLine (MvPolynomial.pderiv j p) k 0
  have hg_val : MvPolynomial.eval (Function.update 0 k w) (p + MvPolynomial.pderiv k p) =
      q₀.eval w + q₀.derivative.eval w := by
    simp only [q₀, map_add, derivative_mvLine, eval_mvLine]
  have hgj_val : MvPolynomial.eval (Function.update 0 k w)
      (MvPolynomial.pderiv j (p + MvPolynomial.pderiv k p)) =
      r₀.eval w + r₀.derivative.eval w := by
    simp only [r₀, map_add, MvPolynomial.pderiv_comm j k p, derivative_mvLine, eval_mvLine]
  have hqsum_ne : q₀.eval w + q₀.derivative.eval w ≠ 0 := (hg_val ▸ hg_pos).ne'
  rw [hg_val, hgj_val, hder.unique ((r₀.hasDerivAt w).div (q₀.hasDerivAt w) hq_pos.ne'),
    one_add_div hq_pos.ne']
  field_simp [hq_pos.ne', hqsum_ne]
  ring

private theorem phi_negDelta_le {s : Multiset ℝ} {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hroots : ∀ r ∈ s, r < 0)
    (hs₀_le : (s.map fun r => (0 - r)⁻¹).sum ≤ (1 - Δ) / (Δ * (2 - Δ))) :
    (s.map fun r => (-Δ - r)⁻¹).sum ≤ (1 - Δ) / Δ := by
  set s₀ := (s.map fun r => (0 - r)⁻¹).sum
  have hprod : Δ * (2 - Δ) * s₀ ≤ 1 - Δ :=
    (mul_le_mul_of_nonneg_left hs₀_le (show 0 < Δ * (2 - Δ) by nlinarith).le).trans_eq
      (mul_div_cancel₀ _ (show Δ * (2 - Δ) ≠ 0 by nlinarith))
  have hds₀_lt : Δ * s₀ < 1 := by nlinarith [(inv_sub_le_sum_map hroots).1]
  have hterm : ∀ r ∈ s, (-Δ - r)⁻¹ ≤ (1 - Δ * s₀)⁻¹ * (0 - r)⁻¹ := fun r hr => by
    have hnr : 0 < -r := by linarith [hroots r hr]
    have hmul : Δ ≤ (-r) * (Δ * s₀) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((zero_sub r) ▸ (inv_sub_le_sum_map hroots).2 r hr) hΔ0.le) hnr.le
      rwa [mul_left_comm, mul_inv_cancel₀ hnr.ne', mul_one] at this
    rw [zero_sub, ← mul_inv, inv_le_inv₀ (by nlinarith) (mul_pos (by linarith) hnr)]
    linarith
  calc (s.map fun r => (-Δ - r)⁻¹).sum
      ≤ (s.map fun r => (1 - Δ * s₀)⁻¹ * (0 - r)⁻¹).sum := Multiset.sum_map_le_sum_map _ _ hterm
    _ = (1 - Δ * s₀)⁻¹ * s₀ := Multiset.sum_map_mul_left
    _ ≤ (1 - Δ) / Δ := by
      rw [← div_eq_inv_mul, div_le_div_iff₀ (by linarith) hΔ0]
      nlinarith

private theorem herglotz_of_mvLine_biv {N : ℕ} {p : MvPolynomial (Fin N) ℝ} (hp : IsRealStable p)
    (k j : Fin N) (hjk : j ≠ k) {Δ B_lo : ℝ} (hΔ0 : 0 < Δ) (hB_lo : Δ < B_lo)
    (hpos : ∀ v : Fin N → ℝ, (∀ i, 0 ≤ v i) → 0 < MvPolynomial.eval v p)
    (hq0 : mvLine p k 0 ≠ 0) (hsplit : (mvLine p k 0).roots.card = (mvLine p k 0).natDegree)
    (hlc : 0 < (mvLine p k 0).leadingCoeff)
    (hroots_le : ∀ r ∈ (mvLine p k 0).roots, r ≤ -B_lo) :
    let q₀ := mvLine p k 0; let r₀ := mvLine (MvPolynomial.pderiv j p) k 0
    ∃ (c₀ : ℝ) (nc : ℕ) (α b : Fin nc → ℝ),
      (∀ l : Fin nc, 0 < α l ∧ B_lo ≤ b l) ∧
      (∀ w : ℝ, -Δ ≤ w → r₀.eval w / q₀.eval w = c₀ + ∑ l : Fin nc, α l / (w + b l) ∧
        HasDerivAt (fun x => r₀.eval x / q₀.eval x) (-∑ l : Fin nc, α l / (w + b l) ^ 2) w) := by
  intro q₀ r₀
  have hc : q₀.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hlc.ne'
  let A := Polynomial.C q₀.leadingCoeff⁻¹ * q₀
  let R := Polynomial.C q₀.leadingCoeff⁻¹ * r₀
  have hA_m : A.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc.ne']
  have hA_roots : A.roots = q₀.roots := Polynomial.roots_C_mul _ hc
  have hA_split : A.roots.card = A.natDegree := by rwa [hA_roots, Polynomial.natDegree_C_mul hc]
  have hdiv : ∀ x : ℝ, R.eval x / A.eval x = r₀.eval x / q₀.eval x := fun x => by
    simp [R, A, mul_div_mul_left _ _ hc]
  have hdivC : ∀ z : ℂ, (R.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z =
      (r₀.map (algebraMap ℝ ℂ)).eval z / (q₀.map (algebraMap ℝ ℂ)).eval z := fun z => by
    simp only [R, A, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
      Complex.coe_algebraMap, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hc)]
  have hr_ge0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ R.eval x / A.eval x := fun x hx => by
    rw [hdiv]
    obtain ⟨_, _, _, hrt_j, hev_j⟩ := mvLine_pos_roots_neg hp j (Function.update 0 k x) fun t ht =>
      hpos _ fun i => by
        by_cases hij : i = j <;> by_cases hik : i = k <;>
          simp [Function.update, hij, hik, hjk.symm, ht, hx]
    have hupd : Function.update (Function.update (0 : Fin N → ℝ) k x) j 0 =
        Function.update (0 : Fin N → ℝ) k x :=
      Function.update_eq_self_iff.mpr (by simp [Function.update_of_ne hjk])
    have hnn := (inv_sub_le_sum_map hrt_j).1
    rw [← (hev_j 0 hrt_j).2, derivative_mvLine, eval_mvLine, eval_mvLine, hupd] at hnn
    simpa only [r₀, q₀, eval_mvLine] using hnn
  obtain ⟨c₀, nc, α, b, -, hαb, hpf⟩ := rational_herglotz_partial_fraction hA_m hA_split hB_lo
    (by rwa [hA_roots]) (by linarith) hr_ge0
    (fun z hz => hdivC z ▸ biv_logDeriv_im_nonpos hp hjk 0 hq0 z hz)
  exact ⟨c₀, nc, α, b, hαb, fun w hw => by simpa only [hdiv] using hpf w hw⟩

private theorem lower_shift_barrier_logDeriv_zero {N : ℕ} {p : MvPolynomial (Fin N) ℝ}
    (hp : IsRealStable p) (k : Fin N) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hpos : ∀ v : Fin N → ℝ, (∀ i, 0 ≤ v i) → 0 < MvPolynomial.eval v p)
    (hs : MvPolynomial.eval 0 (MvPolynomial.pderiv k p) / MvPolynomial.eval 0 p ≤
      (1 - Δ) / (Δ * (2 - Δ))) (j : Fin N) (hjk : j ≠ k) :
    let g := p + MvPolynomial.pderiv k p
    let u' := Function.update (0 : Fin N → ℝ) k (-Δ)
    MvPolynomial.eval u' (MvPolynomial.pderiv j g) / MvPolynomial.eval u' g ≤
      MvPolynomial.eval 0 (MvPolynomial.pderiv j p) / MvPolynomial.eval 0 p := by
  intro g u'
  set q₀ := mvLine p k 0
  set r₀ := mvLine (MvPolynomial.pderiv j p) k 0
  obtain ⟨hq0, hlc, hsplit, hroots, hq_eval⟩ := mvLine_pos_roots_neg hp k 0 fun t ht =>
    hpos _ fun i => by by_cases hik : i = k <;> simp [Function.update, hik, ht]
  let B_lo := Δ * (2 - Δ) / (1 - Δ)
  have hB_lo : Δ < B_lo := (lt_div_iff₀ (by linarith)).mpr (by nlinarith)
  have hupd0 : Function.update (0 : Fin N → ℝ) k 0 = 0 := Function.update_eq_self_iff.mpr rfl
  have hs₀_le : (q₀.roots.map fun r => (0 - r)⁻¹).sum ≤ (1 - Δ) / (Δ * (2 - Δ)) :=
    (hq_eval 0 hroots).2 ▸ by simpa only [q₀, derivative_mvLine, eval_mvLine, hupd0] using hs
  have hroots_le := roots_le_neg_inv (hΔ0.trans hB_lo) hroots (by rwa [inv_div])
  obtain ⟨c₀, nc, α, b, hαb, hpf⟩ := herglotz_of_mvLine_biv hp k j hjk hΔ0 hB_lo hpos hq0 hsplit
    hlc hroots_le
  obtain ⟨hpf_neg, hder_neg⟩ := hpf (-Δ) le_rfl
  obtain ⟨hpf_zero, _⟩ := hpf 0 (by linarith)
  have hroots_negΔ : ∀ r ∈ q₀.roots, r < -Δ := fun r hr => by linarith [hroots_le r hr]
  obtain ⟨hq_neg_pos, hphi_neg_eq⟩ := hq_eval (-Δ) hroots_negΔ
  have hder_u' := logDeriv_deriv_formula hq_neg_pos hder_neg
    (lower_shift_barrier_pos hp k hΔ0 hΔ1 hpos hs u' fun _ => le_rfl)
  have hΔ_inv : Δ ≤ (1 + q₀.derivative.eval (-Δ) / q₀.eval (-Δ))⁻¹ :=
    (le_inv_comm₀ hΔ0 (by linarith [hphi_neg_eq ▸ (inv_sub_le_sum_map hroots_negΔ).1])).mpr <| by
      linarith [hphi_neg_eq ▸ phi_negDelta_le hΔ0 hΔ1 hroots hs₀_le,
        show 1 + (1 - Δ) / Δ = Δ⁻¹ by rw [sub_div, div_self hΔ0.ne', add_sub_cancel, one_div]]
  have hdiv_le : (-∑ l : Fin nc, α l / (-Δ + b l) ^ 2) /
      (1 + q₀.derivative.eval (-Δ) / q₀.eval (-Δ)) ≤
      -(-Δ * (-∑ l : Fin nc, α l / (-Δ + b l) ^ 2)) :=
    (div_eq_mul_inv _ _).trans_le <| (mul_le_mul_of_nonpos_left hΔ_inv <|
      neg_nonpos.mpr (Finset.sum_nonneg fun l _ =>
        div_nonneg (hαb l).1.le (sq_nonneg _))).trans_eq (by ring)
  have h0eq : r₀.eval 0 / q₀.eval 0 =
      MvPolynomial.eval 0 (MvPolynomial.pderiv j p) / MvPolynomial.eval 0 p := by
    simp only [r₀, q₀, eval_mvLine, hupd0]
  rw [hder_u', hpf_neg, ← h0eq, hpf_zero]
  linarith [herglotz_shift_ratio_ineq hΔ0 fun l => ⟨(hαb l).1, hB_lo.trans_le (hαb l).2⟩, hdiv_le]

/-- **Multivariate `1 + ∂_k` lower-shift barrier lemma**: for real-stable
`p : MvPolynomial (Fin N) ℝ` positive on `[u, ∞)` with `∂_k p(u) / p(u) ≤ (1 - Δ) / (Δ (2 - Δ))`,
`g := p + ∂_k p` is real-stable, strictly positive on `[u[k ↦ u_k - Δ], ∞)`, and satisfies
`∂_j g(u') / g(u') ≤ ∂_j p(u) / p(u)` for every `j ≠ k`. -/
theorem lower_shift_barrier {N : ℕ} {p : MvPolynomial (Fin N) ℝ} (hp : IsRealStable p)
    (k : Fin N) (u : Fin N → ℝ) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hpos : ∀ v : Fin N → ℝ, (∀ i, u i ≤ v i) → 0 < MvPolynomial.eval v p)
    (hs : MvPolynomial.eval u (MvPolynomial.pderiv k p) / MvPolynomial.eval u p ≤
      (1 - Δ) / (Δ * (2 - Δ))) :
    let g := p + MvPolynomial.pderiv k p
    let u' := Function.update u k (u k - Δ)
    IsRealStable g ∧
      (∀ v : Fin N → ℝ, (∀ i, u' i ≤ v i) → 0 < MvPolynomial.eval v g) ∧
      ∀ j : Fin N, j ≠ k →
        MvPolynomial.eval u' (MvPolynomial.pderiv j g) / MvPolynomial.eval u' g ≤
          MvPolynomial.eval u (MvPolynomial.pderiv j p) / MvPolynomial.eval u p := by
  intro g u'
  let p₀ := shiftPoly u p
  have hp₀ : IsRealStable p₀ := isRealStable_shiftPoly u hp
  have hpos₀ : ∀ v : Fin N → ℝ, (∀ i, 0 ≤ v i) → 0 < MvPolynomial.eval v p₀ := fun v hv =>
    (eval_shiftPoly u v p).symm ▸ hpos _ fun i => by linarith [hv i]
  have hs₀ : MvPolynomial.eval 0 (MvPolynomial.pderiv k p₀) / MvPolynomial.eval 0 p₀ ≤
      (1 - Δ) / (Δ * (2 - Δ)) := by
    simpa only [p₀, pderiv_shiftPoly, eval_shiftPoly, Pi.zero_apply, zero_add] using hs
  have hg₀_eq : shiftPoly u g = p₀ + MvPolynomial.pderiv k p₀ :=
    (map_add (MvPolynomial.eval₂Hom MvPolynomial.C _) p _).trans
      (congrArg (p₀ + ·) (pderiv_shiftPoly u k p).symm)
  refine ⟨by simpa using isRealStable_add_mul_pderiv hp k 1, fun v hv => ?_, fun j hjk => ?_⟩
  · have hv' : ∀ i, Function.update (0 : Fin N → ℝ) k (-Δ) i ≤ v i - u i := fun i => by
      have hi := hv i
      by_cases hik : i = k <;>
        simp only [Function.update_apply, hik, ↓reduceIte, Pi.zero_apply, u'] at hi ⊢ <;> linarith
    simpa only [← hg₀_eq, eval_shiftPoly, sub_add_cancel] using
      lower_shift_barrier_pos hp₀ k hΔ0 hΔ1 hpos₀ hs₀ (fun i => v i - u i) hv'
  · have hu_eq : (fun i => Function.update (0 : Fin N → ℝ) k (-Δ) i + u i) = u' := by
      ext i
      by_cases hik : i = k <;> simp [Function.update, u', hik, sub_eq_add_neg, add_comm]
    have hld := lower_shift_barrier_logDeriv_zero hp₀ k hΔ0 hΔ1 hpos₀ hs₀ j hjk
    dsimp only at hld
    rw [← hg₀_eq] at hld
    simpa only [p₀, pderiv_shiftPoly, eval_shiftPoly, hu_eq, Pi.zero_apply, zero_add] using hld

end BarrierProof

end Cslib.RealStable
