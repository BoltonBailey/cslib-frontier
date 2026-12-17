/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.GeometricTail
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.FlagLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counts of an insertion sum

For the thresholds `D_1 ⊇ D_2 ⊇ ⋯` of an insertion sum `S` of events `H_1, …, H_N`
[OpenAI2026HamiltonianPermanent, Section 9.4]:

* the mean is additive: `Σ_j dim_* D_j = Σ_i dim_* H_i` with at least as many levels as events
  (`Cslib.SubspaceExpr.sum_dim_thresholds`), and the first thresholds do not depend on the
  number of levels (`Cslib.SubspaceExpr.thresholds_val`);
* coordinate subspaces are in direct sum (`Cslib.SubspaceExpr.dim_addImg_single`);
* along the Vandermonde curve `v(t) = (1, t, …, t^{b-1})` (the power vector `Cslib.powVec`),
  whose retained basis is the standard basis, the polynomial-curve insertion step
  (`Cslib.SubspaceExpr.DimCalculus.insertion`) gives pairwise distinct parameters `t_k` with
  `dim_*(Σ_k v(t_k) H_k) ≥ Σ_{j < b} dim_* D_{j+1} - ε`
  (`Cslib.SubspaceExpr.DimCalculus.vandermonde_insertion`), the Vandermonde `U = 0` case of
  that step toward [OpenAI2026HamiltonianPermanent, Lemma 9.4];
* in the law of the integer flag (`Cslib.SubspaceExpr.Flag.expect_intFlag`), the excess above `b`
  is `𝔼 (S - b)₊ = Σ_{j ≥ b} dim_* D_{j+1}` and the shortfall below `b` is
  `𝔼 (b - S)₊ = b dim_* X - Σ_{j < b} dim_* D_{j+1}`, with `D_{j+1} = 0` for `j ≥ m`
  (`Cslib.SubspaceExpr.Flag.expect_excess`, `Cslib.SubspaceExpr.Flag.expect_shortfall`).

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Sections 9.4 and
  10.3, Lemma 9.4][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.SubspaceExpr

variable {K J : Type*} [Field K] (D : DimCalculus K J)

/-- One insertion adds the dimension of the event to the sum of the threshold dimensions, when the
top threshold is zero. -/
theorem sum_dim_insertStep {m : ℕ} (hm : 0 < m) (L : Fin m → PPExpr K J Unit) (hL : Nested L)
    (htop : (L ⟨m - 1, by omega⟩).Le (PPExpr.zero Unit)) (H : PPExpr K J Unit) :
    ∑ j, D.dim (insertStep L H j) = ∑ j, D.dim (L j) + D.dim H := by
  have hstep : ∀ j : Fin m, D.dim (insertStep L H j) =
      D.dim (L j) + D.dim (H.inf (prevThr L j)) - D.dim (H.inf (L j)) := fun j => by
    have hmod := D.dim_add_add_dim_inf (L j) (H.inf (prevThr L j))
    have hinf : D.dim ((L j).inf (H.inf (prevThr L j))) = D.dim (H.inf (L j)) :=
      D.dim_eq_of_eval_eq fun N _ _ S => by
        simp only [PPExpr.eval_inf]
        rw [inf_comm, inf_assoc, inf_eq_right.mpr (hL j N S)]
    rw [insertStep]
    linarith
  simp only [hstep, sum_sub_distrib, sum_add_distrib]
  -- telescoping: `Σ_j dim(H ∩ D_{j-1}) - dim(H ∩ D_j) = dim H - dim(H ∩ D_{m-1})`
  have htel : ∑ j : Fin m, D.dim (H.inf (prevThr L j)) - ∑ j : Fin m, D.dim (H.inf (L j)) =
      D.dim H := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : D.dim (H.inf (prevThr L 0)) = D.dim H :=
      D.dim_eq_of_eval_eq fun N _ _ S => by
        rw [PPExpr.eval_inf, eval_prevThr_zero _ _ rfl, inf_top_eq]
    have hlast : D.dim (H.inf (L (Fin.last m'))) = 0 := by
      refine le_antisymm ?_ (D.dim_nonneg _)
      rw [← D.dim_zero_expr Unit]
      exact D.dim_mono fun N _ _ S => by
        rw [PPExpr.eval_inf]
        exact inf_le_right.trans (htop N S)
    have hmid : ∀ i : Fin m', D.dim (H.inf (prevThr L i.succ)) =
        D.dim (H.inf (L (Fin.castSucc i))) := fun i => by
      have hne : ((i.succ : Fin (m' + 1)) : ℕ) ≠ 0 := by simp
      simp only [prevThr, hne, ↓reduceDIte]
      congr 3
    rw [h0, hlast]
    simp only [hmid]
    ring
  linarith

/-- With at least as many levels as events, the threshold dimensions add up to the
dimensions of the events. -/
theorem sum_dim_thresholds {m : ℕ} :
    ∀ {N : ℕ} (H : Fin N → PPExpr K J Unit), N ≤ m →
      ∑ j, D.dim (thresholds (m := m) H j) = ∑ i, D.dim (H i)
  | 0, _, _ => by
    simp only [thresholds, D.dim_zero_expr, sum_const_zero, univ_eq_empty, sum_empty]
  | N + 1, H, hN => by
    rw [thresholds, sum_dim_insertStep D (by omega) _ (nested_thresholds _)
      (thresholds_le_zero _ _ (by simp; omega)), sum_dim_thresholds (Fin.init H) (by omega),
      Fin.sum_univ_castSucc]
    rfl

/-- The thresholds of the first levels do not depend on how many levels are kept. -/
theorem thresholds_val {m₁ m₂ : ℕ} :
    ∀ {N : ℕ} (H : Fin N → PPExpr K J Unit) (j : ℕ) (h₁ : j < m₁) (h₂ : j < m₂),
      thresholds (m := m₁) H ⟨j, h₁⟩ = thresholds (m := m₂) H ⟨j, h₂⟩
  | 0, _, _, _, _ => rfl
  | N + 1, H, j, h₁, h₂ => by
    simp only [thresholds, insertStep, prevThr]
    rw [thresholds_val (Fin.init H) j h₁ h₂]
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, ↓reduceDIte]
      have h₁' : j - 1 < m₁ := by omega
      have h₂' : j - 1 < m₂ := by omega
      rw [thresholds_val (Fin.init H) (j - 1) h₁' h₂']

/-- **Coordinate subspaces are in direct sum**: `dim_*(Σ_j e_j L_j) = Σ_j dim_* L_j`. -/
theorem dim_addImg_single {ι : Type} [Fintype ι] [DecidableEq ι] (L : ι → PPExpr K J Unit) :
    D.dim (PPExpr.addImg (PPExpr.zero ι) L fun j => Pi.single j 1) = ∑ j, D.dim (L j) := by
  classical
  let R : Matrix ι (Σ _ : ι, Unit) K := fun r x => if x.1 = r then 1 else 0
  let R' : Matrix (Σ _ : ι, Unit) ι K := fun x r => if x.1 = r then 1 else 0
  have hR : R' * R = 1 := by
    ext x y
    obtain ⟨i, ⟨⟩⟩ := x
    obtain ⟨i', ⟨⟩⟩ := y
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [R, R', Sigma.mk.injEq, heq_eq_eq, and_true, mul_ite, mul_one, mul_zero]
    by_cases h : i = i'
    · subst h
      simp
    · simp [h]
  rw [← D.dim_dsum (fun j : ι => L j), ← D.dim_image_of_leftInverse hR]
  refine D.dim_eq_of_eval_eq fun N _ _ S => ?_
  ext w
  rw [PPExpr.mem_eval_addImg, PPExpr.eval_image, Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, x, hx, rfl⟩
    rw [PPExpr.eval_zero, Submodule.mem_bot] at hu
    subst hu
    refine ⟨fun y => x y.1, (PPExpr.mem_eval_dsum _ S _).mpr fun i => ?_, ?_⟩
    · have := hx i
      rw [PPExpr.MemOne] at this
      convert this using 1
    · funext r
      rw [Matrix.matMap_apply, Fintype.sum_sigma]
      simp [R, Pi.single_apply, ite_smul, Finset.sum_apply]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨0, by rw [PPExpr.eval_zero]; exact Submodule.zero_mem _, fun k => v ⟨k, ()⟩,
      fun k => ?_, ?_⟩
    · have := (PPExpr.mem_eval_dsum _ S _).mp hv k
      rw [PPExpr.MemOne]
      convert this using 1
    · funext r
      rw [Matrix.matMap_apply, Fintype.sum_sigma]
      simp [R, Pi.single_apply, ite_smul, Finset.sum_apply]

/-! ### The Vandermonde curve -/

/-- The standard basis vectors as curve coefficients, zero beyond `b`. -/
private def vandCoef (b h : ℕ) : Fin b → K := fun r => if (r : ℕ) = h then 1 else 0

private theorem vPoly_vandCoef {b : ℕ} (t : K) : vPoly (vandCoef b) (b - 1) t = powVec b t := by
  funext r
  have hr : (r : ℕ) ∈ range (b - 1 + 1) := mem_range.mpr (by have := r.isLt; omega)
  simp [vPoly, vandCoef, powVec, Finset.sum_apply, hr]

private theorem retained_vandCoef (b : ℕ) :
    Retained (vandCoef (K := K) b) fun j : Fin b => (j : ℕ) := by
  intro j h hh
  have hb : h < b := hh.trans j.isLt
  refine ⟨Pi.single ⟨h, hb⟩ 1, fun i hi => ?_, ?_⟩
  · have : (⟨h, hb⟩ : Fin b) ≠ i := fun he => by
      rw [← he] at hi
      exact absurd (Fin.le_def.mp hi) (by simp; omega)
    simp [Ne.symm this]
  · rw [Finset.sum_eq_single ⟨h, hb⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simp

/-- **Insertion along the Vandermonde curve**, the Vandermonde case `U = 0` of the
polynomial-curve insertion step (`DimCalculus.insertion`) toward
[OpenAI2026HamiltonianPermanent, Lemma 9.4], for an abstract dimension calculus. For finitely many
tests `H_i`, `ε > 0` and a finite set `A`, some pairwise distinct parameters `t_k` outside `A`
satisfy `dim_*(Σ_k v(t_k) H_{i,k}) ≥ Σ_{j < b} dim_* D_{i,j+1} - ε` for every test, where
`v(t) = (1, t, …, t^{b-1})` and `D_i` are the thresholds of inserting `H_{i,1}, …, H_{i,N}`. -/
theorem DimCalculus.vandermonde_insertion [Infinite K] (b : ℕ) {ι : Type*} [Finite ι] (N : ℕ)
    (H : ι → Fin N → PPExpr K J Unit) {ε : ℝ} (hε : 0 < ε) (A : Finset K) :
    ∃ t : Fin N → K, Function.Injective t ∧ (∀ k, t k ∉ A) ∧ ∀ i,
      ∑ j : Fin b, D.dim (thresholds (m := b) (H i) j) - ε ≤
        D.dim (PPExpr.addImg (PPExpr.zero (Fin b)) (H i) fun k => powVec b (t k)) := by
  obtain ⟨t, ht, hA, hdim⟩ := D.insertion (c := vandCoef b) (d := b - 1)
    (hidx := fun j : Fin b => (j : ℕ)) (fun j => by have := j.isLt; omega) (retained_vandCoef b)
    N (fun _ : ι => PPExpr.zero (Fin b)) H ε hε A
  refine ⟨t, ht, hA, fun i => ?_⟩
  have hc : (fun j : Fin b => vandCoef (K := K) b j) = fun j => Pi.single j 1 := by
    funext j r
    simp [vandCoef, Pi.single_apply, Fin.ext_iff, eq_comm]
  simpa only [vPoly_vandCoef, hc, dim_addImg_single] using hdim i

omit [Field K] in
/-- Summation by parts. -/
private theorem sum_range_sub_mul_by_parts (d g : ℕ → ℝ) :
    ∀ n : ℕ, ∑ k ∈ range (n + 1), (d k - d (k + 1)) * g k =
      d 0 * g 0 + ∑ k ∈ range n, d (k + 1) * (g (k + 1) - g k) - d (n + 1) * g n
  | 0 => by simp; ring
  | n + 1 => by
    rw [sum_range_succ, sum_range_sub_mul_by_parts d g n, sum_range_succ]
    ring

namespace Flag

variable {D} {m : ℕ} (L : Fin m → PPExpr K J Unit) (hL : Nested L) (c : ℝ)

/-- **The law of an integer flag** by summation by parts. -/
theorem expect_intFlag (φ : ℝ → ℝ) :
    (intFlag L hL c).expect D φ = D.dim (PPExpr.top : PPExpr K J Unit) * φ (-c) +
      ∑ j : Fin m, D.dim (L j) * (φ (((j : ℕ) + 1 : ℕ) - c) - φ ((j : ℕ) - c)) := by
  set d : ℕ → ℝ := fun k => D.dim ((intFlag L hL c).thr k)
  have hexp : (intFlag L hL c).expect D φ =
      ∑ k ∈ range (m + 1), (d k - d (k + 1)) * φ ((k : ℝ) - c) := by
    refine sum_congr rfl fun k hk => ?_
    rw [lev_of_lt _ (mem_range.mp hk)]
    rfl
  rw [hexp, sum_range_sub_mul_by_parts d (fun k => φ ((k : ℝ) - c)) m]
  have hd0 : d 0 = D.dim (PPExpr.top : PPExpr K J Unit) := by
    simp only [d]
    rw [intFlag_thr _ _ _ (by omega)]
    simp [intThr]
  have hdm : d (m + 1) = 0 := by
    simp only [d]
    rw [thr_of_le _ (by simp [intFlag]), D.dim_zero_expr]
  have hdj : ∀ j : Fin m, d ((j : ℕ) + 1) = D.dim (L j) := fun j => by
    simp only [d]
    rw [intFlag_thr _ _ _ (by omega)]
    simp [intThr]
  rw [hd0, hdm, ← Fin.sum_univ_eq_sum_range (fun k => d (k + 1) * (φ (((k + 1 : ℕ) : ℝ) - c) -
    φ ((k : ℝ) - c))) m]
  simp only [hdj, Nat.cast_zero, zero_sub, zero_mul, sub_zero]

/-- **The excess above `b`**: `𝔼 (S - b)₊ = Σ_{j ≥ b} dim_* D_{j+1}` for the integer flag `S`
shifted by `-c`. -/
theorem expect_excess (b : ℕ) :
    (intFlag L hL c).expect D (fun x => max (x + c - b) 0) =
      ∑ j : Fin m, if b ≤ (j : ℕ) then D.dim (L j) else 0 := by
  rw [expect_intFlag]
  simp only [neg_add_cancel, zero_sub, max_eq_right (show -(b : ℝ) ≤ 0 by simp), mul_zero,
    zero_add, sub_add_cancel]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  by_cases hb : b ≤ (j : ℕ)
  · have : (b : ℝ) ≤ j := by exact_mod_cast hb
    rw [ite_eq_left hb, max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · have : (j : ℝ) + 1 ≤ b := by exact_mod_cast (show (j : ℕ) + 1 ≤ b by omega)
    rw [ite_eq_right hb, max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- **The shortfall below `b`**: `𝔼 (b - S)₊ = b dim_* X - Σ_{j < b} dim_* D_{j+1}`. -/
theorem expect_shortfall (b : ℕ) :
    (intFlag L hL c).expect D (fun x => max (b - (x + c)) 0) =
      b * D.dim (PPExpr.top : PPExpr K J Unit) -
        ∑ j : Fin m, if (j : ℕ) < b then D.dim (L j) else 0 := by
  rw [expect_intFlag]
  simp only [neg_add_cancel, sub_zero, max_eq_left (show (0 : ℝ) ≤ b by positivity),
    sub_add_cancel]
  rw [mul_comm, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  push_cast
  by_cases hb : (j : ℕ) < b
  · have : (j : ℝ) + 1 ≤ b := by exact_mod_cast (show (j : ℕ) + 1 ≤ b by omega)
    rw [ite_eq_left hb, max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · have : (b : ℝ) ≤ j := by exact_mod_cast (show b ≤ (j : ℕ) by omega)
    rw [ite_eq_right hb, max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

end Flag

end Cslib.SubspaceExpr
