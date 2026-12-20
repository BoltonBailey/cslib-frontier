/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.Defs
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.Buckets
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Chebyshev

/-!
# Forward-Only Quadratic Potential and One-Step Query Drop

Defines the pivot-averaged quadratic potential `avgQuadPot` measuring distinguishability between
the bucketed YES ensemble `{π * yesSwap J c h | h ∈ F}` and the bucketed NO ensemble
`{π * noSwap J c b | b : BucketMap n}`, and proves that any single forward arity-`n` permutation
query (uncontrolled or controlled on an active predicate `active`) decreases `avgQuadPot` by at
most `18 / √(2 ^ (n / 2 - 1))` [Fefferman and Kimmel][FeffermanKimmel2018].

## Main definitions

* `Cslib.Quantum.quadMix`, `Cslib.Quantum.quadPot`: mixed YES+NO state and squared-norm potential
  `Φ_t(c, π) = ‖|F|⁻¹ ∑_{h ∈ F} ψ(π * yesSwap J c h) + L^{-M} ∑_b ψ(π * noSwap J c b)‖²`.
* `Cslib.Quantum.avgPivot`, `Cslib.Quantum.avgQuadPot`: uniform average over pivot maps `c` and
  pivot-consistent base permutations `π ∈ specPermFinset (pivSpec J g c)`.

## Main results

* `Cslib.Quantum.avg_bucketSwap_eq`: change-of-variables identity turning pivot-averaged swap sums
  into averages over `specPermFinset (modSpec J g f)`.
* `Cslib.Quantum.forward_step_potential_drop_le`: one-step potential drop bound
  `avgQuadPot ψ - avgQuadPot ψ' ≤ 18 / √(2 ^ (n / 2 - 1))` for any forward query step.

## Implementation notes

The one-step drop proof splits the active slice difference over `Fin n → Bool` via
`sum_four_regions`: (1) fixed buckets `J` cancel identically, (2) pivot slots `(true, c v, v)`
contribute at most `4 / L ≤ 2 / √L` after averaging over `c`, and (3–4) the YES-side and NO-side
off-pivot regions are bounded uniformly by `region_perturbation_drop_le` (`8 / √L` each).

## References

* [B. Fefferman, S. Kimmel, *Quantum vs. Classical Proofs and Subset
  Verification*][FeffermanKimmel2018]
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### Active and inactive register slices -/

section ActiveSlice

variable {n W : ℕ} (A : Fin n ↪ Fin W)
  (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop) [DecidablePred active]

/-- Active-branch slice of `φ` at query-register basis string `x : Fin n → Bool`. -/
private noncomputable def activeSlice (φ : Qubits W) (x : Fin n → Bool) :
    EuclideanSpace ℂ ({j : Fin W // ¬∃ i, A i = j} → Bool) :=
  WithLp.toLp 2 fun ext => if active ext then φ.ofLp ((splitEquiv A).symm (x, ext)) else 0

/-- Inactive-branch slice of `φ` at query-register basis string `x : Fin n → Bool`. -/
private noncomputable abbrev inactiveSlice (φ : Qubits W) (x : Fin n → Bool) :
    EuclideanSpace ℂ ({j : Fin W // ¬∃ i, A i = j} → Bool) :=
  activeSlice A (fun ext => ¬ active ext) φ x

private theorem norm_sq_eq_active_add_inactive (φ : Qubits W) :
    ‖φ‖ ^ 2 =
      (∑ x : Fin n → Bool, ‖activeSlice A active φ x‖ ^ 2) +
        (∑ x : Fin n → Bool, ‖inactiveSlice A active φ x‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  rw [← Fintype.sum_equiv (splitEquiv A).symm
    (fun p => ‖φ.ofLp ((splitEquiv A).symm p)‖ ^ 2) (fun y => ‖φ.ofLp y‖ ^ 2) (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ext _ => ?_
  simp only [inactiveSlice, activeSlice]
  by_cases h : active ext <;> simp [h]

private theorem activeSlice_add (φ₁ φ₂ : Qubits W) (x : Fin n → Bool) :
    activeSlice A active (φ₁ + φ₂) x = activeSlice A active φ₁ x + activeSlice A active φ₂ x := by
  ext ext
  simp only [activeSlice, WithLp.ofLp_add, Pi.add_apply]
  split_ifs <;> simp

private theorem activeSlice_smul (c : ℂ) (φ : Qubits W) (x : Fin n → Bool) :
    activeSlice A active (c • φ) x = c • activeSlice A active φ x := by
  ext ext
  simp only [activeSlice, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem activeSlice_sum {α : Type*} (s : Finset α) (f : α → Qubits W)
    (x : Fin n → Bool) :
    activeSlice A active (∑ a ∈ s, f a) x = ∑ a ∈ s, activeSlice A active (f a) x := by
  ext ext
  simp only [activeSlice, WithLp.ofLp_sum, Finset.sum_apply]
  split_ifs <;> simp

private theorem sum_activeSlice_norm_sq_le (φ : Qubits W) :
    ∑ z : Fin n → Bool, ‖activeSlice A active φ z‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  linarith [norm_sq_eq_active_add_inactive A active φ,
    Finset.sum_nonneg fun x (_ : x ∈ (univ : Finset (Fin n → Bool))) =>
      sq_nonneg ‖inactiveSlice A active φ x‖]

end ActiveSlice

/-! ### Quadratic potential `quadPot` and pivot average `avgPivot` -/

/-- Sum of the YES-ensemble and NO-ensemble average states at pivot `(c, π)`. -/
@[expose] noncomputable def quadMix {n W : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (F : Finset (BucketMap n)) (ψ : Equiv.Perm (Fin n → Bool) → Qubits W)
    (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) : Qubits W :=
  ((F.card : ℝ)⁻¹ : ℂ) • ∑ h ∈ F, ψ (π * yesSwap hn J c h) +
    ((Fintype.card (BucketMap n) : ℝ)⁻¹ : ℂ) • ∑ b : BucketMap n, ψ (π * noSwap hn J c b)

private theorem activeSlice_quadMix {n W : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (F : Finset (BucketMap n)) (A : Fin n ↪ Fin W)
    (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop) [DecidablePred active]
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) (c : BucketMap n)
    (π : Equiv.Perm (Fin n → Bool)) (z : Fin n → Bool) :
    activeSlice A active (quadMix hn J F ψ c π) z =
      ((F.card : ℝ)⁻¹ : ℂ) • ∑ h ∈ F, activeSlice A active (ψ (π * yesSwap hn J c h)) z +
        ((Fintype.card (BucketMap n) : ℝ)⁻¹ : ℂ) •
          ∑ b : BucketMap n, activeSlice A active (ψ (π * noSwap hn J c b)) z := by
  simp only [quadMix, activeSlice_add, activeSlice_smul, activeSlice_sum]

/-- Pointwise quadratic potential `‖quadMix hn J F ψ c π‖²`. -/
@[expose] noncomputable def quadPot {n W : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (F : Finset (BucketMap n)) (ψ : Equiv.Perm (Fin n → Bool) → Qubits W)
    (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) : ℝ :=
  ‖quadMix hn J F ψ c π‖ ^ 2

/-- Uniform average over all pivot maps `c : BucketMap n` and base permutations
`π ∈ specPermFinset hn (pivSpec J g c)`. -/
@[expose] noncomputable def avgPivot {n : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (g : BucketMap n) (f : BucketMap n → Equiv.Perm (Fin n → Bool) → ℝ) : ℝ :=
  (Fintype.card (BucketMap n) : ℝ)⁻¹ *
    ∑ c : BucketMap n, ((specPermFinset hn (pivSpec J g c)).card : ℝ)⁻¹ *
      ∑ π ∈ specPermFinset hn (pivSpec J g c), f c π

/-- Pivot-averaged quadratic potential `avgPivot hn J g (quadPot hn J F ψ)`. -/
@[expose] noncomputable def avgQuadPot {n W : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (g : BucketMap n) (F : Finset (BucketMap n))
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) : ℝ :=
  avgPivot hn J g (quadPot hn J F ψ)

section AvgPivotProperties

variable {n : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n)) (g : BucketMap n)

theorem avgPivot_const (C : ℝ) : avgPivot hn J g (fun _ _ => C) = C := by
  have hin (c : BucketMap n) : ((specPermFinset hn (pivSpec J g c)).card : ℝ)⁻¹ *
      ∑ _π ∈ specPermFinset hn (pivSpec J g c), C = C := by
    rw [Finset.sum_const, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (specPermFinset_nonempty hn _).card_pos.ne')]
  simp only [avgPivot]
  simp_rw [hin]
  rw [Finset.sum_const, card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

private theorem avgPivot_add (f₁ f₂ : BucketMap n → Equiv.Perm (Fin n → Bool) → ℝ) :
    avgPivot hn J g (fun c π => f₁ c π + f₂ c π) = avgPivot hn J g f₁ + avgPivot hn J g f₂ := by
  simp only [avgPivot, Finset.sum_add_distrib, mul_add]

theorem avgPivot_sub (f₁ f₂ : BucketMap n → Equiv.Perm (Fin n → Bool) → ℝ) :
    avgPivot hn J g (fun c π => f₁ c π - f₂ c π) = avgPivot hn J g f₁ - avgPivot hn J g f₂ := by
  simp only [avgPivot, Finset.sum_sub_distrib, mul_sub]

theorem avgPivot_mul (C : ℝ) (f : BucketMap n → Equiv.Perm (Fin n → Bool) → ℝ) :
    avgPivot hn J g (fun c π => C * f c π) = C * avgPivot hn J g f := by
  sum_ring [avgPivot]

private theorem avgPivot_sum {α : Type*} (t : Finset α)
    (G : α → BucketMap n → Equiv.Perm (Fin n → Bool) → ℝ) :
    avgPivot hn J g (fun c π => ∑ x ∈ t, G x c π) = ∑ x ∈ t, avgPivot hn J g (G x) := by
  sum_ring [avgPivot]

theorem avgPivot_mono {f₁ f₂ : BucketMap n → Equiv.Perm (Fin n → Bool) → ℝ}
    (h : ∀ c π, f₁ c π ≤ f₂ c π) : avgPivot hn J g f₁ ≤ avgPivot hn J g f₂ := by
  unfold avgPivot
  gcongr
  exact h _ _

theorem avgPivot_sq_le (f : BucketMap n → Equiv.Perm (Fin n → Bool) → ℝ) :
    (avgPivot hn J g f) ^ 2 ≤ avgPivot hn J g (fun c π => f c π ^ 2) := by
  have h1 := real_avg_sq_le (s := (univ : Finset (BucketMap n))) univ_nonempty
    (fun c => ((specPermFinset hn (pivSpec J g c)).card : ℝ)⁻¹ *
      ∑ π ∈ specPermFinset hn (pivSpec J g c), f c π)
  simp only [card_univ] at h1
  refine h1.trans ?_
  unfold avgPivot
  gcongr
  exact real_avg_sq_le (specPermFinset_nonempty hn _) (f _)

private theorem pivSpec_avg_bucketSwap (c : BucketMap n) (f : Bucket n → Bool × Slot n)
    (F : Equiv.Perm (Fin n → Bool) → ℝ) :
    ((specPermFinset hn (pivSpec J g c)).card : ℝ)⁻¹ *
      ∑ π ∈ specPermFinset hn (pivSpec J g c), F (π * bucketSwap hn Jᶜ c f) =
    ((specPermFinset hn (modSpec J g f)).card : ℝ)⁻¹ *
      ∑ σ ∈ specPermFinset hn (modSpec J g f), F σ := by
  rw [card_specPermFinset_piv_eq_mod hn J g c f]
  congr 1
  rw [← Finset.sum_coe_sort (specPermFinset hn (pivSpec J g c)),
    ← Finset.sum_coe_sort (specPermFinset hn (modSpec J g f))]
  exact Fintype.sum_equiv (specPermEquiv hn J g c f) _ _ fun _ => rfl

private theorem avgPivot_bucketSwap (f : Bucket n → Bool × Slot n)
    (F : Equiv.Perm (Fin n → Bool) → ℝ) :
    avgPivot hn J g (fun c π => F (π * bucketSwap hn Jᶜ c f)) =
      ((specPermFinset hn (modSpec J g f)).card : ℝ)⁻¹ *
        ∑ σ ∈ specPermFinset hn (modSpec J g f), F σ := by
  have hBM : (0 : ℝ) < Fintype.card (BucketMap n) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [avgPivot, pivSpec_avg_bucketSwap, Finset.sum_const, card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hBM.ne']

theorem avg_bucketSwap_eq {ι α : Type*} [Fintype ι] (s : Finset α)
    (f : α → Bucket n → Bool × Slot n) (P : ι → Equiv.Perm (Fin n → Bool) → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (fun c π =>
        (s.card : ℝ)⁻¹ * ∑ a ∈ s, P i (π * bucketSwap hn Jᶜ c (f a))) =
    (s.card : ℝ)⁻¹ * ∑ a ∈ s, (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      ((specPermFinset hn (modSpec J g (f a))).card : ℝ)⁻¹ *
        ∑ σ ∈ specPermFinset hn (modSpec J g (f a)), P i σ := by
  sum_ring [avgPivot_mul, avgPivot_sum, avgPivot_bucketSwap]

end AvgPivotProperties

/-! ### Four-region perturbation bounds and one-step forward-query drop -/

private theorem sum_disjoint_bucketPair_le {n : ℕ} (hn : 6 ≤ n) (U : Finset (Bucket n))
    (b₁ b₂ : Bool) (a₁ a₂ : BucketMap n) (hne : ∀ v ∈ U, b₁ ≠ b₂ ∨ a₁ v ≠ a₂ v)
    (f : (Fin n → Bool) → ℝ) (hf_nn : ∀ z, 0 ≤ f z) (hf_sum : ∑ z, f z ≤ 1) :
    ∑ v ∈ U, (f (bucketElem hn b₁ (a₁ v) v) + f (bucketElem hn b₂ (a₂ v) v)) ≤ 1 := by
  have hinj (b : Bool) (a : BucketMap n) :
      Function.Injective (fun v => bucketElem hn b (a v) v) := fun _ _ heq =>
    (Prod.mk.inj ((Prod.mk.inj ((bucketEquiv hn).symm.injective heq)).2)).2
  have hdisj : Disjoint (U.image fun v => bucketElem hn b₁ (a₁ v) v)
      (U.image fun v => bucketElem hn b₂ (a₂ v) v) := disjoint_left.mpr fun _ hx₁ hx₂ => by
    obtain ⟨v₁, hv₁, rfl⟩ := mem_image.mp hx₁
    obtain ⟨v₂, _, heq⟩ := mem_image.mp hx₂
    have h' := (bucketEquiv hn).symm.injective heq
    simp only [Prod.mk.injEq] at h'
    obtain ⟨hb, ha, rfl⟩ := h'
    exact (hne v₂ hv₁).elim (fun h => h hb.symm) (fun h => h ha.symm)
  rw [Finset.sum_add_distrib, ← Finset.sum_image (fun _ _ _ _ heq => hinj b₁ a₁ heq),
    ← Finset.sum_image (fun _ _ _ _ heq => hinj b₂ a₂ heq), ← Finset.sum_union hdisj]
  exact (Finset.sum_le_univ_sum_of_nonneg hf_nn).trans hf_sum

private theorem sum_two_mul_cs_le_eight_div_sqrt {α : Type*} (s : Finset α)
    (u v : α → ℝ) {L : ℝ} (hL : 0 < L)
    (hu_sq : ∑ a ∈ s, u a ^ 2 ≤ 4) (hv_sq : ∑ a ∈ s, v a ^ 2 ≤ 4 / L) :
    ∑ a ∈ s, 2 * u a * v a ≤ 8 / Real.sqrt L := by
  have hsq : (∑ a ∈ s, u a * v a) ^ 2 ≤ (4 / Real.sqrt L) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hL.le]
    refine (Finset.sum_mul_sq_le_sq_mul_sq s u v).trans ?_
    calc (∑ a ∈ s, u a ^ 2) * (∑ a ∈ s, v a ^ 2) ≤ 4 * (4 / L) := by gcongr
      _ = 4 ^ 2 / L := by ring
  have h4L : ∑ a ∈ s, u a * v a ≤ 4 / Real.sqrt L := by
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg L)]
  have h2mul : ∑ a ∈ s, 2 * u a * v a = 2 * ∑ a ∈ s, u a * v a := by sum_ring
  linarith [show 2 * (4 / Real.sqrt L) = 8 / Real.sqrt L by ring]

private theorem sum_bucket_sub_le {n : ℕ} (hn : 6 ≤ n) (b : Bool)
    (U : Finset (Bucket n)) (slots : Bucket n → Finset (Slot n))
    (f : (Fin n → Bool) → ℝ) (hf_nn : ∀ z, 0 ≤ f z) {B : ℝ} (hf_sum : ∑ z, f z ≤ B) :
    ∑ v ∈ U, ∑ a ∈ slots v, f (bucketElem hn b a v) ≤ B := by
  rw [Finset.sum_sigma', ← Finset.sum_image (f := f) fun ⟨v₁, a₁⟩ _ ⟨v₂, a₂⟩ _ h => by
    have h' := (bucketEquiv hn).symm.injective h
    simp only [Prod.mk.injEq] at h'
    exact Sigma.ext h'.2.2 (heq_of_eq h'.2.1)]
  exact (Finset.sum_le_univ_sum_of_nonneg hf_nn).trans hf_sum

/-- Sum of squared perturbation vectors across `Jᶜ × slots` is at most `4 / 2 ^ (n / 2 - 1)`. -/
private theorem region_perturbation_sq_sum_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hn : 6 ≤ n) (J : Finset (Bucket n)) (c : BucketMap n)
    (b₀ : Bool) (slots : Bucket n → Finset (Slot n))
    (S : Finset (BucketMap n)) (N : ℝ) (hN_pos : 0 < N) (hSN : (S.card : ℝ) ≤ N)
    (hlow : ∀ v ∈ Jᶜ, ∀ a ∈ slots v,
      ((S.filter fun x => x v = a).card : ℝ) ≤ 2 * N / (2 : ℝ) ^ (n / 2 - 1))
    (ψ_swap : BucketMap n → (Fin n → Bool) → E)
    (hψ_sum : ∀ x ∈ S, ∑ z : Fin n → Bool, ‖ψ_swap x z‖ ^ 2 ≤ 1)
    (hdisj : ∀ x ∈ S, ∀ v ∈ Jᶜ, x v ∈ slots v → true ≠ b₀ ∨ c v ≠ x v) :
    ∑ v ∈ Jᶜ, ∑ a ∈ slots v,
        ‖(N⁻¹ : ℂ) • ∑ x ∈ S.filter (fun x => x v = a),
          (ψ_swap x (bucketElem hn true (c v) v) - ψ_swap x (bucketElem hn b₀ a v))‖ ^ 2 ≤
      4 / (2 : ℝ) ^ (n / 2 - 1) := by
  let L : ℝ := (2 : ℝ) ^ (n / 2 - 1)
  have hL_pos : 0 < L := by positivity
  let term (v : Bucket n) (a : Slot n) : ℝ :=
    ∑ x ∈ S.filter (fun x => x v = a),
      (‖ψ_swap x (bucketElem hn true (c v) v)‖ ^ 2 + ‖ψ_swap x (bucketElem hn b₀ a v)‖ ^ 2)
  have hterm (v : Bucket n) (hv : v ∈ Jᶜ) (a : Slot n) (ha : a ∈ slots v) :
      ‖(N⁻¹ : ℂ) • ∑ x ∈ S.filter (fun x => x v = a),
        (ψ_swap x (bucketElem hn true (c v) v) - ψ_swap x (bucketElem hn b₀ a v))‖ ^ 2 ≤
      (4 / (L * N)) * term v a := by
    let Sva := S.filter (fun x => x v = a)
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN_pos.le,
      mul_pow]
    have hcs1 : ‖∑ x ∈ Sva,
          (ψ_swap x (bucketElem hn true (c v) v) - ψ_swap x (bucketElem hn b₀ a v))‖ ^ 2 ≤
        (Sva.card : ℝ) * ∑ x ∈ Sva,
          ‖ψ_swap x (bucketElem hn true (c v) v) - ψ_swap x (bucketElem hn b₀ a v)‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Sva _) 2).trans sq_sum_le_card_mul_sum_sq
    have hsub_le : ∑ x ∈ Sva,
          ‖ψ_swap x (bucketElem hn true (c v) v) - ψ_swap x (bucketElem hn b₀ a v)‖ ^ 2 ≤
        2 * term v a := by
      refine (Finset.sum_le_sum fun x _ => ?_).trans_eq (Finset.mul_sum ..).symm
      simpa only [← sub_eq_add_neg, norm_neg, ← mul_add] using norm_add_sq_le_two
        (ψ_swap x (bucketElem hn true (c v) v)) (-ψ_swap x (bucketElem hn b₀ a v))
    have hterm_nn : 0 ≤ term v a := Finset.sum_nonneg fun _ _ => by positivity
    calc (N⁻¹) ^ 2 * ‖∑ x ∈ Sva, _‖ ^ 2
        ≤ (N⁻¹) ^ 2 * ((2 * N / L) * (2 * term v a)) := by
          gcongr
          refine hcs1.trans ?_
          gcongr
          exact hlow v hv a ha
      _ = (4 / (L * N)) * term v a := by
          field_simp [hN_pos.ne', hL_pos.ne']
          ring
  have hswap : ∑ v ∈ Jᶜ, ∑ a ∈ slots v, term v a =
      ∑ x ∈ S, ∑ v ∈ Jᶜ.filter (fun v => x v ∈ slots v),
        (‖ψ_swap x (bucketElem hn true (c v) v)‖ ^ 2 +
          ‖ψ_swap x (bucketElem hn b₀ (x v) v)‖ ^ 2) := by
    have hinner (v : Bucket n) : ∑ a ∈ slots v, term v a =
        ∑ x ∈ S, if x v ∈ slots v then
          ‖ψ_swap x (bucketElem hn true (c v) v)‖ ^ 2 +
            ‖ψ_swap x (bucketElem hn b₀ (x v) v)‖ ^ 2 else 0 := by
      simp_rw [term, Finset.sum_filter]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    simp only [Finset.sum_filter]
  calc ∑ v ∈ Jᶜ, ∑ a ∈ slots v, _
      ≤ (4 / (L * N)) * ∑ v ∈ Jᶜ, ∑ a ∈ slots v, term v a := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun a ha => hterm v hv a ha
    _ ≤ (4 / (L * N)) * N := by
        rw [hswap]
        gcongr
        refine (Finset.sum_le_sum fun x hx => sum_disjoint_bucketPair_le hn _ true b₀ c x
          (fun v hv => hdisj x hx v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
          (fun z => ‖ψ_swap x z‖ ^ 2) (fun _ => sq_nonneg _) (hψ_sum x hx)).trans ?_
        simpa using hSN
    _ = 4 / L := by field_simp [hL_pos.ne', hN_pos.ne']

private theorem region_perturbation_drop_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hn : 6 ≤ n) (J : Finset (Bucket n)) (c : BucketMap n)
    (b₀ : Bool) (slots : Bucket n → Finset (Slot n))
    (S : Finset (BucketMap n)) (N : ℝ) (hN_pos : 0 < N) (hSN : (S.card : ℝ) ≤ N)
    (hlow : ∀ v ∈ Jᶜ, ∀ a ∈ slots v,
      ((S.filter fun x => x v = a).card : ℝ) ≤ 2 * N / (2 : ℝ) ^ (n / 2 - 1))
    (V V' : (Fin n → Bool) → E)
    (ψ_swap : BucketMap n → (Fin n → Bool) → E)
    (hψ_sum : ∀ x ∈ S, ∑ z : Fin n → Bool, ‖ψ_swap x z‖ ^ 2 ≤ 1)
    (hdisj : ∀ x ∈ S, ∀ v ∈ Jᶜ, x v ∈ slots v → true ≠ b₀ ∨ c v ≠ x v)
    (hV_sum : ∑ z : Fin n → Bool, ‖V z‖ ^ 2 ≤ 4)
    (hV'_eq : ∀ v ∈ Jᶜ, ∀ a ∈ slots v,
      V' (bucketElem hn b₀ a v) = V (bucketElem hn b₀ a v) +
        (N⁻¹ : ℂ) • ∑ x ∈ S.filter (fun x => x v = a),
          (ψ_swap x (bucketElem hn true (c v) v) - ψ_swap x (bucketElem hn b₀ a v))) :
    ∑ v ∈ Jᶜ, ∑ a ∈ slots v,
        (‖V (bucketElem hn b₀ a v)‖ ^ 2 - ‖V' (bucketElem hn b₀ a v)‖ ^ 2) ≤
      8 / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
  let Δ (v : Bucket n) (a : Slot n) : E :=
    (N⁻¹ : ℂ) • ∑ x ∈ S.filter (fun x => x v = a),
      (ψ_swap x (bucketElem hn true (c v) v) - ψ_swap x (bucketElem hn b₀ a v))
  refine (Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun a ha => ?_).trans (by
    simpa only [Finset.sum_sigma] using
      sum_two_mul_cs_le_eight_div_sqrt (Jᶜ.sigma slots)
        (fun p => ‖V (bucketElem hn b₀ p.2 p.1)‖) (fun p => ‖Δ p.1 p.2‖)
        (L := (2 : ℝ) ^ (n / 2 - 1)) (by positivity)
        (by simpa only [Finset.sum_sigma] using
          sum_bucket_sub_le hn b₀ Jᶜ slots (fun z => ‖V z‖ ^ 2) (fun _ => sq_nonneg _) hV_sum)
        (by simpa only [Finset.sum_sigma] using
          region_perturbation_sq_sum_le hn J c b₀ slots S N hN_pos hSN hlow ψ_swap hψ_sum hdisj))
  rw [hV'_eq v hv a ha]
  exact norm_sq_sub_norm_add_sq_le _ _

/-- Post-query swapped active slice of `quadMix` at `z : Fin n → Bool`. -/
private noncomputable def quadMixSwappedSlice {n W : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (F : Finset (BucketMap n)) (A : Fin n ↪ Fin W)
    (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop) [DecidablePred active]
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) (c : BucketMap n)
    (π : Equiv.Perm (Fin n → Bool)) (z : Fin n → Bool) :
    EuclideanSpace ℂ ({j : Fin W // ¬∃ i, A i = j} → Bool) :=
  ((F.card : ℝ)⁻¹ : ℂ) •
      ∑ h ∈ F, activeSlice A active (ψ (π * yesSwap hn J c h)) (yesSwap hn J c h z) +
    ((Fintype.card (BucketMap n) : ℝ)⁻¹ : ℂ) •
      ∑ b : BucketMap n, activeSlice A active (ψ (π * noSwap hn J c b)) (noSwap hn J c b z)

/-- Active-slice decomposition of the one-step quadratic potential change under a forward query. -/
private theorem quadPot_forward_step_diff_eq {n W : ℕ} (hn : 6 ≤ n)
    (J : Finset (Bucket n)) (F : Finset (BucketMap n))
    (ψ ψ' : Equiv.Perm (Fin n → Bool) → Qubits W)
    (A : Fin n ↪ Fin W) (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop)
    [DecidablePred active]
    (hstep : ∀ σ x ext,
      (ψ' σ).ofLp ((splitEquiv A).symm (x, ext)) =
        if active ext then (ψ σ).ofLp ((splitEquiv A).symm (σ.symm x, ext))
        else (ψ σ).ofLp ((splitEquiv A).symm (x, ext)))
    (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) :
    quadPot hn J F ψ c π - quadPot hn J F ψ' c π =
      ∑ z : Fin n → Bool,
        (‖activeSlice A active (quadMix hn J F ψ c π) z‖ ^ 2 -
          ‖quadMixSwappedSlice hn J F A active ψ c π z‖ ^ 2) := by
  unfold quadPot
  rw [norm_sq_eq_active_add_inactive A active, norm_sq_eq_active_add_inactive A active]
  have hin_all (σ : Equiv.Perm (Fin n → Bool)) (x : Fin n → Bool) :
      inactiveSlice A active (ψ' σ) x = inactiveSlice A active (ψ σ) x := by
    ext ext
    simp only [inactiveSlice, activeSlice]
    split_ifs with h
    · rfl
    · rw [hstep, ite_eq_right h]
  have hin_sum :
      (∑ x : Fin n → Bool, ‖inactiveSlice A active (quadMix hn J F ψ' c π) x‖ ^ 2) =
      (∑ x : Fin n → Bool, ‖inactiveSlice A active (quadMix hn J F ψ c π) x‖ ^ 2) :=
    Finset.sum_congr rfl fun _ _ => by simp only [inactiveSlice, activeSlice_quadMix, hin_all]
  have hact_swap (f : Bucket n → Bool × Slot n) (z : Fin n → Bool) :
      activeSlice A active (ψ' (π * bucketSwap hn Jᶜ c f)) (π z) =
        activeSlice A active (ψ (π * bucketSwap hn Jᶜ c f)) (bucketSwap hn Jᶜ c f z) := by
    ext ext
    simp only [activeSlice]
    split_ifs with hact
    · rw [hstep, ite_eq_left hact, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
        Equiv.symm_apply_apply, bucketSwap_symm]
    · rfl
  have hre2 :
      ∑ y : Fin n → Bool, ‖activeSlice A active (quadMix hn J F ψ' c π) y‖ ^ 2 =
      ∑ z : Fin n → Bool, ‖quadMixSwappedSlice hn J F A active ψ c π z‖ ^ 2 :=
    (Fintype.sum_equiv π (fun z => ‖quadMixSwappedSlice hn J F A active ψ c π z‖ ^ 2) _ fun z => by
      simp only [quadMixSwappedSlice, activeSlice_quadMix, yesSwap, noSwap, hact_swap]).symm
  sum_ring [hin_sum, hre2]

/-- Unified bucket-swap perturbation formula on the `halfBit = false` (YES-side) and
`halfBit = true, a ≠ c v` (NO-side) regions for `quadPot_forward_step_pointwise_le`. -/
private theorem sum_bucketSwap_filter_perturbation {n : ℕ} {E : Type*} [AddCommGroup E]
    (hn : 6 ≤ n) (J : Finset (Bucket n)) (c : BucketMap n) (b₀ : Bool)
    (S : Finset (BucketMap n)) (g : BucketMap n → (Fin n → Bool) → E)
    {v : Bucket n} (hv : v ∈ Jᶜ) {a : Slot n} (hne : b₀ ≠ true ∨ a ≠ c v) :
    ∑ x ∈ S, g x (bucketSwap hn Jᶜ c (fun u => (b₀, x u)) (bucketElem hn b₀ a v)) =
      (∑ x ∈ S, g x (bucketElem hn b₀ a v)) +
        ∑ x ∈ S.filter (fun x => x v = a),
          (g x (bucketElem hn true (c v) v) - g x (bucketElem hn b₀ a v)) := by
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [bucketSwap_apply_ne_piv hn c (fun u => (b₀, x u)) hv hne]
  simp only [true_and]
  by_cases xva : x v = a <;> simp [xva, Ne.symm]

/-- Pointwise four-region potential drop bound for a fixed `(c, π)`. -/
private theorem quadPot_forward_step_pointwise_le {n W : ℕ} (hn : 6 ≤ n)
    (J : Finset (Bucket n)) (F : Finset (BucketMap n)) (hFne : F.Nonempty)
    (hF_low : ∀ v ∉ J, ∀ a : Slot n,
      2 ^ (n / 2 - 1) * (F.filter fun h => h v = a).card ≤ 2 * F.card)
    (ψ ψ' : Equiv.Perm (Fin n → Bool) → Qubits W) (hψ_unit : ∀ σ, ‖ψ σ‖ = 1)
    (A : Fin n ↪ Fin W) (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop)
    [DecidablePred active]
    (hstep : ∀ σ x ext,
      (ψ' σ).ofLp ((splitEquiv A).symm (x, ext)) =
        if active ext then (ψ σ).ofLp ((splitEquiv A).symm (σ.symm x, ext))
        else (ψ σ).ofLp ((splitEquiv A).symm (x, ext)))
    (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) :
    quadPot hn J F ψ c π - quadPot hn J F ψ' c π ≤
      (∑ v ∈ Jᶜ, ‖activeSlice A active (quadMix hn J F ψ c π)
        (bucketElem hn true (c v) v)‖ ^ 2) + 16 / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
  let L : ℝ := (2 : ℝ) ^ (n / 2 - 1)
  have hL_pos : 0 < L := by positivity
  let α (σ : Equiv.Perm (Fin n → Bool)) (z : Fin n → Bool) := activeSlice A active (ψ σ) z
  have hα_sum_le (σ : Equiv.Perm (Fin n → Bool)) : ∑ z : Fin n → Bool, ‖α σ z‖ ^ 2 ≤ 1 :=
    (sum_activeSlice_norm_sq_le A active (ψ σ)).trans_eq (by rw [hψ_unit σ, one_pow])
  let V (z : Fin n → Bool) := activeSlice A active (quadMix hn J F ψ c π) z
  let V' (z : Fin n → Bool) := quadMixSwappedSlice hn J F A active ψ c π z
  have hV_sum_le4 : ∑ z : Fin n → Bool, ‖V z‖ ^ 2 ≤ 4 := by
    refine (sum_activeSlice_norm_sq_le A active (quadMix hn J F ψ c π)).trans ?_
    have hu := norm_sq_avg_le_one hFne (fun h => ψ (π * yesSwap hn J c h)) (fun _ _ => hψ_unit _)
    have hw := norm_sq_avg_le_one (s := (univ : Finset (BucketMap n))) univ_nonempty
      (fun b => ψ (π * noSwap hn J c b)) (fun _ _ => hψ_unit _)
    simp only [avgVec, card_univ] at hu hw
    exact (norm_add_sq_le_two _ _).trans (by linarith)
  rw [quadPot_forward_step_diff_eq hn J F ψ ψ' A active hstep c π,
    sum_four_regions hn J c (fun z => ‖V z‖ ^ 2 - ‖V' z‖ ^ 2)]
  have hR1 : ∑ v ∈ J,
      ((∑ a : Slot n, (‖V (bucketElem hn false a v)‖ ^ 2 - ‖V' (bucketElem hn false a v)‖ ^ 2)) +
        (∑ a : Slot n, (‖V (bucketElem hn true a v)‖ ^ 2 - ‖V' (bucketElem hn true a v)‖ ^ 2))) =
      0 :=
    Finset.sum_eq_zero fun v hv => by
      have hv' : v ∉ Jᶜ := by simp [hv]
      simp [V', V, quadMixSwappedSlice, activeSlice_quadMix, yesSwap, noSwap,
        bucketSwap_apply_not_mem hn _ _ hv']
  have hR2 : ∑ v ∈ Jᶜ, (‖V (bucketElem hn true (c v) v)‖ ^ 2 -
      ‖V' (bucketElem hn true (c v) v)‖ ^ 2) ≤ ∑ v ∈ Jᶜ, ‖V (bucketElem hn true (c v) v)‖ ^ 2 :=
    Finset.sum_le_sum fun v _ => by linarith [sq_nonneg ‖V' (bucketElem hn true (c v) v)‖]
  have hR3 : ∑ v ∈ Jᶜ, ∑ a : Slot n,
      (‖V (bucketElem hn false a v)‖ ^ 2 - ‖V' (bucketElem hn false a v)‖ ^ 2) ≤
        8 / Real.sqrt L := by
    refine region_perturbation_drop_le hn J c false (fun _ => univ) F F.card
      (Nat.cast_pos.mpr hFne.card_pos) le_rfl
      (fun v hv a _ => by
        rw [le_div_iff₀ hL_pos, mul_comm]
        dsimp only [L]
        exact_mod_cast hF_low v (by simpa using hv) a)
      V V' (fun h z => α (π * yesSwap hn J c h) z) (fun h _ => hα_sum_le _)
      (fun _ _ _ _ _ => Or.inl (by decide)) hV_sum_le4 fun v hv a _ => ?_
    have hno (b : BucketMap n) :
        noSwap hn J c b (bucketElem hn false a v) = bucketElem hn false a v := by
      rw [noSwap, bucketSwap_apply_ne_piv hn c (fun u => (true, b u)) hv
        (Or.inl Bool.false_ne_true)]
      simp
    simp only [V', V, quadMixSwappedSlice, activeSlice_quadMix, hno]
    rw [show ∑ h ∈ F, activeSlice A active (ψ (π * yesSwap hn J c h))
        (yesSwap hn J c h (bucketElem hn false a v)) = _ from
      sum_bucketSwap_filter_perturbation hn J c false F
        (fun h z => α (π * yesSwap hn J c h) z) hv (a := a) (Or.inl Bool.false_ne_true),
      smul_add]
    abel
  have hR4 : ∑ v ∈ Jᶜ, ∑ a ∈ univ.filter (· ≠ c v),
      (‖V (bucketElem hn true a v)‖ ^ 2 - ‖V' (bucketElem hn true a v)‖ ^ 2) ≤ 8 / Real.sqrt L := by
    refine region_perturbation_drop_le hn J c true (fun v => univ.filter (· ≠ c v))
      univ (Fintype.card (BucketMap n)) (Nat.cast_pos.mpr Fintype.card_pos) (by simp)
      (fun v _ a _ => by
        rw [le_div_iff₀ hL_pos, mul_comm]
        have := card_filter_bucketMap_eval v a
        cast_linarith)
      V V' (fun b z => α (π * noSwap hn J c b) z) (fun b _ => hα_sum_le _)
      (fun b _ v _ hb => Or.inr (mem_filter.mp hb).2.symm) hV_sum_le4 fun v hv a ha => ?_
    have hne : a ≠ c v := (mem_filter.mp ha).2
    have hyes (h : BucketMap n) :
        yesSwap hn J c h (bucketElem hn true a v) = bucketElem hn true a v := by
      rw [yesSwap, bucketSwap_apply_ne_piv hn c (fun u => (false, h u)) hv (Or.inr hne)]
      simp
    simp only [V', V, quadMixSwappedSlice, activeSlice_quadMix, hyes]
    rw [show ∑ b : BucketMap n, activeSlice A active (ψ (π * noSwap hn J c b))
        (noSwap hn J c b (bucketElem hn true a v)) = _ from
      sum_bucketSwap_filter_perturbation hn J c true univ
        (fun b z => α (π * noSwap hn J c b) z) hv (Or.inr hne),
      smul_add]
    abel
  linarith [show 8 / Real.sqrt L + 8 / Real.sqrt L = 16 / Real.sqrt L by ring]

/-- Average active-slice mass on the pivot slots `{bucketElem true (c v) v | v ∈ Jᶜ}` is at most
`4 / 2 ^ (n / 2 - 1)`. -/
private theorem avgPivot_pivot_mass_le {n W : ℕ} (hn : 6 ≤ n)
    (J : Finset (Bucket n)) (g : BucketMap n) (F : Finset (BucketMap n)) (hFne : F.Nonempty)
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) (hψ_unit : ∀ σ, ‖ψ σ‖ = 1)
    (A : Fin n ↪ Fin W) (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop)
    [DecidablePred active] :
    avgPivot hn J g (fun c π =>
      ∑ v ∈ Jᶜ, ‖activeSlice A active (quadMix hn J F ψ c π)
        (bucketElem hn true (c v) v)‖ ^ 2) ≤ 4 / (2 : ℝ) ^ (n / 2 - 1) := by
  let L : ℝ := (2 : ℝ) ^ (n / 2 - 1)
  have hL_pos : 0 < L := by positivity
  let α (σ : Equiv.Perm (Fin n → Bool)) (z : Fin n → Bool) := activeSlice A active (ψ σ) z
  have hα_sum_le (σ : Equiv.Perm (Fin n → Bool)) : ∑ z : Fin n → Bool, ‖α σ z‖ ^ 2 ≤ 1 :=
    (sum_activeSlice_norm_sq_le A active (ψ σ)).trans_eq (by rw [hψ_unit σ, one_pow])
  have hV_piv_le (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) (v : Bucket n) :
      ‖activeSlice A active (quadMix hn J F ψ c π) (bucketElem hn true (c v) v)‖ ^ 2 ≤
        2 * (F.card : ℝ)⁻¹ * ∑ h ∈ F,
            ‖α (π * yesSwap hn J c h) (bucketElem hn true (c v) v)‖ ^ 2 +
          2 * (Fintype.card (BucketMap n) : ℝ)⁻¹ * ∑ b : BucketMap n,
            ‖α (π * noSwap hn J c b) (bucketElem hn true (c v) v)‖ ^ 2 := by
    simp only [activeSlice_quadMix, α]
    have hcs_h := norm_sq_avg_le hFne
      (fun h => α (π * yesSwap hn J c h) (bucketElem hn true (c v) v))
    have hcs_b := norm_sq_avg_le (s := (univ : Finset (BucketMap n))) univ_nonempty
      (fun b => α (π * noSwap hn J c b) (bucketElem hn true (c v) v))
    simp only [avgVec, card_univ] at hcs_h hcs_b
    linarith [norm_add_sq_le_two
      (((F.card : ℝ)⁻¹ : ℂ) • ∑ h ∈ F, α (π * yesSwap hn J c h) (bucketElem hn true (c v) v))
      (((Fintype.card (BucketMap n) : ℝ)⁻¹ : ℂ) •
        ∑ b : BucketMap n, α (π * noSwap hn J c b) (bucketElem hn true (c v) v))]
  have havg_f (f : Bucket n → Bool × Slot n) :
      avgPivot hn J g (fun c π =>
        ∑ v ∈ Jᶜ, ‖α (π * bucketSwap hn Jᶜ c f) (bucketElem hn true (c v) v)‖ ^ 2) ≤ 1 / L := by
    let Sf := specPermFinset hn (modSpec J g f)
    have hSf_pos : (0 : ℝ) < Sf.card :=
      Nat.cast_pos.mpr (specPermFinset_nonempty hn (modSpec J g f)).card_pos
    have hper_σ (σ : Equiv.Perm (Fin n → Bool)) :
        (Fintype.card (BucketMap n) : ℝ)⁻¹ *
          ∑ c : BucketMap n, ∑ v ∈ Jᶜ, ‖α σ (bucketElem hn true (c v) v)‖ ^ 2 ≤ 1 / L := by
      rw [Finset.sum_comm, Finset.mul_sum]
      simp_rw [fun v => sum_bucketMap_eval v (fun a => ‖α σ (bucketElem hn true a v)‖ ^ 2),
        ← Finset.mul_sum, one_div]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hL_pos.le)
        (sum_bucket_sub_le hn true Jᶜ (fun _ => univ) (fun z => ‖α σ z‖ ^ 2)
          (fun _ => sq_nonneg _) (hα_sum_le σ))
    have hrew (c : BucketMap n) :
        ((specPermFinset hn (pivSpec J g c)).card : ℝ)⁻¹ *
          ∑ π ∈ specPermFinset hn (pivSpec J g c),
            ∑ v ∈ Jᶜ, ‖α (π * bucketSwap hn Jᶜ c f) (bucketElem hn true (c v) v)‖ ^ 2 =
        (Sf.card : ℝ)⁻¹ * ∑ σ ∈ Sf, ∑ v ∈ Jᶜ, ‖α σ (bucketElem hn true (c v) v)‖ ^ 2 :=
      pivSpec_avg_bucketSwap hn J g c f
        (fun σ => ∑ v ∈ Jᶜ, ‖α σ (bucketElem hn true (c v) v)‖ ^ 2)
    simp only [avgPivot, hrew]
    rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hper_σ σ)
      (inv_nonneg.mpr hSf_pos.le)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hSf_pos.ne']
  have hsum_bound {γ : Type} (s : Finset γ) (hs : s.Nonempty)
      (f : γ → Bucket n → Bool × Slot n) :
      2 * (s.card : ℝ)⁻¹ * avgPivot hn J g (fun c π =>
          ∑ x ∈ s, ∑ v ∈ Jᶜ,
            ‖α (π * bucketSwap hn Jᶜ c (f x)) (bucketElem hn true (c v) v)‖ ^ 2) ≤ 2 / L := by
    have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    rw [avgPivot_sum]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => havg_f (f x))
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc, inv_mul_cancel_left₀ hs_pos.ne']
    ring
  have hsplit_le :
      avgPivot hn J g (fun c π =>
          ∑ v ∈ Jᶜ, ‖activeSlice A active (quadMix hn J F ψ c π)
            (bucketElem hn true (c v) v)‖ ^ 2) ≤
        2 * (F.card : ℝ)⁻¹ * avgPivot hn J g (fun c π =>
            ∑ h ∈ F, ∑ v ∈ Jᶜ, ‖α (π * yesSwap hn J c h) (bucketElem hn true (c v) v)‖ ^ 2) +
          2 * (Fintype.card (BucketMap n) : ℝ)⁻¹ * avgPivot hn J g (fun c π =>
            ∑ b : BucketMap n, ∑ v ∈ Jᶜ,
              ‖α (π * noSwap hn J c b) (bucketElem hn true (c v) v)‖ ^ 2) := by
    rw [← avgPivot_mul, ← avgPivot_mul, ← avgPivot_add]
    refine avgPivot_mono hn J g fun c π => (Finset.sum_le_sum fun v _ => hV_piv_le c π v).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm (s := Jᶜ) (t := F), Finset.sum_comm (s := Jᶜ) (t := univ)]
  have hY := hsum_bound F hFne (fun h v => (false, h v))
  have hN := hsum_bound (univ : Finset (BucketMap n)) univ_nonempty (fun b v => (true, b v))
  simp only [card_univ] at hN
  simp only [yesSwap, noSwap] at hsplit_le
  exact hsplit_le.trans ((add_le_add hY hN).trans_eq (by ring))

/-- **One-step forward-query potential drop bound**: any uncontrolled or controlled forward
arity-`n` permutation query decreases `avgQuadPot` by at most `18 / √(2 ^ (n / 2 - 1))`. -/
theorem forward_step_potential_drop_le {n W : ℕ} (hn : 6 ≤ n)
    (J : Finset (Bucket n)) (g : BucketMap n) (F : Finset (BucketMap n))
    (hFne : F.Nonempty)
    (hF_low : ∀ v ∉ J, ∀ a : Slot n,
      2 ^ (n / 2 - 1) * (F.filter fun h => h v = a).card ≤ 2 * F.card)
    (ψ ψ' : Equiv.Perm (Fin n → Bool) → Qubits W)
    (hψ_unit : ∀ σ, ‖ψ σ‖ = 1)
    (A : Fin n ↪ Fin W) (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop)
    [DecidablePred active]
    (hstep : ∀ σ x ext,
      (ψ' σ).ofLp ((splitEquiv A).symm (x, ext)) =
        if active ext then (ψ σ).ofLp ((splitEquiv A).symm (σ.symm x, ext))
        else (ψ σ).ofLp ((splitEquiv A).symm (x, ext))) :
    avgQuadPot hn J g F ψ - avgQuadPot hn J g F ψ' ≤ 18 / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
  let L : ℝ := (2 : ℝ) ^ (n / 2 - 1)
  have hL_ge4 : (4 : ℝ) ≤ L :=
    le_trans (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ))
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h4L_le : 4 / L ≤ 2 / Real.sqrt L := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (Real.sqrt L - 2), Real.mul_self_sqrt (by positivity : 0 ≤ L)]
  calc avgQuadPot hn J g F ψ - avgQuadPot hn J g F ψ'
      = avgPivot hn J g (fun c π => quadPot hn J F ψ c π - quadPot hn J F ψ' c π) := by
        simp only [avgQuadPot, avgPivot_sub]
    _ ≤ avgPivot hn J g (fun c π =>
          ∑ v ∈ Jᶜ, ‖activeSlice A active (quadMix hn J F ψ c π)
            (bucketElem hn true (c v) v)‖ ^ 2) + 16 / Real.sqrt L := by
        rw [← avgPivot_const hn J g (16 / Real.sqrt L), ← avgPivot_add]
        exact avgPivot_mono hn J g (quadPot_forward_step_pointwise_le hn J F hFne hF_low ψ ψ'
          hψ_unit A active hstep)
    _ ≤ 18 / Real.sqrt L := by
        linarith [avgPivot_pivot_mass_le hn J g F hFne ψ hψ_unit A active,
          show 2 / Real.sqrt L + 16 / Real.sqrt L = 18 / Real.sqrt L by ring]

end Cslib.Quantum
