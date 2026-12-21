/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2

import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Finset.OffDiag
import CslibFrontier.Foundations.Data.Finset.SymmOffDiag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rademacher hypercube moments, `D_d`-type root sums, and permutation-sign shell averaging

This module provides combinatorics and hypercube-averaging identities on
`EuclideanSpace ℝ (Fin d)` used to establish spherical `t`-design identities
(cf. [DelsarteGoethalsSeidel1977], [Venkov2001] for background)
for classical root systems and shells:

* **Sign-flip and `D_d`-type root geometry:** sign-flip maps
  (`Cslib.ForMathlib.SphericalDesign.flipSignVec`), `D_d`-type vectors
  (`Cslib.ForMathlib.SphericalDesign.dTypeVec`), and the finite root set
  `Cslib.ForMathlib.SphericalDesign.dTypeRoots` of cardinality `4 * Nat.choose d 2` (`c ≠ 0`).
* **Group-invariant shell averaging:** reduction of degree-`2`, `4`, and `6` moments
  `∑ v ∈ S, inner ℝ u v ^ m` on finite sets `S ⊆ EuclideanSpace ℝ (Fin d)` invariant under
  coordinate permutations `LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π` and full or even-parity
  sign flips `flipSignVec` (backed by Rademacher hypercube moment identities using
  `Cslib.BitString.signVal`).

## Main definitions

* `Cslib.ForMathlib.SphericalDesign.flipSignVec`: sign-flip map on `EuclideanSpace ℝ (Fin d)` by
  `Cslib.BitString.signVal`.
* `Cslib.ForMathlib.SphericalDesign.dTypeVec`: `D_d`-type vector with `s₁` at `i` and `s₂` at `j`.
* `Cslib.ForMathlib.SphericalDesign.dTypeRoots`: finite `D_d`-type root set `{±c e_i ± c e_j}`.

## Main results

* `Cslib.ForMathlib.SphericalDesign.dTypeRoots_card`: `dTypeRoots d c` has `4 * Nat.choose d 2`
  elements for `c ≠ 0`.
* `Cslib.ForMathlib.SphericalDesign.mem_dTypeRoots_one_of_int_sq_eq_two`: integral vectors of norm
  `√2` belong to `dTypeRoots d 1`.
* `Cslib.ForMathlib.SphericalDesign.sum_eq_zero_of_antipodal`: odd moments vanish on antipodal sets.
* `Cslib.ForMathlib.SphericalDesign.sum_inner_sq_of_symm`: degree-`2` shell moment reduction.
* `Cslib.ForMathlib.SphericalDesign.sum_inner_four_of_fullSign_perm`,
  `Cslib.ForMathlib.SphericalDesign.sum_inner_four_of_evenSign_perm`: degree-`4` shell moment
  reductions.
* `Cslib.ForMathlib.SphericalDesign.sum_inner_six_hp3`,
  `Cslib.ForMathlib.SphericalDesign.sum_inner_six_of_evenSign_perm`: degree-`6` shell moment
  reductions.

## References

* P. Delsarte, J. M. Goethals, and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977), no. 3, 363–388 ([DelsarteGoethalsSeidel1977]; bibliographic metadata only, specific
  internal theorem/page locators not inspected locally).
* B. Venkov, *Réseaux et designs sphériques*, in *Réseaux euclidiens, designs sphériques et
  formes modulaires*, Monogr. L'Enseign. Math. 37, Geneva, 2001, pp. 10–86 ([Venkov2001];
  bibliographic metadata only, specific internal theorem/page locators not inspected locally).
-/

public section

namespace Cslib.ForMathlib.SphericalDesign

open scoped BigOperators
open Cslib.BitString Cslib.ForMathlib.Finset

section RademacherAndRoots

private theorem signVal_ne_zero (b : Bool) : signVal b ≠ 0 := by
  cases b <;> norm_num

private theorem signVal_inj : Function.Injective signVal := by
  intro a b h
  cases a <;> cases b <;>
    simp only [signVal_false, signVal_true] at h <;> first | rfl | norm_num at h

/-- Sign-flip map on `EuclideanSpace ℝ (Fin d)` scaling coordinate `i` by
`Cslib.BitString.signVal (σ i)`. -/
noncomputable def flipSignVec {d : ℕ} (σ : Fin d → Bool)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => signVal (σ i) * v i)

/-- Coordinate evaluation of `flipSignVec`. -/
@[simp] theorem flipSignVec_apply {d : ℕ} (σ : Fin d → Bool)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    flipSignVec σ v i = signVal (σ i) * v i := by
  simp [flipSignVec]

/-- Flipping signs twice with the same bit pattern is the identity. -/
theorem flipSignVec_involutive {d : ℕ} (σ : Fin d → Bool) (v : EuclideanSpace ℝ (Fin d)) :
    flipSignVec σ (flipSignVec σ v) = v := by
  ext i
  simp only [flipSignVec_apply, ← mul_assoc, signVal_mul_self, one_mul]

/-- Sign-flip maps preserve Euclidean norm. -/
theorem norm_flipSignVec {d : ℕ} (σ : Fin d → Bool) (v : EuclideanSpace ℝ (Fin d)) :
    ‖flipSignVec σ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [flipSignVec_apply, mul_pow]
  rw [sq (signVal _), signVal_mul_self, one_mul]

end RademacherAndRoots

section DTypeRoots

/-- Canonical `D_d`-type vector with `s₁` at `i`, `s₂` at `j`, and `0` elsewhere
(when `i = j`, coordinate `i` equals `s₁ + s₂`). -/
@[expose] noncomputable def dTypeVec {d : ℕ} (i j : Fin d) (s₁ s₂ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k => (if k = i then s₁ else 0) + (if k = j then s₂ else 0))

/-- Finite `D_d`-type root set `{±c e_i ± c e_j : 0 ≤ i < j < d}` (with cardinality
`4 * Nat.choose d 2` when `c ≠ 0`). -/
noncomputable def dTypeRoots (d : ℕ) (c : ℝ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  open Classical in
  ((Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2) ×ˢ
    (Finset.univ ×ˢ Finset.univ)).image
    fun ⟨⟨i, j⟩, ⟨b₁, b₂⟩⟩ =>
      dTypeVec i j (signVal b₁ * c) (signVal b₂ * c)

/-- Inner product with a `D_d`-type vector `dTypeVec i j s₁ s₂`. -/
theorem inner_dTypeVec {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i j : Fin d) (s₁ s₂ : ℝ) :
    inner ℝ u (dTypeVec i j s₁ s₂) = s₁ * u i + s₂ * u j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dTypeVec]
  simp_rw [add_mul, Finset.sum_add_distrib]
  have hterm : ∀ (idx : Fin d) (s : ℝ),
      (∑ k : Fin d, (if k = idx then s else 0) * u k) = s * u idx := fun idx s => by
    rw [Finset.sum_eq_single idx]
    · simp only [↓reduceIte]
    · intro k _ hk; simp only [hk, ↓reduceIte, zero_mul]
    · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
  rw [hterm i s₁, hterm j s₂]

/-- Norm of a `D_d`-type root vector with distinct coordinates `i ≠ j`. -/
theorem norm_dTypeVec {d : ℕ} {i j : Fin d} (hij : i ≠ j) {c : ℝ} (b₁ b₂ : Bool) :
    ‖dTypeVec i j (signVal b₁ * c) (signVal b₂ * c)‖ = Real.sqrt 2 * |c| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg c)),
    EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]
  simp only [dTypeVec]
  have hterm : ∀ k : Fin d,
      ((if k = i then signVal b₁ * c else 0) +
        (if k = j then signVal b₂ * c else 0)) ^ 2 =
      (if k = i then c ^ 2 else 0) + (if k = j then c ^ 2 else 0) := fun k => by
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, hij, add_zero, mul_pow]
      rw [sq, signVal_mul_self, one_mul]
    · by_cases hkj : k = j
      · subst hkj
        simp only [hki, ↓reduceIte, zero_add, mul_pow]
        rw [sq, signVal_mul_self, one_mul]
      · simp only [hki, hkj, ↓reduceIte, add_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Membership characterization for `dTypeRoots d c`. -/
theorem mem_dTypeRoots_iff {d : ℕ} {c : ℝ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ dTypeRoots d c ↔
      ∃ i j : Fin d, i < j ∧ ∃ b₁ b₂ : Bool,
        v = dTypeVec i j (signVal b₁ * c) (signVal b₂ * c) := by
  classical
  simp only [dTypeRoots, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
    and_true, true_and, Prod.exists]
  constructor
  · rintro ⟨i, j, b₁, b₂, hij, rfl⟩
    exact ⟨i, j, hij, b₁, b₂, rfl⟩
  · rintro ⟨i, j, hij, b₁, b₂, rfl⟩
    exact ⟨i, j, b₁, b₂, hij, rfl⟩

private theorem pair_eq_pair_of_lt {α : Type*} [LinearOrder α] {a₁ b₁ a₂ b₂ : α}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (heq : ({a₁, b₁} : Finset α) = {a₂, b₂}) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha₁ : a₁ ∈ ({a₂, b₂} : Finset α) := heq ▸ Finset.mem_insert_self _ _
  have ha₂ : a₂ ∈ ({a₁, b₁} : Finset α) := heq.symm ▸ Finset.mem_insert_self _ _
  have hb₁ : b₁ ∈ ({a₂, b₂} : Finset α) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hb₂ : b₂ ∈ ({a₁, b₁} : Finset α) :=
    heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂ hb₁ hb₂
  rcases ha₁ with rfl | rfl <;> rcases ha₂ with h | h <;> rcases hb₁ with h' | h' <;>
    rcases hb₂ with h'' | h'' <;> exact ⟨by order, by order⟩

private theorem dTypeRoots_injOn (d : ℕ) {c : ℝ} (hc : c ≠ 0) :
    Set.InjOn
      (fun ⟨⟨i, j⟩, ⟨b₁, b₂⟩⟩ =>
        dTypeVec i j (signVal b₁ * c) (signVal b₂ * c))
      (((Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2) ×ˢ
        ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool)) :
          Finset ((Fin d × Fin d) × (Bool × Bool))) :
        Set ((Fin d × Fin d) × (Bool × Bool))) := by
  rintro ⟨⟨i₁, j₁⟩, ⟨a₁, b₁⟩⟩ h₁ ⟨⟨i₂, j₂⟩, ⟨a₂, b₂⟩⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and, and_true] at h₁ h₂
  have hcoord : ∀ k, (dTypeVec i₁ j₁ (signVal a₁ * c) (signVal b₁ * c)) k =
      (dTypeVec i₂ j₂ (signVal a₂ * c) (signVal b₂ * c)) k :=
    fun k => congrArg (fun v : EuclideanSpace ℝ (Fin d) => v k) heq
  have hne₀ : ∀ b : Bool, signVal b * c ≠ 0 := fun b => mul_ne_zero (signVal_ne_zero b) hc
  have hsupp : ∀ i j a b (hij : i < j) (k : Fin d),
      (dTypeVec i j (signVal a * c) (signVal b * c)) k ≠ 0 ↔ k = i ∨ k = j := by
    intro i j a b hij k
    simp only [dTypeVec]
    constructor
    · intro hne
      by_contra h
      push Not at h
      simp only [h.1, h.2, ↓reduceIte, add_zero, ne_eq, not_true_eq_false] at hne
    · rintro (rfl | rfl)
      · simp only [↓reduceIte, hij.ne, add_zero, ne_eq, hne₀, not_false_eq_true]
      · simp only [hij.ne', ↓reduceIte, zero_add, ne_eq, hne₀, not_false_eq_true]
  have hset : ({i₁, j₁} : Finset (Fin d)) = {i₂, j₂} := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [← hsupp i₁ j₁ a₁ b₁ h₁ k, hcoord k, hsupp i₂ j₂ a₂ b₂ h₂ k]
  obtain ⟨hi, hj⟩ := pair_eq_pair_of_lt h₁ h₂ hset
  subst hi hj
  have ha : a₁ = a₂ := signVal_inj <| by
    simpa only [dTypeVec, ↓reduceIte, h₁.ne, add_zero, mul_eq_mul_right_iff, hc, or_false] using
      hcoord i₁
  have hb : b₁ = b₂ := signVal_inj <| by
    simpa only [dTypeVec, h₁.ne', ↓reduceIte, zero_add, mul_eq_mul_right_iff, hc, or_false] using
      hcoord j₁
  subst ha hb
  rfl

/-- Cardinality of `dTypeRoots d c` for `c ≠ 0`. -/
theorem dTypeRoots_card {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (dTypeRoots d c).card = 4 * Nat.choose d 2 := by
  classical
  rw [dTypeRoots, Finset.card_image_of_injOn (dTypeRoots_injOn d hc), Finset.card_product,
    Finset.card_product, Fin.card_lt_pairs_eq_choose_two, Finset.card_univ, Fintype.card_bool]
  ring

/-- Expand a sum over `dTypeRoots d c` (`c ≠ 0`) into ordered coordinate pairs `i < j`. -/
theorem sum_dTypeRoots {d : ℕ} {c : ℝ} (hc : c ≠ 0) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∑ v ∈ dTypeRoots d c, f v) =
      ∑ i : Fin d, ∑ j : Fin d, if i < j then
        f (dTypeVec i j (-c) (-c)) + f (dTypeVec i j (-c) c) +
          f (dTypeVec i j c (-c)) + f (dTypeVec i j c c)
      else 0 := by
  classical
  rw [dTypeRoots, Finset.sum_image (fun x hx y hy h => dTypeRoots_injOn d hc hx hy h),
    Finset.sum_product, Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Finset.sum_product, Fintype.sum_bool, signVal_true, signVal_false,
    neg_one_mul, one_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- Every integral vector of norm `√2` belongs to `dTypeRoots d 1`. -/
theorem mem_dTypeRoots_one_of_int_sq_eq_two {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hz : ∀ k : Fin d, ∃ z : ℤ, v k = z) (hn : ‖v‖ = Real.sqrt 2) :
    v ∈ dTypeRoots d 1 := by
  choose z hz using hz
  have hsq : ∑ k : Fin d, z k ^ 2 = 2 := by
    have h2 : (∑ k : Fin d, ((z k : ℝ)) ^ 2) = (2 : ℝ) := by
      have hn2 : ‖v‖ ^ 2 = 2 := by rw [hn, Real.sq_sqrt zero_le_two]
      rw [← hn2, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ => by rw [hz k]
    exact_mod_cast h2
  have hzk : ∀ k : Fin d, z k = -1 ∨ z k = 0 ∨ z k = 1 := fun k => by
    have hle : z k ^ 2 ≤ 2 := hsq ▸ Finset.single_le_sum (fun m _ => sq_nonneg (z m))
      (Finset.mem_univ k)
    have : |z k| ≤ 1 := by nlinarith [sq_abs (z k)]
    rcases abs_le.1 this with ⟨_, _⟩
    omega
  have hcnt : (Finset.univ.filter fun k : Fin d => z k ≠ 0).card = 2 := by
    rw [Finset.card_filter]
    have heach : ∀ k : Fin d, (if z k ≠ 0 then (1 : ℕ) else 0) = (z k ^ 2).toNat := fun k => by
      rcases hzk k with h | h | h <;> simp [h]
    have hsum : (∑ k : Fin d, (z k ^ 2).toNat : ℤ) = ∑ k : Fin d, z k ^ 2 :=
      Finset.sum_congr rfl fun k _ => Int.toNat_of_nonneg (sq_nonneg _)
    have hnat : ∑ k : Fin d, (z k ^ 2).toNat = 2 := by exact_mod_cast hsum.trans hsq
    simpa only [heach] using hnat
  rcases Finset.card_eq_two.1 hcnt with ⟨a, b, hab, hpair⟩
  have hmem : ∀ i j : Fin d, i < j → (Finset.univ.filter fun k : Fin d => z k ≠ 0) = {i, j} →
      v ∈ dTypeRoots d 1 := by
    intro i j hij hfilt
    have hne0 : ∀ k, z k ≠ 0 ↔ k = i ∨ k = j := fun k => by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] using Finset.ext_iff.1 hfilt k
    have hpm : ∀ idx : Fin d, idx = i ∨ idx = j → z idx = -1 ∨ z idx = 1 := fun idx hidx => by
      rcases hzk idx with h | h | h
      · exact Or.inl h
      · exact absurd ((hne0 idx).2 hidx) (by simp [h])
      · exact Or.inr h
    rw [mem_dTypeRoots_iff]
    refine ⟨i, j, hij, decide (z i = -1), decide (z j = -1), ?_⟩
    ext k; rw [hz k]
    by_cases hki : k = i
    · subst hki; simp only [dTypeVec, mul_one, ↓reduceIte, hij.ne, add_zero]
      rcases hpm k (Or.inl rfl) with h | h <;> simp [h]
    · by_cases hkj : k = j
      · subst hkj; simp only [dTypeVec, mul_one, hij.ne', ↓reduceIte, zero_add]
        rcases hpm k (Or.inr rfl) with h | h <;> simp [h]
      · have hk0 : z k = 0 := by by_contra h; exact (hne0 k).1 h |>.elim hki hkj
        simp only [dTypeVec, mul_one, hki, hkj, ↓reduceIte, add_zero, hk0, Int.cast_zero]
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact hmem a b hlt hpair
  · exact hmem b a hlt (hpair.trans (Finset.pair_comm a b))

end DTypeRoots

section ShellSymmetry

private theorem sum_eq_of_perm {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S,
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ S)
    (π : Equiv.Perm (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∑ v ∈ S, g (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v)) = ∑ v ∈ S, g v :=
  Finset.sum_bij (fun v _ => LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v)
    (fun v hv => hperm π v hv)
    (fun _ _ _ _ h => (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π).injective h)
    (fun v hv =>
      ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π.symm v, hperm π.symm v hv, by
        rw [← LinearIsometryEquiv.piLpCongrLeft_symm]
        exact LinearIsometryEquiv.apply_symm_apply _ v⟩)
    (fun _ _ => rfl)

private theorem sum_flipSignVec_eq {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {σ : Fin d → Bool} (hσ : ∀ v ∈ S, flipSignVec σ v ∈ S)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∑ v ∈ S, g (flipSignVec σ v)) = ∑ v ∈ S, g v :=
  Finset.sum_bij (fun v _ => flipSignVec σ v) (fun v hv => hσ v hv)
    (fun _ _ _ _ h => by
      simpa only [flipSignVec_involutive] using congrArg (flipSignVec σ) h)
    (fun v hv => ⟨flipSignVec σ v, hσ v hv, flipSignVec_involutive σ v⟩)
    (fun _ _ => rfl)

/-- Odd-degree inner-product moments vanish on antipodal finite sets. -/
theorem sum_eq_zero_of_antipodal {d m : ℕ} (hm : Odd m) {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hanti : ∀ v ∈ S, -v ∈ S) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ u v ^ m) = 0 := by
  have heq : (∑ v ∈ S, inner ℝ u (-v) ^ m) = ∑ v ∈ S, inner ℝ u v ^ m :=
    Finset.sum_bij (fun v _ => -v) hanti (fun _ _ _ _ h => neg_inj.1 h)
      (fun v hv => ⟨-v, hanti v hv, neg_neg v⟩) (fun _ _ => rfl)
  have hneg : (∑ v ∈ S, inner ℝ u (-v) ^ m) = -(∑ v ∈ S, inner ℝ u v ^ m) := by
    simp_rw [inner_neg_right, hm.neg_pow, Finset.sum_neg_distrib]
  linarith

/-- Equal coordinate-power sums on coordinate-permutation-invariant sets. -/
theorem sum_coord_pow_eq {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S,
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ S)
    (k : ℕ) (i j : Fin d) :
    (∑ v ∈ S, v i ^ k) = ∑ v ∈ S, v j ^ k := by
  rw [← sum_eq_of_perm hperm (Equiv.swap i j) (fun v => v j ^ k)]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Equiv.symm_swap, Equiv.swap_apply_right]

private theorem exists_perm_pair {d : ℕ} {i₁ j₁ i₂ j₂ : Fin d} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    ∃ π : Equiv.Perm (Fin d), π i₂ = i₁ ∧ π j₂ = j₁ := by
  let π₁ := Equiv.swap i₁ i₂
  have h1i : π₁ i₂ = i₁ := Equiv.swap_apply_right i₁ i₂
  have hj2_ne : π₁ j₂ ≠ i₁ := fun h => h₂ (π₁.injective (h.trans h1i.symm)).symm
  refine ⟨Equiv.swap j₁ (π₁ j₂) * π₁, ?_, ?_⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1i,
      Equiv.swap_apply_of_ne_of_ne h₁ hj2_ne.symm]
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]

private theorem exists_perm_triple {d : ℕ} {i₁ j₁ k₁ i₂ j₂ k₂ : Fin d}
    (h₁ : i₁ ≠ j₁ ∧ i₁ ≠ k₁ ∧ j₁ ≠ k₁) (h₂ : i₂ ≠ j₂ ∧ i₂ ≠ k₂ ∧ j₂ ≠ k₂) :
    ∃ π : Equiv.Perm (Fin d), π i₂ = i₁ ∧ π j₂ = j₁ ∧ π k₂ = k₁ := by
  obtain ⟨π₂, h2i, h2j⟩ := exists_perm_pair h₁.1 h₂.1
  have hk1 : π₂ k₂ ≠ i₁ := fun h => h₂.2.1 (π₂.injective (h.trans h2i.symm)).symm
  have hk2 : π₂ k₂ ≠ j₁ := fun h => h₂.2.2 (π₂.injective (h.trans h2j.symm)).symm
  refine ⟨Equiv.swap k₁ (π₂ k₂) * π₂, ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, h2i,
      Equiv.swap_apply_of_ne_of_ne h₁.2.1 hk1.symm]
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, h2j,
      Equiv.swap_apply_of_ne_of_ne h₁.2.2 hk2.symm]
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]

/-- Equal distinct-pair monomial sums on coordinate-permutation-invariant sets. -/
theorem sum_coord_pow_pair_eq {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S,
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ S)
    (a b : ℕ) {i₁ j₁ i₂ j₂ : Fin d} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    (∑ v ∈ S, v i₁ ^ a * v j₁ ^ b) = ∑ v ∈ S, v i₂ ^ a * v j₂ ^ b := by
  obtain ⟨π, hpi, hpj⟩ := exists_perm_pair h₁ h₂
  rw [← sum_eq_of_perm hperm π.symm (fun v => v i₂ ^ a * v j₂ ^ b)]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Equiv.symm_symm, hpi, hpj]

private theorem sum_coord_triple_sq_eq {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S,
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ S)
    {i₁ j₁ k₁ i₂ j₂ k₂ : Fin d}
    (h₁ : i₁ ≠ j₁ ∧ i₁ ≠ k₁ ∧ j₁ ≠ k₁) (h₂ : i₂ ≠ j₂ ∧ i₂ ≠ k₂ ∧ j₂ ≠ k₂) :
    (∑ v ∈ S, v i₁ ^ 2 * v j₁ ^ 2 * v k₁ ^ 2) = ∑ v ∈ S, v i₂ ^ 2 * v j₂ ^ 2 * v k₂ ^ 2 := by
  obtain ⟨π, hpi, hpj, hpk⟩ := exists_perm_triple h₁ h₂
  rw [← sum_eq_of_perm hperm π.symm (fun v => v i₂ ^ 2 * v j₂ ^ 2 * v k₂ ^ 2)]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Equiv.symm_symm, hpi, hpj, hpk]

/-- Degree-`2` inner-product sum on a permutation- and pair-sign-invariant sphere shell. -/
theorem sum_inner_sq_of_symm {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hsph : ∀ v ∈ S, ‖v‖ = r)
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S,
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ S)
    (hsign : ∀ i j : Fin d, i ≠ j → ∀ v ∈ S,
      flipSignVec (fun k => decide (k = i ∨ k = j)) v ∈ S)
    (hd2 : 2 < d) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ u v ^ 2) = (r ^ 2 / d) * S.card * ‖u‖ ^ 2 := by
  have hflip : ∀ i j : Fin d, i ≠ j → (∑ v ∈ S, v i * v j) = 0 := fun i j hij => by
    have hc : ({i, j} : Finset (Fin d)).card < (Finset.univ : Finset (Fin d)).card := by
      calc ({i, j} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
        _ < d := hd2
        _ = (Finset.univ : Finset (Fin d)).card := (Fintype.card_fin d).symm
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk₀
    have hk₀i : i ≠ k₀ := fun h => hk₀.1 h.symm
    have hk₀j : j ≠ k₀ := fun h => hk₀.2 h.symm
    let σ : Fin d → Bool := fun k => decide (k = i ∨ k = k₀)
    have hbij := sum_flipSignVec_eq (hsign i k₀ hk₀i) (fun v => v i * v j)
    have hneg : (∑ v ∈ S, (flipSignVec σ v) i * (flipSignVec σ v) j) = -(∑ v ∈ S, v i * v j) := by
      simp_rw [flipSignVec_apply,
        show signVal (σ i) = -1 by simp [σ, decide_true, signVal_true],
        show signVal (σ j) = 1 by simp [σ, hij.symm, hk₀j, decide_false, signVal_false],
        neg_one_mul, one_mul, neg_mul, Finset.sum_neg_distrib]
    linarith
  have hexp : (∑ v ∈ S, inner ℝ u v ^ 2) =
      ∑ i : Fin d, ∑ j : Fin d, (u i * u j) * ∑ v ∈ S, v i * v j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => by ring
  let i₀ : Fin d := ⟨0, by omega⟩
  have hdiag : ∀ i : Fin d, (∑ j : Fin d, (u i * u j) * ∑ v ∈ S, v i * v j) =
      u i ^ 2 * ∑ v ∈ S, v i₀ ^ 2 := fun i => by
    rw [Finset.sum_eq_single i]
    · have hv : (∑ v ∈ S, v i * v i) = ∑ v ∈ S, v i₀ ^ 2 := by
        rw [Finset.sum_congr rfl fun v _ => (sq _).symm, sum_coord_pow_eq hperm 2 i i₀]
      rw [hv]; ring
    · intro j _ hji; rw [hflip i j hji.symm, mul_zero]
    · simp
  have hsum_v : (d : ℝ) * ∑ v ∈ S, v i₀ ^ 2 = r ^ 2 * S.card := by
    have hnorm_v : (∑ v ∈ S, ∑ i : Fin d, v i ^ 2) = r ^ 2 * S.card := by
      rw [Finset.sum_congr rfl fun v hv => by rw [← EuclideanSpace.real_norm_sq_eq, hsph v hv],
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_comm] at hnorm_v
    simp_rw [fun i => sum_coord_pow_eq hperm 2 i i₀, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hnorm_v
    exact hnorm_v
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hv0 : (∑ v ∈ S, v i₀ ^ 2) = r ^ 2 / d * S.card := by field_simp; linarith
  rw [hexp]
  simp_rw [hdiag, ← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, hv0]
  ring

private theorem card_evenSign_bool_real (d : ℕ) (hd : 0 < d) :
    ((Finset.univ.filter fun σ : Fin d → Bool =>
      (Finset.univ.filter fun k => σ k).card % 2 = 0).card : ℝ) = (1 / 2 : ℝ) * (2 : ℝ) ^ d := by
  simpa only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
    sum_evenSign_signVal_mul_pow_eq (p := 0) (by simpa only [Fintype.card_fin] using hd)
      (fun _ : Fin d => (0 : ℝ))

private theorem sum_coord_pow_sum {d : ℕ} (hd : 0 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S,
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ S)
    (k : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, ∑ i : Fin d, u i ^ k * v i ^ k) =
      (∑ v ∈ S, v ⟨0, hd⟩ ^ k) * (∑ i : Fin d, u i ^ k) := by
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin d,
      (∑ v ∈ S, u i ^ k * v i ^ k) = (∑ v ∈ S, v ⟨0, hd⟩ ^ k) * u i ^ k := fun i => by
    rw [← Finset.mul_sum, sum_coord_pow_eq hperm k i ⟨0, hd⟩]; ring
  simp_rw [hcoord, ← Finset.mul_sum]

private theorem sum_ne_pair_prod {d : ℕ} (hd : 2 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S,
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ S)
    (a b : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then (u i ^ a * u j ^ b) * (v i ^ a * v j ^ b) else 0) =
      (∑ v ∈ S, v ⟨0, by omega⟩ ^ a * v ⟨1, by omega⟩ ^ b) *
        ((∑ i : Fin d, u i ^ a) * (∑ j : Fin d, u j ^ b) - (∑ i : Fin d, u i ^ (a + b))) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp only [i₀, i₁, ne_eq, Fin.ext_iff]; omega
  rw [Finset.sum_comm]
  have hmul : (∑ i : Fin d, ∑ v ∈ S, ∑ j : Fin d,
      if i ≠ j then (u i ^ a * u j ^ b) * (v i ^ a * v j ^ b) else 0) =
      (∑ v ∈ S, v i₀ ^ a * v i₁ ^ b) *
        ∑ i : Fin d, ∑ j : Fin d, if i ≠ j then u i ^ a * u j ^ b else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
      rw [← Finset.mul_sum, sum_coord_pow_pair_eq hperm a b hij h01]
      ring
    · simp only [hij, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  have hne : (∑ i : Fin d, ∑ j : Fin d, if i ≠ j then u i ^ a * u j ^ b else 0) =
      (∑ i : Fin d, u i ^ a) * (∑ j : Fin d, u j ^ b) - (∑ i : Fin d, u i ^ (a + b)) := by
    rw [← sum_offDiag_eq_sum_ite_ne,
      Finset.sum_mul_sum_eq_sum_mul_add_sum_offDiag Finset.univ (fun i => u i ^ a)
        (fun j => u j ^ b)]
    have hpow : (∑ i : Fin d, u i ^ a * u i ^ b) = ∑ i : Fin d, u i ^ (a + b) :=
      Finset.sum_congr rfl fun i _ => (pow_add (u i) a b).symm
    linarith
  rw [hmul, hne]

private theorem sum_inner_pow_pair_prod {d : ℕ} (hd : 2 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S,
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ S)
    (a b : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, (∑ i : Fin d, u i ^ a * v i ^ a) * (∑ j : Fin d, u j ^ b * v j ^ b)) =
      (∑ v ∈ S, v ⟨0, by omega⟩ ^ (a + b)) * (∑ i : Fin d, u i ^ (a + b)) +
        (∑ v ∈ S, v ⟨0, by omega⟩ ^ a * v ⟨1, by omega⟩ ^ b) *
          ((∑ i : Fin d, u i ^ a) * (∑ j : Fin d, u j ^ b) - (∑ i : Fin d, u i ^ (a + b))) := by
  have hexp : ∀ v : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin d, u i ^ a * v i ^ a) * (∑ j : Fin d, u j ^ b * v j ^ b) =
        (∑ i : Fin d, u i ^ (a + b) * v i ^ (a + b)) +
          ∑ i : Fin d, ∑ j : Fin d,
            if i ≠ j then (u i ^ a * u j ^ b) * (v i ^ a * v j ^ b) else 0 := fun v => by
    rw [Finset.sum_mul_sum_eq_sum_mul_add_sum_offDiag Finset.univ
        (fun i => u i ^ a * v i ^ a) (fun j => u j ^ b * v j ^ b),
      sum_offDiag_eq_sum_ite_ne Finset.univ (fun i j => (u i ^ a * v i ^ a) * (u j ^ b * v j ^ b))]
    have hdiag : (∑ i : Fin d, (u i ^ a * v i ^ a) * (u i ^ b * v i ^ b)) =
        ∑ i : Fin d, u i ^ (a + b) * v i ^ (a + b) :=
      Finset.sum_congr rfl fun i _ => by rw [pow_add, pow_add]; ring
    have hoff : (∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then (u i ^ a * v i ^ a) * (u j ^ b * v j ^ b) else 0) =
        ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then (u i ^ a * u j ^ b) * (v i ^ a * v j ^ b) else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hdiag, hoff]
  simp_rw [hexp, Finset.sum_add_distrib, sum_coord_pow_sum (by omega) hperm (a + b) u,
    sum_ne_pair_prod hd hperm a b u]

private theorem sum_inner_four_of_rad_and_perm {d : ℕ} (hd : 2 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S,
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ S)
    (hmain : ∀ u : EuclideanSpace ℝ (Fin d), (∑ v ∈ S, inner ℝ u v ^ 4) =
      3 * (∑ v ∈ S, (∑ i : Fin d, u i ^ 2 * v i ^ 2) ^ 2) -
        2 * (∑ v ∈ S, ∑ i : Fin d, u i ^ 4 * v i ^ 4))
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ u v ^ 4) =
      (∑ v ∈ S, v ⟨0, by omega⟩ ^ 4) * (∑ i : Fin d, u i ^ 4) +
        6 * (∑ v ∈ S, v ⟨0, by omega⟩ ^ 2 * v ⟨1, by omega⟩ ^ 2) *
          (∑ i : Fin d, ∑ j : Fin d, if i < j then u i ^ 2 * u j ^ 2 else 0) := by
  have hsq : ∀ v : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin d, u i ^ 2 * v i ^ 2) ^ 2 =
        (∑ i : Fin d, u i ^ 2 * v i ^ 2) * (∑ j : Fin d, u j ^ 2 * v j ^ 2) := fun _ => sq _
  have hlt := sum_lt_symm_eq (Finset.univ : Finset (Fin d))
    (fun i j => u i ^ 2 * u j ^ 2) (fun i j => mul_comm _ _)
  have htot : (∑ i : Fin d, ∑ j : Fin d, u i ^ 2 * u j ^ 2) = (∑ i : Fin d, u i ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hdiag : (∑ i : Fin d, u i ^ 2 * u i ^ 2) = ∑ i : Fin d, u i ^ 4 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hmain u, sum_coord_pow_sum (by omega) hperm 4 u]
  simp_rw [hsq]
  rw [sum_inner_pow_pair_prod hd hperm 2 2 u]
  have hdiff : (∑ i : Fin d, u i ^ 2) * (∑ j : Fin d, u j ^ 2) - ∑ i : Fin d, u i ^ 4 =
      2 * ∑ i : Fin d, ∑ j : Fin d, if i < j then u i ^ 2 * u j ^ 2 else 0 := by
    simp only [← sq]
    linarith
  simp only [show (2 + 2 : ℕ) = 4 from rfl, hdiff]
  ring

/-- Degree-`4` inner-product sum under coordinate permutations and full sign flips. -/
theorem sum_inner_four_of_fullSign_perm {d : ℕ} (hd : 2 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S,
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ S)
    (hsign : ∀ σ : Fin d → Bool, ∀ v ∈ S, flipSignVec σ v ∈ S)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ u v ^ 4) =
      (∑ v ∈ S, v ⟨0, by omega⟩ ^ 4) * (∑ i : Fin d, u i ^ 4) +
        6 * (∑ v ∈ S, v ⟨0, by omega⟩ ^ 2 * v ⟨1, by omega⟩ ^ 2) *
          (∑ i : Fin d, ∑ j : Fin d, if i < j then u i ^ 2 * u j ^ 2 else 0) := by
  refine sum_inner_four_of_rad_and_perm hd hperm (fun w => ?_) u
  have havg : (2 : ℝ) ^ d * ∑ v ∈ S, inner ℝ w v ^ 4 =
      ∑ v ∈ S, ∑ σ : Fin d → Bool, inner ℝ w (flipSignVec σ v) ^ 4 := by
    rw [Finset.sum_comm]
    simp_rw [fun σ => sum_flipSignVec_eq (hsign σ) (fun v => inner ℝ w v ^ 4), Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
  have hrad : ∀ v : EuclideanSpace ℝ (Fin d),
      (∑ σ : Fin d → Bool, inner ℝ w (flipSignVec σ v) ^ 4) =
        (2 : ℝ) ^ d * (3 * (∑ i : Fin d, w i ^ 2 * v i ^ 2) ^ 2 -
          2 * (∑ i : Fin d, w i ^ 4 * v i ^ 4)) := fun v => by
    have hin : ∀ σ : Fin d → Bool,
        inner ℝ w (flipSignVec σ v) = ∑ k : Fin d, signVal (σ k) * (w k * v k) := fun σ => by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, flipSignVec_apply]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hin, sum_signVal_mul_pow_four (fun k => w k * v k), Fintype.card_fin]
    congr 1; simp_rw [mul_pow]
  rw [Finset.sum_congr rfl (fun v _ => hrad v), ← Finset.mul_sum] at havg
  have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
  have := mul_left_cancel₀ h2d havg
  rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem sum_inner_pow_of_evenSign_rad {d p : ℕ} (hd : p < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (heven : ∀ σ : Fin d → Bool, (Finset.univ.filter fun k => σ k).card % 2 = 0 →
      ∀ v ∈ S, flipSignVec σ v ∈ S)
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hrad : ∀ w v : EuclideanSpace ℝ (Fin d),
      (∑ σ : Fin d → Bool, (∑ k : Fin d, signVal (σ k) * (w k * v k)) ^ p) =
        (2 : ℝ) ^ d * M w v)
    (w : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ w v ^ p) = ∑ v ∈ S, M w v := by
  let E : Finset (Fin d → Bool) :=
    Finset.univ.filter fun σ => (Finset.univ.filter fun k => σ k).card % 2 = 0
  have havg : (E.card : ℝ) * ∑ v ∈ S, inner ℝ w v ^ p =
      ∑ v ∈ S, ∑ σ ∈ E, inner ℝ w (flipSignVec σ v) ^ p := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun σ hσ =>
      sum_flipSignVec_eq (heven σ (Finset.mem_filter.1 hσ).2) (fun v => inner ℝ w v ^ p),
      Finset.sum_const, nsmul_eq_mul]
  have hcardE : (E.card : ℝ) = (1 / 2 : ℝ) * (2 : ℝ) ^ d := card_evenSign_bool_real d (by omega)
  have hrad_sum : ∀ v : EuclideanSpace ℝ (Fin d),
      (∑ σ ∈ E, inner ℝ w (flipSignVec σ v) ^ p) = (E.card : ℝ) * M w v := fun v => by
    have hin : ∀ σ : Fin d → Bool,
        inner ℝ w (flipSignVec σ v) = ∑ k : Fin d, signVal (σ k) * (w k * v k) := fun σ => by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, flipSignVec_apply]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hin]
    rw [sum_evenSign_signVal_mul_pow_eq (by simpa only [Fintype.card_fin] using hd), hrad w v,
      hcardE]
    ring
  rw [Finset.sum_congr rfl (fun v _ => hrad_sum v), ← Finset.mul_sum] at havg
  have hEne : (E.card : ℝ) ≠ 0 := by rw [hcardE]; positivity
  exact mul_left_cancel₀ hEne havg

/-- Degree-`4` inner-product sum under coordinate permutations and even-parity sign flips
(`4 < d`). -/
theorem sum_inner_four_of_evenSign_perm {d : ℕ} (hd : 4 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S,
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ S)
    (heven : ∀ σ : Fin d → Bool, (Finset.univ.filter fun k => σ k).card % 2 = 0 →
      ∀ v ∈ S, flipSignVec σ v ∈ S)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ u v ^ 4) =
      (∑ v ∈ S, v ⟨0, by omega⟩ ^ 4) * (∑ i : Fin d, u i ^ 4) +
        6 * (∑ v ∈ S, v ⟨0, by omega⟩ ^ 2 * v ⟨1, by omega⟩ ^ 2) *
          (∑ i : Fin d, ∑ j : Fin d, if i < j then u i ^ 2 * u j ^ 2 else 0) := by
  refine sum_inner_four_of_rad_and_perm (by omega) hperm (fun w => ?_) u
  have hrad : ∀ w v : EuclideanSpace ℝ (Fin d),
      (∑ σ : Fin d → Bool, (∑ k : Fin d, signVal (σ k) * (w k * v k)) ^ 4) =
        (2 : ℝ) ^ d *
          (3 * (∑ i : Fin d, w i ^ 2 * v i ^ 2) ^ 2 - 2 * ∑ i : Fin d, w i ^ 4 * v i ^ 4) := by
    intro w v; rw [sum_signVal_mul_pow_four, Fintype.card_fin]; simp_rw [mul_pow]
  rw [sum_inner_pow_of_evenSign_rad hd heven hrad w, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]

/-- Expand `∑ v ∈ S, (∑ i, u i ^ 2 * v i ^ 2) ^ 3` on a permutation-invariant set `S`. -/
theorem sum_inner_six_hp3 {d : ℕ} (hd : 3 ≤ d) {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S,
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ S)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, (∑ i : Fin d, u i ^ 2 * v i ^ 2) ^ 3) =
      (∑ v ∈ S, v ⟨0, by omega⟩ ^ 6) * (∑ i : Fin d, u i ^ 6) +
        3 * (∑ v ∈ S, v ⟨0, by omega⟩ ^ 4 * v ⟨1, by omega⟩ ^ 2) *
          ((∑ i : Fin d, u i ^ 4) * (∑ i : Fin d, u i ^ 2) - (∑ i : Fin d, u i ^ 6)) +
        (∑ v ∈ S, v ⟨0, by omega⟩ ^ 2 * v ⟨1, by omega⟩ ^ 2 * v ⟨2, by omega⟩ ^ 2) *
          ((∑ i : Fin d, u i ^ 2) ^ 3 - 3 * (∑ i : Fin d, u i ^ 4) * (∑ i : Fin d, u i ^ 2) +
            2 * (∑ i : Fin d, u i ^ 6)) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let i₂ : Fin d := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have hcub : ∀ v : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin d, u i ^ 2 * v i ^ 2) ^ 3 =
        (∑ i : Fin d, u i ^ 6 * v i ^ 6) +
          3 * (∑ i : Fin d, ∑ j : Fin d,
            if i ≠ j then (u i ^ 4 * u j ^ 2) * (v i ^ 4 * v j ^ 2) else 0) +
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            if i ≠ j ∧ i ≠ k ∧ j ≠ k then
              (u i ^ 2 * u j ^ 2 * u k ^ 2) * (v i ^ 2 * v j ^ 2 * v k ^ 2) else 0) := fun v => by
    rw [sum_cube_eq_split Finset.univ (fun i => u i ^ 2 * v i ^ 2)]
    simp only [show ∀ i : Fin d, (u i ^ 2 * v i ^ 2) ^ 3 = u i ^ 6 * v i ^ 6 from fun _ => by ring]
    congr 1
    · congr 2
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  have htriple : (∑ v ∈ S, ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then
          (u i ^ 2 * u j ^ 2 * u k ^ 2) * (v i ^ 2 * v j ^ 2 * v k ^ 2) else 0) =
      (∑ v ∈ S, v i₀ ^ 2 * v i₁ ^ 2 * v i₂ ^ 2) *
        ((∑ i : Fin d, u i ^ 2) ^ 3 - 3 * (∑ i : Fin d, u i ^ 4) * (∑ i : Fin d, u i ^ 2) +
          2 * (∑ i : Fin d, u i ^ 6)) := by
    rw [Finset.sum_comm]
    have hmul : (∑ i : Fin d, ∑ v ∈ S, ∑ j : Fin d, ∑ k : Fin d,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then
          (u i ^ 2 * u j ^ 2 * u k ^ 2) * (v i ^ 2 * v j ^ 2 * v k ^ 2) else 0) =
        ∑ i : Fin d, (∑ v ∈ S, v i₀ ^ 2 * v i₁ ^ 2 * v i₂ ^ 2) * ∑ j : Fin d, ∑ k : Fin d,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then u i ^ 2 * u j ^ 2 * u k ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hijk : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · simp only [ne_eq, hijk.1, hijk.2.1, hijk.2.2, not_false_eq_true, and_self, ↓reduceIte]
        rw [← Finset.mul_sum, sum_coord_triple_sq_eq hperm hijk ⟨h01, h02, h12⟩]
        ring
      · simp only [hijk, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    have hcu := sum_cube_eq_split Finset.univ (fun i => u i ^ 2)
    have hmul2 := Finset.sum_mul_sum_eq_sum_mul_add_sum_offDiag Finset.univ
      (fun i => u i ^ 4) (fun j => u j ^ 2)
    rw [sum_offDiag_eq_sum_ite_ne Finset.univ (fun i j => u i ^ 4 * u j ^ 2)] at hmul2
    simp only [show ∀ i : Fin d, (u i ^ 2) ^ 3 = u i ^ 6 from fun _ => by ring,
      show ∀ i : Fin d, (u i ^ 2) ^ 2 = u i ^ 4 from fun _ => by ring,
      show ∀ i : Fin d, u i ^ 4 * u i ^ 2 = u i ^ 6 from fun _ => by ring] at hcu hmul2
    rw [hmul]
    conv_lhs => rw [← Finset.mul_sum]
    rw [show (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then u i ^ 2 * u j ^ 2 * u k ^ 2 else 0) =
      (∑ i : Fin d, u i ^ 2) ^ 3 - 3 * (∑ i : Fin d, u i ^ 4) * (∑ i : Fin d, u i ^ 2) +
        2 * (∑ i : Fin d, u i ^ 6) by linarith]
  simp_rw [hcub, Finset.sum_add_distrib, ← Finset.mul_sum, sum_coord_pow_sum (by omega) hperm 6 u,
    sum_ne_pair_prod (by omega) hperm 4 2 u, htriple]
  ring

/-- Degree-`6` inner-product sum under coordinate permutations and even-parity sign flips
(`6 < d`). -/
theorem sum_inner_six_of_evenSign_perm {d : ℕ} (hd : 6 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S,
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ S)
    (heven : ∀ σ : Fin d → Bool, (Finset.univ.filter fun k => σ k).card % 2 = 0 →
      ∀ v ∈ S, flipSignVec σ v ∈ S)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ u v ^ 6) =
      let D := ∑ v ∈ S, v ⟨0, by omega⟩ ^ 6
      let E := ∑ v ∈ S, v ⟨0, by omega⟩ ^ 4 * v ⟨1, by omega⟩ ^ 2
      let G := ∑ v ∈ S, v ⟨0, by omega⟩ ^ 2 * v ⟨1, by omega⟩ ^ 2 * v ⟨2, by omega⟩ ^ 2
      let p2 := ∑ i : Fin d, u i ^ 2
      let p4 := ∑ i : Fin d, u i ^ 4
      let p6 := ∑ i : Fin d, u i ^ 6
      (D - 15 * E + 30 * G) * p6 + (15 * E - 45 * G) * p4 * p2 + 15 * G * p2 ^ 3 := by
  have hrad : ∀ w v : EuclideanSpace ℝ (Fin d),
      (∑ σ : Fin d → Bool, (∑ k : Fin d, signVal (σ k) * (w k * v k)) ^ 6) =
        (2 : ℝ) ^ d * (16 * (∑ i : Fin d, w i ^ 6 * v i ^ 6) -
          30 * (∑ i : Fin d, w i ^ 4 * v i ^ 4) * (∑ i : Fin d, w i ^ 2 * v i ^ 2) +
          15 * (∑ i : Fin d, w i ^ 2 * v i ^ 2) ^ 3) := by
    intro w v; rw [sum_signVal_mul_pow_six, Fintype.card_fin]; simp_rw [mul_pow]
  rw [sum_inner_pow_of_evenSign_rad hd heven hrad u]
  conv_lhs =>
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [sum_coord_pow_sum (by omega) hperm 6 u, sum_inner_pow_pair_prod (by omega) hperm 4 2 u,
      sum_inner_six_hp3 (by omega) hperm u]
    simp only [show (4 + 2 : ℕ) = 6 from rfl]
  dsimp only
  ring

end ShellSymmetry

end Cslib.ForMathlib.SphericalDesign
