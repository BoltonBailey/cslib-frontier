/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

/-!
# Roos, Hartmann–Tzeng, and BCH Minimum-Weight Bounds for Cyclic Codes

Purely algebraic, zero-`Real`, zero-`Complex` Vandermonde hole-annihilation proof of C. Roos's
generalized minimum-distance bound for cyclic codes over arbitrary fields, together with its
Hartmann–Tzeng and Bose–Chaudhuri–Hocquenghem (BCH) specializations.

## Main definitions

* `Cslib.Code.BerlekampMasseyBCHForney.IsPrimitiveRootOfOrder`: primitive `n`-th root of unity
  predicate structured with named fields `pow_eq_one` and `pow_ne_one`.

## Main results

* `Cslib.Code.BerlekampMasseyBCHForney.roos_cyclic_minWeight_bound`: Roos's bound `δ + s ≤ wt(c)`
  from a generalized `δ - 1` by `s + 1` zero grid with `k s ≤ s + δ - 2`.
* `Cslib.Code.BerlekampMasseyBCHForney.hartmann_tzeng_cyclic_minWeight_bound`: Hartmann–Tzeng
  multiple-consecutive-set bound (`k j = j`).
* `Cslib.Code.BerlekampMasseyBCHForney.bch_cyclic_minWeight_bound`: classical BCH bound (`s = 0`).

## Implementation notes

* `IsPrimitiveRootOfOrder` is defined locally as a `Prop`-valued `structure` to avoid importing
  `Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots` while preserving the minimal zero-`Real` import
  cone.
* The core hole-annihilation argument of `roos_cyclic_minWeight_bound` is factored into
  `roos_hole_annihilation_contradiction`, separating the support-coordinate setup from the
  rank-nullity and dual Vandermonde nonsingularity steps.

## References

* A. Hocquenghem, *Codes correcteurs d'erreurs*, Chiffres 2 (1959), 147–156.
* R. C. Bose and D. K. Ray-Chaudhuri, *On a class of error correcting binary group codes*,
  Inform. and Control 3 (1960), 68–79.
* C. R. P. Hartmann and K. K. Tzeng, *Generalizations of the BCH bound*, Inform. and Control 20
  (1972), 489–498.
* C. Roos, *A generalization of the BCH bound for cyclic codes, including the Hartmann–Tzeng bound*,
  J. Combin. Theory Ser. A 33 (1982), 229–232.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Code.BerlekampMasseyBCHForney

open scoped BigOperators

universe u v

/-! ### Primitive roots of unity and Vandermonde nonsingularity -/

/-- `α : E` is a primitive `n`-th root of unity (`α ^ n = 1` and `α ^ k ≠ 1` for `1 ≤ k < n`). -/
structure IsPrimitiveRootOfOrder {E : Type v} [Monoid E] (α : E) (n : ℕ) : Prop where
  /-- `α ^ n = 1`. -/
  pow_eq_one : α ^ n = 1
  /-- No smaller positive power of `α` equals `1`. -/
  pow_ne_one : ∀ k : ℕ, 1 ≤ k → k < n → α ^ k ≠ 1

/-- At positive orders, the coding-theory primitive-root condition specifies the
multiplicative order. At order zero the condition is vacuous. -/
theorem IsPrimitiveRootOfOrder.iff_orderOf_eq {E : Type v} [Monoid E] {α : E} {n : ℕ}
    (hn : 0 < n) : IsPrimitiveRootOfOrder α n ↔ orderOf α = n := by
  rw [orderOf_eq_iff hn]
  exact ⟨fun h => ⟨h.pow_eq_one, fun k hk hk' => h.pow_ne_one k hk' hk⟩,
    fun ⟨hp, h⟩ => ⟨hp, fun k hk hk' => h k hk' hk⟩⟩

/-- Exponent reduction modulo `n` for a primitive `n`-th root of unity. -/
theorem IsPrimitiveRootOfOrder.pow_mod {E : Type v} [Monoid E] {α : E} {n : ℕ}
    (hα : IsPrimitiveRootOfOrder α n) (a : ℕ) :
    α ^ a = α ^ (a % n) := by
  conv_lhs => rw [← Nat.div_add_mod a n]
  rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]

/-- A primitive `n`-th root of unity (`1 ≤ n`) in a nontrivial monoid with zero is nonzero. -/
theorem IsPrimitiveRootOfOrder.ne_zero {E : Type v} [MonoidWithZero E] [Nontrivial E]
    {α : E} {n : ℕ} (hn : 1 ≤ n) (hα : IsPrimitiveRootOfOrder α n) : α ≠ 0 := by
  intro h0
  have h1 : α ^ n = 0 := by rw [h0, zero_pow (Nat.ne_of_gt hn)]
  exact one_ne_zero (hα.pow_eq_one.symm.trans h1)

/-- Powers of a primitive `n`-th root of unity (`1 ≤ n`) coincide if and only if their exponents
are congruent modulo `n`. -/
theorem IsPrimitiveRootOfOrder.pow_eq_iff {E : Type v} [Monoid E] {α : E} {n : ℕ}
    (hn : 1 ≤ n) (hα : IsPrimitiveRootOfOrder α n) (a b : ℕ) :
    α ^ a = α ^ b ↔ a % n = b % n := by
  have he := (IsPrimitiveRootOfOrder.iff_orderOf_eq hn).mp hα
  have hf : IsOfFinOrder α := orderOf_pos_iff.mp (by rwa [he])
  rw [hf.pow_inj_mod, he]

/-- Raising a primitive `n`-th root of unity to an exponent coprime to `n` yields a primitive
`n`-th root of unity. -/
theorem IsPrimitiveRootOfOrder.pow_of_coprime {E : Type v} [Monoid E] {α : E} {n m : ℕ}
    (hα : IsPrimitiveRootOfOrder α n) (hm : Nat.Coprime m n) :
    IsPrimitiveRootOfOrder (α ^ m) n := by
  refine ⟨by rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow],
    fun k hk1 hkn hpow => ?_⟩
  rw [← pow_mul, hα.pow_mod] at hpow
  by_cases h0 : (m * k) % n = 0
  · have hdvd : n ∣ k := hm.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0)
    exact not_le_of_gt hkn (Nat.le_of_dvd hk1 hdvd)
  · exact hα.pow_ne_one ((m * k) % n) (Nat.pos_of_ne_zero h0)
      (Nat.mod_lt _ (Nat.zero_lt_of_lt hkn)) hpow

private theorem strictMono_fin_add_le {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f)
    {a b : Fin n} (hab : a.val ≤ b.val) :
    f a + (b.val - a.val) ≤ f b := by
  induction hd : b.val - a.val generalizing b with
  | zero =>
      have hba : a = b := Fin.ext (by omega)
      rw [hba, add_zero]
  | succ d ih =>
      have hb_pos : 0 < b.val := by omega
      let b' : Fin n := ⟨b.val - 1, by omega⟩
      have hlt : b' < b := by
        change b.val - 1 < b.val
        omega
      have hstep : f b' + 1 ≤ f b := Nat.succ_le_of_lt (hf hlt)
      have hprev := ih (b := b') (by
        dsimp only [b']
        omega) (by
        dsimp only [b']
        omega)
      omega

section VandermondeAndRoots

variable {E : Type v} [Field E]

private theorem primRoot_mul_fin_injective {α : E} {n c : ℕ}
    (hn : 1 ≤ n) (hα : IsPrimitiveRootOfOrder α n) (hc : Nat.Coprime c n) :
    Function.Injective fun p : Fin n => α ^ (c * p.val) := by
  intro p₁ p₂ heq
  have hmod := ((hα.pow_of_coprime hc).pow_eq_iff hn p₁.val p₂.val).mp (by
    rwa [← pow_mul, ← pow_mul])
  exact Fin.ext (by rwa [Nat.mod_eq_of_lt p₁.isLt, Nat.mod_eq_of_lt p₂.isLt] at hmod)

private theorem vandermonde_transpose_eq_zero {w : ℕ} {v u : Fin w → E}
    (hv : Function.Injective v)
    (hsum : ∀ i : Fin w, ∑ r : Fin w, u r * v r ^ i.val = 0) :
    ∀ r : Fin w, u r = 0 := by
  have hdet : (Matrix.vandermonde v).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hv
  have hmul : (Matrix.vandermonde v).transpose.mulVec u = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have h1 : (∑ r : Fin w, (Matrix.vandermonde v).transpose i r * u r) =
        ∑ r : Fin w, u r * v r ^ i.val := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.transpose_apply, Matrix.vandermonde_apply, mul_comm]
    rw [h1, hsum i]
  have hu0 : u = 0 :=
    Matrix.mulVec_injective_of_det_ne_zero hdet (by rw [hmul, Matrix.mulVec_zero])
  intro r
  exact congrFun hu0 r

private theorem vandermonde_eq_zero {w : ℕ} {v φ : Fin w → E}
    (hv : Function.Injective v)
    (hsum : ∀ r : Fin w, ∑ i : Fin w, φ i * v r ^ i.val = 0) :
    ∀ i : Fin w, φ i = 0 := by
  have hdet : (Matrix.vandermonde v).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hmul : (Matrix.vandermonde v).mulVec φ = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
    have h1 : (∑ i : Fin w, v r ^ i.val * φ i) = ∑ i : Fin w, φ i * v r ^ i.val :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, hsum r]
  have hφ0 : φ = 0 :=
    Matrix.mulVec_injective_of_det_ne_zero hdet (by rw [hmul, Matrix.mulVec_zero])
  intro i
  exact congrFun hφ0 i

/-- Hole-annihilation linear algebra core of Roos's bound: given `δ ≤ w < δ + s`, injective
coordinates `x, y : Fin w → E`, nonzero weights `u : Fin w → E`, and a Roos exponent grid
annihilating `∑ r, u r * x r ^ i * y r ^ k j`, a kernel vector annihilating all holes and the
leading coordinates forces a Vandermonde contradiction. -/
private theorem roos_hole_annihilation_contradiction {w δ s : ℕ} (hδ : 2 ≤ δ)
    (hw_ge : δ ≤ w) (hw_lt : w < δ + s)
    {x y u : Fin w → E} (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hu_ne : ∀ r : Fin w, u r ≠ 0)
    (k : Fin (s + 1) → ℕ) (hk_mono : StrictMono k) (hk₀ : k 0 = 0)
    (hks : k ⟨s, Nat.lt_succ_self s⟩ ≤ s + δ - 2)
    (hvanish : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (s + 1),
      (∑ r : Fin w, u r * x r ^ i * y r ^ k j) = 0) :
    False := by
  -- Count the `h = K - m` missing exponents ("holes") in `{0, …, K} \ {k 0, …, k m}`.
  set m : ℕ := w - (δ - 1)
  have hm_le : m ≤ s := by omega
  have hkm_le : k ⟨m, by omega⟩ ≤ w - 1 := by
    have hsm := strictMono_fin_add_le hk_mono (a := ⟨m, by omega⟩) (b := ⟨s, Nat.lt_succ_self s⟩)
      hm_le
    dsimp only at hsm
    omega
  set K : ℕ := k ⟨m, by omega⟩
  have hK_ge : m ≤ K := by
    have h0m := strictMono_fin_add_le hk_mono (a := 0) (b := ⟨m, by omega⟩) (Nat.zero_le m)
    rw [Fin.val_zero, Nat.sub_zero, hk₀, zero_add] at h0m
    exact h0m
  let Jfin : Finset (Fin (s + 1)) := Finset.univ.filter fun j : Fin (s + 1) => j.val ≤ m
  let Jimg : Finset ℕ := Jfin.image k
  have hJfin_card : Jfin.card = m + 1 := by
    rw [← Finset.card_range (m + 1)]
    refine Finset.card_bij (fun j _ => j.val)
      (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).right))
      (fun _ _ _ _ h => Fin.ext h)
      (fun a ha => ⟨⟨a, by
        have := Finset.mem_range.mp ha
        omega⟩,
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)⟩, rfl⟩)
  have hJimg_card : Jimg.card = m + 1 := by
    rw [Finset.card_image_of_injective Jfin hk_mono.injective, hJfin_card]
  have hJimg_sub : Jimg ⊆ Finset.range (K + 1) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
    have hj_le : j.val ≤ m := (Finset.mem_filter.mp hj).right
    have hkj : k j ≤ K := hk_mono.monotone (show j ≤ ⟨m, by omega⟩ from hj_le)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hkj)
  let H : Finset ℕ := Finset.range (K + 1) \ Jimg
  have hH_card : H.card = K - m := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJimg_sub, Finset.card_range, hJimg_card]
    omega
  set h : ℕ := H.card
  set l : ℕ := δ - 2 - h
  have hδm1 : (δ - 2) + m + 1 = w := by omega
  have hh_le : h ≤ δ - 2 := by omega
  have hdim_sum : l + h = δ - 2 := Nat.sub_add_cancel hh_le
  have hl_add : l + (K + 1) = w := by omega
  -- Find a nonzero polynomial `φ` of degree `< δ - 1` vanishing at `x 0, …, x (l - 1)` and on `H`.
  let T : (Fin (δ - 1) → E) →ₗ[E] ((Fin l → E) × (H → E)) :=
    { toFun := fun φ =>
        (fun a => ∑ i : Fin (δ - 1), φ i * x ⟨a.val, by omega⟩ ^ i.val,
         fun t => ∑ i : Fin (δ - 1), φ i * ∑ r : Fin w, u r * x r ^ i.val * y r ^ t.val)
      map_add' := fun φ₁ φ₂ => by
        ext a
        · simp [add_mul, Finset.sum_add_distrib]
        · simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r φ => by
        ext a
        · simp [Finset.mul_sum, mul_assoc]
        · simp [Finset.mul_sum, mul_assoc] }
  have hlt_rank :
      Module.finrank E ((Fin l → E) × (H → E)) < Module.finrank E (Fin (δ - 1) → E) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    change l + h < δ - 1
    rw [hdim_sum]
    exact Nat.sub_lt_sub_left hδ Nat.one_lt_two
  have hker_ne : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt_rank
  obtain ⟨φ, hφ_ker, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker] at hφ_ker
  -- Weight `u` by `φ(x r)`; the last `K + 1` coordinates vanish by Vandermonde in `y`.
  let a : Fin w → E := fun r => (∑ i : Fin (δ - 1), φ i * x r ^ i.val) * u r
  have ha_left : ∀ r : Fin w, r.val < l → a r = 0 := by
    intro r hr
    have hfst := congrFun (congrArg Prod.fst hφ_ker) ⟨r.val, hr⟩
    change (∑ i : Fin (δ - 1), φ i * x r ^ i.val) = 0 at hfst
    dsimp only [a]
    rw [hfst, zero_mul]
  have ha_all_t : ∀ t : Fin (K + 1), (∑ r : Fin w, a r * y r ^ t.val) = 0 := by
    intro t
    have hswap :
        (∑ r : Fin w, a r * y r ^ t.val) =
          ∑ i : Fin (δ - 1), φ i * ∑ r : Fin w, u r * x r ^ i.val * y r ^ t.val := by
      dsimp only [a]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
    rw [hswap]
    by_cases ht : t.val ∈ Jimg
    · rcases Finset.mem_image.mp ht with ⟨j, _, hkj⟩
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← hkj, hvanish i.val i.isLt j, mul_zero]
    · have htH : t.val ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr t.isLt, ht⟩
      exact congrFun (congrArg Prod.snd hφ_ker) ⟨t.val, htH⟩
  let yR : Fin (K + 1) → E := fun q => y ⟨l + q.val, hl_add ▸ Nat.add_lt_add_left q.isLt l⟩
  let aR : Fin (K + 1) → E := fun q => a ⟨l + q.val, hl_add ▸ Nat.add_lt_add_left q.isLt l⟩
  have hyR_inj : Function.Injective yR := fun q₁ q₂ heq =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val (hy_inj heq)))
  have haR_zero : ∀ q : Fin (K + 1), aR q = 0 := by
    refine vandermonde_transpose_eq_zero hyR_inj fun t => ?_
    let f : ℕ → E := fun r => if hr : r < w then a ⟨r, hr⟩ * y ⟨r, hr⟩ ^ t.val else 0
    have hfull : (∑ r ∈ Finset.range (l + (K + 1)), f r) = 0 := by
      rw [hl_add, ← Fin.sum_univ_eq_sum_range]
      simpa only [f, dite_eq_left, Fin.is_lt] using ha_all_t t
    rw [Finset.sum_range_add, Finset.sum_eq_zero fun u hu => by
      have hul : u < l := Finset.mem_range.mp hu
      have huw : u < w := lt_of_lt_of_le hul (hl_add ▸ Nat.le_add_right l (K + 1))
      simp only [f, dite_eq_left huw, ha_left ⟨u, huw⟩ hul, zero_mul], zero_add,
      ← Fin.sum_univ_eq_sum_range] at hfull
    simpa only [f, dite_eq_left, aR, yR, hl_add ▸ Nat.add_lt_add_left (Fin.is_lt _) l] using hfull
  -- Now `φ(x r) = 0` at `δ - 1` distinct points, forcing `φ = 0` by Vandermonde in `x`.
  have ha_all : ∀ r : Fin w, a r = 0 := fun r => by
    by_cases hr : r.val < l
    · exact ha_left r hr
    · have hr_ge : l ≤ r.val := Nat.le_of_not_lt hr
      have hq : r.val - l < K + 1 := Nat.sub_lt_left_of_lt_add hr_ge (hl_add.symm ▸ r.isLt)
      have hlt_w : l + (r.val - l) < w := (Nat.add_sub_of_le hr_ge).symm ▸ r.isLt
      have heq : (⟨l + (r.val - l), hlt_w⟩ : Fin w) = r := Fin.ext (Nat.add_sub_of_le hr_ge)
      simpa only [aR, heq] using haR_zero ⟨r.val - l, hq⟩
  have hδ_lt_w : δ - 1 ≤ w := le_trans (Nat.sub_le δ 1) hw_ge
  let xL : Fin (δ - 1) → E := fun r => x ⟨r.val, lt_of_lt_of_le r.isLt hδ_lt_w⟩
  have hxL_inj : Function.Injective xL := fun r₁ r₂ heq =>
    Fin.ext (congrArg (Fin.val : Fin w → ℕ) (hx_inj heq))
  have hφ0 : ∀ i : Fin (δ - 1), φ i = 0 :=
    vandermonde_eq_zero hxL_inj fun r => by
      have har := ha_all ⟨r.val, lt_of_lt_of_le r.isLt hδ_lt_w⟩
      dsimp only [a] at har
      exact (mul_eq_zero.mp har).resolve_right (hu_ne _)
  exact hφ_ne (funext hφ0)

end VandermondeAndRoots

/-! ### Roos, Hartmann–Tzeng, and BCH minimum-weight bounds -/

section Bounds

variable {F : Type u} {E : Type v} [Field F] [DecidableEq F] [Field E]

/-- **C. Roos's generalized cyclic minimum-weight bound (1982):** if `α : E` has exact order `n`
over an extension `ι : F →+* E`, `Nat.Coprime c₁ n`, `Nat.Coprime c₂ n`, `2 ≤ δ`, and
`0 = k 0 < k 1 < ⋯ < k s ≤ s + δ - 2`, and `g` vanishes at `α ^ (b + i * c₁ + k j * c₂)` for all
`i < δ - 1` and `j : Fin (s + 1)`, then every nonzero `c ∈ cyclicCodeOfGen n g` has weight at
least `δ + s`. -/
theorem roos_cyclic_minWeight_bound (ι : F →+* E) {n : ℕ} (hn : 1 ≤ n)
    {α : E} (hα : IsPrimitiveRootOfOrder α n)
    (g : Polynomial F) (b c₁ c₂ δ s : ℕ) (hδ : 2 ≤ δ)
    (hc₁ : Nat.Coprime c₁ n) (hc₂ : Nat.Coprime c₂ n)
    (k : Fin (s + 1) → ℕ) (hk_mono : StrictMono k) (hk₀ : k 0 = 0)
    (hks : k ⟨s, Nat.lt_succ_self s⟩ ≤ s + δ - 2)
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (s + 1),
      Polynomial.eval₂ ι (α ^ (b + i * c₁ + k j * c₂)) g = 0)
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGen n g) (hc_ne : c ≠ 0) :
    δ + s ≤ cyclicWordWeight c := by
  by_contra hlt_wt
  set supp : Finset (Fin n) := Finset.univ.filter fun i : Fin n => c i ≠ 0
  set w : ℕ := supp.card
  have hw_lt : w < δ + s := Nat.lt_of_not_ge hlt_wt
  have hw_pos : 1 ≤ w := by
    have hex : ∃ i : Fin n, c i ≠ 0 := by
      by_contra hall
      apply hc_ne
      ext i
      by_contra hi
      exact hall ⟨i, hi⟩
    rcases hex with ⟨i, hi⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  -- Enumerate the support of `c` and restrict polynomial evaluation to those `w` coordinates.
  let e : Fin w ≃ supp := (Fintype.equivOfCardEq (by simp [w])).symm
  let p : Fin w → Fin n := fun r => (e r).val
  have hp_inj : Function.Injective p := fun r₁ r₂ h => e.injective (Subtype.ext h)
  have hp_ne : ∀ r : Fin w, c (p r) ≠ 0 := fun r => (Finset.mem_filter.mp (e r).property).right
  have heval_c : ∀ z : E,
      Polynomial.eval₂ ι z (wordToPolyF c) = ∑ r : Fin w, ι (c (p r)) * z ^ (p r).val := by
    intro z
    unfold wordToPolyF
    rw [← Polynomial.coe_eval₂RingHom, map_sum]
    have hfilt :
        (∑ i : Fin n, Polynomial.eval₂RingHom ι z (Polynomial.monomial i.val (c i))) =
          ∑ i ∈ supp, Polynomial.eval₂RingHom ι z (Polynomial.monomial i.val (c i)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
      have h0 : c i = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [h0, Polynomial.monomial_zero_right, map_zero]
    rw [hfilt, ← Finset.sum_coe_sort supp, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun r _ => Polynomial.eval₂_monomial ι z
  let x : Fin w → E := fun r => α ^ (c₁ * (p r).val)
  let y : Fin w → E := fun r => α ^ (c₂ * (p r).val)
  let u : Fin w → E := fun r => ι (c (p r)) * α ^ (b * (p r).val)
  have hx_inj : Function.Injective x :=
    (primRoot_mul_fin_injective hn hα hc₁).comp hp_inj
  have hy_inj : Function.Injective y :=
    (primRoot_mul_fin_injective hn hα hc₂).comp hp_inj
  have hu_ne : ∀ r : Fin w, u r ≠ 0 := fun r =>
    mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr (hp_ne r))
      (pow_ne_zero _ (hα.ne_zero hn))
  have hvanish : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (s + 1),
      (∑ r : Fin w, u r * x r ^ i * y r ^ k j) = 0 := by
    intro i hi j
    rw [mem_cyclicCodeOfGen_iff] at hc
    rcases hc with ⟨q, hq⟩
    have hroot : Polynomial.eval₂ ι (α ^ (b + i * c₁ + k j * c₂)) (wordToPolyF c) = 0 := by
      rw [hq, Polynomial.eval₂_mul, hroots i hi j, zero_mul]
    rw [heval_c] at hroot
    rw [← hroot]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [u, x, y]
    rw [← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, mul_assoc, ← pow_add]
    congr 2
    ring
  -- Either `w ≤ δ - 1` gives an immediate BCH Vandermonde contradiction, or hole annihilation does.
  by_cases hw_small : w ≤ δ - 1
  · have hu0 := vandermonde_transpose_eq_zero hx_inj fun i => by
      have hv := hvanish i.val (lt_of_lt_of_le i.isLt hw_small) 0
      simpa only [hk₀, pow_zero, mul_one] using hv
    exact hu_ne ⟨0, hw_pos⟩ (hu0 ⟨0, hw_pos⟩)
  · exact roos_hole_annihilation_contradiction hδ (by omega) hw_lt hx_inj hy_inj hu_ne
      k hk_mono hk₀ hks hvanish

/-- **Hartmann–Tzeng multiple-consecutive-set bound (1972):** special case `k j = j` of Roos's
bound guaranteeing minimum weight `≥ δ + s` from `s + 1` shifted runs of length `δ - 1`. -/
theorem hartmann_tzeng_cyclic_minWeight_bound (ι : F →+* E) {n : ℕ} (hn : 1 ≤ n)
    {α : E} (hα : IsPrimitiveRootOfOrder α n)
    (g : Polynomial F) (b c₁ c₂ δ s : ℕ) (hδ : 2 ≤ δ)
    (hc₁ : Nat.Coprime c₁ n) (hc₂ : Nat.Coprime c₂ n)
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ j : ℕ, j ≤ s →
      Polynomial.eval₂ ι (α ^ (b + i * c₁ + j * c₂)) g = 0)
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGen n g) (hc_ne : c ≠ 0) :
    δ + s ≤ cyclicWordWeight c :=
  roos_cyclic_minWeight_bound ι hn hα g b c₁ c₂ δ s hδ hc₁ hc₂ (fun j => j.val)
    (fun _ _ h => h) rfl (by
      dsimp only
      omega)
    (fun i hi j => hroots i hi j.val (Nat.lt_succ_iff.mp j.isLt)) hc hc_ne

/-- **Bose–Chaudhuri–Hocquenghem (BCH) bound (1959/1960):** `δ - 1` consecutive powers
`α ^ (b + i * c)` (`Nat.Coprime c n`) among the zeros of `g` force minimum weight `≥ δ`. -/
theorem bch_cyclic_minWeight_bound (ι : F →+* E) {n : ℕ} (hn : 1 ≤ n)
    {α : E} (hα : IsPrimitiveRootOfOrder α n)
    (g : Polynomial F) (b c δ : ℕ) (hδ : 2 ≤ δ) (hcop : Nat.Coprime c n)
    (hroots : ∀ i : ℕ, i < δ - 1 → Polynomial.eval₂ ι (α ^ (b + i * c)) g = 0)
    {x : Fin n → F} (hx : x ∈ cyclicCodeOfGen n g) (hx_ne : x ≠ 0) :
    δ ≤ cyclicWordWeight x := by
  simpa only [add_zero] using
    hartmann_tzeng_cyclic_minWeight_bound ι hn hα g b c 1 δ 0 hδ hcop (Nat.coprime_one_left n)
      (fun i hi j hj => by
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
        subst hj0
        simpa only [zero_mul, add_zero] using hroots i hi) hx hx_ne

end Bounds

end Cslib.Code.BerlekampMasseyBCHForney
