/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.GilbertVarshamov
public import CslibFrontier.Foundations.Data.Code.Wozencraft
public import CslibFrontier.Foundations.Data.Code.Zyablov
import CslibFrontier.Foundations.Data.Code.BallVolume
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.FieldTheory.Finite.Extension

/-!
# The Justesen bound

The outer Reed–Solomon code evaluates at every point of an extension field. At these positions
the inner encoders run through a punctured Wozencraft ensemble. The block length is `n = k + l`
with `k` message symbols and `l ≤ k` parity symbols over the base field. This family uses
all `q ^ k` points, including zero. The binary `Cslib.Code.justesenCode` uses nonzero points.

## Main definitions

* `Cslib.Code.Justesen.code` is the concatenated linear code with these inner encoders.

## Main results

* `Cslib.Code.Justesen.minDist_gt` counts the outer disagreements left after excluding every
  inner code below a prescribed minimum distance.
* `Cslib.Code.Justesen.rate_minDist` bounds the loss in relative distance by an exponential.
* `Cslib.Code.Justesen.eventually_exists_code` attains every rate strictly below the Justesen
  bound for all sufficiently large inner lengths. We first choose strict slack in the inner
  and outer rates, then round up the dimensions.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §12.4, pp. 375–378][Roth2006]
-/

public section

namespace Cslib.Code.Justesen

open Finset Real Wozencraft Filter Topology

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {k l m : ℕ}
  (e : K ≃ₗ[F] (Fin k → F)) (hl : l ≤ k)
  (α : K ≃ K) (σ : K → K ≃ₗ[F] K)

/-- Roth's Justesen code [Roth2006, §12.4, pp. 376–377]. The permutation `α` orders the
evaluation points independently of the Wozencraft multipliers. Each `σ a` changes the
coordinates of the message before encoding, so this includes arbitrary linear isomorphisms
onto the inner codes and absorbs any nonzero outer GRS column multipliers. -/
@[expose] noncomputable def code (m : ℕ) : Submodule F (K × (Fin k ⊕ Fin l) → F) :=
  linearConcatCode (fun a => (encode e hl a).comp (σ a).toLinearMap) (reedSolomon α m)

variable [Fintype K]

/-- The Justesen code has dimension `k * m`, where `m` is the outer dimension. -/
theorem finrank_code (hm : m ≤ Fintype.card K) :
    Module.finrank F (code e hl α σ m) = k * m := by
  rw [code, finrank_linearConcatCode, finrank_reedSolomon α.injective hm, e.finrank_eq,
    Module.finrank_fin_fun]
  exact fun a => (encode_injective e hl a).comp (σ a).injective

omit [Fintype K] in
include e in
private theorem dim_pos : 0 < k := by
  have := Module.Finite.equiv e.symm
  have : Module.finrank F K = k := e.finrank_eq.trans (Module.finrank_fin_fun F)
  rw [← this]
  exact Module.finrank_pos_iff.mpr inferInstance

variable [Fintype F] [DecidableEq F]

/-- [Roth2006, (12.9), p. 377]. A strict lower bound for every threshold `d`.
Here `N = |K|`, `D = N - m + 1`, and `V` counts the words in a radius-`d-1` Hamming ball.
Subtraction is in `ℝ` since the lower bound can be negative. Roth takes `d > 0` and `m ≤ N`.
At `d = 0` the bound expresses positivity. For `m > N`, `m` is a polynomial degree cutoff
and `D` is only a lower bound on outer distance. -/
theorem minDist_gt (hm : 0 < m) (d : ℕ) :
    let V := #{w : Fin k ⊕ Fin l → F | hammingNorm w ≤ d - 1}
    (d : ℝ) * ((Fintype.card K - (m : ℝ) + 1) - (Fintype.card F : ℝ) ^ (k - l) * V) <
      (minDist (code e hl α σ m : Set (K × (Fin k ⊕ Fin l) → F))).toNat := by
  intro V
  classical
  have h₁ : (code e hl α σ 1 : Set (K × (Fin k ⊕ Fin l) → F)).Nontrivial :=
    Set.nontrivial_coe_sort.mp ((Module.finrank_pos_iff (R := F) (M := code e hl α σ 1)).mp
      (by rw [finrank_code e hl α σ (m := 1) Fintype.card_pos, mul_one]; exact dim_pos e))
  have hn : (code e hl α σ m : Set (K × (Fin k ⊕ Fin l) → F)).Nontrivial := by
    apply h₁.mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, reedSolomon_mono hm hx, rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, hdist⟩ := exists_hammingDist_eq_minDist hn
  rw [← hdist, ENat.toNat_natCast]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using hammingDist_pos.mpr hne
  let S : Finset _ := {a : K | x a ≠ y a}
  let B : Finset _ :=
    {a : K | minDist (LinearMap.range (encode e hl a) : Set (Fin k ⊕ Fin l → F)) < (d : ℕ∞)}
  have hS : Fintype.card K - m + 1 ≤ #S := Nat.cast_le.mp
    (le_minDist_iff.mp (le_minDist_reedSolomon α.injective m) x hx y hy
      (fun h => hne (congrArg _ h)))
  have hV : 0 < V := card_pos.mpr ⟨0, by simp⟩
  have hB : #B < Fintype.card F ^ (k - l) * V :=
    (card_minDist_lt e hl d).trans_lt (Nat.mul_lt_mul_of_pos_left
      (Nat.sub_one_lt hV.ne') (pow_pos Fintype.card_pos _))
  let enc := fun a => (encode e hl a).comp (σ a).toLinearMap
  have hw : d * #(S \ B) ≤ hammingDist (linearConcat enc x) (linearConcat enc y) := by
    rw [ForMathlib.hammingDist_prod_type]
    refine le_trans ?_ (sum_le_sum_of_subset (subset_univ (S \ B)))
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun a ha => ?_
    obtain ⟨haS, haB⟩ := mem_sdiff.mp ha
    have hg : (d : ℕ∞) ≤ minDist (LinearMap.range (encode e hl a) : Set (Fin k ⊕ Fin l → F)) :=
      le_of_not_gt (fun h => haB (mem_filter.mpr ⟨mem_univ _, h⟩))
    exact Nat.cast_le.mp (le_minDist_iff.mp hg _ (LinearMap.mem_range_self _ (σ a (x a))) _
      (LinearMap.mem_range_self _ (σ a (y a)))
      ((encode_injective e hl a).ne ((σ a).injective.ne (mem_filter.mp haS).2)))
  have hlt : Fintype.card K - m + 1 < #(S \ B) + Fintype.card F ^ (k - l) * V :=
    (hS.trans card_le_card_sdiff_add_card).trans_lt (Nat.add_lt_add_left hB _)
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr hw)
  rw [Nat.cast_mul]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [sub_lt_iff_lt_add]
  have hsub : (Fintype.card K : ℝ) - m ≤ ((Fintype.card K - m : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast Nat.sub_le_iff_le_add.mp (le_refl (Fintype.card K - m))
  refine (add_le_add_left hsub 1).trans_lt ?_
  exact_mod_cast hlt

-- For two binary blocks of length two, the strict inequality at d = 1 rules out distance one.
private example :
    let b := (LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2)).symm
    let C := code b (le_refl 1) (Equiv.refl _) (fun _ => LinearEquiv.refl _ _) 1
    1 < (minDist (C : Set (ZMod 2 × (Fin 1 ⊕ Fin 1) → ZMod 2))).toNat := by
  intro b C
  have h := minDist_gt b (le_refl 1) (Equiv.refl _) (fun _ => LinearEquiv.refl _ _)
    (m := 1) (by decide) 1
  norm_num [ZMod.card, hammingNorm_eq_zero, Finset.filter_eq'] at h
  exact h

include e hl in
private theorem loss_le_exp {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1 - 1 / (Fintype.card F : ℝ)) :
    let q := Fintype.card F
    let n : ℝ := k + (l : ℝ)
    let d := ⌈θ * n⌉₊
    let V := #{w : Fin k ⊕ Fin l → F | hammingNorm w ≤ d - 1}
    (q : ℝ) ^ (k - l) * V ≤
      Fintype.card K * exp (n * qaryEntropy q θ - l * log q) := by
  intro q n d V
  have hK : Fintype.card K = q ^ k := by
    simpa [q, Fintype.card_fun] using Fintype.card_congr e.toEquiv
  have hk := dim_pos e
  have hn : 0 < n := by positivity
  have hd : 0 < d := Nat.ceil_pos.mpr (mul_pos hθ hn)
  have hr : ((d - 1 : ℕ) : ℝ) ≤ θ * n := by
    rw [Nat.cast_pred hd]
    exact (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (mul_pos hθ hn).le)).le
  have : Nonempty (Fin k ⊕ Fin l) := ⟨.inl ⟨0, hk⟩⟩
  have hV : (V : ℝ) ≤ exp (n * qaryEntropy q θ) := by
    have h := card_filter_hammingDist_le_le_exp_mul_qaryEntropy
      (β := fun _ : Fin k ⊕ Fin l => F) (fun _ => rfl) 0 hθ'
      (r := d - 1) (by simpa [Fintype.card_sum, n] using hr)
    simpa only [V, n, q, Fintype.card_sum, Fintype.card_fin, Nat.cast_add,
      hammingDist_zero_left] using h
  have hq : 0 < (q : ℝ) := by exact_mod_cast Fintype.card_pos
  refine (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ (q : ℝ) ^ (k - l))).trans_eq ?_
  rw [hK, Nat.cast_pow, exp_sub, exp_natCast_mul, exp_log hq]
  rw [← mul_div_assoc]
  apply (eq_div_iff (pow_pos hq l).ne').mpr
  rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hl]

/-- Explicit finite versions of [Roth2006, (12.10)–(12.11), p. 377]. Here `R` is the
target outer rate. The dimension is rounded up, with minimum one for the endpoint `R = 0`.
Mathlib's entropy is in nats, so the exponential loss equals `q ^ (-n ε)` when
`qaryEntropy q θ / log q = 1 - k/n - ε`. The extension to `θ = 0` gives strict
positivity of the relative distance. -/
theorem rate_minDist {R θ : ℝ} (hR : 0 ≤ R) (hR' : R ≤ 1) (hθ : 0 ≤ θ)
    (hθ' : θ ≤ 1 - 1 / (Fintype.card F : ℝ)) :
    let q := Fintype.card F
    let n : ℝ := k + (l : ℝ)
    let N : ℝ := Fintype.card K
    let C : Set (K × (Fin k ⊕ Fin l) → F) := code e hl α σ (max 1 ⌈R * N⌉₊)
    k / n * R ≤ rate C ∧
      θ * (1 - R - exp (n * qaryEntropy q θ - l * log q)) <
        (minDist C).toNat / (N * n) := by
  intro q n N C
  let m := max 1 ⌈R * N⌉₊
  have hk := dim_pos e
  have hn : 0 < n := by positivity
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hm' : m ≤ Fintype.card K :=
    max_le Fintype.card_pos (Nat.ceil_le.mpr (mul_le_of_le_one_left hN.le hR'))
  constructor
  · have hcard : Fintype.card (K × (Fin k ⊕ Fin l)) = Fintype.card K * (k + l) := by
      simp [Fintype.card_prod, Fintype.card_sum]
    have hpos : 0 < Fintype.card (K × (Fin k ⊕ Fin l)) := by
      rw [hcard]
      positivity
    rw [rate_linearCode_eq_finrank_div_card hpos (code e hl α σ m),
      finrank_code e hl α σ hm', hcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_add]
    apply (le_div_iff₀ (mul_pos hN hn)).mpr
    calc
      _ = k * (R * N) := by field_simp
      _ ≤ k * (m : ℝ) := mul_le_mul_of_nonneg_left
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))) (by positivity)
  · rcases hθ.eq_or_lt with rfl | hθ
    · rw [zero_mul]
      exact div_pos (by simpa using minDist_gt e hl α σ hm 0) (mul_pos hN hn)
    let err := exp (n * qaryEntropy q θ - l * log q)
    have hmR : (m : ℝ) ≤ R * N + 1 := by
      unfold m
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (le_add_of_nonneg_left (mul_nonneg hR hN.le))
        (Nat.ceil_lt_add_one (mul_nonneg hR hN.le)).le
    by_cases h : 0 ≤ 1 - R - err
    · apply (lt_div_iff₀ (mul_pos hN hn)).mpr
      refine lt_of_le_of_lt ?_ (minDist_gt e hl α σ hm ⌈θ * n⌉₊)
      calc
        _ = θ * n * (N * (1 - R - err)) := by ring
        _ ≤ _ := by
          refine mul_le_mul (Nat.le_ceil _) ?_ (mul_nonneg hN.le h) (by positivity)
          linarith only [hmR, loss_le_exp e hl hθ hθ']
    · exact lt_of_lt_of_le (mul_neg_of_pos_of_neg hθ (lt_of_not_ge h)) (by positivity)

-- A maximizing θ may itself be the endpoint. Approximate it from the interior.
private theorem exists_rates {q : ℕ} {δ b ρ : ℝ} (hq : 2 ≤ q)
    (hb : b ≤ 1 - 1 / (q : ℝ)) (hbH : qaryEntropy q b / log q = 1 / 2)
    (hδ : 0 ≤ δ) (hδb : δ < b) (hρ : ρ < concatenatedRateBound q δ b) :
    ∃ θ ∈ Set.Ioo δ b, ∃ r ∈ Set.Ioo (1 / 2) (1 - qaryEntropy q θ / log q),
      ∃ R ∈ Set.Ioo 0 (1 - δ / θ), ρ < r * R := by
  let f := fun t => (1 - qaryEntropy q t / log q) * (1 - δ / t)
  obtain ⟨_, ⟨t, ht, rfl⟩, htρ⟩ :=
    exists_lt_of_lt_csSup ((Set.nonempty_Icc.mpr hδb.le).image f) hρ
  have hc : ContinuousAt f t := by
    rcases hδ.eq_or_lt with rfl | hδ
    · simp only [f, zero_div, sub_zero, mul_one]
      fun_prop
    · have ht0 := (hδ.trans_le ht.1).ne'
      unfold f
      fun_prop
  rw [← closure_Ioo hδb.ne] at ht
  obtain ⟨θ, hθρ, hθ⟩ := mem_closure_iff_nhds.mp ht _
    (hc.preimage_mem_nhds (Ioi_mem_nhds htρ))
  have hθ₀ := hδ.trans_lt hθ.1
  have hθH := qaryEntropy_strictMonoOn hq ⟨hθ₀.le, hθ.2.le.trans hb⟩
    ⟨hδ.trans hδb.le, hb⟩ hθ.2
  have hhalf : 1 / 2 < 1 - qaryEntropy q θ / log q := by
    have hlog := log_pos (show (1 : ℝ) < q by exact_mod_cast hq)
    have hh : qaryEntropy q θ / log q < 1 / 2 := (div_lt_div_of_pos_right hθH hlog).trans_eq hbH
    linarith
  have hpos : 0 < 1 - δ / θ := sub_pos.mpr ((div_lt_one hθ₀).mpr hθ.1)
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt hhalf ((div_lt_iff₀ hpos).mpr hθρ))
  obtain ⟨hr₀, hrρ⟩ := max_lt_iff.mp hr
  have hrpos : 0 < r := by linarith
  obtain ⟨R, hR, hR'⟩ := exists_between (max_lt hpos
    ((div_lt_iff₀' hrpos).mpr ((div_lt_iff₀ hpos).mp hrρ)))
  obtain ⟨hR₀, hRρ⟩ := max_lt_iff.mp hR
  exact ⟨θ, hθ, r, ⟨hr₀, hr'⟩, R, ⟨hR₀, hR'⟩, (div_lt_iff₀' hrpos).mp hRρ⟩

private theorem eventually_loss_lt {q : ℕ} {θ r η : ℝ} (hq : 2 ≤ q)
    (hθ : 0 < θ) (hθ' : θ ≤ 1 - 1 / (q : ℝ))
    (hr : r ∈ Set.Ioo (1 / 2) (1 - qaryEntropy q θ / log q)) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      let k := ⌈r * n⌉₊
      k < n ∧ n - k ≤ k ∧
        exp (n * qaryEntropy q θ - ((n - k : ℕ) : ℝ) * log q) < η := by
  have hlog := log_pos (show (1 : ℝ) < q by exact_mod_cast hq)
  have hr₀ : 0 < r := lt_trans (by norm_num) hr.1
  have hr₁ : r < 1 := hr.2.trans_le (sub_le_self _ (div_nonneg
    (qaryEntropy_nonneg hθ.le (hθ'.trans (sub_le_self _ (by positivity)))) hlog.le))
  have hgap : 0 < (1 - r) * log q - qaryEntropy q θ :=
    sub_pos.mpr ((div_lt_iff₀ hlog).mp (by linarith [hr.2]))
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(ht.atTop_mul_const (sub_pos.mpr hr₁)).eventually_gt_atTop 1,
    (ht.atTop_mul_const hgap).eventually_gt_atTop (log q - log η)] with n hsize herr
  let k := ⌈r * n⌉₊
  have hk : (k : ℝ) < r * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkn : k < n := (Nat.cast_lt (α := ℝ)).mp (by linarith)
  refine ⟨hkn, Nat.sub_le_iff_le_add.mpr ?_, ?_⟩
  · have hkr : r * n ≤ (k : ℝ) := Nat.le_ceil _
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_right hr.1.le (Nat.cast_nonneg (α := ℝ) n)]
  · rw [← lt_log_iff_exp_lt hη, Nat.cast_sub hkn.le]
    linarith only [herr, mul_lt_mul_of_pos_right hk hlog]

/-- The Justesen bound [Roth2006, (12.12), p. 378]. For every finite field of size `q`,
every target distance `0 ≤ δ < H_q⁻¹(1/2)` and every rate `ρ` strictly below the bound,
all sufficiently large inner lengths `n` admit a Justesen code of rate greater than `ρ`
and relative distance greater than `δ`. The block length is `n * q ^ k`, where `k` is the
inner dimension. The endpoint `H_q⁻¹(1/2)` has bound zero and can be approached from below. -/
theorem eventually_exists_code (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {δ ρ : ℝ} (hδ : 0 ≤ δ) (hδb : δ < invQaryEntropy (Fintype.card F) (1 / 2))
    (hρ : ρ < concatenatedRateBound (Fintype.card F) δ
      (invQaryEntropy (Fintype.card F) (1 / 2))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (k l : ℕ) (hl : l ≤ k) (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F K)
        (e : K ≃ₗ[F] (Fin k → F)) (m : ℕ),
        0 < l ∧ k + l = n ∧ 0 < m ∧ m ≤ Fintype.card K ∧
        let C : Set (K × (Fin k ⊕ Fin l) → F) :=
          code e hl (Equiv.refl K) (fun _ => LinearEquiv.refl F K) m
        ρ < rate C ∧ δ < (minDist C).toNat / (Fintype.card K * (n : ℝ)) := by
  classical
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨hb, hbH⟩ := (invQaryEntropy_eq_iff hq
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)).mp rfl
  obtain ⟨θ, hθ, r, hr, R, hR, hrate⟩ := exists_rates hq hb.2 hbH hδ hδb hρ
  have hθ₀ := hδ.trans_lt hθ.1
  have hθ' := hθ.2.le.trans hb.2
  have hR' := hR.2.le.trans (sub_le_self _ (div_nonneg hδ hθ₀.le))
  have hη : 0 < 1 - R - δ / θ := by linarith [hR.2]
  filter_upwards [eventually_loss_lt hq hθ₀ hθ' hr hη] with n hn
  let k := ⌈r * n⌉₊
  let l := n - k
  obtain ⟨hk, hl, herr⟩ := hn
  have hl₀ : 0 < l := Nat.sub_pos_of_lt hk
  have hk₀ : 0 < k := hl₀.trans_le hl
  have hkl : k + l = n := Nat.add_sub_of_le hk.le
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (hk₀.trans hk)
  let : NeZero k := ⟨hk₀.ne'⟩
  let : Fact (ringChar F).Prime := ⟨CharP.prime_ringChar F⟩
  let K := FiniteField.Extension F (ringChar F) k
  let := Fintype.ofFinite K
  let e :=
    (Module.finBasisOfFinrankEq F K (FiniteField.finrank_extension F (ringChar F) k)).equivFun
  have hc := rate_minDist e hl (Equiv.refl K) (fun _ => LinearEquiv.refl F K)
    hR.1.le hR' hθ₀.le hθ'
  refine ⟨k, l, hl, K, inferInstance, inferInstance, inferInstance, e,
    max 1 ⌈R * Fintype.card K⌉₊, hl₀, hkl, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
    max_le Fintype.card_pos (Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) hR')), ?_⟩
  rw [← Nat.cast_add, hkl] at hc
  refine ⟨hrate.trans_le ((mul_le_mul_of_nonneg_right
    ((le_div_iff₀ hn₀).mpr (Nat.le_ceil _)) hR.1.le).trans hc.1), ?_⟩
  refine lt_trans ?_ hc.2
  rw [← div_lt_iff₀' hθ₀]
  linarith only [herr]

end Cslib.Code.Justesen
