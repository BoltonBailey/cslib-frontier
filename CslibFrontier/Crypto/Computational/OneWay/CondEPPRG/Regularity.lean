/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Regularity buckets and fiber resampling for conditional entropy-preserving PRGs

Regularity-bucket pigeonhole lemma, fiber resampling invariance, dense-bucket image-mass bound, and
asymptotic regularity gap for one-way functions
([Liu and Pass, Lemma 5.2 and Claim 3, §5.3, p. 15 of arXiv:2009.11514v1][LiuPass2020]).
-/

public section

namespace Cslib.Crypto

open Probability Probability.PMF BitString Filter Turing.MultiTapeTM
open scoped NNReal ENNReal

section Regularity

variable {n : ℕ} {Image : Type*}

/-- Logarithmic fiber size $\lfloor \log_2 |f^{-1}(f(x))| \rfloor \in \mathrm{Fin}\; (n + 1)$. -/
@[expose] noncomputable def fiberLogIndex (f : BitString n → Image) (x : BitString n) :
    Fin (n + 1) :=
  open Classical in
  ⟨Nat.log 2 (Nat.card {x' : BitString n // f x' = f x}),
    Nat.lt_succ_of_le <| (Nat.log_mono_right <| Nat.card_eq_fintype_card.trans_le <|
      (Fintype.card_subtype_le (fun x' : BitString n => f x' = f x)).trans_eq <|
        Fintype.card_fun.trans <| congrArg₂ (· ^ ·) Fintype.card_bool (Fintype.card_fin n)
      ).trans_eq (Nat.log_pow Nat.one_lt_two n)⟩

/-- The $r$-th regularity bucket $S_{n, r} = \{x : \lfloor \log_2 |f^{-1}(f(x))| \rfloor = r\}$
([Liu and Pass, Proof of Lemma 5.2, §5.3, p. 15 of arXiv:2009.11514v1][LiuPass2020]). -/
@[expose] noncomputable def regularityBucket (f : BitString n → Image) (r : Fin (n + 1)) :
    Finset (BitString n) :=
  Finset.univ.filter fun x => fiberLogIndex f x = r

/-- Membership in `regularityBucket f r` holds iff `fiberLogIndex f x = r`. -/
@[simp]
theorem mem_regularityBucket (f : BitString n → Image) (r : Fin (n + 1)) (x : BitString n) :
    x ∈ regularityBucket f r ↔ fiberLogIndex f x = r := by
  simp only [regularityBucket, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every input $x$ in `regularityBucket f r` has fiber cardinality in $[2^r, 2^{r + 1})$. -/
theorem card_fiber_of_mem_regularityBucket (f : BitString n → Image) (r : Fin (n + 1))
    {x : BitString n} (hx : x ∈ regularityBucket f r) :
    2 ^ r.val ≤ Nat.card {x' : BitString n // f x' = f x} ∧
      Nat.card {x' : BitString n // f x' = f x} < 2 ^ (r.val + 1) := by
  classical
  have hfib : Nat.log 2 (Nat.card {x' : BitString n // f x' = f x}) = r.val :=
    congrArg Fin.val ((mem_regularityBucket f r x).mp hx)
  have : Nonempty {x' : BitString n // f x' = f x} := ⟨⟨x, rfl⟩⟩
  rw [← hfib]
  exact ⟨Nat.pow_log_le_self 2 Nat.card_pos.ne', Nat.lt_pow_succ_log_self Nat.one_lt_two _⟩

/-- `regularityBucket f r` is a union of full fibers of `f`. -/
theorem mem_regularityBucket_of_eq (f : BitString n → Image) (r : Fin (n + 1))
    {x x' : BitString n} (heq : f x' = f x) :
    x' ∈ regularityBucket f r ↔ x ∈ regularityBucket f r := by
  simp only [mem_regularityBucket, Fin.ext_iff, fiberLogIndex, heq]

/-- **[Liu and Pass, Lemma 5.2 and Claim 3, §5.3, p. 15 of arXiv:2009.11514v1][LiuPass2020]:
Existence of a dense regularity bucket.** -/
theorem exists_regularity_bucket (f : BitString n → Image) :
    ∃ r : Fin (n + 1),
      (regularityBucket f r).Nonempty ∧
      2 ^ n ≤ (n + 1) * (regularityBucket f r).card ∧
      ∀ x ∈ regularityBucket f r,
        2 ^ r.val ≤ Nat.card {x' : BitString n // f x' = f x} ∧
          Nat.card {x' : BitString n // f x' = f x} < 2 ^ (r.val + 1) := by
  classical
  have hsum : ∑ r : Fin (n + 1), (regularityBucket f r).card = 2 ^ n := by
    simpa only [regularityBucket, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] using (Finset.card_eq_sum_card_fiberwise
        (f := fiberLogIndex f) (s := Finset.univ) (t := Finset.univ)
        fun _ _ => Finset.mem_univ _).symm
  obtain ⟨r, -, hr⟩ : ∃ r ∈ (Finset.univ : Finset (Fin (n + 1))),
      2 ^ n ≤ (n + 1) * (regularityBucket f r).card := by
    by_contra! hlt
    have hlt' := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ hlt
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hlt'
    exact hlt'.false
  exact ⟨r, Finset.card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hr)), hr,
    fun _ hx => card_fiber_of_mem_regularityBucket f r hx⟩

/-- Resampling uniformly from the fiber of a uniform draw in `regularityBucket f r` preserves it. -/
theorem bind_regularityBucket_fiber_eq [DecidableEq Image] (f : BitString n → Image)
    (r : Fin (n + 1)) (hS : (regularityBucket f r).Nonempty) :
    haveI (x₀ : BitString n) : Nonempty {x : BitString n // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
    (PMF.uniformOfFinset (regularityBucket f r) hS).bind
      (fun x₀ => (PMF.uniformOfFintype {x : BitString n // f x = f x₀}).map Subtype.val) =
      PMF.uniformOfFinset (regularityBucket f r) hS := by
  classical
  have (x₀ : BitString n) : Nonempty {x : BitString n // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
  ext z
  have : Nonempty {x : BitString n // f x = f z} := ⟨⟨z, rfl⟩⟩
  have hmap (x₀ : BitString n) :
      ((PMF.uniformOfFintype {x : BitString n // f x = f x₀}).map Subtype.val) z =
        if f z = f x₀ then (Fintype.card {x : BitString n // f x = f z} : ℝ≥0∞)⁻¹ else 0 := by
    split_ifs with hfz
    · rw [map_apply_of_injective _ Subtype.val_injective ⟨z, hfz⟩, PMF.uniformOfFintype_apply]
      exact congrArg (fun m : ℕ => (m : ℝ≥0∞)⁻¹)
        (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by rw [hfz]))
    · exact PMF.map_apply_eq_zero_of_forall_ne _ fun b _ h => hfz (h ▸ b.property)
  rw [PMF.bind_apply, tsum_fintype]
  simp_rw [hmap, PMF.uniformOfFinset_apply]
  refine (Finset.sum_congr rfl fun x₀ _ => show _ = if f x₀ = f z then
      (if z ∈ regularityBucket f r then ((regularityBucket f r).card : ℝ≥0∞)⁻¹ else 0) *
        (Fintype.card {x : BitString n // f x = f z} : ℝ≥0∞)⁻¹ else 0 by
    by_cases hfx : f x₀ = f z
    · simp only [hfx, ↓reduceIte, mem_regularityBucket_of_eq f r hfx]
    · simp only [hfx, Ne.symm hfx, ↓reduceIte, mul_zero]).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_left_comm, ← Fintype.card_subtype,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    mul_one]
  congr 1

/-- Averaging `Φ` over `x₀ ← regularityBucket f r` and its fiber matches averaging over `S`. -/
theorem sum_regularityBucket_fiber_eq [DecidableEq Image] (f : BitString n → Image)
    (r : Fin (n + 1)) (hS : (regularityBucket f r).Nonempty) (Φ : BitString n → ℝ) :
    haveI (x₀ : BitString n) : Nonempty {x : BitString n // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
    ∑ x₀ : BitString n, (PMF.uniformOfFinset (regularityBucket f r) hS x₀).toReal *
      ∑ x : {x : BitString n // f x = f x₀},
        (PMF.uniformOfFintype {x : BitString n // f x = f x₀} x).toReal * Φ x.val =
      ∑ x : BitString n, (PMF.uniformOfFinset (regularityBucket f r) hS x).toReal * Φ x := by
  have (x₀ : BitString n) : Nonempty {x : BitString n // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
  conv_lhs =>
    arg 2
    ext x₀
    rw [← sum_map_mul (PMF.uniformOfFintype {x : BitString n // f x = f x₀}) Subtype.val Φ]
  rw [← sum_bind_mul, bind_regularityBucket_fiber_eq]

/-- Pointwise image probability bound on a dense regularity bucket $S_{n, r}$. -/
theorem mass_map_regularityBucket_le (f : BitString n → Image) (r : Fin (n + 1))
    (hS : (regularityBucket f r).Nonempty)
    (hdense : 2 ^ n ≤ (n + 1) * (regularityBucket f r).card) (y : Image) :
    (((PMF.uniformOfFinset (regularityBucket f r) hS).map f) y).toReal ≤
      (2 * (n + 1 : ℝ) * (2 : ℝ) ^ r.val) / (2 : ℝ) ^ n := by
  classical
  let S := regularityBucket f r
  have hcard_le : (S.filter fun x => f x = y).card ≤ 2 * 2 ^ r.val := by
    rcases (S.filter fun x => f x = y).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · simp [hemp]
    · have hlt := (card_fiber_of_mem_regularityBucket f r (Finset.mem_filter.mp hx₀).1).2
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, pow_succ'] at hlt
      exact (Finset.card_le_card fun _ hx => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans
          (Finset.mem_filter.mp hx₀).2.symm⟩).trans hlt.le
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    toOuterMeasure_uniformOfFinset_toReal S hS (f ⁻¹' {y}),
    div_le_div_iff₀ (Nat.cast_pos.mpr hS.card_pos) (by positivity)]
  calc ((S.filter fun x => f x = y).card : ℝ) * (2 : ℝ) ^ n
      ≤ (2 * (2 : ℝ) ^ r.val) * ((n + 1 : ℝ) * S.card) := by gcongr <;> assumption_mod_cast
    _ = _ := by ring

end Regularity

private theorem uniformOfFintype_bitString_toReal (k : ℕ) (x : BitString k) :
    (PMF.uniformOfFintype (BitString k) x).toReal = ((2 : ℝ) ^ k)⁻¹ := by
  rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  ennreal_to_real
  push_cast
  rfl

/-- For any fixed-output-length OWF `g` and dense regularity indices `r(k)`, eventually
`r(k) + D * Nat.log 2 k ≤ k`. -/
theorem eventually_regularity_gap {g : List Bool → List Bool} (hg : OneWay g)
    {imgLen : ℕ → ℕ} (himgLen : ∀ x, (g x).length = imgLen x.length)
    (r : ∀ k, Fin (k + 1))
    (hdense : ∀ k, 2 ^ k ≤ (k + 1) *
      (regularityBucket (fun x : BitString k => ofList (imgLen k) (g (List.ofFn x))) (r k)).card)
    (D : ℕ) :
    ∀ᶠ k : ℕ in atTop, (r k).val + D * Nat.log 2 k ≤ k := by
  classical
  let triv : Inverter := fun k _ => BitString.sampleList k
  have hneg := (hg.inversion_negligible triv
    (ComputableInPolyTime.fst encUnary encBits).sampleList).eventually_le_inv_polynomial
      (p := fun k => (k + 1) ^ (D + 1)) (by fun_prop) (fun k => by positivity)
  filter_upwards [hneg, eventually_ge_atTop 2] with k hk hk2
  let f (x : BitString k) : BitString (imgLen k) := ofList (imgLen k) (g (List.ofFn x))
  let S := regularityBucket f (r k)
  have hS : S.Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) (hdense k)))
  have hof (z : BitString k) : List.ofFn (f z) = g (List.ofFn z) :=
    ofFn_ofList (by simp only [himgLen, List.length_ofFn])
  let fib (x : BitString k) : ℝ := (Nat.card {x' : BitString k // f x' = f x} : ℝ) / (2 : ℝ) ^ k
  have heval : (Game.succProbability (ProbComp.eval (inversionGame g triv k)) : ℝ) =
      ∑ x : BitString k, (PMF.uniformOfFintype (BitString k) x).toReal * fib x := by
    rw [Game.coe_succProbability]
    simp only [pmf_norm, inversionGame, inversionExperiment, triv, fib, BitString.eval_sampleList,
      BitString.uniformList, bind_apply_toReal, PMF.pure_apply, uniformOfFintype_bitString_toReal,
      beq_eq_decide, ← hof, List.ofFn_inj, ← Finset.mul_sum, div_eq_inv_mul]
    congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, apply_ite ENNReal.toReal,
      ENNReal.toReal_one, ENNReal.toReal_zero, eq_comm (a := true), decide_eq_true_eq,
      Finset.sum_boole]
  have hlower : (2 : ℝ) ^ (r k).val / (2 : ℝ) ^ k ≤
      ∑ x : BitString k, (PMF.uniformOfFinset S hS x).toReal * fib x := by
    rw [← one_mul ((2 : ℝ) ^ (r k).val / _), ← PMF.sum_toReal (PMF.uniformOfFinset S hS),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ S
    · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (by exact_mod_cast (card_fiber_of_mem_regularityBucket f (r k) hx).1) (by positivity))
        ENNReal.toReal_nonneg
    · simp [PMF.uniformOfFinset_apply, hx]
  have htriv : (2 : ℝ) ^ (r k).val / ((k + 1 : ℝ) * (2 : ℝ) ^ k) ≤ 1 / (k + 1 : ℝ) ^ (D + 1) := by
    refine le_trans ?_ (by simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hk)
    rw [heval, mul_comm (k + 1 : ℝ), ← div_div, div_le_iff₀ (by positivity), mul_comm]
    exact hlower.trans <| by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
      exact sum_uniformOfFinset_le_mul_uniformOfFintype hS
        (by simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hdense k)
        fib fun _ => by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ', mul_left_comm] at htriv
  have hpow_log : 2 ^ (D * Nat.log 2 k) ≤ (k + 1) ^ D := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left ((Nat.pow_log_le_self 2 (by omega)).trans (by omega)) D
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp <| (pow_add 2 _ _).symm ▸
    (Nat.mul_le_mul_left _ hpow_log).trans
      (by exact_mod_cast le_of_mul_le_mul_left htriv (by positivity))

end Cslib.Crypto
