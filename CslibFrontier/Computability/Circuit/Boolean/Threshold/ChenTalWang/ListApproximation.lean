/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.PolynomialHashSampler
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Tactic.LinarithCast
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Low-degree list approximation of `1hotSUM` (Chen–Tal–Wang, Lemma 5.1, without running times)

The function `1hotSUM : {0,1}^m → 𝔽₂^(m+1)` maps `x` to the indicator vector of its Hamming weight.
[Chen, Tal, Wang, Lemma 5.1][ChenTalWang2026] gives, for `m = O(n^(2.5-ε))`, a family of
polynomials `P_{r,a}` of degree at most `n^(1-ε/6)`, indexed by at most `2^(n^(ε/100))` seeds `r`
and at most `n^(10 log n)` advice strings `a`, such that on every subcube `X` with at most
`n^(2-ε/2)` free coordinates and for every seed `r` some advice `a(X,r)` makes `P_{r,a(X,r)}`
agree with `1hotSUM` on each `x ∈ X` except with probability `2^(-n^(ε/500))` over `r`.

This file assembles the pieces of the proof:

* `listApproxPoly`: the layer recursion `layerPoly` over the layers sampled by the polynomial hash
  (`polyHashLayer`), with the advice coded as a vector in `Fin (K + 1) → Fin (4m + 1)`;
* `dens_listApproxPoly_ne_le`: the explicit error bound for all parameters;
* `eventually_exists_oneHotSum_listApprox`: the parameters of the paper. This is a named step, not
  Lemma 5.1 itself: the lemma also bounds the time to output the polynomials and to compute the
  advice; those running-time clauses are formalized in
  `CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.AlgorithmicListApprox`.

The proof uses `2 (⌊log₂ n⌋ + 1) + 1` layers (the paper: `2 log n + 1`), coordinates of the hash
field of size `2^L` with `L = 3 (⌊log₂ n⌋ + 1)`, independence `2 ⌊n^(ε/200)⌋₊`, and
advice entries in `[-2m, 2m]` (the paper: `|a_i| ≤ n^2.5`).

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.encodeAdvice`
* `Cslib.Circuits.Boolean.ChenTalWang.listApproxPoly`

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.totalDegree_listApproxPoly_le`
* `Cslib.Circuits.Boolean.ChenTalWang.dens_listApproxPoly_ne_le`
* `Cslib.Circuits.Boolean.ChenTalWang.eventually_exists_oneHotSum_listApprox`

## References

* [L. Chen, A. Tal, Y. Wang, *ECCC TR26-039*, Lemma 5.1][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset MvPolynomial Filter Cslib.BitString Cslib.BitString.PartialAssignment

variable {F : Type*} [Fintype F] {m : ℕ}

/-- Decoding of an advice vector: entry `k ≤ K` is the code `a k ∈ [0, 4m]` shifted to
`[-2m, 2m]`; entries beyond `K` are not read. -/
private def decodeAdvice (K : ℕ) (a : Fin (K + 1) → Fin (4 * m + 1)) (k : ℕ) : ℤ :=
  if h : k < K + 1 then ((a ⟨k, h⟩ : ℕ) : ℤ) - 2 * m else 0

/-- The advice vector of the subcube `ρ`: the codes of `subcubeAdvice layer ρ K k`, `k ≤ K`. -/
def encodeAdvice (layer : ℕ → Finset (Fin m)) (ρ : PartialAssignment (Fin m)) (K : ℕ) :
    Fin (K + 1) → Fin (4 * m + 1) := fun k =>
  ⟨(subcubeAdvice layer ρ K k + 2 * m).toNat, by
    have := abs_le.mp (abs_subcubeAdvice_le layer ρ K k)
    omega⟩

private theorem decodeAdvice_encodeAdvice (layer : ℕ → Finset (Fin m))
    (ρ : PartialAssignment (Fin m)) (K : ℕ) {k : ℕ} (hk : k ≤ K) :
    decodeAdvice K (encodeAdvice layer ρ K) k = subcubeAdvice layer ρ K k := by
  have := abs_le.mp (abs_subcubeAdvice_le layer ρ K k)
  have hk' : k < K + 1 := by omega
  simp only [decodeAdvice, encodeAdvice, hk', ↓reduceDIte]
  omega

variable [Field F] [DecidableEq F]

/-- The polynomial `P_{c,a}` for output coordinate `s`: the layer recursion over the layers
sampled by the polynomial hash with seed `c`, reading the decoded advice `a`. -/
noncomputable def listApproxPoly (L r K w : ℕ) (hm : m ≤ Fintype.card F) (c : Fin (2 * r) → F)
    (a : Fin (K + 1) → Fin (4 * m + 1)) (s : Fin (m + 1)) : MvPolynomial (Fin m) (ZMod 2) :=
  layerPoly (polyHashLayer L r hm c) (decodeAdvice K a) w K K s

theorem totalDegree_listApproxPoly_le (L r K w : ℕ) (hm : m ≤ Fintype.card F)
    (c : Fin (2 * r) → F) (a : Fin (K + 1) → Fin (4 * m + 1)) (s : Fin (m + 1)) :
    (listApproxPoly L r K w hm c a s).totalDegree ≤ (K + 1) * (2 * w) :=
  totalDegree_layerPoly_le _ _ _ _ _ _

open Classical in
/-- Explicit error bound: with the advice `encodeAdvice … ρ K`, the fraction of seeds `c` for which
`P_{c,a}(x)` differs from `1hotSUM(x)` in some coordinate is at most
`(K + 1) · r · (r² · max(|free ρ|, 1) / (w/3)²)^r`. -/
theorem dens_listApproxPoly_ne_le (L r K : ℕ) (hF : Fintype.card F = 2 ^ L) (hKL : K ≤ L)
    (hr : 1 ≤ r) (hm : m ≤ Fintype.card F) (ρ : PartialAssignment (Fin m)) (x : BitString m)
    (hx : ρ.Agrees x) (w : ℕ) (hw : 0 < w) (hμ : (#ρ.free : ℝ) / 2 ^ K ≤ 2 * w / 3) :
    (dens {c : Fin (2 * r) → F | ∃ s : Fin (m + 1), eval (fun i => bitVal (ZMod 2) (x i))
        (listApproxPoly L r K w hm c (encodeAdvice (polyHashLayer L r hm c) ρ K) s)
          ≠ if weight x = s then 1 else 0} : ℝ) ≤
      (K + 1) * (r * (r ^ 2 * max (#ρ.free : ℝ) 1 / ((w : ℝ) / 3) ^ 2) ^ r) := by
  refine le_trans ?_ (dens_polyHashLayerPoly_ne_le L r K hF hKL hr hm ρ x hx w hw hμ)
  refine NNRat.cast_le.mpr (dens_le_dens fun c hc => ?_)
  simp only [mem_filter, mem_univ, true_and] at hc ⊢
  obtain ⟨s, hs⟩ := hc
  refine ⟨s, ?_⟩
  rwa [listApproxPoly, layerPoly_congr _ w K
    (fun k hk => decodeAdvice_encodeAdvice _ ρ K hk)] at hs

open Classical in
/-- **Low-degree list approximation of `1hotSUM`, existential (non-algorithmic) core.** This proves
the combinatorial and polynomial-degree clauses of [Chen, Tal, Wang, Lemma 5.1][ChenTalWang2026];
an intermediate native `MultiTapeTM` algorithmic step toward `#16252` — outputting the collection
`{P_{r,a}}` in deterministic `MultiTapeTM` time `O(2^(n^(1-ε/6)))` and computing the subcube
advice `a(X,r)` in deterministic polynomial time — is provided in
`Cslib.Circuits.Boolean.ChenTalWang.exists_algorithmic_oneHotSum_listApprox`
(`AlgorithmicListApprox.lean`), prior to standalone results-inventory registration. What is proved
here are the parameters of the paper (`log` read as `log₂`): for `0 < ε < 4`, every `C`, all large
`n` and every `m ≤ C · n^(2.5-ε)`, there are a nonempty seed set of size at most `2^(n^(ε/100))`,
an advice set of size at most `n^(10 log₂ n)` and polynomials of degree at most `n^(1-ε/6)` such
that, on every subcube with at most `n^(2-ε/2)` free coordinates, a seed-dependent advice gets
every output coordinate right for all but a `2^(-n^(ε/500))` fraction of the seeds. -/
theorem eventually_exists_oneHotSum_listApprox {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 4) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ C * (n : ℝ) ^ (5 / 2 - ε) →
      ∃ (Seed Advice : Type) (_ : Fintype Seed) (_ : Nonempty Seed) (_ : Fintype Advice)
        (P : Seed → Advice → Fin (m + 1) → MvPolynomial (Fin m) (ZMod 2)),
        (Fintype.card Seed : ℝ) ≤ 2 ^ ((n : ℝ) ^ (ε / 100)) ∧
        (Fintype.card Advice : ℝ) ≤ (n : ℝ) ^ (10 * Real.logb 2 n) ∧
        (∀ c a s, ((P c a s).totalDegree : ℝ) ≤ (n : ℝ) ^ (1 - ε / 6)) ∧
        ∀ ρ : PartialAssignment (Fin m), (#ρ.free : ℝ) ≤ (n : ℝ) ^ (2 - ε / 2) →
          ∃ adv : Seed → Advice, ∀ x : BitString m, ρ.Agrees x →
            (dens {c | ∃ s : Fin (m + 1), eval (fun i => bitVal (ZMod 2) (x i)) (P c (adv c) s)
                ≠ if weight x = s then 1 else 0} : ℝ) ≤ 2 ^ (-(n : ℝ) ^ (ε / 500)) := by
  have hT := tendsto_natCast_atTop_atTop (R := ℝ)
  have e2 : ∀ᶠ X : ℝ in atTop, 4 * C * X ^ (5 / 2 - ε) + 1 ≤ X ^ ((3 : ℕ) : ℝ) :=
    Real.eventually_mul_rpow_add_le_rpow (by cast_linarith) (by norm_num) _ _
  have e3 : ∀ᶠ X : ℝ in atTop, Real.logb 2 X ≤ 108⁻¹ * X ^ (ε / 200) :=
    Real.eventually_logb_le_mul_rpow (by norm_num) (by positivity) (by norm_num)
  have e6 : ∀ᶠ X : ℝ in atTop, 1 * X ^ (ε / 500) + 1 ≤ X ^ (ε / 200) :=
    Real.eventually_mul_rpow_add_le_rpow (by linarith) (by positivity) _ _
  filter_upwards [hT.eventually e2, hT.eventually e3, hT.eventually e6, eventually_ge_atTop 8]
    with n h2 h3 h6 h8 m hmC
  set X : ℝ := (n : ℝ) with hX
  rw [Real.rpow_natCast] at h2
  have hX8 : (8 : ℝ) ≤ X := hX ▸ by exact_mod_cast h8
  have hX1 : 1 ≤ X := by linarith
  have hk3 : (3 : ℝ) ≤ Nat.log 2 n := by exact_mod_cast Nat.le_log_of_pow_le one_lt_two h8
  have hkℓ : (Nat.log 2 n : ℝ) ≤ Real.logb 2 X := hX ▸ Real.natLog_le_logb n 2
  have hn2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  obtain ⟨K, hK⟩ : ∃ K, K = (Nat.log 2 n + 1) * 2 := ⟨_, rfl⟩
  have hK1 : (K : ℝ) = (Nat.log 2 n + 1) * 2 := by exact_mod_cast hK
  obtain ⟨L, hL⟩ : ∃ L, L = (Nat.log 2 n + 1) * 3 := ⟨_, rfl⟩
  have h4m : 4 * (m : ℝ) + 1 ≤ X ^ 3 := by nlinarith
  have hmL : m < 2 ^ L := by
    rw [hL, pow_mul]
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hn2.le 3)
    exact_mod_cast (show (m : ℝ) < (n : ℝ) ^ 3 by linarith)
  set A := X ^ (ε / 200) with hA
  obtain ⟨r, hr⟩ : ∃ r, r = ⌊A⌋₊ := ⟨_, rfl⟩
  have hr_le : (r : ℝ) ≤ A := hr ▸ Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  have hr_gt : A < r + 1 := hr ▸ Nat.lt_floor_add_one _
  have hr1 : 1 ≤ r := hr ▸ (Nat.one_le_floor_iff _).mpr (hA ▸ Real.one_le_rpow hX1 (by positivity))
  set D := X ^ (1 - ε / 6) with hD
  have hD0 : 0 ≤ D := hD ▸ Real.rpow_nonneg (by linarith) _
  have hAD : A ≤ D := hA ▸ hD ▸ Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  obtain ⟨w, hw⟩ : ∃ w, w = ⌊D / (2 * ((K : ℝ) + 1))⌋₊ := ⟨_, rfl⟩
  have hw3 : (3 : ℝ) ≤ w := hw ▸ by
    exact_mod_cast Nat.le_floor ((le_div_iff₀ (by positivity)).2 (by cast_linarith))
  have hw4 : D ≤ 4 * ((K : ℝ) + 1) * w := by
    have := (div_lt_iff₀ (by positivity)).1 (hw ▸ Nat.lt_floor_add_one (D / (2 * ((K : ℝ) + 1))))
    nlinarith
  obtain ⟨F, _, _, hF⟩ : ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = 2 ^ L :=
    ⟨GaloisField 2 L, inferInstance, Fintype.ofFinite _, by
      rw [Fintype.card_eq_nat_card, GaloisField.card 2 L (by omega)]⟩
  have hm : m ≤ Fintype.card F := hF ▸ hmL.le
  have hAA : X ^ (ε / 100) = A * A := by
    rw [hA, ← Real.rpow_add (by linarith)]
    ring_nf
  refine ⟨Fin (2 * r) → F, Fin (K + 1) → Fin (4 * m + 1), inferInstance, inferInstance,
    inferInstance, listApproxPoly L r K w hm, ?_, ?_, ?_, ?_⟩
  · -- seeds: `2rL ≤ A² = n^(ε/100)`
    rw [Fintype.card_fun, Fintype.card_fin, hF, ← pow_mul, hL, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast, hAA]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    cast_nlinarith [mul_le_mul_of_nonneg_left hr_le (by positivity : (0 : ℝ) ≤ Nat.log 2 n + 1)]
  · -- advice: `(4m + 1)^(K+1) ≤ n^(3(K+1)) ≤ n^(10 log₂ n)`
    push_cast [Fintype.card_fun, Fintype.card_fin]
    calc (4 * (m : ℝ) + 1) ^ (K + 1) ≤ (X ^ 3) ^ (K + 1) := pow_le_pow_left₀ (by positivity) h4m _
      _ = X ^ (((3 * (K + 1) : ℕ)) : ℝ) := by rw [Real.rpow_natCast, pow_mul]
      _ ≤ X ^ (10 * Real.logb 2 X) := Real.rpow_le_rpow_of_exponent_le hX1 (by cast_linarith)
  · -- degree: `(K+1) · 2w ≤ D = n^(1-ε/6)`
    intro c a s
    refine (Nat.cast_le.mpr (totalDegree_listApproxPoly_le L r K w hm c a s)).trans ?_
    have := (le_div_iff₀ (by positivity)).1 (hw ▸ Nat.floor_le (div_nonneg hD0 (by positivity)))
    cast_linarith
  · -- error: the subcube condition, then the ratio `r² M/(w/3)² ≤ 1/8`
    intro ρ hρ
    refine ⟨fun c => encodeAdvice (polyHashLayer L r hm c) ρ K, fun x hx => ?_⟩
    have hX2 : X ^ (2 - ε / 2) ≤ (2 : ℝ) ^ K := by
      rw [hK, pow_mul, ← Real.rpow_natCast (_ ^ _)]
      refine (Real.rpow_le_rpow_of_exponent_le hX1 (show 2 - ε / 2 ≤ ((2 : ℕ) : ℝ) by
        cast_linarith)).trans (Real.rpow_le_rpow (by linarith) ?_ (by norm_num))
      exact hX ▸ (by exact_mod_cast hn2.le : (n : ℝ) ≤ 2 ^ (Nat.log 2 n + 1))
    have hμ : (#ρ.free : ℝ) / 2 ^ K ≤ 2 * w / 3 := by
      rw [div_le_iff₀ (by positivity)]
      exact (hρ.trans hX2).trans (le_mul_of_one_le_left (by positivity) (by linarith))
    refine (dens_listApproxPoly_ne_le L r K hF (by omega) hr1 hm ρ x hx w (by exact_mod_cast
      (by linarith : (0 : ℝ) < w)) hμ).trans ?_
    have hDD : A * A * X ^ (2 - ε / 2) * (A * A) ≤ D ^ 2 := by
      rw [hD, hA, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
        ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by cast_linarith)
    have hM := max_le hρ (Real.one_le_rpow hX1 (by linarith) : (1 : ℝ) ≤ X ^ (2 - ε / 2))
    have hrM := mul_le_mul (mul_self_le_mul_self (Nat.cast_nonneg r) hr_le) hM
      (le_max_of_le_right zero_le_one) (by positivity)
    have hGK := mul_self_le_mul_self (by positivity) (show 36 * ((K : ℝ) + 1) ≤ A by linarith)
    have hDw := mul_self_le_mul_self hD0 hw4
    have hR : (r : ℝ) ^ 2 * max (#ρ.free : ℝ) 1 / ((w : ℝ) / 3) ^ 2 ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul hGK hrM
        (mul_nonneg (mul_self_nonneg _) (le_max_of_le_right zero_le_one)) (mul_self_nonneg A),
        pow_pos (by positivity : (0 : ℝ) < K + 1) 2]
    have h2r : (r : ℝ) + 1 ≤ 2 ^ r := by exact_mod_cast r.lt_two_pow_self
    calc ((K : ℝ) + 1) * (r * ((r : ℝ) ^ 2 * max (#ρ.free : ℝ) 1 / ((w : ℝ) / 3) ^ 2) ^ r)
        ≤ 2 ^ r * (2 ^ r * (1 / 8) ^ r) := by gcongr <;> linarith
      _ = 2 ^ (-(r : ℝ)) := by
          rw [← mul_pow, ← mul_pow, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
          norm_num
      _ ≤ 2 ^ (-X ^ (ε / 500)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Cslib.Circuits.Boolean.ChenTalWang
