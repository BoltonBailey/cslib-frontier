/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Computability.Communication.GapHamming.GapOrth
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interactive Gap-Hamming Distance Lower Bounds (`Ω(N)` and Parametric `Ω(N² / g²)`)

This module defines the partial **Gap-Hamming Distance** relation `GapHammingRel` and proves the
unrestricted interactive public-coin lower bounds:

* `R_{1/3}(GHD_N) = Ω(N)` (`PublicCoin.le_mul_ecomplexity_gapHamming_add`), by reducing
  `GAPORT_{N / 2500}` to two amplified calls of `GHD_{N, √N}` via the unified `repeatPad` map
  (repeating each coordinate `2048` times, appending `s = 384 ⌊√n⌋` shift bits, and alternating
  tail padding);
* `R_{1/3}(GHD_{N, g}) = Ω(N² / g²)` for `√N ≤ g` (`PublicCoin.gapHamming_parametric_lower_bound`)
  and `Ω(N / t²)` at normalized gap `g = t √N`
  (`PublicCoin.gapHamming_normalized_gap_lower_bound`), by reducing `GHD_{⌊N / k⌋, √⌊N / k⌋}` to
  `GHD_{N, g}` via the `s = 0` specialization of `repeatPad` with `k = ⌈4 g² / N⌉`.

This module intentionally does not import `CslibFrontier.Computability.Streaming.*` so pure
communication-complexity clients (such as `GapHammingCompletions`) depend only on the
communication layer.

## Main definitions

* `Cslib.Communication.GapHammingRel`: the partial Gap-Hamming Distance relation at gap `g`.

## Main results

* `Cslib.Communication.gapHammingRel_mono`: enlarging the gap relaxes `GapHammingRel`.
* `Cslib.Communication.PublicCoin.le_mul_ecomplexity_gapHamming_add`: `R_{1/3}(GHD_N) = Ω(N)`.
* `Cslib.Communication.PublicCoin.gapHamming_parametric_lower_bound`,
  `Cslib.Communication.PublicCoin.gapHamming_normalized_gap_lower_bound`: tight `Ω(N² / g²)`
  (`√N ≤ g`) and `Ω(N / t²)` parametric Gap-Hamming Distance lower bounds.

## References

* [A. Chakrabarti and O. Regev, *An Optimal Lower Bound on the Communication Complexity of
  Gap-Hamming-Distance*][ChakrabartiRegev2012]
* [T. Vidick, *A Concentration Inequality for the Overlap of a Vector on a Large Set, with
  Application to the Communication Complexity of the Gap-Hamming-Distance Problem*][Vidick2012]
* [A. A. Sherstov, *The Communication Complexity of Gap Hamming Distance*][Sherstov2012]
-/

public section

namespace Cslib.Communication

open BitString Finset MeasureTheory Probability Real
open scoped BigOperators ENNReal

/-- The **Gap-Hamming Distance relation** on `n`-bit strings with additive gap `g`: requires
output `true` when `hammingDist x y ≤ n / 2 - g`, and `false` when `n / 2 + g ≤ hammingDist x y`,
leaving inputs strictly inside the gap unconstrained. -/
@[expose] def GapHammingRel (n : ℕ) (g : ℝ) (x y : BitString n) (b : Bool) : Prop :=
  ((hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g → b = true) ∧
  ((n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) → b = false)

/-- Enlarging the gap relaxes `GapHammingRel`. -/
theorem gapHammingRel_mono {n : ℕ} {g₁ g₂ : ℝ} (hg : g₁ ≤ g₂) {x y : BitString n} {b : Bool}
    (h : GapHammingRel n g₁ x y b) : GapHammingRel n g₂ x y b :=
  ⟨fun hle => h.1 (by linarith), fun hge => h.2 (by linarith)⟩

/-- Unified repetition-and-padding map embedding `m`-bit strings into `N`-bit strings
(`k * m + s ≤ N`): repeats each bit `k` times, appends `s` copies of `shiftBit`, and pads the
remaining tail with alternating `(true, true)` / `(true, false)` (using `altTail`). Setting `s = 0`
recovers pure `k`-fold block repetition; setting `k = 2048` gives the `GapOrthRel → GapHammingRel`
padding. -/
private def repeatPad {m N : ℕ} (k s : ℕ) (shiftBit altTail : Bool)
    (x : BitString m) : BitString N := fun i =>
  if h1 : i.val < k * m then
    x ⟨i.val / k, Nat.div_lt_of_lt_mul (by omega)⟩
  else if i.val < k * m + s then
    shiftBit
  else if altTail then
    decide ((i.val - (k * m + s)) % 2 = 0)
  else
    true

/-- Exact `signInner` of `repeatPad` strings: `k * signInner x y - s + tail` with `tail ∈ {0, 1}`.
-/
private theorem signInner_repeatPad {m N k s : ℕ} (hk : 0 < k) (hfit : k * m + s ≤ N)
    (x y : BitString m) :
    let d := signInner (repeatPad (N := N) k s true false x) (repeatPad (N := N) k s false true y)
    (k : ℤ) * signInner x y - (s : ℤ) ≤ d ∧ d ≤ (k : ℤ) * signInner x y - (s : ℤ) + 1 := by
  let h : ℕ → ℤ := fun j =>
    if hj : j < m then (if x ⟨j, hj⟩ then (1 : ℤ) else -1) * (if y ⟨j, hj⟩ then 1 else -1) else 0
  let term : ℕ → ℤ := fun i =>
    if i < k * m then h (i / k)
    else if i < k * m + s then -1
    else if (i - (k * m + s)) % 2 = 0 then 1 else -1
  have hval : signInner (repeatPad (N := N) k s true false x)
      (repeatPad (N := N) k s false true y) = ∑ i ∈ range N, term i := by
    rw [signInner, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    simp only [repeatPad, term, h]
    by_cases h1 : i.val < k * m
    · simp only [h1, Nat.div_lt_of_lt_mul (by omega : i.val < k * m), ↓reduceDIte, ↓reduceIte]
    · by_cases h2 : i.val < k * m + s <;> simp [h1, h2]
  have h1 : ∀ t ≤ m, ∑ i ∈ range (k * t), term i = (k : ℤ) * ∑ j ∈ range t, h j := fun t ht => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [mul_add, mul_one, sum_range_add, ih (by omega), sum_range_succ, mul_add]
      congr 1
      rw [sum_congr (g := fun _ => h t) rfl fun r hr => by
          simp only [term, show k * t + r < k * m by nlinarith [mem_range.mp hr], ↓reduceIte,
            Nat.mul_add_div hk, Nat.div_eq_of_lt (mem_range.mp hr), add_zero],
        sum_const, card_range, nsmul_eq_mul]
  have h1' : ∑ i ∈ range (k * m), term i = (k : ℤ) * signInner x y := by
    rw [h1 m le_rfl, signInner, ← Fin.sum_univ_eq_sum_range]
    exact congrArg _ (sum_congr rfl fun j _ => dite_eq_left j.isLt)
  have h2 : ∑ i ∈ range s, term (k * m + i) = -(s : ℤ) := by
    rw [sum_congr (g := fun _ => (-1 : ℤ)) rfl fun i hi => by simp [term, mem_range.mp hi],
      sum_const, card_range, nsmul_eq_mul, mul_neg_one]
  have h3 (t : ℕ) : ∑ i ∈ range t, term (k * m + s + i) = ((t % 2 : ℕ) : ℤ) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [sum_range_succ, ih]
      dsimp only [term]
      grind
  dsimp only
  rw [hval, show N = k * m + s + (N - (k * m + s)) by omega,
    sum_range_add, sum_range_add, h1', h2, h3]
  omega

/-- Error bound for the `GapOrthRel → GapHammingRel` two-call reduction on YES inputs
(`|⟨x, y⟩| ≤ √n / 8`). -/
private theorem gapOrth_to_gapHamming_small_err {n N s : ℕ} (hfit : 2048 * n + s ≤ N)
    (hmargin : 2 * Real.sqrt N ≤ 128 * Real.sqrt n - 385) (hs_lo : 384 * (Real.sqrt n - 1) ≤ s)
    {μ1 : PublicCoin (BitString N) (BitString N) Bool}
    (hμ1 : PublicCoin.Solves μ1 (1 / 8) (GapHammingRel N (Real.sqrt N)) Set.univ Set.univ)
    {x y : BitString n} (hsmall : |(signInner x y : ℝ)| ≤ Real.sqrt n / 8) :
    let pA : BitString n → BitString N := repeatPad 2048 s true false
    let pB : BitString n → BitString N := repeatPad 2048 s false true
    let comb : Protocol (BitString N) (BitString N) Bool →
        Protocol (BitString n) (BitString n) Bool := fun p =>
      (p.comap pA pB).bind fun b₁ =>
        (p.comap (fun u => pA (fun i => !u i)) pB).map fun b₂ => !(b₁ || b₂)
    PublicCoin.errorProb (μ1.map comb)
      (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4)) x y ≤ 1 / 3 := by
  intro pA pB comb
  have hbad (u : BitString n) (hu : (signInner u y : ℝ) ≤ Real.sqrt n / 8) :
      (N : ℝ) / 2 + Real.sqrt N ≤ (hammingDist (pA u) (pB y) : ℝ) := by
    have hid := signInner_eq_card_sub_two_mul_hammingDist (pA u) (pB y)
    simp only [Fintype.card_fin] at hid
    cast_linarith [(signInner_repeatPad (k := 2048) (by omega) hfit u y).2, hu, hid]
  have h1_bad := hbad x (abs_le.mp hsmall).2
  have h2_bad := hbad (fun i => !x i)
    (by cast_linarith [signInner_not_left x y, (abs_le.mp hsmall).1])
  have hsub : comb ⁻¹'
      {p | ¬GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) x y (p.run x y)} ⊆
      {p | ¬GapHammingRel N (Real.sqrt N) (pA x) (pB y) (p.run (pA x) (pB y))} ∪
      {p | ¬GapHammingRel N (Real.sqrt N) (pA (fun i => !x i)) (pB y)
        (p.run (pA (fun i => !x i)) (pB y))} := fun p hp => by
    by_contra hboth
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hboth
    have hrun : (comb p).run x y = true := by simp [comb, hboth.1.2 h1_bad, hboth.2.2 h2_bad]
    exact hp (hrun ▸ ⟨fun _ => rfl, fun hgt => by linarith [Real.sqrt_nonneg n]⟩)
  simpa only [PublicCoin.errorProb, PMF.errorProb, PMF.toOuterMeasure_map_apply] using
    (PMF.toOuterMeasure_toReal_le_add μ1 hsub).trans
      ((add_le_add (hμ1 (pA x) trivial (pB y) trivial)
        (hμ1 (pA (fun i => !x i)) trivial (pB y) trivial)).trans (by norm_num))

/-- Error bound for the `GapOrthRel → GapHammingRel` two-call reduction on NO inputs
(`√n / 4 < |⟨x, y⟩|`). -/
private theorem gapOrth_to_gapHamming_big_err {n N s : ℕ} (hfit : 2048 * n + s ≤ N)
    (hmargin : 2 * Real.sqrt N ≤ 128 * Real.sqrt n - 385) (hs_hi : (s : ℝ) ≤ 384 * Real.sqrt n)
    {μ1 : PublicCoin (BitString N) (BitString N) Bool}
    (hμ1 : PublicCoin.Solves μ1 (1 / 8) (GapHammingRel N (Real.sqrt N)) Set.univ Set.univ)
    {x y : BitString n} (hbig : Real.sqrt n / 4 < |(signInner x y : ℝ)|) :
    let pA : BitString n → BitString N := repeatPad 2048 s true false
    let pB : BitString n → BitString N := repeatPad 2048 s false true
    let comb : Protocol (BitString N) (BitString N) Bool →
        Protocol (BitString n) (BitString n) Bool := fun p =>
      (p.comap pA pB).bind fun b₁ =>
        (p.comap (fun u => pA (fun i => !u i)) pB).map fun b₂ => !(b₁ || b₂)
    PublicCoin.errorProb (μ1.map comb)
      (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4)) x y ≤ 1 / 3 := by
  intro pA pB comb
  obtain ⟨u, hu, hfire⟩ : ∃ u : BitString n, Real.sqrt n / 4 < (signInner u y : ℝ) ∧
      ∀ p, p.run (pA u) (pB y) = true → (comb p).run x y = false := by
    rcases le_or_gt 0 (signInner x y : ℝ) with hpos | hneg
    · exact ⟨x, by rwa [abs_of_nonneg hpos] at hbig, fun p h => by simp [comb, pA, pB, h]⟩
    · refine ⟨fun i => !x i, ?_, fun p h => by simp [comb, pA, pB, h]⟩
      rw [abs_of_neg hneg] at hbig
      cast_linarith [signInner_not_left x y, hbig]
  have hgood : (hammingDist (pA u) (pB y) : ℝ) ≤ (N : ℝ) / 2 - Real.sqrt N := by
    have hid := signInner_eq_card_sub_two_mul_hammingDist (pA u) (pB y)
    simp only [Fintype.card_fin] at hid
    cast_linarith [(signInner_repeatPad (k := 2048) (by omega) hfit u y).1, hu, hid]
  have hsub : comb ⁻¹'
      {p | ¬GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) x y (p.run x y)} ⊆
      {p | ¬GapHammingRel N (Real.sqrt N) (pA u) (pB y) (p.run (pA u) (pB y))} :=
    fun p hp hok => hp (hfire p (hok.1 hgood) ▸
      ⟨fun hle => by linarith [Real.sqrt_nonneg n], fun _ => rfl⟩)
  simpa only [PublicCoin.errorProb, PMF.errorProb, PMF.toOuterMeasure_map_apply] using
    (PMF.toOuterMeasure_toReal_mono μ1 hsub).trans
      ((hμ1 (pA u) trivial (pB y) trivial).trans (by norm_num))

/-- Parameter bounds for the `GapOrthRel_{N/2500} → GapHammingRel_N` padding (`N ≥ 562500`). -/
private theorem gapOrth_pad_params {N : ℕ} (hN : 562500 ≤ N) :
    let n := N / 2500
    let s := 384 * Nat.sqrt n
    2048 * n + s ≤ N ∧ 2 * Real.sqrt N ≤ 128 * Real.sqrt n - 385 ∧
      384 * (Real.sqrt n - 1) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 384 * Real.sqrt n := by
  intro n s
  have hsqN : Real.sqrt N ≤ 51 * Real.sqrt n := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    cast_linarith [show N ≤ 2601 * n by omega]
  have hsqn : (15 : ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr (by cast_linarith [show 225 ≤ n by omega])
  have hnsq_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
      (by exact_mod_cast (sq (Nat.sqrt n)).symm ▸ Nat.sqrt_le n)
  have hlt : Real.sqrt n < (Nat.sqrt n : ℝ) + 1 :=
    (Real.sqrt_lt' (by positivity)).mpr
      (by exact_mod_cast (sq (Nat.sqrt n + 1)).symm ▸ Nat.lt_succ_sqrt n)
  have h15 : 15 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have : 15 * Nat.sqrt n ≤ n := by nlinarith [Nat.sqrt_le n]
  dsimp only [s]
  exact ⟨by omega, by linarith, by cast_linarith, by cast_linarith⟩

/-- **Unrestricted interactive Gap-Hamming Distance lower bound (`R_{1/3}(GHD_N) = Ω(N)`)**
[ChakrabartiRegev2012][Vidick2012][Sherstov2012]: for every `N : ℕ`,
`(N : ℕ∞) ≤ 32400000000000 * R_{1/3}(GHD_{N, √N}) + 28750002500`. -/
theorem PublicCoin.le_mul_ecomplexity_gapHamming_add (N : ℕ) :
    (N : ℕ∞) ≤
      32400000000000 * PublicCoin.ecomplexity (1 / 3)
        (GapHammingRel N (Real.sqrt N)) Set.univ Set.univ + 28750002500 := by
  by_cases hN : N < 562500
  · exact le_trans (by exact_mod_cast (by omega : N ≤ 28750002500)) le_add_self
  push Not at hN
  cases h : PublicCoin.ecomplexity (1 / 3)
      (GapHammingRel N (Real.sqrt N)) Set.univ Set.univ using ENat.recTopCoe with
  | top => simp
  | coe c =>
      obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp h.le
      set n := N / 2500
      set s := 384 * Nat.sqrt n
      obtain ⟨hfit, hmargin, hs_lo, hs_hi⟩ := gapOrth_pad_params hN
      have hμ1_sol := (amplify_partial_rel (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) hsol 18).mono
        (by norm_num : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 18 ≤ 1 / 8) subset_rfl subset_rfl
      have hμ1_depth : (μ.amplify 18).depth ≤ ((36 * c : ℕ) : ℕ∞) :=
        (PublicCoin.depth_amplify_le hdepth 18).trans_eq (by norm_cast)
      let pA : BitString n → BitString N := repeatPad 2048 s true false
      let pB : BitString n → BitString N := repeatPad 2048 s false true
      let comb : Protocol (BitString N) (BitString N) Bool →
          Protocol (BitString n) (BitString n) Bool := fun p =>
        (p.comap pA pB).bind fun b₁ =>
          (p.comap (fun x => pA (fun i => !x i)) pB).map fun b₂ => !(b₁ || b₂)
      let μ_orth : PublicCoin (BitString n) (BitString n) Bool := (μ.amplify 18).map comb
      have hdepth_orth : PublicCoin.depth μ_orth ≤ ((72 * c : ℕ) : ℕ∞) :=
        PMF.maxCost_map_le_of_le Protocol.depth comb (μ.amplify 18) fun p hp => by
          have hpd : p.depth ≤ 36 * c :=
            Nat.cast_le.mp ((PublicCoin.depth_le_depth hp).trans hμ1_depth)
          have hcb : (comb p).depth ≤ p.depth + p.depth := by
            simpa [comb] using Protocol.depth_bind_le (p := p.comap pA pB) (d := p.depth)
              (q := fun b₁ => (p.comap (fun x => pA (fun i => !x i)) pB).map fun b₂ => !(b₁ || b₂))
              fun _ => by simp
          exact_mod_cast (by omega : (comb p).depth ≤ 72 * c)
      have hsol_orth :
          PublicCoin.Solves μ_orth (1 / 3) (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4))
            Set.univ Set.univ := fun x _ y _ => by
        by_cases hsmall : |(signInner x y : ℝ)| ≤ Real.sqrt n / 8
        · exact gapOrth_to_gapHamming_small_err hfit hmargin hs_lo hμ1_sol hsmall
        · by_cases hbig : Real.sqrt n / 4 < |(signInner x y : ℝ)|
          · exact gapOrth_to_gapHamming_big_err hfit hmargin hs_hi hμ1_sol hbig
          · rw [PublicCoin.errorProb, PMF.errorProb,
              show {p : Protocol (BitString n) (BitString n) Bool |
                  ¬GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) x y (p.run x y)} = ∅ from
                Set.eq_empty_iff_forall_notMem.mpr fun _ hp =>
                  hp ⟨fun h => absurd h hsmall, fun h => absurd h hbig⟩]
            simp
      have hn_nat : n ≤ 180000000 * (72 * c) + 11500000 := Nat.cast_le.mp <|
        (PublicCoin.le_mul_ecomplexity_gapOrth_add n).trans <| by
          have := (PublicCoin.ecomplexity_le_depth hsol_orth).trans hdepth_orth
          exact_mod_cast add_le_add_left (mul_le_mul_right this (180000000 : ℕ∞)) (11500000 : ℕ∞)
      exact_mod_cast (by omega : N ≤ 32400000000000 * c + 28750002500)

/-- Pulling back a `GapHammingRel N g` solver along `repeatPad k 0` solves `GapHammingRel m √m`
whenever `2 * g + 1 ≤ 2 * k * √m`. -/
private theorem gapHamming_blockRepeat_solves {N m k : ℕ} {g : ℝ}
    (hk : 0 < k) (hfit : k * m ≤ N) (h2km : 2 * g + 1 ≤ 2 * (k : ℝ) * Real.sqrt m)
    {μ : PublicCoin (BitString N) (BitString N) Bool}
    (hsol : PublicCoin.Solves μ (1 / 3) (GapHammingRel N g) Set.univ Set.univ) :
    PublicCoin.Solves (μ.map (Protocol.comap (repeatPad k 0 true false) (repeatPad k 0 false true)))
      (1 / 3) (GapHammingRel m (Real.sqrt m)) Set.univ Set.univ := by
  intro x _ y _
  let x' := repeatPad (N := N) k 0 true false x
  let y' := repeatPad (N := N) k 0 false true y
  have hsub :
      (Protocol.comap (repeatPad (N := N) k 0 true false) (repeatPad (N := N) k 0 false true)) ⁻¹'
      {p | ¬GapHammingRel m (Real.sqrt m) x y (p.run x y)} ⊆
      {p | ¬GapHammingRel N g x' y' (p.run x' y')} := fun p hp hok => by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Protocol.run_comap] at hp
    have hid (n : ℕ) (u v : BitString n) : signInner u v = (n : ℤ) - 2 * (hammingDist u v : ℤ) := by
      simpa only [Fintype.card_fin] using signInner_eq_card_sub_two_mul_hammingDist u v
    have hrep := signInner_repeatPad (s := 0) hk (by omega : k * m + 0 ≤ N) x y
    simp only [Nat.cast_zero, sub_zero] at hrep
    exact hp
      ⟨fun hsmall => hok.1 (by cast_nlinarith [hid m x y, hid N x' y', hrep.1, hsmall, h2km]),
       fun hbig => hok.2 (by cast_nlinarith [hid m x y, hid N x' y', hrep.2, hbig, h2km])⟩
  simpa only [PublicCoin.errorProb, PMF.errorProb, PMF.toOuterMeasure_map_apply] using
    (PMF.toOuterMeasure_toReal_mono _ hsub).trans (hsol x' trivial y' trivial)

/-- Block-repetition parameter bounds for `4 ≤ N` and `√N ≤ g` with `k = ⌈4 g² / N⌉₊`. -/
private theorem blockRepeat_params {N : ℕ} {g : ℝ} (hN4 : 4 ≤ N) (hg_sq : Real.sqrt N ≤ g) :
    let k := ⌈4 * g ^ 2 / N⌉₊
    0 < k ∧ (k : ℝ) ≤ 5 * g ^ 2 / N ∧
      (0 < N / k → 2 * g + 1 ≤ 2 * (k : ℝ) * Real.sqrt (N / k : ℕ)) := by
  intro k
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hg2_ge_N : (N : ℝ) ≤ g ^ 2 := by nlinarith [Real.sq_sqrt hNR.le, Real.sqrt_nonneg N]
  have hg2 : (2 : ℝ) ≤ g := by
    nlinarith [show (4 : ℝ) ≤ N by exact_mod_cast hN4, Real.sqrt_nonneg N]
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk_le_5 : (k : ℝ) ≤ 5 * g ^ 2 / N := by
    have : (1 : ℝ) ≤ g ^ 2 / N := (one_le_div hNR).mpr hg2_ge_N
    have hk_lt : (k : ℝ) < 4 * g ^ 2 / N + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [show 4 * g ^ 2 / (N : ℝ) + g ^ 2 / N = 5 * g ^ 2 / N by ring]
  refine ⟨hk_pos, hk_le_5, fun hm_pos => ?_⟩
  set m := N / k
  have hkm : (N : ℝ) ≤ 2 * ((k : ℝ) * m) := by
    have := Nat.lt_mul_div_succ N hk_pos
    cast_nlinarith
  have h4 : 4 * g ^ 2 ≤ (k : ℝ) * N := (div_le_iff₀ hNR).mp (Nat.le_ceil _)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  nlinarith

/-- **Tight parametric Gap-Hamming Distance lower bound (`R_{1/3}(GHD_{N, g}) = Ω(N² / g²)`)**
[ChakrabartiRegev2012][Vidick2012][Sherstov2012]: for every `N, c : ℕ` and `√N ≤ g`, any `c`-bit
`1 / 3`-error interactive protocol for `GapHammingRel N g` satisfies
`N² / (5 g²) ≤ 32400000000000 * c + 28750002501`. -/
theorem PublicCoin.gapHamming_parametric_lower_bound {N c : ℕ} {g : ℝ}
    (hg_sq : Real.sqrt N ≤ g)
    (hc : PublicCoin.ecomplexity (1 / 3) (GapHammingRel N g) Set.univ Set.univ ≤ c) :
    (N : ℝ) ^ 2 / (5 * g ^ 2) ≤ 32400000000000 * (c : ℝ) + 28750002501 := by
  by_cases hN4 : N < 4
  · rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      positivity
    · have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      have hg2 : (N : ℝ) ≤ g ^ 2 := by nlinarith [Real.sq_sqrt hNR.le, Real.sqrt_nonneg N]
      have hle : (N : ℝ) ^ 2 / (5 * g ^ 2) ≤ N := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
      cast_linarith [hN4, hle]
  push Not at hN4
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hg_pos : 0 < g := lt_of_lt_of_le (Real.sqrt_pos.mpr hNR) hg_sq
  set k : ℕ := ⌈4 * g ^ 2 / N⌉₊
  obtain ⟨hk_pos, hk_le_5, hmargin_fn⟩ := blockRepeat_params hN4 hg_sq
  set m : ℕ := N / k
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hNk : N < k := (Nat.div_eq_zero_iff.mp hm0).resolve_left hk_pos.ne'
    have hlt1 : (N : ℝ) ^ 2 / (5 * g ^ 2) < 1 := (div_lt_one (by positivity)).mpr <| by
      nlinarith [(lt_div_iff₀ hNR).mp ((Nat.cast_lt.mpr hNk).trans_le hk_le_5)]
    linarith [Nat.cast_nonneg (α := ℝ) c]
  obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hc
  have hsol_m := gapHamming_blockRepeat_solves hk_pos (Nat.mul_div_le N k) (hmargin_fn hm_pos) hsol
  have hdepth_m : PublicCoin.depth
      (μ.map (Protocol.comap (repeatPad (m := m) (N := N) k 0 true false)
        (repeatPad (m := m) (N := N) k 0 false true))) ≤ (c : ℕ∞) :=
    PMF.maxCost_map_le_of_le Protocol.depth _ μ fun p hp => by
      simpa using (PublicCoin.depth_le_depth hp).trans hdepth
  have hm_nat : m ≤ 32400000000000 * c + 28750002500 := Nat.cast_le.mp <|
    (PublicCoin.le_mul_ecomplexity_gapHamming_add m).trans <| by
      have hcomp := (PublicCoin.ecomplexity_le_depth hsol_m).trans hdepth_m
      exact_mod_cast
        add_le_add_left (mul_le_mul_right hcomp (32400000000000 : ℕ∞)) (28750002500 : ℕ∞)
  have hdiv_ge : (N : ℝ) ^ 2 / (5 * g ^ 2) ≤ (m : ℝ) + 1 := (div_le_iff₀ (by positivity)).mpr <| by
    have : (N : ℝ) ≤ (k : ℝ) * ((m : ℝ) + 1) := by cast_linarith [Nat.lt_mul_div_succ N hk_pos]
    nlinarith [(le_div_iff₀ hNR).mp hk_le_5]
  cast_linarith [hm_nat, hdiv_ge]

/-- **Normalized gap-`t √N` Gap-Hamming Distance lower bound**
(`R_{1/3}(GHD_{N, t √N}) = Ω(N / t²)`, [ChakrabartiRegev2012][Vidick2012][Sherstov2012]):
for any `1 ≤ t`, any `c`-bit `1 / 3`-error interactive protocol for `GapHammingRel N (t * √N)`
satisfies `N / (5 t²) ≤ 32400000000000 * c + 28750002501`. -/
theorem PublicCoin.gapHamming_normalized_gap_lower_bound {N c : ℕ} {t : ℝ}
    (ht : 1 ≤ t)
    (hc : PublicCoin.ecomplexity (1 / 3)
      (GapHammingRel N (t * Real.sqrt N)) Set.univ Set.univ ≤ c) :
    (N : ℝ) / (5 * t ^ 2) ≤ 32400000000000 * (c : ℝ) + 28750002501 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp only [Nat.cast_zero, zero_div]
    positivity
  have h := PublicCoin.gapHamming_parametric_lower_bound
    (le_mul_of_one_le_left (Real.sqrt_nonneg N) ht) hc
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  rwa [show (N : ℝ) ^ 2 / (5 * (t * Real.sqrt N) ^ 2) = (N : ℝ) / (5 * t ^ 2) by
    rw [mul_pow, Real.sq_sqrt hNR.le]
    field_simp] at h

end Cslib.Communication
