/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.HiddenMatching.Defs
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.BooleanAnalysis.LevelK
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching-inclusion Fourier identities and `L₁` bias bounds

This module proves the combinatorial matching-inclusion identity and the Fourier-analytic bias
bounds underlying the `Ω(√n)` public-coin one-way classical lower bounds for both Hidden Matching
(`HM_n`) [BarYossefJayramKerenidis2004] and Boolean Hidden Matching (`BHM_{n, ⌊n/2⌋}`)
[GavinskyKempeKerenidisRazDeWolf2007]:

1. **Exact matching-inclusion probability (`card_partialMatching`, `prob_exists_edgeVertices_eq`):**
   Every ordered `m`-edge partial matching `M : PartialMatching n m` corresponds to `2 ^ m`
   injections `Fin m × Bool ↪ Fin (2 * n)` (`embeddingEquivPartialMatching`). For every subset
   `S ⊆ Fin (2 * n)` of even size `2 * k` (`k ≤ m ≤ n`), the exact fraction of `M` whose edges
   cover `S` as `M.edgeVertices T` for some `T ⊆ Fin m` is `choose m k / choose (2 * n) (2 * k)`.
2. **Combinatorial ratio decay (`choose_div_choose_two_mul_le`):**
   For `1 ≤ k ≤ m` with `2 * m ≤ n`, `choose m k / choose (2 * n) (2 * k) ≤ (k / (2 * n)) ^ k`.
3. **Level-`2k` and Parseval bias bounds (`hm_set_expect_edge_sq_le`, `bhm_set_l1_bias_sq_le`):**
   Combining the matching-inclusion identity with the Level-`k` inequalities
   `Cslib.BitString.sum_filter_card_le_fourierCoeff_indicator_sq_le_log_pow` [ODonnell2014,
   Section 9.5] and Parseval's identity bounds both:
   * the expected squared degree-2 edge-parity Fourier weight for `HM_n` by
     `(9 * L ^ 2 + 3) * α ^ 2 / (2 * n - 1)`, and
   * the expected `L₁` distinguishing bias `(1 / 4) * ∑ w, |p_M w - q_M w|` for `BHM_{n, m}`
     (`2 * m ≤ n`) by `√((9 * L ^ 2 + 3) / (4 * n))` whenever `3 * L ≤ √n`.

## Main results

* `Cslib.Communication.card_partialMatching`, `Cslib.Communication.card_partialMatching_pos`:
  exact cardinality of `PartialMatching n m`.
* `Cslib.Communication.chi_parityVec`: `χ_T(M x) = χ_{M(T)}(x)`.
* `Cslib.Communication.prob_exists_edgeVertices_eq`: exact matching-inclusion probability
  `choose m k / choose (2 * n) (2 * k)`.
* `Cslib.Communication.choose_div_choose_two_mul_le`:
  `choose m k / choose (2 * n) (2 * k) ≤ (k / (2 * n)) ^ k` for `1 ≤ k ≤ m`, `2 * m ≤ n`.
* `Cslib.Communication.hm_set_expect_edge_sq_le`: degree-2 matching Fourier bound for `HM_n`.
* `Cslib.Communication.bhm_set_l1_bias_sq_le`: `L₁` distinguishing bias bound for `BHM_{n, m}`.

## References

* [Z. Bar-Yossef, T. S. Jayram, I. Kerenidis, *Exponential Separation of Quantum and Classical
  One-Way Communication Complexity*][BarYossefJayramKerenidis2004]
* [D. Gavinsky, J. Kempe, I. Kerenidis, R. Raz, R. de Wolf, *Exponential Separations for One-Way
  Quantum Communication Complexity, with Applications to Cryptography*]
  [GavinskyKempeKerenidisRazDeWolf2007]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Finset Real
open scoped BigOperators

/-! ### 1. Cardinality of `PartialMatching n m` and edge-orientation bijection -/

section MatchingCount

private theorem embedding_flip_injective {n m : ℕ} (e : Fin m × Bool ↪ Fin (2 * n))
    (flip : Fin m → Bool) :
    Function.Injective (fun p : Fin m × Bool => e (p.fst, p.snd ^^ flip p.fst)) := by
  rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
  rcases Prod.mk.inj (e.injective h) with ⟨rfl, hs⟩
  cases b₁ <;> cases b₂ <;> cases flip r₁ <;> simp_all

private theorem embeddingEquivPartialMatching_ordered {n m : ℕ}
    (e : Fin m × Bool ↪ Fin (2 * n)) (r : Fin m) :
    e (r, false ^^ decide (e (r, true) < e (r, false))) <
      e (r, true ^^ decide (e (r, true) < e (r, false))) := by
  by_cases hlt : e (r, true) < e (r, false)
  · simp [hlt]
  · simp only [hlt, decide_false, Bool.false_xor, Bool.true_xor, Bool.not_false]
    exact lt_of_le_of_ne (not_lt.mp hlt) fun h =>
      Bool.false_ne_true (congrArg Prod.snd (e.injective h))

private abbrev embeddingFlip {n m : ℕ} (e : Fin m × Bool ↪ Fin (2 * n))
    (flip : Fin m → Bool) : Fin m × Bool ↪ Fin (2 * n) :=
  ⟨fun p => e (p.fst, p.snd ^^ flip p.fst), embedding_flip_injective e flip⟩

private theorem embeddingEquivPartialMatching_left_inv {n m : ℕ}
    (e : Fin m × Bool ↪ Fin (2 * n)) :
    let flip : Fin m → Bool := fun r => decide (e (r, true) < e (r, false))
    embeddingFlip (embeddingFlip e flip) flip = e :=
  Function.Embedding.ext fun ⟨r, b⟩ => by
    change e (r, (b ^^ decide (e (r, true) < e (r, false))) ^^
      decide (e (r, true) < e (r, false))) = e (r, b)
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem embeddingEquivPartialMatching_right_inv {n m : ℕ}
    (p : PartialMatching n m × (Fin m → Bool)) :
    let e := embeddingFlip p.fst.embed p.snd
    let flip : Fin m → Bool := fun r => decide (e (r, true) < e (r, false))
    (⟨embeddingFlip e flip, embeddingEquivPartialMatching_ordered e⟩, flip) = p := by
  rcases p with ⟨M, flip⟩
  have hflip : (fun r : Fin m =>
      decide (M.embed (r, true ^^ flip r) < M.embed (r, false ^^ flip r))) = flip :=
    funext fun r => by
      cases hf : flip r <;> simp [M.ordered r, (M.ordered r).le]
  refine Prod.ext (PartialMatching.ext (Function.Embedding.ext fun ⟨r, b⟩ => ?_)) hflip
  change M.embed (r, (b ^^ decide (M.embed (r, true ^^ flip r) < M.embed (r, false ^^ flip r))) ^^
    flip r) = M.embed (r, b)
  rw [congrFun hflip r, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Every embedding `Fin m × Bool ↪ Fin (2 * n)` uniquely decomposes into a canonically oriented
`PartialMatching n m` and a per-edge orientation flip vector `Fin m → Bool`. -/
private def embeddingEquivPartialMatching (n m : ℕ) :
    (Fin m × Bool ↪ Fin (2 * n)) ≃ PartialMatching n m × (Fin m → Bool) where
  toFun e :=
    let flip : Fin m → Bool := fun r => decide (e (r, true) < e (r, false))
    let M : PartialMatching n m :=
      { embed := embeddingFlip e flip
        ordered := embeddingEquivPartialMatching_ordered e }
    (M, flip)
  invFun p := embeddingFlip p.fst.embed p.snd
  left_inv := embeddingEquivPartialMatching_left_inv
  right_inv := embeddingEquivPartialMatching_right_inv

/-- Exact cardinality of `PartialMatching n m`:
`Fintype.card (PartialMatching n m) * 2 ^ m = (2 * n).descFactorial (2 * m)`. -/
theorem card_partialMatching (n m : ℕ) :
    Fintype.card (PartialMatching n m) * 2 ^ m = (2 * n).descFactorial (2 * m) := by
  have hcard := Fintype.card_congr (embeddingEquivPartialMatching n m)
  rw [Fintype.card_embedding_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    mul_comm m 2] at hcard
  exact hcard.symm

/-- `PartialMatching n m` is nonempty whenever `m ≤ n`. -/
theorem card_partialMatching_pos {n m : ℕ} (hmn : m ≤ n) :
    0 < Fintype.card (PartialMatching n m) := by
  have h := card_partialMatching n m
  have hpos : 0 < (2 * n).descFactorial (2 * m) := Nat.descFactorial_pos.mpr (by omega)
  nlinarith [Nat.two_pow_pos m]

/-- Vertex set covered by an edge subset `T` under a raw embedding `e`. -/
private def embEdgeVertices {n m : ℕ} (e : Fin m × Bool ↪ Fin (2 * n)) (T : Finset (Fin m)) :
    Finset (Fin (2 * n)) :=
  (T ×ˢ (Finset.univ : Finset Bool)).image e

private theorem embEdgeVertices_eq_partialMatching {n m : ℕ} (e : Fin m × Bool ↪ Fin (2 * n))
    (T : Finset (Fin m)) :
    embEdgeVertices e T = (embeddingEquivPartialMatching n m e).fst.edgeVertices T := by
  ext v
  simp only [embEdgeVertices, PartialMatching.edgeVertices, mem_image, mem_product, mem_univ,
    and_true, Prod.exists, embeddingEquivPartialMatching, Equiv.coe_fn_mk]
  exact ⟨fun ⟨r, b, hr, h⟩ => ⟨r, b ^^ decide (e (r, true) < e (r, false)), hr, by
      simpa [Bool.xor_assoc] using h⟩,
    fun ⟨r, b, hr, h⟩ => ⟨r, b ^^ decide (e (r, true) < e (r, false)), hr, h⟩⟩

/-- Exact count of `M : PartialMatching n m` with `M.edgeVertices T = S` for fixed `|T| = k`,
`|S| = 2k`. -/
private theorem card_partialMatching_edgeVertices_eq {n m k : ℕ}
    (T : Finset (Fin m)) (hT : #T = k) (S : Finset (Fin (2 * n))) (hS : #S = 2 * k) :
    #(Finset.univ.filter fun M : PartialMatching n m => M.edgeVertices T = S) *
      Nat.choose (2 * n) (2 * k) = Fintype.card (PartialMatching n m) := by
  classical
  let cE (S' : Finset (Fin (2 * n))) : ℕ :=
    #(Finset.univ.filter fun e : Fin m × Bool ↪ Fin (2 * n) => embEdgeVertices e T = S')
  have hcount : cE S =
      #(Finset.univ.filter fun M : PartialMatching n m => M.edgeVertices T = S) * 2 ^ m := by
    simp only [cE, card_filter]
    rw [Fintype.sum_equiv (embeddingEquivPartialMatching n m) _
      (fun p => if p.1.edgeVertices T = S then 1 else 0)
      (fun e => by rw [embEdgeVertices_eq_partialMatching]), Fintype.sum_prod_type,
      sum_congr rfl fun M _ =>
        show (∑ _ : Fin m → Bool, if M.edgeVertices T = S then 1 else 0) =
          2 ^ m * (if M.edgeVertices T = S then 1 else 0) by simp,
      ← mul_sum, mul_comm]
  have hsymm (S' : Finset (Fin (2 * n))) (hS' : #S' = 2 * k) : cE S' = cE S := by
    let e1 : {v // v ∈ S'} ≃ {v // v ∈ S} := Fintype.equivOfCardEq (by simp [hS, hS'])
    let e2 : {v // v ∉ S'} ≃ {v // v ∉ S} :=
      Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hS, hS'])
    let σ : Equiv.Perm (Fin (2 * n)) :=
      (Equiv.sumCompl (· ∈ S')).symm.trans <|
        (Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S))
    have hσ_mem (w : Fin (2 * n)) : σ w ∈ S ↔ w ∈ S' := by
      by_cases hw : w ∈ S'
      · simp [σ, hw]
      · simp [σ, hw, (e2 ⟨w, hw⟩).prop]
    simp only [cE, card_filter]
    refine Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl _) σ) _ _ fun e => ?_
    simp only [show embEdgeVertices (Equiv.embeddingCongr (Equiv.refl _) σ e) T = S ↔
        embEdgeVertices e T = S' by
      simp only [Finset.ext_iff, embEdgeVertices, mem_image, Equiv.embeddingCongr_apply]
      exact ⟨fun h w => by simpa [hσ_mem w, σ.injective.eq_iff] using h (σ w),
        fun h v => by simpa [← hσ_mem (σ.symm v), ← Equiv.eq_symm_apply] using h (σ.symm v)⟩]
  have hsum : ∑ S' ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * k), cE S' =
      Fintype.card (PartialMatching n m) * 2 ^ m := by
    simp only [cE, card_eq_sum_ones]
    rw [Finset.sum_fiberwise_of_maps_to (g := fun e => embEdgeVertices e T) fun e _ => by
        simp only [mem_powersetCard, subset_univ, true_and, embEdgeVertices,
          card_image_of_injective _ e.injective, card_product, hT, card_univ, Fintype.card_bool,
          mul_comm],
      sum_const, smul_eq_mul, mul_one, card_univ,
      Fintype.card_congr (embeddingEquivPartialMatching n m), Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [sum_congr rfl fun S' hS' => hsymm S' (mem_powersetCard.mp hS').2, sum_const,
    card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, hcount] at hsum
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos m) (by linarith)

/-- `M.edgeVertices` is injective on edge subsets `T : Finset (Fin m)`. -/
private theorem edgeVertices_injective {n m : ℕ} (M : PartialMatching n m) :
    Function.Injective M.edgeVertices := by
  intro T₁ T₂ h
  ext r
  have hmem (T : Finset (Fin m)) : M.left r ∈ M.edgeVertices T ↔ r ∈ T := by
    rw [PartialMatching.mem_edgeVertices_iff]
    constructor
    · rintro ⟨r', hr', heq | heq⟩
      · exact (Prod.mk.inj (M.embed.injective heq)).1 ▸ hr'
      · exact absurd (Prod.mk.inj (M.embed.injective heq)).2 Bool.false_ne_true
    · exact fun hr => ⟨r, hr, Or.inl rfl⟩
  rw [← hmem T₁, ← hmem T₂, h]

/-- **Exact matching-inclusion probability** [GavinskyKempeKerenidisRazDeWolf2007]:
for any `S ⊆ Fin (2 * n)` of size `2 * k` (`k ≤ m ≤ n`), the fraction of `M : PartialMatching n m`
satisfying `∃ T, M.edgeVertices T = S` is exactly `choose m k / choose (2 * n) (2 * k)`. -/
theorem prob_exists_edgeVertices_eq {n m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (S : Finset (Fin (2 * n))) (hS : #S = 2 * k) :
    ((#(Finset.univ.filter fun M : PartialMatching n m => ∃ T, M.edgeVertices T = S) : ℝ) /
      Fintype.card (PartialMatching n m)) =
      (Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ) := by
  classical
  have hunion :
      (Finset.univ.filter fun M : PartialMatching n m => ∃ T, M.edgeVertices T = S) =
      (Finset.univ.powersetCard k).biUnion
        (fun T : Finset (Fin m) => Finset.univ.filter fun M : PartialMatching n m =>
          M.edgeVertices T = S) := by
    ext M
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ]
    exact ⟨fun ⟨T, hT⟩ => ⟨T, by have := M.card_edgeVertices T; rw [hT, hS] at this; omega, hT⟩,
      fun ⟨T, _, hT⟩ => ⟨T, hT⟩⟩
  have hcard_nat :
      #(Finset.univ.filter fun M : PartialMatching n m => ∃ T, M.edgeVertices T = S) *
        Nat.choose (2 * n) (2 * k) =
      Nat.choose m k * Fintype.card (PartialMatching n m) := by
    rw [hunion,
      card_biUnion fun _ _ _ _ hne => Finset.disjoint_left.mpr fun M h1 h2 =>
        hne (edgeVertices_injective M ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)),
      sum_mul,
      sum_congr rfl fun T hT =>
        card_partialMatching_edgeVertices_eq T (mem_powersetCard.mp hT).2 S hS,
      sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [div_eq_div_iff (Nat.cast_pos.mpr (card_partialMatching_pos hmn)).ne'
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega : 2 * k ≤ 2 * n))).ne']
  exact_mod_cast hcard_nat

end MatchingCount

/-! ### 2. Combinatorial ratio bound `choose m k / choose (2n) (2k) ≤ (k / (2n)) ^ k` -/

section RatioBound

/-- **Combinatorial ratio decay** [GavinskyKempeKerenidisRazDeWolf2007]:
for `1 ≤ k ≤ m` and `2 * m ≤ n`,
`choose m k / choose (2 * n) (2 * k) ≤ (k / (2 * n)) ^ k`. -/
theorem choose_div_choose_two_mul_le {n m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : 2 * m ≤ n) :
    (Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ) ≤ ((k : ℝ) / (2 * n)) ^ k := by
  have hnat : ∀ k, 1 ≤ k → k ≤ m →
      Nat.choose m k * (2 * n) ^ k ≤ Nat.choose (2 * n) (2 * k) * k ^ k := by
    intro k hk hkm
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [zero_add, Nat.choose_one_right, Nat.choose_two_right, pow_one, one_pow, mul_one,
          show 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) by ring,
          Nat.mul_div_cancel_left _ two_pos]
        nlinarith [show 2 * m ≤ 2 * n - 1 by omega]
      · have hih := ih hk_pos (by omega)
        have h2pow : 2 * k ^ k ≤ (k + 1) ^ k := by
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          have h1 := mul_le_mul_of_nonneg_right
            (one_add_mul_le_pow (a := (k : ℝ)⁻¹)
              (by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) k)]) k)
            (pow_nonneg (Nat.cast_nonneg k) k)
          rw [mul_inv_cancel₀ hk0, ← mul_pow,
            show (1 + (k : ℝ)⁻¹) * k = ((k + 1 : ℕ) : ℝ) by
              rw [add_mul, one_mul, inv_mul_cancel₀ hk0, Nat.cast_add_one]] at h1
          exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ k)
        have hc1 := Nat.choose_succ_right_eq m k
        have hc2 := Nat.choose_succ_right_eq (2 * n) (2 * k)
        have hc3 := Nat.choose_succ_right_eq (2 * n) (2 * k + 1)
        refine Nat.le_of_mul_le_mul_right ?_ (show 0 < (2 * k + 2) * (2 * k + 1) by positivity)
        have hstep1 : 2 * (m - k) * n ≤ (n - k) * (2 * n - (2 * k + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hstep2 : (2 * k + 1) * k ^ k ≤ (k + 1) * (k + 1) ^ k :=
          ((Nat.mul_le_mul_right _ (by omega : 2 * k + 1 ≤ 2 * (k + 1))).trans_eq (by ring)).trans
            (Nat.mul_le_mul_left (k + 1) h2pow)
        calc Nat.choose m (k + 1) * (2 * n) ^ (k + 1) * ((2 * k + 2) * (2 * k + 1))
            = 2 * (Nat.choose m (k + 1) * (k + 1)) * (2 * n) ^ (k + 1) * (2 * k + 1) := by ring
          _ = (Nat.choose m k * (2 * n) ^ k) * (2 * (2 * (m - k) * n) * (2 * k + 1)) := by
              rw [hc1, pow_succ]
              ring
          _ ≤ (Nat.choose (2 * n) (2 * k) * k ^ k) * (2 * (2 * (m - k) * n) * (2 * k + 1)) :=
              Nat.mul_le_mul_right _ hih
          _ = Nat.choose (2 * n) (2 * k) * 2 * ((2 * (m - k) * n) * ((2 * k + 1) * k ^ k)) := by
              ring
          _ ≤ Nat.choose (2 * n) (2 * k) * 2 *
                (((n - k) * (2 * n - (2 * k + 1))) * ((k + 1) * (k + 1) ^ k)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hstep1 hstep2)
          _ = (Nat.choose (2 * n) (2 * k) * (2 * n - 2 * k)) * (2 * n - (2 * k + 1)) *
                (k + 1) ^ (k + 1) := by
              rw [show 2 * n - 2 * k = 2 * (n - k) by omega, pow_succ']
              ring
          _ = Nat.choose (2 * n) (2 * (k + 1)) * (k + 1) ^ (k + 1) *
                ((2 * k + 2) * (2 * k + 1)) := by
              rw [← hc2, show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
              linarith [congrArg (· * ((2 * k + 1) * (k + 1) ^ (k + 1))) hc3]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [div_pow, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega : 2 * k ≤ 2 * n)))
    (by positivity)]
  exact_mod_cast (mul_comm (k ^ k) _ ▸ hnat k hk hkm)

end RatioBound

/-! ### 3. Character identity and Fourier bias bounds for `HM_n` and `BHM_{n, m}` -/

section FourierBounds

/-- Pulling back the character `χ_T` along `x ↦ M.parityVec x` gives the character
`χ_{M.edgeVertices T}` on `BitString (2 * n)`. -/
theorem chi_parityVec {n m : ℕ} (M : PartialMatching n m) (T : Finset (Fin m))
    (x : BitString (2 * n)) :
    BitString.chi ℝ T (M.parityVec x) = BitString.chi ℝ (M.edgeVertices T) x := by
  rw [BitString.chi, BitString.chi, PartialMatching.edgeVertices,
    prod_image (fun _ _ _ _ h => M.embed.injective h), prod_product]
  refine prod_congr rfl fun r _ => ?_
  rw [Fintype.prod_bool]
  change (-1 : ℝ) ^ (x (M.left r) ^^ x (M.right r)).toNat =
    (-1 : ℝ) ^ (x (M.right r)).toNat * (-1 : ℝ) ^ (x (M.left r)).toNat
  cases x (M.left r) <;> cases x (M.right r) <;> norm_num

/-- Elementary bound `(e * k / (2 * n)) ^ k ≤ 3 / n` for all `1 ≤ k` with `2 * k ≤ n`. -/
private theorem exp_mul_div_pow_le_three_div {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (Real.exp 1 * k / (2 * n)) ^ k ≤ 3 / (n : ℝ) := by
  have htail : ∀ j : ℕ, (j : ℝ) * (3 / 4 : ℝ) ^ (j - 1) ≤ 2 := fun j => by
    induction j with
    | zero => norm_num
    | succ j ih =>
      match j with
      | 0 | 1 | 2 => norm_num
      | j + 3 =>
        rw [Nat.add_sub_cancel, pow_succ]
        push_cast at ih ⊢
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (j + 2)]
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hratio : Real.exp 1 * k / (2 * n) ≤ 3 / 4 :=
    (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)).mpr (by cast_nlinarith [hkn, he])
  have hpow : (Real.exp 1 * k / (2 * n)) ^ k =
      (Real.exp 1 * k / (2 * n)) * (Real.exp 1 * k / (2 * n)) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [hpow]
  calc _ ≤ (3 * k / (2 * n)) * (3 / 4 : ℝ) ^ (k - 1) :=
        mul_le_mul (by gcongr) (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)
          (by positivity)
    _ = (3 / (2 * n)) * ((k : ℝ) * (3 / 4 : ℝ) ^ (k - 1)) := by ring
    _ ≤ (3 / (2 * n)) * 2 := mul_le_mul_of_nonneg_left (htail k) (by positivity)
    _ = 3 / n := by ring

/-- Parseval bound on the sum of squared Fourier coefficients of an indicator `1_A`:
`∑ S, fourierCoeff (A.indicator 1) S ^ 2 = α`. -/
private theorem sum_fourierCoeff_sq_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Set (ι → Bool)) :
    ∑ S : Finset ι, BitString.fourierCoeff (A.indicator 1) S ^ 2 =
      𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x := by
  rw [← BitString.expect_sq_eq_sum_fourierCoeff_sq]
  refine Finset.expect_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A <;> simp [Set.indicator, hx]

/-- Level-2 Fourier weight bound for any indicator `1_A` with density `α`:
`W²[1_A] ≤ (9 * (log α⁻¹) ^ 2 + 3) * α ^ 2`. -/
private theorem levelWeight_two_indicator_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Set (ι → Bool)) :
    BitString.levelWeight 2 (A.indicator 1) ≤
      (9 * Real.log (𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x)⁻¹ ^ 2 + 3) *
        (𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x) ^ 2 := by
  set α := 𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x
  set L := Real.log α⁻¹
  have hW_parseval : BitString.levelWeight 2 (A.indicator 1) ≤ α :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans_eq
      (sum_fourierCoeff_sq_indicator A)
  have hα_nn : 0 ≤ α :=
    Finset.expect_nonneg fun x _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  rcases hα_nn.eq_or_lt with hα0 | hα
  · rw [← hα0] at hW_parseval ⊢
    simpa using hW_parseval
  · have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    by_cases hL : 1 ≤ L
    · have hA : A.Nonempty := Set.ne_empty_iff_nonempty.mp fun h => by
        simp only [α, h, Set.indicator_empty, expect_const_zero, lt_self_iff_false] at hα
      have hW : BitString.levelWeight 2 (A.indicator 1) ≤
          (2 * Real.exp 1 / (2 : ℕ) * L) ^ 2 * α ^ 2 :=
        (sum_le_sum_of_subset_of_nonneg
            (fun S hS => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2.le⟩)
            fun _ _ _ => sq_nonneg _).trans <|
          BitString.sum_filter_card_le_fourierCoeff_indicator_sq_le_log_pow
            (k := 2) (by decide) A hA (by linarith)
      refine hW.trans <| mul_le_mul_of_nonneg_right ?_ (sq_nonneg α)
      rw [show (2 * Real.exp 1 / ((2 : ℕ) : ℝ) * L) ^ 2 = Real.exp 1 ^ 2 * L ^ 2 by
        push_cast
        ring]
      nlinarith [sq_nonneg L, show Real.exp 1 ^ 2 < 9 by nlinarith [Real.exp_pos 1]]
    · have h1 : 1 < Real.exp 1 * α :=
        (inv_lt_iff_one_lt_mul₀ hα).mp <|
          (Real.log_lt_iff_lt_exp (inv_pos.mpr hα)).mp (not_le.mp hL)
      exact hW_parseval.trans (by nlinarith [sq_nonneg L, sq_nonneg α])

/-- Average over `M : PartialMatching n m` of `∑_{T : #T = k} g (M.edgeVertices T)` equals
`(choose m k / choose (2 * n) (2 * k)) * ∑_{S : #S = 2 * k} g S`. -/
private theorem avg_partialMatching_sum_edgeVertices_card_eq {n m k : ℕ} (hkm : k ≤ m)
    (hmn : m ≤ n) (g : Finset (Fin (2 * n)) → ℝ) :
    (Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
      ∑ M : PartialMatching n m, ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => #T = k),
        g (M.edgeVertices T) =
      ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) => #S = 2 * k), g S := by
  classical
  have hinner (M : PartialMatching n m) :
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => #T = k), g (M.edgeVertices T)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) => #S = 2 * k),
        if (∃ T, M.edgeVertices T = S) then g S else 0 := by
    rw [← sum_filter, ← sum_image (f := g) (g := M.edgeVertices)
      (fun _ _ _ _ h => edgeVertices_injective M h)]
    congr 1
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun ⟨T, hT, hS⟩ => ⟨by rw [← hS, M.card_edgeVertices, hT], T, hS⟩,
      fun ⟨hS, T, hT⟩ => ⟨T, by have := M.card_edgeVertices T; rw [hT, hS] at this; omega, hT⟩⟩
  simp_rw [hinner]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_inv_mul,
    prob_exists_edgeVertices_eq hkm hmn S (mem_filter.mp hS).2]

/-- **Expected degree-2 matching Fourier weight bound for `HM_n`**
[BarYossefJayramKerenidis2004]: for `n ≥ 1` and any nonempty
`A : Finset (BitString (2 * n))` with density `α` and `L = log α⁻¹`,
`(1 / |PartialMatching n n|) * ∑ M, ∑ r, f̂_A({M.left r, M.right r})² ≤ (9 L² + 3) α² / (2n - 1)`.
-/
theorem hm_set_expect_edge_sq_le {n : ℕ} (hn : 1 ≤ n) (A : Finset (BitString (2 * n)))
    (_hA : A.Nonempty) :
    (Fintype.card (PartialMatching n n) : ℝ)⁻¹ *
      ∑ M : PartialMatching n n, ∑ r : Fin n,
        BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
          {M.left r, M.right r} ^ 2 ≤
      (9 * Real.log (𝔼 x, (A : Set (BitString (2 * n))).indicator
            (1 : BitString (2 * n) → ℝ) x)⁻¹ ^ 2 + 3) *
        (𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x) ^ 2 /
          (2 * n - 1) := by
  classical
  have hsingle (M : PartialMatching n n) :
      (∑ r : Fin n, BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
        {M.left r, M.right r} ^ 2) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => #T = 1),
        BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
          (M.edgeVertices T) ^ 2 := by
    refine sum_bij (fun r _ => ({r} : Finset (Fin n))) (fun _ _ => by simp)
      (fun _ _ _ _ h => singleton_injective h)
      (fun T hT => by
        obtain ⟨r, rfl⟩ := card_eq_one.mp (mem_filter.mp hT).2
        exact ⟨r, mem_univ _, rfl⟩)
      fun r _ => congrArg (fun S => BitString.fourierCoeff _ S ^ 2) <| by
        ext v
        simp only [PartialMatching.mem_edgeVertices_iff, mem_singleton, mem_insert, exists_eq_left]
  simp_rw [hsingle]
  rw [avg_partialMatching_sum_edgeVertices_card_eq (k := 1) hn le_rfl
    (fun S => BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) S ^ 2)]
  have hch_ratio : (Nat.choose n 1 : ℝ) / (Nat.choose (2 * n) 2 : ℝ) = (2 * (n : ℝ) - 1)⁻¹ := by
    rw [Nat.choose_one_right, Nat.choose_two_right,
      show 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) by ring,
      Nat.mul_div_cancel_left _ two_pos, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  rw [show 2 * 1 = 2 by rfl, hch_ratio, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (levelWeight_two_indicator_le (A : Set (Fin (2 * n) → Bool)))
    (inv_nonneg.mpr (by cast_linarith [hn]))

/-- Fourier coefficient of the scaled pushforward density `w ↦ 2^m * |{x ∈ A | M x = w}| / |A|`
equals `f̂_A(M(T)) / α`. -/
private theorem fourierCoeff_parityVec_density {n m : ℕ} (A : Finset (BitString (2 * n)))
    (hA : A.Nonempty) (M : PartialMatching n m) (T : Finset (Fin m)) :
    BitString.fourierCoeff
        (fun w : BitString m =>
          (2 ^ m : ℝ) * (((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card)) T =
      BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) (M.edgeVertices T) /
        (𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x) := by
  classical
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hlhs : (∑ w : BitString m,
      (2 ^ m : ℝ) * (((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card) *
        BitString.chi ℝ T w) =
      (2 ^ m : ℝ) / A.card * ∑ x ∈ A, BitString.chi ℝ T (M.parityVec x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := M.parityVec) (fun _ _ => mem_univ _),
      Finset.mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]
    ring
  have hind : (∑ x : BitString (2 * n),
      (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x *
        BitString.chi ℝ (M.edgeVertices T) x) =
      ∑ x ∈ A, BitString.chi ℝ T (M.parityVec x) := by
    rw [← sum_subset (subset_univ A)]
    · exact sum_congr rfl fun x hx => by
        simp only [Set.indicator, Finset.mem_coe, ite_eq_left hx, Pi.one_apply, one_mul,
          chi_parityVec]
    · exact fun x _ hx => by simp only [Set.indicator, Finset.mem_coe, ite_eq_right hx, zero_mul]
  rw [BitString.fourierCoeff_eq_sum, BitString.fourierCoeff_eq_sum, expect_indicator_one,
    Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, hind, hlhs]
  field_simp

/-- For a fixed nonempty set `A ⊆ BitString (2 * n)` and matching `M : PartialMatching n m`,
the scaled difference `d_M(w) = 2^m (p_M(w) - q_M(w))` has Fourier coefficients
`0` on even `|T|` and `(2 / α) * f̂_A(M(T))` on odd `|T|`. -/
private theorem bhm_single_matching_l1_sq_le {n m : ℕ} (A : Finset (BitString (2 * n)))
    (hA : A.Nonempty) (M : PartialMatching n m) :
    ((1 / 4 : ℝ) * ∑ w : BitString m,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) ^ 2 ≤
      (4 * (𝔼 x, (A : Set (BitString (2 * n))).indicator
            (1 : BitString (2 * n) → ℝ) x) ^ 2)⁻¹ *
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => Odd #T),
          BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
            (M.edgeVertices T) ^ 2 := by
  classical
  set α := 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x
  have hα_pos : 0 < α := by
    simpa only [α, expect_indicator_one] using
      (by exact_mod_cast Finset.dens_pos.mpr hA : (0 : ℝ) < (A.dens : ℝ))
  let f : BitString m → ℝ := fun w =>
    (2 ^ m : ℝ) * (((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card)
  let d : BitString m → ℝ := fun w => f w - f (fun r => !w r)
  have hL1_eq : (∑ w : BitString m,
      |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
        ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) =
      𝔼 w : BitString m, |d w| := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, Finset.sum_div]
    exact sum_congr rfl fun w _ => by
      rw [show d w = (2 ^ m : ℝ) * (((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card) from
            (mul_sub _ _ _).symm,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m),
        mul_div_cancel_left₀ _ (by positivity)]
  have hfc_d (T : Finset (Fin m)) :
      BitString.fourierCoeff d T =
        if Odd #T then
          (2 / α) * BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
            (M.edgeVertices T)
        else 0 := by
    change BitString.fourierCoeff (fun w => f w - f (fun r => !w r)) T = _
    rw [BitString.fourierCoeff_sub, BitString.fourierCoeff_comp_not,
      fourierCoeff_parityVec_density A hA M T]
    rcases Nat.even_or_odd #T with hev | hodd
    · simp [Nat.not_odd_iff_even.mpr hev, hev.neg_one_pow]
    · rw [ite_eq_left hodd, hodd.neg_one_pow]
      ring
  rw [hL1_eq, mul_pow]
  refine (mul_le_mul_of_nonneg_left (by
    simpa only [sq_abs] using Finset.sq_expect_le_expect_sq (Finset.univ : Finset (BitString m))
      (fun w => |d w|)) (by positivity)).trans_eq ?_
  rw [BitString.expect_sq_eq_sum_fourierCoeff_sq]
  simp_rw [hfc_d, apply_ite (· ^ 2), zero_pow two_ne_zero, mul_pow, div_pow,
    show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [← sum_filter, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  field_simp

/-- Low-degree geometric-series bound in `bhm_levelWeight_sum_le`: for `k ≤ L` and `3 L ≤ √n`,
`∑_{k ∈ [1, m], k ≤ L} (k / (2 n)) ^ k * W k ≤ (9 L² / n) α²`. -/
private theorem bhm_levelWeight_low_le {n m : ℕ} (hn : 1 ≤ n) {α L : ℝ} (hL_nonneg : 0 ≤ L)
    (hL : 3 * L ≤ Real.sqrt n) (W : ℕ → ℝ)
    (hW_low : ∀ k ∈ Icc 1 m, (k : ℝ) ≤ L →
      W k ≤ (2 * Real.exp 1 / (2 * k : ℕ) * L) ^ (2 * k) * α ^ 2) :
    ∑ k ∈ (Icc 1 m).filter (fun k : ℕ => (k : ℝ) ≤ L), ((k : ℝ) / (2 * n)) ^ k * W k ≤
      (9 * L ^ 2 / n) * α ^ 2 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hesq : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
  have hLsq : 9 * L ^ 2 ≤ n := by nlinarith [Real.sq_sqrt hnr.le, Real.sqrt_nonneg n]
  set r := 9 * L ^ 2 / (2 * n)
  have hr0 : 0 ≤ r := by positivity
  have hr_half : r ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) two_pos).mpr (by linarith)
  have hterm_le : ∀ k ∈ (Icc 1 m).filter (fun k : ℕ => (k : ℝ) ≤ L),
      ((k : ℝ) / (2 * n)) ^ k * W k ≤ r ^ k * α ^ 2 := fun k hk => by
    have hkIcc : k ∈ Icc 1 m := (mem_filter.mp hk).1
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hkIcc).1
    refine ((mul_le_mul_of_nonneg_left (hW_low k hkIcc (mem_filter.mp hk).2)
      (by positivity)).trans_eq (mul_assoc ..).symm).trans <|
        mul_le_mul_of_nonneg_right ?_ (sq_nonneg α)
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    calc ((k : ℝ) / (2 * n)) * (2 * Real.exp 1 / ((2 * k : ℕ) : ℝ) * L) ^ 2
        = Real.exp 1 ^ 2 * L ^ 2 / (2 * n * k) := by
          push_cast
          field_simp
      _ ≤ 9 * L ^ 2 / (2 * n * 1) := by gcongr
      _ = r := by
          dsimp only [r]
          ring
  have hgeom : ∑ k ∈ (Icc 1 m).filter (fun k : ℕ => (k : ℝ) ≤ L), r ^ k ≤ 2 * r := by
    have hsub := sum_le_sum_of_subset_of_nonneg (f := fun k => r ^ k)
      (filter_subset (fun k : ℕ => (k : ℝ) ≤ L) (Icc 1 m)) fun _ _ _ => pow_nonneg hr0 _
    have hIcc : ∑ k ∈ Icc 1 m, r ^ k = r * ∑ j ∈ range m, r ^ j := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
        Finset.mul_sum]
      exact sum_congr rfl fun j _ => by rw [add_comm, pow_succ']
    have hsum_r : ∑ j ∈ range m, r ^ j ≤ 2 := by
      nlinarith [geom_sum_mul_neg r m, pow_nonneg hr0 m,
        sum_nonneg fun j (_ : j ∈ range m) => pow_nonneg hr0 j]
    nlinarith
  refine ((sum_le_sum hterm_le).trans_eq (Finset.sum_mul ..).symm).trans ?_
  refine (mul_le_mul_of_nonneg_right hgeom (sq_nonneg α)).trans_eq ?_
  dsimp only [r]
  ring

/-- Pure real-analytic level-sum bound combining the low-degree Level-`2k` inequality and the
high-degree Parseval tail bound. -/
private theorem bhm_levelWeight_sum_le {n m : ℕ} (hn : 1 ≤ n) (hmn : 2 * m ≤ n) {α L : ℝ}
    (hα_pos : 0 < α) (hL_def : L = Real.log α⁻¹) (hL_nonneg : 0 ≤ L)
    (hL : 3 * L ≤ Real.sqrt n) (W : ℕ → ℝ) (hW0 : ∀ k, 0 ≤ W k)
    (hW_low : ∀ k ∈ Icc 1 m, (k : ℝ) ≤ L →
      W k ≤ (2 * Real.exp 1 / (2 * k : ℕ) * L) ^ (2 * k) * α ^ 2)
    (hW_high : ∑ k ∈ (Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L), W k ≤ α) :
    (4 * α ^ 2)⁻¹ * ∑ k ∈ Icc 1 m,
        ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) * W k ≤
      (9 * L ^ 2 + 3) / (4 * n) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  let highK : Finset ℕ := (Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L)
  have hmul : ∀ k ∈ highK, ((k : ℝ) / (2 * n)) ^ k ≤ (3 / n) * α := fun k hk => by
    have hkIcc := mem_Icc.mp (mem_filter.mp hk).1
    have hinv_le : α⁻¹ ≤ Real.exp k := by
      rw [← Real.exp_log (inv_pos.mpr hα_pos), ← hL_def]
      exact Real.exp_le_exp.mpr (not_le.mp (mem_filter.mp hk).2).le
    have h1 : α⁻¹ * ((k : ℝ) / (2 * n)) ^ k ≤ 3 / n :=
      (mul_le_mul_of_nonneg_right hinv_le (by positivity)).trans <| by
        rw [show Real.exp k = Real.exp 1 ^ k by rw [← Real.exp_natCast_mul, mul_one],
          ← mul_pow, ← mul_div_assoc]
        exact exp_mul_div_pow_le_three_div (n := n) hkIcc.1 (by omega)
    exact ((inv_mul_le_iff₀ hα_pos).mp h1).trans_eq (mul_comm _ _)
  have hhigh : ∑ k ∈ highK, ((k : ℝ) / (2 * n)) ^ k * W k ≤ (3 / n) * α ^ 2 :=
    ((sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hmul k hk) (hW0 k)).trans_eq
      (Finset.mul_sum ..).symm).trans
        ((mul_le_mul_of_nonneg_left hW_high (by positivity)).trans_eq (by ring))
  have hcomb :
      ∑ k ∈ Icc 1 m, ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) * W k ≤
      ((9 * L ^ 2 + 3) / n) * α ^ 2 := by
    have hsum := (sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
        (choose_div_choose_two_mul_le (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 hmn) (hW0 k)).trans
      ((sum_filter_add_sum_filter_not (Icc 1 m) (fun k : ℕ => (k : ℝ) ≤ L)
        (fun k => ((k : ℝ) / (2 * n)) ^ k * W k)).symm.le.trans
        (add_le_add (bhm_levelWeight_low_le hn hL_nonneg hL W hW_low) hhigh))
    linarith [show (9 * L ^ 2 / (n : ℝ)) * α ^ 2 + (3 / n) * α ^ 2 =
      ((9 * L ^ 2 + 3) / n) * α ^ 2 by ring]
  exact (mul_le_mul_of_nonneg_left hcomb (by positivity)).trans_eq (by field_simp)

/-- Averaging `bhm_single_matching_l1_sq_le` over all `M : PartialMatching n m` groups matching
parities by cardinality `k ∈ [1, m]` and yields the weighted `levelWeight (2 * k)` sum. -/
private theorem bhm_avg_l1_sq_le_levelWeight_sum {n m : ℕ} (hmn : m ≤ n)
    (A : Finset (BitString (2 * n))) (hA : A.Nonempty) :
    let α := 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x
    (Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
      ∑ M : PartialMatching n m, ((1 / 4 : ℝ) * ∑ w : BitString m,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) ^ 2 ≤
      (4 * α ^ 2)⁻¹ * ∑ k ∈ Icc 1 m,
        ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) *
          BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) := by
  classical
  intro α
  refine le_trans (b := (4 * α ^ 2)⁻¹ * ((Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
      ∑ M : PartialMatching n m, ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => 1 ≤ #T),
        BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
          (M.edgeVertices T) ^ 2)) ?_ ?_
  · rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine sum_le_sum fun M _ => (bhm_single_matching_l1_sq_le A hA M).trans <|
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun T hT =>
        mem_filter.mpr ⟨mem_univ _, by obtain ⟨j, hj⟩ := (mem_filter.mp hT).2; omega⟩)
        fun _ _ _ => sq_nonneg _) (by positivity)
  · refine le_of_eq (congrArg _ ?_)
    let g S := BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) S ^ 2
    have hfib (M : PartialMatching n m) :
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => 1 ≤ #T), g (M.edgeVertices T)) =
        ∑ k ∈ Icc 1 m, ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => #T = k),
          g (M.edgeVertices T) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) fun T hT =>
        mem_Icc.mpr ⟨(mem_filter.mp hT).2, (card_le_univ T).trans_eq (Fintype.card_fin m)⟩]
      exact sum_congr rfl fun k hk => sum_congr (by
        ext T
        simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        rintro rfl
        exact (mem_Icc.mp hk).1) fun _ _ => rfl
    change (Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
        ∑ M : PartialMatching n m, ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => 1 ≤ #T),
          g (M.edgeVertices T) = _
    simp_rw [hfib]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [BitString.levelWeight]
    exact avg_partialMatching_sum_edgeVertices_card_eq (mem_Icc.mp hk).2 hmn g

/-- **Expected `L₁` distinguishing bias bound for `BHM_{n, m}`**
[GavinskyKempeKerenidisRazDeWolf2007]: for `1 ≤ n` with `2 * m ≤ n` and any nonempty
set `A : Finset (BitString (2 * n))` of density `α` with `L = log α⁻¹` satisfying `3 * L ≤ √n`,
the average over `M : PartialMatching n m` of `(1 / 4) * ∑ w, |p_M w - q_M w|` has square at
most `(9 * L ^ 2 + 3) / (4 * n)`. -/
theorem bhm_set_l1_bias_sq_le {n m : ℕ} (hn : 1 ≤ n) (hmn : 2 * m ≤ n)
    (A : Finset (BitString (2 * n))) (hA : A.Nonempty)
    (hL : 3 * Real.log (𝔼 x, (A : Set (BitString (2 * n))).indicator
        (1 : BitString (2 * n) → ℝ) x)⁻¹ ≤ Real.sqrt n) :
    ((Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
      ∑ M : PartialMatching n m, (1 / 4 : ℝ) * ∑ w : BitString m,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) ^ 2 ≤
      (9 * Real.log (𝔼 x, (A : Set (BitString (2 * n))).indicator
            (1 : BitString (2 * n) → ℝ) x)⁻¹ ^ 2 + 3) / (4 * n) := by
  have hcsM := Finset.sq_expect_le_expect_sq (Finset.univ : Finset (PartialMatching n m))
    fun M => (1 / 4 : ℝ) * ∑ w : BitString m,
      |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
        ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|
  simp only [Fintype.expect_eq_sum_div_card] at hcsM
  rw [div_eq_inv_mul _ (Fintype.card (PartialMatching n m) : ℝ),
    div_eq_inv_mul _ (Fintype.card (PartialMatching n m) : ℝ)] at hcsM
  classical
  set α := 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x
  set L := Real.log α⁻¹
  have hα_pos : 0 < α := by
    simpa only [α, expect_indicator_one] using
      (by exact_mod_cast Finset.dens_pos.mpr hA : (0 : ℝ) < (A.dens : ℝ))
  have hL_nonneg : 0 ≤ L := Real.log_nonneg ((one_le_inv₀ hα_pos).mpr <| by
    simpa only [α, expect_indicator_one] using
      (by exact_mod_cast Finset.dens_le_one (s := A) : (A.dens : ℝ) ≤ 1))
  have hW_low : ∀ k ∈ Icc 1 m, (k : ℝ) ≤ L →
      BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) ≤
        (2 * Real.exp 1 / (2 * k : ℕ) * L) ^ (2 * k) * α ^ 2 := fun k hk hkL =>
    (sum_le_sum_of_subset_of_nonneg
      (fun S hS => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2.le⟩)
      fun _ _ _ => sq_nonneg _).trans <|
        BitString.sum_filter_card_le_fourierCoeff_indicator_sq_le_log_pow
          (Nat.mul_pos two_pos (mem_Icc.mp hk).1) (A : Set (BitString (2 * n)))
          (Finset.coe_nonempty.mpr hA) (by cast_linarith [hkL])
  have hW_high :
      ∑ k ∈ (Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L),
        BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) ≤ α := by
    have hdisj : Set.PairwiseDisjoint
        (((Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L)) : Set ℕ)
        (fun k => Finset.univ.filter fun S : Finset (Fin (2 * n)) => #S = 2 * k) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun S h1 h2 =>
        hne (Nat.mul_left_cancel two_pos ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
    rw [show α = ∑ S : Finset (Fin (2 * n)),
          BitString.fourierCoeff ((A : Set (Fin (2 * n) → Bool)).indicator 1) S ^ 2 from
        (sum_fourierCoeff_sq_indicator _).symm]
    simp_rw [BitString.levelWeight]
    rw [← sum_biUnion hdisj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  exact hcsM.trans <| (bhm_avg_l1_sq_le_levelWeight_sum (by omega) A hA).trans <|
    bhm_levelWeight_sum_le hn hmn hα_pos rfl hL_nonneg hL
      (fun k => BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1))
      (fun k => BitString.levelWeight_nonneg _ _) hW_low hW_high

end FourierBounds

end Cslib.Communication
