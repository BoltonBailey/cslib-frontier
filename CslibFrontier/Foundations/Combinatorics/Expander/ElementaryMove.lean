/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.PairShearTranslation
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Probability.EfronStein
import CslibFrontier.Tactic.LinarithCast

/-!
# Elementary moves on the nonzero vectors of `𝔽_P ^ H`

The elementary move `elementaryMove a b` adds the coordinate `b` of a vector `F : Fin H → ZMod P`
to its coordinate `a`: it is the action of the elementary matrix `1 + E_ab` of `SL_H(ℤ)`. For a
prime `P` and `H ≥ 3`, these moves mix the nonzero vectors uniformly in `P`: every real function `g`
is close to a constant on the nonzero vectors, with second moment about that constant at most
`36864 H²` times the total squared change of `g` along the elementary moves
(`exists_expect_sq_sub_le_elementaryMove`). These vectors are the frames of length one, the
channel coefficients that the sampling environment moves by left multiplication.

The proof reduces to the gap of the shear-translation graph on `ZMod P × ZMod P`:

* **Fibers.** On the vectors with `F k = c ≠ 0`, write `F = c • w` off the coordinate `k`. In
  these coordinates the moves `1 + E_ij` with `i, j ≠ k` are the elementary shears of `w`, and the
  moves `1 + E_ik` are the unit translations of `w`, since they add `F k = c`. The pair bound
  `expect_sq_sub_expect_update_le_pairShearTranslation` and the Efron–Stein inequality therefore
  make `g` close to its fiber averages `h_k (F k)` on `{F k ≠ 0}`, with the values `c` as the
  spectator. This needs a partner coordinate different from `i` and `k`, hence `H ≥ 3`.
* **Gluing.** On `{F k ≠ 0, F l ≠ 0}` with `k ≠ l`, the coordinates `F k` and `F l` are independent
  and uniform, so `h_k (F k) ≈ h_l (F l)` forces both functions to be close to one constant, the
  average of `h_0` over the nonzero values. Every nonzero vector has a nonzero coordinate.

This is the frame part of the averaging walk in the OpenAI preprint on derandomizing logarithmic
space, for frames of length one: the preprint gets it from property (T) of `SL_H(ℤ)` for `H ≥ 3`
[OpenAI, Lemma 6.1][OpenAI2026LogSpace] and the transitivity of the action on frames
[OpenAI, proof of Lemma 6.2][OpenAI2026LogSpace]. An elementary lift of the relative gap to frames
is in OpenAI's Lean development, the file
[`AffineSampling.lean`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Computability/Logspace/AffineSampling.lean)
at revision `7ef5c0cc` (`slice_frame`, `frame_gap`, `slice_gap`). The statements and the proof
here are independent of that code, which was not consulted. The fiber-and-gluing argument is ours.

## Main definitions

* `Cslib.RotationMap.elementaryMove`: the move `F ↦ F + F b • e a`.

## Main results

* `Cslib.RotationMap.exists_expect_sq_sub_le_elementaryMove`: the Poincaré inequality for the
  elementary moves on the nonzero vectors of `(ZMod P) ^ H`, uniformly in the prime `P`.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace]
-/

public section

open Finset Function
open scoped BigOperators

namespace Cslib.RotationMap

variable {P H : ℕ}

/-- The elementary move `F ↦ F + F b • e a`: the action of the elementary matrix `1 + E_ab`. -/
@[expose]
def elementaryMove (a b : Fin H) (F : Fin H → ZMod P) : Fin H → ZMod P :=
  update F a (F a + F b)

variable [Fact P.Prime]

/-- The indicator of the nonzero elements of `ZMod P`. -/
private noncomputable def nz (c : ZMod P) : ℝ := if c = 0 then 0 else 1

private theorem nz_nonneg (c : ZMod P) : 0 ≤ nz c := by
  by_cases h : c = 0 <;> simp [nz, h]

private theorem nz_le_one (c : ZMod P) : nz c ≤ 1 := by
  by_cases h : c = 0 <;> simp [nz, h]

/-- At least half of the elements of `ZMod P` are nonzero. -/
private theorem half_le_expect_nz : (1 / 2 : ℝ) ≤ 𝔼 c : ZMod P, nz c := by
  have hP : 2 ≤ P := (Fact.out : P.Prime).two_le
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, le_div_iff₀ (by cast_linarith)]
  simp only [nz, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one,
    filter_ne', card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
    Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
  cast_linarith

/-- The total squared change of `g` along the elementary moves. -/
private noncomputable abbrev dir (g : (Fin H → ZMod P) → ℝ) : ℝ :=
  ∑ a, ∑ b ∈ univ.erase a, 𝔼 F, (g (elementaryMove a b F) - g F) ^ 2

/-- The average of `g` over the vectors with `F k = c`. -/
private noncomputable abbrev fib (g : (Fin H → ZMod P) → ℝ) (k : Fin H) (c : ZMod P) : ℝ :=
  𝔼 F, g (update F k c)

/-- In the coordinates `F = update (c • w) k c`, an elementary shear of `w` off `k` is an
elementary move of `F`. -/
private theorem update_smul_shear {i j k : Fin H} (hik : i ≠ k) (hjk : j ≠ k) (c : ZMod P)
    (w : Fin H → ZMod P) :
    update (c • update w i (w i + w j)) k c = elementaryMove i j (update (c • w) k c) := by
  funext t
  simp only [elementaryMove, update_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp_all [mul_add]

/-- In the coordinates `F = update (c • w) k c`, a unit translation of `w` off `k` is the
elementary move adding `F k = c`. -/
private theorem update_smul_translate {i k : Fin H} (hik : i ≠ k) (c : ZMod P)
    (w : Fin H → ZMod P) :
    update (c • update w i (w i + 1)) k c = elementaryMove i k (update (c • w) k c) := by
  funext t
  simp only [elementaryMove, update_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp_all [mul_add]

/-- **The fibers**: on `{F k ≠ 0}`, `g` is close to its averages over the fibers `{F k = c}`. -/
private theorem fiber_bound (hH : 3 ≤ H) (k : Fin H) (g : (Fin H → ZMod P) → ℝ) :
    𝔼 F, nz (F k) * (g F - fib g k (F k)) ^ 2 ≤ 2048 * H * dir g := by
  set Ψ : ZMod P → (Fin H → ZMod P) → (Fin H → ZMod P) := fun c w ↦ update (c • w) k c
  set G : ZMod P × (Fin H → ZMod P) → ℝ := fun q ↦ nz q.1 * g (Ψ q.1 q.2)
  set P4 := pairShearTranslationMove (H := H) (L := P) (Equiv.refl (ZMod P)) (Equiv.refl (ZMod P))
  have hfib {c : ZMod P} (hc : c ≠ 0) (φ : (Fin H → ZMod P) → ℝ) :
      𝔼 w, φ (Ψ c w) = 𝔼 F, φ (update F k c) :=
    Fintype.expect_equiv (Equiv.piCongrRight fun _ ↦ Equiv.mulLeft₀ c hc) _ _ fun _ ↦ rfl
  have hpush (f : (Fin H → ZMod P) → ℝ) :
      𝔼 q : ZMod P × (Fin H → ZMod P), nz q.1 * f (Ψ q.1 q.2) = 𝔼 F, nz (F k) * f F := by
    rw [Fintype.expect_prod_type, ← Fintype.expect_expect_update (fun F ↦ nz (F k) * f F) k]
    conv_rhs => rw [expect_comm]
    exact expect_congr rfl fun c _ ↦ by by_cases hc : c = 0 <;> simp [nz, hc, hfib]
  have hL : 𝔼 q, (G q - 𝔼 w, G (q.1, w)) ^ 2 = 𝔼 F, nz (F k) * (g F - fib g k (F k)) ^ 2 := by
    rw [← hpush fun F ↦ (g F - fib g k (F k)) ^ 2]
    exact expect_congr rfl fun ⟨c, w⟩ _ ↦ by by_cases hc : c = 0 <;> simp [G, nz, hc, hfib, Ψ]
  have hmv (i j : Fin H) {a b : Fin H} (m : Fin 4) (hab : b ≠ a)
      (hM : ∀ c w, Ψ c (P4 i j m (c, w)).2 = elementaryMove a b (Ψ c w)) :
      𝔼 q, (G (P4 i j m q) - G q) ^ 2 ≤ dir g := by
    have h1 (q : ZMod P × (Fin H → ZMod P)) : (P4 i j m q).1 = q.1 := by fin_cases m <;> rfl
    rw [show 𝔼 q, (G (P4 i j m q) - G q) ^ 2 = 𝔼 q : ZMod P × (Fin H → ZMod P),
        nz q.1 * (g (elementaryMove a b (Ψ q.1 q.2)) - g (Ψ q.1 q.2)) ^ 2 from
      expect_congr rfl fun ⟨c, w⟩ _ ↦ by by_cases hc : c = 0 <;> simp [G, nz, hc, h1, hM],
      hpush fun F ↦ (g (elementaryMove a b F) - g F) ^ 2]
    exact (expect_le_expect fun _ _ ↦ mul_le_of_le_one_left (sq_nonneg _) (nz_le_one _)).trans <|
      (single_le_sum (f := fun b ↦ 𝔼 F, (g (elementaryMove a b F) - g F) ^ 2)
        (fun _ _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _) (mem_erase.2 ⟨hab, mem_univ b⟩)).trans
        (single_le_sum (f := fun a ↦ ∑ b ∈ univ.erase a, 𝔼 F, (g (elementaryMove a b F) - g F) ^ 2)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ a))
  refine hL.symm.trans_le <| (Fintype.expect_sq_sub_expect_le_sum_expect_sq_sub_update G).trans <|
    (sum_le_sum (g := fun _ : Fin H ↦ 2048 * dir g) fun i _ ↦ ?_).trans_eq ?_
  · rcases eq_or_ne i k with rfl | hik
    · have hk (q : ZMod P × (Fin H → ZMod P)) (a : ZMod P) : Ψ q.1 (update q.2 i a) = Ψ q.1 q.2 :=
        funext fun t ↦ by by_cases ht : t = i <;> simp [Ψ, ht]
      simp only [G, hk, Fintype.expect_const, sub_self, zero_pow two_ne_zero, expect_const_zero]
      exact mul_nonneg (by norm_num)
        (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _)
    · obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card (s := {i, k}) (t := univ)
        (card_le_two.trans_lt (by simpa [Fintype.card_fin] using (by omega : 2 < H)))
      obtain ⟨hji, hjk⟩ : j ≠ i ∧ j ≠ k := by
        simpa only [mem_insert, mem_singleton, not_or] using hj
      refine (expect_sq_sub_expect_update_le_pairShearTranslation (Equiv.refl _) (Equiv.refl _)
        hji.symm G).trans ?_
      rw [Fin.sum_univ_four]
      linarith [hmv i j 0 hji (update_smul_shear hik hjk),
        hmv i j 1 hji.symm (update_smul_shear hjk hik),
        hmv i j 2 hik.symm (update_smul_translate hik),
        hmv i j 3 hjk.symm (update_smul_translate hjk)]
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- **Gluing two fibrations**: for `k ≠ l`, the fiber averages over `{F k = c}` and `{F l = d}`
differ little on independent nonzero values `c` and `d`. -/
private theorem expect_nz_nz_sq_le {k l : Fin H} (hkl : k ≠ l) (g : (Fin H → ZMod P) → ℝ) :
    𝔼 c, 𝔼 d, nz c * nz d * (fib g k c - fib g l d) ^ 2 ≤
      2 * 𝔼 F, nz (F k) * (g F - fib g k (F k)) ^ 2 +
        2 * 𝔼 F, nz (F l) * (g F - fib g l (F l)) ^ 2 := by
  rw [← Fintype.expect_apply_pair (fun c d ↦ nz c * nz d * (fib g k c - fib g l d) ^ 2) hkl,
    mul_expect, mul_expect, ← expect_add_distrib]
  refine expect_le_expect fun F _ ↦ ?_
  unfold nz
  split_ifs <;> nlinarith [sq_nonneg (2 * g F - fib g k (F k) - fib g l (F l)),
    sq_nonneg (g F - fib g k (F k)), sq_nonneg (g F - fib g l (F l))]

/-- The second moments of two functions about the weighted mean `ȳ` of the second, on the
nonzero values, are controlled by their pairwise squared difference. -/
private theorem expect_nz_sq_sub_le (X Y : ZMod P → ℝ) :
    (1 / 2) * 𝔼 c, nz c * (X c - (𝔼 d, nz d * Y d) / 𝔼 d : ZMod P, nz d) ^ 2 ≤
        𝔼 c, 𝔼 d, nz c * nz d * (X c - Y d) ^ 2 ∧
      (1 / 2) * 𝔼 d, nz d * (Y d - (𝔼 d, nz d * Y d) / 𝔼 d : ZMod P, nz d) ^ 2 ≤
        𝔼 c, 𝔼 d, nz c * nz d * (X c - Y d) ^ 2 := by
  set W : ℝ := 𝔼 d : ZMod P, nz d with hW
  set y : ℝ := (𝔼 d, nz d * Y d) / W
  have hyW : y * W = _ := div_mul_cancel₀ _ (by linarith [hW, half_le_expect_nz (P := P)])
  rw [show 𝔼 c, 𝔼 d, nz c * nz d * (X c - Y d) ^ 2 =
      W * 𝔼 c, nz c * (X c - y) ^ 2 + W * 𝔼 d, nz d * (Y d - y) ^ 2 by
    simp only [show ∀ c d, nz c * nz d * (X c - Y d) ^ 2 = nz d * (nz c * (X c - y) ^ 2) -
        2 * (nz c * (X c - y)) * (nz d * Y d - y * nz d) + nz c * (nz d * (Y d - y) ^ 2) from
      fun _ _ ↦ by ring, expect_add_distrib, expect_sub_distrib, ← expect_mul, ← mul_expect,
      ← hW, hyW, sub_self, mul_zero, sub_zero]]
  have hnn (f : ZMod P → ℝ) : 0 ≤ 𝔼 c, nz c * (f c - y) ^ 2 :=
    expect_nonneg fun c _ ↦ mul_nonneg (nz_nonneg c) (sq_nonneg _)
  constructor <;> nlinarith [half_le_expect_nz (P := P), hnn X, hnn Y]

/-- **The Poincaré inequality for the elementary moves on the nonzero vectors** of `(ZMod P) ^ H`,
for a prime `P` and `H ≥ 3`, uniformly in `P`: every real function `g` has, about some constant, a
second moment on the nonzero vectors at most `36864 H²` times its total squared change along the
elementary moves `F ↦ F + F b • e a`, `a ≠ b`. -/
theorem exists_expect_sq_sub_le_elementaryMove (hH : 3 ≤ H) (g : (Fin H → ZMod P) → ℝ) :
    ∃ m : ℝ, 𝔼 F, (if F = 0 then 0 else (g F - m) ^ 2) ≤
      36864 * H ^ 2 * ∑ a, ∑ b ∈ univ.erase a, 𝔼 F, (g (elementaryMove a b F) - g F) ^ 2 := by
  set k₀ : Fin H := ⟨0, by omega⟩
  set k₁ : Fin H := ⟨1, by omega⟩
  set B := 2048 * (H : ℝ) * dir g
  set ybar := (𝔼 d, nz d * fib g k₀ d) / 𝔼 d : ZMod P, nz d
  have hS (k : Fin H) : 𝔼 F, nz (F k) * (g F - fib g k (F k)) ^ 2 ≤ B := fiber_bound hH k g
  refine ⟨ybar, (expect_le_expect (g := fun F ↦ ∑ k, nz (F k) * (g F - ybar) ^ 2)
    fun F _ ↦ ?_).trans ?_⟩
  · split_ifs with hF
    · exact sum_nonneg fun _ _ ↦ mul_nonneg (nz_nonneg _) (sq_nonneg _)
    · obtain ⟨k, hk : F k ≠ 0⟩ := Function.ne_iff.1 hF
      exact (by simp [nz, hk] : (g F - ybar) ^ 2 = nz (F k) * (g F - ybar) ^ 2).trans_le <|
        single_le_sum (fun _ _ ↦ mul_nonneg (nz_nonneg _) (sq_nonneg _)) (mem_univ k)
  · rw [expect_sum_comm]
    refine (sum_le_sum (g := fun _ : Fin H ↦ 18 * B) fun k _ ↦ ?_).trans_eq ?_
    · have hsplit : 𝔼 F, nz (F k) * (g F - ybar) ^ 2 ≤
          2 * 𝔼 F, nz (F k) * (g F - fib g k (F k)) ^ 2 +
          2 * 𝔼 c, nz c * (fib g k c - ybar) ^ 2 := by
        rw [show 𝔼 c, nz c * (fib g k c - ybar) ^ 2 =
            𝔼 F : Fin H → ZMod P, nz (F k) * (fib g k (F k) - ybar) ^ 2 from by
              rw [← Fintype.expect_expect_update
                (fun F : Fin H → ZMod P ↦ nz (F k) * (fib g k (F k) - ybar) ^ 2) k]
              simp only [update_self, Fintype.expect_const],
          mul_expect, mul_expect, ← expect_add_distrib]
        exact expect_le_expect fun F _ ↦ by
          nlinarith [mul_nonneg (nz_nonneg (F k)) (sq_nonneg (g F - 2 * fib g k (F k) + ybar))]
      rcases eq_or_ne k k₀ with rfl | hk
      · linarith [expect_nz_nz_sq_le (by simp [k₀, k₁, Fin.ext_iff] : k₁ ≠ k₀) g,
          (expect_nz_sq_sub_le (fib g k₁) (fib g k₀)).2, hS k₀, hS k₁]
      · linarith [expect_nz_nz_sq_le hk g,
          (expect_nz_sq_sub_le (fib g k) (fib g k₀)).1, hS k, hS k₀]
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, B]
      ring

end Cslib.RotationMap
