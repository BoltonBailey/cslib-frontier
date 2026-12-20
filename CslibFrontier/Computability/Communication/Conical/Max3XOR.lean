/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.XORRelaxation
import CslibFrontier.Computability.Communication.Conical.XORExpansion
import CslibFrontier.Computability.Communication.Conical.XORSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential size of common linear relaxations for Max 3-XOR

The instance in `xor_gap` has a local probability functional of value one even
though every assignment satisfies at most a fraction `1 / 2 + γ` of the equations.
The number of variables is linear in the local width and the replication
factor is constant. Padding then gives `max3XOR_lp_lower_bound` at every
sufficiently large number of variables, for any fixed factor strictly between
one and two.
-/

public section

namespace Cslib.Communication.Conical

/-- Linear-width local probability gaps for systems of three-variable parity equations.
The constant `K` is independent of the width. -/
theorem xor_gap {γ : ℝ} (hγ : 0 < γ) :
    ∃ K : ℕ, 0 < K ∧ ∀ d : ℕ, 0 < d →
      ∃ M : ℕ, 0 < M ∧ ∃ (T : Fin M → Finset (Fin (K * d))) (b : Fin M → Bool),
        (∀ i, (T i).card = 3) ∧ (∀ z, score T b z ≤ 1 / 2 + γ) ∧
        ∃ Λ : ((Fin (K * d) → Bool) → ℝ) →ₗ[ℝ] ℝ, Λ 1 = 1 ∧
          (∀ τ, width τ < d → 0 ≤ Λ (subcube τ)) ∧ Λ (score T b) = 1 := by
  obtain ⟨D, hD, hs⟩ := exists_xor_signs hγ
  obtain ⟨C, hC, hT⟩ := exists_expanding_triples D hD
  refine ⟨3 * (C * 10), by positivity, ?_⟩
  intro d hd
  rw [show 3 * (C * 10) * d = 3 * (C * (10 * d)) by ring]
  let n := C * (10 * d)
  have hn : 1 ≤ n := Nat.mul_pos hC (Nat.mul_pos (by decide) hd)
  have hM : 0 < D * n := Nat.mul_pos hD hn
  let : NeZero (D * n) := ⟨hM.ne'⟩
  obtain ⟨T, hcard, hexp⟩ := hT n hn
  obtain ⟨b, hval⟩ := hs n hn (predictedParity T)
  refine ⟨D * n, hM, T, b, hcard, hval, exists_xor_functional T b hd ?_⟩
  intro S hS hsize
  have h := hexp S hS (Nat.mul_le_mul_left C hsize)
  exact lt_five_mul_card_boundary T S hcard (by omega)

private theorem absorb_gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℕ, ∀ d s : ℕ, a ≤ d → 4 ^ d * δ ^ 2 ≤ (s : ℝ) + 1 → 2 ^ d ≤ s := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (2 / δ ^ 2) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨a, ?_⟩
  intro d s hd hs
  have h2 : 2 ≤ (2 : ℝ) ^ d * δ ^ 2 :=
    ((div_le_iff₀ (by positivity : 0 < δ ^ 2)).mp
      (ha.le.trans (pow_le_pow_right₀ (by norm_num) hd)))
  have h : (2 : ℝ) * 2 ^ d ≤ (s : ℝ) + 1 := calc
    _ = (2 : ℝ) ^ d * 2 := mul_comm _ _
    _ ≤ 2 ^ d * (2 ^ d * δ ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 4 ^ d * δ ^ 2 := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_assoc]
    _ ≤ _ := hs
  have hn : 2 * 2 ^ d ≤ s + 1 := by exact_mod_cast h
  have : 0 < (2 : ℕ) ^ d := by positivity
  omega

/-- For any fixed improvement over factor two, every common LP relaxation on `N`
variables needs exponentially many inequalities, even with arbitrary extra variables,
linear equations and affine objectives. The bound holds for all sufficiently large `N`. -/
theorem max3XOR_lp_lower_bound {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ K N₀ : ℕ, 0 < K ∧ ∀ N : ℕ, N₀ ≤ N → ∀ {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
      {V : (Fin N → Bool) → ι → ℝ} {s : ℕ}, IsXORRelaxation P V (2 - ε) →
        HasExtendedFormulation P s → 2 ^ (N / K) ≤ s := by
  obtain ⟨B, hB, hg⟩ := xor_gap (show 0 < ε / 8 by positivity)
  obtain ⟨a, ha⟩ := absorb_gap (show 0 < ε / 4 by positivity)
  let K := B * 10002
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, (4 + a) * K, hK, ?_⟩
  intro N hN ι _ P V s h hEF
  let d := N / K
  have hd : 4 + a ≤ d := (Nat.le_div_iff_mul_le hK).mpr hN
  have hpad : B * d * 10002 ≤ N := calc
    _ = d * K := by unfold K; ring
    _ ≤ _ := Nat.div_mul_le_self N K
  obtain ⟨M, hM, T, b, hT, hval, Λ, hΛ, hpos, hgap⟩ := hg d (by omega)
  have hscore (z) : (2 - ε) * score T b z ≤ 1 - ε / 4 := calc
    _ ≤ (2 - ε) * (1 / 2 + ε / 8) := mul_le_mul_of_nonneg_left (hval z) (by linarith)
    _ ≤ _ := by nlinarith [sq_nonneg ε]
  apply ha d s (by omega)
  exact h.lower_bound hEF hpad hM T b hT (by omega) (by linarith) hscore Λ hΛ hpos
    (by positivity) (by linarith)

end Cslib.Communication.Conical
