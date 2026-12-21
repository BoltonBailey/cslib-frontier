/-
Copyright (c) 2026 Josh Liebow-Feeser, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PigeonLinear
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaRestriction
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The annihilator count for `ΠΣ` circuits of large rank

**Lemma 3.6** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]: if `S` is a set of `ΠΣ`
circuits over the bit pigeonhole variables, each of rank greater than `3 ℓ (k + 1)`, and
`|S| ≤ exp (k ^ 2 / m) / 4`, then some nonzero pigeon-linear function of degree at most `k`
annihilates every circuit in `S` (`exists_pigeonLinear_annihilator`).

The proof is the paper's counting argument, phrased with dimensions. Multiplication by a circuit of
rank `r` has rank at most the number `c` of sets of at most `k` of `m ℓ - r` coordinates on the
functions of degree at most `k` (`PiSigma.finrank_map_mulLeft_lowDegree_le`), so a space of such
functions of dimension greater than `|S| c` has a nonzero common annihilator of `S`
(`exists_annihilator_of_le_rank`). The pigeon-linear space has dimension
`N ≥ C(m, k) ℓ ^ k` (`choose_mul_pow_le_finrank_pigeonLinear`). The estimates
`c ≤ C(m ℓ - r + k, k) ≤ (ℓ (m - 2 k)) ^ k / k!` and `N ≥ (ℓ (m + 1 - k)) ^ k / k!` give
`c ≤ N exp (- k ^ 2 / m)`, hence `|S| c ≤ N / 4 < N`.

Unlike the paper, no hypothesis `1 ≤ k ≤ m` is needed: when no circuit of rank greater than
`3 ℓ (k + 1)` exists, `S` is empty and `p = 1` works.

## Main results

* `Cslib.Logic.PL.SemanticPC.exists_pigeonLinear_annihilator`: Lemma 3.6.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard Instances for
  Strong Semantic Proof Systems*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026],
  Definition 3.4 and Lemma 3.6 (pp. 21–22).
-/

public section

namespace Cslib.Logic.PL.SemanticPC

open Finset Module Cslib.BitString

/-- The rank of a `ΠΣ` circuit is at most the number of variables. -/
theorem PiSigma.rank_le_card {V : Type*} [Fintype V] (f : PiSigma V) :
    f.rank ≤ Fintype.card V := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact if hf : f.eval = 0 then by simp [PiSigma.rank, hf]
    else (f.rank_le_rank_mat hf).trans (Matrix.rank_le_card_width _)

/-- The numerical heart of Lemma 3.6: with `D = m ℓ - (3 ℓ (k + 1) + 1)`,
`s · C(D + k, k) < N` whenever `N ≥ C(m, k) ℓ ^ k` and `s ≤ exp (k ^ 2 / m) / 4`. -/
private theorem card_mul_choose_lt {m ℓ k N s : ℕ} (hℓ : 1 ≤ ℓ) (hm : 3 * (k + 1) < m)
    (hN : m.choose k * ℓ ^ k ≤ N) (hs : (s : ℝ) ≤ Real.exp ((k : ℝ) ^ 2 / m) / 4) :
    s * (m * ℓ - (3 * ℓ * (k + 1) + 1) + k).choose k < N := by
  set D := m * ℓ - (3 * ℓ * (k + 1) + 1)
  set B := m + 1 - k
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hbase : ((D + k : ℕ) : ℝ) ≤ (ℓ : ℝ) * B * Real.exp (-((k : ℝ) / m)) :=
    (show ((D + k : ℕ) : ℝ) ≤ (ℓ : ℝ) * B * (1 - (k : ℝ) / m) by
      rw [Nat.cast_add, Nat.cast_sub (by nlinarith : 3 * ℓ * (k + 1) + 1 ≤ m * ℓ),
        Nat.cast_sub (by omega : k ≤ m + 1), one_sub_div hmpos.ne', mul_div_assoc',
        le_div_iff₀ hmpos]
      push_cast
      nlinarith [show (3 * (k + 1) : ℝ) < m by exact_mod_cast hm,
        show (k : ℝ) ≤ ℓ * k by nlinarith [show (1 : ℝ) ≤ ℓ by exact_mod_cast hℓ],
        mul_nonneg (Nat.cast_nonneg ℓ) (sq_nonneg (k : ℝ))]).trans
    (mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (by positivity))
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (Nat.mul_pos (Nat.choose_pos (by omega)) (pow_pos (by omega) k)).trans_le hN
  exact_mod_cast (calc
    (s : ℝ) * ((D + k).choose k : ℝ)
      ≤ (Real.exp ((k : ℝ) ^ 2 / m) / 4) * (((D + k : ℕ) : ℝ) ^ k / k.factorial) :=
        mul_le_mul hs (Nat.choose_le_pow_div k _) (Nat.cast_nonneg _) (by positivity)
    _ ≤ (Real.exp ((k : ℝ) ^ 2 / m) / 4) *
          (((ℓ : ℝ) * B * Real.exp (-((k : ℝ) / m))) ^ k / k.factorial) := by gcongr
    _ = (B : ℝ) ^ k / k.factorial * (ℓ : ℝ) ^ k / 4 := by
        rw [mul_pow, mul_pow, ← Real.exp_natCast_mul,
          show (k : ℝ) * -((k : ℝ) / m) = -((k : ℝ) ^ 2 / m) by ring, Real.exp_neg]
        field_simp
    _ ≤ (N : ℝ) / 4 := div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (Nat.pow_le_choose k m) (by positivity)).trans
          (by exact_mod_cast hN)) (by norm_num)
    _ < N := by linarith)

/-- **Lemma 3.6 (annihilator count).** Let `S` be a finite set of `ΠΣ` circuits over the bit
pigeonhole variables, each of rank greater than `3 ℓ (k + 1)`. If
`|S| ≤ exp (k ^ 2 / m) / 4`, some nonzero pigeon-linear function of degree at most `k`
annihilates every circuit in `S`. -/
theorem exists_pigeonLinear_annihilator {m ℓ k : ℕ} (S : Finset (PiSigma (Fin m × Fin ℓ)))
    (hrank : ∀ f ∈ S, 3 * ℓ * (k + 1) < f.rank)
    (hS : (#S : ℝ) ≤ Real.exp ((k : ℝ) ^ 2 / m) / 4) :
    ∃ p ∈ pigeonLinear m ℓ k, p ≠ 0 ∧ ∀ f ∈ S, f.eval * p = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · exact ⟨1, monomial_empty (R := ZMod 2) ▸ Submodule.subset_span ⟨∅, ⟨by simp, by simp⟩, rfl⟩,
      one_ne_zero, by simp⟩
  have hcardV : Fintype.card (Fin m × Fin ℓ) = m * ℓ := by simp
  have hbig : 3 * ℓ * (k + 1) < m * ℓ := (hrank f₀ hf₀).trans_le (hcardV ▸ f₀.rank_le_card)
  obtain ⟨p, hp0, hann⟩ := exists_annihilator_of_le_rank (r := 3 * ℓ * (k + 1) + 1)
    (S.image PiSigma.eval) (fun _ hg => (mem_image.1 hg).imp fun f hf => ⟨hf.2, hrank f hf.1⟩)
    (pigeonLinear_le_lowDegree m ℓ k) LinearMap.id (by
      rw [hcardV, LinearMap.range_id, finrank_top]
      exact (Nat.mul_le_mul card_image_le (card_filter_card_le_le_add_choose _ k)).trans_lt
        (card_mul_choose_lt (Nat.pos_of_ne_zero fun h => by simp [h] at hbig)
          (Nat.lt_of_mul_lt_mul_right (a := ℓ) (by linarith))
          (choose_mul_pow_le_finrank_pigeonLinear m ℓ k) hS))
  exact ⟨p, p.property, fun h => hp0 (Subtype.ext h), fun f hf => hann _ (mem_image_of_mem _ hf)⟩

end Cslib.Logic.PL.SemanticPC
