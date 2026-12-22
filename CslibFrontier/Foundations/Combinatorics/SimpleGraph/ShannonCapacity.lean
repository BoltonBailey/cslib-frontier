/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/ShannonCapacity.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.StrongProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Analysis.Supermultiplicative

/-!
# The Shannon capacity of a graph

Let `G` be the confusability graph of a noisy channel with finite input alphabet `V`: two letters
are adjacent when the channel can map them to the same output. A zero-error code of block length
`k` is an independent set of the strong power `strongPow G k`, so `α(Gᵏ)^(1/k)` letters per symbol
can be sent without error. The *Shannon capacity* (zero-error capacity) of `G` is
`Θ(G) = sup_{k ≥ 1} α(Gᵏ)^(1/k)` [Shannon1956].

Since `α(Gᵐ⁺ⁿ) ≥ α(Gᵐ) α(Gⁿ)`, the sequence `α(Gᵏ)` is supermultiplicative and Fekete's lemma
(`Cslib.ForMathlib.tendsto_rpow_inv_csSup_of_supermultiplicative`, from Mathlib's
`Submultiplicative.tendsto_lim`) shows that the supremum is also the limit
(`SimpleGraph.tendsto_shannonCapacity`); accounts of the capacity use either form.
We define `Θ(G)` as the supremum over `k + 1`, which gives the same value.

## Main definitions

* `SimpleGraph.shannonCapacity`: `Θ(G) = ⨆ k, α(Gᵏ⁺¹)^(1/(k+1))`.

## Main results

* `SimpleGraph.indepNum_le_shannonCapacity`: `α(G) ≤ Θ(G)`.
* `SimpleGraph.shannonCapacity_le`: `Θ(G) ≤ t` when `α(Gᵏ) ≤ tᵏ` for every `k ≥ 1`.
* `SimpleGraph.shannonCapacity_le_natCard`: `Θ(G) ≤ |V|`.
* `SimpleGraph.tendsto_shannonCapacity`: `α(Gᵏ)^(1/k) → Θ(G)` (Fekete).

## References

* [C. E. Shannon, *The zero error capacity of a noisy channel*][Shannon1956]
-/

public section

open Filter Topology Cslib.ForMathlib.SimpleGraph

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The **Shannon capacity** of a finite graph `G`: the supremum of `α(Gᵏ)^(1/k)` over the strong
powers `Gᵏ = strongPow G k`, `k ≥ 1`. It is also the limit of this sequence
(`SimpleGraph.tendsto_shannonCapacity`). The finite vertex type ensures that `indepNum` (`sSup` in
`ℕ`) measures maximum independent-set sizes rather than returning `0` when unbounded. -/
-- Finiteness restricts the public domain; `indepNum` and `iSup` themselves do not require it.
@[nolint unusedArguments]
noncomputable def shannonCapacity [Finite V] (G : SimpleGraph V) : ℝ :=
  ⨆ k : ℕ, ((strongPow G (k + 1)).indepNum : ℝ) ^ ((k + 1 : ℝ)⁻¹)

/-- Taking `(k + 1)`-th roots: `a ≤ t ^ (k + 1)` gives `a ^ (k + 1)⁻¹ ≤ t`. -/
private theorem rpow_inv_succ_le_of_le_pow {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (k : ℕ)
    (h : a ≤ t ^ (k + 1)) : a ^ ((k + 1 : ℝ)⁻¹) ≤ t :=
  (Real.rpow_inv_le_iff_of_pos ha ht (by positivity)).2 (by exact_mod_cast h)

theorem rpow_indepNum_strongPow_le_natCard [Finite V] (k : ℕ) :
    ((strongPow G (k + 1)).indepNum : ℝ) ^ ((k + 1 : ℝ)⁻¹) ≤ Nat.card V :=
  rpow_inv_succ_le_of_le_pow (Nat.cast_nonneg _) (Nat.cast_nonneg _) k
    (by exact_mod_cast indepNum_strongPow_le (k + 1))

theorem bddAbove_range_rpow_indepNum_strongPow [Finite V] :
    BddAbove (Set.range fun k : ℕ => ((strongPow G (k + 1)).indepNum : ℝ) ^ ((k + 1 : ℝ)⁻¹)) :=
  ⟨Nat.card V, by rintro _ ⟨k, rfl⟩; exact rpow_indepNum_strongPow_le_natCard k⟩

theorem rpow_indepNum_strongPow_le_shannonCapacity [Finite V] (k : ℕ) :
    ((strongPow G (k + 1)).indepNum : ℝ) ^ ((k + 1 : ℝ)⁻¹) ≤ G.shannonCapacity :=
  le_ciSup bddAbove_range_rpow_indepNum_strongPow k

theorem shannonCapacity_nonneg [Finite V] : 0 ≤ G.shannonCapacity :=
  Real.iSup_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- The independence number is a lower bound for the Shannon capacity (codes of block length
one). -/
theorem indepNum_le_shannonCapacity [Finite V] : (G.indepNum : ℝ) ≤ G.shannonCapacity := by
  simpa [indepNum_strongPow_one] using rpow_indepNum_strongPow_le_shannonCapacity (G := G) 0

/-- To bound the Shannon capacity by `t` it suffices that `α(Gᵏ) ≤ tᵏ` for every `k ≥ 1`. -/
theorem shannonCapacity_le [Finite V] {t : ℝ}
    (h : ∀ k : ℕ, ((strongPow G (k + 1)).indepNum : ℝ) ≤ t ^ (k + 1)) :
    G.shannonCapacity ≤ t := by
  have ht : 0 ≤ t := by simpa using (Nat.cast_nonneg _).trans (h 0)
  exact ciSup_le fun k => rpow_inv_succ_le_of_le_pow (Nat.cast_nonneg _) ht k (h k)

theorem shannonCapacity_le_natCard [Finite V] : G.shannonCapacity ≤ Nat.card V :=
  ciSup_le rpow_indepNum_strongPow_le_natCard

theorem shannonCapacity_eq_zero_of_isEmpty [IsEmpty V] : G.shannonCapacity = 0 :=
  le_antisymm (by simpa using G.shannonCapacity_le_natCard) shannonCapacity_nonneg

/-- **Fekete's lemma for the Shannon capacity**: `α(Gᵏ)^(1/k)` converges to `Θ(G)`. -/
theorem tendsto_shannonCapacity [Finite V] :
    Tendsto (fun k : ℕ => ((strongPow G (k + 1)).indepNum : ℝ) ^ ((k + 1 : ℝ)⁻¹)) atTop
      (𝓝 G.shannonCapacity) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [shannonCapacity_eq_zero_of_isEmpty]
    refine tendsto_const_nhds.congr fun k => ?_
    have h0 : (strongPow G (k + 1)).indepNum = 0 := by
      simpa using indepNum_strongPow_le (G := G) (k + 1)
    rw [h0, Nat.cast_zero, Real.zero_rpow (by positivity)]
  set a : ℕ → ℝ := fun n => ((strongPow G n).indepNum : ℝ) with ha
  have hapos : ∀ n, 0 < a n := fun _ => Nat.cast_pos.2 one_le_indepNum
  -- the roots over `n ≥ 1` are the roots over `k + 1`
  have himage : (fun n : ℕ => a n ^ (n : ℝ)⁻¹) '' Set.Ici 1 =
      Set.range fun k : ℕ => ((strongPow G (k + 1)).indepNum : ℝ) ^ ((k + 1 : ℝ)⁻¹) := by
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Set.mem_Ici.1 hn)
      exact ⟨k, by simp [ha]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k + 1, Set.mem_Ici.2 (Nat.le_add_left 1 k), by simp [ha]⟩
  have hF := Cslib.ForMathlib.tendsto_rpow_inv_csSup_of_supermultiplicative hapos
    (fun m n => by
      simpa only [ha, Nat.cast_mul] using
        (Nat.cast_le (α := ℝ)).2 (indepNum_strongPow_add (G := G) m n))
    (himage ▸ bddAbove_range_rpow_indepNum_strongPow)
  rw [himage, sSup_range] at hF
  simpa [ha, shannonCapacity] using (tendsto_add_atTop_iff_nat 1).2 hF

end SimpleGraph
