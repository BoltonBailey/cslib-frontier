/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Data.Int.CardIntervalMod

/-!
# Reducing a uniform value modulo `q`

A uniform value below `N`, read in `ZMod q`, is close to uniform: each residue has `⌊N / q⌋` or
`⌊N / q⌋ + 1` preimages, so the statistical distance to the uniform distribution on `ZMod q` is at
most `(N mod q) / N`, and hence at most `q / N` (`dist_map_natCast_uniformOfFintype_le`). With
`N = 2 ^ ℓ` fair bits this gives an efficient approximately uniform sampler for `ZMod q`, with
distance at most `q / 2 ^ ℓ`; strict PPT machines cannot sample `ZMod q` exactly when `q` is not
a power of two.

## Main results

* `Cslib.Probability.PMF.uniformOfFintype_fin_bind`: for nonzero `M`, uniform draws from `Fin M`
  and `ZMod M` agree.
* `Cslib.Probability.PMF.toReal_map_natCast_apply`: real probability mass of each residue mod `q`.
* `Cslib.Probability.PMF.dist_map_natCast_uniformOfFintype_le`: distance at most `(N mod q) / N`.
* `Cslib.Probability.PMF.dist_map_natCast_uniformOfFintype_le_div`: distance at most `q / N`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 3.11.
-/

public section

namespace Cslib.Probability.PMF

/-- A uniform draw from `Fin M` is a uniform draw from `ZMod M`, read through `val`. -/
theorem uniformOfFintype_fin_bind {α : Type*} (M : ℕ) [NeZero M] (f : ℕ → PMF α) :
    ((PMF.uniformOfFintype (Fin M)).bind fun i => f i.val) =
      (PMF.uniformOfFintype (ZMod M)).bind fun r => f r.val := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne M) with ⟨m, rfl⟩
  rfl

/-- The mass of a residue: `⌊N / q⌋` preimages, plus one for the residues below `N mod q`. -/
theorem toReal_map_natCast_apply (N q : ℕ) [NeZero N] [NeZero q] (r : ZMod q) :
    (((PMF.uniformOfFintype (Fin N)).map fun x => (x.val : ZMod q)) r).toReal =
      ((N / q + if r.val < N % q then 1 else 0 : ℕ) : ℝ) / N := by
  classical
  rw [map_apply_eq_toOuterMeasure, toOuterMeasure_uniformOfFintype_toReal, Fintype.card_fin]
  congr 2
  have hcount := Nat.count_modEq_card (b := N) (NeZero.pos q) r.val
  rw [Nat.mod_eq_of_lt (ZMod.val_lt r), Nat.count_eq_card_filter_range] at hcount
  rw [← hcount]
  refine Finset.card_bij (fun x _ => x.val) (fun x hx => ?_) (fun _ _ _ _ h => Fin.ext h)
    fun k hk => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_range, x.isLt] at hx ⊢
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (hx.trans (ZMod.natCast_zmod_val r).symm)
  · simp only [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨⟨k, hk.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hk.2).trans (ZMod.natCast_zmod_val r)

/-- **A uniform value reduced modulo `q`.** A uniform value below `N`, read in `ZMod q`, is within
statistical distance `(N mod q) / N` of the uniform distribution on `ZMod q`. -/
theorem dist_map_natCast_uniformOfFintype_le (N q : ℕ) [NeZero N] [NeZero q] :
    dist ((PMF.uniformOfFintype (Fin N)).map fun x => (x.val : ZMod q))
      (PMF.uniformOfFintype (ZMod q)) ≤ (N % q : ℕ) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hdiv : (N : ℝ) = q * (N / q : ℕ) + (N % q : ℕ) := by
    exact_mod_cast (Nat.div_add_mod N q).symm
  rw [dist_comm, dist_eq_sum_max_sub_zero]
  calc ∑ r : ZMod q, max ((PMF.uniformOfFintype (ZMod q) r).toReal -
          (((PMF.uniformOfFintype (Fin N)).map fun x => (x.val : ZMod q)) r).toReal) 0
      ≤ ∑ _r : ZMod q, ((N % q : ℕ) : ℝ) / (q * N) := Finset.sum_le_sum fun r _ => by
        rw [toReal_map_natCast_apply, uniformOfFintype_apply_toReal, ZMod.card]
        refine max_le ?_ (by positivity)
        have hge : ((N / q : ℕ) : ℝ) ≤ (N / q + if r.val < N % q then 1 else 0 : ℕ) := by
          exact_mod_cast Nat.le_add_right _ _
        have h1 : ((N / q : ℕ) : ℝ) / N ≤ _ := div_le_div_of_nonneg_right hge hN.le
        have h2 : (q : ℝ)⁻¹ - (N / q : ℕ) / N = (N % q : ℕ) / (q * N) := by
          field_simp; linarith
        linarith
    _ = (N % q : ℕ) / N := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        field_simp

/-- A uniform value below `N`, read in `ZMod q`, is within statistical distance `q / N` of the
uniform distribution on `ZMod q`. -/
theorem dist_map_natCast_uniformOfFintype_le_div (N q : ℕ) [NeZero N] [NeZero q] :
    dist ((PMF.uniformOfFintype (Fin N)).map fun x => (x.val : ZMod q))
      (PMF.uniformOfFintype (ZMod q)) ≤ q / N := by
  refine (dist_map_natCast_uniformOfFintype_le N q).trans ?_
  gcongr
  exact_mod_cast (Nat.mod_lt N (NeZero.pos q)).le

end Cslib.Probability.PMF
