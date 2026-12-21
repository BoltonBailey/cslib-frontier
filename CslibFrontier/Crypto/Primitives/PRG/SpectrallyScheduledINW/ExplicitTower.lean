/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRG.SpectrallyScheduledINW.DoublyExpSchedule
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Combinatorics.Expander.Power
import CslibFrontier.Foundations.Combinatorics.Expander.Reindex
import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
import CslibFrontier.Foundations.Data.BitString.ZModPow2
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit unconditional `O(log n)`-seed `SS-INW` tower via `shearTranslation`

This module instantiates the doubly-exponential spectrally-scheduled INW tower
(`HasDoublyExpSchedule`) unconditionally using powered lazy shear-translation expanders
(`(shearTranslation (2 ^ m)).lazy`). Because each lazy shear-translation expander has unconditional
spectral expansion at most `1 - 1 / 8192` and degree `16 = 2 ^ 4`, raising it to the power
`mixingStepPow L d = 8192 * (L / 2 ^ (d + 1) + 5)` keeps every seed-space cardinality an even power
of two `2 ^ (2 * m)`, satisfies `HasDoublyExpSchedule` for every
`1 ≤ N ≤ 2 ^ L` (`hasDoublyExpSchedule_explicitMixingTower`), and achieves total seed length at
most `2 * a + 32768 * (L + 5 * R)` (`seedBits_explicitMixingTower_le`), giving an unconditional
`O(log n)`-seed PRG that `(1 / 6)`-fools arbitrary-width (`w ≤ n`) mixing permutation ROBPs
(`explicitMixingTower_logSeed_fools_mixingPermROBP`, `secure_explicitMixingTower`).

## Main definitions

* `Cslib.Crypto.PRG.INW.ShearLazyEdge`: the `16`-element edge-label type of
  `(shearTranslation M).lazy`.
* `Cslib.Crypto.PRG.INW.mixingStepPow`, `Cslib.Crypto.PRG.INW.explicitMixingHalfExp`,
  `Cslib.Crypto.PRG.INW.explicitMixingSeed`: exponent schedule, half-exponent tracker, and
  recursive seed type.
* `Cslib.Crypto.PRG.INW.explicitMixingTower`: explicit powered lazy shear-translation `INW.Tower`.
* `Cslib.Crypto.PRG.INW.explicitLogScale`: canonical logarithmic scale `Nat.log 2 (n + 1) + 1`.

## Main results

* `Cslib.Crypto.PRG.INW.hasDoublyExpSchedule_explicitMixingTower`: unconditional verification of
  `HasDoublyExpSchedule` for every `1 ≤ N ≤ 2 ^ L`.
* `Cslib.Crypto.PRG.INW.seedBits_explicitMixingTower_le`: explicit seed-length upper bound
  `2 * a + 32768 * (L + 5 * R)`.
* `Cslib.Crypto.PRG.INW.explicitMixingTower_logSeed_fools_mixingPermROBP`,
  `Cslib.Crypto.PRG.INW.secure_explicitMixingTower`: unconditional `O(log n)`-seed fooling and
  `Generator.Secure` bounds for arbitrary-width mixing permutation ROBPs.

## Implementation notes

* `ShearLazyEdge` has cardinality `16 = 2 ^ 4`, so appending `mixingStepPow L d` edge labels
  multiplies seed cardinality by `2 ^ (4 * mixingStepPow L d)`, preserving the even-exponent
  invariant `card = 2 ^ (2 * m)` needed to reindex `ZMod (2 ^ m) × ZMod (2 ^ m)` onto the previous
  seed type via explicit computable bit-level equivalences (`lazyShearEdgeEquiv`,
  `BitString.equivZModPow2`, `BitString.blocksEquiv`, and `Fin.appendEquiv`), making
  `explicitMixingTower` and `instFintypeExplicitMixingSeed` computable.
* `explicitLogScale n = Nat.log 2 (n + 1) + 1` is an `abbrev` rather than a `let`-binding in
  theorem statements, keeping the main theorems free of inline `let` expressions while remaining
  definitionally transparent for callers.

## References

* [R. Impagliazzo, N. Nisan, A. Wigderson, *Pseudorandomness for network
  algorithms*][ImpagliazzoNisanWigderson1994]
* [M. Koucký, P. Nimbhorkar, P. Pudlák, *Pseudorandom Generators for Group Products*][KNP2011]
-/

public section

namespace Cslib.Crypto.PRG.INW

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.RotationMap Finset
open scoped BigOperators NNReal

/-- The `16`-element edge-label type of `(shearTranslation M).lazy`. -/
abbrev ShearLazyEdge : Type := (Fin 4 × Bool) ⊕ (Fin 4 × Bool)

/-- Power exponent `8192 * (L / 2 ^ (d + 1) + 5)` at root-depth `d` for parameter `L`. -/
@[expose] def mixingStepPow (L d : ℕ) : ℕ :=
  8192 * (L / 2 ^ (d + 1) + 5)

/-- Canonical logarithmic scale parameter `⌊log₂(n + 1)⌋ + 1`, satisfying `n < 2 ^ L`. -/
abbrev explicitLogScale (n : ℕ) : ℕ :=
  Nat.log 2 (n + 1) + 1

private theorem lt_two_pow_explicitLogScale (n : ℕ) : n < 2 ^ explicitLogScale n :=
  lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_succ_log_self (by norm_num) (n + 1))

section ExplicitConstruction

variable (a L : ℕ)

/-- Half-exponent tracking `Fintype.card (explicitMixingSeed a L d r) = 2 ^ (2 * halfExp)`. -/
@[expose] def explicitMixingHalfExp : ℕ → ℕ → ℕ
  | _, 0 => a
  | d, r + 1 => explicitMixingHalfExp (d + 1) r + 2 * mixingStepPow L d

/-- Recursive seed type of the explicit shear-translation `SS-INW` tower. -/
@[expose] def explicitMixingSeed : ℕ → ℕ → Type
  | _, 0 => BitString (2 * a)
  | d, r + 1 => explicitMixingSeed (d + 1) r × (Fin (mixingStepPow L d) → ShearLazyEdge)

instance instFintypeExplicitMixingSeed :
    (d r : ℕ) → Fintype (explicitMixingSeed a L d r)
  | _, 0 => inferInstanceAs (Fintype (BitString (2 * a)))
  | d, r + 1 =>
      @instFintypeProd _ _ (instFintypeExplicitMixingSeed (d + 1) r) inferInstance

instance instNonemptyExplicitMixingSeed :
    (d r : ℕ) → Nonempty (explicitMixingSeed a L d r)
  | _, 0 => inferInstanceAs (Nonempty (BitString (2 * a)))
  | d, r + 1 =>
      @instNonemptyProd _ _ (instNonemptyExplicitMixingSeed (d + 1) r) inferInstance

/-- Computable equivalence identifying `explicitMixingSeed a L d r` with
`BitString (2 * explicitMixingHalfExp a L d r)`. -/
private def explicitMixingSeedEquiv :
    (d r : ℕ) → explicitMixingSeed a L d r ≃ BitString (2 * explicitMixingHalfExp a L d r)
  | _, 0 => Equiv.refl _
  | d, r + 1 =>
    ((explicitMixingSeedEquiv (d + 1) r).prodCongr
      ((Equiv.piCongrRight fun _ => lazyShearEdgeEquiv.symm).trans
        (blocksEquiv (m := mixingStepPow L d) (k := 4)).symm)).trans <|
      (Fin.appendEquiv _ _).trans <|
        Equiv.arrowCongr (finCongr (by simp only [explicitMixingHalfExp]; omega)) (Equiv.refl Bool)

private theorem card_explicitMixingSeed (d r : ℕ) :
    Fintype.card (explicitMixingSeed a L d r) = 2 ^ (2 * explicitMixingHalfExp a L d r) := by
  simpa [BitString] using Fintype.card_congr (explicitMixingSeedEquiv a L d r)

/-- Computable equivalence identifying the `ZMod (2 ^ m) × ZMod (2 ^ m)` vertex space of
`shearTranslation (2 ^ m)` with the previous level's seed space `explicitMixingSeed a L (d + 1) r`.
-/
private def explicitMixingEquiv (d r : ℕ) :
    (ZMod (2 ^ explicitMixingHalfExp a L (d + 1) r) ×
      ZMod (2 ^ explicitMixingHalfExp a L (d + 1) r)) ≃
    explicitMixingSeed a L (d + 1) r :=
  let m := explicitMixingHalfExp a L (d + 1) r
  (((equivZModPow2 m).symm.prodCongr (equivZModPow2 m).symm).trans <|
    (Fin.appendEquiv m m).trans <|
      Equiv.arrowCongr (finCongr (two_mul m).symm) (Equiv.refl Bool)).trans
    (explicitMixingSeedEquiv a L (d + 1) r).symm

/-- Explicit computable `INW.Tower` over `BitString (2 * a)` using powered lazy
`shearTranslation` graphs reindexed onto the binary seed spaces. -/
def explicitMixingTower :
    (d r : ℕ) → Tower (BitString (2 * a)) r (explicitMixingSeed a L d r)
  | _, 0 => Tower.base
  | d, r + 1 =>
    let prev := explicitMixingTower (d + 1) r
    let m := explicitMixingHalfExp a L (d + 1) r
    let G : RotationMap (explicitMixingSeed a L (d + 1) r)
        (Fin (mixingStepPow L d) → ShearLazyEdge) :=
      (((shearTranslation (2 ^ m)).lazy).pow (mixingStepPow L d)).reindex
        (explicitMixingEquiv a L d r)
    Tower.step prev G

end ExplicitConstruction

private theorem one_sub_inv_8192_pow_le_half :
    ((1 : ℝ) - 1 / 8192) ^ 8192 ≤ (1 : ℝ) / 2 := by
  calc ((1 : ℝ) - 1 / 8192) ^ 8192
      ≤ Real.exp (-(1 / 8192 : ℝ)) ^ 8192 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 8192 : ℝ))]) _
    _ = (Real.exp 1)⁻¹ := by
        rw [← Real.exp_natCast_mul, ← Real.exp_neg]
        norm_num
    _ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])

/-- Dyadic-exponent comparison: for `1 ≤ N ≤ 2 ^ L`, the ceiling exponent `L / 2 ^ (d + 1) + 1`
yields `(1 / 2) ^ (L / 2 ^ (d + 1) + 1) ≤ N ^ (-(2 ^ (-(d + 1))))`. -/
private theorem half_pow_div_add_one_le_rpow {L d : ℕ} {N : ℝ} (hN1 : 1 ≤ N)
    (hNL : N ≤ (2 : ℝ) ^ L) :
    ((1 : ℝ) / 2) ^ (L / 2 ^ (d + 1) + 1) ≤ N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ)))) := by
  have hdiv_le : (L : ℝ) * (2 : ℝ) ^ (-(d + 1 : ℤ)) ≤ (L / 2 ^ (d + 1) + 1 : ℕ) := by
    rw [show -(d + 1 : ℤ) = -((d + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      mul_inv_le_iff₀ (by positivity)]
    exact_mod_cast (Nat.lt_mul_div_succ L (by positivity : 0 < 2 ^ (d + 1))).le.trans_eq
      (Nat.mul_comm ..)
  calc ((1 : ℝ) / 2) ^ (L / 2 ^ (d + 1) + 1)
      = (2 : ℝ) ^ (-((L / 2 ^ (d + 1) + 1 : ℕ) : ℝ)) := by
          rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    _ ≤ ((2 : ℝ) ^ L) ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ)))) := by
          rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num), mul_neg]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hdiv_le)
    _ ≤ N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ)))) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hNL (neg_nonpos.2 (by positivity))

/-- Every level of `explicitMixingTower a L` unconditionally meets the doubly-exponential spectral
schedule for any `1 ≤ N ≤ 2 ^ L`. -/
theorem hasDoublyExpSchedule_explicitMixingTower (a L : ℕ) {N : ℝ} (hN1 : 1 ≤ N)
    (hNL : N ≤ (2 : ℝ) ^ L) :
    ∀ (d r : ℕ), HasDoublyExpSchedule (BitString (2 * a)) N d (explicitMixingTower a L d r)
  | _, 0 => trivial
  | d, r + 1 => by
    refine ⟨hasDoublyExpSchedule_explicitMixingTower a L hN1 hNL (d + 1) r, ?_⟩
    rw [spectralExpansion_reindex]
    calc (((shearTranslation _).lazy).pow (mixingStepPow L d)).spectralExpansion
        ≤ (1 - (1 : ℝ) / 8192) ^ (mixingStepPow L d) :=
          (spectralExpansion_pow_le _ _).trans <|
            pow_le_pow_left₀ (RotationMap.spectralExpansion_nonneg _)
              (spectralExpansion_lazy_shearTranslation_le _) _
      _ ≤ ((1 : ℝ) / 2) ^ (L / 2 ^ (d + 1) + 5) := by
          rw [mixingStepPow, pow_mul]
          exact pow_le_pow_left₀ (by positivity) one_sub_inv_8192_pow_le_half _
      _ = ((1 : ℝ) / 16) * ((1 : ℝ) / 2) ^ (L / 2 ^ (d + 1) + 1) := by
          rw [show L / 2 ^ (d + 1) + 5 = (L / 2 ^ (d + 1) + 1) + 4 by omega, pow_add]
          ring
      _ ≤ ((1 : ℝ) / 9) * N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ)))) :=
          mul_le_mul (by norm_num) (half_pow_div_add_one_le_rpow hN1 hNL)
            (by positivity) (by norm_num)

private theorem explicitMixingHalfExp_eq_sum (a L d r : ℕ) :
    explicitMixingHalfExp a L d r = a + ∑ j ∈ range r, 2 * mixingStepPow L (d + j) := by
  induction r generalizing d with
  | zero => simp [explicitMixingHalfExp]
  | succ r ih =>
    rw [explicitMixingHalfExp, ih (d + 1), Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

private theorem sum_div_two_pow_add_le (L R : ℕ) :
    (∑ j ∈ range R, L / 2 ^ (j + 1)) + L / 2 ^ R ≤ L := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, pow_succ, ← Nat.div_div_eq_div_mul]
    omega

/-- **Explicit seed-length bound**: `explicitMixingTower a L 0 R` uses at most
`2 * a + 32768 * (L + 5 * R)` seed bits (`O(log n)` when `a, R, L = O(log n)`). -/
theorem seedBits_explicitMixingTower_le (a L R : ℕ) :
    (explicitMixingTower a L 0 R).seedBits ≤ (2 * a : ℝ) + 32768 * ((L : ℝ) + 5 * R) := by
  rw [Tower.seedBits_eq_logb_card, card_explicitMixingSeed, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    explicitMixingHalfExp_eq_sum]
  have hnat : ∑ j ∈ range R, 2 * mixingStepPow L (0 + j) ≤ 16384 * (L + 5 * R) := by
    simp only [mixingStepPow, Nat.zero_add, ← mul_assoc, ← mul_sum, sum_add_distrib,
      sum_const, card_range, smul_eq_mul]
    have := (Nat.le_add_right _ _).trans (sum_div_two_pow_add_le L R)
    omega
  cast_linarith [hnat]

/-- Small-exponent hypothesis `n ^ (2 ^ (-(R + 1))) < 2` derived from `n < 2 ^ L` and
`L ≤ 2 ^ (R + 1)`. -/
private theorem rpow_dyadic_lt_two_of_le_two_pow {n L R : ℕ}
    (hn_lt : (n : ℝ) < (2 : ℝ) ^ L) (hRL : L ≤ 2 ^ (R + 1)) :
    (n : ℝ) ^ ((2 : ℝ) ^ (-(R + 1 : ℤ))) < 2 := by
  have hexp_le : (L : ℝ) * (2 : ℝ) ^ (-(R + 1 : ℤ)) ≤ 1 := by
    rw [show -(R + 1 : ℤ) = -((R + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      mul_inv_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hRL
  calc (n : ℝ) ^ ((2 : ℝ) ^ (-(R + 1 : ℤ)))
      < ((2 : ℝ) ^ L) ^ ((2 : ℝ) ^ (-(R + 1 : ℤ))) :=
        Real.rpow_lt_rpow (Nat.cast_nonneg n) hn_lt (by positivity)
    _ = (2 : ℝ) ^ ((L : ℝ) * (2 : ℝ) ^ (-(R + 1 : ℤ))) := by
        rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = 2 := Real.rpow_one 2

/-- **Unconditional `O(log n)`-seed INW PRG for arbitrary-width mixing permutation ROBPs**:
for any block-scale constant `c_b` (`c_b ≥ 1` gives nonempty blocks; at `c_b = 0`, `IsBlockMixing`
at `ρ = 1 / 8` holds only for trivial widths `w ≤ 1`), length scale `n ≥ 1`,
`L := explicitLogScale n`, block length `b := 2 * c_b * L`, and tree depth `R` satisfying
`L ≤ 2 ^ (R + 1)` and `R ≤ L` (e.g., `R = Nat.log 2 (n / b)` whenever `L ≤ n / b`), the explicit
computable tower `explicitMixingTower (c_b * L) L 0 R` uses at most
`(2 * c_b + 196608) * L = O(log n)` seed bits and unconditionally `(1 / 6)`-fools every `b`-block
`(1 / 8)`-mixing permutation ROBP `P : ReadOnceProgram (2 ^ R * b) (Fin w) Bool` of arbitrary
width `w ≤ n`. -/
theorem explicitMixingTower_logSeed_fools_mixingPermROBP
    {c_b n R : ℕ} (hn : 1 ≤ n)
    (hRL : explicitLogScale n ≤ 2 ^ (R + 1)) (hR_le : R ≤ explicitLogScale n) :
    (explicitMixingTower (c_b * explicitLogScale n) (explicitLogScale n) 0 R).seedBits ≤
      ((2 * c_b + 196608 : ℕ) : ℝ) * explicitLogScale n ∧
    ∀ {w : ℕ}, w ≤ n →
      ∀ P : ReadOnceProgram (2 ^ R * (2 * (c_b * explicitLogScale n))) (Fin w) Bool,
        P.IsPermutation → IsBlockMixing P (2 * (c_b * explicitLogScale n)) (1 / 8) →
        |(dens {v : explicitMixingSeed (c_b * explicitLogScale n) (explicitLogScale n) 0 R |
              P.eval (blocksEquiv.symm
                ((explicitMixingTower (c_b * explicitLogScale n)
                  (explicitLogScale n) 0 R).blocks v)) = true} : ℝ) -
            dens {u : BitString (2 ^ R * (2 * (c_b * explicitLogScale n))) |
              P.eval u = true}| ≤ (1 : ℝ) / 6 := by
  set L := explicitLogScale n
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast lt_two_pow_explicitLogScale n
  refine ⟨by cast_linarith [seedBits_explicitMixingTower_le (c_b * L) L R, hR_le],
    fun hw P hperm hmix => abs_dens_eval_blocksEquiv_sub_le_one_sixth_of_isBlockMixing _
      (by exact_mod_cast hn) (by exact_mod_cast hw)
      (rpow_dyadic_lt_two_of_le_two_pow hn_lt hRL)
      (hasDoublyExpSchedule_explicitMixingTower (c_b * L) L (by exact_mod_cast hn) hn_lt.le 0 R)
      P hperm hmix⟩

/-- `Generator.Secure` formulation of `explicitMixingTower_logSeed_fools_mixingPermROBP`:
the explicit `O(log n)`-seed tower `explicitMixingTower (c_b * L) L 0 R` (with
`L = explicitLogScale n`) is `(1 / 6)`-secure against all width-`w ≤ n`,
`(2 * c_b * L)`-block `(1 / 8)`-mixing permutation ROBPs (`c_b ≥ 1` gives nonempty blocks;
at `c_b = 0`, `IsBlockMixing` at `ρ = 1 / 8` holds only for trivial widths `w ≤ 1`). -/
theorem secure_explicitMixingTower {c_b n R w : ℕ} (hn : 1 ≤ n) (hw : w ≤ n)
    (hRL : explicitLogScale n ≤ 2 ^ (R + 1)) :
    (explicitMixingTower (c_b * explicitLogScale n) (explicitLogScale n) 0 R).bitGenerator.Secure
      (IsBlockMixingPermTest w (2 * (c_b * explicitLogScale n)) (1 / 8)) ((1 : ℝ≥0) / 6) := by
  set L := explicitLogScale n
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast lt_two_pow_explicitLogScale n
  exact secure_bitGenerator_of_isBlockMixing (explicitMixingTower (c_b * L) L 0 R)
    (by exact_mod_cast hn) (by exact_mod_cast hw)
    (rpow_dyadic_lt_two_of_le_two_pow hn_lt hRL)
    (hasDoublyExpSchedule_explicitMixingTower (c_b * L) L (by exact_mod_cast hn) hn_lt.le 0 R)

end Cslib.Crypto.PRG.INW
