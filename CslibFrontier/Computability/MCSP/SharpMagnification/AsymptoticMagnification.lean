/-
Copyright (c) 2026 Dan Borkhus, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.SizeAtTop
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Time.Basic
public import CslibFrontier.Computability.MCSP.SharpMagnification.AsymptoticHash
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Complexity.Classes.Padding
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime
import CslibFrontier.Computability.MCSP.SharpMagnification.ClassMagnification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic Hardness Magnification for Sparse Languages and Explicit Obstructions (CLY22)

This module closes #14011 by lifting the fixed-length sharp-hash steps of `ExpanderWalkHash.lean`
and `ClassMagnification.lean` to the full **asymptotic hardness magnification** theorems of
[Chen, Li, and Yang (CCC 2022, ECCC TR22-086)][ChenLiYang2022] (Theorems 4.1, 4.5, 1.2, and 1.3),
built directly on the uniform polynomial-time binary-seeded hash family `clyFinalHashB2` /
`clyFinalHashEval` from `AsymptoticHash.lean`:

1. **Exact `1/5`-exponent padding and self-delimiting framing (`clyPaddedLen`, `clyHeader`):**
   - `clyPaddedLen c n = (Nat.log 2 n / (2 * c)) ^ 5` satisfies
     `Nat.nthRoot 5 (clyPaddedLen c n) = Nat.log 2 n / (2 * c)`,
     `2 ^ (c * Nat.nthRoot 5 (clyPaddedLen c n)) ≤ Nat.sqrt n`, and
     `n < 2 ^ (2 * c * (Nat.nthRoot 5 m + 1))` whenever `clyPaddedLen c n = m`.
   - `clyHeader n ℓ v` frames binary `(n, ℓ)` and seed `v` so the polynomial-time internal parser
     recovers `((n, ℓ), (v, h))` and total framed length stays strictly below `clyPaddedLen c n`
     for all sufficiently large `n` (via `clyFinalSeedLen_isLittleO_log_pow_five`).
2. **Sparse `NTIME` magnification (CLY22 Lemma 4.2, Theorem 4.1, Theorems 1.2 & 1.3):**
   - `exists_probB2_of_hashedSlice_complexity_le` formalizes CLY22 Lemma 4.2.
   - `asymptotic_sparse_NTIME_magnification_theorem41` proves CLY22 Theorem 4.1 over all
     sufficiently large `n` with the literal `1/5` exponent against the eventual circuit-size class
     `Boolean.SizeAtTop (fun m => 2 ^ (c * Nat.nthRoot 5 m))`.
   - `asymptotic_sparse_NP_magnification_subexp` and `asymptotic_sparse_NP_not_SizeAtTop_pow`
     establish CLY22 Theorem 1.2 (`NTIME[2^(K * (m^(1/5) + 1))] ⊈ SizeAtTop[2^(c * m^(1/5))]` and
     a single `A ∈ NP` outside `SizeAtTop[C * (m + 1)^d]` for every `C`), and
     `asymptotic_sparse_subexp_NTIME_not_NEXP_subset_PPoly` establishes CLY22 Theorem 1.3
     (`NEXP ⊈ P/poly`).
3. **Explicit obstruction magnification (CLY22 Definition 4.4 & Theorem 4.5):**
   - `ExplicitObstruction` formalizes CLY22 Definition 4.4 via a multi-tape Turing machine printing
     input-output pairs from unary `1 ^ n` within `ComputableInOWithOutput` time `O(T n)`.
   - `asymptotic_explicitObstruction_magnification_theorem45` proves CLY22 Theorem 4.5 with the
     literal `1/5` exponent against `Boolean.SizeAtTop (fun m => 2 ^ (c * Nat.nthRoot 5 m))`,
     together with `P` and `EXP ⊈ P/poly` corollaries.

## Main definitions

* `Cslib.MCSP.SharpMagnification.clyPaddedLen`: exact `⌊log₂ n / (2c)⌋^5` padding length.
* `Cslib.MCSP.SharpMagnification.clyHeader`: self-delimiting binary tuple framing header.
* `Cslib.MCSP.SharpMagnification.encObstructionList`,
  `Cslib.MCSP.SharpMagnification.obstructionFinset`,
  `Cslib.MCSP.SharpMagnification.obstructionTarget`,
  `Cslib.MCSP.SharpMagnification.ExplicitObstruction`: CLY22 Definition 4.4 explicit obstructions
  computable from unary `1 ^ n` in deterministic time `O(T n)`.

## Main results

* `Cslib.MCSP.SharpMagnification.exists_probB2_of_hashedSlice_complexity_le`: CLY22 Lemma 4.2.
* `Cslib.MCSP.SharpMagnification.asymptotic_sparse_NTIME_magnification_theorem41`: CLY22
  Theorem 4.1 (sparse `NTIME` magnification with literal `1/5` exponent).
* `Cslib.MCSP.SharpMagnification.asymptotic_sparse_NP_magnification_subexp`,
  `Cslib.MCSP.SharpMagnification.asymptotic_sparse_NP_not_SizeAtTop_pow`: CLY22 Theorem 1.2.
* `Cslib.MCSP.SharpMagnification.asymptotic_sparse_subexp_NTIME_not_NEXP_subset_PPoly`: CLY22
  Theorem 1.3 (`NEXP ⊈ P/poly`).
* `Cslib.MCSP.SharpMagnification.asymptotic_explicitObstruction_magnification_theorem45`: CLY22
  Theorem 4.5 (explicit obstruction magnification with literal `1/5` exponent).
* `Cslib.MCSP.SharpMagnification.asymptotic_polyTime_explicitObstruction_magnification`,
  `Cslib.MCSP.SharpMagnification.asymptotic_quasipoly_explicitObstruction_not_EXP_subset_PPoly`:
  deterministic `P` and `EXP` magnification corollaries.

## References

* [L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086),
  Theorems 1.2, 1.3, 4.1, and 4.5; Lemma 4.2; Definition 4.4][ChenLiYang2022].
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.MCSP.Restrictions Filter Turing.MultiTapeTM
open scoped NNReal

/-! ### Section 1: Exact `1/5`-Exponent Padding, Framing, and Elementary Bounds -/

section CLYPaddingAndFraming

/-- Exact CLY22 padded input length `m(n) = (⌊log₂ n⌋ / (2 * c)) ^ 5` used for magnification
against `SizeAtTop[2 ^ (c * m ^ (1/5))]` (CLY22 Theorems 4.1 and 4.5, CCC 2022 LIPIcs Vol. 234
pp. 23:25, 23:28 / ECCC TR22-086 pp. 27, 30). -/
def clyPaddedLen (c n : ℕ) : ℕ :=
  (Nat.log 2 n / (2 * c)) ^ 5

/-- Defining equation for `clyPaddedLen`. -/
theorem clyPaddedLen_eq (c n : ℕ) : clyPaddedLen c n = (Nat.log 2 n / (2 * c)) ^ 5 := by rfl

/-- The integer 5th root of `clyPaddedLen c n` is exactly `Nat.log 2 n / (2 * c)`. -/
@[simp, scoped grind =]
theorem nthRoot_five_clyPaddedLen (c n : ℕ) :
    Nat.nthRoot 5 (clyPaddedLen c n) = Nat.log 2 n / (2 * c) := by
  rw [clyPaddedLen_eq]
  exact Nat.nthRoot_eq_of_le_of_lt le_rfl (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))

/-- `clyPaddedLen c` tends to infinity for every `c ≥ 1`. -/
private theorem tendsto_clyPaddedLen {c : ℕ} (hc : 1 ≤ c) :
    Tendsto (clyPaddedLen c) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨2 ^ (2 * c * B), fun n hn => ?_⟩
  rw [clyPaddedLen_eq]
  have hlog : 2 * c * B ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hdiv : B ≤ Nat.log 2 n / (2 * c) := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  exact hdiv.trans (Nat.le_self_pow (by decide) _)

/-- `Nat.nthRoot r` tends to infinity for every `r ≥ 1`. -/
private theorem tendsto_nthRoot {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (Nat.nthRoot r) atTop atTop := by
  rw [tendsto_atTop_atTop]
  exact fun B => ⟨B ^ r, fun _ hn => (Nat.le_nthRoot_iff (by omega)).mpr hn⟩

/-- At padded length `m = clyPaddedLen c n`, the circuit bound `2 ^ (c * m ^ (1/5))` is at most
`Nat.sqrt n`. -/
theorem two_pow_mul_nthRoot_clyPaddedLen_le {c n : ℕ} (hn : 1 ≤ n) :
    2 ^ (c * Nat.nthRoot 5 (clyPaddedLen c n)) ≤ Nat.sqrt n := by
  rw [nthRoot_five_clyPaddedLen, Nat.le_sqrt, ← pow_add, ← two_mul]
  have hmul : 2 * (c * (Nat.log 2 n / (2 * c))) ≤ Nat.log 2 n := by
    rw [← mul_assoc]
    exact Nat.mul_div_le (Nat.log 2 n) (2 * c)
  exact (Nat.pow_le_pow_right (by decide) hmul).trans (Nat.pow_log_le_self 2 (by omega))

/-- If `clyPaddedLen c n = m`, then `n < 2 ^ (2 * c * (Nat.nthRoot 5 m + 1))`. -/
theorem lt_two_pow_of_clyPaddedLen_eq {c n m : ℕ} (hc : 1 ≤ c) (hm : clyPaddedLen c n = m) :
    n < 2 ^ (2 * c * (Nat.nthRoot 5 m + 1)) := by
  have hroot : Nat.nthRoot 5 m = Nat.log 2 n / (2 * c) := by
    rw [← hm, nthRoot_five_clyPaddedLen]
  have hlt : Nat.log 2 n < 2 * c * (Nat.nthRoot 5 m + 1) := by
    rw [hroot, mul_add, mul_one]
    have h := Nat.lt_div_mul_add (a := Nat.log 2 n) (b := 2 * c) (by omega)
    linarith
  exact (Nat.lt_pow_succ_log_self (by decide) n).trans_le
    (Nat.pow_le_pow_right (by decide) hlt)

/-- Self-delimiting binary header encoding `(n, ℓ)` and seed `v` for CLY22 padded intermediate
languages. -/
def clyHeader (n ℓ : ℕ) (v : List Bool) : List Bool :=
  delimit (delimit (encNat n) ++ delimit (encNat ℓ) ++ v)

/-- Defining equation for `clyHeader`. -/
theorem clyHeader_eq (n ℓ : ℕ) (v : List Bool) :
    clyHeader n ℓ v = delimit (delimit (encNat n) ++ delimit (encNat ℓ) ++ v) := by rfl

/-- Polynomial-time total parser extracting `((n, ℓ), (v, h))` from a framed CLY22 padded word
`delimit (clyHeader n ℓ v ++ h) ++ pad`. -/
private def clyDecodeTuple (w : List Bool) : (ℕ × ℕ) × (List Bool × List Bool) :=
  let inner := undelimit w
  let hdr := undelimit inner
  let h := dropDelimited inner
  let n := lsbValue (undelimit hdr)
  let rest := dropDelimited hdr
  let ℓ := lsbValue (undelimit rest)
  let v := dropDelimited rest
  ((n, ℓ), (v, h))

/-- Decoding a framed word `delimit (clyHeader n ℓ v ++ h) ++ pad` recovers `((n, ℓ), (v, h))`. -/
private theorem clyDecodeTuple_delimit (n ℓ : ℕ) (v h pad : List Bool) :
    clyDecodeTuple (delimit (clyHeader n ℓ v ++ h) ++ pad) = ((n, ℓ), (v, h)) := by
  simp only [clyDecodeTuple, clyHeader_eq, List.append_assoc, undelimit_delimit_append,
    dropDelimited_delimit_append, encNat_apply, lsbValue_bits]

/-- Length upper bound on `clyHeader n ℓ v` in terms of `n.size`, `ℓ.size`, and `v.length`. -/
private theorem length_clyHeader_le (n ℓ : ℕ) (v : List Bool) :
    (clyHeader n ℓ v).length ≤ 4 * n.size + 4 * ℓ.size + 2 * v.length + 5 := by
  rw [clyHeader_eq]
  enc_len [encNat_apply, Nat.size_eq_bits_len]

/-- `m` is bounded by `2 ^ (5 * (Nat.nthRoot 5 m + 1))`. -/
private theorem le_two_pow_five_mul_nthRoot_succ (m : ℕ) :
    m ≤ 2 ^ (5 * (Nat.nthRoot 5 m + 1)) := by
  have hm_lt : m < (Nat.nthRoot 5 m + 1) ^ 5 :=
    (Nat.nthRoot_lt_iff (by decide)).mp (Nat.lt_succ_self _)
  exact hm_lt.le.trans ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5).trans
    (by rw [← pow_mul, mul_comm]))

/-- Framing length `2 * (|clyHeader| + ℓ n) + 1` is eventually bounded by
`clyPaddedLen c n = (⌊log₂ n⌋ / (2 * c)) ^ 5`. -/
private theorem eventually_clyFrameLen_le_clyPaddedLen {c : ℕ} (hc : 1 ≤ c) {ℓ : ℕ → ℕ}
    (hℓ : ∀ᶠ n in atTop, 1 ≤ ℓ n ∧ ℓ n ≤ clyPolylogMaxOutputLength n) :
    ∀ᶠ n in atTop,
      2 * (4 * n.size + 4 * (ℓ n).size + 2 * clyFinalSeedLen n (ℓ n) + 5 + ℓ n) + 1 ≤
        clyPaddedLen c n := by
  have hlo := clyFinalSeedLen_isLittleO_log_pow_five hℓ
  have hε : (0 : ℝ) < 1 / (64 * (4 * c : ℝ) ^ 5) := by positivity
  have hseed := (Asymptotics.isLittleO_iff.mp hlo) hε
  filter_upwards [hℓ, hseed, eventually_ge_atTop (2 ^ (1024 * c ^ 2))] with n ⟨_, hℓub⟩ hs hn
  set L := Nat.log 2 n
  have hL : 1024 * c ^ 2 ≤ L := Nat.le_log_of_pow_le (by decide) hn
  have hc2 : c ≤ c ^ 2 := by nlinarith
  have hq : L ≤ 4 * c * (L / (2 * c)) := by
    have hrem : L % (2 * c) < 2 * c := Nat.mod_lt L (by omega)
    have hdiv : 2 * c ≤ 2 * c * (L / (2 * c)) :=
      Nat.le_mul_of_pos_right _ (Nat.div_pos (by nlinarith) (by omega))
    have hmod := Nat.div_add_mod L (2 * c)
    nlinarith
  have hL5_le : L ^ 5 ≤ (4 * c) ^ 5 * clyPaddedLen c n := by
    calc L ^ 5 ≤ (4 * c * (L / (2 * c))) ^ 5 := Nat.pow_le_pow_left hq 5
      _ = (4 * c) ^ 5 * clyPaddedLen c n := by
        rw [mul_pow]
        rfl
  have hseed_nat : 64 * (4 * c) ^ 5 * clyFinalSeedLen n (ℓ n) ≤ L ^ 5 := by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hs
    have hpos : (0 : ℝ) < 64 * (4 * c : ℝ) ^ 5 := by positivity
    have hmul : (clyFinalSeedLen n (ℓ n) : ℝ) * (64 * (4 * c : ℝ) ^ 5) ≤ (L : ℝ) ^ 5 := by
      rwa [one_div, inv_mul_eq_div, le_div_iff₀ hpos] at hs
    exact_mod_cast (by linarith : (64 * (4 * c : ℝ) ^ 5) * clyFinalSeedLen n (ℓ n) ≤ (L : ℝ) ^ 5)
  have hseed_le : 4 * clyFinalSeedLen n (ℓ n) ≤ clyPaddedLen c n / 16 := by
    refine (Nat.le_div_iff_mul_le (by decide)).mpr ?_
    have h1 : (4 * c) ^ 5 * (4 * clyFinalSeedLen n (ℓ n) * 16) ≤
        (4 * c) ^ 5 * clyPaddedLen c n :=
      le_trans (le_of_eq (by ring)) (hseed_nat.trans hL5_le)
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hnsize : n.size ≤ L + 1 := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n)
  have hℓle : ℓ n ≤ L ^ 2 := hℓub.trans (Nat.div_le_self _ _)
  have hℓsize : (ℓ n).size ≤ L ^ 2 := (Nat.size_le_self _).trans hℓle
  have hq_lb : 512 * c ≤ L / (2 * c) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hL2_le : 64 * L ^ 2 ≤ clyPaddedLen c n / 2 := by
    refine (Nat.le_div_iff_mul_le (by decide)).mpr ?_
    have h1 : L ^ 2 ≤ (4 * c) ^ 2 * (L / (2 * c)) ^ 2 := by
      simpa [mul_pow] using Nat.pow_le_pow_left hq 2
    have h2 : 128 * (4 * c) ^ 2 ≤ (L / (2 * c)) ^ 3 := by
      have h4 : (512 * c) ^ 3 ≤ (L / (2 * c)) ^ 3 := Nat.pow_le_pow_left hq_lb 3
      have h5 : 128 * (4 * c) ^ 2 ≤ (512 * c) ^ 3 := by
        have : c ^ 2 ≤ c ^ 3 := by nlinarith
        nlinarith
      exact h5.trans h4
    calc 64 * L ^ 2 * 2 = 128 * L ^ 2 := by ring
      _ ≤ 128 * ((4 * c) ^ 2 * (L / (2 * c)) ^ 2) := Nat.mul_le_mul_left _ h1
      _ = (128 * (4 * c) ^ 2) * (L / (2 * c)) ^ 2 := by ring
      _ ≤ (L / (2 * c)) ^ 3 * (L / (2 * c)) ^ 2 := Nat.mul_le_mul_right _ h2
      _ = clyPaddedLen c n := by
        rw [← pow_add]
        rfl
  have hL_le : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
  have h128 : 128 ≤ L ^ 2 := by nlinarith
  omega

/-- Framing length is eventually bounded by `Nat.nthRoot r n` for any fixed `r ≥ 1`. -/
private theorem eventually_clyFrameLen_le_nthRoot {r : ℕ} (hr : 1 ≤ r) {ℓ : ℕ → ℕ}
    (hℓ : ∀ᶠ n in atTop, 1 ≤ ℓ n ∧ ℓ n ≤ clyPolylogMaxOutputLength n) :
    ∀ᶠ n in atTop,
      2 * (4 * n.size + 4 * (ℓ n).size + 2 * clyFinalSeedLen n (ℓ n) + 5 + ℓ n) + 1 ≤
        Nat.nthRoot r n := by
  have hpow : ∀ᶠ L in atTop, (L ^ 5) ^ r < 2 ^ L :=
    PolynomiallyBounded.eventually_lt_two_pow (f := fun L => (L ^ 5) ^ r) (by fun_prop)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hpow
  filter_upwards [eventually_clyFrameLen_le_clyPaddedLen (c := 1) le_rfl hℓ,
    eventually_ge_atTop (2 ^ max L₀ 2)] with n hframe hn
  have hL : max L₀ 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hpad : clyPaddedLen 1 n ≤ (Nat.log 2 n) ^ 5 :=
    Nat.pow_le_pow_left (Nat.div_le_self _ _) 5
  have hr_le : ((Nat.log 2 n) ^ 5) ^ r ≤ n :=
    (hL₀ _ ((le_max_left _ _).trans hL)).le.trans
      (Nat.pow_log_le_self 2 (by have : 1 ≤ 2 ^ max L₀ 2 := Nat.one_le_two_pow; omega))
  exact (hframe.trans hpad).trans ((Nat.le_nthRoot_iff (by omega)).mpr hr_le)

/-- Eventually, `C * (Nat.nthRoot (2 * d + 1) n + 1) ^ d ≤ Nat.sqrt n`. -/
private theorem eventually_mul_nthRoot_pow_le_sqrt (C d : ℕ) :
    ∀ᶠ n in atTop, C * (Nat.nthRoot (2 * d + 1) n + 1) ^ d ≤ Nat.sqrt n := by
  let r := 2 * d + 1
  filter_upwards [eventually_ge_atTop ((2 ^ d * C + 2) ^ (2 * r))] with n hn
  set m := Nat.nthRoot r n
  have hm_pow : m ^ r ≤ n := Nat.pow_nthRoot_le_iff.2 (Or.inl (by omega))
  have h1 : (2 ^ d * C + 2) ^ 2 ≤ m + 1 := by
    have hlt : n < (m + 1) ^ r := (Nat.nthRoot_lt_iff (by omega)).mp (Nat.lt_succ_self m)
    have hpow_le : ((2 ^ d * C + 2) ^ 2) ^ r ≤ (m + 1) ^ r := by
      rw [← pow_mul]
      exact hn.trans hlt.le
    exact (Nat.pow_le_pow_iff_left (by omega : r ≠ 0)).mp hpow_le
  have hsq : (C * (m + 1) ^ d) ^ 2 ≤ n := by
    by_cases hm0 : m = 0
    · exfalso
      have h1' : (2 ^ d * C + 2) ^ 2 ≤ 1 := by simp [hm0] at h1
      have h2 : 2 ≤ 2 ^ d * C + 2 := by omega
      nlinarith
    · have hm1' : m + 1 ≤ 2 * m := by omega
      have h2 : (2 ^ d * C) ^ 2 ≤ m := by
        have hsq' : (2 ^ d * C + 2) ^ 2 = (2 ^ d * C) ^ 2 + 4 * (2 ^ d * C) + 4 := by ring
        omega
      calc (C * (m + 1) ^ d) ^ 2
          ≤ (C * (2 * m) ^ d) ^ 2 :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hm1' d)) 2
        _ = (2 ^ d * C) ^ 2 * m ^ (2 * d) := by ring
        _ ≤ m * m ^ (2 * d) := Nat.mul_le_mul_right _ h2
        _ = m ^ r := by simp [r, pow_succ']
        _ ≤ n := hm_pow
  exact Nat.le_sqrt.mpr (by simpa [sq] using hsq)

/-- Eventually, `Nat.sqrt n + 3 ≤ n / (32 * Nat.log 2 (Nat.log 2 n))`. -/
private theorem eventually_sqrt_add_le_overhead :
    ∀ᶠ n in atTop, Nat.sqrt n + 3 ≤ n / (32 * Nat.log 2 (Nat.log 2 n)) := by
  have hpow : ∀ᶠ L in atTop, (128 * L) ^ 2 < 2 ^ L :=
    PolynomiallyBounded.eventually_lt_two_pow (f := fun L => (128 * L) ^ 2) (by fun_prop)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hpow
  filter_upwards [eventually_ge_atTop (2 ^ max L₀ 16)] with n hn
  set L := Nat.log 2 n
  set LL := Nat.log 2 L
  have hL : max L₀ 16 ≤ L := Nat.le_log_of_pow_le (by decide) hn
  have hL16 : 16 ≤ L := (le_max_right _ _).trans hL
  have hLL_pos : 0 < LL := Nat.log_pos (by decide) (by omega)
  have hLL_le : LL ≤ L := Nat.log_le_self 2 L
  have h2L : 2 ^ L ≤ n :=
    Nat.pow_log_le_self 2 (by have := Nat.one_le_two_pow (n := max L₀ 16); omega)
  have hsqL : (128 * L) ^ 2 ≤ n := (hL₀ L ((le_max_left _ _).trans hL)).le.trans h2L
  have h128L : 128 * L ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hsqL)
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h3 : 3 ≤ Nat.sqrt n := by omega
  refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
  calc (Nat.sqrt n + 3) * (32 * LL)
      ≤ (2 * Nat.sqrt n) * (32 * L) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 32 hLL_le)
    _ = Nat.sqrt n * (64 * L) := by ring
    _ ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul_left _ (by omega)
    _ ≤ n := hsq

/-- Combining hash circuit size `2 * n + 2 * clyModerateWidth n * ℓ + 1` with an oracle circuit
of size `sizeD + 2 ≤ Nat.sqrt n + 2` stays within `2 * n + n / (16 * Nat.log 2 (Nat.log 2 n))`. -/
private theorem cly_total_circuit_size_le {n ℓ sizeD : ℕ} (hn : 2 ^ 128 ≤ n)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n)
    (hsq_ov : Nat.sqrt n + 3 ≤ n / (32 * Nat.log 2 (Nat.log 2 n)))
    (hsizeD : sizeD ≤ Nat.sqrt n) :
    2 * n + 2 * clyModerateWidth n * ℓ + 1 + (sizeD + 2) ≤
      2 * n + n / (16 * Nat.log 2 (Nat.log 2 n)) := by
  have hL : 128 ≤ Nat.log 2 n := by nat_log
  have hLL : 7 ≤ Nat.log 2 (Nat.log 2 n) := by nat_log
  have hmul : ℓ * (64 * Nat.log 2 (Nat.log 2 n)) ≤ (Nat.log 2 n) ^ 2 := by
    have h := (Nat.mul_le_mul_right _ hℓ_ub).trans
      (Nat.div_mul_le_self ((Nat.log 2 n) ^ 2) (1280 * Nat.log 2 (Nat.log 2 n)))
    exact (Nat.mul_le_mul_left ℓ (by omega)).trans h
  have hdiv1 : 2 * clyModerateWidth n * ℓ ≤ n / (32 * Nat.log 2 (Nat.log 2 n)) :=
    sharp_hash_overhead_le n (by omega) hmul
  have hdiv_sum : n / (32 * Nat.log 2 (Nat.log 2 n)) + n / (32 * Nat.log 2 (Nat.log 2 n)) ≤
      n / (16 * Nat.log 2 (Nat.log 2 n)) := by
    have h2 : 32 * Nat.log 2 (Nat.log 2 n) = (16 * Nat.log 2 (Nat.log 2 n)) * 2 := by ring
    rw [h2, ← Nat.div_div_eq_div_mul]
    omega
  omega

/-- Any output length `ℓ ≤ clyPolylogMaxOutputLength n` satisfies `ℓ ≤ n` for `n ≥ 2 ^ 128`. -/
private theorem cly_outputLen_le_n {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n) : ℓ ≤ n := by
  have hL : 128 ≤ Nat.log 2 n := by nat_log
  have h1 : ℓ ≤ (Nat.log 2 n) ^ 2 := hℓ_ub.trans (Nat.div_le_self _ _)
  have h2 : (Nat.log 2 n) ^ 2 ≤ (Nat.log 2 n) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h4 := four_mul_log_pow_four_le hn
  omega

private theorem three_mul_exp_neg_mul_le {a b s : ℕ} (hs : 1 ≤ s)
    (he : (3 * 2 ^ b : ℝ) ≤ (Real.exp 1) ^ a) :
    3 * Real.exp (-((20480 * a * s : ℕ) : ℝ) / 20480) ≤ ((2 ^ (b * s) : ℕ) : ℝ)⁻¹ := by
  have hpow : (3 : ℝ) * (2 ^ (b * s) : ℕ) ≤ ((Real.exp 1) ^ a) ^ s := by
    have h2bs : ((2 ^ (b * s) : ℕ) : ℝ) = ((2 ^ b : ℝ)) ^ s := by
      push_cast
      rw [pow_mul]
    rw [h2bs]
    have h3 : (3 : ℝ) * ((2 ^ b : ℝ)) ^ s ≤ (3 * 2 ^ b : ℝ) ^ s := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    exact h3.trans (pow_le_pow_left₀ (by positivity) he s)
  have hexp : Real.exp (-((20480 * a * s : ℕ) : ℝ) / 20480) = (((Real.exp 1) ^ a) ^ s)⁻¹ := by
    have harg : -((20480 * a * s : ℕ) : ℝ) / 20480 = -(((a * s : ℕ) : ℝ) * 1) := by
      push_cast
      ring
    rw [harg, Real.exp_neg, Real.exp_natCast_mul, ← pow_mul, mul_comm a s, pow_mul]
  rw [hexp, mul_inv_le_iff₀ (by positivity)]
  have h2pos : (0 : ℝ) < ((2 ^ (b * s) : ℕ) : ℝ) := by positivity
  rw [inv_mul_eq_div, le_div_iff₀' h2pos, mul_comm]
  exact hpow

/-- For `s ≥ 1`, `3 * exp(-61440 * s / 20480) = 3 * exp(-3 * s) ≤ 2 ^ (-2 * s)`. -/
private theorem three_mul_exp_neg_three_le {s : ℕ} (hs : 1 ≤ s) :
    3 * Real.exp (-((61440 * s : ℕ) : ℝ) / 20480) ≤ ((2 ^ (2 * s) : ℕ) : ℝ)⁻¹ := by
  have h1 := Real.exp_one_gt_d9
  exact three_mul_exp_neg_mul_le (a := 3) (b := 2) hs (by nlinarith [sq_nonneg (Real.exp 1 - 2.71)])

/-- For `s ≥ 1`, `3 * exp(-81920 * s / 20480) = 3 * exp(-4 * s) ≤ 2 ^ (-3 * s)`. -/
private theorem three_mul_exp_neg_four_le {s : ℕ} (hs : 1 ≤ s) :
    3 * Real.exp (-((81920 * s : ℕ) : ℝ) / 20480) ≤ ((2 ^ (3 * s) : ℕ) : ℝ)⁻¹ := by
  have h1 := Real.exp_one_gt_d9
  have h2 : (7 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
  exact three_mul_exp_neg_mul_le (a := 4) (b := 3) hs
    (by nlinarith [sq_nonneg ((Real.exp 1) ^ 2 - 7)])

/-- Computing `2 ^ (a * (Nat.nthRoot 5 w.length + 1))` in unary from a bit word `w` takes
`O(2 ^ (K * (Nat.nthRoot 5 w.length + 1)))` time and space for a constant `K` depending on `a`. -/
private theorem exists_computableInO_two_pow_nthRoot_five (a : ℕ) :
    ∃ K : ℕ, ComputableInOWithOutput
      (fun w : List Bool => 2 ^ (a * (Nat.nthRoot 5 w.length + 1))) encBits encUnary
      (fun w => 2 ^ (K * (Nat.nthRoot 5 w.length + 1)))
      (fun w => 2 ^ (K * (Nat.nthRoot 5 w.length + 1))) := by
  have hexp : ComputableInPolyTime (fun m : ℕ => a * (Nat.nthRoot 5 m + 1)) encUnary encUnary := by
    have hrt := ComputableInPolyTime.unary_nthRoot 5
    polytime
  obtain ⟨d, _, hd⟩ := hexp.exists_degree
  have hraw := ComputableInOWithOutput.unary_two_pow.comp
    (hd.inO.comp ComputableInOWithOutput.lengthUnary)
  set K := 5 * d + 2 * a + 10
  have hdom : ∀ m : ℕ,
      let r := Nat.nthRoot 5 m + 1
      m + (m + 1) ^ d + (a * r + 1) * 2 ^ (a * r) ≤ 4 * (2 ^ (K * r) + 1) := by
    intro m r
    have hr1 : 1 ≤ r := Nat.succ_pos _
    have hm_lt : m < r ^ 5 := (Nat.nthRoot_lt_iff (by decide)).mp (Nat.lt_succ_self _)
    have hr_lt : r < 2 ^ r := Nat.lt_two_pow_self
    have h1 : m ≤ 2 ^ (5 * r) :=
      hm_lt.le.trans ((Nat.pow_le_pow_left hr_lt.le 5).trans (by rw [← pow_mul, mul_comm]))
    have h2 : (m + 1) ^ d ≤ 2 ^ (5 * d * r) := by
      calc (m + 1) ^ d ≤ (r ^ 5) ^ d := Nat.pow_le_pow_left hm_lt d
        _ = r ^ (5 * d) := (pow_mul r 5 d).symm
        _ ≤ (2 ^ r) ^ (5 * d) := Nat.pow_le_pow_left hr_lt.le (5 * d)
        _ = 2 ^ (5 * d * r) := by rw [← pow_mul, mul_comm]
    have h3 : (a * r + 1) * 2 ^ (a * r) ≤ 2 ^ ((2 * a + 2) * r) := by
      have har : a * r + 1 ≤ 2 ^ ((a + 2) * r) := by
        have := Nat.lt_two_pow_self (n := a * r)
        have := Nat.one_le_two_pow (n := a * r)
        calc a * r + 1 ≤ 2 * 2 ^ (a * r) := by omega
          _ = 2 ^ (a * r + 1) := by rw [pow_succ']
          _ ≤ 2 ^ ((a + 2) * r) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      calc (a * r + 1) * 2 ^ (a * r)
          ≤ 2 ^ ((a + 2) * r) * 2 ^ (a * r) := Nat.mul_le_mul_right _ har
        _ = 2 ^ ((2 * a + 2) * r) := by
          rw [← pow_add]
          congr 1
          ring
    have hK1 : 2 ^ (5 * r) ≤ 2 ^ (K * r) :=
      Nat.pow_le_pow_right (by decide) (by dsimp only [K]; nlinarith)
    have hK2 : 2 ^ (5 * d * r) ≤ 2 ^ (K * r) :=
      Nat.pow_le_pow_right (by decide) (by dsimp only [K]; nlinarith)
    have hK3 : 2 ^ ((2 * a + 2) * r) ≤ 2 ^ (K * r) :=
      Nat.pow_le_pow_right (by decide) (by dsimp only [K]; nlinarith)
    omega
  refine ⟨K, hraw.mono 4 (fun w => ?_) (fun w => ?_)⟩
  · simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hdom w.length
  · have h := hdom w.length
    have hle : 2 ^ (a * (Nat.nthRoot 5 w.length + 1)) ≤
        (a * (Nat.nthRoot 5 w.length + 1) + 1) * 2 ^ (a * (Nat.nthRoot 5 w.length + 1)) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only [Function.comp_def]
    enc_len

end CLYPaddingAndFraming

/-! ### Section 2: Sparse `NTIME` Magnification (CLY22 Lemma 4.2, Theorems 4.1, 1.2, 1.3) -/

section SparseNTIMEMagnification

/-- Uniform `NP` intermediate language `B_hash` for CLY22 Theorem 4.1: given a padded word `z`,
decodes `((n, ℓ), (v, h)) := clyDecodeTuple (undelimit z)` and checks `n ≤ |z|`, `ℓ ≤ |z|`, and
existence of `x` of length `n` hashing to `h` under `clyFinalHashEval n ℓ v` whose padded word
`delimit x ++ 1^{|z|}` lies in `B`. -/
private def clyHashedPreimageNP (B : Set (List Bool)) : Set (List Bool) :=
  {z | let ((n, ℓ), (v, h)) := clyDecodeTuple (undelimit z)
       n ≤ z.length ∧ ℓ ≤ z.length ∧
       ∃ x : List Bool, x.length = n ∧ clyFinalHashEval n ℓ v x = h ∧
         delimit x ++ List.replicate z.length true ∈ B}

/-- Polynomial-time verifier predicate for `clyHashedPreimageNP` given a polynomial-time verifier
`VB` for the padded base language. -/
private def clyHashedPreimageCheck (VB : List Bool × List Bool → Bool)
    (p : List Bool × List Bool) : Bool :=
  let z := p.1
  let cert := p.2
  let ((n, ℓ), (v, h)) := clyDecodeTuple (undelimit z)
  let x := undelimit cert
  let certB := dropDelimited cert
  let nU := min z.length n
  let ℓU := min z.length ℓ
  decide (n ≤ z.length) && decide (ℓ ≤ z.length) &&
    (cert == delimit x ++ certB) && (x.length == nU) &&
    (clyFinalHashEval nU ℓU v x == h) &&
    VB (delimit x ++ List.replicate z.length true, certB)

/-- `clyHashedPreimageCheck VB` is computable in polynomial time whenever `VB` is. -/
private theorem computableInPolyTime_clyHashedPreimageCheck {VB : List Bool × List Bool → Bool}
    (hVB : ComputableInPolyTime VB (encProd encBits encBits) encBool) :
    ComputableInPolyTime (clyHashedPreimageCheck VB) (encProd encBits encBits) encBool := by
  let EIn := encProd encBits encBits
  have hzLenU : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length) EIn encUnary :=
    by polytime
  have hrep : ComputableInPolyTime
      (fun p : List Bool × List Bool => List.replicate p.1.length true) EIn encBits :=
    hzLenU.of_enc_eq fun _ => rfl
  have hdec : ComputableInPolyTime (fun p : List Bool × List Bool =>
      clyDecodeTuple (undelimit p.1)) EIn
      (encProd (encProd encNat encNat) (encProd encBits encBits)) := by
    polytime [clyDecodeTuple]
  have hhashIn : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let t := clyDecodeTuple (undelimit p.1)
        ((min p.1.length t.1.1, min p.1.length t.1.2), (t.2.1, undelimit p.2)))
      EIn encExplicitHashInput := by
    polytime [clyDecodeTuple]
  have hhash := computableInPolyTime_clyFinalHashEval.comp hhashIn
  have hVcall : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        VB (delimit (undelimit p.2) ++ List.replicate p.1.length true, dropDelimited p.2))
      EIn encBool := hVB.comp (by polytime)
  have hguards : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let t := clyDecodeTuple (undelimit p.1)
        decide (t.1.1 ≤ p.1.length) && decide (t.1.2 ≤ p.1.length) &&
          (p.2 == delimit (undelimit p.2) ++ dropDelimited p.2) &&
          ((undelimit p.2).length == min p.1.length t.1.1))
      EIn encBool := by
    polytime [clyDecodeTuple]
  exact (hguards.bool_and' (hhash.beq (by polytime))).bool_and' hVcall

/-- `clyHashedPreimageNP B` is in `NP encBits` whenever `B ∈ NP encBits`. -/
private theorem clyHashedPreimageNP_mem_NP {B : Set (List Bool)} (hB : B ∈ NP encBits) :
    clyHashedPreimageNP B ∈ NP encBits := by
  obtain ⟨W_B, ⟨qB, hqB, hlenB⟩, ⟨VB, hVB, hWB⟩, hprojB⟩ := mem_NP_iff_polyBalanced.mp hB
  refine mem_NP_iff_polyBalanced.mpr
    ⟨{p | clyHashedPreimageCheck VB p = true}, ?_,
     ⟨clyHashedPreimageCheck VB, computableInPolyTime_clyHashedPreimageCheck hVB,
      fun _ => Iff.rfl⟩, ?_⟩
  · obtain ⟨cB, dB, hqB_le⟩ := polynomiallyBounded_iff_le.mp hqB
    refine ⟨fun m => 2 * m + 1 + cB * (3 * m + 2) ^ dB, by fun_prop, fun p hp => ?_⟩
    simp only [Set.mem_ofPred_eq, clyHashedPreimageCheck, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hp
    obtain ⟨⟨⟨⟨⟨hn, _⟩, hcert_eq⟩, hxlen⟩, _⟩, hVBp⟩ := hp
    have hcertB_le : (dropDelimited p.2).length ≤ qB (delimit (undelimit p.2) ++
        List.replicate p.1.length true).length := hlenB _ ((hWB _).mpr hVBp)
    have hx_le : (undelimit p.2).length ≤ p.1.length := hxlen ▸ Nat.min_le_left _ _
    have hlen_pad : (delimit (undelimit p.2) ++ List.replicate p.1.length true).length + 1 ≤
        3 * p.1.length + 2 := by enc_len
    have hq_step : qB (delimit (undelimit p.2) ++ List.replicate p.1.length true).length ≤
        cB * (3 * p.1.length + 2) ^ dB :=
      (hqB_le _).trans (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left hlen_pad dB))
    have hclen : p.2.length = 2 * (undelimit p.2).length + 1 + (dropDelimited p.2).length := by
      conv_lhs => rw [hcert_eq]
      simp [length_delimit]
    simp only [encBits_apply]
    omega
  · ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, exists_and_right, exists_eq_right,
      clyHashedPreimageNP]
    constructor
    · rintro ⟨cert, hcp⟩
      simp only [clyHashedPreimageCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcp
      obtain ⟨⟨⟨⟨⟨hn, hℓ⟩, _⟩, hxlen⟩, hhash⟩, hVBp⟩ := hcp
      rw [min_eq_right hn] at hxlen hhash
      rw [min_eq_right hℓ] at hhash
      refine ⟨hn, hℓ, undelimit cert, hxlen, hhash, ?_⟩
      rw [← hprojB]
      exact ⟨(_, dropDelimited cert), (hWB _).mpr hVBp, rfl⟩
    · rintro ⟨hn, hℓ, x, hxlen, hhash, hxB⟩
      rw [← hprojB] at hxB
      obtain ⟨⟨_, certB⟩, hmem, hfst⟩ := hxB
      dsimp only at hfst
      subst hfst
      refine ⟨delimit x ++ certB, ?_⟩
      simp only [clyHashedPreimageCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        undelimit_delimit_append, dropDelimited_delimit_append, min_eq_right hn, min_eq_right hℓ,
        and_true]
      exact ⟨⟨⟨⟨hn, hℓ⟩, hxlen⟩, hhash⟩, (hWB _).mp hmem⟩

/-- Exact slice agreement on framed words: whenever `delimit x ++ 1^{|z|} ∈ B ↔ x ∈ L` for all
length-`n` words `x` and `n, ℓ ≤ |z|`, membership of `z = delimit w ++ padZ` in
`clyHashedPreimageNP B` coincides with `hashedImage (L.slice n) H v y = true`. -/
private theorem mem_clyHashedPreimageNP_iff_hashedImage {B L : Set (List Bool)}
    {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ) (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n)
    (v : BitString (clyFinalSeedLen n ℓ)) (y : BitString ℓ) (padW padZ : List Bool)
    (hB_iff : ∀ x : List Bool, x.length = n →
      (delimit x ++ List.replicate (delimit (delimit (clyHeader n ℓ (List.ofFn v) ++ List.ofFn y) ++
        padW) ++ padZ).length true ∈ B ↔ x ∈ L))
    (hn_le : n ≤ (delimit (delimit (clyHeader n ℓ (List.ofFn v) ++ List.ofFn y) ++
      padW) ++ padZ).length)
    (hℓ_le : ℓ ≤ (delimit (delimit (clyHeader n ℓ (List.ofFn v) ++ List.ofFn y) ++
      padW) ++ padZ).length) :
    delimit (delimit (clyHeader n ℓ (List.ofFn v) ++ List.ofFn y) ++ padW) ++ padZ ∈
      clyHashedPreimageNP B ↔
      hashedImage (Language.slice L n)
        (clyFinalHashB2 n ℓ hn hℓ1 hℓ_ub).toAlmostUniversalHashB2 v y = true := by
  refine Iff.trans ?_ hashedImage_eq_true_iff.symm
  unfold clyHashedPreimageNP
  dsimp only [Set.mem_ofPred_eq]
  rw [undelimit_delimit_append, clyDecodeTuple_delimit]
  constructor
  · rintro ⟨_, _, x, hxlen, hhash, hxB⟩
    have hxL : x ∈ L := (hB_iff x hxlen).mp hxB
    refine ⟨ofList n x, Language.slice_eq_true_iff.mpr (by rwa [ofFn_ofList hxlen]), ?_⟩
    rw [← ofFn_ofList hxlen, ofList_clyFinalHashEval_eq_eval hn hℓ1 hℓ_ub] at hhash
    exact List.ofFn_injective hhash
  · rintro ⟨x', hx', hcirc⟩
    refine ⟨hn_le, hℓ_le, List.ofFn x', List.length_ofFn, ?_, ?_⟩
    · rw [ofList_clyFinalHashEval_eq_eval hn hℓ1 hℓ_ub]
      exact congrArg List.ofFn hcirc
    · exact (hB_iff _ List.length_ofFn).mpr (Language.slice_eq_true_iff.mp hx')

/-- **CLY22 Lemma 4.2 (probabilistic circuit extraction from small circuits for a hashed-slice
language):** if `A : Set (List Bool)` agrees with `hashedImage (L.slice n)` at padded length `m`
and has De Morgan slice complexity at most `sizeD` at length `m`, then `L.slice n` is computed by a
`ProbabilisticB2Circuit` of any size `sizeTotal ≥ 2 * n + 2 * clyModerateWidth n * (61440 * s) +
1 + (sizeD + 2)` with one-sided error at most `(2 ^ s : ℝ)⁻¹`. -/
theorem exists_probB2_of_hashedSlice_complexity_le {L A : Set (List Bool)}
    {n s m sizeD sizeTotal : ℕ}
    (hn : 2 ^ 128 ≤ n) (hs1 : 1 ≤ s) (hℓ_ub : 61440 * s ≤ clyPolylogMaxOutputLength n)
    (hSparse : (acceptingTables (Language.slice L n)).card ≤ 2 ^ s)
    (hFrame : ∀ v : BitString (clyFinalSeedLen n (61440 * s)),
      2 * ((clyHeader n (61440 * s) (List.ofFn v)).length + 61440 * s) + 1 ≤ m)
    (hAgree : ∀ (v : BitString (clyFinalSeedLen n (61440 * s))) (y : BitString (61440 * s)),
      let padW := List.replicate
        (m - (2 * ((clyHeader n (61440 * s) (List.ofFn v)).length + 61440 * s) + 1)) false
      delimit (clyHeader n (61440 * s) (List.ofFn v) ++ List.ofFn y) ++ padW ∈ A ↔
        hashedImage (Language.slice L n)
          (clyFinalHashB2 n (61440 * s) hn (by omega) hℓ_ub).toAlmostUniversalHashB2 v y = true)
    (hSize : complexity Boolean.interpretation (single (Language.slice A m)) ≤ sizeD)
    (hTotal : 2 * n + 2 * clyModerateWidth n * (61440 * s) + 1 + (sizeD + 2) ≤ sizeTotal) :
    ∃ P : ProbabilisticB2Circuit n sizeTotal,
      ComputesWithOneSidedError P (Language.slice L n) (((2 ^ s : ℕ) : ℝ)⁻¹) := by
  let sizeH := 2 * n + 2 * clyModerateWidth n * (61440 * s) + 1
  let sizeGap := sizeTotal - sizeH
  let H := (clyFinalHashB2 n (61440 * s) hn (by omega) hℓ_ub).toAlmostUniversalHashB2
  have hsum : sizeH + sizeGap = sizeTotal := by omega
  have hcomp : ∀ v : H.seed,
      complexity Boolean.interpretation (single (hashedImage (Language.slice L n) H v)) ≤
        sizeGap := by
    intro v
    set padW := List.replicate
      (m - (2 * ((clyHeader n (61440 * s) (List.ofFn v)).length + 61440 * s) + 1)) false
    have hlen : 2 * ((clyHeader n (61440 * s) (List.ofFn v)).length + 61440 * s) + 1 +
        padW.length = m := by
      simp only [padW, List.length_replicate]
      exact Nat.add_sub_of_le (hFrame v)
    have hle := complexity_slice_hardwire_delimit_le (A : Language Bool)
      (clyHeader n (61440 * s) (List.ofFn v)) padW (fun y => (hAgree v y).symm)
    rw [hlen] at hle
    exact (hle.trans (Nat.add_le_add_right hSize 2)).trans (by omega)
  have hEx : ∃ P : ProbabilisticB2Circuit n (sizeH + sizeGap),
      ComputesWithOneSidedError P (Language.slice L n) (((2 ^ s : ℕ) : ℝ)⁻¹) := by
    obtain ⟨P, hP⟩ := exists_probabilisticB2Circuit_of_deMorgan_hashedImage H hSparse hcomp
    rw [computesWithOneSidedError_iff] at hP
    refine ⟨P, (computesWithOneSidedError_iff P (Language.slice L n) _).mpr
      ⟨hP.1, fun x hx => (hP.2 x hx).trans ?_⟩⟩
    have herr := three_mul_exp_neg_three_le hs1
    have hmul : ((2 ^ s : ℕ) : ℝ) * (3 * Real.exp (-((61440 * s : ℕ) : ℝ) / 20480)) ≤
        ((2 ^ s : ℕ) : ℝ) * ((2 ^ (2 * s) : ℕ) : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left herr (by positivity)
    have hsimp : ((2 ^ s : ℕ) : ℝ) * ((2 ^ (2 * s) : ℕ) : ℝ)⁻¹ = ((2 ^ s : ℕ) : ℝ)⁻¹ := by
      have h2 : ((2 ^ (2 * s) : ℕ) : ℝ) = ((2 ^ s : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) := by
        push_cast
        rw [two_mul, pow_add]
      rw [h2, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    exact hmul.trans_eq hsimp
  exact hsum ▸ hEx

/-- Shared slice extraction for pullbacks `g ⁻¹' clyHashedPreimageNP B_L` along
`g w = delimit w ++ 1^{P |w|}` at an arbitrary divergent length schedule `m : ℕ → ℕ`. -/
private theorem eventually_probB2_of_paddedPreimage_size_le {L B_L : Set (List Bool)}
    {T s m P S_A : ℕ → ℕ}
    (hm_tendsto : Tendsto m atTop atTop)
    (hB_L_iff : ∀ (x u : List Bool), T x.length ≤ u.length →
      (delimit x ++ u ∈ B_L ↔ x ∈ L))
    (hs : ∀ᶠ n in atTop, 1 ≤ s n ∧ 61440 * s n ≤ clyPolylogMaxOutputLength n)
    (hSparse : ∀ᶠ n in atTop, (acceptingTables (Language.slice L n)).card ≤ 2 ^ s n)
    (hFrame : ∀ᶠ n in atTop,
      2 * (4 * n.size + 4 * (61440 * s n).size + 2 * clyFinalSeedLen n (61440 * s n) + 5 +
        61440 * s n) + 1 ≤ m n)
    (hP_ge : ∀ᶠ n in atTop, max n (T n) ≤ P (m n))
    (hS_A_le : ∀ᶠ n in atTop, S_A (m n) ≤ Nat.sqrt n)
    (hSize : ((fun w : List Bool => delimit w ++ List.replicate (P w.length) true) ⁻¹'
      clyHashedPreimageNP B_L : Language Bool) ∈ Boolean.SizeAtTop S_A) :
    ∀ᶠ n in atTop,
      ∃ P_c : ProbabilisticB2Circuit n (2 * n + n / (16 * Nat.log 2 (Nat.log 2 n))),
        ComputesWithOneSidedError P_c (Language.slice L n) (((2 ^ s n : ℕ) : ℝ)⁻¹) := by
  filter_upwards [hs, hSparse, hFrame, hP_ge, hS_A_le, hm_tendsto.eventually hSize,
    eventually_sqrt_add_le_overhead, eventually_ge_atTop (2 ^ 128)] with
    n ⟨hs1, hℓ_ub⟩ hsp hfr hPge hSA hSize_n hsq_ov hn
  have hFrameV : ∀ v : BitString (clyFinalSeedLen n (61440 * s n)),
      2 * ((clyHeader n (61440 * s n) (List.ofFn v)).length + 61440 * s n) + 1 ≤ m n := fun v => by
    have h1 := length_clyHeader_le n (61440 * s n) (List.ofFn v)
    rw [List.length_ofFn] at h1
    omega
  have hℓn : 61440 * s n ≤ n := cly_outputLen_le_n hn hℓ_ub
  have hAgree : ∀ (v : BitString (clyFinalSeedLen n (61440 * s n))) (y : BitString (61440 * s n)),
      let padW := List.replicate
        (m n - (2 * ((clyHeader n (61440 * s n) (List.ofFn v)).length + 61440 * s n) + 1)) false
      delimit (clyHeader n (61440 * s n) (List.ofFn v) ++ List.ofFn y) ++ padW ∈
        (fun w : List Bool => delimit w ++ List.replicate (P w.length) true) ⁻¹'
          clyHashedPreimageNP B_L ↔
        hashedImage (Language.slice L n)
          (clyFinalHashB2 n (61440 * s n) hn (by omega) hℓ_ub).toAlmostUniversalHashB2 v y = true :=
    fun v y => by
      set padW := List.replicate
        (m n - (2 * ((clyHeader n (61440 * s n) (List.ofFn v)).length + 61440 * s n) + 1)) false
      have hwlen : (delimit (clyHeader n (61440 * s n) (List.ofFn v) ++ List.ofFn y) ++
          padW).length = m n := by
        simp only [List.length_append, length_delimit, List.length_ofFn, padW,
          List.length_replicate]
        exact Nat.add_sub_of_le (hFrameV v)
      change delimit (delimit (clyHeader n (61440 * s n) (List.ofFn v) ++ List.ofFn y) ++ padW) ++
          List.replicate
            (P (delimit (clyHeader n (61440 * s n) (List.ofFn v) ++ List.ofFn y) ++ padW).length)
            true ∈ clyHashedPreimageNP B_L ↔ _
      rw [hwlen]
      refine mem_clyHashedPreimageNP_iff_hashedImage hn (by omega) hℓ_ub v y padW
        (List.replicate (P (m n)) true) (fun x hxlen => ?_) ?_ ?_
      · exact hB_L_iff x _ (by
          rw [hxlen]
          simp only [List.length_replicate, List.length_append]
          omega)
      · simp only [List.length_append, List.length_replicate]
        omega
      · simp only [List.length_append, List.length_replicate]
        omega
  exact exists_probB2_of_hashedSlice_complexity_le hn hs1 hℓ_ub hsp hFrameV hAgree
    hSize_n (cly_total_circuit_size_le hn hℓ_ub hsq_ov hSA)

/-- **CLY22 Theorem 4.1 (asymptotic sparse `NTIME` magnification, literal `1/5` exponent):**
let `c ≥ 1`, let `L ∈ NTIME encBits T` be eventually `2 ^ s n`-sparse with
`1 ≤ s n` and `61440 * s n ≤ clyPolylogMaxOutputLength n`, and let `P : ℕ → ℕ` be a unary padding
bound computable within time `O(PT |w|)` eventually satisfying `max n (T n) ≤ P (clyPaddedLen c n)`.
If `L` cannot be computed for all sufficiently large `n` by probabilistic `B₂` circuits of size
`2 * n + n / (16 * Nat.log 2 (Nat.log 2 n))` with one-sided error `(2 ^ s n : ℝ)⁻¹`, then there
exists `d` such that
`¬ (NTIME encBits (fun m => (m + PT m + 1) ^ d) ⊆`
`Boolean.SizeAtTop (fun m => 2 ^ (c * Nat.nthRoot 5 m)))`.

Note: this statement specializes `exists_probB2_of_hashedSlice_complexity_le`'s sharper
`s(n)`-dependent bound `2 * n + 2 * clyModerateWidth n * (61440 * s n) + 1 + (sizeD + 2)` to the
uniform worst-case threshold `2 * n + n / (16 * Nat.log 2 (Nat.log 2 n))` matching CLY22 Theorems
1.2, 1.3, and 4.5, yielding a stronger hardness hypothesis (weaker magnification) whenever
`s(n) = o(log² n / log log n)`. -/
theorem asymptotic_sparse_NTIME_magnification_theorem41 {c : ℕ} (hc : 1 ≤ c)
    {T s P PT : ℕ → ℕ} {SP : List Bool → ℕ} {L : Set (List Bool)}
    (hL : L ∈ NTIME encBits T)
    (hs : ∀ᶠ n in atTop, 1 ≤ s n ∧ 61440 * s n ≤ clyPolylogMaxOutputLength n)
    (hSparse : ∀ᶠ n in atTop, (acceptingTables (Language.slice L n)).card ≤ 2 ^ s n)
    (hP_comp : ComputableInOWithOutput (fun w : List Bool => P w.length) encBits encUnary
      (fun w => PT w.length) SP)
    (hP_ge : ∀ᶠ n in atTop, max n (T n) ≤ P (clyPaddedLen c n))
    (hHard : ¬ ∀ᶠ n in atTop,
      ∃ P_c : ProbabilisticB2Circuit n (2 * n + n / (16 * Nat.log 2 (Nat.log 2 n))),
        ComputesWithOneSidedError P_c (Language.slice L n) (((2 ^ s n : ℕ) : ℝ)⁻¹)) :
    ∃ d : ℕ, ¬ (NTIME encBits (fun m => (m + PT m + 1) ^ d) ⊆
      Boolean.SizeAtTop (fun m => 2 ^ (c * Nat.nthRoot 5 m))) := by
  obtain ⟨B_L, hB_L, hB_L_iff⟩ := exists_mem_NP_delimit_append_mem_iff_of_mem_NTIME hL
  have hB_hash : clyHashedPreimageNP B_L ∈ NP encBits := clyHashedPreimageNP_mem_NP hB_L
  have hg : ComputableInOWithOutput
      (fun w : List Bool => delimit w ++ List.replicate (P w.length) true) encBits encBits
      (fun w => w.length + PT w.length) (fun w => w.length + SP w) :=
    (ComputableInOWithOutput.of_linear
      (.of_delimit (f := id) (encMid := encDelimited encBits) fun _ => rfl)).append
      hP_comp fun _ => rfl
  obtain ⟨d, hd⟩ := preimage_mem_NTIME_of_mem_NP (T₀ := fun m => m + PT m) hB_hash hg
  refine ⟨d, fun hSub => hHard ?_⟩
  have hℓ : ∀ᶠ n in atTop, 1 ≤ 61440 * s n ∧ 61440 * s n ≤ clyPolylogMaxOutputLength n :=
    hs.mono fun _ ⟨h1, h2⟩ => ⟨by omega, h2⟩
  exact eventually_probB2_of_paddedPreimage_size_le (tendsto_clyPaddedLen hc) hB_L_iff hs hSparse
    (eventually_clyFrameLen_le_clyPaddedLen hc hℓ) hP_ge
    ((eventually_ge_atTop 1).mono fun _ hn => two_pow_mul_nthRoot_clyPaddedLen_le hn)
    (hSub hd)

/-- **CLY22 Theorem 1.2 (1) (high-end sparse `NP` magnification with literal `1/5` exponent):**
for an eventually `2 ^ s n`-sparse `L ∈ NP encBits` hard against probabilistic `B₂` circuits of
size `2 * n + n / (16 * Nat.log 2 (Nat.log 2 n))` with one-sided error `(2 ^ s n : ℝ)⁻¹`, for
every `c ≥ 1` there exists `K` with
`¬ (NTIME encBits (fun m => 2 ^ (K * (Nat.nthRoot 5 m + 1))) ⊆`
`Boolean.SizeAtTop (fun m => 2 ^ (c * Nat.nthRoot 5 m)))`. -/
theorem asymptotic_sparse_NP_magnification_subexp {s : ℕ → ℕ} {L : Set (List Bool)}
    (hL : L ∈ NP encBits)
    (hs : ∀ᶠ n in atTop, 1 ≤ s n ∧ 61440 * s n ≤ clyPolylogMaxOutputLength n)
    (hSparse : ∀ᶠ n in atTop, (acceptingTables (Language.slice L n)).card ≤ 2 ^ s n)
    (hHard : ¬ ∀ᶠ n in atTop,
      ∃ P_c : ProbabilisticB2Circuit n (2 * n + n / (16 * Nat.log 2 (Nat.log 2 n))),
        ComputesWithOneSidedError P_c (Language.slice L n) (((2 ^ s n : ℕ) : ℝ)⁻¹))
    {c : ℕ} (hc : 1 ≤ c) :
    ∃ K : ℕ, ¬ (NTIME encBits (fun m => 2 ^ (K * (Nat.nthRoot 5 m + 1))) ⊆
      Boolean.SizeAtTop (fun m => 2 ^ (c * Nat.nthRoot 5 m))) := by
  obtain ⟨k, hk⟩ := mem_NP_iff_exists_mem_NTIME.mp hL
  have hL' : L ∈ NTIME encBits (fun n => (n + 1) ^ k) :=
    NTIME_mono (fun n => Nat.pow_le_pow_left (Nat.le_succ n) k) hk
  obtain ⟨K₀, hP_comp⟩ := exists_computableInO_two_pow_nthRoot_five (2 * c * (k + 1))
  have hP_ge : ∀ᶠ n in atTop,
      max n ((n + 1) ^ k) ≤ 2 ^ (2 * c * (k + 1) * (Nat.nthRoot 5 (clyPaddedLen c n) + 1)) := by
    refine Eventually.of_forall fun n => ?_
    have hn_lt : n < 2 ^ (2 * c * (Nat.nthRoot 5 (clyPaddedLen c n) + 1)) :=
      lt_two_pow_of_clyPaddedLen_eq hc rfl
    have h1 : n ≤ 2 ^ (2 * c * (k + 1) * (Nat.nthRoot 5 (clyPaddedLen c n) + 1)) :=
      hn_lt.le.trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))))
    have h2 : (n + 1) ^ k ≤ 2 ^ (2 * c * (k + 1) * (Nat.nthRoot 5 (clyPaddedLen c n) + 1)) := by
      calc (n + 1) ^ k ≤ (2 ^ (2 * c * (Nat.nthRoot 5 (clyPaddedLen c n) + 1))) ^ k :=
            Nat.pow_le_pow_left hn_lt k
        _ = 2 ^ (2 * c * k * (Nat.nthRoot 5 (clyPaddedLen c n) + 1)) := by
            rw [← pow_mul]
            congr 1
            ring
        _ ≤ 2 ^ (2 * c * (k + 1) * (Nat.nthRoot 5 (clyPaddedLen c n) + 1)) :=
            Nat.pow_le_pow_right (by decide)
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ k)))
    exact max_le h1 h2
  obtain ⟨d, hd⟩ := asymptotic_sparse_NTIME_magnification_theorem41 hc hL' hs hSparse
    (P := fun m => 2 ^ (2 * c * (k + 1) * (Nat.nthRoot 5 m + 1)))
    (PT := fun m => 2 ^ (K₀ * (Nat.nthRoot 5 m + 1))) hP_comp hP_ge hHard
  refine ⟨(K₀ + 7) * d, fun hSub => hd (Set.Subset.trans ?_ hSub)⟩
  refine NTIME_mono fun m => ?_
  set r := Nat.nthRoot 5 m + 1
  have hr1 : 1 ≤ r := Nat.succ_pos _
  have hm_le : m ≤ 2 ^ (5 * r) := le_two_pow_five_mul_nthRoot_succ m
  have hbase : m + 2 ^ (K₀ * r) + 1 ≤ 2 ^ ((K₀ + 7) * r) := by
    have h1 : 2 ^ (5 * r) ≤ 2 ^ ((K₀ + 5) * r) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    have h2 : 2 ^ (K₀ * r) ≤ 2 ^ ((K₀ + 5) * r) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    have h3 : 1 ≤ 2 ^ ((K₀ + 5) * r) := Nat.one_le_two_pow
    have h4 : 4 * 2 ^ ((K₀ + 5) * r) ≤ 2 ^ ((K₀ + 7) * r) := by
      calc 4 * 2 ^ ((K₀ + 5) * r) = 2 ^ ((K₀ + 5) * r + 2) := by
            rw [pow_add]
            ring
        _ ≤ 2 ^ ((K₀ + 7) * r) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    omega
  calc (m + 2 ^ (K₀ * r) + 1) ^ d
      ≤ (2 ^ ((K₀ + 7) * r)) ^ d := Nat.pow_le_pow_left hbase d
    _ = 2 ^ ((K₀ + 7) * d * r) := by
        rw [← pow_mul]
        congr 1
        ring

/-- **CLY22 Theorem 1.2 (2) (`NP ⊈ SizeAtTop[O(m^d)]` for every fixed degree `d`):**
under the same sparse-`NP` probabilistic `B₂` hardness hypothesis, for every `d : ℕ` there exists
a single language `A ∈ NP encBits` that does not lie in
`Boolean.SizeAtTop (fun m => C * (m + 1) ^ d)` for any constant `C : ℕ`. -/
theorem asymptotic_sparse_NP_not_SizeAtTop_pow {s : ℕ → ℕ} {L : Set (List Bool)}
    (hL : L ∈ NP encBits)
    (hs : ∀ᶠ n in atTop, 1 ≤ s n ∧ 61440 * s n ≤ clyPolylogMaxOutputLength n)
    (hSparse : ∀ᶠ n in atTop, (acceptingTables (Language.slice L n)).card ≤ 2 ^ s n)
    (hHard : ¬ ∀ᶠ n in atTop,
      ∃ P_c : ProbabilisticB2Circuit n (2 * n + n / (16 * Nat.log 2 (Nat.log 2 n))),
        ComputesWithOneSidedError P_c (Language.slice L n) (((2 ^ s n : ℕ) : ℝ)⁻¹))
    (d : ℕ) :
    ∃ A : Language Bool, (A : Set (List Bool)) ∈ NP encBits ∧
      ∀ C : ℕ, A ∉ Boolean.SizeAtTop (fun m => C * (m + 1) ^ d) := by
  obtain ⟨k, hk⟩ := mem_NP_iff_exists_mem_NTIME.mp hL
  have hL' : L ∈ NTIME encBits (fun n => (n + 1) ^ k) :=
    NTIME_mono (fun n => Nat.pow_le_pow_left (Nat.le_succ n) k) hk
  obtain ⟨B_L, hB_L, hB_L_iff⟩ := exists_mem_NP_delimit_append_mem_iff_of_mem_NTIME hL'
  have hB_hash : clyHashedPreimageNP B_L ∈ NP encBits := clyHashedPreimageNP_mem_NP hB_L
  let r := 2 * d + 1
  let E := r * (k + 1)
  have hg : ComputableInPolyTime
      (fun w : List Bool => delimit w ++ List.replicate ((w.length + 1) ^ E) true)
      encBits encBits := by
    have hpow : ComputableInPolyTime (fun w : List Bool => (w.length + 1) ^ E) encBits encUnary :=
      by polytime
    exact ComputableInPolyTime.bitsAppend ComputableInPolyTime.delimit
      (hpow.of_enc_eq fun _ => rfl)
  obtain ⟨dg, _, hdg⟩ := hg.exists_degree
  obtain ⟨d', hd'⟩ := preimage_mem_NTIME_of_mem_NP (T₀ := fun m => (m + 1) ^ dg) hB_hash hdg.inO
  obtain ⟨e, he⟩ := (show PolynomiallyBounded (fun m => ((m + 1) ^ dg + 1) ^ d') by fun_prop)
  have hA_NP : (fun w : List Bool => delimit w ++ List.replicate ((w.length + 1) ^ E) true) ⁻¹'
      clyHashedPreimageNP B_L ∈ NP encBits :=
    mem_NP_iff_exists_mem_NTIME.mpr ⟨e, NTIME_mono_of_eventually_le he hd'⟩
  refine ⟨_, hA_NP, fun C hSize => ?_⟩
  have hℓ : ∀ᶠ n in atTop, 1 ≤ 61440 * s n ∧ 61440 * s n ≤ clyPolylogMaxOutputLength n :=
    hs.mono fun _ ⟨h1, h2⟩ => ⟨by omega, h2⟩
  refine hHard (eventually_probB2_of_paddedPreimage_size_le (T := fun n => (n + 1) ^ k)
    (m := Nat.nthRoot r) (P := fun m => (m + 1) ^ E) (tendsto_nthRoot (by omega))
    (by simpa [encBits_apply] using hB_L_iff)
    hs hSparse (eventually_clyFrameLen_le_nthRoot (r := r) (by omega) hℓ)
    (Eventually.of_forall fun n => ?_) (eventually_mul_nthRoot_pow_le_sqrt C d) hSize)
  have hn_lt : n < (Nat.nthRoot r n + 1) ^ r :=
    (Nat.nthRoot_lt_iff (by omega)).mp (Nat.lt_succ_self _)
  refine max_le (hn_lt.le.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by
    dsimp only [E]
    nlinarith))) ?_
  refine (Nat.pow_le_pow_left hn_lt k).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (by
    dsimp only [E]
    nlinarith)

/-- **CLY22 Theorem 1.3 (low-end subexponential magnification to `NEXP ⊈ P/poly`):**
if there exists an eventually `2 ^ s n`-sparse language `L ∈ NTIME encBits T` with
`∀ r ≥ 1, ∀ᶠ n, T n ≤ 2 ^ Nat.nthRoot r n` (`T(n) = 2 ^ (n ^ o(1))`) that cannot be computed for
all sufficiently large `n` by probabilistic `B₂` circuits of size
`2 * n + n / (16 * Nat.log 2 (Nat.log 2 n))` with one-sided error `(2 ^ s n : ℝ)⁻¹`, then
`¬ (NEXP encBits ⊆ Boolean.PPolyOn encBits)`. -/
theorem asymptotic_sparse_subexp_NTIME_not_NEXP_subset_PPoly {T s : ℕ → ℕ} {L : Set (List Bool)}
    (hL : L ∈ NTIME encBits T)
    (hT : ∀ r ≥ 1, ∀ᶠ n in atTop, T n ≤ 2 ^ Nat.nthRoot r n)
    (hs : ∀ᶠ n in atTop, 1 ≤ s n ∧ 61440 * s n ≤ clyPolylogMaxOutputLength n)
    (hSparse : ∀ᶠ n in atTop, (acceptingTables (Language.slice L n)).card ≤ 2 ^ s n)
    (hHard : ¬ ∀ᶠ n in atTop,
      ∃ P_c : ProbabilisticB2Circuit n (2 * n + n / (16 * Nat.log 2 (Nat.log 2 n))),
        ComputesWithOneSidedError P_c (Language.slice L n) (((2 ^ s n : ℕ) : ℝ)⁻¹)) :
    ¬ (NEXP encBits ⊆ Boolean.PPolyOn encBits) := by
  intro hSub
  obtain ⟨B_L, hB_L, hB_L_iff⟩ := exists_mem_NP_delimit_append_mem_iff_of_mem_NTIME hL
  have hB_hash : clyHashedPreimageNP B_L ∈ NP encBits := clyHashedPreimageNP_mem_NP hB_L
  have hA_NEXP : (fun w : List Bool => delimit w ++ List.replicate (2 ^ w.length) true) ⁻¹'
      clyHashedPreimageNP B_L ∈ NEXP encBits :=
    preimage_pad_mem_NEXP (enc := encBits) hB_hash ComputableInPolyTime.id' fun _ => le_rfl
  obtain ⟨d, hSize⟩ := Boolean.mem_PPoly_iff_exists_mem_SIZE.mp
    (Boolean.mem_PPolyOn_encBits_iff.mp (hSub hA_NEXP))
  let r := 2 * d + 1
  have hℓ : ∀ᶠ n in atTop, 1 ≤ 61440 * s n ∧ 61440 * s n ≤ clyPolylogMaxOutputLength n :=
    hs.mono fun _ ⟨h1, h2⟩ => ⟨by omega, h2⟩
  refine hHard (eventually_probB2_of_paddedPreimage_size_le (m := Nat.nthRoot r)
    (P := fun m => 2 ^ m) (tendsto_nthRoot (by omega)) hB_L_iff hs hSparse
    (eventually_clyFrameLen_le_nthRoot (r := r) (by omega) hℓ) ?_
    (eventually_mul_nthRoot_pow_le_sqrt d d) (Eventually.of_forall hSize))
  have hid : ∀ᶠ n in atTop, n ≤ 2 ^ Nat.nthRoot r n :=
    (QuasipolynomiallyBounded.of_polynomiallyBounded
      (by fun_prop : PolynomiallyBounded id)).eventually_le_two_pow_nthRoot (by omega)
  filter_upwards [hT r (by omega), hid] with n hTn hn2
  exact max_le hn2 hTn

end SparseNTIMEMagnification

/-! ### Section 3: Explicit Obstruction Magnification (CLY22 Definition 4.4 & Theorem 4.5) -/

section ExplicitObstructionMagnification

/-- Canonical bit encoding of an explicit obstruction list `List (List Bool × Bool)`: a
concatenation of framed (`delimit`) entries, each encoded as a framed raw input bitstring
(`encBits`) followed by its 1-bit output (`encBool`), matching `Cslib.Complexity.encObstruction`. -/
abbrev encObstructionList : List (List Bool × Bool) ↪ List Bool :=
  encList (encProd encBits encBool)

/-- Finite set of length-`n` inputs appearing in an explicit obstruction list `pairs n`. -/
def obstructionFinset (pairs : ℕ → List (List Bool × Bool)) (n : ℕ) :
    Finset (BitString n) :=
  ((pairs n).map fun p => ofList n p.1).toFinset

/-- Target Boolean function on `BitString n` induced by `pairs n`: returns the paired bit when
`List.ofFn x` appears in `pairs n`, and `false` otherwise. -/
def obstructionTarget (pairs : ℕ → List (List Bool × Bool)) (n : ℕ)
    (x : BitString n) : Bool :=
  (((pairs n).find? fun p => p.1 == List.ofFn x).map Prod.snd).getD false

/-- Membership in `obstructionFinset pairs n`: a bitstring `x` belongs to
`obstructionFinset pairs n` iff some pair `p ∈ pairs n` satisfies `ofList n p.1 = x`. -/
@[simp, scoped grind =]
theorem mem_obstructionFinset_iff {pairs : ℕ → List (List Bool × Bool)} {n : ℕ}
    {x : BitString n} :
    x ∈ obstructionFinset pairs n ↔ ∃ p ∈ pairs n, ofList n p.1 = x := by
  simp only [obstructionFinset, List.mem_toFinset, List.mem_map]

/-- On an obstruction list with distinct length-`n` inputs,
`obstructionTarget pairs n (ofList n p.1)` equals `p.2` for every `p ∈ pairs n`. -/
theorem obstructionTarget_of_mem {pairs : ℕ → List (List Bool × Bool)} {n : ℕ}
    (hlen : ∀ p ∈ pairs n, p.1.length = n) (hnodup : ((pairs n).map Prod.fst).Nodup)
    {p : List Bool × Bool} (hp : p ∈ pairs n) :
    obstructionTarget pairs n (ofList n p.1) = p.2 := by
  have hfind : (pairs n).find? (fun q => q.1 == List.ofFn (ofList n p.1)) = some p := by
    rw [ofFn_ofList (hlen p hp), List.find?_eq_some_iff_append]
    refine ⟨by simp, ?_⟩
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hp
    refine ⟨l₁, l₂, hl, fun q hq => ?_⟩
    rw [Bool.not_eq_true', beq_eq_false_iff_ne]
    intro heq
    have hnd := hnodup
    rw [hl, List.map_append, List.map_cons, List.nodup_append] at hnd
    exact hnd.2.2 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) p.1 List.mem_cons_self heq
  simp only [obstructionTarget, hfind, Option.map_some, Option.getD_some]

/-- The cardinality of `obstructionFinset pairs n` is at most `(pairs n).length`. -/
theorem card_obstructionFinset_le (pairs : ℕ → List (List Bool × Bool)) (n : ℕ) :
    (obstructionFinset pairs n).card ≤ (pairs n).length := by
  unfold obstructionFinset
  exact (List.toFinset_card_le _).trans (by simp)

/-- On an obstruction list with distinct length-`n` inputs, `(x, true)` appears in `pairs n`
exactly when `ofList n x ∈ obstructionFinset pairs n` and
`obstructionTarget pairs n (ofList n x) = true`. -/
theorem exists_pair_iff_mem_obstructionFinset {pairs : ℕ → List (List Bool × Bool)} {n : ℕ}
    (hlen : ∀ p ∈ pairs n, p.1.length = n) (hnodup : ((pairs n).map Prod.fst).Nodup)
    (P : BitString n → Prop) :
    (∃ p ∈ pairs n, p.2 = true ∧ P (ofList n p.1)) ↔
      ∃ x ∈ obstructionFinset pairs n, obstructionTarget pairs n x = true ∧ P x := by
  constructor
  · rintro ⟨p, hp, hp2, hP⟩
    exact ⟨ofList n p.1, mem_obstructionFinset_iff.mpr ⟨p, hp, rfl⟩,
      (obstructionTarget_of_mem hlen hnodup hp).trans hp2, hP⟩
  · rintro ⟨x, hx, ht, hP⟩
    obtain ⟨p, hp, rfl⟩ := mem_obstructionFinset_iff.mp hx
    rw [obstructionTarget_of_mem hlen hnodup hp] at ht
    exact ⟨p, hp, ht, hP⟩

/-- **CLY22 Definition 4.4 (explicit obstruction):** a family of input-output pair lists
`pairs n` of length at most `S n` (eventually), printed from unary `1 ^ n` within deterministic
time and workspace `O(T n)` (`ComputableInOWithOutput`), with distinct length-`n` inputs, that
eventually forms a `B₂` obstruction (`IsB2Obstruction`) against size `sizeBound n`. -/
structure ExplicitObstruction (S T sizeBound : ℕ → ℕ) where
  /-- Input-output pairs `(x_i, y_i)` at input length `n`. -/
  pairs : ℕ → List (List Bool × Bool)
  /-- Eventually `|O_n| ≤ S n`. -/
  length_le : ∀ᶠ n in atTop, (pairs n).length ≤ S n
  /-- Deterministic multi-tape Turing machine printing `O_n` from unary `1 ^ n` in `O(T n)`. -/
  computable : ComputableInOWithOutput pairs encUnary encObstructionList T T
  /-- Every input in `O_n` has length `n`. -/
  input_length : ∀ n, ∀ p ∈ pairs n, p.1.length = n
  /-- Inputs in `O_n` are pairwise distinct (`x_i ≠ x_j` for `i ≠ j`). -/
  inputs_nodup : ∀ n, ((pairs n).map Prod.fst).Nodup
  /-- Eventually every `B₂` circuit of size at most `sizeBound n` disagrees with `O_n`. -/
  obstructs : ∀ᶠ n in atTop,
    IsB2Obstruction (sizeBound n) (obstructionFinset pairs n) (obstructionTarget pairs n)

/-- Deterministic decider for the CLY22 Theorem 4.5 intermediate language `L''` with input-length
cutoff `N_ub`: unpacks `((n, ℓ), (v, h)) := clyDecodeTuple w`, checks `n ≤ N_ub |w|` and
`ℓ ≤ N_ub |w|`, and tests whether some `(x, true) ∈ pairs n` hashes to `h` under
`clyFinalHashEval n ℓ v`. -/
private def clyObstructionDecider (pairs : ℕ → List (List Bool × Bool))
    (N_ub : ℕ → ℕ) (w : List Bool) : Bool :=
  let ((n, ℓ), (v, h)) := clyDecodeTuple w
  if decide (n ≤ N_ub w.length) && decide (ℓ ≤ N_ub w.length) then
    (pairs n).any fun p => p.2 && (clyFinalHashEval n ℓ v p.1 == h)
  else false

/-- Stage 1 helper for `clyObstructionDecider`: extracts `min N n` in unary in polynomial time. -/
private theorem computableInPolyTime_clyObstructionStage1 :
    ComputableInPolyTime
      (fun q : List Bool × ℕ => (q, min q.2 (clyDecodeTuple q.1).1.1))
      (encProd encBits encUnary) (encProd (encProd encBits encUnary) encUnary) := by
  polytime [clyDecodeTuple]

/-- Stage 2 helper for `clyObstructionDecider`: given `((w, N), list)`, runs the guarded hash
membership scan over `list` in polynomial time. -/
private def clyObstructionStage2 (s : (List Bool × ℕ) × List (List Bool × Bool)) : Bool :=
  let ((w, N), ps) := s
  let ((n, ℓ), (v, h)) := clyDecodeTuple w
  let nU := min N n
  let ℓU := min N ℓ
  if decide (n ≤ N) && decide (ℓ ≤ N) then
    ps.any fun p => p.2 && (clyFinalHashEval nU ℓU v p.1 == h)
  else false

/-- `clyObstructionStage2` is computable in polynomial time. -/
private theorem computableInPolyTime_clyObstructionStage2 :
    ComputableInPolyTime clyObstructionStage2
      (encProd (encProd encBits encUnary) encObstructionList) encBool := by
  let EStage2 := encProd (encProd encBits encUnary) encObstructionList
  have hcond : ComputableInPolyTime
      (fun s : (List Bool × ℕ) × List (List Bool × Bool) =>
        let t := clyDecodeTuple s.1.1
        decide (t.1.1 ≤ s.1.2) && decide (t.1.2 ≤ s.1.2))
      EStage2 encBool := by
    polytime [clyDecodeTuple]
  have hpar : ComputableInPolyTime
      (fun s : (List Bool × ℕ) × List (List Bool × Bool) =>
        let t := clyDecodeTuple s.1.1
        ((min s.1.2 t.1.1, min s.1.2 t.1.2), (t.2.1, t.2.2)))
      EStage2 encExplicitHashInput := by
    polytime [clyDecodeTuple]
  have htest : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × (List Bool × List Bool)) × (List Bool × Bool) =>
        u.2.2 && (clyFinalHashEval u.1.1.1 u.1.1.2 u.1.2.1 u.2.1 == u.1.2.2))
      (encProd encExplicitHashInput (encProd encBits encBool)) encBool := by
    let EU := encProd encExplicitHashInput (encProd encBits encBool)
    have hheval := computableInPolyTime_clyFinalHashEval.comp (by polytime : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × (List Bool × List Bool)) × (List Bool × Bool) =>
        ((u.1.1.1, u.1.1.2), (u.1.2.1, u.2.1))) EU encExplicitHashInput)
    have hb : ComputableInPolyTime
        (fun u : ((ℕ × ℕ) × (List Bool × List Bool)) × (List Bool × Bool) => u.2.2) EU encBool :=
      by polytime
    exact hb.bool_and' (hheval.beq (by polytime))
  have hany := ComputableInPolyTime.anyWith (encP := encExplicitHashInput)
    (encA := encProd encBits encBool) htest hpar
    (ComputableInPolyTime.snd (encProd encBits encUnary) encObstructionList)
  exact hcond.ite' hany (ComputableInPolyTime.const false)

/-- `clyObstructionDecider` lies in `DTIME` bounded by a polynomial in
`m + T_N m + N_ub m + T (N_ub m) + 1` whenever `N_ub w.length` is computable in unary in
`O(T_N |w|)` and `pairs` is computable from unary `1 ^ n` in `O(T n)` for monotone `T`. -/
private theorem clyObstructionLang_mem_DTIME {pairs : ℕ → List (List Bool × Bool)}
    {N_ub T_N T : ℕ → ℕ} {S_N : List Bool → ℕ}
    (hT_mono : Monotone T)
    (hO : ComputableInOWithOutput pairs encUnary encObstructionList T T)
    (hN : ComputableInOWithOutput (fun w : List Bool => N_ub w.length) encBits encUnary
      (fun w => T_N w.length) S_N) :
    ∃ D : ℕ, {w | clyObstructionDecider pairs N_ub w = true} ∈
      DTIME encBits fun m => (m + T_N m + N_ub m + T (N_ub m) + 1) ^ D := by
  let EPrep := encProd encBits encUnary
  let EStage2 := encProd EPrep encObstructionList
  obtain ⟨d₁, _, hd₁⟩ := computableInPolyTime_clyObstructionStage1.exists_degree
  obtain ⟨d₂, _, hd₂⟩ := computableInPolyTime_clyObstructionStage2.exists_degree
  have hstep1 := hd₁.inO.comp (ComputableInOWithOutput.id'.prod hN)
  have hid := ComputableInOWithOutput.id' (encMid := encProd EPrep encUnary)
  have hstep2 := (ComputableInOWithOutput.fst' hid).prod
    (hO.comp (ComputableInOWithOutput.snd' hid))
  have hpipe := hd₂.inO.comp (hstep2.comp hstep1)
  have hagree : ∀ w : List Bool,
      clyObstructionStage2 ((w, N_ub w.length),
        pairs (min (N_ub w.length) (clyDecodeTuple w).1.1)) =
        clyObstructionDecider pairs N_ub w := fun w => by
    dsimp only [clyObstructionStage2, clyObstructionDecider]
    split_ifs with hc
    · obtain ⟨hn, hℓ⟩ := (Bool.and_eq_true _ _).mp hc
      simp only [min_eq_right (of_decide_eq_true hn), min_eq_right (of_decide_eq_true hℓ)]
    · rfl
  have hdec : ComputableInOWithOutput (clyObstructionDecider pairs N_ub) encBits encBool _ _ :=
    hpipe.of_enc_eq fun w => congrArg encBool (hagree w).symm
  obtain ⟨cO, hcO⟩ := hO.length_le
  set D := max d₁ 1 + d₂ + 2
  refine ⟨D, setOf_mem_DTIME_of_computableInO
    (h := hdec.mono_time (3 ^ d₁ + (cO + 6) ^ d₂ + 12) fun w => ?_) (fun _ => le_rfl)⟩
  set m := w.length
  set B := m + T_N m + N_ub m + T (N_ub m) + 1
  set nCap := min (N_ub m) (clyDecodeTuple w).1.1
  set e1 := encProd EPrep encUnary ((w, N_ub m), nCap)
  set e2 := EStage2 ((w, N_ub m), pairs nCap)
  have hB1 : 1 ≤ B := by omega
  have hmin_le : nCap ≤ N_ub m := Nat.min_le_left _ _
  have hTmin : T nCap ≤ T (N_ub m) := hT_mono hmin_le
  have hlen0 : (EPrep (w, N_ub m)).length + 1 ≤ 3 * B := by enc_len [EPrep]
  have hlen1 : e1.length ≤ 5 * B := by dsimp only [e1]; enc_len [EPrep]
  have hlenO : (encObstructionList (pairs nCap)).length ≤ cO * B :=
    (hcO _).trans (Nat.mul_le_mul_left cO (by omega))
  have hlen2 : e2.length + 1 ≤ (cO + 6) * B := by
    simp only [e2, EStage2, EPrep, length_encProd, encBits_apply, encUnary_apply,
      List.length_replicate]
    calc 2 * (2 * w.length + 1 + N_ub m) + 1 + (encObstructionList (pairs nCap)).length + 1
        ≤ 6 * B + cO * B := by omega
      _ = (cO + 6) * B := by ring
  have hpow1 : ((EPrep (w, N_ub m)).length + 1) ^ d₁ ≤ 3 ^ d₁ * B ^ D := by
    calc _ ≤ (3 * B) ^ d₁ := Nat.pow_le_pow_left hlen0 d₁
      _ = 3 ^ d₁ * B ^ d₁ := mul_pow 3 B d₁
      _ ≤ 3 ^ d₁ * B ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (by omega))
  have hpow2 : (e2.length + 1) ^ d₂ ≤ (cO + 6) ^ d₂ * B ^ D := by
    calc _ ≤ ((cO + 6) * B) ^ d₂ := Nat.pow_le_pow_left hlen2 d₂
      _ = (cO + 6) ^ d₂ * B ^ d₂ := mul_pow _ B d₂
      _ ≤ (cO + 6) ^ d₂ * B ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (by omega))
  have hBD : B ≤ B ^ D := Nat.le_self_pow (by omega) B
  have hsum_bd : (m + T_N m) + ((EPrep (w, N_ub m)).length + 1) ^ d₁ +
      (e1.length + (e1.length + T nCap)) + (e2.length + 1) ^ d₂ ≤
      (3 ^ d₁ + (cO + 6) ^ d₂ + 12) * B ^ D := by
    calc _ ≤ 3 ^ d₁ * B ^ D + (cO + 6) ^ d₂ * B ^ D + 12 * B ^ D := by omega
      _ = (3 ^ d₁ + (cO + 6) ^ d₂ + 12) * B ^ D := by ring
  exact hsum_bd.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- Contradiction engine for explicit obstructions: if `clyObstructionDecider O.pairs N_ub` lies in
`Boolean.SizeAtTop S_A` where `m` diverges, `S_A (m n) ≤ Nat.sqrt n`, `n ≤ N_ub (m n)`, and framing
fits inside `m n` eventually, then `O` cannot obstruct size
`2 * n + n / (16 * Nat.log 2 (Nat.log 2 n))`. -/
private theorem not_clyObstructionLang_mem_SizeAtTop {s T m N_ub S_A : ℕ → ℕ}
    (hm_tendsto : Tendsto m atTop atTop)
    (O : ExplicitObstruction (fun n => 2 ^ s n) T
      (fun n => 2 * n + n / (16 * Nat.log 2 (Nat.log 2 n))))
    (hs : ∀ᶠ n in atTop, 1 ≤ s n ∧ 81920 * s n ≤ clyPolylogMaxOutputLength n)
    (hFrame : ∀ᶠ n in atTop,
      2 * (4 * n.size + 4 * (81920 * s n).size + 2 * clyFinalSeedLen n (81920 * s n) + 5 +
        81920 * s n) + 1 ≤ m n)
    (hN_ge : ∀ᶠ n in atTop, n ≤ N_ub (m n))
    (hS_A_le : ∀ᶠ n in atTop, S_A (m n) ≤ Nat.sqrt n) :
    ({w | clyObstructionDecider O.pairs N_ub w = true} : Language Bool) ∉
      Boolean.SizeAtTop S_A := by
  intro hSize
  have hev : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hs, O.length_le, O.obstructs, hFrame, hN_ge, hS_A_le,
      hm_tendsto.eventually hSize, eventually_sqrt_add_le_overhead,
      eventually_ge_atTop (2 ^ 128)] with
      n ⟨hs1, hℓ_ub⟩ hlenO hobs hfr hNge hSA hSize_n hsq_ov hn
    set ℓ := 81920 * s n
    have hcard : (obstructionFinset O.pairs n).card ≤ 2 ^ s n :=
      (card_obstructionFinset_le O.pairs n).trans hlenO
    let sizeH := 2 * n + 2 * clyModerateWidth n * ℓ + 1
    let sizeGap := 2 * n + n / (16 * Nat.log 2 (Nat.log 2 n)) - sizeH
    let H := (clyFinalHashB2 n ℓ hn (by omega) hℓ_ub).toAlmostUniversalHashB2
    have htot := cly_total_circuit_size_le hn hℓ_ub hsq_ov hSA
    have hgap_ge : S_A (m n) + 2 ≤ sizeGap := by omega
    have hsum_eq : sizeH + sizeGap = 2 * n + n / (16 * Nat.log 2 (Nat.log 2 n)) := by omega
    have hObs' : IsB2Obstruction (sizeH + sizeGap)
        (obstructionFinset O.pairs n) (obstructionTarget O.pairs n) := hsum_eq.symm ▸ hobs
    have hEps : (((obstructionFinset O.pairs n).card *
        ((obstructionFinset O.pairs n).card - 1) : ℕ) : ℝ) *
        (3 * Real.exp (-(ℓ : ℝ) / 20480)) < 1 := by
      have hmul_le : (obstructionFinset O.pairs n).card *
          ((obstructionFinset O.pairs n).card - 1) ≤ 2 ^ (2 * s n) :=
        (Nat.mul_le_mul hcard ((Nat.sub_le _ _).trans hcard)).trans_eq (by rw [← pow_add, two_mul])
      have hlt_pow : ((2 ^ (2 * s n) : ℕ) : ℝ) < ((2 ^ (3 * s n) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_lt_pow_right (by decide) (by omega : 2 * s n < 3 * s n)
      calc _ ≤ (((obstructionFinset O.pairs n).card *
              ((obstructionFinset O.pairs n).card - 1) : ℕ) : ℝ) *
              ((2 ^ (3 * s n) : ℕ) : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (three_mul_exp_neg_four_le hs1) (by positivity)
        _ ≤ ((2 ^ (2 * s n) : ℕ) : ℝ) * ((2 ^ (3 * s n) : ℕ) : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hmul_le) (by positivity)
        _ < ((2 ^ (3 * s n) : ℕ) : ℝ) * ((2 ^ (3 * s n) : ℕ) : ℝ)⁻¹ :=
            mul_lt_mul_of_pos_right hlt_pow (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    obtain ⟨v, _, hgt⟩ := exists_seed_hashedObstruction_hard H hObs' hEps
    let vBits : BitString (clyFinalSeedLen n ℓ) := v
    have hFrameV : 2 * ((clyHeader n ℓ (List.ofFn vBits)).length + ℓ) + 1 ≤ m n := by
      have h1 := length_clyHeader_le n ℓ (List.ofFn vBits)
      rw [List.length_ofFn] at h1
      omega
    set padW := List.replicate
      (m n - (2 * ((clyHeader n ℓ (List.ofFn vBits)).length + ℓ) + 1)) false
    have hwlen : 2 * ((clyHeader n ℓ (List.ofFn vBits)).length + ℓ) + 1 + padW.length = m n := by
      simp only [padW, List.length_replicate]
      exact Nat.add_sub_of_le hFrameV
    have hℓn : ℓ ≤ n := cly_outputLen_le_n hn hℓ_ub
    have hAgree : ∀ y : BitString ℓ,
        hashedObstructionTarget (obstructionFinset O.pairs n) (obstructionTarget O.pairs n) H v y =
          true ↔
        delimit (clyHeader n ℓ (List.ofFn vBits) ++ List.ofFn y) ++ padW ∈
          ({w | clyObstructionDecider O.pairs N_ub w = true} : Language Bool) := by
      intro y
      have hdec_iff :
          (delimit (clyHeader n ℓ (List.ofFn vBits) ++ List.ofFn y) ++ padW ∈
            ({w | clyObstructionDecider O.pairs N_ub w = true} : Language Bool)) ↔
          ∃ p ∈ O.pairs n, p.2 = true ∧
            clyFinalHashEval n ℓ (List.ofFn vBits) p.1 = List.ofFn y := by
        have hlen_w : (delimit (clyHeader n ℓ (List.ofFn vBits) ++ List.ofFn y) ++ padW).length =
            m n := by
          simpa only [List.length_append, length_delimit, List.length_ofFn] using hwlen
        dsimp only [Set.mem_ofPred_eq, clyObstructionDecider]
        rw [clyDecodeTuple_delimit, hlen_w]
        dsimp only
        rw [decide_eq_true hNge, decide_eq_true (hℓn.trans hNge)]
        simp [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      refine (hashedObstructionTarget_eq_true_iff.trans ?_).trans hdec_iff.symm
      rw [← exists_pair_iff_mem_obstructionFinset (O.input_length n) (O.inputs_nodup n)]
      refine exists_congr fun p => and_congr_right fun hp => and_congr_right fun _ => ?_
      have heval := ofList_clyFinalHashEval_eq_eval hn (by omega : 1 ≤ ℓ) hℓ_ub vBits
        (ofList n p.1)
      rw [ofFn_ofList (O.input_length n p hp)] at heval
      change ((H.circuit v).eval fullInterpretation (ofList n p.1) = y) ↔
        clyFinalHashEval n ℓ (List.ofFn vBits) p.1 = List.ofFn y
      rw [heval]
      exact ⟨fun h => congrArg List.ofFn h, fun h => List.ofFn_injective h⟩
    have hUpper := complexity_slice_hardwire_delimit_le
      ({w | clyObstructionDecider O.pairs N_ub w = true} : Language Bool)
      (clyHeader n ℓ (List.ofFn vBits)) padW hAgree
    rw [hwlen] at hUpper
    exact hgt.not_ge ((hUpper.trans (Nat.add_le_add_right hSize_n 2)).trans hgap_ge)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact hN N le_rfl

/-- **CLY22 Theorem 4.5 (asymptotic explicit obstruction magnification, literal `1/5` exponent):**
let `c ≥ 1`, let `T : ℕ → ℕ` be monotone, let `s : ℕ → ℕ` eventually satisfy
`1 ≤ s n` and `81920 * s n ≤ clyPolylogMaxOutputLength n`, and suppose there exists an
`ExplicitObstruction` of size `2 ^ s n` computable from unary `1 ^ n` in deterministic time
`O(T n)` against `B₂` circuits of size `2 * n + n / (16 * Nat.log 2 (Nat.log 2 n))`.
Then there exist constants `K, D` such that
`¬ (DTIME encBits (fun m => (T (2 ^ (2 * c * (Nat.nthRoot 5 m + 1))) +`
`2 ^ (K * (Nat.nthRoot 5 m + 1)) + 1) ^ D) ⊆`
`Boolean.SizeAtTop (fun m => 2 ^ (c * Nat.nthRoot 5 m)))`. -/
theorem asymptotic_explicitObstruction_magnification_theorem45 {c : ℕ} (hc : 1 ≤ c)
    {s T : ℕ → ℕ} (hT_mono : Monotone T)
    (hs : ∀ᶠ n in atTop, 1 ≤ s n ∧ 81920 * s n ≤ clyPolylogMaxOutputLength n)
    (O : ExplicitObstruction (fun n => 2 ^ s n) T
      (fun n => 2 * n + n / (16 * Nat.log 2 (Nat.log 2 n)))) :
    ∃ K D : ℕ, ¬ (DTIME encBits
        (fun m => (T (2 ^ (2 * c * (Nat.nthRoot 5 m + 1))) +
          2 ^ (K * (Nat.nthRoot 5 m + 1)) + 1) ^ D) ⊆
      Boolean.SizeAtTop (fun m => 2 ^ (c * Nat.nthRoot 5 m))) := by
  let N_ub : ℕ → ℕ := fun m => 2 ^ (2 * c * (Nat.nthRoot 5 m + 1))
  obtain ⟨K₀, hN_comp⟩ := exists_computableInO_two_pow_nthRoot_five (2 * c)
  obtain ⟨D, hDTIME⟩ := clyObstructionLang_mem_DTIME (N_ub := N_ub)
    (T_N := fun m => 2 ^ (K₀ * (Nat.nthRoot 5 m + 1))) hT_mono O.computable hN_comp
  refine ⟨K₀ + 2 * c + 7, D, fun hSub => ?_⟩
  have hDTIME' : {w | clyObstructionDecider O.pairs N_ub w = true} ∈
      DTIME encBits fun m =>
        (T (N_ub m) + 2 ^ ((K₀ + 2 * c + 7) * (Nat.nthRoot 5 m + 1)) + 1) ^ D := by
    refine DTIME_mono (fun m => Nat.pow_le_pow_left ?_ D) hDTIME
    set r := Nat.nthRoot 5 m + 1
    have hr1 : 1 ≤ r := Nat.succ_pos _
    have hm_le : m ≤ 2 ^ (5 * r) := le_two_pow_five_mul_nthRoot_succ m
    have h1 : 2 ^ (5 * r) ≤ 2 ^ ((K₀ + 2 * c + 5) * r) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    have h2 : 2 ^ (K₀ * r) ≤ 2 ^ ((K₀ + 2 * c + 5) * r) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    have h3 : N_ub m ≤ 2 ^ ((K₀ + 2 * c + 5) * r) := by
      change 2 ^ (2 * c * r) ≤ 2 ^ ((K₀ + 2 * c + 5) * r)
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    have h4 : 4 * 2 ^ ((K₀ + 2 * c + 5) * r) ≤ 2 ^ ((K₀ + 2 * c + 7) * r) := by
      calc 4 * 2 ^ ((K₀ + 2 * c + 5) * r) = 2 ^ ((K₀ + 2 * c + 5) * r + 2) := by
            rw [pow_add]
            ring
        _ ≤ 2 ^ ((K₀ + 2 * c + 7) * r) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    omega
  have hℓ : ∀ᶠ n in atTop, 1 ≤ 81920 * s n ∧ 81920 * s n ≤ clyPolylogMaxOutputLength n :=
    hs.mono fun _ ⟨h1, h2⟩ => ⟨by omega, h2⟩
  exact not_clyObstructionLang_mem_SizeAtTop (tendsto_clyPaddedLen hc) O hs
    (eventually_clyFrameLen_le_clyPaddedLen hc hℓ)
    (Eventually.of_forall fun n => (lt_two_pow_of_clyPaddedLen_eq hc rfl).le)
    ((eventually_ge_atTop 1).mono fun _ hn => two_pow_mul_nthRoot_clyPaddedLen_le hn)
    (hSub hDTIME')

/-- **Polynomial-time explicit obstruction magnification**
(`DTIME[2^(K*m^(1/5))] ⊈ SizeAtTop[2^(c*m^(1/5))]` and, for every degree `d`, a single language
`A ∈ P` outside `SizeAtTop[C * (m + 1)^d]` for all `C`):
for an explicit obstruction computable in polynomial time
`(n + 1) ^ k` against `2 * n + n / (16 * Nat.log 2 (Nat.log 2 n))`-size `B₂` circuits. -/
theorem asymptotic_polyTime_explicitObstruction_magnification {s : ℕ → ℕ} {k : ℕ}
    (hs : ∀ᶠ n in atTop, 1 ≤ s n ∧ 81920 * s n ≤ clyPolylogMaxOutputLength n)
    (O : ExplicitObstruction (fun n => 2 ^ s n) (fun n => (n + 1) ^ k)
      (fun n => 2 * n + n / (16 * Nat.log 2 (Nat.log 2 n)))) :
    (∀ c ≥ 1, ∃ K : ℕ, ¬ (DTIME encBits (fun m => 2 ^ (K * (Nat.nthRoot 5 m + 1))) ⊆
        Boolean.SizeAtTop (fun m => 2 ^ (c * Nat.nthRoot 5 m)))) ∧
    (∀ d : ℕ, ∃ A : Language Bool, (A : Set (List Bool)) ∈ P encBits ∧
        ∀ C : ℕ, A ∉ Boolean.SizeAtTop (fun m => C * (m + 1) ^ d)) := by
  have hT_mono : Monotone (fun n => (n + 1) ^ k) := fun _ _ h =>
    Nat.pow_le_pow_left (Nat.add_le_add_right h 1) k
  constructor
  · intro c hc
    obtain ⟨K, D, hnot⟩ := asymptotic_explicitObstruction_magnification_theorem45 hc hT_mono hs O
    set M := max (2 * c * k + k) K
    set K' := (M + 2) * D
    refine ⟨K', fun hSub => hnot (Set.Subset.trans ?_ hSub)⟩
    refine DTIME_mono fun m => ?_
    set r := Nat.nthRoot 5 m + 1
    have hr1 : 1 ≤ r := Nat.succ_pos _
    have h1 : (2 ^ (2 * c * r) + 1) ^ k ≤ 2 ^ (M * r) := by
      have hbase : 2 ^ (2 * c * r) + 1 ≤ 2 ^ (2 * c * r + 1) := by
        have := Nat.one_le_two_pow (n := 2 * c * r)
        rw [pow_succ']
        omega
      calc (2 ^ (2 * c * r) + 1) ^ k ≤ (2 ^ (2 * c * r + 1)) ^ k := Nat.pow_le_pow_left hbase k
        _ = 2 ^ ((2 * c * r + 1) * k) := (pow_mul 2 _ k).symm
        _ ≤ 2 ^ (M * r) := Nat.pow_le_pow_right (by decide) (by
            have hM : 2 * c * k + k ≤ M := le_max_left _ _
            nlinarith)
    have h2 : 2 ^ (K * r) ≤ 2 ^ (M * r) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right r (le_max_right _ _))
    have h3 : 1 ≤ 2 ^ (M * r) := Nat.one_le_two_pow
    have hsum : (2 ^ (2 * c * r) + 1) ^ k + 2 ^ (K * r) + 1 ≤ 2 ^ ((M + 2) * r) := by
      calc _ ≤ 4 * 2 ^ (M * r) := by omega
        _ = 2 ^ (M * r + 2) := by
            rw [pow_add]
            ring
        _ ≤ 2 ^ ((M + 2) * r) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    calc _ ≤ (2 ^ ((M + 2) * r)) ^ D := Nat.pow_le_pow_left hsum D
      _ = 2 ^ (K' * r) := by
          rw [← pow_mul]
          congr 1
          dsimp only [K']
          ring
  · intro d
    let r := 2 * d + 1
    let N_ub : ℕ → ℕ := fun m => (m + 1) ^ r
    have hN_poly : ComputableInPolyTime (fun w : List Bool => N_ub w.length) encBits encUnary := by
      polytime [N_ub]
    obtain ⟨dN, _, hdN⟩ := hN_poly.exists_degree
    obtain ⟨D, hDTIME⟩ := clyObstructionLang_mem_DTIME (N_ub := N_ub)
      (T_N := fun m => (m + 1) ^ dN) hT_mono O.computable hdN.inO
    obtain ⟨e, he⟩ := (show PolynomiallyBounded
      (fun m => (m + (m + 1) ^ dN + N_ub m + (N_ub m + 1) ^ k + 1) ^ D) by fun_prop)
    have hP : {w | clyObstructionDecider O.pairs N_ub w = true} ∈ P encBits :=
      mem_P_iff_exists_mem_DTIME.mpr ⟨e, DTIME_mono_of_eventually_le he hDTIME⟩
    refine ⟨_, hP, fun C => ?_⟩
    have hℓ : ∀ᶠ n in atTop, 1 ≤ 81920 * s n ∧ 81920 * s n ≤ clyPolylogMaxOutputLength n :=
      hs.mono fun _ ⟨h1, h2⟩ => ⟨by omega, h2⟩
    exact not_clyObstructionLang_mem_SizeAtTop (tendsto_nthRoot (by omega)) O hs
      (eventually_clyFrameLen_le_nthRoot (r := r) (by omega) hℓ)
      (Eventually.of_forall fun n => ((Nat.nthRoot_lt_iff (by omega)).mp (Nat.lt_succ_self _)).le)
      (eventually_mul_nthRoot_pow_le_sqrt C d)

/-- **Quasipolynomial explicit obstruction magnification (`EXP ⊈ P/poly`):**
if there exists an `ExplicitObstruction` of size `2 ^ s n` computable in deterministic time
`O(T n)` with `∃ k, ∀ᶠ n, T n ≤ 2 ^ (Nat.log 2 n ^ k)` against
`2 * n + n / (16 * Nat.log 2 (Nat.log 2 n))`-size `B₂` circuits, then
`¬ (EXP encBits ⊆ Boolean.PPolyOn encBits)`. -/
theorem asymptotic_quasipoly_explicitObstruction_not_EXP_subset_PPoly {s T : ℕ → ℕ}
    (hT : ∃ k, ∀ᶠ n in atTop, T n ≤ 2 ^ (Nat.log 2 n ^ k))
    (hs : ∀ᶠ n in atTop, 1 ≤ s n ∧ 81920 * s n ≤ clyPolylogMaxOutputLength n)
    (O : ExplicitObstruction (fun n => 2 ^ s n) T
      (fun n => 2 * n + n / (16 * Nat.log 2 (Nat.log 2 n)))) :
    ¬ (EXP encBits ⊆ Boolean.PPolyOn encBits) := by
  intro hSub
  obtain ⟨k, hk⟩ := hT
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hk
  let C₀ : ℕ := (Finset.range M₀).sup T
  let T' : ℕ → ℕ := fun n => 2 ^ (Nat.log 2 n ^ k) + C₀
  have hT'_mono : Monotone T' := fun a b hab =>
    Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (Nat.log_mono_right hab) k)) C₀
  have hT_le_T' : ∀ n, T n ≤ T' n := fun n => by
    by_cases hn : M₀ ≤ n
    · exact (hM₀ n hn).trans (Nat.le_add_right _ _)
    · exact (Finset.le_sup (f := T) (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))).trans
        (Nat.le_add_left _ _)
  let N_ub : ℕ → ℕ := fun m => 2 ^ m
  have hN_comp : ComputableInOWithOutput (fun w : List Bool => 2 ^ w.length) encBits encUnary
      (fun w => w.length + (w.length + 1) * 2 ^ w.length)
      (fun w => w.length + 2 ^ w.length) :=
    ComputableInOWithOutput.unary_two_pow.comp ComputableInOWithOutput.lengthUnary
  obtain ⟨D, hDTIME⟩ := clyObstructionLang_mem_DTIME (N_ub := N_ub)
    (T_N := fun m => m + (m + 1) * 2 ^ m) hT'_mono (O.computable.mono_le hT_le_T' hT_le_T') hN_comp
  have hEXP : {w | clyObstructionDecider O.pairs N_ub w = true} ∈ EXP encBits := by
    refine DTIME_two_pow_subset_EXP (h := fun m => (m ^ k + 2 * m + 4) * D) (by fun_prop) ?_
    refine DTIME_mono_of_eventually_le ?_ hDTIME
    filter_upwards [eventually_ge_atTop (max C₀ 2)] with m hm
    have hC₀ : C₀ ≤ 2 ^ (m ^ k + 2 * m + 1) :=
      ((le_max_left _ _).trans hm).trans
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    have hT'_eq : T' (2 ^ m) = 2 ^ (m ^ k) + C₀ := by
      simp only [T', Nat.log_pow (by decide : 1 < 2)]
    have h1 : m ≤ 2 ^ (m ^ k + 2 * m + 1) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : (m + 1) * 2 ^ m ≤ 2 ^ (m ^ k + 2 * m + 1) := by
      have hm1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
      calc (m + 1) * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hm1
        _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
        _ ≤ 2 ^ (m ^ k + 2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ m ≤ 2 ^ (m ^ k + 2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ (m ^ k) ≤ 2 ^ (m ^ k + 2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : 1 ≤ 2 ^ (m ^ k + 2 * m + 1) := Nat.one_le_two_pow
    have hsum : m + (m + (m + 1) * 2 ^ m) + 2 ^ m + T' (2 ^ m) + 1 ≤
        2 ^ (m ^ k + 2 * m + 4) := by
      rw [hT'_eq]
      have hexp : m ^ k + 2 * m + 4 = (m ^ k + 2 * m + 1) + 3 := by ring
      calc _ ≤ 8 * 2 ^ (m ^ k + 2 * m + 1) := by omega
        _ = 2 ^ (m ^ k + 2 * m + 4) := by
            rw [hexp, pow_add]
            ring
    calc _ ≤ (2 ^ (m ^ k + 2 * m + 4)) ^ D := Nat.pow_le_pow_left hsum D
      _ = 2 ^ ((m ^ k + 2 * m + 4) * D) := (pow_mul 2 _ D).symm
  obtain ⟨d, hSize⟩ := Boolean.mem_PPoly_iff_exists_mem_SIZE.mp
    (Boolean.mem_PPolyOn_encBits_iff.mp (hSub hEXP))
  let r := 2 * d + 1
  have hℓ : ∀ᶠ n in atTop, 1 ≤ 81920 * s n ∧ 81920 * s n ≤ clyPolylogMaxOutputLength n :=
    hs.mono fun _ ⟨h1, h2⟩ => ⟨by omega, h2⟩
  exact not_clyObstructionLang_mem_SizeAtTop (tendsto_nthRoot (by omega)) O hs
    (eventually_clyFrameLen_le_nthRoot (r := r) (by omega) hℓ)
    ((QuasipolynomiallyBounded.of_polynomiallyBounded
      (by fun_prop : PolynomiallyBounded id)).eventually_le_two_pow_nthRoot (by omega))
    (eventually_mul_nthRoot_pow_le_sqrt d d) (Eventually.of_forall hSize)

end ExplicitObstructionMagnification

end Cslib.MCSP.SharpMagnification
