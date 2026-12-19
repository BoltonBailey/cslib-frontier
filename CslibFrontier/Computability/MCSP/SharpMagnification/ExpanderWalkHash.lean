/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.SharpMagnification.HighGirthDetector
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
public import CslibFrontier.Foundations.Combinatorics.Expander.Walk
import CslibFrontier.Foundations.Combinatorics.Expander.Hitting
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Probability.SmallBias.Powering
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Expander-walk linear hash and steps after CLY22

Fixed-`n` steps after Chen, Li, and Yang, CCC 2022, ECCC TR22-086 (Constructions 4–5 and
Theorems 1.1, 3.9, 4.1, and 4.5). These are not those theorems: the seed type is an arbitrary
finite nonempty type, and the asymptotic magnification statements stay open (#14011).

1. **Expander-walk linear hash (`exists_expanderWalkHashB2_seed_le`, after CLY22 Lemma 3.5):**
   A step after CLY22 (not that theorem). The seed type is an arbitrary finite nonempty type,
   the family is not proved explicit, and the output length is fixed (#14011).
   Combining an AGHP `1/10`-biased powering space
   (`Cslib.BitString.exists_isSmallBias_uniformOfFintype_map`) with a walk on the lazy `16`-regular
   shear-translation expander `(Cslib.RotationMap.shearTranslation (2 ^ w)).lazy` yields an
   `AlmostUniversalHashB2 n ℓ (n * ℓ + 1) ((1 - 1 / 20480) ^ ℓ)` family.
2. **Composed hash (`exists_sharpAlmostUniversalHashB2`,
   `exists_sharpAlmostUniversalHashB2_logSq`), after CLY22 Theorem 3.9:**
   A step after CLY22 (not that theorem). The seed type is an arbitrary finite nonempty type,
   the family is not proved explicit, and each statement is for a fixed `n` (#14011).
   Composing `exists_moderateHashB2` with `exists_expanderWalkHashB2_seed_le`
   via `AlmostUniversalHashB2.comp` yields, for all `n ≥ 2 ^ 128` and
   `1 ≤ ℓ ≤ clyLogSqOutputLength n` (`L = Nat.log 2 n`, `LL = Nat.log 2 L`), an
   `AlmostUniversalHashB2 n ℓ` family of `B₂` circuit size
   `2 * n + 2 * (n / L ^ 2) * ℓ + 1` and collision probability at most
   `3 * Real.exp (-ℓ / 20480)`. At `ℓ = clyLogSqOutputLength n` the size is at most
   `2 * n + n / (32 * LL) + 1`. The base collision factor is strictly less than `1` for every
   `n ≥ 2 ^ 4157` (`clyCollisionFactor_lt_one`).
3. **Magnification steps (`exists_hard_hashedImage_of_hard_probabilisticB2_sharp`,
   `exists_hard_hashedObstruction_of_isB2Obstruction_sharp`,
   `gapMCSP_sharp_magnification_of_subquadratic`):**
   A step after CLY22 (not that theorem). Fixed-`n` and fixed-`m` instantiations of the
   contrapositive bridges in `SharpMagnification.lean`. The seed type is an arbitrary finite
   nonempty type, the hash is not proved explicit, and the asymptotic magnification statements
   stay open (#14011). `gapMCSP_sharp_error_lt_one_of_subquadratic` shows the one-sided error is
   strictly below `1` for `m ≥ 2 ^ 17` and
   `s₂ m ≤ m ^ 2 / (2 ^ 24 * (Nat.log 2 m) ^ 2)`.

## References

* L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086).
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.RotationMap Cslib.Probability
open Cslib.MCSP.Restrictions Finset
open scoped NNReal

section CollisionFactor

open Real

-- `2 ^ 4157` is past the default `exponentiation.threshold` of 256.
-- The option ends with this section.
set_option exponentiation.threshold 4160

/-!
`3 * exp(-ℓ / 20480) < 1` when `ℓ ≥ 22500`, because `20480 * log 3 < 22500`.
The comparison is Mathlib's decimal bound `log_three_lt_d9`.
-/

/-- Output length `ℓ = L ^ 2 / (64 * LL)` of the CLY22 log-squared `B₂` hash, where
`L = Nat.log 2 n` and `LL = Nat.log 2 L`. For `n < 4`, `LL = 0` and the quotient is `0`. -/
abbrev clyLogSqOutputLength (n : ℕ) : ℕ :=
  (Nat.log 2 n) ^ 2 / (64 * Nat.log 2 (Nat.log 2 n))

private theorem three_mul_exp_neg_lt_one_of_ge {ℓ : ℕ} (hℓ : 22500 ≤ ℓ) :
    3 * exp (-(ℓ : ℝ) / 20480) < 1 := by
  have hlog : log 3 < (ℓ : ℝ) / 20480 :=
    (log_three_lt_d9.trans (by norm_num : (1.0986122888 : ℝ) < (22500 : ℝ) / 20480)).trans_le
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hℓ) (by norm_num))
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  exact (log_lt_iff_lt_exp (by norm_num)).mp hlog

private theorem le_22500_of_log_band {L a M : ℕ} (ha : 0 < a) (hpowLo : 2 ^ a ≤ L)
    (hpowHi : L < 2 ^ (a + 1)) (hM : M ≤ L) (hMsq : 22500 * (64 * a) ≤ M ^ 2) :
    22500 ≤ L ^ 2 / (64 * Nat.log 2 L) := by
  rw [Nat.log_eq_of_pow_le_of_lt_pow hpowLo hpowHi]
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (hMsq.trans (Nat.pow_le_pow_left hM 2))

private theorem mul_1440000_le_pow (k : ℕ) (hk : 13 ≤ k) : 1440000 * k ≤ 2 ^ (2 * k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [Nat.mul_succ, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    have h26 : 2 ^ 26 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 1440000 ≤ 3 * 2 ^ 26 := by decide
    omega

private theorem le_22500_sq_div_log {L : ℕ} (hlo : 4157 ≤ L) :
    22500 ≤ L ^ 2 / (64 * Nat.log 2 L) := by
  by_cases h8192 : L < 8192
  · exact le_22500_of_log_band (a := 12) (M := 4157) (by decide)
      (by nat_log) (by nat_log) hlo (by decide)
  · let k := Nat.log 2 L
    have hk : 13 ≤ k := by nat_log
    have hpow : 2 ^ k ≤ L := by nat_log
    have hsq : 2 ^ (2 * k) ≤ L ^ 2 := by
      calc
        2 ^ (2 * k) = 2 ^ (k * 2) := by ring
        _ = (2 ^ k) ^ 2 := Nat.pow_mul 2 k 2
        _ ≤ L ^ 2 := Nat.pow_le_pow_left hpow 2
    have hden : 22500 * (64 * k) ≤ L ^ 2 := by
      calc
        22500 * (64 * k) = 1440000 * k := by ring
        _ ≤ 2 ^ (2 * k) := mul_1440000_le_pow k hk
        _ ≤ L ^ 2 := hsq
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hden

private theorem log_band_of_nonvacuous {n : ℕ} (hn : 2 ^ 4157 ≤ n) :
    4157 ≤ Nat.log 2 n := by nat_log

/-- For every `n ≥ 2 ^ 4157` the base collision bound `3 * exp(-ℓ / 20480)` is strictly
less than `1`, where `ℓ = clyLogSqOutputLength n`. -/
theorem clyCollisionFactor_lt_one {n : ℕ} (hn : 2 ^ 4157 ≤ n) :
    3 * exp (-(clyLogSqOutputLength n : ℝ) / 20480) < 1 :=
  three_mul_exp_neg_lt_one_of_ge (le_22500_sq_div_log (log_band_of_nonvacuous hn))

end CollisionFactor

section ExpanderWalkHash

/-- On a finite nonempty space `V`, the uniform expectation of the Walsh character `chi ℝ S (f v)`
equals `2 * dens {v | parityOn S (f v) = false} - 1`. -/
theorem expect_chi_eq_two_mul_dens_sub_one {V : Type*} [Fintype V] [Nonempty V] {n : ℕ}
    (S : Finset (Fin n)) (f : V → BitString n) :
    Finset.univ.expect (fun v : V => chi ℝ S (f v)) =
      2 * (Finset.dens (Finset.univ.filter fun v : V => parityOn S (f v) = false) : ℝ) - 1 := by
  classical
  let B := Finset.univ.filter fun v : V => parityOn S (f v) = false
  have hchi : ∀ v : V, chi ℝ S (f v) = 2 * (if v ∈ B then (1 : ℝ) else 0) - 1 := fun v => by
    rw [chi_eq_signVal_parityOn]
    cases hpar : parityOn S (f v) <;> simp [B, hpar]
    norm_num
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [hchi]
  rw [Finset.expect, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, NNRat.smul_def,
    NNRat.cast_inv, NNRat.cast_natCast]
  simp only [div_eq_inv_mul]
  rw [mul_sub, inv_mul_cancel₀ hcard_pos.ne']
  ring

/-- A multi-output parity circuit whose `j`-th output is the inner product with `mask (v j)`
collides on `x, y : BitString n` iff every `mask (v j)` has even parity on the XOR support of
`x + y`. -/
theorem multiParity_coll_iff {V : Type*} {n ℓ : ℕ} (v : Fin ℓ → V) (mask : V → BitString n)
    (c : Circuit (fullSignature 2 Bool) n ℓ)
    (hc : c.Computes fullInterpretation
      (fun x j => parityOn (Finset.univ.filter fun i => mask (v j) i = true) x))
    (x y : BitString n) :
    (c.eval fullInterpretation x = c.eval fullInterpretation y) ↔
      ∀ j : Fin ℓ,
        parityOn (Finset.univ.filter fun k => (x + y) k = true) (mask (v j)) = false := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun k => (x + y) k = true
  rw [hc x, hc y, funext_iff]
  dsimp only
  refine forall_congr' fun j => ?_
  have hswap : parityOn S (mask (v j)) =
      parityOn (Finset.univ.filter fun i => mask (v j) i = true) (x + y) := by
    rw [← dotProduct_eq_parityOn, dotProduct_comm, dotProduct_eq_parityOn]
  rw [hswap, parityOn_add]
  cases parityOn (Finset.univ.filter fun i => mask (v j) i = true) x <;>
    cases parityOn (Finset.univ.filter fun i => mask (v j) i = true) y <;> simp

open Classical in
private theorem dens_mask_parityOn_le_of_smallBias {n w : ℕ}
    (g : BitString (2 * w) → BitString n)
    (hg : IsSmallBias ((n - 1 : ℕ) / 2 ^ w : ℝ) ((PMF.uniformOfFintype _).map g))
    (hw : 10 * n ≤ 2 ^ w) (e : ZMod (2 ^ w) × ZMod (2 ^ w) ≃ BitString (2 * w))
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    (Finset.dens (Finset.univ.filter fun v : ZMod (2 ^ w) × ZMod (2 ^ w) =>
      parityOn S (g (e v)) = false) : ℝ) ≤ 3 / 5 := by
  have hbias := (abs_le.mp (hg S hS)).2
  rw [bias_uniformOfFintype_map, Fintype.expect_equiv e.symm
    (fun s => chi ℝ S (g s)) (fun v => chi ℝ S (g (e v))) (fun s => by simp),
    expect_chi_eq_two_mul_dens_sub_one] at hbias
  have h10 : ((n - 1 : ℕ) / 2 ^ w : ℝ) ≤ 1 / 10 := by
    have hpow : (0 : ℝ) < 2 ^ w := by positivity
    rw [div_le_iff₀ hpow]
    have hle : ((n - 1 : ℕ) : ℝ) * 10 ≤ (2 ^ w : ℝ) := by
      have : (n - 1) * 10 ≤ 2 ^ w := by omega
      exact_mod_cast this
    linarith
  linarith

open Classical in
private theorem expanderWalk_coll_iff {n w ℓ : ℕ} [NeZero (2 ^ w)] (hℓ : 1 ≤ ℓ)
    (g : BitString (2 * w) → BitString n)
    (e : ZMod (2 ^ w) × ZMod (2 ^ w) ≃ BitString (2 * w))
    (circOfSeed : (ZMod (2 ^ w) × ZMod (2 ^ w)) ×
        (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool))) → Circuit (fullSignature 2 Bool) n ℓ)
    (hcirc : ∀ p, (circOfSeed p).Computes fullInterpretation
      (fun x j => parityOn (Finset.univ.filter fun i =>
        g (e ((shearTranslation (2 ^ w)).lazy.walkAt p j.val)) i = true) x))
    {x y : BitString n} (p : (ZMod (2 ^ w) × ZMod (2 ^ w)) ×
        (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool)))) :
    ((circOfSeed p).eval fullInterpretation x = (circOfSeed p).eval fullInterpretation y) ↔
    (∀ i ≤ ℓ - 1, (shearTranslation (2 ^ w)).lazy.walkAt p i ∈
      Finset.univ.filter fun v =>
        parityOn (Finset.univ.filter fun k => (x + y) k = true) (g (e v)) = false) := by
  rw [multiParity_coll_iff (fun j : Fin ℓ => (shearTranslation (2 ^ w)).lazy.walkAt p j.val)
    (fun v => g (e v)) (circOfSeed p) (hcirc p) x y]
  constructor
  · intro h i hi
    exact mem_filter.mpr ⟨mem_univ _, h ⟨i, by omega⟩⟩
  · intro h j
    exact (mem_filter.mp (h j.val (by omega))).2

/-- On the lazy shear-translation expander on `ZMod (2 ^ w) × ZMod (2 ^ w)`, an `ℓ`-vertex random
walk remains inside any subset `B` of density at most `3 / 5` with probability at most
`(1 - 1 / 20480) ^ ℓ`. -/
theorem lazyShear_walk_mem_le_pow {w ℓ : ℕ} [NeZero (2 ^ w)] (hℓ : 1 ≤ ℓ)
    (B : Finset (ZMod (2 ^ w) × ZMod (2 ^ w))) (hB : (Finset.dens B : ℝ) ≤ 3 / 5) :
    (Finset.dens (Finset.univ.filter fun p : (ZMod (2 ^ w) × ZMod (2 ^ w)) ×
        (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool))) =>
        ∀ i ≤ ℓ - 1, (shearTranslation (2 ^ w)).lazy.walkAt p i ∈ B) : ℝ) ≤
      (1 - (1 : ℝ) / 20480) ^ ℓ := by
  let G := (shearTranslation (2 ^ w)).lazy
  have hwalk := G.dens_filter_forall_walkAt_mem_le_pow (B := fun _ => B) (μ := 3 / 5)
    (fun _ => hB) (by norm_num) (ℓ - 1)
  have hspec := spectralExpansion_lazy_shearTranslation_le (2 ^ w)
  have hstep : (3 : ℝ) / 5 + G.spectralExpansion * (1 - 3 / 5) ≤ 1 - 1 / 20480 := by linarith
  have hpow_le : ((3 : ℝ) / 5 + G.spectralExpansion * (1 - 3 / 5)) ^ ((ℓ - 1) + 1) ≤
      (1 - (1 : ℝ) / 20480) ^ ℓ := by
    rw [show (ℓ - 1) + 1 = ℓ by omega]
    exact pow_le_pow_left₀ (by have := G.spectralExpansion_nonneg; positivity) hstep ℓ
  exact hwalk.trans hpow_le

open Classical in
private theorem expanderWalk_coll_div_le {n w ℓ : ℕ} [NeZero (2 ^ w)] (hℓ : 1 ≤ ℓ)
    (hw : 10 * n ≤ 2 ^ w) (g : BitString (2 * w) → BitString n)
    (hg : IsSmallBias ((n - 1 : ℕ) / 2 ^ w : ℝ) ((PMF.uniformOfFintype _).map g))
    (e : ZMod (2 ^ w) × ZMod (2 ^ w) ≃ BitString (2 * w))
    (rows : (ZMod (2 ^ w) × ZMod (2 ^ w)) ×
        (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool))) → Fin ℓ → Finset (Fin n))
    (hrows : rows = fun p j => Finset.univ.filter fun i =>
      g (e ((shearTranslation (2 ^ w)).lazy.walkAt p j.val)) i = true)
    (circOfSeed : (ZMod (2 ^ w) × ZMod (2 ^ w)) ×
        (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool))) → Circuit (fullSignature 2 Bool) n ℓ)
    (hcirc : ∀ p, (circOfSeed p).Computes fullInterpretation (fun x j => parityOn (rows p j) x))
    {x y : BitString n} (hxy : x ≠ y) :
    ((Finset.univ.filter fun p =>
        (circOfSeed p).eval fullInterpretation x =
          (circOfSeed p).eval fullInterpretation y).card : ℝ) /
      (Fintype.card ((ZMod (2 ^ w) × ZMod (2 ^ w)) ×
        (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool)))) : ℝ) ≤
      (1 - (1 : ℝ) / 20480) ^ ℓ := by
  subst hrows
  let G := (shearTranslation (2 ^ w)).lazy
  let B : Finset (ZMod (2 ^ w) × ZMod (2 ^ w)) :=
    Finset.univ.filter fun v =>
      parityOn (Finset.univ.filter fun i => (x + y) i = true) (g (e v)) = false
  have hB : (Finset.dens B : ℝ) ≤ 3 / 5 :=
    dens_mask_parityOn_le_of_smallBias g hg hw e (xorSupport_nonempty hxy)
  have hfilt : (Finset.univ.filter fun p =>
        (circOfSeed p).eval fullInterpretation x =
          (circOfSeed p).eval fullInterpretation y) =
      Finset.univ.filter fun p => ∀ i ≤ ℓ - 1, G.walkAt p i ∈ B := by
    ext p
    simp only [mem_filter, mem_univ, true_and]
    exact expanderWalk_coll_iff hℓ g e circOfSeed hcirc p
  rw [show ((Finset.univ.filter fun p => _).card : ℝ) / _ =
      (Finset.dens (Finset.univ.filter fun p => ∀ i ≤ ℓ - 1, G.walkAt p i ∈ B) : ℝ) by
    rw [hfilt, Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]]
  exact lazyShear_walk_mem_le_pow hℓ B hB

/-- A step after CLY22 (not that theorem). At fixed `n` the expander walk uses
`O(log n + ℓ)` seed bits. Explicit uniform evaluation remains open (#14011).
The seed cardinality is at most `2 ^ (4 * (Nat.log 2 (10 * n) + 1) + 4 * ℓ)`. -/
theorem exists_expanderWalkHashB2_seed_le (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ H : AlmostUniversalHashB2 n ℓ (n * ℓ + 1)
        ⟨(1 - (1 : ℝ) / 20480) ^ ℓ, pow_nonneg (by norm_num) ℓ⟩,
      @Fintype.card H.seed H.fintype ≤ 2 ^ (4 * (Nat.log 2 (10 * n) + 1) + 4 * ℓ) := by
  classical
  let w : ℕ := Nat.log 2 (10 * n) + 1
  have hw_ne : w ≠ 0 := Nat.succ_ne_zero _
  have hw_lt : 10 * n < 2 ^ w := Nat.lt_pow_succ_log_self (by omega) (10 * n)
  have _inst : NeZero (2 ^ w) := ⟨pow_ne_zero w (by decide)⟩
  obtain ⟨g, hg⟩ := exists_isSmallBias_uniformOfFintype_map n hw_ne
  let e : ZMod (2 ^ w) × ZMod (2 ^ w) ≃ BitString (2 * w) :=
    Fintype.equivOfCardEq (by
      simp [Fintype.card_prod, ZMod.card, Fintype.card_bool, two_mul, pow_add])
  let G := (shearTranslation (2 ^ w)).lazy
  let Seed := (ZMod (2 ^ w) × ZMod (2 ^ w)) × (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool)))
  let rows : Seed → Fin ℓ → Finset (Fin n) := fun p j =>
    Finset.univ.filter fun i => g (e (G.walkAt p j.val)) i = true
  let circOfSeed : Seed → Circuit (fullSignature 2 Bool) n ℓ := fun p =>
    Classical.choose (exists_b2Circuit_multiParity_le_mul_add_one (rows p))
  have hcirc_spec : ∀ p,
      (circOfSeed p).Computes fullInterpretation (fun x j => parityOn (rows p j) x) ∧
        (circOfSeed p).size ≤ n * ℓ + 1 :=
    fun p => Classical.choose_spec (exists_b2Circuit_multiParity_le_mul_add_one (rows p))
  refine ⟨{
    seed := Seed
    circuit := circOfSeed
    size_le := fun p => (hcirc_spec p).2
    universal := IsUniversalHash.of_card_div_le fun x y hxy =>
      expanderWalk_coll_div_le hℓ hw_lt.le g hg e rows rfl
        circOfSeed (fun p => (hcirc_spec p).1) hxy }, ?_⟩
  have hcard : Fintype.card Seed = 2 ^ (2 * w + 4 * (ℓ - 1)) := by
    simp only [Seed, Fintype.card_prod, Fintype.card_pi, Fintype.card_sum, Fintype.card_bool,
      ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show (4 * 2 + 4 * 2 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_add, ← pow_add]
    ring_nf
  rw [hcard]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end ExpanderWalkHash

section ComposedSharpHash

/-- A step after CLY22 (not that theorem).
Compose `exists_moderateHashB2` and `exists_expanderWalkHashB2_seed_le`.
The seed type is an arbitrary finite nonempty type, the family is not proved explicit, and
the parameters are fixed. Polylog seed length and the asymptotic statement stay open (#14011). -/
theorem exists_sharpAlmostUniversalHashB2_of_params {n m b d g r ℓ : ℕ}
    (hn : 1 ≤ n) (hb : 1 ≤ b) (hbn : b ≤ n)
    (hg : 3 ≤ g) (hEdm : n ≤ d * m / 2)
    (hball : (2 * d + 1) ^ (g - 2) ≤ m / 2) (hℓ : 1 ≤ ℓ) :
    Nonempty (AlmostUniversalHashB2 n ℓ (2 * n + ((m + b) * ℓ + 1))
      ⟨1 / (((n - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
        Real.exp (-(b * r : ℝ) / (2 * n)) + (1 - (1 : ℝ) / 20480) ^ ℓ,
        add_nonneg (add_nonneg (by positivity) (by positivity)) (pow_nonneg (by norm_num) ℓ)⟩) := by
  obtain ⟨H₁⟩ := exists_moderateHashB2 hn hb hbn hg hEdm hball (r := r)
  obtain ⟨H₂, _⟩ := exists_expanderWalkHashB2_seed_le (m + b) ℓ hℓ
  exact ⟨(H₂.comp H₁).weaken le_rfl (le_of_eq (NNReal.eq rfl))⟩

private theorem seven_mul_add_fifteen_le_two_pow :
    ∀ k : ℕ, 7 ≤ k → 7 * k + 15 ≤ 2 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases hk7 : k + 1 = 7
    · rw [hk7]; norm_num
    · have ih := seven_mul_add_fifteen_le_two_pow k (by omega)
      have hlt : k < 2 ^ k := Nat.lt_pow_self (a := 2) (by decide)
      have h2k : 7 ≤ 2 ^ k := by omega
      rw [pow_succ']
      omega

private theorem log_params_le {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    128 ≤ L ∧ 7 ≤ LL ∧ 7 * LL + 15 ≤ L ∧ 2 ^ L ≤ n ∧ L < 2 ^ (LL + 1) := by
  intro L LL
  have hL : 128 ≤ L := by nat_log
  have hLL : 7 ≤ LL := by nat_log
  have h2LL : 2 ^ LL ≤ L := by nat_log
  exact ⟨hL, hLL, (seven_mul_add_fifteen_le_two_pow LL hLL).trans h2LL, by nat_log, by nat_log⟩

/-- The fourth power of the logarithm fits in a quarter of the input length. -/
theorem four_mul_log_pow_four_le {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    4 * (Nat.log 2 n) ^ 4 ≤ n := by
  obtain ⟨_, _, hlin, h2L, hLlt⟩ := log_params_le hn
  nat_log

private theorem sharp_r_le_half {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n)
    (hℓ_ub : ℓ ≤ clyLogSqOutputLength n) :
    2 * ℓ * (Nat.log 2 n) ^ 2 ≤ n / 2 := by
  set L := Nat.log 2 n
  set LL := Nat.log 2 L
  change ℓ ≤ L ^ 2 / (64 * LL) at hℓ_ub
  obtain ⟨hL, hLL, _, _, _⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL
  have hℓ_mul : ℓ * (64 * LL) ≤ L ^ 2 := by
    calc
      ℓ * (64 * LL) ≤ (L ^ 2 / (64 * LL)) * (64 * LL) := Nat.mul_le_mul_right _ hℓ_ub
      _ ≤ L ^ 2 := Nat.div_mul_le_self _ _
  have hℓ_le : ℓ ≤ L ^ 2 := by
    have h64 : 1 ≤ 64 * LL := by omega
    calc
      ℓ = ℓ * 1 := (mul_one _).symm
      _ ≤ ℓ * (64 * LL) := Nat.mul_le_mul_left _ h64
      _ ≤ L ^ 2 := hℓ_mul
  have h4r : 2 * (2 * ℓ * L ^ 2) ≤ n := by
    have hL4 := four_mul_log_pow_four_le hn
    calc
      2 * (2 * ℓ * L ^ 2) = 4 * ℓ * L ^ 2 := by ring
      _ ≤ 4 * L ^ 2 * L ^ 2 := by gcongr
      _ = 4 * L ^ 4 := by ring
      _ ≤ n := hL4
  omega

/-- Ball-size inequality shared by the two graph detectors. -/
theorem sharp_ball_bound {n a g : ℕ} (hn : 2 ^ 128 ≤ n)
    (ha : a ≤ 32 * (Nat.log 2 n) ^ 2)
    (hg : g ≤ Nat.log 2 n / (8 * Nat.log 2 (Nat.log 2 n)) + 1) :
    a ^ g ≤ n / (Nat.log 2 n) ^ 2 / 2 := by
  let L := Nat.log 2 n
  let LL := Nat.log 2 L
  obtain ⟨hL, hLL, hlin, h2L, hLlt⟩ := log_params_le hn
  change 128 ≤ L at hL
  change 7 ≤ LL at hLL
  change 7 * LL + 15 ≤ L at hlin
  change a ≤ 32 * L ^ 2 at ha
  change g ≤ L / (8 * LL) + 1 at hg
  change 2 ^ L ≤ n at h2L
  change L < 2 ^ (LL + 1) at hLlt
  have hbase : a ≤ 2 ^ (2 * LL + 7) := by
    refine ha.trans ?_
    nat_log
  have hexp : (2 * LL + 7) * g + (2 * LL + 3) ≤ L := by
    have := Nat.mul_le_mul (show 2 * LL + 7 ≤ 3 * LL by omega) hg
    nlinarith [Nat.mul_div_le L (8 * LL)]
  rw [Nat.div_div_eq_div_mul]
  have hpos : 0 < L ^ 2 * 2 := by positivity
  have hm : 2 ^ (L - (2 * LL + 3)) ≤ n / (L ^ 2 * 2) := by nat_log
  refine le_trans ?_ hm
  exact (Nat.pow_le_pow_left hbase g).trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega))

/-- The girth choice `g = L / D + 3` supplies enough binomial growth for an
output of length `ℓ` when `6 D ℓ ≤ L²`. -/
theorem detector_girth_bounds {L D ℓ : ℕ} (hL : 2 ≤ L) (hD : 0 < D) (hℓ : ℓ * (6 * D) ≤ L ^ 2) :
    let α := (L / D + 3 - 1) / 2
    α ≤ L ∧ ℓ ≤ L / 2 * α := by
  intro α
  have hq := Nat.div_le_self L D
  have hα : L / D + 1 ≤ 2 * α := by
    unfold α
    generalize L / D = q
    omega
  constructor
  · unfold α
    generalize L / D = q at *
    omega
  · have hright : L ≤ 2 * α * D := by
      have := Nat.lt_div_mul_add (a := L) hD
      nlinarith [Nat.mul_le_mul_right D hα]
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 6 * D)
    nlinarith only [hℓ, Nat.mul_le_mul (show L ≤ 3 * (L / 2) by omega) hright]

/-- A dyadic majorant for the reciprocal of the exponential error scale. -/
theorem real_exp_div_le_two_pow (ℓ : ℕ) : Real.exp ((ℓ : ℝ) / 20480) ≤ (2 : ℝ) ^ ℓ := by
  have hexp1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc
    Real.exp ((ℓ : ℝ) / 20480) ≤ Real.exp ((ℓ : ℝ) / 2) := by
      apply Real.exp_le_exp.mpr
      have : (0 : ℝ) ≤ ℓ := by positivity
      linarith
    _ = (Real.exp (1 / 2 : ℝ)) ^ ℓ := by rw [← Real.exp_natCast_mul]; congr 1; ring
    _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_left₀ (Real.exp_pos _).le hexp1 ℓ

/-- The inverse binomial term for a detector with at least half the edges available. -/
theorem detector_error_le {n ℓ α u : ℕ} (hn : 2 ^ 128 ≤ n)
    (hα_le_L : α ≤ Nat.log 2 n)
    (hℓ_exp : ℓ ≤ Nat.log 2 n / 2 * α) (hu : n ≤ 2 * u) :
    1 / (((u + α).choose α : ℕ) : ℝ) ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
  by_cases hα : α = 0
  · subst α
    simp only [mul_zero, Nat.le_zero] at hℓ_exp
    simp [hℓ_exp]
  let L := Nat.log 2 n
  obtain ⟨hL, hLL, hlin, h2L, hLlt⟩ := log_params_le hn
  change 128 ≤ L at hL
  change 2 ^ L ≤ n at h2L
  have hnr : 2 ^ (L - 1) ≤ u + α := by
    have h2L1 : 2 * 2 ^ (L - 1) = 2 ^ L := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  have ha_div : (2 : ℝ) ^ (L / 2) ≤ ((u + α : ℕ) : ℝ) / α := by
    have hpow_nat : 2 ^ (L / 2) * α ≤ u + α := by nat_log
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < α)]
    exact_mod_cast hpow_nat
  have hpow_choose : (2 : ℝ) ^ ℓ ≤ ((u + α).choose α : ℝ) := by
    calc
      (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ ((L / 2) * α) := pow_le_pow_right₀ (by norm_num) hℓ_exp
      _ = ((2 : ℝ) ^ (L / 2)) ^ α := by rw [pow_mul]
      _ ≤ (((u + α : ℕ) : ℝ) / α) ^ α := pow_le_pow_left₀ (by positivity) ha_div α
      _ ≤ ((u + α).choose α : ℝ) := Cslib.div_pow_le_choose (Nat.le_add_left _ _)
  rw [show (-(ℓ : ℝ) / 20480) = -((ℓ : ℝ) / 20480) by ring, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) ((real_exp_div_le_two_pow ℓ).trans hpow_choose)

private theorem sharp_error_term1_le {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n)
    (hℓ_ub : ℓ ≤ clyLogSqOutputLength n) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let g := L / (8 * LL) + 3
    let r := 2 * ℓ * L ^ 2
    1 / (((n - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) ≤
      Real.exp (-(ℓ : ℝ) / 20480) := by
  intro L LL g r
  let α := (g - 1) / 2
  have hL : 128 ≤ L := by nat_log
  have hLL : 7 ≤ LL := by nat_log
  have hlen : ℓ * (64 * LL) ≤ L ^ 2 :=
    (Nat.mul_le_mul_right _ hℓ_ub).trans (Nat.div_mul_le_self _ _)
  obtain ⟨hle, hexp⟩ := detector_girth_bounds (by omega : 2 ≤ L)
    (by omega : 0 < 8 * LL) ((Nat.mul_le_mul_left ℓ (by omega)).trans hlen)
  have hrn : r ≤ n / 2 := sharp_r_le_half hn hℓ_ub
  exact detector_error_le hn hle hexp (by omega)

/-- Exponential decay of the expander walk collision bound. -/
theorem expanderWalk_error_le (ℓ : ℕ) :
    (1 - (1 : ℝ) / 20480) ^ ℓ ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
  have h1 : (1 - (1 : ℝ) / 20480) ^ ℓ ≤ (Real.exp (-(1 : ℝ) / 20480)) ^ ℓ :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 : ℝ) / 20480)]) ℓ
  rwa [← Real.exp_natCast_mul, show (ℓ : ℝ) * (-1 / 20480) = -(ℓ : ℝ) / 20480 by ring] at h1

private theorem sharp_error_terms_le {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n)
    (hℓ_ub : ℓ ≤ clyLogSqOutputLength n) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let m := n / L ^ 2
    let g := L / (8 * LL) + 3
    let r := 2 * ℓ * L ^ 2
    1 / (((n - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
      Real.exp (-(m * r : ℝ) / (2 * n)) + (1 - (1 : ℝ) / 20480) ^ ℓ ≤
      3 * Real.exp (-(ℓ : ℝ) / 20480) := by
  intro L LL m g r
  obtain ⟨hL, hLL, _, _, _⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL
  have hL4 := four_mul_log_pow_four_le hn
  have hm_ge : L ^ 2 ≤ m := by
    rw [show m = n / L ^ 2 from rfl, Nat.le_div_iff_mul_le (by nlinarith)]
    have : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have ht3 := expanderWalk_error_le ℓ
  have ht2 : Real.exp (-(m * r : ℝ) / (2 * n)) ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
    apply Real.exp_le_exp.mpr
    have hm_lower : n ≤ 2 * (m * L ^ 2) := by
      have hdiv_mod := Nat.div_add_mod n (L ^ 2)
      have hrem : n % L ^ 2 < L ^ 2 := Nat.mod_lt n (by nlinarith)
      change L ^ 2 * m + n % L ^ 2 = n at hdiv_mod
      nlinarith
    have hmr_n : ℓ * n ≤ 2 * (m * r) := by
      calc
        ℓ * n ≤ ℓ * (2 * (m * L ^ 2)) := Nat.mul_le_mul_left ℓ hm_lower
        _ = m * r := by dsimp only [r]; ring
        _ ≤ 2 * (m * r) := by omega
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    cast_nlinarith [hmr_n, show (0 : ℝ) < n by positivity]
  have ht1 := sharp_error_term1_le hn hℓ_ub
  linarith

/-- A step after CLY22 (not that theorem).
For every fixed `n ≥ 2 ^ 128` and output length `1 ≤ ℓ ≤ clyLogSqOutputLength n`, there is an
`AlmostUniversalHashB2` family of `B₂` circuit size `2 * n + 2 * (n / L ^ 2) * ℓ + 1` and
collision probability `3 * Real.exp (-ℓ / 20480)`, where `L = Nat.log 2 n`. The seed type is
an arbitrary finite nonempty type and the family is not proved explicit. Polylog seed length,
explicitness, and the asymptotic statement stay open (#14011). -/
theorem exists_sharpAlmostUniversalHashB2 {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyLogSqOutputLength n) :
    Nonempty (AlmostUniversalHashB2 n ℓ (2 * n + 2 * (n / (Nat.log 2 n) ^ 2) * ℓ + 1)
      ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) := by
  let L := Nat.log 2 n
  let LL := Nat.log 2 L
  obtain ⟨hL, hLL, hlin, _, _⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change 7 * LL + 15 ≤ L at hlin
  let m := n / L ^ 2
  let b := n / L ^ 2
  let d := 2 * L ^ 2 + 2
  let g := L / (8 * LL) + 3
  let r := 2 * ℓ * L ^ 2
  have hL4 := four_mul_log_pow_four_le hn
  have hm_ge : L ^ 2 ≤ m := by
    rw [show m = n / L ^ 2 from rfl, Nat.le_div_iff_mul_le (by nlinarith)]
    have : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have hbn : b ≤ n := Nat.div_le_self n (L ^ 2)
  have hEdm : n ≤ d * m / 2 := by
    have hrem : n % L ^ 2 < L ^ 2 := Nat.mod_lt n (by nlinarith)
    have hdiv := Nat.div_add_mod n (L ^ 2)
    change L ^ 2 * m + n % L ^ 2 = n at hdiv
    have hdm : d * m = 2 * L ^ 2 * m + 2 * m := by dsimp only [d]; ring
    have h2n : 2 * n ≤ d * m := by nlinarith
    omega
  have hg3 : 3 ≤ g := Nat.le_add_left 3 (L / (8 * LL))
  obtain ⟨H⟩ := exists_sharpAlmostUniversalHashB2_of_params
    (by omega) (by nlinarith) hbn hg3 hEdm (sharp_ball_bound hn
      (by
        change 2 * (2 * L ^ 2 + 2) + 1 ≤ 32 * L ^ 2
        nlinarith)
      le_rfl) hℓ (r := r)
  have hsize_eq : 2 * n + ((m + b) * ℓ + 1) = 2 * n + 2 * (n / L ^ 2) * ℓ + 1 := by
    dsimp only [m, b]; ring
  exact ⟨H.weaken hsize_eq.le (NNReal.coe_le_coe.mp (sharp_error_terms_le hn hℓ_ub))⟩

/-- The cost of the expander stage on two lists of length `n / L²` fits in
the additive gate budget whenever `64 LL ℓ ≤ L²`. -/
theorem sharp_hash_overhead_le (n : ℕ) {L LL ℓ : ℕ} (hLL : 0 < LL)
    (hℓ : ℓ * (64 * LL) ≤ L ^ 2) :
    2 * (n / L ^ 2) * ℓ ≤ n / (32 * LL) := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  calc
    _ = n / L ^ 2 * (ℓ * (64 * LL)) := by ring
    _ ≤ n / L ^ 2 * L ^ 2 := Nat.mul_le_mul_left _ hℓ
    _ ≤ n := Nat.div_mul_le_self _ _

set_option exponentiation.threshold 4160 in
/-- A step after CLY22 (not that theorem).
For `n ≥ 2 ^ 4157` there is an `AlmostUniversalHashB2` family of `B₂` circuit size at most
`2 * n + n / (32 * LL) + 1` and collision probability at most `3 * Real.exp (-ℓ / 20480)`,
where `ℓ = clyLogSqOutputLength n`. On this range that probability is strictly less than `1`.
The seed type is an arbitrary finite nonempty type, the family is not proved explicit, and
the statement is for a fixed `n`. Polylog seed length, explicitness, and the asymptotic
statement stay open (#14011). -/
theorem exists_sharpAlmostUniversalHashB2_logSq {n : ℕ} (hn : 2 ^ 4157 ≤ n) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := clyLogSqOutputLength n
    3 * Real.exp (-(ℓ : ℝ) / 20480) < 1 ∧
      Nonempty (AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) := by
  intro L LL ℓ
  refine ⟨clyCollisionFactor_lt_one hn, ?_⟩
  have hn128 : 2 ^ 128 ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : (128 : ℕ) ≤ 4157)).trans hn
  obtain ⟨hL, hLL, hlin, _, _⟩ := log_params_le hn128
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change 7 * LL + 15 ≤ L at hlin
  have hℓ_pos : 1 ≤ ℓ := by
    change 1 ≤ L ^ 2 / (64 * LL)
    rw [Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  obtain ⟨H⟩ := exists_sharpAlmostUniversalHashB2 hn128 hℓ_pos le_rfl
  have hsize : 2 * n + 2 * (n / L ^ 2) * ℓ + 1 ≤ 2 * n + n / (32 * LL) + 1 := by
    have hdiv := sharp_hash_overhead_le n (by omega : 0 < LL)
      (Nat.div_mul_le_self (L ^ 2) (64 * LL))
    exact Nat.add_le_add (Nat.add_le_add_left hdiv _) le_rfl
  exact ⟨H.weaken hsize le_rfl⟩

end ComposedSharpHash

section UnconditionalMagnification

/-- A step after CLY22 (not that theorem).
For `n ≥ 2 ^ 4157`, if an `S`-sparse `f : BitString n → Bool` has no `ProbabilisticB2Circuit`
of size `2 * n + n / (32 * LL) + 1 + sizeD` with one-sided error at most
`S * (3 * exp (-ℓ / 20480))` at `ℓ = clyLogSqOutputLength n`, then some `ℓ`-bit hashed image
of `f` requires De Morgan circuits of size greater than `sizeD`. The seed type is an arbitrary
finite nonempty type, the hash is not proved explicit, and the statement is for a fixed `n`.
The asymptotic magnification theorem stays open (#14011). Callers still have to keep the error
allowance strictly below `1`; `clyCollisionFactor_lt_one` does this for `S = 1`. -/
theorem exists_hard_hashedImage_of_hard_probabilisticB2_sharp {n sizeD S : ℕ} (hn : 2 ^ 4157 ≤ n)
    {f : BitString n → Bool} (hSparse : (acceptingTables f).card ≤ S)
    (hHard :
      let L : ℕ := Nat.log 2 n
      let LL : ℕ := Nat.log 2 L
      let ℓ : ℕ := clyLogSqOutputLength n
      ∀ P : ProbabilisticB2Circuit n (2 * n + n / (32 * LL) + 1 + sizeD),
        ¬ ComputesWithOneSidedError P f ((S : ℝ) * (3 * Real.exp (-(ℓ : ℝ) / 20480)))) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := clyLogSqOutputLength n
    ∃ (H : AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) (v : H.seed),
      sizeD < complexity Boolean.interpretation (single (hashedImage f H v)) := by
  intro L LL ℓ
  obtain ⟨_, ⟨H⟩⟩ := exists_sharpAlmostUniversalHashB2_logSq hn
  obtain ⟨v, hv⟩ := exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 H hSparse hHard
  exact ⟨H, v, hv⟩

/-- A step after CLY22 (not that theorem).
For `n ≥ 2 ^ 4157`, an `IsB2Obstruction` of this hash size whose set `S` satisfies
`|S| * (|S| - 1) * (3 * exp (-ℓ / 20480)) < 1` at `ℓ = clyLogSqOutputLength n` forces an
`ℓ`-bit hashed obstruction target of `B₂` and De Morgan circuit complexity greater than
`sizeD`. The seed type is an arbitrary finite nonempty type, the hash is not proved explicit,
and the statement is for a fixed `n`. The asymptotic magnification theorem stays open (#14011). -/
theorem exists_hard_hashedObstruction_of_isB2Obstruction_sharp {n sizeD : ℕ} (hn : 2 ^ 4157 ≤ n)
    {S : Finset (BitString n)} {target : BitString n → Bool}
    (hObs :
      let L : ℕ := Nat.log 2 n
      let LL : ℕ := Nat.log 2 L
      IsB2Obstruction (2 * n + n / (32 * LL) + 1 + sizeD) S target)
    (hEps :
      let ℓ : ℕ := clyLogSqOutputLength n
      ((S.card * (S.card - 1) : ℕ) : ℝ) * (3 * Real.exp (-(ℓ : ℝ) / 20480)) < 1) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := clyLogSqOutputLength n
    ∃ (H : AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) (v : H.seed),
      sizeD < complexity (fullInterpretation (k := 2))
        (single (hashedObstructionTarget S target H v)) ∧
      sizeD < complexity Boolean.interpretation
        (single (hashedObstructionTarget S target H v)) := by
  intro L LL ℓ
  obtain ⟨_, ⟨H⟩⟩ := exists_sharpAlmostUniversalHashB2_logSq hn
  obtain ⟨v, hB2, hDM⟩ := exists_seed_hashedObstruction_hard H hObs hEps
  exact ⟨H, v, hB2, hDM⟩

/-- Sufficient arithmetic condition for the CLY22 sharp-hash union bound
`2 ^ B * (3 * Real.exp (-ℓ / 20480))` to be strictly less than `1`: whenever
`20480 * (B + 2) ≤ ℓ`, `2 ^ B * 3 < 2 ^ (B + 2) ≤ exp (B + 2) ≤ exp (ℓ / 20480)`. -/
theorem sharpHash_two_pow_mul_error_lt_one {B ℓ : ℕ} (h : 20480 * (B + 2) ≤ ℓ) :
    ((2 ^ B : ℕ) : ℝ) * (3 * Real.exp (-(ℓ : ℝ) / 20480)) < 1 := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ (B + 2) ≤ Real.exp ((B + 2 : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ (B + 2)
        ≤ (Real.exp 1) ^ (B + 2) := pow_le_pow_left₀ (by norm_num) h2e (B + 2)
      _ = Real.exp ((B + 2 : ℕ) : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
  have h3lt : ((2 ^ B : ℕ) : ℝ) * 3 < (2 : ℝ) ^ (B + 2) := by
    push_cast
    rw [pow_add]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
    linarith
  have hexp_le : Real.exp ((B + 2 : ℕ) : ℝ) ≤ Real.exp ((ℓ : ℝ) / 20480) := by
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 20480)]
    have hmul : (B + 2) * 20480 ≤ ℓ := by linarith
    exact_mod_cast hmul
  have hlt : ((2 ^ B : ℕ) : ℝ) * 3 < Real.exp ((ℓ : ℝ) / 20480) :=
    h3lt.trans_le (hpow.trans hexp_le)
  have hrew : ((2 ^ B : ℕ) : ℝ) * (3 * Real.exp (-(ℓ : ℝ) / 20480)) =
      (((2 ^ B : ℕ) : ℝ) * 3) / Real.exp ((ℓ : ℝ) / 20480) := by
    rw [neg_div, Real.exp_neg]
    ring
  rw [hrew, div_lt_one (Real.exp_pos _)]
  exact hlt

private theorem pow23_mul_sq_le_two_pow_sub_one :
    ∀ k : ℕ, 17 ≤ k → 2 ^ 23 * k ^ 2 ≤ 2 ^ (2 * k - 1)
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases hk17 : k + 1 = 17
    · rw [hk17]
      norm_num
    · have ih := pow23_mul_sq_le_two_pow_sub_one k (by omega)
      have hpow : 2 ^ (2 * (k + 1) - 1) = 4 * 2 ^ (2 * k - 1) := by
        rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]
        ring
      rw [hpow]
      nlinarith

/-- In the sub-quadratic regime `2 ^ 17 ≤ m` and `s₂ m ≤ m ^ 2 / (2 ^ 24 * (Nat.log 2 m) ^ 2)`,
the `GapMCSP` one-sided error threshold
`2 ^ computableFunctionsLogBound m (s₂ m) * (3 * Real.exp (-ℓ / 20480))` at
`ℓ = m ^ 2 / (64 * Nat.log 2 m)` is strictly less than `1`. -/
theorem gapMCSP_sharp_error_lt_one_of_subquadratic {s₂ : ℕ → ℕ} {m : ℕ}
    (hm : 2 ^ 17 ≤ m) (hs : s₂ m ≤ m ^ 2 / (2 ^ 24 * (Nat.log 2 m) ^ 2)) :
    let LL : ℕ := Nat.log 2 m
    let ℓ : ℕ := m ^ 2 / (64 * LL)
    ((2 ^ computableFunctionsLogBound m (s₂ m) : ℕ) : ℝ) *
      (3 * Real.exp (-(ℓ : ℝ) / 20480)) < 1 := by
  intro LL ℓ
  apply sharpHash_two_pow_mul_error_lt_one
  have hLL : 17 ≤ LL := by nat_log
  have h2LL : 2 ^ LL ≤ m := by nat_log
  have hmlt : m < 2 ^ (LL + 1) := by nat_log
  have hs_mul : s₂ m * (2 ^ 24 * LL ^ 2) ≤ m ^ 2 :=
    (Nat.mul_le_mul_right _ hs).trans (Nat.div_mul_le_self _ _)
  have hs_le_div : 4 * s₂ m ≤ m ^ 2 := by nlinarith [show 4 ≤ 2 ^ 24 * LL ^ 2 by nlinarith]
  have hsum_le : m + s₂ m + 1 ≤ m ^ 2 := by nlinarith
  have hmsq_le : m ^ 2 ≤ 2 ^ (2 * LL + 2) := by
    calc m ^ 2
        ≤ (2 ^ (LL + 1)) ^ 2 := Nat.pow_le_pow_left hmlt.le 2
      _ = 2 ^ (2 * LL + 2) := by rw [← pow_mul]; congr 1; ring
  have hclog : Nat.clog 2 (m + s₂ m + 1) ≤ 2 * LL + 2 := by
    calc Nat.clog 2 (m + s₂ m + 1)
        ≤ Nat.clog 2 (2 ^ (2 * LL + 2)) := Nat.clog_mono_right 2 (hsum_le.trans hmsq_le)
      _ = 2 * LL + 2 := Nat.clog_pow 2 (2 * LL + 2) (by decide)
  have hB_le : computableFunctionsLogBound m (s₂ m) ≤ (s₂ m + 1) * (5 * LL) := by
    rw [computableFunctionsLogBound]
    exact Nat.mul_le_mul_left _ (by omega)
  have hpow2LL : 2 ^ (2 * LL) ≤ m ^ 2 := by
    calc 2 ^ (2 * LL) = (2 ^ LL) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ m ^ 2 := Nat.pow_le_pow_left h2LL 2
  have h23 := pow23_mul_sq_le_two_pow_sub_one LL hLL
  have hhalf : 2 * 2 ^ (2 * LL - 1) = 2 ^ (2 * LL) := by
    rw [← pow_succ']
    congr 1
    omega
  have hterm2 : 64 * LL * 20480 * (5 * LL + 2) ≤ 2 ^ 23 * LL ^ 2 := by nlinarith
  have hprod : 20480 * (computableFunctionsLogBound m (s₂ m) + 2) * (64 * LL) ≤ m ^ 2 := by
    have h1 : 20480 * (computableFunctionsLogBound m (s₂ m) + 2) * (64 * LL) ≤
        64 * 20480 * 5 * LL ^ 2 * s₂ m + 64 * LL * 20480 * (5 * LL + 2) := by
      have hmul := Nat.mul_le_mul_left 20480 (Nat.add_le_add_right hB_le 2)
      have hmul2 := Nat.mul_le_mul_right (64 * LL) hmul
      linarith
    have h2 : 2 * (64 * 20480 * 5 * LL ^ 2 * s₂ m) ≤ m ^ 2 := by
      have : 2 * (64 * 20480 * 5) ≤ 2 ^ 24 := by norm_num
      nlinarith
    linarith
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 64 * LL)).mpr hprod

set_option exponentiation.threshold 4160 in
/-- A step after CLY22 (not that theorem).
For a fixed `m ≥ 2 ^ 17` and any sub-quadratic cutoff
`s₂ m ≤ m ^ 2 / (2 ^ 24 * (Nat.log 2 m) ^ 2)`, the one-sided error threshold is strictly less
than `1`, and if no `ProbabilisticB2Circuit` of size
`2 * 2 ^ m + 2 ^ m / (32 * LL) + 1 + sizeD` computes a `GapMCSP.noSet s₂`-rejecting `F` within
that error, then some hashed slice requires De Morgan circuits larger than `sizeD`. The seed
type is an arbitrary finite nonempty type and the hash is not proved explicit. The asymptotic
magnification theorem stays open (#14011). -/
theorem gapMCSP_sharp_magnification_of_subquadratic {s₂ : ℕ → ℕ} {m sizeD : ℕ}
    (hm : 2 ^ 17 ≤ m) (hs : s₂ m ≤ m ^ 2 / (2 ^ 24 * (Nat.log 2 m) ^ 2))
    {F : BitString (2 ^ m) → Bool}
    (hNo : ∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.noSet s₂ → F T = false)
    (hHard :
      let LL : ℕ := Nat.log 2 m
      let ℓ : ℕ := m ^ 2 / (64 * LL)
      ∀ P : ProbabilisticB2Circuit (2 ^ m) (2 * 2 ^ m + 2 ^ m / (32 * LL) + 1 + sizeD),
        ¬ ComputesWithOneSidedError P F
          (((2 ^ computableFunctionsLogBound m (s₂ m) : ℕ) : ℝ) *
            (3 * Real.exp (-(ℓ : ℝ) / 20480)))) :
    let LL : ℕ := Nat.log 2 m
    let ℓ : ℕ := m ^ 2 / (64 * LL)
    ((2 ^ computableFunctionsLogBound m (s₂ m) : ℕ) : ℝ) *
        (3 * Real.exp (-(ℓ : ℝ) / 20480)) < 1 ∧
      ∃ (H : AlmostUniversalHashB2 (2 ^ m) ℓ (2 * 2 ^ m + 2 ^ m / (32 * LL) + 1)
          ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) (v : H.seed),
        sizeD < complexity Boolean.interpretation (single (hashedImage F H v)) := by
  have hm4157 : 4157 ≤ m := le_trans (by decide : 4157 ≤ 2 ^ 17) hm
  have hn : 2 ^ 4157 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm4157
  have hlog : Nat.log 2 (2 ^ m) = m := Nat.log_pow (by decide : 1 < 2) m
  refine ⟨gapMCSP_sharp_error_lt_one_of_subquadratic hm hs, ?_⟩
  have helper : ∀ (L : ℕ), L = Nat.log 2 (2 ^ m) →
      (let LL : ℕ := Nat.log 2 L
       let ℓ : ℕ := L ^ 2 / (64 * LL)
       ∀ P : ProbabilisticB2Circuit (2 ^ m) (2 * 2 ^ m + 2 ^ m / (32 * LL) + 1 + sizeD),
         ¬ ComputesWithOneSidedError P F
           (((2 ^ computableFunctionsLogBound m (s₂ m) : ℕ) : ℝ) *
             (3 * Real.exp (-(ℓ : ℝ) / 20480)))) →
      (let LL : ℕ := Nat.log 2 L
       let ℓ : ℕ := L ^ 2 / (64 * LL)
       ∃ (H : AlmostUniversalHashB2 (2 ^ m) ℓ (2 * 2 ^ m + 2 ^ m / (32 * LL) + 1)
           ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) (v : H.seed),
         sizeD < complexity Boolean.interpretation (single (hashedImage F H v))) := by
    intro L hL hHardL
    subst hL
    exact exists_hard_hashedImage_of_hard_probabilisticB2_sharp hn
      (card_accepting_le_of_rejects_noSet hNo) hHardL
  exact helper m hlog.symm hHard

end UnconditionalMagnification

end Cslib.MCSP.SharpMagnification
