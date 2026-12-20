/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.ConfigurationMatrix
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.CoinReplay
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ToeplitzHash
public import Mathlib.Data.Nat.Dist
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PairwiseIndependentHash.Mixing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Nisan (1994) hash-finder, `ℓ¹` telescoping, and compact coin step

Purely combinatorial core of Nisan's `BPL ⊆ SC²` derandomization ([Nisan1994]; building on
[Nisan1992]):
1. **Toeplitz seed generator**: `seedFold`, `blockOfSeeds`, and `walkOfSeeds` evaluate the
   `2 ^ hs.length`-step walk generated from an initial `b`-bit block `x` and a list `hs` of packed
   Toeplitz hash seeds.
2. **Per-level hash existence**: by the Toeplitz pairwise-independent mixing inequality
   (`Cslib.Probability.IsPairwiseIndependentHash.expect_abs_dens_filter_apply_mem_sub_le`) and
   Cauchy–Schwarz, some packed seed `h < 2 ^ (3 * b - 1)` achieves total `ℓ¹` squaring discrepancy
   at most `N² / 2 ^ (b / 2)` (`exists_lt_two_pow_squaringErrNat_le`).
3. **Row-`ℓ¹` telescoping**: since both empirical walk matrices `transMat` and exact Markov powers
   `stepMatPow` are row-stochastic, per-level squaring errors telescope to
   `((2 ^ hs.length) - 1) * ε` (`rowL1_transMat_sub_stepMatPow_le`).
4. **Compact configuration graph bridge**: `compactCoinStep` implements the exact 1-step coin
   transition on `Fin (vertexBound (radix D w.length))`, matching the acceptance probability
   `M.acceptCoins w t / 2 ^ t` (`sum_bad_stepMatPow_eq_acceptCoins_div`).

## Main definitions

* `Cslib.Complexity.NisanSC.seedFold`, `blockOfSeeds`, `walkOfSeeds`: packed-seed Nisan generator.
* `Cslib.Complexity.NisanSC.transCount`, `transMat`, `squaringErrNat`, `stepMatPow`: empirical and
  exact transition counts/matrices and integer squaring discrepancy.
* `Cslib.Complexity.NisanSC.compactCoinStep`, `compactStartVertex`: total 1-step transition and
  start vertex on the compact configuration graph.

## Main results

* `Cslib.Complexity.NisanSC.exists_lt_two_pow_squaringErrNat_le`: existence of a good packed
  Toeplitz seed at each level.
* `Cslib.Complexity.NisanSC.rowL1_transMat_sub_stepMatPow_le`: inductive row-`ℓ¹` telescoping bound.
* `Cslib.Complexity.NisanSC.sum_bad_stepMatPow_eq_acceptCoins_div`: exact Markov-power sum over
  accepting compact vertices equals `M.acceptCoins w t / 2 ^ t`.

## Implementation notes

`transCount` is marked `@[irreducible]` so trajectory and complexity proofs never expand the
`2 ^ b`-element list filter in `whnf`; callers unfold it explicitly via `transCount_eq`.
`seedFold` is shared between `blockOfSeeds` here and the `QueryMachine` coin evaluator in
`SC.Machine` / `SC.Certificates`.

## References

* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992]
* [N. Nisan, *RL ⊆ SC*][Nisan1994]
-/

public section

namespace Cslib.Complexity.NisanSC

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open Cslib.Probability Cslib.BitString Finset
open scoped BigOperators

/-! ### 1. Packed Toeplitz-seed generator and combinatorial error analysis -/

section SeedFold

/-- Fold step over packed Toeplitz seeds `hs` for block index `r`, starting at remaining level
`rem` and block state `y`. -/
@[expose] def seedFold (b r : ℕ) (hs : List ℕ) (rem y : ℕ) : ℕ × ℕ :=
  hs.foldl (fun p h =>
    (p.1 - 1, if r.testBit (p.1 - 1) then toeplitzHashNat b h 0 p.2 else p.2)) (rem, y)

/-- Evaluates block `r < 2 ^ hs.length` of Nisan's generator from block `x` using a list `hs` of
packed Toeplitz hash seeds (head `hs[0]` corresponds to MSB `hs.length - 1`). -/
@[expose] def blockOfSeeds (b : ℕ) (hs : List ℕ) (x r : ℕ) : ℕ :=
  (seedFold b r hs hs.length x).2

private theorem blockOfSeeds_cons (b h : ℕ) (hs : List ℕ) (x r : ℕ) :
    blockOfSeeds b (h :: hs) x r =
      blockOfSeeds b hs (if r.testBit hs.length then toeplitzHashNat b h 0 x else x) r := by
  simp only [blockOfSeeds, seedFold, List.length_cons, List.foldl_cons, Nat.add_sub_cancel]

theorem blockOfSeeds_congr_testBit (b : ℕ) (hs : List ℕ) (x r₁ r₂ : ℕ)
    (hbits : ∀ j < hs.length, r₁.testBit j = r₂.testBit j) :
    blockOfSeeds b hs x r₁ = blockOfSeeds b hs x r₂ := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
    rw [blockOfSeeds_cons, blockOfSeeds_cons, hbits hs.length (Nat.lt_succ_self _)]
    exact ih _ fun j hj => hbits j (Nat.lt_succ_of_lt hj)

theorem blockOfSeeds_cons_lt (b h : ℕ) (hs : List ℕ) (x r : ℕ)
    (hr : r < 2 ^ hs.length) :
    blockOfSeeds b (h :: hs) x r = blockOfSeeds b hs x r := by
  simp only [blockOfSeeds_cons, Nat.testBit_lt_two_pow hr, Bool.false_eq_true, ↓reduceIte]

theorem blockOfSeeds_cons_add (b h : ℕ) (hs : List ℕ) (x r : ℕ)
    (hr : r < 2 ^ hs.length) :
    blockOfSeeds b (h :: hs) x (2 ^ hs.length + r) =
      blockOfSeeds b hs (toeplitzHashNat b h 0 x) r := by
  simp only [blockOfSeeds_cons, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr,
    Bool.not_false, ↓reduceIte]
  exact blockOfSeeds_congr_testBit b hs _ _ r fun _ hj => Nat.testBit_two_pow_add_gt hj r

/-- Pack a `BitString b` into a natural `< 2 ^ b`. -/
private def natOfBits {b : ℕ} (x : BitString b) : ℕ :=
  (List.ofFn x).foldr Nat.bit 0

private theorem testBit_natOfBits {b : ℕ} (x : BitString b) (i : Fin b) :
    (natOfBits x).testBit i = x i := by
  induction b with
  | zero => exact Fin.elim0 i
  | succ b ih =>
    rw [natOfBits, List.ofFn_succ, List.foldr_cons]
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa [natOfBits, Nat.testBit_bit_succ] using ih (fun k => x k.succ) j

private theorem natOfBits_lt {b : ℕ} (x : BitString b) : natOfBits x < 2 ^ b := by
  simpa only [natOfBits, List.length_ofFn] using Nat.foldr_bit_lt (List.ofFn x)

private def finBitEquiv (b : ℕ) : Fin (2 ^ b) ≃ BitString b where
  toFun n i := n.val.testBit i
  invFun x := ⟨natOfBits x, natOfBits_lt x⟩
  left_inv n := Fin.ext (Nat.eq_of_testBit_eq fun k => by
    by_cases hk : k < b
    · exact testBit_natOfBits (fun i : Fin b => n.val.testBit i) ⟨k, hk⟩
    · have h1 : (natOfBits (fun i : Fin b => n.val.testBit i)).testBit k = false :=
        Nat.testBit_lt_two_pow ((natOfBits_lt _).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
      have h2 : n.val.testBit k = false :=
        Nat.testBit_lt_two_pow (n.isLt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
      rw [h1, h2])
  right_inv x := funext fun i => testBit_natOfBits x i

private theorem exists_nat_hashSeedOfNat {b : ℕ} (hb : 1 ≤ b)
    (s : (Fin (b + b - 1) → Bool) × BitString b) :
    ∃ h < 2 ^ (3 * b - 1), hashSeedOfNat b h 0 = s := by
  let bits : BitString (3 * b - 1) := fun k =>
    if hk : k.val < b + b - 1 then s.1 ⟨k.val, hk⟩
    else s.2 ⟨k.val - (b + b - 1), by omega⟩
  refine ⟨natOfBits bits, natOfBits_lt bits, Prod.ext (funext fun t => ?_) (funext fun i => ?_)⟩
  · simpa only [hashSeedOfNat, zero_add, bits, t.isLt, ↓reduceDIte, Fin.eta] using
      testBit_natOfBits bits ⟨t.val, by omega⟩
  · have hnot : ¬ b + b - 1 + i.val < b + b - 1 := by omega
    simpa only [hashSeedOfNat, zero_add, bits, hnot, ↓reduceDIte, Nat.add_sub_cancel_left,
      Fin.eta] using testBit_natOfBits bits ⟨b + b - 1 + i.val, by omega⟩

end SeedFold

section Generator

variable {N : ℕ} (step : Fin N → Bool → Fin N)

/-- `2 ^ hs.length`-step walk driven by coin `0` of each generated block of `blockOfSeeds`. -/
@[expose] def walkOfSeeds (b : ℕ) (hs : List ℕ) (x : ℕ) (u : Fin N) : Fin N :=
  (List.range (2 ^ hs.length)).foldl (fun q r => step q ((blockOfSeeds b hs x r).testBit 0)) u

private theorem walkOfSeeds_nil (b x : ℕ) (u : Fin N) :
    walkOfSeeds step b [] x u = step u (x.testBit 0) := by
  simp only [walkOfSeeds, List.length_nil, pow_zero, List.range_one, List.foldl_cons,
    List.foldl_nil, blockOfSeeds, seedFold]

private theorem walkOfSeeds_cons (b h : ℕ) (hs : List ℕ) (x : ℕ) (u : Fin N) :
    walkOfSeeds step b (h :: hs) x u =
      walkOfSeeds step b hs (toeplitzHashNat b h 0 x) (walkOfSeeds step b hs x u) := by
  unfold walkOfSeeds
  rw [List.length_cons, pow_succ, mul_two, List.range_add, List.foldl_append, List.foldl_map]
  refine (congrArg (List.foldl _ · _) (List.foldl_ext _ _ _ fun _ r hr => ?_)).trans
    (List.foldl_ext _ _ _ fun _ r hr => ?_)
  · rw [blockOfSeeds_cons_lt b h hs x r (List.mem_range.mp hr)]
  · rw [blockOfSeeds_cons_add b h hs x r (List.mem_range.mp hr)]

/-- Number of `b`-bit seeds `x < 2 ^ b` whose generated walk moves `u` to `v`. -/
@[irreducible] def transCount (b : ℕ) (hs : List ℕ) (u v : Fin N) : ℕ :=
  ((List.range (2 ^ b)).filter fun x => decide (walkOfSeeds step b hs x u = v)).length

/-- Unfolding equation for `transCount`. -/
theorem transCount_eq (b : ℕ) (hs : List ℕ) (u v : Fin N) :
    transCount step b hs u v =
      ((List.range (2 ^ b)).filter fun x => decide (walkOfSeeds step b hs x u = v)).length := by
  unfold transCount
  rfl

theorem transCount_le_two_pow (b : ℕ) (hs : List ℕ) (u v : Fin N) :
    transCount step b hs u v ≤ 2 ^ b := by
  rw [transCount_eq]
  simpa only [List.length_range] using List.length_filter_le _ (List.range (2 ^ b))

/-- Empirical transition matrix of the generator with seed list `hs`. -/
@[expose] noncomputable def transMat (b : ℕ) (hs : List ℕ) (u v : Fin N) : ℝ :=
  (transCount step b hs u v : ℝ) / (2 : ℝ) ^ b

/-- Exact 1-step Markov transition matrix of `step`. -/
private noncomputable def stepMat (u v : Fin N) : ℝ :=
  ((if step u false = v then (1 : ℝ) else 0) + (if step u true = v then (1 : ℝ) else 0)) / 2

/-- Exact integer `ℓ¹` squaring discrepancy of extending `hs` by candidate seed `h`. -/
@[expose] def squaringErrNat (b : ℕ) (hs : List ℕ) (h : ℕ) : ℕ :=
  ∑ u : Fin N, ∑ v : Fin N,
    Nat.dist (2 ^ b * transCount step b (h :: hs) u v)
      (∑ w : Fin N, transCount step b hs u w * transCount step b hs w v)

private theorem card_filter_div_two_pow_eq_expect {n : ℕ} (P : (Fin n → Bool) → Prop)
    [DecidablePred P] :
    ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n =
      𝔼 x : Fin n → Bool, if P x then (1 : ℝ) else 0 := by
  rw [Fintype.expect_boole, Finset.dens, NNRat.cast_div, NNRat.cast_natCast,
    NNRat.cast_natCast, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

private theorem transCount_eq_card_bitString {b : ℕ} (hs : List ℕ) (u v : Fin N) :
    transCount step b hs u v =
      (Finset.univ.filter fun x : BitString b =>
        walkOfSeeds step b hs (natOfBits x) u = v).card := by
  have hrange : transCount step b hs u v =
      ((Finset.range (2 ^ b)).filter fun x => walkOfSeeds step b hs x u = v).card := by
    rw [transCount_eq]
    simp [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range]
  rw [hrange, Finset.card_filter, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (finBitEquiv b) _ _ fun n => by
    rw [show natOfBits (finBitEquiv b n) = n.val from congrArg Fin.val ((finBitEquiv b).left_inv n)]

private theorem transMat_eq_dens {b : ℕ} (_hb : 1 ≤ b) (hs : List ℕ) (u v : Fin N) :
    transMat step b hs u v =
      ((Finset.univ.filter fun x : BitString b =>
        walkOfSeeds step b hs (natOfBits x) u = v).dens : ℝ) := by
  rw [transMat, transCount_eq_card_bitString step, card_filter_div_two_pow_eq_expect,
    Fintype.expect_boole]

private theorem transMat_nonneg (b : ℕ) (hs : List ℕ) (u v : Fin N) :
    0 ≤ transMat step b hs u v := by
  unfold transMat
  positivity

private theorem sum_transMat {b : ℕ} (hb : 1 ≤ b) (hs : List ℕ) (u : Fin N) :
    ∑ v : Fin N, transMat step b hs u v = 1 := by
  simp_rw [transMat_eq_dens step hb]
  rw [← Fintype.expect_const (a := (1 : ℝ)) (ι := BitString b)]
  simp only [← Fintype.expect_boole]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem stepMat_nonneg (u v : Fin N) : 0 ≤ stepMat step u v := by
  unfold stepMat
  positivity

private theorem sum_stepMat (u : Fin N) : ∑ v : Fin N, stepMat step u v = 1 := by
  simp only [stepMat, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  norm_num

private theorem transMat_nil {b : ℕ} (hb : 1 ≤ b) (u v : Fin N) :
    transMat step b [] u v = stepMat step u v := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hb)
  rw [transMat_eq_dens step hb, ← Fintype.expect_boole]
  have hwalk (x : BitString (b + 1)) :
      walkOfSeeds step (b + 1) [] (natOfBits x) u = step u (x 0) :=
    (walkOfSeeds_nil step (b + 1) (natOfBits x) u).trans (congrArg (step u) (testBit_natOfBits x 0))
  simp_rw [hwalk]
  rw [Fin.expect_univ_cons_bool]
  simp only [Fin.cons_zero, Fintype.expect_const, stepMat]

/-- Normalized integer squaring discrepancy equals the sum of entrywise matrix differences. -/
private theorem squaringErrNat_div_eq {b : ℕ} (hs : List ℕ) (h : ℕ) :
    (squaringErrNat step b hs h : ℝ) / ((2 : ℝ) ^ b) ^ 2 =
      ∑ u : Fin N, ∑ v : Fin N,
        |transMat step b (h :: hs) u v -
          ∑ w, transMat step b hs u w * transMat step b hs w v| := by
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  simp only [squaringErrNat, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hdist (x y : ℕ) : (Nat.dist x y : ℝ) = |(x : ℝ) - (y : ℝ)| := by
    rcases le_total x y with hxy | hxy
    · rw [Nat.dist_eq_sub_of_le hxy, Nat.cast_sub hxy,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hxy)), neg_sub]
    · rw [Nat.dist_eq_sub_of_le_right hxy, Nat.cast_sub hxy,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hxy))]
  rw [hdist, ← abs_of_pos (pow_pos h2b_pos 2), ← abs_div]
  congr 1
  simp only [transMat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum, sub_div, sq,
    Finset.sum_div]
  congr 1
  · field_simp
  · exact Finset.sum_congr rfl fun w _ => by field_simp

/-- Expected row-`ℓ¹` squaring discrepancy over uniform Toeplitz seeds for a fixed row `u`. -/
private theorem expect_squaring_err_row_le {b : ℕ} (A : Fin N → Fin N → Finset (BitString b))
    (hAsum : ∀ u, ∑ w : Fin N, ((A u w).dens : ℝ) = 1) (u : Fin N) :
    𝔼 s : (Fin (b + b - 1) → Bool) × BitString b,
      ∑ v : Fin N,
        |∑ w : Fin N, ((Finset.univ.filter fun x : BitString b =>
            x ∈ A u w ∧ toeplitzHash s x ∈ A w v).dens : ℝ) -
          ∑ w : Fin N, ((A u w).dens : ℝ) * ((A w v).dens : ℝ)| ≤
      (N : ℝ) / √(Fintype.card (BitString b)) := by
  have hcs_row (w : Fin N) : ∑ v : Fin N, √((A w v).dens : ℝ) ≤ √(N : ℝ) := by
    simpa only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Fintype.card_fin, hAsum w] using
      Real.sum_sqrt_mul_sqrt_le Finset.univ (fun _ : Fin N => zero_le_one)
        (fun v => (by positivity : (0 : ℝ) ≤ ((A w v).dens : ℝ)))
  have hfilt (s : (Fin (b + b - 1) → Bool) × BitString b) (w v : Fin N) :
      (Finset.univ.filter fun x : BitString b => x ∈ A u w ∧ toeplitzHash s x ∈ A w v) =
        (A u w).filter (fun x => toeplitzHash s x ∈ A w v) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  calc 𝔼 s, ∑ v, |∑ w,
        ((Finset.univ.filter fun x => x ∈ A u w ∧ toeplitzHash s x ∈ A w v).dens : ℝ) -
        ∑ w, ((A u w).dens : ℝ) * ((A w v).dens : ℝ)|
      ≤ 𝔼 s, ∑ v, ∑ w, |(((A u w).filter (fun x => toeplitzHash s x ∈ A w v)).dens : ℝ) -
          ((A u w).dens : ℝ) * ((A w v).dens : ℝ)| :=
        Finset.expect_le_expect fun s _ => Finset.sum_le_sum fun v _ => by
          rw [← Finset.sum_sub_distrib]
          simp_rw [hfilt s]
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ w, ∑ v, 𝔼 s, |(((A u w).filter (fun x => toeplitzHash s x ∈ A w v)).dens : ℝ) -
          ((A u w).dens : ℝ) * ((A w v).dens : ℝ)| := by
        simp only [Finset.expect_sum_comm]
        exact Finset.sum_comm
    _ ≤ ∑ w, ∑ v, √(((A u w).dens : ℝ) * ((A w v).dens : ℝ) / Fintype.card (BitString b)) :=
        Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun v _ =>
          isPairwiseIndependentHash_toeplitzHash_bool.expect_abs_dens_filter_apply_mem_sub_le
            (A u w) (A w v)
    _ = (∑ w, √((A u w).dens : ℝ) * ∑ v, √((A w v).dens : ℝ)) /
          √(Fintype.card (BitString b)) := by
        simp only [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    _ ≤ (∑ w, √((A u w).dens : ℝ) * √(N : ℝ)) / √(Fintype.card (BitString b)) := by
        gcongr with w _
        exact hcs_row w
    _ ≤ (N : ℝ) / √(Fintype.card (BitString b)) := by
        rw [← Finset.sum_mul]
        gcongr
        exact (mul_le_mul_of_nonneg_right (hcs_row u) (Real.sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt (Nat.cast_nonneg N))

/-- `walkOfSeeds` at `(h :: hs)` splits through `toeplitzHash s x` when
`hashSeedOfNat b h 0 = s`. -/
private theorem walkOfSeeds_cons_natOfBits {b : ℕ} (hb : 1 ≤ b)
    (hs : List ℕ) {s : (Fin (b + b - 1) → Bool) × BitString b} {h : ℕ}
    (hh_eq : hashSeedOfNat b h 0 = s) (x : BitString b) (u : Fin N) :
    walkOfSeeds step b (h :: hs) (natOfBits x) u =
      walkOfSeeds step b hs (natOfBits (toeplitzHash s x))
        (walkOfSeeds step b hs (natOfBits x) u) := by
  rw [walkOfSeeds_cons]
  have hlow (i : Fin b) :
      (toeplitzHashNat b h 0 (natOfBits x)).testBit i =
        (natOfBits (toeplitzHash s x)).testBit i := by
    rw [testBit_toeplitzHashNat, testBit_natOfBits, hh_eq]
    exact congrArg (toeplitzHash s · i) (funext (testBit_natOfBits x))
  have hblk (x₁ x₂ r : ℕ) (hx : ∀ i : Fin b, x₁.testBit i = x₂.testBit i) :
      ∀ i : Fin b, (blockOfSeeds b hs x₁ r).testBit i = (blockOfSeeds b hs x₂ r).testBit i := by
    induction hs generalizing x₁ x₂ with
    | nil => exact hx
    | cons h' hs ih =>
      simp only [blockOfSeeds_cons]
      split_ifs
      · exact ih _ _ fun i => by simp only [testBit_toeplitzHashNat, funext hx]
      · exact ih _ _ hx
  exact List.foldl_ext _ _ _ fun _ r _ => by rw [hblk _ _ r hlow ⟨0, hb⟩]

/-- **Per-level deterministic hash existence (Nisan 1994)**: for even block width `b = 2 * half`
(`1 ≤ half`), there exists a packed Toeplitz seed `h < 2 ^ (3 * b - 1)` whose exact total `ℓ¹`
squaring discrepancy over all `(u, v) ∈ (Fin N)²` is at most `N² / 2 ^ half`. -/
theorem exists_lt_two_pow_squaringErrNat_le {half : ℕ} (hhalf : 1 ≤ half) (hs : List ℕ) :
    ∃ h < 2 ^ (3 * (2 * half) - 1),
      (squaringErrNat step (2 * half) hs h : ℝ) / ((2 : ℝ) ^ (2 * half)) ^ 2 ≤
        (N : ℝ) ^ 2 / (2 : ℝ) ^ half := by
  set b := 2 * half
  have hb : 1 ≤ b := by omega
  let A (u v : Fin N) : Finset (BitString b) :=
    Finset.univ.filter fun x => walkOfSeeds step b hs (natOfBits x) u = v
  have hAdens (u v : Fin N) : ((A u v).dens : ℝ) = transMat step b hs u v :=
    (transMat_eq_dens step hb hs u v).symm
  have hAsum (u : Fin N) : ∑ w : Fin N, ((A u w).dens : ℝ) = 1 := by
    simpa only [hAdens] using sum_transMat step hb hs u
  have hexp_tot : 𝔼 s : (Fin (b + b - 1) → Bool) × BitString b,
      ∑ u : Fin N, ∑ v : Fin N,
        |∑ w : Fin N, ((Finset.univ.filter fun x : BitString b =>
            x ∈ A u w ∧ toeplitzHash s x ∈ A w v).dens : ℝ) -
          ∑ w : Fin N, ((A u w).dens : ℝ) * ((A w v).dens : ℝ)| ≤
      (N : ℝ) ^ 2 / (2 : ℝ) ^ half := by
    have hsqrt : √(Fintype.card (BitString b) : ℝ) = (2 : ℝ) ^ half := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        show b = half * 2 from mul_comm 2 half, pow_mul]
      exact Real.sqrt_sq (by positivity)
    calc _ = ∑ u : Fin N, 𝔼 s, ∑ v : Fin N,
            |∑ w, ((Finset.univ.filter fun x => x ∈ A u w ∧ toeplitzHash s x ∈ A w v).dens : ℝ) -
              ∑ w, ((A u w).dens : ℝ) * ((A w v).dens : ℝ)| := Finset.expect_sum_comm _ _ _
      _ ≤ ∑ _u : Fin N, (N : ℝ) / √(Fintype.card (BitString b)) :=
          Finset.sum_le_sum fun u _ => expect_squaring_err_row_le A hAsum u
      _ = (N : ℝ) ^ 2 / (2 : ℝ) ^ half := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsqrt, sq,
            mul_div_assoc]
  obtain ⟨s, -, hs_le⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hexp_tot
  obtain ⟨h, hh_lt, hh_eq⟩ := exists_nat_hashSeedOfNat hb s
  refine ⟨h, hh_lt, (le_of_eq ?_).trans hs_le⟩
  have hcons_dens (u v : Fin N) :
      transMat step b (h :: hs) u v =
        ∑ w : Fin N, ((Finset.univ.filter fun x : BitString b =>
          x ∈ A u w ∧ toeplitzHash s x ∈ A w v).dens : ℝ) := by
    rw [transMat_eq_dens step hb]
    simp only [← Fintype.expect_boole, ← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [walkOfSeeds_cons_natOfBits step hb hs hh_eq x u]
    simp [A, ite_and]
  simp only [squaringErrNat_div_eq, hcons_dens, hAdens]

/-- Row-`ℓ¹` telescoping for stochastic matrices: squaring doubles the row-`ℓ¹` error. -/
private theorem rowL1_sq_sub_le (A B : Fin N → Fin N → ℝ)
    (hA0 : ∀ u v, 0 ≤ A u v) (hA1 : ∀ u, ∑ v, A u v = 1)
    (hB0 : ∀ u v, 0 ≤ B u v) (hB1 : ∀ u, ∑ v, B u v = 1)
    {δ : ℝ} (hδ : ∀ u, ∑ v, |A u v - B u v| ≤ δ) (u : Fin N) :
    ∑ v, |∑ w, A u w * A w v - ∑ w, B u w * B w v| ≤ 2 * δ := by
  have hsplit (v : Fin N) :
      |∑ w, A u w * A w v - ∑ w, B u w * B w v| ≤
        ∑ w, |A u w - B u w| * A w v + ∑ w, B u w * |A w v - B w v| := by
    have heq : ∑ w, A u w * A w v - ∑ w, B u w * B w v =
        ∑ w, (A u w - B u w) * A w v + ∑ w, B u w * (A w v - B w v) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Finset.abs_sum_le_sum_abs ..).trans_eq
        (Finset.sum_congr rfl fun w _ => by rw [abs_mul, abs_of_nonneg (hA0 w v)])
    · exact (Finset.abs_sum_le_sum_abs ..).trans_eq
        (Finset.sum_congr rfl fun w _ => by rw [abs_mul, abs_of_nonneg (hB0 u w)])
  calc ∑ v, |∑ w, A u w * A w v - ∑ w, B u w * B w v|
      ≤ (∑ w, |A u w - B u w| * ∑ v, A w v) + (∑ w, B u w * ∑ v, |A w v - B w v|) := by
        refine (Finset.sum_le_sum fun v _ => hsplit v).trans_eq ?_
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_comm (f := fun v w => B u w * _)]
    _ ≤ δ + δ := add_le_add (by simpa only [hA1, mul_one] using hδ u) <|
        (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hδ w) (hB0 u w)).trans_eq
          (by rw [← Finset.sum_mul, hB1 u, one_mul])
    _ = 2 * δ := (two_mul δ).symm

/-- Exact `t`-step walk probability matrix `stepMatPow step t u v`. -/
noncomputable def stepMatPow : ℕ → Fin N → Fin N → ℝ
  | 0, u, v => if u = v then 1 else 0
  | t + 1, u, v => ∑ w, stepMatPow t u w * stepMat step w v

private theorem stepMatPow_add (a b : ℕ) (u v : Fin N) :
    stepMatPow step (a + b) u v = ∑ w, stepMatPow step a u w * stepMatPow step b w v := by
  induction b generalizing v with
  | zero => simp [stepMatPow]
  | succ b ih =>
    rw [← Nat.add_assoc, stepMatPow]
    simp_rw [ih, stepMatPow, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => mul_assoc ..

private theorem stepMatPow_nonneg (t : ℕ) (u v : Fin N) :
    0 ≤ stepMatPow step t u v := by
  induction t generalizing v with
  | zero =>
    simp only [stepMatPow]
    positivity
  | succ t ih =>
    exact Finset.sum_nonneg fun w _ => mul_nonneg (ih w) (stepMat_nonneg step w v)

private theorem sum_stepMatPow (t : ℕ) (u : Fin N) :
    ∑ v, stepMatPow step t u v = 1 := by
  induction t with
  | zero => simp [stepMatPow]
  | succ t ih =>
    simp_rw [stepMatPow]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_stepMat, mul_one]
    exact ih

private theorem stepMatPow_one (u v : Fin N) :
    stepMatPow step 1 u v = stepMat step u v := by
  simp [stepMatPow]

/-- Inductive `ℓ¹` telescoping across a sequence of good seeds `hs`. -/
theorem rowL1_transMat_sub_stepMatPow_le {b : ℕ} (hb : 1 ≤ b) {ε : ℝ} :
    ∀ hs : List ℕ,
      (∀ (j : ℕ) (hj : j < hs.length),
        (squaringErrNat step b (hs.drop (j + 1)) hs[j] : ℝ) / ((2 : ℝ) ^ b) ^ 2 ≤ ε) →
      ∀ u : Fin N, ∑ v : Fin N,
        |transMat step b hs u v - stepMatPow step (2 ^ hs.length) u v| ≤
          ((2 : ℝ) ^ hs.length - 1) * ε
  | [], _, u => by
    simp [stepMatPow_one, transMat_nil step hb]
  | h :: hs, hgood, u => by
    have hih := rowL1_transMat_sub_stepMatPow_le hb hs fun j hj => by
      simpa only [List.drop_succ_cons, List.getElem_cons_succ] using
        hgood (j + 1) (Nat.succ_lt_succ hj)
    have hhead_row : ∑ v : Fin N,
        |transMat step b (h :: hs) u v -
          ∑ w, transMat step b hs u w * transMat step b hs w v| ≤ ε :=
      calc _ ≤ ∑ u', ∑ v, |transMat step b (h :: hs) u' v -
              ∑ w, transMat step b hs u' w * transMat step b hs w v| :=
            Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.mem_univ u)
        _ = (squaringErrNat step b hs h : ℝ) / ((2 : ℝ) ^ b) ^ 2 :=
            (squaringErrNat_div_eq step hs h).symm
        _ ≤ ε := by
            simpa only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero] using
              hgood 0 (Nat.succ_pos _)
    have hsq := rowL1_sq_sub_le (transMat step b hs) (stepMatPow step (2 ^ hs.length))
      (transMat_nonneg step b hs) (sum_transMat step hb hs)
      (stepMatPow_nonneg step _) (sum_stepMatPow step _) hih u
    rw [show 2 ^ (h :: hs).length = 2 ^ hs.length + 2 ^ hs.length by
      rw [List.length_cons, pow_succ, mul_two]]
    calc ∑ v, |transMat step b (h :: hs) u v - stepMatPow step (2 ^ hs.length + 2 ^ hs.length) u v|
        ≤ ∑ v, |transMat step b (h :: hs) u v -
              ∑ w, transMat step b hs u w * transMat step b hs w v| +
          ∑ v, |∑ w, transMat step b hs u w * transMat step b hs w v -
              ∑ w, stepMatPow step (2 ^ hs.length) u w * stepMatPow step (2 ^ hs.length) w v| := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun v _ => ?_
          rw [stepMatPow_add]
          exact abs_sub_le _ _ _
      _ ≤ ε + 2 * (((2 : ℝ) ^ hs.length - 1) * ε) := add_le_add hhead_row hsq
      _ = ((2 : ℝ) ^ (h :: hs).length - 1) * ε := by
          rw [List.length_cons, pow_succ]
          ring

private theorem stepMatPow_eq_card_coins (t : ℕ) (u v : Fin N) :
    stepMatPow step t u v =
      ((Finset.univ.filter fun cs : Fin t → Bool =>
        (List.ofFn cs).foldl step u = v).card : ℝ) / (2 : ℝ) ^ t := by
  rw [card_filter_div_two_pow_eq_expect]
  induction t generalizing v with
  | zero => simp [stepMatPow]
  | succ t ih =>
    have hstep (cs : Fin t → Bool) (b : Bool) :
        (List.ofFn (Fin.snoc cs b)).foldl step u = step ((List.ofFn cs).foldl step u) b := by
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
        List.foldl_nil, Fin.snoc_last]
      simp only [Fin.snoc_castSucc]
    rw [← Fintype.expect_fin_snoc]
    simp only [hstep, Fintype.expect_bool, stepMatPow, ih]
    change _ = 𝔼 cs : Fin t → Bool, stepMat step ((List.ofFn cs).foldl step u) v
    have hsplit (cs : Fin t → Bool) :
        stepMat step ((List.ofFn cs).foldl step u) v =
          ∑ w : Fin N, (if (List.ofFn cs).foldl step u = w then (1 : ℝ) else 0) *
            stepMat step w v := by
      simp [ite_mul]
    simp_rw [hsplit, Finset.expect_sum_comm, Finset.expect_mul]

end Generator

/-! ### 2. Compact coin successor and acceptance probability equivalence -/

section CoinStep

open MultiTapePTM.ConfigurationGraph

variable {k : ℕ} {State : Type} [Fintype State]

/-- Total 1-step transition on `Fin (vertexBound (radix D w.length))` for input `w`. -/
@[expose] noncomputable def compactCoinStep (M : MultiTapePTM k Bool State) (D : ℕ) (w : List Bool)
    (u : Fin (vertexBound (k := k) (radix D w.length))) (bit : Bool) :
    Fin (vertexBound (k := k) (radix D w.length)) :=
  ⟨coinSuccID M (radix D w.length) w.length u.val
      w[queryIndex (k := k) (radix D w.length) u.val]? bit,
    coinSuccID_lt M (radix_pos D w.length) _ _ _ _⟩

/-- Initial configuration vertex inside `Fin (vertexBound (radix (radixExponent State c) w.length))`
for a space-bounded machine `M`. -/
@[expose] noncomputable def compactStartVertex (M : MultiTapePTM k Bool State) (c : ℕ)
    {w : List Bool} (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) :
    Fin (vertexBound (k := k) (radix (radixExponent State c) w.length)) :=
  ⟨startID M.toNTM (radix (radixExponent State c) w.length), by
    rw [← vertexID_init M.toNTM (radix (radixExponent State c) w.length) w]
    exact vertexID_lt (fits_of_runsInSpace c hs .refl)⟩

omit [Fintype State] in
/-- Any coin replay from `initView w` stays reachable under `M.toNTM.ViewStep`. -/
private theorem foldl_viewCoinStep_reachable (M : MultiTapePTM k Bool State) (w l : List Bool) :
    Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w)
      (l.foldl M.viewCoinStep (M.toNTM.initView w)) := by
  induction l using List.reverseRecOn with
  | nil => exact .refl
  | append_singleton l b ih =>
    simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using
      ih.tail (M.viewStep_toNTM_iff.mpr ⟨b, rfl⟩)

private theorem foldl_compactCoinStep_eq_vertexID (M : MultiTapePTM k Bool State) (c : ℕ)
    {w : List Bool} (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)))
    (cs : List Bool) :
    (cs.foldl (compactCoinStep M (radixExponent State c) w) (compactStartVertex M c hs)).val =
      vertexID (radix (radixExponent State c) w.length)
        (cs.foldl M.viewCoinStep (M.toNTM.initView w)) := by
  induction cs using List.reverseRecOn with
  | nil => exact (vertexID_init M.toNTM _ w).symm
  | append_singleton l bit ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, compactCoinStep, ih]
    have hreach := foldl_viewCoinStep_reachable M w l
    have hreach' := hreach.tail (M.viewStep_toNTM_iff.mpr ⟨bit, rfl⟩)
    have hfitA := fits_of_runsInSpace c hs hreach
    have hfitB := fits_of_runsInSpace c hs hreach'
    have hinput : (l.foldl M.viewCoinStep (M.toNTM.initView w)).input = w :=
      input_of_reachable hreach
    simpa only [hinput] using coinSuccID_vertexID M bit hfitA hfitB

/-- The exact `t`-step Markov probability of landing on an accepting compact vertex equals
`M.acceptCoins w t / 2 ^ t`. -/
theorem sum_bad_stepMatPow_eq_acceptCoins_div (M : MultiTapePTM k Bool State) (c : ℕ)
    {w : List Bool} (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) (t : ℕ) :
    ∑ v : Fin (vertexBound (k := k) (radix (radixExponent State c) w.length)),
        (if bad (k := k) (State := State) (radix (radixExponent State c) w.length) w.length v.val =
            true then
          stepMatPow (compactCoinStep M (radixExponent State c) w) t
            (compactStartVertex M c hs) v else 0) =
      (M.acceptCoins w t : ℝ) / (2 : ℝ) ^ t := by
  classical
  set D := radixExponent State c
  let B := radix D w.length
  let u₀ := compactStartVertex M c hs
  simp_rw [stepMatPow_eq_card_coins]
  rw [← Finset.sum_filter, ← Finset.sum_div, ← Nat.cast_sum]
  congr 1
  exact_mod_cast (by
    rw [Finset.sum_card_fiberwise_eq_card_filter, MultiTapePTM.acceptCoins]
    refine congrArg Finset.card (Finset.filter_congr fun cs _ => ?_)
    have hreach := foldl_viewCoinStep_reachable M w (List.ofFn cs)
    have hbad := bad_vertexID (fits_of_runsInSpace c hs hreach)
    rw [congrArg List.length (input_of_reachable hreach)] at hbad
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      foldl_compactCoinStep_eq_vertexID M c hs (List.ofFn cs), hbad]
    exact (MultiTapePTM.stepCoins_accepts_iff_foldl_viewCoinStep (machine := M)
      (input := w) (coins := List.ofFn cs)).symm)

end CoinStep

end Cslib.Complexity.NisanSC
