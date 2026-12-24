/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Security
public import CslibFrontier.Languages.Probabilistic.UniformNat.ModIndex
import CslibFrontier.Computability.Probabilistic.CoinTape.Bounds
import CslibFrontier.Computability.Probabilistic.UniformNat.ModIndex
import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Size
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.EncLen

/-!
# Exact hybrid loss for Gentry Theorem 4, modular index sampling, and overhead bounds

`CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Security` proves IND-CPA security of the
depth-budgeted leveled scheme `scheme D budget` via `leveledAdversary`, which samples link and
secret-bit coordinates from power-of-two ranges `dyadicSize (2 * budget n)` and
`dyadicSize (capacity n)` and therefore incurs a constant-factor dyadic rounding loss
`4 * dyadicSize (2 * budget n) * dyadicSize (capacity n)`, which is at most
`16 * (2 * budget n + 1) * (capacity n + 1)`.

This module formalizes the two remaining quantitative refinements noted in Issue #1104 (Item 3)
motivated by [Gentry2009, Section 2, Theorem 4, p. 171], up to a constant factor in the loss and
without the theorem's running-time clause:

1. **Idealized `(2 * budget n) * (capacity n)` hybrid loss and strict-PPT `sampleModNat` bridge**:
   * `Scheme.exactKeyChainHybridGame`, `Scheme.exactLinkAdversary`, and
     `Leveled.exactLeveledAdversary` are **idealized non-dyadic intermediate PMF reductions** that
     sample via `ProbComp.uniform` over `Fin 3`, `Fin (depth n)`, and `Fin (capacity n)`. They are
     **not strict-PPT** (`¬ IsPPT` at non-power-of-two ranges, and inadmissible in
     `Encryption.INDCPA`), so `Scheme.publicKeyChainHybrid_advantage_exactLinkAdversary`,
     `Leveled.advantage_scheme_le_exactLinkAdversary_add_zeroLinkAdversary`,
     `Leveled.gap_exactLeveledAdversary`, and `Leveled.advantage_scheme_eq_exactLeveledAdversary`
     are intermediate probability-identity steps rather than a strict-PPT formalization of
     [Gentry2009, Section 2, Theorem 4, p. 171]. For strict-PPT concrete IND-CPA reductions, see
     `Leveled.advantage_scheme_le_modLeveledAdversary` below and
     `Leveled.advantage_scheme_le_flatLeveledAdversary` (in
     `CslibFrontier.Crypto.Computational.Homomorphic.Leveled.FlatSecurity`).
   * `Scheme.dyadicExactLinkAdversary` and `Leveled.dyadicExactLeveledAdversary` gate
     `Scheme.exactLinkAdversary` and `Leveled.exactLeveledAdversary` behind exact dyadic acceptance
     coins (`sampleDyadicCoin`). Cancelling the non-power-of-two denominators (at the cost of
     re-introducing the `dyadicSize` loss factor) makes those dyadic-gated wrappers uniform
     strict-PPT (`Scheme.isPPT_dyadicExactLinkAdversary`,
     `Leveled.isPPT_dyadicExactLeveledAdversary`), whereas the unattenuated `exactLinkAdversary`
     and `exactLeveledAdversary` themselves are not `IsPPT`.
   * `Scheme.modLinkAdversary` and `Leveled.modLeveledAdversary` replace exact finite-range index
     sampling by strict-PPT modular sampling via `ProbComp.sampleModNat`, certified uniform strict
     PPT (`Scheme.isPPT_modLinkAdversary`, `Leveled.isPPT_modLeveledAdversary`). When every
     supported base secret key has length at most `capacity n`, the certified dyadic reductions
     `Scheme.linkAdversary` and `Leveled.leveledAdversary` match the exact reductions' acceptance
     probabilities in both worlds up to the exact scaling factors. When `0 < budget n`,
     `0 < capacity n` and all supported base secret keys share one length at most `capacity n`,
     the modular bound multiplies the exact loss factor by the sum of the base advantage and a
     statistical tail (`Leveled.advantage_scheme_le_modLeveledAdversary`). With `2 * n` coins per
     sample that tail is at most `2 / 2 ^ n` when also `3 + 2 * budget n + capacity n ≤ 2 ^ n`
     (`Leveled.advantage_scheme_le_modLeveledAdversary_two_mul`).

2. **Explicit polynomial artifact-length and saved-state bounds, and coin-count formulas**:
   * `Leveled.publicKeyLengthBound` and
     `Leveled.length_encPublicKey_support_publicKeyChainHybrid_le` bound the bit length of every
     serialized public key passed to `adversary.choose` in terms of the chain depth `2 * budget n`,
     secret width `width`, and base key/ciphertext lengths.
   * `Scheme.linkStateLengthBound` and `Scheme.length_activeLinkState_le` bound the bit length of
     every active reduction state saved by `Scheme.chooseLinkAt`.
   * `Leveled.exists_leveledAdversary_overhead` packages polynomial length bounds and seeded
     replay laws for the base scheme's `keyGen`/`encrypt` and for `adversary`'s two stages at the
     leveled public-key and ciphertext sizes, polynomial boundedness of the coin-count formulas
     `Leveled.leveledChooseCoinBudget` and `Leveled.leveledGuessCoinBudget`, and strict-PPT
     certificates for `leveledAdversary` and `modLeveledAdversary`. It contains no replay law for
     `leveledAdversary` itself and no running-time comparison with `adversary`.

## Main definitions

* `Cslib.Crypto.Homomorphic.Scheme.exactKeyChainHybridGame`: exact uniform
  `Fin depth × Fin capacity` key-chain hybrid game.
* `Cslib.Crypto.Homomorphic.Scheme.exactLinkAdversary`: idealized non-dyadic two-stage key-chain
  PMF reduction (not strict-PPT).
* `Cslib.Crypto.Homomorphic.Scheme.dyadicExactLinkAdversary`: dyadic-coin-gated strict-PPT wrapper
  of `exactLinkAdversary`.
* `Cslib.Crypto.Homomorphic.Scheme.modLinkAdversary`: strict-PPT `sampleModNat` key-chain reduction.
* `Cslib.Crypto.Homomorphic.Scheme.linkStateLengthBound`: explicit upper bound on active link-state
  length.
* `Cslib.Crypto.Homomorphic.Leveled.exactLeveledAdversary`: idealized non-dyadic unified leveled
  PMF reduction (not strict-PPT).
* `Cslib.Crypto.Homomorphic.Leveled.dyadicExactLeveledAdversary`: dyadic-coin-gated strict-PPT
  wrapper of `exactLeveledAdversary`.
* `Cslib.Crypto.Homomorphic.Leveled.modLeveledAdversary`: strict-PPT `sampleModNat` unified leveled
  reduction.
* `Cslib.Crypto.Homomorphic.Leveled.publicKeyLengthBound`: explicit upper bound on serialized
  leveled public-key length.
* `Cslib.Crypto.Homomorphic.Leveled.leveledChooseCoinBudget`,
  `Cslib.Crypto.Homomorphic.Leveled.leveledGuessCoinBudget`: coin-count formulas for the two
  stages of `leveledAdversary`, proved polynomially bounded here.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.publicKeyChainHybrid_advantage_exactLinkAdversary`: intermediate
  key-chain probability identity with factor `(depth n : ℝ≥0) * capacity n` via the idealized
  non-PPT `exactLinkAdversary`.
* `Cslib.Crypto.Homomorphic.Scheme.isPPT_dyadicExactLinkAdversary`: uniform strict-PPT certificate
  for `dyadicExactLinkAdversary`.
* `Cslib.Crypto.Homomorphic.Scheme.isPPT_modLinkAdversary`,
  `Cslib.Crypto.Homomorphic.Scheme.publicKeyChainHybrid_advantage_le_modLinkAdversary`: strict-PPT
  modular key-chain reduction and concrete advantage bound.
* `Cslib.Crypto.Homomorphic.Leveled.advantage_scheme_eq_exactLeveledAdversary`: intermediate
  probability-identity step with factor `3 * (2 * budget n : ℝ≥0) * capacity n` via the idealized
  non-PPT `exactLeveledAdversary` (inadmissible in `Encryption.INDCPA`; see
  `advantage_scheme_le_modLeveledAdversary` and
  `FlatSecurity.advantage_scheme_le_flatLeveledAdversary` for strict-PPT reductions).
* `Cslib.Crypto.Homomorphic.Leveled.isPPT_dyadicExactLeveledAdversary`: uniform strict-PPT
  certificate for `dyadicExactLeveledAdversary`.
* `Cslib.Crypto.Homomorphic.Leveled.isPPT_modLeveledAdversary`,
  `Cslib.Crypto.Homomorphic.Leveled.advantage_scheme_le_modLeveledAdversary`,
  `Cslib.Crypto.Homomorphic.Leveled.advantage_scheme_le_modLeveledAdversary_two_mul`: strict-PPT
  modular leveled reduction, whose bound multiplies the loss factor by the sum of the base
  advantage and a statistical tail (`2 / 2 ^ n` in the `2 * n`-coin specialization).
* `Cslib.Crypto.Homomorphic.Leveled.length_encPublicKey_support_publicKeyChainHybrid_le`,
  `Cslib.Crypto.Homomorphic.Leveled.exists_leveledAdversary_overhead`: explicit polynomial
  artifact-length bounds, component replay laws, polynomially bounded coin-count formulas and
  strict-PPT certificates for `leveledAdversary` and `modLeveledAdversary`.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Section 2, Theorem 4][Gentry2009]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Section 11.2][BonehShoup2023]
-/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.Scheme

open ProbComp Probability Turing.MultiTapeTM
open scoped NNReal Cslib.Probability.PMF Encryption

variable (E : Scheme)

/-! ### Exact uniform-index key-chain hybrids and reduction -/

/-- Telescope the bit hybrids of one link over `Fin capacity` without dyadic rounding. -/
theorem publicKeyLinkHybrid_exact_gap (n beforeCount afterCount width capacity : ℕ)
    [NeZero capacity]
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity)
    (test : (List (List Bool) × List (List (List Bool))) → ProbComp Bool) :
    (Game.succProbability (ProbComp.eval
      (E.publicKeyChainHybrid n (beforeCount + afterCount + 1) (beforeCount + 1) >>= test)) : ℝ) -
      Game.succProbability (ProbComp.eval
        (E.publicKeyChainHybrid n (beforeCount + afterCount + 1) beforeCount >>= test)) =
      (capacity : ℝ) *
        (Game.succProbability ((PMF.uniformOfFintype (Fin capacity)).bind
          (fun j => if j.val < width then ProbComp.eval
            (E.publicKeyLinkHybrid n beforeCount afterCount j.val >>= test) else PMF.pure false)) -
        Game.succProbability ((PMF.uniformOfFintype (Fin capacity)).bind
          (fun j => if j.val < width then ProbComp.eval
            (E.publicKeyLinkHybrid n beforeCount afterCount (j.val + 1) >>= test)
            else PMF.pure false))) := by
  simpa only [ProbComp.eval_bind, E.eval_publicKeyLinkHybrid_zero,
    E.eval_publicKeyLinkHybrid_length n beforeCount afterCount width hwidth] using
    Game.succProbability_hybrid_average
      (fun j => ProbComp.eval (E.publicKeyLinkHybrid n beforeCount afterCount j >>= test))
      width capacity hcapacity

/-- Average reverse link indices in `Fin depth` and forward bit indices in `Fin capacity` when
both ranges are positive; otherwise reject in both worlds. -/
noncomputable def exactKeyChainHybridGame (n depth width capacity : ℕ)
    (test : (List (List Bool) × List (List (List Bool))) → ProbComp Bool) (bit : Bool) : Game :=
  if h : 0 < depth ∧ 0 < capacity then
    have : NeZero depth := ⟨h.1.ne'⟩
    have : NeZero capacity := ⟨h.2.ne'⟩
    do
      let i ← PMF.uniformOfFintype (Fin depth)
      let j ← PMF.uniformOfFintype (Fin capacity)
      if j.val < width then
        ProbComp.eval (E.publicKeyLinkHybrid n (depth - i.val - 1) i.val
          (j.val + if bit then 1 else 0) >>= test)
      else pure false
  else pure false

/-- The real-to-zero public-key gap equals `(depth : ℝ) * capacity` times the signed gap of
`exactKeyChainHybridGame`, with no dyadic rounding factor. -/
theorem publicKeyChainHybrid_exact_gap (n depth width capacity : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity)
    (test : (List (List Bool) × List (List (List Bool))) → ProbComp Bool) :
    (Game.succProbability (ProbComp.eval (E.publicKeyChainHybrid n depth depth >>= test)) : ℝ) -
      Game.succProbability (ProbComp.eval (E.publicKeyChainHybrid n depth 0 >>= test)) =
      (depth : ℝ) * capacity *
        (Game.succProbability (E.exactKeyChainHybridGame n depth width capacity test false) -
          Game.succProbability (E.exactKeyChainHybridGame n depth width capacity test true)) := by
  by_cases hpos : 0 < depth ∧ 0 < capacity
  · have : NeZero depth := ⟨hpos.1.ne'⟩
    have : NeZero capacity := ⟨hpos.2.ne'⟩
    let games := fun i => ProbComp.eval (E.publicKeyChainHybrid n depth (depth - i) >>= test)
    let original := fun i => (PMF.uniformOfFintype (Fin capacity)).bind
      (fun j => if j.val < width then ProbComp.eval
        (E.publicKeyLinkHybrid n (depth - i - 1) i j.val >>= test) else PMF.pure false)
    let replacement := fun i => (PMF.uniformOfFintype (Fin capacity)).bind
      (fun j => if j.val < width then ProbComp.eval
        (E.publicKeyLinkHybrid n (depth - i - 1) i (j.val + 1) >>= test) else PMF.pure false)
    have hstep (i : ℕ) (hi : i < depth) :
        (Game.succProbability (games i) : ℝ) - Game.succProbability (games (i + 1)) =
          (capacity : ℝ) *
            (Game.succProbability (original i) - Game.succProbability (replacement i)) := by
      have h := E.publicKeyLinkHybrid_exact_gap n (depth - i - 1) i width capacity
        hwidth hcapacity test
      have h1 : depth - i - 1 + i + 1 = depth := by omega
      have h2 : depth - i - 1 + 1 = depth - i := by omega
      rw [h1, h2] at h
      simpa only [games, original, replacement, Nat.sub_sub] using h
    have h := Game.succProbability_hybrid_reduction games original replacement
      depth depth le_rfl capacity hstep
    simp only [Fin.is_lt, ↓reduceIte, games, Nat.sub_zero, Nat.sub_self] at h
    have hworld (b : Bool) : E.exactKeyChainHybridGame n depth width capacity test b =
        (PMF.uniformOfFintype (Fin depth)).bind (if b then fun i : Fin depth => replacement i.val
          else fun i : Fin depth => original i.val) := by
      cases b <;> simp only [exactKeyChainHybridGame, dite_eq_left_of_eq_true (eq_true hpos),
        Bool.false_eq_true, ↓reduceIte, original, replacement, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, Nat.add_zero]
    simpa only [hworld, Bool.false_eq_true, ↓reduceIte] using h
  · simp only [exactKeyChainHybridGame, dite_eq_right_of_eq_false (eq_false hpos),
      PMF.monad_pure_eq_pure, sub_self, mul_zero]
    rcases Nat.eq_zero_or_pos depth with rfl | _
    · simp
    · obtain rfl : width = 0 := by omega
      have hempty : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2 = [] :=
        fun keys hkeys => List.length_eq_zero_iff.mp (hwidth keys hkeys)
      rw [ProbComp.eval_bind, E.eval_publicKeyChainHybrid_of_secret_empty n depth depth hempty,
        ← ProbComp.eval_bind, sub_self]

/-- Idealized non-dyadic intermediate PMF reduction (not strict-PPT at non-power-of-two ranges, and
inadmissible in `Encryption.INDCPA`): two-stage base reduction that samples the reverse link
coordinate uniformly from `Fin (depth n)` and the bit coordinate uniformly from `Fin (capacity n)`
when both bounds are positive. Only its dyadic-attenuated wrapper `dyadicExactLinkAdversary`
(`isPPT_dyadicExactLinkAdversary`, which re-introduces the `dyadicSize` loss factor matching
`Scheme.linkAdversary`) and its modular counterpart `modLinkAdversary` (`isPPT_modLinkAdversary`,
`publicKeyChainHybrid_advantage_le_modLinkAdversary`) are strict-PPT. -/
noncomputable def exactLinkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) :
    Encryption.Adversary where
  choose n pk :=
    if h : 0 < depth n ∧ 0 < capacity n then
      have : NeZero (depth n) := ⟨h.1.ne'⟩
      have : NeZero (capacity n) := ⟨h.2.ne'⟩
      do
        let reverseIndex ← ProbComp.uniform (Fin (depth n))
        let bitIndex ← ProbComp.uniform (Fin (capacity n))
        E.chooseLinkAt n (depth n - reverseIndex.val - 1) reverseIndex.val bitIndex.val pk
    else pure rejectLinkChoice
  guess := E.guessLink test

/-- `exactLinkAdversary` realizes `exactKeyChainHybridGame` at each challenge bit. -/
theorem eval_exactLinkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n width : ℕ) (bit : Bool)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.exactLinkAdversary depth capacity test) bit n) =
        E.exactKeyChainHybridGame n (depth n) width (capacity n) (test n) bit := by
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · have : NeZero (depth n) := ⟨hpos.1.ne'⟩
    have : NeZero (capacity n) := ⟨hpos.2.ne'⟩
    simp only [Encryption.game, Encryption.gameOn, exactLinkAdversary, exactKeyChainHybridGame,
      dite_eq_left_of_eq_true (eq_true hpos), ↓reduceIte, bind_assoc, ProbComp.eval_uniform,
      pmf_norm]
    peel_binds i j
    simpa only [Encryption.game, Encryption.gameOn, ↓reduceIte,
      linkAdversaryAt, ProbComp.eval_bind, PMF.monad_pure_eq_pure] using
      E.eval_linkAdversaryAt (fun _ => depth n - i.val - 1) (fun _ => i.val)
        (fun _ => j.val) test n width bit hwidth
  · simp only [Encryption.game, Encryption.gameOn, exactLinkAdversary, exactKeyChainHybridGame,
      dite_eq_right_of_eq_false (eq_false hpos), ↓reduceIte, rejectLinkChoice, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, guessLink_reject, PMF.bind_const, PMF.monad_pure_eq_pure]

private theorem eval_bind_sampleDyadicCoin_uniform {α : Type} (m : ℕ)
    (f : ℕ → ProbComp α) (fallback : α) :
    ProbComp.eval (do
      let keep ← sampleDyadicCoin m m
      if keep then
        if h : 0 < m then
          have : NeZero m := ⟨h.ne'⟩
          let i ← ProbComp.uniform (Fin m)
          f i.val
        else pure fallback
      else pure fallback) =
    ProbComp.eval (do
      let i ← sampleDyadicIndex m
      if i < m then f i else pure fallback) := by
  by_cases hm : 0 < m
  · have : NeZero m := ⟨hm.ne'⟩
    have : NeZero (dyadicSize m) := ⟨(dyadicSize_pos m).ne'⟩
    have hle : m ≤ dyadicSize m := (lt_dyadicSize m).le
    have hmne : (m : ENNReal) ≠ 0 := by exact_mod_cast hm.ne'
    ext a
    simp only [sampleDyadicCoin, bind_assoc, pure_bind, ProbComp.eval_bind,
      eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def, hm, ↓reduceDIte, PMF.bind_apply,
      PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype, ← Finset.mul_sum]
    congr 1
    have hL : (∑ k : Fin (dyadicSize m),
        ProbComp.eval (if decide (k.val < m) = true then
          (ProbComp.uniform (Fin m) >>= fun i => f i.val) else pure fallback) a) =
        (∑ i : Fin m, ProbComp.eval (f i.val) a) +
          ((dyadicSize m - m : ℕ) : ENNReal) * PMF.pure fallback a := by
      have hsplit := sum_fin_dyadic_split hle
        (fun _ : Fin m => (m : ENNReal)⁻¹ * ∑ i : Fin m, ProbComp.eval (f i.val) a)
        (PMF.pure fallback a)
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hmne (ENNReal.natCast_ne_top m), one_mul] at hsplit
      rw [← hsplit]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.val < m <;>
        simp only [hk, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
          ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply,
          PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype, ← Finset.mul_sum]
    have hR : (∑ k : Fin (dyadicSize m),
        ProbComp.eval (if k.val < m then f k.val else pure fallback) a) =
        (∑ i : Fin m, ProbComp.eval (f i.val) a) +
          ((dyadicSize m - m : ℕ) : ENNReal) * PMF.pure fallback a := by
      rw [← sum_fin_dyadic_split hle (fun i : Fin m => ProbComp.eval (f i.val) a)
        (PMF.pure fallback a)]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.val < m <;> simp only [hk, ↓reduceIte, ↓reduceDIte, ProbComp.eval_pure]
    exact hL.trans hR.symm
  · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm
    simp only [sampleDyadicCoin, Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
      ↓reduceDIte, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

private theorem eval_bind_dyadicCoin_push {α : Type} (m : ℕ) (g : ProbComp Bool)
    (body : ℕ → ProbComp α) (fallback : α) :
    ProbComp.eval (do
      let k₁ ← sampleDyadicCoin m m
      let k₂ ← g
      if k₁ && k₂ then
        if h : 0 < m then
          have : NeZero m := ⟨h.ne'⟩
          let i ← ProbComp.uniform (Fin m)
          body i.val
        else pure fallback
      else pure fallback) =
    ProbComp.eval (do
      let i ← sampleDyadicIndex m
      if i < m then do
        let k₂ ← g
        if k₂ then body i else pure fallback
      else pure fallback) := by
  rw [← eval_bind_sampleDyadicCoin_uniform m
    (fun i => do let k₂ ← g; if k₂ then body i else pure fallback) fallback]
  simp only [ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun k₁ => ?_)
  cases k₁
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]
  · by_cases hm : 0 < m
    · have : NeZero m := ⟨hm.ne'⟩
      simp only [Bool.true_and, hm, ↓reduceIte, ↓reduceDIte, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      pmf_swap with k₂
      cases k₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_const]
    · simp only [Bool.true_and, hm, ↓reduceIte, ↓reduceDIte, ProbComp.eval_pure, ite_self,
        PMF.bind_const]

private theorem eval_bind_two_dyadicCoins_uniform {α : Type} (d c : ℕ)
    (f : ℕ → ℕ → ProbComp α) (fallback : α) :
    ProbComp.eval (do
      let keepD ← sampleDyadicCoin d d
      let keepC ← sampleDyadicCoin c c
      if keepD && keepC then
        if h : 0 < d ∧ 0 < c then
          have : NeZero d := ⟨h.1.ne'⟩
          have : NeZero c := ⟨h.2.ne'⟩
          let i ← ProbComp.uniform (Fin d)
          let j ← ProbComp.uniform (Fin c)
          f i.val j.val
        else pure fallback
      else pure fallback) =
    ProbComp.eval (do
      let i ← sampleDyadicIndex d
      let j ← sampleDyadicIndex c
      if i < d then
        if j < c then f i j else pure fallback
      else pure fallback) := by
  have h1 := eval_bind_dyadicCoin_push d (sampleDyadicCoin c c)
    (fun i => if hc : 0 < c then
      have : NeZero c := ⟨hc.ne'⟩
      do let j ← ProbComp.uniform (Fin c); f i j.val
    else pure fallback) fallback
  refine Eq.trans ?_ (h1.trans ?_)
  · simp only [ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun kd => congrArg (PMF.bind _) (funext fun kc => ?_))
    cases kd <;> cases kc <;> by_cases hd : 0 < d <;>
      simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, hd, true_and, false_and,
        ↓reduceIte, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    have : NeZero d := ⟨hd.ne'⟩
    by_cases hc : 0 < c
    · have : NeZero c := ⟨hc.ne'⟩
      simp only [hc, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_uniform]
    · simp only [hc, ↓reduceDIte, ProbComp.eval_pure, PMF.bind_const]
  · simp only [ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun i => ?_)
    by_cases hi : i < d
    · simpa only [hi, ↓reduceIte, ProbComp.eval_bind] using
        eval_bind_sampleDyadicCoin_uniform c (f i) fallback
    · simp only [hi, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]

/-- Dyadic-padded wrapper of `exactLinkAdversary`: draws exact dyadic acceptance coins with
probabilities `depth n / dyadicSize (depth n)` and `capacity n / dyadicSize (capacity n)`, runs
`exactLinkAdversary` when both accept, and outputs `rejectLinkChoice` otherwise. -/
noncomputable def dyadicExactLinkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) :
    Encryption.Adversary where
  choose n pk := do
    let keepDepth ← sampleDyadicCoin (depth n) (depth n)
    let keepCap ← sampleDyadicCoin (capacity n) (capacity n)
    if keepDepth && keepCap then
      (E.exactLinkAdversary depth capacity test).choose n pk
    else pure rejectLinkChoice
  guess := (E.exactLinkAdversary depth capacity test).guess

private theorem eval_dyadicExactLinkAdversary_choose (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n : ℕ) (pk : List Bool) :
    ProbComp.eval ((E.dyadicExactLinkAdversary depth capacity test).choose n pk) =
      ProbComp.eval (do
        let reverseIndex ← sampleDyadicIndex (depth n)
        let bitIndex ← sampleDyadicIndex (capacity n)
        if reverseIndex < depth n then
          if bitIndex < capacity n then
            E.chooseLinkAt n (depth n - reverseIndex - 1) reverseIndex bitIndex pk
          else pure rejectLinkChoice
        else pure rejectLinkChoice) :=
  eval_bind_two_dyadicCoins_uniform (depth n) (capacity n)
    (fun i j => E.chooseLinkAt n (depth n - i - 1) i j pk) rejectLinkChoice

/-- `dyadicExactLinkAdversary` is uniform strict PPT whenever `E.keyGen`, `E.encrypt`, `test`,
`depth`, and `capacity` are. -/
theorem isPPT_dyadicExactLinkAdversary {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool}
    (htest : IsPPTOn
      (encProd encUnary (encProd (encList encBits) (encList (encList encBits)))) encBool
      (fun (n, artifact) => test n artifact))
    {depth capacity : ℕ → ℕ}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    (E.dyadicExactLinkAdversary depth capacity test).IsPPT := by
  constructor
  · have _ : IsPPTOn (encProd (encProd (encProd encUnary encBits) encUnary) encUnary)
        (Encryption.encChoiceOut encBool)
        (fun p : ((ℕ × List Bool) × ℕ) × ℕ => E.chooseLinkAt p.1.1.1
          (depth p.1.1.1 - p.1.2 - 1) p.1.2 p.2 p.1.1.2) := by
      apply isPPTOn_chooseLinkAt hkeyGen <;> realize_ppt
    exact (by realize_ppt [rejectLinkChoice] :
        IsPPT (Encryption.encChoiceOut encBool) fun n pk => do
      let reverseIndex ← sampleDyadicIndex (depth n)
      let bitIndex ← sampleDyadicIndex (capacity n)
      if reverseIndex < depth n then
        if bitIndex < capacity n then
          E.chooseLinkAt n (depth n - reverseIndex - 1) reverseIndex bitIndex pk
        else pure rejectLinkChoice
      else pure rejectLinkChoice).congr fun n pk =>
      (E.eval_dyadicExactLinkAdversary_choose depth capacity test n pk).symm
  · exact isPPTOn_guessLink hencrypt htest (by realize_ppt) (by realize_ppt) (by realize_ppt)

private theorem succProbability_dyadicCoin_gate (bound : ℕ) (g : Game) :
    (dyadicSize bound : ℝ) *
      Game.succProbability ((ProbComp.eval (sampleDyadicCoin bound bound)).bind fun keep =>
        if keep then g else PMF.pure false) =
      (bound : ℝ) * Game.succProbability g := by
  have hpos : (dyadicSize bound : ℝ) ≠ 0 := by exact_mod_cast (dyadicSize_pos bound).ne'
  have hmin : min (dyadicSize bound) bound = bound := Nat.min_eq_right (lt_dyadicSize bound).le
  rw [Game.coe_succProbability, Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, PMF.pure_apply, Bool.true_eq_false,
    ENNReal.toReal_zero, mul_zero, add_zero, eval_sampleDyadicCoin_true_toReal, hmin,
    Game.coe_succProbability]
  rw [← mul_assoc, mul_div_cancel₀ _ hpos]

private theorem succProbability_linkAdversary_eq_exactLinkAdversary
    (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n : ℕ) (bit : Bool)
    (hcap : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length ≤ capacity n) :
    (dyadicSize (depth n) : ℝ) * dyadicSize (capacity n) *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.linkAdversary depth capacity test) bit n)) =
    (depth n : ℝ) * capacity n *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity test) bit n)) := by
  have heq : ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.linkAdversary depth capacity test) bit n) =
      ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.dyadicExactLinkAdversary depth capacity test) bit n) := by
    simp only [Encryption.game, Encryption.gameOn, ↓reduceIte, ProbComp.eval_bind,
      E.eval_dyadicExactLinkAdversary_choose]
    refine congrArg (PMF.bind _) (funext fun keys => ?_)
    simp only [linkAdversary, dyadicExactLinkAdversary, exactLinkAdversary, ProbComp.eval_bind]
    peel_binds i j
    by_cases hi : i < depth n
    · by_cases hj : j < capacity n
      · simp only [hi, hj, ↓reduceIte]
      · simp only [hi, hj, ↓reduceIte, chooseLinkAt, pmf_norm]
        refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun _ _ =>
          (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun pred hpred => by
            simp only [Nat.not_lt.mpr ((hcap pred hpred).trans (Nat.le_of_not_lt hj)), ↓reduceIte,
              rejectLinkChoice, pmf_norm, guessLink_reject, PMF.bind_const]).trans
            (PMF.bind_const _ _)).trans ?_
        simp only [rejectLinkChoice, pmf_norm, guessLink_reject, PMF.bind_const]
    · simp only [hi, ↓reduceIte]
  have hdyad : ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.dyadicExactLinkAdversary depth capacity test) bit n) =
      (ProbComp.eval (sampleDyadicCoin (depth n) (depth n))).bind fun kd =>
        if kd then
          (ProbComp.eval (sampleDyadicCoin (capacity n) (capacity n))).bind fun kc =>
            if kc then
              ProbComp.eval (Encryption.game E.keyGen E.encrypt
                (E.exactLinkAdversary depth capacity test) bit n)
            else PMF.pure false
        else PMF.pure false := by
    simp only [Encryption.game, Encryption.gameOn, ↓reduceIte, dyadicExactLinkAdversary, pmf_norm]
    pmf_swap with kd
    cases kd
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, exactLinkAdversary,
        rejectLinkChoice, pmf_norm, guessLink_reject, PMF.bind_const]
    · simp only [Bool.true_and, ↓reduceIte]
      pmf_swap with kc
      cases kc
      · simp only [Bool.false_eq_true, ↓reduceIte, exactLinkAdversary,
          rejectLinkChoice, pmf_norm, guessLink_reject, PMF.bind_const]
      · simp only [↓reduceIte, pmf_norm]
  rw [heq, hdyad, mul_right_comm, succProbability_dyadicCoin_gate, mul_assoc,
    mul_comm _ (dyadicSize (capacity n) : ℝ), succProbability_dyadicCoin_gate, ← mul_assoc]

/-- Intermediate probability-identity step via the idealized non-dyadic reduction
`exactLinkAdversary` (not strict-PPT, inadmissible in `Encryption.INDCPA`): signed key-chain hybrid
gap with exact factor `(depth n : ℝ) * capacity n`. -/
theorem publicKeyChainHybrid_gap_exactLinkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    (Game.succProbability (ProbComp.eval
      (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n)) : ℝ) -
      Game.succProbability (ProbComp.eval
        (E.publicKeyChainHybrid n (depth n) 0 >>= test n)) =
      (depth n : ℝ) * capacity n *
        (Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (E.exactLinkAdversary depth capacity test) false n)) -
          Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
            (E.exactLinkAdversary depth capacity test) true n))) := by
  rw [E.eval_exactLinkAdversary depth capacity test n width false hwidth,
    E.eval_exactLinkAdversary depth capacity test n width true hwidth]
  exact E.publicKeyChainHybrid_exact_gap n (depth n) width (capacity n) hwidth hcapacity (test n)

/-- Intermediate probability-identity step via the idealized non-dyadic reduction
`exactLinkAdversary` (not strict-PPT, inadmissible in `Encryption.INDCPA`; see
`publicKeyChainHybrid_advantage_le_modLinkAdversary` for the strict-PPT bound): unsigned key-chain
hybrid advantage with exact factor `(depth n : ℝ≥0) * capacity n`. -/
theorem publicKeyChainHybrid_advantage_exactLinkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Game.advantage
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n))
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n)) =
      (depth n : ℝ≥0) * capacity n *
        Encryption.advantage (Encryption.game E.keyGen E.encrypt
          (E.exactLinkAdversary depth capacity test)) n := by
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast,
    Game.coe_advantage, Game.coe_advantage,
    E.publicKeyChainHybrid_gap_exactLinkAdversary depth capacity test n width hwidth hcapacity,
    abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]

/-! ### Strict-PPT `sampleModNat` key-chain reduction and statistical-tail bound -/

/-- Strict-PPT two-stage key-chain reduction that samples the reverse link index via
`sampleModIndex (coins n) (depth n)` and the bit index via
`sampleModIndex (coins n) (capacity n)` (which equal `ProbComp.sampleModNat` whenever
`0 < depth n` and `0 < capacity n`). -/
noncomputable def modLinkAdversary (coins depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) :
    Encryption.Adversary where
  choose n pk := do
    let reverseIndex ← sampleModIndex (coins n) (depth n)
    let bitIndex ← sampleModIndex (coins n) (capacity n)
    if reverseIndex < depth n then
      if bitIndex < capacity n then
        E.chooseLinkAt n (depth n - reverseIndex - 1) reverseIndex bitIndex pk
      else pure rejectLinkChoice
    else pure rejectLinkChoice
  guess := E.guessLink test

/-- `modLinkAdversary` is uniform strict PPT whenever the coin count, depth, and capacity are
computable in polynomial time in unary. -/
theorem isPPT_modLinkAdversary {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool}
    (htest : IsPPTOn
      (encProd encUnary (encProd (encList encBits) (encList (encList encBits)))) encBool
      (fun (n, artifact) => test n artifact))
    {coins depth capacity : ℕ → ℕ}
    (hcoins : ComputableInPolyTime coins encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    (E.modLinkAdversary coins depth capacity test).IsPPT := by
  constructor
  · have _ : IsPPTOn
        (encProd (encProd (encProd encUnary encBits) encUnary) encUnary)
        (Encryption.encChoiceOut encBool)
        (fun p : ((ℕ × List Bool) × ℕ) × ℕ => E.chooseLinkAt p.1.1.1
          (depth p.1.1.1 - p.1.2 - 1) p.1.2 p.2 p.1.1.2) := by
      apply isPPTOn_chooseLinkAt hkeyGen <;> realize_ppt
    realize_ppt [modLinkAdversary, rejectLinkChoice]
  · exact isPPTOn_guessLink hencrypt htest (by realize_ppt) (by realize_ppt) (by realize_ppt)

private noncomputable def linkRunAt
    (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (bit : Bool) (n i j : ℕ) : Game :=
  if i < depth n then
    if j < capacity n then
      ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.linkAdversaryAt (fun _ => depth n - i - 1) (fun _ => i) (fun _ => j) test) bit n)
    else PMF.pure false
  else PMF.pure false

/-- In each challenge world `bit`, the encryption game of `modLinkAdversary` is within
`((depth n + capacity n : ℕ) : ℝ≥0) / 2 ^ (coins n)` of `exactLinkAdversary`. -/
theorem advantage_exactLinkAdversary_modLinkAdversary_le
    (coins depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity test) bit n))
      (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.modLinkAdversary coins depth capacity test) bit n)) ≤
      ((depth n + capacity n : ℕ) : ℝ≥0) / 2 ^ (coins n) := by
  have hmod :
      ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.modLinkAdversary coins depth capacity test) bit n) =
      (ProbComp.eval (sampleModIndex (coins n) (depth n))).bind fun i =>
        (ProbComp.eval (sampleModIndex (coins n) (capacity n))).bind fun j =>
          E.linkRunAt depth capacity test bit n i j := by
    simp only [Encryption.game, Encryption.gameOn, modLinkAdversary, linkRunAt, linkAdversaryAt,
      ↓reduceIte, bind_assoc, ProbComp.eval_bind]
    peel_binds i j
    by_cases hi : i < depth n <;> by_cases hj : j < capacity n <;>
      simp only [hi, hj, ↓reduceIte, rejectLinkChoice, ProbComp.eval_pure, PMF.pure_bind,
        guessLink_reject, PMF.bind_const]
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · have : NeZero (depth n) := ⟨hpos.1.ne'⟩
    have : NeZero (capacity n) := ⟨hpos.2.ne'⟩
    rw [sampleModIndex_eq_sampleModNat (coins n) hpos.1,
      sampleModIndex_eq_sampleModNat (coins n) hpos.2] at hmod
    have hexact :
        ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (E.exactLinkAdversary depth capacity test) bit n) =
        (PMF.uniformOfFintype (Fin (depth n))).bind fun i =>
          (PMF.uniformOfFintype (Fin (capacity n))).bind fun j =>
            E.linkRunAt depth capacity test bit n i.val j.val := by
      simp only [Encryption.game, Encryption.gameOn, exactLinkAdversary, linkRunAt,
        linkAdversaryAt, dite_eq_left_of_eq_true (eq_true hpos), ↓reduceIte, bind_assoc,
        ProbComp.eval_bind, ProbComp.eval_uniform]
      peel_binds i j
      simp only [i.isLt, j.isLt, ↓reduceIte]
    rw [hexact, hmod, Game.advantage_comm]
    exact Game.advantage_bind_sampleModNat_fin_fin_le (coins n) (depth n) (capacity n)
      (E.linkRunAt depth capacity test bit n)
  · have hrun (i j : ℕ) : E.linkRunAt depth capacity test bit n i j = PMF.pure false := by
      dsimp only [linkRunAt]
      split_ifs <;> first | rfl | omega
    rw [hmod]
    simp only [Encryption.game, Encryption.gameOn, exactLinkAdversary,
      dite_eq_right_of_eq_false (eq_false hpos), ↓reduceIte, rejectLinkChoice, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, guessLink_reject, hrun, PMF.bind_const,
      Game.advantage_self, zero_le]

/-- Concrete key-chain hybrid advantage bound via the strict-PPT `modLinkAdversary` reduction:
when every base secret key in the support of `E.keyGen n` has the same length
`width ≤ capacity n`, the key-chain advantage is at most `(depth n : ℝ≥0) * capacity n` times the
sum of `modLinkAdversary`'s base advantage and the modular-sampling statistical tail
`2 * (depth n + capacity n) / 2 ^ (coins n)`. -/
theorem publicKeyChainHybrid_advantage_le_modLinkAdversary
    (coins depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Game.advantage
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n))
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n)) ≤
    (depth n : ℝ≥0) * capacity n *
      (Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (E.modLinkAdversary coins depth capacity test)) n +
        2 * ((depth n + capacity n : ℕ) : ℝ≥0) / 2 ^ (coins n)) := by
  rw [E.publicKeyChainHybrid_advantage_exactLinkAdversary depth capacity test n width
    hwidth hcapacity]
  exact mul_le_mul_of_nonneg_left
    ((Game.advantage_four_hop_le
        (E.advantage_exactLinkAdversary_modLinkAdversary_le coins depth capacity test false n)
        (E.advantage_exactLinkAdversary_modLinkAdversary_le coins depth capacity test true n)
      ).trans_eq (by rw [add_right_comm, ← add_div, ← two_mul, add_comm]))
    zero_le

/-! ### Explicit bit-length bound for active saved link states -/

/-- Upper bound on the bit length of `activeLinkState before predecessor challengePk after bitIndex`
when `before.length + after.length + 1 = depth`, every key pair `(pk, sk)` has
`pk.length ≤ pkBound` and `sk.length ≤ width`, `challengePk.length ≤ pkBound`, and
`bitIndex ≤ width`. -/
def linkStateLengthBound (depth width pkBound : ℕ) : ℕ :=
  let keyPairLen := 2 * pkBound + 1 + width
  3 + 4 * ((depth - 1) * (2 * keyPairLen + 1) + 1) + 4 * keyPairLen + 2 * pkBound + width

/-- Every active reduction state `activeLinkState before predecessor challengePk after bitIndex`
with `before.length + after.length + 1 ≤ depth`, base keys bounded by `(pkBound, width)`, and
`bitIndex ≤ width` has encoded bit length at most `linkStateLengthBound depth width pkBound`. -/
theorem length_activeLinkState_le (depth width pkBound : ℕ)
    (before : List (List Bool × List Bool)) (predecessor : List Bool × List Bool)
    (challengePk : List Bool) (after : List (List Bool × List Bool)) (bitIndex : ℕ)
    (hcount : before.length + after.length + 1 ≤ depth)
    (hbefore : ∀ k ∈ before, k.1.length ≤ pkBound ∧ k.2.length ≤ width)
    (hpred : predecessor.1.length ≤ pkBound ∧ predecessor.2.length ≤ width)
    (hpk : challengePk.length ≤ pkBound)
    (hafter : ∀ k ∈ after, k.1.length ≤ pkBound ∧ k.2.length ≤ width)
    (hbit : bitIndex ≤ width) :
    (activeLinkState before predecessor challengePk after bitIndex).length ≤
      linkStateLengthBound depth width pkBound := by
  let keyPairLen := 2 * pkBound + 1 + width
  have hlist (xs : List (List Bool × List Bool))
      (hxs : ∀ k ∈ xs, k.1.length ≤ pkBound ∧ k.2.length ≤ width) :
      (encList (encProd encBits encBits) xs).length ≤ xs.length * (2 * keyPairLen + 1) :=
    Turing.MultiTapeTM.length_encList_le _ xs fun k hk => by
      have := hxs k hk
      enc_len [keyPairLen]
  have hbefore_len := hlist before hbefore
  have hafter_len := hlist after hafter
  have hsum_lists :
      before.length * (2 * keyPairLen + 1) + after.length * (2 * keyPairLen + 1) ≤
        (depth - 1) * (2 * keyPairLen + 1) :=
    Nat.add_mul .. ▸ Nat.mul_le_mul_right _ (by omega)
  dsimp only [keyPairLen] at hbefore_len hafter_len hsum_lists
  obtain ⟨hpred1, hpred2⟩ := hpred
  enc_len [activeLinkState, encLinkState_apply, encLinkStateFields, linkStateLengthBound]

end Cslib.Crypto.Homomorphic.Scheme

namespace Cslib.Crypto.Homomorphic.Leveled

open ProbComp Probability Turing.MultiTapeTM
open scoped NNReal Cslib.Probability.PMF Encryption

/-! ### Exact uniform-index leveled reduction and three-hop decomposition -/

/-- Intermediate three-hop probability bound via the idealized non-dyadic reduction
`exactLinkAdversary` (not strict-PPT, inadmissible in `Encryption.INDCPA`; see
`advantage_scheme_le_modLeveledAdversary` and
`FlatSecurity.advantage_scheme_le_flatLeveledAdversary` for strict-PPT bounds): the chosen-message
advantage of `scheme D budget` is bounded by the sum of the two `exactLinkAdversary` advantages
(each scaled by `(2 * budget n) * capacity n`) and the `zeroLinkAdversary` advantage. -/
theorem advantage_scheme_le_exactLinkAdversary_add_zeroLinkAdversary {E : Scheme}
    {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (budget capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Encryption.advantage (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt
      adversary) n ≤
    (2 * budget n : ℝ≥0) * capacity n *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary (fun n => 2 * budget n) capacity
          (publicKeyGame E adversary false))) n +
    Encryption.advantage (Encryption.game E.keyGen E.encrypt
      (zeroLinkAdversary E (fun n => 2 * budget n) adversary)) n +
    (2 * budget n : ℝ≥0) * capacity n *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary (fun n => 2 * budget n) capacity
          (publicKeyGame E adversary true))) n := by
  dsimp only [scheme]
  rw [Encryption.advantage, eval_game_keyGen E budget adversary false n,
    eval_game_keyGen E budget adversary true n]
  have h1 := E.publicKeyChainHybrid_advantage_exactLinkAdversary (fun n => 2 * budget n) capacity
    (publicKeyGame E adversary false) n width hwidth hcapacity
  have h2 := E.publicKeyChainHybrid_advantage_exactLinkAdversary (fun n => 2 * budget n) capacity
    (publicKeyGame E adversary true) n width hwidth hcapacity
  have hzFalse := eval_zeroLinkAdversary E (fun n => 2 * budget n) adversary false n width hwidth
  have hzTrue := eval_zeroLinkAdversary E (fun n => 2 * budget n) adversary true n width hwidth
  push_cast at h1 h2
  game_trans
    [ProbComp.eval
       (E.publicKeyChainHybrid n (2 * budget n) 0 >>= publicKeyGame E adversary false n),
     ProbComp.eval
       (E.publicKeyChainHybrid n (2 * budget n) 0 >>= publicKeyGame E adversary true n)]
    using [h1.le, by rw [← hzFalse, ← hzTrue], h2.le]

/-- Idealized non-dyadic intermediate PMF reduction (not strict-PPT whenever `0 < depth n` and
`0 < capacity n`, and inadmissible in `Encryption.INDCPA`): unified two-stage base reduction for
the leveled construction that samples the hop selector uniformly from `Fin 3`, the reverse link
coordinate uniformly from `Fin (depth n)`, and the secret-bit coordinate uniformly from
`Fin (capacity n)` when `0 < depth n ∧ 0 < capacity n`. Only its dyadic-attenuated wrapper
`dyadicExactLeveledAdversary` (`isPPT_dyadicExactLeveledAdversary`, which re-introduces the
`4 * dyadicSize (depth n) * dyadicSize (capacity n)` scaling of `leveledAdversary`), its modular
counterpart `modLeveledAdversary` (`isPPT_modLeveledAdversary`,
`advantage_scheme_le_modLeveledAdversary`), and `FlatSecurity.flatLeveledAdversary`
(`FlatSecurity.advantage_scheme_le_flatLeveledAdversary`) are strict-PPT. -/
noncomputable def exactLeveledAdversary (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) : Encryption.Adversary where
  choose n challengePk :=
    if h : 0 < depth n ∧ 0 < capacity n then
      have : NeZero (depth n) := ⟨h.1.ne'⟩
      have : NeZero (capacity n) := ⟨h.2.ne'⟩
      do
        let hop ← ProbComp.uniform (Fin 3)
        if hop.val = 0 then
          tagLeveledChoice false false <$>
            (E.exactLinkAdversary depth capacity (publicKeyGame E adversary false)).choose n
              challengePk
        else if hop.val = 1 then
          (tagLeveledChoice false true ∘ swapLeveledChoice) <$>
            (E.exactLinkAdversary depth capacity (publicKeyGame E adversary true)).choose n
              challengePk
        else
          let reverseIndex ← ProbComp.uniform (Fin (depth n))
          let bitIndex ← ProbComp.uniform (Fin (capacity n))
          if reverseIndex.val = 0 then
            if bitIndex.val = 0 then
              tagLeveledChoice true false <$>
                (zeroLinkAdversary E depth adversary).choose n challengePk
            else pure rejectLeveledChoice
          else pure rejectLeveledChoice
    else
      tagLeveledChoice true false <$>
        (zeroLinkAdversary E depth adversary).choose n challengePk
  guess := (leveledAdversary E depth capacity adversary).guess

/-- Dyadic-padded wrapper of `exactLeveledAdversary`: when `0 < depth n ∧ 0 < capacity n`, draws
exact dyadic acceptance coins with probabilities `3 / 4`, `depth n / dyadicSize (depth n)`, and
`capacity n / dyadicSize (capacity n)`, runs `exactLeveledAdversary` when all three accept, and
outputs `rejectLeveledChoice` otherwise; when `depth n = 0 ∨ capacity n = 0`, runs
`exactLeveledAdversary` directly. -/
noncomputable def dyadicExactLeveledAdversary (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) : Encryption.Adversary where
  choose n challengePk :=
    if 0 < depth n ∧ 0 < capacity n then
      do
        let keepHop ← sampleDyadicCoin 3 3
        let keepDepth ← sampleDyadicCoin (depth n) (depth n)
        let keepCap ← sampleDyadicCoin (capacity n) (capacity n)
        if keepHop && keepDepth && keepCap then
          (exactLeveledAdversary E depth capacity adversary).choose n challengePk
        else pure rejectLeveledChoice
    else
      (exactLeveledAdversary E depth capacity adversary).choose n challengePk
  guess := (exactLeveledAdversary E depth capacity adversary).guess

private def dyadicLeveledBranchChoice (E : Scheme) (depth : ℕ → ℕ)
    (adversary : Encryption.Adversary) (n hop i j : ℕ) (challengePk : List Bool) :
    ProbComp (Encryption.ChoiceOut Bool) :=
  if hop = 0 then
    tagLeveledChoice false false <$> E.chooseLinkAt n (depth n - i - 1) i j challengePk
  else if hop = 1 then
    (tagLeveledChoice false true ∘ swapLeveledChoice) <$>
      E.chooseLinkAt n (depth n - i - 1) i j challengePk
  else if i = 0 then
    if j = 0 then
      tagLeveledChoice true false <$> (zeroLinkAdversary E depth adversary).choose n challengePk
    else pure rejectLeveledChoice
  else pure rejectLeveledChoice

private noncomputable def dyadicLeveledDirectChoose (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (n : ℕ) (challengePk : List Bool) :
    ProbComp (Encryption.ChoiceOut Bool) :=
  if 0 < depth n ∧ 0 < capacity n then
    do
      let hop ← sampleDyadicIndex 3
      if hop < 3 then
        let i ← sampleDyadicIndex (depth n)
        let j ← sampleDyadicIndex (capacity n)
        if i < depth n then
          if j < capacity n then
            dyadicLeveledBranchChoice E depth adversary n hop i j challengePk
          else pure rejectLeveledChoice
        else pure rejectLeveledChoice
      else pure rejectLeveledChoice
  else
    tagLeveledChoice true false <$> (zeroLinkAdversary E depth adversary).choose n challengePk

private theorem eval_dyadicExactLeveledAdversary_choose (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (n : ℕ) (challengePk : List Bool) :
    ProbComp.eval ((dyadicExactLeveledAdversary E depth capacity adversary).choose n challengePk) =
      ProbComp.eval (dyadicLeveledDirectChoose E depth capacity adversary n challengePk) := by
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · have : NeZero (depth n) := ⟨hpos.1.ne'⟩
    have : NeZero (capacity n) := ⟨hpos.2.ne'⟩
    simp only [dyadicExactLeveledAdversary, dyadicLeveledDirectChoose, hpos, and_self, ↓reduceIte]
    let pairCoin : ProbComp Bool := do
      let kd ← sampleDyadicCoin (depth n) (depth n)
      let kc ← sampleDyadicCoin (capacity n) (capacity n)
      pure (kd && kc)
    have h1 := Scheme.eval_bind_dyadicCoin_push 3 pairCoin
      (fun h => do
        let i ← ProbComp.uniform (Fin (depth n))
        let j ← ProbComp.uniform (Fin (capacity n))
        dyadicLeveledBranchChoice E depth adversary n h i.val j.val challengePk)
      rejectLeveledChoice
    refine Eq.trans ?_ (h1.trans ?_)
    · simp only [pairCoin, exactLeveledAdversary, hpos, and_self, ↓reduceDIte, show 0 < 3 by decide,
        Bool.and_assoc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun kh => congrArg (PMF.bind _) (funext fun kd =>
        congrArg (PMF.bind _) (funext fun kc => ?_)))
      cases kh <;> cases kd <;> cases kc <;>
        simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_bind, ProbComp.eval_uniform]
      refine congrArg (PMF.bind _) (funext fun hop => ?_)
      simp only [dyadicLeveledBranchChoice, Scheme.exactLinkAdversary, hpos, and_self, ↓reduceDIte]
      by_cases h0 : hop.val = 0
      · simp only [h0, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, ProbComp.eval_bind,
          ProbComp.eval_uniform]
      · by_cases h1 : hop.val = 1
        · simp only [h1, one_ne_zero, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc,
            ProbComp.eval_bind, ProbComp.eval_uniform]
        · simp only [h0, h1, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform]
    · simp only [ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun hop => ?_)
      by_cases hh : hop < 3
      · simpa only [hh, ↓reduceIte, pairCoin, hpos, and_self, ↓reduceDIte, bind_assoc, pure_bind]
          using Scheme.eval_bind_two_dyadicCoins_uniform (depth n) (capacity n)
            (fun i j => dyadicLeveledBranchChoice E depth adversary n hop i j challengePk)
            rejectLeveledChoice
      · simp only [hh, ↓reduceIte]
  · simp only [dyadicExactLeveledAdversary, exactLeveledAdversary, dyadicLeveledDirectChoose,
      hpos, ↓reduceIte, ↓reduceDIte]

/-- `dyadicExactLeveledAdversary` is uniform strict PPT whenever the base scheme, adversary,
depth, and capacity are. -/
theorem isPPT_dyadicExactLeveledAdversary {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT)
    {depth capacity : ℕ → ℕ}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    (dyadicExactLeveledAdversary E depth capacity adversary).IsPPT := by
  have _ := computableInPolyTime_tagLeveledChoice
  have _ := computableInPolyTime_swapLeveledChoice
  have _ := (isPPT_zeroLinkAdversary hencrypt hadversary hkeyGen hdepth).choose.on
  have _ : IsPPTOn (encProd (encProd (encProd (encProd encUnary encBits) encUnary) encUnary)
      encUnary) (Encryption.encChoiceOut encBool)
      (fun p : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ => E.chooseLinkAt p.1.1.1.1
        (depth p.1.1.1.1 - p.1.2 - 1) p.1.2 p.2 p.1.1.1.2) := by
    apply Scheme.isPPTOn_chooseLinkAt hkeyGen <;> realize_ppt
  constructor
  · exact (by realize_ppt [dyadicLeveledDirectChoose, dyadicLeveledBranchChoice,
      rejectLeveledChoice] :
      IsPPT (Encryption.encChoiceOut encBool)
        (dyadicLeveledDirectChoose E depth capacity adversary)).congr fun n pk =>
      (eval_dyadicExactLeveledAdversary_choose E depth capacity adversary n pk).symm
  · exact (isPPT_leveledAdversary hencrypt hadversary hkeyGen hdepth hcapacity).guess

private theorem eval_leveled_hop_zero (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (sub : Encryption.Adversary)
    (hguess : sub.guess = E.guessLink (publicKeyGame E adversary false)) (bit : Bool) (n : ℕ) :
    ProbComp.eval (do
      let keys ← E.keyGen n
      let choice ← tagLeveledChoice false false <$> sub.choose n keys.1
      let ciphertext ← E.encrypt n keys.1 (if bit then choice.msg₁ else choice.msg₀)
      (leveledAdversary E depth capacity adversary).guess n choice.state ciphertext) =
    ProbComp.eval (Encryption.game E.keyGen E.encrypt sub bit n) := by
  simp only [pmf_norm, Encryption.game, Encryption.gameOn, leveledAdversary, Scheme.linkAdversary,
    tagLeveledChoice, List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte,
    Function.comp_def, hguess]

private theorem eval_leveled_hop_one (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (sub : Encryption.Adversary)
    (hguess : sub.guess = E.guessLink (publicKeyGame E adversary true)) (bit : Bool) (n : ℕ) :
    ProbComp.eval (do
      let keys ← E.keyGen n
      let choice ← (tagLeveledChoice false true ∘ swapLeveledChoice) <$> sub.choose n keys.1
      let ciphertext ← E.encrypt n keys.1 (if bit then choice.msg₁ else choice.msg₀)
      (leveledAdversary E depth capacity adversary).guess n choice.state ciphertext) =
    ProbComp.eval (Encryption.game E.keyGen E.encrypt sub (!bit) n) := by
  cases bit <;>
    simp only [pmf_norm, Encryption.game, Encryption.gameOn, leveledAdversary, Scheme.linkAdversary,
      tagLeveledChoice, swapLeveledChoice, List.headD_cons, List.tail_cons, Bool.false_eq_true,
      Bool.not_false, Bool.not_true, ↓reduceIte, Function.comp_def, hguess]

private theorem eval_leveled_hop_two (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n i j : ℕ) :
    ProbComp.eval (do
      let keys ← E.keyGen n
      let choice ←
        (if i = 0 then
          if j = 0 then
            tagLeveledChoice true false <$>
              (zeroLinkAdversary E depth adversary).choose n keys.1
          else pure rejectLeveledChoice
        else pure rejectLeveledChoice : ProbComp (Encryption.ChoiceOut Bool))
      let ciphertext ← E.encrypt n keys.1 (if bit then choice.msg₁ else choice.msg₀)
      (leveledAdversary E depth capacity adversary).guess n choice.state ciphertext) =
    if i = 0 then
      if j = 0 then
        ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (zeroLinkAdversary E depth adversary) bit n)
      else PMF.pure false
    else PMF.pure false := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp only [pmf_norm, Encryption.game, Encryption.gameOn, hi, hj, leveledAdversary,
      tagLeveledChoice, rejectLeveledChoice, List.headD_cons, List.tail_cons, Bool.false_eq_true,
      ↓reduceIte, PMF.bind_const, Function.comp_def]

/-- Exact distributional decomposition of `exactLeveledAdversary` when `0 < depth n` and
`0 < capacity n`. -/
theorem eval_exactLeveledAdversary (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ)
    [NeZero (depth n)] [NeZero (capacity n)] :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (exactLeveledAdversary E depth capacity adversary) bit n) =
    (PMF.uniformOfFintype (Fin 3)).bind fun hop =>
      if hop.val = 0 then
        ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (E.exactLinkAdversary depth capacity (publicKeyGame E adversary false)) bit n)
      else if hop.val = 1 then
        ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (E.exactLinkAdversary depth capacity (publicKeyGame E adversary true)) (!bit) n)
      else
        (PMF.uniformOfFintype (Fin (depth n))).bind fun i =>
          (PMF.uniformOfFintype (Fin (capacity n))).bind fun j =>
            if i.val = 0 then
              if j.val = 0 then
                ProbComp.eval (Encryption.game E.keyGen E.encrypt
                  (zeroLinkAdversary E depth adversary) bit n)
              else PMF.pure false
            else PMF.pure false := by
  have hpos : 0 < depth n ∧ 0 < capacity n := ⟨NeZero.pos (depth n), NeZero.pos (capacity n)⟩
  simp only [Encryption.game, Encryption.gameOn, exactLeveledAdversary,
    dite_eq_left_of_eq_true (eq_true hpos), ↓reduceIte, bind_assoc, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  peel_binds hop
  by_cases h0 : hop.val = 0
  · simpa only [h0, ↓reduceIte, Encryption.game, Encryption.gameOn, ProbComp.eval_bind] using
      eval_leveled_hop_zero E depth capacity adversary _ rfl bit n
  · by_cases h1 : hop.val = 1
    · simpa only [h1, one_ne_zero, ↓reduceIte, Encryption.game, Encryption.gameOn,
        ProbComp.eval_bind] using eval_leveled_hop_one E depth capacity adversary _ rfl bit n
    · simp only [h0, h1, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind]
      peel_binds i j
      simpa only [Encryption.game, Encryption.gameOn, ↓reduceIte, ProbComp.eval_bind] using
        eval_leveled_hop_two E depth capacity adversary bit n i.val j.val

private theorem succProbability_uniform_fin_zero (M : ℕ) [NeZero M] (game : Game) :
    (M : ℝ) *
      Game.succProbability ((PMF.uniformOfFintype (Fin M)).bind fun i : Fin M =>
        if i.val = 0 then game else PMF.pure false) =
      Game.succProbability game := by
  let z : Fin M := ⟨0, NeZero.pos M⟩
  have hiff (i : Fin M) : i.val = 0 ↔ i = z := ⟨fun hi => Fin.ext hi, fun hi => hi ▸ rfl⟩
  rw [Game.succProbability_uniform]
  simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin, hiff]
  rw [Finset.sum_eq_single z (fun b _ hb => by
        simp only [hb, ↓reduceIte, Game.succProbability, PMF.pure_apply, Bool.true_eq_false,
          ENNReal.toNNReal_zero, NNReal.coe_zero])
    (fun hz => absurd (Finset.mem_univ z) hz)]
  simp only [↓reduceIte, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne M : (M : ℝ) ≠ 0)]

/-- Scaled acceptance probability of `exactLeveledAdversary` when `0 < depth n` and
`0 < capacity n`. -/
theorem succProbability_exactLeveledAdversary (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ)
    (hdepth : 0 < depth n) (hcapacity_pos : 0 < capacity n) :
    3 * (depth n : ℝ) * capacity n *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (exactLeveledAdversary E depth capacity adversary) bit n)) =
    (depth n : ℝ) * capacity n *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity (publicKeyGame E adversary false)) bit n)) +
    (depth n : ℝ) * capacity n *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity (publicKeyGame E adversary true)) (!bit) n)) +
    Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (zeroLinkAdversary E depth adversary) bit n)) := by
  have : NeZero (depth n) := ⟨hdepth.ne'⟩
  have : NeZero (capacity n) := ⟨hcapacity_pos.ne'⟩
  rw [eval_exactLeveledAdversary E depth capacity adversary bit n, Game.succProbability_uniform]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat,
    Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_three, Fin.isValue, Fin.val_zero, ↓reduceIte,
    Fin.val_one, one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  have hite (i : Fin (depth n)) :
      ((PMF.uniformOfFintype (Fin (capacity n))).bind fun j : Fin (capacity n) =>
        if i.val = 0 then
          if j.val = 0 then ProbComp.eval (Encryption.game E.keyGen E.encrypt
            (zeroLinkAdversary E depth adversary) bit n) else PMF.pure false
        else PMF.pure false) =
      if i.val = 0 then (PMF.uniformOfFintype (Fin (capacity n))).bind fun j : Fin (capacity n) =>
        if j.val = 0 then ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (zeroLinkAdversary E depth adversary) bit n) else PMF.pure false
      else PMF.pure false := by
    by_cases hi : i.val = 0 <;> simp only [hi, ↓reduceIte, PMF.bind_const]
  simp_rw [hite]
  have hlink := succProbability_uniform_fin_zero (depth n)
    ((PMF.uniformOfFintype (Fin (capacity n))).bind fun j : Fin (capacity n) =>
      if j.val = 0 then
        ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (zeroLinkAdversary E depth adversary) bit n)
      else PMF.pure false)
  have hbit := succProbability_uniform_fin_zero (capacity n)
    (ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (zeroLinkAdversary E depth adversary) bit n))
  linear_combination (capacity n : ℝ) * hlink + hbit

private theorem succProbability_leveledAdversary_eq_exactLeveledAdversary
    (E : Scheme) (depth capacity : ℕ → ℕ) (adversary : Encryption.Adversary)
    (bit : Bool) (n : ℕ)
    (hcap : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length ≤ capacity n) :
    4 * (dyadicSize (depth n) : ℝ) * dyadicSize (capacity n) *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (leveledAdversary E depth capacity adversary) bit n)) =
    (if 0 < depth n ∧ 0 < capacity n then 3 * (depth n : ℝ) * capacity n else 1) *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (exactLeveledAdversary E depth capacity adversary) bit n)) := by
  rw [succProbability_leveledAdversary,
    E.succProbability_linkAdversary_eq_exactLinkAdversary depth capacity
      (publicKeyGame E adversary false) n bit hcap,
    E.succProbability_linkAdversary_eq_exactLinkAdversary depth capacity
      (publicKeyGame E adversary true) n (!bit) hcap]
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · rw [ite_eq_left hpos, succProbability_exactLeveledAdversary E depth capacity adversary bit n
      hpos.1 hpos.2]
  · rw [ite_eq_right hpos, one_mul]
    have hmul : depth n * capacity n = 0 := Nat.mul_eq_zero.mpr (by omega)
    rw [← Nat.cast_mul, hmul, Nat.cast_zero, zero_mul, zero_mul, zero_add, zero_add]
    congr 1
    simp only [pmf_norm, Encryption.game, Encryption.gameOn, exactLeveledAdversary,
      dite_eq_right_of_eq_false (eq_false hpos), leveledAdversary, tagLeveledChoice,
      List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte, Function.comp_def]

/-- Intermediate probability-identity step via the idealized non-dyadic reduction
`exactLeveledAdversary` (not strict-PPT and inadmissible in `Encryption.INDCPA`; a step after
[Gentry2009], Section 2, Theorem 4, p. 171, not a strict-PPT formalization of that theorem; see
`advantage_scheme_le_modLeveledAdversary` and
`FlatSecurity.advantage_scheme_le_flatLeveledAdversary` for strict-PPT reductions): signed
chosen-message gap of the leveled scheme when `0 < budget n`, `0 < capacity n`, and every base
secret key in the support of `E.keyGen n` has the same length `width ≤ capacity n`, with factor
`3 * (2 * budget n : ℝ) * capacity n`. -/
theorem gap_exactLeveledAdversary (E : Scheme) (budget capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (n width : ℕ)
    (hbudget_pos : 0 < budget n) (hcapacity_pos : 0 < capacity n)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    (Game.succProbability (ProbComp.eval
      (Encryption.game (fun n => keyGen E n (budget n)) (encrypt E) adversary false n)) : ℝ) -
      Game.succProbability (ProbComp.eval
        (Encryption.game (fun n => keyGen E n (budget n)) (encrypt E) adversary true n)) =
    3 * (2 * budget n : ℝ) * capacity n *
      (Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (exactLeveledAdversary E (fun n => 2 * budget n) capacity adversary) false n)) -
        Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (exactLeveledAdversary E (fun n => 2 * budget n) capacity adversary) true n))) := by
  have hpos : 0 < 2 * budget n ∧ 0 < capacity n :=
    ⟨Nat.mul_pos zero_lt_two hbudget_pos, hcapacity_pos⟩
  have hlev (b : Bool) := succProbability_leveledAdversary_eq_exactLeveledAdversary E
    (fun n => 2 * budget n) capacity adversary b n fun k hk => (hwidth k hk).le.trans hcapacity
  have hgap := gap_leveledAdversary E budget capacity adversary n width hwidth hcapacity
  simp only [hpos, and_self, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat] at hlev
  rw [hgap, mul_sub, hlev false, hlev true, ← mul_sub]

/-- Intermediate probability-identity step via the idealized non-dyadic reduction
`exactLeveledAdversary` (not strict-PPT and inadmissible in `Encryption.INDCPA`; a step after
[Gentry2009], Section 2, Theorem 4, p. 171, not a strict-PPT formalization of that theorem; see
`advantage_scheme_le_modLeveledAdversary` and
`FlatSecurity.advantage_scheme_le_flatLeveledAdversary` for strict-PPT reductions): when
`0 < budget n`, `0 < capacity n`, and every base secret key in the support of `E.keyGen n` has the
same length `width ≤ capacity n`, the advantage of `scheme D budget` equals
`3 * (2 * budget n : ℝ≥0) * capacity n` times the base advantage of `exactLeveledAdversary`. -/
theorem advantage_scheme_eq_exactLeveledAdversary {E : Scheme}
    {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (budget capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (n width : ℕ)
    (hbudget_pos : 0 < budget n) (hcapacity_pos : 0 < capacity n)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Encryption.advantage (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt
      adversary) n =
    3 * (2 * budget n : ℝ≥0) * capacity n *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (exactLeveledAdversary E (fun n => 2 * budget n) capacity adversary)) n := by
  dsimp only [scheme]
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, Game.coe_advantage,
    gap_exactLeveledAdversary E budget capacity adversary n width hbudget_pos hcapacity_pos
      hwidth hcapacity,
    abs_mul, abs_of_pos (zero_lt_three (α := ℝ)), abs_of_pos (zero_lt_two (α := ℝ)),
    Nat.abs_cast]

/-! ### Strict-PPT `sampleModNat` leveled reduction and statistical-tail bound -/

/-- Strict-PPT unified two-stage base IND-CPA reduction for the leveled construction that samples
the three-way hop selector via `ProbComp.sampleModIndex (coins n) 3`, delegating hops `0` and `1` to
`E.modLinkAdversary` and hop `2` to `zeroLinkAdversary` weighted by
`ProbComp.sampleModIndex (coins n) (depth n)` and
`ProbComp.sampleModIndex (coins n) (capacity n)` when `0 < depth n ∧ 0 < capacity n` (falling back
to `zeroLinkAdversary` when `depth n = 0` or `capacity n = 0`). -/
noncomputable def modLeveledAdversary (E : Scheme) (coins depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) : Encryption.Adversary where
  choose n challengePk :=
    if 0 < depth n ∧ 0 < capacity n then
      do
        let hop ← ProbComp.sampleModIndex (coins n) 3
        if hop = 0 then
          tagLeveledChoice false false <$>
            (E.modLinkAdversary coins depth capacity (publicKeyGame E adversary false)).choose n
              challengePk
        else if hop = 1 then
          (tagLeveledChoice false true ∘ swapLeveledChoice) <$>
            (E.modLinkAdversary coins depth capacity (publicKeyGame E adversary true)).choose n
              challengePk
        else
          let reverseIndex ← ProbComp.sampleModIndex (coins n) (depth n)
          let bitIndex ← ProbComp.sampleModIndex (coins n) (capacity n)
          if reverseIndex = 0 then
            if bitIndex = 0 then
              tagLeveledChoice true false <$>
                (zeroLinkAdversary E depth adversary).choose n challengePk
            else pure rejectLeveledChoice
          else pure rejectLeveledChoice
    else
      tagLeveledChoice true false <$>
        (zeroLinkAdversary E depth adversary).choose n challengePk
  guess := (leveledAdversary E depth capacity adversary).guess

/-- `modLeveledAdversary` is uniform strict PPT whenever the base scheme, adversary, coin count,
depth, and capacity are. -/
theorem isPPT_modLeveledAdversary {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT)
    {coins depth capacity : ℕ → ℕ}
    (hcoins : ComputableInPolyTime coins encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    (modLeveledAdversary E coins depth capacity adversary).IsPPT := by
  have _ := computableInPolyTime_tagLeveledChoice
  have _ := computableInPolyTime_swapLeveledChoice
  have _ := (isPPT_zeroLinkAdversary hencrypt hadversary hkeyGen hdepth).choose.on
  have _ (b : Bool) := (Scheme.isPPT_modLinkAdversary hkeyGen hencrypt
    (isPPTOn_publicKeyGame hencrypt hadversary b) hcoins hdepth hcapacity).choose.on
  constructor
  · realize_ppt [modLeveledAdversary, rejectLeveledChoice]
  · exact (isPPT_leveledAdversary hencrypt hadversary hkeyGen hdepth hcapacity).guess

/-- Specialization of `isPPT_modLeveledAdversary` to `2 * n` coins per modular index sample. -/
theorem isPPT_modLeveledAdversary_two_mul {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT)
    {depth capacity : ℕ → ℕ}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    (modLeveledAdversary E (fun n => 2 * n) depth capacity adversary).IsPPT :=
  isPPT_modLeveledAdversary hkeyGen hencrypt hadversary (by fun_prop) hdepth hcapacity

private noncomputable def leveledZeroAt (E : Scheme) (depth : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n i j : ℕ) : Game :=
  if i = 0 then
    if j = 0 then
      ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (zeroLinkAdversary E depth adversary) bit n)
    else PMF.pure false
  else PMF.pure false

private noncomputable def exactLeveledBranch (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ)
    [NeZero (depth n)] [NeZero (capacity n)] (hop : ℕ) : Game :=
  if hop = 0 then
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.exactLinkAdversary depth capacity (publicKeyGame E adversary false)) bit n)
  else if hop = 1 then
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.exactLinkAdversary depth capacity (publicKeyGame E adversary true)) (!bit) n)
  else
    (PMF.uniformOfFintype (Fin (depth n))).bind fun i =>
      (PMF.uniformOfFintype (Fin (capacity n))).bind fun j =>
        leveledZeroAt E depth adversary bit n i.val j.val

private noncomputable def modLeveledBranch (E : Scheme) (coins depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n hop : ℕ) : Game :=
  if hop = 0 then
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.modLinkAdversary coins depth capacity (publicKeyGame E adversary false)) bit n)
  else if hop = 1 then
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.modLinkAdversary coins depth capacity (publicKeyGame E adversary true)) (!bit) n)
  else
    (ProbComp.eval (sampleModNat (coins n) (depth n))).bind fun i =>
      (ProbComp.eval (sampleModNat (coins n) (capacity n))).bind fun j =>
        leveledZeroAt E depth adversary bit n i j

/-- In each challenge world `bit`, the base IND-CPA game of `modLeveledAdversary` is within
`((3 + depth n + capacity n : ℕ) : ℝ≥0) / 2 ^ (coins n)` of `exactLeveledAdversary`. -/
theorem advantage_exactLeveledAdversary_modLeveledAdversary_le (E : Scheme)
    (coins depth capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (exactLeveledAdversary E depth capacity adversary) bit n))
      (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (modLeveledAdversary E coins depth capacity adversary) bit n)) ≤
      ((3 + depth n + capacity n : ℕ) : ℝ≥0) / 2 ^ (coins n) := by
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · have : NeZero (depth n) := ⟨hpos.1.ne'⟩
    have : NeZero (capacity n) := ⟨hpos.2.ne'⟩
    have hexact : _ = (PMF.uniformOfFintype (Fin 3)).bind fun hop =>
        exactLeveledBranch E depth capacity adversary bit n hop.val :=
      eval_exactLeveledAdversary E depth capacity adversary bit n
    have hmod :
        ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (modLeveledAdversary E coins depth capacity adversary) bit n) =
        (ProbComp.eval (sampleModNat (coins n) 3)).bind
          (modLeveledBranch E coins depth capacity adversary bit n) := by
      dsimp only [Encryption.game, Encryption.gameOn, modLeveledAdversary]
      simp only [hpos, and_self, ↓reduceIte, ProbComp.sampleModIndex_eq_sampleModNat (coins n)
        (by decide : 0 < 3), ProbComp.sampleModIndex_eq_sampleModNat (coins n) hpos.1,
        ProbComp.sampleModIndex_eq_sampleModNat (coins n) hpos.2, bind_assoc, ProbComp.eval_bind]
      peel_binds hop
      dsimp only [modLeveledBranch, leveledZeroAt]
      by_cases h0 : hop = 0
      · simpa only [h0, ↓reduceIte, Encryption.game, Encryption.gameOn, ProbComp.eval_bind] using
          eval_leveled_hop_zero E depth capacity adversary _ rfl bit n
      · by_cases h1 : hop = 1
        · simpa only [h1, one_ne_zero, ↓reduceIte, Encryption.game, Encryption.gameOn,
            ProbComp.eval_bind] using eval_leveled_hop_one E depth capacity adversary _ rfl bit n
        · simp only [h0, h1, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind]
          peel_binds i j
          simpa only [Encryption.game, Encryption.gameOn, ↓reduceIte, ProbComp.eval_bind] using
            eval_leveled_hop_two E depth capacity adversary bit n i j
    rw [hexact, hmod]
    game_trans [(PMF.uniformOfFintype (Fin 3)).bind
      (fun hop => modLeveledBranch E coins depth capacity adversary bit n hop.val)]
    · peel_binds hop
      dsimp only [exactLeveledBranch, modLeveledBranch]
      by_cases h0 : hop.val = 0
      · simp only [h0, ↓reduceIte]
        exact E.advantage_exactLinkAdversary_modLinkAdversary_le coins depth capacity
          (publicKeyGame E adversary false) bit n
      · by_cases h1 : hop.val = 1
        · simp only [h1, one_ne_zero, ↓reduceIte]
          exact E.advantage_exactLinkAdversary_modLinkAdversary_le coins depth capacity
            (publicKeyGame E adversary true) (!bit) n
        · simp only [h0, h1, ↓reduceIte, Game.advantage_comm]
          exact Game.advantage_bind_sampleModNat_fin_fin_le (coins n) (depth n) (capacity n)
            (leveledZeroAt E depth adversary bit n)
    · exact (Game.advantage_comm _ _).trans_le
        (Game.advantage_bind_sampleModNat_fin_le (coins n) 3
          (modLeveledBranch E coins depth capacity adversary bit n))
    · rw [← add_div, ← Nat.cast_add, add_comm (depth n + capacity n), ← Nat.add_assoc]
  · simp only [Encryption.game, Encryption.gameOn, exactLeveledAdversary, modLeveledAdversary,
      hpos, ↓reduceDIte, ↓reduceIte, Game.advantage_self, zero_le]

/-- Concrete Gentry Theorem 4 advantage bound for `scheme D budget` via the strict-PPT modular
reduction `modLeveledAdversary`: when `0 < budget n`, `0 < capacity n`, and every base secret key
in the support of `E.keyGen n` has the same length `width ≤ capacity n`, the scheme advantage is
bounded by the exact factor `3 * (2 * budget n : ℝ≥0) * capacity n` times the sum of
`modLeveledAdversary`'s base advantage and the `sampleModNat` statistical tail
`2 * (3 + 2 * budget n + capacity n) / 2 ^ (coins n)`. -/
theorem advantage_scheme_le_modLeveledAdversary {E : Scheme}
    {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (coins budget capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (n width : ℕ)
    (hbudget_pos : 0 < budget n) (hcapacity_pos : 0 < capacity n)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Encryption.advantage (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt
      adversary) n ≤
    3 * (2 * budget n : ℝ≥0) * capacity n *
      (Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (modLeveledAdversary E coins (fun n => 2 * budget n) capacity adversary)) n +
        2 * ((3 + 2 * budget n + capacity n : ℕ) : ℝ≥0) / 2 ^ (coins n)) := by
  rw [advantage_scheme_eq_exactLeveledAdversary D budget capacity adversary n width
    hbudget_pos hcapacity_pos hwidth hcapacity]
  exact mul_le_mul_of_nonneg_left
    ((Game.advantage_four_hop_le
      (advantage_exactLeveledAdversary_modLeveledAdversary_le E coins
        (fun n => 2 * budget n) capacity adversary false n)
      (advantage_exactLeveledAdversary_modLeveledAdversary_le E coins
        (fun n => 2 * budget n) capacity adversary true n)).trans_eq
      (by rw [add_right_comm, ← add_div, ← two_mul, add_comm]))
    zero_le

/-- `2 * n`-coin specialization of `advantage_scheme_le_modLeveledAdversary`: under that
theorem's hypotheses and `3 + 2 * budget n + capacity n ≤ 2 ^ n`, sampling each coordinate with
`2 * n` coins via `sampleModNat` bounds the statistical tail by `2 / 2 ^ n`, so the scheme
advantage is at most `3 * (2 * budget n : ℝ≥0) * capacity n` times the sum of the base advantage
and `2 / 2 ^ n`. -/
theorem advantage_scheme_le_modLeveledAdversary_two_mul {E : Scheme}
    {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (budget capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (n width : ℕ)
    (hbudget_pos : 0 < budget n) (hcapacity_pos : 0 < capacity n)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n)
    (htail : 3 + 2 * budget n + capacity n ≤ 2 ^ n) :
    Encryption.advantage (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt
      adversary) n ≤
    3 * (2 * budget n : ℝ≥0) * capacity n *
      (Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (modLeveledAdversary E (fun n => 2 * n) (fun n => 2 * budget n) capacity adversary)) n +
        2 / 2 ^ n) := by
  refine (advantage_scheme_le_modLeveledAdversary D (fun n => 2 * n) budget capacity adversary
    n width hbudget_pos hcapacity_pos hwidth hcapacity).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) zero_le)
  rw [Nat.two_mul n, pow_add,
    ← mul_div_mul_right (2 : ℝ≥0) ((2 : ℝ≥0) ^ n) (pow_ne_zero n two_ne_zero)]
  gcongr
  exact_mod_cast htail

/-! ### Explicit polynomial artifact-length bounds, coin-count formulas, and efficiency witnesses -/

/-- Every public artifact in the support of `E.publicKeyChainHybrid n depth cut` has serialized
bit length at most `publicKeyLengthBound depth width pkBound ctBound` whenever supported base keys
and ciphertexts obey `(pkBound, width, ctBound)`. -/
theorem length_encPublicKey_support_publicKeyChainHybrid_le {E : Scheme}
    (n depth cut width pkBound ctBound : ℕ)
    (hkey : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support,
      keys.1.length ≤ pkBound ∧ keys.2.length ≤ width)
    (henc : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, ∀ b ct,
      ct ∈ (ProbComp.eval (E.encrypt n keys.1 b)).support → ct.length ≤ ctBound)
    {artifact : List (List Bool) × List (List (List Bool))}
    (hart : artifact ∈ (ProbComp.eval (E.publicKeyChainHybrid n depth cut)).support) :
    (encPublicKey artifact).length ≤ publicKeyLengthBound depth width pkBound ctBound := by
  simp only [Scheme.publicKeyChainHybrid, Scheme.encryptKeyLinksHybrid, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hart
  rcases hart with ⟨keys, hkeys, _, ⟨front, hfront, back, hback, rfl⟩, rfl⟩
  obtain ⟨hkeys_len, hkeys_mem⟩ := (E.mem_support_generateKeys_iff n depth keys).mp hkeys
  have hkeys_bound (k : List Bool × List Bool) (hk : k ∈ keys) :
      k.2.length ≤ width ∧
        ∀ b ct, ct ∈ (ProbComp.eval (E.encrypt n k.1 b)).support → ct.length ≤ ctBound :=
    ⟨(hkey k (hkeys_mem k hk)).2, henc k (hkeys_mem k hk)⟩
  have hfront_info := Scheme.length_and_mem_of_mem_support_encryptKeyLinks
    (fun k hk => hkeys_bound k (List.mem_of_mem_take hk)) hfront
  have hback_info := Scheme.length_and_mem_of_mem_support_encryptZeroKeyLinks
    (fun k hk => hkeys_bound k (List.mem_of_mem_drop hk)) hback
  apply length_encPublicKey_le depth width pkBound ctBound
  · simp [hkeys_len]
  · intro pk hpk
    rcases List.mem_map.mp hpk with ⟨k, hk, rfl⟩
    exact (hkey k (hkeys_mem k hk)).1
  · rw [List.length_append, hfront_info.1, hback_info.1, List.length_take, List.length_drop,
      hkeys_len]
    omega
  · exact fun link hlink =>
      (List.mem_append.mp hlink).elim (hfront_info.2 link) (hback_info.2 link)

/-- Every public key generated by `keyGen E n budget` (or `(scheme D budget).keyGen n`) has bit
length at most `publicKeyLengthBound (2 * budget) width pkBound ctBound`. -/
theorem length_publicKey_support_keyGen_le {E : Scheme}
    (n budget width pkBound ctBound : ℕ)
    (hkey : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support,
      keys.1.length ≤ pkBound ∧ keys.2.length ≤ width)
    (henc : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, ∀ b ct,
      ct ∈ (ProbComp.eval (E.encrypt n keys.1 b)).support → ct.length ≤ ctBound)
    {kp : List Bool × List Bool}
    (hkp : kp ∈ (ProbComp.eval (keyGen E n budget)).support) :
    kp.1.length ≤ publicKeyLengthBound (2 * budget) width pkBound ctBound := by
  rcases (PMF.mem_support_map_iff _ _ _).mp (eval_keyGen_public E n budget ▸
      (PMF.mem_support_map_iff Prod.fst _ kp.1).mpr ⟨kp, hkp, rfl⟩) with ⟨artifact, hart, hfst⟩
  exact hfst ▸ length_encPublicKey_support_publicKeyChainHybrid_le n (2 * budget) (2 * budget)
    width pkBound ctBound hkey henc hart

/-- Coin-count formula for the message-selection stage of `leveledAdversary` in terms of
`depth`, `capacity`, and the per-call coin budgets of `E.keyGen`, `E.encrypt`, and
`adversary.choose`. It is proved polynomially bounded
(`polynomiallyBounded_leveledChooseCoinBudget`); no replay law for that stage on this many coins
is proved. It counts:
* `2` selector bits plus `(Nat.log 2 depth + 1) + (Nat.log 2 capacity + 1)` dyadic index/coin bits,
* `depth` calls to `E.keyGen`,
* at most `depth * capacity` calls to `E.encrypt` (in the `zeroLinkAdversary` branch), and
* at most `1` call to `adversary.choose`. -/
def leveledChooseCoinBudget
    (depth capacity keyGenCoins encCoins advChooseCoins : ℕ) : ℕ :=
  2 + (Nat.log 2 depth + 1) + (Nat.log 2 capacity + 1) +
    depth * keyGenCoins + depth * capacity * encCoins + advChooseCoins

/-- Coin-count formula for the guessing stage of `leveledAdversary` in terms of `depth`,
`capacity`, and the per-call coin budgets of `E.encrypt`, `adversary.choose`, and
`adversary.guess`. No replay law for `leveledAdversary`'s guess on this many coins is proved here;
`Scheme.eval_modLinkAdversary_guess_eq_map_coins` (in `Leveled.CoinTape`) proves one for the
guess of `modLinkAdversary`. It counts:
* at most `depth * capacity` calls to `E.encrypt` (splicing the `depth - 1` surrounding links,
  the `width - 1` non-challenge bits of the active link, and the `1` tagged challenge ciphertext
  in `publicKeyGame`),
* at most `1` call to `adversary.choose` (inside `publicKeyGame`), and
* at most `1` call to `adversary.guess`. -/
def leveledGuessCoinBudget
    (depth capacity encCoins advChooseCoins advGuessCoins : ℕ) : ℕ :=
  depth * capacity * encCoins + advChooseCoins + advGuessCoins

/-- When `depth`, `capacity` and the component coin budgets are polynomially bounded,
`leveledChooseCoinBudget` is polynomially bounded. -/
theorem polynomiallyBounded_leveledChooseCoinBudget
    {depth capacity keyGenCoins encCoins advChooseCoins : ℕ → ℕ}
    (hdepth : PolynomiallyBounded depth) (hcap : PolynomiallyBounded capacity)
    (hkg : PolynomiallyBounded keyGenCoins) (henc : PolynomiallyBounded encCoins)
    (hch : PolynomiallyBounded advChooseCoins) :
    PolynomiallyBounded (fun n =>
      leveledChooseCoinBudget (depth n) (capacity n) (keyGenCoins n) (encCoins n)
        (advChooseCoins n)) := by
  have hlog_d : PolynomiallyBounded (fun n => Nat.log 2 (depth n)) :=
    hdepth.mono (Filter.Eventually.of_forall fun n => Nat.log_le_self 2 (depth n))
  have hlog_c : PolynomiallyBounded (fun n => Nat.log 2 (capacity n)) :=
    hcap.mono (Filter.Eventually.of_forall fun n => Nat.log_le_self 2 (capacity n))
  unfold leveledChooseCoinBudget
  fun_prop

/-- Polynomial boundedness of `leveledGuessCoinBudget`. -/
theorem polynomiallyBounded_leveledGuessCoinBudget
    {depth capacity encCoins advChooseCoins advGuessCoins : ℕ → ℕ}
    (hdepth : PolynomiallyBounded depth) (hcap : PolynomiallyBounded capacity)
    (henc : PolynomiallyBounded encCoins) (hch : PolynomiallyBounded advChooseCoins)
    (hgu : PolynomiallyBounded advGuessCoins) :
    PolynomiallyBounded (fun n =>
      leveledGuessCoinBudget (depth n) (capacity n) (encCoins n) (advChooseCoins n)
        (advGuessCoins n)) := by
  unfold leveledGuessCoinBudget
  fun_prop

/-- Polynomial artifact-length, component replay and native-efficiency witnesses for the
leveled reduction motivated by [Gentry2009], Section 2, Theorem 4, p. 171. These witnesses do not
assert the source's multiplicative runtime comparison.
Given uniform strict-PPT certificates for `E.keyGen`, `E.encrypt`, and `adversary`,
polynomial-time unary certificates for `budget` and `capacity`, and supported base secret keys
all of length `width n ≤ capacity n`, there exist explicit polynomial bounds:
* `pkBound n = c_kg * (n + 1) ^ d_kg` on base key lengths and key-generation coin count,
* `ctBound n = c_enc * (2 * n + 2 * pkBound n + 5) ^ d_enc` on base ciphertext lengths and coin
  count,
* `pubLen n = publicKeyLengthBound (2 * budget n) (capacity n) (pkBound n) (ctBound n)` on every
  serialized leveled public key passed to `adversary.choose n`,
* `advChooseBudget n = c_ch * (2 * n + pubLen n + 2) ^ d_ch` and
  `advGuessBudget n = c_gu * (2 * n + 2 * advChooseBudget n + ctBound n + 4) ^ d_gu` on
  `adversary`'s own coin and output-state lengths at the leveled public-key and ciphertext sizes,
such that:
1. Key generation has native replay using `pkBound n` coins, and supported base keys obey the
   stated public-key and secret-capacity bounds. Every bounded base public key has native
   encryption replay using `ctBound n` coins, and every supported ciphertext fits that bound.
2. Every supported public artifact
   `artifact ∈ (ProbComp.eval (E.publicKeyChainHybrid n (2 * budget n) cut)).support`
   has `(encPublicKey artifact).length ≤ pubLen n`.
3. On every public key `pk'` of length at most `pubLen n`, `adversary.choose n pk'` is realized by a
   total polynomial-time seeded evaluator using `advChooseBudget n` fair coins and produces saved
   states of length at most `advChooseBudget n`.
4. On every saved state of length at most `advChooseBudget n` and tagged ciphertext of length at
   most `ctBound n + 1`, `adversary.guess n state ct'` is realized by a total polynomial-time seeded
   evaluator using `advGuessBudget n` fair coins.
5. Both `leveledAdversary` and `modLeveledAdversary` are uniform strict PPT, and the coin-count
   formulas `leveledChooseCoinBudget` and `leveledGuessCoinBudget` are polynomially bounded in
   `n`. -/
theorem exists_leveledAdversary_overhead {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT)
    {width budget capacity : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hcapacity_le : ∀ n, width n ≤ capacity n)
    (hbudget : ComputableInPolyTime budget encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    ∃ (c_kg d_kg c_enc d_enc c_ch d_ch c_gu d_gu : ℕ)
      (evalKey : ℕ → List Bool → List Bool × List Bool)
      (evalEncrypt : ℕ × List Bool × Bool → List Bool → List Bool)
      (evalChoose : ℕ × List Bool → List Bool → Encryption.ChoiceOut Bool)
      (evalGuess : ℕ × List Bool × List Bool → List Bool → Bool),
      let pkBound (n : ℕ) := c_kg * (n + 1) ^ d_kg
      let ctBound (n : ℕ) := c_enc * (2 * n + 2 * pkBound n + 5) ^ d_enc
      let pubLen (n : ℕ) :=
        publicKeyLengthBound (2 * budget n) (capacity n) (pkBound n) (ctBound n)
      let advChooseBudget (n : ℕ) := c_ch * (2 * n + pubLen n + 2) ^ d_ch
      let advGuessBudget (n : ℕ) :=
        c_gu * (2 * n + 2 * advChooseBudget n + ctBound n + 4) ^ d_gu
      ComputableInPolyTime (fun (n, coins) => evalKey n coins)
        (encProd encUnary encBits) (encProd encBits encBits) ∧
      ComputableInPolyTime (fun (x, coins) => evalEncrypt x coins)
        (encProd (encKeyedInput encBool) encBits) encBits ∧
      ComputableInPolyTime (fun (x, coins) => evalChoose x coins)
        encChooseCoinsInput (Encryption.encChoiceOut encBool) ∧
      ComputableInPolyTime (fun (x, coins) => evalGuess x coins)
        (encProd Encryption.encGuessInput encBits) encBool ∧
      (∀ n, ProbComp.eval (E.keyGen n) =
        (BitString.uniformList (pkBound n)).map (evalKey n)) ∧
      (∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support →
        keys.1.length ≤ pkBound n ∧ keys.2.length ≤ capacity n) ∧
      (∀ n pk bit, pk.length ≤ pkBound n →
        ProbComp.eval (E.encrypt n pk bit) =
          (BitString.uniformList (ctBound n)).map (evalEncrypt (n, pk, bit)) ∧
        ∀ ct ∈ (ProbComp.eval (E.encrypt n pk bit)).support, ct.length ≤ ctBound n) ∧
      (∀ n cut artifact,
        artifact ∈ (ProbComp.eval (E.publicKeyChainHybrid n (2 * budget n) cut)).support →
          (encPublicKey artifact).length ≤ pubLen n) ∧
      (∀ n pk', pk'.length ≤ pubLen n →
        ProbComp.eval (adversary.choose n pk') =
          (BitString.uniformList (advChooseBudget n)).map (evalChoose (n, pk')) ∧
        ∀ choice ∈ (ProbComp.eval (adversary.choose n pk')).support,
          choice.state.length ≤ advChooseBudget n) ∧
      (∀ n state ct', state.length ≤ advChooseBudget n → ct'.length ≤ ctBound n + 1 →
        ProbComp.eval (adversary.guess n state ct') =
          (BitString.uniformList (advGuessBudget n)).map (evalGuess (n, state, ct'))) ∧
      PolynomiallyBounded (fun n =>
        leveledChooseCoinBudget (2 * budget n) (capacity n) (pkBound n) (ctBound n)
          (advChooseBudget n)) ∧
      PolynomiallyBounded (fun n =>
        leveledGuessCoinBudget (2 * budget n) (capacity n) (ctBound n)
          (advChooseBudget n) (advGuessBudget n)) ∧
      (leveledAdversary E (fun n => 2 * budget n) capacity adversary).IsPPT ∧
      (modLeveledAdversary E (fun n => 2 * n) (fun n => 2 * budget n) capacity
        adversary).IsPPT := by
  obtain ⟨c_kg, d_kg, evalKey, hevalKey, _, hkey_law, hkey_len⟩ :=
    hkeyGen.exists_total_seeded_evaluator_with_length
  have hkg_len (n keys) (hkeys : keys ∈ (ProbComp.eval (E.keyGen n)).support) :
      keys.1.length + keys.2.length ≤ c_kg * (n + 1) ^ d_kg := by
    have hlen := hkey_len n keys hkeys
    enc_len at hlen
  obtain ⟨c_enc, d_enc, evalEncrypt, hevalEncrypt, _, henc_law, henc_len⟩ :=
    hencrypt.exists_total_seeded_evaluator_with_length
  obtain ⟨c_ch, d_ch, evalChoose, hevalChoose, _, hchoose_law, hchoose_len⟩ :=
    hadversary.choose.on.exists_total_seeded_evaluator_with_length
  obtain ⟨c_gu, d_gu, evalGuess, hevalGuess, _, hguess_law⟩ :=
    hadversary.guess.exists_total_seeded_evaluator
  let pkBound (n : ℕ) := c_kg * (n + 1) ^ d_kg
  let ctBound (n : ℕ) := c_enc * (2 * n + 2 * pkBound n + 5) ^ d_enc
  let pubLen (n : ℕ) :=
    publicKeyLengthBound (2 * budget n) (capacity n) (pkBound n) (ctBound n)
  let advChooseBudget (n : ℕ) := c_ch * (2 * n + pubLen n + 2) ^ d_ch
  let advGuessBudget (n : ℕ) :=
    c_gu * (2 * n + 2 * advChooseBudget n + ctBound n + 4) ^ d_gu
  have hdepth : ComputableInPolyTime (fun n => 2 * budget n) encUnary encUnary := by fun_prop
  have hd : PolynomiallyBounded (fun n => 2 * budget n) := hdepth.polynomiallyBounded
  have hc : PolynomiallyBounded capacity := hcapacity.polynomiallyBounded
  have hpk : PolynomiallyBounded (fun n => c_kg * (n + 1) ^ d_kg) := by fun_prop
  have hct : PolynomiallyBounded (fun n => c_enc * (2 * n + 2 * pkBound n + 5) ^ d_enc) := by
    fun_prop
  have hpub : PolynomiallyBounded pubLen := by
    dsimp only [pubLen, publicKeyLengthBound]
    fun_prop
  have hch : PolynomiallyBounded (fun n => c_ch * (2 * n + pubLen n + 2) ^ d_ch) := by fun_prop
  have hgu : PolynomiallyBounded
      (fun n => c_gu * (2 * n + 2 * advChooseBudget n + ctBound n + 4) ^ d_gu) := by fun_prop
  have hkey_bound (n : ℕ) (keys : List Bool × List Bool)
      (hkeys : keys ∈ (ProbComp.eval (E.keyGen n)).support) :
      keys.1.length ≤ pkBound n ∧ keys.2.length ≤ capacity n :=
    ⟨(Nat.le_add_right _ _).trans (hkg_len n keys hkeys),
      (hwidth n keys hkeys).trans_le (hcapacity_le n)⟩
  have henc_bound (n : ℕ) (pk : List Bool) (bit : Bool) (hpk : pk.length ≤ pkBound n) :
      c_enc * ((encProd encUnary (encProd encBits encBool) (n, pk, bit)).length + 1) ^ d_enc ≤
        ctBound n := by
    have hin : (encProd encUnary (encProd encBits encBool) (n, pk, bit)).length + 1 ≤
        2 * n + 2 * pkBound n + 5 := by enc_len [List.length_singleton]
    exact Nat.mul_le_mul_left c_enc (Nat.pow_le_pow_left hin d_enc)
  refine ⟨c_kg, d_kg, c_enc, d_enc, c_ch, d_ch, c_gu, d_gu, evalKey, evalEncrypt, evalChoose,
    evalGuess, hevalKey, hevalEncrypt, hevalChoose, hevalGuess,
    fun n => hkey_law n (pkBound n) (by simp [pkBound, encUnary_apply]), hkey_bound, ?_, ?_, ?_,
    ?_, polynomiallyBounded_leveledChooseCoinBudget hd hc hpk hct hch,
    polynomiallyBounded_leveledGuessCoinBudget hd hc hct hch hgu,
    isPPT_leveledAdversary hencrypt hadversary hkeyGen hdepth hcapacity,
    isPPT_modLeveledAdversary_two_mul hkeyGen hencrypt hadversary hdepth hcapacity⟩
  · exact fun n pk bit hpk => ⟨henc_law (n, pk, bit) (ctBound n) (henc_bound n pk bit hpk),
      fun ct hct => (henc_len (n, pk, bit) ct hct).trans (henc_bound n pk bit hpk)⟩
  · exact fun n cut artifact hart => length_encPublicKey_support_publicKeyChainHybrid_le n
      (2 * budget n) cut (capacity n) (pkBound n) (ctBound n) (hkey_bound n)
      (fun keys hkeys b ct hct => (henc_len (n, keys.1, b) ct hct).trans
        (henc_bound n keys.1 b (hkey_bound n keys hkeys).1)) hart
  · intro n pk' hpk'
    change pk'.length ≤ pubLen n at hpk'
    have hch_le :
        c_ch * ((encProd encUnary encBits (n, pk')).length + 1) ^ d_ch ≤ advChooseBudget n :=
      Nat.mul_le_mul_left c_ch (Nat.pow_le_pow_left
        (by enc_len : (encProd encUnary encBits (n, pk')).length + 1 ≤ 2 * n + pubLen n + 2) d_ch)
    exact ⟨hchoose_law (n, pk') (advChooseBudget n) hch_le, fun choice hchoice =>
      ((Encryption.encChoiceOut_state_length_le encBool choice).trans
        (hchoose_len (n, pk') choice hchoice)).trans hch_le⟩
  · intro n state ct' hstate hct'
    change state.length ≤ advChooseBudget n at hstate
    change ct'.length ≤ ctBound n + 1 at hct'
    exact hguess_law (n, state, ct') (advGuessBudget n)
      (Nat.mul_le_mul_left c_gu (Nat.pow_le_pow_left (by enc_len) d_gu))

end Cslib.Crypto.Homomorphic.Leveled
