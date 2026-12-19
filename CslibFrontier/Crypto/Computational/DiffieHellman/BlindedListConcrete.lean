/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.BlindedFamily
public import CslibFrontier.Crypto.Computational.DiffieHellman.ListCDHFamily
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform-PPT baseline and enumeration attacks for Blinded-CDH and List-CDH

This module provides **original** uniform strict PPT baseline and enumeration attacks, together
with their exact fixed-group success probabilities and family-level lower bounds, against the
Blinded-CDH, two-point Blinded-CDH, and List-CDH experiments defined in
`CslibFrontier/Crypto/Computational/DiffieHellman/BlindedFamily.lean` and
`CslibFrontier/Crypto/Computational/DiffieHellman/ListCDHFamily.lean`.

1. **Blinded-CDH and two-point Blinded-CDH zero-guessing baselines**: `blindedZeroAdversary`
   outputs `⟨0, 0⟩` and `blindedPairZeroAdversary` outputs `⟨0, 1, 0, 0, 0⟩`. Both are uniform
   strict PPT and win in any prime-order group of order `q` with exact probability
   `(2 * q - 1) / q ^ 2` (matching the generic zero-exponent event for plain CDH), hence with
   probability at least `(2 * B - 1) / B ^ 2` across any setup supported on orders at most `B`.
2. **List-CDH prefix enumeration**: `enumListAdversary L` outputs
   `[0 • g, 1 • g, …, (L n - 1) • g]`. It is uniform strict PPT whenever `L` is polynomial time in
   unary, wins in any prime-order group of order `q` with exact probability
   `(q + (q - 1) * L) / q ^ 2` for `0 < L ≤ min Q q`, and achieves probability at least `L n / B`
   whenever `L n ≤ Q n`, `L n ≤ B`, and every group in `(setup n).support` has order at most `B`
   (including descriptors with `F.order d < L n`, where the list covers the whole group and
   succeeds with probability `1`).

**Scope note:** The attacks and bounds proved here are original rather than taken from
[BonehShoup2023], which is cited solely for the underlying Blinded-CDH and List-CDH experiments.
In particular, the `(2 * q - 1) / q ^ 2` zero-guessing baseline does not establish tightness of
the `2 / 2 ^ n` or `1 / 2 ^ n` fair-coin sampling losses of the reductions in `BlindedFamily.lean`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.blindedZeroAdversary`: uniform-PPT Blinded-CDH attacker
  outputting `⟨0, 0⟩` (with `@[simp]` equation
  `Cslib.Crypto.PrimeOrderGroupFamily.blindedZeroAdversary_apply`).
* `Cslib.Crypto.PrimeOrderGroupFamily.blindedPairZeroAdversary`: uniform-PPT two-point Blinded-CDH
  attacker outputting `⟨0, 1, 0, 0, 0⟩` (with `@[simp]` equation
  `Cslib.Crypto.PrimeOrderGroupFamily.blindedPairZeroAdversary_apply`).
* `Cslib.Crypto.PrimeOrderGroupFamily.enumListAdversary`: List-CDH prefix-enumeration attacker
  outputting `[0 • g, 1 • g, …, (L n - 1) • g]` (with `@[simp]` equation
  `Cslib.Crypto.PrimeOrderGroupFamily.enumListAdversary_apply`).

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_blindedZeroAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_blindedPairZeroAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_enumListAdversary`: uniform strict PPT certificates.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_blindedCDHExperiment_zero`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_blindedCDHPairExperiment_zero`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_listCDHExperiment_enumList`: exact
  fixed-group success probabilities in any prime-order group.
* `PrimeOrderGroupFamily.succProbability_blindedCDHGame_blindedZeroAdversary_ge`,
  `PrimeOrderGroupFamily.succProbability_blindedCDHPairGame_blindedPairZeroAdversary_ge`:
  lower bounds `(2 * B - 1) / B ^ 2` over setups whose supported group orders are at most `B`.
* `PrimeOrderGroupFamily.succProbability_listCDHGame_enumList_ge`: lower bound `L n / B` over
  setups whose supported group orders are at most `B`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.5.1 (Theorem 11.4, pp. 446–448), Section 21.11.4
  (p. 908), and Section 21.11.5 (Lemmas 21.7 and 21.8, pp. 910–911), for the underlying
  List-CDH and Blinded-CDH experiments.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Shared counting helpers -/

/-- Averaging a `ZMod q`-indexed game whose acceptance probability is `1` at `0` and `L / q` on
every nonzero index gives `(q + (q - 1) * L) / q ^ 2`. -/
private theorem succProbability_uniform_row_avg (q L : ℕ) [NeZero q] (f : ZMod q → Game)
    (hf : ∀ x : ZMod q, f x true = if x = 0 then 1 else (L : ℝ≥0∞) / q) :
    Game.succProbability ((PMF.uniformOfFintype (ZMod q)).bind f) =
      ((q : ℝ≥0) + ((q : ℝ≥0) - 1) * L) / (q : ℝ≥0) ^ 2 := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hsum : (PMF.uniformOfFintype (ZMod q)).bind f true =
      (q : ℝ≥0∞)⁻¹ * (1 + ((q - 1 : ℕ) : ℝ≥0∞) * ((L : ℝ≥0∞) / q)) := by
    simp only [PMF.bind_apply, tsum_fintype, hf, PMF.uniformOfFintype_apply, ZMod.card]
    rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
    simp only [↓reduceIte]
    have hrest : ∀ x ∈ Finset.univ.erase (0 : ZMod q),
        (if x = 0 then (1 : ℝ≥0∞) else (L : ℝ≥0∞) / q) = (L : ℝ≥0∞) / q :=
      fun _ hx => ite_eq_right_iff.mpr fun h0 => ((Finset.mem_erase.mp hx).left h0).elim
    rw [Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul]
  apply NNReal.eq
  rw [Game.coe_succProbability, hsum]
  ennreal_to_real
  rw [Nat.cast_sub hq1, Nat.cast_one]
  push_cast [NNReal.coe_sub (show (1 : ℝ≥0) ≤ q by exact_mod_cast hq1)]
  have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp

private theorem two_mul_sub_one_div_sq_anti {q B : ℕ} (hq : 1 ≤ q) (hqB : q ≤ B) :
    (2 * (B : ℝ≥0) - 1) / (B : ℝ≥0) ^ 2 ≤ (2 * (q : ℝ≥0) - 1) / (q : ℝ≥0) ^ 2 := by
  have hB : 1 ≤ B := hq.trans hqB
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  rw [← NNReal.coe_le_coe]
  push_cast [NNReal.coe_sub (show (1 : ℝ≥0) ≤ 2 * B by exact_mod_cast (by omega : 1 ≤ 2 * B)),
    NNReal.coe_sub (show (1 : ℝ≥0) ≤ 2 * q by exact_mod_cast (by omega : 1 ≤ 2 * q))]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqBR : (q : ℝ) ≤ B := by exact_mod_cast hqB
  have hdiff : 0 ≤ ((B : ℝ) - q) * (q * (B - 1) + B * (q - 1)) := by
    have : 0 ≤ (B : ℝ) - q := by linarith
    have : 0 ≤ (q : ℝ) * (B - 1) := by nlinarith
    have : 0 ≤ (B : ℝ) * (q - 1) := by nlinarith
    positivity
  linarith

private theorem blindedZero_game_ge (F : PrimeOrderGroupFamily) (setup : PMF F.Desc) (B : ℕ)
    (exp : F.Desc → Experiment) (hB : ∀ d ∈ setup.support, F.order d ≤ B)
    (hpt : ∀ d, Experiment.succProbability (exp d) =
      (2 * (F.order d : ℝ≥0) - 1) / (F.order d : ℝ≥0) ^ 2) :
    (2 * (B : ℝ≥0) - 1) / (B : ℝ≥0) ^ 2 ≤
      Game.succProbability (setup.bind fun d => ProbComp.eval (exp d)) :=
  Game.le_succProbability_bind_of_support setup _ fun d hd =>
    (two_mul_sub_one_div_sq_anti (F.prime_order d).one_le (hB d hd)).trans_eq (hpt d).symm

/-! ### 1. Blinded-CDH and two-point Blinded-CDH zero-guessing baselines -/

/-- Original uniform baseline attacker for Blinded-CDH: outputs exponent `0` and identity `0`. -/
def blindedZeroAdversary (F : PrimeOrderGroupFamily) : F.BlindedCDHAdversary :=
  fun _ _ _ _ _ _ => pure ⟨0, 0⟩

/-- Unfolding lemma for `blindedZeroAdversary`. -/
@[simp] theorem blindedZeroAdversary_apply (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (a b u v : F.Carrier d) :
    F.blindedZeroAdversary n d a b u v = pure ⟨0, 0⟩ := by
  rfl

/-- `blindedZeroAdversary` is uniform strict polynomial time. -/
theorem isPPT_blindedZeroAdversary (F : PrimeOrderGroupFamily) :
    F.blindedZeroAdversary.IsPPT := by
  have hcomp : ComputableInPolyTime
      (fun x : F.BlindedCDHInput => (0, F.encode x.groupParameters 0))
      F.encBlindedCDHInput (encProd encNat encBits) := by
    have hzero : ComputableInPolyTime
        (fun x : F.BlindedCDHInput => F.encode x.groupParameters 0)
        F.encBlindedCDHInput encBits :=
      F.computableInPolyTime_encode_zero (by polytime)
    polytime
  refine hcomp.isPPTOn.congr fun x => ?_
  simp only [blindedZeroAdversary, ZMod.val_zero, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.pure_map]

/-- In any prime-order group generated by `g`, `⟨0, 0⟩` wins `blindedCDHExperiment` with exact
probability `(2 * q - 1) / q ^ 2`. -/
theorem succProbability_blindedCDHExperiment_zero {G : Type} [AddCommGroup G] [DecidableEq G]
    (q : ℕ) [Fact q.Prime] [Module (ZMod q) G] (g : G)
    (hg : Function.Injective fun c : ZMod q => c • g) :
    Experiment.succProbability (blindedCDHExperiment q g fun _ _ _ _ => pure ⟨0, 0⟩) =
      (2 * (q : ℝ≥0) - 1) / (q : ℝ≥0) ^ 2 := by
  have hgame : ProbComp.eval (blindedCDHExperiment q g fun _ _ _ _ => pure ⟨0, 0⟩) =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).bind fun y => PMF.pure (decide (x = 0 ∨ y = 0)) := by
    have heq (α β x y : ZMod q) :
        decide ((0 : G) = blindedDH α x 0 (β • g) (y • g)) = decide (x = 0 ∨ y = 0) := by
      rw [blindedDH_smul_smul, zero_mul, sub_zero, zero_mul, sub_zero]
      have hiff : ((0 : G) = (x * y) • g) ↔ (x = 0 ∨ y = 0) := by
        rw [eq_comm, hg.eq_iff' (zero_smul (ZMod q) g), mul_eq_zero]
      exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, hiff])
    simp only [blindedCDHExperiment, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.pure_bind, heq, PMF.bind_const]
  rw [Experiment.succProbability, hgame, Game.succProbability,
    PMF.uniformOfFintype_bind_decide_or_eq_apply_true_toNNReal (0 : ZMod q) (0 : ZMod q),
    ZMod.card]

/-- Across any setup supported on groups of order at most `B`, `F.blindedZeroAdversary` succeeds
in `F.blindedCDHGame setup` with probability at least `(2 * B - 1) / B ^ 2`. -/
theorem succProbability_blindedCDHGame_blindedZeroAdversary_ge (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (n B : ℕ)
    (hB : ∀ d ∈ (setup n).support, F.order d ≤ B) :
    (2 * (B : ℝ≥0) - 1) / (B : ℝ≥0) ^ 2 ≤
      Game.succProbability (F.blindedCDHGame setup F.blindedZeroAdversary n) :=
  blindedZero_game_ge F (setup n) B _ hB fun d => by
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    exact succProbability_blindedCDHExperiment_zero (F.order d) (F.generator d)
      (F.smul_generator_injective d)

/-- Original uniform baseline attacker for two-point Blinded-CDH: outputs distinct exponents `0, 1`
and zero elements `⟨0, 0, 0⟩`. -/
def blindedPairZeroAdversary (F : PrimeOrderGroupFamily) : F.BlindedCDHPairAdversary :=
  fun _ _ _ _ _ => pure ⟨0, 1, 0, 0, 0⟩

/-- Unfolding lemma for `blindedPairZeroAdversary`. -/
@[simp] theorem blindedPairZeroAdversary_apply (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (a b u : F.Carrier d) :
    F.blindedPairZeroAdversary n d a b u = pure ⟨0, 1, 0, 0, 0⟩ := by
  rfl

/-- `blindedPairZeroAdversary` is uniform strict polynomial time. -/
theorem isPPT_blindedPairZeroAdversary (F : PrimeOrderGroupFamily) :
    F.blindedPairZeroAdversary.IsPPT := by
  have hzero : ComputableInPolyTime
      (fun x : F.BlindedCDHPairInput => F.encode x.groupParameters 0)
      F.encBlindedCDHPairInput encBits :=
    F.computableInPolyTime_encode_zero (by polytime)
  refine (encBlindedCDHPairAnswerWords_mk_polyTime
      (.const 0) (.const 1) hzero hzero hzero).isPPTOn.congr fun x => ?_
  have : Fact (F.order x.groupParameters).Prime := ⟨F.prime_order x.groupParameters⟩
  simp only [blindedPairZeroAdversary, blindedCDHPairAnswerWords, ZMod.val_zero, ZMod.val_one,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]

/-- In any prime-order group generated by `g`, `⟨0, 1, 0, 0, 0⟩` wins `blindedCDHPairExperiment`
with exact probability `(2 * q - 1) / q ^ 2`. -/
theorem succProbability_blindedCDHPairExperiment_zero {G : Type} [AddCommGroup G] [DecidableEq G]
    (q : ℕ) [Fact q.Prime] [Module (ZMod q) G] (g : G)
    (hg : Function.Injective fun c : ZMod q => c • g) :
    Experiment.succProbability (blindedCDHPairExperiment q g fun _ _ _ => pure ⟨0, 1, 0, 0, 0⟩) =
      (2 * (q : ℝ≥0) - 1) / (q : ℝ≥0) ^ 2 := by
  have heq (α β x : ZMod q) :
      decide ((0 : ZMod q) ≠ 1 ∧ (0 : G) = blindedDH α x 0 (β • g) 0 ∧
        (0 : G) = blindedDH α x 1 (β • g) 0) = decide (x - α = 0 ∨ β = 0) := by
    have h1 : (0 : G) = blindedDH α x 0 (β • g) 0 := by
      simp only [blindedDH, zero_mul, sub_zero, zero_smul, sub_self, smul_zero]
    have h2 : ((0 : G) = blindedDH α x 1 (β • g) 0) ↔ (x - α = 0 ∨ β = 0) := by
      have hzero : (0 : G) = (0 : ZMod q) • g := (zero_smul (ZMod q) g).symm
      rw [blindedDH, one_mul, one_smul, zero_sub, smul_neg, smul_smul, ← neg_smul, eq_comm, hzero,
        hg.eq_iff, neg_eq_zero, mul_eq_zero]
    have hiff : ((0 : ZMod q) ≠ 1 ∧ (0 : G) = blindedDH α x 0 (β • g) 0 ∧
        (0 : G) = blindedDH α x 1 (β • g) 0) ↔ (x - α = 0 ∨ β = 0) :=
      ⟨fun ⟨_, _, h⟩ => h2.mp h, fun h => ⟨zero_ne_one, h1, h2.mpr h⟩⟩
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, hiff])
  have hgame : ProbComp.eval (blindedCDHPairExperiment q g fun _ _ _ => pure ⟨0, 1, 0, 0, 0⟩) =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).bind fun y => PMF.pure (decide (x = 0 ∨ y = 0)) := by
    simp only [blindedCDHPairExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.pure_bind, heq]
    conv_rhs => rw [PMF.bind_comm]
    rhl_prob_le
    rhl_bind left with α
    rhl_step
    rhl_rnd using (Equiv.subRight α)
    rhl_pure
  rw [Experiment.succProbability, hgame, Game.succProbability,
    PMF.uniformOfFintype_bind_decide_or_eq_apply_true_toNNReal (0 : ZMod q) (0 : ZMod q),
    ZMod.card]

/-- Across any setup supported on groups of order at most `B`, `F.blindedPairZeroAdversary`
succeeds in `F.blindedCDHPairGame setup` with probability at least `(2 * B - 1) / B ^ 2`. -/
theorem succProbability_blindedCDHPairGame_blindedPairZeroAdversary_ge
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (n B : ℕ)
    (hB : ∀ d ∈ (setup n).support, F.order d ≤ B) :
    (2 * (B : ℝ≥0) - 1) / (B : ℝ≥0) ^ 2 ≤
      Game.succProbability (F.blindedCDHPairGame setup F.blindedPairZeroAdversary n) :=
  blindedZero_game_ge F (setup n) B _ hB fun d => by
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    exact succProbability_blindedCDHPairExperiment_zero (F.order d) (F.generator d)
      (F.smul_generator_injective d)

/-! ### 2. List-CDH prefix-enumeration attack -/

/-- Original uniform enumeration attacker for List-CDH: outputs
`[0 • g, 1 • g, …, (L n - 1) • g]`. -/
def enumListAdversary (F : PrimeOrderGroupFamily) (L : ℕ → ℕ) : F.ListCDHAdversary :=
  fun n d _ _ => pure (List.ofFn fun i : Fin (L n) => (i.val : ZMod (F.order d)) • F.generator d)

/-- Unfolding lemma for `enumListAdversary`. -/
@[simp] theorem enumListAdversary_apply (F : PrimeOrderGroupFamily) (L : ℕ → ℕ) (n : ℕ)
    (d : F.Desc) (s t : F.Carrier d) :
    F.enumListAdversary L n d s t =
      pure (List.ofFn fun i : Fin (L n) => (i.val : ZMod (F.order d)) • F.generator d) := by
  rfl

/-- `enumListAdversary L` is uniform strict polynomial time whenever `L` is computable in
polynomial time in unary. -/
theorem isPPT_enumListAdversary (F : PrimeOrderGroupFamily) {L : ℕ → ℕ}
    (hL : ComputableInPolyTime L encUnary encUnary) :
    (F.enumListAdversary L).IsPPT := by
  have hcomp : ComputableInPolyTime
      (fun x : F.CDHInput => (List.range (L x.secParam)).map
        fun i => F.smul (x.groupParameters, i, F.encode x.groupParameters
          (F.generator x.groupParameters)))
      F.encCDHInput (encList encBits) := by
    have hL' : ComputableInPolyTime (fun x : F.CDHInput => L x.secParam) F.encCDHInput encUnary :=
      hL.comp (by polytime)
    have hrng : ComputableInPolyTime (fun x : F.CDHInput => List.range (L x.secParam))
        F.encCDHInput (encList encUnary) := ComputableInPolyTime.range.comp hL'
    have hstep : ComputableInPolyTime
        (fun p : F.CDHInput × ℕ => F.smul (p.fst.groupParameters, p.snd,
          F.encode p.fst.groupParameters (F.generator p.fst.groupParameters)))
        (encProd F.encCDHInput encUnary) encBits := by
      have hd : ComputableInPolyTime (fun p : F.CDHInput × ℕ => p.fst.groupParameters)
          (encProd F.encCDHInput encUnary) F.encDesc := by polytime
      have hi : ComputableInPolyTime (fun p : F.CDHInput × ℕ => p.snd)
          (encProd F.encCDHInput encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by polytime)
      have hgen := F.computableInPolyTime_encode_generator hd
      exact F.computableInPolyTime_smul.comp (hd.prod (hi.prod hgen))
    exact ComputableInPolyTime.mapWithInput hrng hstep
  refine hcomp.isPPTOn.congr fun x => ?_
  have hlist :
      (List.ofFn fun i : Fin (L x.secParam) =>
          (i.val : ZMod (F.order x.groupParameters)) • F.generator x.groupParameters).map
        (F.encode x.groupParameters) =
      (List.range (L x.secParam)).map fun i => F.smul (x.groupParameters, i,
        F.encode x.groupParameters (F.generator x.groupParameters)) := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp [List.getElem_map, List.getElem_ofFn, List.getElem_range, F.smul_encode]
  simp only [enumListAdversary, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, hlist]

private theorem mem_enumList_take_of_val_lt {G : Type} [AddCommGroup G]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) {Q L : ℕ}
    (hLQ : L ≤ Q) {x : ZMod q} (hx : x.val < L) :
    x • g ∈ (List.ofFn fun i : Fin L => (i.val : ZMod q) • g).take Q := by
  rw [List.take_of_length_le (List.length_ofFn.le.trans hLQ)]
  have hmem := List.getElem_mem (l := List.ofFn fun i : Fin L => (i.val : ZMod q) • g)
    (n := x.val) (by simpa only [List.length_ofFn] using hx)
  simpa only [List.getElem_ofFn, ZMod.natCast_zmod_val] using hmem

private theorem mem_enumList_take_iff {G : Type} [AddCommGroup G]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)
    (hg : Function.Injective fun c : ZMod q => c • g) {Q L : ℕ}
    (hLQ : L ≤ Q) (hLq : L ≤ q) (x : ZMod q) :
    (x • g ∈ (List.ofFn fun i : Fin L => (i.val : ZMod q) • g).take Q) ↔ x.val < L := by
  refine ⟨fun hx => ?_, mem_enumList_take_of_val_lt q g hLQ⟩
  rw [List.take_of_length_le (List.length_ofFn.le.trans hLQ)] at hx
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  rw [List.length_ofFn] at hi
  rw [List.getElem_ofFn] at heq
  rwa [hg heq.symm, ZMod.val_natCast, Nat.mod_eq_of_lt (hi.trans_le hLq)]

private theorem eval_enumList_row {G : Type} [AddCommGroup G] [DecidableEq G]
    (q : ℕ) [Fact q.Prime] [Module (ZMod q) G] (g : G)
    (hg : Function.Injective fun c : ZMod q => c • g) {Q L : ℕ}
    (hL0 : 0 < L) (hLQ : L ≤ Q) (hLq : L ≤ q) (a : ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun b : ZMod q =>
      PMF.pure (decide ((a * b) • g ∈
        (List.ofFn fun i : Fin L => (i.val : ZMod q) • g).take Q))) true =
      if a = 0 then 1 else (L : ℝ≥0∞) / q := by
  simp_rw [mem_enumList_take_iff q g hg hLQ hLq]
  by_cases ha : a = 0
  · simp [ha, hL0]
  · simp only [ha, ↓reduceIte]
    trans (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {z : ZMod q | z.val < L}
    · rw [← PMF.toOuterMeasure_apply_singleton]
      rhl_prob_le
      rhl_rnd using (Equiv.mulLeft₀ a ha)
      rhl_pure
      simp only [Set.mem_singleton_iff, decide_eq_true_eq]
    rw [PMF.toOuterMeasure_uniformOfFintype, ZMod.card]
    have hcard : (Finset.univ.filter fun z : ZMod q => z.val < L).card = L := by
      refine (Finset.card_bij (s := Finset.range L) (fun i _ => (i : ZMod q))
        ?_ ?_ ?_).symm.trans (Finset.card_range L)
      · intro i hi
        rw [Finset.mem_range] at hi
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt (hi.trans_le hLq), hi]
      · intro i hi j hj heq
        rw [Finset.mem_range] at hi hj
        have hval := congrArg ZMod.val heq
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hi.trans_le hLq),
          Nat.mod_eq_of_lt (hj.trans_le hLq)] using hval
      · intro z hz
        exact ⟨z.val, Finset.mem_range.mpr (Finset.mem_filter.mp hz).right, ZMod.natCast_zmod_val z⟩
    simp only [Set.mem_ofPred_eq, hcard, div_eq_mul_inv]

/-- In any prime-order group generated by `g`, enumerating `L` multiples (`0 < L ≤ min Q q`)
wins `listCDHExperiment` with exact probability `(q + (q - 1) * L) / q ^ 2`. -/
theorem succProbability_listCDHExperiment_enumList {G : Type} [AddCommGroup G] [DecidableEq G]
    (q : ℕ) [Fact q.Prime] [Module (ZMod q) G] (g : G)
    (hg : Function.Injective fun c : ZMod q => c • g) (Q L : ℕ) (hL0 : 0 < L)
    (hLQ : L ≤ Q) (hLq : L ≤ q) :
    Experiment.succProbability (listCDHExperiment q g Q
        fun _ _ => pure (List.ofFn fun i : Fin L => (i.val : ZMod q) • g)) =
      ((q : ℝ≥0) + ((q : ℝ≥0) - 1) * L) / (q : ℝ≥0) ^ 2 := by
  simp only [Experiment.succProbability, listCDHExperiment, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind]
  exact succProbability_uniform_row_avg q L _ (eval_enumList_row q g hg hL0 hLQ hLq)

/-- Across any setup supported on groups of order at most `B`, with `L n ≤ Q n` and `L n ≤ B`,
`F.enumListAdversary L` succeeds with probability at least `L n / B` in `F.listCDHGame setup Q`. -/
theorem succProbability_listCDHGame_enumList_ge (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (Q L : ℕ → ℕ) (n B : ℕ)
    (hLQ : L n ≤ Q n) (hLB : L n ≤ B) (hB : ∀ d ∈ (setup n).support, F.order d ≤ B) :
    (L n : ℝ≥0) / B ≤ Game.succProbability (F.listCDHGame setup Q (F.enumListAdversary L) n) := by
  rcases Nat.eq_zero_or_pos (L n) with hL0 | hLpos
  · simp [hL0]
  obtain ⟨d₀, hd₀⟩ := (setup n).support_nonempty
  have hBpos : 0 < B := (F.prime_order d₀).pos.trans_le (hB d₀ hd₀)
  refine Game.le_succProbability_bind_of_support (setup n) _ fun d hd => ?_
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  by_cases hLq : L n ≤ F.order d
  · have hpt := succProbability_listCDHExperiment_enumList (F.order d) (F.generator d)
      (F.smul_generator_injective d) (Q n) (L n) hLpos hLQ hLq
    refine (?_ : (L n : ℝ≥0) / B ≤ _).trans_eq hpt.symm
    rw [← NNReal.coe_le_coe]
    push_cast [NNReal.coe_sub (show (1 : ℝ≥0) ≤ F.order d by
      exact_mod_cast (F.prime_order d).one_le)]
    have hqpos : (0 : ℝ) < F.order d := Nat.cast_pos.mpr (F.prime_order d).pos
    have hBposR : (0 : ℝ) < B := Nat.cast_pos.mpr hBpos
    rw [div_le_div_iff₀ hBposR (by positivity)]
    have h1 : 0 ≤ (L n : ℝ) * F.order d * ((B : ℝ) - F.order d) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (sub_nonneg.mpr (Nat.cast_le.mpr (hB d hd)))
    have h2 : 0 ≤ ((F.order d : ℝ) - L n) * B :=
      mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hLq)) (Nat.cast_nonneg _)
    linarith
  · have hall (a b : ZMod (F.order d)) :
        (a * b) • F.generator d ∈
          (List.ofFn fun i : Fin (L n) => (i.val : ZMod (F.order d)) • F.generator d).take (Q n) :=
      mem_enumList_take_of_val_lt (F.order d) (F.generator d) hLQ
        ((ZMod.val_lt _).trans (Nat.lt_of_not_ge hLq))
    have hone : ProbComp.eval (listCDHExperiment (F.order d) (F.generator d) (Q n)
        (F.enumListAdversary L n d)) = PMF.pure true := by
      simp only [listCDHExperiment, enumListAdversary, hall, decide_true, ProbComp.eval_bind,
        ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind, PMF.bind_const]
    have hsucc : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
    rw [hone, hsucc]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr hLB) zero_le

end Cslib.Crypto.PrimeOrderGroupFamily
