/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Kolmogorov.ChaitinOmega
import CslibFrontier.Foundations.Data.BitString.Primrec
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.Primrec
import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast

/-!
# Martin-Löf randomness, the Levin–Schnorr theorem, and Solovay tests

This module develops the general theory of Martin-Löf randomness on infinite binary sequences
`ℕ → Bool` under `Cslib.BitString.coinFlips`, proving the remaining directions of [LiVitanyi2019]
and [ShenUspenskyVereshchagin2017] on top of `ChaitinOmega.lean`:

* **Left-c.e. measure of effectively open cylinder unions**: for any computably enumerable set
  `{w | (e.eval (encode w)).Dom}` of binary prefixes, `reCoverMass e : ℕ → ℚ` is uniformly
  computable via its dyadic numerator `reCoverMassNum` and exponent `reCoverMassExp`
  (`primrec₂_reCoverMassNum`, `primrec₂_reCoverMassExp`, `reCoverMass_eq_div`), monotone, and
  converges to `(Cslib.BitString.coinFlips (⋃ w ∈ S, prefixCylinderList w)).toReal`
  (`tendsto_reCoverMass`).
* **Universal Martin-Löf test and full measure**: `universalMartinLofTest : MartinLofTest`
  captures every `T : MartinLofTest` (`exists_subset_universalMartinLofTest`), characterizes
  `IsMartinLofRandom` (`isMartinLofRandom_iff_passes_universalMartinLofTest`), and yields
  `ae_isMartinLofRandom : ∀ᵐ x ∂Cslib.BitString.coinFlips, IsMartinLofRandom x`.
* **Levin–Schnorr theorem** [LiVitanyi2019, ShenUspenskyVereshchagin2017]: an infinite binary
  sequence `x` is Martin-Löf random if and only if its initial segments have prefix-free complexity
  `n ≤ K(x ↾ n) + O(1)` (`isMartinLofRandom_iff_exists_le_complexity`,
  `isMartinLofRandom_iff_exists_le_ecomplexity`), invariant across prefix-free optimal decoders
  (`isMartinLofRandom_iff_exists_le_complexity_of_optimal`,
  `isMartinLofRandom_iff_exists_le_ecomplexity_of_optimal`).
* **Solovay tests and Borel normality**: `SolovayTest` and `PassesSolovayTest` are equivalent to
  Martin-Löf randomness (`passesSolovayTest_iff_isMartinLofRandom`); combined with sub-Gaussian
  Rademacher concentration this yields Borel's strong law of large numbers for every Martin-Löf
  random sequence (`tendsto_freq_true_of_isMartinLofRandom`) and for Chaitin's `Ω`
  (`tendsto_freq_true_chaitinOmega`).

## Main definitions

* `Cslib.Kolmogorov.reWords`: monotone enumeration of the prefixes accepted by a code `e`.
* `Cslib.Kolmogorov.finitePrefixMass`: exact `coinFlips`-measure of a finite list of cylinders.
* `Cslib.Kolmogorov.reCoverMass`, `Cslib.Kolmogorov.reCoverMassNum`,
  `Cslib.Kolmogorov.reCoverMassExp`: uniformly computable rational lower approximant to the
  measure of an r.e. union of cylinders together with its dyadic numerator and base-2 exponent.
* `Cslib.Kolmogorov.universalMartinLofTest`: a universal Martin-Löf randomness test.
* `Cslib.Kolmogorov.SolovayTest`, `Cslib.Kolmogorov.PassesSolovayTest`: Solovay randomness
  tests with finite sum of cylinder measures.

## Main results

* `Cslib.Kolmogorov.toReal_coinFlips_biUnion_list`, `Cslib.Kolmogorov.finitePrefixMass_nonneg`,
  `Cslib.Kolmogorov.finitePrefixMass_le_one`: measure characterization and bounds for
  `finitePrefixMass`.
* `Cslib.Kolmogorov.primrec₂_reCoverMassNum`, `Cslib.Kolmogorov.primrec₂_reCoverMassExp`,
  `Cslib.Kolmogorov.reCoverMass_eq_div`, `Cslib.Kolmogorov.reCoverMass_nonneg`,
  `Cslib.Kolmogorov.reCoverMass_le_one`, `Cslib.Kolmogorov.reCoverMass_le_coinFlips`,
  `Cslib.Kolmogorov.tendsto_reCoverMass`,
  `Cslib.Kolmogorov.exists_computable_approx_coinFlips_of_rePred`: uniform dyadic
  representation and left-c.e. measure of effectively open cylinder sets.
* `Cslib.Kolmogorov.DescriptionMethod.isPartrec_universalPrefixBits`: partial recursive
  evaluator for `universalPrefixBits`.
* `Cslib.Kolmogorov.exists_subset_universalMartinLofTest`,
  `Cslib.Kolmogorov.isMartinLofRandom_iff_passes_universalMartinLofTest`,
  `Cslib.Kolmogorov.ae_isMartinLofRandom`: universality and `coinFlips`-almost-everywhere
  randomness.
* `Cslib.Kolmogorov.le_complexity_of_isMartinLofRandom`,
  `Cslib.Kolmogorov.isMartinLofRandom_iff_exists_le_complexity`,
  `Cslib.Kolmogorov.isMartinLofRandom_iff_exists_le_ecomplexity`,
  `Cslib.Kolmogorov.isMartinLofRandom_iff_exists_le_complexity_of_optimal`,
  `Cslib.Kolmogorov.isMartinLofRandom_iff_exists_le_ecomplexity_of_optimal`:
  **Levin–Schnorr theorem** and its invariance across optimal prefix-free machines.
* `Cslib.Kolmogorov.passesSolovayTest_of_isMartinLofRandom`,
  `Cslib.Kolmogorov.isMartinLofRandom_of_forall_passesSolovayTest`,
  `Cslib.Kolmogorov.passesSolovayTest_iff_isMartinLofRandom`: equivalence of Solovay tests
  and Martin-Löf randomness.
* `Cslib.Kolmogorov.tendsto_freq_true_of_isMartinLofRandom`,
  `Cslib.Kolmogorov.tendsto_freq_true_chaitinOmega`: **Borel's strong law of large numbers** for
  Martin-Löf random sequences and Chaitin's `Ω`.

## References

* [M. Li, P. Vitányi, *An Introduction to Kolmogorov Complexity and Its
  Applications*][LiVitanyi2019]
* [A. Shen, V. A. Uspensky, N. Vereshchagin, *Kolmogorov Complexity and Algorithmic
  Randomness*][ShenUspenskyVereshchagin2017]
-/

public section

open scoped BigOperators ENNReal Filter Topology

namespace Cslib.Kolmogorov

open Encodable Denumerable Nat.Partrec Filter MeasureTheory

/-! ### Left-c.e. measure of effectively open cylinder unions -/

private def prefixUnionMaxLen (L : List (List Bool)) : ℕ :=
  (L.map List.length).foldl max 0

private def prefixUnionCount (L : List (List Bool)) : ℕ :=
  (Cslib.BitString.enumList (prefixUnionMaxLen L)).countP
    (fun v => L.any fun w => decide (w <+: v))

/-- Exact `coinFlips` measure in `ℚ` of the finite cylinder union
`⋃ w ∈ L, prefixCylinderList w`. -/
def finitePrefixMass (L : List (List Bool)) : ℚ :=
  (prefixUnionCount L : ℚ) * (2 : ℚ)⁻¹ ^ prefixUnionMaxLen L

private theorem length_le_prefixUnionMaxLen {L : List (List Bool)} {w : List Bool}
    (hw : w ∈ L) : w.length ≤ prefixUnionMaxLen L :=
  List.mem_le_foldl_max (List.mem_map_of_mem hw)

private theorem primrec_prefixUnionMaxLen : Primrec prefixUnionMaxLen :=
  (Primrec.list_foldl (Primrec.list_map .id (Primrec.list_length.comp .snd).to₂) (.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂).of_eq fun _ => rfl

private theorem primrec_prefixUnionCount : Primrec prefixUnionCount := by
  have hpred : PrimrecRel fun (v : List Bool) (L : List (List Bool)) => ∃ w ∈ L, w <+: v :=
    (PrimrecRel.exists_mem_list Primrec.list_isPrefix).swap
  refine (Primrec.list_length.comp <| hpred.listFilter.comp
    (Cslib.BitString.primrec_enumList.comp primrec_prefixUnionMaxLen) .id).of_eq fun L => ?_
  rw [prefixUnionCount, List.countP_eq_length_filter]
  congr 1
  exact List.filter_congr fun v _ => Bool.eq_iff_iff.mpr (by simp)

private theorem coinFlips_biUnion_list (L : List (List Bool)) :
    Cslib.BitString.coinFlips (⋃ w ∈ L, prefixCylinderList w) =
      (prefixUnionCount L : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ prefixUnionMaxLen L := by
  classical
  have hdep : ∀ x y : ℕ → Bool, (∀ i < prefixUnionMaxLen L, x i = y i) →
      (x ∈ ⋃ w ∈ L, prefixCylinderList w ↔ y ∈ ⋃ w ∈ L, prefixCylinderList w) := fun x y hxy => by
    simp only [Set.mem_iUnion, mem_prefixCylinderList]
    exact exists₂_congr fun w hw => forall_congr' fun i => by
      rw [hxy i (i.isLt.trans_le (length_le_prefixUnionMaxLen hw))]
  rw [show (⋃ w ∈ L, prefixCylinderList w) = {x | x ∈ ⋃ w ∈ L, prefixCylinderList w} from rfl,
    Cslib.BitString.coinFlips_setOf_eq_card_mul hdep, ENNReal.inv_pow, prefixUnionCount,
    Cslib.BitString.countP_enumList]
  congr 3
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop,
    List.any_eq_true, decide_eq_true_eq, mem_prefixCylinderList]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  have hwM := length_le_prefixUnionMaxLen hw
  refine ⟨fun h => List.prefix_iff_eq_take.mpr <| List.ext_getElem (by simp [hwM]) fun i hi _ => by
      simpa [Fin.val_injective.extend_apply y _ ⟨i, hi.trans_le hwM⟩] using (h ⟨i, hi⟩).symm,
    fun h i => by
      simpa [Fin.val_injective.extend_apply y _ ⟨i.val, i.isLt.trans_le hwM⟩] using
        (h.getElem i.isLt).symm⟩

/-- The real value of `finitePrefixMass L` equals the `coinFlips`-measure of the finite cylinder
union `⋃ w ∈ L, prefixCylinderList w`. -/
theorem toReal_coinFlips_biUnion_list (L : List (List Bool)) :
    (Cslib.BitString.coinFlips (⋃ w ∈ L, prefixCylinderList w)).toReal =
      (finitePrefixMass L : ℝ) := by
  simp [coinFlips_biUnion_list, finitePrefixMass, ENNReal.toReal_mul]

/-- Every finite cylinder union mass `finitePrefixMass L` is nonnegative. -/
theorem finitePrefixMass_nonneg (L : List (List Bool)) : 0 ≤ finitePrefixMass L :=
  mul_nonneg (Nat.cast_nonneg _) (by positivity)

/-- Every finite cylinder union mass `finitePrefixMass L` is at most `1`. -/
theorem finitePrefixMass_le_one (L : List (List Bool)) : finitePrefixMass L ≤ 1 := by
  rw [← Rat.cast_le (K := ℝ), Rat.cast_one, ← toReal_coinFlips_biUnion_list]
  ennreal_to_real using
    (prob_le_one : Cslib.BitString.coinFlips (⋃ w ∈ L, prefixCylinderList w) ≤ 1)

private def reCand (e : Code) (j : ℕ) : Option (List Bool) :=
  (decode (α := List Bool × ℕ) j).bind fun wf =>
    (Code.evaln wf.2 e (encode wf.1)).map fun _ => wf.1

private theorem primrec₂_reCand : Primrec₂ reCand :=
  Primrec₂.mk <| (Primrec.option_bind (Primrec.decode.comp .snd) <| Primrec₂.mk <|
    Primrec.option_map (Code.primrec_evaln.comp <|
      ((Primrec.snd.comp .snd).pair (Primrec.fst.comp .fst)).pair
        (Primrec.encode.comp (Primrec.fst.comp .snd)))
      (Primrec.fst.comp (Primrec.snd.comp .fst)).to₂).of_eq fun _ => rfl

/-- Stage-`t` distinct prefix list enumerated by partial recursive code `e`. -/
def reWords (e : Code) (t : ℕ) : List (List Bool) :=
  Nat.distinctValues (reCand e) t

theorem primrec₂_reWords : Primrec₂ reWords :=
  Primrec.distinctValues primrec₂_reCand

theorem mem_reWords_iff_exists_evaln {e : Code} {t : ℕ} {w : List Bool} :
    w ∈ reWords e t ↔
      ∃ j < t, ∃ wf ∈ decode (α := List Bool × ℕ) j,
        wf.1 = w ∧ (Code.evaln wf.2 e (encode wf.1)).isSome := by
  simp only [reWords, Nat.mem_distinctValues, reCand, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Option.isSome_iff_exists]
  exact ⟨fun ⟨j, hj, wf, hdec, y, hy, h⟩ => ⟨j, hj, wf, hdec, h, y, hy⟩,
    fun ⟨j, hj, wf, hdec, h, y, hy⟩ => ⟨j, hj, wf, hdec, y, hy, h⟩⟩

theorem exists_mem_reWords_iff_dom {e : Code} {w : List Bool} :
    (∃ t : ℕ, w ∈ reWords e t) ↔ (e.eval (encode w)).Dom := by
  simp only [mem_reWords_iff_exists_evaln, Option.isSome_iff_exists, Part.dom_iff_mem,
    Code.evaln_complete]
  exact ⟨fun ⟨_, _, _, ⟨_, _⟩, _, rfl, y, hy⟩ => ⟨y, _, hy⟩, fun ⟨y, f, hf⟩ =>
    ⟨encode (w, f) + 1, encode (w, f), Nat.lt_succ_self _, (w, f), encodek _, rfl, y, hf⟩⟩

/-- Uniformly computable monotone rational lower approximant to the `coinFlips`-measure of the
effectively open union `⋃ w ∈ {w | (e.eval (encode w)).Dom}, prefixCylinderList w`.
Because `ℚ` has no canonical Mathlib `Primcodable` instance, uniform primitive-recursive
computability of the exact dyadic numerator and base-2 exponent representing `reCoverMass e t` is
given by `reCoverMassNum`, `reCoverMassExp`, `primrec₂_reCoverMassNum`,
`primrec₂_reCoverMassExp`, and `reCoverMass_eq_div` (alongside the non-uniform `REPred` corollary
`exists_computable_approx_coinFlips_of_rePred`). -/
def reCoverMass (e : Code) (t : ℕ) : ℚ :=
  finitePrefixMass (reWords e t)

/-- Uniform dyadic numerator (`prefixUnionCount (reWords e t)`) representing `reCoverMass e t` as
`(reCoverMassNum e t : ℚ) / 2 ^ reCoverMassExp e t`. -/
def reCoverMassNum (e : Code) (t : ℕ) : ℕ :=
  prefixUnionCount (reWords e t)

/-- Uniform dyadic base-2 exponent (`prefixUnionMaxLen (reWords e t)`) representing
`reCoverMass e t` as `(reCoverMassNum e t : ℚ) / 2 ^ reCoverMassExp e t`. -/
def reCoverMassExp (e : Code) (t : ℕ) : ℕ :=
  prefixUnionMaxLen (reWords e t)

/-- Uniform primitive recursiveness of `reCoverMassNum` in `(e, t)`. -/
theorem primrec₂_reCoverMassNum : Primrec₂ reCoverMassNum :=
  Primrec₂.mk <| (primrec_prefixUnionCount.comp primrec₂_reWords.to₂).of_eq fun _ => rfl

/-- Uniform primitive recursiveness of `reCoverMassExp` in `(e, t)`. -/
theorem primrec₂_reCoverMassExp : Primrec₂ reCoverMassExp :=
  Primrec₂.mk <| (primrec_prefixUnionMaxLen.comp primrec₂_reWords.to₂).of_eq fun _ => rfl

/-- Exact dyadic decomposition of `reCoverMass e t` into `reCoverMassNum e t` and
`2 ^ reCoverMassExp e t`. -/
theorem reCoverMass_eq_div (e : Code) (t : ℕ) :
    reCoverMass e t = (reCoverMassNum e t : ℚ) / 2 ^ reCoverMassExp e t := by
  simp [reCoverMass, reCoverMassNum, reCoverMassExp, finitePrefixMass, inv_pow, div_eq_mul_inv]

/-- Each rational approximant `reCoverMass e t` is nonnegative. -/
theorem reCoverMass_nonneg (e : Code) (t : ℕ) : 0 ≤ reCoverMass e t :=
  finitePrefixMass_nonneg (reWords e t)

private theorem monotone_biUnion_reWords (e : Code) :
    Monotone fun t => ⋃ w ∈ reWords e t, prefixCylinderList w := fun _ _ hmn =>
  Set.iUnion₂_mono' fun w hw =>
    ⟨w, (Nat.distinctValues_prefix (reCand e) hmn).subset hw, Set.Subset.rfl⟩

theorem monotone_reCoverMass (e : Code) : Monotone (reCoverMass e) := fun _ _ hmn => by
  have hm := measure_mono (μ := Cslib.BitString.coinFlips) (monotone_biUnion_reWords e hmn)
  ennreal_to_real at hm
  exact_mod_cast (toReal_coinFlips_biUnion_list _ ▸ toReal_coinFlips_biUnion_list _ ▸ hm)

theorem reCoverMass_le_one (e : Code) (t : ℕ) : reCoverMass e t ≤ 1 :=
  finitePrefixMass_le_one (reWords e t)

/-- **Left-c.e. measure of effectively open cylinder sets**: uniformly in a code `e`, the rational
approximants `reCoverMass e t` converge from below to the `coinFlips`-measure of
`⋃ w ∈ {w | (e.eval (encode w)).Dom}, prefixCylinderList w`. -/
theorem tendsto_reCoverMass (e : Code) :
    Tendsto (fun t => (reCoverMass e t : ℝ)) atTop
      (𝓝 (Cslib.BitString.coinFlips
        (⋃ w ∈ {w | (e.eval (encode w)).Dom}, prefixCylinderList w)).toReal) := by
  have hU : (⋃ w ∈ {w | (e.eval (encode w)).Dom}, prefixCylinderList w) =
      ⋃ t, ⋃ w ∈ reWords e t, prefixCylinderList w := by
    simp only [Set.mem_ofPred_eq, ← exists_mem_reWords_iff_dom, Set.iUnion_exists]
    exact Set.iUnion_comm _
  rw [hU]
  exact ((ENNReal.continuousAt_toReal (measure_ne_top Cslib.BitString.coinFlips _)).tendsto.comp
    (MeasureTheory.tendsto_measure_iUnion_atTop (monotone_biUnion_reWords e))).congr fun t =>
      toReal_coinFlips_biUnion_list (reWords e t)

/-- Every approximant `reCoverMass e t` bounds
`(Cslib.BitString.coinFlips (⋃ w ∈ {w | (e.eval (encode w)).Dom}, prefixCylinderList w)).toReal`
from below. -/
theorem reCoverMass_le_coinFlips (e : Code) (t : ℕ) :
    (reCoverMass e t : ℝ) ≤
      (Cslib.BitString.coinFlips
        (⋃ w ∈ {w | (e.eval (encode w)).Dom}, prefixCylinderList w)).toReal :=
  Monotone.ge_of_tendsto (f := fun s => (reCoverMass e s : ℝ))
    (fun _ _ h => Rat.cast_mono (monotone_reCoverMass e h)) (tendsto_reCoverMass e) t

/-- Every computably enumerable prefix set `S : Set (List Bool)` has a computable monotone rational
sequence converging from below to `(coinFlips (⋃ w ∈ S, prefixCylinderList w)).toReal`. -/
theorem exists_computable_approx_coinFlips_of_rePred {S : Set (List Bool)} (hS : REPred (· ∈ S)) :
    ∃ (num den : ℕ → ℕ), Computable num ∧ Computable den ∧ (∀ t, 0 < den t) ∧
      Monotone (fun t => (num t : ℝ) / (den t : ℝ)) ∧
      Tendsto (fun t => (num t : ℝ) / (den t : ℝ)) atTop
        (𝓝 (Cslib.BitString.coinFlips (⋃ w ∈ S, prefixCylinderList w)).toReal) := by
  obtain ⟨e, he⟩ := rePred_iff_exists_code.mp hS
  have hratio (t : ℕ) : (reCoverMassNum e t : ℝ) / ((2 ^ reCoverMassExp e t : ℕ) : ℝ) =
      (reCoverMass e t : ℝ) := by
    simp [reCoverMass_eq_div]
  refine ⟨reCoverMassNum e, fun t => 2 ^ reCoverMassExp e t,
    (primrec₂_reCoverMassNum.comp (.const e) .id).to_comp,
    (primrec_two_pow.comp (primrec₂_reCoverMassExp.comp (.const e) .id)).to_comp,
    fun _ => by positivity,
    fun a b hab => by simpa only [hratio] using Rat.cast_mono (monotone_reCoverMass e hab), ?_⟩
  rw [show S = {w | (e.eval (encode w)).Dom} from Set.ext he]
  exact (tendsto_reCoverMass e).congr fun t => (hratio t).symm

/-! ### Capped effective tests and a universal Martin-Löf test -/

private def mlCand (ek : Code × ℕ) (j : ℕ) : Option (List Bool) :=
  (decode (α := List Bool × ℕ) j).bind fun wf =>
    (Code.evaln wf.2 ek.1 (encode (ek.2, wf.1))).map fun _ => wf.1

private theorem primrec₂_mlCand : Primrec₂ mlCand :=
  Primrec₂.mk <| (Primrec.option_bind (Primrec.decode.comp .snd) <| Primrec₂.mk <|
    Primrec.option_map (Code.primrec_evaln.comp <|
      ((Primrec.snd.comp .snd).pair (Primrec.fst.comp (Primrec.fst.comp .fst))).pair
        (Primrec.encode.comp ((Primrec.snd.comp (Primrec.fst.comp .fst)).pair
          (Primrec.fst.comp .snd))))
      (Primrec.fst.comp (Primrec.snd.comp .fst)).to₂).of_eq fun _ => rfl

private def mlCappedStep (ek : Code × ℕ) (j : ℕ) (acc : List (List Bool)) : List (List Bool) :=
  match mlCand ek j with
  | Option.none => acc
  | some w =>
    let cand := w :: acc
    if prefixUnionCount cand * 2 ^ ek.2 ≤ 2 ^ prefixUnionMaxLen cand then cand else acc

private theorem primrec_mlCappedStep :
    Primrec fun arg : (Code × ℕ) × (ℕ × List (List Bool)) =>
      mlCappedStep arg.1 arg.2.1 arg.2.2 := by
  have hcons : Primrec fun q : ((Code × ℕ) × (ℕ × List (List Bool))) × List Bool =>
      q.2 :: q.1.2.2 :=
    Primrec.list_cons.comp .snd (Primrec.snd.comp (Primrec.snd.comp .fst))
  refine (Primrec.option_casesOn (primrec₂_mlCand.comp .fst (Primrec.fst.comp .snd))
    (Primrec.snd.comp .snd) <| Primrec.to₂ <| Primrec.ite
      (Primrec.nat_le.comp
        (Primrec.nat_mul.comp (primrec_prefixUnionCount.comp hcons)
          (primrec_two_pow.comp (Primrec.snd.comp (Primrec.fst.comp .fst))))
        (primrec_two_pow.comp (primrec_prefixUnionMaxLen.comp hcons)))
      hcons (Primrec.snd.comp (Primrec.snd.comp .fst))).of_eq fun _ => ?_
  simp only [mlCappedStep]
  cases mlCand _ _ <;> rfl

private theorem nat_mul_two_pow_le_iff_ennreal (c k M : ℕ) :
    c * 2 ^ k ≤ 2 ^ M ↔ (c : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ M ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ennreal_toReal, inv_pow, mul_inv_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ M),
    ← div_eq_inv_mul, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)]
  exact_mod_cast Iff.rfl

private theorem exists_mlCand_eq_some_iff {ek : Code × ℕ} {w : List Bool} :
    (∃ j : ℕ, mlCand ek j = some w) ↔ (ek.1.eval (encode (ek.2, w))).Dom := by
  simp only [mlCand, Option.bind_eq_some_iff, Option.map_eq_some_iff, Part.dom_iff_mem,
    Code.evaln_complete]
  exact ⟨fun ⟨_, ⟨_, _⟩, _, y, hy, rfl⟩ => ⟨y, _, hy⟩,
    fun ⟨y, f, hf⟩ => ⟨encode (w, f), (w, f), encodek _, y, hf, rfl⟩⟩

private def mlCappedList (ek : Code × ℕ) : ℕ → List (List Bool)
  | 0 => []
  | n + 1 => mlCappedStep ek n (mlCappedList ek n)

private theorem primrec₂_mlCappedList : Primrec₂ mlCappedList :=
  (Primrec.nat_rec (.const []) primrec_mlCappedStep.to₂).of_eq fun ek n => by
    induction n <;> simp_all [mlCappedList]

private theorem mlCappedList_subset_mono (ek : Code × ℕ) {m n : ℕ} (hmn : m ≤ n) :
    mlCappedList ek m ⊆ mlCappedList ek n := by
  induction hmn with
  | refl => exact List.Subset.refl _
  | step _ ih =>
    refine ih.trans fun w hw => ?_
    simp only [mlCappedList, mlCappedStep]
    cases mlCand ek _ with
    | none => exact hw
    | some _ =>
      dsimp only
      split_ifs <;> simp [hw]

private theorem mlCappedList_spec (ek : Code × ℕ) (n : ℕ) :
    prefixUnionCount (mlCappedList ek n) * 2 ^ ek.2 ≤
        2 ^ prefixUnionMaxLen (mlCappedList ek n) ∧
      ∀ w ∈ mlCappedList ek n, (ek.1.eval (encode (ek.2, w))).Dom := by
  induction n with
  | zero => simp [mlCappedList, prefixUnionCount, prefixUnionMaxLen]
  | succ n ih =>
    simp only [mlCappedList, mlCappedStep]
    cases hcand : mlCand ek n with
    | none => exact ih
    | some w =>
      dsimp only
      split_ifs with hcap
      · exact ⟨hcap, fun u hu => (List.mem_cons.mp hu).elim
          (· ▸ exists_mlCand_eq_some_iff.mp ⟨n, hcand⟩) (ih.2 u)⟩
      · exact ih

private theorem coinFlips_iUnion_mlCapped_le (ek : Code × ℕ) :
    Cslib.BitString.coinFlips
      (⋃ w ∈ {w | ∃ n : ℕ, w ∈ mlCappedList ek n}, prefixCylinderList w) ≤
      (2 : ℝ≥0∞)⁻¹ ^ ek.2 := by
  simp only [Set.mem_ofPred_eq, Set.iUnion_exists]
  rw [Set.iUnion_comm]
  refine le_of_tendsto (MeasureTheory.tendsto_measure_iUnion_atTop fun _ _ hmn =>
    Set.iUnion₂_mono' fun w hw => ⟨w, mlCappedList_subset_mono ek hmn hw, le_rfl⟩)
    (Eventually.of_forall fun n => ?_)
  rw [Function.comp_apply, coinFlips_biUnion_list]
  exact (nat_mul_two_pow_le_iff_ennreal _ _ _).mp (mlCappedList_spec ek n).1

private theorem mlCapped_eq_all_of_measure_le (e : Code) (k : ℕ)
    (hle : Cslib.BitString.coinFlips
      (⋃ w ∈ {w | (e.eval (encode (k, w))).Dom}, prefixCylinderList w) ≤ (2 : ℝ≥0∞)⁻¹ ^ k)
    {w : List Bool} (hw : (e.eval (encode (k, w))).Dom) :
    ∃ n : ℕ, w ∈ mlCappedList (e, k) n := by
  obtain ⟨j, hcand⟩ := exists_mlCand_eq_some_iff (ek := (e, k)).mpr hw
  refine ⟨j + 1, ?_⟩
  have hsub : (⋃ u ∈ w :: mlCappedList (e, k) j, prefixCylinderList u) ⊆
      ⋃ u ∈ {u | (e.eval (encode (k, u))).Dom}, prefixCylinderList u :=
    Set.iUnion₂_subset fun u hu => Set.subset_iUnion₂_of_subset u
      ((List.mem_cons.mp hu).elim (· ▸ hw) fun hu' => (mlCappedList_spec (e, k) j).2 u hu') le_rfl
  have hm := (measure_mono hsub).trans hle
  rw [coinFlips_biUnion_list, ← nat_mul_two_pow_le_iff_ennreal] at hm
  simp [mlCappedList, mlCappedStep, hcand, hm]

private theorem primrecRel_mem : PrimrecRel fun (L : List (List Bool)) (w : List Bool) => w ∈ L :=
  (PrimrecRel.exists_mem_list Primrec.eq).of_eq fun _ _ => by simp

private theorem computablePred_mem_mlCappedList :
    ComputablePred fun arg : (ℕ × List Bool) × (ℕ × ℕ) =>
      arg.1.2 ∈ mlCappedList (ofNat Code arg.2.1, arg.1.1 + arg.2.1 + 1) arg.2.2 :=
  (primrecRel_mem.comp
    (primrec₂_mlCappedList.comp
      (((Primrec.ofNat Code).comp (Primrec.fst.comp .snd)).pair
        (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))))
      (Primrec.snd.comp .snd))
    (Primrec.snd.comp .fst)).computablePred

private theorem tsum_two_inv_pow_shift (m : ℕ) :
    (∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + i + 1)) = (2 : ℝ≥0∞)⁻¹ ^ m := by
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.inv_two_add_inv_two]
    exact ENNReal.add_sub_cancel_right (by norm_num)
  simp_rw [add_right_comm m _ 1, pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [hsub, inv_inv, pow_one, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    mul_one]

/-- A **universal Martin-Löf randomness test**, combining every effective randomness test `i : ℕ`
with shifted tolerance `(m + i + 1)` so its level-`m` union has measure at most `2⁻¹ ^ m`. -/
def universalMartinLofTest : MartinLofTest where
  cover m := {w | ∃ jn : ℕ × ℕ, w ∈ mlCappedList (ofNat Code jn.1, m + jn.1 + 1) jn.2}
  re := ForMathlib.ComputablePred.rePred_exists computablePred_mem_mlCappedList
  measure_le m := by
    let U : Set (ℕ → Bool) := ⋃ j : ℕ,
      ⋃ w ∈ {w | ∃ n : ℕ, w ∈ mlCappedList (ofNat Code j, m + j + 1) n},
        prefixCylinderList w
    have hu : (⋃ w ∈ {w | ∃ jn : ℕ × ℕ,
        w ∈ mlCappedList (ofNat Code jn.1, m + jn.1 + 1) jn.2},
        prefixCylinderList w) = U := by
      ext x
      simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun ⟨w, ⟨⟨j, n⟩, hw⟩, hx⟩ => ⟨j, w, ⟨n, hw⟩, hx⟩,
        fun ⟨j, w, ⟨n, hw⟩, hx⟩ => ⟨w, ⟨⟨j, n⟩, hw⟩, hx⟩⟩
    rw [hu]
    calc Cslib.BitString.coinFlips U
      _ ≤ ∑' j : ℕ, Cslib.BitString.coinFlips
          (⋃ w ∈ {w | ∃ n : ℕ, w ∈ mlCappedList (ofNat Code j, m + j + 1) n},
            prefixCylinderList w) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + j + 1) :=
          tsum_le_tsum fun j => coinFlips_iUnion_mlCapped_le (ofNat Code j, m + j + 1)
      _ = (2 : ℝ≥0∞)⁻¹ ^ m := tsum_two_inv_pow_shift m

/-- **Universality of `universalMartinLofTest`**: every Martin-Löf test `T` has a constant index
shift `d` such that level `m + d` of `T` is contained in level `m` of
`universalMartinLofTest`. -/
theorem exists_subset_universalMartinLofTest (T : MartinLofTest) :
    ∃ d : ℕ, ∀ m : ℕ, T.cover (m + d) ⊆ universalMartinLofTest.cover m := by
  obtain ⟨e, he⟩ := rePred_iff_exists_code.mp T.re
  refine ⟨encode e + 1, fun m w hw => ?_⟩
  have hset : {u | (e.eval (encode (m + encode e + 1, u))).Dom} = T.cover (m + encode e + 1) :=
    Set.ext fun u => (he (m + encode e + 1, u)).symm
  obtain ⟨n, hn⟩ := mlCapped_eq_all_of_measure_le e (m + encode e + 1)
    (hset ▸ T.measure_le _) ((he _).mp (by rwa [← add_assoc] at hw))
  exact ⟨(encode e, n), by simpa [ofNat_encode] using hn⟩

/-- An infinite sequence `x` is Martin-Löf random if and only if it passes
`universalMartinLofTest`. -/
theorem isMartinLofRandom_iff_passes_universalMartinLofTest (x : ℕ → Bool) :
    IsMartinLofRandom x ↔
      ∃ m : ℕ, x ∉ ⋃ w ∈ universalMartinLofTest.cover m, prefixCylinderList w :=
  ⟨fun hx => hx universalMartinLofTest, fun ⟨m, hm⟩ T =>
    let ⟨d, hd⟩ := exists_subset_universalMartinLofTest T
    ⟨m + d, fun hx => hm (Set.iUnion₂_mono' (fun w hw => ⟨w, hd m hw, Set.Subset.rfl⟩) hx)⟩⟩

/-- **Full measure of Martin-Löf randomness**: `coinFlips`-almost every infinite binary sequence
is Martin-Löf random. -/
theorem ae_isMartinLofRandom : ∀ᵐ x ∂Cslib.BitString.coinFlips, IsMartinLofRandom x := by
  rw [ae_iff, show {x | ¬IsMartinLofRandom x} =
      ⋂ m : ℕ, ⋃ w ∈ universalMartinLofTest.cover m, prefixCylinderList w by
    ext x
    simp [isMartinLofRandom_iff_passes_universalMartinLofTest]]
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
    fun m => (measure_mono (Set.iInter_subset _ m)).trans (universalMartinLofTest.measure_le m))
    bot_le

/-! ### The Levin–Schnorr theorem -/

private theorem tsum_universalPrefixBits_ennreal_le_one :
    (∑' q : DescriptionMethod.universalPrefixBits.haltingSet,
      (2 : ℝ≥0∞)⁻¹ ^ (q : List Bool).length) ≤ 1 := by
  have hpow (n : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ n = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by
    simp [ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos, ENNReal.inv_pow]
  simp_rw [hpow]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    DescriptionMethod.isPrefixFree_universalPrefixBits.summable_two_inv_pow_length]
  exact ENNReal.ofReal_le_one.mpr
    DescriptionMethod.isPrefixFree_universalPrefixBits.tsum_two_inv_pow_length_le_one

private abbrev compressTestCover (m : ℕ) : Set (List Bool) :=
  {w | ∃ q : List Bool,
    DescriptionMethod.universalPrefixBits.Produces q w ∧ q.length + m ≤ w.length}

private theorem compressTest_re :
    REPred fun mw : ℕ × List Bool => mw.2 ∈ compressTestCover mw.1 := by
  refine (ForMathlib.ComputablePred.rePred_exists
    (p := fun (mw : ℕ × List Bool) (k : ℕ) => ∃ qn ∈ DescriptionMethod.universalPrefixCand k,
      (decode (α := List Bool) qn.2).getD [] = mw.2 ∧ qn.1.length + mw.1 ≤ mw.2.length) <|
    ComputablePred.exists_mem_option
      (p := fun (p : (ℕ × List Bool) × ℕ) (qn : List Bool × ℕ) =>
        (decode (α := List Bool) qn.2).getD [] = p.1.2 ∧ qn.1.length + p.1.1 ≤ p.1.2.length)
      (Cslib.ForMathlib.ComputablePred.and
        (ComputablePred.eq
          ((Primrec.option_getD.comp Primrec.decode (.const [])).to_comp.comp
            (Computable.snd.comp .snd))
          (Computable.snd.comp (Computable.fst.comp .fst)))
        (ComputablePred.nat_le
          (Primrec.nat_add.to_comp.comp
            (Primrec.list_length.to_comp.comp (Computable.fst.comp .snd))
            (Computable.fst.comp (Computable.fst.comp .fst)))
          (Primrec.list_length.to_comp.comp (Computable.snd.comp (Computable.fst.comp .fst)))))
      (DescriptionMethod.primrec_universalPrefixCand.to_comp.comp .snd)).of_eq fun ⟨m, w⟩ => ?_
  simp only [compressTestCover, Set.mem_ofPred_eq, DescriptionMethod.universalPrefixBits,
    DescriptionMethod.map_produces_iff,
    DescriptionMethod.produces_iff_exists_mem_universalPrefixTable,
    DescriptionMethod.universalPrefixTable, Nat.mem_distinctValues, Option.mem_def]
  exact ⟨fun ⟨k, qn, hqn, hdec, hlen⟩ =>
      ⟨qn.1, ⟨qn.2, ⟨k + 1, k, Nat.lt_succ_self k, hqn⟩, hdec⟩, hlen⟩,
    fun ⟨q, ⟨n, ⟨_, k, _, hqn⟩, hdec⟩, hlen⟩ => ⟨k, (q, n), hqn, hdec, hlen⟩⟩

private theorem compressTest_measure_le (m : ℕ) :
    Cslib.BitString.coinFlips (⋃ w ∈ compressTestCover m, prefixCylinderList w) ≤
      (2 : ℝ≥0∞)⁻¹ ^ m := by
  let H := DescriptionMethod.universalPrefixBits.haltingSet
  have hsub : (⋃ w ∈ compressTestCover m, prefixCylinderList w) ⊆
      ⋃ q : H, ⋃ (_ : q.val.length + m ≤ q.property.choose.length),
        prefixCylinderList q.property.choose :=
    Set.iUnion₂_subset fun w ⟨q, hqw, hlen⟩ => by
      refine Set.subset_iUnion_of_subset ⟨q, w, hqw⟩ ?_
      rw [DescriptionMethod.Produces.unique (⟨q, w, hqw⟩ : H).property.choose_spec hqw]
      exact Set.subset_iUnion_of_subset hlen le_rfl
  calc Cslib.BitString.coinFlips (⋃ w ∈ compressTestCover m, prefixCylinderList w)
    _ ≤ ∑' q : H, Cslib.BitString.coinFlips
          (⋃ (_ : q.val.length + m ≤ q.property.choose.length),
            prefixCylinderList q.property.choose) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' q : H, (2 : ℝ≥0∞)⁻¹ ^ m * (2 : ℝ≥0∞)⁻¹ ^ q.val.length := tsum_le_tsum fun q => by
        by_cases h : q.val.length + m ≤ q.property.choose.length
        · simpa [h, coinFlips_prefixCylinderList, ENNReal.inv_pow, ← pow_add, add_comm m] using
            pow_le_pow_right_of_le_one (a := (2 : ℝ≥0∞)⁻¹) (by norm_num) h
        · simp [h]
    _ = (2 : ℝ≥0∞)⁻¹ ^ m * ∑' q : H, (2 : ℝ≥0∞)⁻¹ ^ q.val.length := ENNReal.tsum_mul_left
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ m :=
        (mul_le_mul_right tsum_universalPrefixBits_ennreal_le_one _).trans_eq (mul_one _)

/-- Compressibility Martin-Löf test at redundancy threshold `m`: words `w` compressed by at least
`m` bits under `universalPrefixBits`. -/
private def compressTest : MartinLofTest where
  cover := compressTestCover
  re := compressTest_re
  measure_le := compressTest_measure_le

/-- **Levin–Schnorr randomness theorem (converse direction)** [LiVitanyi2019],
[ShenUspenskyVereshchagin2017]: every Martin-Löf random infinite bit sequence `x` has prefix-free
incompressible initial segments `n ≤ K(x ↾ n) + c` for a uniform constant `c`. -/
theorem le_complexity_of_isMartinLofRandom {x : ℕ → Bool} (hx : IsMartinLofRandom x) :
    ∃ c : ℕ, ∀ n : ℕ,
      n ≤ DescriptionMethod.universalPrefixBits.complexity
        (List.ofFn fun i : Fin n => x i) + c := by
  obtain ⟨m, hm⟩ := hx compressTest
  refine ⟨m, fun n => ?_⟩
  by_contra! hlt
  obtain ⟨q, hq, hqlen⟩ := DescriptionMethod.exists_length_eq_complexity
    (DescriptionMethod.ecomplexity_universalPrefixBits_ne_top (List.ofFn fun i : Fin n => x i))
  exact hm (Set.mem_iUnion₂.mpr
    ⟨_, ⟨q, hq, by grind [List.length_ofFn]⟩, mem_prefixCylinderList.mpr fun _ => by simp⟩)

/-- **Levin–Schnorr theorem**: an infinite bit sequence `x` is Martin-Löf random if and only if
every initial segment `x ↾ n` has prefix-free complexity at least `n - c` for some constant
`c`. -/
theorem isMartinLofRandom_iff_exists_le_complexity (x : ℕ → Bool) :
    IsMartinLofRandom x ↔
      ∃ c : ℕ, ∀ n : ℕ,
        n ≤ DescriptionMethod.universalPrefixBits.complexity
          (List.ofFn fun i : Fin n => x i) + c :=
  ⟨le_complexity_of_isMartinLofRandom, isMartinLofRandom_of_le_complexity⟩

/-- Extended-natural (`ℕ∞`) form of the **Levin–Schnorr theorem**. -/
theorem isMartinLofRandom_iff_exists_le_ecomplexity (x : ℕ → Bool) :
    IsMartinLofRandom x ↔
      ∃ c : ℕ, ∀ n : ℕ,
        (n : ℕ∞) ≤ DescriptionMethod.universalPrefixBits.ecomplexity
          (List.ofFn fun i : Fin n => x i) + c := by
  rw [isMartinLofRandom_iff_exists_le_complexity]
  refine exists_congr fun c => forall_congr' fun n => ?_
  rw [← DescriptionMethod.natCast_complexity_universalPrefixBits]
  exact_mod_cast Iff.rfl

/-- `universalPrefixBits` has a partial recursive evaluator. -/
theorem DescriptionMethod.isPartrec_universalPrefixBits :
    ∃ eval : List Bool →. List Bool, Partrec eval ∧
      ∀ p w, DescriptionMethod.universalPrefixBits.Produces p w ↔ w ∈ eval p := by
  obtain ⟨f, hf, hfU⟩ := DescriptionMethod.isPartrec_universalPrefix
  refine ⟨fun p => (f p).map fun n => (decode (α := List Bool) n).getD [],
    hf.map ((Primrec.option_getD.comp Primrec.decode (Primrec.const [])).to_comp.comp
      Computable.snd), fun p w => ?_⟩
  simp only [DescriptionMethod.universalPrefixBits, DescriptionMethod.map_produces_iff,
    Part.mem_map_iff, hfU]

private theorem exists_ecomplexity_le_universalPrefixBits
    {U : DescriptionMethod (List Bool)} (hU_min : U.MinorizesPrefixPartrec) :
    ∃ c : ℕ, ∀ w : List Bool,
      U.ecomplexity w ≤ DescriptionMethod.universalPrefixBits.ecomplexity w + c := by
  obtain ⟨evalBits, hevalBits, hprodBits⟩ := DescriptionMethod.isPartrec_universalPrefixBits
  exact hU_min.exists_ecomplexity_le_of_partrec_eval
    DescriptionMethod.isPrefixFree_universalPrefixBits hevalBits hprodBits

/-- **Machine-invariant Levin–Schnorr theorem**: for every prefix-free partial recursive description
method `U` on binary strings that minorizes all prefix-free partial recursive decoders,
`IsMartinLofRandom x` is equivalent to `n ≤ K_U(x ↾ n) + O(1)`. -/
theorem isMartinLofRandom_iff_exists_le_ecomplexity_of_optimal
    {U : DescriptionMethod (List Bool)} (hU_min : U.MinorizesPrefixPartrec)
    (hU_pf : U.IsPrefixFree) {eval : List Bool →. List Bool} (heval : Partrec eval)
    (hprod : ∀ p w, U.Produces p w ↔ w ∈ eval p) (x : ℕ → Bool) :
    IsMartinLofRandom x ↔
      ∃ c : ℕ, ∀ n : ℕ,
        (n : ℕ∞) ≤ U.ecomplexity (List.ofFn fun i : Fin n => x i) + c := by
  obtain ⟨c₁, hc₁⟩ :=
    DescriptionMethod.exists_ecomplexity_universalPrefixBits_le_of_partrec_eval hU_pf heval hprod
  obtain ⟨c₂, hc₂⟩ := exists_ecomplexity_le_universalPrefixBits hU_min
  have htrans {M₁ M₂ : DescriptionMethod (List Bool)} {d : ℕ}
      (hd : ∀ w, M₁.ecomplexity w ≤ M₂.ecomplexity w + d) :
      (∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ M₁.ecomplexity (List.ofFn fun i : Fin n => x i) + c) →
      ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ M₂.ecomplexity (List.ofFn fun i : Fin n => x i) + c :=
    fun ⟨c, hc⟩ => ⟨d + c, fun n => (hc n).trans <|
      (add_le_add_left (hd _) _).trans_eq (by rw [Nat.cast_add, add_assoc])⟩
  rw [isMartinLofRandom_iff_exists_le_ecomplexity]
  exact ⟨htrans hc₁, htrans hc₂⟩

/-- Natural-number form of the **machine-invariant Levin–Schnorr theorem**. -/
theorem isMartinLofRandom_iff_exists_le_complexity_of_optimal
    {U : DescriptionMethod (List Bool)} (hU_min : U.MinorizesPrefixPartrec)
    (hU_pf : U.IsPrefixFree) {eval : List Bool →. List Bool} (heval : Partrec eval)
    (hprod : ∀ p w, U.Produces p w ↔ w ∈ eval p) (x : ℕ → Bool) :
    IsMartinLofRandom x ↔
      ∃ c : ℕ, ∀ n : ℕ,
        n ≤ U.complexity (List.ofFn fun i : Fin n => x i) + c := by
  obtain ⟨c₂, hc₂⟩ := exists_ecomplexity_le_universalPrefixBits hU_min
  rw [isMartinLofRandom_iff_exists_le_ecomplexity_of_optimal hU_min hU_pf heval hprod]
  refine exists_congr fun c => forall_congr' fun n => ?_
  have hfin := ne_top_of_le_ne_top
    (by simp [DescriptionMethod.ecomplexity_universalPrefixBits_ne_top])
    (hc₂ (List.ofFn fun i : Fin n => x i))
  rw [← DescriptionMethod.natCast_complexity hfin]
  exact_mod_cast Iff.rfl

/-! ### Solovay tests and equivalence with Martin-Löf randomness -/

/-- A **Solovay randomness test** [LiVitanyi2019, ShenUspenskyVereshchagin2017]: a computably
enumerable collection of binary prefixes whose cylinder measures have finite sum. -/
structure SolovayTest where
  /-- Set of binary prefixes comprising the Solovay test. -/
  cover : Set (List Bool)
  /-- Computable enumerability of membership in `cover`. -/
  re : REPred fun w : List Bool => w ∈ cover
  /-- Finite total dyadic measure of the cylinders generated by `cover`. -/
  tsum_lt_top : (∑' w : cover, (2 : ℝ≥0∞)⁻¹ ^ (w : List Bool).length) < ⊤

/-- A sequence `x : ℕ → Bool` **passes** the Solovay test `S` when it falls into only finitely
many cylinders generated by `S.cover`. -/
@[expose] def PassesSolovayTest (S : SolovayTest) (x : ℕ → Bool) : Prop :=
  {w ∈ S.cover | x ∈ prefixCylinderList w}.Finite

private def prefixCoverCount (L : List (List Bool)) (v : List Bool) : ℕ :=
  L.countP (fun w => decide (w <+: v))

private theorem primrec₂_prefixCoverCount : Primrec₂ prefixCoverCount :=
  Primrec₂.mk <| (Primrec.list_length.comp Primrec.list_isPrefix.listFilter).of_eq fun ⟨L, v⟩ => by
    simp [prefixCoverCount, List.countP_eq_length_filter]

private theorem prefixCoverCount_eq_card_filter {L : List (List Bool)} {v : List Bool}
    (hnd : L.Nodup) (hle : ∀ w ∈ L, w.length ≤ v.length) {x : ℕ → Bool}
    (hx : x ∈ prefixCylinderList v) [DecidablePred fun w => x ∈ prefixCylinderList w] :
    prefixCoverCount L v =
      (L.toFinset.filter fun w => x ∈ prefixCylinderList w).card := by
  rw [prefixCoverCount, hnd.card_eq_countP]
  refine List.countP_congr fun w hw => ?_
  simp only [decide_eq_true_eq]
  refine ⟨fun h => prefixCylinderList_subset_of_isPrefix h hx, fun hxw => ?_⟩
  rw [List.prefix_iff_eq_take]
  exact List.ext_getElem (by simp [hle w hw]) fun i hi _ => by
    simpa using (mem_prefixCylinderList.mp hxw ⟨i, hi⟩).symm.trans
      (mem_prefixCylinderList.mp hx ⟨i, hi.trans_le (hle w hw)⟩)

private abbrev solovayToMLCover (e : Code) (K m : ℕ) : Set (List Bool) :=
  {v | ∃ n : ℕ,
    v ∈ Cslib.BitString.enumList (prefixUnionMaxLen (reWords e n)) ∧
      K * 2 ^ m ≤ prefixCoverCount (reWords e n) v}

private abbrev solovayToMLLevel (e : Code) (K m n : ℕ) : Set (ℕ → Bool) :=
  ⋃ v ∈ {v | v ∈ Cslib.BitString.enumList (prefixUnionMaxLen (reWords e n)) ∧
      K * 2 ^ m ≤ prefixCoverCount (reWords e n) v}, prefixCylinderList v

private theorem solovayToMLTest_re (e : Code) (K : ℕ) :
    REPred fun mv : ℕ × List Bool => mv.2 ∈ solovayToMLCover e K mv.1 := by
  have hL : Computable fun arg : (ℕ × List Bool) × ℕ => reWords e arg.2 :=
    (primrec₂_reWords.comp (.const e) .snd).to_comp
  exact (ForMathlib.ComputablePred.rePred_exists
    (p := fun (mv : ℕ × List Bool) (n : ℕ) =>
      mv.2.length = prefixUnionMaxLen (reWords e n) ∧
        K * 2 ^ mv.1 ≤ prefixCoverCount (reWords e n) mv.2) <|
    Cslib.ForMathlib.ComputablePred.and
      (ComputablePred.eq (Primrec.list_length.to_comp.comp (Computable.snd.comp .fst))
        (primrec_prefixUnionMaxLen.to_comp.comp hL))
      (ComputablePred.nat_le
        (Primrec.nat_mul.to_comp.comp (.const K)
          (primrec_two_pow.to_comp.comp (Computable.fst.comp .fst)))
        (primrec₂_prefixCoverCount.to_comp.comp hL (Computable.snd.comp .fst)))).of_eq
    fun ⟨m, v⟩ => by simp [solovayToMLCover]

open scoped Classical in
private theorem mem_solovayToMLLevel_iff (e : Code) (K m n : ℕ) {x : ℕ → Bool} :
    x ∈ solovayToMLLevel e K m n ↔
      K * 2 ^ m ≤ ((reWords e n).toFinset.filter fun w => x ∈ prefixCylinderList w).card := by
  have hnd : (reWords e n).Nodup := Nat.nodup_distinctValues (reCand e) n
  refine ⟨fun hx => ?_, fun hcnt => ?_⟩
  · obtain ⟨v, ⟨hv_enum, hv_cnt⟩, hxv⟩ := Set.mem_iUnion₂.mp hx
    rwa [prefixCoverCount_eq_card_filter hnd (fun w hw =>
      (length_le_prefixUnionMaxLen hw).trans_eq
        (Cslib.BitString.length_of_mem_enumList hv_enum).symm)
      hxv] at hv_cnt
  · let v : List Bool := List.ofFn fun i : Fin (prefixUnionMaxLen (reWords e n)) => x i
    have hxv : x ∈ prefixCylinderList v := mem_prefixCylinderList.mpr fun _ => by simp [v]
    refine Set.mem_iUnion₂.mpr ⟨v, ⟨Cslib.BitString.mem_enumList.mpr (by simp [v]), ?_⟩, hxv⟩
    rwa [prefixCoverCount_eq_card_filter hnd (fun w hw => by
      simpa [v] using length_le_prefixUnionMaxLen hw) hxv]

private theorem solovayToMLLevel_mono (e : Code) (K m : ℕ) :
    Monotone (solovayToMLLevel e K m) := fun _ _ hab x hx => by
  classical
  rw [mem_solovayToMLLevel_iff] at hx ⊢
  exact hx.trans <| Finset.card_le_card <| Finset.filter_subset_filter _ fun w hw =>
    List.mem_toFinset.mpr <| (Nat.distinctValues_prefix _ hab).subset (List.mem_toFinset.mp hw)

private theorem solovayToMLLevel_measure_le (S : SolovayTest) (e : Code)
    (he : ∀ w, w ∈ S.cover ↔ (e.eval (encode w)).Dom) (K : ℕ) (hK_pos : 1 ≤ K)
    (hK_sum : (∑' w : S.cover, (2 : ℝ≥0∞)⁻¹ ^ (w : List Bool).length) ≤ K) (m n : ℕ) :
    Cslib.BitString.coinFlips (solovayToMLLevel e K m n) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
  classical
  let Lfin := (reWords e n).toFinset
  let f : List Bool → ℝ≥0∞ := fun w => (2 : ℝ≥0∞)⁻¹ ^ w.length
  let g : (ℕ → Bool) → ℝ≥0∞ := fun x => ∑ w ∈ Lfin, (prefixCylinderList w).indicator 1 x
  have hsub_ge : solovayToMLLevel e K m n ⊆ {x | ((K * 2 ^ m : ℕ) : ℝ≥0∞) ≤ g x} := fun x hx => by
    simpa [g, Set.indicator_apply, Finset.sum_boole] using
      (Nat.cast_le (α := ℝ≥0∞)).mpr ((mem_solovayToMLLevel_iff e K m n).mp hx)
  have hint_mul : ((K * 2 ^ m : ℕ) : ℝ≥0∞) * Cslib.BitString.coinFlips (solovayToMLLevel e K m n) ≤
      K := by
    calc ((K * 2 ^ m : ℕ) : ℝ≥0∞) * Cslib.BitString.coinFlips (solovayToMLLevel e K m n)
      _ ≤ ∫⁻ x, g x ∂Cslib.BitString.coinFlips :=
          (mul_le_mul_right (measure_mono hsub_ge) _).trans <|
            mul_meas_ge_le_lintegral₀ (Finset.measurable_sum Lfin fun w _ =>
              measurable_one.indicator (measurableSet_prefixCylinderList w)).aemeasurable _
      _ = ∑ w ∈ Lfin, f w := by
          dsimp only [g]
          rw [lintegral_finsetSum Lfin fun w _ =>
            measurable_one.indicator (measurableSet_prefixCylinderList w)]
          exact Finset.sum_congr rfl fun w _ => by
            rw [lintegral_indicator_one (measurableSet_prefixCylinderList w),
              coinFlips_prefixCylinderList, ENNReal.inv_pow]
      _ ≤ ∑' w : S.cover, f w :=
          (Finset.tsum_subtype Lfin f).symm.trans_le <| tsum_mono_subtype f fun w hw =>
            (he w).mpr (exists_mem_reWords_iff_dom.mp ⟨n, List.mem_toFinset.mp hw⟩)
      _ ≤ K := hK_sum
  have hfin := measure_ne_top Cslib.BitString.coinFlips (solovayToMLLevel e K m n)
  ennreal_to_real at hint_mul ⊢
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  cast_nlinarith

private theorem solovayToMLTest_measure_le (S : SolovayTest) (e : Code)
    (he : ∀ w, w ∈ S.cover ↔ (e.eval (encode w)).Dom) (K : ℕ) (hK_pos : 1 ≤ K)
    (hK_sum : (∑' w : S.cover, (2 : ℝ≥0∞)⁻¹ ^ (w : List Bool).length) ≤ K) (m : ℕ) :
    Cslib.BitString.coinFlips (⋃ v ∈ solovayToMLCover e K m, prefixCylinderList v) ≤
      (2 : ℝ≥0∞)⁻¹ ^ m := by
  simp only [solovayToMLCover, Set.mem_ofPred_eq, Set.iUnion_exists]
  rw [Set.iUnion_comm]
  exact le_of_tendsto (MeasureTheory.tendsto_measure_iUnion_atTop (solovayToMLLevel_mono e K m))
    (Eventually.of_forall (solovayToMLLevel_measure_le S e he K hK_pos hK_sum m))

private def solovayToMLTest (S : SolovayTest) (e : Code)
    (he : ∀ w, w ∈ S.cover ↔ (e.eval (encode w)).Dom) (K : ℕ) (hK_pos : 1 ≤ K)
    (hK_sum : (∑' w : S.cover, (2 : ℝ≥0∞)⁻¹ ^ (w : List Bool).length) ≤ K) :
    MartinLofTest where
  cover := solovayToMLCover e K
  re := solovayToMLTest_re e K
  measure_le := solovayToMLTest_measure_le S e he K hK_pos hK_sum

/-- Every Martin-Löf random sequence passes every Solovay test. -/
theorem passesSolovayTest_of_isMartinLofRandom (S : SolovayTest) {x : ℕ → Bool}
    (hx : IsMartinLofRandom x) : PassesSolovayTest S x := by
  classical
  obtain ⟨e, he⟩ := rePred_iff_exists_code.mp S.re
  obtain ⟨K₀, hK₀⟩ := ENNReal.exists_nat_gt S.tsum_lt_top.ne
  obtain ⟨m, hm⟩ := hx <| solovayToMLTest S e he (K₀ + 1) (by omega)
    (hK₀.le.trans (by exact_mod_cast Nat.le_succ K₀))
  by_contra hinf
  obtain ⟨F, hF_sub, hF_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq ((K₀ + 1) * 2 ^ m)
  choose fn hfn using fun w : F =>
    exists_mem_reWords_iff_dom.mpr ((he w.val).mp (hF_sub w.property).1)
  let N : ℕ := F.attach.sup fn
  obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp <| (mem_solovayToMLLevel_iff e (K₀ + 1) m N).mpr <|
    hF_card.symm.trans_le <| Finset.card_le_card fun w hw => Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr <| (Nat.distinctValues_prefix (reCand e)
        (Finset.le_sup (f := fn) (Finset.mem_attach F ⟨w, hw⟩))).subset (hfn ⟨w, hw⟩),
      (hF_sub hw).2⟩
  exact hm <| Set.mem_iUnion₂.mpr ⟨v, ⟨N, hv⟩, hxv⟩

private def mlExpand (w : List Bool) (seen : List (List Bool)) : List (List Bool) :=
  let L := max w.length (prefixUnionMaxLen seen)
  ((Cslib.BitString.enumList (L - w.length)).map (w ++ ·)).filter
    fun v => decide (¬ ∃ u ∈ seen, u <+: v)

private theorem primrec₂_mlExpand : Primrec₂ mlExpand :=
  Primrec₂.mk <| ((PrimrecRel.exists_mem_list Primrec.list_isPrefix).not.swap.listFilter.comp
    (Primrec.list_map
      (Cslib.BitString.primrec_enumList.comp <| Primrec.nat_sub.comp
        (Primrec.nat_max.comp (Primrec.list_length.comp .fst) (primrec_prefixUnionMaxLen.comp .snd))
        (Primrec.list_length.comp .fst))
      (Primrec.list_append.comp (Primrec.fst.comp .fst) .snd).to₂) .snd).of_eq fun _ => rfl

private theorem mlExpand_spec (w : List Bool) (seen : List (List Bool)) :
    (∀ v ∈ mlExpand w seen, w <+: v) ∧
      (mlExpand w seen).Pairwise PrefixDisjoint ∧
      (∀ u ∈ seen, ∀ v ∈ mlExpand w seen, PrefixDisjoint u v) ∧
      ∀ x ∈ prefixCylinderList w, x ∉ (⋃ u ∈ seen, prefixCylinderList u) →
        ∃ v ∈ mlExpand w seen, x ∈ prefixCylinderList v := by
  set L := max w.length (prefixUnionMaxLen seen)
  have hmem : ∀ v ∈ mlExpand w seen,
      w <+: v ∧ v.length = L ∧ ∀ u ∈ seen, ¬ u <+: v := fun v hv => by
    simp only [mlExpand, List.mem_filter, List.mem_map, decide_eq_true_eq, not_exists,
      not_and] at hv
    obtain ⟨⟨t, ht, rfl⟩, hnot⟩ := hv
    have := Cslib.BitString.length_of_mem_enumList ht
    exact ⟨List.prefix_append w t, by grind [List.length_append], hnot⟩
  have hnd : (mlExpand w seen).Nodup :=
    ((Cslib.BitString.nodup_enumList (L - w.length)).map (List.append_right_injective w)).filter _
  refine ⟨fun v hv => (hmem v hv).1,
    hnd.imp_of_mem fun {a b} ha hb hne =>
      ⟨fun h => hne (h.eq_of_length ((hmem a ha).2.1.trans (hmem b hb).2.1.symm)),
       fun h => hne (h.eq_of_length ((hmem b hb).2.1.trans (hmem a ha).2.1.symm)).symm⟩,
    fun u hu v hv => ⟨(hmem v hv).2.2 u hu, fun hvu => (hmem v hv).2.2 u hu <| by
      rw [hvu.eq_of_length (le_antisymm hvu.length_le
        ((length_le_prefixUnionMaxLen hu).trans
          ((le_max_right _ _).trans_eq (hmem v hv).2.1.symm)))]⟩,
    fun x hxw hxseen => ?_⟩
  let t : List Bool := List.ofFn fun i : Fin (L - w.length) => x (w.length + i)
  have hwt : x ∈ prefixCylinderList (w ++ t) := mem_prefixCylinderList.mpr fun ⟨i, hi⟩ => by
    by_cases h : i < w.length
    · simpa [List.getElem_append_left h] using mem_prefixCylinderList.mp hxw ⟨i, h⟩
    · simp only [Fin.getElem_fin, List.getElem_append_right (Nat.le_of_not_lt h)]
      simp [t, Nat.add_sub_of_le (Nat.le_of_not_lt h)]
  refine ⟨w ++ t, ?_, hwt⟩
  simp only [mlExpand, List.mem_filter, List.mem_map, decide_eq_true_eq, not_exists, not_and]
  exact ⟨⟨t, by simp [t, L], rfl⟩, fun u hu huv => hxseen <|
    Set.mem_iUnion₂.mpr ⟨u, hu, prefixCylinderList_subset_of_isPrefix huv hwt⟩⟩

private def mlDisjStep (e : Code) (k j : ℕ) (acc : List (List Bool)) : List (List Bool) :=
  match mlCand (e, k + 1) j with
  | Option.none => acc
  | some w => acc ++ mlExpand w acc

private def mlDisjList (e : Code) (k : ℕ) : ℕ → List (List Bool)
  | 0 => []
  | j + 1 => mlDisjStep e k j (mlDisjList e k j)

private theorem primrec₂_mlDisjList (e : Code) : Primrec₂ (mlDisjList e) :=
  (Primrec.nat_rec (.const []) (g := fun k jAcc => mlDisjStep e k jAcc.1 jAcc.2) <| Primrec₂.mk <|
    (Primrec.option_casesOn
      (primrec₂_mlCand.comp
        ((Primrec.const e).pair (Primrec.succ.comp .fst)) (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd) <| Primrec.to₂ <| Primrec.list_append.comp
        (Primrec.snd.comp (Primrec.snd.comp .fst))
        (primrec₂_mlExpand.comp .snd (Primrec.snd.comp (Primrec.snd.comp .fst)))).of_eq fun _ => by
      simp only [mlDisjStep]
      cases mlCand _ _ <;> rfl).of_eq fun k j => by
    induction j <;> simp_all [mlDisjList]

private theorem mlDisjList_mono (e : Code) (k : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    mlDisjList e k m ⊆ mlDisjList e k n := by
  induction hmn with
  | refl => exact List.Subset.refl _
  | step _ ih =>
    refine ih.trans fun v hv => ?_
    simp only [mlDisjList, mlDisjStep]
    cases mlCand (e, k + 1) _ with
    | none => exact hv
    | some _ => exact List.mem_append_left _ hv

private theorem mlDisjList_spec (e : Code) (k j : ℕ) :
    (mlDisjList e k j).Pairwise PrefixDisjoint ∧
      ∀ v ∈ mlDisjList e k j,
        ∃ w : List Bool, (e.eval (encode (k + 1, w))).Dom ∧ w <+: v := by
  induction j with
  | zero => simp [mlDisjList]
  | succ j ih =>
    simp only [mlDisjList, mlDisjStep]
    cases hc : mlCand (e, k + 1) j with
    | none => exact ih
    | some w =>
      obtain ⟨hpref, hnew_pair, hcross, -⟩ := mlExpand_spec w (mlDisjList e k j)
      refine ⟨List.pairwise_append.mpr ⟨ih.1, hnew_pair, hcross⟩, fun v hv => ?_⟩
      exact (List.mem_append.mp hv).elim (ih.2 v) fun h =>
        ⟨w, exists_mlCand_eq_some_iff.mp ⟨j, hc⟩, hpref v h⟩

private theorem mlDisjList_covers (e : Code) (k : ℕ) {w : List Bool}
    (hw : (e.eval (encode (k + 1, w))).Dom) :
    ∃ j : ℕ, prefixCylinderList w ⊆ ⋃ v ∈ mlDisjList e k j, prefixCylinderList v := by
  obtain ⟨j, hcand⟩ := exists_mlCand_eq_some_iff (ek := (e, k + 1)).mpr hw
  refine ⟨j + 1, fun x hx => ?_⟩
  simp only [mlDisjList, mlDisjStep, hcand, Set.mem_iUnion, List.mem_append, exists_prop]
  by_cases hseen : x ∈ ⋃ u ∈ mlDisjList e k j, prefixCylinderList u
  · obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp hseen
    exact ⟨u, Or.inl hu, hxu⟩
  · obtain ⟨v, hv, hxv⟩ := (mlExpand_spec w (mlDisjList e k j)).2.2.2 x hx hseen
    exact ⟨v, Or.inr hv, hxv⟩

private abbrev martinLofToSolovayCover (e : Code) : Set (List Bool) :=
  {v | ∃ kj : ℕ × ℕ, v ∈ mlDisjList e kj.1 kj.2}

private theorem martinLofToSolovayTest_re (e : Code) :
    REPred fun v : List Bool => v ∈ martinLofToSolovayCover e :=
  ForMathlib.ComputablePred.rePred_exists <|
    (primrecRel_mem.comp
      ((primrec₂_mlDisjList e).comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
      .fst).computablePred

private theorem martinLofToSolovayTest_level_sum_le (T : MartinLofTest) (e : Code)
    (he : ∀ p : ℕ × List Bool, p.2 ∈ T.cover p.1 ↔ (e.eval (encode p)).Dom) (k : ℕ) :
    (∑' v : {v | ∃ j : ℕ, v ∈ mlDisjList e k j}, (2 : ℝ≥0∞)⁻¹ ^ (v : List Bool).length) ≤
      (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
  classical
  refine hasSum_le_of_sum_le CompleteLattice.summable.hasSum fun F => ?_
  choose fj hfj using fun v : {v | ∃ j : ℕ, v ∈ mlDisjList e k j} => v.property
  have hF_in : ∀ v ∈ F, (v : List Bool) ∈ mlDisjList e k (F.sup fj) := fun v hv =>
    mlDisjList_mono e k (Finset.le_sup hv) (hfj v)
  have hdisj : (F : Set {v | ∃ j : ℕ, v ∈ mlDisjList e k j}).PairwiseDisjoint
      fun v => prefixCylinderList v.val := fun a ha b hb hne =>
    have : Std.Symm PrefixDisjoint := ⟨fun _ _ => PrefixDisjoint.symm⟩
    disjoint_prefixCylinderList_of_prefixDisjoint <|
      (mlDisjList_spec e k (F.sup fj)).1.forall
        (hF_in a ha) (hF_in b hb) fun h => hne (Subtype.ext h)
  calc ∑ v ∈ F, (2 : ℝ≥0∞)⁻¹ ^ (v : List Bool).length
    _ = Cslib.BitString.coinFlips (⋃ v ∈ F, prefixCylinderList v.val) := by
        rw [measure_biUnion_finset hdisj fun v _ => measurableSet_prefixCylinderList v.val]
        exact Finset.sum_congr rfl fun v _ => by rw [coinFlips_prefixCylinderList, ENNReal.inv_pow]
    _ ≤ Cslib.BitString.coinFlips (⋃ w ∈ T.cover (k + 1), prefixCylinderList w) :=
        measure_mono <| Set.iUnion₂_subset fun v hv =>
          let ⟨w, hw_dom, hwv⟩ := (mlDisjList_spec e k (F.sup fj)).2 v.val (hF_in v hv)
          (prefixCylinderList_subset_of_isPrefix hwv).trans <|
            Set.subset_iUnion₂_of_subset w ((he (k + 1, w)).mpr hw_dom) le_rfl
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := T.measure_le (k + 1)

private theorem martinLofToSolovayTest_tsum_lt_top (T : MartinLofTest) (e : Code)
    (he : ∀ p : ℕ × List Bool, p.2 ∈ T.cover p.1 ↔ (e.eval (encode p)).Dom) :
    (∑' v : martinLofToSolovayCover e, (2 : ℝ≥0∞)⁻¹ ^ (v : List Bool).length) < ⊤ := by
  let f : List Bool → ℝ≥0∞ := fun v => (2 : ℝ≥0∞)⁻¹ ^ v.length
  let D : ℕ → Set (List Bool) := fun k => {v | ∃ j : ℕ, v ∈ mlDisjList e k j}
  calc (∑' v : martinLofToSolovayCover e, f v)
    _ ≤ ∑' v : ⋃ k, D k, f v :=
        tsum_mono_subtype f fun _ ⟨⟨k, j⟩, hj⟩ => Set.mem_iUnion.mpr ⟨k, j, hj⟩
    _ ≤ ∑' k, ∑' v : D k, f v := tsum_iUnion_le_tsum f D
    _ ≤ ∑' k, (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := tsum_le_tsum (martinLofToSolovayTest_level_sum_le T e he)
    _ = 1 := by simpa using tsum_two_inv_pow_shift 0
    _ < ⊤ := ENNReal.one_lt_top

private def martinLofToSolovayTest (T : MartinLofTest) (e : Code)
    (he : ∀ p : ℕ × List Bool, p.2 ∈ T.cover p.1 ↔ (e.eval (encode p)).Dom) :
    SolovayTest where
  cover := martinLofToSolovayCover e
  re := martinLofToSolovayTest_re e
  tsum_lt_top := martinLofToSolovayTest_tsum_lt_top T e he

/-- **Solovay completeness**: any sequence `x : ℕ → Bool` passing every `SolovayTest` is
Martin-Löf random [LiVitanyi2019, ShenUspenskyVereshchagin2017]. -/
theorem isMartinLofRandom_of_forall_passesSolovayTest {x : ℕ → Bool}
    (hx : ∀ S : SolovayTest, PassesSolovayTest S x) : IsMartinLofRandom x := by
  intro T
  obtain ⟨e, he⟩ := rePred_iff_exists_code.mp T.re
  have hfin := hx (martinLofToSolovayTest T e he)
  by_contra! hfail
  let M : ℕ := hfin.toFinset.sup List.length
  obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp (hfail (M + 1))
  obtain ⟨j, hj⟩ := mlDisjList_covers e M ((he (M + 1, w)).mp hw)
  obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp (hj hxw)
  obtain ⟨w', hw'_dom, hw'v⟩ := (mlDisjList_spec e M j).2 v hv
  have hmeas : (2 : ℝ≥0∞)⁻¹ ^ v.length ≤ (2 : ℝ≥0∞)⁻¹ ^ (M + 1) := by
    rw [← ENNReal.inv_pow, ← coinFlips_prefixCylinderList]
    exact (measure_mono <| (prefixCylinderList_subset_of_isPrefix hw'v).trans <|
      Set.subset_iUnion₂_of_subset w' ((he (M + 1, w')).mpr hw'_dom) le_rfl).trans
      (T.measure_le (M + 1))
  ennreal_to_real at hmeas
  have := (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp hmeas
  have := Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr ⟨⟨(M, j), hv⟩, hxv⟩)
  omega

/-- **Characterization by Solovay tests** [LiVitanyi2019, ShenUspenskyVereshchagin2017]: an
infinite bit sequence `x` is Martin-Löf random if and only if it passes every `SolovayTest`. -/
theorem passesSolovayTest_iff_isMartinLofRandom (x : ℕ → Bool) :
    (∀ S : SolovayTest, PassesSolovayTest S x) ↔ IsMartinLofRandom x :=
  ⟨isMartinLofRandom_of_forall_passesSolovayTest, fun hx S =>
    passesSolovayTest_of_isMartinLofRandom S hx⟩

/-! ### Borel's strong law of large numbers for Martin-Löf random sequences -/

private theorem sum_signVal_get_eq (w : List Bool) :
    (∑ i : Fin w.length, Cslib.BitString.signVal (w.get i)) =
      (w.length : ℝ) - 2 * (w.count true : ℝ) := by
  induction w with
  | nil => simp
  | cons b rest ih =>
    rw [show (∑ i : Fin (b :: rest).length, Cslib.BitString.signVal ((b :: rest).get i)) =
        Cslib.BitString.signVal b + ∑ i : Fin rest.length, Cslib.BitString.signVal (rest.get i) from
      Fin.sum_univ_succ (n := rest.length) (fun i => Cslib.BitString.signVal ((b :: rest).get i))]
    cases b <;> simp only [List.length_cons, Cslib.BitString.signVal_false,
      Cslib.BitString.signVal_true, List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero, ih] <;> ring

private theorem card_filter_abs_sum_signVal_ge (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((Finset.univ.filter fun y : Fin n → Bool =>
        2 * δ * n ≤ |∑ i : Fin n, Cslib.BitString.signVal (y i)|).card : ℝ) * (2 : ℝ)⁻¹ ^ n ≤
      2 * Real.exp (-2 * δ ^ 2 * n) := by
  let S (y : Fin n → Bool) : ℝ := ∑ i : Fin n, Cslib.BitString.signVal (y i)
  let G := Finset.univ.filter fun y : Fin n → Bool => 2 * δ * n ≤ |S y|
  have hexp (s : ℝ) : (∑ y : Fin n → Bool, Real.exp (s * S y)) / (2 ^ n : ℝ) ≤
      Real.exp (s ^ 2 * n / 2) := by
    simpa [S, Fintype.expect_eq_sum_div_card] using
      Cslib.BitString.expect_exp_mul_sum_mul_signVal_le (fun _ : Fin n => (1 : ℝ)) s
  have hmarkov : (G.card : ℝ) * Real.exp (2 * δ * (2 * δ * n)) ≤
      (∑ y : Fin n → Bool, Real.exp (2 * δ * S y)) +
        ∑ y : Fin n → Bool, Real.exp (-(2 * δ) * S y) := by
    rw [← Finset.sum_add_distrib]
    refine (nsmul_eq_mul (α := ℝ) G.card _ ▸ Finset.card_nsmul_le_sum G _ _ fun y hy => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun _ _ _ => by positivity)
    refine (Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hy).2
      (by positivity)).trans ?_
    rcases le_or_gt 0 (S y) with h | h
    · rw [abs_of_nonneg h]
      linarith [Real.exp_pos (-(2 * δ) * S y)]
    · rw [abs_of_neg h, mul_neg, ← neg_mul]
      linarith [Real.exp_pos (2 * δ * S y)]
  rw [inv_pow, ← div_eq_mul_inv, show -2 * δ ^ 2 * n = ((2 * δ) ^ 2 * n / 2) - 2 * δ * (2 * δ * n)
      by ring, Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _), div_mul_eq_mul_div]
  have hdiv :=
    (div_le_div_of_nonneg_right hmarkov (by positivity : (0 : ℝ) ≤ 2 ^ n)).trans_eq (add_div _ _ _)
  have hneg := hexp (-(2 * δ))
  rw [neg_sq] at hneg
  linarith [hexp (2 * δ)]

private def devTestMem (k : ℕ) (w : List Bool) : Prop :=
  0 < w.length ∧ (w.length ≤ k * (2 * w.count true - w.length) ∨
    w.length ≤ k * (w.length - 2 * w.count true))

private theorem real_sub_mul_lt_of_nat {n k a b : ℕ} (hn : 0 < n) (hk : 0 < k)
    (h : k * (a - b) < n) : ((a : ℝ) - b) * (k : ℝ) < n := by
  by_cases hba : b ≤ a
  · have h1 : (k : ℝ) * ((a - b : ℕ) : ℝ) < n := by exact_mod_cast h
    rw [Nat.cast_sub hba] at h1
    linarith
  · cast_nlinarith [Nat.lt_of_not_ge hba]

private theorem mem_deviation_filter {k : ℕ} (hk : 0 < k) {w : List Bool}
    (hmem : devTestMem k w) :
    2 * (1 / (2 * (k : ℝ))) * w.length ≤
      |∑ i : Fin w.length, Cslib.BitString.signVal (w.get i)| := by
  rw [sum_signVal_get_eq, show 2 * (1 / (2 * (k : ℝ))) * w.length = (w.length : ℝ) / k by
    field_simp, div_le_iff₀ (by positivity), mul_comm]
  have hstep {a b : ℕ} (h : w.length ≤ k * (a - b)) :
      (w.length : ℝ) ≤ (k : ℝ) * |(a : ℝ) - b| := by
    have hba : b ≤ a := (Nat.sub_pos_iff_lt.mp (Nat.pos_of_mul_pos_left (hmem.1.trans_le h))).le
    have h' : (w.length : ℝ) ≤ (k : ℝ) * ((a : ℝ) - b) := by
      simpa [Nat.cast_sub hba] using (Nat.cast_le (α := ℝ)).mpr h
    exact h'.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg k))
  rcases hmem.2 with h | h
  · rw [abs_sub_comm]
    simpa using hstep h
  · simpa using hstep h

private theorem deviationSolovayTest_re (k : ℕ) :
    REPred fun w : List Bool => devTestMem k w := by
  have h2c : Computable fun w : List Bool => 2 * w.count true :=
    (Primrec.nat_double.comp <| (Primrec.list_length.comp <| Primrec.listFilter
      (Primrec.eq.comp .id (.const true))).of_eq fun w => by
      simp [List.count_eq_countP, List.countP_eq_length_filter]).to_comp
  exact (Cslib.ForMathlib.ComputablePred.and
    (ComputablePred.nat_lt (.const 0) Primrec.list_length.to_comp)
    (ComputablePred.or
      (ComputablePred.nat_le Primrec.list_length.to_comp <| Primrec.nat_mul.to_comp.comp (.const k)
        (Primrec.nat_sub.to_comp.comp h2c Primrec.list_length.to_comp))
      (ComputablePred.nat_le Primrec.list_length.to_comp <| Primrec.nat_mul.to_comp.comp (.const k)
        (Primrec.nat_sub.to_comp.comp Primrec.list_length.to_comp h2c)))).to_re

private theorem deviationSolovayTest_tsum_lt_top {k : ℕ} (hk : 0 < k) :
    (∑' w : {w : List Bool // devTestMem k w}, (2 : ℝ≥0∞)⁻¹ ^ (w : List Bool).length) < ⊤ := by
  classical
  let f : List Bool → ℝ≥0∞ := fun w => (2 : ℝ≥0∞)⁻¹ ^ w.length
  let δ : ℝ := 1 / (2 * (k : ℝ))
  let r : ℝ := Real.exp (-2 * δ ^ 2)
  let Gn (n : ℕ) := Finset.univ.filter fun y : Fin n → Bool =>
    2 * δ * n ≤ |∑ i : Fin n, Cslib.BitString.signVal (y i)|
  have hsub : {w : List Bool | devTestMem k w} ⊆
      ⋃ n : ℕ, List.ofFn '' (Gn n : Set (Fin n → Bool)) := fun w hw =>
    Set.mem_iUnion.mpr ⟨w.length, w.get,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_deviation_filter hk hw⟩, List.ofFn_get w⟩
  calc (∑' w : {w : List Bool // devTestMem k w}, f w)
    _ ≤ ∑' w : ⋃ n : ℕ, List.ofFn '' (Gn n : Set (Fin n → Bool)), f w := tsum_mono_subtype f hsub
    _ ≤ ∑' n : ℕ, ∑' w : (List.ofFn '' (Gn n : Set (Fin n → Bool))), f w := tsum_iUnion_le_tsum f _
    _ ≤ ∑' n : ℕ, ∑' y : (Gn n : Set (Fin n → Bool)), f (List.ofFn (y : Fin n → Bool)) :=
        tsum_le_tsum fun n => tsum_image_le_tsum_comp f List.ofFn _
    _ = ∑' n : ℕ, ((Gn n).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n :=
        tsum_congr fun n => by simp [f]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (2 * r ^ n) := tsum_le_tsum fun n => by
        ennreal_to_real
        rw [← Real.exp_natCast_mul, mul_comm (n : ℝ)]
        exact card_filter_abs_sum_signVal_ge n (by positivity)
    _ = ENNReal.ofReal (∑' n : ℕ, 2 * r ^ n) := (ENNReal.ofReal_tsum_of_nonneg (fun _ => by
        positivity) <| (summable_geometric_of_lt_one (Real.exp_pos _).le <|
        Real.exp_lt_one_iff.mpr <|
          by linarith [sq_pos_of_pos (by positivity : 0 < δ)]).mul_left 2).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

private def deviationSolovayTest (k : ℕ) (hk : 0 < k) : SolovayTest where
  cover := {w | devTestMem k w}
  re := deviationSolovayTest_re k
  tsum_lt_top := deviationSolovayTest_tsum_lt_top hk

/-- **Borel's strong law of large numbers for Martin-Löf randomness**
[LiVitanyi2019, ShenUspenskyVereshchagin2017]: every Martin-Löf random infinite binary sequence `x`
is simply normal in base `2`, with asymptotic frequency `1 / 2` of `true` bits. -/
theorem tendsto_freq_true_of_isMartinLofRandom {x : ℕ → Bool} (hx : IsMartinLofRandom x) :
    Tendsto (fun n : ℕ => ((List.ofFn fun i : Fin n => x i).count true : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) :=
  Metric.tendsto_atTop.mpr fun ε hε => by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < 2 * ε)
    have hfin := passesSolovayTest_of_isMartinLofRandom
      (deviationSolovayTest (k + 1) (Nat.succ_pos k)) hx
    refine ⟨hfin.toFinset.sup List.length + 1, fun n hn => ?_⟩
    set w : List Bool := List.ofFn fun i : Fin n => x i
    have hnot : ¬devTestMem (k + 1) w := fun h => by
      have := Finset.le_sup (f := List.length) <|
        hfin.mem_toFinset.mpr ⟨h, mem_prefixCylinderList.mpr fun _ => by simp [w]⟩
      grind [List.length_ofFn]
    simp only [devTestMem, w, List.length_ofFn, not_and, not_or, not_le] at hnot
    obtain ⟨h1, h2⟩ := hnot (by omega)
    have hn_pos : 0 < n := by omega
    have h1' := real_sub_mul_lt_of_nat hn_pos (Nat.succ_pos k) h1
    have h2' := real_sub_mul_lt_of_nat hn_pos (Nat.succ_pos k) h2
    rw [div_lt_iff₀ (by positivity)] at hk
    have hn' : (0 : ℝ) < n := by positivity
    rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hn',
      div_lt_iff₀ hn']
    constructor <;> cast_nlinarith

/-- **Borel normality of Chaitin's `Ω`**: the binary expansion of `chaitinOmega universalPrefix`
has limiting bit frequency `1 / 2`. -/
theorem tendsto_freq_true_chaitinOmega :
    Tendsto (fun n : ℕ =>
        ((List.ofFn fun i : Fin n =>
          realBit (DescriptionMethod.chaitinOmega DescriptionMethod.universalPrefix) i).count
          true : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) :=
  tendsto_freq_true_of_isMartinLofRandom isMartinLofRandom_chaitinOmega

end Cslib.Kolmogorov
