/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.CenteredBinomial
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Concentration
import CslibFrontier.Languages.Probabilistic.RandomOracle.Represents
import CslibFrontier.Probability.Concentration.WeightedSum
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.Product.Split

/-!
# Concentration of the centered-binomial program

The actual sampler subtracts two independent counts of `η` fair bits. If the difference has
magnitude at least `B`, one count deviates from its mean by at least `B/2`. The existing count
bound and a union bound give `4 exp (-B²/(2η))`. This original supporting corollary is not an
optimal centered-binomial tail estimate. The public bound requires positive width; width zero
already reduces to the deterministic program `pure 0`.

For integer-weighted sums of independent samples, the actual program is a pushforward of
`2 * η` fair bits per sample (`eval_sampleCenteredBinomial_eq_map_bitsToCBD`,
`eval_replicateFin_of_eq_map`), so Hoeffding's inequality for centered bounded scores gives the
sub-Gaussian tail `2 exp (-T² / (η V))` whenever the squared weights sum to at most `V`. At one
sample with unit weight this is sharper than `sampleCenteredBinomial_tail_le`. This is an original
supporting bound for the library's centered-binomial sampler.

## Main definitions

* `bitsToCBD`: the centered-binomial value of a table of `2 * η` fair bits.

## Main results

* `sampleCenteredBinomial_tail_le`: a non-strict magnitude tail of the actual program.
* `sampleCenteredBinomial_strict_tail_le`: the corresponding strict tail bound.
* `abs_bitsToCBD_le`: the centered-binomial value of a fair-bit table lies in `[-η, η]`.
* `eval_sampleCenteredBinomial_eq_map_bitsToCBD`, `eval_replicateFin_of_eq_map`: the actual
  program, and independent repetitions of any fair-bit pushforward program, as pushforwards of
  product fair-bit laws (the `PMF.pi` counterparts of the list-tape forms
  `eval_sampleCenteredBinomial_eq_map` and `eval_replicateFin_of_uniformList`).
* `pi_bitsToCBD_weightedSum_tail_le`: Hoeffding tail of an integer-weighted sum, over any finite
  index type, of centered-binomial values of independent fair-bit tables.
* `replicateFin_sampleCenteredBinomial_weightedSum_tail_le`: the same tail for independent samples
  of the actual program.

## References

* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
-/

public section

namespace Cslib.ProbComp

open Probability

/-- A non-strict magnitude tail of the actual two-count sampler. The cutoff is real and
nonnegative; integer endpoint atoms are included. The factor-four estimate is not optimal. -/
theorem sampleCenteredBinomial_tail_le {η : ℕ} (hη : 0 < η) {B : ℝ} (hB : 0 ≤ B) :
    (eval (sampleCenteredBinomial η)).toOuterMeasure {z | B ≤ |(z : ℝ)|} ≤
      ENNReal.ofReal (4 * Real.exp (-B ^ 2 / (2 * η))) := by
  let μ := eval (OracleComp.countTrue η (uniform Bool))
  let C := 2 * Real.exp (-B ^ 2 / (2 * η))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hcount : μ.toOuterMeasure {a | B / 2 ≤ |(a : ℝ) - η / 2|} ≤
      ENNReal.ofReal C := by
    rw [ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) hC]
    have h := countTrue_deviation η hη (uniform Bool) (ε := B / 2) (by positivity)
    simpa only [eval_uniform, PMF.uniformOfFintype_bool_apply_toReal, mul_one_div,
      show -2 * (B / 2) ^ 2 / (η : ℝ) = -B ^ 2 / (2 * η) by field_simp] using h
  have hlaw : eval (sampleCenteredBinomial η) =
      μ.bind (fun a => μ.map (fun b : ℕ => (a : ℤ) - (b : ℤ))) := by
    simp [sampleCenteredBinomial, μ, eval_bind]
  rw [hlaw]
  calc
    _ ≤ μ.toOuterMeasure {a | |(a : ℝ) - η / 2| < B / 2}ᶜ + ENNReal.ofReal C := by
      apply PMF.toOuterMeasure_bind_failure_le
      intro a _ ha
      change |(a : ℝ) - η / 2| < B / 2 at ha
      rw [PMF.toOuterMeasure_map_apply]
      refine (μ.toOuterMeasure.mono ?_).trans hcount
      intro b hb
      change B ≤ |(((a : ℤ) - b : ℤ) : ℝ)| at hb
      push_cast at hb
      change B / 2 ≤ |(b : ℝ) - η / 2|
      have htri : |(a : ℝ) - b| ≤ |(a : ℝ) - η / 2| + |(b : ℝ) - η / 2| := by
        simpa only [sub_sub_sub_cancel_right] using abs_sub ((a : ℝ) - η / 2) ((b : ℝ) - η / 2)
      linarith
    _ ≤ ENNReal.ofReal C + ENNReal.ofReal C :=
      add_le_add (by simpa only [Set.compl_ofPred, not_lt] using hcount) le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_add hC hC]
      dsimp only [C]
      exact congrArg ENNReal.ofReal (by ring)

/-- A strict tail excludes atoms exactly at the cutoff and is bounded by the non-strict tail.
In particular, equality with the support radius must not be treated as a strict tail. -/
theorem sampleCenteredBinomial_strict_tail_le {η : ℕ} (hη : 0 < η) {B : ℝ} (hB : 0 ≤ B) :
    (eval (sampleCenteredBinomial η)).toOuterMeasure {z | B < |(z : ℝ)|} ≤
      ENNReal.ofReal (4 * Real.exp (-B ^ 2 / (2 * η))) := by
  calc
    _ ≤ (eval (sampleCenteredBinomial η)).toOuterMeasure {z | B ≤ |(z : ℝ)|} :=
      (eval (sampleCenteredBinomial η)).toOuterMeasure.mono fun _ hz => show B ≤ _ from hz.out.le
    _ ≤ _ := sampleCenteredBinomial_tail_le hη hB

/-! ### Fair-bit representation and weighted sums -/

open Cslib.Probability.PMF (pi pi_map_comp_equiv bind_pi_sum pi_uniformOfFintype pi_map_curry
  uniformOfFintype)

/-- The centered-binomial value of a table of `2 * η` fair bits: the number of set bits in the
`true` block minus the number of set bits in the `false` block. -/
def bitsToCBD (η : ℕ) (bits : Bool × Fin η → Bool) : ℤ :=
  (∑ t : Fin η, if bits (true, t) then (1 : ℤ) else 0) -
    ∑ t : Fin η, if bits (false, t) then (1 : ℤ) else 0

/-- The centered-binomial value of a fair-bit table lies in `[-η, η]`. -/
theorem abs_bitsToCBD_le (η : ℕ) (bits : Bool × Fin η → Bool) : |bitsToCBD η bits| ≤ η := by
  have hsum (sg : Bool) :
      0 ≤ ∑ t : Fin η, (if bits (sg, t) then (1 : ℤ) else 0) ∧
        ∑ t : Fin η, (if bits (sg, t) then (1 : ℤ) else 0) ≤ η :=
    ⟨Finset.sum_nonneg fun t _ => by split_ifs <;> omega,
      (Finset.sum_le_sum (g := fun _ => (1 : ℤ)) fun t _ => by split_ifs <;> omega).trans (by simp)⟩
  dsimp only [bitsToCBD]
  rw [abs_le]
  constructor <;> linarith [hsum true, hsum false]

/-- The actual centered-binomial program is the pushforward of a table of `2 * η` independent fair
bits under `bitsToCBD`: the `PMF.pi` counterpart of the list-tape form
`eval_sampleCenteredBinomial_eq_map`. -/
theorem eval_sampleCenteredBinomial_eq_map_bitsToCBD (η : ℕ) :
    eval (sampleCenteredBinomial η) =
      (pi fun _ : Bool × Fin η => eval (uniform Bool)).map (bitsToCBD η) := by
  let e : (Fin η ⊕ Fin η) ≃ (Bool × Fin η) :=
    ⟨Sum.elim (true, ·) (false, ·), fun (b, t) => if b then .inl t else .inr t,
      fun x => by cases x <;> rfl, fun (b, _) => by cases b <;> rfl⟩
  let F : (Fin η → Bool) → (Fin η → Bool) → _root_.PMF ℤ := fun pos neg => _root_.PMF.pure
    ((∑ t : Fin η, if pos t then (1 : ℤ) else 0) - ∑ t : Fin η, if neg t then (1 : ℤ) else 0)
  refine Eq.symm ?_
  rw [eval_sampleCenteredBinomial,
    ← pi_map_comp_equiv (eval (uniform Bool)) e.symm, _root_.PMF.map_comp, _root_.PMF.map]
  change (pi fun _ : Fin η ⊕ Fin η => eval (uniform Bool)).bind
      (fun f => F (fun t => f (.inl t)) (fun t => f (.inr t))) = _
  rw [bind_pi_sum]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, eval_uniform]
  rw [BitString.uniformList_eq_map_ofFn, eval_uniform, _root_.PMF.bind_map,
    ← pi_uniformOfFintype]
  congr 1 with a : 1
  simp only [_root_.PMF.bind_map, Function.comp_def]
  congr 1 with b : 1
  simp [F]

/-- Independent repetitions of a program that is a pushforward of fair bits are the pushforward of
one product fair-bit law, read blockwise: the `PMF.pi` counterpart of the list-tape form
`eval_replicateFin_of_uniformList`. -/
theorem eval_replicateFin_of_eq_map {ι β : Type} [Fintype ι] (d : ProbComp β)
    (f : (ι → Bool) → β)
    (hd : eval d = (pi fun _ : ι => eval (uniform Bool)).map f) (m : ℕ) :
    eval (OracleComp.replicateFin m d) =
      (pi fun _ : Fin m × ι => eval (uniform Bool)).map
        fun bits i => f fun p => bits (i, p) := by
  classical
  have hd' : eval d = eval (f <$> uniform (ι → Bool)) := by
    rw [eval_map, eval_uniform, ← pi_uniformOfFintype, hd]
    simp only [eval_uniform]
  rw [OracleComp.replicateFin_eq_pi, eval_pi_congr (fun _ => hd'),
    ← OracleComp.replicateFin_eq_pi, eval_replicateFin_map_coords, eval_replicateFin]
  simp only [eval_uniform, ← pi_uniformOfFintype]
  rw [← pi_map_curry (fun _ : Fin m × ι => uniformOfFintype Bool), _root_.PMF.map_comp]
  rfl

/-- Centered real score of one fair bit: `1/2` for `true`, `-1/2` for `false`. -/
private noncomputable def fairBitScore (bit : Bool) : ℝ := if bit then 1 / 2 else -(1 / 2)

/-- Signed real weight of the fair bit at `(i, sign, t)` in `∑ i, a i * bitsToCBD η (bits i ·)`. -/
private noncomputable def cbdBitWeight {ι : Type*} {η : ℕ} (a : ι → ℤ) :
    ι × (Bool × Fin η) → ℝ
  | (i, sign, _) => if sign then (a i : ℝ) else -(a i : ℝ)

private theorem weightedSum_bitsToCBD_eq {ι : Type*} [Fintype ι] {η : ℕ} (a : ι → ℤ)
    (bits : ι × (Bool × Fin η) → Bool) :
    ((∑ i, a i * bitsToCBD η (fun p => bits (i, p)) : ℤ) : ℝ) =
      ∑ x, cbdBitWeight a x * fairBitScore (bits x) := by
  rw [Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [bitsToCBD, cbdBitWeight, fairBitScore, ite_true, Bool.false_eq_true, ite_false]
  push_cast
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> ring

private theorem sum_cbdBitWeight_sq {ι : Type*} [Fintype ι] {η : ℕ} (a : ι → ℤ) :
    ∑ x : ι × (Bool × Fin η), cbdBitWeight a x ^ 2 = 2 * η * ∑ i, (a i : ℝ) ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [cbdBitWeight, ite_true, Bool.false_eq_true, ite_false, neg_sq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Hoeffding tail for an integer-weighted sum of centered-binomial values of independent
fair-bit tables**, over any finite index type `ι`: if the squared weights sum to at most `V`, then
`Pr[T ≤ |∑ i, a i * bitsToCBD η (bits i ·)|] ≤ 2 exp (-T² / (η V))` for a uniformly random table
`bits : ι × (Bool × Fin η) → Bool`. The sum is a weighted sum of `2 * η * |ι|` centered fair bits of
oscillation `1`. No positivity hypothesis is needed: when `η = 0` or `V = 0` the exponent is `0` by
Lean's `x / 0 = 0`, and the bound `2` is trivially true. -/
theorem pi_bitsToCBD_weightedSum_tail_le {ι : Type*} [Fintype ι] {η : ℕ} (a : ι → ℤ)
    {V T : ℝ} (hV : ∑ i, (a i : ℝ) ^ 2 ≤ V) (hT : 0 ≤ T) :
    (pi fun _ : ι × (Bool × Fin η) => eval (uniform Bool)).toOuterMeasure
        {bits | T ≤ |((∑ i, a i * bitsToCBD η (fun p => bits (i, p)) : ℤ) : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-T ^ 2 / (η * V))) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity)]
  have hW : ∑ x : ι × (Bool × Fin η), cbdBitWeight a x ^ 2 ≤ 2 * η * V := by
    rw [sum_cbdBitWeight_sq]
    exact mul_le_mul_of_nonneg_left hV (by positivity)
  have h := PMF.pi_abs_sum_mul_ge_le_of_centered (fun _ => eval (uniform Bool))
    (fun _ => fairBitScore) (cbdBitWeight a)
    (fun _ => by simp [fairBitScore, eval_uniform])
    (L := 1) (fun _ x y => by cases x <;> cases y <;> norm_num [fairBitScore]) hW hT
  simp only [weightedSum_bitsToCBD_eq]
  refine h.trans_eq ?_
  congr 2
  ring

/-- **Hoeffding tail for an integer-weighted sum of independent samples of the actual
centered-binomial program**: if the squared weights sum to at most `V`, then
`Pr[T ≤ |∑ k, a k * e k|] ≤ 2 exp (-T² / (η V))` for
`e ← replicateFin count (sampleCenteredBinomial η)` (`pi_bitsToCBD_weightedSum_tail_le` through the
fair-bit representation). As there, the bound is the trivial `2` when `η = 0` or `V = 0`. -/
theorem replicateFin_sampleCenteredBinomial_weightedSum_tail_le {count η : ℕ} (a : Fin count → ℤ)
    {V T : ℝ} (hV : ∑ k, (a k : ℝ) ^ 2 ≤ V) (hT : 0 ≤ T) :
    (eval (OracleComp.replicateFin count (sampleCenteredBinomial η))).toOuterMeasure
        {e | T ≤ |((∑ k, a k * e k : ℤ) : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-T ^ 2 / (η * V))) := by
  rw [eval_replicateFin_of_eq_map _ (bitsToCBD η) (eval_sampleCenteredBinomial_eq_map_bitsToCBD η)
    count, _root_.PMF.toOuterMeasure_map_apply]
  exact pi_bitsToCBD_weightedSum_tail_le a hV hT

end Cslib.ProbComp
