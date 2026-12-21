/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWR
public import CslibFrontier.Crypto.Computational.LWR.RoundingBorder
import CslibFrontier.Computability.PolyTime.ZMod.ModulusSwitch
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Secret-Agnostic Module-LWE to Module-LWR Reduction

This module formalizes Theorem 3.2 of [BanerjeePeikertRosen2012] (Section 3.1, printed
pp. 12–13 / PDF pp. 12–13 in the September 29, 2011 version) in the rank-`d` negacyclic module
setting: for any secret distribution `secret` and any `B`-bounded error distribution `error`,
Module-LWR at modulus `p ≤ q` reduces to Module-LWE at modulus `q` with error law `error`
via the two explicit reductions `ModuleLWR.roundedDistinguisher` and
`ModuleLWR.borderDistinguisher`.

## Main definitions

* `Cslib.Crypto.ModuleLWR.roundedDistinguisher`: Module-LWE distinguisher rounding the target
  vector modulo `p` before calling `D`.
* `Cslib.Crypto.ModuleLWR.borderDistinguisher`: publicly testable `Border_B` distinguisher
  detecting whether any coordinate of `b` lies within `B` of a rounding threshold.

## Main results

* `Cslib.Crypto.ModuleLWR.advantage_le_moduleLWE`: concrete secret-agnostic reduction bound
  `LWR.advantage ≤ LWE.advantage (rounded) + LWE.advantage (border) + 2mnBp/q + mn · unifErr`.
* `Cslib.Crypto.ModuleLWR.isPPT_roundedDistinguisher`,
  `Cslib.Crypto.ModuleLWR.isPPT_borderDistinguisher`: uniform strict PPT certificates for the
  two reduction distinguishers.
* `Cslib.Crypto.decisionModuleLWRWith_of_decisionModuleLWEWith`,
  `Cslib.Crypto.decisionModuleLWR_of_decisionModuleLWE`: asymptotic Module-LWE → Module-LWR
  reductions (`[BanerjeePeikertRosen2012]`, Section 3.1, Theorem 3.2, printed pp. 12–13 /
  PDF pp. 12–13).

## Deviations from [BanerjeePeikertRosen2012]

* Theorem 3.2 is stated in terms of `DecisionModuleLWEWith` / `DecisionModuleLWRWith` over
  `ℤ_q[X] / (X^n + 1)` rather than unstructured `LWE_{n,q,χ}` / `LWR_{n,q,p}` (`n = 1`) or
  `RLWR_{R,q,p}` (`d = 1`), and assumes binary polynomial-time schedules `q, p, B` plus explicit
  negligibility of the border-collision and modulus-switching uniformity terms.
* The rounding-border predicate `IsRoundingBorder q p B` matches `[BanerjeePeikertRosen2012]`'s
  bad event `BAD := ⌊b + [-B, B]⌉_p ≠ {⌊b⌉_p}` (`Section 3.1, Theorem 3.2`, pp. 12–13), with a
  slightly tighter per-coordinate border cardinality bound `2 * B * p / q` in place of
  `(2 * B + 1) * p / q`.
* The concrete error bound handles `B`-bounded errors deterministically on the distribution
  support rather than allowing an extra `negl(n)` error tail above `B`.

## References

* [A. Banerjee, C. Peikert, A. Rosen, *Pseudorandom Functions and
  Lattices*][BanerjeePeikertRosen2012], Section 3.1, Theorem 3.2, printed pp. 12–13 (PDF
  pp. 12–13 in the September 29, 2011 version).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped _root_.Matrix NNReal ENNReal Cslib.Probability.PMF

namespace ModuleLWR

section FixedInstance

variable {m d n q : ℕ} [NeZero q]

/-- Module-LWE distinguisher rounding the target vector from `ZMod q` to `ZMod p` before `D`. -/
@[expose] def roundedDistinguisher (p : ℕ)
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool :=
  fun A b => D A (roundPolyVec p b)

/-- Border event on a Module-LWE target vector: some coordinate lies on the `B`-rounding border. -/
private def HasBorder (q p B : ℕ) (b : Fin m → Fin n → ZMod q) : Prop :=
  ∃ i j, IsRoundingBorder q p B (b i j)

/-- Publicly testable `Border_B` distinguisher for Module-LWE via `lwrIsBorderBool`. -/
@[expose] def borderDistinguisher (p B : ℕ) :
    Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool :=
  fun _ b => pure ((List.ofFn fun c : Fin (m * n) => (flattenPolyVec b c).val).any
    (lwrIsBorderBool q p B))

omit [NeZero q] in
private theorem borderDistinguisher_eq_true_iff {p B : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (b : Fin m → Fin n → ZMod q) :
    (List.ofFn fun c : Fin (m * n) => (flattenPolyVec b c).val).any
        (lwrIsBorderBool q p B) = true ↔ HasBorder q p B b := by
  simp only [List.any_eq_true, List.mem_ofFn, exists_exists_eq_and, HasBorder]
  rw [← finProdFinEquiv.exists_congr_right, Prod.exists]
  simp only [flattenPolyVec_apply, lwrIsBorderBool_eq_true_iff hp hpq]

private theorem advantage_roundedRandom_randomGame_le (p : ℕ) [NeZero p]
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    Game.advantage (ModuleLWE.randomGame (roundedDistinguisher p D)) (randomGame p D) ≤
      ((m * n : ℕ) : ℝ≥0) * (if p ∣ q then 0 else (p : ℝ≥0) / q) := by
  have hvec {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (k : ℕ) (f : α → β) :
      dist ((PMF.uniformOfFintype (Fin k → α)).map (fun v i => f (v i)))
        (PMF.uniformOfFintype (Fin k → β)) ≤
        (k : ℝ) * dist ((PMF.uniformOfFintype α).map f) (PMF.uniformOfFintype β) := by
    rw [← PMF.pi_uniformOfFintype, ← PMF.pi_map (fun _ => PMF.uniformOfFintype α) (fun _ => f),
      ← PMF.iid_eq_pi, ← PMF.pi_uniformOfFintype, ← PMF.iid_eq_pi]
    exact PMF.dist_iid_le _ _ k
  simp only [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment, roundedDistinguisher,
    randomGame, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine Game.advantage_bind_le_nnreal _ _ _ fun A => ?_
  simpa only [PMF.bind_map, Function.comp_def] using
    Game.advantage_bind_le_of_closeTo (closeTo_of_dist_le (show dist
        ((PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).map (roundPolyVec p)) _ ≤ _ from
      (hvec m (fun (r : Fin n → ZMod q) j => ZMod.modulusSwitch p (r j))).trans <|
        (mul_le_mul_of_nonneg_left ((hvec n (ZMod.modulusSwitch p)).trans
          (mul_le_mul_of_nonneg_left dist_modulusSwitch_uniform_ite_le (Nat.cast_nonneg _)))
          (Nat.cast_nonneg _)).trans_eq (by split_ifs <;> simp [Nat.cast_mul, mul_assoc])))
      fun v => ProbComp.eval (D A v)

private theorem succProbability_randomGame_border_le {p B : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    Game.succProbability
        (ModuleLWE.randomGame (m := m) (d := d) (n := n) (q := q) (borderDistinguisher p B)) ≤
      ((m * n : ℕ) : ℝ≥0) * ((2 * B * p : ℕ) : ℝ≥0) / q := by
  classical
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
    ENNReal.coe_div (by exact_mod_cast NeZero.ne q), ENNReal.coe_mul]
  simp only [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment, borderDistinguisher,
    ProbComp.eval_pure, PMF.bind_const]
  refine (PMF.sum_exists_eq_true_bind_le _ (fun b (ij : Fin m × Fin n) =>
    lwrIsBorderBool q p B (b ij.1 ij.2).val) _ fun b hb => ?_).trans ?_
  · obtain ⟨i, j, hij⟩ := (borderDistinguisher_eq_true_iff hp hpq b).mp hb
    exact ⟨(i, j), (lwrIsBorderBool_eq_true_iff hp hpq (b i j)).mpr hij⟩
  · refine (Finset.sum_le_sum (g := fun _ => ((2 * B * p : ℕ) : ℝ≥0∞) / q) fun ij _ => ?_).trans ?_
    · rw [← Function.comp_def (fun x : ZMod q => PMF.pure (lwrIsBorderBool q p B x.val))
          (fun b : Fin m → Fin n → ZMod q => b ij.1 ij.2), ← PMF.bind_map,
        ← Function.comp_def (fun r : Fin n → ZMod q => r ij.2), ← PMF.map_comp,
        ← PMF.pi_uniformOfFintype, PMF.pi_map_eval, ← PMF.pi_uniformOfFintype, PMF.pi_map_eval,
        PMF.bind_apply, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, ZMod.card, PMF.pure_apply, ← Finset.mul_sum,
        eq_comm (a := true), Finset.sum_boole]
      simp_rw [lwrIsBorderBool_eq_true_iff hp hpq]
      rw [div_eq_mul_inv, mul_comm _ (_⁻¹)]
      gcongr
      exact_mod_cast card_isRoundingBorder_le (q := q) (p := p) (B := B) hp hpq
    · simp [Finset.sum_const, mul_div_assoc]

private theorem advantage_realGame_roundedLWE_le {p B : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (secretLaw : PMF (Fin d → Fin n → ZMod q)) (errorLaw : PMF (Fin m → Fin n → ZMod q))
    (hB : ∀ e ∈ errorLaw.support, ModuleSIS.inInfNormBound B e)
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    Game.advantage (realGame p secretLaw D)
        (ModuleLWE.realGame secretLaw errorLaw (roundedDistinguisher p D)) ≤
      Game.succProbability
        (ModuleLWE.realGame secretLaw errorLaw (borderDistinguisher p B)) := by
  simp only [realGame, ModuleLWE.realGame, ModuleLWE.eval_realExperiment, roundedDistinguisher,
    ProbComp.eval_bind, ProbComp.eval_uniform, PMF.monad_bind_eq_bind]
  refine Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun s _ => ?_
  rw [← PMF.bind_const errorLaw ((PMF.uniformOfFintype _).bind fun A =>
    ProbComp.eval (D A (sample p A s)))]
  refine Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun e he =>
    Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun A _ => ?_
  by_cases hbd : HasBorder q p B (ModuleLWE.sample A s e)
  · simp only [borderDistinguisher, ProbComp.eval_pure,
      (borderDistinguisher_eq_true_iff hp hpq (ModuleLWE.sample A s e)).mpr hbd,
      Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
    exact Game.advantage_le_one _ _
  · rw [show roundPolyVec p (ModuleLWE.sample A s e) = sample p A s from funext fun i =>
      funext fun j => by_contra fun hne =>
        hbd ⟨i, j, isRoundingBorder_of_add_modulusSwitch_ne (hB e he i j) hne⟩,
      Game.advantage_self]
    exact zero_le

/-- **Concrete secret-agnostic Module-LWE → Module-LWR bound** (`[BanerjeePeikertRosen2012]`,
Section 3.1, Theorem 3.2, printed pp. 12–13 / PDF pp. 12–13): for any secret law `secretLaw`,
`B`-bounded `errorLaw`, `0 < p ≤ q`, and distinguisher `D`, `ModuleLWR.advantage` is bounded by
the rounded and border Module-LWE advantages plus border and uniformity errors. -/
theorem advantage_le_moduleLWE {p B : ℕ} [NeZero p] (hpq : p ≤ q)
    (secretLaw : PMF (Fin d → Fin n → ZMod q)) (errorLaw : PMF (Fin m → Fin n → ZMod q))
    (hB : ∀ e ∈ errorLaw.support, ModuleSIS.inInfNormBound B e)
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    advantage p secretLaw D ≤
      ModuleLWE.advantage secretLaw errorLaw (roundedDistinguisher p D) +
      ModuleLWE.advantage secretLaw errorLaw (borderDistinguisher p B) +
      ((m * n : ℕ) : ℝ≥0) * ((2 * B * p : ℕ) : ℝ≥0) / q +
      ((m * n : ℕ) : ℝ≥0) * (if p ∣ q then 0 else (p : ℝ≥0) / q) := by
  have hp : 0 < p := NeZero.pos p
  dsimp only [advantage, ModuleLWE.advantage]
  game_trans [ModuleLWE.realGame secretLaw errorLaw (roundedDistinguisher p D),
    ModuleLWE.randomGame (roundedDistinguisher p D)]
  · exact (advantage_realGame_roundedLWE_le hp hpq secretLaw errorLaw hB D).trans <|
      (Game.succProbability_le_add_of_advantage_le
        (g₁ := ModuleLWE.randomGame (m := m) (d := d) (n := n) (q := q)
          (borderDistinguisher p B)) le_rfl).trans <|
        add_le_add
          (succProbability_randomGame_border_le (m := m) (d := d) (n := n) (q := q) hp hpq) le_rfl
  · exact le_rfl
  · exact advantage_roundedRandom_randomGame_le p D
  · exact le_of_eq (by ring)

end FixedInstance

section Asymptotic

private def roundSampleWord (q p : ℕ) (sample : List Bool) : List Bool :=
  let pair := ModuleLWE.sampleDecoder.decode sample
  encProd encBits (encList encNat)
    (pair.1, pair.2.map fun x : ℕ => ZMod.modulusSwitchResidue q p (x : ℤ))

private def borderSampleWord (q p B : ℕ) (sample : List Bool) : Bool :=
  (ModuleLWE.sampleDecoder.decode sample).2.any (lwrIsBorderBool q p B)

/-- Binary polynomial-time input-rounding preparation mapping `ModuleLWE.Input` to
`ModuleLWR.Input`. -/
theorem computableInPolyTime_roundInput {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat) :
    ComputableInPolyTime
      (fun x : ModuleLWE.Input m d n q =>
        (⟨x.secParam, x.matrix, roundPolyVec (p x.secParam) x.target⟩ : Input m d n q p))
      (ModuleLWE.encInput m d n q) (encInput m d n q p) := by
  refine ComputableInPolyTime.of_enc_eq
    (by realize_ppt [roundSampleWord] : ComputableInPolyTime
      (fun x : ModuleLWE.Input m d n q => (x.secParam, roundSampleWord (q x.secParam) (p x.secParam)
        (ModuleLWE.encodeSample (x.matrix, x.target))))
      (ModuleLWE.encInput m d n q) (encProd encUnary encBits)) fun x => ?_
  simp only [encInput, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, Input.words,
    roundSampleWord, encodeSample, ModuleLWE.encodeSample, Decoder.decode_enc]
  congr 4
  rw [List.map_ofFn, List.ofFn_inj]
  funext c
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp [flattenPolyVec_apply, roundPolyVec,
    ZMod.modulusSwitchResidue_eq_val (NeZero.pos _) (NeZero.pos _)]

/-- `roundedDistinguisher` preserves uniform strict PPT. -/
theorem isPPT_roundedDistinguisher {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    {D : Distinguisher m d n q p} (hD : D.IsPPT) :
    ModuleLWE.Distinguisher.IsPPT (fun κ => roundedDistinguisher (p κ) (D κ)) :=
  IsPPTOn.preprocess hD (computableInPolyTime_roundInput hq hp)

/-- `borderDistinguisher` is uniform strict PPT when `q, p, B` are binary polynomial-time. -/
theorem isPPT_borderDistinguisher {m d n q p B : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat) :
    ModuleLWE.Distinguisher.IsPPT (m := m) (d := d) (n := n) (q := q)
      (fun κ => borderDistinguisher (p κ) (B κ)) :=
  (by realize_ppt [borderSampleWord] : ComputableInPolyTime
    (fun x : ModuleLWE.Input m d n q =>
      borderSampleWord (q x.secParam) (p x.secParam) (B x.secParam)
        (ModuleLWE.encodeSample (x.matrix, x.target)))
    (ModuleLWE.encInput m d n q) encBool).isPPTOn.congr fun x => by
      simp only [borderDistinguisher, borderSampleWord, ModuleLWE.encodeSample, Decoder.decode_enc]

end Asymptotic

end ModuleLWR

/-- **Asymptotic secret-agnostic Module-LWE → Module-LWR reduction** (`[BanerjeePeikertRosen2012]`,
Section 3.1, Theorem 3.2, printed pp. 12–13 / PDF pp. 12–13): `DecisionModuleLWEWith` with
`B`-bounded errors implies `DecisionModuleLWRWith` for the same secret law whenever `p ≤ q`,
`m * n * B * p / q` and `(if p ∣ q then 0 else m * n * p / q)` are negligible, and `q, p, B`
are binary polynomial-time. -/
theorem decisionModuleLWRWith_of_decisionModuleLWEWith {m d n q p B : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    {secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))}
    {error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ))}
    (hlwe : DecisionModuleLWEWith m d n q secret error) (hpq : ∀ κ, p κ ≤ q κ)
    (hbound : ∀ κ, ∀ e ∈ (error κ).support, ModuleSIS.inInfNormBound (B κ) e)
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat)
    (hborder : Negligible fun κ => ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ)
    (hunif : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) :
    DecisionModuleLWRWith m d n q p secret := fun D hD =>
  negligible_of_le
    ((((hlwe _ (ModuleLWR.isPPT_roundedDistinguisher hq hp hD)).add
      (hlwe _ (ModuleLWR.isPPT_borderDistinguisher (m := m) (d := d) (n := n) hq hp hB))).add
      (hborder.const_mul 2)).add hunif) fun κ =>
    (ModuleLWR.advantage_le_moduleLWE (hpq κ) (secret κ) (error κ) (hbound κ) (D κ)).trans_eq <| by
      simp only [Pi.add_apply, ModuleLWE.advantage]
      push_cast
      ring

/-- **Uniform-secret Module-LWE → Module-LWR reduction** (`[BanerjeePeikertRosen2012]`,
Section 3.1, Theorem 3.2, printed pp. 12–13 / PDF pp. 12–13): `DecisionModuleLWE` with
`B`-bounded polynomial noise implies `DecisionModuleLWR`. -/
theorem decisionModuleLWR_of_decisionModuleLWE {m d n q p B : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)] {noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))}
    (hlwe : DecisionModuleLWE m d n q noise) (hpq : ∀ κ, p κ ≤ q κ)
    (hbound : ∀ κ, ∀ e ∈ (noise κ).support, ∀ j, |(e j).valMinAbs| ≤ B κ)
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat)
    (hborder : Negligible fun κ => ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ)
    (hunif : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) :
    DecisionModuleLWR m d n q p :=
  decisionModuleLWRWith_of_decisionModuleLWEWith hlwe hpq
    (fun κ _ he i j => hbound κ _ ((PMF.mem_support_pi_iff _ _).mp he i) j)
    hq hp hB hborder hunif

end Cslib.Crypto
