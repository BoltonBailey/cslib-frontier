/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Crypto.Computational.SecondPreimageResistant.Concrete
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for second-preimage resistance implications and separations

Checks for `CslibFrontier/Crypto/Computational/SecondPreimageResistant/Relations.lean` as a
`module` client with ordinary imports:

* Concrete evaluations of `ignoreHeadBit`, `flipHeadBit`, and `plantEasyBranch`, plus
  boundary-length checks (`k = 0, 1, 2`) and a cross-length-collision witness for non-constant `k`.
* The Section 8.11.1 separation (`not_secondPreimageResistant_ignoreHeadBit_id` and hypothesis-form
  `OneWayOn.ignoreHeadBit`) and the bit-string Exercise 8.23(c) separations for constant `k`
  (`secondPreimageResistant_plantEasyBranch_id`, `not_oneWayOn_plantEasyBranch_id`,
  `exercise8_23c_compressing`) and growing schedules `plantEasyBranchAt`
  (`exercise8_23c_polyBounded` and `Concrete.lean` witnesses).
* Necessity of the super-polynomial compression premise in
  `SecondPreimageResistantOn.oneWayOn_of_outputLength`: `id` is `SecondPreimageResistant` and
  length-preserving (`outLen n = n`), yet not one-way on `{0,1}ⁿ` because `2 ^ n / 2 ^ n = 1` is
  not negligible (`not_oneWayOn_id`).
* The composed `(8.17)` chain `HashFamily H → OneWay (keyDigest H)` and concrete `(n, d)` /
  `(n, r)` reduction bounds.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.SecondPreimageResistantRelations

open Cslib Cslib.Crypto Cslib.ProbComp Cslib.Probability Cslib.Probability.ControlTime
open Turing.MultiTapeTM
open scoped NNReal ENNReal

example : flipHeadBit [false, true] = [true, true] := rfl

example : flipHeadBit [] = [true] := rfl

example : ignoreHeadBit id [false, true] = ignoreHeadBit id (flipHeadBit [false, true]) := rfl

example : plantEasyBranch 2 id [false, false, true] = [true, true] := rfl

example : plantEasyBranch 2 id [true, false, true] = [false, true, false, true] := rfl

theorem not_oneWay_id : ¬ OneWay id :=
  not_oneWay_of_inverse id (fun _ y => y)
    (ComputableInPolyTime.id' (encIn := encBits)).isPPT (fun _ => rfl)

/-- **Necessity of compression in `SecondPreimageResistantOn.oneWayOn_of_outputLength`**: `id` is
`SecondPreimageResistant` (see `CslibFrontierTests/Crypto/SecondPreimageResistant.lean`) and
length-preserving (`outLen n = n`), yet not one-way on `{0,1}ⁿ`: for an injective function,
one-wayness on a domain containing the `n`-bit words is `OneWay`. -/
theorem not_oneWayOn_id : ¬ OneWayOn id (fun n w => decide (w.length = n)) := fun h =>
  not_oneWay_id (h.oneWay_of_injective Function.injective_id fun _ _ => decide_eq_true)

/-- `ignoreHeadBit id` is not second-preimage resistant. -/
theorem not_secondPreimageResistant_ignoreHeadBit_id :
    ¬ SecondPreimageResistant (ignoreHeadBit id) :=
  not_secondPreimageResistantOn_ignoreHeadBit id (Filter.Eventually.of_forall fun _ _ _ => rfl)

/-- `ignoreHeadBit id` is not second-preimage resistant on `{0,1}ⁿ` either. -/
theorem not_secondPreimageResistantOn_ignoreHeadBit_id :
    ¬ SecondPreimageResistantOn (ignoreHeadBit id) (fun n w => decide (w.length = n)) :=
  not_secondPreimageResistantOn_ignoreHeadBit id <|
    Filter.eventually_ge_atTop 1 |>.mono fun n hn x hlen => by
      cases x with
      | nil => simp at hlen; omega
      | cons b xs => simpa [flipHeadBit] using hlen

/-- Explicit unconditional witness for Exercise 8.23(c) on bit strings: `plantEasyBranch 2 id` is
`SecondPreimageResistantOn`, `SecondPreimageResistant`, and `¬ OneWay`. -/
theorem secondPreimageResistantOn_plantEasyBranch_id (valid : ℕ → List Bool → Bool) :
    SecondPreimageResistantOn (plantEasyBranch 2 id) valid :=
  (SecondPreimageResistantOn.of_injective (ComputableInPolyTime.id' (encIn := encBits))
    fun _ _ _ _ _ h => h).plantEasyBranch 2

theorem secondPreimageResistant_plantEasyBranch_id :
    SecondPreimageResistant (plantEasyBranch 2 id) :=
  secondPreimageResistantOn_plantEasyBranch_id _

theorem not_oneWayOn_plantEasyBranch_id :
    ¬ OneWayOn (plantEasyBranch 2 id) (fun n w => decide (w.length = n)) :=
  not_oneWayOn_plantEasyBranch 2 id (Filter.Eventually.of_forall fun _ _ => decide_eq_true)

/-- Separation witness between `SecondPreimageResistantOn` (Definition 8.6 on `{0,1}ⁿ`) and the
any-length strengthening `SecondPreimageResistant`: strip a leading `false` bit. On fixed-length
words `{0,1}ⁿ` this function is injective, so `SecondPreimageResistantOn` holds unconditionally,
while cross-length collisions refute `SecondPreimageResistant` and allow trivial inversion. -/
private def stripFalseHead (w : List Bool) : List Bool :=
  if w.headD true then w else w.tail

private theorem stripFalseHead_injOn_length {x x' : List Bool} (hlen : x'.length = x.length)
    (heq : stripFalseHead x' = stripFalseHead x) : x' = x := by
  cases x with
  | nil =>
    cases x' with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as =>
    cases x' with
    | nil => simp at hlen
    | cons b bs =>
      have htlen : bs.length = as.length := by simpa using hlen
      cases a <;> cases b <;>
        simp only [stripFalseHead, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons] at heq
      · rw [heq]
      · have hlen' := congrArg List.length heq
        simp at hlen'
        omega
      · have hlen' := congrArg List.length heq
        simp at hlen'
        omega
      · rw [(List.cons.inj heq).2]

theorem secondPreimageResistantOn_stripFalseHead :
    SecondPreimageResistantOn stripFalseHead (fun n w => decide (w.length = n)) := by
  have hpoly : ComputableInPolyTime stripFalseHead encBits encBits := by
    unfold stripFalseHead
    polytime
  exact SecondPreimageResistantOn.of_injective hpoly fun n x x' hx hx' heq =>
    stripFalseHead_injOn_length ((of_decide_eq_true hx').trans hx.symm) heq

theorem not_secondPreimageResistant_stripFalseHead : ¬ SecondPreimageResistant stripFalseHead := by
  let adv : SecondPreimageFinder := fun _ x => pure (false :: x)
  have hpoly : ComputableInPolyTime (fun x : List Bool => false :: x) encBits encBits := by polytime
  refine not_secondPreimageResistantOn_of_le_succProbability (c := (1 / 2 : ℝ≥0))
    (by norm_num) adv hpoly.isPPT (Filter.Eventually.of_forall fun n => ?_)
  rw [← secondPreimageGame_eq_secondPreimageGameOn]
  unfold secondPreimageGame secondPreimageExperiment adv
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind]
  have hhalf : (1 / 2 : ℝ≥0∞) ≤
      ((BitString.uniformList n).bind fun x =>
        PMF.pure
          ((false :: x != x) && (stripFalseHead (false :: x) == stripFalseHead x))) true := by
    have hsub : ∀ x : List Bool, x.headD true = true →
        ((false :: x != x) && (stripFalseHead (false :: x) == stripFalseHead x)) = true :=
      fun x hx => by
        have hne : false :: x ≠ x := ne_of_apply_ne List.length (by simp)
        cases x with
        | nil => simp [stripFalseHead]
        | cons b bs =>
          simp only [List.headD_cons] at hx
          subst hx
          simp [stripFalseHead, hne]
    cases n with
    | zero =>
      simp [hsub [] rfl]
    | succ k =>
      rw [BitString.uniformList_succ, PMF.bind_bind, PMF.bind_apply, tsum_bool]
      have ht : ((PMF.map (List.cons true) (BitString.uniformList k)).bind fun x =>
          PMF.pure ((false :: x != x) &&
            (stripFalseHead (false :: x) == stripFalseHead x))) true = 1 := by
        rw [PMF.bind_map]
        have hconst : (fun l : List Bool =>
            PMF.pure ((false :: (true :: l) != true :: l) &&
              (stripFalseHead (false :: true :: l) == stripFalseHead (true :: l)))) =
            fun _ => PMF.pure true := by
          ext l b
          simp [hsub (true :: l) rfl]
        change ((BitString.uniformList k).bind (fun l : List Bool =>
            PMF.pure ((false :: (true :: l) != true :: l) &&
              (stripFalseHead (false :: true :: l) == stripFalseHead (true :: l))))) true = 1
        simp only [hconst, PMF.bind_const, PMF.pure_apply_self]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ht, mul_one,
        one_div, le_add_self]
  have h12 : (1 / 2 : ℝ≥0) = (1 / 2 : ℝ≥0∞).toNNReal := by simp [ENNReal.toNNReal_ofNat]
  rw [Game.succProbability, h12]
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hhalf

theorem not_oneWay_stripFalseHead : ¬ OneWay stripFalseHead := by
  let inv : List Bool → List Bool := fun y => if y.headD false then y else false :: y
  have hinv_poly : ComputableInPolyTime inv encBits encBits := by
    unfold inv
    polytime
  have hright (w : List Bool) : stripFalseHead (inv w) = w := by
    cases w with
    | nil => simp [inv, stripFalseHead]
    | cons c cs => cases c <;> simp [inv, stripFalseHead]
  refine not_oneWay_of_inverse stripFalseHead (fun _ y => inv y) hinv_poly.isPPT fun x =>
    hright (stripFalseHead x)

/-- Concrete boundary-length checks at `k = 0, 1, 2`:
- `k = 0`: `plantEasyBranch 0 id` expands `n`-bit words to `(n + 1)`-bit digests (`s = 1 / 2`).
- `k = 1`: with `H = List.drop 1`, `plantEasyBranch 1 H` is length-preserving (`s = 1`, not strict
  compression `s > 1`).
- `k = 2`: with `H = List.drop 2`, `plantEasyBranch 2 H` compresses `n ↦ n - 1` (`s = 2 > 1`). -/
example : plantEasyBranch 0 id [true, false] = [true, true, false] ∧
    (plantEasyBranch 0 id [true, false]).length = 3 := ⟨rfl, rfl⟩

example (w : List Bool) : (plantEasyBranch 0 id w).length = w.length + 1 := by
  simpa [plantEasyBranch] using
    length_plantEasyBranchAt_eq (k := fun _ => 0) (H := id) (n := w.length) rfl rfl

example : (plantEasyBranch 1 (List.drop 1) [false, true]).length = 2 ∧
    (plantEasyBranch 1 (List.drop 1) [true, false]).length = 2 := ⟨rfl, rfl⟩

example (w : List Bool) (hw : 1 ≤ w.length) :
    (plantEasyBranch 1 (List.drop 1) w).length = w.length := by
  have h := length_plantEasyBranchAt_eq (k := fun _ => 1) (H := List.drop 1) (n := w.length)
    rfl (by simp)
  simpa [plantEasyBranch] using h.trans (by omega)

/-- Concrete compressing output-length check for `plantEasyBranch 2 (List.drop 2)` (`3 ↦ 2`). -/
example : (plantEasyBranch 2 (List.drop 2) [false, false, true]).length = 2 := rfl

example : (plantEasyBranch 2 (List.drop 2) [true, false, true]).length = 2 := rfl

theorem length_plantEasyBranch_drop (w : List Bool) (hw : 2 ≤ w.length) :
    (plantEasyBranch 2 (List.drop 2) w).length = w.length - 1 := by
  have h := length_plantEasyBranchAt_eq (k := fun _ => 2) (H := List.drop 2) (n := w.length)
    rfl (by simp)
  simpa [plantEasyBranch] using h.trans (by omega)

/-- Growing polynomially bounded branch-width schedule `k n = Nat.log 2 (n + 1) + 1`, giving
compression ratio `s n = 2 ^ Nat.log 2 (n + 1)` with `2 ≤ s n ≤ n + 1` and `s n > (n + 1) / 2` for
every `n ≥ 1`. -/
private def logBranchWidth (n : ℕ) : ℕ :=
  Nat.log 2 (n + 1) + 1

private theorem computableInPolyTime_logBranchWidth :
    ComputableInPolyTime logBranchWidth encUnary encUnary := by
  unfold logBranchWidth
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_log_two.comp
      (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)))
    (ComputableInPolyTime.const 1)

private theorem logBranchWidth_le_self {n : ℕ} (hn : 2 ≤ n) : logBranchWidth n ≤ n := by
  unfold logBranchWidth
  suffices hlt : n + 1 < 2 ^ n from
    Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt)
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    omega

private theorem polynomiallyBounded_two_pow_logBranchWidth :
    PolynomiallyBounded (fun n => 2 ^ logBranchWidth n) := by
  refine PolynomiallyBounded.mono_of_le (g := fun n => 2 * (n + 1)) (by fun_prop) fun n => ?_
  rw [logBranchWidth, pow_succ', Nat.mul_le_mul_left_iff (by decide)]
  exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)

/-- **Exercise 8.23(c), growing polynomially bounded compression witness**: with
`k n = Nat.log 2 (n + 1) + 1`, `plantEasyBranchAt k H` compresses `n`-bit inputs (`n ≥ 2`) to
`(n - Nat.log 2 (n + 1))`-bit digests (growing poly-bounded ratio `s n = 2 ^ Nat.log 2 (n + 1)`
with `2 ≤ s n ≤ n + 1` and `s n > (n + 1) / 2` for `n ≥ 1`), preserves `SecondPreimageResistantOn`
on Definition 8.6's fixed-length domain `{0,1}ⁿ`, and fails `OneWayOn` on `{0,1}ⁿ`. -/
theorem exercise8_23c_polyBounded {H : List Bool → List Bool}
    (hH : SecondPreimageResistantOn H (fun n w => decide (w.length = n)))
    (hlen : ∀ w : List Bool, 2 ≤ w.length → (H w).length = w.length - logBranchWidth w.length) :
    (∀ w : List Bool, 2 ≤ w.length →
        (plantEasyBranchAt logBranchWidth H w).length = w.length - Nat.log 2 (w.length + 1)) ∧
      SecondPreimageResistantOn (plantEasyBranchAt logBranchWidth H)
        (fun n w => decide (w.length = n)) ∧
      ¬ OneWayOn (plantEasyBranchAt logBranchWidth H)
        (fun n w => decide (w.length = n)) := by
  refine ⟨fun w hw => ?_,
    hH.plantEasyBranchAt computableInPolyTime_logBranchWidth
      (Filter.Eventually.of_forall fun _ _ hv => by rw [of_decide_eq_true hv]),
    not_oneWayOn_plantEasyBranchAt_of_polynomiallyBounded logBranchWidth H
      polynomiallyBounded_two_pow_logBranchWidth
      (Filter.Eventually.of_forall fun _ _ => decide_eq_true)⟩
  have hle := logBranchWidth_le_self hw
  have h := length_plantEasyBranchAt_eq (k := logBranchWidth) (H := H) (n := w.length) rfl
    (hlen w hw)
  rw [h, logBranchWidth] at *
  omega

-- Unconditional witness for `plantEasyBranchAt logBranchWidth id` on `{0,1}ⁿ`, plus concrete
-- cross-length collision showing necessity of `k w'.length = k n` for non-constant `k`:
example :
    SecondPreimageResistantOn (plantEasyBranchAt logBranchWidth id)
        (fun n w => decide (w.length = n)) ∧
      ¬ OneWayOn (plantEasyBranchAt logBranchWidth id) (fun n w => decide (w.length = n)) ∧
      ([false, false] ≠ [false, false, false] ∧
        plantEasyBranchAt logBranchWidth id [false, false] =
          plantEasyBranchAt logBranchWidth id [false, false, false]) :=
  ⟨(SecondPreimageResistantOn.of_injective (ComputableInPolyTime.id' (encIn := encBits))
      fun _ _ _ _ _ h => h).plantEasyBranchAt computableInPolyTime_logBranchWidth
      (Filter.Eventually.of_forall fun _ _ hv => by rw [of_decide_eq_true hv]),
    not_oneWayOn_plantEasyBranchAt_of_polynomiallyBounded logBranchWidth id
      polynomiallyBounded_two_pow_logBranchWidth
      (Filter.Eventually.of_forall fun _ _ => decide_eq_true),
    ⟨by decide, rfl⟩⟩

-- Concrete `Concrete.lean` witnesses for `plantEasyBranchAt logBranchWidth`:
example (H : List Bool → List Bool) {Resource : Type*}
    (Within : ℕ → Resource → SecondPreimageFinder → Prop)
    (InvWithin : ℕ → Resource → Inverter → Prop)
    {ε : ℕ → Resource → ℝ≥0} {r : Resource}
    (hSPR : Game.SuccWithin
      (fun A n => ProbComp.eval (secondPreimageGameOn H (fun m w => decide (w.length = m)) A n))
      Within ε)
    (hadmitP : InvWithin 3 r (plantEasyBranchAtInverter logBranchWidth))
    (hlt8 : ε 3 r < 1 / 8) :
    (∃ B : Probability.ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
        ∀ n, WithinInversionControl n B (plantEasyBranchAtInverter logBranchWidth)) ∧
      Game.SuccWithin
        (fun A n => ProbComp.eval
          (secondPreimageGameOn (plantEasyBranchAt logBranchWidth H)
            (fun m w => decide (w.length = m)) A n))
        Within ε ∧
      ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          (inversionGameOn (plantEasyBranchAt logBranchWidth H)
            (fun k w => decide (w.length = k)) A m))
        InvWithin ε := by
  refine ⟨Probability.ControlTime.exists_withinControlProfile_of_isPPTOn
      (isPPT_plantEasyBranchAtInverter computableInPolyTime_logBranchWidth),
    succWithin_secondPreimageGameOn_plantEasyBranchAt logBranchWidth
      (fun _ _ hv => by rw [of_decide_eq_true hv]) hSPR,
    not_succWithin_inversionGameOn_plantEasyBranchAt logBranchWidth H (n := 3) (by decide)
      (fun _ hw => decide_eq_true hw) hadmitP ?_⟩
  have hpow : ((1 / 2 : ℝ≥0) ^ logBranchWidth 3 : ℝ≥0) = 1 / 8 := by
    apply NNReal.coe_injective
    have hk3 : logBranchWidth 3 = 3 := by decide
    rw [hk3]
    norm_num
  rwa [hpow]

/-- **Exercise 8.23(c), compressing instance at `k = 2`**: given any `SecondPreimageResistant H`
compressing `n`-bit inputs to `(n - 2)`-bit digests (`n ≥ 2`), `plantEasyBranch 2 H` maps
`n`-bit inputs to `(n - 1)`-bit digests, remains `SecondPreimageResistant` (and
`SecondPreimageResistantOn` on every `valid`), and is not one-way on `{0,1}ⁿ`. -/
theorem exercise8_23c_compressing {H : List Bool → List Bool} (hH : SecondPreimageResistant H)
    (hlen : ∀ w : List Bool, 2 ≤ w.length → (H w).length = w.length - 2)
    (valid : ℕ → List Bool → Bool) :
    (∀ w : List Bool, 2 ≤ w.length → (plantEasyBranch 2 H w).length = w.length - 1) ∧
      SecondPreimageResistantOn (plantEasyBranch 2 H) valid ∧
      SecondPreimageResistant (plantEasyBranch 2 H) ∧
      ¬ OneWayOn (plantEasyBranch 2 H) (fun n w => decide (w.length = n)) := by
  refine ⟨fun w hw => ?_, (hH.mono fun _ _ _ => rfl).plantEasyBranch 2,
    hH.plantEasyBranch 2,
    not_oneWayOn_plantEasyBranch 2 H (Filter.Eventually.of_forall fun _ _ => decide_eq_true)⟩
  rw [length_plantEasyBranch]
  split_ifs
  · omega
  · rw [hlen w hw]
    omega

private theorem negligible_two_thirds_div :
    Negligible fun n => (2 : ℝ≥0) ^ (2 * (n / 3)) / (2 : ℝ≥0) ^ n := by
  have hhalf : Negligible fun n => (1 / 2 : ℝ≥0) ^ (n / 3) :=
    (negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)).comp_of_polynomial_bound
      (bound := fun m => 3 * m + 2)
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨3 * b, fun n hn => by omega⟩)
      (by fun_prop) (Filter.Eventually.of_forall fun n => by omega)
  refine negligible_of_le hhalf fun n => ?_
  have hle : 2 * (n / 3) ≤ n := by omega
  have hpow : (2 : ℝ≥0) ^ n =
      (2 : ℝ≥0) ^ (2 * (n / 3)) * (2 : ℝ≥0) ^ (n - 2 * (n / 3)) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  calc
    (2 : ℝ≥0) ^ (2 * (n / 3)) / (2 : ℝ≥0) ^ n
        = (1 / 2 : ℝ≥0) ^ (n - 2 * (n / 3)) := by
            rw [hpow, div_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero), one_div, inv_pow]
    _ ≤ (1 / 2 : ℝ≥0) ^ (n / 3) :=
          pow_le_pow_of_le_one zero_le (by norm_num) (by omega)

/-- Composed **(8.17)** chain
`HashFamily H → SecondPreimageResistant (keyDigest H) → OneWay (keyDigest H)`: second-preimage
resistance on the domain that accepts every answer gives one-wayness on that domain, which is
`OneWay`. -/
example {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    OneWay (CollisionResistantToOneWay.keyDigest H) := by
  refine oneWayOn_true_iff.mp (hH.secondPreimageResistant_keyDigest.oneWayOn_of_outputLength
    (outLen := fun n => 2 * (n / 3)) (Filter.Eventually.of_forall fun n w hw => ?_)
    negligible_two_thirds_div)
  simp [CollisionResistantToOneWay.keyDigest, hw, hH.length_eq, two_mul,
    Nat.min_eq_left (Nat.div_le_self n 3)]

/-- Section 8.11.1 separation on `{0,1}ⁿ`: if `f` is one-way there, `ignoreHeadBit f` stays
one-way while failing second-preimage resistance. -/
example {f : List Bool → List Bool} (hf : OneWayOn f fun n w => decide (w.length = n)) :
    OneWayOn (ignoreHeadBit f) (fun n w => decide (w.length = n)) ∧
      ¬ SecondPreimageResistantOn (ignoreHeadBit f) (fun n w => decide (w.length = n)) :=
  ⟨hf.ignoreHeadBit (Filter.Eventually.of_forall fun n w hw => by
      simp only [decide_eq_true_eq, List.length_tail] at hw ⊢
      omega),
    not_secondPreimageResistantOn_ignoreHeadBit f <|
      Filter.eventually_ge_atTop 1 |>.mono fun n hn x hlen => by
        cases x with
        | nil => simp at hlen; omega
        | cons b xs => simpa [flipHeadBit] using hlen⟩

/-- Concrete `(n = 2, d = 1)` reduction bound for `List.take 1` on `{0,1}²`:
`OWadv ≤ SPRadv + 2¹ / 2²`. -/
example (adversary : Inverter) :
    Game.succProbability (ProbComp.eval
      (inversionGameOn (List.take 1) (fun n w => decide (w.length = n)) adversary 2)) ≤
      Game.succProbability
        (ProbComp.eval
          (secondPreimageGameOn (List.take 1) (fun n w => decide (w.length = n))
            (inverterToSecondPreimage (List.take 1) adversary) 2)) +
        (2 : ℝ≥0) ^ 1 / (2 : ℝ≥0) ^ 2 :=
  succProbability_inversionGameOn_le_secondPreimageGameOn_add (fun w hw => by simp [hw]) adversary

/-- Concrete `(n = 2, r = 1)` zero-loss second-preimage bound for `keyDigest H`. -/
example {H : List Bool → List Bool → List Bool}
    (hlen : ∀ key message, (H key message).length = key.length)
    (adversary : SecondPreimageFinder) :
    Game.succProbability
      (ProbComp.eval (secondPreimageGame (CollisionResistantToOneWay.keyDigest H) adversary 7)) ≤
      Game.succProbability
        (ProbComp.eval
          (collisionGame H (fun _ _ => true) (secondPreimageToCollisionFinder adversary 1) 2)) :=
  succProbability_secondPreimageGame_keyDigest_le hlen adversary 2 1 (by decide)

/-! ### Module exposure and eventually-quantified (`∀ᶠ`) witnesses -/

-- All 4 reduction definitions unfold transparently across `module` boundaries (plain `import`):
example (f : List Bool → List Bool) (adv : Inverter) (n : ℕ) (m : List Bool) :
    inverterToSecondPreimage f adv n m = adv n (f m) :=
  rfl

example (adv : SecondPreimageFinder) (r n : ℕ) (key : List Bool) :
    secondPreimageToCollisionFinder adv r n key = (do
      let message ← BitString.sampleList (2 * n + r)
      let candidate ← adv (3 * n + r) (key ++ message)
      return (message, candidate.drop (candidate.length / 3))) :=
  rfl

example (adv : Inverter) (n : ℕ) (y : List Bool) :
    ignoreHeadBitInverter adv n y = (List.tail <$> adv (n + 1) y) :=
  rfl

example (k n : ℕ) (d : List Bool) :
    plantEasyBranchInverter k n d = pure (List.replicate k false ++ d.tail) :=
  rfl

-- `plantEasyBranchInverter` behavior on `false :: _` and `[]` is fixed across `module` boundaries:
example :
    plantEasyBranchInverter 2 0 [false, true] = pure [false, false, true] ∧
      plantEasyBranchInverter 2 0 [] = pure [false, false] :=
  ⟨rfl, rfl⟩

-- `oneWayOn_of_outputLength` accepts `outLen` matching only for `n ≥ 1` (failing at `n = 0`):
example {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    OneWay (CollisionResistantToOneWay.keyDigest H) := by
  refine oneWayOn_true_iff.mp (hH.secondPreimageResistant_keyDigest.oneWayOn_of_outputLength
    (outLen := fun n => if n = 0 then 99 else 2 * (n / 3)) ?_ ?_)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn w hw
    simp [CollisionResistantToOneWay.keyDigest, hw, hH.length_eq, two_mul,
      Nat.min_eq_left (Nat.div_le_self n 3), Nat.ne_of_gt hn]
  · refine negligible_of_eventually_le negligible_two_thirds_div ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp [Nat.ne_of_gt hn]

-- `OneWayOn.ignoreHeadBit` and `not_oneWayOn_plantEasyBranch` accept `valid` failing at `n = 0`:
example {f H : List Bool → List Bool}
    (hf : OneWayOn f fun n w => decide (1 ≤ n ∧ w.length = n)) :
    OneWayOn (ignoreHeadBit f) (fun n w => decide (1 ≤ n ∧ w.length = n)) ∧
      ¬ OneWayOn (plantEasyBranch 2 H) (fun n w => decide (1 ≤ n ∧ w.length = n)) := by
  refine ⟨hf.ignoreHeadBit ?_, not_oneWayOn_plantEasyBranch 2 H ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn w hw
    simp only [decide_eq_true_eq, List.length_tail] at hw ⊢
    omega
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn x hx
    simp only [decide_eq_true_eq]
    exact ⟨hn, hx⟩

/-! ### Client checks for `SecondPreimageResistant.Concrete` (`0` new exported declarations) -/

-- Explicit finite-control recovery and polynomial schedule closure:
example {f : List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits)
    (hSPR : Game.SuccWithin (fun A n => ProbComp.eval (secondPreimageGameOn f valid A n))
      WithinSecondPreimageControl ε)
    (hneg : ∀ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    SecondPreimageResistantOn f valid :=
  secondPreimageResistantOn_of_controlWithin hf hSPR hneg

example {H : List Bool → List Bool → List Bool}
    (hlen : ∀ key message, (H key message).length = key.length)
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hCR : Game.SuccWithin (fun C n => ProbComp.eval (collisionGame H (fun _ _ => true) C n))
      (WithinCollisionControl encBits) ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin
        (fun A N => ProbComp.eval (secondPreimageGame (CollisionResistantToOneWay.keyDigest H) A N))
        WithinSecondPreimageControl
        fun N B => ε (N / 3)
          (twoStageControlProfile kGlue sGlue c d
            ⟨0, 0, Probability.ControlTime.gluePoly c d⟩ B) :=
  secondPreimage_keyDigest_controlWithin hlen hCR

example {f : List Bool → List Bool} {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ n, ∀ w : List Bool, w.length = n → (f w).length = outLen n)
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hSPR : Game.SuccWithin (fun B n => ProbComp.eval (secondPreimageGameOn f valid B n))
      WithinSecondPreimageControl ε)
    (hneg : ∀ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun n => ε n B)
    (hcomp : Negligible fun n => (2 : ℝ≥0) ^ outLen n / (2 : ℝ≥0) ^ n) :
    OneWayOn f valid := by
  obtain ⟨kGlue, sGlue, c, d, _, _, hOWF⟩ :=
    oneWayOn_controlWithin_of_secondPreimage hf hlen hSPR
  refine oneWayOn_of_controlWithin hf hOWF fun B hB => ?_
  have hprep := hneg (Probability.ControlTime.prepareControlProfile kGlue sGlue c d B)
    (Probability.ControlTime.polynomiallyBounded_prepareSteps hB)
  exact hprep.add hcomp

example {H : List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    (hvalid : ∀ n, ∀ w : List Bool, w.length = n → valid n w = true)
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hSPR : Game.SuccWithin (fun B n => ProbComp.eval (secondPreimageGameOn H valid B n))
      WithinSecondPreimageControl ε)
    (hneg : ∀ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    TargetCollisionResistantOn id (xorTargetHash H) validFixedLengthInput := by
  obtain ⟨kGlue, sGlue, c, d, _, _, hTCR⟩ :=
    targetCollision_xorTargetHash_controlWithin hvalid hSPR
  refine targetCollisionResistantOn_of_controlWithin hTCR fun B hB1 hB2 => ?_
  exact hneg (xorTargetControlProfile kGlue sGlue c d B.1 B.2)
    (polynomiallyBounded_xorTargetControlSteps hB1 hB2)

example {f : List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    (hvalid : ∀ n w, valid (n + 1) w = true → valid n w.tail = true)
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hOWF : Game.SuccWithin (fun A n => ProbComp.eval (inversionGameOn f valid A n))
      WithinInversionControl ε)
    (hneg : ∀ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (fun A n => ProbComp.eval (inversionGameOn (ignoreHeadBit f) valid A (n + 1)))
        WithinInversionControl fun n B => ε n (keepPrepPostControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hred⟩ := oneWayOn_ignoreHeadBit_controlWithin hvalid hOWF
  have _ := fun B (hB : PolynomiallyBounded B.profile) =>
    hneg (keepPrepPostControlProfile kGlue sGlue c d B) (polynomiallyBounded_keepPrepPostSteps hB)
  exact ⟨kGlue, sGlue, c, d, hc, hd, hred⟩

-- Non-vacuity of `WithinSecondPreimageControl`, `WithinInversionControl`, and
-- `WithinTargetCollisionControl` via concrete uniform PPT finders:
example :
    (∃ B : Probability.ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinSecondPreimageControl n B flipHeadBitFinder) ∧
    (∃ B : Probability.ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinInversionControl n B (plantEasyBranchInverter 2)) ∧
    (∃ B : Probability.ControlTime.ControlProfile × Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.1.profile ∧ PolynomiallyBounded B.2.profile ∧
      ∀ n, WithinTargetCollisionControl n B xorTargetPaddingFinder) := by
  obtain ⟨B1, hb1, hw1⟩ := Probability.ControlTime.exists_withinControlProfile_of_isPPTOn
    isPPT_flipHeadBitFinder
  obtain ⟨B2, hb2, hw2⟩ := Probability.ControlTime.exists_withinControlProfile_of_isPPTOn
    (isPPT_plantEasyBranchInverter 2)
  obtain ⟨B3, hb3, hw3⟩ := Probability.ControlTime.exists_withinControlProfile_of_isPPTOn
    isPPT_xorTargetPaddingFinder.choose
  obtain ⟨B4, hb4, hw4⟩ := Probability.ControlTime.exists_withinControlProfile_of_isPPTOn
    isPPT_xorTargetPaddingFinder.find
  exact ⟨⟨B1, hb1, hw1⟩, ⟨B2, hb2, hw2⟩, ⟨(B3, B4), hb3, hb4, fun n => ⟨hw3 n, hw4 n⟩⟩⟩

-- Concrete baseline (`plantEasyBranch`) and injective non-compression sharpness (`id`):
example {Resource : Type*} (k : ℕ) (H : List Bool → List Bool)
    {valid : ℕ → List Bool → Bool} {Within : ℕ → Resource → SecondPreimageFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hSPR : Game.SuccWithin (fun A n => ProbComp.eval (secondPreimageGameOn H valid A n))
      Within ε) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (secondPreimageGameOn (plantEasyBranch k H) valid A n))
      Within ε :=
  succWithin_secondPreimageGameOn_plantEasyBranch k hSPR

example {Resource : Type*} (Within : ℕ → Resource → SecondPreimageFinder → Prop)
    {InvWithin : ℕ → Resource → Inverter → Prop} {ε : ℕ → Resource → ℝ≥0}
    {r : Resource} (hadmit : InvWithin 1 r (fun _ y => pure y)) (hlt1 : ε 1 r < 1) :
    Game.SuccWithin
        (fun A n => ProbComp.eval (secondPreimageGameOn id (fun m w => decide (w.length = m)) A n))
        Within (fun _ _ => 0) ∧
      ¬ Game.SuccWithin
        (fun A n => ProbComp.eval (inversionGameOn id (fun m w => decide (w.length = m)) A n))
        InvWithin ε :=
  ⟨succWithin_secondPreimageGameOn_of_injective Within fun _ _ _ _ _ h => h,
    not_succWithin_inversionGameOn_id (fun _ hw => decide_eq_true hw) hadmit hlt1⟩

-- Concrete `< 1` and `< 2⁻ᵏ` refutations (`flipHeadBitFinder`, `keyDigest`, `plantEasyBranch`,
-- Exercise 8.23(a) exhaustive search, and `xorTargetHash` domain/validity sharpness):
example : IsPPT encBits flipHeadBitFinder ∧
    xorTargetPaddingFinder.IsPPT ∧
    xorTargetSameLengthFinder.IsPPT :=
  ⟨isPPT_flipHeadBitFinder, isPPT_xorTargetPaddingFinder, isPPT_xorTargetSameLengthFinder⟩

example (f H : List Bool → List Bool) {Resource : Type*}
    (Within : ℕ → Resource → SecondPreimageFinder → Prop)
    (InvWithin : ℕ → Resource → Inverter → Prop)
    (ε : ℕ → Resource → ℝ≥0) {r : Resource}
    (hadmitF : Within 2 r flipHeadBitFinder)
    (hadmitP : InvWithin 2 r (plantEasyBranchInverter 2))
    (hlt1 : ε 2 r < 1) (hlt4 : ε 2 r < 1 / 4) :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval (secondPreimageGameOn (ignoreHeadBit f) (fun _ _ => true) A m))
        Within ε ∧
      ¬ Game.SuccWithin
        (fun A m => ProbComp.eval (inversionGameOn (plantEasyBranch 2 H) (fun _ _ => true) A m))
        InvWithin ε :=
  ⟨not_succWithin_secondPreimageGameOn_ignoreHeadBit f (fun _ _ => rfl) hadmitF hlt1,
    not_succWithin_inversionGameOn_plantEasyBranch 2 H (le_refl 2) (fun _ _ => rfl) hadmitP
      (by
        have hpow : ((1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) = 1 / 4 := by
          apply NNReal.coe_injective
          norm_num
        rwa [hpow])⟩

example {Resource : Type*} (Within : ℕ → Resource → SecondPreimageFinder → Prop)
    (ε : ℕ → Resource → ℝ≥0) {r : Resource}
    (hadmit : Within 2 r flipHeadBitFinder) (hlt1 : ε 2 r < 1) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval
        (secondPreimageGame (CollisionResistantToOneWay.keyDigest (fun _ _ => [])) A m))
      Within ε :=
  not_succWithin_secondPreimageGame_keyDigest_lt_three (fun _ => rfl) (by decide) r hadmit hlt1

example {Resource : Type*} (Within : ℕ → Resource → SecondPreimageFinder → Prop)
    (ε : ℕ → Resource → ℝ≥0) {r : Resource}
    (cand : ℕ → List (List Bool))
    (hcov : ∀ w : List Bool, w.length = 2 → w ∈ cand 2)
    (hadmit : Within 2 r (bruteForceSecondPreimageFinder (List.take 1) (fun _ _ => true) cand))
    (hlt : ε 2 r < 1 / 2) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (secondPreimageGameOn (List.take 1) (fun _ _ => true) A m))
      Within ε := by
  refine not_succWithin_secondPreimageGameOn_bruteForce_of_lt (List.take 1) cand (n := 2) (d := 1)
    (fun w hw => by simp [hw]) (fun _ _ => rfl) hcov hadmit ?_
  have hsub : (1 : ℝ≥0) - (2 : ℝ≥0) ^ 1 / (2 : ℝ≥0) ^ 2 = 1 / 2 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  rwa [hsub]

example {Resource : Type*} (H : List Bool → List Bool)
    (Within : ℕ → Resource → TargetCollisionFinder → Prop)
    (ε : ℕ → Resource → ℝ≥0) {r : Resource}
    (hadmitU : Within 1 r xorTargetPaddingFinder)
    (hadmitC : Within 1 r xorTargetSameLengthFinder)
    (hlt1 : ε 1 r < 1) :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval (targetCollisionGame id (xorTargetHash H) (fun _ _ => true) A m))
        Within ε ∧
      ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          (targetCollisionGame id (xorTargetHash (fun _ => [])) validFixedLengthInput A m))
        Within ε :=
  ⟨not_succWithin_targetCollisionGame_xorTargetHash_unrestricted H hadmitU hlt1,
    not_succWithin_targetCollisionGame_xorTargetHash_constNil (le_refl 1) hadmitC hlt1⟩

end CslibFrontierTests.Crypto.SecondPreimageResistantRelations
