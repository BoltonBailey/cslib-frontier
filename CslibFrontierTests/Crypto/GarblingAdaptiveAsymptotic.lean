/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Primitives.Garbling.AdaptiveAsymptotic
public import CslibFrontierTests.Crypto.GarblingFoundationsAsymptotic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Tests for uniform strict-PPT adaptive `Prv1` garbling reductions

Exercises `CslibFrontier.Crypto.Primitives.Garbling.AdaptiveAsymptotic`:
* Positive witness: reusing `constFalseScheme` from
  `CslibFrontierTests.Crypto.GarblingFoundationsAsymptotic`, the uniform strict-PPT stateful
  simulator `constAdaptiveSim` witnesses `Scheme.Prv1SecureUniversal`
  (`constFalseScheme_prv1SecureUniversal`, and hence `Scheme.Prv1Secure`), matching the selective
  conclusion `constFalseScheme_prvSimSecureUniversal`.
* Non-vacuity refutations: reusing `leakyPrvScheme` and `not_prvSimSecure_leakyPrvScheme` from
  `CslibFrontierTests.Crypto.GarblingFoundationsAsymptotic`, `leakyPrvScheme` fails both
  `Scheme.Prv1Secure` (`not_prv1Secure_leakyPrvScheme`) and `Scheme.Prv1SecureUniversal`
  (`not_prv1SecureUniversal_leakyPrvScheme`).
* Selective-vs-adaptive separation witness (`adaptiveSepScheme`): a valid, well-typed garbling
  scheme that releases a `k`-bit random pad `r` as `F` and sets `En(r, x) = [x == r]`. It is
  selectively `Scheme.PrvSimSecureUniversal` (against all adversaries with advantage `≤ 2⁻ᵏ`) yet
  fails adaptive `Scheme.Prv1Secure` (an adaptive adversary sees `r` first, flips a uniform bit
  `c`, and queries `c :: r.drop 1`, distinguishing the real world with advantage `≥ 1 / 2`).
-/

public section

namespace CslibFrontierTests.Crypto.GarblingAdaptiveAsymptotic

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.GarblingFoundationsAsymptotic
open scoped NNReal

/-! ## Positive instance: `constFalseScheme` -/

/-- Constant-output stateful `Prv1Simulator` returning empty garblings `(⟨[], []⟩, ())` and `[]`. -/
def constAdaptiveSim : ℕ → Prv1Simulator ℕ Unit := fun _ =>
  { garble := fun _ => pure (⟨[], []⟩, ())
    input := fun _ _ => pure [] }

/-- Uniform strict-PPT witness for `constAdaptiveSim`. -/
theorem isPPT_constAdaptiveSim : Prv1Simulator.IsPPT encUnary encUnit constAdaptiveSim where
  garble := by ppt [constAdaptiveSim]
  input := by ppt [constAdaptiveSim]

/-- For every adaptive adversary `A`, `constFalseScheme` and `constAdaptiveSim` have identical
real and simulated `Prv1` distributions, hence advantage `0`. -/
theorem constAdaptive_advantage_zero {σ τ : Type} (k : ℕ) (A : Prv1Adversary ℕ σ τ) :
    Experiment.advantage
      (prv1Experiment constFalseScheme (SideInfo.circ constFalseScheme) k
        (constAdaptiveSim k) A false)
      (prv1Experiment constFalseScheme (SideInfo.circ constFalseScheme) k
        (constAdaptiveSim k) A true) = 0 := by
  have hexp :
      ProbComp.eval (prv1Experiment constFalseScheme (SideInfo.circ constFalseScheme) k
        (constAdaptiveSim k) A false) =
      ProbComp.eval (prv1Experiment constFalseScheme (SideInfo.circ constFalseScheme) k
        (constAdaptiveSim k) A true) := by
    simp [prv1Experiment, constAdaptiveSim, Scheme.garble, Scheme.coins,
      constFalseScheme]
  rw [Experiment.advantage, hexp, Game.advantage_self]

/-- Positive witness: `constFalseScheme` satisfies `Scheme.Prv1SecureUniversal`. -/
theorem constFalseScheme_prv1SecureUniversal :
    constFalseScheme.Prv1SecureUniversal (SideInfo.circ constFalseScheme)
      encUnary encUnary :=
  ⟨Unit, encUnit, constAdaptiveSim, isPPT_constAdaptiveSim, fun _ _ _ _ A _ =>
    negligible_of_le negligible_zero fun k => (constAdaptive_advantage_zero k (A k)).le⟩

/-! ## Non-vacuity refutations via `leakyPrvScheme` -/

/-- Non-vacuity: `leakyPrvScheme` fails `Scheme.Prv1Secure`, via `not_prvSimSecure_leakyPrvScheme`
and `Scheme.Prv1Secure.prvSimSecure`. -/
theorem not_prv1Secure_leakyPrvScheme :
    ¬ leakyPrvScheme.Prv1Secure (SideInfo.circ leakyPrvScheme) encUnary encUnary :=
  fun h => not_prvSimSecure_leakyPrvScheme h.prvSimSecure

/-- Non-vacuity: `leakyPrvScheme` fails `Scheme.Prv1SecureUniversal`, via
`not_prv1Secure_leakyPrvScheme` and `Scheme.Prv1SecureUniversal.prv1Secure`. -/
theorem not_prv1SecureUniversal_leakyPrvScheme :
    ¬ leakyPrvScheme.Prv1SecureUniversal (SideInfo.circ leakyPrvScheme) encUnary encUnary :=
  fun h => not_prv1Secure_leakyPrvScheme h.prv1Secure

/-! ## Selective-vs-adaptive separation witness (`PrvSimSecureUniversal ∧ ¬ Prv1Secure`) -/

/-- A valid, well-typed garbling scheme separating selective and adaptive privacy:
* `ev n x = [false]` computes the constant one-bit zero function on `n`-bit inputs;
* `Gb(1^k, n)` samples a `k`-bit random pad `r ← {0,1}ᵏ` and sets `F = r`, `e = r`, `d = [false]`;
* `En(r, x) = [x == r]` leaks a bit recording whether `x = r`.

Selectively (`PrvSim`), `x` is fixed before `r` is sampled, so `Pr[x = r] ≤ 2⁻ᵏ`. Adaptively
(`Prv1`), the adversary observes `F = r` first and can query `c :: r.drop 1` for a random bit `c`.
-/
def adaptiveSepScheme : Scheme ℕ where
  inLen := id
  outLen _ := 1
  size := id
  ev _ _ := [false]
  coinLen k _ _ _ := k
  gb _ _ r := ⟨r, r, [false]⟩
  encode e x := [x == e]
  evalGarbled _ _ := [false]
  decode d y := if y.length = d.length then some y else none

private theorem eq_of_mem_support_adaptiveSepScheme {k n : ℕ} {g : Scheme.Garbled}
    (hg : g ∈ (ProbComp.eval (adaptiveSepScheme.garble k n)).support) :
    ∃ r : List Bool, r.length = k ∧ g = ⟨r, r, [false]⟩ := by
  obtain ⟨r, hr, rfl⟩ := adaptiveSepScheme.mem_support_eval_garble_iff.mp hg
  exact ⟨r, hr, rfl⟩

/-- Validity witness for `adaptiveSepScheme`. -/
theorem adaptiveSepScheme_isValid : adaptiveSepScheme.IsValid where
  length k _ f₁ f₂ _ g₁ hg₁ g₂ hg₂ := by
    obtain ⟨r₁, hr₁, rfl⟩ := eq_of_mem_support_adaptiveSepScheme hg₁
    obtain ⟨r₂, hr₂, rfl⟩ := eq_of_mem_support_adaptiveSepScheme hg₂
    exact ⟨by simp [hr₁, hr₂], by simp [hr₁, hr₂], rfl⟩
  nonDegenerate _ _ _ _ _ _ _ := ⟨rfl, rfl⟩
  correct _ _ _ _ _ g hg := by
    obtain ⟨r, -, rfl⟩ := eq_of_mem_support_adaptiveSepScheme hg
    rfl

/-- Well-typedness witness for `adaptiveSepScheme`. -/
theorem adaptiveSepScheme_wellTyped : adaptiveSepScheme.WellTyped :=
  ⟨fun _ _ _ => rfl, fun _ _ _ g hg Y y hy => by
    obtain ⟨r, -, rfl⟩ := eq_of_mem_support_adaptiveSepScheme hg
    change (if Y.length = 1 then some Y else none) = some y at hy
    split_ifs at hy with hlen
    cases hy; exact hlen⟩

/-- Universal selective simulator for `adaptiveSepScheme`: samples `r ← {0,1}ᵏ` and returns
`(r, [false], [false])`. -/
noncomputable def adaptiveSepSelectiveSim : ℕ → PrvSimulator ℕ := fun k _ _ => do
  let r ← BitString.sampleList k
  return ⟨r, [false], [false]⟩

/-- Uniform strict-PPT witness for `adaptiveSepSelectiveSim`. -/
theorem isPPT_adaptiveSepSelectiveSim :
    IsPPTOn (encProd encUnary (encProd encBits encUnary)) encPrvView
      fun (k, y, φ) => adaptiveSepSelectiveSim k y φ := by
  ppt [adaptiveSepSelectiveSim]

open scoped ENNReal in
private theorem tsum_uniformList_mul_le (k : ℕ) (x : List Bool)
    (f g : List Bool → ℝ≥0∞) (hf : ∀ r, f r ≤ 1)
    (hneq : ∀ r, r ≠ x → f r ≤ g r) :
    (∑' r : List Bool, BitString.uniformList k r * f r) ≤
      (∑' r : List Bool, BitString.uniformList k r * g r) + (1 : ℝ≥0∞) / 2 ^ k := by
  calc
    (∑' r : List Bool, BitString.uniformList k r * f r)
      ≤ ∑' r : List Bool,
          (BitString.uniformList k r * g r + if r = x then (1 : ℝ≥0∞) / 2 ^ k else 0) := by
        refine tsum_le_tsum fun r => ?_
        by_cases hr : r = x
        · subst hr
          have h1 : BitString.uniformList k r * f r ≤ BitString.uniformList k r := by
            simpa [mul_one] using mul_le_mul_right (hf r) (BitString.uniformList k r)
          exact (h1.trans (BitString.uniformList_apply_le k r)).trans (by simp)
        · simp only [hr, ↓reduceIte, add_zero]
          gcongr
          exact hneq r hr
    _ = (∑' r : List Bool, BitString.uniformList k r * g r) + (1 : ℝ≥0∞) / 2 ^ k := by
        rw [tsum_add, tsum_ite_eq]

private theorem prvSimAdvantage_adaptiveSepScheme_le (k : ℕ) {σ : Type} (B : PrvSimAdversary ℕ σ) :
    Experiment.advantage
      (prvSimExperiment adaptiveSepScheme (SideInfo.circ adaptiveSepScheme) k
        (adaptiveSepSelectiveSim k) B false)
      (prvSimExperiment adaptiveSepScheme (SideInfo.circ adaptiveSepScheme) k
        (adaptiveSepSelectiveSim k) B true) ≤ ((2 : ℝ≥0) ^ k)⁻¹ := by
  rw [← NNReal.coe_le_coe]
  simp only [Experiment.advantage, prvSimExperiment, ProbComp.eval_bind]
  refine Game.advantage_bind_le (ProbComp.eval (B.choose ())) _ _ fun ⟨q, st⟩ => ?_
  by_cases hlen : q.input.length = adaptiveSepScheme.inLen q.fn
  · simp only [hlen, ↓reduceIte, Bool.false_eq_true, adaptiveSepScheme, adaptiveSepSelectiveSim,
      Scheme.prvView, Scheme.garble, Scheme.coins, id_eq, ProbComp.eval_bind,
      BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    open scoped ENNReal in
    refine (Game.advantage_le_of_apply_le (B := (1 : ENNReal) / 2 ^ k)
      (ENNReal.div_ne_top ENNReal.one_ne_top (by positivity)) ?_ ?_).trans ?_
    · rw [PMF.bind_apply, PMF.bind_apply]
      exact tsum_uniformList_mul_le k q.input
        (fun r => ProbComp.eval (B.guess st (some ⟨r, [false], [false]⟩)) true)
        (fun r => ProbComp.eval (B.guess st (some ⟨r, [q.input == r], [false]⟩)) true)
        (fun _ => PMF.coe_le_one _ _)
        fun r hr => by simp [beq_false_of_ne (Ne.symm hr)]
    · rw [PMF.bind_apply, PMF.bind_apply]
      exact tsum_uniformList_mul_le k q.input
        (fun r => ProbComp.eval (B.guess st (some ⟨r, [q.input == r], [false]⟩)) true)
        (fun r => ProbComp.eval (B.guess st (some ⟨r, [false], [false]⟩)) true)
        (fun _ => PMF.coe_le_one _ _)
        fun r hr => by simp [beq_false_of_ne (Ne.symm hr)]
    · simp
  · simp only [hlen, ↓reduceIte, Game.advantage_self, NNReal.coe_zero]
    positivity

/-- `adaptiveSepScheme` is selectively `Scheme.PrvSimSecureUniversal`. -/
theorem prvSimSecureUniversal_adaptiveSepScheme :
    adaptiveSepScheme.PrvSimSecureUniversal
      (SideInfo.circ adaptiveSepScheme) encUnary encUnary := by
  refine ⟨adaptiveSepSelectiveSim, isPPT_adaptiveSepSelectiveSim, fun σ encσ B _ => ?_⟩
  exact negligible_of_eventually_le negligible_inv_two_pow
    (Filter.Eventually.of_forall fun k => prvSimAdvantage_adaptiveSepScheme_le k (B k))

private def adaptiveSepChooseInputPost (k : ℕ) (garbled : GarbledFn) (bits : List Bool) :
    List Bool × Option Bool :=
  if decide (garbled.fn.length = k) then
    (bits ++ garbled.fn.tail, some (bits.headD false == garbled.fn.headD false))
  else
    ([], none)

/-- Adaptive three-stage adversary breaking `adaptiveSepScheme` in `Prv1`:
1. `chooseFn`: submits function `k`;
2. `chooseInput`: reads `garbled = (F, d)` (checking `F.length = k`), flips a fair bit `c ← Bool`,
   queries `bits ++ F.tail`, and saves `some (c == F.headD false)`;
3. `guess`: outputs `X? == some [expected]`. -/
noncomputable def adaptiveSepAdversary : ℕ → Prv1Adversary ℕ Unit (Option Bool) := fun k =>
  { chooseFn := pure (k, ())
    chooseInput := fun _ garbled => adaptiveSepChooseInputPost k garbled <$> BitString.sampleList 1
    guess := fun st X? => pure (st.elim false fun expected => decide (X? = some [expected])) }

/-- Uniform strict-PPT witness for `adaptiveSepAdversary`. -/
theorem isPPT_adaptiveSepAdversary :
    Prv1Adversary.IsPPT encUnary encUnit (encOption encBool) adaptiveSepAdversary where
  chooseFn := by ppt [adaptiveSepAdversary]
  chooseInput := by ppt [adaptiveSepAdversary, adaptiveSepChooseInputPost]
  guess := by ppt [adaptiveSepAdversary]

private theorem eval_sampleList_one :
    ProbComp.eval (BitString.sampleList 1) =
      (PMF.uniformOfFintype Bool).bind fun b => PMF.pure [b] := by
  rw [BitString.eval_sampleList, BitString.uniformList_succ, BitString.uniformList_zero]
  simp only [PMF.pure_map]

private theorem real_adaptiveSepAdversary {ρ : Type} (S : Prv1Simulator ℕ ρ) (k : ℕ) :
    ProbComp.eval (prv1Experiment adaptiveSepScheme (SideInfo.circ adaptiveSepScheme) (k + 1) S
      (adaptiveSepAdversary (k + 1)) true) = PMF.pure true := by
  simp only [prv1Experiment, adaptiveSepAdversary, adaptiveSepChooseInputPost, adaptiveSepScheme,
    Scheme.garble, Scheme.coins, id_eq, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map,
    BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map,
    Function.comp_def]
  trans (BitString.uniformList (k + 1)).bind fun _ => PMF.pure true
  · refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hrlen : r.length = k + 1 := BitString.mem_support_uniformList_iff.mp hr
    obtain ⟨b₀, bs, rfl⟩ := List.exists_cons_of_length_eq_add_one hrlen
    have hlen : (1 + bs.length = k + 1) := by
      simp only [List.length_cons] at hrlen; omega
    simp only [hrlen, decide_true, ↓reduceIte, List.tail_cons, List.length_append]
    rw [← BitString.eval_sampleList, eval_sampleList_one, PMF.bind_bind]
    simp only [PMF.pure_bind]
    trans (PMF.uniformOfFintype Bool).bind fun _ => PMF.pure true
    · refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
      simp only [List.length_cons, List.length_nil, zero_add, hlen, ↓reduceIte,
        List.headD_cons, List.cons_append, List.nil_append, Option.elim_some, Option.some.injEq,
        List.cons.injEq, and_true]
      cases b <;> cases b₀ <;> simp
    · exact PMF.bind_const _ _
  · exact PMF.bind_const _ _

private theorem sim_adaptiveSepAdversary_le {ρ : Type} (S : Prv1Simulator ℕ ρ) (k : ℕ) :
    (ProbComp.eval (prv1Experiment adaptiveSepScheme (SideInfo.circ adaptiveSepScheme) (k + 1) S
      (adaptiveSepAdversary (k + 1)) false) true).toReal ≤ 1 / 2 := by
  simp only [prv1Experiment, adaptiveSepAdversary, adaptiveSepChooseInputPost, adaptiveSepScheme,
    id_eq, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_map, Function.comp_def]
  open scoped ENNReal in
  refine (ENNReal.toReal_mono (b := (2 : ℝ≥0∞)⁻¹) (by norm_num) ?_).trans (by norm_num)
  rw [PMF.bind_apply]
  calc
    ∑' p : GarbledFn × ρ, ProbComp.eval (S.garble (k + 1)) p * _
      ≤ ∑' p : GarbledFn × ρ, ProbComp.eval (S.garble (k + 1)) p * (2 : ℝ≥0∞)⁻¹ := by
        refine tsum_le_tsum fun p => ?_
        gcongr
        by_cases hlen : p.fst.fn.length = k + 1
        · obtain ⟨b₀, bs, hbs⟩ := List.exists_cons_of_length_eq_add_one hlen
          have hbslen : bs.length = k := by rw [hbs, List.length_cons] at hlen; omega
          have hlen' : 1 + k = k + 1 := Nat.add_comm 1 k
          simp only [hbs, List.length_cons, hbslen, decide_true, ↓reduceIte, eval_sampleList_one,
            PMF.bind_bind, PMF.pure_bind, List.tail_cons, List.length_append, List.length_nil,
            zero_add, hlen', List.headD_cons, Option.elim_some, Option.some.injEq,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply, PMF.uniformOfFintype_apply,
            Fintype.card_bool, Nat.cast_ofNat, PMF.pure_apply, tsum_fintype, Fintype.sum_bool,
            Bool.true_beq, Bool.false_beq, mul_ite, mul_one, mul_zero]
          rw [← mul_add, ← tsum_add]
          have hterm (X : List Bool) :
              (if true = decide (X = [b₀]) then ProbComp.eval (S.input p.snd [false]) X else 0) +
                (if true = decide (X = [!b₀]) then
                  ProbComp.eval (S.input p.snd [false]) X else 0) ≤
                ProbComp.eval (S.input p.snd [false]) X := by
            by_cases hT : X = [b₀] <;> by_cases hF : X = [!b₀]
            · exfalso
              have heq := hT.symm.trans hF
              cases b₀ <;> simp at heq
            · simp [hT]
            · simp [hF]
            · simp [hT, hF]
          calc
            (2 : ℝ≥0∞)⁻¹ * ∑' X,
                ((if true = decide (X = [b₀]) then ProbComp.eval (S.input p.snd [false]) X else 0) +
                  (if true = decide (X = [!b₀]) then
                    ProbComp.eval (S.input p.snd [false]) X else 0))
              ≤ (2 : ℝ≥0∞)⁻¹ * ∑' X, ProbComp.eval (S.input p.snd [false]) X := by
                  gcongr
                  exact hterm _
            _ = (2 : ℝ≥0∞)⁻¹ := by rw [PMF.tsum_coe, mul_one]
        · simp [hlen]
    _ = (2 : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem half_le_prv1Advantage_adaptiveSepScheme {ρ : Type} (S : Prv1Simulator ℕ ρ)
    (k : ℕ) :
    (1 / 2 : ℝ≥0) ≤
      Experiment.advantage
        (prv1Experiment adaptiveSepScheme (SideInfo.circ adaptiveSepScheme) (k + 1) S
          (adaptiveSepAdversary (k + 1)) false)
        (prv1Experiment adaptiveSepScheme (SideInfo.circ adaptiveSepScheme) (k + 1) S
          (adaptiveSepAdversary (k + 1)) true) := by
  rw [← NNReal.coe_le_coe]
  simp only [Experiment.advantage, real_adaptiveSepAdversary]
  rw [Game.advantage_comm, Game.coe_advantage_pure_true_left]
  have hsim := sim_adaptiveSepAdversary_le S k
  push_cast
  linarith

/-- `adaptiveSepScheme` fails adaptive `Scheme.Prv1Secure`, completing the separation from
`prvSimSecureUniversal_adaptiveSepScheme`. -/
theorem not_prv1Secure_adaptiveSepScheme :
    ¬ adaptiveSepScheme.Prv1Secure (SideInfo.circ adaptiveSepScheme) encUnary encUnary := by
  intro h
  obtain ⟨ρ, encρ, S, -, hneg⟩ :=
    h Unit (Option Bool) encUnit (encOption encBool) adaptiveSepAdversary isPPT_adaptiveSepAdversary
  refine not_negligible_of_eventually_ge (c := 1 / 2) (by norm_num) ?_ hneg
  rw [Filter.eventually_atTop]
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  exact half_le_prv1Advantage_adaptiveSepScheme (S (m + 1)) m

end CslibFrontierTests.Crypto.GarblingAdaptiveAsymptotic
