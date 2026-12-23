/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.Encodings
public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Probability.IID
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.StatisticalDistance.Product

/-!
# Approximate exponent sampling bounds for one and several draws

`Cslib.Crypto.PrimeOrderGroupFamily.sampleExp` samples an exponent modulo `F.order d` within
statistical distance `1 / 2 ^ n` of exact uniform on `ZMod (F.order d)`. By `CloseTo.piFin`,
replacing `m` independent `sampleExp n d` draws by as many independent exact uniform draws
changes `Game.advantage` by at most `m / 2 ^ n`. The two- and three-draw forms state this for
nested binds, the shape their clients use.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.familySampleExp`: fair-coin approximate exponent sampler in
  `ZMod (F.order d)` obtained by casting `sampleExp n d`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_uniform_sampleExp`,
  `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_map_uniform_sampleExp`: `sampleExp n d` modulo `q` is
  within statistical distance `1 / 2 ^ n` of uniform on `ZMod q`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_familySampleExp`,
  `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_uniform_familySampleExp`: uniform strict-PPT
  realization and `1 / 2 ^ n` statistical closeness for `familySampleExp`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le`: replacing two independent
  `sampleExp n d` draws by two independent uniform draws on `ZMod (F.order d)` changes
  `Game.advantage` by at most `2 / 2 ^ n`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_sampleExp_triple_le`: the same for three
  draws, with loss at most `3 / 2 ^ n`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_iid_sampleExp_le`: the same for `m` draws,
  as a tuple `PMF.iid`, with loss at most `m / 2 ^ n`.
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_replicate_sampleExp`: sampling `t` exponents via
  `F.sampleExp (n + t) d` is within statistical distance `1 / 2 ^ n` of uniform canonical residues.
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_replicateFin_sampleExp`: sampling `r` exponents via
  `OracleComp.replicateFin r (F.sampleExp n d)` and casting modulo `F.order d` is within
  statistical distance `r / 2 ^ n` of uniform on `Fin r → ZMod (F.order d)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_sampleExp_of_eq_of_ne`: two `ZMod q`-indexed
  game families agreeing off a single bad point have advantage at most `q⁻¹ + 1 / 2 ^ n` under
  `sampleExp`.
* `Cslib.Crypto.PrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp`,
  `Cslib.Crypto.PrimeOrderGroupFamily.mem_support_sampleExp_of_lt`: the support of
  `sampleExp n d` is exactly the canonical residues `< F.order d`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

open Classical in
/-- An exponent sampled by `sampleExp n d` is within statistical distance `1 / 2 ^ n` of uniform on
`ZMod q`. -/
theorem closeTo_uniform_sampleExp (n : ℕ) (d : F.Desc) :
    CloseTo (PMF.uniformOfFintype (ZMod (F.order d)))
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
      (1 / 2 ^ n : ℝ≥0) := by
  refine Game.closeTo_of_advantage_decide_le fun E => ?_
  rw [Game.advantage_comm, PMF.map_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact F.advantage_bind_sampleExp_le n d fun a => PMF.pure (decide (a ∈ E))

open Classical in
/-- Post-processing the modular cast of `sampleExp n d` by `f` is within `ℝ≥0∞`-distance
`1 / 2 ^ n` of `f` applied to a uniform scalar in `ZMod q`. -/
theorem closeTo_map_uniform_sampleExp {α : Type} (n : ℕ) (d : F.Desc)
    (f : ZMod (F.order d) → α) :
    CloseTo ((PMF.uniformOfFintype (ZMod (F.order d))).map f)
      (ProbComp.eval (f <$> ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d)))
      (1 / 2 ^ n : ℝ≥0∞) := by
  simpa only [ProbComp.eval_map, ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one,
    ENNReal.coe_pow, ENNReal.coe_ofNat] using (F.closeTo_uniform_sampleExp n d).map f

/-- Replacing two independent `sampleExp n d` draws by two independent exact uniform draws on
`ZMod (F.order d)` changes `Game.advantage` by at most `2 / 2 ^ n`. -/
theorem advantage_bind_sampleExp_pair_le (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleExp n d)).bind fun b =>
          k (a : ZMod (F.order d)) (b : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β => k α β) ≤
      2 / 2 ^ n := by
  refine (Game.advantage_triangle _
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (ProbComp.eval (F.sampleExp n d)).bind fun b =>
        k α (b : ZMod (F.order d))) _).trans ?_
  have h1 := F.advantage_bind_sampleExp_le n d (fun α =>
    (ProbComp.eval (F.sampleExp n d)).bind fun b => k α (b : ZMod (F.order d)))
  have h2 := Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _
    (fun α => F.advantage_bind_sampleExp_le n d (k α))
  calc _ ≤ (1 : ℝ≥0) / 2 ^ n + 1 / 2 ^ n := add_le_add h1 h2
    _ = 2 / 2 ^ n := by rw [← add_div, one_add_one_eq_two]

/-- Replacing three independent `sampleExp n d` draws by three independent exact uniform draws on
`ZMod (F.order d)` changes `Game.advantage` by at most `3 / 2 ^ n`. -/
theorem advantage_bind_sampleExp_triple_le (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → ZMod (F.order d) → ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleExp n d)).bind fun b =>
          (ProbComp.eval (F.sampleExp n d)).bind fun c =>
            k (a : ZMod (F.order d)) (b : ZMod (F.order d)) (c : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ => k α β γ) ≤
      3 / 2 ^ n := by
  refine (Game.advantage_triangle _
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (ProbComp.eval (F.sampleExp n d)).bind fun b =>
        (ProbComp.eval (F.sampleExp n d)).bind fun c =>
          k α (b : ZMod (F.order d)) (c : ZMod (F.order d))) _).trans ?_
  have h1 := F.advantage_bind_sampleExp_le n d (fun α =>
    (ProbComp.eval (F.sampleExp n d)).bind fun b =>
      (ProbComp.eval (F.sampleExp n d)).bind fun c =>
        k α (b : ZMod (F.order d)) (c : ZMod (F.order d)))
  have h2 := Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _
    (fun α => F.advantage_bind_sampleExp_pair_le n d (k α))
  calc _ ≤ (1 : ℝ≥0) / 2 ^ n + 2 / 2 ^ n := add_le_add h1 h2
    _ = 3 / 2 ^ n := by rw [← add_div]; norm_num

/-- Replacing `m` independent `sampleExp n d` draws by `m` independent exact uniform draws on
`ZMod (F.order d)` changes `Game.advantage` by at most `m / 2 ^ n`. -/
theorem advantage_bind_iid_sampleExp_le (n : ℕ) (d : F.Desc) (m : ℕ)
    (k : (Fin m → ZMod (F.order d)) → Game) :
    Game.advantage
      ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun a =>
        k fun i => (a i : ZMod (F.order d)))
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind k) ≤
      m / 2 ^ n := by
  have hone : CloseTo ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
      (PMF.uniformOfFintype (ZMod (F.order d))) (1 / 2 ^ n : ℝ≥0) :=
    Game.closeTo_iff_forall_advantage_bind_le.2 fun test => by
      rw [PMF.bind_map]
      exact F.advantage_bind_sampleExp_le n d test
  have h := Game.coe_advantage_bind_le_of_closeTo (CloseTo.piFin (k := m) fun _ => hone) k
  rw [PMF.piFin_const, PMF.piFin_const, PMF.iid_map, PMF.bind_map, ← ENNReal.coe_natCast,
    ← ENNReal.coe_mul, mul_one_div] at h
  exact ENNReal.coe_le_coe.1 h

/-- Sampling `t` independent exponents via `F.sampleExp (n + t) d` is within statistical distance
`1 / 2 ^ n` of the canonical representatives of a uniform vector in `Fin t → ZMod (F.order d)`. -/
theorem closeTo_replicate_sampleExp (n t : ℕ) (d : F.Desc) :
    CloseTo
      (ProbComp.eval (OracleComp.replicate t (F.sampleExp (n + t) d)))
      ((PMF.uniformOfFintype (Fin t → ZMod (F.order d))).map fun σ =>
        List.ofFn fun j => (σ j).val)
      (1 / 2 ^ n : ℝ≥0) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simpa only [sampleExp, Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len,
    ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat] using (ProbComp.closeTo_replicate_sampleModNat_add_size t n (F.order d)).symm

/-- Sampling `r` independent exponents via `F.sampleExp n d` and casting to `ZMod (F.order d)`
is within statistical distance `r / 2 ^ n` of uniform on `Fin r → ZMod (F.order d)`. -/
theorem closeTo_replicateFin_sampleExp (n : ℕ) (d : F.Desc) (r : ℕ) :
    CloseTo (PMF.uniformOfFintype (Fin r → ZMod (F.order d)))
      ((ProbComp.eval (OracleComp.replicateFin r (F.sampleExp n d))).map
        fun v i => (v i : ZMod (F.order d)))
      (((r : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hprime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hunif : Probability.PMF.piFin (fun _ : Fin r => PMF.uniformOfFintype (ZMod (F.order d))) =
      PMF.uniformOfFintype (Fin r → ZMod (F.order d)) := by
    simpa only [ProbComp.eval_uniform] using
      (ProbComp.eval_pi_eq_piFin
        (fun _ : Fin r => ProbComp.uniform (ZMod (F.order d)))).symm.trans
        ProbComp.eval_pi_uniform
  have hmap : ((ProbComp.eval (OracleComp.replicateFin r (F.sampleExp n d))).map
      fun v i => (v i : ZMod (F.order d))) =
      Probability.PMF.piFin fun _ : Fin r =>
        (ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)) := by
    rw [OracleComp.replicateFin_eq_pi,
      ← ProbComp.eval_pi_map (fun _ : Fin r => F.sampleExp n d)
        (fun _ (u : ℕ) => (u : ZMod (F.order d))),
      ProbComp.eval_pi_eq_piFin]
    simp only [ProbComp.eval_map]
  rw [← hunif, hmap]
  have hpi := CloseTo.piFin (fun _ : Fin r => F.closeTo_uniform_sampleExp n d)
  refine hpi.mono (le_of_eq ?_)
  rw [← ENNReal.coe_natCast r, ← ENNReal.coe_mul, mul_one_div]

/-- Two `ZMod (F.order d)`-indexed game families that agree outside a single point `x₀` have
`Game.advantage` at most `(F.order d)⁻¹ + 1 / 2 ^ n` under `F.sampleExp n d`. -/
theorem advantage_bind_sampleExp_of_eq_of_ne (n : ℕ) (d : F.Desc) (x₀ : ZMod (F.order d))
    (g₁ g₂ : ZMod (F.order d) → Game) (heq : ∀ x ≠ x₀, g₁ x = g₂ x) :
    Game.advantage
      ((ProbComp.eval (F.sampleExp n d)).bind fun t => g₁ (t : ZMod (F.order d)))
      ((ProbComp.eval (F.sampleExp n d)).bind fun t => g₂ (t : ZMod (F.order d))) ≤
      (F.order d : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ n := by
  have hadv_le : Game.advantage
      ((ProbComp.eval (F.sampleExp n d)).bind fun t => g₁ (t : ZMod (F.order d)))
      ((ProbComp.eval (F.sampleExp n d)).bind fun t => g₂ (t : ZMod (F.order d))) ≤
      Game.succProbability ((ProbComp.eval (F.sampleExp n d)).bind fun t =>
        PMF.pure (decide ((t : ZMod (F.order d)) = x₀))) := by
    refine Game.advantage_bind_le_succProbability_bind _ _ _ _ fun t => ?_
    by_cases ht : (t : ZMod (F.order d)) = x₀
    · simp only [ht, decide_true, PMF.pure_apply, ↓reduceIte]
      exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
    · rw [heq (t : ZMod (F.order d)) ht]; exact ⟨le_self_add, le_self_add⟩
  refine hadv_le.trans ?_
  have h1_le := F.advantage_bind_sampleExp_le n d
    (fun t : ZMod (F.order d) => PMF.pure (decide (t = x₀)))
  have hunif : Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun t =>
      PMF.pure (decide (t = x₀))) = (F.order d : ℝ≥0)⁻¹ := by
    simp only [Game.succProbability, @eq_comm _ _ x₀,
      PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_natCast]
  have hcoe := NNReal.coe_le_coe.mpr h1_le
  rw [Game.coe_advantage, hunif] at hcoe
  rw [← NNReal.coe_le_coe, NNReal.coe_add]
  exact sub_le_iff_le_add'.mp (abs_le.mp hcoe).2

/-- Every exponent in the support of `F.sampleExp n d` is strictly less than `F.order d`. -/
theorem lt_order_of_mem_support_sampleExp {n : ℕ} {d : F.Desc} {a : ℕ}
    (ha : a ∈ (ProbComp.eval (F.sampleExp n d)).support) :
    a < F.order d :=
  ProbComp.lt_of_mem_support_sampleModNat (F.prime_order d).pos ha

/-- Every canonical exponent `r < F.order d` lies in the support of `F.sampleExp n d`, because
`F.order d < 2 ^ |encNat (F.order d)| ≤ 2 ^ (n + |encNat (F.order d)|)` and `r % F.order d = r`. -/
theorem mem_support_sampleExp_of_lt (n : ℕ) (d : F.Desc) {r : ℕ} (hr : r < F.order d) :
    r ∈ (ProbComp.eval (F.sampleExp n d)).support := by
  have hord : F.order d < 2 ^ (Turing.MultiTapeTM.encNat (F.order d)).length := by
    simpa only [Turing.MultiTapeTM.encNat_apply, ← Nat.size_eq_bits_len] using
      Nat.lt_size_self (F.order d)
  simp only [sampleExp, ProbComp.sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff]
  exact ⟨r, (ProbComp.mem_support_sampleBinaryNat_iff _ r).mpr
    ((hr.trans hord).trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))),
    Nat.mod_eq_of_lt hr⟩

/-- Uniform fair-coin approximate exponent sampler in `ZMod (F.order d)` obtained by casting
`F.sampleExp n d` modulo `F.order d`. -/
@[expose] noncomputable def familySampleExp (n : ℕ) (d : F.Desc) :
    ProbComp (ZMod (F.order d)) :=
  (Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d

/-- `familySampleExp` is uniform strict PPT whenever `n` (in unary) and `d` are computable in
polynomial time. -/
theorem isPPTOn_familySampleExp {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn Turing.MultiTapeTM.encUnary)
    (hd : Turing.MultiTapeTM.ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn Turing.MultiTapeTM.encBits
      (fun a => F.encScalar (d a) <$> F.familySampleExp (n a) (d a)) := by
  have hraw : IsPPTOn encIn Turing.MultiTapeTM.encBits
      (fun a => Turing.MultiTapeTM.encNat <$> F.sampleExp (n a) (d a)) :=
    isPPTOn_iff_encoded.mp (F.isPPTOn_sampleExp hn hd)
  refine hraw.congr fun a => ?_
  simp only [familySampleExp, ProbComp.eval_map, PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun x hx => ?_
  have hlt : x < F.order (d a) := F.lt_order_of_mem_support_sampleExp hx
  change Turing.MultiTapeTM.encNat x =
    Turing.MultiTapeTM.encNat (x : ZMod (F.order (d a))).val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- `F.familySampleExp n d` lies within statistical distance `1 / 2 ^ n` of exact uniform on
`ZMod (F.order d)`. -/
theorem closeTo_uniform_familySampleExp (n : ℕ) (d : F.Desc) :
    CloseTo (PMF.uniformOfFintype (ZMod (F.order d)))
      (ProbComp.eval (F.familySampleExp n d)) (1 / 2 ^ n : ℝ≥0) := by
  simpa only [familySampleExp, ProbComp.eval_map] using F.closeTo_uniform_sampleExp n d

end Cslib.Crypto.PrimeOrderGroupFamily
