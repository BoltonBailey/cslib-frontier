/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.Encodings
public import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Approximately uniform nonzero exponent sampling

Sampling an exponent uniformly from the nonzero residues `{1, ..., F.order d - 1}` via
`ProbComp.sampleModNat` (as an offset `sampleExp` modulo `q - 1`), within statistical distance
`1 / 2 ^ n` of uniform units `(ZMod (F.order d))ˣ`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.sampleNonzeroExp`: strict-PPT sampler for an almost uniform
  nonzero exponent in `{1, ..., F.order d - 1}`.
* `Cslib.Crypto.PrimeOrderGroupFamily.sampleNonzeroExpUnit`: `sampleNonzeroExp` lifted into the
  unit group `(ZMod (F.order d))ˣ`.
* `Cslib.Crypto.PrimeOrderGroupFamily.familySampleNonzeroExp`: fair-coin approximate nonzero
  exponent sampler in `ZMod (F.order d)` obtained by casting `sampleNonzeroExp n d`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp`: uniform strict-PPT certificate.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_familySampleNonzeroExp` and
  `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_familySampleNonzeroExp`: uniform strict-PPT
  realization and `1 / 2 ^ n` statistical closeness to uniform units for `familySampleNonzeroExp`.
* `Cslib.Crypto.PrimeOrderGroupFamily.mem_support_sampleNonzeroExp` and
  `Cslib.Crypto.PrimeOrderGroupFamily.natCast_ne_zero_of_mem_sampleNonzeroExp`: support bounds in
  `{1, ..., F.order d - 1}` and nonvanishing in `ZMod (F.order d)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_sampleNonzeroExp_units`: `1 / 2 ^ n` statistical
  closeness to uniform units `(ZMod (F.order d))ˣ`.
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_sampleNonzeroExpUnit`: `1 / 2 ^ n` statistical
  closeness of `sampleNonzeroExpUnit` to `PMF.uniformOfFintype (ZMod (F.order d))ˣ`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_sampleNonzeroExp_units_le`: replacing
  `sampleNonzeroExp` with a uniform draw from `(ZMod (F.order d))ˣ` changes `Game.advantage` by at
  most `1 / 2 ^ n`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_sampleNonzeroExp_le`: replacing
  `sampleNonzeroExp` with a uniform draw from `ZMod (F.order d)` changes `Game.advantage` by at
  most `(F.order d)⁻¹ + 1 / 2 ^ n`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped NNReal Cslib.Probability.PMF

variable (F : PrimeOrderGroupFamily)

/-- Strict-PPT sampler drawing an almost uniform nonzero exponent in `{1, ..., F.order d - 1}`. -/
@[expose] noncomputable def sampleNonzeroExp (n : ℕ) (d : F.Desc) : ProbComp ℕ :=
  (· + 1) <$> ProbComp.sampleModNat (n + (encNat (F.order d)).length) (F.order d - 1)

/-- `sampleNonzeroExp` is uniformly strict PPT whenever `n` and `d` are computable in polynomial
time. -/
@[program_certificate] theorem isPPTOn_sampleNonzeroExp {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn encNat (fun a => F.sampleNonzeroExp (n a) (d a)) := by
  have hord := F.computableInPolyTime_order.comp hd
  have hwidth := hn.unary_add' ((ComputableInPolyTime.encoding_length encNat).comp hord)
  have hmod := ComputableInPolyTime.binary_sub' hord
    (ComputableInPolyTime.const (encIn := encIn) (encOut := encNat) 1)
  have hadd : ComputableInPolyTime (fun r : ℕ => r + 1) encNat encNat :=
    ComputableInPolyTime.binary_add' (by fun_prop)
      (ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) 1)
  exact (isPPTOn_sampleModNat hwidth hmod).map hadd

/-- Every output of `sampleNonzeroExp` lies strictly in `{1, ..., F.order d - 1}`. -/
theorem mem_support_sampleNonzeroExp (n : ℕ) (d : F.Desc)
    {r : ℕ} (hr : r ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support) :
    1 ≤ r ∧ r < F.order d := by
  have hq : 2 ≤ F.order d := (F.prime_order d).two_le
  simp only [sampleNonzeroExp, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
  rcases hr with ⟨t, ht, rfl⟩
  simp only [ProbComp.sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff] at ht
  rcases ht with ⟨raw, _, rfl⟩
  have hlt : raw % (F.order d - 1) < F.order d - 1 := Nat.mod_lt raw (by omega)
  omega

/-- Every output of `sampleNonzeroExp` casts to a nonzero element of `ZMod (F.order d)`. -/
theorem natCast_ne_zero_of_mem_sampleNonzeroExp (n : ℕ) (d : F.Desc)
    {r : ℕ} (hr : r ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support) :
    (r : ZMod (F.order d)) ≠ 0 := by
  obtain ⟨h1, hlt⟩ := F.mem_support_sampleNonzeroExp n d hr
  intro h0
  have hdvd : F.order d ∣ r := (ZMod.natCast_eq_zero_iff r (F.order d)).mp h0
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

/-- `sampleNonzeroExp` is within statistical distance `1 / 2 ^ n` of uniform units
`(ZMod (F.order d))ˣ`. -/
theorem closeTo_sampleNonzeroExp_units (n : ℕ) (d : F.Desc) :
    CloseTo ((ProbComp.eval (F.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map Units.val) (1 / 2 ^ n : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hq : 2 ≤ F.order d := (F.prime_order d).two_le
  have : NeZero (F.order d - 1) := ⟨by omega⟩
  have hmap :
      ((ProbComp.eval (F.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))) =
        (ProbComp.eval (sampleUnitZMod (F.order d)
          (n + (encNat (F.order d)).length))).map Units.val := by
    rw [sampleNonzeroExp, sampleUnitZMod, ProbComp.eval_map, ProbComp.eval_map, PMF.map_comp,
      PMF.map_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    simp only [ProbComp.sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
    rcases hr with ⟨raw, _, rfl⟩
    have hlt : raw % (F.order d - 1) < F.order d - 1 := Nat.mod_lt raw (by omega)
    simp only [Function.comp_apply, val_zmodPredEquivUnits, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hbound :
      (((F.order d - 1 : ℕ) : ℝ≥0) / 2 ^ (n + (encNat (F.order d)).length)) ≤ 1 / 2 ^ n := by
    rw [Nat.add_comm n, pow_add, ← div_div]
    have hord_le : ((F.order d - 1 : ℕ) : ℝ≥0) ≤ 2 ^ (encNat (F.order d)).length := by
      have h1 : F.order d - 1 ≤ F.order d := Nat.sub_le _ _
      have h2 : F.order d ≤ 2 ^ (encNat (F.order d)).length := by
        simpa only [encNat_apply, ← Nat.size_eq_bits_len] using (Nat.lt_size_self (F.order d)).le
      exact_mod_cast h1.trans h2
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hord_le) (by positivity)
  rw [hmap]
  exact (((closeTo_uniform_sampleUnitZMod (F.order d)
    (n + (encNat (F.order d)).length)).symm).map Units.val).mono (ENNReal.coe_le_coe.mpr hbound)

/-- Replacing `sampleNonzeroExp n d` (cast to `ZMod (F.order d)`) by a uniform unit in
`(ZMod (F.order d))ˣ` changes `Game.advantage` by at most `1 / 2 ^ n`. -/
theorem advantage_bind_sampleNonzeroExp_units_le (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun r => k (r : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u => k (u : ZMod (F.order d))) ≤
      1 / 2 ^ n := by
  simpa only [PMF.bind_map, Function.comp_def] using
    Game.advantage_bind_le_of_closeTo (F.closeTo_sampleNonzeroExp_units n d) k

/-- Replacing `sampleNonzeroExp n d` (cast to `ZMod (F.order d)`) by a uniform residue in
`ZMod (F.order d)` changes `Game.advantage` by at most `(F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n`. -/
theorem advantage_bind_sampleNonzeroExp_le (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun r => k (r : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind k) ≤
      (F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
  have hq : (F.order d).Prime := F.prime_order d
  have hsub : F.order d - (F.order d).totient = 1 := by
    rw [Nat.totient_prime hq]
    have := hq.two_le
    omega
  have hunits :
      Game.advantage
        ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u => k (u : ZMod (F.order d)))
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind k) ≤ (F.order d : ℝ≥0)⁻¹ := by
    rw [Game.advantage_comm]
    simpa only [hsub, Nat.cast_one, one_div] using Game.advantage_bind_units_le (F.order d) k
  rw [add_comm]
  exact (Game.advantage_triangle _
    ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u => k (u : ZMod (F.order d))) _).trans
    (add_le_add (F.advantage_bind_sampleNonzeroExp_units_le n d k) hunits)

/-- `sampleNonzeroExp n d` lifted directly into `(ZMod (F.order d))ˣ` (mapping `0` to `1` off the
support). -/
@[expose] noncomputable def sampleNonzeroExpUnit (n : ℕ) (d : F.Desc) :
    ProbComp (ZMod (F.order d))ˣ :=
  letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  (fun r : ℕ =>
    if h : (r : ZMod (F.order d)) = 0 then (1 : (ZMod (F.order d))ˣ)
    else Units.mk0 (r : ZMod (F.order d)) h) <$> F.sampleNonzeroExp n d

/-- `sampleNonzeroExpUnit n d` is within statistical distance `1 / 2 ^ n` of uniform units
`PMF.uniformOfFintype (ZMod (F.order d))ˣ`. -/
theorem closeTo_sampleNonzeroExpUnit (n : ℕ) (d : F.Desc) :
    CloseTo (PMF.uniformOfFintype (ZMod (F.order d))ˣ)
      (ProbComp.eval (F.sampleNonzeroExpUnit n d)) (1 / 2 ^ n : ℝ≥0) := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let toUnit : ZMod (F.order d) → (ZMod (F.order d))ˣ :=
    fun z => if h : z = 0 then 1 else Units.mk0 z h
  have hL : PMF.uniformOfFintype (ZMod (F.order d))ˣ =
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map Units.val).map toUnit := by
    rw [PMF.map_comp, show toUnit ∘ Units.val = id from funext fun u => by
      simp [toUnit, u.ne_zero], PMF.map_id]
  have hR : ProbComp.eval (F.sampleNonzeroExpUnit n d) =
      ((ProbComp.eval (F.sampleNonzeroExp n d)).map
        (Nat.cast : ℕ → ZMod (F.order d))).map toUnit := by
    simp only [sampleNonzeroExpUnit, ProbComp.eval_map, PMF.map_comp]
    rfl
  rw [hL, hR]
  exact ((F.closeTo_sampleNonzeroExp_units n d).symm).map toUnit

/-- Uniform fair-coin approximate nonzero exponent sampler in `ZMod (F.order d)` obtained by
casting `F.sampleNonzeroExp n d` modulo `F.order d`. Always draws from `{1, ..., F.order d - 1}`
and lies within statistical distance `1 / 2 ^ n` of uniform units `(ZMod (F.order d))ˣ`. -/
@[expose] noncomputable def familySampleNonzeroExp (n : ℕ) (d : F.Desc) :
    ProbComp (ZMod (F.order d)) :=
  (Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleNonzeroExp n d

/-- `familySampleNonzeroExp` is uniform strict PPT whenever `n` (in unary) and `d` are computable
in polynomial time. -/
theorem isPPTOn_familySampleNonzeroExp {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn encBits
      (fun a => F.encScalar (d a) <$> F.familySampleNonzeroExp (n a) (d a)) := by
  have hraw : IsPPTOn encIn encBits
      (fun a => encNat <$> F.sampleNonzeroExp (n a) (d a)) :=
    isPPTOn_iff_encoded.mp (F.isPPTOn_sampleNonzeroExp hn hd)
  refine hraw.congr fun a => ?_
  simp only [familySampleNonzeroExp, ProbComp.eval_map, PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun x hx => ?_
  have hlt : x < F.order (d a) := (F.mem_support_sampleNonzeroExp (n a) (d a) hx).2
  change encNat x = encNat (x : ZMod (F.order (d a))).val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- `F.familySampleNonzeroExp n d` lies within statistical distance `1 / 2 ^ n` of uniform units
`(ZMod (F.order d))ˣ` cast into `ZMod (F.order d)`. -/
theorem closeTo_familySampleNonzeroExp (n : ℕ) (d : F.Desc) :
    CloseTo ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map Units.val)
      (ProbComp.eval (F.familySampleNonzeroExp n d)) (1 / 2 ^ n : ℝ≥0) := by
  simpa only [familySampleNonzeroExp, ProbComp.eval_map] using
    (F.closeTo_sampleNonzeroExp_units n d).symm

end Cslib.Crypto.PrimeOrderGroupFamily
