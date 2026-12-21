/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Primitives.PRG.Circuit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.CountingBound
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Crypto.Primitives.PRG.Deterministic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Probability.Concentration
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Non-explicit pseudorandom generators

Arora and Barak's Exercise 16.2 asks for some `ε > 0` and a function `G` that meets every
condition of their Definition 16.2 of a `2 ^ (ε ℓ)`-pseudorandom generator except the running
time of `G`. Those conditions are: the output length `S(ℓ) = 2 ^ (ε ℓ)` is a monotone,
polynomial-time computable function, seeds of `ℓ` bits map to `S(ℓ)` bits, and for every `ℓ` no
circuit of size at most `S(ℓ) ^ 3` tells `G(U_ℓ)` from `U_{S(ℓ)}` with advantage `1 / 10` or more.
The hint takes a random function from `ℓ` bits to `2 ^ (ℓ / 10)` bits.

**Circuit size.** Tests are `Cslib.Crypto.PRG.IsCircuitTest`: deterministic tests of De Morgan
circuit complexity at most the budget, counting every AND, OR, NOT and constant gate but not the
inputs. The draft's Definition 6.1 counts all nodes, inputs included. So a circuit of source size
`s` has at most `s` gates here, the library admits at least the source's tests, and the
indistinguishability bound below implies the source's. A refutation needs the converse: its
witness must fit the source's count. The one-bit witness below does: at most four gates, plus the
`m` input nodes and possibly a separate output node, is at most `m + 5 ≤ m ^ 3` nodes for every
output length `m ≥ 2`.

As printed, the exercise is false at `ℓ = 1`. The draft rounds a real number used as a whole number
up (Conventions, p. 7), so `S(1) = ⌈2 ^ ε⌉ ≥ 2` for every `ε > 0`. A one-bit seed has only two
outputs, and one of the tests `y₀`, `y₁` or `y₀ xor y₁`, each with at most four gates, is constant
on both outputs and balanced on `{0,1} ^ S(1)`. Its advantage is `1 / 2`
(`exists_isCircuitTest_le_advantage_one`). If `0 ∈ ℕ`, `ℓ = 0` fails for the same reason.

The corrected endpoint is proved for its **length and indistinguishability properties**
(`exists_generator_advantage_lt`); polynomial-time computability of the length function, the one
remaining condition of Definition 16.2, stays open (#13029). The correction keeps
the hint's `ε = 1 / 10` and the draft's rounding, `S(ℓ) = ⌈2 ^ (ℓ / 10)⌉`, for every `ℓ ≥ 2`, and
sets `S(ℓ) = ℓ` for `ℓ ≤ 1`.
Where `S(ℓ) ≤ ℓ`, which holds for `2 ≤ ℓ ≤ 58`, the generator truncates its seed, and the output is
exactly uniform. Otherwise `S(ℓ) ≥ 60` and `(S(ℓ) - 1) ^ 10 < 2 ^ ℓ`. Then the hint's argument
works: for a fixed test, Hoeffding's inequality bounds the fraction of functions
`g : {0,1} ^ ℓ → {0,1} ^ S(ℓ)` on which it has advantage at least `1 / 10` by
`2 exp (-2 ^ ℓ / 50)`, and a union bound over the at most `2 ^ O(S(ℓ) ^ 6)` tests of circuit
complexity at most `S(ℓ) ^ 3` leaves a good `g`.

## Main results

* `Cslib.Complexity.exists_isCircuitTest_le_advantage_one`: the printed exercise fails at `ℓ = 1`
  for every `ε > 0`.
* `Cslib.Complexity.exists_generator_advantage_lt`: the length and indistinguishability properties
  of Arora and Barak's Exercise 16.2, corrected at `ℓ ≤ 1`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft
  2007-01-08][AroraBarak07], Conventions (p. 7), Definition 16.2 and Exercise 16.2
-/

public section

namespace Cslib.Complexity

open Finset Real Cslib.Crypto Cslib.Crypto.PRG Cslib.Circuits Cslib.Circuits.Boolean

/-! ### The printed exercise fails at `ℓ = 1` -/

/-- **The printed Exercise 16.2 fails at `ℓ = 1`.** Under the draft's rounding convention
(a real number used as a whole number is rounded up, p. 7), a `2 ^ (ε ℓ)`-pseudorandom generator
has `m = S(1) = ⌈2 ^ ε⌉ ≥ 2` output bits on one-bit seeds, for every `ε > 0`. For every `G`, some
test computed by a circuit with at most `m ^ 3` gates (in fact at most four) has advantage at
least `1 / 10` (in fact `1 / 2`) on seeds of length one, so the pseudorandomness condition of Arora
and Barak's Definition 16.2 [AroraBarak07] fails at `ℓ = 1`. (`PRG.wordFamily` reads the first
`S(1)` bits of `G z`, padded with zeros, so no output-length hypothesis is needed.)

The test is one of `y₀`, `y₁` and `y₀ xor y₁`. `IsCircuitTest` counts gates only, while the draft's
Definition 6.1 counts all nodes. The witness also fits the draft's budget: at most four gates plus
the `m` input nodes and, if counted separately, one output node make at most
`m + 5 ≤ m ^ 3` nodes, as `m ≥ 2`. -/
theorem exists_isCircuitTest_le_advantage_one {ε : ℝ} (hε : 0 < ε) (G : List Bool → List Bool) :
    ∃ adversary, IsCircuitTest (⌈(2 : ℝ) ^ (ε * ((1 : ℕ) : ℝ))⌉₊ ^ 3) adversary ∧
      1 / 10 ≤ (PRG.wordFamily G (fun ℓ => ⌈(2 : ℝ) ^ (ε * ℓ)⌉₊) 1).advantage adversary := by
  classical
  set m := ⌈(2 : ℝ) ^ (ε * ((1 : ℕ) : ℝ))⌉₊
  have hm2 : 2 ≤ m := Nat.lt_ceil.mpr (by simpa using Real.one_lt_rpow one_lt_two hε)
  set g : BitString 1 → BitString m :=
    fun z => PRG.wordFamily G (fun ℓ => ⌈(2 : ℝ) ^ (ε * ℓ)⌉₊) 1 z
  set a := g fun _ => false
  set b := g fun _ => true
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  -- a test of complexity at most four that is balanced and constant on `{a, b}`
  obtain ⟨T, hTc, i, hT, hTab⟩ : ∃ T : BitString m → Bool,
      complexity interpretation (single T) ≤ 4 ∧ ∃ i : Fin m,
      (∀ y, T (Function.update y i (!y i)) = !T y) ∧ T a = T b := by
    by_cases h0 : a i₀ = b i₀
    · exact ⟨(· i₀), by simp, i₀, fun _ => by simp, h0⟩
    by_cases h1 : a i₁ = b i₁
    · exact ⟨(· i₁), by simp, i₁, fun _ => by simp, h1⟩
    exact ⟨fun y => y i₀ ^^ y i₁,
      by simpa using complexity_xor_le (fun y : BitString m => y i₀) (· i₁),
      i₀, fun y => by simp [Function.update_of_ne (show i₁ ≠ i₀ by simp [i₀, i₁, Fin.ext_iff])],
      (by decide : ∀ x y z w : Bool, x ≠ y → z ≠ w → (x ^^ z) = (y ^^ w)) _ _ _ _ h0 h1⟩
  refine ⟨fun y => _root_.PMF.pure (T y),
    ⟨T, hTc.trans ((by decide : 4 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hm2 3)), rfl⟩, ?_⟩
  have hcount : (#{y : BitString m | T y = true} : ℝ) / 2 ^ m = 1 / 2 := by
    have hswap : #{y : BitString m | T y = true} = #{y : BitString m | ¬ T y = true} :=
      card_equiv (Function.Involutive.toPerm (fun y => Function.update y i (!y i)) fun y => by simp)
        fun y => by simp [Function.Involutive.toPerm, hT]
    have h := card_filter_add_card_filter_not (s := (univ : Finset (BitString m))) (T · = true)
    rw [← hswap] at h
    have hhalf : 2 * #{y : BitString m | T y = true} = 2 ^ m := by
      simpa [two_mul, BitString] using h
    field_simp
    cast_linarith
  have hconst (z : BitString 1) : T (g z) = T a := by
    rw [show z = fun _ => z 0 from funext fun j => congrArg z (Subsingleton.elim j 0)]
    cases z 0
    · rfl
    · exact hTab.symm
  rw [Generator.advantage_pure_eq]
  change 1 / 10 ≤ |(#{z : BitString 1 | T (g z) = true} : ℝ) / 2 ^ 1 -
    #{y : BitString m | T y = true} / 2 ^ m|
  rw [hcount]
  simp only [hconst]
  cases T a <;> simp [BitString] <;> norm_num

/-! ### The corrected endpoint -/

/-- **The random case.** For `60 ≤ m` and `(m - 1) ^ 10 < 2 ^ ℓ`, some
`g : {0,1} ^ ℓ → {0,1} ^ m` gives every test of circuit complexity at most `m ^ 3` advantage
below `1 / 10`. -/
private theorem exists_forall_complexity_le_abs_sub_lt {ℓ m : ℕ} (hm : 60 ≤ m)
    (hℓ : (m - 1) ^ 10 < 2 ^ ℓ) :
    ∃ g : BitString ℓ → BitString m, ∀ T : BitString m → Bool,
      complexity interpretation (single T) ≤ m ^ 3 →
        |(#{z | T (g z) = true} : ℝ) / 2 ^ ℓ - #{y | T y = true} / 2 ^ m| < 1 / 10 := by
  classical
  set L := computableFunctionsLogBound m (m ^ 3)
  have hkey : 50 * (L + 1) < 2 ^ ℓ := by
    have hL : L ≤ 18 * m ^ 6 := by
      nlinarith [computableFunctionsLogBound_le_poly m (m ^ 3),
        Nat.le_self_pow (by decide : 3 ≠ 0) m, Nat.one_le_pow 3 m (by omega)]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    simp only [Nat.add_sub_cancel] at hℓ
    nlinarith [Nat.mul_le_mul_right (t ^ 6) (Nat.pow_le_pow_left (by omega : 59 ≤ t) 4),
      Nat.pow_le_pow_left (by omega : t + 1 ≤ 2 * t) 6, Nat.one_le_pow 6 t (by omega),
      show (2 * t) ^ 6 = 64 * t ^ 6 by ring, show t ^ 4 * t ^ 6 = t ^ 10 by ring]
  have hfin := (Boolean.computableFunctions m (m ^ 3)).toFinite
  have hunion : 2 * (Fintype.card hfin.toFinset : ℝ) *
      exp (-2 * ((2 ^ ℓ : ℕ) : ℝ) * (1 / 10) ^ 2) < 1 := by
    have hcard : (Fintype.card hfin.toFinset : ℝ) ≤ (2 : ℝ) ^ L := by
      rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ hfin]
      exact_mod_cast card_computableFunctions_le_two_pow m (m ^ 3)
    have h2 : (2 : ℝ) ^ (L + 1) ≤ exp (L + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Real.two_pow_le_exp (L + 1)
    have hlt : (L : ℝ) + 1 < (2 : ℝ) ^ ℓ / 50 := by cast_linarith
    exact (by gcongr : _ ≤ 2 * (2 : ℝ) ^ L * _).trans_lt <| by
      rw [Nat.cast_pow, Nat.cast_ofNat,
        show -2 * (2 : ℝ) ^ ℓ * (1 / 10 : ℝ) ^ 2 = -((2 : ℝ) ^ ℓ / 50) by ring]
      real_log [h2]
  obtain ⟨rs, hrs⟩ := Probability.PMF.exists_samples_avg_close
    (fun (T : hfin.toFinset) y => T.val y) Nat.one_le_two_pow
    (by norm_num : (0 : ℝ) ≤ 1 / 10) hunion
  let e : BitString ℓ ≃ Fin (2 ^ ℓ) := Fintype.equivFinOfCardEq (by simp [BitString])
  refine ⟨fun z => rs (e z), fun T hT => ?_⟩
  have hsum : ∑ t : Fin (2 ^ ℓ), ((T (rs t)).toNat : ℝ) =
      #{z : BitString ℓ | T (rs (e z)) = true} := by
    rw [← e.sum_comp, card_filter, Nat.cast_sum]
    exact sum_congr rfl fun z _ => by cases T (rs (e z)) <;> simp
  simpa [hsum, BitString] using
    hrs ⟨T, hfin.mem_toFinset.mpr (mem_computableFunctions_iff_complexity_le.mpr hT)⟩

/-- The corrected output length: `⌈2 ^ (ℓ / 10)⌉` for `ℓ ≥ 2`, and `ℓ` for `ℓ ≤ 1`. -/
private noncomputable def outputLength (ℓ : ℕ) : ℕ :=
  if ℓ ≤ 1 then ℓ else ⌈(2 : ℝ) ^ ((ℓ : ℝ) / 10)⌉₊

private theorem monotone_outputLength : Monotone outputLength := by
  refine monotone_nat_of_le_succ fun ℓ => ?_
  unfold outputLength
  split_ifs
  · omega
  · exact (by omega : ℓ ≤ 1).trans (Nat.one_le_iff_ne_zero.mpr (by positivity))
  · omega
  · exact Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le one_le_two (by cast_linarith))

/-- For every seed length there is a good map: truncation when `outputLength ℓ ≤ ℓ`, and the
random case otherwise. -/
private theorem exists_good_map (ℓ : ℕ) :
    ∃ g : BitString ℓ → BitString (outputLength ℓ), ∀ T : BitString (outputLength ℓ) → Bool,
      complexity interpretation (single T) ≤ outputLength ℓ ^ 3 →
        |(#{z | T (g z) = true} : ℝ) / 2 ^ ℓ -
          #{y | T y = true} / 2 ^ outputLength ℓ| < 1 / 10 := by
  set m := outputLength ℓ with hm_def
  by_cases hmℓ : m ≤ ℓ
  · refine ⟨fun z => BitString.ofList m ((List.ofFn z).take m), fun T _ => ?_⟩
    have h := BitString.card_filter_take hmℓ fun w => T (BitString.ofList m w) = true
    simp only [BitString.ofList_ofFn] at h
    rw [show (#{z : BitString ℓ | T (BitString.ofList m ((List.ofFn z).take m)) = true} : ℝ) =
        (2 : ℝ) ^ (ℓ - m) * #{y : BitString m | T y = true} by exact_mod_cast h,
      ← pow_sub_mul_pow (2 : ℝ) hmℓ, mul_div_mul_left _ _ (by positivity), sub_self, abs_zero]
    norm_num
  have hℓ2 : ¬ ℓ ≤ 1 := fun h => hmℓ (by simp [hm_def, outputLength, h])
  have hm : m = ⌈(2 : ℝ) ^ ((ℓ : ℝ) / 10)⌉₊ := by simp [hm_def, outputLength, hℓ2]
  have hhigh : (m - 1) ^ 10 < 2 ^ ℓ := by
    have hlt : ((m - 1 : ℕ) : ℝ) < 2 ^ ((ℓ : ℝ) / 10) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, hm]
      linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 ^ ((ℓ : ℝ) / 10) by positivity)]
    have h := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by decide : 10 ≠ 0)
    rw [show ((2 : ℝ) ^ ((ℓ : ℝ) / 10)) ^ 10 = 2 ^ ℓ by real_log] at h
    exact_mod_cast h
  have hm60 : 60 ≤ m := by
    by_contra hcon
    exact not_lt_of_ge ((by decide : ∀ k < 59, 2 ≤ k → 2 ^ k ≤ k ^ 10) (m - 1) (by omega)
      (by omega)) (hhigh.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  exact exists_forall_complexity_le_abs_sub_lt hm60 hhigh

/-- **Non-explicit pseudorandom generators: the length and indistinguishability properties**
[Arora and Barak, Exercise 16.2][AroraBarak07] (web draft 2007-01-08, printed p. 318, PDF p. 334),
corrected at seed lengths `ℓ ≤ 1`. With the hint's `ε = 1 / 10`, some `G : {0,1}* → {0,1}*` and
the output length `S(ℓ) = ⌈2 ^ (ℓ / 10)⌉` at every `ℓ ≥ 2`, rounded up as the draft's conventions
prescribe, and `S(ℓ) = ℓ` at `ℓ ≤ 1`, satisfy: `S` is monotone, `|G(z)| = S(|z|)` for every `z`,
and for every `ℓ` every De Morgan circuit with at most `S(ℓ) ^ 3` gates has advantage below
`1 / 10` in distinguishing `G(U_ℓ)` from `U_{S(ℓ)}`.

These are the fields `monotone`, `length_eq` and `pseudorandom` of
`Cslib.Complexity.ExponentialTimePRG`; its `time` field (the running time of `G`) is dropped, as
the exercise allows. **Not proved here:** Definition 16.2 also requires the length function `S` to
be polynomial-time computable, a condition the exercise keeps; `ExponentialTimePRG` omits it, and
this theorem leaves that condition of the corrected exercise open (#13029).
Circuit size counts gates, not inputs; the draft's Definition 6.1 counts all nodes, so the tests
admitted here include the source's and the bound implies the source's. The printed exercise asks
for `S(ℓ) = ⌈2 ^ (ε ℓ)⌉` at every `ℓ`, which fails at `ℓ = 1` for every `ε > 0`
(`exists_isCircuitTest_le_advantage_one`). The correction changes only `S(1)`, from `2` to `1`, and
`S(0)`, from `1` to `0` if `0 ∈ ℕ`. -/
theorem exists_generator_advantage_lt :
    ∃ S : ℕ → ℕ, ∃ G : List Bool → List Bool,
      (∀ ℓ, 2 ≤ ℓ → S ℓ = ⌈(2 : ℝ) ^ ((ℓ : ℝ) / 10)⌉₊) ∧ (∀ ℓ ≤ 1, S ℓ = ℓ) ∧
      Monotone S ∧ (∀ z, (G z).length = S z.length) ∧
      ∀ ℓ adversary, IsCircuitTest (S ℓ ^ 3) adversary →
        (PRG.wordFamily G S ℓ).advantage adversary < 1 / 10 := by
  choose g hg using exists_good_map
  let G : List Bool → List Bool := fun w => List.ofFn (g w.length (BitString.ofList w.length w))
  have hG (ℓ : ℕ) (z : BitString ℓ) : PRG.wordFamily G outputLength ℓ z = g ℓ z := by
    have key (w : List Bool) (hw : w.length = ℓ) :
        BitString.ofList (outputLength ℓ) (G w) = g ℓ (BitString.ofList ℓ w) := by
      subst hw
      simp [G]
    change BitString.ofList (outputLength ℓ) (G (List.ofFn z)) = g ℓ z
    simpa only [BitString.ofList_ofFn] using key (List.ofFn z) List.length_ofFn
  refine ⟨outputLength, G, fun ℓ hℓ => by simp [outputLength, show ¬ ℓ ≤ 1 by omega],
    fun ℓ hℓ => by simp [outputLength, hℓ], monotone_outputLength,
    fun z => by simp [G], fun ℓ adversary ⟨T, hT, hEq⟩ => ?_⟩
  subst hEq
  rw [Generator.advantage_pure_eq]
  simp only [hG]
  exact hg ℓ T hT

end Cslib.Complexity
