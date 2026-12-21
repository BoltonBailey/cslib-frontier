/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.CircuitCounting
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.InputTime
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.ResidueAdd
public import Mathlib.NumberTheory.Chebyshev
import CslibFrontier.Computability.Circuit.Boolean.Iteration.Remainder
import Cslib.Computability.Circuit.Boolean.Synthesis

/-!
# The modular-counter permutation: step circuit, remainders, and exponential lower bounds

On `2 k` bits split into a `k`-bit modulus `a` (`ModulusCounter.leftWord`) and a `k`-bit state `b`
(`ModulusCounter.rightWord`), `ModulusCounter.power T` advances `b` to `(b + T) % a` whenever
`0 < a` and `b < a`, and fixes all other states (`ModulusCounter.advance`). For `T = 1`, this
defines the permutation `counterStep k = ModulusCounter.power 1` computed by a native De Morgan
circuit of linear size at most `50 * k + 20` (`ModulusCounter.exists_linear_circuit`,
`counterStep_circuit`). Every active modulus `1 ≤ a ≤ 2 ^ k - 1` divides
`ModulusCounter.period k = lcm(1, …, 2 ^ k - 1)`, and distinct exponents below `period k` give
distinct Boolean functions (`ModulusCounter.powers_injective`, `counter_power_ne`).

Computing `ModulusCounter.power T` on `2 k` bits is equivalent up to `O(k)` gates to computing the
fixed-integer remainder `x ↦ T % x` on `k`-bit moduli (`ModulusCounter.remainder_of_power`,
`ModulusCounter.power_of_remainder`, `counter_powers_compute_remainders`), and variable-time
iteration of `counterStep k` is equivalent up to `O(k)` gates to two-input remainder
(`variable_time_counter_iff_remainder`). Hardwiring `m` numerator bits into the streaming remainder
circuit gives size `O(m * k)` for `T < 2 ^ m` (`ModulusCounter.short_power_circuit`), so hard
powers require exponents of binary length `Ω(2 ^ k / k ^ 2)`
(`ModulusCounter.hard_power_exponent_capacity`).

By Chebyshev's lower bound on `lcmUpto (2 ^ k - 1)` and the ordered-syntax circuit count from
`CircuitCounting.lean`, for every `k ≥ 64`:
* some exponent `T < ModulusCounter.period k` requires more than `lowerBudget k =
  2 ^ k / (1024 * (k + 1))` gates (`exists_hard_counter_power`, `counter_power_lower_bound`),
  matching the `2 ^ Θ(n)` fixed-power upper bound up to the constant factor in the exponent;
* at most a `2 ^ (-2 ^ (k - 1))` fraction of exponents below `ModulusCounter.period k` have
  circuits of size at most `lowerBudget k` (`almost_all_counter_powers_hard`,
  `counter_powers_average_complexity`).

## Main definitions

* `Cslib.Circuits.Boolean.Iteration.ModulusCounter.advance`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.leftWord`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.rightWord`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.pack`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.power`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.period`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.stepValue`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.remainder`: modular-counter state, powers,
  period, single-step word transition, and fixed-integer remainder.
* `Cslib.Circuits.Boolean.Iteration.counterModulus`,
  `Cslib.Circuits.Boolean.Iteration.counterStepValue`,
  `Cslib.Circuits.Boolean.Iteration.counterStep`,
  `Cslib.Circuits.Boolean.Iteration.counterNextBits`,
  `Cslib.Circuits.Boolean.Iteration.counterInput`,
  `Cslib.Circuits.Boolean.Iteration.inputTimeRemainder`: top-level counter operations and two-input
  remainder.
* `Cslib.Circuits.Boolean.Iteration.easyCounterPowers`,
  `Cslib.Circuits.Boolean.Iteration.hardCounterPowers`: exponents below `period k` computable with
  at most `q` gates, and those requiring more than `q` gates.

## Main results

* `Cslib.Circuits.Boolean.Iteration.ModulusCounter.power_bijective`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.powers_injective`: bijection and distinctness of
  powers below `period k`.
* `Cslib.Circuits.Boolean.Iteration.ModulusCounter.exists_linear_circuit`,
  `Cslib.Circuits.Boolean.Iteration.counterStep_circuit`: `counterStep k` has a De Morgan circuit of
  size at most `50 * k + 20`.
* `Cslib.Circuits.Boolean.Iteration.ModulusCounter.remainder_of_power`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.power_of_remainder`,
  `Cslib.Circuits.Boolean.Iteration.counter_powers_compute_remainders`,
  `Cslib.Circuits.Boolean.Iteration.variable_time_counter_iff_remainder`: equivalence between
  modular-counter powers and integer remainders.
* `Cslib.Circuits.Boolean.Iteration.ModulusCounter.short_remainder_circuit`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.short_power_circuit`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.hard_power_requires_long_exponent`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.hard_power_exponent_capacity`: short-exponent
  upper bounds and binary-length lower bounds for hard exponents.
* `Cslib.Circuits.Boolean.Iteration.description_budget_lt_period`,
  `Cslib.Circuits.Boolean.Iteration.exists_hard_counter_power`,
  `Cslib.Circuits.Boolean.Iteration.counter_power_lower_bound`,
  `Cslib.Circuits.Boolean.Iteration.almost_all_counter_powers_hard`,
  `Cslib.Circuits.Boolean.Iteration.counter_powers_average_complexity`,
  `Cslib.Circuits.Boolean.Iteration.distinct_counter_powers_up_to`,
  `Cslib.Circuits.Boolean.Iteration.exists_hard_counter_power_up_to`: worst-case and typical-power
  exponential circuit-size lower bounds.

## References

* Adapted from lean/Proofs/{ModulusCounter,CounterCircuit,CounterRemainders,ExponentLength,
  LowerBound,TypicalPowers}.lean in [S. Schlesinger,
  *Square-root circuit bounds for iterated functions*][Schlesinger2026IteratedFunctions].
-/

@[expose] public section

/-! ### Modular counter state, period, and linear-size step circuit -/

section

namespace Cslib.Circuits.Boolean.Iteration

open Cslib.Circuits Cslib.Circuits.Boolean

namespace ModulusCounter

/-! ### Modular counter semantics and period -/

/-- Advance `b` by `T` modulo `a` when `0 < a` and `b < a`; inactive pairs are fixed. -/
def advance (a b T : ℕ) : ℕ := if 0 < a ∧ b < a then (b + T) % a else b

/-- Advancing by `0` steps leaves the state unchanged. -/
@[simp] theorem advance_zero (a b : ℕ) : advance a b 0 = b := by
  by_cases h : 0 < a ∧ b < a <;> simp [advance, h, Nat.mod_eq_of_lt]

/-- If both `a` and `b` are strictly below `U`, then `advance a b T` is strictly below `U`. -/
theorem advance_lt {a b U T : ℕ} (ha : a < U) (hb : b < U) : advance a b T < U := by
  unfold advance
  split_ifs with h
  · exact (Nat.mod_lt _ h.1).trans ha
  · exact hb

/-- Advancing by `S` steps and then by `T` steps is equivalent to advancing by `S + T` steps. -/
theorem advance_add (a b S T : ℕ) :
    advance a (advance a b S) T = advance a b (S + T) := by
  by_cases h : 0 < a ∧ b < a
  · simp only [advance, h, and_self, ite_true, Nat.mod_lt _ h.1]
    rw [Nat.mod_add_mod, Nat.add_assoc]
  · simp [advance, h]

variable {k : ℕ}

/-- The `k`-bit modulus word in the first `k` coordinates. -/
def leftWord (x : BitString (k + k)) : BitVec k :=
  BitString.equivBitVec fun i => x (Fin.castAdd k i)

/-- The `k`-bit counter state word in the last `k` coordinates. -/
def rightWord (x : BitString (k + k)) : BitVec k :=
  BitString.equivBitVec fun i => x (Fin.natAdd k i)

/-- Pack a `k`-bit modulus word and a `k`-bit counter state word into `BitString (k + k)`. -/
def pack (a b : BitVec k) : BitString (k + k) :=
  Fin.append (BitString.equivBitVec.symm a) (BitString.equivBitVec.symm b)

/-- Extracting the left word of `pack a b` recovers `a`. -/
@[simp] theorem leftWord_pack (a b : BitVec k) : leftWord (pack a b) = a := by
  simp only [leftWord, pack, Fin.append_left, Equiv.apply_symm_apply]

/-- Extracting the right word of `pack a b` recovers `b`. -/
@[simp] theorem rightWord_pack (a b : BitVec k) : rightWord (pack a b) = b := by
  simp only [rightWord, pack, Fin.append_right, Equiv.apply_symm_apply]

@[local simp] private theorem pack_castAdd (a b : BitVec k) (i : Fin k) :
    pack a b (Fin.castAdd k i) = BitString.equivBitVec.symm a i :=
  Fin.append_left _ _ i

@[local simp] private theorem pack_addNat (a b : BitVec k) (i : Fin k) :
    pack a b (i.addNat k) = BitString.equivBitVec.symm b i := by
  rw [← Fin.natAdd_eq_addNat]
  exact Fin.append_right _ _ i

/-- Repacking the left and right words of `x` recovers `x`. -/
@[simp] theorem pack_words (x : BitString (k + k)) : pack (leftWord x) (rightWord x) = x :=
  funext fun bit => Fin.addCases (fun i => by simp [leftWord]) (fun i => by simp [rightWord]) bit

/-- The `T`-step modular counter map on `BitString (k + k)`. -/
def power (T : ℕ) (x : BitString (k + k)) : BitString (k + k) :=
  pack (leftWord x) (BitVec.ofNat k (advance (leftWord x).toNat (rightWord x).toNat T))

/-- The `0`-step counter map is the identity. -/
@[simp] theorem power_zero (x : BitString (k + k)) : power 0 x = x := by
  simp [power]

/-- Composing `power S` with `power T` yields `power (S + T)`. -/
theorem power_add (S T : ℕ) (x : BitString (k + k)) :
    power T (power S x) = power (S + T) x := by
  simp [power, Nat.mod_eq_of_lt (advance_lt (BitVec.isLt _) (BitVec.isLt _)), advance_add]

/-- Iterating the single-step counter map `power 1` for `T` steps yields `power T`. -/
theorem iterate_power (T : ℕ) : (power (k := k) 1)^[T] = power T := by
  induction T with
  | zero => exact (funext power_zero).symm
  | succ T ih => exact funext fun x => by rw [Function.iterate_succ_apply', ih, power_add]

/-- The order `lcm(1, …, 2 ^ k - 1)` common to every active `k`-bit modular counter. -/
def period (k : ℕ) : ℕ := Nat.lcmUpto (2 ^ k - 1)

private theorem power_period (x : BitString (k + k)) : power (period k) x = x := by
  by_cases h : 0 < (leftWord x).toNat ∧ (rightWord x).toNat < (leftWord x).toNat
  · have hdvd : (leftWord x).toNat ∣ period k :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h.1, Nat.le_sub_one_of_lt (BitVec.isLt _)⟩)
    simp [power, advance, h, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.mod_eq_of_lt h.2]
  · simp [power, advance, h]

/-- The single-step modular counter map `power 1` is a bijection on `BitString (k + k)`. -/
theorem power_bijective : Function.Bijective (power (k := k) 1) := by
  have hpos : 0 < period k := Nat.lcmUpto_pos _
  exact Function.bijective_iff_has_inverse.mpr ⟨power (period k - 1),
    fun x => by rw [power_add, Nat.add_comm 1, Nat.sub_add_cancel hpos, power_period],
    fun x => by rw [power_add, Nat.sub_add_cancel hpos, power_period]⟩

/-- Different residues modulo `period k` give different Boolean functions. -/
theorem powers_injective :
    Function.Injective (fun T : Fin (period k) => power (k := k) T.val) := by
  have hle {a b : ℕ} (hab : a ≤ b) (hb : b < period k) (h : power (k := k) a = power b) :
      a = b := by
    have hdvd : period k ∣ b - a := Finset.lcm_dvd (s := Finset.Icc 1 (2 ^ k - 1)) fun m hm => by
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      have hm0 : 0 < m := hm1
      have hmU : m < 2 ^ k := Nat.lt_of_le_sub_one Nat.one_le_two_pow hm2
      refine (Nat.modEq_iff_dvd' hab).mp ?_
      simpa [Nat.ModEq, power, advance, Nat.mod_eq_of_lt hmU, hm0,
        Nat.mod_eq_of_lt ((Nat.mod_lt a hm0).trans hmU),
        Nat.mod_eq_of_lt ((Nat.mod_lt b hm0).trans hmU)] using
        congrArg (fun f => (rightWord (f (pack (BitVec.ofNat k m) 0))).toNat) h
    exact hab.antisymm (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_dvd_of_lt hdvd (by omega)))
  exact fun S T he => Fin.ext <| (le_total S.val T.val).elim
    (fun h => hle h T.isLt he) (fun h => (hle h S.isLt he.symm).symm)

/-! ### Linear-size step circuit -/

/-- Next counter word after one step: increment `b` modulo `a` when `b < a`. -/
def stepValue (a b : BitVec k) : BitVec k :=
  if b.ult a then if b + 1 = a then 0 else b + 1 else b

/-- `stepValue a b` encodes `advance a.toNat b.toNat 1` as a `k`-bit vector. -/
theorem stepValue_spec (a b : BitVec k) :
    stepValue a b = BitVec.ofNat k (advance a.toNat b.toNat 1) := by
  apply BitVec.eq_of_toNat_eq
  by_cases h : b.toNat < a.toNat
  · have ha := a.isLt
    have hsum : (b + 1).toNat = b.toNat + 1 := by
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ k),
        Nat.mod_eq_of_lt (by omega : b.toNat + 1 < 2 ^ k)]
    simp only [stepValue, BitVec.ult, decide_eq_true_eq, h, ite_true, ← BitVec.toNat_inj, hsum,
      advance, show 0 < a.toNat by omega, and_self, BitVec.toNat_ofNat]
    split_ifs with heq
    · simp [heq]
    · simp [Nat.mod_eq_of_lt (by omega : b.toNat + 1 < a.toNat),
        Nat.mod_eq_of_lt (by omega : b.toNat + 1 < 2 ^ k)]
  · simp [stepValue, BitVec.ult, h, advance]

/-- Synthesizing `stepValue (a x) (b x)` from available words and constants costs at most
`50 * k + 18` gates. -/
theorem synthesis_stepValue {n : ℕ} (src : Set (BooleanFunction n))
    (a b : BitString n → BitVec k)
    (ha : ∀ i : Fin k, (fun x => (a x).getLsbD i.val) ∈ src)
    (hb : ∀ i : Fin k, (fun x => (b x).getLsbD i.val) ∈ src)
    (hc : ∀ v : Bool, (fun _ : BitString n => v) ∈ src) :
    Synthesis interpretation src (wordWires fun x => stepValue (a x) (b x))
      (50 * k + 18) := by
  let inc x := b x + 1
  let equal x := decide (inc x = a x)
  let active x := (b x).ult (a x)
  let next x := if equal x then (0 : BitVec k) else inc x
  let s1 := src ∪ wordWires inc
  let s2 := s1 ∪ ({equal} ∪ {active})
  have hadd := Synthesis.word_add (s := src) b (fun _ => 1) hb (fun _ => hc _)
  have hcmp := (Synthesis.word_eq (s := s1) inc a (fun i => Or.inr ⟨i, rfl⟩)
    (fun i => Or.inl (ha i))).union
    (Synthesis.word_ult (s := s1) b a (fun i => Or.inl (hb i)) (fun i => Or.inl (ha i)))
  have hm := Synthesis.word_mux (s := s2) (fun _ => 0) inc equal (Or.inr (Or.inl rfl))
    (fun _ => Or.inl (Or.inl (hc _))) (fun i => Or.inl (Or.inr ⟨i, rfl⟩))
  have hm' := Synthesis.word_mux (s := s2 ∪ wordWires next) next b active
    (Or.inl (Or.inr (Or.inr rfl))) (fun i => Or.inr ⟨i, rfl⟩)
    (fun i => Or.inl (Or.inl (Or.inl (hb i))))
  refine (hadd.trans (hcmp.trans (hm.trans hm'))).mono .rfl ?_ (by omega)
  exact fun _ ⟨i, h⟩ => ⟨i, h ▸ funext fun x => by simp [stepValue, active, next, equal, inc]⟩

/-- The single-step modular counter `power 1` has a De Morgan circuit of size at most
`50 * k + 20`. -/
theorem exists_linear_circuit (k : ℕ) :
    ∃ c : Circuit signature (k + k) (k + k),
      c.Computes interpretation (power (k := k) 1) ∧ c.size ≤ 50 * k + 20 := by
  let src := inputs (k + k) ∪ ({fun _ => false, fun _ => true} : Set (BooleanFunction (k + k)))
  have hout := ((Synthesis.const false).union (Synthesis.const true)).trans
    (synthesis_stepValue src leftWord rightWord
      (fun i => Or.inl ⟨Fin.castAdd k i, funext fun _ => by
        simp only [leftWord, BitString.getLsbD_equivBitVec]⟩)
      (fun i => Or.inl ⟨Fin.natAdd k i, funext fun _ => by
        simp only [rightWord, BitString.getLsbD_equivBitVec]⟩)
      (fun v => by cases v <;> simp [src]))
  refine (((Synthesis.of_subset (I := interpretation) Set.Subset.rfl).union hout).mono
    .rfl ?_ (by omega)).exists_circuit_outputs
  exact fun _ ⟨bit, h⟩ => h ▸ Fin.addCases
    (fun i => Or.inl ⟨Fin.castAdd k i, funext fun x => by simp [power, leftWord]⟩)
    (fun i => Or.inr ⟨i, funext fun x => by simp [power, ← stepValue_spec]⟩) bit

end ModulusCounter

/-! ### Top-level counter definitions -/

variable {k : ℕ}

/-- The modulus as a natural number. -/
def counterModulus (x : BitString (k + k)) : ℕ := (ModulusCounter.leftWord x).toNat

/-- Single-step modular counter transition on natural numbers. -/
def counterStepValue (a b : ℕ) : ℕ := ModulusCounter.advance a b 1

/-- Single-step modular counter permutation on `BitString (k + k)`. -/
def counterStep (k : ℕ) : BitString (k + k) → BitString (k + k) :=
  ModulusCounter.power (k := k) 1

/-- Coordinate bits of
`ModulusCounter.stepValue (ModulusCounter.leftWord x) (ModulusCounter.rightWord x)`. -/
def counterNextBits (x : BitString (k + k)) : BitString k :=
  fun i =>
    (ModulusCounter.stepValue (ModulusCounter.leftWord x) (ModulusCounter.rightWord x)).getLsbD
      i.val

/-- `counterModulus` depends only on the first `k` coordinates of the `2 k`-bit state. -/
theorem counterModulus_eq_of_eq {x y : BitString (k + k)}
    (h : (fun i => x (Fin.castAdd k i)) = fun i => y (Fin.castAdd k i)) :
    counterModulus x = counterModulus y :=
  congrArg (fun z => (BitString.equivBitVec z).toNat) h

/-- `counterStep k` preserves the modulus stored in the first `k` coordinates. -/
theorem counterStep_preserve_modulus (x : BitString (k + k)) :
    counterModulus (counterStep k x) = counterModulus x := by
  simp [counterModulus, counterStep, ModulusCounter.power]

/-- Iterating `counterStepValue a` for `T` steps on `b` equals `ModulusCounter.advance a b T`. -/
theorem counterStepValue_iterate (a b T : ℕ) :
    (counterStepValue a)^[T] b = ModulusCounter.advance a b T := by
  induction T generalizing b with
  | zero => simp
  | succ T ih =>
    simp [Function.iterate_succ_apply, ih, counterStepValue, ModulusCounter.advance_add,
      Nat.add_comm 1 T]

/-- After `T` steps of `counterStep k`, the right word has natural value
`ModulusCounter.advance (leftWord x).toNat (rightWord x).toNat T`. -/
theorem counterStep_iterate_toNat (T : ℕ) (x : BitString (k + k)) :
    (ModulusCounter.rightWord ((counterStep k)^[T] x)).toNat =
      ModulusCounter.advance
        (ModulusCounter.leftWord x).toNat (ModulusCounter.rightWord x).toNat T := by
  simp [counterStep, ModulusCounter.iterate_power, ModulusCounter.power,
    Nat.mod_eq_of_lt (ModulusCounter.advance_lt (BitVec.isLt _) (BitVec.isLt _))]

/-- Distinct exponents below `ModulusCounter.period k` produce distinct counter powers. -/
theorem counter_power_ne {S T : ℕ} (hS : S < ModulusCounter.period k)
    (hT : T < ModulusCounter.period k) (hne : S ≠ T) :
    (counterStep k)^[S] ≠ (counterStep k)^[T] := fun h => hne <|
  Fin.val_eq_of_eq <| ModulusCounter.powers_injective (a₁ := ⟨S, hS⟩) (a₂ := ⟨T, hT⟩) <| by
    simpa only [counterStep, ModulusCounter.iterate_power] using h

/-- There are `ModulusCounter.period k` distinct counter power functions for exponents below
`ModulusCounter.period k`. -/
theorem counter_family_card (k : ℕ) :
    (Finset.univ.image (fun T : Fin (ModulusCounter.period k) =>
      ModulusCounter.power (k := k) T.val)).card = ModulusCounter.period k := by
  simp [Finset.card_image_of_injective _ ModulusCounter.powers_injective]

/-- The single-step modular counter `counterStep k` has a De Morgan circuit of size at most
`50 * k + 20`. -/
theorem counterStep_circuit (k : ℕ) :
    ∃ c : Circuit signature (k + k) (k + k),
      c.Computes interpretation (counterStep k) ∧ c.size ≤ 50 * k + 20 :=
  ModulusCounter.exists_linear_circuit k

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Remainders, short-exponent circuits, and variable-time equivalence -/

section

namespace Cslib.Circuits.Boolean.Iteration

open Cslib.Circuits Cslib.Circuits.Boolean
open BitString (equivBitVec getLsbD_equivBitVec equivBitVec_getLsbD)

attribute [local simp] ModulusCounter.pack_castAdd ModulusCounter.pack_addNat

namespace ModulusCounter

variable {k : ℕ}

/-! ### Fixed-integer remainders and equivalence with counter powers -/

/-- Fixed-integer remainder `x ↦ T % x` on `k`-bit words, with `0` on modulus `0`. -/
def remainder (T : ℕ) (x : BitString k) : BitString k :=
  fun i =>
    (BitVec.ofNat k (if (equivBitVec x).toNat = 0 then 0 else T % (equivBitVec x).toNat)).getLsbD
      i.val

/-- Packing `remainder T x` into a `BitVec k` gives `T % (equivBitVec x).toNat` (or `0` when
`(equivBitVec x).toNat = 0`). -/
theorem remainder_word (T : ℕ) (x : BitString k) :
    equivBitVec (remainder T x) =
      BitVec.ofNat k (if (equivBitVec x).toNat = 0 then 0 else T % (equivBitVec x).toNat) :=
  equivBitVec_getLsbD _

/-- When `r` encodes `T % a.toNat` for positive `a`, `addResidue a b r` encodes
`advance a.toNat b.toNat T`. -/
theorem addResidue_spec (a b r : BitVec k) (T : ℕ)
    (hr : 0 < a.toNat → r.toNat = T % a.toNat) :
    addResidue a b r = BitVec.ofNat k (advance a.toNat b.toNat T) := by
  by_cases h : b.toNat < a.toNat
  · have ha : 0 < a.toNat := by omega
    apply BitVec.eq_of_toNat_eq
    rw [toNat_addResidue a b r h ((hr ha).symm ▸ Nat.mod_lt _ ha), hr ha]
    simp [advance, ha, h, Nat.add_mod_mod, Nat.mod_eq_of_lt ((Nat.mod_lt _ ha).trans a.isLt)]
  · simp [addResidue, BitVec.ult, h, advance]

/-- The counter-state bits of `power T` on modulus `x` and initial state `0` are
`remainder T x`. -/
private theorem power_pack_zero (T : ℕ) (x : BitString k) (i : Fin k) :
    power T (pack (equivBitVec x) 0) (Fin.natAdd k i) = remainder T x i := by
  by_cases hz : (equivBitVec x).toNat = 0 <;>
    simp [power, advance, remainder, hz, pos_iff_ne_zero]

/-- A circuit for `power T` yields a circuit for `remainder T` with at most one extra gate. -/
theorem remainder_of_power (T : ℕ) (c : Circuit signature (k + k) (k + k))
    (hc : c.Computes interpretation (power T)) :
    ∃ out : Circuit signature k k,
      out.Computes interpretation (remainder T) ∧ out.size ≤ c.size + 1 := by
  let init (x : BitString k) := pack (equivBitVec x) (0 : BitVec k)
  have h := (Synthesis.const (s := inputs k) false).trans
    (Synthesis.circuit c (fun i x => init x i) fun i => Fin.addCases
      (fun i => Or.inl ⟨i, funext fun x => by simp [init]⟩)
      (fun _ => Or.inr (funext fun x => by simp [init])) i)
  refine (h.mono .rfl ?_ (by omega)).exists_circuit_outputs
  exact fun _ ⟨i, h⟩ => ⟨Fin.natAdd k i,
    h ▸ funext fun x => (congrFun (hc (init x)) _).trans (power_pack_zero T x i)⟩

/-- The construction behind `power_of_remainder`: if `c`, read on the input bits `init x`, returns
the remainder of `time x` modulo `(a x).toNat`, then `100 * (k + 1)` further gates compute
`pack (a x) (advance (a x).toNat (b x).toNat (time x))`. -/
private theorem exists_pack_advance {n m : ℕ} (a b : BitString n → BitVec k)
    (time : BitString n → ℕ) (init : BitString n → BitString m) (c : Circuit signature m k)
    (ha : wordWires a ⊆ inputs n) (hb : wordWires b ⊆ inputs n)
    (hinit : ∀ i, (fun x => init x i) ∈ inputs n)
    (hc : ∀ x, equivBitVec (c.eval interpretation (init x)) =
      BitVec.ofNat k (if (a x).toNat = 0 then 0 else time x % (a x).toNat))
    (f : BitString n → BitString (k + k))
    (hf : ∀ x, f x = pack (a x) (BitVec.ofNat k (advance (a x).toNat (b x).toNat (time x)))) :
    ∃ out : Circuit signature n (k + k),
      out.Computes interpretation f ∧ out.size ≤ c.size + 100 * (k + 1) := by
  let r x := equivBitVec (c.eval interpretation (init x))
  let s := inputs n ∪ wires (fun x => c.eval interpretation (init x))
  have h := (Synthesis.of_subset (I := interpretation) Set.Subset.rfl).union
    ((Synthesis.circuit c (fun i x => init x i) hinit).trans
      (synthesis_addResidue s a b r (ha.trans Set.subset_union_left)
        (hb.trans Set.subset_union_left) fun _ ⟨i, h⟩ =>
          Or.inr ⟨i, h ▸ funext fun _ => (getLsbD_equivBitVec _ _).symm⟩))
  refine (h.mono .rfl ?_ (by omega)).exists_circuit_outputs
  rintro _ ⟨i, rfl⟩
  refine Fin.addCases (fun i => Or.inl (by simpa [hf] using ha ⟨i, rfl⟩))
    (fun i => Or.inr ⟨i, funext fun x => ?_⟩) i
  have hspec := addResidue_spec (a x) (b x) (r x) (time x) fun hp => by
    simp [r, hc x, Nat.ne_of_gt hp, Nat.mod_eq_of_lt ((Nat.mod_lt _ hp).trans (a x).isLt)]
  simp [hspec, hf]

/-- A circuit for `remainder T` yields a circuit for `power T` with at most `100 * (k + 1)` extra
gates. -/
theorem power_of_remainder (T : ℕ) (c : Circuit signature k k)
    (hc : c.Computes interpretation (remainder T)) :
    ∃ out : Circuit signature (k + k) (k + k),
      out.Computes interpretation (power T) ∧ out.size ≤ c.size + 100 * (k + 1) :=
  exists_pack_advance leftWord rightWord (fun _ => T) (fun x i => x (Fin.castAdd k i)) c
    (fun _ ⟨i, h⟩ => ⟨Fin.castAdd k i, h ▸ funext fun x => by simp [leftWord]⟩)
    (fun _ ⟨i, h⟩ => ⟨Fin.natAdd k i, h ▸ funext fun x => by simp [rightWord]⟩)
    (fun i => ⟨Fin.castAdd k i, rfl⟩)
    (fun x => (congrArg equivBitVec (hc _)).trans (remainder_word _ _)) _ fun _ => rfl

/-! ### Short-exponent upper bounds and exponent-length lower bounds -/

/-- Hardwiring `m` numerator bits into `bounded_modulus_remainder` and masking modulus zero gives a
circuit for `remainder T` of size linear in `m * (k + 1)`. -/
theorem short_remainder_circuit (k m T : ℕ) (hT : T < 2 ^ m) :
    ∃ out : Circuit signature k k,
      out.Computes interpretation (remainder T) ∧
      out.size ≤ m * (51 * (k + 1) + 4) + 10 * (k + 1) := by
  obtain ⟨rem, hrem, hsize⟩ := bounded_modulus_remainder m k
  let s := inputs k ∪ ({fun _ => false, fun _ => true} : Set (BooleanFunction k))
  have hc (b : Bool) : (fun _ : BitString k => b) ∈ s := by cases b <;> simp [s]
  let init (x : BitString k) := Fin.append (fun i : Fin m => (BitVec.ofNat m T).getLsbD i.val) x
  let r x := equivBitVec (rem.eval interpretation (init x))
  refine ((((Synthesis.const false).union (Synthesis.const true)).trans
    (((Synthesis.circuit (I := interpretation) (s := s) rem (fun i x => init x i) fun i =>
        Fin.addCases (fun i => by simpa [init] using hc _)
          (fun i => Or.inl ⟨i, funext fun x => by simp [init]⟩) i).union
      (Synthesis.word_eq_const (s := s) (fun x : BitString k => equivBitVec x)
        (fun i => Or.inl ⟨i, funext fun _ => (getLsbD_equivBitVec _ _).symm⟩) 0)).trans
      (Synthesis.word_mux
        (s := s ∪ (wires (fun x => rem.eval interpretation (init x)) ∪
          {fun x => decide (equivBitVec x = (0 : BitVec k))}))
        (fun _ => 0) r (fun x => decide (equivBitVec x = (0 : BitVec k))) (Or.inr (Or.inr rfl))
        (fun _ => Or.inl (hc _))
        (fun i => Or.inr (Or.inl ⟨i, funext fun _ => by simp [r]⟩))))).mono
    .rfl ?_ (by nlinarith)).exists_circuit_outputs
  rintro _ ⟨i, rfl⟩
  refine ⟨i, funext fun x => ?_⟩
  dsimp only
  rw [← getLsbD_equivBitVec (remainder T x) i, remainder_word]
  by_cases h0 : (equivBitVec x).toNat = 0
  · simp [show equivBitVec x = 0 by grind]
  · have hp : 0 < (equivBitVec x).toNat := Nat.pos_of_ne_zero h0
    have hspec : (r x).toNat = T % (equivBitVec x).toNat := by
      simpa only [r, init, Fin.append_right, Fin.append_left, equivBitVec_getLsbD,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT] using
        hrem (init x) (by simpa only [init, Fin.append_right] using hp)
    have heq : r x = BitVec.ofNat k (T % (equivBitVec x).toNat) := BitVec.eq_of_toNat_eq <| by
      rw [hspec, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ((Nat.mod_lt _ hp).trans (equivBitVec x).isLt)]
    simp [← BitVec.toNat_inj, h0, heq]

/-- A fixed exponent `T < 2 ^ m` gives a circuit for `power T` of size at most
`110 * (m + 1) * (k + 1)`. -/
theorem short_power_circuit (k m T : ℕ) (hT : T < 2 ^ m) :
    ∃ out : Circuit signature (k + k) (k + k),
      out.Computes interpretation (power T) ∧
      out.size ≤ 110 * (m + 1) * (k + 1) := by
  obtain ⟨rem, hr, hs⟩ := short_remainder_circuit k m T hT
  obtain ⟨out, ho, hb⟩ := power_of_remainder T rem hr
  exact ⟨out, ho, by nlinarith⟩

/-- Any exponent whose counter power requires more than `lowerBudget k` gates needs
`lowerBudget k < 110 * (m + 1) * (k + 1)`. -/
theorem hard_power_requires_long_exponent (k m T : ℕ) (hT : T < 2 ^ m)
    (hard : ∀ c : Circuit signature (k + k) (k + k),
      c.Computes interpretation (power T) → lowerBudget k < c.size) :
    lowerBudget k < 110 * (m + 1) * (k + 1) :=
  let ⟨out, ho, hs⟩ := short_power_circuit k m T hT
  (hard out ho).trans_le hs

/-- Explicit exponential lower bound on the binary length `m` of any hard exponent `T < 2 ^ m`. -/
theorem hard_power_exponent_capacity (k m T : ℕ) (hT : T < 2 ^ m)
    (hard : ∀ c : Circuit signature (k + k) (k + k),
      c.Computes interpretation (power T) → lowerBudget k < c.size) :
    2 ^ k < 112640 * (m + 1) * (k + 1) ^ 2 := by
  nlinarith [(Nat.div_lt_iff_lt_mul (by positivity)).mp
    (hard_power_requires_long_exponent k m T hT hard)]

end ModulusCounter

/-! ### Remainder helpers and variable-time equivalence -/

variable {k : ℕ}

/-- Pack a `k`-bit modulus `x` with initial counter state `0`. -/
def counterInput (x : BitString k) : BitString (k + k) :=
  ModulusCounter.pack (equivBitVec x) 0

/-- The modulus word of `counterInput x` has natural value `(equivBitVec x).toNat`. -/
@[simp] theorem counterInput_modulus_toNat (x : BitString k) :
    (ModulusCounter.leftWord (counterInput x)).toNat = (equivBitVec x).toNat := by
  simp [counterInput]

/-- The initial counter state word of `counterInput x` has natural value `0`. -/
@[simp] theorem counterInput_state_toNat (x : BitString k) :
    (ModulusCounter.rightWord (counterInput x)).toNat = 0 := by
  simp [counterInput]

/-- Computing `ModulusCounter.power T` and computing `ModulusCounter.remainder T` are equivalent up
to linear additive overhead. -/
theorem counter_powers_compute_remainders (k T : ℕ) :
    (∀ c : Circuit signature (k + k) (k + k),
      c.Computes interpretation (ModulusCounter.power T) →
      ∃ out : Circuit signature k k,
        out.Computes interpretation (ModulusCounter.remainder T) ∧ out.size ≤ c.size + 1) ∧
    (∀ c : Circuit signature k k,
      c.Computes interpretation (ModulusCounter.remainder T) →
      ∃ out : Circuit signature (k + k) (k + k),
        out.Computes interpretation (ModulusCounter.power T) ∧
          out.size ≤ c.size + 100 * (k + 1)) :=
  ⟨ModulusCounter.remainder_of_power T, ModulusCounter.power_of_remainder T⟩

/-- Two-input remainder function on `m` numerator bits followed by `k` modulus bits, returning `0`
when the modulus is `0`. -/
def inputTimeRemainder (m k : ℕ) (x : BitString (m + k)) : BitString k :=
  ModulusCounter.remainder
    (equivBitVec fun j : Fin m => x (Fin.castAdd k j)).toNat
    (fun i : Fin k => x (Fin.natAdd m i))

/-- Variable-time iteration of `counterStep k` for an `m`-bit input time is equivalent up to
`O(k)` gates to computing the `m`-bit remainder `inputTimeRemainder m k`. -/
theorem variable_time_counter_iff_remainder (m k : ℕ) :
    (∀ c : Circuit signature ((k + k) + m) (k + k),
      c.Computes interpretation (inputTimeIterate (counterStep k) m) →
      ∃ out : Circuit signature (m + k) k,
        out.Computes interpretation (inputTimeRemainder m k) ∧ out.size ≤ c.size + 1) ∧
    (∀ c : Circuit signature (m + k) k,
      c.Computes interpretation (inputTimeRemainder m k) →
      ∃ out : Circuit signature ((k + k) + m) (k + k),
        out.Computes interpretation (inputTimeIterate (counterStep k) m) ∧
          out.size ≤ c.size + 100 * (k + 1)) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · let init (x : BitString (m + k)) := Fin.append
      (counterInput fun i : Fin k => x (Fin.natAdd m i)) (fun j : Fin m => x (Fin.castAdd k j))
    refine (((Synthesis.const (s := inputs (m + k)) false).trans
      (Synthesis.circuit c (fun i x => init x i) fun i => Fin.addCases
        (fun i => Fin.addCases
          (fun i => Or.inl ⟨Fin.natAdd m i, funext fun x => by simp [init, counterInput]⟩)
          (fun _ => Or.inr (funext fun x => by simp [init, counterInput])) i)
        (fun j => Or.inl ⟨Fin.castAdd k j, funext fun x => by
          simp only [init, Fin.append_right]⟩) i)).mono .rfl ?_ (by omega)).exists_circuit_outputs
    exact fun _ ⟨i, h⟩ => ⟨Fin.natAdd k i, h ▸ funext fun x =>
      (congrFun (hc (init x)) _).trans <| by
        simpa only [inputTimeIterate, inputTimeRemainder, init, Fin.append_right, Fin.append_left,
          counterInput, counterStep, ModulusCounter.iterate_power] using
          ModulusCounter.power_pack_zero _ _ i⟩
  · let init (x : BitString ((k + k) + m)) := Fin.append
      (fun j : Fin m => x (Fin.natAdd (k + k) j))
      (fun i : Fin k => x (Fin.castAdd m (Fin.castAdd k i)))
    exact ModulusCounter.exists_pack_advance
      (fun x => ModulusCounter.leftWord fun i => x (Fin.castAdd m i))
      (fun x => ModulusCounter.rightWord fun i => x (Fin.castAdd m i))
      (fun x => (equivBitVec fun j : Fin m => x (Fin.natAdd (k + k) j)).toNat) init c
      (fun _ ⟨i, h⟩ => ⟨Fin.castAdd m (Fin.castAdd k i),
        h ▸ funext fun _ => by simp only [ModulusCounter.leftWord, getLsbD_equivBitVec]⟩)
      (fun _ ⟨i, h⟩ => ⟨Fin.castAdd m (Fin.natAdd k i),
        h ▸ funext fun _ => by simp only [ModulusCounter.rightWord, getLsbD_equivBitVec]⟩)
      (fun i => Fin.addCases
        (fun j => ⟨Fin.natAdd (k + k) j, funext fun x => by simp [init]⟩)
        (fun i => ⟨Fin.castAdd m (Fin.castAdd k i), funext fun x => by simp [init]⟩) i)
      (fun x => by
        simp only [hc (init x), inputTimeRemainder, ModulusCounter.remainder_word,
          ModulusCounter.leftWord, init, Fin.append_left, Fin.append_right]
        rfl) _
      (fun _ => by
        simp [inputTimeIterate, counterStep, ModulusCounter.iterate_power, ModulusCounter.power])

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Worst-case and typical-power exponential lower bounds -/

section

namespace Cslib.Circuits.Boolean.Iteration

open Cslib.Circuits Cslib.Circuits.Boolean

variable {k : ℕ}

/-! ### Worst-case and typical-power lower bounds -/

/-- All powers `ModulusCounter.power T` for `T < M` with `M ≤ ModulusCounter.period k` are
pairwise distinct. -/
theorem distinct_counter_powers_up_to {M : ℕ} (hM : M ≤ ModulusCounter.period k) :
    Function.Injective (fun T : Fin M => ModulusCounter.power (k := k) T.val) :=
  fun S T h => Fin.ext <| congrArg (Fin.val (n := ModulusCounter.period k)) <|
    ModulusCounter.powers_injective (a₁ := ⟨S.val, S.isLt.trans_le hM⟩)
      (a₂ := ⟨T.val, T.isLt.trans_le hM⟩) h

/-- If `signature.orderedBudget (k + k) (k + k) q < M` and `M ≤ ModulusCounter.period k`, some
exponent `T < M` requires more than `q` gates. -/
theorem exists_hard_counter_power_up_to {M q : ℕ} (hM : M ≤ ModulusCounter.period k)
    (large : signature.orderedBudget (k + k) (k + k) q < M) :
    ∃ T < M, ∀ out : Circuit signature (k + k) (k + k),
      out.Computes interpretation (ModulusCounter.power (k := k) T) → q < out.size := by
  classical
  obtain ⟨_, ht, hh⟩ := Circuit.exists_hard_in_family (G := q) interpretation
    (Finset.univ.image fun T : Fin M => ModulusCounter.power (k := k) T.val)
    (by simpa [Finset.card_image_of_injective _ (distinct_counter_powers_up_to hM)] using large)
  obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨T.val, T.isLt, fun out hcomp => not_le.mp fun hn => hh out hn hcomp⟩

/-- The De Morgan description budget for `lowerBudget k` gates is strictly smaller than
`ModulusCounter.period k` for `k ≥ 64`. -/
theorem description_budget_lt_period (k : ℕ) (hk : 64 ≤ k) :
    signature.orderedBudget (k + k) (k + k) (lowerBudget k) < ModulusCounter.period k := by
  have hb := boolean_orderedBudget_le_pow (k + k) (k + k) (lowerBudget k) (k + 2)
    (lowerBudget_wire_bound k hk)
  have hp := Nat.pow_lt_pow_right (a := 2) (by decide) (lowerBudget_description_exponent k hk)
  have hl := Chebyshev.two_pow_le_mul_lcmUpto (2 ^ k - 1)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at hl
  rw [pow_add] at hp
  exact Nat.lt_of_mul_lt_mul_right (((Nat.mul_le_mul_right (2 ^ k) hb).trans_lt hp).trans_le
    (by simpa only [ModulusCounter.period, Nat.mul_comm] using hl))

/-- For every `k ≥ 64`, some exponent `T < ModulusCounter.period k` requires more than
`lowerBudget k` gates. -/
theorem exists_hard_counter_power (k : ℕ) (hk : 64 ≤ k) :
    ∃ T < ModulusCounter.period k,
      ∀ out : Circuit signature (k + k) (k + k),
        out.Computes interpretation (ModulusCounter.power (k := k) T) →
          lowerBudget k < out.size :=
  exists_hard_counter_power_up_to le_rfl (description_budget_lt_period k hk)

/-- **Matching exponential lower bound.** For every `k ≥ 64`, there is a bijective circuit `c` on
`2 k` bits of size at most `50 * (k + 1)` with a power `c^[T]` (`T < ModulusCounter.period k`)
requiring more than `2 ^ k / (1024 * (k + 1))` gates. -/
theorem counter_power_lower_bound (k : ℕ) (hk : 64 ≤ k) :
    ∃ c : Circuit signature (k + k) (k + k),
      c.size ≤ 50 * (k + 1) ∧ Function.Bijective (c.eval interpretation) ∧
      ∃ T < ModulusCounter.period k,
        ∀ out : Circuit signature (k + k) (k + k),
          out.Computes interpretation (c.eval interpretation)^[T] →
            2 ^ k / (1024 * (k + 1)) < out.size := by
  obtain ⟨c, hc, hs⟩ := ModulusCounter.exists_linear_circuit k
  obtain ⟨T, hT, hh⟩ := exists_hard_counter_power k hk
  refine ⟨c, by omega, (funext hc) ▸ ModulusCounter.power_bijective, T, hT, fun out hout =>
    hh out (by rwa [funext hc, ModulusCounter.iterate_power] at hout)⟩

/-- Exponents below `ModulusCounter.period k` whose power has a circuit of size at most `q`. -/
noncomputable def easyCounterPowers (k q : ℕ) : Finset (Fin (ModulusCounter.period k)) :=
  Finset.univ.filter fun T => ModulusCounter.power (k := k) T.val ∈
    Circuit.functionsAtMost interpretation (k + k) (k + k) q

/-- Exponents below `ModulusCounter.period k` whose power requires more than `q` gates. -/
noncomputable def hardCounterPowers (k q : ℕ) : Finset (Fin (ModulusCounter.period k)) :=
  Finset.univ \ easyCounterPowers k q

/-- An exponent `T < ModulusCounter.period k` belongs to `easyCounterPowers k q` iff
`ModulusCounter.power T.val` is computed by a circuit of size at most `q`. -/
theorem mem_easyCounterPowers (k q : ℕ) (T : Fin (ModulusCounter.period k)) :
    T ∈ easyCounterPowers k q ↔
      ∃ c : Circuit signature (k + k) (k + k),
        c.size ≤ q ∧ c.Computes interpretation (ModulusCounter.power T.val) := by
  classical
  simp [easyCounterPowers, Circuit.mem_functionsAtMost_iff]

private theorem easyCounterPowers_card_le (k q : ℕ) :
    (easyCounterPowers k q).card ≤ signature.orderedBudget (k + k) (k + k) q := by
  classical
  rw [← Finset.card_image_of_injective (easyCounterPowers k q) ModulusCounter.powers_injective]
  exact (Finset.card_le_card (Finset.image_subset_iff.mpr fun _ hT =>
    (Finset.mem_filter.mp hT).2)).trans (Circuit.card_functionsAtMost_le interpretation)

/-- At least `ModulusCounter.period k - signature.orderedBudget (k + k) (k + k) q` exponents below
`ModulusCounter.period k` require more than `q` gates. -/
theorem hardCounterPowers_card_ge (k q : ℕ) :
    ModulusCounter.period k - signature.orderedBudget (k + k) (k + k) q ≤
      (hardCounterPowers k q).card := by
  classical
  simpa [hardCounterPowers, Finset.card_sdiff_of_subset (Finset.subset_univ _)] using
    Nat.sub_le_sub_left (easyCounterPowers_card_le k q) (ModulusCounter.period k)

/-- **Almost every counter power is hard.** At most a `2 ^ (-2 ^ (k - 1))` fraction of exponents
below `ModulusCounter.period k` have circuits of size at most `lowerBudget k`. -/
theorem almost_all_counter_powers_hard (k : ℕ) (hk : 64 ≤ k) :
    (easyCounterPowers k (lowerBudget k)).card * 2 ^ (2 ^ (k - 1)) ≤
      ModulusCounter.period k := by
  have heasy := (easyCounterPowers_card_le k (lowerBudget k)).trans
    (boolean_orderedBudget_le_pow _ _ _ _ (lowerBudget_wire_bound k hk))
  have hl := Chebyshev.two_pow_le_mul_lcmUpto (2 ^ k - 1)
  rw [Nat.sub_add_cancel (Nat.one_le_two_pow (n := k))] at hl
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ k)
    (((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ heasy)).trans ?_).trans
      (by simpa only [ModulusCounter.period, Nat.mul_comm] using hl)) (by positivity)
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by linarith [lowerBudget_description_margin k hk])

/-- For `k ≥ 64`, more than half of the exponents below `ModulusCounter.period k` lie in
`hardCounterPowers k (lowerBudget k)`. -/
theorem counter_powers_average_complexity (k : ℕ) (hk : 64 ≤ k) :
    ModulusCounter.period k < 2 * (hardCounterPowers k (lowerBudget k)).card := by
  classical
  have hcard : (hardCounterPowers k (lowerBudget k)).card +
      (easyCounterPowers k (lowerBudget k)).card = ModulusCounter.period k := by
    simpa only [hardCounterPowers, Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (s := easyCounterPowers k (lowerBudget k))
        (Finset.subset_univ _)
  have hpow : 2 < 2 ^ (2 ^ (k - 1)) :=
    (show 2 = 2 ^ 1 from rfl) ▸ Nat.pow_lt_pow_right (by decide) (Nat.one_lt_two_pow (by omega))
  nlinarith [almost_all_counter_powers_hard k hk,
    show 0 < ModulusCounter.period k from Nat.lcmUpto_pos _]

end Cslib.Circuits.Boolean.Iteration

end
