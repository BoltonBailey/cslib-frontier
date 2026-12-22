/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Data.Code.BCHCode
import CslibFrontier.Foundations.Data.Code.BinaryBCH
import CslibFrontier.Foundations.Data.Code.BerlekampWelch.Shortening
import CslibFrontier.Foundations.Data.Code.BinaryCyclicSyndrome
import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.RoosBCHBounds
import CslibFrontier.Foundations.Data.Code.CRC
import CslibFrontier.Foundations.Data.Code.CyclicDecodingDistance
import CslibFrontier.Foundations.Data.Code.CyclicHamming
import CslibFrontier.Foundations.Data.Code.CyclicReedSolomon
import CslibFrontier.Foundations.Data.Code.ErasureDistance
import CslibFrontier.Foundations.Data.Code.GeneralizedMinimumDistance
import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Code.HammingCode
import CslibFrontier.Foundations.Data.Code.HardDecision
import CslibFrontier.Foundations.Data.Code.LinearConcatenation
import CslibFrontier.Foundations.Data.Code.ReedMuller
import CslibFrontier.Foundations.Data.Code.ReedSolomonLayout.Transmission
import CslibFrontier.Foundations.Data.Code.ShortenedReedSolomon
import CslibFrontier.Foundations.Data.Code.Singleton
import CslibFrontier.Foundations.Data.Code.SystematicCyclic
import CslibFrontier.Foundations.Data.Code.SystematicReedSolomon
import CslibFrontier.Foundations.Data.Code.Trellis.Scoring
import CslibFrontier.Foundations.Data.Code.WeightedChecks
import CslibFrontier.Foundations.Data.Code.Wozencraft
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Tests: algebraic codes

The order of systematic symbols and parity, a collision under truncation,
uniqueness with one leading zero and message recovery with odd redundancy,
the strict radius for hard decisions and the final distance test in GMD decoding,
linear concatenation over a quadratic extension, overlapping punctured Wozencraft codes,
the minimum distance of the binary repetition code, of codes with at most one word, and of
Plotkin's `(u | u + v)` code built from two repetition codes; the
Singleton and Hamming bounds on the repetition code, which meets both; the Gilbert–Varshamov
bound; the minimum distance of a Hadamard code; the size and perfection of the `[7, 4, 3]`
binary Hamming code, and the absence of a binary perfect single-error-correcting code of length
`4`; the Singleton bound on a Reed–Solomon code, which meets it; the distance and
dimension of a Reed–Solomon code over `ZMod 5`, the zero code of dimension zero, and unique
decoding below half its distance; shortening versus puncturing;
correction at the exact budget after both operations, threshold decoding after
threefold repetition, weighted recovery with
one erasure and one error over
`ZMod 5`; a ternary BCH code attaining its designed distance and the
effect of shifting its first root; the distance of a Reed–Muller code over `ZMod 3`; and a
shortened Berlekamp–Welch example over `ZMod 5`; a complete decoding over `ZMod 7`
with two errors, the largest number it corrects
at that length and dimension; and the bound of `16` words on a binary code of length `8` and
minimum distance `4`, from the Hamming bound at length `7` through the parity extension.
-/

namespace CslibFrontierTests.Code

open Cslib Cslib.Code Polynomial

instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Systematic transmission -/

private theorem orderOf_three_mod_seven : orderOf (3 : ZMod 7) = 6 :=
  (orderOf_eq_iff (by decide)).mpr ⟨by decide, by decide⟩

open Cslib.Code.SystematicCyclic in
/-- A nonbinary register distinguishes both the sign and the order of parity symbols. -/
example :
    List.ofFn (encodeTransmission 5 (![1, -1] : Fin 2 → ℤ) ![2, 3]) = [0, 2, 3, -3, 5] := by
  rw [ofFn_encodeTransmission _ _ (by decide)]
  decide +kernel

open Cslib.Code.SystematicCyclic in
/-- Retaining just the parity symbol can merge two distinct messages. -/
example : ¬ Function.Injective (encodeTransmission (k := 2) 1 (![1] : Fin 1 → ℤ)) := by
  intro h
  have he : encodeTransmission 1 (![1] : Fin 1 → ℤ) ![1, 0] =
      encodeTransmission 1 (![1] : Fin 1 → ℤ) ![0, -1] := by
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    have hp := encodeTransmission_parity (![1] : Fin 1 → ℤ) (n := 1) (k := 2)
    refine (hp ![1, 0] (by decide) 0).trans (Eq.trans ?_ (hp ![0, -1] (by decide) 0).symm)
    decide +kernel
  exact (by decide +kernel : (1 : ℤ) ≠ 0) (congrFun (h he) 0)

open Cslib.Code.SystematicCyclic in
-- Independently check the register output used by the interpolation test below.
example : encodeTransmission 6 (![6, 1, 3] : Fin 3 → ZMod 7) ![1, 2] =
    ![0, 1, 2, 5, 5, 1] := by
  apply List.ofFn_injective
  rw [ofFn_encodeTransmission _ _ (by decide)]
  decide +kernel

open Cslib.Code.BerlekampMasseyBCHForney in
/-- Three parity symbols protect two data symbols and a leading zero.
The first data symbol is corrupted. The decoder uses only the first two roots. -/
example :
    bmForneyDecode (fun i : Fin 6 => (3 : ZMod 7) ^ i.rev.val) 1 1 ![0, 4, 2, 5, 5, 1] ∘
      (fun i : Fin 2 => (⟨1 + i.val, by omega⟩ : Fin 6)) = ![1, 2] := by
  refine SystematicReedSolomon.bmForneyDecode_message orderOf_three_mod_seven.ge ![1, 2]
    (by decide : 2 * 1 ≤ 3) (by decide) ?_
  have enc : SystematicReedSolomon.encode 6 (3 : ZMod 7) 3 ![1, 2] =
      ![0, 1, 2, 5, 5, 1] := by
    rw [SystematicReedSolomon.encode_eq_iff (Or.inr orderOf_three_mod_seven) _ (by decide)]
    refine ⟨?_, by decide, by decide⟩
    apply (mem_reedSolomon_iff_syndromes_of_pow_eq_one (r := 3)
      (by decide +kernel) (by decide +kernel) _).mpr
    decide +kernel
  rw [enc]
  decide +kernel

-- The empty word imposes no order condition, even for the element of order one.
example : SystematicReedSolomon.encode 0 (1 : ZMod 7) 0 ![] = ![] := by
  rw [SystematicReedSolomon.encode_eq_iff (Or.inl rfl) _ le_rfl]
  refine ⟨?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  rw [Subsingleton.elim (![] : Fin 0 → ZMod 7) 0]
  exact Submodule.zero_mem _

-- Seven positions exceed the period six. One erasure leaves an allowance of one
-- error for the first candidate when the second matches all remaining positions.
example (a b : Fin 1 → ZMod 7) (w : Fin 7 → ZMod 7)
    (ha : (disagreementsOutside {5} w (SystematicReedSolomon.encode 7 3 2 a)).card ≤ 1)
    (hb : (disagreementsOutside {5} w (SystematicReedSolomon.encode 7 3 2 b)).card = 0) :
    a = b := by
  apply SystematicReedSolomon.eq_of_errors_and_erasures (α := 3) (r := 2)
    (by rw [orderOf_three_mod_seven]; decide) (by decide) (w := w) (E := {5})
  rw [Finset.card_singleton, hb, Nat.add_zero]
  exact Nat.add_le_add_left ha 1

/-! ### Minimum distance -/

/-- The binary repetition code of length three. -/
private def repetition : Finset (Fin 3 → Bool) := {fun _ => false, fun _ => true}

private theorem minDist_repetition : minDist (repetition : Set (Fin 3 → Bool)) = 3 := by
  refine le_antisymm ((minDist_le_hammingDist (x := fun _ => false) (y := fun _ => true)
    (by simp [repetition]) (by simp [repetition]) (by decide)).trans_eq ?_) ?_
  · rw [show hammingDist (fun _ : Fin 3 => false) (fun _ => true) = 3 by decide]
    rfl
  · rw [le_minDist_iff]
    rintro x hx y hy hxy
    simp only [repetition, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    all_goals first | exact absurd rfl hxy | (rw [show hammingDist _ _ = 3 by decide]; rfl)

/-- With one erasure the decoder recovers the missing bit or flags a single error.
Without erasures the same decoder corrects one error. -/
example :
    ∃ D : (Fin 3 → Option Bool) → Option (repetition : Set (Fin 3 → Bool)),
      let x : (repetition : Set (Fin 3 → Bool)) := ⟨fun _ => false, by simp [repetition]⟩
      D ![none, some false, some false] = some x ∧
      D ![none, some true, some false] = none ∧
      D ![some false, some true, some false] = some x := by
  obtain ⟨D, hD⟩ := exists_errorsAndErasuresDecoder (repetition : Set (Fin 3 → Bool))
    (fun ρ => 1 - ρ) (fun ρ => ρ)
  refine ⟨D, ?_⟩
  intro x
  have h (E : Finset (Fin 3)) (w : Fin 3 → Bool) := hD E w x
  rw [minDist_repetition] at h
  refine ⟨?_, ?_, ?_⟩
  · refine (congrArg D ?_).trans (h {0} ![true, false, false] (by decide) (by decide +kernel))
    funext i
    fin_cases i <;> rfl
  · refine (congrArg D ?_).trans (h {0} ![true, true, false] (by decide) (by decide +kernel))
    funext i
    fin_cases i <;> rfl
  · refine (congrArg D ?_).trans (h ∅ ![false, true, false] (by decide) (by decide +kernel))
    funext i
    fin_cases i <;> rfl

/-- At equality in the distance budget, one erasure and one error per candidate
can leave two different codewords compatible with the same observation. -/
example :
    let w : Fin 3 → Bool := ![false, true, false]
    let E : Finset (Fin 3) := {0}
    let x : Fin 3 → Bool := fun _ => false
    let y : Fin 3 → Bool := fun _ => true
    x ∈ repetition ∧ y ∈ repetition ∧ x ≠ y ∧
      (disagreementsOutside E w x).card = 1 ∧ (disagreementsOutside E w y).card = 1 ∧
      minDist (repetition : Set (Fin 3 → Bool)) = 3 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, minDist_repetition⟩


/-- Minimum distance of empty/singleton sets, Singleton and Hamming bounds on the repetition code,
the Gilbert–Varshamov bound, and the minimum distance of the Hadamard code. -/
example :
    minDist (∅ : Set (Fin 3 → Bool)) = ⊤ ∧
    minDist ({fun _ => true} : Set (Fin 3 → Bool)) = ⊤ ∧
    -- Singleton is tight: two repetition words equal 2^(3 - 3 + 1).
    repetition.card ≤ 2 ^ (3 - 3 + 1) ∧
    -- Hamming is tight: two radius-one balls, each with four words, fill all eight words.
    repetition.card * ∑ j ∈ Finset.range 2, (3).choose j * (2 - 1) ^ j ≤ 2 ^ 3 ∧
    -- Gilbert–Varshamov gives at least 8 / 4 words at length three and distance two.
    (∃ C : Finset (Fin 3 → Bool), (2 : ℕ∞) ≤ minDist (C : Set (Fin 3 → Bool)) ∧
      2 ^ 3 ≤ C.card * ∑ j ∈ Finset.range 2, (3).choose j * (2 - 1) ^ j) ∧
    minDist (Set.range (BitString.hadamardCode (ι := Fin 3))) = 4 :=
  ⟨minDist_empty,
    minDist_singleton _,
    by simpa using card_le_pow_of_le_minDist (d := 3) minDist_repetition.ge,
    by
      simpa using card_mul_sum_choose_le_of_two_mul_lt_minDist (β := fun _ : Fin 3 => Bool) (q := 2)
        (fun _ => rfl) (r := 1) (by rw [minDist_repetition]; decide),
    by
      simpa using exists_le_minDist_and_pow_le_card_mul_sum_choose (β := fun _ : Fin 3 => Bool)
        (q := 2) (fun _ => rfl) (d := 2) (by norm_num),
    by simpa using BitString.minDist_range_hadamardCode (ι := Fin 3)⟩

/-- Plotkin's `(u | u + v)` construction on two copies of the repetition code of length three gives
four words of length six at minimum distance `min (2 * 3) 3 = 3`. -/
example :
    minDist (Set.image2 (fun u v => Sum.elim u (u + v)) (repetition : Set (Fin 3 → Bool))
      repetition) = 3 := by
  have hne : (repetition : Set (Fin 3 → Bool)).Nonempty := ⟨fun _ => true, by simp [repetition]⟩
  rw [minDist_image2_sumElim_add hne hne, minDist_repetition]
  rfl

namespace HardDecision

-- Inner ties go to the first bit. Outer ties go to true.
private def inner (b : Bool) : Fin 2 → Bool := fun _ => b
private def outer (b : Bool) : Fin 4 → Bool := fun _ => b
private def vote (w : Fin 4 → Bool) : Bool := decide (2 ≤ (Finset.univ.filter fun i => w i).card)

-- One wrong bit can spoil one inner decision, which the outer decoder corrects.
example (y : Fin 4 × Fin 2 → Bool) (hy : hammingDist (concat inner (outer false)) y ≤ 1) :
    vote (fun i => y (i, 0)) = false := by
  refine hardDecision_decode_eq (inner := inner) (dec := fun w => w 0) (encode := outer)
    (d := 2) (D := 4) (y := y) ?_ ?_ ?_ ?_
  · decide +kernel
  · unfold BitString.IsNearestDecoder
    decide +kernel
  · decide +kernel
  · omega

-- Two wrong bits reach the quarter-distance boundary and both levels break ties against false.
example :
    let y : Fin 4 × Fin 2 → Bool := fun p => decide (p.1.val < 2 ∧ p.2 = 0)
    hammingDist (concat inner (outer false)) y = 2 ∧ vote (fun i => y (i, 0)) = true := by
  decide +kernel

end HardDecision

-- Problem 12.6, p. 386. Send zeros through two binary repetition codes.
-- The received word is 111 100 100 100 100. Threshold one keeps a single
-- unanimous but wrong block. Threshold two keeps all five majority decisions.
example :
    let inner := fun b : Bool => fun _ : Fin 3 => b
    let dec := fun w : Fin 3 → Bool => decide (hammingDist (inner true) w ≤ 1)
    let rep := fun b : Bool => fun _ : Fin 5 => b
    let C : Set (Fin 5 → Bool) := {w | w = rep true ∨ w = rep false}
    let outer := fun E : Finset (Fin 5) => fun w : Fin 5 → Bool =>
      rep (decide ((disagreementsOutside E w (rep true)).card <
        (disagreementsOutside E w (rep false)).card))
    let y := fun ij : Fin 5 × Fin 3 => decide (ij.1 = 0 ∨ ij.2 = 0)
    let z := fun i => dec fun j => y (i, j)
    let E := gmdErasures inner y z 1
    E.card = 4 ∧ outer E z = rep true ∧
    hammingDist (concat inner (rep true)) y = 8 ∧
    hammingDist (concat inner (rep false)) y = 7 ∧
    gmdErasures inner y z 2 = ∅ ∧ gmdDecode inner dec C outer 3 5 y = some (rep false) := by
  decide +kernel

-- A valid candidate at exactly half the product distance fails the strict test.
-- The mixed word has distance zero but fails membership.
example :
    let rep := fun b : Bool => fun _ : Fin 2 => b
    let C : Set (Fin 2 → Bool) := {w | w = rep true ∨ w = rep false}
    let mixed := fun i : Fin 2 => decide (i = 0)
    let y := concat rep mixed
    let tryWord := fun w => gmdDecode rep (fun z => z 0) C (fun _ _ => w) 2 2 y
    hammingDist (concat rep (rep false)) y = 2 ∧
      tryWord (rep false) = none ∧ tryWord mixed = none := by
  decide +kernel

/-! ### Linear concatenation over the field with four elements -/

-- Give each of two outer symbols two binary coordinates, reversing the
-- coordinate order for the second symbol.
example : ∃ enc : Fin 2 → GaloisField 2 2 →ₗ[ZMod 2] (Fin 2 → ZMod 2),
    Module.finrank (ZMod 2) (linearConcatCode enc ⊤) = 4 := by
  let e : GaloisField 2 2 ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [GaloisField.finrank 2 (by decide), Module.finrank_fin_fun])
  let enc := fun i : Fin 2 =>
    if i = 0 then e else e.trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.swap 0 1))
  refine ⟨fun i => (enc i).toLinearMap, ?_⟩
  rw [finrank_linearConcatCode (fun i => (enc i).injective), GaloisField.finrank 2 (by decide),
    finrank_top, Module.finrank_fin_fun]

/-! ### Punctured Wozencraft codes -/

-- Keep just the first of two parity bits. The same nonzero message can then
-- encode to the same word in two distinct codes.
open Wozencraft in
example :
    ∃ (e : GaloisField 2 2 ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)) (b : GaloisField 2 2),
      let enc := encode e (by decide : 1 ≤ 2)
      enc 0 1 = enc b 1 ∧ LinearMap.range (enc 0) ≠ LinearMap.range (enc b) := by
  let e : GaloisField 2 2 ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [GaloisField.finrank 2 (by decide), Module.finrank_fin_fun])
  let b := e.symm ![0, 1]
  refine ⟨e, b, ?_, (range_encode_injective e (by decide : 1 ≤ 2) (by decide)).ne ?_⟩
  · ext (i | i)
    · rfl
    · obtain rfl := Subsingleton.elim i 0
      change e (0 * 1) 0 = e (b * 1) 0
      simp [b]
  · intro h
    have := congrFun (congrArg e h) 1
    simp [b] at this

/-! ### The binary Hamming code -/

open Cslib.Code.SystematicBinary in
/-- A systematic `[5, 2, 3]` code. The first basis message shows both the parity order
and that the lower bound is attained. -/
example :
    let P : Matrix (Fin 3) (Fin 2) Bool := !![true, true; true, false; false, true]
    encode P ![true, false] = ![true, true, false, true, false] ∧
      hammingDist (encode P 0) (encode P ![true, false]) = 3 ∧
      ∀ a b, a ≠ b → 3 ≤ hammingDist (encode P a) (encode P b) := by
  intro P
  refine ⟨by decide +kernel, by decide +kernel, fun _ _ h => ?_⟩
  exact three_le_hammingDist_encode P (by decide +kernel)
    (by unfold Function.Injective; decide +kernel) h

/-- The `[7, 4, 3]` binary Hamming code has `16` words, minimum distance `3`, and is perfect: every
word of length `7` is within distance `1` of a codeword. -/
example :
    Nat.card (parityCheckCode (hammingCheckMatrix 7)) = 16 ∧
      minDist (parityCheckCode (hammingCheckMatrix 7) : Set (Fin 7 → Bool)) = 3 ∧
      ∀ y : Fin 7 → Bool, ∃ x ∈ parityCheckCode (hammingCheckMatrix 7), hammingDist x y ≤ 1 :=
  ⟨card_hammingParityCheckCode (m := 3) rfl, minDist_hammingParityCheckCode (by norm_num),
    exists_hammingDist_le_one_hammingParityCheckCode (m := 3) rfl⟩

/-- No binary code of length `4` with minimum distance at least `3` covers `Fin 4 → Bool` with its
radius-`1` balls, since `5` is not a power of `2`. -/
example : ¬ ∃ C : Set (Fin 4 → Bool), 3 ≤ minDist C ∧ ∀ y, ∃ x ∈ C, hammingDist x y ≤ 1 := by
  rw [exists_three_le_minDist_and_forall_exists_hammingDist_le_one_iff]
  rintro ⟨m, hm⟩
  have hm3 : m < 3 := by
    by_contra h
    have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases m <;> simp at hm

/-! ### Cyclic Hamming codes -/

open Cslib.Code.BerlekampMasseyBCHForney

/-- Over the binary field a generator of the order-seven group gives a `[7, 4, 3]` code. -/
example : ∃ α : GaloisField 2 3, orderOf α = 7 ∧
    minDist (cyclicCodeOfGen 7 (minpoly (ZMod 2) α) : Set (Fin 7 → ZMod 2)) = 3 ∧
    Module.finrank (ZMod 2) (cyclicCodeOfGen 7 (minpoly (ZMod 2) α)) = 4 := by
  obtain ⟨α, hα⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 2 3)ˣ)
  have ho : orderOf (α : GaloisField 2 3) = 7 := by
    rw [orderOf_units, hα, Nat.card_units, GaloisField.card _ _ (by decide)]
    decide
  have hf := GaloisField.finrank 2 (n := 3) (by decide)
  obtain ⟨_, hd, hm, _⟩ := cyclicHamming_parameters (ZMod 2)
    (by rw [hf]; decide) (by rw [hf, ZMod.card]; decide) ho (by rw [ZMod.card]; decide)
  exact ⟨α, ho, hm, by rwa [hf] at hd⟩

/-- Over the ternary field a fourth root of unity of order four fails the distance test. -/
example : ∃ α : GaloisField 3 2, orderOf α = 4 ∧
    ¬ 3 ≤ minDist (cyclicCodeOfGen 4 (minpoly (ZMod 3) α) : Set (Fin 4 → ZMod 3)) := by
  obtain ⟨β, hβ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 3 2)ˣ)
  let α : GaloisField 3 2 := ↑(β ^ 2)
  have ho : orderOf α = 4 := by
    rw [show α = _ from rfl, orderOf_units, orderOf_pow, hβ, Nat.card_units,
      GaloisField.card _ _ (by decide)]
    decide
  refine ⟨α, ho, ?_⟩
  rw [three_le_minDist_cyclicCodeOfGen_minpoly_iff (ZMod 3) (by decide) ho, ZMod.card]
  decide

/-! ### Reed–Solomon codes over `ZMod 5` -/

/-- The five points of `ZMod 5`. -/
private def points5 : Fin 5 → ZMod 5 := fun i => (i : ℕ)

private theorem points5_injective : Function.Injective points5 := by decide

private theorem minDist_rs : minDist (reedSolomon points5 2 : Set (Fin 5 → ZMod 5)) = 4 :=
  minDist_reedSolomon points5_injective (by norm_num) (by simp)

private theorem finrank_rs : Module.finrank (ZMod 5) (reedSolomon points5 2) = 2 :=
  finrank_reedSolomon points5_injective (by simp)

/-- The Reed–Solomon code is not the zero code: it contains the constant word `1`. -/
private theorem rs_ne_bot : reedSolomon points5 2 ≠ ⊥ := by
  intro h
  have h1 : (fun i => (1 : (ZMod 5)[X]).eval (points5 i)) ∈ reedSolomon points5 2 :=
    eval_mem_reedSolomon points5 (by rw [degree_one]; exact_mod_cast (by norm_num : 0 < 2))
  rw [h, Submodule.mem_bot] at h1
  exact absurd (congrFun h1 0) (by simp)

/-- **Reed–Solomon codes are maximum distance separable**: the Singleton bound holds with
equality, dimension zero is the zero code with `minDist = ⊤`, and unique decoding holds below half
the distance. -/
example {x y w : Fin 5 → ZMod 5} (hx : x ∈ reedSolomon points5 2) (hy : y ∈ reedSolomon points5 2)
    (hxw : hammingDist x w ≤ 1) (hyw : hammingDist y w ≤ 1) :
    Module.finrank (ZMod 5) (reedSolomon points5 2) + 4 = Fintype.card (Fin 5) + 1 ∧
    Module.finrank (ZMod 5) (reedSolomon points5 2) + 4 ≤ Fintype.card (Fin 5) + 1 ∧
    minDist (reedSolomon points5 0 : Set (Fin 5 → ZMod 5)) = ⊤ ∧
    x = y := by
  refine ⟨by rw [finrank_rs]; simp,
    finrank_add_le_card_add_one rs_ne_bot minDist_rs.ge,
    ?_,
    eq_of_hammingDist_le_of_two_mul_lt_minDist (by rw [minDist_rs]; decide) hx hy hxw hyw⟩
  refine minDist_eq_top_iff.2 fun u hu v hv => ?_
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.1 hu
  obtain ⟨q, hq, rfl⟩ := mem_reedSolomon.1 hv
  rw [Nat.cast_zero, Nat.WithBot.lt_zero_iff, degree_eq_bot] at hp hq
  rw [hp, hq]

open Cslib.Code.SystematicCyclic Cslib.Code.BerlekampMasseyBCHForney in
/-- The constant word survives puncturing but cannot arise by shortening. -/
example :
    (fun _ => (1 : ZMod 5)) ∈ reedSolomon (fun i : Fin 4 => (2 : ZMod 5) ^ i.val) 3 ∧
    (fun _ => (1 : ZMod 5)) ∉
      shorten (reedSolomon (fun i : Fin 4 => (2 : ZMod 5) ^ i.val) 3 : Set (Fin 4 → ZMod 5))
        (Fin.castLEEmb (show 2 ≤ 4 by decide)) := by
  constructor
  · rw [mem_reedSolomon]
    exact ⟨1, by rw [degree_one]; norm_num, by simp⟩
  have ord : orderOf (2 : ZMod 5) = 4 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm h => ?_⟩
    interval_cases m <;> decide
  have roots : ∀ j < 1, eval ((2 : ZMod 5) ^ (1 + j)) (X - C 2) = 0 := by
    intro j hj
    simp [show j = 0 by omega]
  have eq := range_encode_eq_shorten (n := 2) (k := 1) (r := 1) ord (monic_X_sub_C (2 : ZMod 5))
    (degree_X_sub_C _) roots rfl (show 2 ≤ 4 by decide)
  intro hshort
  obtain ⟨m, hm⟩ := (Set.ext_iff.mp eq (fun _ => (1 : ZMod 5))).mpr hshort
  have hc := encode_mem_cyclicCodeOfGen (monic_X_sub_C (2 : ZMod 5))
    (degree_X_sub_C _) m (show 1 + 1 ≤ 2 by decide)
  have hw := (congrArg (fun w => w ∈ cyclicCodeOfGen 2 (X - C (2 : ZMod 5))) hm).mp hc
  have h := syndrome_eq_zero_of_mem_cyclicCodeOfGen (RingHom.id (ZMod 5)) (Equiv.refl _)
    (g := X - C 2) (α := (2 : ZMod 5)) (r := 1) (by rw [eval₂_id]; simp) hw
  simp only [Fin.sum_univ_two, Equiv.refl_apply, RingHom.id_apply, one_mul, pow_one] at h
  exact (by decide : (2 : ZMod 5) ^ (0 : Fin 2).val + 2 ^ (1 : Fin 2).val ≠ 0) h

/-! ### Cyclic redundancy checks -/

/-- The octets of the ASCII string `123456789`, most significant bit first. -/
private def digits : List Bool :=
  (List.range 9).flatMap fun i => List.ofFn fun j : Fin 8 => (BitVec.ofNat 8 (0x31 + i)).getMsbD j

-- Generator `X ^ 16 + X ^ 12 + X ^ 5 + 1` with three choices of starting state and mask. The
-- values were computed independently by integer long division.
example : (CRC.mk 0x1021#16 0 0).checksum digits = 0x31c3#16 := by decide +kernel
example : (CRC.mk 0x1021#16 0xffff#16 0).checksum digits = 0x29b1#16 := by decide +kernel
example : (CRC.mk 0x1021#16 0 0xffff#16).checksum digits = 0xce3c#16 := by decide +kernel

/-- The CRC-32 of zlib reverses each octet and the check value. -/
example :
    ((CRC.mk 0x04c11db7#32 0xffffffff#32 0xffffffff#32).checksum
      ((List.range 9).flatMap fun i =>
        List.ofFn fun j : Fin 8 => (BitVec.ofNat 8 (0x31 + i)).getLsbD j)).reverse =
      0xcbf43926#32 := by decide +kernel

/-- A burst across the boundary between message and check field is rejected. -/
example (m : List Bool) (r : BitVec 16)
    (h : ∀ i, i ∉ Set.Ico m.length (m.length + 16) →
      (CRC.frame (m ++ [true]) r)[i]? =
        (CRC.frame (m ++ [false]) ((CRC.mk 0x1021#16 0 0).checksum (m ++ [false])))[i]?) :
    (CRC.mk 0x1021#16 0 0).checksum (m ++ [true]) ≠ r := fun hr => by
  have := CRC.eq_of_burst _ (by decide) (by simp) h hr
  simp at this

/-- Without a constant term in the generator, a changed message bit can go unnoticed. -/
example : (CRC.mk 0#1 0 0).checksum [true] = (CRC.mk 0#1 0 0).checksum [false] := by decide

/-- Detection needs equal lengths: one appended zero can go unnoticed. -/
example : CRC.frame [false] ((CRC.mk 1#1 0 0).checksum [false]) =
    CRC.frame [] ((CRC.mk 1#1 0 0).checksum []) ++ [false] := by decide

/-- One more bit than the width is too long a burst. For width one both `[false, false]` and
`[true, true]` pass, and they differ in two bits. -/
example :
    CRC.frame [false] ((CRC.mk 1#1 0 0).checksum [false]) = [false, false] ∧
      CRC.frame [true] ((CRC.mk 1#1 0 0).checksum [true]) = [true, true] := by decide

/-! ### Weighted parity checks -/

private def nonzero5 : Fin 4 → ZMod 5 := ![1, 2, 3, 4]

private theorem nonzero5_injective : Function.Injective nonzero5 := by decide +kernel

open Cslib.Code.BerlekampMasseyBCHForney Finset in
/-- Three weighted checks on the nonzero field elements annihilate the all-ones word.
Erase index zero, corrupt index one and use the entire budget. A unit-weight check fails. -/
example :
    let loc := nonzero5
    let c : Fin 4 → ZMod 5 := 1
    let w : Fin 4 → ZMod 5 := ![0, 2, 1, 1]
    c ∈ parityCheckCode (grsParityCheck loc loc 3) ∧
    c ∉ parityCheckCode (grsParityCheck loc 1 3) ∧
    erasureBMDecode loc 0 3 {0} (w * loc) / loc = c ∧
    syndrome (grsParityCheck loc loc 3) w 0 = 1 ∧
    erasureBMDecode loc 0 3 {0} (w * Lagrange.nodalWeight univ loc) /
      Lagrange.nodalWeight univ loc = c := by
  intro loc c w
  have hn : ∀ i, loc i ≠ 0 := by decide +kernel
  have hi : Function.Injective loc := nonzero5_injective
  have hc : c ∈ parityCheckCode (grsParityCheck loc loc 3) := by
    apply mem_parityCheckCode_grsParityCheck.mpr
    intro j hj
    interval_cases j <;> decide +kernel
  have hw : c ∉ parityCheckCode (grsParityCheck loc 1 3) := by
    intro h
    exact (by decide +kernel : (∑ i, (c * (1 : Fin 4 → ZMod 5)) i * loc i ^ (0 : ℕ)) ≠ 0)
      (mem_parityCheckCode_grsParityCheck.mp h 0 (by decide))
  have hrs : c ∈ reedSolomon loc 1 := by
    simpa only [c, eval_one, Pi.one_def] using
      (eval_mem_reedSolomon loc (p := (1 : (ZMod 5)[X])) (k := 1) (by simp))
  refine ⟨hc, hw, grs_erasureBMDecode_eq hn hi hn hc (by decide +kernel), ?_,
    reedSolomon_erasureBMDecode_eq hn hi hrs (by decide +kernel)⟩
  rw [syndrome_grsParityCheck, bchSyndromePrefix_coeff _ _ _ _ (Fin.isLt _)]
  decide +kernel

open Cslib.Code.BerlekampMasseyBCHForney in
/-- Three checks detect a change at three positions. A change at all four can go undetected. -/
example :
    let loc := nonzero5
    let w : Fin 4 → ZMod 5 := ![0, 0, 0, 4]
    hammingDist w loc = 3 ∧ bchSyndromePrefix loc 0 3 w ≠ 0 ∧
      hammingDist 0 loc = 4 ∧ bchSyndromePrefix loc 0 3 0 = bchSyndromePrefix loc 0 3 loc := by
  intro loc w
  have hn : ∀ i, loc i ≠ 0 := by decide +kernel
  have hi : Function.Injective loc := nonzero5_injective
  have hc : ∀ j < 3, ∑ i, loc i * loc i ^ (0 + j) = 0 := by
    intro j hj
    interval_cases j <;> decide +kernel
  have hd : hammingDist w loc = 3 := by decide +kernel
  exact ⟨hd, (bchSyndromePrefix_eq_zero_iff hn hi hc hd.le).not.mpr (by decide +kernel),
    by decide +kernel,
    by rw [(bchSyndromePrefix_eq_zero_iff hn hi hc (w := loc) (by simp)).mpr rfl]
       simp [bchSyndromePrefix]⟩

section BinaryRoots

open Cslib Cslib.BitString Cslib.Code.BinaryCyclic

-- One root and its square cover both required exponents of the length-seven code.
example (m : BitVec 4) (hm : m ≠ 0#4) :
    3 ≤ weight (equivBitVec.symm (encode (by decide : 11 ≠ 0) m)) :=
  bch_bound_of_coset_cover (k := 4) (q := 11) (factors := [7]) (by decide : 11 ≠ 0)
    1 1 3 (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    [1] 2 (by decide +kernel) (by decide +kernel) hm

-- A single representative without its square misses the second exponent.
example : ¬ (∀ i : Fin 2, ∃ j : Fin 1, 1 + i.val ≡ 2 ^ j.val [MOD 7]) := by decide

end BinaryRoots

/-! ### A ternary BCH code -/

/-- The word (1, 2) attains distance two from zero when the first root is 1.
Changing the first root to −1 excludes this word. -/
example :
    (![1, 2] : Fin 2 → ZMod 3) ∈ bchCode (ZMod 3) 2 (-1 : ZMod 3) 0 2 ∧
    (![1, 2] : Fin 2 → ZMod 3) ∉ bchCode (ZMod 3) 2 (-1 : ZMod 3) 1 2 ∧
    minDist (bchCode (ZMod 3) 2 (-1 : ZMod 3) 0 2 : Set (Fin 2 → ZMod 3)) = 2 := by
  have ho : orderOf (-1 : ZMod 3) = 2 := by
    rw [orderOf_neg_one, ringChar.eq (ZMod 3) 3, ite_eq_right (by decide)]
  have hi : Function.Injective (fun i : Fin 2 => (-1 : ZMod 3) ^ i.val) := by
    unfold Function.Injective
    decide
  have hp : ∀ i : Fin 2, ((-1 : ZMod 3) ^ i.val) ^ 2 = 1 := by decide
  have pair : ![1, 2] ∈ bchCode (ZMod 3) 2 (-1 : ZMod 3) 0 2 ∧
      ![1, 2] ∉ bchCode (ZMod 3) 2 (-1 : ZMod 3) 1 2 := by
    rw [mem_bchCode_iff_reedSolomon _ ho, mem_bchCode_iff_reedSolomon _ ho,
      mem_reedSolomon_iff_syndromes_of_pow_eq_one hi hp,
      mem_reedSolomon_iff_syndromes_of_pow_eq_one hi hp]
    simp only [Nat.reduceSub, Nat.lt_one_iff, forall_eq, Fin.sum_univ_two,
      Algebra.algebraMap_self_apply]
    decide +kernel
  refine ⟨pair.1, pair.2, le_antisymm ?_ (le_minDist_bchCode _ ho 0 2)⟩
  refine (minDist_le_hammingDist pair.1 (Submodule.zero_mem _) (by decide)).trans_eq ?_
  rw [show hammingDist (![1, 2] : Fin 2 → ZMod 3) 0 = 2 by decide]
  rfl

/-! ### Reed–Muller codes over `ZMod 3` -/

/-- Minimum distance `(3 - 1) * 3 = 6` of the degree-1 Reed–Muller code in two variables over
`ZMod 3`, and distance `≥ 9` between distinct codewords of degree two in three variables. -/
example {f g : (Fin 3 → ZMod 3) → ZMod 3} (hf : f ∈ reedMuller (ZMod 3) 3 2)
    (hg : g ∈ reedMuller (ZMod 3) 3 2) (hfg : f ≠ g) :
    minDist (reedMuller (ZMod 3) 2 1 : Set ((Fin 2 → ZMod 3) → ZMod 3)) = 6 ∧
    9 ≤ hammingDist f g := by
  refine ⟨?_, ?_⟩
  · have := minDist_reedMuller (F := ZMod 3) (m := 1) (d := 1) (by simp [ZMod.card])
    simpa [ZMod.card] using this
  · have := card_sub_mul_pow_le_mul_hammingDist_of_mem_reedMuller hf hg hfg
    simp only [ZMod.card] at this
    omega

/-! ### A shortened Berlekamp–Welch code over `ZMod 5` -/

namespace ShortenedWelch

private def w : Fin 4 → ZMod 5 := ![0, 1, 2, 3]
private def c : Fin 5 → ZMod 5 := fun i => points5 i - 1

private theorem pad : extend (Fin.natAddEmb 1) w = ![0, 0, 1, 2, 3] := by
  funext i
  refine Fin.addCases (m := 1) (n := 4) (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    exact (extend_of_notMem (Fin.natAddEmb 1) w (by decide +kernel)).trans rfl
  · exact (extend_emb (Fin.natAddEmb 1) w j).trans (by fin_cases j <;> rfl)

private theorem decoded : berlekampWelchEval points5 1 2 (extend (Fin.natAddEmb 1) w) = some c := by
  have hc : c ∈ reedSolomon points5 2 := by
    rw [mem_reedSolomon]
    refine ⟨X - C 1, ?_, ?_⟩
    · rw [degree_X_sub_C]; norm_num
    · unfold c; simp
  apply berlekampWelchEval_eq_some_of_mem_reedSolomon points5_injective (by decide) hc
  rw [pad]
  decide +kernel

/-- The decoder returns the evaluations of `X - 1`. Its first data symbol is correct,
but the shortened coordinate is nonzero. Checking only the data would accept. -/
example :
    berlekampWelchEval points5 1 2 (extend (Fin.natAddEmb 1) w) = some c ∧ c 1 = 0 ∧ c 0 ≠ 0 ∧
      ¬ (∃ v, berlekampWelchEval points5 1 2 (extend (Fin.natAddEmb 1) w) = some v ∧
        v 0 = 0 ∧ v 1 = 0) := by
  refine ⟨decoded, by decide, by decide, ?_⟩
  have hx : extend (Fin.natAddEmb 1) (0 : Fin 4 → ZMod 5) ∈ reedSolomon points5 2 := by
    rw [← extendLinearMap_apply (ZMod 5), map_zero]
    exact Submodule.zero_mem _
  rintro ⟨v, hv, h0, h1⟩
  have bad := (berlekampWelchEval_shortened_iff (m := 1) (e := 1) (n := 4) (z := 1)
    (k := 2) points5_injective (by decide) (by decide) (by decide) hx (d := 0) (fun _ => rfl) w).mp
      ⟨v, hv, (fun j => by fin_cases j; exact h0), (fun j => by fin_cases j; exact h1)⟩
  exact (by decide +kernel : ¬ hammingDist w 0 ≤ 1) bad

end ShortenedWelch

/-! ### One known zero, one error and two punctures over `ZMod 7` -/

namespace ShortenedLayout

open Cslib.Code.BerlekampMasseyBCHForney

private def p : ReedSolomonLayout 6 1 3 := ⟨4, by decide, by decide, by decide⟩
-- One shortened symbol, three transmitted symbols and two punctures.
example : p.pad (![1, 0, 3] : Fin 3 → ℕ) = ![0, 1, 0, 3, 0, 0] := by decide +kernel

private def x (i : Fin 6) : ZMod 7 := i.val + 1
private theorem inj : Function.Injective x := by decide +kernel

private theorem kept : Function.Injective (x ∘ Fin.castLE p.length_le) :=
  inj.comp (Fin.castLE_injective p.length_le)

private def enc (m : Fin 1 → ZMod 7) (i : Fin 6) := (x i - 1) * m 0

private theorem code (m : Fin 1 → ZMod 7) : enc m ∈ reedSolomon x (6 - p.parity) := by
  refine mem_reedSolomon.mpr ⟨(X - C 1) * C (m 0), ?_, ?_⟩
  · refine lt_of_le_of_lt (degree_mul_le_of_le (degree_X_sub_C _).le degree_C_le) ?_
    change (1 : WithBot ℕ) + 0 < ↑(2 : ℕ)
    norm_num
  · unfold enc
    simp

private theorem leading (m : Fin 1 → ZMod 7) (i : Fin 6) (hi : i.val < p.zeros) :
    enc m i = 0 := by
  change i.val < 1 at hi
  have : i = 0 := Fin.ext (by omega)
  rw [this]
  simp [enc, x]

private theorem dataSym (m : Fin 1 → ZMod 7) (i : Fin 1) :
    p.project (enc m) (Fin.castLE p.data_le i) = m i := by
  fin_cases i
  change ((2 : ZMod 7) - 1) * m 0 = m 0
  rw [show (2 : ZMod 7) - 1 = 1 by decide, one_mul]

example : minDist (Set.range (fun m => p.project (enc m))) = 3 := by
  exact p.minDist_project kept (by decide) code leading dataSym

private def received : Fin 3 → ZMod 7 := ![1, 0, 3]

/-- The received block differs from the zero message in two positions. -/
example : ¬ p.Decoded x received 0 := by
  rw [p.decoded_iff kept (code 0) (leading 0) (dataSym 0)]
  decide +kernel

/-- The transmitted block for message one is `[1, 2, 3]`. The middle error and the two
punctured parity symbols use all four checks of the full code. -/
example : p.Decoded x received 1 ∧
    erasureBMDecode x 1 p.parity (p.erasures ∅) (p.pad received) = enc 1 := by
  refine ⟨(p.decoded_iff kept (code 1) (leading 1) (dataSym 1) received).mpr ?_, ?_⟩
  · decide +kernel
  have checks := (mem_reedSolomon_iff_syndromes_of_pow_eq_one (r := p.parity)
    inj (by decide +kernel) _).mp (code 1)
  exact p.erasureBMDecode_project (by decide +kernel) inj checks (leading 1) (by decide +kernel)

-- The executable encoder agrees with the same evaluation family for every message.
example (m : Fin 1 → ZMod 7) : (p.encodeVectorAt x m).get = p.project (enc m) :=
  p.encodeVectorAt_eq inj (by decide +kernel) m (code m) (leading m) (funext (dataSym m))

-- Either one unknown error or two marked erasures can use the two transmitted checks.
run_cmd do
  unless p.encodeVectorAt x ![1] = #v[1, 2, 3] do
    throwError "unexpected parity symbols"
  unless p.decodeVectorAt x ∅ received = some ![1] do
    throwError "one unknown error should be corrected"
  unless p.decodeVectorAt x {0, 1} ![2, 5, 3] = some ![1] do
    throwError "two marked erasures should be corrected"
  unless p.decodeVectorAt x {0, 1, 2} ![1, 2, 3] = none do
    throwError "three erasures exceed the budget even on a correct word"

-- The first unanimous block is wrong. At threshold two the outer decoder
-- can correct it. Four of nine symbols differ from the transmitted word.
private def repeatThree (a : ZMod 7) : Fin 3 → ZMod 7 := fun _ => a

private def majority (w : Fin 3 → ZMod 7) : ZMod 7 :=
  if w 1 = w 2 then w 1 else w 0

private def blocks (ij : Fin 3 × Fin 3) : ZMod 7 :=
  ![![0, 0, 0], ![2, 2, 0], ![3, 3, 3]] ij.1 ij.2

run_cmd do
  unless p.decodeConcatVectorAt x repeatThree majority 3 blocks = some ![1] do
    throwError "the last threshold should recover the message"
  unless p.decodeConcatVectorAt x repeatThree majority 3 (fun ij => ij.2.val) = none do
    throwError "three distinct symbols in each block exceed the product radius"

-- The locators need not be roots of unity of order dividing the full length.
-- With one inner symbol per block, the product bound corrects one unknown error.
run_cmd do
  let q : ReedSolomonLayout 3 1 3 := ⟨2, by decide, by decide, by decide⟩
  let loc : Fin 3 → ZMod 7 := ![1, 2, 3]
  let inner := fun a : ZMod 7 => fun _ : Fin 1 => a
  let dec := fun z : Fin 1 → ZMod 7 => z 0
  unless loc 2 ^ 3 ≠ 1 ∧ q.encodeVectorAt loc ![1] = #v[1, 6, 5] do
    throwError "expected consecutive checks beyond the cube roots of unity"
  unless q.decodeConcatVectorAt loc inner dec 1 (concat inner ![0, 6, 5]) = some ![1] do
    throwError "expected correction of the first block"

-- The systematic word checked above loses its leading zero and last parity symbol.
private def shortened : ReedSolomonLayout 6 2 4 := ⟨3, by decide, by decide, by decide⟩
private def powers (i : Fin 6) : ZMod 7 := 3 ^ i.rev.val

example :
    shortened.project (SystematicReedSolomon.encode 6 (3 : ZMod 7) shortened.parity ![1, 2]) =
      ![1, 2, 5, 5] := by
  rw [← shortened.encodeVectorAt_eq_project_encode (α := 3)
    (by rw [orderOf_three_mod_seven]; decide)]
  decide +kernel

private def single (a : ZMod 7) (_ : Fin 1) := a

private theorem single_distance (a b : ZMod 7) (h : a ≠ b) :
    1 ≤ hammingDist (single a) (single b) := by
  simp [single, hammingDist, h]

private theorem single_nearest : Cslib.BitString.IsNearestDecoder single (fun w => w 0) := by
  intro w a
  have hw : single (w 0) = w := funext fun i => congrArg w (Subsingleton.elim _ i)
  rw [hw, hammingDist_self]
  exact Nat.zero_le _

-- Seven positions repeat a locator, but the three active positions are distinct.
private def padded : ReedSolomonLayout 7 1 3 := ⟨2, by decide, by decide, by decide⟩

private theorem padded_encode (m : Fin 1 → ZMod 7) :
    (padded.encodeVectorAt (fun i => 3 ^ i.rev.val) m).get =
      padded.project (SystematicReedSolomon.encode 7 3 padded.parity m) :=
  padded.encodeVectorAt_eq_project_encode (α := 3) (by rw [orderOf_three_mod_seven]; decide) m

-- One error in the last position. The mathematical search omits the known zero prefix.
example : padded.decodeConcat 3 single (fun w => w 0) 1 (concat single ![0, 0, 1]) =
    some ![0] := by
  rw [padded.decodeConcat_eq_some_iff (by rw [orderOf_three_mod_seven]; decide)
    single_distance single_nearest, ← padded_encode]
  decide +kernel

-- The vector search sees the same locator twice and fails on that input.
run_cmd do
  unless padded.decodeConcatVectorAt (fun i => 3 ^ i.rev.val) single (fun w => w 0) 1
      (concat single ![0, 0, 1]) = none do
    throwError "expected rejection with a repeated locator"

-- With all positions in one period the two threshold decoders agree even outside the radius.
example (y : Fin 4 × Fin 1 → ZMod 7) :
    shortened.decodeConcatVectorAt powers single (fun w => w 0) 1 y =
      shortened.decodeConcat 3 single (fun w => w 0) 1 y :=
  shortened.decodeConcatVectorAt_eq_decodeConcat orderOf_three_mod_seven.ge
    single_distance single_nearest y

end ShortenedLayout

namespace ConsecutiveRoots

open Cslib.Code.BerlekampMasseyBCHForney

private def c : Fin 3 → ZMod 5 := fun i => if i.val = 2 then 1 else 2
private def rx : Fin 3 → ZMod 5 := fun i => if i.val = 1 then 4 else c i.rev

/-- The nonzero polynomial has roots 1 and 2. Its three coefficients are transmitted
in descending order, with a single error in the middle. The locator period is four. -/
example : bmForneyDecode (fun i : Fin 3 => (2 : ZMod 5) ^ i.rev.val) 0 1 rx =
    fun i : Fin 3 => c i.rev := by
  have hn : orderOf (2 : ZMod 5) = 4 :=
    (orderOf_eq_iff (by decide)).mpr ⟨by decide, by decide⟩
  have roots : ∀ j < 2 * 1, eval₂ (RingHom.id (ZMod 5)) ((2 : ZMod 5) ^ (0 + j))
      (wordToPolyF c) = 0 := by
    simp only [wordToPolyF, eval₂_finsetSum, eval₂_monomial, RingHom.id_apply]
    decide
  exact bmForneyDecode_eq_of_mem_cyclicCodeOfGen_of_hammingDist_le
    (RingHom.id _) Fin.revPerm (show 3 ≤ orderOf (2 : ZMod 5) by rw [hn]; decide)
    (b := 0) (t := 1) (c := c) roots
    ((mem_cyclicCodeOfGen_iff _ _).mpr dvd_rfl) (rx := rx) (by decide)

/-- Empty words need no positive period. -/
example : Function.Injective (fun i : Fin 0 => (1 : ℕ) ^ i.val) :=
  IsPrimitiveRootOfOrder.injective_pow_fin (N := 0) ⟨pow_zero _, by simp⟩ le_rfl

end ConsecutiveRoots

/-! ### Berlekamp–Welch decoding over `ZMod 7` -/

/-- The seven points of `ZMod 7`. -/
private def points7 : Fin 7 → ZMod 7 := fun i => (i : ℕ)

private theorem points7_injective : Function.Injective points7 := by decide

/-- The values `1, 2, 5, 3, 3, 5, 2` of `X ^ 2 + 1` at the points, with errors at the points `2`
and `6`. -/
private def received : Fin 7 → ZMod 7 := ![1, 2, 0, 3, 3, 5, 4]

private theorem hammingDist_received :
    hammingDist (fun i => (X ^ 2 + 1 : (ZMod 7)[X]).eval (points7 i)) received ≤ 2 := by
  have : (fun i => (X ^ 2 + 1 : (ZMod 7)[X]).eval (points7 i)) = fun i => points7 i ^ 2 + 1 := by
    funext i
    simp
  rw [this]
  decide

private theorem degree_lt : (X ^ 2 + 1 : (ZMod 7)[X]).degree < (3 : ℕ) := by
  compute_degree!

/-- Existence of a key-equation solution and unique Berlekamp–Welch recovery of `X ^ 2 + 1` from two
errors among seven points at dimension three. -/
example :
    (∃ E Q, BerlekampWelch.IsSolution points7 received 2 3 E Q) ∧
    berlekampWelch points7 2 3 received = some (X ^ 2 + 1) :=
  ⟨BerlekampWelch.exists_isSolution degree_lt hammingDist_received,
    berlekampWelch_eq_some points7_injective (by simp) degree_lt hammingDist_received⟩

/-! ### Odd and even minimum distance -/

/-- No binary code of length `8` and minimum distance at least `4` has `17` words: deleting a
coordinate would give `17` words of length `7` at minimum distance at least `3`, beyond the Hamming
bound `2 ^ 7 / (1 + 7) = 16`. -/
example :
    ¬ ∃ D : Finset (Fin 8 → Bool),
      D.card = 17 ∧ ((4 : ℕ) : ℕ∞) ≤ minDist (D : Set (Fin 8 → Bool)) := by
  rw [← exists_card_eq_and_two_mul_add_one_le_minDist_iff 7 1 17]
  rintro ⟨C, hC, hd⟩
  have h := card_mul_sum_choose_le_of_two_mul_lt_minDist (β := fun _ : Fin 7 => Bool) (q := 2)
    (fun _ => rfl) (r := 1) (C := C) (lt_of_lt_of_le (by norm_num) hd)
  simp [hC, Finset.sum_range_succ] at h

section BinaryPolynomial

open Cslib.Code.BinaryCyclic Cslib.BitString

-- Generator X² + X + 1 repeats a single bit three times. One error is correctable.
example : Cslib.Code.TietavainenGolay.IsPerfectCode 1 (codewords (p := 7) (by decide) 1) :=
  isPerfectCode_of_weight _ (by decide +kernel) (by decide +kernel)

-- With only two repetitions, the word 01 is one flip from both encodings.
example : ∀ m : BitVec 1, weight (equivBitVec.symm
    (1#(1 + Nat.log2 3) ^^^ encode (by decide : 3 ≠ 0) m)) = 1 := by decide +kernel

-- In the repetition code, removing 001 from 110 recovers the all-ones word.
example :
    let w := 6#(1 + Nat.log2 7) ^^^ 1#(1 + Nat.log2 7)
    encode (by decide : 7 ≠ 0) (w.extractLsb' (Nat.log2 7) 1) = w :=
  (syndrome_eq_iff_encode_extract (k := 1) (by decide : 7 ≠ 0) 6 1).mp (by decide +kernel)

-- With generator 1 every word is systematic, including at message width zero.
example : encode (by decide : 1 ≠ 0) ((0#0 ^^^ 0#0).extractLsb' 0 0) = 0#0 ^^^ 0#0 :=
  (syndrome_eq_iff_encode_extract (k := 0) (by decide : 1 ≠ 0) 0 0).mp rfl

end BinaryPolynomial

namespace Viterbi

open Cslib.Code.Trellis

-- Following the cheapest first edge would cost nine. The optimum depends on the endpoint.
private def fork : List (Layer ℕ ℕ ℤ) :=
  [[⟨0, 0, 10, 0⟩, ⟨0, 1, 11, 2⟩],
   [⟨0, 0, 20, 9⟩, ⟨1, 0, 21, 1⟩, ⟨1, 1, 22, -4⟩]]

example : IsOptimal (· == 0) 0 fork ⟨[⟨0, 1, 11, 2⟩, ⟨1, 0, 21, 1⟩], 3⟩ :=
  viterbi_optimal (by decide +kernel)

example : (viterbi (fun _ => true) fork 0).map Path.cost = some (-2) := by decide +kernel

example : ¬ ∃ es, Valid (· == 2) 0 fork es :=
  viterbi_eq_none_iff.mp (by decide +kernel)

-- Skip an unreachable endpoint and choose the first of two tied parallel transitions.
example : (viterbi (· == 1) ([[⟨0, 2, 0, 0⟩, ⟨0, 1, 7, 1⟩, ⟨0, 1, 4, 1⟩]] :
    List (Layer ℕ ℕ ℕ)) 0).map Path.labels = some [7] := by decide +kernel

-- A unit delay emits the previous tag. Requiring a final false tag breaks the last tie.
private def delay : Encoder Bool Bool Bool where
  tr _ a := a
  label s _ := s

private def observe := encoderLayer [false, true] [true, false] delay
  (fun x y => if x = y then (0 : ℕ) else 1)

example : (viterbi (!·) ([true, true].map observe) false).map (fun p => (p.labels, p.cost)) =
    some ([true, false], 1) := by decide +kernel

-- Omitting the only allowed terminal tag leaves no path.
example : viterbi (!·) [encoderLayer [false, true] [true] delay (fun _ _ => (0 : ℕ)) false]
    false = none := by decide +kernel

end Viterbi

end CslibFrontierTests.Code
