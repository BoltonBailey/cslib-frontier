/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.QueryComplexity.Quantum.SpectralAdversary
import CslibFrontierTests.QuantumNayakWu

/-! Kernel-checked clients for `WeightedAdversary` and `SpectralAdversary`:
- recovery of the unweighted adversary bound via `WeightScheme.ofUnweighted`;
- Ambainis's 4-bit base function (`ambainis4`), proving `λ(f) ≤ s(f) ≤ 2 < 5/2 ≤ ADV(f)` via
  `WeightScheme.le_spectralAdversary` and `BitString.spectralSensitivity_le_sensitivity`;
- Høyer–Lee–Špalek's 6-bit Hamming-weight-3 partial function separating nonnegative and
  negative-weight adversaries (`ADV ≤ 3 < 16/5 ≤ ADV±`);
- a non-Boolean `Fin 3` output instance of `one_sub_mul_generalAdversary_le` and `generalAdversary`;
- a non-Boolean ternary (`ZMod 3`) `ValueState` relational and functional `ADV±` instance with a
  negative-entry adversary matrix (`√2 ≤ ADV±`), `0`-query impossibility, and `2`-query
  `addStep` realizations. -/

set_option linter.privateModule false

namespace CslibFrontierTests.QuantumGeneralAdversary

open Cslib Cslib.Quantum Cslib.BitString Finset Function
open CslibFrontierTests.QuantumNayakWu (count2Alg count2Init run_count2Alg)
open CslibFrontierTests.QuantumPolynomial
open scoped Matrix

private def allFin : ∀ {n : ℕ}, (Fin n → Bool) → Bool
  | 0, _ => true
  | _ + 1, p => allFin (fun i => p i.castSucc) && p (Fin.last _)

private theorem forall_of_allFin {n : ℕ} {p : Fin n → Bool} (h : allFin p = true) :
    ∀ i : Fin n, p i = true := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    simp only [allFin, Bool.and_eq_true] at h
    intro i; exact Fin.lastCases h.2 (ih h.1) i

private def sumFin : ∀ {n : ℕ}, (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

private theorem sum_eq_sumFin {n : ℕ} (f : Fin n → ℤ) : ∑ i : Fin n, f i = sumFin f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.sum_univ_castSucc, sumFin, ih]

/-! ### Unweighted adversary recovery on `readBit` -/

private def bitPair1 : Finset (BitString 1 × BitString 1) :=
  {(fun _ => true, fun _ => false)}

example : (1 - 2 * √((0 : ℝ) * (1 - 0))) * √((1 : ℕ) * (1 : ℕ)) ≤ 2 * (1 : ℕ) * √(1 : ℕ) := by
  have hL : ∀ p ∈ bitPair1, ∀ i, p.1 i ≠ p.2 i →
      #{q ∈ bitPair1 | q.1 i ≠ q.2 i ∧ q.1 = p.1} *
        #{q ∈ bitPair1 | q.1 i ≠ q.2 i ∧ q.2 = p.2} ≤ 1 := by
    intro p hp i hne
    rcases mem_singleton.1 hp with rfl
    revert i hne
    decide
  let S := WeightScheme.ofUnweighted bitPair1 1 hL
  have hW : 0 < S.weightSum := by
    simp [S, WeightScheme.weightSum, WeightScheme.ofUnweighted, bitPair1]
  have hbd := S.one_sub_mul_sqrt_le_of_load_le readBit norm_ψ₀ 1 hW
    (δ := 2 * √((0 : ℝ) * (1 - 0))) (mA := 1) (mB := 1)
    (fun p hp => norm_inner_le_two_mul_sqrt_of_measureProb (by rw [norm_run, norm_ψ₀])
      (by rw [norm_run, norm_ψ₀])
      (by
        rcases mem_singleton.1 hp with rfl
        rw [measureProb_readBit]
        simp [bitVal])
      (by
        rcases mem_singleton.1 hp with rfl
        rw [measureProb_readBit]
        simp [bitVal])
      (by norm_num))
    zero_le_one zero_le_one
    (fun x hx i => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      have hl := WeightScheme.ofUnweighted_loadFst_le hL p.1 i
      have hw : S.wtFst p.1 = 1 := by
        rw [WeightScheme.ofUnweighted_wtFst]
        rcases mem_singleton.1 hp with rfl
        rw [bitPair1, filter_singleton, ite_eq_left rfl, card_singleton, Nat.cast_one]
      simpa [S, hw] using hl)
    (fun y hy i => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
      have hl := WeightScheme.ofUnweighted_loadSnd_le hL p.2 i
      have hw : S.wtSnd p.2 = 1 := by
        rw [WeightScheme.ofUnweighted_wtSnd]
        rcases mem_singleton.1 hp with rfl
        rw [bitPair1, filter_singleton, ite_eq_left rfl, card_singleton, Nat.cast_one]
      simpa [S, hw] using hl)
  simpa only [Nat.cast_one, Real.sqrt_one, mul_one] using hbd

/-! ### Ambainis's 4-bit function: `λ(f) ≤ s(f) ≤ 2 < 5/2 ≤ ADV(f)` ([Ambainis2006], §4.3) -/

/-- Ambainis's 4-bit base function: queries `x 0` and `x 2`, then outputs `x 0 ⊕ x 1` if `x 0 = x 2`
and `x 0 ⊕ x 3` otherwise ([Ambainis2006], Section 4.3, Figure 1). -/
def ambainis4 (x : BitString 4) : Bool :=
  if x 0 == x 2 then xor (x 0) (x 1) else xor (x 0) (x 3)

/-- Boolean sensitivity indicator at coordinate `i` of `ambainis4`. -/
def sens4 (x : BitString 4) (i : Fin 4) : Bool :=
  ambainis4 (fun k => if k == i then !x k else x k) != ambainis4 x

private def dist4 (x y : BitString 4) : ℕ :=
  (x 0 != y 0).toNat + (x 1 != y 1).toNat + (x 2 != y 2).toNat + (x 3 != y 3).toNat

private def vec4 (j : Fin 16) : BitString 4 := fun i =>
  match i with
  | 0 => j.val.testBit 0 | 1 => j.val.testBit 1 | 2 => j.val.testBit 2 | 3 => j.val.testBit 3

private theorem vec4_inj : Function.Injective vec4 := by
  have hd : allFin (fun j₁ : Fin 16 => allFin (fun j₂ : Fin 16 =>
      !(allFin (fun i : Fin 4 => vec4 j₁ i == vec4 j₂ i)) || (j₁ == j₂))) = true := by decide
  intro j₁ j₂ h
  have hj := forall_of_allFin (forall_of_allFin hd j₁) j₂
  have hall : allFin (fun i : Fin 4 => vec4 j₁ i == vec4 j₂ i) = true := by
    simp [allFin, h]
  simp only [hall, Bool.not_true, Bool.false_or, beq_iff_eq] at hj
  exact hj

private theorem vec4_surj (x : BitString 4) : ∃ j : Fin 16, vec4 j = x := by
  have h : ∀ b0 b1 b2 b3 : Bool, ∃ j : Fin 16,
      vec4 j 0 = b0 ∧ vec4 j 1 = b1 ∧ vec4 j 2 = b2 ∧ vec4 j 3 = b3 := by decide
  obtain ⟨j, h0, h1, h2, h3⟩ := h (x 0) (x 1) (x 2) (x 3)
  exact ⟨j, funext fun i => by fin_cases i <;> assumption⟩

private theorem vec4_image_univ : image vec4 univ = univ :=
  eq_univ_of_forall fun x => let ⟨j, hj⟩ := vec4_surj x; mem_image.2 ⟨j, mem_univ _, hj⟩

theorem sensitivity_ambainis4_le_two : sensitivity ambainis4 ≤ 2 := by
  have hdec : allFin (fun j : Fin 16 =>
      (sens4 (vec4 j) 0).toNat + (sens4 (vec4 j) 1).toNat +
        (sens4 (vec4 j) 2).toNat + (sens4 (vec4 j) 3).toNat ≤ 2) = true := by decide
  refine Finset.sup_le fun x _ => ?_
  obtain ⟨j, rfl⟩ := vec4_surj x
  have hcongr : sensitiveCoords ambainis4 (vec4 j) =
      univ.filter (fun i => sens4 (vec4 j) i = true) := by
    ext i
    have heq : Function.update (vec4 j) i (!vec4 j i) =
        (fun k => if k == i then !vec4 j k else vec4 j k) := by
      ext k; by_cases hk : k = i <;> simp [hk]
    simp [IsSensitiveCoord, sens4, heq]
  rw [sensitivityAt, hcongr, Finset.card_filter, Fin.sum_univ_four]
  have h := of_decide_eq_true (forall_of_allFin hdec j)
  have hb (b : Bool) : (if b = true then 1 else 0) = b.toNat := by cases b <;> rfl
  simpa only [hb] using h

theorem spectralSensitivity_ambainis4_le_two : spectralSensitivity ambainis4 ≤ 2 :=
  (spectralSensitivity_le_sensitivity ambainis4).trans
    (by exact_mod_cast sensitivity_ambainis4_le_two)

/-- Boolean predicate cutting out Ambainis's 32 related `(0, 1)`-pairs for `ambainis4`. -/
def amb4PairPred (p : BitString 4 × BitString 4) : Bool :=
  (!ambainis4 p.1) && ambainis4 p.2 &&
    (allFin (fun i : Fin 4 => !(p.1 i != p.2 i) || sens4 p.1 i) ||
      allFin (fun i : Fin 4 => !(p.1 i != p.2 i) || !sens4 p.1 i))

def amb4R : Finset (BitString 4 × BitString 4) :=
  univ.filter fun p => amb4PairPred p = true

def amb4WInt (p : BitString 4 × BitString 4) : ℤ :=
  if dist4 p.1 p.2 == 1 then 3 else 2

def amb4UInt (p : BitString 4 × BitString 4) (i : Fin 4) : ℤ :=
  if dist4 p.1 p.2 == 1 then 3 else if sens4 p.1 i then 1 else 4

def amb4VInt (p : BitString 4 × BitString 4) (i : Fin 4) : ℤ :=
  if dist4 p.1 p.2 == 1 then 3 else if sens4 p.2 i then 1 else 4

noncomputable def ambainis4WeightScheme : WeightScheme (Fin 4) Bool where
  R := amb4R
  w p := (amb4WInt p : ℝ) / 3
  u p i := (amb4UInt p i : ℝ) / 3
  v p i := (amb4VInt p i : ℝ) / 3
  w_nonneg p _ := by simp only [amb4WInt]; split_ifs <;> norm_num
  u_nonneg p _ i _ := by simp only [amb4UInt]; split_ifs <;> norm_num
  v_nonneg p _ i _ := by simp only [amb4VInt]; split_ifs <;> norm_num
  sq_le p hp i hi := by
    have hd : allFin (fun j : Fin 16 =>
        ambainis4 (vec4 j) || allFin (fun k : Fin 16 =>
          !amb4PairPred (vec4 j, vec4 k) || allFin (fun i : Fin 4 =>
            !(vec4 j i != vec4 k i) ||
              decide (amb4WInt (vec4 j, vec4 k) ^ 2 ≤
                amb4UInt (vec4 j, vec4 k) i * amb4VInt (vec4 j, vec4 k) i)))) = true := by
      decide
    have hmem : amb4PairPred p = true := (mem_filter.1 hp).2
    obtain ⟨j, hj⟩ := vec4_surj p.1
    obtain ⟨k, hk⟩ := vec4_surj p.2
    have hjk : p = (vec4 j, vec4 k) := Prod.ext hj.symm hk.symm
    rw [hjk] at hmem hi ⊢
    have hj0 : ambainis4 (vec4 j) = false := by
      simp only [amb4PairPred, Bool.and_eq_true, Bool.not_eq_true'] at hmem; exact hmem.1.1
    have h1 := forall_of_allFin hd j
    simp only [hj0, Bool.false_or] at h1
    have h2 := forall_of_allFin h1 k
    simp only [hmem, Bool.not_true, Bool.false_or] at h2
    have h3 := forall_of_allFin h2 i
    simp only [bne_iff_ne.mpr hi, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h3
    have hmul : (amb4WInt (vec4 j, vec4 k) : ℝ) ^ 2 ≤
        (amb4UInt (vec4 j, vec4 k) i : ℝ) * (amb4VInt (vec4 j, vec4 k) i : ℝ) := by
      exact_mod_cast h3
    calc ((amb4WInt (vec4 j, vec4 k) : ℝ) / 3) ^ 2
        = (amb4WInt (vec4 j, vec4 k) : ℝ) ^ 2 / 9 := by ring
      _ ≤ ((amb4UInt (vec4 j, vec4 k) i : ℝ) * (amb4VInt (vec4 j, vec4 k) i : ℝ)) / 9 :=
          div_le_div_of_nonneg_right hmul (by norm_num)
      _ = ((amb4UInt (vec4 j, vec4 k) i : ℝ) / 3) * ((amb4VInt (vec4 j, vec4 k) i : ℝ) / 3) := by
          ring

private theorem amb4_sum_fst (j : Fin 16) (q : BitString 4 × BitString 4 → Prop)
    [DecidablePred q] (f : BitString 4 × BitString 4 → ℤ) :
    (∑ p ∈ amb4R with q p ∧ p.1 = vec4 j, f p) =
      sumFin fun k : Fin 16 =>
        if amb4PairPred (vec4 j, vec4 k) = true ∧ q (vec4 j, vec4 k) then
          f (vec4 j, vec4 k) else 0 := by
  rw [← sum_eq_sumFin, amb4R, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (vec4 j)]
  · rw [← vec4_image_univ, sum_image (fun _ _ _ _ hk => vec4_inj hk)]
    refine sum_congr rfl fun k _ => ?_
    by_cases hp : amb4PairPred (vec4 j, vec4 k) = true <;> by_cases hq : q (vec4 j, vec4 k) <;>
      simp [hp, hq]
  · intro a _ hax; refine sum_eq_zero fun _ _ => by simp [hax]
  · intro hx; exact absurd (mem_univ _) hx

private theorem amb4_sum_snd (k : Fin 16) (q : BitString 4 × BitString 4 → Prop)
    [DecidablePred q] (f : BitString 4 × BitString 4 → ℤ) :
    (∑ p ∈ amb4R with q p ∧ p.2 = vec4 k, f p) =
      sumFin fun j : Fin 16 =>
        if amb4PairPred (vec4 j, vec4 k) = true ∧ q (vec4 j, vec4 k) then
          f (vec4 j, vec4 k) else 0 := by
  rw [← sum_eq_sumFin, amb4R, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  rw [← vec4_image_univ, sum_image (fun _ _ _ _ hj => vec4_inj hj)]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (vec4 k)]
  · by_cases hp : amb4PairPred (vec4 j, vec4 k) = true <;> by_cases hq : q (vec4 j, vec4 k) <;>
      simp [hp, hq]
  · intro b _ hby; simp [hby]
  · intro hy; exact absurd (mem_image_of_mem vec4 (mem_univ k)) hy

/-- **Ambainis's 4-bit separation** ([Ambainis2006], Lemma 3):
`λ(ambainis4) ≤ 2 < 5/2 ≤ ADV(ambainis4)`. -/
theorem five_halves_le_spectralAdversary_ambainis4 :
    (5 / 2 : ℝ) ≤ spectralAdversary (fun _ => True) ambainis4 := by
  have hWpos : 0 < ambainis4WeightScheme.weightSum := by
    let p₀ : BitString 4 × BitString 4 := (fun _ => false, fun i => decide (i = 0))
    have hp₀ : p₀ ∈ amb4R := mem_filter.2 ⟨mem_univ _, by decide⟩
    have hw0 : (0 : ℝ) < ambainis4WeightScheme.w p₀ := by
      simp only [ambainis4WeightScheme, amb4WInt]; split_ifs <;> norm_num
    exact lt_of_lt_of_le hw0 (single_le_sum (fun q hq => ambainis4WeightScheme.w_nonneg q hq) hp₀)
  have hfst_dec : allFin (fun j : Fin 16 =>
      ambainis4 (vec4 j) || allFin (fun i : Fin 4 =>
      decide (5 * sumFin (fun k : Fin 16 =>
        if amb4PairPred (vec4 j, vec4 k) && (vec4 j i != vec4 k i) then
          amb4UInt (vec4 j, vec4 k) i else 0) ≤
        2 * sumFin (fun k : Fin 16 =>
          if amb4PairPred (vec4 j, vec4 k) then amb4WInt (vec4 j, vec4 k) else 0)))) = true := by
    decide
  have hsnd_dec : allFin (fun k : Fin 16 =>
      !ambainis4 (vec4 k) || allFin (fun i : Fin 4 =>
      decide (5 * sumFin (fun j : Fin 16 =>
        if amb4PairPred (vec4 j, vec4 k) && (vec4 j i != vec4 k i) then
          amb4VInt (vec4 j, vec4 k) i else 0) ≤
        2 * sumFin (fun j : Fin 16 =>
          if amb4PairPred (vec4 j, vec4 k) then amb4WInt (vec4 j, vec4 k) else 0)))) = true := by
    decide
  have hbd := ambainis4WeightScheme.le_spectralAdversary (P := fun _ => True) (f := ambainis4)
    hWpos
    (fun p hp => by
      have hmem := (mem_filter.1 hp).2
      simp only [amb4PairPred, Bool.and_eq_true, Bool.not_eq_true'] at hmem
      exact ⟨trivial, trivial, by rw [hmem.1.1, hmem.1.2]; decide⟩)
    (mA := 5 / 2) (mB := 5 / 2) (by norm_num) (by norm_num)
    (fun x _ i => by
      obtain ⟨j, rfl⟩ := vec4_surj x
      have hl : ambainis4WeightScheme.loadFst (vec4 j) i =
          ((∑ p ∈ amb4R with p.1 i ≠ p.2 i ∧ p.1 = vec4 j, amb4UInt p i : ℤ) : ℝ) / 3 := by
        simp only [WeightScheme.loadFst, ambainis4WeightScheme, Int.cast_sum, sum_div]
      have hw : ambainis4WeightScheme.wtFst (vec4 j) =
          ((∑ p ∈ amb4R with True ∧ p.1 = vec4 j, amb4WInt p : ℤ) : ℝ) / 3 := by
        simp only [WeightScheme.wtFst, ambainis4WeightScheme, true_and, Int.cast_sum, sum_div]
      rw [hl, hw, amb4_sum_fst, amb4_sum_fst]
      have hint : 5 * sumFin (fun k : Fin 16 =>
            if amb4PairPred (vec4 j, vec4 k) = true ∧ vec4 j i ≠ vec4 k i then
              amb4UInt (vec4 j, vec4 k) i else 0) ≤
          2 * sumFin (fun k : Fin 16 =>
            if amb4PairPred (vec4 j, vec4 k) = true ∧ True then
              amb4WInt (vec4 j, vec4 k) else 0) := by
        rcases hj : ambainis4 (vec4 j) with _ | _
        · have h' := forall_of_allFin hfst_dec j
          simp only [hj, Bool.false_or] at h'
          simpa only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_true] using
            forall_of_allFin h' i
        · have h0 (k : Fin 16) : amb4PairPred (vec4 j, vec4 k) = false := by
            simp [amb4PairPred, hj]
          simp [h0, ← sum_eq_sumFin]
      have hr : (5 : ℝ) * (sumFin (fun k : Fin 16 =>
            if amb4PairPred (vec4 j, vec4 k) = true ∧ vec4 j i ≠ vec4 k i then
              amb4UInt (vec4 j, vec4 k) i else 0) : ℤ) ≤
          2 * (sumFin (fun k : Fin 16 =>
            if amb4PairPred (vec4 j, vec4 k) = true ∧ True then
              amb4WInt (vec4 j, vec4 k) else 0) : ℤ) := by exact_mod_cast hint
      linarith)
    (fun y _ i => by
      obtain ⟨k, rfl⟩ := vec4_surj y
      have hl : ambainis4WeightScheme.loadSnd (vec4 k) i =
          ((∑ p ∈ amb4R with p.1 i ≠ p.2 i ∧ p.2 = vec4 k, amb4VInt p i : ℤ) : ℝ) / 3 := by
        simp only [WeightScheme.loadSnd, ambainis4WeightScheme, Int.cast_sum, sum_div]
      have hw : ambainis4WeightScheme.wtSnd (vec4 k) =
          ((∑ p ∈ amb4R with True ∧ p.2 = vec4 k, amb4WInt p : ℤ) : ℝ) / 3 := by
        simp only [WeightScheme.wtSnd, ambainis4WeightScheme, true_and, Int.cast_sum, sum_div]
      rw [hl, hw, amb4_sum_snd, amb4_sum_snd]
      have hint : 5 * sumFin (fun j : Fin 16 =>
            if amb4PairPred (vec4 j, vec4 k) = true ∧ vec4 j i ≠ vec4 k i then
              amb4VInt (vec4 j, vec4 k) i else 0) ≤
          2 * sumFin (fun j : Fin 16 =>
            if amb4PairPred (vec4 j, vec4 k) = true ∧ True then
              amb4WInt (vec4 j, vec4 k) else 0) := by
        rcases hk : ambainis4 (vec4 k) with _ | _
        · have h0 (j : Fin 16) : amb4PairPred (vec4 j, vec4 k) = false := by
            simp [amb4PairPred, hk]
          simp [h0, ← sum_eq_sumFin]
        · have h' := forall_of_allFin hsnd_dec k
          simp only [hk, Bool.not_true, Bool.false_or] at h'
          simpa only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_true] using
            forall_of_allFin h' i
      have hr : (5 : ℝ) * (sumFin (fun j : Fin 16 =>
            if amb4PairPred (vec4 j, vec4 k) = true ∧ vec4 j i ≠ vec4 k i then
              amb4VInt (vec4 j, vec4 k) i else 0) : ℤ) ≤
          2 * (sumFin (fun j : Fin 16 =>
            if amb4PairPred (vec4 j, vec4 k) = true ∧ True then
              amb4WInt (vec4 j, vec4 k) else 0) : ℤ) := by exact_mod_cast hint
      linarith)
  have hsqrt : √((5 / 2 : ℝ) * (5 / 2)) = 5 / 2 := by rw [← sq, Real.sqrt_sq (by norm_num)]
  rwa [hsqrt] at hbd

/-! ### Negative-weight separation `ADV ≤ 3 < 16/5 ≤ ADV±` ([HoyerLeeSpalek2007], §7.2) -/

private def bits6 (b0 b1 b2 b3 b4 b5 : Bool) : BitString 6 := fun i =>
  match i with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5

/-- The ten zero inputs of weight `3` in [HoyerLeeSpalek2007], Section 7.2. -/
def hlsZeroVec (j : Fin 10) : BitString 6 :=
  match j with
  | 0 => bits6 true true true false false false
  | 1 => bits6 false true true true false false
  | 2 => bits6 false false true true true false
  | 3 => bits6 true false false true true false
  | 4 => bits6 true true false false true false
  | 5 => bits6 true false true false false true
  | 6 => bits6 false true false true false true
  | 7 => bits6 false false true false true true
  | 8 => bits6 true false false true false true
  | 9 => bits6 false true false false true true

/-- The ten one inputs of weight `3` in [HoyerLeeSpalek2007], Section 7.2 (bitwise complements). -/
def hlsOneVec (k : Fin 10) : BitString 6 := fun i => !hlsZeroVec k i

private def wt6 (x : BitString 6) : ℕ :=
  (x 0).toNat + (x 1).toNat + (x 2).toNat + (x 3).toNat + (x 4).toNat + (x 5).toNat

private def dist6 (x y : BitString 6) : ℕ :=
  (x 0 != y 0).toNat + (x 1 != y 1).toNat + (x 2 != y 2).toNat +
    (x 3 != y 3).toNat + (x 4 != y 4).toNat + (x 5 != y 5).toNat

private theorem card_ne_fin6 (x y : BitString 6) : #{i : Fin 6 | x i ≠ y i} = dist6 x y := by
  rw [Finset.card_filter, Fin.sum_univ_six]
  have hb (a b : Bool) : (if a ≠ b then 1 else 0) = (a != b).toNat := by
    cases a <;> cases b <;> rfl
  simp only [dist6, hb]

/-- Promise on `BitString 6`: Hamming weight equals `3`. -/
def hlsPromiseBool (x : BitString 6) : Bool := wt6 x == 3

def hlsPromise (x : BitString 6) : Prop := hlsPromiseBool x = true

/-- Boolean function equal to `1` on `hlsOneVec` and `0` elsewhere ([HoyerLeeSpalek2007], §7.2). -/
def hlsFun (x : BitString 6) : Bool :=
  !allFin fun k : Fin 10 => !allFin fun i : Fin 6 => hlsOneVec k i == x i

private theorem bne_comm' (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl

private theorem hlsFun_iff (x : BitString 6) :
    hlsFun x = true ↔ ∃ k : Fin 10, hlsOneVec k = x := by
  simp only [hlsFun, Bool.not_eq_true']
  constructor
  · intro h
    by_contra hnone; push Not at hnone
    have hall : ∀ n (p : Fin n → Bool), (∀ i, p i = true) → allFin p = true := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ n ih => intro p hp; simp [allFin, ih _ (fun i => hp i.castSucc), hp (Fin.last n)]
    have ht : allFin (fun k : Fin 10 => !allFin fun i : Fin 6 => hlsOneVec k i == x i) = true :=
      hall 10 _ fun k => by
        cases heq : allFin (fun i : Fin 6 => hlsOneVec k i == x i) with
        | false => rfl
        | true =>
          exact absurd (funext fun i => beq_iff_eq.mp (forall_of_allFin heq i)) (hnone k)
    rw [ht] at h; cases h
  · rintro ⟨k, rfl⟩
    cases heq : allFin (fun k' : Fin 10 => !allFin fun i : Fin 6 => hlsOneVec k' i == hlsOneVec k i)
    · rfl
    · have hk := forall_of_allFin heq k
      simp [allFin] at hk

private theorem hls_zero_wt_dec : ∀ j : Fin 10, wt6 (hlsZeroVec j) = 3 := by
  have hd : allFin (fun j : Fin 10 => wt6 (hlsZeroVec j) == 3) = true := by decide
  exact fun j => of_decide_eq_true (forall_of_allFin hd j)

private theorem hls_one_wt_dec : ∀ k : Fin 10, wt6 (hlsOneVec k) = 3 := by
  have hd : allFin (fun k : Fin 10 => wt6 (hlsOneVec k) == 3) = true := by decide
  exact fun k => of_decide_eq_true (forall_of_allFin hd k)

private theorem hls_zero_inj : Function.Injective hlsZeroVec := by
  have hd : allFin (fun j₁ : Fin 10 => allFin (fun j₂ : Fin 10 =>
      !(allFin fun i : Fin 6 => hlsZeroVec j₁ i == hlsZeroVec j₂ i) || (j₁ == j₂))) = true := by
    decide
  intro j₁ j₂ h
  have hj := forall_of_allFin (forall_of_allFin hd j₁) j₂
  have hall : allFin (fun i : Fin 6 => hlsZeroVec j₁ i == hlsZeroVec j₂ i) = true := by
    simp [allFin, h]
  simp only [hall, Bool.not_true, Bool.false_or, beq_iff_eq] at hj
  exact hj

private theorem hls_one_inj : Function.Injective hlsOneVec := fun k₁ k₂ h =>
  hls_zero_inj (funext fun i => by
    simpa only [hlsOneVec, Bool.not_not] using congrArg Bool.not (congrFun h i))

private theorem hls_disjoint_dec (j k : Fin 10) : hlsZeroVec j ≠ hlsOneVec k := by
  have hd : allFin (fun j : Fin 10 => allFin (fun k : Fin 10 =>
      !allFin fun i : Fin 6 => hlsZeroVec j i == hlsOneVec k i)) = true := by decide
  intro h
  have hjk := forall_of_allFin (forall_of_allFin hd j) k
  simp [allFin, h] at hjk

private theorem hlsFun_zero (j : Fin 10) : hlsFun (hlsZeroVec j) = false :=
  Bool.eq_false_iff.mpr fun h =>
    let ⟨k, hk⟩ := (hlsFun_iff _).1 h; hls_disjoint_dec j k hk.symm

private theorem hlsFun_one (k : Fin 10) : hlsFun (hlsOneVec k) = true :=
  (hlsFun_iff _).2 ⟨k, rfl⟩

private theorem hls_partition_dec (x : BitString 6) (hx : hlsPromiseBool x = true) :
    (∃ j : Fin 10, hlsZeroVec j = x) ∨ (∃ k : Fin 10, hlsOneVec k = x) := by
  have h : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      wt6 (bits6 b0 b1 b2 b3 b4 b5) = 3 →
        (∃ j : Fin 10, ∀ i : Fin 6, hlsZeroVec j i = bits6 b0 b1 b2 b3 b4 b5 i) ∨
        (∃ k : Fin 10, ∀ i : Fin 6, hlsOneVec k i = bits6 b0 b1 b2 b3 b4 b5 i) := by decide
  have hx' : x = bits6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := funext fun i => by fin_cases i <;> rfl
  rw [hx'] at hx ⊢
  rcases h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (of_decide_eq_true hx) with ⟨j, hj⟩ | ⟨k, hk⟩
  · exact Or.inl ⟨j, funext hj⟩
  · exact Or.inr ⟨k, funext hk⟩

private theorem hls_dist_dec (j k : Fin 10) : 2 ≤ dist6 (hlsZeroVec j) (hlsOneVec k) := by
  have hd : allFin (fun j : Fin 10 => allFin (fun k : Fin 10 =>
      decide (2 ≤ dist6 (hlsZeroVec j) (hlsOneVec k)))) = true := by decide
  exact of_decide_eq_true (forall_of_allFin (forall_of_allFin hd j) k)

/-- Positive-weight spectral adversary upper bound `ADV(f_hw3) ≤ 3` by the Hamming-distance
barrier (`k = 2`, `N = 6`). -/
theorem spectralAdversary_hls_le_three : spectralAdversary hlsPromise hlsFun ≤ 3 := by
  have hhd : ∀ x y : BitString 6, hlsPromise x → hlsPromise y → hlsFun x ≠ hlsFun y →
      2 ≤ #{i : Fin 6 | x i ≠ y i} := by
    intro x y hx hy hne
    rw [card_ne_fin6]
    rcases hls_partition_dec x hx with ⟨j, rfl⟩ | ⟨k, rfl⟩ <;>
      rcases hls_partition_dec y hy with ⟨j', rfl⟩ | ⟨k', rfl⟩
    · exact absurd ((hlsFun_zero j).trans (hlsFun_zero j').symm) hne
    · exact hls_dist_dec j k'
    · have hswap : dist6 (hlsOneVec k) (hlsZeroVec j') = dist6 (hlsZeroVec j') (hlsOneVec k) := by
        simp only [dist6, bne_comm']
      exact hswap ▸ hls_dist_dec j' k
    · exact absurd ((hlsFun_one k).trans (hlsFun_one k').symm) hne
  have hbd := spectralAdversary_le_div_of_hammingDist_ge (by decide : 0 < 2) hhd
  rw [Fintype.card_fin] at hbd
  linarith

/-- Integer-scaled entries `(5 * Γ)[x, y]` with `(a, b, c) = (3, -1, 1) / 5` on distinguishing pairs
of Hamming weight `3` ([HoyerLeeSpalek2007], Theorem 21 rational choice). -/
def hlsPairInt (x y : BitString 6) : ℤ :=
  if hlsPromiseBool x && hlsPromiseBool y && (hlsFun x != hlsFun y) then
    let d := dist6 x y
    if d = 2 then 3 else if d = 4 then -1 else if d = 6 then 1 else 0
  else 0

private def hlsBlockVal (j k : Fin 10) : ℤ :=
  let d := dist6 (hlsZeroVec j) (hlsOneVec k)
  if d == 2 then 3 else if d == 4 then -1 else if d == 6 then 1 else 0

private theorem hlsPairInt_zero_one (j k : Fin 10) :
    hlsPairInt (hlsZeroVec j) (hlsOneVec k) = hlsBlockVal j k := by
  have hpz : hlsPromiseBool (hlsZeroVec j) = true := beq_iff_eq.mpr (hls_zero_wt_dec j)
  have hpo : hlsPromiseBool (hlsOneVec k) = true := beq_iff_eq.mpr (hls_one_wt_dec k)
  simp only [hlsPairInt, hlsBlockVal, hpz, hpo, hlsFun_zero, hlsFun_one,
    Bool.and_self, Bool.false_bne, ↓reduceIte, beq_iff_eq]

private theorem hlsBlockVal_symm (j k : Fin 10) : hlsBlockVal j k = hlsBlockVal k j := by
  have hd : dist6 (hlsZeroVec j) (hlsOneVec k) = dist6 (hlsZeroVec k) (hlsOneVec j) := by
    have hbit (a b : Bool) : (a != !b) = (b != !a) := by cases a <;> cases b <;> rfl
    simp only [dist6, hlsOneVec, hbit]
  simp only [hlsBlockVal, hd]

private def hlsDiffBlockInt (i : Fin 6) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun j k => if hlsZeroVec j i = hlsZeroVec k i then hlsBlockVal j k else 0

private theorem hlsDiffBlockInt_isSymm (i : Fin 6) : (hlsDiffBlockInt i)ᵀ = hlsDiffBlockInt i := by
  ext j k
  simp only [Matrix.transpose_apply, hlsDiffBlockInt, Matrix.of_apply, hlsBlockVal_symm k j,
    eq_comm]

private theorem hlsDiffBlockInt_tmul_row_dec (i : Fin 6) (j : Fin 10) :
    ∑ k : Fin 10, |((hlsDiffBlockInt i)ᵀ * hlsDiffBlockInt i) j k| ≤ 25 := by
  have hent : ∀ k : Fin 10, ((hlsDiffBlockInt i)ᵀ * hlsDiffBlockInt i) j k =
      if j = k then 21 else if hlsZeroVec j i = hlsZeroVec k i then 1 else 0 := by
    have hd : allFin (fun i : Fin 6 => allFin (fun j : Fin 10 => allFin (fun k : Fin 10 =>
        !(decide (j.val ≤ k.val) && (hlsZeroVec j i == hlsZeroVec k i)) ||
          (sumFin (fun l : Fin 10 =>
            if hlsZeroVec l i == hlsZeroVec j i then hlsBlockVal l j * hlsBlockVal l k
            else 0) == (if j == k then 21 else 1))))) = true := by decide
    have hupper (a b : Fin 10) (hab : a.val ≤ b.val) (hb : hlsZeroVec a i = hlsZeroVec b i) :
        ((hlsDiffBlockInt i)ᵀ * hlsDiffBlockInt i) a b = if a = b then 21 else 1 := by
      have h := forall_of_allFin (forall_of_allFin (forall_of_allFin hd i) a) b
      simp only [decide_eq_true hab, hb, beq_self_eq_true, Bool.and_self, Bool.not_true,
        Bool.false_or, beq_iff_eq] at h
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hlsDiffBlockInt, Matrix.of_apply,
        hb, sum_eq_sumFin]
      refine (congrArg sumFin (funext fun l => ?_)).trans (by simpa only [beq_iff_eq] using h)
      split_ifs <;> simp
    intro k
    by_cases hbit : hlsZeroVec j i = hlsZeroVec k i
    · simp only [hbit, ↓reduceIte]
      rcases le_total j.val k.val with hjk | hkj
      · exact hupper j k hjk hbit
      · have hsym : ((hlsDiffBlockInt i)ᵀ * hlsDiffBlockInt i) j k =
            ((hlsDiffBlockInt i)ᵀ * hlsDiffBlockInt i) k j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
        rw [hsym, hupper k j hkj hbit.symm]
        by_cases heq : j = k <;> simp [heq, eq_comm]
    · have hjne : j ≠ k := fun h => hbit (congrArg (fun u => hlsZeroVec u i) h)
      simp only [hjne, hbit, ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply,
        hlsDiffBlockInt, Matrix.of_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      cases hlj : hlsZeroVec l i <;> cases hji : hlsZeroVec j i <;> cases hki : hlsZeroVec k i <;>
        simp_all
  have h5 : allFin (fun i : Fin 6 => allFin (fun j : Fin 10 =>
      sumFin (fun k : Fin 10 => if hlsZeroVec j i == hlsZeroVec k i then 1 else 0) == 5)) = true :=
    by decide
  have hcnt : ∑ k : Fin 10, (if hlsZeroVec j i = hlsZeroVec k i then (1 : ℤ) else 0) = 5 := by
    rw [sum_eq_sumFin]
    simpa only [beq_iff_eq] using
      of_decide_eq_true (forall_of_allFin (forall_of_allFin h5 i) j)
  have hterm (k : Fin 10) :
      |((hlsDiffBlockInt i)ᵀ * hlsDiffBlockInt i) j k| =
        (if j = k then 20 else 0) + (if hlsZeroVec j i = hlsZeroVec k i then 1 else 0) := by
    rw [hent k]; split_ifs <;> simp_all
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (mem_univ j), hcnt]
  omega

noncomputable def hlsMatrix : Matrix (BitString 6) (BitString 6) ℝ :=
  Matrix.of fun x y => (hlsPairInt x y : ℝ) / 5

private theorem hlsPairInt_symm (x y : BitString 6) : hlsPairInt x y = hlsPairInt y x := by
  have hd : dist6 x y = dist6 y x := by simp only [dist6, bne_comm']
  simp only [hlsPairInt, hd, Bool.and_comm (hlsPromiseBool x), bne_comm' (hlsFun x)]

theorem hlsMatrix_isSymm : hlsMatrix.IsSymm := by
  ext x y; simp only [Matrix.transpose_apply, hlsMatrix, Matrix.of_apply, hlsPairInt_symm]

theorem hlsMatrix_isAdversary : IsAdversaryMatrix hlsPromise hlsFun hlsMatrix := by
  intro x y hne
  by_cases hcond : (hlsPromiseBool x && hlsPromiseBool y && (hlsFun x != hlsFun y)) = true
  · simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
  · rw [hlsMatrix, Matrix.of_apply, hlsPairInt, Bool.eq_false_iff.2 hcond] at hne; simp at hne

private theorem hls_disjoint : Disjoint (image hlsZeroVec univ) (image hlsOneVec univ) := by
  refine Finset.disjoint_left.2 fun x hx hy => ?_
  obtain ⟨j, _, rfl⟩ := mem_image.1 hx
  obtain ⟨k, _, hk⟩ := mem_image.1 hy
  exact hls_disjoint_dec j k hk.symm

private theorem hls_union :
    image hlsZeroVec univ ∪ image hlsOneVec univ =
      univ.filter (fun x => hlsPromiseBool x = true) := by
  ext x
  simp only [mem_union, mem_image, mem_univ, true_and, mem_filter]
  exact ⟨by rintro (⟨j, rfl⟩ | ⟨k, rfl⟩)
            · exact beq_iff_eq.mpr (hls_zero_wt_dec j)
            · exact beq_iff_eq.mpr (hls_one_wt_dec k),
    hls_partition_dec x⟩

private theorem hlsPairInt_eq_zero_of_not_one (j : Fin 10) {y : BitString 6}
    (hy : y ∉ image hlsOneVec univ) : hlsPairInt (hlsZeroVec j) y = 0 := by
  by_cases hpy : hlsPromiseBool y = true
  · rcases hls_partition_dec y hpy with ⟨j', rfl⟩ | ⟨k, rfl⟩
    · simp [hlsPairInt, hlsFun_zero]
    · exact absurd (mem_image_of_mem hlsOneVec (mem_univ k)) hy
  · simp [hlsPairInt, hpy]

private theorem hlsPairInt_eq_zero_of_not_zero (k : Fin 10) {y : BitString 6}
    (hy : y ∉ image hlsZeroVec univ) : hlsPairInt (hlsOneVec k) y = 0 := by
  by_cases hpy : hlsPromiseBool y = true
  · rcases hls_partition_dec y hpy with ⟨j, rfl⟩ | ⟨k', rfl⟩
    · exact absurd (mem_image_of_mem hlsZeroVec (mem_univ j)) hy
    · simp [hlsPairInt, hlsFun_one]
  · simp [hlsPairInt, hpy]

private theorem opNorm_toEuclideanCLM_le_one_of_int_bounds (B : Matrix (Fin 10) (Fin 10) ℤ)
    (hrow : ∀ j : Fin 10, ∑ k : Fin 10, |(Bᵀ * B) j k| ≤ 25) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun j k => (B j k : ℝ) / 5)‖ ≤ 1 := by
  have hcol (k : Fin 10) : ∑ j : Fin 10, |(Bᵀ * B) j k| ≤ 25 := by
    have hsym (j : Fin 10) : (Bᵀ * B) j k = (Bᵀ * B) k j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    simpa only [hsym] using hrow k
  let M : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun j k => (B j k : ℝ) / 5
  have hent (j k : Fin 10) : (Mᵀ * M) j k = (((Bᵀ * B) j k : ℤ) : ℝ) / 25 := by
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Int.cast_sum,
      Int.cast_mul, sum_div]
    exact sum_congr rfl fun l _ => by ring
  have hsum_le (g : Fin 10 → ℤ) (hg : ∑ x : Fin 10, |g x| ≤ 25) :
      ∑ x : Fin 10, |(g x : ℝ) / 25| ≤ 1 := by
    calc ∑ x : Fin 10, |(g x : ℝ) / 25|
        = (∑ x : Fin 10, |(g x : ℝ)|) / 25 := by
            rw [sum_div]
            exact sum_congr rfl fun x _ => by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
      _ ≤ 25 / 25 := div_le_div_of_nonneg_right (by exact_mod_cast hg) (by norm_num)
      _ = 1 := by norm_num
  have hMtM : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Mᵀ * M)‖ ≤ 1 :=
    (Matrix.opNorm_toEuclideanCLM_le_sqrt (Mᵀ * M) zero_le_one zero_le_one
      (fun j => by simpa only [hent j] using hsum_le _ (hrow j))
      (fun k => by simpa only [hent] using hsum_le _ (hcol k))).trans (by simp)
  open scoped Matrix.Norms.L2Operator in
  exact by
    have hsq : ‖M‖ ^ 2 ≤ 1 := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self M,
        Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.l2_opNorm_toEuclideanCLM (Mᵀ * M)]
      exact hMtM
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact (sq_le_one_iff₀ (norm_nonneg M)).1 hsq

theorem hlsMatrix_maxDiffNorm_le_one : maxDiffNorm hlsMatrix ≤ 1 := by
  refine (maxDiffNorm_le_iff zero_le_one).2 fun i => ?_
  let M : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun j k => (hlsDiffBlockInt i j k : ℝ) / 5
  have hM : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ 1 :=
    opNorm_toEuclideanCLM_le_one_of_int_bounds (hlsDiffBlockInt i) (hlsDiffBlockInt_tmul_row_dec i)
  have hMsym : Mᵀ = M := by
    ext j k
    simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    rw [show hlsDiffBlockInt i k j = hlsDiffBlockInt i j k from
      congrFun (congrFun (hlsDiffBlockInt_isSymm i) j) k]
  refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_).trans (by simp)
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  let vZ : EuclideanSpace ℝ (Fin 10) := WithLp.toLp 2 fun j => v.ofLp (hlsZeroVec j)
  let vO : EuclideanSpace ℝ (Fin 10) := WithLp.toLp 2 fun k => v.ofLp (hlsOneVec k)
  let A := hlsMatrix.hadamard (diffMatrix i)
  have hA_zero_row (j : Fin 10) :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A v).ofLp (hlsZeroVec j) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M vO).ofLp j := by
    change ∑ y : BitString 6, A (hlsZeroVec j) y * v.ofLp y = ∑ k : Fin 10, M j k * vO.ofLp k
    rw [← sum_subset (subset_univ (image hlsOneVec univ)) fun y _ hy => by
        simp [A, Matrix.hadamard_apply, hlsMatrix, hlsPairInt_eq_zero_of_not_one j hy],
      sum_image fun _ _ _ _ hk => hls_one_inj hk]
    refine sum_congr rfl fun k _ => ?_
    simp only [A, Matrix.hadamard_apply, diffMatrix_apply, hlsMatrix, Matrix.of_apply,
      hlsPairInt_zero_one, M, hlsDiffBlockInt, hlsOneVec, vO]
    by_cases hb : hlsZeroVec j i = hlsZeroVec k i <;> simp [hb]
  have hA_one_row (k : Fin 10) :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A v).ofLp (hlsOneVec k) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M vZ).ofLp k := by
    change ∑ y : BitString 6, A (hlsOneVec k) y * v.ofLp y = ∑ j : Fin 10, M k j * vZ.ofLp j
    rw [← sum_subset (subset_univ (image hlsZeroVec univ)) fun y _ hy => by
        simp [A, Matrix.hadamard_apply, hlsMatrix, hlsPairInt_eq_zero_of_not_zero k hy],
      sum_image fun _ _ _ _ hj => hls_zero_inj hj]
    refine sum_congr rfl fun j _ => ?_
    have hsym : hlsPairInt (hlsOneVec k) (hlsZeroVec j) = hlsBlockVal k j :=
      (hlsPairInt_symm _ _).trans ((hlsPairInt_zero_one j k).trans (hlsBlockVal_symm j k))
    simp only [A, Matrix.hadamard_apply, diffMatrix_apply, hlsMatrix, Matrix.of_apply,
      hsym, M, hlsDiffBlockInt, hlsOneVec, vZ]
    by_cases hb : hlsZeroVec k i = hlsZeroVec j i <;> simp [hb]
  have hsum_A : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M vO‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M vZ‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    rw [← sum_subset (subset_univ (image hlsZeroVec univ ∪ image hlsOneVec univ)) fun x _ hx => by
        rw [hls_union, mem_filter] at hx
        have hfalse : hlsPromiseBool x = false :=
          Bool.eq_false_iff.2 fun hb => hx ⟨mem_univ _, hb⟩
        have h0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) A v).ofLp x = 0 := by
          change ∑ y : BitString 6, A x y * v.ofLp y = 0
          exact sum_eq_zero fun y _ => by
            simp [A, Matrix.hadamard_apply, hlsMatrix, hlsPairInt, hfalse]
        simp [h0],
      sum_union hls_disjoint, sum_image (fun _ _ _ _ hj => hls_zero_inj hj),
      sum_image (fun _ _ _ _ hk => hls_one_inj hk)]
    exact congrArg₂ (· + ·) (sum_congr rfl fun j _ => by rw [hA_zero_row j])
      (sum_congr rfl fun k _ => by rw [hA_one_row k])
  have hsum_v : ‖vO‖ ^ 2 + ‖vZ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, vZ, vO]
    rw [add_comm, ← sum_image (f := fun x => v.ofLp x ^ 2) (fun _ _ _ _ hj => hls_zero_inj hj),
      ← sum_image (f := fun x => v.ofLp x ^ 2) (fun _ _ _ _ hk => hls_one_inj hk),
      ← sum_union hls_disjoint]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hle (w : EuclideanSpace ℝ (Fin 10)) :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have h1 := (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right hM (norm_nonneg w))
    simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith [hsum_A, hle vO, hle vZ, hsum_v]

theorem hlsMatrix_opNorm_ge : (16 / 5 : ℝ) ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) hlsMatrix‖ := by
  let u : EuclideanSpace ℝ (BitString 6) :=
    WithLp.toLp 2 fun x => if hlsPromiseBool x then 1 / √20 else 0
  have hcard : #(univ.filter fun x => hlsPromiseBool x = true) = 20 := by
    rw [← hls_union, card_union_of_disjoint hls_disjoint,
      card_image_of_injective _ hls_zero_inj, card_image_of_injective _ hls_one_inj]
    norm_num
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm (x : BitString 6) :
        u.ofLp x ^ 2 = if hlsPromiseBool x = true then (1 / √20 : ℝ) ^ 2 else 0 := by
      simp only [u]
      split_ifs <;> simp
    simp_rw [hterm, ← sum_filter]
    rw [sum_const, hcard, nsmul_eq_mul, one_div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hu : ‖u‖ = 1 := (sq_eq_one_iff.mp hu_sq).resolve_right (by linarith [norm_nonneg u])
  have hrow16 (j : Fin 10) : ∑ k : Fin 10, hlsBlockVal j k = 16 := by
    rw [sum_eq_sumFin]
    have hd : allFin (fun j : Fin 10 => sumFin (fun k : Fin 10 => hlsBlockVal j k) == 16) = true :=
      by decide
    exact of_decide_eq_true (forall_of_allFin hd j)
  have hsum_all : ∑ x : BitString 6, ∑ y : BitString 6, (hlsPairInt x y : ℝ) = 320 := by
    have hz_row (j : Fin 10) : ∑ y : BitString 6, (hlsPairInt (hlsZeroVec j) y : ℝ) = 16 := by
      rw [← sum_subset (subset_univ (image hlsOneVec univ)) fun y _ hy => by
          simp [hlsPairInt_eq_zero_of_not_one j hy],
        sum_image fun _ _ _ _ hk => hls_one_inj hk]
      exact_mod_cast (sum_congr rfl fun k _ => hlsPairInt_zero_one j k).trans (hrow16 j)
    have ho_row (k : Fin 10) : ∑ y : BitString 6, (hlsPairInt (hlsOneVec k) y : ℝ) = 16 := by
      rw [← sum_subset (subset_univ (image hlsZeroVec univ)) fun y _ hy => by
          simp [hlsPairInt_eq_zero_of_not_zero k hy],
        sum_image fun _ _ _ _ hj => hls_zero_inj hj]
      have heq : ∑ j : Fin 10, hlsPairInt (hlsOneVec k) (hlsZeroVec j) =
          ∑ j : Fin 10, hlsBlockVal k j :=
        sum_congr rfl fun j _ =>
          (hlsPairInt_symm _ _).trans ((hlsPairInt_zero_one j k).trans (hlsBlockVal_symm j k))
      exact_mod_cast heq.trans (hrow16 k)
    rw [← sum_subset (subset_univ (image hlsZeroVec univ ∪ image hlsOneVec univ)) fun x _ hx => by
        rw [hls_union, mem_filter] at hx
        have hf : hlsPromiseBool x = false := Bool.eq_false_iff.2 fun hb => hx ⟨mem_univ _, hb⟩
        exact sum_eq_zero fun y _ => by simp [hlsPairInt, hf],
      sum_union hls_disjoint, sum_image (fun _ _ _ _ hj => hls_zero_inj hj),
      sum_image (fun _ _ _ _ hk => hls_one_inj hk)]
    simp only [hz_row, ho_row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hray : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) hlsMatrix u) = 16 / 5 := by
    rw [Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mulVec, mul_sum, u]
    have heach (x y : BitString 6) :
        (if hlsPromiseBool x then 1 / √20 else 0) *
          (hlsMatrix x y * (if hlsPromiseBool y then 1 / √20 else 0)) =
          (hlsPairInt x y : ℝ) / 100 := by
      by_cases hx : hlsPromiseBool x = true <;> by_cases hy : hlsPromiseBool y = true
      · simp only [hx, hy, ↓reduceIte, hlsMatrix, Matrix.of_apply]
        calc (1 / √20) * (((hlsPairInt x y : ℝ) / 5) * (1 / √20))
            = (hlsPairInt x y : ℝ) / (5 * (√20 * √20)) := by ring
          _ = (hlsPairInt x y : ℝ) / 100 := by
              rw [Real.mul_self_sqrt (by norm_num)]
              norm_num
      · simp [Bool.eq_false_iff.2 hy, hlsMatrix, hlsPairInt]
      · simp [Bool.eq_false_iff.2 hx, hlsMatrix, hlsPairInt]
      · simp [Bool.eq_false_iff.2 hx, hlsMatrix, hlsPairInt]
    simp_rw [heach, ← sum_div, hsum_all]
    norm_num
  have habs := Matrix.abs_inner_toEuclideanCLM_le_opNorm hlsMatrix hu.le hu.le
  rw [hray] at habs
  norm_num at habs
  exact habs

/-- **Strict separation of nonnegative and negative-weight adversaries**
([HoyerLeeSpalek2007], §7.2): `ADV(f_hw3) ≤ 3 < 16/5 ≤ ADV±(f_hw3)`. -/
theorem sixteen_fifths_le_generalAdversary_hls :
    (16 / 5 : ℝ) ≤ generalAdversary hlsPromise hlsFun := by
  have hm_pos : 0 < maxDiffNorm hlsMatrix := (maxDiffNorm_nonneg _).lt_of_ne fun h0 => by
    have hnorm := hlsMatrix_opNorm_ge
    rw [eq_zero_of_maxDiffNorm_eq_zero hlsMatrix_isAdversary h0.symm, map_zero, norm_zero] at hnorm
    linarith
  calc (16 / 5 : ℝ) ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) hlsMatrix‖ / 1 := by
        simpa using hlsMatrix_opNorm_ge
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) hlsMatrix‖ / maxDiffNorm hlsMatrix :=
        div_le_div_of_nonneg_left (norm_nonneg _) hm_pos hlsMatrix_maxDiffNorm_le_one
    _ ≤ generalAdversary hlsPromise hlsFun :=
        le_generalAdversary hlsMatrix_isSymm hlsMatrix_isAdversary

theorem spectralAdversary_lt_generalAdversary_hls :
    spectralAdversary hlsPromise hlsFun < generalAdversary hlsPromise hlsFun :=
  lt_of_le_of_lt spectralAdversary_hls_le_three
    (lt_of_lt_of_le (by norm_num) sixteen_fifths_le_generalAdversary_hls)

/-! ### Non-Boolean finite alphabet `Fin 3` instance and relational boundary witnesses -/

def ternary1 (x : BitString 1) : Fin 3 := if x 0 then 1 else 2

def ternary1Out : Fin 3 → Finset (Fin 1 × Bool × Unit)
  | 0 => ∅ | 1 => {(0, true, ())} | 2 => {(0, false, ())}

example :
    (1 - 2 * √((0 : ℝ) * (1 - 0)) - 0) * generalAdversary (fun _ => True) ternary1 ≤ 2 * (1 : ℕ) :=
  one_sub_mul_generalAdversary_le readBit norm_ψ₀ 1 ternary1Out
    (fun a b hab => by fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide)
    le_rfl (by norm_num) fun x _ => by
      cases hx : x 0
      · have hc : ternary1Out (ternary1 x) = acceptᶜ := by
          simp only [ternary1, ternary1Out, hx]; decide
        rw [hc, measureProb_compl, norm_run, norm_ψ₀, one_pow, measureProb_readBit, hx,
          bitVal_false]
      · have ha : ternary1Out (ternary1 x) = accept := by simp [ternary1, ternary1Out, hx, accept]
        rw [ha, measureProb_readBit, hx, bitVal_true]; norm_num

/-- Surjective 2-bit function into `Fin 3` (`00 ↦ 0, 01 ↦ 0, 10 ↦ 1, 11 ↦ 2`). -/
def ternary2 (x : BitString 2) : Fin 3 :=
  if x 0 then (if x 1 then 2 else 1) else 0

def ternary2Mat : Matrix (BitString 2) (BitString 2) ℝ :=
  Matrix.of fun x y => if ternary2 x ≠ ternary2 y ∧ #{i : Fin 2 | x i ≠ y i} = 1 then 1 else 0

theorem generalAdversary_ternary2_ge_one : 1 ≤ generalAdversary (fun _ => True) ternary2 := by
  have hsym : ternary2Mat.IsSymm := by
    ext x y
    have hd : #{i : Fin 2 | x i ≠ y i} = #{i : Fin 2 | y i ≠ x i} := by
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and, ne_comm]
    simp only [Matrix.transpose_apply, ternary2Mat, Matrix.of_apply, hd]
    by_cases h : ternary2 x ≠ ternary2 y <;> simp [h, ne_comm]
  have hΓ : IsAdversaryMatrix (fun _ => True) ternary2 ternary2Mat := by
    intro x y hne
    have hcond : ternary2 x ≠ ternary2 y ∧ #{i : Fin 2 | x i ≠ y i} = 1 := by
      by_contra h
      exact hne (by simp [ternary2Mat, h])
    exact ⟨trivial, trivial, hcond.1⟩
  have hmax : maxDiffNorm ternary2Mat ≤ 1 := by
    refine (maxDiffNorm_le_iff zero_le_one).2 fun i => ?_
    have hrow (x : BitString 2) :
        ∑ y : BitString 2, |(ternary2Mat.hadamard (diffMatrix i)) x y| ≤ 1 := by
      rw [Finset.sum_eq_single (Function.update x i (!x i))]
      · simp only [Matrix.hadamard_apply, ternary2Mat, Matrix.of_apply, diffMatrix_apply]
        split_ifs <;> norm_num
      · intro y _ hyne
        by_cases hxi : x i = y i
        · simp [Matrix.hadamard_apply, diffMatrix_apply, hxi]
        · have hgt : #{j : Fin 2 | x j ≠ y j} ≠ 1 := by
            intro h1
            have heq : y = Function.update x i (!x i) := by
              ext j
              by_cases hj : j = i
              · subst hj; cases hxv : x j <;> simp_all
              · by_contra hdiff
                have hne_j : x j ≠ y j := by
                  simpa [Function.update_of_ne hj, eq_comm] using hdiff
                have h2 : 2 ≤ #{k : Fin 2 | x k ≠ y k} := by
                  have hsub : ({i, j} : Finset (Fin 2)) ⊆
                      (univ : Finset (Fin 2)).filter (fun k => x k ≠ y k) := by
                    intro k hk
                    simp only [mem_insert, mem_singleton] at hk
                    rcases hk with rfl | rfl
                    · exact mem_filter.2 ⟨mem_univ _, hxi⟩
                    · exact mem_filter.2 ⟨mem_univ _, hne_j⟩
                  have hcard2 : ({i, j} : Finset (Fin 2)).card = 2 := card_pair (Ne.symm hj)
                  exact hcard2.symm.trans_le (card_le_card hsub)
                omega
            exact hyne heq
          simp [Matrix.hadamard_apply, ternary2Mat, hgt]
      · intro hm; exact absurd (mem_univ _) hm
    refine (Matrix.opNorm_toEuclideanCLM_le_sqrt _ zero_le_one zero_le_one hrow fun y => ?_).trans
      (by simp)
    have heq (x : BitString 2) : |(ternary2Mat.hadamard (diffMatrix i)) x y| =
        |(ternary2Mat.hadamard (diffMatrix i)) y x| := by
      have h1 : ternary2Mat x y = ternary2Mat y x := hsym.apply y x
      have h2 : diffMatrix i x y = diffMatrix i y x := by
        simp only [diffMatrix_apply, ne_comm]
      simp only [Matrix.hadamard_apply, h1, h2]
    simpa only [heq] using hrow y
  have hge1 : 1 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ternary2Mat‖ := by
    let x0 : BitString 2 := fun _ => false
    let y0 : BitString 2 := fun i => decide (i = 0)
    have hne : x0 ≠ y0 := fun h => by
      have : x0 0 = y0 0 := congrFun h 0
      simp [x0, y0] at this
    have hent : |ternary2Mat x0 y0| = 1 := by
      have hcard : #{i : Fin 2 | x0 i ≠ y0 i} = 1 := by decide
      have hfn : ternary2 x0 ≠ ternary2 y0 := by decide
      simp [ternary2Mat, hfn, hcard]
    exact hent ▸ Matrix.abs_entry_le_norm_toEuclideanCLM ternary2Mat x0 y0
  by_cases hm0 : maxDiffNorm ternary2Mat = 0
  · have h0 := eq_zero_of_maxDiffNorm_eq_zero hΓ hm0
    rw [h0, map_zero, norm_zero] at hge1
    linarith
  · have hm_pos : 0 < maxDiffNorm ternary2Mat := lt_of_le_of_ne (maxDiffNorm_nonneg _) (Ne.symm hm0)
    calc (1 : ℝ) ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ternary2Mat‖ / 1 := by simpa using hge1
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ternary2Mat‖ / maxDiffNorm ternary2Mat :=
          div_le_div_of_nonneg_left (norm_nonneg _) hm_pos hmax
      _ ≤ generalAdversary (fun _ => True) ternary2 := le_generalAdversary hsym hΓ

/-! ### Non-Boolean ternary (`ZMod 3`) `ValueState` relational & negative-weight `ADV±` tests -/

/-- The three inputs `![0, 1]`, `![0, 2]`, `![1, 2]` in `Fin 2 → ZMod 3`. -/
def z3Vec : Fin 3 → (Fin 2 → ZMod 3)
  | 0 => ![0, 1]
  | 1 => ![0, 2]
  | 2 => ![1, 2]

/-- Relational problem on ternary inputs `Fin 2 → ZMod 3`: output a symbol missing from
`{x 0, x 1}`. Constant inputs have two valid outputs, so this is genuinely relational. -/
abbrev missingSym (x : Fin 2 → ZMod 3) (b : ZMod 3) : Prop :=
  x 0 ≠ b ∧ x 1 ≠ b

/-- Boundary witness: `missingSym` is not functional (constant input `0, 0` accepts both `1`
and `2`). -/
example : missingSym (fun _ => 0) 1 ∧ missingSym (fun _ => 0) 2 := by
  decide

/-- If every pair of distinct valid inputs shares an output, every disjoint-output adversary
vanishes. The support condition already rules out diagonal entries, so a lone valid input
need not have any valid output. -/
private theorem eq_zero_of_pairwise_overlap {ι α β : Type*}
    {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hΓ : IsRelAdversaryMatrix P R Γ)
    (h : ∀ x y, P x → P y → x ≠ y → ∃ b, R x b ∧ R y b) : Γ = 0 := by
  ext x y
  by_contra hne
  obtain ⟨hx, hy, hxy, hdisj⟩ := hΓ x y hne
  obtain ⟨b, hb⟩ := h x y hx hy hxy
  exact hdisj b hb

/-- The sole valid input has no output. A diagonal overlap requirement would fail here. -/
example {Γ : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℝ}
    (hΓ : IsRelAdversaryMatrix (fun x => x = (fun _ => 0)) (fun _ (_ : ZMod 3) => False) Γ) :
    Γ = 0 :=
  eq_zero_of_pairwise_overlap hΓ fun _ _ hx hy hxy => (hxy (hx.trans hy.symm)).elim

/-- The three constant inputs share missing symbols pairwise, though no symbol is missing
from all three. -/
example {Γ : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℝ}
    (hΓ : IsRelAdversaryMatrix (fun x => x 0 = x 1) missingSym Γ) : Γ = 0 := by
  apply eq_zero_of_pairwise_overlap hΓ
  intro x y hx hy _
  have hmiss : ∀ a b : ZMod 3, ∃ c : ZMod 3, a ≠ c ∧ b ≠ c := by decide
  obtain ⟨c, hac, hbc⟩ := hmiss (x 0) (y 0)
  exact ⟨c, ⟨hac, hx ▸ hac⟩, ⟨hbc, hy ▸ hbc⟩⟩

/-- Negative boundary witness for `IsRelAdversaryMatrix`: a nonzero diagonal entry on a dead
input (`∀ b, ¬ R x b`, where every clause of `IsRelAdversaryMatrix` except `x ≠ y` holds) is
rejected solely by the `x ≠ y` guard. -/
example :
    ¬ IsRelAdversaryMatrix (fun _ : Fin 2 → ZMod 3 => True) (fun _ (_ : ZMod 3) => False)
        (1 : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℝ) := by
  intro h
  have hne : (1 : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℝ) (fun _ => 0) (fun _ => 0) ≠ 0 := by
    simp
  exact (h (fun _ => 0) (fun _ => 0) hne).2.2.1 rfl

/-- Negative boundary witness for `IsRelAdversaryMatrix`: distinct inputs `(fun _ => 0)` and
`z3Vec 0` share the valid `missingSym` output `2`, so a symmetric matrix with nonzero entry
between them is rejected. -/
example :
    ¬ IsRelAdversaryMatrix (fun _ => True) missingSym
        (Matrix.of fun x y : Fin 2 → ZMod 3 =>
          if (x = (fun _ => 0) ∧ y = z3Vec 0) ∨ (x = z3Vec 0 ∧ y = (fun _ => 0)) then (1 : ℝ)
          else 0) := by
  intro h
  have hne : (Matrix.of fun x y : Fin 2 → ZMod 3 =>
      if (x = (fun _ => 0) ∧ y = z3Vec 0) ∨ (x = z3Vec 0 ∧ y = (fun _ => 0)) then (1 : ℝ)
      else 0) (fun _ => 0) (z3Vec 0) ≠ 0 := by
    simp
  exact (h (fun _ => 0) (z3Vec 0) hne).2.2.2 2 (by decide)

/-- Signed symmetric adversary matrix on `Fin 2 → ZMod 3` supported on `{![0,1], ![0,2], ![1,2]}`
with entries `1` on `(0, 1)` and `(1, 2)` and `-1` on `(0, 2)`. -/
def missingSymMat : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℝ :=
  Matrix.of fun x y =>
    if (x = z3Vec 0 ∧ y = z3Vec 1) ∨ (x = z3Vec 1 ∧ y = z3Vec 0) ∨
        (x = z3Vec 1 ∧ y = z3Vec 2) ∨ (x = z3Vec 2 ∧ y = z3Vec 1) then 1
    else if (x = z3Vec 0 ∧ y = z3Vec 2) ∨ (x = z3Vec 2 ∧ y = z3Vec 0) then -1
    else 0

/-- `missingSymMat` has a strictly negative entry (`-1 < 0`), lying outside the nonnegative
`ADV` cone. -/
theorem missingSymMat_neg_entry : missingSymMat (z3Vec 0) (z3Vec 2) < 0 := by
  have h01 : z3Vec 0 ≠ z3Vec 1 := by decide
  have h02 : z3Vec 0 ≠ z3Vec 2 := by decide
  have h12 : z3Vec 1 ≠ z3Vec 2 := by decide
  simp [missingSymMat, h01, h02, h02.symm, h12.symm]

theorem missingSymMat_isSymm : missingSymMat.IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, missingSymMat, Matrix.of_apply]
  have h1 : ((y = z3Vec 0 ∧ x = z3Vec 1) ∨ (y = z3Vec 1 ∧ x = z3Vec 0) ∨
      (y = z3Vec 1 ∧ x = z3Vec 2) ∨ (y = z3Vec 2 ∧ x = z3Vec 1)) ↔
      ((x = z3Vec 0 ∧ y = z3Vec 1) ∨ (x = z3Vec 1 ∧ y = z3Vec 0) ∨
      (x = z3Vec 1 ∧ y = z3Vec 2) ∨ (x = z3Vec 2 ∧ y = z3Vec 1)) := by tauto
  have h2 : ((y = z3Vec 0 ∧ x = z3Vec 2) ∨ (y = z3Vec 2 ∧ x = z3Vec 0)) ↔
      ((x = z3Vec 0 ∧ y = z3Vec 2) ∨ (x = z3Vec 2 ∧ y = z3Vec 0)) := by tauto
  simp only [h1, h2]

private theorem missingSymMat_support {x y : Fin 2 → ZMod 3} (hne : missingSymMat x y ≠ 0) :
    (x = z3Vec 0 ∧ y = z3Vec 1) ∨ (x = z3Vec 1 ∧ y = z3Vec 0) ∨
    (x = z3Vec 1 ∧ y = z3Vec 2) ∨ (x = z3Vec 2 ∧ y = z3Vec 1) ∨
    (x = z3Vec 0 ∧ y = z3Vec 2) ∨ (x = z3Vec 2 ∧ y = z3Vec 0) := by
  by_contra h
  have h1 : ¬((x = z3Vec 0 ∧ y = z3Vec 1) ∨ (x = z3Vec 1 ∧ y = z3Vec 0) ∨
      (x = z3Vec 1 ∧ y = z3Vec 2) ∨ (x = z3Vec 2 ∧ y = z3Vec 1)) := fun h1 => by
    rcases h1 with h1 | h1 | h1 | h1
    · exact h (Or.inl h1)
    · exact h (Or.inr (Or.inl h1))
    · exact h (Or.inr (Or.inr (Or.inl h1)))
    · exact h (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  have h2 : ¬((x = z3Vec 0 ∧ y = z3Vec 2) ∨ (x = z3Vec 2 ∧ y = z3Vec 0)) := fun h2 =>
    h (Or.inr (Or.inr (Or.inr (Or.inr h2))))
  exact hne (by simp only [missingSymMat, Matrix.of_apply, h1, h2, ↓reduceIte])

theorem missingSymMat_isRelAdversary :
    IsRelAdversaryMatrix (fun _ => True) missingSym missingSymMat := by
  intro x y hne
  have hdec : ∀ j k : Fin 3, j ≠ k →
      z3Vec j ≠ z3Vec k ∧ ∀ b : ZMod 3, ¬(missingSym (z3Vec j) b ∧ missingSym (z3Vec k) b) := by
    decide
  rcases missingSymMat_support hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨trivial, trivial, hdec 0 1 (by decide)⟩
  · exact ⟨trivial, trivial, hdec 1 0 (by decide)⟩
  · exact ⟨trivial, trivial, hdec 1 2 (by decide)⟩
  · exact ⟨trivial, trivial, hdec 2 1 (by decide)⟩
  · exact ⟨trivial, trivial, hdec 0 2 (by decide)⟩
  · exact ⟨trivial, trivial, hdec 2 0 (by decide)⟩

private theorem missingSymMat_row_zero_of_not_mem (x : Fin 2 → ZMod 3)
    (hx : x ∉ ({z3Vec 0, z3Vec 1, z3Vec 2} : Finset (Fin 2 → ZMod 3))) (y : Fin 2 → ZMod 3) :
    missingSymMat x y = 0 := by
  simp only [mem_insert, mem_singleton, not_or] at hx
  simp [missingSymMat, hx.1, hx.2.1, hx.2.2]

private theorem missingSymMat_col_zero_of_not_mem (x y : Fin 2 → ZMod 3)
    (hy : y ∉ ({z3Vec 0, z3Vec 1, z3Vec 2} : Finset (Fin 2 → ZMod 3))) :
    missingSymMat x y = 0 := by
  have hsym : missingSymMat x y = missingSymMat y x := missingSymMat_isSymm.apply y x
  rw [hsym]
  exact missingSymMat_row_zero_of_not_mem y hy x

private theorem sum_z3_support {f : (Fin 2 → ZMod 3) → ℝ}
    (hf : ∀ x ∉ ({z3Vec 0, z3Vec 1, z3Vec 2} : Finset (Fin 2 → ZMod 3)), f x = 0) :
    ∑ x : Fin 2 → ZMod 3, f x = f (z3Vec 0) + f (z3Vec 1) + f (z3Vec 2) := by
  have hsub : ∑ x : Fin 2 → ZMod 3, f x =
      ∑ x ∈ ({z3Vec 0, z3Vec 1, z3Vec 2} : Finset (Fin 2 → ZMod 3)), f x := by
    symm
    exact sum_subset (subset_univ _) fun x _ hx => hf x hx
  rw [hsub]
  have h01 : z3Vec 0 ≠ z3Vec 1 := by decide
  have h02 : z3Vec 0 ≠ z3Vec 2 := by decide
  have h12 : z3Vec 1 ≠ z3Vec 2 := by decide
  rw [sum_insert (by simp [h01, h02]), sum_insert (by simp [h12]), sum_singleton]
  ring

theorem missingSymMat_opNorm_ge :
    (2 : ℝ) ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) missingSymMat‖ := by
  let u : EuclideanSpace ℝ (Fin 2 → ZMod 3) := WithLp.toLp 2 fun x =>
    if x = z3Vec 0 then 1 / √3
    else if x = z3Vec 1 then -(1 / √3)
    else if x = z3Vec 2 then 1 / √3
    else 0
  have h01 : z3Vec 0 ≠ z3Vec 1 := by decide
  have h02 : z3Vec 0 ≠ z3Vec 2 := by decide
  have h12 : z3Vec 1 ≠ z3Vec 2 := by decide
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_z3_support (fun x hx => by
      simp only [mem_insert, mem_singleton, not_or] at hx
      simp [u, hx.1, hx.2.1, hx.2.2])]
    simp only [u, h01.symm, h02.symm, h12.symm, ↓reduceIte, neg_sq, one_div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hu : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
  have hray : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) missingSymMat u) = -2 := by
    rw [Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mulVec]
    rw [sum_z3_support (fun x hx => by
      simp only [mem_insert, mem_singleton, not_or] at hx
      simp [u, hx.1, hx.2.1, hx.2.2])]
    have hrow (x : Fin 2 → ZMod 3) :
        ∑ y : Fin 2 → ZMod 3, missingSymMat x y * u.ofLp y =
          missingSymMat x (z3Vec 0) * u.ofLp (z3Vec 0) +
          missingSymMat x (z3Vec 1) * u.ofLp (z3Vec 1) +
          missingSymMat x (z3Vec 2) * u.ofLp (z3Vec 2) :=
      sum_z3_support fun y hy => by rw [missingSymMat_col_zero_of_not_mem x y hy, zero_mul]
    rw [hrow (z3Vec 0), hrow (z3Vec 1), hrow (z3Vec 2)]
    simp only [u, missingSymMat, Matrix.of_apply, h01, h02, h12, h01.symm, h02.symm,
      h12.symm, ↓reduceIte, or_false, and_false, and_true, or_true]
    have hs : (1 / √3 : ℝ) * (1 / √3) = 1 / 3 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    nlinarith [hs]
  have habs := Matrix.abs_inner_toEuclideanCLM_le_opNorm missingSymMat hu.le hu.le
  rw [hray] at habs
  norm_num at habs
  exact habs

theorem missingSymMat_maxDiffNorm_le : maxDiffNorm missingSymMat ≤ √2 := by
  have h01 : z3Vec 0 ≠ z3Vec 1 := by decide
  have h02 : z3Vec 0 ≠ z3Vec 2 := by decide
  have h12 : z3Vec 1 ≠ z3Vec 2 := by decide
  refine (maxDiffNorm_le_iff (Real.sqrt_nonneg 2)).2 fun i => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun v => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  set A := missingSymMat.hadamard (diffMatrix i)
  have hAval (x : Fin 2 → ZMod 3) :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A v).ofLp x =
        A x (z3Vec 0) * v.ofLp (z3Vec 0) +
        A x (z3Vec 1) * v.ofLp (z3Vec 1) +
        A x (z3Vec 2) * v.ofLp (z3Vec 2) := by
    change ∑ y : Fin 2 → ZMod 3, A x y * v.ofLp y = _
    exact sum_z3_support fun y hy => by
      simp [A, Matrix.hadamard_apply, missingSymMat_col_zero_of_not_mem x y hy]
  have hsum_v : v.ofLp (z3Vec 0) ^ 2 + v.ofLp (z3Vec 1) ^ 2 + v.ofLp (z3Vec 2) ^ 2 ≤
      ∑ x : Fin 2 → ZMod 3, v.ofLp x ^ 2 := by
    have h3 : v.ofLp (z3Vec 0) ^ 2 + v.ofLp (z3Vec 1) ^ 2 + v.ofLp (z3Vec 2) ^ 2 =
        ∑ x ∈ ({z3Vec 0, z3Vec 1, z3Vec 2} : Finset (Fin 2 → ZMod 3)), v.ofLp x ^ 2 := by
      rw [sum_insert (by simp [h01, h02]), sum_insert (by simp [h12]), sum_singleton]
      ring
    rw [h3]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  rw [sum_z3_support (fun x hx => by
    change (∑ y : Fin 2 → ZMod 3, A x y * v.ofLp y) ^ 2 = 0
    have h0 : ∑ y : Fin 2 → ZMod 3, A x y * v.ofLp y = 0 := sum_eq_zero fun y _ => by
      simp [A, Matrix.hadamard_apply, missingSymMat_row_zero_of_not_mem x hx y]
    rw [h0, zero_pow two_ne_zero])]
  rw [hAval (z3Vec 0), hAval (z3Vec 1), hAval (z3Vec 2)]
  simp only [A, Matrix.hadamard_apply, missingSymMat, diffMatrix_apply, Matrix.of_apply,
    h01, h02, h12, h01.symm, h02.symm, h12.symm, ↓reduceIte, and_false, or_false,
    and_true, or_true]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · have hd01 : ¬(z3Vec 0 0 ≠ z3Vec 1 0) := by decide
    have hd10 : ¬(z3Vec 1 0 ≠ z3Vec 0 0) := by decide
    have hd02 : z3Vec 0 0 ≠ z3Vec 2 0 := by decide
    have hd20 : z3Vec 2 0 ≠ z3Vec 0 0 := by decide
    have hd12 : z3Vec 1 0 ≠ z3Vec 2 0 := by decide
    have hd21 : z3Vec 2 0 ≠ z3Vec 1 0 := by decide
    rw [ite_eq_right hd01, ite_eq_right hd10, ite_eq_left hd02, ite_eq_left hd20,
      ite_eq_left hd12, ite_eq_left hd21]
    nlinarith [sq_nonneg (v.ofLp (z3Vec 0) + v.ofLp (z3Vec 1))]
  · have hd01 : z3Vec 0 1 ≠ z3Vec 1 1 := by decide
    have hd10 : z3Vec 1 1 ≠ z3Vec 0 1 := by decide
    have hd02 : z3Vec 0 1 ≠ z3Vec 2 1 := by decide
    have hd20 : z3Vec 2 1 ≠ z3Vec 0 1 := by decide
    have hd12 : ¬(z3Vec 1 1 ≠ z3Vec 2 1) := by decide
    have hd21 : ¬(z3Vec 2 1 ≠ z3Vec 1 1) := by decide
    rw [ite_eq_left hd01, ite_eq_left hd10, ite_eq_left hd02, ite_eq_left hd20,
      ite_eq_right hd12, ite_eq_right hd21]
    nlinarith [sq_nonneg (v.ofLp (z3Vec 1) + v.ofLp (z3Vec 2))]

/-- Concrete negative-weight lower bound on a non-Boolean ternary relational problem:
`√2 ≤ ADV±(missingSym)` on `Fin 2 → ZMod 3`. -/
theorem sqrt_two_le_generalAdversaryRel_missingSym :
    √2 ≤ generalAdversaryRel (fun _ => True) missingSym := by
  have hm_pos : 0 < maxDiffNorm missingSymMat := (maxDiffNorm_nonneg _).lt_of_ne fun h0 => by
    have hzero := eq_zero_of_maxDiffNorm_eq_zero_rel missingSymMat_isRelAdversary h0.symm
    have hge := missingSymMat_opNorm_ge
    rw [hzero, map_zero, norm_zero] at hge
    linarith
  calc √2 = 2 / √2 := by
        rw [eq_div_iff (Real.sqrt_ne_zero'.2 (by norm_num)), Real.mul_self_sqrt (by norm_num)]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) missingSymMat‖ / √2 :=
        div_le_div_of_nonneg_right missingSymMat_opNorm_ge (Real.sqrt_nonneg 2)
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) missingSymMat‖ / maxDiffNorm missingSymMat :=
        div_le_div_of_nonneg_left (norm_nonneg _) hm_pos missingSymMat_maxDiffNorm_le
    _ ≤ generalAdversaryRel (fun _ => True) missingSym :=
        le_generalAdversaryRel missingSymMat_isSymm missingSymMat_isRelAdversary

/-- Zero-query impossibility via `one_sub_mul_generalAdversaryRel_le_value`: no `0`-query quantum
value-oracle algorithm (for ANY unitary oracle family `step`) solves `missingSym` exactly. -/
theorem not_zero_query_missingSym {V W : Type*} [Fintype V] [Fintype W]
    (step : ZMod 3 → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin 2) V W →ₗᵢ[ℂ] ValueState (Fin 2) V W)
    {ψ₀ : ValueState (Fin 2) V W} (hψ₀ : ‖ψ₀‖ = 1)
    (out : Fin 2 × V × W → ZMod 3) (S_acc : (Fin 2 → ZMod 3) → Finset (Fin 2 × V × W))
    (hvalid : ∀ x, ∀ q ∈ S_acc x, missingSym x (out q))
    (herr : ∀ x, 1 ≤ measureProb (runValue step U ψ₀ x 0) (S_acc x)) : False := by
  have hbd := one_sub_mul_generalAdversaryRel_le_value (P := fun _ => True) (R := missingSym)
    step U hψ₀ 0 out S_acc (fun x _ => hvalid x) le_rfl (by norm_num)
    (fun x _ => by simpa using herr x)
  simp only [zero_mul, Real.sqrt_zero, mul_zero, sub_zero, one_mul, Nat.cast_zero] at hbd
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  linarith [sqrt_two_le_generalAdversaryRel_missingSym]

/-- Promise function version on distinct ternary pairs (`x 0 ≠ x 1`): `missingFun x = -(x 0 + x 1)`
is the unique missing element of `ZMod 3`. -/
abbrev distinctZMod3 (x : Fin 2 → ZMod 3) : Prop := x 0 ≠ x 1
def missingFun (x : Fin 2 → ZMod 3) : ZMod 3 := -(x 0 + x 1)

theorem sqrt_two_le_generalAdversary_missingFun :
    √2 ≤ generalAdversary distinctZMod3 missingFun := by
  have hΓ : IsAdversaryMatrix distinctZMod3 missingFun missingSymMat := by
    intro x y hne
    rcases missingSymMat_support hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hm_pos : 0 < maxDiffNorm missingSymMat := (maxDiffNorm_nonneg _).lt_of_ne fun h0 => by
    have hzero := eq_zero_of_maxDiffNorm_eq_zero hΓ h0.symm
    have hge := missingSymMat_opNorm_ge
    rw [hzero, map_zero, norm_zero] at hge
    linarith
  calc √2 = 2 / √2 := by
        rw [eq_div_iff (Real.sqrt_ne_zero'.2 (by norm_num)), Real.mul_self_sqrt (by norm_num)]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) missingSymMat‖ / √2 :=
        div_le_div_of_nonneg_right missingSymMat_opNorm_ge (Real.sqrt_nonneg 2)
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) missingSymMat‖ / maxDiffNorm missingSymMat :=
        div_le_div_of_nonneg_left (norm_nonneg _) hm_pos missingSymMat_maxDiffNorm_le
    _ ≤ generalAdversary distinctZMod3 missingFun :=
        le_generalAdversary missingSymMat_isSymm hΓ

/-- Exact `2`-query `addStep` value-oracle algorithm on `ValueState (Fin 2) (ZMod 3) (ZMod 3)`
reading both coordinates `x 0` and `x 1` into `(v, w)`. -/
private def swapZ3 : Equiv.Perm (Fin 2 × ZMod 3 × ZMod 3) where
  toFun | (i, v, w) => (Equiv.swap 0 1 i, w, v)
  invFun | (i, v, w) => (Equiv.swap 0 1 i, w, v)
  left_inv | (i, v, w) => by simp
  right_inv | (i, v, w) => by simp

private noncomputable def z3ReadBoth :
    ℕ → ValueState (Fin 2) (ZMod 3) (ZMod 3) →ₗᵢ[ℂ] ValueState (Fin 2) (ZMod 3) (ZMod 3)
  | 1 => (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapZ3).toLinearIsometry
  | _ => LinearIsometry.id

private noncomputable def z3Init : ValueState (Fin 2) (ZMod 3) (ZMod 3) :=
  ket ((0 : Fin 2), (0 : ZMod 3), (0 : ZMod 3))

private theorem norm_z3Init : ‖z3Init‖ = 1 :=
  norm_ket _

private theorem valueOracle_addStep_ket (x : Fin 2 → ZMod 3) (i : Fin 2) (v w : ZMod 3) :
    valueOracle addStep x (ket (i, v, w)) = ket (i, v + x i, w) := by
  ext ⟨j, u, w'⟩
  simp only [valueOracle_apply, addStep_apply, ket_apply, Prod.mk.injEq]
  by_cases h : j = i ∧ w' = w
  · rcases h with ⟨rfl, rfl⟩
    simp [sub_eq_iff_eq_add]
  · have h1 : ¬(j = i ∧ u - x j = v ∧ w' = w) := fun ⟨hj, _, hw⟩ => h ⟨hj, hw⟩
    have h2 : ¬(j = i ∧ u = v + x i ∧ w' = w) := fun ⟨hj, _, hw⟩ => h ⟨hj, hw⟩
    simp [h1, h2]

private theorem runValue_z3ReadBoth (x : Fin 2 → ZMod 3) :
    runValue addStep z3ReadBoth z3Init x 2 = ket ((1 : Fin 2), x 1, x 0) := by
  have h1 : runValue addStep z3ReadBoth z3Init x 1 = ket ((1 : Fin 2), (0 : ZMod 3), x 0) := by
    change z3ReadBoth 1 (valueOracle addStep x z3Init) = _
    rw [z3Init, valueOracle_addStep_ket, zero_add]
    ext ⟨i, v, w⟩
    simp only [z3ReadBoth, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.piLpCongrLeft_apply, swapZ3, ket_apply, Prod.mk.injEq]
    fin_cases i <;> simp [and_comm]
  change z3ReadBoth 2 (valueOracle addStep x (runValue addStep z3ReadBoth z3Init x 1)) = _
  rw [h1, valueOracle_addStep_ket, zero_add]
  rfl

private def z3MissingOut : Fin 2 × ZMod 3 × ZMod 3 → ZMod 3
  | (_, v, w) => if v = w then v + 1 else -(v + w)

private theorem z3MissingOut_valid (x : Fin 2 → ZMod 3) :
    missingSym x (z3MissingOut (1, x 1, x 0)) := by
  have hdec : ∀ a b : ZMod 3, a ≠ (if b = a then b + 1 else -(b + a)) ∧
      b ≠ (if b = a then b + 1 else -(b + a)) := by decide
  exact hdec (x 0) (x 1)

-- Non-vacuous `2`-query `addStep` instantiation of `one_sub_mul_generalAdversaryRel_le_value`.
example :
    (1 - 2 * √((0 : ℝ) * (1 - 0)) - 0) * generalAdversaryRel (fun _ => True) missingSym ≤
      2 * (2 : ℕ) :=
  one_sub_mul_generalAdversaryRel_le_value addStep z3ReadBoth norm_z3Init 2 z3MissingOut
    (fun x => univ.filter fun q => missingSym x (z3MissingOut q))
    (fun _ _ _ hq => (mem_filter.1 hq).2) le_rfl (by norm_num) fun x _ => by
      have hmem : ((1 : Fin 2), x 1, x 0) ∈ univ.filter fun q => missingSym x (z3MissingOut q) :=
        mem_filter.2 ⟨mem_univ _, z3MissingOut_valid x⟩
      rw [runValue_z3ReadBoth, measureProb_ket, ite_eq_left hmem]
      norm_num

-- Non-vacuous `2`-query `addStep` instantiation of `one_sub_mul_generalAdversary_le_value`
-- on the ternary promise function `missingFun`.
example :
    (1 - 2 * √((0 : ℝ) * (1 - 0)) - 0) * generalAdversary distinctZMod3 missingFun ≤
      2 * (2 : ℕ) :=
  one_sub_mul_generalAdversary_le_value addStep z3ReadBoth norm_z3Init 2
    (fun b => univ.filter fun q => z3MissingOut q = b)
    (fun b₁ b₂ hne => Finset.disjoint_filter.2 fun _ _ h1 h2 => hne (h1.symm.trans h2))
    le_rfl (by norm_num) fun x hx => by
      rw [runValue_z3ReadBoth, measureProb_ket]
      have hne : x 1 ≠ x 0 := hx.symm
      simp [z3MissingOut, missingFun, hne, add_comm]

-- Non-vacuous `2`-query `addStep` instantiation of `one_sub_mul_generalAdversary_le_boolean_value`
-- on ternary equality `decide (x 0 = x 1)`.
example :
    (1 - 2 * √((0 : ℝ) * (1 - 0))) *
      generalAdversary (fun _ => True) (fun x : Fin 2 → ZMod 3 => decide (x 0 = x 1)) ≤
      2 * (2 : ℕ) :=
  one_sub_mul_generalAdversary_le_boolean_value addStep z3ReadBoth norm_z3Init 2
    (univ.filter fun q : Fin 2 × ZMod 3 × ZMod 3 => q.2.1 = q.2.2) le_rfl (by norm_num)
    (fun x _ htrue => by
      rw [runValue_z3ReadBoth, measureProb_ket]
      have heq : x 0 = x 1 := of_decide_eq_true htrue
      simp [heq])
    (fun x _ hfalse => by
      rw [runValue_z3ReadBoth, measureProb_ket]
      have hne : x 0 ≠ x 1 := of_decide_eq_false hfalse
      simp [hne.symm])

-- Non-vacuous `2`-query `addStep` instantiation of `one_sub_mul_spectralAdversaryRel_le_value`.
example :
    (1 - 2 * √((0 : ℝ) * (1 - 0))) * spectralAdversaryRel (fun _ => True) missingSym ≤
      2 * (2 : ℕ) :=
  one_sub_mul_spectralAdversaryRel_le_value addStep z3ReadBoth norm_z3Init 2 z3MissingOut
    (fun x => univ.filter fun q => missingSym x (z3MissingOut q))
    (fun _ _ _ hq => (mem_filter.1 hq).2) (by norm_num) fun x _ => by
      have hmem : ((1 : Fin 2), x 1, x 0) ∈ univ.filter fun q => missingSym x (z3MissingOut q) :=
        mem_filter.2 ⟨mem_univ _, z3MissingOut_valid x⟩
      rw [runValue_z3ReadBoth, measureProb_ket, ite_eq_left hmem]
      norm_num

-- Non-vacuous `2`-query `addStep` instantiation of
-- `WeightScheme.one_sub_two_mul_sqrt_mul_sqrt_le_of_load_le_value` on a ternary `ZMod 3` pair.
example : (1 - 2 * √((0 : ℝ) * (1 - 0))) * √((1 : ℝ) * 1) ≤ 2 * (2 : ℕ) := by
  let Rz3 : Finset ((Fin 2 → ZMod 3) × (Fin 2 → ZMod 3)) := {(z3Vec 0, z3Vec 1)}
  have hL : ∀ p ∈ Rz3, ∀ i, p.1 i ≠ p.2 i →
      #{q ∈ Rz3 | q.1 i ≠ q.2 i ∧ q.1 = p.1} * #{q ∈ Rz3 | q.1 i ≠ q.2 i ∧ q.2 = p.2} ≤ 1 := by
    intro p hp i hne
    rcases mem_singleton.1 hp with rfl
    revert i hne; decide
  let S := WeightScheme.ofUnweighted Rz3 1 hL
  have hW : 0 < S.weightSum := by simp [S, WeightScheme.weightSum, WeightScheme.ofUnweighted, Rz3]
  exact S.one_sub_two_mul_sqrt_mul_sqrt_le_of_load_le_value addStep z3ReadBoth norm_z3Init 2 hW
    z3MissingOut missingFun
    (fun p hp => by rcases mem_singleton.1 hp with rfl; decide)
    (fun p hp => by
      rcases mem_singleton.1 hp with rfl
      rw [runValue_z3ReadBoth, measureProb_ket]
      have h : z3MissingOut (1, z3Vec 0 1, z3Vec 0 0) = missingFun (z3Vec 0) := by decide
      simp [h])
    (fun p hp => by
      rcases mem_singleton.1 hp with rfl
      rw [runValue_z3ReadBoth, measureProb_ket]
      have h : z3MissingOut (1, z3Vec 1 1, z3Vec 1 0) = missingFun (z3Vec 1) := by decide
      simp [h])
    (by norm_num) zero_le_one zero_le_one
    (fun x hx i => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      rcases mem_singleton.1 hp with rfl
      have hl := WeightScheme.ofUnweighted_loadFst_le hL (z3Vec 0) i
      have hw : S.wtFst (z3Vec 0) = 1 := by
        rw [WeightScheme.ofUnweighted_wtFst]
        dsimp only [Rz3]
        rw [filter_singleton, ite_eq_left rfl, card_singleton, Nat.cast_one]
      simpa [S, hw] using hl)
    (fun y hy i => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
      rcases mem_singleton.1 hp with rfl
      have hl := WeightScheme.ofUnweighted_loadSnd_le hL (z3Vec 1) i
      have hw : S.wtSnd (z3Vec 1) = 1 := by
        rw [WeightScheme.ofUnweighted_wtSnd]
        dsimp only [Rz3]
        rw [filter_singleton, ite_eq_left rfl, card_singleton, Nat.cast_one]
      simpa [S, hw] using hl)

/-! ### Pairwise `Alb₄` ([Zhang2005], Theorem 11) vs per-endpoint `Alb₃` (Theorem 3) -/

private def xyOneHot (N : ℕ) (k : Fin N) : BitString N :=
  fun i => decide (i = k)

private theorem xyOneHot_inj {N : ℕ} : Function.Injective (xyOneHot N) := fun a b h => by
  have ha : xyOneHot N a a = xyOneHot N b a := congrFun h a
  exact of_decide_eq_true (by simpa only [xyOneHot, decide_true] using ha.symm)

private theorem xyOneHot_ne_iff {N : ℕ} {p q i : Fin N} (hpq : p ≠ q) :
    xyOneHot N p i ≠ xyOneHot N q i ↔ i = p ∨ i = q := by
  simp only [xyOneHot, ne_eq, decide_eq_decide]
  by_cases hip : i = p
  · subst hip
    simp [hpq]
  · by_cases hiq : i = q
    · subst hiq
      simp [hip]
    · simp [hip, hiq]

private theorem sum_oneHot_diff {N m : ℕ} {p i : Fin N} {g : Fin m → Fin N} {f : Fin m → ℝ}
    (hg : Function.Injective g) (hdisj : ∀ k, p ≠ g k) :
    (∑ k : Fin m, if xyOneHot N p i ≠ xyOneHot N (g k) i then f k else 0) =
      if i = p then ∑ k : Fin m, f k
      else if h : ∃ k, i = g k then f h.choose else 0 := by
  by_cases hip : i = p
  · rw [ite_eq_left hip]
    exact sum_congr rfl fun k _ => ite_eq_left ((xyOneHot_ne_iff (hdisj k)).2 (Or.inl hip))
  · rw [ite_eq_right hip]
    by_cases h : ∃ k, i = g k
    · rw [dite_eq_left h, sum_eq_single h.choose]
      · exact ite_eq_left ((xyOneHot_ne_iff (hdisj _)).2 (Or.inr h.choose_spec))
      · intro k _ hk
        refine ite_eq_right fun hne => ?_
        rcases (xyOneHot_ne_iff (hdisj k)).1 hne with rfl | hik
        · exact hip rfl
        · exact hk (hg (hik.symm.trans h.choose_spec))
      · exact fun hm => absurd (mem_univ _) hm
    · rw [dite_eq_right h]
      exact sum_eq_zero fun k _ => ite_eq_right fun hne => by
        rcases (xyOneHot_ne_iff (hdisj k)).1 hne with rfl | hik
        · exact hip rfl
        · exact h ⟨k, hik⟩

private def xyX (m : ℕ) (a : Fin m) : BitString (m + m) :=
  xyOneHot (m + m) (Fin.castAdd m a)

private def xyY (m : ℕ) (b : Fin m) : BitString (m + m) :=
  xyOneHot (m + m) (Fin.natAdd m b)

private theorem xyX_inj (m : ℕ) : Function.Injective (xyX m) :=
  xyOneHot_inj.comp (Fin.castAdd_injective m m)

private theorem xyY_inj (m : ℕ) : Function.Injective (xyY m) :=
  xyOneHot_inj.comp (Fin.natAdd_injective m m)

private def xyWt (m : ℕ) (hm : 0 < m) (x : BitString (m + m)) : ℝ :=
  if x (Fin.castAdd m ⟨0, hm⟩) then 2 else 1

private theorem xyWt_pos {m : ℕ} (hm : 0 < m) (x : BitString (m + m)) :
    0 < xyWt m hm x := by
  dsimp only [xyWt]
  split_ifs <;> norm_num

private theorem xyWt_le_two {m : ℕ} (hm : 0 < m) (x : BitString (m + m)) :
    xyWt m hm x ≤ 2 := by
  dsimp only [xyWt]
  split_ifs <;> norm_num

private def xyScheme (m : ℕ) (hm : 0 < m) : WeightScheme (Fin (m + m)) Bool where
  R := (univ.image (xyX m)) ×ˢ (univ.image (xyY m))
  w p := xyWt m hm p.1
  u p _ := xyWt m hm p.1
  v p _ := xyWt m hm p.1
  w_nonneg _ _ := (xyWt_pos hm _).le
  u_nonneg _ _ _ _ := (xyWt_pos hm _).le
  v_nonneg _ _ _ _ := (xyWt_pos hm _).le
  sq_le _ _ _ _ := (sq _).le

private theorem xyScheme_wtFst {m : ℕ} (hm : 0 < m) (a : Fin m) :
    (xyScheme m hm).wtFst (xyX m a) = m * xyWt m hm (xyX m a) := by
  rw [WeightScheme.wtFst, xyScheme, sum_filter, sum_product]
  rw [sum_eq_single (xyX m a)]
  · simp only [↓reduceIte, sum_const, card_image_of_injective _ (xyY_inj m), card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  · exact fun _ _ hx => sum_eq_zero fun _ _ => ite_eq_right hx
  · exact fun h => absurd (mem_image_of_mem _ (mem_univ a)) h

private theorem sum_xyWt {m : ℕ} (hm : 0 < m) :
    ∑ a : Fin m, xyWt m hm (xyX m a) = (m : ℝ) + 1 := by
  have hterm (a : Fin m) :
      xyWt m hm (xyX m a) = (1 : ℝ) + if a = ⟨0, hm⟩ then 1 else 0 := by
    dsimp only [xyWt, xyX, xyOneHot]
    by_cases ha : a = ⟨0, hm⟩
    · subst ha
      norm_num
    · have hne : Fin.castAdd m ⟨0, hm⟩ ≠ Fin.castAdd m a :=
        fun h => ha (Fin.castAdd_injective m m h).symm
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, ha, add_zero]
  simp only [hterm, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sum_ite_eq', mem_univ, ↓reduceIte]

private theorem xyScheme_wtSnd {m : ℕ} (hm : 0 < m) (b : Fin m) :
    (xyScheme m hm).wtSnd (xyY m b) = (m : ℝ) + 1 := by
  rw [WeightScheme.wtSnd, xyScheme, sum_filter, sum_product_right]
  rw [sum_eq_single (xyY m b)]
  · simp only [↓reduceIte, sum_image (fun _ _ _ _ h => xyX_inj m h), sum_xyWt hm]
  · exact fun _ _ hy => sum_eq_zero fun _ _ => ite_eq_right hy
  · exact fun h => absurd (mem_image_of_mem _ (mem_univ b)) h

private theorem xyScheme_loadFst {m : ℕ} (hm : 0 < m) (a : Fin m) (i : Fin (m + m)) :
    (xyScheme m hm).loadFst (xyX m a) i =
      if i = Fin.castAdd m a then m * xyWt m hm (xyX m a)
      else if ∃ b, i = Fin.natAdd m b then xyWt m hm (xyX m a) else 0 := by
  rw [WeightScheme.loadFst, xyScheme, sum_filter, sum_product, sum_eq_single (xyX m a)]
  · simp only [and_true, sum_image (fun _ _ _ _ h => xyY_inj m h)]
    have hsum := sum_oneHot_diff (p := Fin.castAdd m a) (i := i) (g := Fin.natAdd m)
      (f := fun _ => xyWt m hm (xyX m a)) (Fin.natAdd_injective m m) (Fin.castAdd_ne_natAdd a)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, dite_eq_ite] at hsum
    exact hsum
  · exact fun _ _ hx => sum_eq_zero fun _ _ => ite_eq_right fun h => hx h.2
  · exact fun h => absurd (mem_image_of_mem _ (mem_univ a)) h

private theorem xyScheme_loadSnd {m : ℕ} (hm : 0 < m) (b : Fin m) (i : Fin (m + m)) :
    (xyScheme m hm).loadSnd (xyY m b) i =
      if i = Fin.natAdd m b then (m : ℝ) + 1
      else if h : ∃ a, i = Fin.castAdd m a then xyWt m hm (xyX m h.choose) else 0 := by
  rw [WeightScheme.loadSnd, xyScheme, sum_filter, sum_product_right, sum_eq_single (xyY m b)]
  · simp only [and_true, sum_image (fun _ _ _ _ h => xyX_inj m h), ne_comm (a := xyX m _ i)]
    have hsum := sum_oneHot_diff (p := Fin.natAdd m b) (i := i) (g := Fin.castAdd m)
      (f := fun a => xyWt m hm (xyX m a)) (Fin.castAdd_injective m m)
      (fun a => (Fin.castAdd_ne_natAdd a b).symm)
    rw [sum_xyWt hm] at hsum
    exact hsum
  · exact fun _ _ hy => sum_eq_zero fun _ _ => ite_eq_right fun h => hy h.2
  · exact fun h => absurd (mem_image_of_mem _ (mem_univ b)) h

private theorem xyScheme_pairwise_bound {m : ℕ} (hm : 2 ≤ m) :
    ∀ p ∈ (xyScheme m (by omega)).R, ∀ i, p.1 i ≠ p.2 i → 0 < (xyScheme m (by omega)).w p →
      ((m : ℝ) + 1) / 2 *
          ((xyScheme m (by omega)).loadFst p.1 i * (xyScheme m (by omega)).loadSnd p.2 i) ≤
        (xyScheme m (by omega)).wtFst p.1 * (xyScheme m (by omega)).wtSnd p.2 := by
  intro p hp i hi _
  obtain ⟨hx, hy⟩ := mem_product.1 hp
  obtain ⟨a, _, ha⟩ := mem_image.1 hx
  obtain ⟨b, _, hb⟩ := mem_image.1 hy
  rw [← ha, ← hb] at hi ⊢
  rw [xyScheme_loadFst, xyScheme_loadSnd, xyScheme_wtFst, xyScheme_wtSnd]
  have hc_le : xyWt m (by omega) (xyX m a) ≤ 2 := xyWt_le_two (by omega) _
  have hc_pos : 0 < xyWt m (by omega) (xyX m a) := xyWt_pos (by omega) _
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases hL : i = Fin.castAdd m a
  · subst hL
    have hR : Fin.castAdd m a ≠ Fin.natAdd m b := Fin.castAdd_ne_natAdd a b
    have hex : ∃ a', Fin.castAdd m a = Fin.castAdd m a' := ⟨a, rfl⟩
    have hch : hex.choose = a := Fin.castAdd_injective m m hex.choose_spec.symm
    simp only [hR, hex, hch, ↓reduceIte, ↓reduceDIte]
    calc ((m : ℝ) + 1) / 2 * (m * xyWt m (by omega) (xyX m a) * xyWt m (by omega) (xyX m a))
        = (m * ((m : ℝ) + 1) * xyWt m (by omega) (xyX m a)) *
            (xyWt m (by omega) (xyX m a) / 2) := by ring
      _ ≤ (m * ((m : ℝ) + 1) * xyWt m (by omega) (xyX m a)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = m * xyWt m (by omega) (xyX m a) * (m + 1) := by ring
  · by_cases hR : i = Fin.natAdd m b
    · subst hR
      have hex : ∃ b', Fin.natAdd m b = Fin.natAdd m b' := ⟨b, rfl⟩
      simp only [hL, hex, ↓reduceIte]
      calc ((m : ℝ) + 1) / 2 * (xyWt m (by omega) (xyX m a) * ((m : ℝ) + 1))
          = (xyWt m (by omega) (xyX m a) * ((m : ℝ) + 1)) * (((m : ℝ) + 1) / 2) := by ring
        _ ≤ (xyWt m (by omega) (xyX m a) * ((m : ℝ) + 1)) * m :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = m * xyWt m (by omega) (xyX m a) * (m + 1) := by ring
    · exfalso
      exact hi (by simp only [xyX, xyY, xyOneHot, hL, hR, decide_false])

-- Non-constant-weight separation at `m = 7`: per-endpoint `Alb₃` (Theorem 3) bounds on
-- `xyScheme 7` force `mA ≤ 1`, `mB ≤ 1` (`√(mA * mB) ≤ 1`), whereas pairwise `Alb₄`
-- (Theorem 11) achieves `M = 4` (`√M = 2 > 1`).
example :
    let S := xyScheme 7 (by omega)
    S.w (xyX 7 0, xyY 7 0) ≠ S.w (xyX 7 1, xyY 7 0) ∧
    (∀ {mA mB : ℝ},
      (∀ x ∈ S.R.image Prod.fst, ∀ i, mA * S.loadFst x i ≤ S.wtFst x) →
      (∀ y ∈ S.R.image Prod.snd, ∀ i, mB * S.loadSnd y i ≤ S.wtSnd y) →
      mA ≤ 1 ∧ mB ≤ 1) ∧
    (∀ p ∈ S.R, ∀ i, p.1 i ≠ p.2 i → 0 < S.w p →
      (4 : ℝ) * (S.loadFst p.1 i * S.loadSnd p.2 i) ≤ S.wtFst p.1 * S.wtSnd p.2) := by
  intro S
  refine ⟨by norm_num [S, xyScheme, xyWt, xyX, xyOneHot, Fin.ext_iff], ?_, ?_⟩
  · intro mA mB hA hB
    have hx : xyX 7 0 ∈ S.R.image Prod.fst := mem_image.2
      ⟨(xyX 7 0, xyY 7 0), mem_product.2 ⟨mem_image_of_mem _ (mem_univ _),
        mem_image_of_mem _ (mem_univ _)⟩, rfl⟩
    have hy : xyY 7 0 ∈ S.R.image Prod.snd := mem_image.2
      ⟨(xyX 7 0, xyY 7 0), mem_product.2 ⟨mem_image_of_mem _ (mem_univ _),
        mem_image_of_mem _ (mem_univ _)⟩, rfl⟩
    have hA' := hA (xyX 7 0) hx (Fin.castAdd 7 0)
    have hB' := hB (xyY 7 0) hy (Fin.natAdd 7 0)
    rw [xyScheme_loadFst, xyScheme_wtFst] at hA'
    rw [xyScheme_loadSnd, xyScheme_wtSnd] at hB'
    simp only [↓reduceIte, Nat.cast_ofNat] at hA' hB'
    have hc : 0 < xyWt 7 (by omega) (xyX 7 0) := xyWt_pos (by omega) _
    exact ⟨by nlinarith, by nlinarith⟩
  · simpa only [Nat.cast_ofNat, show ((7 : ℝ) + 1) / 2 = 4 by norm_num] using
      xyScheme_pairwise_bound (m := 7) (by omega)

private def xy2Acc : Finset (Fin (2 + 2) × Bool × Bool) :=
  univ.filter fun p => p.2.1 || p.2.2

private theorem count2Alg_accept_xy2 {p : BitString (2 + 2) × BitString (2 + 2)}
    (hp : p ∈ (xyScheme 2 (by omega)).R) :
    1 - (0 : ℝ) ≤ measureProb (run (count2Alg 2) (count2Init 2) p.1 2) xy2Acc := by
  obtain ⟨a, _, ha⟩ := mem_image.1 (mem_product.1 hp).1
  rw [run_count2Alg, measureProb_ket]
  have hmem : ((1 : Fin (2 + 2)), p.1 1, p.1 0) ∈ xy2Acc := by
    rw [xy2Acc, mem_filter, ← ha]
    refine ⟨mem_univ _, ?_⟩
    fin_cases a <;> decide
  simp only [hmem, ite_true, sub_zero, le_refl]

private theorem count2Alg_reject_xy2 {p : BitString (2 + 2) × BitString (2 + 2)}
    (hp : p ∈ (xyScheme 2 (by omega)).R) :
    measureProb (run (count2Alg 2) (count2Init 2) p.2 2) xy2Acc ≤ 0 := by
  obtain ⟨b, _, hb⟩ := mem_image.1 (mem_product.1 hp).2
  rw [run_count2Alg, measureProb_ket]
  have hnot : ((1 : Fin (2 + 2)), p.2 1, p.2 0) ∉ xy2Acc := by
    rw [xy2Acc, mem_filter, ← hb]
    fin_cases b <;> decide
  simp only [hnot, ite_false, le_refl]

private theorem xyScheme2_weightSum_pos : 0 < (xyScheme 2 (by omega)).weightSum := by
  have hp : (xyX 2 0, xyY 2 0) ∈ (xyScheme 2 (by omega)).R :=
    mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
  exact lt_of_lt_of_le (xyWt_pos (by omega) _) (single_le_sum (xyScheme 2 (by omega)).w_nonneg hp)

-- Positive concrete `2`-query instantiation of pairwise `Alb₄` (Theorem 11,
-- `one_sub_two_mul_sqrt_mul_sqrt_le_of_load_mul_le`) on the non-constant-weight scheme
-- `xyScheme 2` (`M = 3 / 2`, `√(3 / 2) > 1`) via the shared `count2Alg` fixture.
example : (1 - 2 * √((0 : ℝ) * (1 - 0))) * √(3 / 2 : ℝ) ≤ 2 * (2 : ℕ) := by
  let S := xyScheme 2 (by omega)
  refine S.one_sub_two_mul_sqrt_mul_sqrt_le_of_load_mul_le (count2Alg 2)
    (norm_ket ((0 : Fin (2 + 2)), false, false)) 2 xyScheme2_weightSum_pos xy2Acc (ε := 0)
    (fun _ hp => count2Alg_accept_xy2 hp) (fun _ hp => count2Alg_reject_xy2 hp)
    (by norm_num) (M := 3 / 2) (by norm_num) ?_
  simpa only [Nat.cast_ofNat, show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num] using
    xyScheme_pairwise_bound (m := 2) (by omega)

-- Boundary witness 1 (`M = 0` with non-degenerate `ε = 0`): exercises the `M = 0` branch of
-- `one_sub_two_mul_sqrt_mul_sqrt_le_of_load_mul_le` on `readBit`.
example : (1 - 2 * √((0 : ℝ) * (1 - 0))) * √(0 : ℝ) ≤ 2 * (1 : ℕ) := by
  let S : WeightScheme (Fin 1) Bool :=
    { R := bitPair1, w := fun _ => 1, u := fun _ _ => 1, v := fun _ _ => 1
      w_nonneg := fun _ _ => zero_le_one, u_nonneg := fun _ _ _ _ => zero_le_one
      v_nonneg := fun _ _ _ _ => zero_le_one, sq_le := fun _ _ _ _ => by norm_num }
  have hW : 0 < S.weightSum := by simp [S, WeightScheme.weightSum, bitPair1]
  refine S.one_sub_two_mul_sqrt_mul_sqrt_le_of_load_mul_le readBit norm_ψ₀ 1 hW accept (ε := 0)
    ?_ ?_ (by norm_num) (M := 0) le_rfl ?_
  · intro p hp
    rcases mem_singleton.1 hp with rfl
    rw [measureProb_readBit]
    simp [bitVal]
  · intro p hp
    rcases mem_singleton.1 hp with rfl
    rw [measureProb_readBit]
    simp [bitVal]
  · intro p _ i _ _
    rw [zero_mul]
    exact mul_nonneg (S.wtFst_nonneg _) (S.wtSnd_nonneg _)

private def zeroWtP1 : BitString 2 × BitString 2 := (fun _ => false, fun i => decide (i = 0))
private def zeroWtP0 : BitString 2 × BitString 2 := (fun i => decide (i = 1), fun _ => true)

private def zeroWtScheme : WeightScheme (Fin 2) Bool where
  R := {zeroWtP1, zeroWtP0}
  w p := if p = zeroWtP1 then 1 else 0
  u _ _ := 1
  v _ _ := 1
  w_nonneg _ _ := by split_ifs <;> norm_num
  u_nonneg _ _ _ _ := zero_le_one
  v_nonneg _ _ _ _ := zero_le_one
  sq_le _ _ _ _ := by split_ifs <;> norm_num

-- Boundary witness 2 (`w p = 0` guard): adding a zero-weight pair `zeroWtP0` with nonzero loads
-- violates `1 * (loadFst * loadSnd) ≤ wtFst * wtSnd` at `zeroWtP0`, yet the `0 < S.w p` guard
-- allows `one_sub_mul_sqrt_le_of_load_mul_le` at `M = 1` on a `1`-query bit-0 reader (`δ = 0`).
example :
    ¬ ((1 : ℝ) * (zeroWtScheme.loadFst zeroWtP0.1 0 * zeroWtScheme.loadSnd zeroWtP0.2 0) ≤
        zeroWtScheme.wtFst zeroWtP0.1 * zeroWtScheme.wtSnd zeroWtP0.2) ∧
      (1 - (0 : ℝ)) * √(1 : ℝ) ≤ 2 * (1 : ℕ) := by
  have hne_p : zeroWtP1 ≠ zeroWtP0 := by decide
  have hne_x : zeroWtP1.1 ≠ zeroWtP0.1 := by decide
  have hne_y : zeroWtP1.2 ≠ zeroWtP0.2 := by decide
  have hd0 : zeroWtP0.1 0 ≠ zeroWtP0.2 0 := by decide
  have hd1 : zeroWtP1.1 0 ≠ zeroWtP1.2 0 := by decide
  refine ⟨?_, ?_⟩
  · have hwf : zeroWtScheme.wtFst zeroWtP0.1 = 0 := by
      rw [WeightScheme.wtFst, zeroWtScheme, sum_filter, sum_pair hne_p]
      simp only [hne_x, hne_p.symm, ↓reduceIte, zero_add]
    have hlf : zeroWtScheme.loadFst zeroWtP0.1 0 = 1 := by
      rw [WeightScheme.loadFst, zeroWtScheme, sum_filter, sum_pair hne_p]
      simp only [hne_x, and_false, and_true, ↓reduceIte, zero_add]
      exact ite_eq_left hd0
    have hls : zeroWtScheme.loadSnd zeroWtP0.2 0 = 1 := by
      rw [WeightScheme.loadSnd, zeroWtScheme, sum_filter, sum_pair hne_p]
      simp only [hne_y, and_false, and_true, ↓reduceIte, zero_add]
      exact ite_eq_left hd0
    rw [hwf, hlf, hls]
    norm_num
  · have hW : 0 < zeroWtScheme.weightSum := by
      rw [WeightScheme.weightSum, zeroWtScheme, sum_pair hne_p]
      simp only [hne_p.symm, ↓reduceIte, add_zero]
      norm_num
    let alg : ℕ → State 2 Unit →ₗᵢ[ℂ] State 2 Unit :=
      bitQueryAlg 1 (fun _ => 1) LinearIsometry.id LinearIsometry.id
    have hrun (x : BitString 2) : run alg (ket (0, false, ())) x 1 = ket (0, x 0, ()) := by
      dsimp only [alg]
      rw [run_bitQueryAlg, LinearIsometry.id_apply, LinearIsometry.id_apply, permute_ket]
      congr 1
      simp [bitQueryPerm, bitFlip_apply]
    refine zeroWtScheme.one_sub_mul_sqrt_le_of_load_mul_le alg
      (norm_ket ((0 : Fin 2), false, ())) 1 hW (δ := 0) ?_ zero_le_one ?_
    · intro p hp
      rw [hrun, hrun]
      have hne_ket : ((0 : Fin 2), p.1 0, ()) ≠ (0, p.2 0, ()) := fun h => by
        rcases mem_insert.1 hp with rfl | hp'
        · exact hd1 (congrArg (fun q => q.2.1) h)
        · rcases mem_singleton.1 hp' with rfl
          exact hd0 (congrArg (fun q => q.2.1) h)
      have hinner : inner ℂ (ket ((0 : Fin 2), p.1 0, ())) (ket ((0 : Fin 2), p.2 0, ())) = 0 := by
        simp [ket, EuclideanSpace.inner_single_left, hne_ket]
      rw [hinner, norm_zero]
    · intro p _ i hi hwp
      have hp1 : p = zeroWtP1 := by
        by_contra h
        simp only [zeroWtScheme, h, ↓reduceIte, lt_self_iff_false] at hwp
      subst hp1
      have hi0 : i = 0 := by
        fin_cases i
        · rfl
        · exact absurd rfl hi
      subst hi0
      rw [WeightScheme.wtFst, WeightScheme.wtSnd, WeightScheme.loadFst, WeightScheme.loadSnd]
      simp only [zeroWtScheme, sum_filter, sum_pair hne_p, hne_x.symm, hne_y.symm, and_false,
        and_true, ↓reduceIte, add_zero, ite_eq_left hd1]
      norm_num

end CslibFrontierTests.QuantumGeneralAdversary
