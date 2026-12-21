/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Regular
public import CslibFrontier.Crypto.Primitives.PRG.SpectrallyScheduledINW.SpectralComposition
import CslibFrontier.Crypto.Primitives.PRG.SpectrallyScheduledINW.DoublyExpSchedule
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.List.FoldlIdx
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular non-permutation `w / 2` transpose-energy blowup obstruction

While every regular read-once branching program (`ReadOnceProgram.IsRegular`) preserves forward
`ℓ²` energy in expectation (`expect_normSq_fnMat_mulVec_of_isRegular`), this module exhibits an
explicit regular non-permutation ROBP whose transpose transition matrices blow up `ℓ²` energy on
`1^⊥` by `w / 2` on **every** input string:

* `shiftRegisterROBP k` (`k ≥ 2`) is the `(k - 1)`-step binary shift register on `w = 2 ^ k`
  states (`s ↦ (2 * s + b) mod 2 ^ k`), which is regular (`shiftRegisterROBP_isRegular`).
* For the canonical mean-zero unit vector `parityUnitVec k` (`s ↦ (-1)^(s mod 2) / √(2 ^ k)`,
  `sum_parityUnitVec`, `sum_sq_parityUnitVec`), every input `z : BitString (k - 1)` satisfies
  `‖M(z)ᵀ (parityUnitVec k)‖₂² = 2 ^ k / 2` (`shiftRegisterROBP_transpose_energy_eq`).

This obstructs extending the width-free permutation spectral-composition lemma
(`bilinearBound_inwStepMat_sub_expectMat_perm`) directly to general regular non-permutation ROBPs.

## Main definitions

* `Cslib.Crypto.PRG.INW.shiftRegisterROBP`: `(k - 1)`-step binary shift register on `2 ^ k` states.
* `Cslib.Crypto.PRG.INW.parityUnitVec`: alternating mean-zero unit vector on `Fin (2 ^ k)`.

## Main results

* `Cslib.Crypto.PRG.INW.expect_normSq_fnMat_mulVec_of_isRegular`: forward `ℓ²`-energy conservation
  in expectation for all regular ROBPs.
* `Cslib.Crypto.PRG.INW.shiftRegisterROBP_isRegular`: regularity of `shiftRegisterROBP k` for
  every `k ≥ 1`.
* `Cslib.Crypto.PRG.INW.sum_parityUnitVec`, `Cslib.Crypto.PRG.INW.sum_sq_parityUnitVec`:
  `parityUnitVec k` is a unit vector in `1^⊥`.
* `Cslib.Crypto.PRG.INW.shiftRegisterROBP_transpose_energy_eq`: exact `2 ^ k / 2` transpose
  `ℓ²`-energy blowup on every input `z : BitString (k - 1)` for `k ≥ 2`.

## Implementation notes

* The transpose-energy witness vector is factored into the named definition `parityUnitVec` with
  standalone mean-zero and unit-norm lemmas (`sum_parityUnitVec`, `sum_sq_parityUnitVec`),
  eliminating inline `let`-bindings and 3-conjunct conclusions from
  `shiftRegisterROBP_transpose_energy_eq`.
* Multi-step shift-register evaluation is characterized arithmetically via `bitValNat` in
  `shiftRegister_foldlIdx_val`, reducing the full `(k - 1)`-step map to a two-valued parity
  projection onto `{bitValNat z, bitValNat z + 2 ^ (k - 1)}`.

## References

* [M. Braverman, A. Rao, R. Raz, A. Yehudayoff, *Pseudorandom Generators for Regular Branching
  Programs*][BRRY2014]
-/

public section

namespace Cslib.Crypto.PRG.INW

open Cslib Cslib.BitString Cslib.BranchingPrograms Finset
open scoped BigOperators

section RegularForwardEnergy

variable {L w : ℕ}

private theorem sum_uniBitMat_col_of_isRegular {P : ReadOnceProgram L (Fin w) Bool}
    (hreg : P.IsRegular) :
    ∀ (m t : ℕ) (j : Fin w), ∑ i, uniBitMat P.stepAt t m i j = 1
  | 0, t, j => by simp [uniBitMat, uniSymMat, fnMat]
  | m + 1, t, j => by
    have h1 (s' : Fin w) : ∑ s, uniBitMat P.stepAt t 1 s s' = 1 := by
      by_cases ht : t < L
      · rw [uniBitMat, uniSymMat_one_eq_stepAvgMat P ht]
        simp only [stepAvgMat, Fintype.expect_bool, fnMat, ← sum_div, sum_add_distrib, sum_boole]
        have : (#{u : Fin w | P.step ⟨t, ht⟩ u false = s'} : ℝ) +
            #{u : Fin w | P.step ⟨t, ht⟩ u true = s'} = 2 := by exact_mod_cast hreg ⟨t, ht⟩ s'
        linarith
      · simp only [uniBitMat, uniSymMat, fnMat, List.ofFn_succ, List.ofFn_zero, List.foldlIdx_cons,
          List.foldlIdx_nil, ReadOnceProgram.stepAt, ht, ↓reduceDIte, sum_ite_eq', mem_univ,
          ↓reduceIte, Fintype.expect_const]
    rw [Nat.add_comm m 1, uniBitMat, uniSymMat_add]
    exact (sum_comm (f := fun i s => uniBitMat P.stepAt t 1 i s *
      uniBitMat P.stepAt (t + 1) m s j)).trans (by
        simp [← sum_mul, h1, sum_uniBitMat_col_of_isRegular hreg m (t + 1) j])

/-- **Forward `ℓ²`-energy conservation for all regular ROBPs**:
for every regular ROBP `P : ReadOnceProgram L (Fin w) Bool` and every vector `v : Fin w → ℝ`,
`𝔼 y, ‖M_P(y) v‖₂² = ‖v‖₂²`. -/
theorem expect_normSq_fnMat_mulVec_of_isRegular {P : ReadOnceProgram L (Fin w) Bool}
    (hreg : P.IsRegular) (v : Fin w → ℝ) :
    𝔼 y : BitString L,
        ∑ s, (∑ t, fnMat (fun u => (List.ofFn y).foldlIdx P.stepAt u 0) s t * v t) ^ 2 =
      ∑ s, v s ^ 2 := by
  have hterm (y : BitString L) (s : Fin w) :
      (∑ t, fnMat (fun u => (List.ofFn y).foldlIdx P.stepAt u 0) s t * v t) ^ 2 =
        ∑ t, fnMat (fun u => (List.ofFn y).foldlIdx P.stepAt u 0) s t * v t ^ 2 := by
    simp [fnMat]
  simp only [hterm, expect_sum_comm, ← expect_mul]
  rw [sum_comm]
  change ∑ t, ∑ s, uniBitMat P.stepAt 0 L s t * v t ^ 2 = _
  simp only [← sum_mul, sum_uniBitMat_col_of_isRegular hreg L 0, one_mul]

end RegularForwardEnergy

section ShiftRegister

/-- The `(k - 1)`-step binary shift register on `2 ^ k` states
(`step _ s b = (2 * s + b) mod 2 ^ k`). -/
@[expose] def shiftRegisterROBP (k : ℕ) : ReadOnceProgram (k - 1) (Fin (2 ^ k)) Bool where
  start := ⟨0, by positivity⟩
  step _ s b := ⟨(2 * s.val + if b then 1 else 0) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
  accept _ := false

/-- The alternating parity unit vector `s ↦ (-1)^(s mod 2) / √(2 ^ k)` in `1^⊥` on
`Fin (2 ^ k)`. -/
@[expose] noncomputable def parityUnitVec (k : ℕ) : Fin (2 ^ k) → ℝ :=
  fun s => (if s.val % 2 = 0 then (1 : ℝ) else -1) / Real.sqrt (2 ^ k)

/-- For every `k ≥ 1`, the binary shift register on `2 ^ k` states is a regular ROBP. -/
theorem shiftRegisterROBP_isRegular {k : ℕ} (hk : 1 ≤ k) :
    (shiftRegisterROBP k).IsRegular := by
  intro t v
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hpos : 0 < 2 ^ (k - 1) := by positivity
  let u₀ : Fin (2 ^ k) := ⟨v.val / 2, by omega⟩
  let u₁ : Fin (2 ^ k) := ⟨v.val / 2 + 2 ^ (k - 1), by omega⟩
  have hstep (u : Fin (2 ^ k)) (b : Bool) :
      (shiftRegisterROBP k).step t u b = v ↔
        decide (v.val % 2 = 1) = b ∧ (u = u₀ ∨ u = u₁) := by
    simp only [shiftRegisterROBP, Fin.ext_iff, u₀, u₁]
    by_cases hu : u.val < 2 ^ (k - 1)
    · rw [Nat.mod_eq_of_lt (by split_ifs <;> omega)]
      cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, decide_eq_true_eq] <;>
        omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by split_ifs <;> omega)]
      cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, decide_eq_true_eq] <;>
        omega
  have hset (b : Bool) :
      ({u : Fin (2 ^ k) | (shiftRegisterROBP k).step t u b = v} : Finset (Fin (2 ^ k))) =
        if decide (v.val % 2 = 1) = b then {u₀, u₁} else ∅ := by
    ext u
    split_ifs with hb <;> simp [hstep, hb]
  have hu_ne : u₀ ≠ u₁ :=
    Fin.ne_of_val_ne (Nat.ne_of_lt <| show v.val / 2 < v.val / 2 + 2 ^ (k - 1) by omega)
  rw [hset false, hset true]
  cases decide (v.val % 2 = 1) <;> simp [Finset.card_pair hu_ne]

private theorem card_even_fin_two_pow {k : ℕ} (hk : 1 ≤ k) :
    #{s : Fin (2 ^ k) | s.val % 2 = 0} = 2 ^ (k - 1) := by
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [← Fintype.card_fin (2 ^ (k - 1)), ← card_univ]
  exact Finset.card_nbij' (fun s => ⟨s.val / 2, by omega⟩) (fun i => ⟨2 * i.val, by omega⟩)
    (fun _ _ => mem_univ _) (fun _ _ => by simp)
    (fun s hs => Fin.ext (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (mem_filter.mp hs).2)))
    (fun i _ => Fin.ext (Nat.mul_div_cancel_left i.val two_pos))

private theorem card_odd_fin_two_pow {k : ℕ} (hk : 1 ≤ k) :
    #{s : Fin (2 ^ k) | s.val % 2 ≠ 0} = 2 ^ (k - 1) := by
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ k))))
    (p := fun s : Fin (2 ^ k) => s.val % 2 = 0)
  simp only [card_univ, Fintype.card_fin, card_even_fin_two_pow hk, ← ne_eq] at this
  omega

/-- The alternating parity vector `parityUnitVec k` has mean zero for every `k ≥ 1`. -/
theorem sum_parityUnitVec {k : ℕ} (hk : 1 ≤ k) :
    ∑ s, parityUnitVec k s = 0 := by
  simp only [parityUnitVec, ← sum_div, sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_neg,
    ← ne_eq, card_even_fin_two_pow hk, card_odd_fin_two_pow hk, add_neg_cancel, zero_div]

/-- The alternating parity vector `parityUnitVec k` has unit `ℓ²` norm. -/
theorem sum_sq_parityUnitVec (k : ℕ) :
    ∑ s, parityUnitVec k s ^ 2 = 1 := by
  have hw : (2 ^ k : ℝ) ≠ 0 := by positivity
  simp only [parityUnitVec, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ k),
    apply_ite (· ^ 2), one_pow, neg_one_sq, ite_self, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one_div_cancel hw]

private def bitValNat : {m : ℕ} → BitString m → ℕ
  | 0, _ => 0
  | m + 1, z => 2 * bitValNat (Fin.init z) + if z (Fin.last m) then 1 else 0

private theorem bitValNat_lt : ∀ {m : ℕ} (z : BitString m), bitValNat z < 2 ^ m
  | 0, _ => Nat.zero_lt_one
  | m + 1, z => by
    have := bitValNat_lt (Fin.init z)
    rw [bitValNat, pow_succ']
    split_ifs <;> omega

private theorem shiftRegister_foldlIdx_val {k : ℕ} :
    ∀ (m : ℕ), m ≤ k - 1 → ∀ (z : BitString m) (s : Fin (2 ^ k)),
      ((List.ofFn z).foldlIdx (shiftRegisterROBP k).stepAt s 0).val =
        (2 ^ m * s.val + bitValNat z) % 2 ^ k
  | 0, _, _, s => by simp [bitValNat, Nat.mod_eq_of_lt s.isLt]
  | m + 1, hm, z, s => by
    have hstep (r : Fin (2 ^ k)) (b : Bool) :
        ((shiftRegisterROBP k).step ⟨m, by omega⟩ r b).val =
          (2 * r.val + if b then 1 else 0) % 2 ^ k := rfl
    rw [List.ofFn_succ', List.concat_eq_append, List.foldlIdx_append, List.length_ofFn,
      Nat.zero_add, List.foldlIdx_cons, List.foldlIdx_nil,
      show (fun i => z i.castSucc) = Fin.init z from rfl]
    simp only [ReadOnceProgram.stepAt, show m < k - 1 by omega, ↓reduceDIte, hstep, bitValNat]
    rw [shiftRegister_foldlIdx_val m (by omega) (Fin.init z) s, Nat.add_mod, Nat.mul_mod,
      Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, pow_succ']
    congr 1
    ring

/-- After all `k - 1` steps on input `z`, `shiftRegisterROBP k` maps every even state to `t₀`
(with value `bitValNat z`) and every odd state to `t₁` (with value `bitValNat z + 2 ^ (k - 1)`). -/
private theorem shiftRegister_foldlIdx_full {k : ℕ} (hk : 2 ≤ k) (z : BitString (k - 1))
    {t₀ t₁ : Fin (2 ^ k)} (ht₀ : t₀.val = bitValNat z)
    (ht₁ : t₁.val = bitValNat z + 2 ^ (k - 1)) (s : Fin (2 ^ k)) :
    (List.ofFn z).foldlIdx (shiftRegisterROBP k).stepAt s 0 =
      if s.val % 2 = 0 then t₀ else t₁ := by
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hZlt := bitValNat_lt z
  have hs : s.val = 2 * (s.val / 2) + if s.val % 2 = 0 then 0 else 1 := by split_ifs <;> omega
  apply Fin.ext
  rw [shiftRegister_foldlIdx_val (k - 1) le_rfl z s,
    show 2 ^ (k - 1) * s.val + bitValNat z =
      (bitValNat z + if s.val % 2 = 0 then 0 else 2 ^ (k - 1)) + s.val / 2 * 2 ^ k by
      split_ifs at hs ⊢ <;> nlinarith,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by split_ifs <;> omega)]
  split_ifs <;> omega

/-- **Exact `w / 2` regular non-permutation transpose-energy blowup**:
for every `k ≥ 2` (`w = 2 ^ k ≥ 4`) and every input `z : BitString (k - 1)` to the regular shift
register `shiftRegisterROBP k`, the transpose transition matrix maps the mean-zero unit vector
`parityUnitVec k` (`sum_parityUnitVec`, `sum_sq_parityUnitVec`) to a vector of squared `ℓ²` norm
`2 ^ k / 2`. -/
theorem shiftRegisterROBP_transpose_energy_eq {k : ℕ} (hk : 2 ≤ k) (z : BitString (k - 1)) :
    ∑ t, (∑ s, fnMat (fun r => (List.ofFn z).foldlIdx (shiftRegisterROBP k).stepAt r 0) s t *
        parityUnitVec k s) ^ 2 = (2 ^ k : ℝ) / 2 := by
  have hk1 : 1 ≤ k := by omega
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk1]
  have hpos : 0 < 2 ^ (k - 1) := by positivity
  have hZlt := bitValNat_lt z
  let t₀ : Fin (2 ^ k) := ⟨bitValNat z, by omega⟩
  let t₁ : Fin (2 ^ k) := ⟨bitValNat z + 2 ^ (k - 1), by omega⟩
  have ht_ne : t₀ ≠ t₁ := Fin.ne_of_val_ne (Nat.ne_of_lt (by dsimp only [t₀, t₁]; omega))
  have hcol (t : Fin (2 ^ k)) :
      ∑ s, fnMat (fun r => (List.ofFn z).foldlIdx (shiftRegisterROBP k).stepAt r 0) s t *
          parityUnitVec k s =
        ((if t₀ = t then (1 : ℝ) else 0) - if t₁ = t then 1 else 0) *
          ((2 ^ (k - 1) : ℝ) / Real.sqrt (2 ^ k)) := by
    calc ∑ s, fnMat (fun r => (List.ofFn z).foldlIdx (shiftRegisterROBP k).stepAt r 0) s t *
            parityUnitVec k s
        = (∑ _ ∈ univ.filter (fun s : Fin (2 ^ k) => s.val % 2 = 0),
              if t₀ = t then (Real.sqrt (2 ^ k))⁻¹ else 0) +
          ∑ _ ∈ univ.filter (fun s : Fin (2 ^ k) => ¬ s.val % 2 = 0),
              if t₁ = t then -1 / Real.sqrt (2 ^ k) else 0 := by
            rw [← sum_filter_add_sum_filter_not univ (fun s : Fin (2 ^ k) => s.val % 2 = 0)]
            congr 1 <;> refine sum_congr rfl fun s hs => by
              simp [fnMat, shiftRegister_foldlIdx_full hk z (t₀ := t₀) (t₁ := t₁) rfl rfl,
                parityUnitVec, (mem_filter.mp hs).2]
      _ = _ := by
            simp only [sum_const, nsmul_eq_mul, ← ne_eq, card_even_fin_two_pow hk1,
              card_odd_fin_two_pow hk1, Nat.cast_pow, Nat.cast_ofNat]
            split_ifs <;> ring
  simp_rw [hcol, mul_pow, ← sum_mul]
  have hsum2 : ∑ t : Fin (2 ^ k),
      ((if t₀ = t then (1 : ℝ) else 0) - if t₁ = t then 1 else 0) ^ 2 = 2 := by
    simp [sub_sq, sum_add_distrib, sum_sub_distrib, ht_ne]
    norm_num
  have hpowR : (2 : ℝ) * (2 ^ (k - 1) : ℝ) = (2 ^ k : ℝ) := by exact_mod_cast hpow
  rw [hsum2, div_pow, Real.sq_sqrt (by positivity), ← hpowR]
  field_simp

end ShiftRegister

end Cslib.Crypto.PRG.INW
