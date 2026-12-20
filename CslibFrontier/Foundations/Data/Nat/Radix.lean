/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate

/-!
# Fixed-length radix arithmetic

These lemmas use Mathlib's `Nat.ofDigits` and `finFunctionFinEquiv` to relate fixed tuples
of digits, exact carry equations, and ordinary natural-number values. No modular overflow is
implicit in a carry equation.

## Main definitions

* `Cslib.Radix.digit`, `Cslib.Radix.replaceDigit`: fixed-position digit extraction and replacement.
* `Cslib.Radix.pack`: little-endian finite-tuple packing with a fixed enumeration.
* `Cslib.Radix.component`: extraction using the same finite-tuple enumeration.

## Main results

* `Nat.ofDigits_ofFn_eq_sum`: fixed tuples have the usual weighted value.
* `Nat.exists_ofDigits_ofFn`: every value below the fixed capacity has bounded digits.
* `Nat.radix_carry_split`: one exact low-digit equation and its remaining carry.
* `Cslib.Radix.replaceDigit_finFunctionFinEquiv`: replacing a packed digit updates one coordinate.
* `Cslib.Radix.component_pack`, `Cslib.Radix.pack_lt`: recovery and capacity for tuples indexed
  by any fixed finite type, independently of a machine or resource model.
* `finFunctionFinEquiv_snoc`, `finFunctionFinEquiv_eq_of_high_zero`,
  `finFunctionFinEquiv_lt_pow_iff`, `finFunctionFinEquiv_lt_iff`: highest-digit splitting,
  zero high digits, power bounds, and colexicographic order for `finFunctionFinEquiv`.

## References

The application to full-tuple numeric predicates follows [Immerman1999], Exercise 1.33(3).
-/

@[expose] public section

namespace Nat

/-- The value of `d + 1` digits is the first digit plus `B` times the value of the remaining
digits. -/
theorem ofDigits_ofFn_succ {d : ℕ} (B : ℕ) (x : Fin (d + 1) → ℕ) :
    ofDigits B (List.ofFn x) = x 0 + B * ofDigits B (List.ofFn (fun i => x i.succ)) := by
  rw [List.ofFn_succ, ofDigits_cons]

/-- The value of a tuple `x` of digits in base `B` is `∑ i, x i * B ^ i`. -/
theorem ofDigits_ofFn_eq_sum {d : ℕ} (B : ℕ) (x : Fin d → ℕ) :
    ofDigits B (List.ofFn x) = ∑ i, x i * B ^ i.val := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ofDigits_ofFn_succ, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.pow_zero, Nat.mul_one, Fin.val_succ, Nat.pow_succ, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ac_rfl

/-- The value of `d` digits less than `B` is less than `B ^ d`, including `B = 0, 1` and `d = 0`. -/
theorem ofDigits_ofFn_lt {B d : ℕ} (x : Fin d → ℕ)
    (hx : ∀ i, x i < B) : ofDigits B (List.ofFn x) < B ^ d := by
  rw [ofDigits_ofFn_eq_sum]
  simpa only [finFunctionFinEquiv_apply] using
    (finFunctionFinEquiv (fun i : Fin d => (⟨x i, hx i⟩ : Fin B))).isLt

/-- Bounded digits fit in their radix power, including radix zero, radix one, and the empty
word. -/
theorem ofDigits_lt_base_pow_length_of_pos {B : ℕ} (l : List ℕ)
    (hl : ∀ a ∈ l, a < B) : ofDigits B l < B ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [ofDigits_cons, List.length_cons, Nat.pow_succ]
    have ht := Nat.mul_le_mul_left B (ih fun b hb => hl b (List.mem_cons_of_mem a hb))
    rw [Nat.mul_succ, Nat.mul_comm B (B ^ l.length)] at ht
    have := hl a List.mem_cons_self
    omega

/-- Two tuples of digits less than `B` with the same value are equal. -/
theorem ofDigits_ofFn_inj {B d : ℕ} {x y : Fin d → ℕ}
    (hx : ∀ i, x i < B) (hy : ∀ i, y i < B)
    (h : ofDigits B (List.ofFn x) = ofDigits B (List.ofFn y)) : x = y := by
  have h' : finFunctionFinEquiv (fun i : Fin d => (⟨x i, hx i⟩ : Fin B)) =
      finFunctionFinEquiv (fun i : Fin d => (⟨y i, hy i⟩ : Fin B)) :=
    Fin.ext (by simpa only [finFunctionFinEquiv_apply, ← ofDigits_ofFn_eq_sum] using h)
  funext i
  exact congrArg Fin.val (congrFun (finFunctionFinEquiv.injective h') i)

/-- Fixed-length digits exist for every fitting value, including the empty tuple at zero. -/
theorem exists_ofDigits_ofFn {B d v : ℕ} (hv : v < B ^ d) :
    ∃ x : Fin d → ℕ, (∀ i, x i < B) ∧ ofDigits B (List.ofFn x) = v := by
  let x := finFunctionFinEquiv.symm (⟨v, hv⟩ : Fin (B ^ d))
  refine ⟨fun i => (x i).val, fun i => (x i).isLt, ?_⟩
  rw [ofDigits_ofFn_eq_sum, ← finFunctionFinEquiv_apply]
  exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply ⟨v, hv⟩)

/-- The digit at `i` of a tuple of digits less than `B` is recovered from its value `v` as
`v / B ^ i % B`. -/
theorem ofDigits_ofFn_div_mod {B d : ℕ} (x : Fin d → ℕ) (hx : ∀ i, x i < B)
    (i : Fin d) : ofDigits B (List.ofFn x) / B ^ i.val % B = x i := by
  let y : Fin d → Fin B := fun i => ⟨x i, hx i⟩
  have hv : (finFunctionFinEquiv y).val = ofDigits B (List.ofFn x) := by
    rw [finFunctionFinEquiv_apply, ofDigits_ofFn_eq_sum]
  simpa only [Equiv.symm_apply_apply, hv] using
    (finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv y) i).symm

/-- A zero-ended sequence of exact quotients decodes a word without ignoring high digits. -/
theorem ofDigits_eq_of_quotients {B d : ℕ} (x : Fin d → ℕ) (q : Fin (d + 1) → ℕ)
    (hq : q (Fin.last d) = 0)
    (hs : ∀ i : Fin d, q i.castSucc = x i + B * q i.succ) :
    ofDigits B (List.ofFn x) = q 0 := by
  induction d with
  | zero => simpa using hq.symm
  | succ d ih =>
    rw [ofDigits_ofFn_succ, ih (fun i => x i.succ) (fun i => q i.succ) hq fun i => hs i.succ]
    exact (hs 0).symm

/-- All suffix quotients of a word are bounded by its whole value. -/
theorem exists_radix_quotients {B d : ℕ} (hB : 1 ≤ B) (x : Fin d → ℕ) :
    ∃ q : Fin (d + 1) → ℕ, q 0 = ofDigits B (List.ofFn x) ∧ q (Fin.last d) = 0 ∧
      (∀ i, q i ≤ ofDigits B (List.ofFn x)) ∧
      ∀ i : Fin d, q i.castSucc = x i + B * q i.succ := by
  induction d with
  | zero => exact ⟨fun _ => 0, rfl, rfl, fun _ => Nat.zero_le _, fun i => i.elim0⟩
  | succ d ih =>
    obtain ⟨q, hq0, hqe, hqb, hqs⟩ := ih fun i => x i.succ
    have ht : ofDigits B (List.ofFn fun i => x i.succ) ≤ ofDigits B (List.ofFn x) :=
      (Nat.le_mul_of_pos_left _ hB).trans (ofDigits_ofFn_succ B x ▸ Nat.le_add_left _ _)
    refine ⟨Fin.cons (ofDigits B (List.ofFn x)) q, rfl, by simpa using hqe,
      Fin.cases le_rfl fun j => (hqb j).trans ht, Fin.cases ?_ fun j => ?_⟩
    · simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one,
        Fin.cons_one, hq0] using ofDigits_ofFn_succ B x
    · simpa only [← Fin.succ_castSucc, Fin.cons_succ] using hqs j

/-- A bit of a binary-radix word belongs to exactly one of its fixed chunks. -/
theorem testBit_ofDigits_ofFn {e d : ℕ} (he : 0 < e) (x : Fin d → ℕ)
    (hx : ∀ i, x i < 2 ^ e) (j : ℕ) :
    (ofDigits (2 ^ e) (List.ofFn x)).testBit j = true ↔
      ∃ r : Fin d, ∃ b : Fin e, r.val * e + b.val = j ∧ (x r).testBit b.val = true := by
  have hbit (r : Fin d) (b : Fin e) :
      (x r).testBit b.val = (ofDigits (2 ^ e) (List.ofFn x)).testBit (r.val * e + b.val) := by
    rw [← ofDigits_ofFn_div_mod x hx r, Nat.testBit_mod_two_pow,
      decide_eq_true b.isLt, Bool.true_and, ← Nat.pow_mul, Nat.testBit_div_two_pow,
      Nat.mul_comm e r.val, Nat.add_comm]
  refine ⟨fun hj => ?_, fun ⟨r, b, hrb, hb⟩ => by rwa [hbit, hrb] at hb⟩
  have hz := ofDigits_ofFn_lt x hx
  rw [← Nat.pow_mul] at hz
  have hje : j < d * e := by
    rw [Nat.mul_comm]
    exact (Nat.pow_lt_pow_iff_right (by decide)).mp ((Nat.ge_two_pow_of_testBit hj).trans_lt hz)
  have hrb : j / e * e + j % e = j := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod j e
  refine ⟨⟨j / e, (Nat.div_lt_iff_lt_mul he).mpr hje⟩, ⟨j % e, Nat.mod_lt _ he⟩, hrb, ?_⟩
  rw [hbit, hrb]
  exact hj

/-- An exact low-digit equation determines both the carry and the remaining value. -/
theorem radix_carry_split {B t u z v : ℕ} (hB : 0 < B) (hz : z < B)
    (h : t + B * u = z + B * v) :
    t = z + B * (t / B) ∧ u + t / B = v := by
  have hm := congrArg (· % B) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz] at hm
  have ht : t = z + B * (t / B) := by simpa only [hm] using (Nat.mod_add_div t B).symm
  refine ⟨ht, Nat.eq_of_mul_eq_mul_left hB ?_⟩
  rw [Nat.mul_add]
  omega

/-- When `x₀, y₀ < B` and `b, c₀ ≤ B`, `(x₀ * b + y₀ + c₀) / B ≤ B`. -/
private theorem add_mul_add_div_le {B b c₀ x₀ y₀ : ℕ} (hB : 1 < B) (hb : b ≤ B) (hc₀ : c₀ ≤ B)
    (hx₀ : x₀ < B) (hy₀ : y₀ < B) : (x₀ * b + y₀ + c₀) / B ≤ B := by
  have hp : x₀ * b ≤ (B - 1) * B := Nat.mul_le_mul (by omega) hb
  have hB2 : B ≤ B * B := Nat.le_mul_of_pos_left B (by omega)
  rw [Nat.sub_mul, Nat.one_mul] at hp
  exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)

/-- Bounded, zero-ended carries characterize multiplication by one digit plus another word. -/
theorem radix_affine_carries_iff {B d b c₀ : ℕ} (hB : 1 < B) (hb : b ≤ B)
    (hc₀ : c₀ ≤ B) (x y z : Fin d → ℕ)
    (hx : ∀ i, x i < B) (hy : ∀ i, y i < B) (hz : ∀ i, z i < B) :
    (∃ c : Fin (d + 1) → ℕ, c 0 = c₀ ∧ c (Fin.last d) = 0 ∧
      (∀ i, c i ≤ B) ∧ ∀ i : Fin d,
        x i * b + y i + c i.castSucc = z i + B * c i.succ) ↔
      b * ofDigits B (List.ofFn x) + ofDigits B (List.ofFn y) + c₀ =
        ofDigits B (List.ofFn z) := by
  induction d generalizing c₀ with
  | zero =>
    simp only [List.ofFn_zero, ofDigits_nil, Nat.mul_zero, Nat.zero_add]
    exact ⟨fun ⟨_, hc, he, _, _⟩ => hc.symm.trans he,
      fun h => ⟨fun _ => 0, h.symm, rfl, fun _ => Nat.zero_le B, fun i => i.elim0⟩⟩
  | succ d ih =>
    rw [ofDigits_ofFn_succ, ofDigits_ofFn_succ, ofDigits_ofFn_succ]
    let ih' {c' : ℕ} (hc' : c' ≤ B) :=
      ih hc' (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ)
        (fun i => hx i.succ) (fun i => hy i.succ) (fun i => hz i.succ)
    constructor
    · rintro ⟨c, hc, he, hcb, hstep⟩
      have ht := (ih' (hcb 1)).mp
        ⟨fun i => c i.succ, rfl, he, fun i => hcb i.succ, fun i => hstep i.succ⟩
      have h0 := hstep 0
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, hc] at h0
      rw [← ht, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm b B,
        Nat.mul_comm b (x 0)]
      calc x 0 * b + B * (b * ofDigits B (List.ofFn fun i => x i.succ)) +
            (y 0 + B * ofDigits B (List.ofFn fun i => y i.succ)) + c₀
          = (x 0 * b + y 0 + c₀) + (B * (b * ofDigits B (List.ofFn fun i => x i.succ)) +
              B * ofDigits B (List.ofFn fun i => y i.succ)) := by ac_rfl
        _ = z 0 + (B * (b * ofDigits B (List.ofFn fun i => x i.succ)) +
              B * ofDigits B (List.ofFn fun i => y i.succ) + B * c 1) := by
            rw [h0]
            ac_rfl
    · intro he
      have hsplit_eq : (x 0 * b + y 0 + c₀) +
            B * (b * ofDigits B (List.ofFn fun i => x i.succ) +
              ofDigits B (List.ofFn fun i => y i.succ)) =
            z 0 + B * ofDigits B (List.ofFn fun i => z i.succ) := by
        rw [Nat.mul_add, Nat.mul_left_comm b B, Nat.mul_comm b (x 0)] at he
        rw [Nat.mul_add, ← he]
        ac_rfl
      obtain ⟨he0, he1⟩ := radix_carry_split (by omega) (hz 0) hsplit_eq
      obtain ⟨c, hc0, hce, hcb, hstep⟩ :=
        (ih' (add_mul_add_div_le hB hb hc₀ (hx 0) (hy 0))).mpr he1
      refine ⟨Fin.cons c₀ c, rfl, by simpa using hce, Fin.cases hc₀ hcb, Fin.cases ?_ fun j => ?_⟩
      · simpa only [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one,
          Fin.cons_one, hc0] using he0
      · simpa only [← Fin.succ_castSucc, Fin.cons_succ] using hstep j

/-- Every universe larger than eight admits binary digits whose products fit, while its
cardinality itself fits in seven digits. The cardinality need not be a source element. -/
theorem exists_binary_radix {n : ℕ} (hn : 8 < n) :
    ∃ e : ℕ, 0 < e ∧ (2 ^ e) ^ 3 < n ∧ n < (2 ^ e) ^ 7 := by
  let h := Nat.log 2 (n - 1)
  have hh : 3 ≤ h := Nat.le_log_of_pow_le (by decide) (by omega)
  have hl : 2 ^ h ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
  have hu : n - 1 < 2 ^ (h + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have h3 : 2 ^ (h / 3 * 3) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
  have h6 : 2 ^ (h + 1) ≤ 2 ^ (h / 3 * 6) := Nat.pow_le_pow_right (by decide) (by omega)
  have h7 : 2 ^ (h / 3 * 6) < 2 ^ (h / 3 * 7) := Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨h / 3, by omega, ?_, ?_⟩ <;> rw [← Nat.pow_mul] <;> omega

end Nat

namespace Cslib.Radix

/-- Read a digit by repeatedly dividing by the radix. This is total even at radix zero. -/
def digit (B x : ℕ) : ℕ → ℕ
  | 0 => x % B
  | i + 1 => digit B (x / B) i

/-- The recursive extractor agrees with ordinary fixed-position radix arithmetic. -/
theorem digit_eq_div_pow_mod (B x i : ℕ) : digit B x i = x / B ^ i % B := by
  fun_induction digit B x i <;> simp_all [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- Replace the digit at position `i` in the little-endian radix representation of `x`. -/
def replaceDigit (B x i value : ℕ) : ℕ :=
  let weight := B ^ i
  x - weight * digit B x i + weight * value

/-- The little-endian tuple equivalence recovers the digit at its original coordinate. -/
theorem digit_finFunctionFinEquiv {B n : ℕ} (f : Fin n → Fin B) (i : Fin n) :
    digit B (finFunctionFinEquiv f).val i.val = (f i).val := by
  rw [digit_eq_div_pow_mod]
  exact congrArg (fun g : Fin n → Fin B => (g i).val) (finFunctionFinEquiv.symm_apply_apply f)

/-- Replacing a packed digit agrees with updating the corresponding little-endian coordinate. -/
theorem replaceDigit_finFunctionFinEquiv {B n : ℕ} (f : Fin n → Fin B) (i : Fin n)
    (value : Fin B) :
    replaceDigit B (finFunctionFinEquiv f).val i.val value.val =
      (finFunctionFinEquiv (Function.update f i value)).val := by
  rw [replaceDigit, digit_finFunctionFinEquiv]
  simp only [finFunctionFinEquiv_apply]
  rw [Finset.sum_apply_update_of_mem (Finset.mem_univ i) (fun j v => (v : Fin B).val * B ^ j.val),
    ← Finset.add_sum_erase Finset.univ (fun j => (f j).val * B ^ j.val) (Finset.mem_univ i),
    Nat.mul_comm (B ^ i.val), Nat.mul_comm (B ^ i.val)]
  omega

/-- Recover a bounded digit of a little-endian word, including radix one. -/
theorem digit_ofDigits {B : ℕ} (l : List ℕ)
    (hl : ∀ a ∈ l, a < B) (i : ℕ) (hi : i < l.length) :
    digit B (Nat.ofDigits B l) i = l[i] := by
  rw [digit_eq_div_pow_mod]
  simpa only [List.ofFn_getElem] using
    Nat.ofDigits_ofFn_div_mod (fun j : Fin l.length => l[j.val])
      (fun j => hl _ (List.getElem_mem j.isLt)) ⟨i, hi⟩

variable {ι : Type} [Fintype ι]

/-- Pack a finite tuple in little-endian order using the fixed `Fintype.equivFin` enumeration.
The enumeration is independent of the radix and tuple values. -/
noncomputable def pack (B : ℕ) (f : ι → ℕ) : ℕ :=
  Nat.ofDigits B (List.ofFn fun i => f ((Fintype.equivFin ι).symm i))

/-- Read one component using the same fixed enumeration as `pack`. -/
noncomputable def component (B x : ℕ) (i : ι) : ℕ :=
  digit B x (Fintype.equivFin ι i).val

/-- Bounded finite-tuple components are recovered exactly, including radix one. -/
theorem component_pack {B : ℕ} {f : ι → ℕ} (hf : ∀ i, f i < B) (i : ι) :
    component B (pack B f) i = f i := by
  rw [component, pack, digit_eq_div_pow_mod]
  simpa using Nat.ofDigits_ofFn_div_mod (fun j => f ((Fintype.equivFin ι).symm j))
    (fun j => hf _) (Fintype.equivFin ι i)

/-- Bounded finite tuples fit below their radix power, including the empty tuple. -/
theorem pack_lt {B : ℕ} {f : ι → ℕ} (hf : ∀ i, f i < B) :
    pack B f < B ^ Fintype.card ι :=
  Nat.ofDigits_ofFn_lt _ fun _ => hf _

end Cslib.Radix

/-! ### `finFunctionFinEquiv` order and prefix lemmas -/

/-- Separate the highest-weight digit `(x (Fin.last k) : ℕ) * n ^ k` of `finFunctionFinEquiv x`. -/
theorem finFunctionFinEquiv_snoc {n k : ℕ} (x : Fin (k + 1) → Fin n) :
    (finFunctionFinEquiv x : ℕ) =
      finFunctionFinEquiv (x ∘ Fin.castSucc) + (x (Fin.last k) : ℕ) * n ^ k := by
  simp only [finFunctionFinEquiv_apply, Fin.sum_univ_castSucc, Function.comp_apply,
    Fin.val_castSucc, Fin.val_last]

/-- When all coordinates of `x : Fin k → Fin n` at indices `≥ a` are zero, `finFunctionFinEquiv x`
has the same value as its prefix of length `a`. -/
theorem finFunctionFinEquiv_eq_of_high_zero {n a : ℕ} :
    ∀ {k : ℕ} (ha : a ≤ k) {x : Fin k → Fin n}
      (_ : ∀ i : Fin k, a ≤ (i : ℕ) → (x i : ℕ) = 0),
      (finFunctionFinEquiv x : ℕ) =
        finFunctionFinEquiv (fun j : Fin a => x (Fin.castLE ha j))
  | 0, ha, _, _ => by
    obtain rfl : a = 0 := Nat.le_zero.mp ha
    rfl
  | k + 1, ha, x, hx => by
    obtain rfl | hlt := eq_or_lt_of_le ha
    · rfl
    · rw [finFunctionFinEquiv_snoc x, hx (Fin.last k) (by simp only [Fin.val_last]; omega),
        Nat.zero_mul, Nat.add_zero]
      exact finFunctionFinEquiv_eq_of_high_zero (x := x ∘ Fin.castSucc) (Nat.lt_succ_iff.1 hlt)
        fun i hi => hx i.castSucc hi

/-- For `a ≤ k`, a `k`-tuple has `finFunctionFinEquiv` value `< n ^ a` iff all coordinates at
indices `≥ a` are zero. -/
theorem finFunctionFinEquiv_lt_pow_iff {n a : ℕ} :
    ∀ {k : ℕ} (_ : a ≤ k) (x : Fin k → Fin n),
      (finFunctionFinEquiv x : ℕ) < n ^ a ↔ ∀ i : Fin k, a ≤ (i : ℕ) → (x i : ℕ) = 0
  | 0, ha, x => by
    obtain rfl : a = 0 := by omega
    exact ⟨fun _ i => i.elim0, fun _ => (finFunctionFinEquiv x).isLt⟩
  | k + 1, ha, x => by
    obtain rfl | hlt := eq_or_lt_of_le ha
    · exact ⟨fun _ i hi => absurd i.isLt (by omega), fun _ => (finFunctionFinEquiv x).isLt⟩
    · have ha' : a ≤ k := Nat.lt_succ_iff.1 hlt
      refine ⟨fun hlt' i hi => ?_, fun hx =>
        finFunctionFinEquiv_eq_of_high_zero ha hx ▸ (finFunctionFinEquiv _).isLt⟩
      rw [finFunctionFinEquiv_snoc x] at hlt'
      have hlast : (x (Fin.last k) : ℕ) = 0 := by
        by_contra hne
        have h1 := Nat.pow_le_pow_right (x (Fin.last k)).pos ha'
        have h2 := Nat.le_mul_of_pos_left (n ^ k) (Nat.pos_of_ne_zero hne)
        omega
      refine Fin.lastCases (fun _ => hlast) (fun j hj => ?_) i hi
      rw [hlast, Nat.zero_mul, Nat.add_zero] at hlt'
      exact (finFunctionFinEquiv_lt_pow_iff ha' (x ∘ Fin.castSucc)).1 hlt' j hj

/-- The numerical order on `finFunctionFinEquiv` is the colexicographic order on `Fin k → Fin n`
(comparing at the most significant coordinate where the tuples differ). -/
theorem finFunctionFinEquiv_lt_iff {n : ℕ} :
    ∀ {k : ℕ} (x y : Fin k → Fin n),
      finFunctionFinEquiv x < finFunctionFinEquiv y ↔
        ∃ i : Fin k, x i < y i ∧ ∀ j : Fin k, i < j → x j = y j
  | 0, x, y => ⟨fun h => absurd (Subsingleton.elim x y ▸ h) (lt_irrefl _), fun ⟨i, _⟩ => i.elim0⟩
  | k + 1, x, y => by
    rw [← Fin.val_fin_lt, finFunctionFinEquiv_snoc x, finFunctionFinEquiv_snoc y]
    have hdom {a b c d B : ℕ} (ha : a < B) (hcd : c < d) : a + c * B < b + d * B := by
      have hle := Nat.mul_le_mul_right B hcd
      rw [Nat.succ_mul] at hle
      omega
    have hsplit : (finFunctionFinEquiv (x ∘ Fin.castSucc) : ℕ) + (x (Fin.last k) : ℕ) * n ^ k <
        (finFunctionFinEquiv (y ∘ Fin.castSucc) : ℕ) + (y (Fin.last k) : ℕ) * n ^ k ↔
        x (Fin.last k) < y (Fin.last k) ∨
          (x (Fin.last k) = y (Fin.last k) ∧
            finFunctionFinEquiv (x ∘ Fin.castSucc) < finFunctionFinEquiv (y ∘ Fin.castSucc)) := by
      rcases lt_trichotomy (x (Fin.last k)) (y (Fin.last k)) with hlt | heq | hgt
      · exact ⟨fun _ => Or.inl hlt,
          fun _ => hdom (finFunctionFinEquiv (x ∘ Fin.castSucc)).isLt hlt⟩
      · simp only [heq, lt_self_iff_false, Nat.add_lt_add_iff_right, Fin.val_fin_lt, true_and,
          false_or]
      · exact ⟨fun h => absurd h (Nat.not_lt.mpr (Nat.le_of_lt
            (hdom (finFunctionFinEquiv (y ∘ Fin.castSucc)).isLt hgt))),
          fun h => (h.elim hgt.not_gt fun h => hgt.ne' h.1).elim⟩
    rw [hsplit, finFunctionFinEquiv_lt_iff (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)]
    refine ⟨?_, fun ⟨i, hi, hj⟩ => Fin.lastCases (fun hi _ => Or.inl hi) (fun i hi hj => Or.inr
      ⟨hj (Fin.last k) (Fin.castSucc_lt_last i), i, hi,
        fun j hlt => hj j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hlt)⟩) i hi hj⟩
    rintro (hlt | ⟨heq, i, hi, hj⟩)
    · exact ⟨Fin.last k, hlt, fun j hj => absurd (Fin.le_last j) (not_le_of_gt hj)⟩
    · exact ⟨i.castSucc, hi, Fin.lastCases (fun _ => heq)
        fun j hjlt => hj j (Fin.castSucc_lt_castSucc_iff.1 hjlt)⟩
