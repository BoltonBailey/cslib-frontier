/-
Copyright (c) 2026 Samuel Schlesinger and Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
public import CslibFrontier.Probability.Extractor.Trevisan
public import CslibFrontier.Probability.KWiseIndependent.Trinomial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-time binary word arithmetic for `Cslib.TrinomialField`

Executable binary-word (`encNat` / `encUnary`) carryless multiplication (`clmulWord`), 4-limb
trinomial reduction (`reduceTrinomialWord`), masked field multiplication (`trinomialMul`), and
masked Horner evaluation (`trinomialHornerWord`) modulo `X ^ (2 * r) + X ^ r + 1`, together with
their correctness theorems against `Cslib.clmul`, `Cslib.reduceTrinomialCode`,
`Cslib.TrinomialField.val_equivFin_mul`, and `Cslib.Probability.trinomialHorner`, plus native
`MultiTapeTM` `ComputableInPolyTime` certificates (including degree selection `3 ^ trinomialStepAux`
and block unpacking `bitListToCodes`).

## Main definitions

* `Cslib.clmulWord`: iterative MSB-to-LSB carryless multiplication matching `Cslib.clmul`.
* `Cslib.reduceTrinomialWord`: 4-limb bitwise reduction parameterized by half-degree `r = 3 ^ t`.
* `Cslib.trinomialMul`: masked multiplication modulo `X ^ (2 * r) + X ^ r + 1`.
* `Cslib.trinomialHornerWord`: masked Horner evaluation modulo `X ^ (2 * r) + X ^ r + 1`.

## Main results

* `Cslib.clmulWord_eq_clmul`, `Cslib.computableInPolyTime_clmulWord`,
  `Cslib.computableInPolyTime_clmul`: correctness and polynomial-time computability of carryless
  multiplication.
* `Cslib.reduceTrinomialWord_eq`, `Cslib.reduceTrinomialWord_lt`,
  `Cslib.computableInPolyTime_reduceTrinomialWord`: correctness, width bound, and polynomial-time
  computability of 4-limb trinomial reduction.
* `Cslib.trinomialMul_lt`, `Cslib.trinomialMul_three_pow`, `Cslib.trinomialMul_equivFin`,
  `Cslib.computableInPolyTime_trinomialMul`: masked multiplication bounds, field correspondence,
  and polynomial-time computability.
* `Cslib.trinomialHornerWord_lt`, `Cslib.trinomialHornerWord_eq`,
  `Cslib.computableInPolyTime_trinomialHornerWord`: masked Horner width bound, agreement with
  `Cslib.Probability.trinomialHorner`, and polynomial-time computability.
* `Cslib.computableInPolyTime_threePow_trinomialStepAux`,
  `Cslib.computableInPolyTime_bitListToCodes`: polynomial-time trinomial half-degree selection and
  coefficient-list unpacking.
-/

public section

namespace Cslib

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Iterative MSB-to-LSB carryless multiplication matching `Cslib.clmul`. -/
@[expose] def clmulWord (a b : ℕ) : ℕ :=
  b.bits.reverse.foldl (fun acc bit => (2 * acc) ^^^ (if bit then a else 0)) 0

/-- `clmulWord` agrees with `Cslib.clmul` on all natural numbers. -/
theorem clmulWord_eq_clmul (a b : ℕ) : clmulWord a b = clmul a b := by
  induction b using Nat.binaryRec with
  | zero => simp [clmulWord]
  | bit bbit b' ih =>
    rcases eq_or_ne (Nat.bit bbit b') 0 with h0 | hne
    · have hzero : bbit = false ∧ b' = 0 := by
        cases bbit
        · simp [Nat.bit] at h0 ⊢; omega
        · simp [Nat.bit] at h0
      rcases hzero with ⟨rfl, rfl⟩
      simp [clmulWord]
    · have hbits : (Nat.bit bbit b').bits = bbit :: b'.bits :=
        Nat.bits_append_bit b' bbit fun h => by
          subst h
          cases bbit
          · exact False.elim (hne rfl)
          · rfl
      have hshr : Nat.bit bbit b' >>> 1 = b' := by
        rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.bit_div_two]
      have hand : (Nat.bit bbit b' &&& 1) = if bbit then 1 else 0 := by
        rw [Nat.and_one_is_mod, Nat.bit_mod_two]
        cases bbit <;> simp
      rw [clmulWord, hbits, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ← clmulWord, ih]
      conv_rhs => rw [clmul_step, hand, hshr]
      cases bbit <;> simp [Nat.shiftLeft_eq, pow_one, mul_comm _ 2, Nat.xor_comm]

private theorem clmulWord_step_lt {a acc : ℕ} (bit : Bool) {k : ℕ} (hacc : acc < 2 ^ k) :
    ((2 * acc) ^^^ (if bit then a else 0)) < 2 ^ max (k + 1) a.size := by
  refine Nat.xor_lt_two_pow ?_ ?_
  · calc 2 * acc < 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring
      _ ≤ 2 ^ max (k + 1) a.size := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  · split_ifs
    · exact (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    · exact Nat.two_pow_pos _

/-- `clmulWord` is computable in polynomial time on binary naturals. -/
theorem computableInPolyTime_clmulWord :
    ComputableInPolyTime (fun p : ℕ × ℕ => clmulWord p.1 p.2)
      (encProd encNat encNat) encNat := by
  let step : ℕ → ℕ → Bool → ℕ := fun a acc bit => (2 * acc) ^^^ (if bit then a else 0)
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × Bool => step q.1.1 q.1.2 q.2)
      (encProd (encProd encNat encNat) encBool) encNat := by
    have hq := fst (encProd encNat encNat) encBool
    have ha := (fst encNat encNat).comp hq
    have hacc := (snd encNat encNat).comp hq
    have hbit := snd (encProd encNat encNat) encBool
    have hmul2 := binary_mul' (const 2) hacc
    have hcond := ite' hbit ha (const 0)
    exact (binary_xor' hmul2 hcond).of_enc_eq fun _ => rfl
  have hsz1 : PolyBounded (fun p : ℕ × ℕ => (encProd encNat encNat p).length)
      (fun p : ℕ × ℕ => p.1.size) :=
    (binary_size.comp (fst encNat encNat)).polyBounded
  have hsz2 : PolyBounded (fun p : ℕ × ℕ => (encProd encNat encNat p).length)
      (fun p : ℕ × ℕ => p.2.size) :=
    (binary_size.comp (snd encNat encNat)).polyBounded
  have hfold := (foldlWith_spec (encIn := encProd encNat encNat) (encA := encBool)
    (encB := encNat) (encL := encBits) (encP := encNat)
    (par := Prod.fst) (list := fun p : ℕ × ℕ => p.2.bits.reverse)
    (init := fun _ => 0) (step := step)
    (fst encNat encNat) (bitsReverse.comp (natBits.comp (snd encNat encNat)))
    (const 0) hstep
    (fun p pref st => st < 2 ^ (pref.length + p.1.size))
    (by intro p; simp)
    (fun p pref st bit _ hst => by
      simp only [step, List.length_append, List.length_singleton]
      exact (clmulWord_step_lt bit hst).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    (size := fun p => p.1.size + p.2.size + 1)
    ((hsz1.add hsz2).add (PolyBounded.const 1))
    (fun p pref st hpref hst => by
      have hlen : pref.length ≤ p.2.bits.length := by simpa using hpref.length_le
      have hlen2 : pref.length ≤ p.2.size := Nat.size_eq_bits_len p.2 ▸ hlen
      have hlt : st < 2 ^ (p.1.size + p.2.size + 1) :=
        hst.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hsize : st.size ≤ p.1.size + p.2.size + 1 := Nat.size_le.2 hlt
      simpa [encNat_apply, Nat.size_eq_bits_len] using hsize)).1
  exact hfold.of_enc_eq fun _ => rfl

/-- Carryless multiplication `clmul` on binary naturals is computable in polynomial time. -/
theorem computableInPolyTime_clmul :
    ComputableInPolyTime (fun p : ℕ × ℕ => clmul p.1 p.2) (encProd encNat encNat) encNat :=
  computableInPolyTime_clmulWord.of_enc_eq fun p =>
    congrArg encNat (clmulWord_eq_clmul p.1 p.2).symm

/-- 4-limb bitwise reduction modulo `X ^ (2 * r) + X ^ r + 1`, parameterized directly by the
unary half-degree `r = 3 ^ t`. -/
@[expose] def reduceTrinomialWord (r c : ℕ) : ℕ :=
  let p_r := 2 ^ r
  let p_2r := 2 ^ (2 * r)
  let c3 := c >>> (3 * r)
  let c2 := (c >>> (2 * r)) &&& (p_r - 1)
  let cLow := c &&& (p_2r - 1)
  ((cLow ^^^ c3) ^^^ c2) ^^^ (c2 * p_r)

/-- At `r = 3 ^ t`, `reduceTrinomialWord` agrees with `Cslib.reduceTrinomialCode`. -/
theorem reduceTrinomialWord_eq (t c : ℕ) :
    reduceTrinomialWord (3 ^ t) c = reduceTrinomialCode t c := by
  simp [reduceTrinomialWord, reduceTrinomialCode, Nat.shiftLeft_eq]

/-- For `c < 2 ^ (4 * r)`, `reduceTrinomialWord r c < 2 ^ (2 * r)`. -/
theorem reduceTrinomialWord_lt (r : ℕ) {c : ℕ} (hc : c < 2 ^ (4 * r)) :
    reduceTrinomialWord r c < 2 ^ (2 * r) := by
  dsimp only [reduceTrinomialWord]
  have hr_le : 2 ^ r ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right two_pos (by omega)
  have hmask (x k : ℕ) : x &&& (2 ^ k - 1) < 2 ^ k :=
    Nat.and_two_pow_sub_one_eq_mod x k ▸ Nat.mod_lt x (Nat.two_pow_pos k)
  have hc3 : c >>> (3 * r) < 2 ^ (2 * r) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_of_lt_mul
      (by rwa [← pow_add, show 3 * r + r = 4 * r by omega])).trans_le hr_le
  have hc2_sh : ((c >>> (2 * r)) &&& (2 ^ r - 1)) * 2 ^ r < 2 ^ (2 * r) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (hmask _ r) (Nat.two_pow_pos r)
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow
    (Nat.xor_lt_two_pow (hmask c (2 * r)) hc3) ((hmask _ r).trans_le hr_le)) hc2_sh

/-- `reduceTrinomialWord` is computable in polynomial time with unary half-degree `r` and binary
code `c`. -/
theorem computableInPolyTime_reduceTrinomialWord :
    ComputableInPolyTime (fun p : ℕ × ℕ => reduceTrinomialWord p.1 p.2)
      (encProd encUnary encNat) encNat := by
  have hr := fst encUnary encNat
  have hc := snd encUnary encNat
  have h2r : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.1) (encProd encUnary encNat) encUnary :=
    unary_mul.comp ((const 2).prod hr)
  have h3r : ComputableInPolyTime (fun p : ℕ × ℕ => 3 * p.1) (encProd encUnary encNat) encUnary :=
    unary_mul.comp ((const 3).prod hr)
  have hpr : ComputableInPolyTime (fun p : ℕ × ℕ => 2 ^ p.1) (encProd encUnary encNat) encNat :=
    binary_two_pow.comp hr
  have hp2r : ComputableInPolyTime (fun p : ℕ × ℕ => 2 ^ (2 * p.1))
      (encProd encUnary encNat) encNat :=
    binary_two_pow.comp h2r
  have hc3 := binary_shiftRight' hc (unary_to_binary.comp h3r)
  have hc2 := binary_and' (binary_shiftRight' hc (unary_to_binary.comp h2r))
    (binary_sub' hpr (const 1))
  have hcLow := binary_and' hc (binary_sub' hp2r (const 1))
  have hmul := binary_mul' hc2 hpr
  exact (binary_xor' (binary_xor' (binary_xor' hcLow hc3) hc2) hmul).of_enc_eq fun _ => rfl

/-- Field multiplication in `TrinomialField t` parameterized by the unary half-degree `r = 3 ^ t`,
masking operands to `2 * r` bits so the output is unconditionally `< 2 ^ (2 * r)`. -/
@[expose] def trinomialMul (r a b : ℕ) : ℕ :=
  let mask := 2 ^ (2 * r) - 1
  reduceTrinomialWord r (clmulWord (a &&& mask) (b &&& mask))

/-- Masked trinomial multiplication always produces a `< 2 ^ (2 * r)` word. -/
theorem trinomialMul_lt (r a b : ℕ) : trinomialMul r a b < 2 ^ (2 * r) := by
  dsimp only [trinomialMul]
  have hmask (x : ℕ) : x &&& (2 ^ (2 * r) - 1) < 2 ^ (2 * r) :=
    Nat.and_two_pow_sub_one_eq_mod x (2 * r) ▸ Nat.mod_lt x (Nat.two_pow_pos _)
  have hcl : clmulWord (a &&& (2 ^ (2 * r) - 1)) (b &&& (2 ^ (2 * r) - 1)) < 2 ^ (4 * r) := by
    rw [clmulWord_eq_clmul, show 4 * r = 2 * r + 2 * r by omega]
    exact clmul_lt_two_pow (hmask a) (hmask b)
  exact reduceTrinomialWord_lt r hcl

/-- On `< 2 ^ (2 * 3 ^ t)` codes at `r = 3 ^ t`, `trinomialMul` matches
`reduceTrinomialCode t (clmul a b)`. -/
theorem trinomialMul_three_pow {t a b : ℕ}
    (ha : a < 2 ^ (2 * 3 ^ t)) (hb : b < 2 ^ (2 * 3 ^ t)) :
    trinomialMul (3 ^ t) a b = reduceTrinomialCode t (clmul a b) := by
  dsimp only [trinomialMul]
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, clmulWord_eq_clmul, reduceTrinomialWord_eq]

/-- `trinomialMul (3 ^ t)` computes field multiplication in `TrinomialField t` under `equivFin`. -/
theorem trinomialMul_equivFin (t : ℕ) (x y : TrinomialField t) :
    trinomialMul (3 ^ t) (TrinomialField.equivFin t x).val (TrinomialField.equivFin t y).val =
      (TrinomialField.equivFin t (x * y)).val := by
  rw [trinomialMul_three_pow (TrinomialField.equivFin t x).isLt
    (TrinomialField.equivFin t y).isLt, TrinomialField.val_equivFin_mul]

/-- Multiplication in `TrinomialField t` is computable in polynomial time with unary half-degree
`r = 3 ^ t` and binary field-element codes. -/
theorem computableInPolyTime_trinomialMul :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => trinomialMul p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encNat encNat)) encNat := by
  have hr := fst encUnary (encProd encNat encNat)
  have hab := snd encUnary (encProd encNat encNat)
  have ha := (fst encNat encNat).comp hab
  have hb := (snd encNat encNat).comp hab
  have hm := binary_sub' (binary_two_pow.comp (unary_mul.comp ((const 2).prod hr))) (const 1)
  have ha' := binary_and' ha hm
  have hb' := binary_and' hb hm
  have hcl := computableInPolyTime_clmulWord.comp (ha'.prod hb')
  refine (computableInPolyTime_reduceTrinomialWord.comp (hr.prod hcl)).of_enc_eq fun _ => ?_
  simp only [Function.comp_apply, trinomialMul]

/-- Masked Horner evaluation in `TrinomialField` parameterized by half-degree `r`, keeping all
intermediate words strictly `< 2 ^ (2 * r)`. -/
@[expose] def trinomialHornerWord (r : ℕ) (coeffs : List ℕ) (a : ℕ) : ℕ :=
  let mask := 2 ^ (2 * r) - 1
  let a' := a &&& mask
  coeffs.reverse.foldl
    (fun acc c => (c &&& mask) ^^^ reduceTrinomialWord r (clmul acc a')) 0

/-- Masked Horner evaluation always produces a `< 2 ^ (2 * r)` word. -/
theorem trinomialHornerWord_lt (r : ℕ) (coeffs : List ℕ) (a : ℕ) :
    trinomialHornerWord r coeffs a < 2 ^ (2 * r) := by
  dsimp only [trinomialHornerWord]
  have hmask (x : ℕ) : x &&& (2 ^ (2 * r) - 1) < 2 ^ (2 * r) :=
    Nat.and_two_pow_sub_one_eq_mod x (2 * r) ▸ Nat.mod_lt x (Nat.two_pow_pos _)
  have hfold : ∀ (l : List ℕ) (init : ℕ), init < 2 ^ (2 * r) →
      l.foldl (fun acc c => (c &&& (2 ^ (2 * r) - 1)) ^^^
        reduceTrinomialWord r (clmul acc (a &&& (2 ^ (2 * r) - 1)))) init < 2 ^ (2 * r) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons c rest ih =>
      intro init hinit
      refine ih _ (Nat.xor_lt_two_pow (hmask c) (reduceTrinomialWord_lt r ?_))
      rw [show 4 * r = 2 * (2 * r) by ring]
      exact clmul_lt_two_pow_two_mul hinit (hmask a)
  exact hfold coeffs.reverse 0 (Nat.two_pow_pos _)

/-- On `< 2 ^ (2 * 3 ^ t)` codes at `r = 3 ^ t`, `trinomialHornerWord` agrees with
`Cslib.Probability.trinomialHorner`. -/
theorem trinomialHornerWord_eq (t : ℕ) (coeffs : List ℕ) (a : ℕ)
    (hcoeffs : ∀ c ∈ coeffs, c < 2 ^ (2 * 3 ^ t)) (ha : a < 2 ^ (2 * 3 ^ t)) :
    trinomialHornerWord (3 ^ t) coeffs a = Cslib.Probability.trinomialHorner t coeffs a := by
  have hmod (x : ℕ) (hx : x < 2 ^ (2 * 3 ^ t)) : x &&& (2 ^ (2 * 3 ^ t) - 1) = x := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  induction coeffs with
  | nil => rfl
  | cons c cs ih =>
    have hc := hcoeffs c List.mem_cons_self
    have hcs := ih fun x hx => hcoeffs x (List.mem_cons_of_mem c hx)
    dsimp only [trinomialHornerWord, Cslib.Probability.trinomialHorner] at hcs ⊢
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, hcs,
      hmod a ha, hmod c hc, reduceTrinomialWord_eq]
    rfl

/-- `trinomialHornerWord` is computable in polynomial time with unary half-degree `r`, binary
coefficient list `coeffs`, and binary evaluation point `a`. -/
theorem computableInPolyTime_trinomialHornerWord :
    ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ => trinomialHornerWord p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encNat) encNat)) encNat := by
  let encIn := encProd encUnary (encProd (encList encNat) encNat)
  let encP := encProd encUnary (encProd encNat encNat)
  have hr : ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ => p.1) encIn encUnary := fst _ _
  have hcs : ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ => p.2.1) encIn (encList encNat) :=
    (snd _ _).fst'
  have ha : ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ => p.2.2) encIn encNat :=
    (snd _ _).snd'
  have hmask : ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ => 2 ^ (2 * p.1) - 1) encIn encNat :=
    binary_sub' (binary_two_pow.comp (unary_mul.comp ((const 2).prod hr))) (const 1)
  have hpar : ComputableInPolyTime
      (fun p : ℕ × List ℕ × ℕ => (p.1, (2 ^ (2 * p.1) - 1, p.2.2 &&& (2 ^ (2 * p.1) - 1))))
      encIn encP :=
    hr.prod (hmask.prod (binary_and' ha hmask))
  let hstepFn (par : ℕ × ℕ × ℕ) (acc c : ℕ) : ℕ :=
    (c &&& par.2.1) ^^^ reduceTrinomialWord par.1 (clmul acc par.2.2)
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => hstepFn q.1.1 q.1.2 q.2)
      (encProd (encProd encP encNat) encNat) encNat := by
    have hq1 := fst (encProd encP encNat) encNat
    have hp := hq1.fst'
    have hacc := hq1.snd'
    have hc := snd (encProd encP encNat) encNat
    exact binary_xor' (binary_and' hc hp.snd'.fst')
      (computableInPolyTime_reduceTrinomialWord.comp
        (hp.fst'.prod (computableInPolyTime_clmul.comp (hacc.prod hp.snd'.snd'))))
  have hfold := foldlWith (encA := encNat) (encL := encList encNat) (encB := encNat) (encP := encP)
    (step := hstepFn) hpar ((listReverse encNat).comp hcs) (const 0) hstep
    (B := fun p => 2 * p.1) (PolyBounded.mul (.const 2) hr.polyBounded) fun p i _ => by
      have hsub := trinomialHornerWord_lt p.1 ((p.2.1.reverse).take i).reverse p.2.2
      have hsize :
          (((p.2.1.reverse).take i).foldl
            (hstepFn (p.1, 2 ^ (2 * p.1) - 1, p.2.2 &&& (2 ^ (2 * p.1) - 1))) 0).size ≤
            2 * p.1 :=
        Nat.size_le.mpr (by
          simpa only [trinomialHornerWord, hstepFn, Function.comp_apply, List.reverse_reverse]
            using hsub)
      simpa only [encNat_apply, Nat.size_eq_bits_len, Function.comp_apply] using hsize
  exact hfold.of_enc_eq fun p => congrArg encNat (by
    dsimp only [Function.comp_apply, trinomialHornerWord, hstepFn])

/-- Unary trinomial half-degree `3 ^ trinomialStepAux B` is computable in polynomial time. -/
theorem computableInPolyTime_threePow_trinomialStepAux :
    ComputableInPolyTime (fun B : ℕ => 3 ^ Cslib.Probability.trinomialStepAux B)
      encUnary encUnary := by
  let step (st : ℕ × ℕ) : ℕ × ℕ := if st.1 ≤ 2 then st else ((st.1 + 2) / 3, 3 * st.2)
  have hstep : ComputableInPolyTime step
      (encProd encUnary encUnary) (encProd encUnary encUnary) := by
    have hs1 := fst encUnary encUnary
    have hs2 := snd encUnary encUnary
    exact (unary_le' hs1 (const 2)).ite_decide id'
      ((unary_div.comp ((unary_add.comp (hs1.prod (const 2))).prod (const 3))).prod
        (unary_mul.comp ((const 3).prod hs2)))
  obtain ⟨heff, hspec⟩ := iterate_spec (count := id) (init := fun B : ℕ => (B, 1))
    (step := step) (encIn := encUnary) (encState := encProd encUnary encUnary)
    id' (id'.prod (const 1)) hstep
    (fun B i st =>
      st.1 ≤ B ∧ (st.1 ≤ 2 ∨ st.1 + i ≤ B) ∧
      st.2 * 3 ^ Cslib.Probability.trinomialStepAux st.1 =
        3 ^ Cslib.Probability.trinomialStepAux B)
    (fun B => ⟨le_rfl, Or.inr (by omega), one_mul _⟩)
    (fun B i st _ h => by
      dsimp only [step]
      split_ifs with hle
      · exact ⟨h.1, Or.inl hle, h.2.2⟩
      · have hprog : st.1 + i ≤ B := h.2.1.resolve_left hle
        have htr : Cslib.Probability.trinomialStepAux st.1 =
            Cslib.Probability.trinomialStepAux ((st.1 + 2) / 3) + 1 := by
          rw [Cslib.Probability.trinomialStepAux, ite_eq_right hle]
        refine ⟨by omega, Or.inr (by omega), ?_⟩
        rw [htr, pow_succ] at h
        linarith [h.2.2])
    (size := fun B => 6 * B + 12)
    (PolyBounded.of_forall_le 12 1 fun B => by
      simp only [encUnary_apply, List.length_replicate, pow_one]; omega)
    (fun B _ st _ h => by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      have h3le : st.2 ≤ 3 ^ Cslib.Probability.trinomialStepAux B :=
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ 3 (by decide))).trans_eq h.2.2
      have hbd := Cslib.Probability.two_mul_three_pow_trinomialStepAux_le B
      omega)
  refine heff.snd'.of_enc_eq fun B => congrArg encUnary ?_
  have h := hspec B
  have hle : (step^[B] (B, 1)).1 ≤ 2 := by
    rcases h.2.1 with h1 | h2 <;> simp only [id_eq] at * <;> omega
  have h0 : Cslib.Probability.trinomialStepAux (step^[B] (B, 1)).1 = 0 := by
    rw [Cslib.Probability.trinomialStepAux, ite_eq_left hle]
  simpa only [id_eq, h0, pow_zero, mul_one] using h.2.2.symm

/-- Splitting a bit list into `k` consecutive `q`-bit little-endian natural-number codes
(`Cslib.Probability.bitListToCodes`) is computable in polynomial time. -/
theorem computableInPolyTime_bitListToCodes :
    ComputableInPolyTime (fun p : ℕ × ℕ × List Bool =>
        Cslib.Probability.bitListToCodes p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) (encList encNat) := by
  let encIn := encProd encUnary (encProd encUnary encBits)
  have hq : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => p.1) encIn encUnary := fst _ _
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => p.2.1) encIn encUnary :=
    (snd _ _).fst'
  have hx : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => p.2.2) encIn encBits :=
    (snd _ _).snd'
  have hlsb : ComputableInPolyTime BitString.lsbValue encBits encNat :=
    (bitsBinaryValue.comp bitsReverse).of_enc_eq fun w =>
      congrArg encNat (BitString.lsbValue_eq_binaryValue_reverse w)
  refine mapWithInput (range.comp hk) ?_
  have hp := fst encIn encUnary
  have hj := snd encIn encUnary
  exact hlsb.comp
    (bitsTakeWithInput (bitsDropWithInput (hx.comp hp) (unary_mul.comp (hj.prod (hq.comp hp))))
      (hq.comp hp))

end Cslib
