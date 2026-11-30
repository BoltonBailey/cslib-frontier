/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.List.GetD

/-!
# Binary polynomials as bit lists

The executable side of the explicit binary fields. A binary polynomial is represented by its list
of coefficients, constant term first (`Cslib.polyOfBits`); the binary digits of a code `m` are the
coefficients of `polyOfCode m` (`Cslib.polyOfBits_bits`).

Reduction modulo a polynomial `g` of degree `m` uses one primitive, multiplication by `X` modulo
`g` on coefficient lists of length `m` (`Cslib.mulXMod`): shift up and add `g`
when the top coefficient overflows. The remainder of `f` is the sum of the remainders of the powers
`X ^ j` with `f j = 1` (`Cslib.modBits`), so `g ∣ f` exactly when that sum vanishes
(`Cslib.modBits_all_false_iff`). Trial division by the polynomials of degree at most half the degree
decides irreducibility (`Cslib.isIrreducibleCode_iff`), and
an exhaustive search over codes finds the irreducible polynomial of least code
(`Cslib.polyOfCode_leastIrreducibleCode`). The remainders of `X ^ e`,
`e < 2 m`, give the arithmetic of `𝔽₂[X] / (g)` in the power basis
(`Cslib.pow_eq_sum_powerTable`).

## Main definitions

* `Cslib.polyOfBits`: the binary polynomial with a given coefficient list.
* `Cslib.mulXMod`, `Cslib.modBits`: reduction modulo a binary
  polynomial.
* `Cslib.modMulBits`: table-free modular multiplication.
* `Cslib.isIrreducibleCode`: the irreducibility test by trial division.
* `Cslib.leastIrreducibleCode`: the exhaustive search for the least code.
* `Cslib.powerTable`: the remainders of the powers of `X`.

## Main results

* `Cslib.mk_polyOfBits_modBits`: `modBits g f` is congruent to `f` modulo `g`.
* `Cslib.modBits_all_false_iff`: the divisibility test.
* `Cslib.isIrreducibleCode_iff`: trial division decides irreducibility.
* `Cslib.polyOfCode_leastIrreducibleCode`: the search finds `leastIrreducible p`.
* `Cslib.leastIrreducible_eight`: the degree-eight least irreducible polynomial has code `283`.
* `Cslib.pow_eq_sum_powerTable`: powers of a root in the power basis.

## References

* [R. Lidl, H. Niederreiter, *Finite Fields*, Chapters 1 and 3][LidlNiederreiter1997]
-/

@[expose] public section

namespace Cslib

open BitString Polynomial

/-- The binary polynomial with coefficient list `l`, constant term first. -/
noncomputable def polyOfBits : List Bool → (ZMod 2)[X]
  | [] => 0
  | b :: l => C (bitEquiv.symm b) + X * polyOfBits l

@[simp]
theorem polyOfBits_nil : polyOfBits [] = 0 := rfl

@[simp]
theorem polyOfBits_cons (b : Bool) (l : List Bool) :
    polyOfBits (b :: l) = C (bitEquiv.symm b) + X * polyOfBits l := rfl

/-- Coefficient `i` of `polyOfBits l` is the `i`-th supplied bit, or zero past the list. -/
theorem coeff_polyOfBits (l : List Bool) (i : ℕ) :
    (polyOfBits l).coeff i = bitEquiv.symm (l.getD i false) := by
  induction l generalizing i with
  | nil => simp
  | cons b l ih =>
    rw [polyOfBits_cons, coeff_add, coeff_C]
    cases i with
    | zero => simp
    | succ k => simp [coeff_X_mul, ih k]

/-- Concatenating coefficient lists shifts the upper polynomial by `X ^ l.length`. -/
theorem polyOfBits_append (l l' : List Bool) :
    polyOfBits (l ++ l') = polyOfBits l + X ^ l.length * polyOfBits l' := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.cons_append, polyOfBits_cons, polyOfBits_cons, ih, List.length_cons, pow_succ]
    ring

@[simp]
theorem polyOfBits_replicate_false (k : ℕ) : polyOfBits (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih, bitEquiv_symm_false]

/-- The coefficient list of the monomial `X ^ k`. -/
private theorem polyOfBits_replicate_append_true (k : ℕ) :
    polyOfBits (List.replicate k false ++ [true]) = X ^ k := by
  simp [polyOfBits_append, bitEquiv_symm_true]

/-- Equal-length coefficient lists add by pointwise XOR. -/
theorem polyOfBits_zipWith_xor {l l' : List Bool} (h : l.length = l'.length) :
    polyOfBits (l.zipWith xor l') = polyOfBits l + polyOfBits l' := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons b l ih =>
    cases l' with
    | nil => simp at h
    | cons b' l' =>
      simp only [List.zipWith_cons_cons, polyOfBits_cons, List.length_cons,
        Nat.add_right_cancel_iff] at h ⊢
      have hxor : bitEquiv.symm (b ^^ b') = bitEquiv.symm b + bitEquiv.symm b' := by
        cases b <;> cases b' <;> decide
      rw [ih h, hxor, C_add]; ring

theorem polyOfBits_eq_zero_iff {l : List Bool} : polyOfBits l = 0 ↔ ∀ b ∈ l, b = false := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [polyOfBits_cons, List.forall_mem_cons, ← ih]
    refine ⟨fun h => ?_, fun ⟨hb, h⟩ => by simp [hb, h, bitEquiv_symm_false]⟩
    have h0 := congrArg (·.coeff 0) h
    simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero, coeff_zero] at h0
    obtain rfl : b = false := by cases b <;> simp_all
    simpa [bitEquiv_symm_false, X_ne_zero] using h

/-- If `true` appears in `l`, then `polyOfBits l` is nonzero. -/
theorem polyOfBits_ne_zero_of_mem {l : List Bool} (h : true ∈ l) : polyOfBits l ≠ 0 :=
  fun h0 => Bool.true_eq_false.mp (polyOfBits_eq_zero_iff.mp h0 true h)

/-- The degree of `polyOfBits l` is strictly less than `l.length`. -/
theorem degree_polyOfBits_lt (l : List Bool) : (polyOfBits l).degree < l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [polyOfBits_cons, List.length_cons]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (degree_C_le).trans_lt (by exact_mod_cast Nat.succ_pos _)
    · rcases eq_or_ne (polyOfBits l) 0 with h | h
      · rw [h, mul_zero, degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [degree_mul, degree_X, degree_eq_natDegree h, add_comm 1]
        rw [degree_eq_natDegree h] at ih
        exact_mod_cast Nat.succ_lt_succ (WithBot.coe_lt_coe.1 ih)

/-- Dropping a top coefficient that is zero does not change the polynomial. -/
private theorem polyOfBits_take_of_getD {l : List Bool} {m : ℕ} (hl : l.length = m + 1)
    (htop : l.getD m false = false) : polyOfBits (l.take m) = polyOfBits l := by
  conv_rhs => rw [← List.take_append_drop m l]
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega),
    ← List.getD_eq_getElem _ false (by omega), htop, polyOfBits_append]
  simp [bitEquiv_symm_false]

/-- Evaluating `polyOfBits l` at `α` sums `l.getD d false • α ^ d` over `d < l.length`. -/
theorem aeval_polyOfBits {A : Type*} [CommSemiring A] [Algebra (ZMod 2) A] (α : A)
    (l : List Bool) :
    aeval α (polyOfBits l) =
      ∑ d ∈ Finset.range l.length, bitEquiv.symm (l.getD d false) • α ^ d := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [polyOfBits_cons, map_add, map_mul, aeval_C, aeval_X, ih, List.length_cons,
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero,
      Algebra.algebraMap_eq_smul_one]
    rw [add_comm]
    exact congrArg (· + _) (Finset.sum_congr rfl fun d _ => by rw [mul_smul_comm, pow_succ'])

/-- The coefficient list of the code `m`, its binary digits, gives the polynomial with code `m`. -/
theorem polyOfBits_bits (m : ℕ) : polyOfBits m.bits = polyOfCode m := by
  induction m using Nat.binaryRec' with
  | zero => simp
  | bit b n hn ih =>
    rw [Nat.bits_append_bit _ _ hn, polyOfBits_cons, ih, Nat.bit_val]
    have hb : (bitEquiv.symm b).val = b.toNat := by cases b <;> rfl
    rw [← hb, ← polyOfCode_two_mul_add, add_comm]

/-- A fixed-width little-endian word represents the same binary polynomial as its bounded code. -/
theorem polyOfBits_lowBits {width code : ℕ} (hcode : code < 2 ^ width) :
    polyOfBits (lowBits width code) = polyOfCode code := by
  ext i
  rw [coeff_polyOfBits, coeff_polyOfCode]
  by_cases hi : i < width
  · simp [lowBits, hi]
  · have hpow : code < 2 ^ i :=
      hcode.trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_gt hi))
    rw [Nat.testBit_lt_two_pow hpow]
    simp [lowBits, hi, bitEquiv_symm_false]

/-- The binary digits of a nonzero number end with a one. -/
theorem exists_bits_eq_append_true {m : ℕ} (hm : m ≠ 0) : ∃ l, m.bits = l ++ [true] := by
  induction m using Nat.binaryRec' with
  | zero => exact absurd rfl hm
  | bit b n hn ih =>
    rw [Nat.bits_append_bit _ _ hn]
    rcases Decidable.eq_or_ne n 0 with rfl | hn0
    · exact ⟨[], by simp [hn rfl]⟩
    · obtain ⟨l, hl⟩ := ih hn0
      exact ⟨b :: l, by rw [hl, List.cons_append]⟩

theorem natDegree_polyOfBits_append_true (l : List Bool) :
    (polyOfBits (l ++ [true])).natDegree = l.length := by
  simp only [polyOfBits_append, polyOfBits_cons, bitEquiv_symm_true, map_one, polyOfBits_nil,
    mul_zero, add_zero, mul_one]
  rw [add_comm, natDegree_add_eq_left_of_degree_lt
    ((degree_polyOfBits_lt l).trans_eq (degree_X_pow _).symm), natDegree_X_pow]

/-! ### Reduction modulo a binary polynomial -/

/-- Multiplication by `X` modulo the polynomial with coefficient list `g`, on coefficient lists of
length `g.length - 1`: shift up, add `g` when the coefficient of degree `g.length - 1` is one, and
drop that coefficient. -/
def mulXMod (g r : List Bool) : List Bool :=
  (if (false :: r).getD (g.length - 1) false then (false :: r).zipWith xor g
    else false :: r).take (g.length - 1)

private theorem length_mulXMod (g r : List Bool) (h : r.length = g.length - 1) :
    (mulXMod g r).length = g.length - 1 := by
  unfold mulXMod
  split_ifs <;> simp only [List.length_take, List.length_zipWith, List.length_cons, h] <;> omega

private theorem mk_polyOfBits_mulXMod (l r : List Bool) (h : r.length = l.length) :
    AdjoinRoot.mk (polyOfBits (l ++ [true])) (polyOfBits (mulXMod (l ++ [true]) r)) =
      AdjoinRoot.mk (polyOfBits (l ++ [true])) (X * polyOfBits r) := by
  have hlen : (l ++ [true]).length - 1 = l.length := by simp
  have hs : (false :: r).length = l.length + 1 := by simp [h]
  unfold mulXMod
  rw [hlen]
  split_ifs with htop
  · have hz : ((false :: r).zipWith xor (l ++ [true])).length = l.length + 1 := by simp [h]
    have htop' : ((false :: r).zipWith xor (l ++ [true])).getD l.length false = false := by
      rw [List.getD_eq_getElem _ _ (by omega)] at htop ⊢
      simp [List.getElem_zipWith, htop, List.getElem_append_right]
    rw [polyOfBits_take_of_getD hz htop', polyOfBits_zipWith_xor (by simp [h]), polyOfBits_cons,
      bitEquiv_symm_false, map_zero, zero_add, map_add, AdjoinRoot.mk_self, add_zero]
  · rw [polyOfBits_take_of_getD hs (Bool.eq_false_iff.mpr htop), polyOfBits_cons,
      bitEquiv_symm_false, map_zero, zero_add]

/-- One step of `modBits`: the next power of `X` modulo `g`, and the partial remainder. -/
def modStep (g : List Bool) (state : List Bool × List Bool) (b : Bool) :
    List Bool × List Bool :=
  (mulXMod g state.1, if b then state.2.zipWith xor state.1 else state.2)

private theorem length_modStep_acc (g p a : List Bool) (b : Bool)
    (hp : p.length = g.length - 1) (ha : a.length = g.length - 1) :
    (modStep g (p, a) b).2.length = g.length - 1 := by
  unfold modStep
  split <;> simp [hp, ha]

/-- The remainder of the polynomial with coefficient list `f` modulo the one with coefficient list
`g`, as a coefficient list of length `g.length - 1`: the sum of the remainders of the powers
`X ^ j` with `f j = 1`, computed by repeated multiplication by `X` modulo `g`. -/
def modBits (g f : List Bool) : List Bool :=
  (f.foldl (modStep g)
    ((true :: List.replicate (g.length - 2) false).take (g.length - 1),
      List.replicate (g.length - 1) false)).2

private theorem modStep_foldl (l f p a : List Bool) (hp : p.length = l.length)
    (ha : a.length = l.length) :
    (f.foldl (modStep (l ++ [true])) (p, a)).1.length = l.length ∧
      (f.foldl (modStep (l ++ [true])) (p, a)).2.length = l.length ∧
      AdjoinRoot.mk (polyOfBits (l ++ [true]))
          (polyOfBits (f.foldl (modStep (l ++ [true])) (p, a)).1) =
        AdjoinRoot.mk (polyOfBits (l ++ [true])) (X ^ f.length * polyOfBits p) ∧
      AdjoinRoot.mk (polyOfBits (l ++ [true]))
          (polyOfBits (f.foldl (modStep (l ++ [true])) (p, a)).2) =
        AdjoinRoot.mk (polyOfBits (l ++ [true])) (polyOfBits a + polyOfBits p * polyOfBits f) := by
  induction f generalizing p a with
  | nil => simp [hp, ha]
  | cons b f ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (mulXMod (l ++ [true]) p) (if b then a.zipWith xor p else a)
      (by simpa using length_mulXMod (l ++ [true]) p (by simpa using hp))
      (by cases b <;> simp [hp, ha])
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [List.foldl_cons, modStep, h3, map_mul, mk_polyOfBits_mulXMod l p hp, map_mul,
        List.length_cons, pow_succ, map_mul, map_mul]
      ring
    · rw [List.foldl_cons, modStep, h4, map_add, map_mul, mk_polyOfBits_mulXMod l p hp,
        polyOfBits_cons]
      cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte, polyOfBits_zipWith_xor (ha.trans hp.symm),
          bitEquiv_symm_false, bitEquiv_symm_true, map_add, map_mul, map_zero, map_one] <;>
        ring

private theorem length_modBits (l f : List Bool) : (modBits (l ++ [true]) f).length = l.length := by
  have hlen : (l ++ [true]).length - 1 = l.length := by simp
  unfold modBits
  rw [hlen]
  exact (modStep_foldl l f _ _ (by simp; omega) List.length_replicate).2.1

/-- Multiply two coefficient words modulo `g` by scanning the bits of `b`. The two live
words hold successive shifts of `a` modulo `g` and the partial product. For a monic modulus,
`a` should have length one less than `g`. -/
def modMulBits (g a b : List Bool) : List Bool :=
  (b.foldl (modStep g) (a, List.replicate (g.length - 1) false)).2

/-- Multiplication retains the modulus width for any supplied modulus if the first operand
already has that width. -/
theorem length_modMulBits (g a b : List Bool) (ha : a.length = g.length - 1) :
    (modMulBits g a b).length = g.length - 1 := by
  have h (bits shift acc : List Bool) (hs : shift.length = g.length - 1)
      (ha : acc.length = g.length - 1) :
      (bits.foldl (modStep g) (shift, acc)).2.length = g.length - 1 := by
    induction bits generalizing shift acc with
    | nil => exact ha
    | cons bit bits ih =>
      exact ih _ _ (length_mulXMod g shift hs) (length_modStep_acc g shift acc bit hs ha)
  exact h b a _ ha (by simp)

/-- With `a` padded to the degree of the modulus, any prefix of the multiplier leaves two
degree-sized words and its modular product is the product in the quotient. -/
theorem modMulBits_spec (l a b : List Bool) (ha : a.length = l.length) :
    (b.foldl (modStep (l ++ [true])) (a, List.replicate l.length false)).1.length = l.length ∧
    (modMulBits (l ++ [true]) a b).length = l.length ∧
    AdjoinRoot.mk (polyOfBits (l ++ [true])) (polyOfBits (modMulBits (l ++ [true]) a b)) =
      AdjoinRoot.mk (polyOfBits (l ++ [true])) (polyOfBits a * polyOfBits b) := by
  obtain ⟨hshift, hprod, _, hmul⟩ := modStep_foldl l b a (List.replicate l.length false) ha
    List.length_replicate
  simpa [modMulBits] using And.intro hshift (And.intro hprod hmul)

private theorem mk_polyOfBits_one (l : List Bool) :
    AdjoinRoot.mk (polyOfBits (l ++ [true]))
      (polyOfBits ((true :: List.replicate ((l ++ [true]).length - 2) false).take l.length)) =
      1 := by
  rcases l.eq_nil_or_concat with rfl | ⟨l', b, rfl⟩
  · have h1 : polyOfBits ([] ++ [true]) = 1 := by simp [bitEquiv_symm_true]
    rw [h1, ← map_one (AdjoinRoot.mk (1 : (ZMod 2)[X])), AdjoinRoot.mk_eq_mk]
    exact one_dvd _
  · rw [List.length_append, List.length_singleton, List.length_concat, List.take_succ_cons]
    simp [bitEquiv_symm_true]

/-- For a coefficient list `g = l ++ [true]` with top coefficient one, `modBits g f` is congruent
to `f` modulo the polynomial of `g`: both have the same image in `AdjoinRoot (polyOfBits g)`. -/
theorem mk_polyOfBits_modBits (l f : List Bool) :
    AdjoinRoot.mk (polyOfBits (l ++ [true])) (polyOfBits (modBits (l ++ [true]) f)) =
      AdjoinRoot.mk (polyOfBits (l ++ [true])) (polyOfBits f) := by
  have hlen : (l ++ [true]).length - 1 = l.length := by simp
  unfold modBits
  rw [hlen, (modStep_foldl l f _ _ (by simp; omega) List.length_replicate).2.2.2, map_add, map_mul,
    mk_polyOfBits_one]
  simp

/-- **The divisibility test**: the polynomial with coefficient list `l ++ [true]` divides the one
with coefficient list `f` exactly when the remainder `modBits` vanishes. -/
theorem modBits_all_false_iff (l f : List Bool) :
    (∀ b ∈ modBits (l ++ [true]) f, b = false) ↔ polyOfBits (l ++ [true]) ∣ polyOfBits f := by
  rw [← polyOfBits_eq_zero_iff, ← AdjoinRoot.mk_eq_zero, ← mk_polyOfBits_modBits,
    AdjoinRoot.mk_eq_zero]
  refine ⟨fun h => h ▸ dvd_zero _, fun h => eq_zero_of_dvd_of_degree_lt h ?_⟩
  rw [degree_eq_natDegree (polyOfBits_ne_zero_of_mem (by simp : true ∈ l ++ [true])),
    natDegree_polyOfBits_append_true, ← length_modBits l f]
  exact degree_polyOfBits_lt _

private theorem natDegree_polyOfCode_eq_log (m : ℕ) : (polyOfCode m).natDegree = Nat.log 2 m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · exact natDegree_polyOfCode hm

/-- The divisibility test on codes: for `d ≠ 0`, some coefficient of the remainder of `f` modulo
the polynomial with code `d` is one exactly when that polynomial does not divide `f`. -/
theorem any_modBits_bits_iff {d : ℕ} (hd : d ≠ 0) (f : List Bool) :
    (modBits d.bits f).any id = true ↔ ¬ polyOfCode d ∣ polyOfBits f := by
  obtain ⟨l, hl⟩ := exists_bits_eq_append_true hd
  rw [← polyOfBits_bits, hl, ← modBits_all_false_iff]
  simp [List.any_eq_true]

/-- One trial divisor passes when its degree is outside the tested range or its remainder
is nonzero. Both codes use their little-endian binary coefficient words. -/
def divisorPasses (candidate divisor : ℕ) : Bool :=
  decide (divisor < 2) || decide (Nat.log 2 candidate / 2 < Nat.log 2 divisor) ||
    (modBits divisor.bits candidate.bits).any id

/-- **Trial division**: whether the binary polynomial with code `m` is irreducible. It is when
`m ≥ 2` and no polynomial of degree between `1` and half the degree of `m` (a code `d < m`)
divides it. -/
def isIrreducibleCode (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range m).all (divisorPasses m)

/-- **Trial division decides irreducibility**: `isIrreducibleCode m` holds exactly when the binary
polynomial with code `m` is irreducible. -/
theorem isIrreducibleCode_iff (m : ℕ) :
    isIrreducibleCode m = true ↔ Irreducible (polyOfCode m) := by
  unfold isIrreducibleCode divisorPasses
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  rcases lt_or_ge m 2 with hm | hm
  · simp only [not_le.2 hm, false_and, false_iff]
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    exacts [by simp, polyOfCode_one.symm ▸ not_irreducible_one]
  have hm0 : m ≠ 0 := by omega
  have hdeg : (polyOfCode m).natDegree = Nat.log 2 m := natDegree_polyOfCode hm0
  have hlog : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le one_lt_two (by simpa using hm)
  have hF0 : polyOfCode m ≠ 0 := (polyOfCode_ne_zero_and_natDegree hm0).1
  rw [irreducible_iff_lt_natDegree_lt hF0 (not_isUnit_of_natDegree_pos _ (by omega)), hdeg,
    ← polyOfBits_bits m]
  simp only [hm, true_and]
  constructor
  · intro h q hq hdq hdvd
    obtain ⟨d, rfl⟩ := polyOfCode_surjective q
    have hd0 : d ≠ 0 := fun h => hq.ne_zero (h ▸ polyOfCode_zero)
    rw [natDegree_polyOfCode hd0, Finset.mem_Ioc] at hdq
    have hd2 : 2 ≤ d := (Nat.pow_le_pow_right two_pos hdq.1).trans (Nat.pow_log_le_self 2 hd0)
    have hdm : d < m :=
      calc d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self one_lt_two d
        _ ≤ 2 ^ Nat.log 2 m := Nat.pow_le_pow_right two_pos (by omega)
        _ ≤ m := Nat.pow_log_le_self 2 hm0
    rcases h d hdm with (h | h) | h
    exacts [by omega, by omega, (any_modBits_bits_iff hd0 _).1 h hdvd]
  · intro h d hdm
    by_contra hc
    simp only [not_or, not_lt, Bool.not_eq_true] at hc
    obtain ⟨⟨hd2, hdlog⟩, hany⟩ := hc
    have hd0 : d ≠ 0 := by omega
    refine h (polyOfCode d) (monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree hd0).1) ?_
      (not_not.mp fun hndvd =>
        Bool.false_ne_true (hany.symm.trans ((any_modBits_bits_iff hd0 _).2 hndvd)))
    simpa only [natDegree_polyOfCode hd0, Finset.mem_Ioc] using ⟨Nat.log_pos one_lt_two hd2, hdlog⟩

/-- **The exhaustive search**: the least code `m < B` of an irreducible binary polynomial of degree
`p`, by trial division (`0` if there is none). -/
def leastIrreducibleCode (B p : ℕ) : ℕ :=
  ((List.range B).find? fun m => Nat.log 2 m == p && isIrreducibleCode m).getD 0

/-- The search finds the code of `leastIrreducible p` once its range contains all codes of degree
`p`. -/
theorem polyOfCode_leastIrreducibleCode {B p : ℕ} (hp : p ≠ 0) (hB : 2 ^ (p + 1) ≤ B) :
    polyOfCode (leastIrreducibleCode B p) = leastIrreducible p := by
  obtain ⟨m, -, hm2, hm3, hmin⟩ := exists_code_leastIrreducible hp
  have hP (j : ℕ) : (Nat.log 2 j == p && isIrreducibleCode j) = true ↔
      Irreducible (polyOfCode j) ∧ (polyOfCode j).natDegree = p := by
    rw [Bool.and_eq_true, beq_iff_eq, isIrreducibleCode_iff, natDegree_polyOfCode_eq_log, and_comm]
  have hfind :
      (List.range B).find? (fun m => Nat.log 2 m == p && isIrreducibleCode m) = some m := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨(hP m).2 ⟨hm3 ▸ irreducible_leastIrreducible p, hm3 ▸ natDegree_leastIrreducible hp⟩,
      m, List.length_range ▸ hm2.trans_le hB, by simp, fun j hj => ?_⟩
    rw [List.getElem_range, Bool.not_eq_true']
    exact Bool.eq_false_iff.2 fun h => hmin j hj ((hP j).1 h)
  rw [leastIrreducibleCode, hfind, Option.getD_some, hm3]

private def codeRange (start count : ℕ) : List ℕ :=
  (List.range count).map (start + ·)

private theorem codeRange_add (start first second : ℕ) :
    codeRange start (first + second) =
      codeRange start first ++ codeRange (start + first) second := by
  simp only [codeRange, List.range_add, List.map_append, List.map_map, Function.comp_def,
    Nat.add_assoc]

private theorem find?_codeRange_split_none {p : ℕ → Bool} {res : Option ℕ}
    (start first second : ℕ)
    (hfirst : (codeRange start first).find? p = none)
    (hrest : (codeRange (start + first) second).find? p = res) :
    (codeRange start (first + second)).find? p = res := by
  rw [codeRange_add, List.find?_append, hfirst, Option.none_or, hrest]

private theorem leastIrreducibleCode_eight : leastIrreducibleCode 512 8 = 283 := by
  let pred : ℕ → Bool := fun m => Nat.log 2 m == 8 && isIrreducibleCode m
  have hlow : (List.range 256).find? pred = none := by
    rw [List.find?_eq_none]
    intro m hm hpred
    have hm_lt : m < 256 := List.mem_range.mp hm
    have hlog : Nat.log 2 m = 8 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hpred).1
    rcases eq_or_ne m 0 with rfl | hm0
    · norm_num at hlog
    · exact (Nat.log_lt_of_lt_pow hm0 (by simpa using hm_lt)).ne hlog
  have h283_log : Nat.log 2 283 = 8 := by
    decide
  have h283_irreducible : isIrreducibleCode 283 = true := by
    unfold isIrreducibleCode
    rw [Bool.and_eq_true]
    refine ⟨by decide, ?_⟩
    rw [List.all_eq_true]
    intro d _
    by_cases hd32 : d < 32
    · interval_cases d <;> decide
    · have hlog : 5 ≤ Nat.log 2 d := Nat.le_log_of_pow_le one_lt_two (by omega)
      simp only [divisorPasses, Bool.or_eq_true, decide_eq_true_eq, h283_log]
      omega
  have h283 : (codeRange 283 1).find? pred = some 283 := by
    simp [pred, codeRange, h283_irreducible, h283_log]
  have hwindow : (codeRange 256 28).find? pred = some 283 :=
    find?_codeRange_split_none 256 4 24 (by decide) <|
    find?_codeRange_split_none 260 4 20 (by decide) <|
    find?_codeRange_split_none 264 4 16 (by decide) <|
    find?_codeRange_split_none 268 4 12 (by decide) <|
    find?_codeRange_split_none 272 4 8 (by decide) <|
    find?_codeRange_split_none 276 4 4 (by decide) <|
    find?_codeRange_split_none 280 1 3 (by decide) <|
    find?_codeRange_split_none 281 1 2 (by decide) <|
    find?_codeRange_split_none 282 1 1 (by decide) h283
  have hhigh : (codeRange 256 256).find? pred = some 283 := by
    rw [codeRange_add 256 28 228, List.find?_append, hwindow, Option.some_or]
  unfold leastIrreducibleCode
  rw [show List.range 512 =
      List.range 256 ++ codeRange 256 256 by
        unfold codeRange
        simpa using (List.range_add (n := 256) (m := 256)),
    List.find?_append, hlow, Option.none_or, hhigh, Option.getD_some]

/-- The least-code degree-eight irreducible binary polynomial has code `283 = 0b100011011`
(`X ^ 8 + X ^ 4 + X ^ 3 + X + 1`). -/
theorem leastIrreducible_eight : leastIrreducible 8 = polyOfCode 283 := by
  rw [← polyOfCode_leastIrreducibleCode (B := 512) (by norm_num) (by norm_num),
    leastIrreducibleCode_eight]

/-! ### Remainders of powers -/

/-- The coefficient lists of the remainders of `X ^ e`, `e < 2 (g.length - 1)`, modulo the
polynomial with coefficient list `g`. -/
def powerTable (g : List Bool) : List (List Bool) :=
  (List.range (2 * (g.length - 1))).map fun e => modBits g (List.replicate e false ++ [true])

/-- At a root `α` of the polynomial with coefficient list `l ++ [true]`, the power `α ^ e`,
`e < 2 l.length`, is the combination of the powers below `l.length` given by `powerTable`. -/
theorem pow_eq_sum_powerTable {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (l : List Bool)
    {α : A} (hα : aeval α (polyOfBits (l ++ [true])) = 0) {e : ℕ} (he : e < 2 * l.length) :
    α ^ e = ∑ d ∈ Finset.range l.length,
      bitEquiv.symm (((powerTable (l ++ [true])).getD e []).getD d false) • α ^ d := by
  rw [List.getD_eq_getElem _ _ (by simp [powerTable, he])]
  simp only [powerTable, List.getElem_map, List.getElem_range]
  rw [← length_modBits l _, ← aeval_polyOfBits]
  have h0 := aeval_eq_zero_of_dvd_aeval_eq_zero (polyOfBits_replicate_append_true e ▸
    AdjoinRoot.mk_eq_mk.1 (mk_polyOfBits_modBits l _)) hα
  rwa [map_sub, aeval_X_pow, sub_eq_zero, eq_comm] at h0

end Cslib
