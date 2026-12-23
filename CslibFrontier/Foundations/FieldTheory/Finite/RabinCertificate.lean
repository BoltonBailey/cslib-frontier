/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Kernel-Checked Rabin Irreducibility, Minimality, and Pentanomial Reduction

Generic certificate infrastructure for explicit realizations of `Cslib.BinaryField n` at
power-of-two degrees `n = 2 ^ e` with pentanomial moduli `X^n + X^c + X^b + X^a + 1`:

1. **Rabin irreducibility at power-of-two degrees (`irreducible_polyOfCode_of_rabin_pow2`)**:
   proves `Irreducible (polyOfCode m)` over `ZMod 2` from kernel-checked `powModCode` Frobenius
   evaluations at `2 ^ (n / 2)` and a `mulCode` Bézout witness ([Rabin1980b], MIT/LCS/TR-213
   (Jan. 1979 preprint), §1, Lemma 1, eqs. (2)-(3), printed p. 7 / PDF p. 11;
   [LidlNiederreiter1997], locator not verified).
2. **Lexicographic minimality (`checkOddFactors`, `leastIrreducible_eq_of_oddFactors`)**:
   certifies `Cslib.leastIrreducible n = polyOfCode (2 ^ n + low)` by ruling out even codes
   (divisible by `X`) and verifying a small-degree factor list for all odd codes `< low`.
3. **Two-pass pentanomial bitwise reduction (`pentanomialReduceStep`, `pentanomialReduce`)**:
   loop-free bitwise reduction modulo `X^n + X^c + X^b + X^a + 1` (for `a ≤ c`, `b ≤ c`,
   `2 * c ≤ n`) preserving residue classes (`mk_polyOfCode_pentanomialReduce`) and mapping
   `< 2 ^ (2 * n)` into `< 2 ^ n` (`pentanomialReduce_lt`), ready to apply
   `BinaryField.val_equivFin_mul_of_reduce` from `CodeArithmetic`.

## Main definitions

* `Cslib.checkOddFactors`: decidable verifier checking a list of small-degree divisors for
  consecutive odd degree-`n` binary polynomial codes.
* `Cslib.pentanomialReduceStep`, `Cslib.pentanomialReduce`: single-pass and two-pass bitwise
  reduction modulo `X^n + X^c + X^b + X^a + 1`.

## Main results

* `Cslib.polyOfCode_two_pow_add`: splits `polyOfCode (2 ^ n + low) = X ^ n + polyOfCode low`
  for `low < 2 ^ n`.
* `Cslib.irreducible_polyOfCode_of_rabin_pow2`: kernel-checked Rabin irreducibility for
  power-of-two degree binary polynomial codes.
* `Cslib.leastIrreducible_eq_of_oddFactors`: certifies `leastIrreducible n = polyOfCode (2^n + low)`
  from irreducibility plus a checked odd-factor list.
* `Cslib.mk_polyOfCode_pentanomialReduce`, `Cslib.pentanomialReduce_lt`: correctness and output
  range of two-pass pentanomial bitwise reduction.

## References

* [M. O. Rabin, *Probabilistic Algorithms in Finite Fields*][Rabin1980b], MIT/LCS/TR-213
  (Jan. 1979 preprint), §1, Lemma 1, eqs. (2)-(3), printed p. 7 / PDF p. 11.
* [R. Lidl and H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed. (locator not
  verified).
-/

public section

namespace Cslib

open BitString Polynomial

/-! ### Power-of-two Rabin irreducibility certificate -/

/-- **Power-of-two Rabin irreducibility certificate**: for `n = 2 ^ e` (`e ≥ 1`), a degree-`n`
binary polynomial `polyOfCode m` over `ZMod 2` is irreducible if `X ^ (2 ^ (n / 2)) ≡ rHalf`,
`rHalf ^ (2 ^ (n / 2)) ≡ X` modulo `polyOfCode m`, and `u * m + v * (rHalf + X) = 1`. -/
theorem irreducible_polyOfCode_of_rabin_pow2 {e m rHalf u v : ℕ} (he : 0 < e)
    (hm_deg : (polyOfCode m).natDegree = 2 ^ e)
    (hfrob1 : powModCode 2 (2 ^ (2 ^ (e - 1))) m = rHalf)
    (hfrob2 : powModCode rHalf (2 ^ (2 ^ (e - 1))) m = 2)
    (hbez : mulCode u m ^^^ mulCode v (rHalf ^^^ 2) = 1) :
    Irreducible (polyOfCode m) := by
  have hf1 : AdjoinRoot.mk (polyOfCode m) (Polynomial.X ^ (2 ^ (2 ^ (e - 1)))) =
      AdjoinRoot.mk (polyOfCode m) (polyOfCode rHalf) := by
    have h := congrArg (fun c => AdjoinRoot.mk (polyOfCode m) (polyOfCode c)) hfrob1
    rwa [mk_polyOfCode_powModCode, polyOfCode_two, ← map_pow] at h
  have hf2 : AdjoinRoot.mk (polyOfCode m) (Polynomial.X ^ (2 ^ (2 ^ e))) =
      AdjoinRoot.mk (polyOfCode m) Polynomial.X := by
    have h := congrArg (fun c => AdjoinRoot.mk (polyOfCode m) (polyOfCode c)) hfrob2
    have hpow : 2 ^ (e - 1) + 2 ^ (e - 1) = 2 ^ e := by
      rw [← two_mul, ← pow_succ', Nat.sub_add_cancel he]
    rwa [mk_polyOfCode_powModCode, polyOfCode_two, ← hf1, map_pow, ← pow_mul, ← pow_add,
      hpow, ← map_pow] at h
  have hbezP : polyOfCode u * polyOfCode m +
      polyOfCode v * (polyOfCode rHalf + Polynomial.X) = 1 := by
    have h := congrArg polyOfCode hbez
    rwa [polyOfCode_xor, polyOfCode_mulCode, polyOfCode_mulCode, polyOfCode_xor,
      polyOfCode_two, polyOfCode_one] at h
  rw [Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime', hm_deg, Nat.card_zmod]
  refine ⟨Nat.one_le_two_pow, ?_, ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero, map_sub, hf2, sub_self]
  · intro p hp hpdvd
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpdvd)
    subst hp2
    have hdiv : 2 ^ e / 2 = 2 ^ (e - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
      exact Nat.mul_div_right _ two_pos
    obtain ⟨q, hq⟩ : polyOfCode m ∣ Polynomial.X ^ (2 ^ (2 ^ (e - 1))) - polyOfCode rHalf := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, hf1, sub_self]
    have hsub : Polynomial.X ^ (2 ^ (2 ^ (e - 1))) - Polynomial.X =
        polyOfCode rHalf + Polynomial.X + polyOfCode m * q := by
      linear_combination hq - Polynomial.X * CharTwo.two_eq_zero (R := (ZMod 2)[X])
    refine ⟨polyOfCode u - polyOfCode v * q, polyOfCode v, ?_⟩
    rw [hdiv, hsub]
    linear_combination hbezP

/-! ### Minimality among degree-`n` binary polynomial codes -/

/-- Decidable check verifying that each entry `d` of `fs` satisfies `2 ≤ d < 2 ^ maxDeg` and
divides `X ^ n + polyOfCode (low + 2 * k)`. -/
@[expose] def checkOddFactors (n maxDeg : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | low, d :: rest =>
    (2 ≤ d && d < 2 ^ maxDeg && powModCode 2 n d == modCode low d) &&
      checkOddFactors n maxDeg (low + 2) rest

private theorem not_irreducible_of_dvd_of_natDegree {f p : (ZMod 2)[X]}
    (hdvd : p ∣ f) (h1 : 1 ≤ p.natDegree) (hlt : p.natDegree < f.natDegree) :
    ¬ Irreducible f := by
  intro hirr
  have hp0 : p ≠ 0 := fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at h1
    omega
  obtain ⟨q, hq⟩ := hdvd
  rcases hirr.isUnit_or_isUnit hq with hpu | hqu
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hpu
    omega
  · have hmul := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hp0 hqu.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit hqu, add_zero] at hmul
    omega

/-- Splitting `polyOfCode (2 ^ n + low) = X ^ n + polyOfCode low` when `low < 2 ^ n`. -/
theorem polyOfCode_two_pow_add {n low : ℕ} (hlow : low < 2 ^ n) :
    polyOfCode (2 ^ n + low) = Polynomial.X ^ n + polyOfCode low := by
  have hsp := polyOfCode_eq_and_add_shiftRight (2 ^ n + low) n
  have hand : (2 ^ n + low) &&& (2 ^ n - 1) = low := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mod_left, Nat.mod_eq_of_lt hlow]
  have hshr : (2 ^ n + low) >>> n = 1 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.add_div_left _ (Nat.two_pow_pos n),
      Nat.div_eq_of_lt hlow, zero_add]
  rw [hand, hshr, polyOfCode_one, mul_one] at hsp
  exact hsp.trans (add_comm _ _)

private theorem not_irreducible_of_small_factor {n maxDeg low d : ℕ}
    (hmax : maxDeg ≤ n) (hlow : low < 2 ^ n)
    (hd2 : 2 ≤ d) (hd_hi : d < 2 ^ maxDeg) (hmod : powModCode 2 n d = modCode low d) :
    ¬ Irreducible (polyOfCode (2 ^ n + low)) := by
  have hd0 : d ≠ 0 := by omega
  have hm0 : 2 ^ n + low ≠ 0 := by have := Nat.two_pow_pos n; omega
  have hm_eq : polyOfCode (2 ^ n + low) = Polynomial.X ^ n + polyOfCode low :=
    polyOfCode_two_pow_add hlow
  have hpow : AdjoinRoot.mk (polyOfCode d) (Polynomial.X ^ n) =
      AdjoinRoot.mk (polyOfCode d) (polyOfCode low) := by
    have h := congrArg (fun c => AdjoinRoot.mk (polyOfCode d) (polyOfCode c)) hmod
    rwa [mk_polyOfCode_powModCode, mk_polyOfCode_modCode, polyOfCode_two, ← map_pow] at h
  have hdvd : polyOfCode d ∣ polyOfCode (2 ^ n + low) := by
    rw [← AdjoinRoot.mk_eq_zero, hm_eq, map_add, hpow, ← two_mul,
      show (2 : AdjoinRoot (polyOfCode d)) = 0 by
        change AdjoinRoot.of (polyOfCode d) (2 : ZMod 2) = 0
        rw [show (2 : ZMod 2) = 0 by decide, map_zero],
      zero_mul]
  have hd1 : 1 ≤ (polyOfCode d).natDegree := by
    rw [natDegree_polyOfCode hd0]
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  have hdlt : (polyOfCode d).natDegree < (polyOfCode (2 ^ n + low)).natDegree := by
    rw [natDegree_polyOfCode hd0, natDegree_polyOfCode hm0]
    have h1 : Nat.log 2 d < maxDeg := Nat.log_lt_of_lt_pow hd0 hd_hi
    have h2 : n ≤ Nat.log 2 (2 ^ n + low) := Nat.le_log_of_pow_le (by decide) (by omega)
    omega
  exact not_irreducible_of_dvd_of_natDegree hdvd hd1 hdlt

private theorem checkOddFactors_sound {n maxDeg : ℕ} (hmax : maxDeg ≤ n) :
    ∀ {low : ℕ} {fs : List ℕ}, checkOddFactors n maxDeg low fs = true →
      ∀ k < fs.length, low + 2 * k < 2 ^ n → ¬ Irreducible (polyOfCode (2 ^ n + (low + 2 * k)))
  | _, [], _, k, hk, _ => by
    simp only [List.length_nil] at hk
    omega
  | low, d :: rest, h, 0, _, hlt => by
    simp only [checkOddFactors, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hd2, hd_hi⟩, hmod⟩, _⟩
    simpa only [mul_zero, add_zero] using
      not_irreducible_of_small_factor hmax (by omega) hd2 hd_hi hmod
  | low, _ :: rest, h, k + 1, hk, hlt => by
    simp only [checkOddFactors, Bool.and_eq_true] at h
    have hk' : k < rest.length := by
      simp only [List.length_cons] at hk
      omega
    simpa only [show low + 2 + 2 * k = low + 2 * (k + 1) by omega] using
      checkOddFactors_sound hmax h.2 k hk' (by omega)

/-- Certifies `Cslib.leastIrreducible n = polyOfCode (2 ^ n + low)` whenever
`polyOfCode (2 ^ n + low)` is irreducible (`n ≥ 2`) and `fs` certifies a proper divisor for every
odd offset `< low` (which forces `2 ^ n + low < 2 ^ (n + 1)` and hence degree `n`). -/
theorem leastIrreducible_eq_of_oddFactors {n maxDeg low : ℕ} {fs : List ℕ}
    (hn : 2 ≤ n) (hmax : maxDeg ≤ n)
    (hirr : Irreducible (polyOfCode (2 ^ n + low)))
    (hlen : low ≤ 2 * fs.length + 1) (hok : checkOddFactors n maxDeg 1 fs = true) :
    leastIrreducible n = polyOfCode (2 ^ n + low) := by
  obtain ⟨m, hm_lo, hm_hi, hm_eq, hm_min⟩ := exists_code_leastIrreducible (p := n) (by omega)
  have hm_irr : Irreducible (polyOfCode m) := hm_eq ▸ irreducible_leastIrreducible n
  have hm_deg : (polyOfCode m).natDegree = n := hm_eq ▸ natDegree_leastIrreducible (by omega)
  have hge : 2 ^ n + low ≤ m := by
    by_contra hlt
    have hm_split : m = 2 ^ n + (m - 2 ^ n) := by omega
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (m - 2 ^ n)
    · have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hmeven : m = 2 * (2 ^ (n - 1) + k) := by omega
      have hdvd : Polynomial.X ∣ polyOfCode m :=
        ⟨polyOfCode (2 ^ (n - 1) + k), by rw [hmeven, polyOfCode_two_mul]⟩
      have hX1 : 1 ≤ (Polynomial.X : (ZMod 2)[X]).natDegree := by rw [Polynomial.natDegree_X]
      have hXlt : (Polynomial.X : (ZMod 2)[X]).natDegree < (polyOfCode m).natDegree := by
        rw [Polynomial.natDegree_X, hm_deg]
        omega
      exact not_irreducible_of_dvd_of_natDegree hdvd hX1 hXlt hm_irr
    · have hm_lt : m < 2 * 2 ^ n := by simpa only [pow_succ'] using hm_hi
      have hnot := checkOddFactors_sound hmax hok k (by omega) (by omega)
      rw [show 1 + 2 * k = m - 2 ^ n by omega, ← hm_split] at hnot
      exact hnot hm_irr
  have hdeg : (polyOfCode (2 ^ n + low)).natDegree = n := by
    have hne : 2 ^ n + low ≠ 0 := by have := Nat.two_pow_pos n; omega
    rw [natDegree_polyOfCode hne]
    have h1 : Nat.log 2 (2 ^ n + low) < n + 1 := Nat.log_lt_of_lt_pow hne (lt_of_le_of_lt hge hm_hi)
    have h2 : n ≤ Nat.log 2 (2 ^ n + low) := Nat.le_log_of_pow_le (by decide) (by omega)
    omega
  have hle : m ≤ 2 ^ n + low := by
    by_contra hgt
    exact hm_min (2 ^ n + low) (by omega) ⟨hirr, hdeg⟩
  rw [hm_eq, le_antisymm hle hge]

/-! ### Two-pass pentanomial bitwise reduction and `BinaryField` coordinate laws -/

/-- Single pass of bitwise reduction modulo the pentanomial `X^n + X^c + X^b + X^a + 1`. -/
@[expose] def pentanomialReduceStep (n a b c x : ℕ) : ℕ :=
  let h := x >>> n
  let lo := x &&& (2 ^ n - 1)
  lo ^^^ h ^^^ (h <<< a) ^^^ (h <<< b) ^^^ (h <<< c)

/-- Two-pass bitwise reduction modulo `X^n + X^c + X^b + X^a + 1`, sending any code `< 2 ^ (2 * n)`
to its canonical representative `< 2 ^ n` whenever `a ≤ c`, `b ≤ c`, and `2 * c ≤ n`. -/
@[expose] def pentanomialReduce (n a b c x : ℕ) : ℕ :=
  pentanomialReduceStep n a b c (pentanomialReduceStep n a b c x)

private theorem mk_polyOfCode_pentanomialReduceStep {n a b c : ℕ} {f : (ZMod 2)[X]}
    (hf : f = Polynomial.X ^ n + Polynomial.X ^ c + Polynomial.X ^ b + Polynomial.X ^ a + 1)
    (x : ℕ) :
    AdjoinRoot.mk f (polyOfCode (pentanomialReduceStep n a b c x)) =
      AdjoinRoot.mk f (polyOfCode x) := by
  have hsp := polyOfCode_eq_and_add_shiftRight x n
  have hstep : polyOfCode (pentanomialReduceStep n a b c x) =
      polyOfCode (x &&& (2 ^ n - 1)) +
        ((Polynomial.X : (ZMod 2)[X]) ^ c + Polynomial.X ^ b + Polynomial.X ^ a +
          (1 : (ZMod 2)[X])) * polyOfCode (x >>> n) := by
    simp only [pentanomialReduceStep, polyOfCode_xor, polyOfCode_shiftLeft]
    ring
  have hsum : polyOfCode x =
      polyOfCode (pentanomialReduceStep n a b c x) + f * polyOfCode (x >>> n) := by
    rw [hsp, hstep, hf]
    linear_combination
      -((Polynomial.X : (ZMod 2)[X]) ^ c + Polynomial.X ^ b + Polynomial.X ^ a +
        (1 : (ZMod 2)[X])) * polyOfCode (x >>> n) * CharTwo.two_eq_zero (R := (ZMod 2)[X])
  conv_rhs => rw [hsum]
  rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]

/-- Two-pass pentanomial reduction preserves polynomial classes modulo
`X^n + X^c + X^b + X^a + 1`. -/
theorem mk_polyOfCode_pentanomialReduce {n a b c : ℕ} {f : (ZMod 2)[X]}
    (hf : f = Polynomial.X ^ n + Polynomial.X ^ c + Polynomial.X ^ b + Polynomial.X ^ a + 1)
    (x : ℕ) :
    AdjoinRoot.mk f (polyOfCode (pentanomialReduce n a b c x)) = AdjoinRoot.mk f (polyOfCode x) :=
  (mk_polyOfCode_pentanomialReduceStep hf _).trans (mk_polyOfCode_pentanomialReduceStep hf x)

/-- Single pass of `pentanomialReduceStep` maps `< 2 ^ k` into `< 2 ^ (max n (k - n + c))`. -/
theorem pentanomialReduceStep_lt_of_lt {n a b c k x : ℕ}
    (ha : a ≤ c) (hb : b ≤ c) (hx : x < 2 ^ k) :
    pentanomialReduceStep n a b c x < 2 ^ (max n (k - n + c)) := by
  dsimp only [pentanomialReduceStep]
  set m := max n (k - n + c)
  have hlo : x &&& (2 ^ n - 1) < 2 ^ m := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt x (Nat.two_pow_pos n)
  have hh : x >>> n < 2 ^ (k - n) := by
    rw [Nat.shiftRight_eq_div_pow]
    rcases le_or_gt n k with hk | hk
    · have hpow : 2 ^ k = 2 ^ n * 2 ^ (k - n) := by rw [← pow_add, Nat.add_sub_cancel' hk]
      rw [hpow] at hx
      exact Nat.div_lt_of_lt_mul hx
    · rw [Nat.div_eq_of_lt (lt_trans hx (Nat.pow_lt_pow_right (by decide) hk))]
      exact Nat.two_pow_pos _
  have hltM (s : ℕ) (hs : s ≤ c) : (x >>> n) <<< s < 2 ^ m := by
    rw [Nat.shiftLeft_eq]
    calc (x >>> n) * 2 ^ s < 2 ^ (k - n) * 2 ^ s :=
        Nat.mul_lt_mul_of_pos_right hh (Nat.two_pow_pos s)
      _ ≤ 2 ^ (k - n) * 2 ^ c :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)
      _ = 2 ^ (k - n + c) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  have hl1 : x >>> n < 2 ^ m := by
    simpa only [Nat.shiftLeft_zero] using hltM 0 (Nat.zero_le c)
  exact Nat.xor_lt_two_pow
    (Nat.xor_lt_two_pow
      (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hlo hl1) (hltM a ha)) (hltM b hb))
    (hltM c le_rfl)

/-- Any code `< 2 ^ (2 * n)` reduces via `pentanomialReduce` to a canonical code `< 2 ^ n`
whenever `a ≤ c`, `b ≤ c`, and `2 * c ≤ n`. -/
theorem pentanomialReduce_lt {n a b c x : ℕ}
    (ha : a ≤ c) (hb : b ≤ c) (h2c : 2 * c ≤ n) (hx : x < 2 ^ (2 * n)) :
    pentanomialReduce n a b c x < 2 ^ n := by
  have h1 : pentanomialReduceStep n a b c x < 2 ^ (n + c) := by
    simpa only [show max n (2 * n - n + c) = n + c by omega] using
      pentanomialReduceStep_lt_of_lt (n := n) (k := 2 * n) ha hb hx
  simpa only [pentanomialReduce, show max n (n + c - n + c) = n by omega] using
    pentanomialReduceStep_lt_of_lt (n := n) (k := n + c) ha hb h1

end Cslib
