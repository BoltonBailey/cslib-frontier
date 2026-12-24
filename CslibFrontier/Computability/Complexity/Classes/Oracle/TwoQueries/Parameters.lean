/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.SeedTest
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# The parameters of the proof of Theorem 1

[Fortnow2026, Section 6] chooses a power of two `N = 2 ^ k` of the form `n ^ K`, polynomial in the
length `n` of the input, together with `L = N ^ a` and `h` with `h ^ d ≤ L ≤ h ^ (2 d)`. Here all of
them are powers of two of the form `2 ^ (c + D ⌈log₂ (n + 1)⌉)`, which a polynomial-time machine
computes in unary.

## Main results

* `Cslib.Complexity.TwoQueries.exists_parameters`: the choice of the exponent `s (n)` for the proof
  of Theorem 1, with its polynomial-time and size facts.
* `Cslib.Complexity.TwoQueries.computableInPolyTime_seedTest`: the test `V*` is computed in
  polynomial time when the seeds are polynomially many.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib

/-- A function that is polynomially bounded is at most `2 ^ (c + D ⌈log₂ (n + 1)⌉)`. -/
private theorem exists_pow_clog_bound {W : ℕ → ℕ} (hW : PolynomiallyBounded W) :
    ∃ c D : ℕ, ∀ n, W n ≤ 2 ^ (c + D * Nat.clog 2 (n + 1)) := by
  obtain ⟨c, D, h⟩ := polynomiallyBounded_iff_le.mp hW
  refine ⟨c, D, fun n => ?_⟩
  calc W n ≤ c * (n + 1) ^ D := h n
    _ ≤ 2 ^ c * (2 ^ Nat.clog 2 (n + 1)) ^ D :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le
          (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) D)
    _ = 2 ^ (c + D * Nat.clog 2 (n + 1)) := by rw [← pow_mul, ← pow_add, mul_comm D]

/-- The exponent `s (n) = s₁ + D ⌈log₂ (n + 1)⌉` from which all the parameters are built. -/
private def sizeParam (s₁ D n : ℕ) : ℕ := s₁ + D * Nat.clog 2 (n + 1)

/-- The length of a bit string plus one, in unary. -/
private theorem length_polyTime : ComputableInPolyTime (fun x : Str => x.length + 1) encBits
    encUnary := by
  have := encoding_length (encBits : Str ↪ List Bool)
  polytime

/-- The exponent `s (n)` is computed in unary in polynomial time, from `n` in unary. -/
private theorem sizeParam_polyTime (s₁ D : ℕ) :
    ComputableInPolyTime (sizeParam s₁ D) encUnary encUnary := by
  have _ := unary_clog_const 2
  unfold sizeParam
  polytime

/-- The exponent `s (|x|)` is computed in unary in polynomial time, from the string `x`. -/
private theorem sizeParam_polyTime_length (s₁ D : ℕ) :
    ComputableInPolyTime (fun x : Str => sizeParam s₁ D x.length) encBits encUnary := by
  have _ := unary_clog_const 2
  have _ := length_polyTime
  unfold sizeParam
  polytime

/-- The power of two `2 ^ (a s (n))` is computed in unary in polynomial time. -/
private theorem twoPow_polyTime (s₁ D a : ℕ) :
    ComputableInPolyTime (fun x : Str => 2 ^ (sizeParam s₁ D x.length * a)) encBits encUnary := by
  have h := unary_pow_clog_const (size := fun x : Str => x.length + 1) length_polyTime
    (2 ^ (a * D)) 2
  have h2 := unary_mul' (const (2 ^ (a * s₁))) h
  convert h2 using 2 with x
  simp only [sizeParam]
  rw [← pow_mul, ← pow_add]
  congr 1
  ring

/-- `2 ^ ⌈log₂ N⌉ ≤ 2 N` for `1 ≤ N`. -/
private theorem two_pow_clog_le {N : ℕ} (hN : 1 ≤ N) : 2 ^ Nat.clog 2 N ≤ 2 * N := by
  rcases Nat.lt_or_ge 1 N with h | h
  · have h1 := Nat.pow_pred_clog_lt_self 2 h
    rw [Nat.pred_eq_sub_one] at h1
    have h2 : 1 ≤ Nat.clog 2 N := Nat.clog_pos Nat.one_lt_two h
    calc 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
          rw [← pow_succ']
          congr 1
          omega
      _ ≤ 2 * N := by omega
  · obtain rfl : N = 1 := by omega
    simp

/-- A power of two with exponent at most `c₁ + c₂ ⌈log₂ (n + 1)⌉` is polynomially bounded in the
length of the input. -/
private theorem polyBounded_two_pow_clog {c₁ c₂ : ℕ} {f : ℕ → ℕ}
    (hf : ∀ n, f n ≤ c₁ + c₂ * Nat.clog 2 (n + 1)) :
    PolyBounded (fun x : Str => x.length) fun x => 2 ^ f x.length := by
  refine ⟨fun n => 2 ^ c₁ * (2 * (n + 1)) ^ c₂, by fun_prop, fun x => ?_⟩
  calc 2 ^ f x.length ≤ 2 ^ (c₁ + c₂ * Nat.clog 2 (x.length + 1)) :=
        Nat.pow_le_pow_right Nat.two_pos (hf _)
    _ = 2 ^ c₁ * (2 ^ Nat.clog 2 (x.length + 1)) ^ c₂ := by rw [pow_add, mul_comm c₂, pow_mul]
    _ ≤ 2 ^ c₁ * (2 * (x.length + 1)) ^ c₂ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (two_pow_clog_le (Nat.succ_pos _)) _)

/-- **The parameters of Section 6.** For a polynomially bounded `W` there is an exponent function
`S (n) = s₁ + D ⌈log₂ (n + 1)⌉`, at least `k₀ + 3`, with `W n ≤ 2 ^ S n`, such that
`2 ^ (a S (|x|))` and `d S (|x|) a` are computed in unary in polynomial time from `x`, `b d S (n)`
is computed in unary in polynomial time from `n` in unary, and `2 ^ (b d S (|x|))` is polynomially
bounded in `|x|`. -/
theorem exists_parameters {W : ℕ → ℕ} (hW : PolynomiallyBounded W) (k₀ d a b : ℕ) :
    ∃ S : ℕ → ℕ, (∀ n, k₀ + 3 ≤ S n) ∧ (∀ n, W n ≤ 2 ^ S n) ∧
      ComputableInPolyTime (fun x : Str => 2 ^ (S x.length * a)) encBits encUnary ∧
      ComputableInPolyTime (fun x : Str => d * S x.length * a) encBits encUnary ∧
      ComputableInPolyTime (fun n => b * (d * S n)) encUnary encUnary ∧
      PolyBounded (fun x : Str => x.length) fun x => 2 ^ (b * (d * S x.length)) := by
  obtain ⟨c₀, D, hWD⟩ := exists_pow_clog_bound hW
  have h1 := sizeParam_polyTime (c₀ + k₀ + 3) D
  have h2 := sizeParam_polyTime_length (c₀ + k₀ + 3) D
  refine ⟨sizeParam (c₀ + k₀ + 3) D, fun n => ?_, fun n => ?_, twoPow_polyTime _ _ _,
    by polytime, by polytime, ?_⟩
  · simp only [sizeParam]
    omega
  · refine (hWD n).trans (Nat.pow_le_pow_right Nat.two_pos ?_)
    simp only [sizeParam]
    omega
  · refine polyBounded_two_pow_clog (c₁ := b * d * (c₀ + k₀ + 3)) (c₂ := b * d * D)
      (f := fun n => b * (d * sizeParam (c₀ + k₀ + 3) D n)) fun n => ?_
    simp only [sizeParam]
    apply le_of_eq
    ring

/-- **`V*` is computed in polynomial time** when the seeds of `m (|x|)` bits are polynomially
many. The generator, the verifier and the request are polynomial-time, and the lengths `m (|x|)`
of the seeds and `r (|x|)` of the random strings are computed in unary. -/
theorem computableInPolyTime_seedTest {F : Str × Str → Str} {V : Str × Str → Bool}
    {q : Str × Str → Str} {m r : ℕ → ℕ}
    (hF : ComputableInPolyTime F (encProd encBits encBits) encBits)
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool)
    (hq : ComputableInPolyTime q (encProd encBits encBits) encBits)
    (hm : ComputableInPolyTime m encUnary encUnary) (hr : ComputableInPolyTime r encUnary encUnary)
    (hbudget : PolyBounded (fun x : Str => x.length) fun x => 2 ^ m x.length) :
    ComputableInPolyTime (fun t : Str × Str × Str =>
      seedTest F V q (m t.1.length) (r t.1.length) t.1 t.2.1 t.2.2)
      (encProd encBits (encProd encBits encBits)) encBool := by
  have hm' : ComputableInPolyTime (fun t : Str × Str × Str => m t.1.length)
      (encProd encBits (encProd encBits encBits)) encUnary := by polytime
  obtain ⟨c, d, hcd⟩ := hbudget.exists_le
  have hbudget' : PolyBounded
      (fun t : Str × Str × Str => (encProd encBits (encProd encBits encBits) t).length)
      fun t => 2 ^ m t.1.length :=
    ⟨fun n => c * (n + 1) ^ d, PolynomiallyBounded.of_forall_le c d fun _ => le_rfl,
      fun t => (hcd t.1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (by enc_len) d))⟩
  have hlist := bitsEnumList_of_polyBounded hm' hbudget'
  have htest : ComputableInPolyTime
      (fun u : (Str × Str × Str) × Str =>
        V (q (u.1.1, (F (u.1.2.1, u.2)).take (r u.1.1.length)), u.1.2.2))
      (encProd (encProd encBits (encProd encBits encBits)) encBits) encBool := by
    polytime
  exact anyWithEncoding (test := fun u : (Str × Str × Str) × Str =>
    V (q (u.1.1, (F (u.1.2.1, u.2)).take (r u.1.1.length)), u.1.2.2)) htest id' hlist

end Cslib.Complexity.TwoQueries
