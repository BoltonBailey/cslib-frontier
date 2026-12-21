/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.Derandomizer
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEVerifier
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.SeedBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.SuccPow
import CslibFrontier.Tactic.PolyTime -- shake: keep

/-!
# The exponential-time derandomizing language is in `NE`

Let `V` be a verifier of a language in `NE` (`Cslib.Complexity.EasyWitness.NEVerifier`) and `U` a
polynomial-time Merlin–Arthur verifier with proofs of length `q` and coin strings of length `p`,
whose tests have at most `S` gates. On the words `w = delimit x ++ z` with `|z| = (|x| + 1) ^ 2`,
the derandomizer `Cslib.Complexity.EasyWitness.derandomizer V q p S U` guesses a truth table of
`2 ^ ⌈log₂ (ℓ x)⌉` bits, `ℓ = V.witnessLen`, whose first `ℓ x` bits `V` accepts as a witness for
`x`, and runs `U` on `z` against all seeds of the generator of the table.

The certificates of its language have `2 ^ O(|w|)` bits, and its verifier runs in time `2 ^ O(|w|)`
on them: the check of the table runs `V` in time `2 ^ O(|x|)`, and the seeds of the generator have
length linear in `|z|` (`Cslib.Complexity.EasyWitness.exists_tableSeedLength_le`), since the table
has `O(|x|)` input bits, so they are enumerated within time `2 ^ O(|z|)`. With
`Cslib.Complexity.EasyWitness.NEVerifier.language_mem_NE` this puts the language in `NE`.

## Main definitions

* `Cslib.Complexity.EasyWitness.isPadded`: the words `delimit x ++ z` with `|z| = (|x| + 1) ^ D`.
* `Cslib.Complexity.EasyWitness.derandomizer`: the exponential-time derandomizer.

## Main results

* `Cslib.Complexity.EasyWitness.Derandomizer.language_mem_NE`.
-/

open Turing Turing.MultiTapeTM Cslib.Crypto.PRG.NisanWigderson

public section

namespace Cslib.Complexity.EasyWitness

/-- Whether `w` is `delimit x ++ z` with `|z| = (|x| + 1) ^ D`: the padded words. -/
@[expose] def isPadded (D : ℕ) (w : List Bool) : Bool :=
  decide ((dropDelimited w).length = ((undelimit w).length + 1) ^ D)

/-- The padding test is computable in polynomial time. -/
theorem computableInPolyTime_isPadded (D : ℕ) :
    ComputableInPolyTime (isPadded D) encBits encBool := by polytime [isPadded]

/-- **The exponential-time derandomizer.** Let `V` be a verifier of a language in `NE`, with
witnesses of length `ℓ = V.witnessLen`, and `U` a Merlin–Arthur verifier with proofs of length `q`
and random strings of length `p`, whose tests have at most `S` gates. On the words
`w = delimit x ++ z` with `|z| = (|x| + 1) ^ 2`, the tables have `2 ^ ⌈log₂ (ℓ x)⌉` bits and their
first `ℓ x` bits must be accepted by `V` as a witness for `x`; Merlin sends a proof `y` of `q (|z|)`
bits, and Arthur accepts `U (z, y ++ ρ)` on the random string `ρ` of `p (|z|)` bits. All the seeds
of the generator of the table, for tests of `S (|z|)` gates, are enumerated. -/
@[expose] def derandomizer (V : NEVerifier) (q p S : Polynomial ℕ)
    (U : List Bool × List Bool → Bool) : TableDerandomizer where
  domain := isPadded 2
  tableBits w := Nat.clog 2 (V.witnessLen (undelimit w))
  check w T := V.verify (undelimit w, T.take (V.witnessLen (undelimit w)))
  proofLen w := q.eval (dropDelimited w).length
  test w y ρ := U (dropDelimited w, y ++ ρ)
  testSize w := S.eval (dropDelimited w).length
  coinLen w := p.eval (dropDelimited w).length
  seedBits w := tableSeedLength (Nat.clog 2 (V.witnessLen (undelimit w)))
    (S.eval (dropDelimited w).length) (p.eval (dropDelimited w).length)

namespace Derandomizer

variable (V : NEVerifier) (q p S : Polynomial ℕ) (U : List Bool × List Bool → Bool)

/-! ### Bounds -/

/-- The tables have `O(|x|)` input bits. -/
private theorem exists_tableBits_le :
    ∃ B : ℕ, ∀ x : List Bool, Nat.clog 2 (V.witnessLen x) ≤ B * (x.length + 1) := by
  obtain ⟨B, hB⟩ := V.witnessLen_lt
  exact ⟨B, fun x => Nat.clog_le_of_le_pow (by have := hB x; omega)⟩

/-- **The certificates are exponentially long.** -/
private theorem exists_certLength_le :
    ∃ B, ∀ w, (derandomizer V q p S U).certLength w + 1 ≤ 2 ^ (B * (w.length + 1)) := by
  obtain ⟨Cq, dq, hq⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval q)
  obtain ⟨A, hA⟩ := exists_tableBits_le V
  refine ⟨Cq + dq + A + 2, fun w => (derandomizer V q p S U).certLength_add_one_le
    (e := (Cq + dq + A) * (w.length + 1)) (fun _ => ?_) (fun _ => ?_) (fun _ => by nlinarith)⟩
  · have hq' := (hq _).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.add_le_add_right (length_dropDelimited_le w) 1) dq).trans
        (Nat.succ_pow_le_two_pow_mul _ _)))
    exact hq'.trans <| (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le).trans <|
      (pow_add 2 _ _).symm.trans_le (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  · exact ((hA _).trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (length_undelimit_le w) 1))).trans (by nlinarith)

/-- **The seed length is linear in the length of the word**, on the words that pass the length
test: the tables have `O(|x|)` input bits, whose square is `O(|z|)`. -/
private theorem exists_seedBits_le :
    ∃ k : ℕ, ∀ w : List Bool, isPadded 2 w = true →
      (derandomizer V q p S U).seedBits w ≤ k * (w.length + 1) := by
  obtain ⟨AS, dS, hS⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval S)
  obtain ⟨Ap, dp, hp⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval p)
  obtain ⟨B, hB⟩ := exists_tableBits_le V
  set A := B ^ 2 + B + AS + dS + Ap + dp + 1
  obtain ⟨k0, hk0⟩ := exists_tableSeedLength_le A
  refine ⟨k0, fun w hok => ?_⟩
  have hz : (dropDelimited w).length = ((undelimit w).length + 1) ^ 2 := of_decide_eq_true hok
  have hlen := length_undelimit_add_dropDelimited_le w
  set N := (dropDelimited w).length
  have hmono {e : ℕ} (he : e ≤ A) : (N + 1) ^ e ≤ (N + 1) ^ A :=
    Nat.pow_le_pow_right (by omega) he
  have hb2 : (Nat.clog 2 (V.witnessLen (undelimit w))) ^ 2 ≤ A * (N + 1) := by
    have h1 := Nat.pow_le_pow_left (hB (undelimit w)) 2
    rw [mul_pow, ← hz] at h1
    exact h1.trans (Nat.mul_le_mul (by omega) (Nat.le_succ N))
  exact (hk0 _ (S.eval N) (p.eval N) N hb2
    ((hS N).trans (Nat.mul_le_mul (by omega) (hmono (by omega))))
    ((hp N).trans (Nat.mul_le_mul (by omega) (hmono (by omega))))).trans
    (Nat.mul_le_mul_left _ (by omega))

/-- **The exponential-time derandomizing language is in `NE`.** -/
theorem language_mem_NE (hU : ComputableInPolyTime U encWordCert encBool) :
    (derandomizer V q p S U).language ∈ NE encBits := by
  set A := derandomizer V q p S U
  have hp' : ComputableInPolyTime A.proofLen encBits encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime [A, derandomizer])
  have hS' : ComputableInPolyTime A.testSize encBits encUnary := by polytime [A, derandomizer]
  have hm' : ComputableInPolyTime A.coinLen encBits encUnary := by polytime [A, derandomizer]
  obtain ⟨W, C, d, Cs, Ds, hWlen, hWlang, hWtime⟩ := A.exists_exactLengthVerifier_of_unary
    V.toExactLengthVerifier (fun _ => rfl) (fun _ _ => rfl)
    (computableInPolyTime_isPadded 2) hp' (by polytime [A, derandomizer]) hS' hm'
    (A.computableInPolyTime_seedBits_of_tableSeedLength (fun _ => rfl)
      (A.computableInPolyTime_tableBits_of_clog (fun _ => rfl) V.witnessLen_polyTime) hS' hm')
  obtain ⟨B, hB⟩ := exists_certLength_le V q p S U
  obtain ⟨k0, hk0⟩ := exists_seedBits_le V q p S U
  obtain ⟨CV, kV, hTV⟩ := V.time_le
  set k := d * (B + 3) + kV + Ds * k0 + Ds * (B + 3) with hk
  rw [← hWlang]
  refine (NEVerifier.mk W ⟨B, hWlen ▸ hB⟩
    ⟨(C + CV + Cs) * 2 ^ k, k, fun w c hc => ?_⟩).language_mem_NE
  rw [hWlen] at hc
  have hmain : W.time (w, c) ≤ (C + CV + Cs) * 2 ^ (k * (w.length + 1)) := by
    cases hok : A.domain w
    · refine (A.time_le_of_not_domain hok hc (hWtime w c)).trans <|
        Nat.mul_le_mul (by omega) <| (Nat.pow_le_pow_left
          ((Nat.mul_le_mul_left 2 Nat.lt_two_pow_self).trans_eq (pow_succ' 2 _).symm) d).trans <|
          (pow_mul 2 _ _).symm.trans_le <| Nat.pow_le_pow_right (by norm_num) ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_right _
        ((Nat.le_mul_of_pos_right d (show 0 < B + 3 by omega)).trans (by omega))
    · have hX : (encWordCert (w, c)).length + 1 ≤ 2 ^ ((B + 3) * (w.length + 1)) :=
        (length_encWordCert_add_one_le_two_pow (e := (B + 1) * (w.length + 1))
          (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num)
            ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega)))))
          ((hc ▸ hB w).trans (Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_right _ (by omega))))).trans
          (Nat.pow_le_pow_right (by norm_num)
            ((Nat.add_le_add_left (Nat.le_mul_of_pos_right 2
              (show 0 < w.length + 1 by omega)) _).trans_eq (by ring)))
      refine A.time_le_of_domain (eV := kV * (w.length + 1)) hok (hWtime w c) hX (hk0 w hok) ?_
        ((mul_assoc ..).symm.trans_le (Nat.mul_le_mul_right _ (by omega)))
        (Nat.mul_le_mul_right _ (by omega))
        ((by ring : _ = (Ds * k0 + Ds * (B + 3)) * (w.length + 1)).trans_le
          (Nat.mul_le_mul_right _ (by omega)))
      have hy := A.length_take_table hok hc (Nat.le_pow_clog (by norm_num) _)
      exact (hTV _ _ hy).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_left _ ((length_undelimit_le w).trans (Nat.le_succ _)))))
  rwa [mul_assoc, ← pow_add, add_comm k, ← mul_add_one]

end Derandomizer

end Cslib.Complexity.EasyWitness
