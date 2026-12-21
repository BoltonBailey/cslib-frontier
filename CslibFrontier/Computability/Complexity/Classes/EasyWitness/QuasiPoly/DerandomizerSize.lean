/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.Derandomizer
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.QPMA
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.PolyTime -- shake: keep

/-!
# The quasi-polynomial derandomizing language

The derandomization step of the easy-witness lemma for `NQuasiP` [Murray and Williams,
2018][MurrayWilliams2018], Lemma 4.1, in the form of
[Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002]. Let `V` be a
verifier of a language in `NQuasiP` with witnesses of length `ℓ x`
(`Cslib.Complexity.EasyWitness.QuasiPolyVerifier`), and `M` a Merlin–Arthur protocol with advice
(`QPMA`). On the words `delimit x ++ (delimit a ++ z)` with `|x| + 2 ≤ |z|`, the language of the
derandomizer `Cslib.Complexity.EasyWitness.QuasiPoly.derandomizer` asks for

* a proof `π` of length `M.proofLen |z|`, and
* a truth table `T` of `2 ^ b` bits, `b = ⌈log₂ (ℓ x)⌉`, whose first `ℓ x` bits are a witness for
  `x` that `V` accepts,

such that a strict majority of the seeds `σ` of the Nisan–Wigderson generator of `T` (for tests of
at most `2 ^ g |z|` gates on `M.coinLen |z|` bits) give an accepted run of Arthur on
`(z, a, π, G_T σ)`. The seeds are enumerated on `Λ |z|` bits, and the generator ignores the bits
after its own seed length.

The language is in `NQuasiP`: the certificates have `2 ^ O((log |w|) ^ B')` bits, since the proof
has at most `2 ^ (log₂ |z| + 1) ^ k` bits and the table has `2 ^ ⌈log₂ (ℓ x)⌉` bits with
`|x| ≤ |w|`; the verifier runs `V` on the table and enumerates the `2 ^ Λ |z|` seeds of the
generator, with `Λ` polylogarithmic (`Cslib.Complexity.exists_computableInO_seedDecider`), and
`Cslib.Complexity.EasyWitness.QuasiPolyVerifier.language_mem_NQuasiP` applies.

## Main definitions

* `Cslib.Complexity.EasyWitness.QuasiPoly.derandomizer`: the derandomizer.
* `Cslib.Complexity.EasyWitness.QuasiPoly.Derandomizer.word`: the words of its language.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.Derandomizer.language_mem_NQuasiP`: the language of the
  derandomizer is in `NQuasiP`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time
  vs. probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

open Turing Turing.MultiTapeTM Cslib.Crypto.PRG.NisanWigderson Cslib.Complexity

public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

namespace Derandomizer

/-- The word `delimit x ++ (delimit a ++ z)` of an instance `z`, with advice `a` and an instance
`x` of the verifier. -/
@[expose] def word (x a z : List Bool) : List Bool := delimit x ++ (delimit a ++ z)

/-- The advice in a word. -/
@[expose] def adviceOf (w : List Bool) : List Bool := undelimit (dropDelimited w)

/-- The instance in a word. -/
@[expose] def instOf (w : List Bool) : List Bool := dropDelimited (dropDelimited w)

/-- The instance of the verifier in a word. -/
@[simp]
theorem undelimit_word (x a z : List Bool) : undelimit (word x a z) = x := by
  simp [word]

/-- The advice in a word. -/
@[simp]
theorem adviceOf_word (x a z : List Bool) : adviceOf (word x a z) = a := by
  simp [word, adviceOf]

/-- The instance in a word. -/
@[simp]
theorem instOf_word (x a z : List Bool) : instOf (word x a z) = z := by
  simp [word, instOf]

end Derandomizer

open Derandomizer

/-- **The quasi-polynomial derandomizer.** Its domain is the words
`w = delimit x ++ (delimit a ++ z)` with `|x| + 2 ≤ |z|`. There the tables have
`2 ^ ⌈log₂ (ℓ x)⌉` bits, `ℓ = V.witnessLen`, and their first `ℓ x` bits must be accepted by `V` as
a witness for `x`; Merlin sends a proof of `M.proofLen |z|` bits, and Arthur runs `M.arthur` on
`z`, the advice `a`, the proof and `M.coinLen |z|` coins. The generator fools tests of `2 ^ g |z|`
gates, and `Λ |z|` seed bits are enumerated. -/
@[expose] def derandomizer (M : QPMA) (V : QuasiPolyVerifier) (g Λ : ℕ → ℕ) :
    TableDerandomizer where
  domain w := decide ((undelimit w).length + 2 ≤ (instOf w).length)
  tableBits w := Nat.clog 2 (V.witnessLen (undelimit w))
  check w T := V.verify (undelimit w, T.take (V.witnessLen (undelimit w)))
  proofLen w := M.proofLen (instOf w).length
  test w π r := M.arthur ⟨instOf w, adviceOf w, π, r⟩
  testSize w := 2 ^ g (instOf w).length
  coinLen w := M.coinLen (instOf w).length
  seedBits w := Λ (instOf w).length

namespace Derandomizer

variable (M : QPMA) (V : QuasiPolyVerifier) (g Λ : ℕ → ℕ)

/-! ### Certificate length and running time -/

/-- On a word in the domain, `log₂ |w| + 1 ≥ 2`. -/
private theorem two_le_of_domain {w : List Bool} (h : (derandomizer M V g Λ).domain w = true) :
    2 ≤ Nat.log 2 w.length + 1 := by
  have h1 : (undelimit w).length + 2 ≤ (instOf w).length := of_decide_eq_true h
  have hz : (instOf w).length ≤ w.length :=
    (length_dropDelimited_le _).trans (length_dropDelimited_le _)
  have : 1 ≤ Nat.log 2 w.length := Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

/-- For `u ≥ 2`, `u ^ e + 2 ≤ u ^ (e + 3)`. -/
private theorem pow_add_two_le {u : ℕ} (hu : 2 ≤ u) (e : ℕ) : u ^ e + 2 ≤ u ^ (e + 3) := by
  have h1 : 1 ≤ u ^ e := Nat.one_le_pow e u (by omega)
  exact (show u ^ e + 2 ≤ 3 * u ^ e by omega).trans (Nat.mul_pow_le_pow_of_add_le hu (by omega))

/-- **The certificates are quasi-polynomially long.** -/
private theorem exists_certLength_le :
    ∃ B' : ℕ, 1 ≤ B' ∧ ∀ w : List Bool,
      (derandomizer M V g Λ).certLength w + 1 ≤ 2 ^ (Nat.log 2 w.length + 1) ^ B' := by
  obtain ⟨B, hB⟩ := V.witnessLen_lt
  set K := max M.k B
  refine ⟨K + 3, by omega, fun w => ?_⟩
  set u := Nat.log 2 w.length + 1
  have hlog {y : List Bool} (hy : y.length ≤ w.length) : Nat.log 2 y.length + 1 ≤ u :=
    Nat.add_le_add_right (Nat.log_mono_right hy) 1
  refine (derandomizer M V g Λ).certLength_add_one_le (e := u ^ K) (fun _ => ?_) (fun _ => ?_)
    (fun hok => pow_add_two_le (two_le_of_domain M V g Λ hok) K)
  · exact ((Nat.le_add_right _ _).trans (M.len_le _)).trans <|
      Nat.pow_le_pow_right (by norm_num) <|
        (Nat.pow_le_pow_left (hlog ((length_dropDelimited_le _).trans (length_dropDelimited_le _)))
          M.k).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · refine Nat.clog_le_of_le_pow ?_
    have := hB (undelimit w)
    have : 2 ^ (Nat.log 2 (undelimit w).length + 1) ^ B ≤ 2 ^ u ^ K :=
      Nat.pow_le_pow_right (by norm_num : 0 < 2)
        ((Nat.pow_le_pow_left (hlog (length_undelimit_le w)) B).trans
          (Nat.pow_le_pow_right (by omega) (le_max_right M.k B)))
    omega

/-- **The quasi-polynomial derandomizing language is in `NQuasiP`.** Here `g` and `Λ` are
computable in unary in polynomial time, `Λ` dominates `g` and the logarithm of the number of coins
(so the generator, padded by `2 ^ Λ`, sees the whole test size and number of coins), and `Λ` is
bounded by a polynomial in `log₂ n`. -/
theorem language_mem_NQuasiP (hg : ComputableInPolyTime g encUnary encUnary)
    (hΛ : ComputableInPolyTime Λ encUnary encUnary) (hΛS : ∀ n, g n ≤ Λ n)
    (hΛm : ∀ n, M.coinLen n ≤ 2 ^ Λ n) {cΛ eΛ : ℕ}
    (hΛle : ∀ n, Λ n ≤ cΛ * (Nat.log 2 n + 1) ^ eΛ) :
    (derandomizer M V g Λ).language ∈ NQuasiP encBits := by
  set A := derandomizer M V g Λ
  have hlen : ComputableInPolyTime (fun w : List Bool => (instOf w).length) encBits encUnary := by
    polytime [instOf]
  obtain ⟨W, C, d, Cs, Ds, hWlen, hWlang, hWtime⟩ := A.exists_exactLengthVerifier_of_binary
    V.toExactLengthVerifier (fun _ => rfl) (fun _ _ => rfl) (by polytime [A, derandomizer, instOf])
    (M.proofLen_polyTime.comp hlen)
    (M.arthur_polyTime.comp (encInp_mk_polyTime (by polytime [instOf]) (by polytime [adviceOf])
      (by polytime) (by polytime)))
    (ComputableInPolyTime.binary_two_pow.comp (hg.comp hlen)) (M.coinLen_polyTime.comp hlen)
    (fun _ => Nat.pow_le_pow_right (by norm_num) (hΛS _)) (fun _ => hΛm _) (hΛ.comp hlen)
  obtain ⟨B, hB1, hB⟩ := exists_certLength_le M V g Λ
  obtain ⟨CV, kV, hTV⟩ := V.time_le
  set K := B + 3 + d + kV + eΛ + Ds * cΛ + Ds + 1
  rw [← hWlang]
  refine (QuasiPolyVerifier.mk W ⟨B, hWlen ▸ hB⟩
    ⟨C * 4 ^ d + CV + Cs, K, fun w c hc => ?_⟩).language_mem_NQuasiP
  rw [hWlen] at hc
  set u := Nat.log 2 w.length + 1
  cases hok : A.domain w
  · have hT := A.time_le_of_not_domain hok hc (hWtime w c)
    rw [mul_pow, ← mul_assoc] at hT
    calc W.time (w, c) ≤ C * 2 ^ d * (2 ^ d * 2 ^ u ^ (d + 1)) :=
          hT.trans (Nat.mul_le_mul_left _ (pow_succ_le_mul_two_pow_log d _))
      _ = C * (2 ^ d * 2 ^ d) * 2 ^ u ^ (d + 1) := by ring
      _ = C * 4 ^ d * 2 ^ u ^ (d + 1) := congrArg (fun t => C * t * _) (mul_pow 2 2 d).symm
      _ ≤ (C * 4 ^ d + CV + Cs) * 2 ^ u ^ K :=
          Nat.mul_le_mul (by omega)
            (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega)))
  · have hu2 : 2 ≤ u := two_le_of_domain M V g Λ hok
    have hlog {y : List Bool} (hy : y.length ≤ w.length) : Nat.log 2 y.length + 1 ≤ u :=
      Nat.add_le_add_right (Nat.log_mono_right hy) 1
    have hX : (encWordCert (w, c)).length + 1 ≤ 2 ^ u ^ (B + 3) := by
      have hw : w.length + 1 ≤ 2 ^ u ^ B :=
        (show w.length + 1 ≤ 2 ^ u from Nat.lt_pow_succ_log_self (by norm_num) w.length).trans
          (Nat.pow_le_pow_right (by norm_num)
            (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ u) hB1))
      exact (length_encWordCert_add_one_le_two_pow hw (hc ▸ hB w)).trans
        (Nat.pow_le_pow_right (by norm_num) (pow_add_two_le hu2 B))
    have hS : A.seedBits w ≤ cΛ * u ^ eΛ :=
      (hΛle _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (hlog ((length_dropDelimited_le _).trans (length_dropDelimited_le _))) _))
    have hV : V.time (undelimit w, (A.table w c).take (V.witnessLen (undelimit w))) ≤
        CV * 2 ^ u ^ kV :=
      (hTV _ _ (A.length_take_table hok hc (Nat.le_pow_clog (by norm_num) _))).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
          (Nat.pow_le_pow_left (hlog (length_undelimit_le w)) _)))
    have hDs : Ds * (cΛ * u ^ eΛ) + Ds * u ^ (B + 3) ≤ u ^ K := by
      have h1 : Ds * (cΛ * u ^ eΛ) ≤ Ds * cΛ * u ^ max eΛ (B + 3) :=
        (mul_assoc Ds cΛ _).symm.trans_le
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left eΛ (B + 3))))
      have h2 := Nat.mul_le_mul_left Ds
        (Nat.pow_le_pow_right (by omega : 0 < u) (le_max_right eΛ (B + 3)))
      exact ((Nat.add_le_add h1 h2).trans_eq (Nat.add_mul (Ds * cΛ) Ds _).symm).trans
        (Nat.mul_pow_le_pow_of_add_le hu2 (by omega))
    exact (A.time_le_of_domain hok (hWtime w c) hX hS hV
      (Nat.mul_pow_le_pow_of_add_le hu2 (by omega))
      (Nat.pow_le_pow_right (by omega) (by omega)) hDs).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.le_mul_of_pos_right C (by positivity)) CV) Cs))

end Derandomizer

end Cslib.Complexity.EasyWitness.QuasiPoly
