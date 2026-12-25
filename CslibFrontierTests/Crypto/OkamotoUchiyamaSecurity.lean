/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.OkamotoUchiyama.Security
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Tests for Okamoto–Uchiyama Key Generation and Security

Concrete executable `decide` checks, bounded Bertrand witness satisfiability for `hsize`, and the
assumption non-vacuity witness `not_pSubgroupHard_const` for
`CslibFrontier.Crypto.Computational.OkamotoUchiyama.KeyGen` and
`CslibFrontier.Crypto.Computational.OkamotoUchiyama.Security`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OkamotoUchiyamaSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.OkamotoUchiyama
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Executable Decision Checks -/

example :
    isValidBase 3 5 2 = true ∧
    isValidBase 3 5 17 = false ∧
    isValidBase 3 5 19 = false ∧
    isValidBase 5 7 2 = true := by decide

example :
    validMessages 0 (publicKeyOf 45 2 17) 0 2 = true ∧
    validMessages 0 (publicKeyOf 45 2 17) 3 0 = false := by decide

example :
    decrypt (secretKeyOf 3 5 2)
      (encNat (powMod 45 2 2 * powMod 45 (powMod 45 2 45) 7 % 45)) = some (encNat 2) := by
  decide

example :
    decrypt (secretKeyOf 5 7 2)
      (mulCiphertexts (publicKeyOf 175 2 (powMod 175 2 175))
        (encNat (powMod 175 2 2 * powMod 175 (powMod 175 2 175) 3 % 175))
        (encNat (powMod 175 2 1 * powMod 175 (powMod 175 2 175) 5 % 175))) = some (encNat 3) := by
  decide

example :
    extractPrimeP 3 15 = 3 ∧
    extractPrimeP 15 3 = 3 ∧
    extractPrimeP 5 35 = 5 := by decide

example :
    psEulerTest 45 17 3 15 = true ∧
    psEulerTest 45 17 3 14 = false ∧
    psEulerTest 45 19 3 15 = true ∧
    psEulerTest 45 2 3 15 = false := by decide

/-! ### Regression Checks: Ciphertext, Secret-Key Framing, and Randomness Validation -/

/-- Replace the terminating `false` of `delimit w` with `true` (malformed delimiter framing). -/
private def delimitMalleated : List Bool → List Bool
  | [] => [true]
  | b :: w => true :: b :: delimitMalleated w

private theorem delimitMalleated_ne_delimit_append :
    ∀ (w rest : List Bool), delimitMalleated w ≠ delimit w ++ rest
  | [], rest => by
    intro h
    simp [delimitMalleated, delimit] at h
  | b :: w, rest => fun h => by
    simp only [delimitMalleated, delimit_cons, List.cons_append, List.cons.injEq, true_and] at h
    exact delimitMalleated_ne_delimit_append w rest h

/-- Concrete `decide +kernel` positive and negative checks for validated decryption: honest
ciphertexts decrypt to `some`, while non-unit (`0`, `p`, `k * p`, `q`, `N`, and in-range mod-`p^2`
shift `2 + 3 * 5 ^ 2 = 77 < 175` with `7 ∣ 77`), out-of-range (`N`, `c + N`, and mod-`p^2` shift
`2 + 7 * 5 ^ 2 = 177 ≥ 175`), trailing-`false` ciphertexts, malformed secret-key framings (`[]`,
`[true]`, `[false]`, `[false, false]`, `delimitMalleated`, trailing `false`), and invalid key
parameters (`g = 0`, `8^2 ≡ 1 mod 9`, `p = q`, `p ≤ 2`, non-unit `g = 14`) are rejected with
`none`. -/
theorem decrypt_validation_concrete :
    decryptOpt 0 (secretKeyOf 3 5 2) (encNat 2) = some (encNat 1) ∧
    decryptOpt 0 (secretKeyOf 3 5 2) (encNat 0) = none ∧
    decryptOpt 0 (secretKeyOf 3 5 2) (encNat 3) = none ∧
    decryptOpt 0 (secretKeyOf 3 5 2) (encNat 6) = none ∧
    decryptOpt 0 (secretKeyOf 3 5 2) (encNat 5) = none ∧
    decryptOpt 0 (secretKeyOf 3 5 2) (encNat 45) = none ∧
    decryptOpt 0 (secretKeyOf 3 5 2) (encNat (2 + 45)) = none ∧
    decryptOpt 0 (secretKeyOf 5 7 2) (encNat (2 + 3 * 5 ^ 2)) = none ∧
    decryptOpt 0 (secretKeyOf 5 7 2) (encNat (2 + 7 * 5 ^ 2)) = none ∧
    decrypt (secretKeyOf 3 5 2) (encNat 2 ++ [false]) = none ∧
    decryptOpt 0 (secretKeyOf 3 5 2) (encNat 2 ++ [false]) = none ∧
    decrypt [] (encNat 2) = none ∧
    decrypt [true] (encNat 2) = none ∧
    decrypt [false] (encNat 2) = none ∧
    decrypt [false, false] (encNat 2) = none ∧
    decrypt (delimitMalleated (encNat 3)) (encNat 2) = none ∧
    decrypt (secretKeyOf 3 5 2 ++ [false]) (encNat 2) = none ∧
    decrypt (secretKeyOf 3 5 0) (encNat 2) = none ∧
    decrypt (secretKeyOf 3 5 8) (encNat 2) = none ∧
    decrypt (secretKeyOf 3 3 2) (encNat 2) = none ∧
    decrypt (secretKeyOf 2 5 3) (encNat 2) = none ∧
    decrypt (secretKeyOf 5 7 14) (encNat 2) = none := by
  decide +kernel

/-- Universal rejection of non-unit and out-of-range ciphertexts across every valid `d : Desc`:
`0`, `d.p`, `k * d.p`, `d.q`, `d.modulus`, `c + k * d.modulus` (`1 ≤ k`), and
`c + k * d.p ^ 2` (`d.q ≤ k`) all return `none` under `decryptOpt`. -/
theorem decryptOpt_rejects_nonunit_and_out_of_range (d : Desc) (n c k : ℕ) :
    let sk := secretKeyOf d.p d.q d.gVal
    decryptOpt n sk (encNat 0) = none ∧
    decryptOpt n sk (encNat d.p) = none ∧
    decryptOpt n sk (encNat (k * d.p)) = none ∧
    decryptOpt n sk (encNat d.q) = none ∧
    decryptOpt n sk (encNat d.modulus) = none ∧
    (1 ≤ k → decryptOpt n sk (encNat (c + k * d.modulus)) = none) ∧
    (d.q ≤ k → decryptOpt n sk (encNat (c + k * d.p ^ 2)) = none) := by
  intro sk
  have hp2 : 2 < d.p := d.bp.prop.two_lt_fst
  have hq2 : 2 < d.q := d.bp.prop.two_lt_snd
  have hNpos : 0 < d.modulus := mul_pos (pow_pos (by omega) 2) (by omega)
  have hsk (x : ℕ) : decryptOpt n sk (encNat x) = (decryptNat d.p d.q d.gVal x).map encNat := by
    simp only [decryptOpt, decrypt, sk, secretKeyOf, undelimit_encProd, dropDelimited_encProd,
      ofBits_encNat, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  have hnot_gcd_p (m : ℕ) : Nat.gcd (m * d.p) d.modulus ≠ 1 := by
    intro h1
    have hpN : d.p ∣ d.modulus := by
      refine ⟨d.p * d.q, ?_⟩
      simp only [Desc.modulus, modulus, sq]
      ring
    exact d.bp.prop.prime_fst.not_dvd_one (h1 ▸ Nat.dvd_gcd (dvd_mul_left d.p m) hpN)
  refine ⟨?_, ?_, ?_, ?_, ?_, fun hk => ?_, fun hk => ?_⟩
  · rw [hsk, decryptNat]
    simp
  · rw [hsk, decryptNat]
    have h1 : Nat.gcd d.p d.modulus ≠ 1 := by simpa only [one_mul] using hnot_gcd_p 1
    simp [h1]
  · rw [hsk, decryptNat]
    simp [hnot_gcd_p k]
  · rw [hsk, decryptNat]
    simp [show d.q ≠ 1 by omega]
  · rw [hsk, decryptNat]
    simp [Desc.modulus]
  · rw [hsk, decryptNat]
    have hge : ¬ (c + k * d.modulus < d.modulus) := by nlinarith
    simp [Desc.modulus, hge]
  · rw [hsk, decryptNat]
    have hge : ¬ (c + k * d.p ^ 2 < d.modulus) := by
      have hmul : d.modulus ≤ k * d.p ^ 2 := by
        simpa only [Desc.modulus, modulus, mul_comm (d.p ^ 2) d.q] using
          Nat.mul_le_mul_right (d.p ^ 2) hk
      omega
    simp [hge]

/-- Universal trailing-`false` ciphertext rejection: `ct ++ [false]` is rejected with `none` by
both `decrypt` and `decryptOpt` for every `sk` and `ct`. -/
theorem decrypt_rejects_trailing_false (n : ℕ) (sk ct : List Bool) :
    decrypt sk (ct ++ [false]) = none ∧ decryptOpt n sk (ct ++ [false]) = none := by
  have hne : (encNat (ofBits (ct ++ [false])) == ct ++ [false]) = false :=
    beq_false_of_ne fun h => by
      have hof : ofBits (ct ++ [false]) = ofBits ct := by
        simp only [ofBits, List.foldr_append]
        rfl
      have hlen := length_encNat_ofBits_le ct
      rw [← hof, h, List.length_append, List.length_singleton] at hlen
      omega
  have hdec : decrypt sk (ct ++ [false]) = none := by
    simp only [decrypt, hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨hdec, hdec⟩

/-- Universal malformed secret-key framing rejection: `[]`, `[true]`, `[false]`,
`delimitMalleated (encNat p)`, and 2-tuple `encProd encNat encNat (p, 0)` are all rejected with
`none` by `decrypt` and `decryptOpt` for every `n`, `p`, and `ct`. -/
theorem decrypt_rejects_malformed_sk (n p : ℕ) (ct : List Bool) :
    decrypt [] ct = none ∧
    decrypt [true] ct = none ∧
    decrypt [false] ct = none ∧
    decrypt (delimitMalleated (encNat p)) ct = none ∧
    decryptOpt n (delimitMalleated (encNat p)) ct = none ∧
    decrypt (encProd encNat encNat (p, 0)) ct = none := by
  have hmal :
      (encProd encNat (encProd encNat encNat)
          (ofBits (undelimit (delimitMalleated (encNat p))),
            ofBits (undelimit (dropDelimited (delimitMalleated (encNat p)))),
            ofBits (dropDelimited (dropDelimited (delimitMalleated (encNat p))))) ==
        delimitMalleated (encNat p)) = false := by
    refine beq_false_of_ne fun h => ?_
    have hund : undelimit (delimitMalleated (encNat p)) = encNat p := by
      clear h
      induction encNat p with
      | nil => rfl
      | cons b w ih => simp only [delimitMalleated, undelimit_true_cons_cons, ih]
    rw [hund, ofBits_encNat] at h
    exact delimitMalleated_ne_delimit_append (encNat p) _ h.symm
  have h2tup :
      (encProd encNat (encProd encNat encNat)
          (ofBits (undelimit (encProd encNat encNat (p, 0))),
            ofBits (undelimit (dropDelimited (encProd encNat encNat (p, 0)))),
            ofBits (dropDelimited (dropDelimited (encProd encNat encNat (p, 0))))) ==
        encProd encNat encNat (p, 0)) = false := by
    refine beq_false_of_ne fun h => ?_
    rw [undelimit_encProd, dropDelimited_encProd, ofBits_encNat] at h
    have h0 : encNat 0 = [] := rfl
    have hu0 : ofBits (undelimit []) = 0 := rfl
    have hd0 : ofBits (dropDelimited []) = 0 := rfl
    simp only [h0, hu0, hd0, encProd_apply, List.append_nil] at h
    have hlen := congrArg List.length h
    have hdel : (delimit ([] : List Bool)).length = 1 := rfl
    simp only [List.length_append, hdel] at hlen
    omega
  have hnil : decrypt [] ct = none := by
    change (if ((encProd encNat (encProd encNat encNat) (0, 0, 0) == []) &&
        (encNat (ofBits ct) == ct)) then _ else none) = none
    have hf : (encProd encNat (encProd encNat encNat) (0, 0, 0) == []) = false := by decide
    simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have htrue : decrypt [true] ct = none := by
    change (if ((encProd encNat (encProd encNat encNat) (0, 0, 0) == [true]) &&
        (encNat (ofBits ct) == ct)) then _ else none) = none
    have hf : (encProd encNat (encProd encNat encNat) (0, 0, 0) == [true]) = false := by decide
    simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hfalse : decrypt [false] ct = none := by
    change (if ((encProd encNat (encProd encNat encNat) (0, 0, 0) == [false]) &&
        (encNat (ofBits ct) == ct)) then _ else none) = none
    have hf : (encProd encNat (encProd encNat encNat) (0, 0, 0) == [false]) = false := by decide
    simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hnil, htrue, hfalse, ?_, ?_, ?_⟩
  · simp only [decrypt, hmal, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [decryptOpt, decrypt, hmal, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [decrypt, h2tup, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Universal nonzero randomness support in `encrypt`: every ciphertext in the support of
`encrypt n pk m` arises from strictly positive randomness `1 ≤ r < d.modulus`, and `r = 0` never
lies in the shifted randomness sampler's support. -/
theorem encrypt_support_nonzero_randomness (d : Desc) (n m : ℕ) :
    let pk := publicKeyOf d.modulus d.gVal d.publicH
    (∀ ct ∈ (ProbComp.eval (encrypt n pk m)).support,
      ∃ r : ℕ, 1 ≤ r ∧ r < d.modulus ∧
        ct = encNat (powMod d.modulus d.gVal m * powMod d.modulus d.publicH r % d.modulus)) ∧
    0 ∉ (ProbComp.eval
      ((· + 1) <$> ProbComp.sampleModNat (n + (encNat d.modulus).length)
        (d.modulus - 1))).support := by
  intro pk
  have hN1 : 1 < d.modulus := by
    have hp := d.bp.prop.two_lt_fst
    have hq := d.bp.prop.two_lt_snd
    unfold Desc.modulus modulus
    nlinarith
  refine ⟨fun ct hct => ?_, fun h0 => ?_⟩
  · dsimp only [pk, publicKeyOf] at hct
    obtain ⟨r, hr1, hrN, rfl⟩ := exists_of_mem_support_encrypt hct
    exact ⟨r, hr1, hrN hN1, rfl⟩
  · simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at h0
    obtain ⟨rRaw, _, hr0⟩ := h0
    omega

/-! ### Bounded Bertrand Prime Witness Satisfying `hsize` Unconditionally -/

/-- Unconditional Bertrand witness giving distinct odd primes `2 < p < q` with `2 ^ n < p`,
hence `n ≤ d.p.size`. -/
theorem exists_bounded_ouModulusDesc (n : ℕ) :
    ∃ d : ModulusDesc, n ≤ d.p.size := by
  let k := max 2 (2 ^ n)
  have hk_ne : k ≠ 0 := by omega
  obtain ⟨p, hp, hkp, _⟩ := Nat.exists_prime_lt_and_le_two_mul k hk_ne
  obtain ⟨q, hq, hpq, _⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hp2n : 2 ^ n < p := lt_of_le_of_lt (le_max_right 2 (2 ^ n)) hkp
  have hp_gt2 : 2 < p := lt_of_le_of_lt (le_max_left 2 (2 ^ n)) hkp
  have hq_gt2 : 2 < q := lt_trans hp_gt2 hpq
  exact ⟨⟨p, q, hp, hq, hpq.ne, hp_gt2, hq_gt2⟩, (Nat.lt_size.mpr hp2n.le).le⟩

/-- Noncomputable Bertrand modulus sampler witnessing joint satisfiability of `hsize`. -/
noncomputable def bertrandGen (n : ℕ) : ProbComp ModulusDesc :=
  pure (exists_bounded_ouModulusDesc n).choose

theorem size_bertrandGen (n : ℕ) :
    ∀ d ∈ (ProbComp.eval (bertrandGen n)).support, n ≤ d.p.size := by
  intro d hd
  simp only [bertrandGen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
  subst hd
  exact (exists_bounded_ouModulusDesc n).choose_spec

/-- At `bertrandGen`, `PSubgroupHard` is the sole premise of `PSubgroupHard.indcpaOn`. -/
theorem bertrand_indcpaOn (hPS : PSubgroupHard fun n => ProbComp.eval (bertrandGen n)) :
    Encryption.INDCPAOn validMessages encNat (keyGenFromModulus bertrandGen) encrypt :=
  hPS.indcpaOn size_bertrandGen

/-! ### Non-Vacuity: `PSubgroupHard` Fails on Constant Modulus Distributions -/

/-- `PSubgroupHard` fails on any constant modulus distribution `fun _ => PMF.pure d` because
`PSubgroupHard.modulusFactoringHard` would make factoring `modulus d.p d.q` hard. -/
theorem not_pSubgroupHard_const (d : ModulusDesc) : ¬ PSubgroupHard (fun _ => PMF.pure d) := by
  intro h
  have hfac := h.modulusFactoringHard
  have hneg := hfac (fun _ _ => pure (d.p, d.p * d.q))
    (ComputableInPolyTime.const (d.p, d.p * d.q)).isPPTOn
  have hp1 : 1 < d.p := d.prime_p.one_lt
  have hq1 : 1 < d.q := d.prime_q.one_lt
  have hpq1 : 1 < d.p * d.q := by nlinarith
  have hmul : d.p * (d.p * d.q) = modulus d.p d.q := by
    unfold modulus
    ring
  have heval (n : ℕ) :
      modulusFactoringGame (fun k => (PMF.pure d).map fun d' => modulus d'.p d'.q)
        (fun _ _ => pure (d.p, d.p * d.q)) n = PMF.pure true := by
    simp [modulusFactoringGame, hp1, hpq1, hmul]
  simp only [heval] at hneg
  exact not_negligible_const (by simp [Game.succProbability]) hneg

end CslibFrontierTests.Crypto.OkamotoUchiyamaSecurity
