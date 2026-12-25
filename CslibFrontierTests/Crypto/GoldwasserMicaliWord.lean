/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.CocksIBE.Security
import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Crypto.Computational.Encryption.PublicKeyCPA
import CslibFrontier.Crypto.Computational.GoldwasserMicali.Concrete
import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.PolyTime
import Mathlib.NumberTheory.Bertrand
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bool
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Goldwasser–Micali Encryption Tests (Algebraic, Textbook, and Word-Level)

Consolidated tests for Goldwasser–Micali encryption, including `encKeyDesc` and
`encModulusDesc` layout checks, textbook quadratic-residue behavior, word-level security, and
shared Blum-generator satisfiability checks (including single-identity Cocks PKE).
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.GoldwasserMicali

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.GoldwasserMicali
open Turing.MultiTapeTM
open scoped NNReal

/- ### Arithmetic evaluation at `N = 15 = 3 * 5` (`z = 2 ∈ QNR_{15}^{+1}`) -/

def d15 : ModulusDesc := ⟨3, 5, by norm_num, by norm_num, by decide, by decide, by decide⟩

example :
    let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    (ZMod.unitOfCoprime 2 (by decide) : (ZMod 15)ˣ) ∈ positiveNonresidues 3 5 := by decide

example : ciphertext 15 2 false 7 = 4 := by decide
example : ciphertext 15 2 true 7 = 8 := by decide
example : decryptNat 3 5 4 = false := by decide
example : decryptNat 3 5 8 = true := by decide

example : ∀ b₁ b₂ : Bool,
    decryptNat 3 5
      (mulCiphertextsNat 15 (ciphertext 15 2 b₁ 7) (ciphertext 15 2 b₂ 11)) = (b₁ ^^ b₂) := by
  decide

/- ### Blum modulus `N = 21 = 3 * 7` (`z = 20 = -1 mod 21`) and supported `ProbComp` clients -/

def d21 : ModulusDesc := ⟨3, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩

theorem isBlumModulus_3_7 : IsBlumModulus 3 7 :=
  ⟨⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, by decide⟩

def k21 : KeyDesc := KeyDesc.ofBlum d21 isBlumModulus_3_7

example : k21.modulus = 21 ∧ k21.z = 20 := ⟨rfl, rfl⟩

/-- The `KeyDesc` record keeps the former left-grouped triple encoding `((p, q), z)`. -/
example (k : KeyDesc) :
    encKeyDesc k = encProd (encProd encNat encNat) encNat ((k.p, k.q), k.z) := rfl
example : ciphertext 21 20 false 5 = 4 ∧ ciphertext 21 20 true 5 = 17 := by decide
example : decryptNat 3 7 4 = false ∧ decryptNat 3 7 17 = true := by decide

noncomputable def constKeyGen : ℕ → ProbComp KeyDesc := fun _ => pure k21

theorem isPPTOn_constKeyGen : IsPPTOn encUnary encKeyDesc constKeyGen :=
  (ComputableInPolyTime.const k21).isPPTOn

example : IsPPTOn encUnary (encProd encBits encBits) (keyGen constKeyGen) :=
  isPPTOn_keyGen isPPTOn_constKeyGen

theorem mem_support_keyGen_k21 (n : ℕ) :
    (encProd encNat encNat (21, 20), encProd encNat encNat (3, 7)) ∈
      (ProbComp.eval (keyGen constKeyGen n)).support := by
  simp only [keyGen, constKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.support_pure, Set.mem_singleton_iff]
  rfl

example (n : ℕ) (m : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encProd encNat encNat (21, 20)) m)).support) :
    decrypt (encProd encNat encNat (3, 7)) ct = m :=
  decrypt_encrypt (gen := constKeyGen) (mem_support_keyGen_k21 n) m hct

example (n : ℕ) {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt n (encProd encNat encNat (21, 20)) true)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt n (encProd encNat encNat (21, 20)) true)).support) :
    decrypt (encProd encNat encNat (3, 7))
      (mulCiphertexts (encProd encNat encNat (21, 20)) ct₁ ct₂) = false :=
  decrypt_mulCiphertexts (gen := constKeyGen) (mem_support_keyGen_k21 n) hct₁ hct₂

example (n : ℕ) {cts : List (List Bool)}
    (hcts : cts ∈ (ProbComp.eval
      (encryptBits n (encProd encNat encNat (21, 20)) [true, false, true, true])).support) :
    decryptBits (encProd encNat encNat (3, 7)) cts = [true, false, true, true] :=
  decryptBits_encryptBits (gen := constKeyGen) (mem_support_keyGen_k21 n)
    [true, false, true, true] hcts

/-- Componentwise homomorphic XOR (`xorCiphertexts`, `decryptBits_xorCiphertexts`) across all four
bit pairs and under unequal-length `List.zipWith` truncation on `k21`. -/
example (n : ℕ) {cts₁ cts₂ cts₃ : List (List Bool)}
    (hcts₁ : cts₁ ∈ (ProbComp.eval
      (encryptBits n (encProd encNat encNat (21, 20)) [true, false, true, false])).support)
    (hcts₂ : cts₂ ∈ (ProbComp.eval
      (encryptBits n (encProd encNat encNat (21, 20)) [true, true, false, false])).support)
    (hcts₃ : cts₃ ∈ (ProbComp.eval
      (encryptBits n (encProd encNat encNat (21, 20)) [true, true])).support) :
    decryptBits (encProd encNat encNat (3, 7))
      (xorCiphertexts (encProd encNat encNat (21, 20)) cts₁ cts₂) = [false, true, true, false] ∧
    decryptBits (encProd encNat encNat (3, 7))
      (xorCiphertexts (encProd encNat encNat (21, 20)) cts₁ cts₃) = [false, true] :=
  ⟨decryptBits_xorCiphertexts (gen := constKeyGen) (mem_support_keyGen_k21 n) hcts₁ hcts₂,
   decryptBits_xorCiphertexts (gen := constKeyGen) (mem_support_keyGen_k21 n) hcts₁ hcts₃⟩

/-- Exercise 15.11 exact distributional XOR homomorphism and re-randomization on `k21`. -/
example (b₁ b₂ : Bool) :
    (do
      let ct₁ ← idealEncrypt k21.modulus k21.zUnit b₁
      let ct₂ ← idealEncrypt k21.modulus k21.zUnit b₂
      pure (mulCiphertexts (encProd encNat encNat (21, 20)) ct₁ ct₂)) =
      idealEncrypt k21.modulus k21.zUnit (b₁ ^^ b₂) := by
  have hpk : (21, 20) = (k21.modulus, k21.zUnit.val.val) := Prod.ext rfl k21.val_zUnit.symm
  rw [hpk]
  exact idealEncrypt_mulCiphertexts_eq k21.modulus k21.zUnit b₁ b₂

example (m : Bool) :
    (do
      let ct ← idealEncrypt k21.modulus k21.zUnit false
      pure (mulCiphertexts (encProd encNat encNat (21, 20))
        (encNat ((if m then k21.zUnit else 1) * (1 : (ZMod k21.modulus)ˣ) ^ 2).val.val) ct)) =
      idealEncrypt k21.modulus k21.zUnit m := by
  have hpk : (21, 20) = (k21.modulus, k21.zUnit.val.val) := Prod.ext rfl k21.val_zUnit.symm
  rw [hpk]
  exact rerandomize_idealEncrypt_eq k21.modulus k21.zUnit 1 m

/- ### Blum-modulus key generation on the constant modulus `21` -/

/-- `ModulusDesc` is encoded as the binary pair `(p, q)`. -/
example (d : ModulusDesc) : encModulusDesc d = encProd encNat encNat (d.p, d.q) := rfl

/-- The Blum public key at `N = 21` is the `k21` public key `⟨21, 20⟩`. -/
example : blumPublicKey 21 = encProd encNat encNat (k21.modulus, k21.z) := rfl

noncomputable def constBlumGen : ℕ → ProbComp ModulusDesc := fun _ => pure d21

theorem isBlum_constBlumGen (n : ℕ) :
    ∀ d ∈ (ProbComp.eval (constBlumGen n)).support, IsBlumModulus d.p d.q := by
  intro d hd
  simp only [constBlumGen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
  exact hd ▸ isBlumModulus_3_7

example : IsPPTOn encUnary (encProd encBits encBits) (blumKeyGen constBlumGen) :=
  isPPTOn_blumKeyGen (ComputableInPolyTime.const d21).isPPTOn

example (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (blumKeyGen constBlumGen n)).support) (m : Bool)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support) :
    decrypt keys.2 ct = m :=
  decrypt_encrypt_blumKeyGen (isBlum_constBlumGen n) hkeys m hct

/- ### Non-vacuity and bad-`z` insecurity witnesses at `N = 21` -/

def badZ2 : (ZMod (d21.p * d21.q))ˣ := ZMod.unitOfCoprime 2 (by decide)

theorem badZ2_mem_jacobiNegSet : badZ2 ∈ jacobiNegSet d21.p d21.q := by
  simp only [jacobiNegSet, Finset.mem_filter, Finset.mem_univ, true_and]
  decide

example : ∀ m : Bool, decryptNat 3 7 (ciphertext 21 2 m 5) = m := by decide

theorem advantage_badZ2_eq_one (n : ℕ) :
    Game.advantage
      (Encryption.publicKeyGame (PMF.pure (encProd encNat encNat (21, 2)))
        encrypt jacobiAttackAdversary false n)
      (Encryption.publicKeyGame (PMF.pure (encProd encNat encNat (21, 2)))
        encrypt jacobiAttackAdversary true n) = 1 :=
  advantage_jacobiAttackAdversary_eq_one d21 badZ2 badZ2_mem_jacobiNegSet n

example : ¬ Negligible fun n =>
    Game.advantage
      (Encryption.publicKeyGame (PMF.pure (encProd encNat encNat (21, 2)))
        encrypt jacobiAttackAdversary false n)
      (Encryption.publicKeyGame (PMF.pure (encProd encNat encNat (21, 2)))
        encrypt jacobiAttackAdversary true n) := by
  simpa only [advantage_badZ2_eq_one] using not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0)

example : decryptNat 3 7 (ciphertext 21 4 true 5) = false := by decide

example :
    let y4 : (ZMod 21)ˣ := ZMod.unitOfCoprime 4 (by decide)
    idealEncrypt 21 y4 true = idealEncrypt 21 y4 false :=
  idealEncrypt_of_isSquare 21 ⟨ZMod.unitOfCoprime 2 (by decide), by decide⟩ true

/- ### IND-CPA reduction and security theorem clients -/

noncomputable def constBitAdversary : Encryption.Adversary where
  choose _ _ := pure { msg₀ := false, msg₁ := true, state := [] }
  guess _ _ _ := pure true

theorem constBitAdversary_isPPT : constBitAdversary.IsPPT where
  choose := (ComputableInPolyTime.const
    ({ msg₀ := false, msg₁ := true, state := [] } : Encryption.ChoiceOut Bool)).isPPTOn
  guess := (ComputableInPolyTime.const true).isPPTOn

example : IsPPTOn encQRInput encBool
    (fun input => qrDistinguisher constBitAdversary input.1 input.2) :=
  isPPTOn_qrDistinguisher constBitAdversary_isPPT

example : IsPPTOn encQRInput encBool
    (fun input => blumQRDistinguisher constBitAdversary input.1 input.2) :=
  isPPTOn_blumQRDistinguisher constBitAdversary_isPPT

/-- The headline theorem: quadratic residuosity relative to a Blum-modulus generator with `n`-bit
primes is the only assumption. -/
example {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Negligible fun n =>
      Encryption.advantage (Encryption.game (blumKeyGen gen) encrypt constBitAdversary) n :=
  indcpa_blumGoldwasserMicali hblum hsize hQR constBitAdversary constBitAdversary_isPPT

noncomputable def constWordAdversary : Encryption.WordAdversary where
  choose _ _ := pure { msg₀ := [false, false], msg₁ := [true, false], state := [] }
  guess _ _ _ := pure true

theorem constWordAdversary_isPPT : constWordAdversary.IsPPT where
  choose := (ComputableInPolyTime.const
    ({ msg₀ := [false, false], msg₁ := [true, false], state := [] } :
      Encryption.ChoiceOut (List Bool))).isPPTOn
  guess := (ComputableInPolyTime.const true).isPPTOn

example : IsPPTOn encQRInput encBool
    (fun input => qrWordDistinguisher id constWordAdversary input.1 input.2) :=
  isPPTOn_qrWordDistinguisher .id' constWordAdversary_isPPT

/- ### The headline's premises `hblum` and `hsize` hold together

`constBlumGen` satisfies `hblum` but violates `hsize` for every `n ≥ 3`, since `Nat.size 3 = 2`.
The sampler `blumWitnessGen` below satisfies both premises at every `n`, by Dirichlet's theorem on
primes `≡ 3 (mod 4)`. So the headline's conditions on the modulus law are jointly satisfiable, and
at `blumWitnessGen` quadratic residuosity is its only remaining premise. The sampler is a
noncomputable choice: it witnesses satisfiability, not an efficient modulus generator, and nothing
here discharges the cryptographic assumption `hQR`. -/

/-- Dirichlet: there are Blum primes above every bound. -/
theorem exists_isBlumPrime_gt (m : ℕ) : ∃ p > m, IsBlumPrime p := by
  obtain ⟨p, hpm, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq m (q := 4) (a := 3) (by norm_num) (by decide)
  refine ⟨p, hpm, hp, ?_⟩
  rw [Int.ModEq] at hmod
  omega

/-- Every security parameter admits a Blum modulus with `n`-bit primes. -/
theorem exists_blumModulusDesc (n : ℕ) :
    ∃ d : ModulusDesc, IsBlumModulus d.p d.q ∧ n ≤ d.p.size ∧ n ≤ d.q.size := by
  obtain ⟨p, hpn, hp⟩ := exists_isBlumPrime_gt (2 ^ n)
  obtain ⟨q, hqp, hq⟩ := exists_isBlumPrime_gt p
  have hp3 := hp.2
  have hq3 := hq.2
  refine ⟨⟨p, q, hp.1, hq.1, by omega, by omega, by omega⟩, ⟨hp, hq, hqp.ne⟩, ?_, ?_⟩
  · exact (Nat.lt_size.mpr hpn.le).le
  · exact (Nat.lt_size.mpr (show 2 ^ n ≤ q by omega)).le

/-- A modulus sampler satisfying both premises `hblum` and `hsize` of the headline. -/
noncomputable def blumWitnessGen (n : ℕ) : ProbComp ModulusDesc :=
  pure (exists_blumModulusDesc n).choose

theorem isBlum_blumWitnessGen (n : ℕ) :
    ∀ d ∈ (ProbComp.eval (blumWitnessGen n)).support, IsBlumModulus d.p d.q := by
  intro d hd
  simp only [blumWitnessGen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
  subst hd
  exact (exists_blumModulusDesc n).choose_spec.1

theorem size_blumWitnessGen (n : ℕ) :
    ∀ d ∈ (ProbComp.eval (blumWitnessGen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size := by
  intro d hd
  simp only [blumWitnessGen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
  subst hd
  exact (exists_blumModulusDesc n).choose_spec.2

/-- At `blumWitnessGen`, quadratic residuosity is the headline's only premise. -/
example (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (blumWitnessGen n)) :
    Encryption.INDCPA (blumKeyGen blumWitnessGen) encrypt :=
  indcpa_blumGoldwasserMicali isBlum_blumWitnessGen size_blumWitnessGen hQR

/-- At `blumWitnessGen`, quadratic residuosity is also the only remaining premise for
single-identity public-key Cocks IND-CPA security (`CocksIBE.indcpa_cocksPKE`). -/
example (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (blumWitnessGen n)) :
    Encryption.INDCPA (CocksIBE.keyGen blumWitnessGen) CocksIBE.encrypt :=
  CocksIBE.indcpa_cocksPKE isBlum_blumWitnessGen size_blumWitnessGen hQR

end CslibFrontierTests.Crypto.GoldwasserMicali

end

section

namespace CslibFrontierTests.Crypto.GoldwasserMicaliTextbook

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Encryption Cslib.Crypto.GoldwasserMicali
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/- ### Non-Blum boundary witness `(p, q) = (5, 13)` (`N = 65`, `5 ≡ 13 ≡ 1 (mod 4)`) -/

private def d65 : ModulusDesc := ⟨5, 13, by norm_num, by norm_num, by decide, by decide, by decide⟩

private noncomputable def constNonBlumGen : ℕ → ProbComp ModulusDesc := fun _ => pure d65

private theorem crtCombine_5_13_eq_28 :
    crtCombine 5 13 (3 % 5) 2 (BinaryGcd.modInv 5 13) = 28 :=
  crtCombine_eq (by decide) (by decide) (by decide) _ <| by
    have h := BinaryGcd.mul_modInv_modEq_one (m := 13) (a := 5) (by decide) (by decide)
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one, mul_comm] at h
    exact h

/-- `(5, 13)` is a valid `ModulusDesc` that is **not** a Blum modulus (`5 % 4 = 1`, `13 % 4 = 1`),
and `isNonresidueModPrime` enforces `0 < a < p` and Euler's criterion (rejecting `0`, `1`, the
square `-1 ≡ 4 (mod 5)`, `p = 5`, and out-of-range `7 ≡ 2 (mod 5)` while accepting `2` and `3`). -/
theorem nonBlum_boundary_checks_65 :
    ¬ IsBlumModulus d65.p d65.q ∧
    isNonresidueModPrime 5 0 = false ∧
    isNonresidueModPrime 5 1 = false ∧
    isNonresidueModPrime 5 2 = true ∧
    isNonresidueModPrime 5 3 = true ∧
    isNonresidueModPrime 5 4 = false ∧
    isNonresidueModPrime 5 5 = false ∧
    isNonresidueModPrime 5 7 = false ∧
    isNonresidueModPrime 13 2 = true ∧
    isNonresidueModPrime 13 12 = false ∧
    crtCombine 5 13 (3 % 5) 2 (BinaryGcd.modInv 5 13) = 28 ∧
    28 % 5 = 3 ∧
    28 % 13 = 2 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, crtCombine_5_13_eq_28, by decide, by decide⟩
  change ¬ IsBlumModulus 5 13
  rintro ⟨⟨_, h5⟩, _⟩
  omega

/-- Separation against `blumKeyGen` at `N = 65 = 5 * 13`: because `64 = 8 ^ 2` is a quadratic
residue modulo `65`, **every** ciphertext produced by `encrypt n (blumPublicKey 65) true` decrypts
under `sk = ⟨5, 13⟩` to `false` (`blumKeyGen` fails decryption with probability `1` on `true`). -/
theorem blumKeyGen_fails_decrypt_65 (n : ℕ) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (blumPublicKey (d65.p * d65.q)) true)).support) :
    decrypt (encProd encNat encNat (d65.p, d65.q)) ct = false := by
  have hpk : blumPublicKey (d65.p * d65.q) = encProd encNat encNat (65, 64) := rfl
  rw [hpk] at hct
  obtain ⟨r, hr, rfl⟩ := exists_of_mem_support_encrypt rfl hct
  change decrypt (encProd encNat encNat (5, 13)) (encNat (ciphertext 65 64 true r)) = false
  rw [decrypt_encProd]
  have h64 : ((64 : ℕ) : ZMod 65) = (8 : ZMod 65) ^ 2 := by decide
  have h8_cop : Nat.Coprime 8 65 := by decide
  let u : (ZMod 65)ˣ := ZMod.unitOfCoprime (8 * r) (h8_cop.mul_left hr)
  have hct_eq : ciphertext 65 64 true r = (u ^ 2).val.val := by
    have hcast : ((ciphertext 65 64 true r : ℕ) : ZMod 65) = ((u ^ 2 : (ZMod 65)ˣ) : ZMod 65) := by
      rw [natCast_ciphertext (by decide : 65 ≠ 0), ite_eq_left rfl, h64, Units.val_pow_eq_pow_val,
        ZMod.coe_unitOfCoprime, Nat.cast_mul]
      ring
    rw [← ZMod.val_natCast_of_lt (a := ciphertext 65 64 true r) (Nat.mod_lt _ (by decide))]
    exact congrArg ZMod.val hcast
  rw [hct_eq]
  exact (decryptNat_unit_eq d65 (u ^ 2)).trans (decide_eq_false (not_not.mpr (IsSquare.sq u)))

/-- On the same non-Blum modulus `N = 65 = 5 * 13`, `textbookPublicKey 5 13 3 2` (`z = 28 ∈
QNR_65^{+1}`) achieves exact deterministic round-trip decryption on all single bits and bit words,
and `textbookKeyGen constNonBlumGen` achieves `1 / 2 ^ n` statistical closeness to `qrIdealEnsemble`
and `1 / 2 ^ n` statistical round-trip correctness at every `n : ℕ`. -/
theorem textbookKeyGen_succeeds_65 (n : ℕ) (m : Bool) (bits : List Bool) :
    (∀ ct ∈ (ProbComp.eval (encrypt n (textbookPublicKey 5 13 3 2) m)).support,
      decrypt (encProd encNat encNat (5, 13)) ct = m) ∧
    (∀ ct ∈ (ProbComp.eval (encryptWord n (textbookPublicKey 5 13 3 2) bits)).support,
      decryptWord (encProd encNat encNat (5, 13)) ct = bits) ∧
    CloseTo ((ProbComp.eval (textbookKeyGen constNonBlumGen n)).map Prod.fst)
      (qrIdealEnsemble (fun k => ProbComp.eval (constNonBlumGen k)) n)
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) ∧
    CloseTo
      (ProbComp.eval (do
        let keys ← textbookKeyGen constNonBlumGen n
        let ct ← encryptWord n keys.1 bits
        return decryptWord keys.2 ct))
      (PMF.pure bits) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
  ⟨fun _ hct => decrypt_encrypt_of_isNonresidueModPrime d65 (by decide) (by decide) m hct,
   fun _ hct => decryptWord_encryptWord_of_isNonresidueModPrime d65 (by decide) (by decide) bits
     hct,
   closeTo_textbookKeyGen_publicKeyLaw constNonBlumGen n,
   closeTo_decryptWord_encryptWord_textbookKeyGen constNonBlumGen n bits⟩

/-- Concrete check of `length_textbookPublicKey_le`, `KeyDesc.ofNonresidues` projections and
`KeyDesc.decryptNat_ciphertext` under ordinary `module` import, `crtCombine_lt`, and
`toOuterMeasure_not_isNonresidueModPrime_le` on `(5, 13)`. -/
theorem ofNonresidues_and_bound_checks_65 (n : ℕ) (z_p z_q : ℕ) {r : ℕ} (hr : r.Coprime 65)
    (m : Bool) :
    (textbookPublicKey 5 13 z_p z_q).length ≤ 25 ∧
    (KeyDesc.ofNonresidues d65 (z_p := 3) (z_q := 2) (by decide) (by decide)).toModulusDesc = d65 ∧
    (KeyDesc.ofNonresidues d65 (z_p := 3) (z_q := 2) (by decide) (by decide)).z = 28 ∧
    decryptNat 5 13
      (ciphertext 65 (crtCombine 5 13 (3 % 5) 2 (BinaryGcd.modInv 5 13)) m r) = m ∧
    crtCombine 5 13 (z_p % 5) z_q (BinaryGcd.modInv 5 13) < 65 ∧
    (ProbComp.eval (sampleNonresidueModPrime n 5)).toOuterMeasure
      {a | isNonresidueModPrime 5 a = false} ≤ ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let k := KeyDesc.ofNonresidues d65 (z_p := 3) (z_q := 2) (by decide) (by decide)
  exact ⟨length_textbookPublicKey_le (B := 4) (by decide) (by decide) (by decide) (by decide)
      z_p z_q,
    by simp,
    (KeyDesc.ofNonresidues_z d65 _ _).trans crtCombine_5_13_eq_28,
    k.decryptNat_ciphertext hr m,
    crtCombine_lt (Nat.mod_lt _ (by decide)) (by decide) _ _,
    toOuterMeasure_not_isNonresidueModPrime_le (by decide) n⟩

/- ### Single-bit and multi-bit textbook Goldwasser–Micali security clients -/

/-- `indcpa_textbookGoldwasserMicali` and `wordINDCPA_textbookGoldwasserMicali` yield single-bit
`INDCPA`, multi-bit `WordINDCPA`, and oracle-CPA security `WordINDCPAOracle` without any
Blum-modulus or ideal-key hypothesis. -/
theorem textbookINDCPA_and_wordINDCPA_and_oracle {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    INDCPA (textbookKeyGen gen) encrypt ∧
      WordINDCPA (textbookKeyGen gen) encryptWord ∧
      WordINDCPAOracle (textbookKeyGen gen) encryptWord := by
  have h1 := indcpa_textbookGoldwasserMicali hsize hQR
  have hw := wordINDCPA_textbookGoldwasserMicali hbound hsize hupper hQR
  exact ⟨h1, hw, hw.wordINDCPAOracle isPPTOn_encryptWord⟩

/-- Direct client of `isPPTOn_textbookKeyGen` and `INDCPA.wordINDCPA_bitwiseEncrypt`: when `gen` is
uniform strict PPT, `textbookKeyGen gen` is uniform strict PPT and `WordINDCPA` follows without an
separate `sizeBound` / `hupper` hypothesis. -/
theorem textbookWordINDCPA_of_isPPTOn {gen : ℕ → ProbComp ModulusDesc}
    (hgen : IsPPTOn encUnary encModulusDesc gen)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    IsPPTOn encUnary (encProd encBits encBits) (textbookKeyGen gen) ∧
      WordINDCPA (textbookKeyGen gen) encryptWord :=
  ⟨isPPTOn_textbookKeyGen hgen,
   (indcpa_textbookGoldwasserMicali hsize hQR).wordINDCPA_bitwiseEncrypt
     (isPPTOn_textbookKeyGen hgen) isPPTOn_encrypt⟩

/- ### Unconditional joint satisfiability of `hbound`, `hsize`, and `hupper` via Bertrand -/

private theorem exists_bounded_modulusDesc (n : ℕ) :
    ∃ d : ModulusDesc,
      (n ≤ d.p.size ∧ n ≤ d.q.size) ∧
      (d.p.size ≤ n + 4 ∧ d.q.size ≤ n + 4) := by
  let B := max n 1
  have h2B_ge2 : 2 ≤ 2 ^ B := by
    have h1 : 1 ≤ B := le_max_right n 1
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) h1
  obtain ⟨p, hp, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ B) (by positivity)
  obtain ⟨q, hq, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (B + 1)) (by positivity)
  have hp_lt_pow : p < 2 ^ (B + 2) := by
    calc p ≤ 2 * 2 ^ B := hp_le
      _ = 2 ^ (B + 1) := by ring
      _ < 2 ^ (B + 2) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  have hq_lt_pow : q < 2 ^ (B + 3) := by
    calc q ≤ 2 * 2 ^ (B + 1) := hq_le
      _ = 2 ^ (B + 2) := by ring
      _ < 2 ^ (B + 3) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  have hp_lt_q : p < q := by
    calc p ≤ 2 * 2 ^ B := hp_le
      _ = 2 ^ (B + 1) := by ring
      _ < q := hq_gt
  have hn_le_B : 2 ^ n ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (le_max_left n 1)
  have hB_le : B ≤ n + 1 := max_le (Nat.le_add_right n 1) (Nat.le_add_left 1 n)
  refine ⟨⟨p, q, hp, hq, hp_lt_q.ne, by omega, by omega⟩,
    ⟨(Nat.lt_size.mpr (hn_le_B.trans hp_gt.le)).le,
     (Nat.lt_size.mpr (hn_le_B.trans (hp_gt.le.trans hp_lt_q.le))).le⟩,
    ⟨(Nat.size_le.mpr hp_lt_pow).trans (by omega),
     (Nat.size_le.mpr hq_lt_pow).trans (by omega)⟩⟩

private noncomputable def textbookBoundedWitnessGen (n : ℕ) : ProbComp ModulusDesc :=
  pure (exists_bounded_modulusDesc n).choose

/-- All modulus hypotheses (`hbound`, `hsize`, `hupper` with `sizeBound n = n + 4`) of
`indcpa_textbookGoldwasserMicali` and `wordINDCPA_textbookGoldwasserMicali` hold simultaneously on
`textbookBoundedWitnessGen`, leaving `QuadraticResiduosityHard` as the sole hypothesis. -/
theorem indcpa_and_wordINDCPA_textbookBoundedWitnessGen
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (textbookBoundedWitnessGen n)) :
    INDCPA (textbookKeyGen textbookBoundedWitnessGen) encrypt ∧
      WordINDCPA (textbookKeyGen textbookBoundedWitnessGen) encryptWord := by
  have hbound : PolynomiallyBounded (fun n => n + 4) := by fun_prop
  have hsize : ∀ n, ∀ d ∈ (ProbComp.eval (textbookBoundedWitnessGen n)).support,
      n ≤ d.p.size ∧ n ≤ d.q.size := by
    intro n d hd
    simp only [textbookBoundedWitnessGen, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hd
    exact hd ▸ (exists_bounded_modulusDesc n).choose_spec.1
  have hupper : ∀ n, ∀ d ∈ (ProbComp.eval (textbookBoundedWitnessGen n)).support,
      d.p.size ≤ n + 4 ∧ d.q.size ≤ n + 4 := by
    intro n d hd
    simp only [textbookBoundedWitnessGen, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hd
    exact hd ▸ (exists_bounded_modulusDesc n).choose_spec.2
  exact ⟨indcpa_textbookGoldwasserMicali hsize hQR,
    wordINDCPA_textbookGoldwasserMicali hbound hsize hupper hQR⟩

end CslibFrontierTests.Crypto.GoldwasserMicaliTextbook

end

section

namespace CslibFrontierTests.Crypto.GoldwasserMicaliWord

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Encryption Cslib.Crypto.GoldwasserMicali
open Turing.MultiTapeTM Filter Topology
open scoped NNReal ENNReal

/- ### Word-level round-trip correctness and evaluation at `N = 21 = 3 * 7` -/

private def d21 : ModulusDesc := ⟨3, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem isBlumModulus_3_7 : IsBlumModulus 3 7 :=
  ⟨⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, by decide⟩

private noncomputable def constBlumGen : ℕ → ProbComp ModulusDesc := fun _ => pure d21

private theorem isBlum_constBlumGen (n : ℕ) :
    ∀ d ∈ (ProbComp.eval (constBlumGen n)).support, IsBlumModulus d.p d.q := by
  intro d hd
  simp only [constBlumGen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
  exact hd ▸ isBlumModulus_3_7

/-- Concrete word decryption of a framed 3-bit Goldwasser–Micali ciphertext under `sk = ⟨3, 7⟩`. -/
theorem decryptWord_concrete_21 :
    decryptWord (encProd encNat encNat (3, 7))
      (encList encBits
        [encNat (ciphertext 21 20 true 5),
         encNat (ciphertext 21 20 false 5),
         encNat (ciphertext 21 20 true 11)]) = [true, false, true] := by
  simp only [decryptWord_encList, decryptBits, List.map_cons, List.map_nil, decrypt_encProd]
  decide

/-- Concrete check of `length_blumPublicKey_le` on `(3, 7)` (`3.size ≤ 3`, `7.size ≤ 3`). -/
theorem length_blumPublicKey_21_le : (blumPublicKey (3 * 7)).length ≤ 19 :=
  length_blumPublicKey_le (B := 3) (by decide) (by decide)

/-- Support-level round-trip correctness of `(blumKeyGen constBlumGen, encryptWord, decryptWord)` on
arbitrary bit words, together with polynomial-time word decryption. -/
theorem roundTrip_blumKeyGen_encryptWord (n : ℕ) (bits : List Bool)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (blumKeyGen constBlumGen n)).support)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encryptWord n keys.1 bits)).support) :
    decryptWord keys.2 ct = bits ∧
      ComputableInPolyTime (fun ⟨sk, c⟩ => decryptWord sk c) (encProd encBits encBits) encBits :=
  ⟨decryptWord_encryptWord_blumKeyGen (isBlum_constBlumGen n) hkeys bits hct,
   computableInPolyTime_decryptWord⟩

/- ### Coordinate hybrid identities and nonvacuity on a plaintext-leaking 1-bit scheme -/

private def emptyKeyGen (_ : ℕ) : ProbComp (List Bool × List Bool) := pure ([], [])
private def leakBitEncrypt (_ : ℕ) (_ : List Bool) (b : Bool) : ProbComp (List Bool) := pure [b]

private noncomputable def bothWordAdv : WordAdversary where
  choose _ _ := pure { msg₀ := [false, false], msg₁ := [true, true], state := [] }
  guess _ _ ct := pure (ct == encList encBits [[true], [true]])

private theorem isPPT_bothWordAdv : bothWordAdv.IsPPT where
  choose :=
    (ComputableInPolyTime.const
      ({ msg₀ := [false, false], msg₁ := [true, true], state := [] } :
        ChoiceOut (List Bool))).isPPTOn
  guess := by
    have hconst : ComputableInPolyTime
        (fun _ : ℕ × List Bool × List Bool => encList encBits [[true], [true]])
        encGuessInput encBits :=
      ComputableInPolyTime.const (encList encBits [[true], [true]])
    have hct : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2)
        encGuessInput encBits := by dsimp only [encGuessInput]; fun_prop
    exact (hct.beq hconst).isPPTOn

private theorem advantage_bothWordAdv (n : ℕ) :
    Encryption.advantage
      (gameOn (validBoundedWords fun _ => 2) emptyKeyGen (bitwiseEncrypt leakBitEncrypt)
        bothWordAdv) n = 1 := by
  simp [Encryption.advantage, gameOn, validBoundedWords, bitwiseEncrypt, emptyKeyGen,
    leakBitEncrypt, bothWordAdv, Game.advantage, Game.succProbability]

/-- Hybrid endpoints match `false` at `0` and `true` at `maxLen = 2`. -/
theorem leak_hybridEndpoints (n : ℕ) :
    ProbComp.eval (bitwiseHybridGameOn (validBoundedWords fun _ => 2) emptyKeyGen leakBitEncrypt
        bothWordAdv 0 n) =
      ProbComp.eval (gameOn (validBoundedWords fun _ => 2) emptyKeyGen
        (bitwiseEncrypt leakBitEncrypt) bothWordAdv false n) ∧
    ProbComp.eval (bitwiseHybridGameOn (validBoundedWords fun _ => 2) emptyKeyGen leakBitEncrypt
        bothWordAdv 2 n) =
      ProbComp.eval (gameOn (validBoundedWords fun _ => 2) emptyKeyGen
        (bitwiseEncrypt leakBitEncrypt) bothWordAdv true n) :=
  ⟨eval_bitwiseHybridGameOn_zero _ _ _ _ n,
   eval_bitwiseHybridGameOn_of_le _ _ _ _ fun _ _ _ _ hv => by
     simp only [validBoundedWords, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
     exact hv⟩

/-- Non-vanishing check of `advantage_bitwiseEncrypt_eq`: against `leakBitEncrypt` at `maxLen = 2`,
the word advantage is `1` and the certified reduction `bitwiseToSingle` achieves exact single-bit
advantage `1 / dyadicSize 2 = 1 / 4`. -/
theorem leak_bitwiseToSingle_advantage_eq (n : ℕ) :
    Encryption.advantage
      (Encryption.game emptyKeyGen leakBitEncrypt
        (bitwiseToSingle (validBoundedWords fun _ => 2) leakBitEncrypt (fun _ => 2)
          bothWordAdv)) n = 1 / 4 ∧
    (bitwiseToSingle (validBoundedWords fun _ => 2) leakBitEncrypt (fun _ => 2)
      bothWordAdv).IsPPT := by
  refine ⟨?_, ?_⟩
  · have h := advantage_bitwiseEncrypt_eq (validBoundedWords fun _ => 2) emptyKeyGen
      leakBitEncrypt (fun _ => 2) bothWordAdv n fun _ _ _ _ hv => by
        simp only [validBoundedWords, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
        exact hv
    have h4 : dyadicSize 2 = 4 := by decide
    rw [advantage_bothWordAdv, h4] at h
    rw [eq_div_iff (by norm_num), mul_comm]
    exact_mod_cast h.symm
  · have henc : IsPPTOn (encKeyedInput encBool) encBits
        (fun x : ℕ × List Bool × Bool => pure [x.2.2]) := by
      have hb : ComputableInPolyTime (fun x : ℕ × List Bool × Bool => [x.2.2])
          (encKeyedInput encBool) encBits := by
        dsimp only [encKeyedInput]; polytime
      exact hb.isPPTOn
    exact isPPT_bitwiseToSingle
      (computableInPolyTime_validBoundedWords (ComputableInPolyTime.const 2))
      henc (ComputableInPolyTime.const 2) isPPT_bothWordAdv

/-- Nonvacuity: plaintext-leaking bitwise encryption fails `WordINDCPA`. -/
theorem not_wordINDCPA_leakBitEncrypt :
    ¬ WordINDCPA emptyKeyGen (bitwiseEncrypt leakBitEncrypt) := by
  intro hsec
  have hneg := hsec bothWordAdv isPPT_bothWordAdv
  have hadv1 (n : ℕ) :
      Encryption.advantage
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) emptyKeyGen
          (bitwiseEncrypt leakBitEncrypt) bothWordAdv) n = 1 := by
    simp [Encryption.advantage, gameOn, bitwiseEncrypt, emptyKeyGen, leakBitEncrypt, bothWordAdv,
      Game.advantage, Game.succProbability]
  exact not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) (by simpa only [hadv1] using hneg)

private noncomputable def mismatchLenAdv : WordAdversary where
  choose _ _ := pure { msg₀ := [false], msg₁ := [true, true], state := [] }
  guess _ _ _ := pure true

private noncomputable def shortWordAdv : WordAdversary where
  choose _ _ := pure { msg₀ := [false], msg₁ := [true], state := [] }
  guess _ _ ct := pure (ct == encList encBits [[true]])

/-- Boundary witnesses: empty-word decryption, unequal-length challenge rejection (`1 ≠ 2`),
over-length challenge rejection (`2 > maxLen = 1`), and an admissible 1-bit challenge under
`maxLen = 2` where `split = 1 < maxLen` falls past `m₀.length` (`bitwiseToSingle` still achieves
exact advantage `1 / 4`). -/
theorem bitwise_boundary_witnesses (n : ℕ) :
    decryptWord (encProd encNat encNat (3, 7)) (encList encBits []) = [] ∧
    Encryption.advantage
      (gameOn (validBoundedWords fun _ => 2) emptyKeyGen (bitwiseEncrypt leakBitEncrypt)
        mismatchLenAdv) n = 0 ∧
    Encryption.advantage
      (gameOn (validBoundedWords fun _ => 1) emptyKeyGen (bitwiseEncrypt leakBitEncrypt)
        bothWordAdv) n = 0 ∧
    Encryption.advantage
      (Encryption.game emptyKeyGen leakBitEncrypt
        (bitwiseToSingle (validBoundedWords fun _ => 2) leakBitEncrypt (fun _ => 2)
          shortWordAdv)) n = 1 / 4 := by
  refine ⟨by rw [decryptWord_encList]; rfl, ?_, ?_, ?_⟩
  · simp [Encryption.advantage, gameOn, validBoundedWords, emptyKeyGen, mismatchLenAdv]
  · simp [Encryption.advantage, gameOn, validBoundedWords, emptyKeyGen, bothWordAdv]
  · have h := advantage_bitwiseEncrypt_eq (validBoundedWords fun _ => 2) emptyKeyGen
      leakBitEncrypt (fun _ => 2) shortWordAdv n fun _ _ _ _ hv => by
        simp only [validBoundedWords, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
        exact hv
    have hshort : Encryption.advantage
        (gameOn (validBoundedWords fun _ => 2) emptyKeyGen (bitwiseEncrypt leakBitEncrypt)
          shortWordAdv) n = 1 := by
      simp [Encryption.advantage, gameOn, validBoundedWords, bitwiseEncrypt, emptyKeyGen,
        leakBitEncrypt, shortWordAdv, Game.advantage, Game.succProbability]
    have h4 : dyadicSize 2 = 4 := by decide
    rw [hshort, h4] at h
    rw [eq_div_iff (by norm_num), mul_comm]
    exact_mod_cast h.symm

/- ### Necessity of polynomially bounded public-key length for `INDCPA → WordINDCPA` -/

private def expKeyGen (n : ℕ) : ProbComp (List Bool × List Bool) :=
  pure (List.replicate (2 ^ n) false, [])

private noncomputable def expLeakEncrypt (n : ℕ) (_pk : List Bool) (b : Bool) :
    ProbComp (List Bool) :=
  (fun coins => [b && (coins == encUnary n)]) <$> BitString.sampleList n

private theorem isPPTOn_expLeakEncrypt :
    IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => expLeakEncrypt n pk b) := by
  let E := encKeyedInput encBool
  have hn : ComputableInPolyTime (fun x : ℕ × List Bool × Bool => x.1) E encUnary := by
    dsimp only [E, encKeyedInput]; fun_prop
  have hb : ComputableInPolyTime
      (fun p : (ℕ × List Bool × Bool) × List Bool => p.1.2.2) (encProd E encBits) encBool := by
    dsimp only [E, encKeyedInput]; fun_prop
  have hcoins : ComputableInPolyTime
      (fun p : (ℕ × List Bool × Bool) × List Bool => p.2) (encProd E encBits) encBits :=
    ComputableInPolyTime.snd E encBits
  have htarget : ComputableInPolyTime
      (fun p : (ℕ × List Bool × Bool) × List Bool => encUnary p.1.1) (encProd E encBits) encBits :=
    (hn.comp (ComputableInPolyTime.fst E encBits)).encoding_comp
  have hbody : ComputableInPolyTime
      (fun p : (ℕ × List Bool × Bool) × List Bool => [p.1.2.2 && (p.2 == encUnary p.1.1)])
      (encProd E encBits) encBits :=
    (ComputableInPolyTime.bool_and.comp (hb.prod (hcoins.beq htarget))).encoding_comp
  exact (IsPPTOn.of_seeded hn hbody).congr fun ⟨_, _, _⟩ => rfl

private theorem eval_expLeakEncrypt_false (n : ℕ) (pk : List Bool) :
    ProbComp.eval (expLeakEncrypt n pk false) = PMF.pure [false] := by
  simp [expLeakEncrypt, PMF.map, Function.comp_def, PMF.bind_const]

private theorem eval_expLeakEncrypt_true_apply_true (n : ℕ) (pk : List Bool) :
    (ProbComp.eval (expLeakEncrypt n pk true)) [true] = (1 : ℝ≥0∞) / 2 ^ n := by
  simp only [expLeakEncrypt, ProbComp.eval_map, BitString.eval_sampleList, Bool.true_and]
  rw [BitString.uniformList_map_apply]
  have hcard : (Finset.univ.filter fun r : Fin n → Bool =>
      [List.ofFn r == encUnary n] = [true]).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨fun _ => true, Finset.ext fun r => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.cons.injEq, and_true,
      beq_iff_eq, Finset.mem_singleton, encUnary_apply]
    refine ⟨fun h => funext fun i => ?_, fun h => by subst h; simp⟩
    have hi := congrArg (·[i.val]?) h
    simpa using hi
  rw [hcard, Nat.cast_one]

private theorem eval_expLeakEncrypt_true_ne (n : ℕ) (pk : List Bool) {c : List Bool}
    (hf : c ≠ [false]) (ht : c ≠ [true]) :
    (ProbComp.eval (expLeakEncrypt n pk true)) c = 0 := by
  rw [PMF.apply_eq_zero_iff]
  simp only [expLeakEncrypt, ProbComp.eval_map, PMF.mem_support_map_iff, not_exists, not_and]
  rintro coins _ rfl
  cases hcoin : coins == encUnary n
  · exact hf (by rw [hcoin]; rfl)
  · exact ht (by rw [hcoin]; rfl)

private theorem closeTo_expLeakEncrypt (n : ℕ) (pk : List Bool) (b₀ b₁ : Bool) :
    CloseTo (ProbComp.eval (expLeakEncrypt n pk b₀))
      (ProbComp.eval (expLeakEncrypt n pk b₁)) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have htf : CloseTo (ProbComp.eval (expLeakEncrypt n pk true))
      (PMF.pure [false]) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [closeTo_iff_tsum_tsub_le, tsum_eq_single [true]]
    · rw [ENNReal.coe_div (pow_ne_zero _ (by norm_num))]
      simp [eval_expLeakEncrypt_true_apply_true]
    · intro c hc
      by_cases hf : c = [false]
      · subst hf
        simp only [PMF.pure_apply, ↓reduceIte, tsub_eq_zero_iff_le]
        exact PMF.coe_le_one _ _
      · simp [eval_expLeakEncrypt_true_ne n pk hf hc]
  cases b₀ <;> cases b₁
  · exact (CloseTo.refl _).mono zero_le
  · rw [eval_expLeakEncrypt_false]; exact htf.symm
  · rw [eval_expLeakEncrypt_false]; exact htf
  · exact (CloseTo.refl _).mono zero_le

private theorem indcpa_expLeakEncrypt : INDCPA expKeyGen expLeakEncrypt := by
  intro adversary _
  refine negligible_of_le (negligible_const_div_two_pow 1) fun n => ?_
  rw [Nat.cast_one]
  dsimp only [Encryption.advantage, Encryption.game, gameOn]
  simp only [Bool.false_eq_true, ↓reduceIte, expKeyGen, pmf_norm]
  exact Game.advantage_bind_le_nnreal _ _ _ fun choice =>
    Game.advantage_bind_le_of_closeTo (closeTo_expLeakEncrypt n _ _ _) _

private noncomputable def expWordAdv : WordAdversary where
  choose _ pk := pure { msg₀ := pk, msg₁ := encUnary pk.length, state := pk }
  guess _ state ct := pure (!(bitwiseDecrypt (fun _ c => c == [true]) [] ct == state))

private theorem isPPT_expWordAdv : expWordAdv.IsPPT where
  choose := by
    have hpk := ComputableInPolyTime.snd encUnary encBits
    have hones : ComputableInPolyTime (fun p : ℕ × List Bool => encUnary p.2.length)
        (encProd encUnary encBits) encBits :=
      ((ComputableInPolyTime.encoding_length encBits).comp hpk).encoding_comp
    exact (encChoiceOut_mk_polyTime encBits (encMessagePair_mk_polyTime hpk hones) hpk).isPPTOn
  guess := by
    have hbit : ComputableInPolyTime (fun q : List Bool × List Bool => q.2 == [true])
        (encProd encBits encBits) encBool :=
      (ComputableInPolyTime.snd encBits encBits).beq (ComputableInPolyTime.const [true])
    have hct : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2)
        encGuessInput encBits := by dsimp only [encGuessInput]; fun_prop
    have hst : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.1)
        encGuessInput encBits := by dsimp only [encGuessInput]; fun_prop
    have hdec := (computableInPolyTime_bitwiseDecrypt (decrypt := fun _ c => c == [true]) hbit).comp
      ((ComputableInPolyTime.const ([] : List Bool)).prod hct)
    exact (ComputableInPolyTime.bool_not.comp (hdec.beq hst)).isPPTOn

private theorem eval_mapM_expLeakEncrypt_false (n : ℕ) (pk : List Bool) (k : ℕ) :
    ProbComp.eval ((List.replicate k false).mapM (expLeakEncrypt n pk)) =
      PMF.pure (List.replicate k [false]) := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, List.mapM_cons, eval_expLeakEncrypt_false, ih]

private noncomputable def allFalseRun (n : ℕ) (pk : List Bool) (k : ℕ) : PMF Bool :=
  (ProbComp.eval ((List.replicate k true).mapM (expLeakEncrypt n pk))).map
    fun cts => cts.map (· == [true]) == List.replicate k false

private theorem allFalseRun_apply_true (n : ℕ) (pk : List Bool) (k : ℕ) :
    (allFalseRun n pk k) true = ((ProbComp.eval (expLeakEncrypt n pk true)) [false]) ^ k := by
  induction k with
  | zero => simp [allFalseRun]
  | succ k ih =>
    have hstep : allFalseRun n pk (k + 1) =
        (ProbComp.eval (expLeakEncrypt n pk true)).bind fun c =>
          (allFalseRun n pk k).map fun ok => ((c == [true]) == false) && ok := by
      simp [allFalseRun, List.replicate_succ, List.mapM_cons, pmf_norm, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
    rw [hstep, PMF.bind_apply, tsum_eq_single [false]]
    · have hf : (fun ok : Bool => (([false] == [true]) == false) && ok) = id := by
        funext ok; simp
      rw [hf, PMF.map_id, ih, pow_succ']
    · intro c hc
      by_cases ht : c = [true]
      · subst ht
        simp [PMF.map, Function.comp_def, PMF.bind_const]
      · simp [eval_expLeakEncrypt_true_ne n pk hc ht]

private theorem toReal_expLeakEncrypt_true_false (n : ℕ) (pk : List Bool) :
    ((ProbComp.eval (expLeakEncrypt n pk true)) [false]).toReal = 1 - 1 / (2 : ℝ) ^ n := by
  have hsum := Probability.PMF.toOuterMeasure_add_compl_ennreal
    (ProbComp.eval (expLeakEncrypt n pk true)) ({[false]} : Set (List Bool))
  rw [PMF.toOuterMeasure_apply_singleton] at hsum
  have hcompl : (ProbComp.eval (expLeakEncrypt n pk true)).toOuterMeasure
      ({[false]} : Set (List Bool))ᶜ =
      (ProbComp.eval (expLeakEncrypt n pk true)) [true] := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_single [true]]
    · simp
    · intro c hc
      by_cases hf : c = [false]
      · subst hf; simp
      · simp [eval_expLeakEncrypt_true_ne n pk hf hc]
  rw [hcompl, eval_expLeakEncrypt_true_apply_true] at hsum
  have hreal := congrArg ENNReal.toReal hsum
  have hne1 : (1 : ℝ≥0∞) / 2 ^ n ≠ ⊤ := by
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top ENNReal.one_ne_top
      (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by norm_num)))
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) hne1, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hreal
  linarith

/-- Separation witness (`Bitwise.lean`): `(expKeyGen, expLeakEncrypt)` has `2 ^ n`-bit public keys,
strict-PPT encryption, and 1-bit `INDCPA` (`≤ 1 / 2 ^ n` advantage against all adversaries), yet
`bitwiseEncrypt expLeakEncrypt` fails `WordINDCPA` (`expWordAdv` achieves advantage `≥ 1 / 2` at
every `n`). Thus polynomially bounded public-key length is necessary for `INDCPA → WordINDCPA`. -/
theorem indcpa_and_not_wordINDCPA_expKeyGen :
    INDCPA expKeyGen expLeakEncrypt ∧
    IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => expLeakEncrypt n pk b) ∧
    ¬ WordINDCPA expKeyGen (bitwiseEncrypt expLeakEncrypt) := by
  refine ⟨indcpa_expLeakEncrypt, isPPTOn_expLeakEncrypt, fun hword => ?_⟩
  have hneg := hword expWordAdv isPPT_expWordAdv
  have hhalf : ∀ n : ℕ, (1 / 2 : ℝ≥0) ≤
      Encryption.advantage
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) expKeyGen
          (bitwiseEncrypt expLeakEncrypt) expWordAdv) n := by
    intro n
    let pk := List.replicate (2 ^ n) false
    have hfalse : ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) expKeyGen
          (bitwiseEncrypt expLeakEncrypt) expWordAdv false n) = PMF.pure false := by
      simp [gameOn, expKeyGen, expWordAdv, bitwiseEncrypt, eval_mapM_expLeakEncrypt_false,
        List.map_replicate]
    have htrue : ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) expKeyGen
          (bitwiseEncrypt expLeakEncrypt) expWordAdv true n) =
        (allFalseRun n pk (2 ^ n)).map (!·) := by
      simp [gameOn, expKeyGen, expWordAdv, bitwiseEncrypt, allFalseRun, pk, encUnary_apply,
        pmf_norm, PMF.map_comp, Function.comp_def]
    have htrue_false : ((allFalseRun n pk (2 ^ n)).map (!·)) false =
        (allFalseRun n pk (2 ^ n)) true := by
      rw [PMF.map_apply, tsum_bool]; simp
    have hsum := Probability.PMF.apply_true_add_apply_false
      ((allFalseRun n pk (2 ^ n)).map (!·))
    have hreal_sum := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one,
      htrue_false, allFalseRun_apply_true, ENNReal.toReal_pow,
      toReal_expLeakEncrypt_true_false] at hreal_sum
    have hpow_le : (1 - 1 / (2 : ℝ) ^ n) ^ (2 ^ n) ≤ 1 / 2 := by
      set t : ℝ := 1 / (2 : ℝ) ^ n with ht_def
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
      have hsq : 1 - t ^ 2 ≤ 1 := by nlinarith
      have hprod : ((1 - t) * (1 + t)) ^ (2 ^ n) ≤ 1 := by
        have hring : (1 - t) * (1 + t) = 1 - t ^ 2 := by ring
        rw [hring]
        exact pow_le_one₀ (by nlinarith) hsq
      have hbern : (2 : ℝ) ≤ (1 + t) ^ (2 ^ n) := by
        have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t) (2 ^ n)
        have hkt : (2 ^ n : ℕ) * t = 1 := by
          rw [ht_def]; push_cast; exact mul_one_div_cancel (by positivity)
        linarith
      rw [mul_pow] at hprod
      have hnonneg : 0 ≤ (1 - t) ^ (2 ^ n) := pow_nonneg (by linarith) _
      have h2 := mul_le_mul_of_nonneg_left hbern hnonneg
      linarith
    have hs0 : Game.succProbability (PMF.pure false) = 0 := by simp [Game.succProbability]
    rw [← NNReal.coe_le_coe]
    dsimp only [Encryption.advantage]
    rw [hfalse, htrue, Game.coe_advantage, hs0, NNReal.coe_zero, zero_sub, abs_neg,
      abs_of_nonneg (NNReal.coe_nonneg _), Game.coe_succProbability]
    push_cast
    linarith
  exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) (negligible_of_le hneg hhalf)

/- ### Multi-bit Blum Goldwasser–Micali security clients -/

/-- `wordINDCPA_blumGoldwasserMicali` yields both `WordINDCPA` and oracle-CPA security
`WordINDCPAOracle` (`PublicKeyCPA.lean`) for `(blumKeyGen gen, encryptWord)`. -/
theorem blumWordINDCPA_and_oracle {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    WordINDCPA (blumKeyGen gen) encryptWord ∧
      WordINDCPAOracle (blumKeyGen gen) encryptWord := by
  have hcpa := wordINDCPA_blumGoldwasserMicali hbound hblum hsize hupper hQR
  exact ⟨hcpa, hcpa.wordINDCPAOracle isPPTOn_encryptWord⟩

/-- Direct client of `INDCPA.wordINDCPA_bitwiseEncrypt` when `gen` is uniform strict PPT:
`encryptWord` and `Encryption.bitwiseEncrypt encrypt` agree definitionally under `module`. -/
theorem blumWordINDCPA_of_isPPTOn {gen : ℕ → ProbComp ModulusDesc}
    (hgen : IsPPTOn encUnary encModulusDesc gen)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    WordINDCPA (blumKeyGen gen) encryptWord :=
  (indcpa_blumGoldwasserMicali hblum hsize hQR).wordINDCPA_bitwiseEncrypt
    (isPPTOn_blumKeyGen hgen) isPPTOn_encrypt

/- ### Joint satisfiability of `hblum`, `hsize`, `hbound`, and `hupper` via `WeakPNT` -/

private noncomputable def blumPrimesUpTo (m : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 m).filter fun p => p.Prime ∧ p ≡ 3 [MOD 4]

private noncomputable def blumLogSum (m : ℕ) : ℝ :=
  ∑ p ∈ blumPrimesUpTo m, Real.log p

private theorem eventually_exists_blumPrime_Ioc :
    ∀ᶠ m : ℕ in atTop, ∃ p : ℕ, IsBlumPrime p ∧ m < p ∧ p ≤ 2 * m := by
  have hreal := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q := 4) (a := 3) (by decide)
  have hφ4 : ((Nat.totient 4 : ℝ))⁻¹ = (1 / 2 : ℝ) := by
    have ht : Nat.totient 4 = 2 := by decide
    rw [ht]; norm_num
  rw [hφ4] at hreal
  have hnat : Tendsto (fun m : ℕ => blumLogSum m / (m : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
    refine (hreal.comp tendsto_natCast_atTop_atTop).congr fun m => ?_
    simp only [Function.comp_apply, Nat.floor_natCast, blumLogSum, blumPrimesUpTo]
  have hmul2 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have h2 : Tendsto (fun m : ℕ => blumLogSum (2 * m) / (m : ℝ)) atTop (𝓝 1) := by
    have hcomp := (hnat.comp hmul2).const_mul 2
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hmR]
  have hdiff : Tendsto (fun m : ℕ => (blumLogSum (2 * m) - blumLogSum m) / (m : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have hsub := h2.sub hnat
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
    exact hsub.congr fun m => (sub_div _ _ _).symm
  filter_upwards [hdiff.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_gt_atTop 0] with m hpos hm
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlt : blumLogSum m < blumLogSum (2 * m) := by
    have := (div_pos_iff_of_pos_right hmR).mp hpos
    linarith
  have hsub : blumPrimesUpTo m ⊆ blumPrimesUpTo (2 * m) := fun p hp => by
    simp only [blumPrimesUpTo, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (by omega)⟩, hp.2⟩
  have hne : (blumPrimesUpTo (2 * m) \ blumPrimesUpTo m).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have heq := Finset.Subset.antisymm hsub hemp
    simp only [blumLogSum, heq, lt_irrefl] at hlt
  obtain ⟨p, hp⟩ := hne
  simp only [Finset.mem_sdiff, blumPrimesUpTo, Finset.mem_filter, Finset.mem_Ioc] at hp
  have hmp : m < p := by
    by_contra hle
    exact hp.2 ⟨⟨hp.1.1.1, Nat.le_of_not_lt hle⟩, hp.1.2⟩
  exact ⟨p, ⟨hp.1.2.1, hp.1.2.2⟩, hmp, hp.1.1.2⟩

private theorem exists_blumThreshold :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∃ p : ℕ, IsBlumPrime p ∧ m < p ∧ p ≤ 2 * m :=
  eventually_atTop.mp eventually_exists_blumPrime_Ioc

private noncomputable def M₀ : ℕ := exists_blumThreshold.choose

private theorem exists_bounded_blumModulusDesc (n : ℕ) :
    ∃ d : ModulusDesc,
      IsBlumModulus d.p d.q ∧
      (n ≤ d.p.size ∧ n ≤ d.q.size) ∧
      (d.p.size ≤ n + (M₀ + 3) ∧ d.q.size ≤ n + (M₀ + 3)) := by
  let B := max n M₀
  have hBM₀ : M₀ ≤ 2 ^ B := (le_max_right n M₀).trans (Nat.lt_two_pow_self (n := B)).le
  have hBM₁ : M₀ ≤ 2 ^ (B + 1) := hBM₀.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ B))
  obtain ⟨p, hp, hp_gt, hp_le⟩ := exists_blumThreshold.choose_spec (2 ^ B) hBM₀
  obtain ⟨q, hq, hq_gt, hq_le⟩ := exists_blumThreshold.choose_spec (2 ^ (B + 1)) hBM₁
  have hp_lt_pow : p < 2 ^ (B + 2) := by
    calc p ≤ 2 * 2 ^ B := hp_le
      _ = 2 ^ (B + 1) := by ring
      _ < 2 ^ (B + 2) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  have hq_lt_pow : q < 2 ^ (B + 3) := by
    calc q ≤ 2 * 2 ^ (B + 1) := hq_le
      _ = 2 ^ (B + 2) := by ring
      _ < 2 ^ (B + 3) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  have hp_lt_q : p < q := by
    calc p ≤ 2 * 2 ^ B := hp_le
      _ = 2 ^ (B + 1) := by ring
      _ < q := hq_gt
  have hn_le_B : 2 ^ n ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (le_max_left n M₀)
  have hB_le : B ≤ n + M₀ := max_le (Nat.le_add_right n M₀) (Nat.le_add_left M₀ n)
  have hp3 := hp.2
  have hq3 := hq.2
  refine ⟨⟨p, q, hp.1, hq.1, by omega, by omega, by omega⟩,
    ⟨hp, hq, hp_lt_q.ne⟩,
    ⟨(Nat.lt_size.mpr (hn_le_B.trans hp_gt.le)).le,
     (Nat.lt_size.mpr (hn_le_B.trans (hp_gt.le.trans hp_lt_q.le))).le⟩,
    ⟨(Nat.size_le.mpr hp_lt_pow).trans (by omega),
     (Nat.size_le.mpr hq_lt_pow).trans (by omega)⟩⟩

private noncomputable def blumBoundedWitnessGen (n : ℕ) : ProbComp ModulusDesc :=
  pure (exists_bounded_blumModulusDesc n).choose

private theorem blumBoundedWitnessGen_spec (n : ℕ) :
    ∀ d ∈ (ProbComp.eval (blumBoundedWitnessGen n)).support,
      IsBlumModulus d.p d.q ∧
      (n ≤ d.p.size ∧ n ≤ d.q.size) ∧
      (d.p.size ≤ n + (M₀ + 3) ∧ d.q.size ≤ n + (M₀ + 3)) := by
  intro d hd
  simp only [blumBoundedWitnessGen, ProbComp.eval_pure, PMF.support_pure,
    Set.mem_singleton_iff] at hd
  exact hd ▸ (exists_bounded_blumModulusDesc n).choose_spec

/-- All modulus hypotheses (`hbound`, `hblum`, `hsize`, `hupper`) of
`wordINDCPA_blumGoldwasserMicali` hold simultaneously on `blumBoundedWitnessGen`, leaving
`QuadraticResiduosityHard` as the sole hypothesis. -/
theorem wordINDCPA_blumBoundedWitnessGen
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (blumBoundedWitnessGen n)) :
    WordINDCPA (blumKeyGen blumBoundedWitnessGen) encryptWord :=
  wordINDCPA_blumGoldwasserMicali (by fun_prop : PolynomiallyBounded (fun n => n + (M₀ + 3)))
    (fun n d hd => (blumBoundedWitnessGen_spec n d hd).1)
    (fun n d hd => (blumBoundedWitnessGen_spec n d hd).2.1)
    (fun n d hd => (blumBoundedWitnessGen_spec n d hd).2.2) hQR

/-- All modulus hypotheses (`hbound`, `hblum`, `hsize`, `hupper`) of
`CocksIBE.wordINDCPA_cocksPKE` also hold simultaneously on `blumBoundedWitnessGen`, leaving
`QuadraticResiduosityHard` as the sole hypothesis. -/
theorem wordINDCPA_cocksPKE_blumBoundedWitnessGen
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (blumBoundedWitnessGen n)) :
    WordINDCPA (CocksIBE.keyGen blumBoundedWitnessGen) CocksIBE.encryptWord :=
  CocksIBE.wordINDCPA_cocksPKE (by fun_prop : PolynomiallyBounded (fun n => n + (M₀ + 3)))
    (fun n d hd => (blumBoundedWitnessGen_spec n d hd).1)
    (fun n d hd => (blumBoundedWitnessGen_spec n d hd).2.1)
    (fun n d hd => (blumBoundedWitnessGen_spec n d hd).2.2) hQR

private theorem indcpa_concrete_blumBoundedWitnessGen
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (blumBoundedWitnessGen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (blumBoundedWitnessGen k)) D n)
      WithinQRControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    INDCPA (blumKeyGen blumBoundedWitnessGen) encrypt :=
  indcpa_blumGoldwasserMicali_of_controlWithin
    (fun n d hd => (blumBoundedWitnessGen_spec n d hd).1)
    (fun n d hd => (blumBoundedWitnessGen_spec n d hd).2.1) hQR hneg

private theorem indcpaWordControlWithin_textbookBoundedWitnessGen
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (blumBoundedWitnessGen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (blumBoundedWitnessGen k)) D n)
      WithinQRControl ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval
        (Encryption.gameOn (validBoundedWords fun _ => 2) (textbookKeyGen blumBoundedWitnessGen)
          encryptWord adversary false n))
      (fun adversary n => ProbComp.eval
        (Encryption.gameOn (validBoundedWords fun _ => 2) (textbookKeyGen blumBoundedWitnessGen)
          encryptWord adversary true n))
      (Encryption.WithinStageControl encBits)
      fun n B => 2 * ε n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B) +
        (10 * 2 + 2 : ℝ≥0) / 2 ^ n :=
  indcpaWordControlWithin_textbookGoldwasserMicali (fun _ => 2) (ComputableInPolyTime.const 2)
    (fun n d hd => (blumBoundedWitnessGen_spec n d hd).2.1) hQR

private theorem indcpaOn_concrete_textbookBoundedWitnessGen
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (blumBoundedWitnessGen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (blumBoundedWitnessGen k)) D n)
      WithinQRControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    INDCPAOn (validBoundedWords fun _ => 2) encBits
      (textbookKeyGen blumBoundedWitnessGen) encryptWord :=
  indcpaOn_validBoundedWords_textbookGoldwasserMicali_of_controlWithin
    (fun n d hd => (blumBoundedWitnessGen_spec n d hd).2.1) hQR hneg
    (ComputableInPolyTime.const 2)

private theorem concrete_tail_regimes_check :
    (12 : ℝ≥0) / 2 ^ 4 < 1 ∧ (20 : ℝ≥0) / 2 ^ 5 < 1 ∧
      (10 * 2 + 2 : ℝ≥0) / 2 ^ 5 < 1 := by
  norm_num

private theorem fixedBlumModulus_d21_checks :
    Encryption.advantage (Encryption.game (blumKeyGen fun _ => pure d21) encrypt
        (fixedModulusAdv d21)) 0 = 1 ∧
      ¬ Game.IndistinguishableWithin
        (fun adversary n =>
          ProbComp.eval (Encryption.game (blumKeyGen fun _ => pure d21) encrypt adversary false n))
        (fun adversary n =>
          ProbComp.eval (Encryption.game (blumKeyGen fun _ => pure d21) encrypt adversary true n))
        (Encryption.WithinStageControl encBool) (fun n _ => (20 : ℝ≥0) / 2 ^ n) :=
  ⟨advantage_fixedModulusAdv_blum_eq_one (Or.inl rfl) 0,
    not_indcpaControlWithin_blumGoldwasserMicali_fixedModulus (Or.inl rfl)
      fun _ _ _ => ⟨5, by norm_num⟩⟩

private theorem fixedTextbookModulus_d15_checks :
    (1 : ℝ≥0) - 2 / 2 ^ 2 ≤ Encryption.advantage
        (Encryption.game (textbookKeyGen fun _ => pure GoldwasserMicali.d15) encrypt
          (fixedModulusAdv GoldwasserMicali.d15)) 2 ∧
      ¬ Encryption.INDCPA (textbookKeyGen fun _ => pure GoldwasserMicali.d15) encrypt :=
  ⟨advantage_fixedModulusAdv_textbook_ge GoldwasserMicali.d15 2,
    not_indcpa_textbookGoldwasserMicali_fixedModulus GoldwasserMicali.d15⟩

private def d65 : ModulusDesc := ⟨5, 13, by norm_num, by norm_num, by decide, by decide, by decide⟩

private def d35 : ModulusDesc := ⟨5, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩

private def d39 : ModulusDesc := ⟨3, 13, by norm_num, by norm_num, by decide, by decide, by decide⟩

private noncomputable def mixedNonBlumGen : ℕ → ProbComp ModulusDesc :=
  fun _ => (fun b => if b then d35 else d39) <$> ProbComp.uniform Bool

private theorem nonBlum_boundary_checks :
    Game.succProbability (fixedKeyDecryptErrorGame d65 (d65.p * d65.q - 1) alwaysTrueMsg 0) = 1 ∧
      ((d65.p + d65.q - 1 : ℕ) : ℝ≥0) / (d65.p * d65.q) - 2 / 2 ^ 4 ≤
        Encryption.advantage (Encryption.game (blumKeyGen fun _ => pure d65) encrypt ctEqOneAdv) 4 ∧
      ¬ Encryption.INDCPA (blumKeyGen fun _ => pure d65) encrypt ∧
      Encryption.advantage (Encryption.game (blumKeyGen mixedNonBlumGen) encrypt
        jacobiAttackAdversary) 0 = 1 ∧
      ¬ Encryption.INDCPA (blumKeyGen mixedNonBlumGen) encrypt := by
  have hne : ∀ n, ∀ d ∈ (ProbComp.eval (mixedNonBlumGen n)).support, d.p % 4 ≠ d.q % 4 := by
    intro _ d hd
    simp only [mixedNonBlumGen, ProbComp.eval_map, PMF.mem_support_map_iff] at hd
    rcases hd with ⟨b, _, rfl⟩
    cases b <;> decide
  exact ⟨succProbability_fixedBlumDecryptErrorGame_of_mod_four_one_one d65 rfl rfl 0,
    advantage_ctEqOneAdv_blum_ge d65 4,
    not_indcpa_blumGoldwasserMicali_fixedModulus d65,
    advantage_blumGame_jacobiAttackAdversary_eq_one (hne 0),
    not_indcpa_blumGoldwasserMicali_of_mod_four_ne hne⟩

/- ### Hoisted finite-control overheads for textbook Goldwasser-Micali -/

private def d17_19 : ModulusDesc :=
  ⟨17, 19, by norm_num, by norm_num, by decide, by decide, by decide⟩

private noncomputable def textbookShiftedGen (n : ℕ) : ProbComp ModulusDesc :=
  blumBoundedWitnessGen (n + (M₀ + 4))

private theorem size_textbookShiftedGen (n : ℕ) :
    ∀ d ∈ (ProbComp.eval (textbookShiftedGen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size := by
  intro d hd
  have h := (blumBoundedWitnessGen_spec (n + (M₀ + 4)) d hd).2.1
  omega

private theorem blumBoundedWitnessGen_ne_shifted :
    blumBoundedWitnessGen ≠ textbookShiftedGen := by
  intro h
  have h0 := congrArg (fun g => ProbComp.eval (g 0)) h
  have hmem : (exists_bounded_blumModulusDesc (M₀ + 4)).choose ∈
      (ProbComp.eval (blumBoundedWitnessGen 0)).support := by
    rw [h0]
    simp only [textbookShiftedGen, blumBoundedWitnessGen, zero_add, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff]
  have hlo := (exists_bounded_blumModulusDesc (M₀ + 4)).choose_spec.2.1.1
  have hhi := (blumBoundedWitnessGen_spec 0 _ hmem).2.2.1
  omega

private noncomputable def textbookHybridFixedGen (n : ℕ) : ProbComp ModulusDesc :=
  if n ≤ 5 then pure d17_19 else blumBoundedWitnessGen n

private theorem size_textbookHybridFixedGen (n : ℕ) :
    ∀ d ∈ (ProbComp.eval (textbookHybridFixedGen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size := by
  intro d hd
  by_cases h5 : n ≤ 5
  · simp only [textbookHybridFixedGen, h5, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hd
    subst hd
    have hp : d17_19.p.size = 5 := by decide
    have hq : d17_19.q.size = 5 := by decide
    omega
  · simp only [textbookHybridFixedGen, h5, ↓reduceIte] at hd
    exact (blumBoundedWitnessGen_spec n d hd).2.1

private theorem advantage_fixedModulusAdv_textbookHybridFixedGen_five :
    (1 : ℝ≥0) - 2 / 2 ^ 5 ≤
      Encryption.advantage
        (Encryption.game (textbookKeyGen textbookHybridFixedGen) encrypt
          (fixedModulusAdv d17_19)) 5 := by
  have hclose (bit : Bool) :
      Game.advantage
        (ProbComp.eval (Encryption.game (textbookKeyGen textbookHybridFixedGen) encrypt
          (fixedModulusAdv d17_19) bit 5))
        (PMF.pure bit) ≤ 1 / 2 ^ 5 := by
    rw [← Game.closeTo_iff_advantage_le]
    have heq : ProbComp.eval (Encryption.game (textbookKeyGen textbookHybridFixedGen) encrypt
          (fixedModulusAdv d17_19) bit 5) =
        ProbComp.eval (do
          let keys ← textbookKeyGen textbookHybridFixedGen 5
          let ct ← encrypt 5 keys.1 bit
          return decrypt keys.2 ct) := by
      simp only [Encryption.game, Encryption.gameOn, fixedModulusAdv, pmf_norm, ↓reduceIte]
      refine PMF.ext fun b => ?_
      simp only [PMF.bind_apply]
      refine tsum_congr fun keys => ?_
      by_cases h0 : (ProbComp.eval (textbookKeyGen textbookHybridFixedGen 5)) keys = 0
      · simp only [h0, zero_mul]
      · obtain ⟨d', hd', _, _, rfl⟩ := exists_of_mem_support_textbookKeyGen h0
        simp only [textbookHybridFixedGen, Nat.le_refl, ↓reduceIte, ProbComp.eval_pure,
          PMF.support_pure, Set.mem_singleton_iff] at hd'
        subst hd'
        refine congrArg (_ * ·) ?_
        cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte]
    rw [heq]
    exact closeTo_decrypt_encrypt_textbookKeyGen textbookHybridFixedGen 5 bit
  have h1 : (1 : ℝ≥0) ≤
      1 / 2 ^ 5 + (Encryption.advantage
        (Encryption.game (textbookKeyGen textbookHybridFixedGen) encrypt
          (fixedModulusAdv d17_19)) 5 + 1 / 2 ^ 5) := by
    calc (1 : ℝ≥0)
      _ = Game.advantage (PMF.pure false) (PMF.pure true) := by
            simp [Game.advantage, Game.succProbability]
      _ ≤ Game.advantage (PMF.pure false) _ + Game.advantage _ (PMF.pure true) :=
            Game.advantage_triangle _ _ _
      _ ≤ 1 / 2 ^ 5 + (Encryption.advantage
            (Encryption.game (textbookKeyGen textbookHybridFixedGen) encrypt
              (fixedModulusAdv d17_19)) 5 + 1 / 2 ^ 5) :=
            add_le_add (by rw [Game.advantage_comm]; exact hclose false)
              ((Game.advantage_triangle _ _ _).trans (add_le_add le_rfl (hclose true)))
  exact tsub_le_iff_right.mpr (h1.trans_eq (by ring))

/-- Positive and unconditional negative/boundary witness for hoisted
`indcpaControlWithin_textbookGoldwasserMicali`: extracts one `(kGlue, sGlue, c, d)` with
`1 ≤ c ∧ 1 ≤ d` ahead of `gen` and `ε`, reuses it across distinct generators
(`blumBoundedWitnessGen ≠ textbookShiftedGen`) and distinct `ε` (including a state-cutoff `εS`
at `S > sGlue` staying `< 1` at `n = 5`), and unconditionally refutes the same `S > sGlue` cutoff
on `textbookHybridFixedGen` via `fixedModulusAdv d17_19`. -/
example :
    blumBoundedWitnessGen ≠ textbookShiftedGen ∧
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      (∀ (B : Encryption.StageControlProfile)
          {ε₁ ε₂ : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0},
        let S := B.choose.states + B.guess.states + sGlue + 1
        let εS₁ : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0 :=
          fun n b => if b.states < S then ε₁ n b else 1
        let εS₂ : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0 :=
          fun n b => if b.states < S then ε₂ n b else 1
        sGlue < S ∧
        (Game.IndistinguishableWithin
          (fun D n => qrRealGame (fun k => ProbComp.eval (blumBoundedWitnessGen k)) D n)
          (fun D n => qrIdealGame (fun k => ProbComp.eval (blumBoundedWitnessGen k)) D n)
          WithinQRControl ε₁ →
          Game.IndistinguishableWithin
            (fun adv n => ProbComp.eval
              (Encryption.game (textbookKeyGen blumBoundedWitnessGen) encrypt adv false n))
            (fun adv n => ProbComp.eval
              (Encryption.game (textbookKeyGen blumBoundedWitnessGen) encrypt adv true n))
            (Encryption.WithinStageControl encBool)
            (fun n B' =>
              2 * εS₁ n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B') +
                12 / 2 ^ n)) ∧
        (Game.IndistinguishableWithin
          (fun D n => qrRealGame (fun k => ProbComp.eval (textbookShiftedGen k)) D n)
          (fun D n => qrIdealGame (fun k => ProbComp.eval (textbookShiftedGen k)) D n)
          WithinQRControl ε₂ →
          Game.IndistinguishableWithin
            (fun adv n => ProbComp.eval
              (Encryption.game (textbookKeyGen textbookShiftedGen) encrypt adv false n))
            (fun adv n => ProbComp.eval
              (Encryption.game (textbookKeyGen textbookShiftedGen) encrypt adv true n))
            (Encryption.WithinStageControl encBool)
            (fun n B' =>
              2 * εS₂ n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B') +
                12 / 2 ^ n)) ∧
        (ε₁ 5 (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B) ≤ 1 / 4 →
          2 * εS₁ 5 (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B) +
            12 / 2 ^ 5 < 1)) ∧
      (∃ B : Encryption.StageControlProfile,
        let S := B.choose.states + B.guess.states + sGlue + 1
        let εS : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0 :=
          fun _ b => if b.states < S then 1 / 8 else 1
        sGlue < S ∧
        2 * εS 5 (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B) + 12 / 2 ^ 5 < 1 ∧
        ¬ Game.IndistinguishableWithin
          (fun D n => qrRealGame (fun k => ProbComp.eval (textbookHybridFixedGen k)) D n)
          (fun D n => qrIdealGame (fun k => ProbComp.eval (textbookHybridFixedGen k)) D n)
          WithinQRControl εS) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hconc⟩ := indcpaControlWithin_textbookGoldwasserMicali
  obtain ⟨Bf, _, _, hwB⟩ := (isPPT_fixedModulusAdv d17_19).exists_withinStageControl
  refine ⟨blumBoundedWitnessGen_ne_shifted, kGlue, sGlue, c, d, hc, hd, fun B ε₁ ε₂ => ?_,
    Bf, by omega, ?_, fun hQR => ?_⟩
  · intro S εS₁ εS₂
    refine ⟨by omega, fun hQR₁ => ?_, fun hQR₂ => ?_, fun hle => ?_⟩
    · refine hconc (ε := εS₁) (fun n d hd => (blumBoundedWitnessGen_spec n d hd).2.1)
        fun n b D hw => ?_
      dsimp only [εS₁]
      split_ifs
      · exact hQR₁ n b D hw
      · exact Game.advantage_le_one _ _
    · refine hconc (ε := εS₂) size_textbookShiftedGen fun n b D hw => ?_
      dsimp only [εS₂]
      split_ifs
      · exact hQR₂ n b D hw
      · exact Game.advantage_le_one _ _
    · have hst : (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B).states < S :=
        Nat.lt_succ_self _
      dsimp only [εS₁]
      simp only [hst, ↓reduceIte]
      calc
        2 * ε₁ 5 (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B) + 12 / 2 ^ 5
          ≤ 2 * (1 / 4 : ℝ≥0) + 12 / 2 ^ 5 :=
            add_le_add (mul_le_mul_of_nonneg_left hle zero_le) le_rfl
        _ < 1 := by norm_num
  · have hst : (Encryption.twoStageWrapperControlProfile kGlue sGlue c d Bf).states <
        Bf.choose.states + Bf.guess.states + sGlue + 1 := Nat.lt_succ_self _
    simp only [hst, ↓reduceIte]
    norm_num
  · have hup := hconc size_textbookHybridFixedGen hQR 5 Bf (fixedModulusAdv d17_19) (hwB 5)
    have hst : (Encryption.twoStageWrapperControlProfile kGlue sGlue c d Bf).states <
        Bf.choose.states + Bf.guess.states + sGlue + 1 := Nat.lt_succ_self _
    simp only [hst, ↓reduceIte] at hup
    exact absurd (advantage_fixedModulusAdv_textbookHybridFixedGen_five.trans hup) (by norm_num)

/-- Positive and unconditional negative/boundary witness for hoisted
`indcpaControlWithin_upTo_textbookGoldwasserMicali`: extracts one `(kGlue, sGlue, c, d)` with
`1 ≤ c ∧ 1 ≤ d` ahead of `gen`, `maxLen`, and `ε`, reuses it across distinct `gen`, distinct
`maxLen`, and distinct `ε` (including a state-cutoff `εS` at `S > sGlue` staying `< 1` at
`n = 5`), and unconditionally refutes the same `S > sGlue` cutoff on `textbookHybridFixedGen` for
every `maxLen`. -/
example :
    blumBoundedWitnessGen ≠ textbookShiftedGen ∧
    ((fun n : ℕ => n + 1) ≠ fun n => 2 * n + 3) ∧
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      (∀ (B : Encryption.StageControlBudgets)
          {ε₁ ε₂ : ℕ → Probability.StageControlBudget → ℝ≥0},
        let maxLen₁ : ℕ → ℕ := fun n => n + 1
        let maxLen₂ : ℕ → ℕ := fun n => 2 * n + 3
        let S := B.choose.states + B.guess.states + sGlue + 1
        let εS₁ : ℕ → Probability.StageControlBudget → ℝ≥0 :=
          fun n b => if b.states < S then ε₁ n b else 1
        let εS₂ : ℕ → Probability.StageControlBudget → ℝ≥0 :=
          fun n b => if b.states < S then ε₂ n b else 1
        sGlue < S ∧
        (Game.IndistinguishableWithin
          (fun D n => qrRealGame (fun k => ProbComp.eval (blumBoundedWitnessGen k)) D n)
          (fun D n => qrIdealGame (fun k => ProbComp.eval (blumBoundedWitnessGen k)) D n)
          (fun n b D => Probability.ControlTime.WithinControlProfileUpTo encQRInput encBool maxLen₁
            n b fun x => D x.1 x.2) ε₁ →
          Game.IndistinguishableWithin
            (fun adv n => ProbComp.eval
              (Encryption.game (textbookKeyGen blumBoundedWitnessGen) encrypt adv false n))
            (fun adv n => ProbComp.eval
              (Encryption.game (textbookKeyGen blumBoundedWitnessGen) encrypt adv true n))
            (Encryption.WithinStageControlUpTo encBool
              (fun n => Probability.ControlTime.gluePoly c d (maxLen₁ n))
              (fun n tC => Encryption.stageGuessControlLen c d tC (maxLen₁ n)))
            (fun n B' =>
              2 * εS₁ n (Encryption.twoStageWrapperControlBudget kGlue sGlue c d B' (maxLen₁ n)) +
                12 / 2 ^ n)) ∧
        (Game.IndistinguishableWithin
          (fun D n => qrRealGame (fun k => ProbComp.eval (textbookShiftedGen k)) D n)
          (fun D n => qrIdealGame (fun k => ProbComp.eval (textbookShiftedGen k)) D n)
          (fun n b D => Probability.ControlTime.WithinControlProfileUpTo encQRInput encBool maxLen₂
            n b fun x => D x.1 x.2) ε₂ →
          Game.IndistinguishableWithin
            (fun adv n => ProbComp.eval
              (Encryption.game (textbookKeyGen textbookShiftedGen) encrypt adv false n))
            (fun adv n => ProbComp.eval
              (Encryption.game (textbookKeyGen textbookShiftedGen) encrypt adv true n))
            (Encryption.WithinStageControlUpTo encBool
              (fun n => Probability.ControlTime.gluePoly c d (maxLen₂ n))
              (fun n tC => Encryption.stageGuessControlLen c d tC (maxLen₂ n)))
            (fun n B' =>
              2 * εS₂ n (Encryption.twoStageWrapperControlBudget kGlue sGlue c d B' (maxLen₂ n)) +
                12 / 2 ^ n)) ∧
        (ε₁ 5 (Encryption.twoStageWrapperControlBudget kGlue sGlue c d B (maxLen₁ 5)) ≤ 1 / 4 →
          2 * εS₁ 5 (Encryption.twoStageWrapperControlBudget kGlue sGlue c d B (maxLen₁ 5)) +
            12 / 2 ^ 5 < 1)) ∧
      (∀ maxLen : ℕ → ℕ, ∃ B : Encryption.StageControlBudgets,
        let S := B.choose.states + B.guess.states + sGlue + 1
        let εS : ℕ → Probability.StageControlBudget → ℝ≥0 :=
          fun _ b => if b.states < S then 1 / 8 else 1
        sGlue < S ∧
        2 * εS 5 (Encryption.twoStageWrapperControlBudget kGlue sGlue c d B (maxLen 5)) +
          12 / 2 ^ 5 < 1 ∧
        ¬ Game.IndistinguishableWithin
          (fun D n => qrRealGame (fun k => ProbComp.eval (textbookHybridFixedGen k)) D n)
          (fun D n => qrIdealGame (fun k => ProbComp.eval (textbookHybridFixedGen k)) D n)
          (fun n b D => Probability.ControlTime.WithinControlProfileUpTo encQRInput encBool maxLen
            n b fun x => D x.1 x.2) εS) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hup⟩ := indcpaControlWithin_upTo_textbookGoldwasserMicali
  obtain ⟨Bf, _, _, hwB⟩ := (isPPT_fixedModulusAdv d17_19).exists_withinStageControl
  have hml : (fun n : ℕ => n + 1) ≠ fun n => 2 * n + 3 := fun h => by
    have := congrFun h 0
    omega
  refine ⟨blumBoundedWitnessGen_ne_shifted, hml, kGlue, sGlue, c, d, hc, hd,
    fun B ε₁ ε₂ => ?_, fun maxLen => ?_⟩
  · intro maxLen₁ maxLen₂ S εS₁ εS₂
    refine ⟨by omega, fun hQR₁ => ?_, fun hQR₂ => ?_, fun hle => ?_⟩
    · refine hup (maxLen := maxLen₁) (ε := εS₁)
        (fun n d hd => (blumBoundedWitnessGen_spec n d hd).2.1) fun n b D hw => ?_
      dsimp only [εS₁]
      split_ifs
      · exact hQR₁ n b D hw
      · exact Game.advantage_le_one _ _
    · refine hup (maxLen := maxLen₂) (ε := εS₂) size_textbookShiftedGen fun n b D hw => ?_
      dsimp only [εS₂]
      split_ifs
      · exact hQR₂ n b D hw
      · exact Game.advantage_le_one _ _
    · have hst : (Encryption.twoStageWrapperControlBudget kGlue sGlue c d B (maxLen₁ 5)).states <
          S := Nat.lt_succ_self _
      dsimp only [εS₁]
      simp only [hst, ↓reduceIte]
      calc
        2 * ε₁ 5 (Encryption.twoStageWrapperControlBudget kGlue sGlue c d B (maxLen₁ 5)) +
            12 / 2 ^ 5
          ≤ 2 * (1 / 4 : ℝ≥0) + 12 / 2 ^ 5 :=
            add_le_add (mul_le_mul_of_nonneg_left hle zero_le) le_rfl
        _ < 1 := by norm_num
  · let tC := (Finset.range (Probability.ControlTime.gluePoly c d (maxLen 5) + 1)).sup
      Bf.choose.profile
    let tG := (Finset.range (Encryption.stageGuessControlLen c d tC (maxLen 5) + 1)).sup
      Bf.guess.profile
    let Bup : Encryption.StageControlBudgets :=
      ⟨⟨Bf.choose.tapes, Bf.choose.states, tC⟩, ⟨Bf.guess.tapes, Bf.guess.states, tG⟩⟩
    have hAup : Encryption.WithinStageControlUpTo encBool
        (fun n => Probability.ControlTime.gluePoly c d (maxLen n))
        (fun n tc => Encryption.stageGuessControlLen c d tc (maxLen n))
        5 Bup (fixedModulusAdv d17_19) :=
      ⟨⟨Bf.choose.profile, fun m hm => Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)),
          (hwB 5).1⟩,
       ⟨Bf.guess.profile, fun m hm => Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)),
          (hwB 5).2⟩⟩
    refine ⟨Bup, by omega, ?_, fun hQR => ?_⟩
    · have hst : (Encryption.twoStageWrapperControlBudget kGlue sGlue c d Bup (maxLen 5)).states <
          Bup.choose.states + Bup.guess.states + sGlue + 1 := Nat.lt_succ_self _
      simp only [hst, ↓reduceIte]
      norm_num
    · have hbd := hup size_textbookHybridFixedGen hQR 5 Bup (fixedModulusAdv d17_19) hAup
      have hst : (Encryption.twoStageWrapperControlBudget kGlue sGlue c d Bup (maxLen 5)).states <
          Bup.choose.states + Bup.guess.states + sGlue + 1 := Nat.lt_succ_self _
      simp only [hst, ↓reduceIte] at hbd
      exact absurd (advantage_fixedModulusAdv_textbookHybridFixedGen_five.trans hbd) (by norm_num)

end CslibFrontierTests.Crypto.GoldwasserMicaliWord

end
