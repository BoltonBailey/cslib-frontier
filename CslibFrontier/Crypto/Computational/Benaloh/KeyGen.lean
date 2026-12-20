/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Computational.Benaloh
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.UnitSampling
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.Factoring.ResiduosityReduction
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Benaloh key generation, word-level algorithms, and decryption correctness

Formalizes strict-PPT key generation, encryption, computable discrete-log decryption, and
homomorphic ciphertext combination on binary words (`List Bool`) for Benaloh's higher-residuosity
encryption scheme over prime plaintext block size `r`:

* **Modulus and block-size description (`PrimeResiduosityDesc`):** bundles distinct primes `p ≠ q`
  with odd `q` (`2 < q`), a prime block size `r` dividing `p - 1` with `r.Coprime ((p - 1) / r)`
  and `r.Coprime (q - 1)` (which forces `3 ≤ r` and `7 ≤ p`), and shows existence of a non-`r`-th
  residue unit `y` (`exists_nonRthResidue`).
* **Capped rejection sampling (`isNonRthResidue`, `sampleNonRthResidue`):** tests unit membership
  and `a ^ decExp mod N ≠ 1` in binary polynomial time over `4 * (n + 1)` blocks of length
  `(encNat N).length`. Because `7 ≤ p`, `3 ≤ q`, `3 ≤ r`, and `2 ^ N.size ≤ 2 * N`, each trial
  succeeds with probability at least `4 / 21`, so failure after `4 * (n + 1)` blocks is at most
  `(17 / 21) ^ (4 * (n + 1)) ≤ 1 / 2 ^ (n + 1)` (`closeTo_sampleNonRthResidue`,
  `toOuterMeasure_not_isNonRthResidue_le`).
* **Word-level scheme (`publicKey`, `secretKey`, `keyGen`, `encryptMsg`, `validMessages`,
  `decrypt`, `mulCiphertexts`):** uniform strict-PPT key generation (`isPPTOn_keyGen`) and
  encryption (`isPPTOn_encryptMsg`), polynomial-time message admissibility and ciphertext
  multiplication, `1 / 2 ^ (n + 1)` closeness of generated public keys to uniform non-`r`-th
  residues (`closeTo_keyGen_publicKeyLaw`), and deterministic/statistical round-trip decryption
  correctness and additive homomorphism (`decrypt_encryptMsg_of_isNonRthResidue`,
  `closeTo_decrypt_encryptMsg_keyGen`, `decrypt_mulCiphertexts`). Decryption searches
  `List.finRange r`; certifying polynomial-time decryption (e.g., for unary `r`) is not
  formalized here and remains tracked in `#5293`.

## Main definitions

* `Cslib.Crypto.Benaloh.PrimeResiduosityDesc`,
  `Cslib.Crypto.Benaloh.PrimeResiduosityDesc.encPrimeResiduosityDesc`: Benaloh parameter
  descriptor and binary encoding.
* `Cslib.Crypto.Benaloh.nonRthResidueFinset`: finite set of non-`r`-th residues in `(ZMod N)ˣ`.
* `Cslib.Crypto.Benaloh.isNonRthResidue`, `Cslib.Crypto.Benaloh.sampleNonRthResidue`: Euler test
  and `4 * (n + 1)`-trial strict-PPT non-`r`-th residue sampler.
* `Cslib.Crypto.Benaloh.publicKey`, `Cslib.Crypto.Benaloh.secretKey`,
  `Cslib.Crypto.Benaloh.keyGen`, `Cslib.Crypto.Benaloh.encryptMsg`,
  `Cslib.Crypto.Benaloh.validMessages`, `Cslib.Crypto.Benaloh.decrypt`,
  `Cslib.Crypto.Benaloh.mulCiphertexts`: word-level Benaloh scheme.
* `Cslib.Crypto.Benaloh.publicKeyLaw`: ideal uniform non-`r`-th residue public-key law.

## Main results

* `Cslib.Crypto.Benaloh.card_nonRthResidueFinset`: `|nonRthResidueFinset| = (r - 1) * decExp`.
* `Cslib.Crypto.Benaloh.isPPTOn_sampleNonRthResidue`, `Cslib.Crypto.Benaloh.isPPTOn_keyGen`,
  `Cslib.Crypto.Benaloh.isPPTOn_encryptMsg`,
  `Cslib.Crypto.Benaloh.computableInPolyTime_validMessages`,
  `Cslib.Crypto.Benaloh.computableInPolyTime_mulCiphertexts`: polynomial-time and strict-PPT
  certificates.
* `Cslib.Crypto.Benaloh.closeTo_keyGen_publicKeyLaw`,
  `Cslib.Crypto.Benaloh.decrypt_encryptMsg_of_isNonRthResidue`,
  `Cslib.Crypto.Benaloh.closeTo_decrypt_encryptMsg_keyGen`,
  `Cslib.Crypto.Benaloh.decrypt_mulCiphertexts`: statistical key-law closeness, decryption
  correctness, and additive homomorphism.
-/

public section

namespace Cslib.Crypto.Benaloh

open Cslib.ForMathlib.ZMod Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Prime-residuosity parameter descriptors -/

/-- Prime-`r` Benaloh parameter descriptor `(p, q, r)` without choosing the public generator `y`. -/
structure PrimeResiduosityDesc where
  /-- First odd prime factor `p`. -/
  p : ℕ
  /-- Second odd prime factor `q`. -/
  q : ℕ
  /-- Prime plaintext block size `r`. -/
  r : ℕ
  /-- `p` is prime. -/
  prime_p : p.Prime
  /-- `q` is prime. -/
  prime_q : q.Prime
  /-- `p` and `q` are distinct. -/
  p_ne_q : p ≠ q
  /-- `q` is odd (`2 < q`). -/
  two_lt_q : 2 < q
  /-- `r` is prime. -/
  prime_r : r.Prime
  /-- `r` divides `p - 1`. -/
  r_dvd_p_sub_one : r ∣ p - 1
  /-- `r` is coprime to `(p - 1) / r`. -/
  coprime_r_p_div : r.Coprime ((p - 1) / r)
  /-- `r` is coprime to `q - 1`. -/
  coprime_r_q_sub_one : r.Coprime (q - 1)

namespace PrimeResiduosityDesc

/-- Underlying numeric triple `(p, q, r)` determining a `PrimeResiduosityDesc`. -/
@[expose] def toTriple : PrimeResiduosityDesc ↪ ℕ × ℕ × ℕ where
  toFun d := (d.p, d.q, d.r)
  inj' d₁ d₂ h := by
    cases d₁; cases d₂
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl

/-- Binary encoding of a `PrimeResiduosityDesc` as nested framed `encNat` triples `(p, (q, r))`. -/
@[expose] def encPrimeResiduosityDesc : PrimeResiduosityDesc ↪ List Bool :=
  toTriple.trans (encProd encNat (encProd encNat encNat))

/-- The composite modulus `N = p * q`. -/
abbrev modulus (d : PrimeResiduosityDesc) : ℕ := d.p * d.q

/-- Euler's totient `(p - 1) * (q - 1)`. -/
abbrev totient (d : PrimeResiduosityDesc) : ℕ := (d.p - 1) * (d.q - 1)

/-- Decryption exponent `φ(N) / r = ((p - 1) / r) * (q - 1)`. -/
abbrev decExp (d : PrimeResiduosityDesc) : ℕ := d.totient / d.r

theorem coprime_pq (d : PrimeResiduosityDesc) : d.p.Coprime d.q :=
  (Nat.coprime_primes d.prime_p d.prime_q).mpr d.p_ne_q

theorem three_le_r (d : PrimeResiduosityDesc) : 3 ≤ d.r := by
  have h2_dvd : 2 ∣ d.q - 1 :=
    Even.two_dvd (Nat.Prime.even_sub_one d.prime_q (Nat.ne_of_gt d.two_lt_q))
  have hr_ne_two : d.r ≠ 2 := by
    intro h2
    have hcop := d.coprime_r_q_sub_one
    rw [h2] at hcop
    exact Nat.not_coprime_of_dvd_of_dvd (by decide) (dvd_refl 2) h2_dvd hcop
  have hr2 := d.prime_r.two_le
  omega

theorem seven_le_p (d : PrimeResiduosityDesc) : 7 ≤ d.p := by
  have hr3 := d.three_le_r
  have hr_odd : Odd d.r := d.prime_r.odd_of_ne_two (by omega)
  have hp_sub_pos : 0 < d.p - 1 := Nat.sub_pos_of_lt d.prime_p.one_lt
  have hr_le_sub : d.r ≤ d.p - 1 := Nat.le_of_dvd hp_sub_pos d.r_dvd_p_sub_one
  have hdiv_pos : 0 < (d.p - 1) / d.r := Nat.div_pos hr_le_sub d.prime_r.pos
  have hdiv_ne_one : (d.p - 1) / d.r ≠ 1 := by
    intro h1
    have hp_sub : d.p - 1 = d.r := by
      rw [← Nat.mul_div_cancel' d.r_dvd_p_sub_one, h1, mul_one]
    have hp_even : Even d.p := by
      rw [show d.p = d.r + 1 by omega]
      exact hr_odd.add_odd odd_one
    have hp_two : d.p = 2 := d.prime_p.even_iff.mp hp_even
    omega
  have hp_sub_eq : d.p - 1 = d.r * ((d.p - 1) / d.r) :=
    (Nat.mul_div_cancel' d.r_dvd_p_sub_one).symm
  have hdiv_ge : 2 ≤ (d.p - 1) / d.r := by omega
  have hmul : 6 ≤ d.r * ((d.p - 1) / d.r) := by nlinarith
  omega

theorem modulus_pos (d : PrimeResiduosityDesc) : 0 < d.modulus :=
  Nat.mul_pos d.prime_p.pos d.prime_q.pos

theorem one_lt_modulus (d : PrimeResiduosityDesc) : 1 < d.modulus := by
  have := d.seven_le_p; have := d.two_lt_q; nlinarith

instance neZero_modulus (d : PrimeResiduosityDesc) : NeZero d.modulus :=
  ⟨d.modulus_pos.ne'⟩

theorem decExp_eq (d : PrimeResiduosityDesc) :
    d.decExp = (d.p - 1) / d.r * (d.q - 1) :=
  (Nat.div_mul_right_comm d.r_dvd_p_sub_one (d.q - 1)).symm

theorem decExp_pos (d : PrimeResiduosityDesc) : 0 < d.decExp := by
  rw [d.decExp_eq]
  have hp := d.seven_le_p
  have hr_le : d.r ≤ d.p - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt d.prime_p.one_lt) d.r_dvd_p_sub_one
  have hq := d.two_lt_q
  exact Nat.mul_pos (Nat.div_pos hr_le d.prime_r.pos) (by omega)

theorem r_mul_decExp (d : PrimeResiduosityDesc) : d.r * d.decExp = d.totient := by
  rw [d.decExp_eq, ← mul_assoc, Nat.mul_div_cancel' d.r_dvd_p_sub_one]

theorem totient_eq (d : PrimeResiduosityDesc) : d.totient = d.modulus.totient := by
  rw [totient, modulus, Nat.totient_mul d.coprime_pq, Nat.totient_prime d.prime_p,
    Nat.totient_prime d.prime_q]

/-- Every valid `PrimeResiduosityDesc` admits a non-`r`-th residue `y` in `(ZMod d.modulus)ˣ`. -/
theorem exists_nonRthResidue (d : PrimeResiduosityDesc) :
    ∃ y : (ZMod d.modulus)ˣ, y ^ d.decExp ≠ 1 := by
  have : Fact d.p.Prime := ⟨d.prime_p⟩
  have : Fact d.q.Prime := ⟨d.prime_q⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod d.p)ˣ)
  have hord : orderOf g = d.p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime d.prime_p]
  let y : (ZMod d.modulus)ˣ := (unitsChineseRemainder d.coprime_pq).symm (g, 1)
  refine ⟨y, fun hy => ?_⟩
  have hy1 : ((unitsChineseRemainder d.coprime_pq) (y ^ d.decExp)).1 = 1 := by
    rw [hy, map_one, Prod.fst_one]
  rw [map_pow, MulEquiv.apply_symm_apply] at hy1
  change g ^ d.decExp = 1 at hy1
  have hdvd : d.p - 1 ∣ d.decExp := hord ▸ orderOf_dvd_of_pow_eq_one hy1
  rw [d.decExp_eq] at hdvd
  conv_lhs at hdvd => rw [← Nat.mul_div_cancel' d.r_dvd_p_sub_one, mul_comm d.r]
  have hr_le : d.r ≤ d.p - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt d.prime_p.one_lt) d.r_dvd_p_sub_one
  have hpos : 0 < (d.p - 1) / d.r := Nat.div_pos hr_le d.prime_r.pos
  have hr_dvd : d.r ∣ d.q - 1 := (Nat.mul_dvd_mul_iff_left hpos).mp hdvd
  have hr_one : d.r = 1 := Nat.Coprime.eq_one_of_dvd d.coprime_r_q_sub_one hr_dvd
  have := d.prime_r.one_lt
  omega

/-- Construct full `BenalohParams` from `d : PrimeResiduosityDesc` and any non-`r`-th residue `y`.
-/
@[expose]
def toBenalohParams (d : PrimeResiduosityDesc) (y : (ZMod d.modulus)ˣ)
    (hy : y ^ d.decExp ≠ 1) : BenalohParams :=
  BenalohParams.ofPrime d.p d.q d.r d.prime_p d.prime_q d.p_ne_q d.two_lt_q
    d.prime_r d.r_dvd_p_sub_one d.coprime_r_p_div d.coprime_r_q_sub_one y hy

end PrimeResiduosityDesc

/-! ### Non-`r`-th residues and capped rejection sampling -/

/-- The finite set of non-`r`-th residues in `(ZMod N)ˣ`. -/
@[expose] noncomputable def nonRthResidueFinset (N r : ℕ) [NeZero N] : Finset (ZMod N)ˣ :=
  open scoped Classical in
  Finset.univ.filter fun x => ¬ IsRthResidue N r x

theorem mem_nonRthResidueFinset_iff {N r : ℕ} [NeZero N] {x : (ZMod N)ˣ} :
    x ∈ nonRthResidueFinset N r ↔ ¬ IsRthResidue N r x := by
  classical
  simp only [nonRthResidueFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- There are `(d.r - 1) * d.decExp` non-`r`-th residues in `(ZMod d.modulus)ˣ`. -/
theorem card_nonRthResidueFinset (d : PrimeResiduosityDesc) :
    (nonRthResidueFinset d.modulus d.r).card = (d.r - 1) * d.decExp := by
  classical
  obtain ⟨y, hy⟩ := d.exists_nonRthResidue
  let params := d.toBenalohParams y hy
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod d.modulus)ˣ))
    (p := fun x => IsRthResidue d.modulus d.r x)
  have hrth : (Finset.univ.filter fun x : (ZMod d.modulus)ˣ =>
      IsRthResidue d.modulus d.r x).card = d.decExp := params.card_rthResidueFinset
  have huniv : (Finset.univ : Finset (ZMod d.modulus)ˣ).card = d.totient := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient, ← d.totient_eq]
  have htot : d.totient = d.r * d.decExp := d.r_mul_decExp.symm
  have hr_pos : 1 ≤ d.r := d.prime_r.pos
  have hsub : (d.r - 1) * d.decExp + d.decExp = d.r * d.decExp := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left d.decExp hr_pos)]
  have hnon : (Finset.univ.filter fun x : (ZMod d.modulus)ˣ =>
      ¬ IsRthResidue d.modulus d.r x).card = (nonRthResidueFinset d.modulus d.r).card :=
    rfl
  omega

theorem nonRthResidueFinset_nonempty (d : PrimeResiduosityDesc) :
    (nonRthResidueFinset d.modulus d.r).Nonempty := by
  rw [← Finset.card_pos, card_nonRthResidueFinset]
  exact Nat.mul_pos (by have := d.three_le_r; omega) d.decExp_pos

noncomputable instance (d : PrimeResiduosityDesc) :
    Nonempty (nonRthResidueFinset d.modulus d.r) :=
  (nonRthResidueFinset_nonempty d).to_subtype

/-- Executable test checking whether `a` represents a non-`r`-th residue modulo `N` given
decryption exponent `exp`: `0 < a < N`, `gcd(a, N) = 1`, and `a ^ exp mod N ≠ 1`. -/
@[expose] def isNonRthResidue (N exp a : ℕ) : Bool :=
  decide (0 < a) && decide (a < N) && (Nat.gcd a N == 1) && (powMod N a exp != 1)

theorem isNonRthResidue_eq_true_iff (d : PrimeResiduosityDesc) (a : ℕ) :
    isNonRthResidue d.modulus d.decExp a = true ↔
      ∃ u ∈ nonRthResidueFinset d.modulus d.r, u.val.val = a := by
  have : Fact (1 < d.modulus) := ⟨d.one_lt_modulus⟩
  obtain ⟨y, hy⟩ := d.exists_nonRthResidue
  let params := d.toBenalohParams y hy
  simp only [isNonRthResidue, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    powMod_of_ne_zero d.modulus_pos.ne', mem_nonRthResidueFinset_iff]
  constructor
  · rintro ⟨⟨⟨ha0, haN⟩, hcop⟩, hpow⟩
    have hunit : IsUnit (a : ZMod d.modulus) := (ZMod.isUnit_iff_coprime a d.modulus).mpr hcop
    let u : (ZMod d.modulus)ˣ := hunit.unit
    have hu_val : u.val.val = a := ZMod.val_natCast_of_lt haN
    refine ⟨u, ?_, hu_val⟩
    have hiff := params.isRthResidue_iff_pow_decExp_eq_one u
    change IsRthResidue d.modulus d.r u ↔ u ^ d.decExp = 1 at hiff
    rw [hiff, ← val_pow_mod_eq_one_iff u d.decExp, hu_val]
    exact hpow
  · rintro ⟨u, hnonres, rfl⟩
    have hlt : u.val.val < d.modulus := ZMod.val_lt u.val
    have hpos : 0 < u.val.val :=
      Nat.pos_of_ne_zero fun h0 => Units.ne_zero u ((ZMod.val_eq_zero u.val).mp h0)
    have hcop : Nat.gcd u.val.val d.modulus = 1 := ZMod.val_coe_unit_coprime u
    refine ⟨⟨⟨hpos, hlt⟩, hcop⟩, fun hpow => hnonres ?_⟩
    have hiff := params.isRthResidue_iff_pow_decExp_eq_one u
    change IsRthResidue d.modulus d.r u ↔ u ^ d.decExp = 1 at hiff
    rw [hiff, ← val_pow_mod_eq_one_iff u d.decExp]
    exact hpow

private def hrRejectionSpec (N exp : ℕ) : BlockRejectionSpec ℕ where
  width := (encNat N).length
  attempt w :=
    let a := BitString.binaryValue w
    if isNonRthResidue N exp a then some a else none

/-- Capped strict-PPT sampler for a non-`r`-th residue modulo `N` using `4 * (n + 1)` fair-bit
blocks of width `(encNat N).length`, falling back to `1` if all blocks reject. -/
noncomputable def sampleNonRthResidue (n N exp : ℕ) : ProbComp ℕ :=
  ProbComp.sampleBlockCapped (hrRejectionSpec N exp) 1 (4 * (n + 1))

private noncomputable def nonRthResidueLaw (d : PrimeResiduosityDesc) : PMF ℕ :=
  (PMF.uniformOfFintype (nonRthResidueFinset d.modulus d.r)).map fun u => u.val.val.val

private theorem four_mul_two_pow_size_le (d : PrimeResiduosityDesc) :
    4 * 2 ^ d.modulus.size ≤ 21 * (nonRthResidueFinset d.modulus d.r).card := by
  have h1 : 4 * 2 ^ d.modulus.size ≤ 8 * d.modulus := by
    have : 2 ^ d.modulus.size ≤ 2 * d.modulus := by have := d.modulus_pos; nat_log
    omega
  suffices h2 : 8 * d.modulus ≤ 21 * (nonRthResidueFinset d.modulus d.r).card from le_trans h1 h2
  rw [card_nonRthResidueFinset]
  suffices hmul : d.r * (8 * d.modulus) ≤ d.r * (21 * ((d.r - 1) * d.decExp)) from
    Nat.le_of_mul_le_mul_left hmul d.prime_r.pos
  have hstep : d.r * (21 * ((d.r - 1) * d.decExp)) = 21 * ((d.r - 1) * d.totient) := by
    calc d.r * (21 * ((d.r - 1) * d.decExp))
        = 21 * ((d.r - 1) * (d.r * d.decExp)) := by ring
      _ = 21 * ((d.r - 1) * d.totient) := by rw [d.r_mul_decExp]
  rw [hstep]
  change d.r * (8 * (d.p * d.q)) ≤ 21 * ((d.r - 1) * ((d.p - 1) * (d.q - 1)))
  have hpr : 6 * d.p ≤ 7 * (d.p - 1) := by have := d.seven_le_p; omega
  have hqr : 2 * d.q ≤ 3 * (d.q - 1) := by have := d.two_lt_q; omega
  have hrr : 2 * d.r ≤ 3 * (d.r - 1) := by have := d.three_le_r; omega
  have hprod :
      3 * (d.r * (8 * (d.p * d.q))) ≤ 3 * (21 * ((d.r - 1) * ((d.p - 1) * (d.q - 1)))) := by
    calc 3 * (d.r * (8 * (d.p * d.q)))
        = (2 * d.r) * ((6 * d.p) * (2 * d.q)) := by ring
      _ ≤ (3 * (d.r - 1)) * ((7 * (d.p - 1)) * (3 * (d.q - 1))) :=
        Nat.mul_le_mul hrr (Nat.mul_le_mul hpr hqr)
      _ = 3 * (21 * ((d.r - 1) * ((d.p - 1) * (d.q - 1)))) := by ring
  exact Nat.le_of_mul_le_mul_left hprod (by omega)

private theorem singleLaw_hrRejectionSpec_some_raw (d : PrimeResiduosityDesc) (a : ℕ) :
    (hrRejectionSpec d.modulus d.decExp).singleLaw (some a) =
      if isNonRthResidue d.modulus d.decExp a then
        ((2 ^ d.modulus.size : ℕ) : ℝ≥0∞)⁻¹
      else 0 := by
  let g : ℕ → Option ℕ := fun v =>
    if isNonRthResidue d.modulus d.decExp v then some v else none
  have hwidth : (hrRejectionSpec d.modulus d.decExp).width = d.modulus.size := by
    rw [hrRejectionSpec, encNat_apply, Nat.size_eq_bits_len]
  have hsingle : (hrRejectionSpec d.modulus d.decExp).singleLaw =
      (BitString.uniformList d.modulus.size).map (g ∘ BitString.binaryValue) := by
    rw [BlockRejectionSpec.singleLaw, hwidth]
    rfl
  rw [hsingle, ← PMF.map_comp, BitString.uniformList_binaryValue, PMF.map_comp,
    PMF.map_apply, tsum_fintype]
  split_ifs with ha
  · have ha_lt : a < d.modulus := by
      simp only [isNonRthResidue, Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ha.1.1.2
    rw [Finset.sum_eq_single ⟨a, lt_trans ha_lt (Nat.lt_size_self d.modulus)⟩]
    · simp [g, ha, PMF.uniformOfFintype_apply]
    · intro j _ hj
      simp only [Function.comp_apply, g]
      split_ifs <;> simp_all [Fin.ext_iff]
    · exact fun hnot => (hnot (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Function.comp_apply, g]
    split_ifs <;> simp_all

private theorem nonRthResidueLaw_apply (d : PrimeResiduosityDesc) (a : ℕ) :
    nonRthResidueLaw d a =
      if isNonRthResidue d.modulus d.decExp a then
        ((nonRthResidueFinset d.modulus d.r).card : ℝ≥0∞)⁻¹
      else 0 := by
  classical
  rw [nonRthResidueLaw, PMF.map_apply, tsum_fintype]
  split_ifs with ha
  · obtain ⟨u, hu, rfl⟩ := (isNonRthResidue_eq_true_iff d a).mp ha
    rw [Finset.sum_eq_single ⟨u, hu⟩]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_coe]
    · intro v _ hv
      simp only [PMF.uniformOfFintype_apply, Fintype.card_coe]
      split_ifs with heq
      · exfalso
        exact hv (Subtype.ext (Units.ext (ZMod.val_injective d.modulus heq.symm)))
      · rfl
    · exact fun hnot => (hnot (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with heq
    · exfalso
      subst heq
      exact ha ((isNonRthResidue_eq_true_iff d _).mpr ⟨v.val, v.property, rfl⟩)
    · rfl

private theorem acceptProb_hrRejectionSpec (d : PrimeResiduosityDesc) :
    (hrRejectionSpec d.modulus d.decExp).acceptProb =
      ((nonRthResidueFinset d.modulus d.r).card : ℝ≥0∞) /
        ((2 ^ d.modulus.size : ℕ) : ℝ≥0∞) := by
  classical
  let img := (nonRthResidueFinset d.modulus d.r).image (fun u : (ZMod d.modulus)ˣ => u.val.val)
  have hinj : Set.InjOn (fun u : (ZMod d.modulus)ˣ => u.val.val)
      (nonRthResidueFinset d.modulus d.r) :=
    fun _ _ _ _ huv => Units.ext (ZMod.val_injective d.modulus huv)
  have hsum : ∑' a, (hrRejectionSpec d.modulus d.decExp).singleLaw (some a) =
      ((nonRthResidueFinset d.modulus d.r).card : ℝ≥0∞) /
        ((2 ^ d.modulus.size : ℕ) : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := img)]
    · trans (∑ _a ∈ img, ((2 ^ d.modulus.size : ℕ) : ℝ≥0∞)⁻¹)
      · refine Finset.sum_congr rfl fun a ha => ?_
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
        have hnr : isNonRthResidue d.modulus d.decExp u.val.val = true :=
          (isNonRthResidue_eq_true_iff d _).mpr ⟨u, hu, rfl⟩
        rw [singleLaw_hrRejectionSpec_some_raw d, ite_eq_left hnr]
      · rw [Finset.sum_const, Finset.card_image_of_injOn hinj, nsmul_eq_mul, div_eq_mul_inv]
    · intro a ha
      rw [singleLaw_hrRejectionSpec_some_raw d]
      split_ifs with hnr
      · exfalso
        obtain ⟨u, hu, rfl⟩ := (isNonRthResidue_eq_true_iff d a).mp hnr
        exact ha (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
      · rfl
  exact (hrRejectionSpec d.modulus d.decExp).acceptProb_eq_tsum_some.trans hsum

private theorem singleLaw_hrRejectionSpec_some (d : PrimeResiduosityDesc) (a : ℕ) :
    (hrRejectionSpec d.modulus d.decExp).singleLaw (some a) =
      (hrRejectionSpec d.modulus d.decExp).acceptProb * nonRthResidueLaw d a := by
  rw [singleLaw_hrRejectionSpec_some_raw d, acceptProb_hrRejectionSpec d,
    nonRthResidueLaw_apply d]
  split_ifs with ha
  · have hne : ((nonRthResidueFinset d.modulus d.r).card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (nonRthResidueFinset_nonempty d).card_ne_zero
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _),
      one_mul]
  · rw [mul_zero]

private theorem rejectProb_hrRejectionSpec_le (d : PrimeResiduosityDesc) :
    (hrRejectionSpec d.modulus d.decExp).rejectProb ≤ ((17 / 21 : ℝ≥0) : ℝ≥0∞) := by
  have hfour := four_mul_two_pow_size_le d
  have hacc : ((4 / 21 : ℝ≥0) : ℝ≥0∞) ≤ (hrRejectionSpec d.modulus d.decExp).acceptProb := by
    have h421 : ((4 / 21 : ℝ≥0) : ℝ≥0∞) = 4 / 21 := by
      rw [ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
    rw [h421, acceptProb_hrRejectionSpec d,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    calc (4 / 21 : ℝ≥0∞) * ((2 ^ d.modulus.size : ℕ) : ℝ≥0∞)
        = (21 : ℝ≥0∞)⁻¹ * ((4 * 2 ^ d.modulus.size : ℕ) : ℝ≥0∞) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]; ring
      _ ≤ (21 : ℝ≥0∞)⁻¹ * ((21 * (nonRthResidueFinset d.modulus d.r).card : ℕ) : ℝ≥0∞) := by
          gcongr
      _ = ((nonRthResidueFinset d.modulus d.r).card : ℝ≥0∞) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hsub_nn : ((1 : ℝ≥0) - (4 / 21 : ℝ≥0)) = (17 / 21 : ℝ≥0) :=
    NNReal.eq (by
      have hle : (4 / 21 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
      rw [NNReal.coe_sub hle]; push_cast; norm_num)
  calc (hrRejectionSpec d.modulus d.decExp).rejectProb
      = 1 - (hrRejectionSpec d.modulus d.decExp).acceptProb :=
        (ENNReal.sub_sub_cancel ENNReal.one_ne_top
          (hrRejectionSpec d.modulus d.decExp).rejectProb_le_one).symm
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) - ((4 / 21 : ℝ≥0) : ℝ≥0∞) := tsub_le_tsub_left hacc 1
    _ = ((17 / 21 : ℝ≥0) : ℝ≥0∞) := by rw [← ENNReal.coe_sub, hsub_nn]

private theorem rejectProb_pow_four_mul_le (d : PrimeResiduosityDesc) (n : ℕ) :
    (hrRejectionSpec d.modulus d.decExp).rejectProb ^ (4 * (n + 1)) ≤
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  have hfour : ((17 / 21 : ℝ≥0) : ℝ≥0∞) ^ 4 ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_pow]
    exact ENNReal.coe_le_coe.mpr (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
  calc (hrRejectionSpec d.modulus d.decExp).rejectProb ^ (4 * (n + 1))
      ≤ ((17 / 21 : ℝ≥0) : ℝ≥0∞) ^ (4 * (n + 1)) :=
        pow_le_pow_left (rejectProb_hrRejectionSpec_le d) _
    _ = (((17 / 21 : ℝ≥0) : ℝ≥0∞) ^ 4) ^ (n + 1) := pow_mul _ 4 (n + 1)
    _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (n + 1) := pow_le_pow_left hfour (n + 1)
    _ = ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by rw [← ENNReal.coe_pow, one_div_pow]

private theorem closeTo_sampleNonRthResidue (d : PrimeResiduosityDesc) (n : ℕ) :
    CloseTo (ProbComp.eval (sampleNonRthResidue n d.modulus d.decExp)) (nonRthResidueLaw d)
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  rw [sampleNonRthResidue, ProbComp.eval_sampleBlockCapped]
  exact ((hrRejectionSpec d.modulus d.decExp).closeTo_runCapped
    (singleLaw_hrRejectionSpec_some d) 1 (4 * (n + 1))).mono (rejectProb_pow_four_mul_le d n)

/-- At security parameter `n`, `sampleNonRthResidue` fails to output a valid non-`r`-th residue with
probability at most `1 / 2 ^ (n + 1)`. -/
theorem toOuterMeasure_not_isNonRthResidue_le (d : PrimeResiduosityDesc) (n : ℕ) :
    (ProbComp.eval (sampleNonRthResidue n d.modulus d.decExp)).toOuterMeasure
      {a | isNonRthResidue d.modulus d.decExp a = false} ≤
        ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  have hclose := closeTo_sampleNonRthResidue d n
    {a | isNonRthResidue d.modulus d.decExp a = false}
  have htarget0 : (nonRthResidueLaw d).toOuterMeasure
      {a | isNonRthResidue d.modulus d.decExp a = false} = 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
    intro a
    simp [Set.indicator, nonRthResidueLaw_apply d]
  simpa only [htarget0, zero_add] using hclose

/-! ### Word-level Benaloh encryption scheme -/

/-- Encoded Benaloh public key `(N, (r, y))` with `N` and `r` framed. -/
@[expose] def publicKey (N r y : ℕ) : List Bool :=
  encProd encNat (encProd encNat encNat) (N, (r, y))

/-- Encoded Benaloh secret key `((N, r), (exp, y))`. -/
@[expose] def secretKey (N r exp y : ℕ) : List Bool :=
  encProd (encProd encNat encNat) (encProd encNat encNat) ((N, r), (exp, y))

/-- Read the modulus `N` from an encoded Benaloh public key `pk`. -/
@[expose] def pkModulus (pk : List Bool) : ℕ :=
  ofBits (undelimit pk)

/-- Read the plaintext block size `r` from an encoded Benaloh public key `pk`. -/
@[expose] def pkBlockSize (pk : List Bool) : ℕ :=
  ofBits (undelimit (dropDelimited pk))

/-- Read the public base `y` from an encoded Benaloh public key `pk`. -/
@[expose] def pkBase (pk : List Bool) : ℕ :=
  ofBits (dropDelimited (dropDelimited pk))

@[simp] theorem pkModulus_publicKey (N r y : ℕ) : pkModulus (publicKey N r y) = N := by
  simp only [pkModulus, publicKey, undelimit_encProd, ofBits_encNat]

@[simp] theorem pkBlockSize_publicKey (N r y : ℕ) : pkBlockSize (publicKey N r y) = r := by
  simp only [pkBlockSize, publicKey, dropDelimited_encProd, undelimit_encProd, ofBits_encNat]

@[simp] theorem pkBase_publicKey (N r y : ℕ) : pkBase (publicKey N r y) = y := by
  simp only [pkBase, publicKey, dropDelimited_encProd, ofBits_encNat]

/-- Read the modulus `N` from an encoded Benaloh secret key `sk`. -/
@[expose] def skModulus (sk : List Bool) : ℕ :=
  ofBits (undelimit (undelimit sk))

/-- Read the plaintext block size `r` from an encoded Benaloh secret key `sk`. -/
@[expose] def skBlockSize (sk : List Bool) : ℕ :=
  ofBits (dropDelimited (undelimit sk))

/-- Read the decryption exponent `exp` from an encoded Benaloh secret key `sk`. -/
@[expose] def skDecExp (sk : List Bool) : ℕ :=
  ofBits (undelimit (dropDelimited sk))

/-- Read the public base `y` from an encoded Benaloh secret key `sk`. -/
@[expose] def skBase (sk : List Bool) : ℕ :=
  ofBits (dropDelimited (dropDelimited sk))

@[simp] theorem skModulus_secretKey (N r exp y : ℕ) : skModulus (secretKey N r exp y) = N := by
  simp only [skModulus, secretKey, undelimit_encProd, ofBits_encNat]

@[simp] theorem skBlockSize_secretKey (N r exp y : ℕ) :
    skBlockSize (secretKey N r exp y) = r := by
  simp only [skBlockSize, secretKey, undelimit_encProd, dropDelimited_encProd, ofBits_encNat]

@[simp] theorem skDecExp_secretKey (N r exp y : ℕ) : skDecExp (secretKey N r exp y) = exp := by
  simp only [skDecExp, secretKey, dropDelimited_encProd, undelimit_encProd, ofBits_encNat]

@[simp] theorem skBase_secretKey (N r exp y : ℕ) : skBase (secretKey N r exp y) = y := by
  simp only [skBase, secretKey, dropDelimited_encProd, ofBits_encNat]

/-- **Benaloh key generation** over a descriptor sampler `gen`: draw `d ← gen n`, sample a
non-`r`-th residue `y` via `sampleNonRthResidue`, and return `(publicKey N r y, sk)`. -/
noncomputable def keyGen (gen : ℕ → ProbComp PrimeResiduosityDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d ← gen n
  let y ← sampleNonRthResidue n d.modulus d.decExp
  return (publicKey d.modulus d.r y, secretKey d.modulus d.r d.decExp y)

/-- **Benaloh encryption** of plaintext `m : ℕ` under public key `pk`: draw `u < N` from `n + |N|`
fair coins via `ProbComp.sampleModNat`, replace non-units with `1` (`unitOrOne N u`), and output
`encNat (y ^ m * (unitOrOne N u) ^ r mod N)`. -/
noncomputable def encryptMsg (n : ℕ) (pk : List Bool) (m : ℕ) : ProbComp (List Bool) := do
  let N := pkModulus pk
  let r := pkBlockSize pk
  let y := pkBase pk
  let u ← ProbComp.sampleModNat (n + (encNat N).length) N
  return encNat (powMod N y m * powMod N (unitOrOne N u) r % N)

/-- Evaluation law of `encryptMsg` in terms of `ProbComp.sampleModNat` and `unitOrOne`. -/
theorem eval_encryptMsg (n : ℕ) (pk : List Bool) (m : ℕ) :
    ProbComp.eval (encryptMsg n pk m) =
      (ProbComp.eval (ProbComp.sampleModNat (n + (encNat (pkModulus pk)).length)
        (pkModulus pk))).map
        (fun u => encNat (powMod (pkModulus pk) (pkBase pk) m *
          powMod (pkModulus pk) (unitOrOne (pkModulus pk) u) (pkBlockSize pk) %
            pkModulus pk)) := by
  ext c
  simp only [encryptMsg, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_apply, PMF.bind_apply,
    PMF.pure_apply, mul_ite, mul_one, mul_zero]
  refine tsum_congr fun a => ?_
  split_ifs <;> rfl

/-- Challenge-pair admissibility for `Encryption.INDCPAOn`: both messages lie strictly below the
plaintext block size `r = pkBlockSize pk`. -/
@[expose] def validMessages (_n : ℕ) (pk : List Bool) (m₀ m₁ : ℕ) : Bool :=
  decide (m₀ < pkBlockSize pk ∧ m₁ < pkBlockSize pk)

/-- Bounded discrete-log Benaloh decryption on naturals (`List.finRange r`). -/
@[expose] def decryptNat (N r exp y c : ℕ) : Option ℕ :=
  let base := powMod N y exp
  let target := powMod N c exp
  ((List.finRange r).find? fun m => decide (powMod N base m.val = target)).map Fin.val

/-- **Benaloh decryption** on encoded secret key `sk` and ciphertext `ct` via bounded search over
`List.finRange (skBlockSize sk)`. Decryption efficiency is not certified here (tracked in
`#5293`). -/
@[expose] def decrypt (sk ct : List Bool) : Option ℕ :=
  decryptNat (skModulus sk) (skBlockSize sk) (skDecExp sk) (skBase sk) (ofBits ct)

/-- Homomorphic ciphertext addition: multiply two ciphertexts modulo `N = pkModulus pk`. -/
@[expose] def mulCiphertexts (pk ct₁ ct₂ : List Bool) : List Bool :=
  encNat (ofBits ct₁ * ofBits ct₂ % pkModulus pk)

/-- Ideal uniform non-`r`-th residue public-key distribution parameterized by `setup`. -/
@[expose] noncomputable def publicKeyLaw (setup : ℕ → PMF PrimeResiduosityDesc) (n : ℕ) :
    PMF (List Bool) := do
  let d ← setup n
  let y ← PMF.uniformOfFintype (nonRthResidueFinset d.modulus d.r)
  return publicKey d.modulus d.r y.val.val.val

/-! ### Efficiency certificates -/

attribute [local fun_prop]
  computableInPolyTime_powMod isPPTOn_sampleModNat computableInPolyTime_unitOrOne

/-- `isNonRthResidue` is computable in polynomial time on binary naturals. -/
theorem computableInPolyTime_isNonRthResidue {α : Type} {input : α ↪ List Bool}
    {N exp a : α → ℕ} (hN : ComputableInPolyTime N input encNat)
    (hexp : ComputableInPolyTime exp input encNat)
    (ha : ComputableInPolyTime a input encNat) :
    ComputableInPolyTime (fun x => isNonRthResidue (N x) (exp x) (a x)) input encBool := by
  have _ : ComputableInPolyTime (fun x => Nat.gcd (a x) (N x)) input encNat := .binary_gcd' ha hN
  realize_ppt [isNonRthResidue]

attribute [local fun_prop] computableInPolyTime_isNonRthResidue

/-- `sampleNonRthResidue` is uniformly strict PPT for unary `n` and binary `N, exp`. -/
theorem isPPTOn_sampleNonRthResidue {α : Type} {input : α ↪ List Bool}
    {n N exp : α → ℕ} (hn : ComputableInPolyTime n input encUnary)
    (hN : ComputableInPolyTime N input encNat)
    (hexp : ComputableInPolyTime exp input encNat) :
    IsPPTOn input encNat (fun x => sampleNonRthResidue (n x) (N x) (exp x)) := by
  refine isPPTOn_sampleBlockCapped (by realize_ppt) (by realize_ppt [hrRejectionSpec]) ?_
    (.const 1)
  exact ComputableInPolyTime.ite (by realize_ppt)
    ((ComputableInPolyTime.optionSome encNat).comp (by realize_ppt)) (.const none)

attribute [local fun_prop] isPPTOn_sampleNonRthResidue

theorem computableInPolyTime_publicKey {α : Type} {input : α ↪ List Bool}
    {N r y : α → ℕ} (hN : ComputableInPolyTime N input encNat)
    (hr : ComputableInPolyTime r input encNat) (hy : ComputableInPolyTime y input encNat) :
    ComputableInPolyTime (fun x => publicKey (N x) (r x) (y x)) input encBits := by
  realize_ppt [publicKey]

attribute [local fun_prop] computableInPolyTime_publicKey

/-- `keyGen gen` is uniformly strict PPT whenever `gen` is. -/
theorem isPPTOn_keyGen {gen : ℕ → ProbComp PrimeResiduosityDesc}
    (hgen : IsPPTOn encUnary PrimeResiduosityDesc.encPrimeResiduosityDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen gen) := by
  have hd : ComputableInPolyTime PrimeResiduosityDesc.toTriple
      PrimeResiduosityDesc.encPrimeResiduosityDesc (encProd encNat (encProd encNat encNat)) :=
    .of_eq fun _ => rfl
  have _ : ComputableInPolyTime PrimeResiduosityDesc.p
      PrimeResiduosityDesc.encPrimeResiduosityDesc encNat := hd.fst'
  have _ : ComputableInPolyTime PrimeResiduosityDesc.q
      PrimeResiduosityDesc.encPrimeResiduosityDesc encNat := hd.snd'.fst'
  have _ : ComputableInPolyTime PrimeResiduosityDesc.r
      PrimeResiduosityDesc.encPrimeResiduosityDesc encNat := hd.snd'.snd'
  have _ : ComputableInPolyTime PrimeResiduosityDesc.modulus
      PrimeResiduosityDesc.encPrimeResiduosityDesc encNat := by
    realize_ppt [PrimeResiduosityDesc.modulus]
  have _ : ComputableInPolyTime PrimeResiduosityDesc.decExp
      PrimeResiduosityDesc.encPrimeResiduosityDesc encNat := by
    realize_ppt [PrimeResiduosityDesc.decExp, PrimeResiduosityDesc.totient]
  realize_ppt [keyGen, publicKey, secretKey]

/-- `encryptMsg` is uniformly strict PPT on `(1ⁿ, pk, m)`. -/
@[program_certificate]
theorem isPPTOn_encryptMsg :
    IsPPTOn (encKeyedInput encNat) encBits (fun ⟨n, pk, m⟩ => encryptMsg n pk m) := by
  realize_ppt [encryptMsg, pkModulus, pkBlockSize, pkBase]

/-- `validMessages` is computable in polynomial time. -/
theorem computableInPolyTime_validMessages :
    ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => validMessages n pk m₀ m₁)
      (Encryption.encChallengePairInput encNat) encBool := by
  realize_ppt [validMessages, pkBlockSize]

/-- `mulCiphertexts` is computable in polynomial time. -/
theorem computableInPolyTime_mulCiphertexts :
    ComputableInPolyTime
      (fun ⟨pk, ct₁, ct₂⟩ => mulCiphertexts pk ct₁ ct₂)
      (encProd encBits (encProd encBits encBits)) encBits := by
  realize_ppt [mulCiphertexts, pkModulus]

/-! ### Key-law closeness, decryption correctness, and homomorphism -/

/-- `(ProbComp.eval (keyGen gen n)).map Prod.fst` is within `1 / 2 ^ (n + 1)` statistical
distance of `publicKeyLaw (fun k => ProbComp.eval (gen k)) n`. -/
theorem closeTo_keyGen_publicKeyLaw (gen : ℕ → ProbComp PrimeResiduosityDesc) (n : ℕ) :
    CloseTo ((ProbComp.eval (keyGen gen n)).map Prod.fst)
      (publicKeyLaw (fun k => ProbComp.eval (gen k)) n) ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  simp only [keyGen, publicKeyLaw, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map]
  refine CloseTo.bind_right _ fun d _ => ?_
  have hmap := (closeTo_sampleNonRthResidue d n).map
    (fun y : ℕ => publicKey d.modulus d.r y)
  have hlaw_eq :
      (do
        let y ← PMF.uniformOfFintype (nonRthResidueFinset d.modulus d.r)
        pure (publicKey d.modulus d.r y.val.val.val)) =
      (nonRthResidueLaw d).map (fun y : ℕ => publicKey d.modulus d.r y) := by
    ext pk
    rw [nonRthResidueLaw, PMF.map_comp, PMF.map_apply]
    change ((PMF.uniformOfFintype (nonRthResidueFinset d.modulus d.r)).bind
      (fun y => PMF.pure (publicKey d.modulus d.r y.val.val.val))) pk = _
    rw [PMF.bind_apply]
    simp only [PMF.pure_apply, Function.comp_apply, mul_ite, mul_one, mul_zero]
    refine tsum_congr fun a => ?_
    by_cases h : pk = publicKey d.modulus d.r a.val.val.val <;> simp only [h, ↓reduceIte]
  change CloseTo ((ProbComp.eval (sampleNonRthResidue n d.modulus d.decExp)).map
      (fun y : ℕ => publicKey d.modulus d.r y)) _ _
  rw [hlaw_eq]
  exact hmap

private theorem decryptNat_eq_decryptRaw (d : PrimeResiduosityDesc) (y c : (ZMod d.modulus)ˣ) :
    decryptNat d.modulus d.r d.decExp y.val.val c.val.val =
      decryptRaw y d.r d.decExp c := by
  have hne : d.modulus ≠ 0 := d.modulus_pos.ne'
  have hlt (a e : ℕ) : powMod d.modulus a e < d.modulus := by
    rw [powMod_of_ne_zero hne]
    exact Nat.mod_lt _ d.modulus_pos
  have hpred :
      (fun m : Fin d.r =>
        decide (powMod d.modulus (powMod d.modulus y.val.val d.decExp) m.val =
          powMod d.modulus c.val.val d.decExp)) =
      (fun m : Fin d.r => decide ((y ^ d.decExp) ^ m.val = c ^ d.decExp)) := by
    funext m
    rw [decide_eq_decide, Units.ext_iff,
      ← ZMod.val_natCast_of_lt (hlt (powMod d.modulus y.val.val d.decExp) m.val),
      ← ZMod.val_natCast_of_lt (hlt c.val.val d.decExp)]
    simp only [(ZMod.val_injective d.modulus).eq_iff, natCast_powMod hne,
      ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]
  simp only [decryptNat, decryptRaw, hpred]

/-- Deterministic decryption correctness whenever `y` passes `isNonRthResidue` and `m < d.r`. -/
theorem decrypt_encryptMsg_of_isNonRthResidue (d : PrimeResiduosityDesc) {y : ℕ}
    (hy : isNonRthResidue d.modulus d.decExp y = true) {n m : ℕ} (hm : m < d.r)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encryptMsg n (publicKey d.modulus d.r y) m)).support) :
    decrypt (secretKey d.modulus d.r d.decExp y) ct = some m := by
  obtain ⟨yu, hyu_mem, hyu_val⟩ := (isNonRthResidue_eq_true_iff d y).mp hy
  have hyu_pow : yu ^ d.decExp ≠ 1 := by
    obtain ⟨y0, hy0⟩ := d.exists_nonRthResidue
    have hiff := (d.toBenalohParams y0 hy0).isRthResidue_iff_pow_decExp_eq_one yu
    change IsRthResidue d.modulus d.r yu ↔ yu ^ d.decExp = 1 at hiff
    exact hiff.not.mp (mem_nonRthResidueFinset_iff.mp hyu_mem)
  let params := d.toBenalohParams yu hyu_pow
  supp_cases hct [encryptMsg] with ⟨u, _, rfl⟩
  simp only [pkModulus_publicKey, pkBlockSize_publicKey, pkBase_publicKey, decrypt,
    skModulus_secretKey, skBlockSize_secretKey, skDecExp_secretKey, skBase_secretKey,
    ofBits_encNat]
  let uu : (ZMod d.modulus)ˣ := ZMod.unitOfCoprime (unitOrOne d.modulus u) (coprime_unitOrOne _ _)
  let c : (ZMod d.modulus)ˣ := Benaloh.encrypt params.y params.r m uu
  have hc_val : c.val.val =
      powMod d.modulus y m * powMod d.modulus (unitOrOne d.modulus u) d.r % d.modulus := by
    change (Benaloh.encrypt yu d.r m uu).val.val = _
    have hz : ((Benaloh.encrypt yu d.r m uu).val : ZMod d.modulus) =
        ((powMod d.modulus y m *
          powMod d.modulus (unitOrOne d.modulus u) d.r % d.modulus : ℕ) : ZMod d.modulus) := by
      simp only [Benaloh.encrypt, Units.val_mul, Units.val_pow_eq_pow_val, ZMod.natCast_mod,
        Nat.cast_mul, natCast_powMod d.modulus_pos.ne', ← hyu_val, ZMod.natCast_zmod_val,
        uu, ZMod.coe_unitOfCoprime]
    simpa only [ZMod.val_natCast, Nat.mod_mod] using congrArg ZMod.val hz
  rw [← hc_val, ← hyu_val, decryptNat_eq_decryptRaw d yu c]
  exact params.decrypt_encrypt hm uu

private theorem toOuterMeasure_bad_keyGen_le (gen : ℕ → ProbComp PrimeResiduosityDesc) (n : ℕ) :
    (ProbComp.eval (keyGen gen n)).toOuterMeasure
      {keys | ¬ ∃ d ∈ (ProbComp.eval (gen n)).support, ∃ y : ℕ,
        isNonRthResidue d.modulus d.decExp y = true ∧
        keys = (publicKey d.modulus d.r y, secretKey d.modulus d.r d.decExp y)} ≤
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  let bad : Set (List Bool × List Bool) :=
    {keys | ¬ ∃ d ∈ (ProbComp.eval (gen n)).support, ∃ y : ℕ,
      isNonRthResidue d.modulus d.decExp y = true ∧
      keys = (publicKey d.modulus d.r y, secretKey d.modulus d.r d.decExp y)}
  have hper {d : PrimeResiduosityDesc} (hd : d ∈ (ProbComp.eval (gen n)).support) :
      ((ProbComp.eval (sampleNonRthResidue n d.modulus d.decExp)).bind fun y =>
        PMF.pure (publicKey d.modulus d.r y, secretKey d.modulus d.r d.decExp y)).toOuterMeasure
        bad ≤ ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
    refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add _ _
      {y | isNonRthResidue d.modulus d.decExp y = false} bad 0 ?_).trans ?_
    · intro y _ hy_not
      have hy : isNonRthResidue d.modulus d.decExp y = true :=
        Bool.eq_true_of_not_eq_false hy_not
      rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (fun hbad => hbad ⟨d, hd, y, hy, rfl⟩)]
    · rw [add_zero]
      exact toOuterMeasure_not_isNonRthResidue_le d n
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.toOuterMeasure_bind_apply]
  calc
    ∑' d, (ProbComp.eval (gen n)) d *
        ((ProbComp.eval (sampleNonRthResidue n d.modulus d.decExp)).bind fun y =>
          PMF.pure (publicKey d.modulus d.r y, secretKey d.modulus d.r d.decExp y)).toOuterMeasure
          bad
      ≤ ∑' d, (ProbComp.eval (gen n)) d * ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
        refine tsum_le_tsum fun d => ?_
        by_cases hd : d ∈ (ProbComp.eval (gen n)).support
        · exact mul_le_mul_of_nonneg_left (hper hd) zero_le
        · have hz : ProbComp.eval (gen n) d = 0 := (PMF.apply_eq_zero_iff _ d).mpr hd
          simp only [hz, zero_mul, le_rfl]
    _ = ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Statistical round-trip decryption correctness under `keyGen gen`. -/
theorem closeTo_decrypt_encryptMsg_keyGen (gen : ℕ → ProbComp PrimeResiduosityDesc) (n m : ℕ)
    (hm : ∀ d ∈ (ProbComp.eval (gen n)).support, m < d.r) :
    CloseTo
      (ProbComp.eval (do
        let keys ← keyGen gen n
        let ct ← encryptMsg n keys.1 m
        return decrypt keys.2 ct))
      (PMF.pure (some m)) ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  let bad : Set (List Bool × List Bool) :=
    {keys | ¬ ∃ d ∈ (ProbComp.eval (gen n)).support, ∃ y : ℕ,
      isNonRthResidue d.modulus d.decExp y = true ∧
      keys = (publicKey d.modulus d.r y, secretKey d.modulus d.r d.decExp y)}
  rw [ProbComp.eval_bind, closeTo_pure_iff]
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add
    (ProbComp.eval (keyGen gen n))
    (fun keys => ProbComp.eval (do let ct ← encryptMsg n keys.1 m; return decrypt keys.2 ct))
    bad {some m}ᶜ 0 ?_).trans ?_
  · rintro keys _ hnotbad
    simp only [bad, Set.mem_ofPred_eq, not_not] at hnotbad
    obtain ⟨d, hd, y, hy, rfl⟩ := hnotbad
    rw [nonpos_iff_eq_zero, PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
    intro out
    by_cases hout : out ∈ ({some m}ᶜ : Set (Option ℕ))
    · rw [Set.indicator_of_mem hout, PMF.apply_eq_zero_iff]
      intro hmem
      supp_cases hmem with ⟨ct, hct, rfl⟩
      exact hout (decrypt_encryptMsg_of_isNonRthResidue d hy (hm d hd) hct)
    · exact Set.indicator_of_notMem hout _
  · rw [add_zero]
    exact toOuterMeasure_bad_keyGen_le gen n

private theorem decryptNat_eq_decryptRaw_of_cast (d : PrimeResiduosityDesc) {y : ℕ}
    {yu : (ZMod d.modulus)ˣ} (hyu : yu.val.val = y) {c : ℕ} {cu : (ZMod d.modulus)ˣ}
    (hcu : (c : ZMod d.modulus) = cu.val) :
    decryptNat d.modulus d.r d.decExp y c = decryptRaw yu d.r d.decExp cu := by
  have hne : d.modulus ≠ 0 := d.modulus_pos.ne'
  have hpow : powMod d.modulus c d.decExp = powMod d.modulus cu.val.val d.decExp := by
    have hz : ((powMod d.modulus c d.decExp : ℕ) : ZMod d.modulus) =
        ((powMod d.modulus cu.val.val d.decExp : ℕ) : ZMod d.modulus) := by
      rw [natCast_powMod hne, natCast_powMod hne, hcu, ZMod.natCast_zmod_val]
    simpa only [powMod_of_ne_zero hne, ZMod.val_natCast, Nat.mod_mod] using congrArg ZMod.val hz
  simp only [decryptNat, hpow, ← hyu]
  exact decryptNat_eq_decryptRaw d yu cu

/-- Additive homomorphism modulo `d.r` for `mulCiphertexts`: multiplying any two ciphertexts
decrypting to `m₁` and `m₂` yields a ciphertext decrypting to `(m₁ + m₂) % d.r`. -/
theorem decrypt_mulCiphertexts (d : PrimeResiduosityDesc) {y : ℕ}
    (hy : isNonRthResidue d.modulus d.decExp y = true) {ct₁ ct₂ : List Bool} {m₁ m₂ : ℕ}
    (hdec₁ : decrypt (secretKey d.modulus d.r d.decExp y) ct₁ = some m₁)
    (hdec₂ : decrypt (secretKey d.modulus d.r d.decExp y) ct₂ = some m₂) :
    decrypt (secretKey d.modulus d.r d.decExp y)
      (mulCiphertexts (publicKey d.modulus d.r y) ct₁ ct₂) = some ((m₁ + m₂) % d.r) := by
  obtain ⟨yu, hyu_mem, hyu_val⟩ := (isNonRthResidue_eq_true_iff d y).mp hy
  have hyu_pow : yu ^ d.decExp ≠ 1 := by
    obtain ⟨y0, hy0⟩ := d.exists_nonRthResidue
    have hiff := (d.toBenalohParams y0 hy0).isRthResidue_iff_pow_decExp_eq_one yu
    change IsRthResidue d.modulus d.r yu ↔ yu ^ d.decExp = 1 at hiff
    exact hiff.not.mp (mem_nonRthResidueFinset_iff.mp hyu_mem)
  let params := d.toBenalohParams yu hyu_pow
  have hcop {ct : List Bool} {m : ℕ}
      (hdec : decrypt (secretKey d.modulus d.r d.decExp y) ct = some m) :
      (ofBits ct).Coprime d.modulus := by
    rw [decrypt, skModulus_secretKey, skBlockSize_secretKey, skDecExp_secretKey,
      skBase_secretKey] at hdec
    simp only [decryptNat, Option.map_eq_some_iff] at hdec
    obtain ⟨mf, hfind, _⟩ := hdec
    have heq := List.find?_some hfind
    simp only [decide_eq_true_eq] at heq
    have hz := congrArg (Nat.cast : ℕ → ZMod d.modulus) heq
    simp only [natCast_powMod d.modulus_pos.ne', ← hyu_val, ZMod.natCast_zmod_val,
      ← Units.val_pow_eq_pow_val] at hz
    have hu : IsUnit ((ofBits ct : ZMod d.modulus) ^ d.decExp) := hz ▸ Units.isUnit _
    exact (ZMod.isUnit_iff_coprime _ _).mp ((isUnit_pow_iff d.decExp_pos.ne').mp hu)
  let u₁ : (ZMod d.modulus)ˣ := ZMod.unitOfCoprime (ofBits ct₁) (hcop hdec₁)
  let u₂ : (ZMod d.modulus)ˣ := ZMod.unitOfCoprime (ofBits ct₂) (hcop hdec₂)
  have h1 : params.decrypt u₁ = some m₁ := by
    change decryptRaw yu d.r d.decExp u₁ = some m₁
    rw [← decryptNat_eq_decryptRaw_of_cast d hyu_val (ZMod.coe_unitOfCoprime _ _).symm]
    simpa only [decrypt, skModulus_secretKey, skBlockSize_secretKey, skDecExp_secretKey,
      skBase_secretKey] using hdec₁
  have h2 : params.decrypt u₂ = some m₂ := by
    change decryptRaw yu d.r d.decExp u₂ = some m₂
    rw [← decryptNat_eq_decryptRaw_of_cast d hyu_val (ZMod.coe_unitOfCoprime _ _).symm]
    simpa only [decrypt, skModulus_secretKey, skBlockSize_secretKey, skDecExp_secretKey,
      skBase_secretKey] using hdec₂
  have hmul : (((ofBits ct₁ * ofBits ct₂) % d.modulus : ℕ) : ZMod d.modulus) =
      ((u₁ * u₂ : (ZMod d.modulus)ˣ) : ZMod d.modulus) := by
    rw [ZMod.natCast_mod, Nat.cast_mul, Units.val_mul,
      ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
  simp only [decrypt, mulCiphertexts, pkModulus_publicKey, skModulus_secretKey,
    skBlockSize_secretKey, skDecExp_secretKey, skBase_secretKey, ofBits_encNat]
  rw [decryptNat_eq_decryptRaw_of_cast d hyu_val hmul]
  exact params.decrypt_mul h1 h2

end Cslib.Crypto.Benaloh
