/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.Factoring
public import CslibFrontier.Crypto.Computational.OkamotoUchiyama.KeyGen
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
import CslibFrontier.Crypto.Computational.Factoring.ResiduosityReduction
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Foundations.NumberTheory.Primality.EulerLiars
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Cryptographic Security Steps for Okamoto–Uchiyama under `PSubgroupHard`

This module defines the library's novel `p`-subgroup indistinguishability assumption
`PSubgroupHard` over `N = p ^ 2 * q` (comparing a uniform element of `⟨h⟩` against a uniform
element of `⟨g⟩` for uniform valid bases `g ∈ validBaseUnits d.p d.q` and `h = g ^ N`), proves
that the Jacobi symbol `(x / N)` has identical distribution in both games
(`map_jacobiSym_pSubgroupReal_eq_ideal`), shows that `PSubgroupHard` implies
`ModulusFactoringHard` on the induced `p ^ 2 * q` modulus distribution
(`PSubgroupHard.modulusFactoringHard`), and proves an IND-CPA security step for
`(keyGenFromModulus gen, encrypt)` on `validMessages` under `PSubgroupHard`
(`PSubgroupHard.indcpaOn`).

## Main definitions

* `Cslib.Crypto.OkamotoUchiyama.PSubgroupChallenge`,
  `Cslib.Crypto.OkamotoUchiyama.encPSubgroupChallenge`,
  `Cslib.Crypto.OkamotoUchiyama.pSubgroupChallengeOf`: `p`-subgroup challenge record, its
  `enc_structure` bitstring encoding, and constructor.
* `Cslib.Crypto.OkamotoUchiyama.pSubgroupRealGame`,
  `Cslib.Crypto.OkamotoUchiyama.pSubgroupIdealGame`,
  `Cslib.Crypto.OkamotoUchiyama.PSubgroupHard`: the real (`⟨h⟩`) and ideal (`⟨g⟩`) subgroup
  games and the novel `p`-subgroup indistinguishability assumption.
* `Cslib.Crypto.OkamotoUchiyama.extractPrimeP`, `Cslib.Crypto.OkamotoUchiyama.psEulerTest`,
  `Cslib.Crypto.OkamotoUchiyama.factorToPS`: explicit uniform strict-PPT reduction from factoring
  `N = p ^ 2 * q` to `PSubgroupHard`.
* `Cslib.Crypto.OkamotoUchiyama.ouDistinguisher`: explicit uniform strict-PPT reduction from
  IND-CPA distinguishing against `(keyGenFromModulus gen, encrypt)` to `PSubgroupHard`.

## Main results

* `Cslib.Crypto.OkamotoUchiyama.map_jacobiSym_pSubgroupReal_eq_ideal`: the Jacobi symbol
  `jacobiSym x N` has the exact same distribution on `⟨h⟩` and `⟨g⟩` for every modulus `d` and
  valid base `g`.
* `Cslib.Crypto.OkamotoUchiyama.extractPrimeP_eq_p`: `extractPrimeP` recovers `d.p` from any
  nontrivial factorization of `modulus d.p d.q`.
* `Cslib.Crypto.OkamotoUchiyama.isPPTOn_factorToPS`,
  `Cslib.Crypto.OkamotoUchiyama.succProbability_modulusFactoringGame_le_two_mul_advantage`,
  `Cslib.Crypto.OkamotoUchiyama.PSubgroupHard.modulusFactoringHard`: PPT certificate, concrete
  bound, and asymptotic factoring-hardness step under `PSubgroupHard`.
* `Cslib.Crypto.OkamotoUchiyama.isPPTOn_ouDistinguisher`,
  `Cslib.Crypto.OkamotoUchiyama.advantage_ouGameOn_le_pSubgroup`,
  `Cslib.Crypto.OkamotoUchiyama.PSubgroupHard.indcpaOn`: PPT certificate, concrete advantage bound,
  and asymptotic IND-CPA security step for Okamoto–Uchiyama encryption under `PSubgroupHard`.

## References

* Tatsuaki Okamoto and Shigenori Uchiyama, *A new public-key cryptosystem as secure as factoring*,
  EUROCRYPT 1998 (background motivation for the `p`-subgroup assumption; `PSubgroupHard` is novel to
  this library and no source locator is claimed).
-/

open scoped ENNReal NNReal Cslib.Probability.PMF Cslib.Crypto.Encryption
open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

public section

namespace Cslib.Crypto.OkamotoUchiyama

private lemma modulus_one_lt (d : ModulusDesc) : 1 < modulus d.p d.q := by
  have hp := d.two_lt_p
  have hq := d.two_lt_q
  unfold modulus
  nlinarith

/-! ### The `p`-Subgroup Indistinguishability Assumption -/

/-- A challenge instance `(N, g, h, x)` for the `p`-subgroup indistinguishability game. -/
structure PSubgroupChallenge where
  /-- The public modulus `N = p ^ 2 * q`. -/
  nMod : ℕ
  /-- The valid unit generator `g` modulo `N`. -/
  baseG : ℕ
  /-- The subgroup generator `h = g ^ N mod N`. -/
  baseH : ℕ
  /-- The challenge element `x ∈ ⟨g⟩ ≤ (ZMod N)ˣ`. -/
  elemX : ℕ
  deriving DecidableEq, Repr

/-- Bitstring encoding of `PSubgroupChallenge` as `(nMod, baseG, baseH, elemX)`. -/
enc_structure encPSubgroupChallenge : PSubgroupChallenge where
  nMod : encNat,
  baseG : encNat,
  baseH : encNat,
  elemX : encNat

/-- Extract the serialized public key `(N, g, h)` from a `p`-subgroup challenge. -/
@[expose] def PSubgroupChallenge.toPublicKey (c : PSubgroupChallenge) : List Bool :=
  publicKeyOf c.nMod c.baseG c.baseH

/-- Construct a `PSubgroupChallenge` from a modulus description, valid base `g`, and unit `x`. -/
@[expose] noncomputable def pSubgroupChallengeOf (d : ModulusDesc) (g : validBaseUnits d.p d.q)
    (x : (ZMod (modulus d.p d.q))ˣ) : PSubgroupChallenge where
  nMod := modulus d.p d.q
  baseG := (g.val.val : ZMod (modulus d.p d.q)).val
  baseH := ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val
  elemX := (x.val : ZMod (modulus d.p d.q)).val

/-- The real `p`-subgroup game, where `x` is sampled uniformly from the subgroup `⟨h⟩`. -/
@[expose] noncomputable def pSubgroupRealGame (setup : ℕ → PMF ModulusDesc)
    (D : ℕ → PSubgroupChallenge → ProbComp Bool) (n : ℕ) : Game := do
  let d ← setup n
  let g ← PMF.uniformOfFintype (validBaseUnits d.p d.q)
  let x ← PMF.uniformOfFintype (Subgroup.zpowers (publicHUnit d.p d.q g.val))
  ProbComp.eval (D n (pSubgroupChallengeOf d g x.val))

/-- The ideal `p`-subgroup game, where `x` is sampled uniformly from the cyclic subgroup `⟨g⟩`. -/
@[expose] noncomputable def pSubgroupIdealGame (setup : ℕ → PMF ModulusDesc)
    (D : ℕ → PSubgroupChallenge → ProbComp Bool) (n : ℕ) : Game := do
  let d ← setup n
  let g ← PMF.uniformOfFintype (validBaseUnits d.p d.q)
  let x ← PMF.uniformOfFintype (Subgroup.zpowers g.val)
  ProbComp.eval (D n (pSubgroupChallengeOf d g x.val))

/-- The `p`-subgroup indistinguishability assumption for an Okamoto–Uchiyama modulus generator.

This computational assumption is novel to this library; no local cited source in `references.bib`
states this exact `(N, g, h, x)` distinguishing game over an arbitrary `setup : ℕ → PMF ModulusDesc`
law. Motivated by the informal `p`-subgroup problem of Okamoto and Uchiyama (EUROCRYPT 1998), it
asserts that no uniform strict-PPT distinguisher can distinguish a uniform element of `⟨h⟩`
(`h = g ^ N`) from a uniform element of the ambient cyclic subgroup `⟨g⟩` given `(N, g, h)` for
uniform valid bases `g ∈ validBaseUnits d.p d.q`.

Relation and plausibility: `PSubgroupHard` implies `ModulusFactoringHard` on the induced
`p ^ 2 * q` modulus distribution (`PSubgroupHard.modulusFactoringHard`). For hard modulus
generators with large primes (such as balanced `n`-bit primes), `⟨h⟩ ≤ ⟨g⟩` has index dividing
`N = p ^ 2 * q` (exactly `p` whenever `gcd(N, (p - 1) * (q - 1)) = 1`), so `⟨h⟩` and `⟨g⟩` have
identical `ℓ`-primary structure for every prime `ℓ ∉ {p, q}`—and in particular identical Jacobi
symbol distribution `jacobiSym x N` (`map_jacobiSym_pSubgroupReal_eq_ideal`)—leaving no known
polynomial-time distinguisher without factoring `N`. -/
@[expose] def PSubgroupHard (setup : ℕ → PMF ModulusDesc) : Prop :=
  ∀ D : ℕ → PSubgroupChallenge → ProbComp Bool,
    IsPPTOn (encProd encUnary encPSubgroupChallenge) encBool (fun p => D p.1 p.2) →
    Negligible fun n =>
      Game.advantage (pSubgroupRealGame setup D n) (pSubgroupIdealGame setup D n)

/-! ### Jacobi-Symbol Invariance between `⟨h⟩` and `⟨g⟩` -/

private theorem modulus_odd (d : ModulusDesc) : Odd (modulus d.p d.q) := by
  have hp : Odd d.p := d.prime_p.odd_of_ne_two (by have := d.two_lt_p; omega)
  have hq : Odd d.q := d.prime_q.odd_of_ne_two (by have := d.two_lt_q; omega)
  exact (hp.pow).mul hq

private theorem map_jacobiSymUnit_zpowers (d : ModulusDesc) (u : (ZMod (modulus d.p d.q))ˣ) :
    (PMF.uniformOfFintype (Subgroup.zpowers u)).map
        (fun x => ZMod.jacobiSymUnit (modulus d.p d.q) x.val) =
      if ZMod.jacobiSymUnit (modulus d.p d.q) u = 1 then PMF.pure 1
      else PMF.uniformOfFintype ℤˣ := by
  let χ : Subgroup.zpowers u →* ℤˣ :=
    (ZMod.jacobiSymUnit (modulus d.p d.q)).comp (Subgroup.zpowers u).subtype
  change (PMF.uniformOfFintype (Subgroup.zpowers u)).map χ = _
  split_ifs with h1
  · have hconst : ∀ x : Subgroup.zpowers u, χ x = 1 := by
      intro x
      rcases Subgroup.mem_zpowers_iff.mp x.property with ⟨k, hk⟩
      change ZMod.jacobiSymUnit (modulus d.p d.q) x.val = 1
      rw [← hk, map_zpow, h1, one_zpow]
    rw [show (⇑χ : Subgroup.zpowers u → ℤˣ) = Function.const _ 1 from funext hconst]
    exact PMF.map_const _ _
  · have hneg : ZMod.jacobiSymUnit (modulus d.p d.q) u = -1 := by
      rcases Int.units_eq_one_or (ZMod.jacobiSymUnit (modulus d.p d.q) u) with h | h
      · exact False.elim (h1 h)
      · exact h
    have hsurj : Function.Surjective χ := fun z => by
      rcases Int.units_eq_one_or z with rfl | rfl
      · exact ⟨1, map_one χ⟩
      · exact ⟨⟨u, Subgroup.mem_zpowers u⟩, hneg⟩
    exact Probability.PMF.uniformOfFintype_map_monoidHom χ hsurj

/-- The Jacobi symbol `(x / N)` has the exact same distribution on `⟨h⟩` and on `⟨g⟩` for every
modulus `d : ModulusDesc` and valid base `g : validBaseUnits d.p d.q`. -/
theorem map_jacobiSym_pSubgroupReal_eq_ideal (d : ModulusDesc) (g : validBaseUnits d.p d.q) :
    (PMF.uniformOfFintype (Subgroup.zpowers (publicHUnit d.p d.q g.val))).map
        (fun x => jacobiSym ((x.val.val : ZMod (modulus d.p d.q)).val : ℤ) (modulus d.p d.q)) =
      (PMF.uniformOfFintype (Subgroup.zpowers g.val)).map
        (fun x => jacobiSym ((x.val.val : ZMod (modulus d.p d.q)).val : ℤ) (modulus d.p d.q)) := by
  have hodd : Odd (modulus d.p d.q) := modulus_odd d
  have hh : ZMod.jacobiSymUnit (modulus d.p d.q) (publicHUnit d.p d.q g.val) =
      ZMod.jacobiSymUnit (modulus d.p d.q) g.val := by
    rw [publicHUnit, map_pow]
    rcases Int.units_eq_one_or (ZMod.jacobiSymUnit (modulus d.p d.q) g.val) with h | h
    · rw [h, one_pow]
    · rw [h, hodd.neg_one_pow]
  have hreal : (fun x : Subgroup.zpowers (publicHUnit d.p d.q g.val) =>
      jacobiSym ((x.val.val : ZMod (modulus d.p d.q)).val : ℤ) (modulus d.p d.q)) =
      (fun z : ℤˣ => (z : ℤ)) ∘ (fun x => ZMod.jacobiSymUnit (modulus d.p d.q) x.val) :=
    funext fun x => (ZMod.val_jacobiSymUnit (modulus d.p d.q) x.val).symm
  have hideal : (fun x : Subgroup.zpowers g.val =>
      jacobiSym ((x.val.val : ZMod (modulus d.p d.q)).val : ℤ) (modulus d.p d.q)) =
      (fun z : ℤˣ => (z : ℤ)) ∘ (fun x => ZMod.jacobiSymUnit (modulus d.p d.q) x.val) :=
    funext fun x => (ZMod.val_jacobiSymUnit (modulus d.p d.q) x.val).symm
  rw [hreal, hideal, ← PMF.map_comp, ← PMF.map_comp, map_jacobiSymUnit_zpowers,
    map_jacobiSymUnit_zpowers, hh]

/-! ### Reduction from Factoring `N = p ^ 2 * q` to `PSubgroupHard` -/

/-- Recover the prime factor `p` from any nontrivial factorization `a * b = p ^ 2 * q`. -/
@[expose] def extractPrimeP (a b : ℕ) : ℕ :=
  let g := Nat.gcd a b
  if 1 < g then g else if a.sqrt ^ 2 = a then a.sqrt else b.sqrt

private theorem prime_sqrt_sq_ne {q : ℕ} (hq : q.Prime) : q.sqrt ^ 2 ≠ q := by
  intro h
  have hdvd : q.sqrt ∣ q := ⟨q.sqrt, by linarith [sq q.sqrt]⟩
  rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq'
  · rw [h1, one_pow] at h
    exact hq.ne_one h.symm
  · rw [hq'] at h
    nlinarith [hq.two_le]

private theorem factor_cases_modulusDesc (d : ModulusDesc) {a b : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hab : a * b = modulus d.p d.q) :
    (a = d.p ∧ b = d.p * d.q) ∨ (a = d.p * d.q ∧ b = d.p) ∨
      (a = d.p ^ 2 ∧ b = d.q) ∨ (a = d.q ∧ b = d.p ^ 2) := by
  have hadvd : a ∣ d.p ^ 2 * d.q := ⟨b, hab.symm⟩
  rcases Nat.dvd_mul.mp hadvd with ⟨u, v, hu, hv, rfl⟩
  rcases (Nat.dvd_prime_pow d.prime_p).mp hu with ⟨i, hi, rfl⟩
  rcases (Nat.dvd_prime d.prime_q).mp hv with rfl | rfl
  · interval_cases i
    · simp at ha
    · refine Or.inl ⟨by ring, ?_⟩
      have hmul : d.p * b = d.p * (d.p * d.q) := by
        calc d.p * b = d.p ^ 1 * 1 * b := by ring
          _ = modulus d.p d.q := hab
          _ = d.p * (d.p * d.q) := by unfold modulus; ring
      exact Nat.eq_of_mul_eq_mul_left d.prime_p.pos hmul
    · refine Or.inr (Or.inr (Or.inl ⟨by ring, ?_⟩))
      have hmul : d.p ^ 2 * b = d.p ^ 2 * d.q := by
        calc d.p ^ 2 * b = d.p ^ 2 * 1 * b := by ring
          _ = modulus d.p d.q := hab
          _ = d.p ^ 2 * d.q := rfl
      exact Nat.eq_of_mul_eq_mul_left (pow_pos d.prime_p.pos 2) hmul
  · interval_cases i
    · refine Or.inr (Or.inr (Or.inr ⟨by ring, ?_⟩))
      have hmul : d.q * b = d.q * d.p ^ 2 := by
        calc d.q * b = d.p ^ 0 * d.q * b := by ring
          _ = modulus d.p d.q := hab
          _ = d.q * d.p ^ 2 := by unfold modulus; ring
      exact Nat.eq_of_mul_eq_mul_left d.prime_q.pos hmul
    · refine Or.inr (Or.inl ⟨by ring, ?_⟩)
      have hmul : d.p * d.q * b = d.p * d.q * d.p := by
        calc d.p * d.q * b = d.p ^ 1 * d.q * b := by ring
          _ = modulus d.p d.q := hab
          _ = d.p * d.q * d.p := by unfold modulus; ring
      exact Nat.eq_of_mul_eq_mul_left (mul_pos d.prime_p.pos d.prime_q.pos) hmul
    · exfalso
      have hmul : d.p ^ 2 * d.q * b = d.p ^ 2 * d.q * 1 := by
        calc d.p ^ 2 * d.q * b = modulus d.p d.q := hab
          _ = d.p ^ 2 * d.q * 1 := by unfold modulus; ring
      have hb1 := Nat.eq_of_mul_eq_mul_left
        (mul_pos (pow_pos d.prime_p.pos 2) d.prime_q.pos) hmul
      omega

/-- Any nontrivial factorization `(a, b)` of `modulus d.p d.q` yields `extractPrimeP a b = d.p`. -/
theorem extractPrimeP_eq_p (d : ModulusDesc) {a b : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hab : a * b = modulus d.p d.q) :
    extractPrimeP a b = d.p := by
  have hsq : (d.p ^ 2).sqrt = d.p := by simpa only [sq] using Nat.sqrt_eq d.p
  rcases factor_cases_modulusDesc d ha hb hab with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hg : Nat.gcd d.p (d.p * d.q) = d.p := Nat.gcd_eq_left (dvd_mul_right d.p d.q)
    simp only [extractPrimeP, hg, d.prime_p.one_lt, ↓reduceIte]
  · have hg : Nat.gcd (d.p * d.q) d.p = d.p := Nat.gcd_eq_right (dvd_mul_right d.p d.q)
    simp only [extractPrimeP, hg, d.prime_p.one_lt, ↓reduceIte]
  · have hg : Nat.gcd (d.p ^ 2) d.q = 1 := (modulus_coprime_parts d).gcd_eq_one
    simp only [extractPrimeP, hg, lt_irrefl, ↓reduceIte, hsq]
  · have hg : Nat.gcd d.q (d.p ^ 2) = 1 := (modulus_coprime_parts d).symm.gcd_eq_one
    simp only [extractPrimeP, hg, lt_irrefl, ↓reduceIte, prime_sqrt_sq_ne d.prime_q, hsq]

/-- Decision test checking whether `(a, b)` factors `N` and `x ^ (p - 1) ≡ 1 (mod p ^ 2)`. -/
@[expose] def psEulerTest (N x a b : ℕ) : Bool :=
  decide (1 < a ∧ 1 < b ∧ a * b = N ∧
    powMod (extractPrimeP a b ^ 2) x (extractPrimeP a b - 1) = 1)

/-- Reduction turning a factoring algorithm `F` into a `p`-subgroup distinguisher. -/
@[expose] noncomputable def factorToPS (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ)
    (c : PSubgroupChallenge) : ProbComp Bool := do
  let ab ← F n c.nMod
  return psEulerTest c.nMod c.elemX ab.1 ab.2

attribute [local fun_prop] computableInPolyTime_powMod ComputableInPolyTime.binary_sqrt'

/-- `factorToPS F` is uniform strict PPT whenever `F` is uniform strict PPT. -/
theorem isPPTOn_factorToPS {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat) (fun p => F p.1 p.2)) :
    IsPPTOn (encProd encUnary encPSubgroupChallenge) encBool
      (fun p => factorToPS F p.1 p.2) := by
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) (encProd encNat encNat) encNat :=
    ComputableInPolyTime.binary_gcd' (.fst _ _) (.snd _ _)
  have hsq : ∀ m : ℕ, m ^ 2 = m * m := sq
  unfold factorToPS
  simp only [psEulerTest, extractPrimeP, hsq]
  realize_ppt

private theorem psEulerTest_eq_decide (d : ModulusDesc) (u : (ZMod (modulus d.p d.q))ˣ)
    (a b : ℕ) :
    psEulerTest (modulus d.p d.q) (u.val : ZMod (modulus d.p d.q)).val a b =
      decide (1 < a ∧ 1 < b ∧ a * b = modulus d.p d.q ∧ validBaseLeftHom d u = 1) := by
  unfold psEulerTest
  simp only [decide_eq_decide]
  refine and_congr_right fun ha => and_congr_right fun hb => and_congr_right fun hab => ?_
  rw [extractPrimeP_eq_p d ha hb hab, powMod_psq_eq_one_iff d.prime_p.one_lt,
    ← map_natCast (reducePSq d.p d.q), ZMod.natCast_zmod_val, reducePSq_pow_eq_one_iff]

private theorem reducePSq_zpowers_pow_sub_one (d : ModulusDesc) (g : validBaseUnits d.p d.q)
    (x : Subgroup.zpowers (publicHUnit d.p d.q g.val)) :
    (reducePSq d.p d.q x.val.val) ^ (d.p - 1) = 1 := by
  have : Fact d.p.Prime := ⟨d.prime_p⟩
  have hg_not_dvd : ¬ d.p ∣ (g.val.val : ZMod (modulus d.p d.q)).val := fun hdvd =>
    d.prime_p.not_dvd_one ((ZMod.val_coe_unit_coprime g.val).gcd_eq_one ▸
      Nat.dvd_gcd hdvd ⟨d.p * d.q, by unfold modulus; ring⟩)
  obtain ⟨m, hm⟩ := (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers.mpr x.property
  have hred : reducePSq d.p d.q x.val.val =
      (reducePSq d.p d.q (publicH d.p d.q g.val)) ^ m := by
    rw [← hm, Units.val_pow_eq_pow_val, map_pow]
    rfl
  rw [hred, ← pow_mul, mul_comm, pow_mul, reducePSq_publicH_pow_sub_one d.prime_q.pos hg_not_dvd,
    one_pow]

private theorem pSubgroupRealGame_factorToPS (setup : ℕ → PMF ModulusDesc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    pSubgroupRealGame setup (factorToPS F) n =
      modulusFactoringGame (fun k => (setup k).map fun d => modulus d.p d.q) F n := by
  simp only [pSubgroupRealGame, factorToPS, modulusFactoringGame, pSubgroupChallengeOf, pmf_norm,
    psEulerTest_eq_decide]
  refine congrArg (PMF.bind (setup n)) (funext fun d => ?_)
  have hx : ∀ (g : validBaseUnits d.p d.q) (x : Subgroup.zpowers (publicHUnit d.p d.q g.val)),
      validBaseLeftHom d x.val = 1 :=
    fun g x => (reducePSq_pow_eq_one_iff d x.val).mp (reducePSq_zpowers_pow_sub_one d g x)
  simp only [hx, and_true, PMF.bind_const]

private theorem two_mul_card_filter_validBaseLeftHom_eq_one_le (d : ModulusDesc)
    (g : validBaseUnits d.p d.q) :
    2 * (Finset.univ.filter fun x : Subgroup.zpowers g.val =>
      validBaseLeftHom d x.val = 1).card ≤ Fintype.card (Subgroup.zpowers g.val) := by
  set K : Subgroup (Subgroup.zpowers g.val) :=
    ((validBaseLeftHom d).comp (Subgroup.zpowers g.val).subtype).ker
  have hcard : (Finset.univ.filter fun x : Subgroup.zpowers g.val =>
      validBaseLeftHom d x.val = 1).card = Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype _ fun _ => by simp [K, MonoidHom.mem_ker]).symm
  have hg_nmem : (⟨g.val, Subgroup.mem_zpowers g.val⟩ : Subgroup.zpowers g.val) ∉ K :=
    (reducePSq_pow_eq_one_iff d g.val).not.mp (Finset.mem_filter.mp g.property).2
  have hne_one : K.index ≠ 1 :=
    fun h1 => hg_nmem ((Subgroup.index_eq_one.mp h1).symm ▸ trivial)
  have htwo_le : 2 ≤ K.index := by
    have hpos : 0 < K.index := Subgroup.index_pos
    omega
  rw [hcard, ← Nat.card_eq_fintype_card, ← K.card_mul_index, mul_comm 2]
  exact Nat.mul_le_mul_left _ htwo_le

/-- The factoring success probability of `F` is at most twice the `p`-subgroup distinguishing
advantage of `factorToPS F`. -/
theorem succProbability_modulusFactoringGame_le_two_mul_advantage
    (setup : ℕ → PMF ModulusDesc) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    Game.succProbability
        (modulusFactoringGame (fun k => (setup k).map fun d => modulus d.p d.q) F n) ≤
      2 * Game.advantage (pSubgroupRealGame setup (factorToPS F) n)
        (pSubgroupIdealGame setup (factorToPS F) n) := by
  let dgSetup : ℕ → PMF (Σ d : ModulusDesc, validBaseUnits d.p d.q) := fun k =>
    (setup k).bind fun d => (PMF.uniformOfFintype (validBaseUnits d.p d.q)).map fun g => ⟨d, g⟩
  have hmod : (fun k => (dgSetup k).map fun dg => modulus dg.1.p dg.1.q) =
      (fun k => (setup k).map fun d => modulus d.p d.q) := by
    funext k
    simp only [dgSetup, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, PMF.bind_const]
  have hideal : pSubgroupIdealGame setup (factorToPS F) n =
      (dgSetup n).bind fun dg =>
        (PMF.uniformOfFintype (Subgroup.zpowers dg.2.val)).bind fun x =>
          (ProbComp.eval (F n (modulus dg.1.p dg.1.q))).bind fun ab =>
            PMF.pure (psEulerTest (modulus dg.1.p dg.1.q)
              (x.val.val : ZMod (modulus dg.1.p dg.1.q)).val ab.1 ab.2) := by
    simp only [pSubgroupIdealGame, factorToPS, pSubgroupChallengeOf, dgSetup, pmf_norm]
  have h2 : 2 * Game.succProbability (pSubgroupIdealGame setup (factorToPS F) n) ≤
      Game.succProbability
        (modulusFactoringGame (fun k => (setup k).map fun d => modulus d.p d.q) F n) := by
    rw [hideal, ← hmod]
    exact two_mul_succProbability_uniform_factorTest_le dgSetup
      (fun dg => modulus dg.1.p dg.1.q) F n _
      (fun dg x => validBaseLeftHom dg.1 x.val = 1)
      (fun dg _ x ab => psEulerTest_eq_decide dg.1 x.val ab.1 ab.2)
      (fun dg _ => two_mul_card_filter_validBaseLeftHom_eq_one_le dg.1 dg.2)
  rw [← pSubgroupRealGame_factorToPS setup F n] at h2 ⊢
  exact Game.succProbability_le_two_mul_advantage h2

/-- Step toward factoring hardness from the novel `p`-subgroup indistinguishability assumption
(tracked in #5293): if `PSubgroupHard setup` holds, then factoring the induced modulus distribution
`N = p ^ 2 * q` is hard for all uniform strict-PPT factoring algorithms. -/
theorem PSubgroupHard.modulusFactoringHard {setup : ℕ → PMF ModulusDesc}
    (h : PSubgroupHard setup) :
    ModulusFactoringHard fun n => (setup n).map fun d => modulus d.p d.q := by
  intro F hF
  have hneg := h (factorToPS F) (isPPTOn_factorToPS hF)
  negligible using succProbability_modulusFactoringGame_le_two_mul_advantage setup F

/-! ### Reduction from IND-CPA Security of Okamoto–Uchiyama to `PSubgroupHard` -/

/-- Distinguisher turning an IND-CPA adversary into a `p`-subgroup distinguisher for `bit`. -/
@[expose] noncomputable def ouDistinguisher (adversary : Encryption.AdversaryOf ℕ) (bit : Bool)
    (n : ℕ) (c : PSubgroupChallenge) : ProbComp Bool := do
  let choice ← adversary.choose n c.toPublicKey
  if validMessages n c.toPublicKey choice.msg₀ choice.msg₁ then
    let m := if bit then choice.msg₁ else choice.msg₀
    let ct := encNat ((powMod c.nMod c.baseG m * c.elemX) % c.nMod)
    adversary.guess n choice.state ct
  else
    return false

/-- `ouDistinguisher adversary bit` is uniform strict PPT whenever `adversary` is. -/
theorem isPPTOn_ouDistinguisher {adversary : Encryption.AdversaryOf ℕ}
    (hadv : adversary.IsPPT encNat) (bit : Bool) :
    IsPPTOn (encProd encUnary encPSubgroupChallenge) encBool
      (fun p => ouDistinguisher adversary bit p.1 p.2) := by
  have _ : ComputableInPolyTime (fun (n, pk, m₀, m₁) => validMessages n pk m₀ m₁)
      (Encryption.encChallengePairInput encNat) encBool :=
    computableInPolyTime_validMessages
  dsimp only [ouDistinguisher, PSubgroupChallenge.toPublicKey, publicKeyOf]
  cases bit <;> realize_ppt

/-- Raising an element `u` of a finite group to a shifted uniform exponent `r + 1` (`r : ZMod N`)
changes the advantage of any continuation from uniform over `Subgroup.zpowers u` by at most
`orderOf u / N`. -/
private theorem advantage_bind_pow_zpowers_le {G : Type*} [Group G] [Fintype G]
    (u : G) (N : ℕ) [NeZero N] (k : G → Game) :
    Game.advantage ((PMF.uniformOfFintype (ZMod N)).bind fun r => k (u ^ (r.val + 1)))
      ((PMF.uniformOfFintype (Subgroup.zpowers u)).bind fun x => k x.val) ≤
      (orderOf u : ℝ≥0) / N := by
  classical
  let m := orderOf u
  have : NeZero m := ⟨(orderOf_pos u).ne'⟩
  let f : ZMod m → Subgroup.zpowers u := fun a =>
    ⟨u ^ a.val, Subgroup.mem_zpowers_iff.mpr ⟨a.val, zpow_natCast u a.val⟩⟩
  let e : ZMod m ≃ Subgroup.zpowers u :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun a b hab => ZMod.val_injective m (pow_injOn_Iio_orderOf (ZMod.val_lt a) (ZMod.val_lt b)
        (congrArg Subtype.val hab)), by rw [ZMod.card, Fintype.card_zpowers]⟩)
  have hlhs : ((PMF.uniformOfFintype (ZMod N)).bind fun r => k (u ^ (r.val + 1))) =
      ((PMF.uniformOfFintype (Fin N)).map fun i : Fin N => (i.val : ZMod m)).bind
        fun a => k ((e a).val * u) := by
    rw [← Probability.PMF.uniformOfFintype_fin_bind N (fun r => k (u ^ (r + 1))), PMF.bind_map]
    refine congrArg _ (funext fun i => congrArg k ?_)
    simp only [e, Equiv.ofBijective_apply, f, ZMod.val_natCast, pow_succ]
    rw [pow_mod_orderOf u i.val]
  have hrhs : ((PMF.uniformOfFintype (Subgroup.zpowers u)).bind fun x => k x.val) =
      (PMF.uniformOfFintype (ZMod m)).bind fun a => k ((e a).val * u) := by
    relabel_uniform ((Equiv.mulRight ⟨u, Subgroup.mem_zpowers u⟩).symm.trans e.symm) with a
    simp
  rw [← NNReal.coe_le_coe, Game.advantage_eq_nnDist, coe_nnDist, hlhs, hrhs]
  exact (PMF.dist_bind_le _ _ _).trans (by
    simpa only [NNReal.coe_div, NNReal.coe_natCast] using
      Probability.PMF.dist_map_natCast_uniformOfFintype_le_div N m)

private lemma powMod_unit_val (d : ModulusDesc) (u : (ZMod (modulus d.p d.q))ˣ) (r : ℕ) :
    powMod (modulus d.p d.q) (u.val : ZMod (modulus d.p d.q)).val r =
      ((u ^ r).val : ZMod (modulus d.p d.q)).val := by
  let N := modulus d.p d.q
  have hN_pos : 0 < N := modulus_pos d.prime_p.pos d.prime_q.pos
  have : NeZero N := ⟨hN_pos.ne'⟩
  have : Fact (1 < N) := ⟨modulus_one_lt d⟩
  rw [powMod_of_ne_zero hN_pos.ne', ← ZMod.val_natCast_of_lt (Nat.mod_lt _ hN_pos),
    ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]

private lemma mul_powMod_unit_val (d : ModulusDesc) (u x : (ZMod (modulus d.p d.q))ˣ) (m : ℕ) :
    (powMod (modulus d.p d.q) (u.val : ZMod (modulus d.p d.q)).val m *
      (x.val : ZMod (modulus d.p d.q)).val) % modulus d.p d.q =
      ((u ^ m * x).val : ZMod (modulus d.p d.q)).val := by
  let N := modulus d.p d.q
  have hN_pos : 0 < N := modulus_pos d.prime_p.pos d.prime_q.pos
  have : NeZero N := ⟨hN_pos.ne'⟩
  have : Fact (1 < N) := ⟨modulus_one_lt d⟩
  rw [powMod_of_ne_zero hN_pos.ne']
  have hlt_mod :
      (((u.val : ZMod N).val ^ m % N) * (x.val : ZMod N).val) % N < N := Nat.mod_lt _ hN_pos
  rw [← ZMod.val_natCast_of_lt hlt_mod, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
    Nat.cast_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.val_mul,
    Units.val_pow_eq_pow_val]

private theorem advantage_encrypt_subgroup_le (d : ModulusDesc) (g : validBaseUnits d.p d.q)
    {n : ℕ} (hsize : n ≤ d.p.size) (adversary : Encryption.AdversaryOf ℕ) (state : List Bool)
    (m : ℕ) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat (modulus d.p d.q)).length)
        (modulus d.p d.q - 1))).bind fun rRaw =>
          ProbComp.eval (adversary.guess n state (encNat
            ((powMod (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val m *
              powMod (modulus d.p d.q) ((publicHUnit d.p d.q g.val).val :
                ZMod (modulus d.p d.q)).val (rRaw + 1)) % modulus d.p d.q))))
      ((PMF.uniformOfFintype (Subgroup.zpowers (publicHUnit d.p d.q g.val))).bind fun x =>
          ProbComp.eval (adversary.guess n state (encNat
            ((powMod (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val m *
              (x.val.val : ZMod (modulus d.p d.q)).val) % modulus d.p d.q)))) ≤
      3 / 2 ^ n := by
  let N := modulus d.p d.q
  let M := N - 1
  let u := publicHUnit d.p d.q g.val
  let kU : (ZMod N)ˣ → Game := fun x => ProbComp.eval (adversary.guess n state
    (encNat ((powMod N (g.val.val : ZMod N).val m * (x.val : ZMod N).val) % N)))
  have hMpos : 0 < M := Nat.sub_pos_of_lt (modulus_one_lt d)
  have : NeZero M := ⟨hMpos.ne'⟩
  have : Fact d.p.Prime := ⟨d.prime_p⟩
  have : Fact d.q.Prime := ⟨d.prime_q⟩
  have hord : orderOf u ≤ (d.p - 1) * (d.q - 1) :=
    Nat.le_of_dvd (mul_pos (Nat.sub_pos_of_lt d.prime_p.one_lt)
      (Nat.sub_pos_of_lt d.prime_q.one_lt)) (orderOf_publicHUnit_dvd d.ne_pq g.val)
  have h2p : 2 ^ n ≤ 2 * d.p :=
    (Nat.pow_le_pow_right two_pos hsize).trans <| by
      have hpos : 0 < d.p.size := Nat.size_pos.mpr d.prime_p.pos
      rw [← Nat.sub_add_cancel hpos, pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.lt_size.mp (by omega))
  have hsample : (M : ℝ≥0) / 2 ^ (n + (encNat N).length) ≤ (1 : ℝ≥0) / 2 ^ n := by
    rw [encNat_apply, Nat.size_eq_bits_len, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, pow_add, mul_comm ((2 : ℝ≥0) ^ n)]
    gcongr
    exact_mod_cast (Nat.sub_le N 1).trans (Nat.lt_size_self N).le
  have hbound : (orderOf u : ℝ≥0) / M ≤ 2 / 2 ^ n := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hMpos) (by positivity)]
    have hmul : (d.p - 1) * (d.q - 1) * (2 * d.p) ≤ 2 * (d.p ^ 2 * d.q - 1) := by
      zify [d.prime_p.one_le, d.prime_q.one_le, modulus_pos d.prime_p.pos d.prime_q.pos]
      nlinarith [d.two_lt_p, d.two_lt_q]
    exact_mod_cast (Nat.mul_le_mul hord h2p).trans hmul
  simp_rw [powMod_unit_val d (publicHUnit d.p d.q g.val)]
  refine (Game.advantage_triangle _
    ((PMF.uniformOfFintype (ZMod M)).bind fun r => kU (u ^ (r.val + 1))) _).trans ?_
  refine (add_le_add ((Probability.PMF.uniformOfFintype_fin_bind M (fun r => kU (u ^ (r + 1))) ▸
    Game.advantage_bind_sampleModNat_fin_le (n + (encNat N).length) M
      (fun r => kU (u ^ (r + 1)))).trans hsample)
    ((advantage_bind_pow_zpowers_le u M kU).trans hbound)).trans_eq (by ring)

private theorem pSubgroupIdealGame_ouDistinguisher_inner (d : ModulusDesc)
    (g : validBaseUnits d.p d.q) (adversary : Encryption.AdversaryOf ℕ) (n : ℕ) (b : Bool) :
    ((PMF.uniformOfFintype (Subgroup.zpowers g.val)).bind fun x =>
      (ProbComp.eval (adversary.choose n (pSubgroupChallengeOf d g x.val).toPublicKey)).bind
        fun choice =>
          ProbComp.eval (if validMessages n (pSubgroupChallengeOf d g x.val).toPublicKey
              choice.msg₀ choice.msg₁ then
            let m := if b then choice.msg₁ else choice.msg₀
            adversary.guess n choice.state
              (encNat ((powMod (pSubgroupChallengeOf d g x.val).nMod
                (pSubgroupChallengeOf d g x.val).baseG m *
                (pSubgroupChallengeOf d g x.val).elemX) %
                (pSubgroupChallengeOf d g x.val).nMod))
          else
            return false)) =
    (ProbComp.eval (adversary.choose n
      (publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
        ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val))).bind fun choice =>
      if validMessages n
          (publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
            ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val)
          choice.msg₀ choice.msg₁ then
        ((PMF.uniformOfFintype (Subgroup.zpowers g.val)).map
          fun y : Subgroup.zpowers g.val =>
            encNat (y.val.val : ZMod (modulus d.p d.q)).val).bind fun ct =>
          ProbComp.eval (adversary.guess n choice.state ct)
      else
        PMF.pure false := by
  have hpk : ∀ x : Subgroup.zpowers g.val,
      (pSubgroupChallengeOf d g x.val).toPublicKey =
        publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
          ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val := fun _ => rfl
  simp_rw [hpk]
  pmf_swap with choice
  by_cases hvalid : validMessages n
      (publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
        ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val)
      choice.msg₀ choice.msg₁ = true
  · let m := if b then choice.msg₁ else choice.msg₀
    let gMem : Subgroup.zpowers g.val := ⟨g.val, Subgroup.mem_zpowers g.val⟩
    simp only [hvalid, ↓reduceIte, pSubgroupChallengeOf]
    simp_rw [show (if b = true then choice.msg₁ else choice.msg₀) = m from rfl]
    simp_rw [mul_powMod_unit_val d g.val _ m]
    rw [PMF.bind_map]
    relabel_uniform (Equiv.mulLeft (gMem ^ m)) with x
  · simp only [Bool.eq_false_iff.mpr hvalid, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.bind_const]

private theorem pSubgroupIdealGame_ouDistinguisher_indep (setup : ℕ → PMF ModulusDesc)
    (adversary : Encryption.AdversaryOf ℕ) (n : ℕ) :
    pSubgroupIdealGame setup (ouDistinguisher adversary false) n =
      pSubgroupIdealGame setup (ouDistinguisher adversary true) n := by
  simp only [pSubgroupIdealGame, ouDistinguisher, ProbComp.eval_bind, PMF.monad_bind_eq_bind]
  refine congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun g => ?_))
  exact (pSubgroupIdealGame_ouDistinguisher_inner d g adversary n false).trans
    (pSubgroupIdealGame_ouDistinguisher_inner d g adversary n true).symm

private theorem advantage_publicKeyGameOn_pSubgroupReal_le
    {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size)
    (adversary : Encryption.AdversaryOf ℕ) (bit : Bool) :
    Game.advantage
      (Encryption.publicKeyGameOn validMessages (publicKeyLaw (fun k => ProbComp.eval (gen k)) n)
        encrypt adversary bit n)
      (pSubgroupRealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary bit) n) ≤
      3 / 2 ^ n := by
  simp only [Encryption.publicKeyGameOn, publicKeyLaw, encrypt, pSubgroupRealGame, ouDistinguisher,
    pSubgroupChallengeOf, PSubgroupChallenge.toPublicKey, publicKeyOf, undelimit_encProd,
    dropDelimited_encProd, ofBits_encNat, pmf_norm]
  peel_binds d g
  simp_rw [show powMod (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
      (modulus d.p d.q) =
      ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val from powMod_unit_val d g.val _]
  rw [PMF.bind_comm (PMF.uniformOfFintype (Subgroup.zpowers (publicHUnit d.p d.q g.val)))]
  peel_binds choice
  by_cases hv : validMessages n (encProd encNat (encProd encNat encNat)
      (modulus d.p d.q, (g.val.val : ZMod (modulus d.p d.q)).val,
        ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val))
      choice.msg₀ choice.msg₁ = true
  · simp only [hv, ↓reduceIte]
    exact advantage_encrypt_subgroup_le d g (hsize d d_mem) adversary choice.state _
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const,
      Game.advantage_self, zero_le]

/-- Concrete IND-CPA advantage bound for Okamoto–Uchiyama encryption in terms of the `p`-subgroup
distinguishing advantages on challenge bits `false` and `true`. -/
theorem advantage_ouGameOn_le_pSubgroup {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size)
    (adversary : Encryption.AdversaryOf ℕ) :
    Encryption.advantage
        (Encryption.gameOn validMessages (keyGenFromModulus gen) encrypt adversary) n ≤
      Game.advantage
        (pSubgroupRealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary false) n)
        (pSubgroupIdealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary false) n) +
      Game.advantage
        (pSubgroupRealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary true) n)
        (pSubgroupIdealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary true) n) +
      7 / (2 : ℝ≥0) ^ n := by
  let G := fun b => Encryption.publicKeyGameOn validMessages
    ((ProbComp.eval (keyGenFromModulus gen n)).map Prod.fst) encrypt adversary b n
  let H := fun b => Encryption.publicKeyGameOn validMessages
    (publicKeyLaw (fun k => ProbComp.eval (gen k)) n) encrypt adversary b n
  let R := fun b =>
    pSubgroupRealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary b) n
  let I := fun b =>
    pSubgroupIdealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary b) n
  have hGH (b : Bool) : Game.advantage (G b) (H b) ≤ 1 / 2 ^ (n + 1) :=
    Game.advantage_bind_le_of_closeTo (closeTo_keyGenFromModulus_publicKeyLaw gen n) _
  have hHR (b : Bool) : Game.advantage (H b) (R b) ≤ 3 / 2 ^ n :=
    advantage_publicKeyGameOn_pSubgroupReal_le hsize adversary b
  have hRI : Game.advantage (I false) (R true) = Game.advantage (R true) (I true) := by
    dsimp only [I]
    rw [pSubgroupIdealGame_ouDistinguisher_indep _ adversary n, Game.advantage_comm]
  unfold Encryption.advantage
  rw [Encryption.eval_gameOn_eq_publicKeyGameOn, Encryption.eval_gameOn_eq_publicKeyGameOn]
  have hbound : Game.advantage (G false) (G true) ≤
      1 / (2 : ℝ≥0) ^ (n + 1) + 3 / 2 ^ n + Game.advantage (R false) (I false) +
      Game.advantage (R true) (I true) + 3 / 2 ^ n + 1 / 2 ^ (n + 1) := by
    game_trans [H false, R false, I false, R true, H true]
      using [hGH false, hHR false, le_rfl, hRI.le, hHR true, hGH true]
  exact hbound.trans_eq (by rw [pow_succ']; ring)

/-- Step toward IND-CPA security of Okamoto–Uchiyama encryption from the novel `p`-subgroup
indistinguishability assumption (tracked in #5293): if `PSubgroupHard` holds and `gen n` samples
primes `p` of bit-length at least `n`, then `(keyGenFromModulus gen, encrypt)` is IND-CPA secure on
`validMessages`. -/
theorem PSubgroupHard.indcpaOn {gen : ℕ → ProbComp ModulusDesc}
    (h : PSubgroupHard fun n => ProbComp.eval (gen n))
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size) :
    Encryption.INDCPAOn validMessages encNat (keyGenFromModulus gen) encrypt := by
  intro adversary hadv
  have hneg0 := h (ouDistinguisher adversary false) (isPPTOn_ouDistinguisher hadv false)
  have hneg1 := h (ouDistinguisher adversary true) (isPPTOn_ouDistinguisher hadv true)
  negligible using fun n => advantage_ouGameOn_le_pSubgroup (hsize n) adversary

end Cslib.Crypto.OkamotoUchiyama
