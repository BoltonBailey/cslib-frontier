/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DamgardJurik
public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Languages.Probabilistic.BoundedUniform
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Crypto.Computational.DamgardJurik.Concrete
import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Foundations.Data.Nat.Totient
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Damgård–Jurik encryption on binary words and IND-CPA security step under DCR

This module lifts the fixed-modulus algebraic Damgård–Jurik cryptosystem
(`CslibFrontier/Crypto/Computational/DamgardJurik.lean`, after Damgård and Jurik, PKC 2001 /
BRICS RS-00-45) to binary words over a balanced-modulus generator and proves an asymptotic IND-CPA
security step (`Encryption.INDCPAOn`) directly under the standard decisional composite residuosity
assumption `Cslib.Crypto.DCR` (for `s = 1`,
`CslibFrontier/Crypto/Computational/CompositeResiduosity.lean`),
for every polynomial-time unary-encoded expansion schedule `s : ℕ → ℕ` (including every constant
expansion parameter `s₀ : ℕ`). Closing the remaining decryption-efficiency, concrete-modulus
generator, and primary-source theorem-level registration gaps is tracked in `#5293`.

Reusing `Paillier.keyGen` (which outputs public key `encNat d.modulus` and secret key
`encProd encNat encNat (d.modulus, d.totient)`), word-level Damgård–Jurik encryption `encrypt s`
draws randomness `r` via `ProbComp.sampleModNat (n + |N|) N`, replaces non-units modulo `N` by `1`
(`unitOrOne N r`), and outputs `(1 + N) ^ m * r ^ (N ^ s n) mod N ^ (s n + 1)`. Decryption
`decrypt` invokes `DamgardJurik.dec` on the least residue, giving perfect correctness whenever
`s n < (ofBits pk).minFac` and `m < (ofBits pk) ^ s n` (`decrypt_encrypt`).

The IND-CPA security proof composes two explicit uniform strict-PPT reductions:

1. **CPA to generalized `s`-DCR (`sdcrDistinguisher`):** on input `(1^n, (N, y))`, runs the
   chosen-message adversary on `encNat N` and, for an admissible pair `(m₀, m₁)` with
   `m₀, m₁ < N ^ s n`, answers with `(1 + N) ^ m_b * y mod N ^ (s n + 1)`. On every valid modulus
   `N` and unit `y : (ZMod (N ^ (s n + 1)))ˣ`, `sdcrDistinguisher` agrees as a program with the
   typed fixed-modulus reduction `djCpaToSDcr` of
   `CslibFrontier/Crypto/Computational/DamgardJurik/Concrete.lean`
   (`sdcrDistinguisher_eq_djCpaToSDcr`), so `eval_sDcrRandomGame_djCpaToSDcr` discharges the
   random-world hop directly. Since reduction modulo `N` pushes the uniform unit law on
   `(ZMod (N ^ (s n + 1)))ˣ` onto the uniform unit law on `(ZMod N)ˣ`, the real-world encryption
   hop incurs at most `5 / 2 ^ n` statistical distance when both prime factors have at least `n`
   bits (`advantage_gameOn_le_sDcrWord_of_closeTo`).
2. **Generalized `s`-DCR to standard `DCR` (`sdcrToDcr`):** using the group isomorphism
   `Multiplicative (ZMod (N ^ s)) × (ZMod N)ˣ ≃* (ZMod (N ^ (s + 1)))ˣ` (valid for every balanced
   modulus `d : BalancedModulus.Desc` and every `s : ℕ`), interpolates base-`N` digits of the
   `1 + N` exponent through hybrids `H 0, …, H (s n)` from uniform `(ZMod (N ^ (s n + 1)))ˣ` to
   uniform `N ^ s n`-th residues. Drawing `j? ← ProbComp.sampleUniformInterval (s n) n` and
   `w ← ProbComp.sampleModNat (n + |K|) K` for `K = N ^ (s n - 1 - j)`, lifting a standard DCR
   challenge `y mod N ^ 2` to `y ^ (N ^ j) * (1 + N) ^ (w * N ^ (j + 1)) mod N ^ (s n + 1)` maps
   `dcrRandomGame` within `1 / 2 ^ n` of `H j` and `dcrRealGame` within `1 / 2 ^ n` of `H (j + 1)`,
   yielding `advantage_sDcrWord_le_dcr` via `Game.advantage_hybrid_interval_le`.

## Scope and honest caveats

* `DCR.indcpaOn_damgardJurik` is parameterized by an abstract balanced-modulus generator
  `gen : ℕ → ProbComp BalancedModulus.Desc` whose primes have at least `n` bits (`hsize`), matching
  `Paillier.DCR.indcpaOn_paillier`, and `DCR.indcpaOn_of_closeTo` transfers to any key generator
  whose public-key marginal is negligibly `CloseTo` such a setup law (such as
  `Paillier.nativeKeyGen` with `Paillier.balancedModulusSetup`).
* Encryption randomness uses dyadic `ProbComp.sampleModNat` + `unitOrOne` rather than exact uniform
  sampling from `ℤ_N^*`, which is why `hsize` is needed.
* Efficiency is certified for `encrypt`, `sdcrDistinguisher`, and `sdcrToDcr` (and `Paillier.keyGen`
  is certified by `Paillier.isPPTOn_keyGen`). Polynomial-time certification of `decrypt`
  (`djExtract`), binding to a concrete key generator without an abstract `setup` assumption,
  primary-source theorem-level registration, and the converse direction (IND-CPA implies DCR) are
  not part of this module and remain tracked in `#5293`.

## Main definitions

* `Cslib.Crypto.DamgardJurik.validMessages`: message-pair admissibility
  `m₀ < (ofBits pk) ^ s n ∧ m₁ < (ofBits pk) ^ s n`.
* `Cslib.Crypto.DamgardJurik.ciphertext`, `Cslib.Crypto.DamgardJurik.encrypt`,
  `Cslib.Crypto.DamgardJurik.decrypt`: Damgård–Jurik encryption and decryption on binary words.
* `Cslib.Crypto.DamgardJurik.sDcrWordRealGame`, `Cslib.Crypto.DamgardJurik.sDcrWordRandomGame`:
  word-level generalized `s`-DCR games over a balanced-modulus setup law.
* `Cslib.Crypto.DamgardJurik.sdcrDistinguisher`: explicit uniform strict-PPT CPA-to-`s`-DCR
  reduction.
* `Cslib.Crypto.DamgardJurik.sdcrToDcr`: explicit uniform strict-PPT hybrid reduction from
  generalized `s`-DCR to standard `DCR`.

## Main results

* `Cslib.Crypto.DamgardJurik.isPPTOn_encrypt`,
  `Cslib.Crypto.DamgardJurik.isPPTOn_sdcrDistinguisher`,
  `Cslib.Crypto.DamgardJurik.isPPTOn_sdcrToDcr`: uniform strict-PPT certificates.
* `Cslib.Crypto.DamgardJurik.decrypt_encrypt`: perfect correctness of word-level Damgård–Jurik
  encryption and decryption.
* `Cslib.Crypto.DamgardJurik.advantage_sDcrWord_le_dcr`,
  `Cslib.Crypto.DamgardJurik.DCR.indistinguishable_sDcrWord`: concrete bound and asymptotic
  reduction step from generalized `s`-DCR to standard `DCR`.
* `Cslib.Crypto.DamgardJurik.advantage_gameOn_le_sDcrWord_of_closeTo`,
  `Cslib.Crypto.DamgardJurik.DCR.indcpaOn_of_closeTo`,
  `Cslib.Crypto.DamgardJurik.DCR.indcpaOn_damgardJurik`: concrete bound and asymptotic IND-CPA
  security steps for Damgård–Jurik encryption under `DCR`.

## References

* I. Damgård and M. Jurik, *A Generalisation, a Simplification and Some Applications of Paillier's
  Probabilistic Public-Key System*, PKC 2001 (BRICS Report RS-00-45).
-/

public section

namespace Cslib.Crypto.DamgardJurik

open Probability Turing.MultiTapeTM BalancedModulus Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Word-level Damgård–Jurik scheme -/

/-- Admissible challenge pairs for expansion schedule `s`: both messages lie below `N ^ s n`,
where `N = ofBits pk`. -/
@[expose] def validMessages (s : ℕ → ℕ) (n : ℕ) (pk : List Bool) (m₀ m₁ : ℕ) : Bool :=
  decide (m₀ < ofBits pk ^ s n ∧ m₁ < ofBits pk ^ s n)

/-- The Damgård–Jurik ciphertext `(1 + N) ^ m * r ^ (N ^ s) mod N ^ (s + 1)` computed with
`powMod`. -/
@[expose] def ciphertext (N s m r : ℕ) : ℕ :=
  powMod (N ^ (s + 1)) (1 + N) m * powMod (N ^ (s + 1)) r (N ^ s) % N ^ (s + 1)

/-- **Damgård–Jurik encryption** on binary words for expansion schedule `s`: under public key
`pk = encNat N`, draw `r < N` from `n + |N|` fair coins, replace non-units modulo `N` by `1`, and
output `(1 + N) ^ m * r' ^ (N ^ s n) mod N ^ (s n + 1)`. -/
@[expose] noncomputable def encrypt (s : ℕ → ℕ) (n : ℕ) (pk : List Bool) (m : ℕ) :
    ProbComp (List Bool) := do
  let N := ofBits pk
  let r ← ProbComp.sampleModNat (n + (encNat N).length) N
  return encNat (ciphertext N (s n) m (unitOrOne N r))

/-- **Damgård–Jurik decryption** on binary words at expansion parameter `s`, under secret key
`sk = encProd encNat encNat (N, t)` produced by `Paillier.keyGen`. -/
@[expose] def decrypt (s : ℕ) (sk ct : List Bool) : List Bool :=
  let N := ofBits (undelimit sk)
  let t := ofBits (dropDelimited sk)
  encNat (dec (n := N) (s := s) t (ofBits ct : ZMod (N ^ (s + 1)))).val

/-! ### Efficiency and correctness of the word-level scheme -/

attribute [local fun_prop] computableInPolyTime_powMod isPPTOn_sampleModNat
  computableInPolyTime_unitOrOne

/-- `encrypt s` is uniformly strict PPT whenever the expansion schedule `s` is computable in
polynomial time in unary. -/
theorem isPPTOn_encrypt {s : ℕ → ℕ} (hs : ComputableInPolyTime s encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd encBits encNat)) encBits
      (fun ⟨n, pk, m⟩ => encrypt s n pk m) := by
  have _ := hs
  realize_ppt [encrypt, ciphertext]

private theorem natCast_ciphertext {N : ℕ} (hN : N ≠ 0) (s m r : ℕ) :
    (ciphertext N s m r : ZMod (N ^ (s + 1))) =
      (1 + (N : ZMod (N ^ (s + 1)))) ^ m * (r : ZMod (N ^ (s + 1))) ^ N ^ s := by
  have hM : N ^ (s + 1) ≠ 0 := pow_ne_zero _ hN
  simp only [ciphertext, powMod_of_ne_zero hM, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one]

private theorem decrypt_encProd (s : ℕ) (d : Desc) (c : ℕ) :
    decrypt s (encProd encNat encNat (d.modulus, d.totient)) (encNat c) =
      encNat (dec (n := d.modulus) (s := s) d.modulus.totient
        (c : ZMod (d.modulus ^ (s + 1)))).val := by
  unfold decrypt
  generalize h1 : ofBits (undelimit (encProd encNat encNat (d.modulus, d.totient))) = N
  have hN : N = d.modulus := by rw [← h1, undelimit_encProd, ofBits_encNat]
  subst hN
  rw [dropDelimited_encProd, ofBits_encNat, ofBits_encNat, d.totient_eq]

/-- **Perfect correctness of word-level Damgård–Jurik encryption**: for every key pair in the
support of `Paillier.keyGen gen n`, whenever `s n < (ofBits keys.1).minFac` and
`m < ofBits keys.1 ^ s n`, every ciphertext in the support of `encrypt s n keys.1 m` decrypts to
`encNat m`. -/
theorem decrypt_encrypt {s : ℕ → ℕ} {gen : ℕ → ProbComp Desc} {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (Paillier.keyGen gen n)).support)
    (hs : s n < (ofBits keys.1).minFac)
    {m : ℕ} (hm : m < ofBits keys.1 ^ s n)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt s n keys.1 m)).support) :
    decrypt (s n) keys.2 ct = encNat m := by
  obtain ⟨d, hk⟩ := Paillier.exists_of_mem_support_keyGen hkeys
  simp only [hk, ofBits_encNat] at hs hm hct ⊢
  simp only [encrypt, ofBits_encNat, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hct
  obtain ⟨r, _, rfl⟩ := hct
  set r' := unitOrOne d.modulus r
  have hr' : r'.Coprime d.modulus := coprime_unitOrOne d.modulus r
  let rUnit : (ZMod (d.modulus ^ (s n + 1)))ˣ :=
    ZMod.unitOfCoprime r' (hr'.pow_right (s n + 1))
  have hm_val : ((m : ZMod (d.modulus ^ s n))).val = m := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm]
  have hct_cast : (ciphertext d.modulus (s n) m r' : ZMod (d.modulus ^ (s n + 1))) =
      enc (n := d.modulus) (s := s n) (m : ZMod (d.modulus ^ s n)) rUnit := by
    rw [natCast_ciphertext (NeZero.ne _) (s n) m r', enc, hm_val,
      ZMod.coe_unitOfCoprime]
  rw [decrypt_encProd, hct_cast,
    dec_enc d.one_lt_modulus hs (dvd_refl _) d.coprime_totient.symm, hm_val]

/-! ### Word-level generalized `s`-DCR games and explicit PPT reductions -/

/-- The real game of the word-level generalized `s`-DCR problem over balanced-modulus law `setup`:
draw `d ← setup n`, sample a uniform unit `r : (ZMod (d.modulus ^ (s n + 1)))ˣ`, and give
`distinguisher` the modulus `d.modulus` and the least representative of `r ^ (d.modulus ^ s n)`. -/
@[expose] noncomputable def sDcrWordRealGame (setup : ℕ → PMF Desc) (s : ℕ → ℕ)
    (distinguisher : ℕ → ℕ × ℕ → ProbComp Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    haveI : NeZero (d.modulus ^ (s n + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
    do
      let r ← ProbComp.uniform (ZMod (d.modulus ^ (s n + 1)))ˣ
      distinguisher n (d.modulus,
        ((r ^ (d.modulus ^ s n) : (ZMod (d.modulus ^ (s n + 1)))ˣ) :
          ZMod (d.modulus ^ (s n + 1))).val)

/-- The random game of the word-level generalized `s`-DCR problem over balanced-modulus law
`setup`: draw `d ← setup n`, sample a uniform unit `y : (ZMod (d.modulus ^ (s n + 1)))ˣ`, and give
`distinguisher` the modulus `d.modulus` and the least representative of `y`. -/
@[expose] noncomputable def sDcrWordRandomGame (setup : ℕ → PMF Desc) (s : ℕ → ℕ)
    (distinguisher : ℕ → ℕ × ℕ → ProbComp Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    haveI : NeZero (d.modulus ^ (s n + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
    do
      let y ← ProbComp.uniform (ZMod (d.modulus ^ (s n + 1)))ˣ
      distinguisher n (d.modulus, (y : ZMod (d.modulus ^ (s n + 1))).val)

/-- The word adversary at parameter `n` viewed as a fixed-modulus `DjCpaAdversary` at modulus `N`
and expansion schedule `s`, running `adversary.restrict (validMessages s)` so inadmissible message
pairs return `false`. -/
private noncomputable def typedAdversary (s : ℕ → ℕ) (adversary : AdversaryOf ℕ) (n N : ℕ) :
    DjCpaAdversary (fun _ => N) s (List Bool) where
  choose k := (fun choice : ChoiceOut ℕ =>
      ⟨((choice.msg₀ : ℕ) : ZMod (N ^ s k)),
       ((choice.msg₁ : ℕ) : ZMod (N ^ s k)),
       choice.state⟩) <$>
    (adversary.restrict (validMessages s)).choose n (encNat N)
  guess _ state c := (adversary.restrict (validMessages s)).guess n state (encNat c.val)

/-- Explicit uniform strict-PPT `s`-DCR distinguisher built from a Damgård–Jurik IND-CPA adversary
and a challenge bit `bit`: on a valid modulus `N ≠ 0` and coprime challenge `y`, runs the typed
reduction `djCpaToSDcr` on `typedAdversary`, which runs the adversary on `encNat N` and, for an
admissible message pair below `N ^ s n`, answers with `(1 + N) ^ m_b * y mod N ^ (s n + 1)`. -/
noncomputable def sdcrDistinguisher (s : ℕ → ℕ) (adversary : AdversaryOf ℕ)
    (bit : Bool) (n : ℕ) (input : ℕ × ℕ) : ProbComp Bool :=
  if h : input.1 ≠ 0 ∧ input.2.Coprime input.1 then
    letI : NeZero input.1 := ⟨h.1⟩
    djCpaToSDcr (fun _ => input.1) s bit (typedAdversary s adversary n input.1) n
      (ZMod.unitOfCoprime input.2 (h.2.pow_right (s n + 1)))
  else
    return false

private theorem powMod_mul_eq_val (N s : ℕ) [NeZero N] (m y : ℕ) (hy : y.Coprime N) :
    powMod (N ^ (s + 1)) (1 + N) m * y % N ^ (s + 1) =
      ((oneAddPowHom N s (.ofAdd (m : ZMod (N ^ s))) *
          ZMod.unitOfCoprime y (hy.pow_right (s + 1)) :
        (ZMod (N ^ (s + 1)))ˣ) : ZMod (N ^ (s + 1))).val := by
  have : NeZero (N ^ s) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
  have : NeZero (N ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
  rw [← ZMod.val_natCast]
  congr 1
  simp only [powMod_of_ne_zero (NeZero.ne (N ^ (s + 1))), ZMod.natCast_mod, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one, Units.val_mul, coe_oneAddPowHom,
    toAdd_ofAdd, ZMod.val_natCast, ZMod.coe_unitOfCoprime]
  congr 1
  exact pow_eq_pow_mod m (one_add_pow_pow_eq_one N s)

private theorem sdcrDistinguisher_eq_word (s : ℕ → ℕ) (adversary : AdversaryOf ℕ)
    (bit : Bool) (n : ℕ) (input : ℕ × ℕ) :
    sdcrDistinguisher s adversary bit n input =
      if input.1 ≠ 0 ∧ Nat.gcd input.2 input.1 = 1 then do
        let choice ← adversary.choose n (encNat input.1)
        if validMessages s n (encNat input.1) choice.msg₀ choice.msg₁ then
          let m := if bit then choice.msg₁ else choice.msg₀
          let M := input.1 ^ (s n + 1)
          adversary.guess n choice.state (encNat (powMod M (1 + input.1) m * input.2 % M))
        else
          return false
      else
        return false := by
  unfold sdcrDistinguisher
  by_cases h : input.1 ≠ 0 ∧ input.2.Coprime input.1
  · have hg : input.1 ≠ 0 ∧ Nat.gcd input.2 input.1 = 1 := h
    rw [dite_eq_left h, ite_eq_left hg]
    have : NeZero input.1 := ⟨h.1⟩
    simp only [djCpaToSDcr, typedAdversary, AdversaryOf.restrict, map_bind, map_pure, bind_assoc,
      pure_bind, List.headD_cons, List.tail_cons]
    refine congrArg _ (funext fun choice => ?_)
    by_cases hv : validMessages s n (encNat input.1) choice.msg₀ choice.msg₁
    · cases bit <;> simp only [hv, ↓reduceIte, Bool.false_eq_true, Bool.cond_false, Bool.cond_true,
        powMod_mul_eq_val input.1 (s n) _ input.2 h.2]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
  · have hg : ¬ (input.1 ≠ 0 ∧ Nat.gcd input.2 input.1 = 1) := h
    rw [dite_eq_right h, ite_eq_right hg]

/-- `sdcrDistinguisher s adversary bit` is uniformly strict PPT whenever `s` is computable in
polynomial time in unary and `adversary` is uniformly strict PPT over `encNat`. -/
theorem isPPTOn_sdcrDistinguisher {s : ℕ → ℕ} (hs : ComputableInPolyTime s encUnary encUnary)
    {adversary : AdversaryOf ℕ} (hA : adversary.IsPPT encNat) (bit : Bool) :
    IsPPTOn encModulusChallengeInput encBool
      (fun input => sdcrDistinguisher s adversary bit input.1 input.2) := by
  have _ := hs
  refine IsPPTOn.congr (program := fun input =>
      if input.2.1 ≠ 0 ∧ Nat.gcd input.2.2 input.2.1 = 1 then do
        let choice ← adversary.choose input.1 (encNat input.2.1)
        if validMessages s input.1 (encNat input.2.1) choice.msg₀ choice.msg₁ then
          let m := if bit then choice.msg₁ else choice.msg₀
          let M := input.2.1 ^ (s input.1 + 1)
          adversary.guess input.1 choice.state (encNat (powMod M (1 + input.2.1) m * input.2.2 % M))
        else
          return false
      else
        return false) (by realize_ppt [validMessages]) fun x =>
    congrArg ProbComp.eval (sdcrDistinguisher_eq_word s adversary bit x.1 x.2).symm

/-- Explicit uniform strict-PPT hybrid reduction from generalized `s`-DCR to standard `DCR`
(`s = 1`, after Damgård and Jurik, PKC 2001): draws a hybrid index
`j? ← ProbComp.sampleUniformInterval (s n) n` and random higher digits
`w ← ProbComp.sampleModNat (n + |N ^ (s n - (j + 1))|) (N ^ (s n - (j + 1)))`,
then lifts a standard DCR challenge `(N, y)` modulo `N ^ 2` to
`y ^ (N ^ j) * (1 + N) ^ (w * N ^ (j + 1)) mod N ^ (s n + 1)`. -/
@[expose] noncomputable def sdcrToDcr (s : ℕ → ℕ)
    (D : ℕ → ℕ × ℕ → ProbComp Bool) (n : ℕ) (input : ℕ × ℕ) : ProbComp Bool := do
  let j? ← ProbComp.sampleUniformInterval (s n) n
  if j?.isSome then
    let j := j?.getD 0
    let N := input.1
    let y := input.2
    let M := N ^ (s n + 1)
    let K := N ^ (s n - (j + 1))
    let w ← ProbComp.sampleModNat (n + (encNat K).length) K
    let z := powMod M y (N ^ j) * powMod M (1 + N) (w * N ^ (j + 1)) % M
    D n (N, z)
  else
    return false

/-- `sdcrToDcr s D` is uniformly strict PPT whenever `s` is computable in polynomial time in unary
and `D` is uniformly strict PPT on `encModulusChallengeInput`. -/
theorem isPPTOn_sdcrToDcr {s : ℕ → ℕ} (hs : ComputableInPolyTime s encUnary encUnary)
    {D : ℕ → ℕ × ℕ → ProbComp Bool}
    (hD : IsPPTOn encModulusChallengeInput encBool (fun x => D x.1 x.2)) :
    IsPPTOn encModulusChallengeInput encBool (fun x => sdcrToDcr s D x.1 x.2) := by
  have _ := hs
  realize_ppt [sdcrToDcr]

/-! ### Group structure of `(ZMod (N ^ (s + 1)))ˣ` for balanced moduli -/

section Algebra

/-- A unit modulo `N`, lifted via its least representative to a unit modulo `N ^ (s + 1)`. -/
private def liftUnitS (N s : ℕ) (b : (ZMod N)ˣ) : (ZMod (N ^ (s + 1)))ˣ :=
  ZMod.unitOfCoprime (b : ZMod N).val (Nat.Coprime.pow_right (s + 1) (ZMod.val_coe_unit_coprime b))

@[simp]
private theorem coe_liftUnitS (N s : ℕ) (b : (ZMod N)ˣ) :
    (liftUnitS N s b : ZMod (N ^ (s + 1))) = ((b : ZMod N).val : ZMod (N ^ (s + 1))) := rfl

/-- Two units modulo `N ^ (s + 1)` with the same reduction modulo `N` have equal `N ^ s`-th powers.
-/
private theorem pow_pow_eq_of_unitsMap_eq {N s : ℕ} [NeZero N] {x y : (ZMod (N ^ (s + 1)))ˣ}
    (h : ZMod.unitsMap (dvd_pow_self N (Nat.succ_ne_zero s)) x =
      ZMod.unitsMap (dvd_pow_self N (Nat.succ_ne_zero s)) y) :
    x ^ N ^ s = y ^ N ^ s := by
  have : NeZero (N ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
  have h1 : (x * y⁻¹) ^ N ^ s = 1 := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    refine pow_pow_eq_one_of_dvd N (natCast_dvd_sub_one N ?_)
    have hmap : ZMod.unitsMap (dvd_pow_self N (Nat.succ_ne_zero s)) (x * y⁻¹) = 1 := by
      simp [h]
    have hval := congrArg Units.val hmap
    rwa [ZMod.unitsMap_val, Units.val_one, ← ZMod.castHom_apply] at hval
  rw [mul_pow, inv_pow, mul_inv_eq_one] at h1
  exact h1

/-- `b ↦ b ^ (N ^ s)` as a homomorphism `(ZMod N)ˣ →* (ZMod (N ^ (s + 1)))ˣ`. -/
private def powSelfHomS (N s : ℕ) [NeZero N] : (ZMod N)ˣ →* (ZMod (N ^ (s + 1)))ˣ where
  toFun b := liftUnitS N s b ^ N ^ s
  map_one' := by
    have : NeZero (N ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
    refine (pow_pow_eq_of_unitsMap_eq (y := 1) (Units.ext ?_)).trans (one_pow _)
    rw [map_one, Units.val_one, ZMod.unitsMap_val, coe_liftUnitS,
      ← ZMod.castHom_apply (h := dvd_pow_self N (Nat.succ_ne_zero s)),
      map_natCast, Units.val_one, ZMod.natCast_zmod_val]
  map_mul' a b := by
    have : NeZero (N ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
    rw [← mul_pow]
    refine pow_pow_eq_of_unitsMap_eq (Units.ext ?_)
    rw [map_mul, Units.val_mul, ZMod.unitsMap_val, ZMod.unitsMap_val, ZMod.unitsMap_val,
      coe_liftUnitS, coe_liftUnitS, coe_liftUnitS,
      ← ZMod.castHom_apply (h := dvd_pow_self N (Nat.succ_ne_zero s)),
      ← ZMod.castHom_apply (h := dvd_pow_self N (Nat.succ_ne_zero s)),
      ← ZMod.castHom_apply (h := dvd_pow_self N (Nat.succ_ne_zero s)),
      map_natCast, map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, Units.val_mul]

@[simp]
private theorem powSelfHomS_apply (N s : ℕ) [NeZero N] (b : (ZMod N)ˣ) :
    powSelfHomS N s b = liftUnitS N s b ^ N ^ s := rfl

/-- The `N ^ s`-th power of a unit modulo `N ^ (s + 1)` depends only on its reduction modulo `N`. -/
private theorem powSelfHomS_unitsMap (N s : ℕ) [NeZero N] (u : (ZMod (N ^ (s + 1)))ˣ) :
    powSelfHomS N s (ZMod.unitsMap (dvd_pow_self N (Nat.succ_ne_zero s)) u) = u ^ N ^ s := by
  have : NeZero (N ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
  refine pow_pow_eq_of_unitsMap_eq (Units.ext ?_)
  rw [ZMod.unitsMap_val, coe_liftUnitS,
    ← ZMod.castHom_apply (h := dvd_pow_self N (Nat.succ_ne_zero s)),
    map_natCast, ZMod.natCast_zmod_val, ZMod.unitsMap_val]

/-- For every balanced modulus `d : Desc` and every `s : ℕ`, `oneAddPowHom d.modulus s` is
injective (with no `s < minFac` assumption). -/
private theorem oneAddPowHom_injective_desc (d : Desc) (s : ℕ) :
    Function.Injective (oneAddPowHom d.modulus s) := by
  have : NeZero (d.modulus ^ s) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  refine (injective_iff_map_eq_one _).mpr fun a ha => ?_
  have hval := congrArg Units.val ha
  rw [coe_oneAddPowHom, Units.val_one] at hval
  set x := (Multiplicative.toAdd a).val
  have hprime {r t : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hndvd : ¬ r ∣ t)
      (hN : d.modulus = r * t) : r ^ s ∣ x := by
    have h := congrArg (ZMod.castHom (pow_dvd_pow_of_dvd (hN ▸ dvd_mul_right r t) (s + 1))
      (ZMod (r ^ (s + 1)))) hval
    have hpow : (1 + (r : ZMod (r ^ (s + 1))) * (t : ℤ)) ^ x = 1 := by
      simpa only [map_pow, map_add, map_one, map_mul, map_natCast, hN, Nat.cast_mul,
        Int.cast_natCast] using h
    have hndvdZ : ¬ (r : ℤ) ∣ (t : ℤ) := fun hd => hndvd (Int.ofNat_dvd.mp hd)
    rw [← ZMod.orderOf_one_add_mul_prime hr hr2 (t : ℤ) hndvdZ s]
    exact orderOf_dvd_of_pow_eq_one hpow
  have hp_dvd : d.p ^ s ∣ x := hprime d.property.prime_fst d.property.two_lt_fst.ne'
    (fun hd => d.property.fst_ne_snd
      ((Nat.prime_dvd_prime_iff_eq d.property.prime_fst d.property.prime_snd).mp hd)) rfl
  have hq_dvd : d.q ^ s ∣ x := hprime d.property.prime_snd d.property.two_lt_snd.ne'
    (fun hd => d.property.fst_ne_snd
      ((Nat.prime_dvd_prime_iff_eq d.property.prime_snd d.property.prime_fst).mp hd).symm)
    (mul_comm d.p d.q)
  have hcop : (d.p ^ s).Coprime (d.q ^ s) :=
    ((Nat.coprime_primes d.property.prime_fst d.property.prime_snd).mpr
      d.property.fst_ne_snd).pow s s
  have hN_dvd : d.modulus ^ s ∣ x := by
    rw [Desc.modulus, mul_pow]
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  have hx0 : x = 0 := Nat.eq_zero_of_dvd_of_lt hN_dvd (ZMod.val_lt _)
  have ha0 : Multiplicative.toAdd a = 0 := (ZMod.val_eq_zero _).mp hx0
  simpa [ha0] using (ofAdd_toAdd a).symm

/-- Bijectivity of `(a, b) ↦ (1 + N) ^ a * b ^ (N ^ s)` for every balanced modulus `d : Desc`
and `s : ℕ`. -/
private theorem bijective_coprodS (d : Desc) (s : ℕ) :
    Function.Bijective ((oneAddPowHom d.modulus s).coprod (powSelfHomS d.modulus s)) := by
  have : NeZero (d.modulus ^ s) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have : NeZero (d.modulus ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨(injective_iff_map_eq_one _).mpr ?_, ?_⟩
  · rintro ⟨a, b⟩ hab
    have hmap := congrArg (ZMod.unitsMap (dvd_pow_self d.modulus (Nat.succ_ne_zero s))) hab
    have hone : ZMod.unitsMap (dvd_pow_self d.modulus (Nat.succ_ne_zero s))
        (oneAddPowHom d.modulus s a) = 1 := Units.ext <| by
      rw [ZMod.unitsMap_val, coe_oneAddPowHom,
        ← ZMod.castHom_apply (h := dvd_pow_self d.modulus (Nat.succ_ne_zero s)),
        map_pow, map_add, map_one, map_natCast, ZMod.natCast_self, add_zero, one_pow,
        Units.val_one]
    have hpow : ZMod.unitsMap (dvd_pow_self d.modulus (Nat.succ_ne_zero s))
        (powSelfHomS d.modulus s b) = b ^ d.modulus ^ s := Units.ext <| by
      simp only [ZMod.unitsMap_val, powSelfHomS_apply, Units.val_pow_eq_pow_val, coe_liftUnitS,
        map_pow, ZMod.cast_natCast (dvd_pow_self d.modulus (Nat.succ_ne_zero s)),
        ZMod.natCast_zmod_val]
    rw [MonoidHom.coprod_apply, map_mul, hone, hpow, one_mul, map_one] at hmap
    have hb1 : b = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (d.coprime_totient.pow_left s) (orderOf_dvd_of_pow_eq_one hmap)
      (ZMod.card_units_eq_totient d.modulus ▸ orderOf_dvd_card))
    subst hb1
    simp only [MonoidHom.coprod_apply, map_one, mul_one] at hab
    exact Prod.ext (oneAddPowHom_injective_desc d s (hab.trans (map_one _).symm)) rfl
  · rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      Cslib.ForMathlib.Nat.totient_pow_succ, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

/-- For every balanced modulus `d : Desc` and `s : ℕ`,
`(a, b) ↦ (1 + N) ^ a * b ^ (N ^ s)` is a group isomorphism
`Multiplicative (ZMod (N ^ s)) × (ZMod N)ˣ ≃* (ZMod (N ^ (s + 1)))ˣ`. -/
private noncomputable def unitsEquivS (d : Desc) (s : ℕ) :
    Multiplicative (ZMod (d.modulus ^ s)) × (ZMod d.modulus)ˣ ≃*
      (ZMod (d.modulus ^ (s + 1)))ˣ :=
  MulEquiv.ofBijective ((oneAddPowHom d.modulus s).coprod (powSelfHomS d.modulus s))
    (bijective_coprodS d s)

private theorem unitsEquivS_apply (d : Desc) (s : ℕ)
    (a : Multiplicative (ZMod (d.modulus ^ s))) (b : (ZMod d.modulus)ˣ) :
    unitsEquivS d s (a, b) = oneAddPowHom d.modulus s a * powSelfHomS d.modulus s b := rfl

/-- Raising to `d.modulus ^ k` is an automorphism of `(ZMod d.modulus)ˣ`, since
`gcd(N ^ k, φ(N)) = 1`. -/
private noncomputable def powUnitEquiv (d : Desc) (k : ℕ) :
    (ZMod d.modulus)ˣ ≃* (ZMod d.modulus)ˣ :=
  MulEquiv.ofBijective (powMonoidHom (d.modulus ^ k)) <|
    (Finite.injective_iff_bijective).mp <| (injective_iff_map_eq_one _).mpr fun _ hu =>
      orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_coprimes (d.coprime_totient.pow_left k)
        (orderOf_dvd_of_pow_eq_one hu) (ZMod.card_units_eq_totient d.modulus ▸ orderOf_dvd_card)

@[simp]
private theorem powUnitEquiv_apply (d : Desc) (k : ℕ) (u : (ZMod d.modulus)ˣ) :
    powUnitEquiv d k u = u ^ d.modulus ^ k := rfl

/-- Base-`N` digit packing equivalence `ZMod N × ZMod (N ^ a) ≃ ZMod (N ^ (a + 1))`. -/
private def digitPackEquiv (N a : ℕ) [NeZero N] :
    ZMod N × ZMod (N ^ a) ≃ ZMod (N ^ (a + 1)) where
  toFun p := ((p.1.val + N * p.2.val : ℕ) : ZMod (N ^ (a + 1)))
  invFun x := ((x.val % N : ℕ), (x.val / N : ℕ))
  left_inv p := by
    have : NeZero (N ^ a) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
    have : NeZero (N ^ (a + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hlt : p.1.val + N * p.2.val < N ^ (a + 1) := by
      have h1 : p.1.val < N := ZMod.val_lt p.1
      have h2 : p.2.val + 1 ≤ N ^ a := ZMod.val_lt p.2
      rw [pow_succ']
      nlinarith
    have hval : ((p.1.val + N * p.2.val : ℕ) : ZMod (N ^ (a + 1))).val = p.1.val + N * p.2.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt p.1),
        ZMod.natCast_zmod_val]
    · dsimp only
      rw [hval, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (ZMod.val_lt p.1), zero_add,
        ZMod.natCast_zmod_val]
  right_inv x := by
    have : NeZero (N ^ a) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
    have : NeZero (N ^ (a + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have h1 : x.val % N < N := Nat.mod_lt _ hN
    have h2 : x.val / N < N ^ a := by
      rw [Nat.div_lt_iff_lt_mul hN, mul_comm, ← pow_succ']
      exact ZMod.val_lt x
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_add_div,
      ZMod.natCast_zmod_val]

end Algebra

/-! ### Generalized `s`-DCR to standard `DCR` hybrid reduction -/

section SDcrToDcr

/-- The `j`-th hybrid distribution on `(ZMod (d.modulus ^ (s + 1)))ˣ`: random `(1 + N)` exponent
divisible by `N ^ j` paired with a uniform `N ^ s`-th residue. At `j = 0` this is uniform on
`(ZMod (N ^ (s + 1)))ˣ`; at `j = s` it is a uniform `N ^ s`-th residue. -/
private noncomputable def hybridUnitPMF (d : Desc) (s j : ℕ) :
    PMF (ZMod (d.modulus ^ (s + 1)))ˣ :=
  haveI : NeZero (d.modulus ^ (s - j)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - j)))).bind fun v =>
    (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun u =>
      unitsEquivS d s (Multiplicative.ofAdd ((v.val * d.modulus ^ j : ℕ) :
        ZMod (d.modulus ^ s)), u)

private theorem hybridUnitPMF_eq (d : Desc) {s j k : ℕ} (hk : s - j = k) :
    hybridUnitPMF d s j =
      haveI : NeZero (d.modulus ^ k) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
      (PMF.uniformOfFintype (ZMod (d.modulus ^ k))).bind fun v =>
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun u =>
          unitsEquivS d s (Multiplicative.ofAdd ((v.val * d.modulus ^ j : ℕ) :
            ZMod (d.modulus ^ s)), u) := by
  subst hk; rfl

private theorem hybridUnitPMF_zero (d : Desc) (s : ℕ) :
    hybridUnitPMF d s 0 = PMF.uniformOfFintype (ZMod (d.modulus ^ (s + 1)))ˣ := by
  have : NeZero (d.modulus ^ s) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have : NeZero (d.modulus ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  let e : ZMod (d.modulus ^ s) × (ZMod d.modulus)ˣ ≃ (ZMod (d.modulus ^ (s + 1)))ˣ :=
    (Equiv.prodCongr Multiplicative.ofAdd (Equiv.refl _)).trans (unitsEquivS d s).toEquiv
  rw [← Probability.PMF.uniformOfFintype_map_equiv e, ← Probability.PMF.uniformOfFintype_prod]
  simp only [hybridUnitPMF, Nat.sub_zero, pow_zero, mul_one, ZMod.natCast_zmod_val,
    PMF.map_bind, PMF.map_comp, Function.comp_def, e, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply]
  rfl

private theorem hybridUnitPMF_self (d : Desc) (s : ℕ) :
    hybridUnitPMF d s s =
      (PMF.uniformOfFintype (ZMod (d.modulus ^ (s + 1)))ˣ).map (fun r => r ^ d.modulus ^ s) := by
  have : NeZero (d.modulus ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have hpush : (PMF.uniformOfFintype (ZMod (d.modulus ^ (s + 1)))ˣ).map
      (fun r => r ^ d.modulus ^ s) =
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map (powSelfHomS d.modulus s) := by
    rw [← Probability.PMF.uniformOfFintype_map_monoidHom
      (ZMod.unitsMap (dvd_pow_self d.modulus (Nat.succ_ne_zero s))) (ZMod.unitsMap_surjective _),
      PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun r => (powSelfHomS_unitsMap d.modulus s r).symm)
  rw [hpush, hybridUnitPMF]
  have hconst : (fun v : ZMod (d.modulus ^ (s - s)) =>
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun u =>
        unitsEquivS d s (Multiplicative.ofAdd ((v.val * d.modulus ^ s : ℕ) :
          ZMod (d.modulus ^ s)), u)) =
      fun _ => (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map (powSelfHomS d.modulus s) := by
    funext v
    have hv0 : v.val = 0 := by
      have : v.val < d.modulus ^ (s - s) := ZMod.val_lt v
      simp only [Nat.sub_self, pow_zero] at this
      omega
    simp only [hv0, zero_mul, Nat.cast_zero, ofAdd_zero, unitsEquivS_apply, map_one, one_mul]
  rw [hconst, PMF.bind_const]

/-- Lift a unit `y : (ZMod (N ^ 2))ˣ` to `(ZMod (N ^ (s + 1)))ˣ` via its least representative. -/
private def liftMod2 (d : Desc) (s : ℕ) (y : (ZMod (d.modulus ^ 2))ˣ) :
    (ZMod (d.modulus ^ (s + 1)))ˣ :=
  ZMod.unitOfCoprime (y : ZMod (d.modulus ^ 2)).val
    (Nat.Coprime.pow_right (s + 1)
      ((ZMod.val_coe_unit_coprime y).coprime_dvd_right (dvd_pow_self d.modulus two_ne_zero)))

@[simp]
private theorem coe_liftMod2 (d : Desc) (s : ℕ) (y : (ZMod (d.modulus ^ 2))ˣ) :
    (liftMod2 d s y : ZMod (d.modulus ^ (s + 1))) =
      ((y : ZMod (d.modulus ^ 2)).val : ZMod (d.modulus ^ (s + 1))) := rfl

/-- Reduction of `liftMod2 d s y` modulo `N ^ 2` recovers `y` when `1 ≤ s`. -/
private theorem unitsMap_liftMod2 (d : Desc) {s : ℕ} (hs : 1 ≤ s) (y : (ZMod (d.modulus ^ 2))ˣ) :
    ZMod.unitsMap (pow_dvd_pow d.modulus (by omega : 2 ≤ s + 1)) (liftMod2 d s y) = y := by
  have : NeZero (d.modulus ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  ext
  rw [ZMod.unitsMap_val, coe_liftMod2,
    ← ZMod.castHom_apply (h := pow_dvd_pow d.modulus (by omega : 2 ≤ s + 1)),
    map_natCast, ZMod.natCast_zmod_val]

/-- The coordinates `(a_s, b_s) = (unitsEquivS d s).symm (liftMod2 d s y)` project modulo `N ^ 2` to
the coordinates `(a_1, b_1) = (Paillier.unitsEquiv N _).symm y`. -/
private theorem symm_unitsEquivS_liftMod2 (d : Desc) {s : ℕ} (hs : 1 ≤ s)
    (y : (ZMod (d.modulus ^ 2))ˣ) :
    let p_s := (unitsEquivS d s).symm (liftMod2 d s y)
    let p_1 := (Paillier.unitsEquiv d.modulus d.coprime_totient).symm y
    (Multiplicative.toAdd p_s.1).val % d.modulus = (Multiplicative.toAdd p_1.1).val ∧
      p_s.2 ^ d.modulus ^ (s - 1) = p_1.2 := by
  have : NeZero (d.modulus ^ s) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have : NeZero (d.modulus ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  set p_s := (unitsEquivS d s).symm (liftMod2 d s y)
  set p_1 := (Paillier.unitsEquiv d.modulus d.coprime_totient).symm y
  have hdvd2 : d.modulus ^ 2 ∣ d.modulus ^ (s + 1) := pow_dvd_pow d.modulus (by omega)
  have h1 : ZMod.unitsMap hdvd2 (oneAddPowHom d.modulus s p_s.1) =
      Paillier.oneAddPowHom d.modulus
        (Multiplicative.ofAdd ((Multiplicative.toAdd p_s.1).val : ZMod d.modulus)) :=
    Units.ext <| by
      rw [ZMod.unitsMap_val, coe_oneAddPowHom, ← ZMod.castHom_apply (h := hdvd2), map_pow, map_add,
        map_one, map_natCast]
      simp only [Paillier.oneAddPowHom_apply, toAdd_ofAdd, ZMod.val_natCast,
        ← Paillier.oneAddUnit_pow_mod, Units.val_pow_eq_pow_val, Paillier.coe_oneAddUnit]
  have h2 : ZMod.unitsMap hdvd2 (powSelfHomS d.modulus s p_s.2) =
      Paillier.powSelfHom d.modulus (p_s.2 ^ d.modulus ^ (s - 1)) := Units.ext <| by
    have hs1 : s = (s - 1) + 1 := by omega
    rw [ZMod.unitsMap_val, powSelfHomS_apply, Units.val_pow_eq_pow_val, coe_liftUnitS,
      ← ZMod.castHom_apply (h := hdvd2), map_pow, map_natCast, map_pow, Units.val_pow_eq_pow_val,
      Paillier.powSelfHom_apply, Units.val_pow_eq_pow_val, Paillier.coe_liftUnit,
      ← pow_mul, ← pow_succ', ← hs1]
  have heq : Paillier.unitsEquiv d.modulus d.coprime_totient
      (Multiplicative.ofAdd ((Multiplicative.toAdd p_s.1).val : ZMod d.modulus),
        p_s.2 ^ d.modulus ^ (s - 1)) =
      Paillier.unitsEquiv d.modulus d.coprime_totient p_1 := by
    rw [MulEquiv.apply_symm_apply, ← unitsMap_liftMod2 d hs y]
    conv_rhs => rw [← (unitsEquivS d s).apply_symm_apply (liftMod2 d s y)]
    change Paillier.oneAddPowHom d.modulus _ * Paillier.powSelfHom d.modulus _ = _
    rw [unitsEquivS_apply, map_mul, h1, h2]
    rfl
  have hp := (Paillier.unitsEquiv d.modulus d.coprime_totient).injective heq
  refine ⟨?_, congrArg Prod.snd hp⟩
  simpa only [toAdd_ofAdd, ZMod.val_natCast] using
    congrArg (fun z => (Multiplicative.toAdd z.1).val) hp

/-- Exact unit-group lift corresponding to the arithmetic inside `sdcrToDcr`. -/
private def liftStep (d : Desc) (s j : ℕ)
    (y : (ZMod (d.modulus ^ 2))ˣ) (w : ZMod (d.modulus ^ (s - (j + 1)))) :
    (ZMod (d.modulus ^ (s + 1)))ˣ :=
  liftMod2 d s y ^ d.modulus ^ j *
    oneAddPowHom d.modulus s
      (Multiplicative.ofAdd ((w.val * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s)))

/-- The `ℕ`-arithmetic of `sdcrToDcr` computes the least representative of `liftStep`. -/
private theorem sdcrToDcr_arith_eq_liftStep (d : Desc) (s j : ℕ)
    (y : (ZMod (d.modulus ^ 2))ˣ) (w : ZMod (d.modulus ^ (s - (j + 1)))) :
    powMod (d.modulus ^ (s + 1)) (y : ZMod (d.modulus ^ 2)).val (d.modulus ^ j) *
      powMod (d.modulus ^ (s + 1)) (1 + d.modulus) (w.val * d.modulus ^ (j + 1)) %
        d.modulus ^ (s + 1) =
      ((liftStep d s j y w : (ZMod (d.modulus ^ (s + 1)))ˣ) : ZMod (d.modulus ^ (s + 1))).val := by
  have : NeZero (d.modulus ^ s) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have : NeZero (d.modulus ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have hM : d.modulus ^ (s + 1) ≠ 0 := NeZero.ne _
  rw [← ZMod.val_natCast]
  congr 1
  rw [powMod_of_ne_zero hM, powMod_of_ne_zero hM, Nat.cast_mul,
    ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    liftStep, Units.val_mul, Units.val_pow_eq_pow_val, coe_liftMod2, coe_oneAddPowHom,
    toAdd_ofAdd, ZMod.val_natCast]
  congr 1
  exact pow_eq_pow_mod _ (one_add_pow_pow_eq_one d.modulus s)

/-- `liftStep` expressed in the `unitsEquivS d s` coordinates. -/
private theorem liftStep_eq_unitsEquivS (d : Desc) {s j : ℕ} (hj : j < s)
    (y : (ZMod (d.modulus ^ 2))ˣ) (w : ZMod (d.modulus ^ (s - (j + 1)))) :
    let p_s := (unitsEquivS d s).symm (liftMod2 d s y)
    let p_1 := (Paillier.unitsEquiv d.modulus d.coprime_totient).symm y
    let q : ZMod (d.modulus ^ (s - (j + 1))) :=
      (((Multiplicative.toAdd p_s.1).val / d.modulus : ℕ) : ZMod (d.modulus ^ (s - (j + 1))))
    liftStep d s j y w = unitsEquivS d s
      (Multiplicative.ofAdd ((((Multiplicative.toAdd p_1.1).val +
        d.modulus * (q + w).val) * d.modulus ^ j : ℕ) : ZMod (d.modulus ^ s)),
        powUnitEquiv d j ((powUnitEquiv d (s - 1)).symm p_1.2)) := by
  have : NeZero (d.modulus ^ s) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have : NeZero (d.modulus ^ (s - (j + 1))) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  set p_s := (unitsEquivS d s).symm (liftMod2 d s y)
  set p_1 := (Paillier.unitsEquiv d.modulus d.coprime_totient).symm y
  set a := (Multiplicative.toAdd p_s.1).val
  set b := a / d.modulus
  set q : ZMod (d.modulus ^ (s - (j + 1))) := (b : ZMod (d.modulus ^ (s - (j + 1))))
  obtain ⟨ha_mod, hb_pow⟩ := symm_unitsEquivS_liftMod2 d (by omega : 1 ≤ s) y
  have hb_eq : p_s.2 = (powUnitEquiv d (s - 1)).symm p_1.2 :=
    (powUnitEquiv d (s - 1)).injective <| by
      simpa only [MulEquiv.apply_symm_apply, powUnitEquiv_apply] using hb_pow
  have hlift : liftMod2 d s y = unitsEquivS d s p_s := (MulEquiv.apply_symm_apply _ _).symm
  have hone : oneAddPowHom d.modulus s
      (Multiplicative.ofAdd ((w.val * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s))) =
      unitsEquivS d s (Multiplicative.ofAdd ((w.val * d.modulus ^ (j + 1) : ℕ) :
        ZMod (d.modulus ^ s)), 1) := by
    rw [unitsEquivS_apply, map_one, mul_one]
  rw [liftStep, hlift, hone, ← map_pow, ← map_mul]
  congr 1
  refine Prod.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    have hfst_pow : (p_s ^ d.modulus ^ j).1 = p_s.1 ^ d.modulus ^ j :=
      map_pow (MonoidHom.fst _ _) p_s (d.modulus ^ j)
    simp only [Prod.fst_mul, hfst_pow, toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
    have hmul_mod : (((q + w).val * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s)) =
        (((b + w.val) * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s)) := by
      rw [show (q + w).val = (b + w.val) % d.modulus ^ (s - (j + 1)) by
        simp only [q, ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod], ZMod.natCast_eq_natCast_iff]
      have hmul := (Nat.mod_modEq (b + w.val) (d.modulus ^ (s - (j + 1)))).mul_right'
        (d.modulus ^ (j + 1))
      rwa [← pow_add, show s - (j + 1) + (j + 1) = s by omega] at hmul
    have hdiv_add : a = (Multiplicative.toAdd p_1.1).val + d.modulus * b := by
      change a = (Multiplicative.toAdd p_1.1).val + d.modulus * (a / d.modulus)
      rw [← ha_mod, Nat.mod_add_div]
    have hlin (t : ℕ) : ((Multiplicative.toAdd p_1.1).val + d.modulus * t) * d.modulus ^ j =
        (Multiplicative.toAdd p_1.1).val * d.modulus ^ j + t * d.modulus ^ (j + 1) := by
      rw [pow_succ']
      ring
    conv_lhs => rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd p_s.1)]
    rw [← Nat.cast_mul, ← Nat.cast_add, mul_comm (d.modulus ^ j) a, hdiv_add, hlin b, add_assoc,
      ← add_mul, Nat.cast_add, ← hmul_mod, ← Nat.cast_add, ← hlin (q + w).val]
  · have hsnd_pow : (p_s ^ d.modulus ^ j).2 = p_s.2 ^ d.modulus ^ j :=
      map_pow (MonoidHom.snd _ _) p_s (d.modulus ^ j)
    simp only [Prod.snd_mul, hsnd_pow, mul_one, powUnitEquiv_apply, hb_eq]

/-- The real DCR challenge distribution on `(ZMod (d.modulus ^ 2))ˣ`: `s ^ N` for uniform `s`. -/
private noncomputable def dcrRealUnitPMF (d : Desc) : PMF (ZMod (d.modulus ^ 2))ˣ :=
  (PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ).map (· ^ d.modulus)

/-- Shared world lift: for any law `μ` on the low base-`N` digit `a₀ : ZMod N`, pairing `a₀ ← μ`
with a uniform unit `b₁` modulo `N` via `Paillier.unitsEquiv` and applying `liftStep d s j` with
uniform high digits `w` produces `(a₀ + N * w) * N ^ j` paired with a uniform unit `u`. -/
private theorem bind_paillierLaw_liftStep (d : Desc) {s j : ℕ} (hj : j < s)
    (μ : PMF (ZMod d.modulus)) :
    (μ.bind fun a₀ =>
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun b₁ =>
        (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).map fun w =>
          liftStep d s j
            (Paillier.unitsEquiv d.modulus d.coprime_totient (Multiplicative.ofAdd a₀, b₁)) w) =
    μ.bind fun a₀ =>
      (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).bind fun w =>
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun u =>
          unitsEquivS d s
            (Multiplicative.ofAdd (((a₀.val + d.modulus * w.val) * d.modulus ^ j : ℕ) :
              ZMod (d.modulus ^ s)), u) := by
  have : NeZero (d.modulus ^ (s - (j + 1))) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  refine congrArg (PMF.bind μ) (funext fun a₀ => ?_)
  have hinner (b₁ : (ZMod d.modulus)ˣ) :
      (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).map (fun w =>
          liftStep d s j
            (Paillier.unitsEquiv d.modulus d.coprime_totient (Multiplicative.ofAdd a₀, b₁)) w) =
        (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).map fun w =>
          unitsEquivS d s
            (Multiplicative.ofAdd (((a₀.val + d.modulus * w.val) * d.modulus ^ j : ℕ) :
              ZMod (d.modulus ^ s)),
              powUnitEquiv d j ((powUnitEquiv d (s - 1)).symm b₁)) := by
    let y := Paillier.unitsEquiv d.modulus d.coprime_totient (Multiplicative.ofAdd a₀, b₁)
    set q : ZMod (d.modulus ^ (s - (j + 1))) :=
      (((Multiplicative.toAdd ((unitsEquivS d s).symm (liftMod2 d s y)).1).val / d.modulus : ℕ) :
        ZMod (d.modulus ^ (s - (j + 1))))
    relabel_uniform (Equiv.addLeft q) with w
    rw [liftStep_eq_unitsEquivS d hj y w]
    simp only [y, MulEquiv.symm_apply_apply, toAdd_ofAdd, Equiv.coe_addLeft]
    rfl
  simp_rw [hinner, ← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun w => ?_)
  relabel_uniform ((powUnitEquiv d (s - 1)).symm.trans (powUnitEquiv d j)).toEquiv

/-- In the real DCR world, `liftStep d s j y w` with uniform `w` has the exact law
`hybridUnitPMF d s (j + 1)`. -/
private theorem bind_dcrReal_liftStep (d : Desc) {s j : ℕ} (hj : j < s) :
    ((dcrRealUnitPMF d).bind fun y =>
      (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).map fun w => liftStep d s j y w) =
      hybridUnitPMF d s (j + 1) := by
  have : NeZero (d.modulus ^ (s - (j + 1))) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have hreal : dcrRealUnitPMF d =
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun b₁ =>
        Paillier.unitsEquiv d.modulus d.coprime_totient (Multiplicative.ofAdd 0, b₁) := by
    rw [dcrRealUnitPMF, ← Probability.PMF.uniformOfFintype_map_monoidHom
      (ZMod.unitsMap (dvd_pow_self d.modulus two_ne_zero)) (ZMod.unitsMap_surjective _),
      PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    change r ^ d.modulus =
      Paillier.oneAddPowHom d.modulus 1 *
        Paillier.powSelfHom d.modulus (ZMod.unitsMap (dvd_pow_self d.modulus two_ne_zero) r)
    rw [map_one, one_mul, Paillier.powSelfHom_unitsMap]
  rw [hreal, PMF.bind_map]
  refine (PMF.pure_bind (0 : ZMod d.modulus) fun a₀ =>
    (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun b₁ =>
      (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).map fun w =>
        liftStep d s j
          (Paillier.unitsEquiv d.modulus d.coprime_totient (Multiplicative.ofAdd a₀, b₁)) w
    ).symm.trans ?_
  rw [bind_paillierLaw_liftStep d hj (PMF.pure 0), PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun w => ?_)
  have hmul : (0 + d.modulus * w.val) * d.modulus ^ j = w.val * d.modulus ^ (j + 1) := by
    rw [pow_succ']
    ring
  simp only [ZMod.val_zero, hmul]

/-- In the random DCR world, `liftStep d s j y w` with uniform `w` has the exact law
`hybridUnitPMF d s j`. -/
private theorem bind_dcrRandom_liftStep (d : Desc) {s j : ℕ} (hj : j < s) :
    ((PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ).bind fun y =>
      (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).map fun w => liftStep d s j y w) =
      hybridUnitPMF d s j := by
  have : NeZero (d.modulus ^ (s - (j + 1))) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have : NeZero (d.modulus ^ (s - (j + 1) + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  let e1 : ZMod d.modulus × (ZMod d.modulus)ˣ ≃ (ZMod (d.modulus ^ 2))ˣ :=
    (Equiv.prodCongr Multiplicative.ofAdd (Equiv.refl _)).trans
      (Paillier.unitsEquiv d.modulus d.coprime_totient).toEquiv
  rw [← Probability.PMF.uniformOfFintype_map_equiv e1, PMF.bind_map,
    ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, e1, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  simp_rw [show ∀ x, (Paillier.unitsEquiv d.modulus d.coprime_totient).toEquiv x =
    Paillier.unitsEquiv d.modulus d.coprime_totient x from fun _ => rfl]
  rw [bind_paillierLaw_liftStep d hj (PMF.uniformOfFintype (ZMod d.modulus)),
    hybridUnitPMF_eq d (k := s - (j + 1) + 1) (by omega)]
  relabel_uniform (digitPackEquiv d.modulus (s - (j + 1))) with p
  have hlt : p.1.val + d.modulus * p.2.val < d.modulus ^ (s - (j + 1) + 1) := by
    have h1 : p.1.val < d.modulus := ZMod.val_lt p.1
    have h2 : p.2.val + 1 ≤ d.modulus ^ (s - (j + 1)) := ZMod.val_lt p.2
    rw [pow_succ']
    nlinarith
  have hval : (digitPackEquiv d.modulus (s - (j + 1)) p).val = p.1.val + d.modulus * p.2.val := by
    change ((p.1.val + d.modulus * p.2.val : ℕ) : ZMod (d.modulus ^ (s - (j + 1) + 1))).val = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  simp only [hval]

/-- The `j`-th hybrid game over `setup` at fixed expansion value `s₀`. -/
private noncomputable def hybridGame (setup : ℕ → PMF Desc) (s₀ : ℕ)
    (D : ℕ → ℕ × ℕ → ProbComp Bool) (n j : ℕ) : Game :=
  (setup n).bind fun d =>
    (hybridUnitPMF d s₀ j).bind fun u =>
      ProbComp.eval (D n (d.modulus, (u : ZMod (d.modulus ^ (s₀ + 1))).val))

private theorem hybridGame_zero (setup : ℕ → PMF Desc) (s : ℕ → ℕ)
    (D : ℕ → ℕ × ℕ → ProbComp Bool) (n : ℕ) :
    hybridGame setup (s n) D n 0 = sDcrWordRandomGame setup s D n := by
  simp only [hybridGame, sDcrWordRandomGame, Game.withSetup, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  exact congrArg (PMF.bind _) (funext fun d => by rw [hybridUnitPMF_zero])

private theorem hybridGame_self (setup : ℕ → PMF Desc) (s : ℕ → ℕ)
    (D : ℕ → ℕ × ℕ → ProbComp Bool) (n : ℕ) :
    hybridGame setup (s n) D n (s n) = sDcrWordRealGame setup s D n := by
  simp only [hybridGame, sDcrWordRealGame, Game.withSetup, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun d => ?_)
  rw [hybridUnitPMF_self, PMF.bind_map]
  rfl

/-- Shared world-comparison helper for `sdcrToDcr`: given any per-modulus unit law `unitLaw d`
whose lifted distribution under `liftStep d (s n) j` equals `hybridUnitPMF d (s n) (j + shift)`,
running `sdcrToDcr s D` on `unitLaw` is within `1 / 2 ^ n` of averaging `hybridGame ... (j + shift)`
over `sampleUniformInterval (s n) n`. -/
private theorem advantage_dcrWorld_sdcrToDcr_le (setup : ℕ → PMF Desc) (s : ℕ → ℕ)
    (D : ℕ → ℕ × ℕ → ProbComp Bool) (n shift : ℕ)
    (unitLaw : (d : Desc) → PMF (ZMod (d.modulus ^ 2))ˣ)
    (hlift : ∀ (d : Desc) {j : ℕ}, j < s n →
      ((unitLaw d).bind fun y =>
        (PMF.uniformOfFintype (ZMod (d.modulus ^ (s n - (j + 1))))).map fun w =>
          liftStep d (s n) j y w) =
        hybridUnitPMF d (s n) (j + shift)) :
    Game.advantage
      ((setup n).bind fun d => (unitLaw d).bind fun y =>
        ProbComp.eval (sdcrToDcr s D n (d.modulus, (y : ZMod (d.modulus ^ 2)).val)))
      ((ProbComp.eval (ProbComp.sampleUniformInterval (s n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => hybridGame setup (s n) D n (j + shift)) ≤
      1 / 2 ^ n := by
  let run (d : Desc) (j w : ℕ) : Game :=
    (unitLaw d).bind fun y =>
      ProbComp.eval (D n (d.modulus,
        powMod (d.modulus ^ (s n + 1)) (y : ZMod (d.modulus ^ 2)).val (d.modulus ^ j) *
          powMod (d.modulus ^ (s n + 1)) (1 + d.modulus) (w * d.modulus ^ (j + 1)) %
            d.modulus ^ (s n + 1)))
  let sampled (d : Desc) (j : ℕ) : Game :=
    (ProbComp.eval (ProbComp.sampleModNat
      (n + (encNat (d.modulus ^ (s n - (j + 1)))).length)
      (d.modulus ^ (s n - (j + 1))))).bind (run d j)
  have hinner (d : Desc) :
      ((unitLaw d).bind fun y =>
        ProbComp.eval (sdcrToDcr s D n (d.modulus, (y : ZMod (d.modulus ^ 2)).val))) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (s n) n)).bind fun j? =>
        j?.elim (PMF.pure false) (sampled d) := by
    unfold sdcrToDcr
    simp only [ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun j? => ?_)
    cases j? with
    | none => simp [PMF.bind_const]
    | some j =>
      simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, Option.elim_some,
        ProbComp.eval_bind, sampled, run]
      exact PMF.bind_comm _ _ _
  have hcomm :
      ((setup n).bind fun d => (unitLaw d).bind fun y =>
        ProbComp.eval (sdcrToDcr s D n (d.modulus, (y : ZMod (d.modulus ^ 2)).val))) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (s n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => (setup n).bind (sampled · j) := by
    simp_rw [hinner]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun j? => ?_)
    cases j? <;> simp [PMF.bind_const]
  rw [hcomm]
  refine Game.advantage_bind_le_of_support _ _ _ fun j? hj? => ?_
  cases j? with
  | none => simp
  | some j =>
    have hj : j < s n := ProbComp.lt_of_mem_support_sampleUniformInterval hj?
    simp only [Option.elim_some, hybridGame]
    refine Game.advantage_bind_le_of_support _ _ _ fun d _ => ?_
    have : NeZero (d.modulus ^ (s n - (j + 1))) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
    rw [← hlift d hj, PMF.bind_bind]
    have hrew : ((unitLaw d).bind fun y =>
        ((PMF.uniformOfFintype (ZMod (d.modulus ^ (s n - (j + 1))))).map
          (fun w => liftStep d (s n) j y w)).bind fun u =>
          ProbComp.eval (D n (d.modulus, (u : ZMod (d.modulus ^ (s n + 1))).val))) =
        (PMF.uniformOfFintype (ZMod (d.modulus ^ (s n - (j + 1))))).bind fun w =>
          run d j w.val := by
      simp_rw [PMF.bind_map, Function.comp_def, ← sdcrToDcr_arith_eq_liftStep]
      exact PMF.bind_comm _ _ _
    rw [hrew]
    exact Game.advantage_sampleModNat_zmod_le (d.modulus ^ (s n - (j + 1))) n (run d j)

/-- Concrete hybrid bound reducing word-level generalized `s`-DCR to standard `DCR`:
the `s`-DCR advantage of `D` at parameter `n` is at most `s n` times the standard DCR advantage of
`sdcrToDcr s D`, plus `(2 * s n + 1) / 2 ^ n`. -/
theorem advantage_sDcrWord_le_dcr (setup : ℕ → PMF Desc) (s : ℕ → ℕ)
    (D : ℕ → ℕ × ℕ → ProbComp Bool) (n : ℕ) :
    Game.advantage (sDcrWordRealGame setup s D n) (sDcrWordRandomGame setup s D n) ≤
      (s n : ℝ≥0) * Game.advantage (dcrRealGame setup (sdcrToDcr s D) n)
        (dcrRandomGame setup (sdcrToDcr s D) n) +
      (2 * s n + 1 : ℝ≥0) / 2 ^ n := by
  rw [Game.advantage_comm, ← hybridGame_zero setup s D n, ← hybridGame_self setup s D n]
  have hhyb := Game.advantage_hybrid_interval_le (s n) n (hybridGame setup (s n) D n)
  have h0 : Game.advantage
      ((ProbComp.eval (ProbComp.sampleUniformInterval (s n) n)).bind fun j? =>
        j?.elim (PMF.pure false) (hybridGame setup (s n) D n))
      (dcrRandomGame setup (sdcrToDcr s D) n) ≤ 1 / 2 ^ n := by
    rw [Game.advantage_comm]
    have h := advantage_dcrWorld_sdcrToDcr_le setup s D n 0
      (fun d => PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ)
      (fun d _ hj => by simpa only [Nat.add_zero] using bind_dcrRandom_liftStep d hj)
    simpa only [dcrRandomGame, Game.withSetup, dcrRandomExperiment, ProbComp.eval_bind,
      ProbComp.eval_uniform, Nat.add_zero] using h
  have h1 : Game.advantage
      ((ProbComp.eval (ProbComp.sampleUniformInterval (s n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => hybridGame setup (s n) D n (j + 1))
      (dcrRealGame setup (sdcrToDcr s D) n) ≤ 1 / 2 ^ n := by
    rw [Game.advantage_comm]
    have h := advantage_dcrWorld_sdcrToDcr_le setup s D n 1 dcrRealUnitPMF
      (fun d _ hj => bind_dcrReal_liftStep d hj)
    simpa only [dcrRealGame, Game.withSetup, dcrRealExperiment, dcrRealUnitPMF, PMF.bind_map,
      Function.comp_def, ProbComp.eval_bind, ProbComp.eval_uniform] using h
  have havg := Game.advantage_four_hop_le h0 h1
  rw [Game.advantage_comm (dcrRandomGame setup (sdcrToDcr s D) n)] at havg
  refine hhyb.trans ?_
  calc (s n : ℝ≥0) * Game.advantage _ _ + ((2 : ℝ≥0) ^ n)⁻¹
      ≤ (s n : ℝ≥0) * (1 / 2 ^ n + Game.advantage (dcrRealGame setup (sdcrToDcr s D) n)
          (dcrRandomGame setup (sdcrToDcr s D) n) + 1 / 2 ^ n) + ((2 : ℝ≥0) ^ n)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left havg zero_le) le_rfl
    _ = (s n : ℝ≥0) * Game.advantage (dcrRealGame setup (sdcrToDcr s D) n)
          (dcrRandomGame setup (sdcrToDcr s D) n) + (2 * s n + 1 : ℝ≥0) / 2 ^ n := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring

/-- **Step toward the generalized `s`-DCR reduction from standard `DCR`** (after Damgård and Jurik,
PKC 2001; primary-source theorem-level verification is tracked in `#5293`): for every
polynomial-time unary expansion schedule `s : ℕ → ℕ`, if `DCR setup` holds, then `sDcrWordRealGame`
and `sDcrWordRandomGame` are indistinguishable against all uniform strict-PPT distinguishers. -/
theorem DCR.indistinguishable_sDcrWord {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) {setup : ℕ → PMF Desc} (hDCR : DCR setup) :
    Game.Indistinguishable (sDcrWordRealGame setup s) (sDcrWordRandomGame setup s)
      (fun D => IsPPTOn encModulusChallengeInput encBool (fun x => D x.1 x.2)) := by
  intro D hD
  have hpoly : PolynomiallyBounded s := by
    have h := hs.polyBounded_length
    simp only [encUnary_apply, List.length_replicate] at h
    exact h.polynomiallyBounded
  have hbase := hDCR (sdcrToDcr s D) (isPPTOn_sdcrToDcr hs hD)
  have hterm1 : Negligible fun n => (s n : ℝ≥0) *
      Game.advantage (dcrRealGame setup (sdcrToDcr s D) n)
        (dcrRandomGame setup (sdcrToDcr s D) n) :=
    hbase.polynomiallyBounded_mul hpoly
  have hpoly2 : PolynomiallyBounded fun n => 2 * s n + 1 :=
    (PolynomiallyBounded.const 2 |>.mul hpoly).add (PolynomiallyBounded.const 1)
  have hterm2 : Negligible fun n => (2 * s n + 1 : ℝ≥0) / 2 ^ n := by
    have hinv : Negligible fun n => ((2 : ℝ≥0) ^ n)⁻¹ := by
      simpa only [one_div] using negligible_one_div_two_pow
    simpa only [div_eq_mul_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      hinv.polynomiallyBounded_mul hpoly2
  exact negligible_of_le (hterm1.add hterm2) (advantage_sDcrWord_le_dcr setup s D)

end SDcrToDcr

/-! ### Link to the typed fixed-modulus reduction `djCpaToSDcr` -/

private theorem powMod_mul_val_pow_eq_ciphertext (N s : ℕ) [NeZero N] (m : ℕ)
    (u : (ZMod (N ^ (s + 1)))ˣ) :
    powMod (N ^ (s + 1)) (1 + N) m *
        ((u ^ (N ^ s) : (ZMod (N ^ (s + 1)))ˣ) : ZMod (N ^ (s + 1))).val % N ^ (s + 1) =
      ciphertext N s m (unitOrOne N
        ((ZMod.unitsMap (dvd_pow_self N (Nat.succ_ne_zero s)) u : ZMod N)).val) := by
  have : NeZero (N ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
  have hM : N ^ (s + 1) ≠ 0 := NeZero.ne _
  rw [unitOrOne_val_coe_unit]
  refine Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)
    (Nat.mod_lt _ (Nat.pos_of_ne_zero hM)) ?_
  · rw [natCast_ciphertext (NeZero.ne N) s m, ← coe_liftUnitS N s, ← Units.val_pow_eq_pow_val,
      ← powSelfHomS_apply, powSelfHomS_unitsMap]
    simp only [powMod_of_ne_zero hM, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]
  · unfold ciphertext
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero hM)

/-- **The certified distinguisher runs the typed reduction.** On every positive modulus `N` and
least representative of any unit `y : (ZMod (N ^ (s n + 1)))ˣ`, the word distinguisher
`sdcrDistinguisher s adversary bit n` is, as a program, `djCpaToSDcr (fun _ => N) s bit` on
`typedAdversary s adversary n N`. -/
private theorem sdcrDistinguisher_eq_djCpaToSDcr (s : ℕ → ℕ) (adversary : AdversaryOf ℕ)
    (bit : Bool) (n N : ℕ) [NeZero N] (y : (ZMod (N ^ (s n + 1)))ˣ) :
    sdcrDistinguisher s adversary bit n (N, (y : ZMod (N ^ (s n + 1))).val) =
      djCpaToSDcr (fun _ => N) s bit (typedAdversary s adversary n N) n y := by
  have hy : (y : ZMod (N ^ (s n + 1))).val.Coprime N :=
    (ZMod.val_coe_unit_coprime y).coprime_dvd_right (dvd_pow_self N (Nat.succ_ne_zero _))
  rw [sdcrDistinguisher, dite_eq_left ⟨NeZero.ne N, hy⟩]
  congr 1
  exact Units.ext (by simp)

/-! ### IND-CPA hops and asymptotic security under `DCR` -/

private theorem advantage_encrypt_sDcrReal_le (d : Desc) (s n : ℕ)
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) (adversary : AdversaryOf ℕ) (state : List Bool)
    (m : ℕ) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.modulus).length) d.modulus)).bind
        fun r => ProbComp.eval (adversary.guess n state
          (encNat (ciphertext d.modulus s m (unitOrOne d.modulus r)))))
      ((PMF.uniformOfFintype (ZMod (d.modulus ^ (s + 1)))ˣ).bind fun u =>
        ProbComp.eval (adversary.guess n state
          (encNat (powMod (d.modulus ^ (s + 1)) (1 + d.modulus) m *
            ((u ^ (d.modulus ^ s) : (ZMod (d.modulus ^ (s + 1)))ˣ) :
              ZMod (d.modulus ^ (s + 1))).val % d.modulus ^ (s + 1))))) ≤
      5 / 2 ^ n := by
  have : NeZero (d.modulus ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  let K : ℕ → Game := fun x => ProbComp.eval (adversary.guess n state
    (encNat (ciphertext d.modulus s m (unitOrOne d.modulus x))))
  convert Game.advantage_sampleModNat_units_le
    d.property.prime_fst d.property.prime_snd d.property.fst_ne_snd
    hsize.1 hsize.2 K using 2
  rw [← Probability.PMF.uniformOfFintype_map_monoidHom
    (ZMod.unitsMap (dvd_pow_self d.modulus (Nat.succ_ne_zero s))) (ZMod.unitsMap_surjective _),
    PMF.bind_map]
  exact congrArg _ (funext fun u => by
    simp only [Function.comp_apply, K, powMod_mul_val_pow_eq_ciphertext])

private theorem sDcrWordRandomGame_sdcrDistinguisher_false_eq_true (setup : ℕ → PMF Desc)
    (s : ℕ → ℕ) (adversary : AdversaryOf ℕ) (n : ℕ) :
    sDcrWordRandomGame setup s (sdcrDistinguisher s adversary false) n =
      sDcrWordRandomGame setup s (sdcrDistinguisher s adversary true) n := by
  simp only [sDcrWordRandomGame, Game.withSetup, sdcrDistinguisher_eq_djCpaToSDcr]
  exact congrArg _ (funext fun d =>
    eval_sDcrRandomGame_djCpaToSDcr (fun _ => d.modulus) s
      (typedAdversary s adversary n d.modulus) n)

private theorem advantage_publicKeyGameOn_sDcrWordRealGame_le {setup : ℕ → PMF Desc}
    {s : ℕ → ℕ} {n : ℕ}
    (hsize : ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : AdversaryOf ℕ) (bit : Bool) :
    Game.advantage
      (publicKeyGameOn (validMessages s) ((setup n).map fun d => encNat d.modulus)
        (encrypt s) adversary bit n)
      (sDcrWordRealGame setup s (sdcrDistinguisher s adversary bit) n) ≤ 5 / 2 ^ n := by
  simp only [publicKeyGameOn, encrypt, sDcrWordRealGame, Game.withSetup, sdcrDistinguisher_eq_word,
    ProbComp.eval_uniform, pmf_norm, ofBits_encNat]
  peel_binds d
  have hd_valid (u : (ZMod (d.modulus ^ (s n + 1)))ˣ) :
      d.modulus ≠ 0 ∧
        Nat.gcd ((u ^ d.modulus ^ s n : (ZMod (d.modulus ^ (s n + 1)))ˣ) :
          ZMod (d.modulus ^ (s n + 1))).val d.modulus = 1 :=
    ⟨NeZero.ne _,
      (ZMod.val_coe_unit_coprime _).coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero _))⟩
  simp only [ite_eq_left (hd_valid _), ProbComp.eval_bind, apply_ite ProbComp.eval]
  peel_binds choice
  by_cases hv : validMessages s n (encNat d.modulus) choice.msg₀ choice.msg₁ = true
  · simp only [hv, ↓reduceIte]
    exact advantage_encrypt_sDcrReal_le d (s n) n (hsize d d_mem) adversary choice.state _
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const,
      Game.advantage_self, zero_le]

/-- Concrete CPA-to-`s`-DCR transfer for any key generator whose public-key marginal is within `ε`
statistical distance (`CloseTo`) of `(setup n).map (fun d => encNat d.modulus)`, where all
`setup n` primes have at least `n` bits. -/
theorem advantage_gameOn_le_sDcrWord_of_closeTo
    {s : ℕ → ℕ} {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {setup : ℕ → PMF Desc} {n : ℕ} {ε : ℝ≥0}
    (hclose : CloseTo ((ProbComp.eval (keyGen n)).map Prod.fst)
      ((setup n).map fun d => encNat d.modulus) ε)
    (hsize : ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : AdversaryOf ℕ) :
    Encryption.advantage (gameOn (validMessages s) keyGen (encrypt s) adversary) n ≤
      Game.advantage (sDcrWordRealGame setup s (sdcrDistinguisher s adversary false) n)
        (sDcrWordRandomGame setup s (sdcrDistinguisher s adversary false) n) +
      Game.advantage (sDcrWordRealGame setup s (sdcrDistinguisher s adversary true) n)
        (sDcrWordRandomGame setup s (sdcrDistinguisher s adversary true) n) +
      (2 * ε + 10 / 2 ^ n) := by
  have hclose_hop (bit : Bool) :
      Game.advantage (ProbComp.eval (gameOn (validMessages s) keyGen (encrypt s) adversary bit n))
        (publicKeyGameOn (validMessages s) ((setup n).map fun d => encNat d.modulus)
          (encrypt s) adversary bit n) ≤ ε := by
    rw [eval_gameOn_eq_publicKeyGameOn]
    simp only [publicKeyGameOn, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    exact Game.advantage_bind_le_of_closeTo hclose _
  game_trans using [hclose_hop false,
    advantage_publicKeyGameOn_sDcrWordRealGame_le (s := s) hsize adversary false, le_rfl,
    sDcrWordRandomGame_sdcrDistinguisher_false_eq_true setup s adversary n, le_rfl,
    advantage_publicKeyGameOn_sDcrWordRealGame_le (s := s) hsize adversary true, hclose_hop true]

/-- **Step toward Damgård–Jurik IND-CPA security under `DCR` via `CloseTo`** (after Damgård and
Jurik, PKC 2001; closing the remaining decryption-efficiency, concrete-generator, and
primary-source registration gaps is tracked in `#5293`): for every polynomial-time unary expansion
schedule `s : ℕ → ℕ`, if a key generator's public-key marginal is within negligible statistical
distance (`CloseTo`) of a balanced-modulus law `setup` whose primes have at least `n` bits, and
standard `DCR` holds relative to `setup`, then `(keyGen, encrypt s)` satisfies
`Encryption.INDCPAOn (validMessages s) encNat`. -/
theorem DCR.indcpaOn_of_closeTo
    {s : ℕ → ℕ} (hs : ComputableInPolyTime s encUnary encUnary)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {setup : ℕ → PMF Desc} {ε : ℕ → ℝ≥0}
    (hclose : ∀ n, CloseTo ((ProbComp.eval (keyGen n)).map Prod.fst)
      ((setup n).map fun d => encNat d.modulus) (ε n))
    (hneg : Negligible ε)
    (hsize : ∀ n, ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR setup) :
    INDCPAOn (validMessages s) encNat keyGen (encrypt s) := by
  have hsDCR := DCR.indistinguishable_sDcrWord hs hDCR
  intro adversary hA
  have hD (bit : Bool) :=
    hsDCR (sdcrDistinguisher s adversary bit) (isPPTOn_sdcrDistinguisher hs hA bit)
  negligible using fun n =>
    advantage_gameOn_le_sDcrWord_of_closeTo (hclose n) (hsize n) adversary

/-- **Step toward Damgård–Jurik IND-CPA security under standard `DCR`** (after Damgård and Jurik,
PKC 2001; closing the remaining decryption-efficiency, concrete-generator, and primary-source
registration gaps is tracked in `#5293`): for every polynomial-time unary expansion schedule
`s : ℕ → ℕ` (including every constant `s₀ : ℕ` via `ComputableInPolyTime.const s₀`) and every
balanced-modulus generator `gen` whose primes have at least `n` bits (`hsize`), if `DCR` holds
relative to `gen`, then `(Paillier.keyGen gen, encrypt s)` satisfies
`Encryption.INDCPAOn (validMessages s) encNat`. -/
theorem DCR.indcpaOn_damgardJurik
    {s : ℕ → ℕ} (hs : ComputableInPolyTime s encUnary encUnary)
    {gen : ℕ → ProbComp Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    INDCPAOn (validMessages s) encNat (Paillier.keyGen gen) (encrypt s) :=
  DCR.indcpaOn_of_closeTo hs (fun n => by
    have hpk : (ProbComp.eval (Paillier.keyGen gen n)).map Prod.fst =
        (ProbComp.eval (gen n)).map fun d => encNat d.modulus := by
      simp only [Paillier.keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map]
      exact PMF.bind_pure_comp _ _
    rw [hpk]
    exact CloseTo.refl _) negligible_zero hsize hDCR

/-! ### Checked boundary and instantiation witnesses -/

/-- Boundary check for `validMessages` at `N = 35 = 5 * 7`, `s = 2` (`N ^ 2 = 1225`): messages
strictly below `1225` are admitted, while `1225` itself is rejected. -/
private example :
    validMessages (fun _ => 2) 0 (encNat 35) 42 1224 = true ∧
    validMessages (fun _ => 2) 0 (encNat 35) 1225 0 = false := by
  simp [validMessages]

/-- Non-vacuity witness for `decrypt_encrypt` at balanced modulus `5 * 7 = 35` and `s = 2`:
`s = 2 < minFac 35 = 5` and `m = 42 < 35 ^ 2 = 1225`. -/
private example (ct : List Bool)
    (hct : ct ∈ (ProbComp.eval (encrypt (fun _ => 2) 0 (encNat 35) 42)).support) :
    decrypt 2 (encProd encNat encNat (35, 24)) ct = encNat 42 := by
  let d : Desc := ⟨(5, 7), ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  have hkeys : (encNat 35, encProd encNat encNat (35, 24)) ∈
      (ProbComp.eval (Paillier.keyGen (fun _ => pure d) 0)).support := by
    simp [Paillier.keyGen, d, Desc.modulus, Desc.totient, Desc.p, Desc.q]
  have hmf : 2 < (35 : ℕ).minFac := by
    have hp : (35 : ℕ).minFac.Prime := Nat.minFac_prime (by decide)
    have hd : (35 : ℕ).minFac ∣ 35 := Nat.minFac_dvd 35
    have h2 : (35 : ℕ).minFac ≠ 2 := fun h => by rw [h] at hd; revert hd; decide
    have hge := hp.two_le
    omega
  exact decrypt_encrypt (s := fun _ => 2) (gen := fun _ => pure d) hkeys
    (by simpa only [ofBits_encNat] using hmf) (by simp only [ofBits_encNat]; decide)
    (by simpa [ofBits_encNat] using hct)

/-- Fixed-constant specialization of `DCR.indcpaOn_damgardJurik` for any constant `s₀ : ℕ`. -/
private example (s₀ : ℕ) {gen : ℕ → ProbComp Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    INDCPAOn (validMessages fun _ => s₀) encNat (Paillier.keyGen gen) (encrypt fun _ => s₀) :=
  DCR.indcpaOn_damgardJurik (ComputableInPolyTime.const s₀) hsize hDCR

end Cslib.Crypto.DamgardJurik
