/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Init
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Data.Nat.ChineseRemainder
import CslibFrontier.Foundations.Algebra.Group.PowerResidue
import CslibFrontier.Foundations.Data.ZMod.CRTUnits
import CslibFrontier.Probability.PMF.Uniform

/-!
# Naccache–Stern Higher-Residuosity Additively Homomorphic Encryption

This module formalizes the algebraic and distributional core of the Naccache–Stern probabilistic
higher-residuosity additively homomorphic public-key encryption scheme (Naccache and Stern, CCS
1998) over an RSA modulus `n = p * q` with message modulus `σ = ∏ i, s i` dividing
`φ = (p - 1) * (q - 1)`.

## Scope

This module formalizes key validity (`ValidKey`), encryption `enc g σ m r = g ^ m * r ^ σ`,
computable Pohlig–Hellman per-prime discrete-logarithm extraction (`decResidue`) combined via
computable Chinese Remainder recombination (`dec`), exact decryption correctness, general additive
and scalar ciphertext homomorphisms (`dec_mul`, `dec_pow`), `σ`-th power subgroup characterization
(`isSigmaResidue_iff_pow_cofactor_eq_one`, `enc_isSigmaResidue_iff`), the non-existence
obstruction when a prime factor `s i` divides both `p - 1` and `q - 1` (`not_validKey_of_dvd_both`),
and exact `PMF` shift, mod-`σ`, and rerandomization invariances (`eval_encProb_eq_mod`,
`eval_rerand_encProb`, `eval_encProb_mul_eq`), following the standard textbook presentation of
Naccache and Stern (CCS 1998) without a local PDF check (so no page or numbered theorem locators
are claimed). The computational higher-residuosity assumption and its reduction to integer
factoring are formalized in `CslibFrontier.Crypto.Computational.HigherResiduosity`, and the
word-level encryption scheme and IND-CPA security reduction are in
`CslibFrontier.Crypto.Computational.NaccacheStern.Security`; word-level polynomial-time key
generation remains out of scope.

## Main definitions

* `Cslib.Crypto.NaccacheStern.totientVal`, `Cslib.Crypto.NaccacheStern.msgModulus`:
  totient product `(p - 1) * (q - 1)` and squarefree message space modulus
  `σ = ((List.finRange k).map s).prod`.
* `Cslib.Crypto.NaccacheStern.ValidKey`: valid Naccache–Stern key parameters `(p, q, s, g)` where
  `p ≠ q` are prime, `s` consists of pairwise distinct primes with `σ ∣ φ`, `Nat.Coprime σ (φ / σ)`,
  and `g ^ (φ / s i) ≠ 1` for every `i`.
* `Cslib.Crypto.NaccacheStern.enc`, `Cslib.Crypto.NaccacheStern.decResidue`,
  `Cslib.Crypto.NaccacheStern.dec`: Naccache–Stern encryption, computable bounded per-prime residue
  extraction, and CRT decryption.
* `Cslib.Crypto.NaccacheStern.IsSigmaResidue`: `σ`-th power residuosity predicate in
  `(ZMod (p * q))ˣ`.
* `Cslib.Crypto.NaccacheStern.rerand`, `Cslib.Crypto.NaccacheStern.encProb`: probabilistic
  ciphertext rerandomization and probabilistic encryption over `(ZMod (p * q))ˣ`.

## Main results

* `Cslib.Crypto.NaccacheStern.decResidue_enc`, `Cslib.Crypto.NaccacheStern.dec_enc_mod`,
  `Cslib.Crypto.NaccacheStern.dec_enc`: exact per-prime residue extraction and CRT decryption
  correctness for all `m < msgModulus s`.
* `Cslib.Crypto.NaccacheStern.dec_mul`, `Cslib.Crypto.NaccacheStern.dec_pow`: additive and
  scalar homomorphisms modulo `msgModulus s`.
* `Cslib.Crypto.NaccacheStern.isSigmaResidue_iff_pow_cofactor_eq_one`,
  `Cslib.Crypto.NaccacheStern.enc_isSigmaResidue_iff`,
  `Cslib.Crypto.NaccacheStern.enc_same_coset_iff`: subgroup characterization of `σ`-th residues and
  pairwise coset disjointness.
* `Cslib.Crypto.NaccacheStern.not_validKey_of_dvd_both`: impossibility of `ValidKey` whenever a
  factor `s i` divides both `p - 1` and `q - 1`.
* `Cslib.Crypto.NaccacheStern.eval_encProb_eq_mod`,
  `Cslib.Crypto.NaccacheStern.eval_rerand_encProb`,
  `Cslib.Crypto.NaccacheStern.eval_encProb_mul_eq`: exact `PMF` plaintext reduction mod `σ`,
  rerandomization invariance, and homomorphic distribution equality.

Supporting interface lemmas `Cslib.Crypto.NaccacheStern.enc_mul_enc`,
`Cslib.Crypto.NaccacheStern.enc_pow` and
`Cslib.Crypto.NaccacheStern.ValidKey.orderOf_gen_pow_cofactor` are also provided.
-/

public section

namespace Cslib.Crypto.NaccacheStern

open Cslib.ForMathlib.ZMod Cslib.Probability

/-! ### Message modulus and key validity -/

/-- Euler totient formula `(p - 1) * (q - 1)` for distinct primes `p` and `q`. -/
abbrev totientVal (p q : ℕ) : ℕ := (p - 1) * (q - 1)

/-- Message-space modulus `σ = ∏ i : Fin k, s i`, computed as a list product for kernel
computability and direct use with `Nat.chineseRemainderOfList`. -/
abbrev msgModulus {k : ℕ} (s : Fin k → ℕ) : ℕ := ((List.finRange k).map s).prod

/-- Indexing function into a list `s : List ℕ` over `Fin s.length`. -/
abbrev listFactors (s : List ℕ) (i : Fin s.length) : ℕ := s[i]

private theorem msgModulus_eq_prod {k : ℕ} (s : Fin k → ℕ) : msgModulus s = ∏ i : Fin k, s i := by
  dsimp only [msgModulus]
  rw [← List.prod_toFinset s (List.nodup_finRange k), List.toFinset_finRange]

/-- Every factor `s i` divides the message modulus `msgModulus s`. -/
theorem dvd_msgModulus {k : ℕ} (s : Fin k → ℕ) (i : Fin k) : s i ∣ msgModulus s :=
  List.dvd_prod (List.mem_map_of_mem (List.mem_finRange i))

/-- Positivity of `msgModulus s` when every factor `s i` is positive. -/
theorem msgModulus_pos {k : ℕ} {s : Fin k → ℕ} (hs : ∀ i, 0 < s i) :
    0 < msgModulus s := by
  refine List.prod_pos ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  exact hs i

/-- Valid Naccache–Stern key parameters `(p, q, s, g)`. -/
structure ValidKey (p q k : ℕ) (s : Fin k → ℕ) (g : (ZMod (p * q))ˣ) : Prop where
  /-- First prime factor `p`. -/
  p_prime : p.Prime
  /-- Second prime factor `q`. -/
  q_prime : q.Prime
  /-- The two primes are distinct. -/
  p_ne_q : p ≠ q
  /-- Every message-space factor `s i` is prime. -/
  s_prime : ∀ i, (s i).Prime
  /-- The message-space prime factors are pairwise distinct. -/
  s_pairwise_ne : ∀ i j, i ≠ j → s i ≠ s j
  /-- The message modulus `σ = ∏ i, s i` divides `φ(n) = (p - 1) * (q - 1)`. -/
  sigma_dvd_totient : msgModulus s ∣ totientVal p q
  /-- `σ` is coprime to its cofactor `φ(n) / σ`. -/
  coprime_sigma_cofactor : Nat.Coprime (msgModulus s) (totientVal p q / msgModulus s)
  /-- Each projection base `g ^ (φ(n) / s i)` is non-identity. -/
  gen_nontrivial : ∀ i, g ^ (totientVal p q / s i) ≠ 1

/-- Decidability of `ValidKey p q k s g` for concrete key verification. -/
instance instDecidableValidKey (p q k : ℕ) (s : Fin k → ℕ) (g : (ZMod (p * q))ˣ) :
    Decidable (ValidKey p q k s g) :=
  decidable_of_iff
    (p.Prime ∧ q.Prime ∧ p ≠ q ∧ (∀ i, (s i).Prime) ∧ (∀ i j, i ≠ j → s i ≠ s j) ∧
      msgModulus s ∣ totientVal p q ∧
      Nat.Coprime (msgModulus s) (totientVal p q / msgModulus s) ∧
      ∀ i, g ^ (totientVal p q / s i) ≠ 1)
    ⟨fun ⟨hp, hq, hpq, hsp, hsn, hdvd, hcop, hgen⟩ =>
      ⟨hp, hq, hpq, hsp, hsn, hdvd, hcop, hgen⟩,
     fun h =>
      ⟨h.p_prime, h.q_prime, h.p_ne_q, h.s_prime, h.s_pairwise_ne, h.sigma_dvd_totient,
       h.coprime_sigma_cofactor, h.gen_nontrivial⟩⟩

private theorem pow_totientVal_eq_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (u : (ZMod (p * q))ˣ) : u ^ totientVal p q = 1 :=
  units_pow_eq_one_of_sub_one_dvd hp hq hpq (dvd_mul_right _ _) (dvd_mul_left _ _) u

private theorem ValidKey.s_coprime {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) {i j : Fin k} (hij : i ≠ j) : Nat.Coprime (s i) (s j) :=
  (Nat.coprime_primes (hkey.s_prime i) (hkey.s_prime j)).mpr (hkey.s_pairwise_ne i j hij)

private theorem ValidKey.s_pos {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) (i : Fin k) : 0 < s i :=
  (hkey.s_prime i).pos

private theorem ValidKey.pow_genSlice_eq_one {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) (i : Fin k) :
    (g ^ (totientVal p q / s i)) ^ s i = 1 := by
  have hdvd_phi : s i ∣ totientVal p q :=
    dvd_trans (dvd_msgModulus s i) hkey.sigma_dvd_totient
  rw [← pow_mul, Nat.div_mul_cancel hdvd_phi]
  exact pow_totientVal_eq_one hkey.p_prime hkey.q_prime hkey.p_ne_q g

private theorem ValidKey.orderOf_genSlice_eq {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) (i : Fin k) :
    orderOf (g ^ (totientVal p q / s i)) = s i := by
  have hord_dvd := orderOf_dvd_of_pow_eq_one (hkey.pow_genSlice_eq_one i)
  rcases (hkey.s_prime i).eq_one_or_self_of_dvd _ hord_dvd with h1 | hself
  · exact absurd (orderOf_eq_one_iff.mp h1) (hkey.gen_nontrivial i)
  · exact hself

/-! ### Encryption, Pohlig–Hellman residue extraction, and CRT decryption -/

/-- Naccache–Stern encryption of `m : ℕ` with unit randomness `r : (ZMod (p * q))ˣ`:
`g ^ m * r ^ σ`. -/
@[expose] def enc (p q : ℕ) {k : ℕ} (s : Fin k → ℕ) (g : (ZMod (p * q))ˣ) (m : ℕ)
    (r : (ZMod (p * q))ˣ) : (ZMod (p * q))ˣ :=
  g ^ m * r ^ msgModulus s

/-- Computable per-prime residue extraction over `List.range s_i`: returns the smallest `m < s_i`
satisfying `(g ^ (φ / s_i)) ^ m = c ^ (φ / s_i)`. -/
@[expose] def decResidue (p q s_i : ℕ) (g c : (ZMod (p * q))ˣ) : Option ℕ :=
  (List.range s_i).find? fun m =>
    (g ^ (totientVal p q / s_i)) ^ m == c ^ (totientVal p q / s_i)

/-- Computable Naccache–Stern CRT decryption: extracts `m mod (s i)` via `decResidue` for every
`i : Fin k` and recombines them modulo `msgModulus s` using `Nat.chineseRemainderOfList`. -/
@[expose] def dec (p q : ℕ) {k : ℕ} (s : Fin k → ℕ) (g c : (ZMod (p * q))ˣ) : Option ℕ :=
  if hco : ∀ i j : Fin k, i ≠ j → Nat.Coprime (s i) (s j) then
    if _hsome : ∀ i : Fin k, (decResidue p q (s i) g c).isSome then
      some (Nat.chineseRemainderOfList (fun i => (decResidue p q (s i) g c).getD 0) s
        (List.finRange k)
        ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco i j hij)).val
    else none
  else none

private theorem dec_of_pairwise {p q k : ℕ} (s : Fin k → ℕ) (g c : (ZMod (p * q))ˣ)
    (hco : ∀ i j : Fin k, i ≠ j → Nat.Coprime (s i) (s j))
    (hsome : ∀ i : Fin k, (decResidue p q (s i) g c).isSome) :
    dec p q s g c =
      some (Nat.chineseRemainderOfList (fun i => (decResidue p q (s i) g c).getD 0) s
        (List.finRange k)
        ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco i j hij)).val := by
  rw [dec, dite_eq_left_of_eq_true (eq_true hco), dite_eq_left_of_eq_true (eq_true hsome)]

/-- Encrypting the sum of two plaintexts with multiplied randomness equals the product of their
ciphertexts. -/
theorem enc_mul_enc (p q : ℕ) {k : ℕ} (s : Fin k → ℕ) (g : (ZMod (p * q))ˣ)
    (m₁ m₂ : ℕ) (r₁ r₂ : (ZMod (p * q))ˣ) :
    enc p q s g m₁ r₁ * enc p q s g m₂ r₂ = enc p q s g (m₁ + m₂) (r₁ * r₂) := by
  simp only [enc, pow_add, mul_pow]
  exact mul_mul_mul_comm _ _ _ _

/-- Raising a ciphertext to scalar `a : ℕ` scales the plaintext by `a` and raises randomness to
`a`. -/
theorem enc_pow (p q : ℕ) {k : ℕ} (s : Fin k → ℕ) (g : (ZMod (p * q))ˣ)
    (m a : ℕ) (r : (ZMod (p * q))ˣ) :
    enc p q s g m r ^ a = enc p q s g (a * m) (r ^ a) := by
  simp only [enc, mul_pow, ← pow_mul, Nat.mul_comm m a, Nat.mul_comm (msgModulus s) a]

private theorem pow_cofactor_enc {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) (i : Fin k) (m : ℕ) (r : (ZMod (p * q))ˣ) :
    enc p q s g m r ^ (totientVal p q / s i) =
      (g ^ (totientVal p q / s i)) ^ (m % s i) := by
  have hdvd_s : s i ∣ msgModulus s := dvd_msgModulus s i
  have hdvd_phi : s i ∣ totientVal p q := dvd_trans hdvd_s hkey.sigma_dvd_totient
  have hmul_div : msgModulus s * (totientVal p q / s i) =
      (msgModulus s / s i) * totientVal p q := by
    rcases hdvd_s with ⟨u, hu⟩
    rw [hu, Nat.mul_div_cancel_left u (hkey.s_pos i)]
    calc
      s i * u * (totientVal p q / s i) = u * (s i * (totientVal p q / s i)) := by ring
      _ = u * totientVal p q := by rw [Nat.mul_div_cancel' hdvd_phi]
  rw [enc, mul_pow, ← pow_mul, ← pow_mul, hmul_div,
    Nat.mul_comm (msgModulus s / s i) (totientVal p q), pow_mul r (totientVal p q),
    pow_totientVal_eq_one hkey.p_prime hkey.q_prime hkey.p_ne_q r,
    one_pow, mul_one, mul_comm m _, pow_mul]
  exact pow_eq_pow_mod m (hkey.pow_genSlice_eq_one i)

private theorem decResidue_eq_some_iff {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) (i : Fin k) (c : (ZMod (p * q))ˣ) (d : ℕ) :
    decResidue p q (s i) g c = some d ↔
      d < s i ∧ (g ^ (totientVal p q / s i)) ^ d = c ^ (totientVal p q / s i) := by
  have hinj : ∀ a b : ℕ, a < s i → b < s i →
      (g ^ (totientVal p q / s i)) ^ a = (g ^ (totientVal p q / s i)) ^ b → a = b := by
    intro a b ha hb heq
    have hlt_ord_a : a < orderOf (g ^ (totientVal p q / s i)) := by
      rw [hkey.orderOf_genSlice_eq i]; exact ha
    have hlt_ord_b : b < orderOf (g ^ (totientVal p q / s i)) := by
      rw [hkey.orderOf_genSlice_eq i]; exact hb
    exact pow_injOn_Iio_orderOf hlt_ord_a hlt_ord_b heq
  constructor
  · intro hdec
    have hmem := List.mem_of_find?_eq_some hdec
    have hsat := List.find?_some hdec
    rw [List.mem_range] at hmem
    rw [beq_iff_eq] at hsat
    exact ⟨hmem, hsat⟩
  · rintro ⟨hd, heq⟩
    have hne : decResidue p q (s i) g c ≠ none := by
      intro hnone
      rw [decResidue, List.find?_eq_none] at hnone
      have hbad := hnone d (List.mem_range.mpr hd)
      simp only [beq_iff_eq] at hbad
      exact hbad heq
    rcases Option.ne_none_iff_exists'.mp hne with ⟨d', hd'⟩
    have hmem := List.mem_of_find?_eq_some hd'
    have hsat := List.find?_some hd'
    rw [List.mem_range] at hmem
    rw [beq_iff_eq] at hsat
    have heq_d : d' = d := hinj d' d hmem hd (hsat.trans heq.symm)
    rw [heq_d] at hd'
    exact hd'

/-- `decResidue` recovers `m % s i` from any encryption `enc p q s g m r`. -/
theorem decResidue_enc {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) (i : Fin k) (m : ℕ) (r : (ZMod (p * q))ˣ) :
    decResidue p q (s i) g (enc p q s g m r) = some (m % s i) := by
  rw [decResidue_eq_some_iff hkey i]
  exact ⟨Nat.mod_lt m (hkey.s_pos i), (pow_cofactor_enc hkey i m r).symm⟩

private theorem decResidue_eq_some_mod_of_pow {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) (i : Fin k) (c : (ZMod (p * q))ˣ) (m : ℕ)
    (hpow : (g ^ (totientVal p q / s i)) ^ m = c ^ (totientVal p q / s i)) :
    decResidue p q (s i) g c = some (m % s i) := by
  rw [decResidue_eq_some_iff hkey i]
  refine ⟨Nat.mod_lt m (hkey.s_pos i), ?_⟩
  rw [← hpow]
  exact (pow_eq_pow_mod m (hkey.pow_genSlice_eq_one i)).symm

private theorem dec_eq_some_mod_of_forall {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) (c : (ZMod (p * q))ˣ) (m : ℕ)
    (hres : ∀ i : Fin k, decResidue p q (s i) g c = some (m % s i)) :
    dec p q s g c = some (m % msgModulus s) := by
  have hco : ∀ i j : Fin k, i ≠ j → Nat.Coprime (s i) (s j) := fun _ _ hij => hkey.s_coprime hij
  have hsome : ∀ i : Fin k, (decResidue p q (s i) g c).isSome := fun i => by
    rw [hres i]
    rfl
  rw [dec_of_pairwise s g _ hco hsome]
  congr 1
  set cr := Nat.chineseRemainderOfList
    (fun i => (decResidue p q (s i) g c).getD 0) s (List.finRange k)
    ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco i j hij)
  have hlt_cr : cr.val < msgModulus s :=
    Nat.chineseRemainderOfList_lt_prod _ s (List.finRange k)
      ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco i j hij)
      fun i _ => (hkey.s_pos i).ne'
  have hmod_uniq : m ≡ cr.val [MOD msgModulus s] := by
    refine Nat.chineseRemainderOfList_modEq_unique _ s (List.finRange k)
      ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco i j hij) fun i _ => ?_
    rw [hres i]
    exact (Nat.mod_modEq m (s i)).symm
  exact (Nat.mod_eq_of_lt hlt_cr) ▸ hmod_uniq.symm

/-- Decryption recovers `m % msgModulus s` from any encryption `enc p q s g m r`. -/
theorem dec_enc_mod {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) (m : ℕ) (r : (ZMod (p * q))ˣ) :
    dec p q s g (enc p q s g m r) = some (m % msgModulus s) :=
  dec_eq_some_mod_of_forall hkey _ m fun i => decResidue_enc hkey i m r

/-- **Exact decryption correctness**: `dec p q s g (enc p q s g m r) = some m` for every
valid plaintext `m < msgModulus s` and every randomness `r : (ZMod (p * q))ˣ`. -/
theorem dec_enc {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) {m : ℕ} (hm : m < msgModulus s) (r : (ZMod (p * q))ˣ) :
    dec p q s g (enc p q s g m r) = some m := by
  rw [dec_enc_mod hkey m r, Nat.mod_eq_of_lt hm]

/-! ### Additive and scalar ciphertext homomorphisms -/

private theorem pow_cofactor_eq_of_dec_eq_some {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) {c : (ZMod (p * q))ˣ} {m : ℕ}
    (hdec : dec p q s g c = some m) :
    m < msgModulus s ∧
      ∀ i : Fin k, (g ^ (totientVal p q / s i)) ^ m = c ^ (totientVal p q / s i) := by
  have hco : ∀ i j : Fin k, i ≠ j → Nat.Coprime (s i) (s j) := fun _ _ hij => hkey.s_coprime hij
  rw [dec] at hdec
  split at hdec
  · split at hdec
    · rename_i hco' hsome
      injection hdec with hm_eq
      subst hm_eq
      set cr := Nat.chineseRemainderOfList
        (fun i => (decResidue p q (s i) g c).getD 0) s (List.finRange k)
        ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco' i j hij)
      have hlt_cr : cr.val < msgModulus s :=
        Nat.chineseRemainderOfList_lt_prod _ s (List.finRange k)
          ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco' i j hij)
          fun i _ => (hkey.s_pos i).ne'
      refine ⟨hlt_cr, fun i => ?_⟩
      rcases Option.isSome_iff_exists.mp (hsome i) with ⟨d, hd⟩
      have hsat := (decResidue_eq_some_iff hkey i c d).mp hd
      have hcongr : cr.val ≡ d [MOD s i] := by
        have hp := cr.property i (List.mem_finRange i)
        rw [hd, Option.getD_some] at hp
        exact hp
      calc
        (g ^ (totientVal p q / s i)) ^ cr.val =
            (g ^ (totientVal p q / s i)) ^ (cr.val % s i) :=
          pow_eq_pow_mod cr.val (hkey.pow_genSlice_eq_one i)
        _ = (g ^ (totientVal p q / s i)) ^ d := by
          rw [Nat.ModEq] at hcongr
          rw [hcongr, Nat.mod_eq_of_lt hsat.left]
        _ = c ^ (totientVal p q / s i) := hsat.right
    · simp at hdec
  · exact absurd hco ‹_›

/-- **General additive homomorphism**: multiplying any two decryptable ciphertexts `c₁`, `c₂` adds
their plaintexts modulo `msgModulus s`. -/
theorem dec_mul {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) {c₁ c₂ : (ZMod (p * q))ˣ} {m₁ m₂ : ℕ}
    (h₁ : dec p q s g c₁ = some m₁) (h₂ : dec p q s g c₂ = some m₂) :
    dec p q s g (c₁ * c₂) = some ((m₁ + m₂) % msgModulus s) := by
  have hm₁ := (pow_cofactor_eq_of_dec_eq_some hkey h₁).right
  have hm₂ := (pow_cofactor_eq_of_dec_eq_some hkey h₂).right
  refine dec_eq_some_mod_of_forall hkey (c₁ * c₂) (m₁ + m₂) fun i =>
    decResidue_eq_some_mod_of_pow hkey i (c₁ * c₂) (m₁ + m₂) ?_
  rw [pow_add, hm₁ i, hm₂ i, ← mul_pow]

/-- **General scalar homomorphism**: raising any decryptable ciphertext `c` with
`dec p q s g c = some m` to scalar `a : ℕ` yields `some ((a * m) % msgModulus s)`. -/
theorem dec_pow {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) {c : (ZMod (p * q))ˣ} {m : ℕ}
    (hdec : dec p q s g c = some m) (a : ℕ) :
    dec p q s g (c ^ a) = some ((a * m) % msgModulus s) := by
  have hm := (pow_cofactor_eq_of_dec_eq_some hkey hdec).right
  refine dec_eq_some_mod_of_forall hkey (c ^ a) (a * m) fun i =>
    decResidue_eq_some_mod_of_pow hkey i (c ^ a) (a * m) ?_
  rw [mul_comm a m, pow_mul, hm i, pow_right_comm]

/-! ### Higher-residuosity subgroup characterization and cofactor obstruction -/

/-- A unit `x : (ZMod (p * q))ˣ` is an `σ`-th power residue if `x = r ^ σ` for some unit `r`. -/
@[expose] def IsSigmaResidue (p q σ : ℕ) (x : (ZMod (p * q))ˣ) : Prop :=
  ∃ r : (ZMod (p * q))ˣ, r ^ σ = x

/-- Euler-criterion characterization of `σ`-th residues: for distinct primes `p ≠ q`, whenever
`σ ∣ φ` and `Nat.Coprime σ (φ / σ)`, `x` is a `σ`-th residue iff `x ^ (φ / σ) = 1`. -/
theorem isSigmaResidue_iff_pow_cofactor_eq_one {p q σ : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hdvd : σ ∣ totientVal p q) (hcop : Nat.Coprime σ (totientVal p q / σ))
    (x : (ZMod (p * q))ˣ) :
    IsSigmaResidue p q σ x ↔ x ^ (totientVal p q / σ) = 1 := by
  refine exists_pow_eq_iff_pow_eq_one_of_coprime (fun u => ?_) hcop x
  rw [Nat.mul_div_cancel' hdvd]
  exact pow_totientVal_eq_one hp hq hpq u

/-- Raising `g ^ (φ / σ)` has exact multiplicative order `σ = msgModulus s`. -/
theorem ValidKey.orderOf_gen_pow_cofactor {p q k : ℕ} {s : Fin k → ℕ}
    {g : (ZMod (p * q))ˣ} (hkey : ValidKey p q k s g) :
    orderOf (g ^ (totientVal p q / msgModulus s)) = msgModulus s := by
  have hpow : (g ^ (totientVal p q / msgModulus s)) ^ msgModulus s = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hkey.sigma_dvd_totient]
    exact pow_totientVal_eq_one hkey.p_prime hkey.q_prime hkey.p_ne_q g
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow) ?_
  rw [msgModulus_eq_prod, ← Int.natCast_dvd_natCast, Nat.cast_prod]
  refine Fintype.prod_dvd_of_coprime
    (fun i j hij => Nat.isCoprime_iff_coprime.mpr (hkey.s_coprime hij)) fun i => ?_
  refine Int.natCast_dvd_natCast.mpr ?_
  rcases hkey.sigma_dvd_totient with ⟨c, hc⟩
  rcases dvd_msgModulus s i with ⟨u, hu⟩
  have hdiv_eq :
      totientVal p q / s i = (totientVal p q / msgModulus s) * (msgModulus s / s i) := by
    rw [hc, Nat.mul_div_right _ (msgModulus_pos hkey.s_pos), hu, mul_assoc,
      Nat.mul_div_right _ (hkey.s_pos i), Nat.mul_div_right _ (hkey.s_pos i), mul_comm]
  rw [← hkey.orderOf_genSlice_eq i, hdiv_eq, pow_mul]
  exact orderOf_pow_dvd (msgModulus s / s i)

/-- **Subgroup witness characterization**: `enc p q s g m r` is an `σ`-th power residue if and
only if `msgModulus s ∣ m`. -/
theorem enc_isSigmaResidue_iff {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) (m : ℕ) (r : (ZMod (p * q))ˣ) :
    IsSigmaResidue p q (msgModulus s) (enc p q s g m r) ↔ msgModulus s ∣ m := by
  rw [isSigmaResidue_iff_pow_cofactor_eq_one hkey.p_prime hkey.q_prime hkey.p_ne_q
    hkey.sigma_dvd_totient hkey.coprime_sigma_cofactor]
  have hr : (r ^ msgModulus s) ^ (totientVal p q / msgModulus s) = 1 := by
    rw [← pow_mul, Nat.mul_div_cancel' hkey.sigma_dvd_totient]
    exact pow_totientVal_eq_one hkey.p_prime hkey.q_prime hkey.p_ne_q r
  rw [enc, mul_pow, hr, mul_one, ← pow_mul, mul_comm m _, pow_mul]
  rw [← orderOf_dvd_iff_pow_eq_one, hkey.orderOf_gen_pow_cofactor]

/-- **Pairwise coset disjointness**: two ciphertexts lie in the same `σ`-th power coset iff their
plaintexts agree modulo `msgModulus s`. -/
theorem enc_same_coset_iff {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) (m₁ m₂ : ℕ) (r₁ r₂ : (ZMod (p * q))ˣ) :
    (∃ r : (ZMod (p * q))ˣ, enc p q s g m₁ r₁ = enc p q s g m₂ r₂ * r ^ msgModulus s) ↔
      m₁ % msgModulus s = m₂ % msgModulus s := by
  constructor
  · rintro ⟨r, heq⟩
    have hdec := congrArg (dec p q s g) heq
    rw [dec_enc_mod hkey m₁ r₁] at hdec
    have hmul : enc p q s g m₂ r₂ * r ^ msgModulus s = enc p q s g m₂ (r₂ * r) := by
      simp only [enc, mul_pow, mul_assoc]
    rw [hmul, dec_enc_mod hkey m₂ (r₂ * r)] at hdec
    exact Option.some.inj hdec
  · intro hmod
    set σ := msgModulus s
    refine ⟨g ^ (m₁ / σ) * (g ^ (m₂ / σ))⁻¹ * r₁ * r₂⁻¹, ?_⟩
    have hdecomp : ∀ m : ℕ, g ^ m = g ^ (m % σ) * (g ^ (m / σ)) ^ σ := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m σ, add_comm]
      rw [pow_add, Nat.mul_comm σ (m / σ), pow_mul]
    rw [enc, enc, hdecomp m₁, hdecomp m₂, hmod]
    simp only [mul_pow, inv_pow]
    calc
      g ^ (m₂ % σ) * (g ^ (m₁ / σ)) ^ σ * r₁ ^ σ =
          (g ^ (m₂ % σ) * (g ^ (m₂ / σ)) ^ σ * r₂ ^ σ) *
            ((g ^ (m₁ / σ)) ^ σ * ((g ^ (m₂ / σ)) ^ σ)⁻¹ * r₁ ^ σ * (r₂ ^ σ)⁻¹) := by
        rw [show (g ^ (m₂ % σ) * (g ^ (m₂ / σ)) ^ σ * r₂ ^ σ) *
              ((g ^ (m₁ / σ)) ^ σ * ((g ^ (m₂ / σ)) ^ σ)⁻¹ * r₁ ^ σ * (r₂ ^ σ)⁻¹) =
            g ^ (m₂ % σ) * ((g ^ (m₂ / σ)) ^ σ * ((g ^ (m₂ / σ)) ^ σ)⁻¹) *
              (r₂ ^ σ * (r₂ ^ σ)⁻¹) * (g ^ (m₁ / σ)) ^ σ * r₁ ^ σ by ac_rfl,
          mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]

/-- **Cofactor obstruction**: no `ValidKey` can exist when any factor `s i` divides both `p - 1`
and `q - 1`, because then every unit `g` satisfies `g ^ (φ / s i) = 1`
(`Cslib.ForMathlib.ZMod.units_pow_div_eq_one_of_dvd_sub_one`). -/
theorem not_validKey_of_dvd_both {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (i : Fin k) (hdp : s i ∣ p - 1) (hdq : s i ∣ q - 1) :
    ¬ ValidKey p q k s g := by
  intro hkey
  exact hkey.gen_nontrivial i
    (units_pow_div_eq_one_of_dvd_sub_one hkey.p_prime hkey.q_prime hkey.p_ne_q hdp hdq g)

/-! ### Exact `PMF` rerandomization and coset uniformity -/

/-- Rerandomize a ciphertext `c : (ZMod (p * q))ˣ` by multiplying by `r ^ msgModulus s` for
uniform `r : (ZMod (p * q))ˣ`. -/
@[expose] noncomputable def rerand (p q : ℕ) [NeZero (p * q)] {k : ℕ} (s : Fin k → ℕ)
    (c : (ZMod (p * q))ˣ) : ProbComp (ZMod (p * q))ˣ := do
  let r ← ProbComp.uniform (ZMod (p * q))ˣ
  return c * r ^ msgModulus s

/-- Probabilistic Naccache–Stern encryption drawing uniform `r : (ZMod (p * q))ˣ`. -/
@[expose] noncomputable def encProb (p q : ℕ) [NeZero (p * q)] {k : ℕ} (s : Fin k → ℕ)
    (g : (ZMod (p * q))ˣ) (m : ℕ) : ProbComp (ZMod (p * q))ˣ :=
  rerand p q s (g ^ m)

private theorem eval_rerand_mul_pow {p q : ℕ} [NeZero (p * q)] {k : ℕ} (s : Fin k → ℕ)
    (c r₀ : (ZMod (p * q))ˣ) :
    ProbComp.eval (rerand p q s (c * r₀ ^ msgModulus s)) = ProbComp.eval (rerand p q s c) := by
  simp only [rerand, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  simpa only [Equiv.coe_mulLeft, mul_pow, mul_assoc] using
    PMF.uniformOfFintype_bind_equiv (Equiv.mulLeft r₀)
      (fun r => PMF.pure (c * r ^ msgModulus s))

private theorem eval_encProb_add_mul_msgModulus {p q : ℕ} [NeZero (p * q)] {k : ℕ} (s : Fin k → ℕ)
    (g : (ZMod (p * q))ˣ) (m t : ℕ) :
    ProbComp.eval (encProb p q s g (m + t * msgModulus s)) =
      ProbComp.eval (encProb p q s g m) := by
  rw [encProb, encProb, pow_add, pow_mul]
  exact eval_rerand_mul_pow s (g ^ m) (g ^ t)

/-- The probabilistic encryption distribution `encProb p q s g m` depends only on
`m % msgModulus s`. -/
theorem eval_encProb_eq_mod {p q : ℕ} [NeZero (p * q)] {k : ℕ} (s : Fin k → ℕ)
    (g : (ZMod (p * q))ˣ) (m : ℕ) :
    ProbComp.eval (encProb p q s g m) = ProbComp.eval (encProb p q s g (m % msgModulus s)) := by
  have hm : m = m % msgModulus s + m / msgModulus s * msgModulus s := by
    have h := Nat.div_add_mod m (msgModulus s)
    rw [Nat.mul_comm] at h
    omega
  conv_lhs => rw [hm]
  exact eval_encProb_add_mul_msgModulus s g (m % msgModulus s) (m / msgModulus s)

/-- **Exact rerandomization distribution invariance**: rerandomizing a fresh ciphertext from
`encProb` leaves the distribution invariant. -/
theorem eval_rerand_encProb {p q : ℕ} [NeZero (p * q)] {k : ℕ} (s : Fin k → ℕ)
    (g : (ZMod (p * q))ˣ) (m : ℕ) :
    ProbComp.eval (do
        let c ← encProb p q s g m
        rerand p q s c) =
      ProbComp.eval (encProb p q s g m) := by
  conv_lhs =>
    rw [ProbComp.eval_bind, encProb, rerand, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.bind_bind]
    simp only [ProbComp.eval_pure, PMF.pure_bind, eval_rerand_mul_pow]
  exact PMF.bind_const _ _

/-- **Exact homomorphic distribution equality**: multiplying two independent ciphertexts from
`encProb` has the exact same distribution as encrypting `(m₁ + m₂) % msgModulus s`. -/
theorem eval_encProb_mul_eq {p q : ℕ} [NeZero (p * q)] {k : ℕ} (s : Fin k → ℕ)
    (g : (ZMod (p * q))ˣ) (m₁ m₂ : ℕ) :
    ProbComp.eval (do
        let c₁ ← encProb p q s g m₁
        let c₂ ← encProb p q s g m₂
        return c₁ * c₂) =
      ProbComp.eval (encProb p q s g ((m₁ + m₂) % msgModulus s)) := by
  rw [← eval_encProb_eq_mod s g (m₁ + m₂)]
  conv_lhs =>
    rw [ProbComp.eval_bind, encProb, rerand, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.bind_bind]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  have hinner : ∀ r₁ : (ZMod (p * q))ˣ,
      ((ProbComp.eval (encProb p q s g m₂)).bind fun c₂ =>
          PMF.pure (g ^ m₁ * r₁ ^ msgModulus s * c₂)) =
        ProbComp.eval (encProb p q s g (m₁ + m₂)) := fun r₁ => by
    conv_rhs => rw [encProb, ← eval_rerand_mul_pow s (g ^ (m₁ + m₂)) r₁]
    simp only [encProb, rerand, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (p * q))ˣ)) (funext fun r₂ => ?_)
    rw [pow_add]
    simp only [mul_assoc, mul_left_comm]
  simp only [hinner]
  exact PMF.bind_const _ _

end Cslib.Crypto.NaccacheStern
