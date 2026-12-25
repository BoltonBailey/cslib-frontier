/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.ShamirIBS.Security
import CslibFrontier.Crypto.Computational.ShamirIBS.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete checks and clients for RSA Shamir IBS security

Validates `Cslib.Crypto.ShamirIBS` on concrete `ZMod 35` witnesses (`desc35`), concrete fork
extraction and `eval_shamirForkPass` execution, an unconditional Bertrand-prime family client
of both `RSAUnitOneWay.shamirIBSEufIdCma` and `RSAOneWay.shamirIBSEufIdCma`, and the explicit
non-vacuity refutation `not_eufIdCma_rsa35` using a bounded-prefix oracle-PPT forger.
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.Crypto.ShamirIBSSecurity

open Cslib Cslib.Crypto Cslib.Crypto.ShamirIBS Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Concrete small RSA parameters `N = 5 * 7 = 35`, `e = 5`, `d = 5`. -/
@[expose] def desc35 : RSADesc where
  p := 5
  q := 7
  e := 5
  d := 5
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Concrete honest key extraction, signing, and verification modulo `35`. -/
example :
    verifyWord desc35.publicKey 4 3
      (signCoreWord desc35.modulus desc35.e (extractKeyWord desc35 4) 2 3) = true := by
  decide

/-- Concrete zero-knowledge simulation agreement (`signCoreWord` vs `simSignCoreWord`) mod `35`. -/
example :
    signCoreWord 35 5 2 27 3 = simSignCoreWord 35 5 (2 ^ 5 % 35) 3 3 := by
  have hklt : BinaryGcd.modInv 3 5 < 5 := BinaryGcd.modInv_lt (by decide)
  have hkmod : 3 * BinaryGcd.modInv 3 5 % 5 = 1 :=
    Eq.trans (BinaryGcd.mul_modInv_modEq_one (by decide : 0 < 5) (by decide : Nat.Coprime 3 5))
      (by decide)
  have hk : BinaryGcd.modInv 3 5 = 2 := by omega
  have hjlt : BinaryGcd.modInv 32 35 < 35 := BinaryGcd.modInv_lt (by decide)
  have hjmod : 32 * BinaryGcd.modInv 32 35 % 35 = 1 :=
    Eq.trans (BinaryGcd.mul_modInv_modEq_one (by decide : 0 < 35) (by decide : Nat.Coprime 32 35))
      (by decide)
  have hj : BinaryGcd.modInv 32 35 = 23 := by omega
  have hid32 : 2 ^ 5 % 35 = 32 := by decide
  simp only [simSignCoreWord, simCommitWord, simRespondWord, hid32, hk, hj]
  decide

/-- Concrete two-pass fork extraction algebraic soundness modulo `35`. -/
example :
    let sk := extractKeyWord desc35 4
    let t := commitWord 35 5 2
    let s1 := respondWord 35 sk 2 1
    let s2 := respondWord 35 sk 2 3
    (forkExtractKeyWord 35 5 1 3 t s1 s2) ^ 5 ≡ 4 [MOD 35] := by
  intro sk t s1 s2
  have hv1 : verifyWord desc35.publicKey 4 1 (encodeSig (t, s1)) = true :=
    verifyWord_signCoreWord_extractKey desc35 (by decide) (by decide) (by decide) 1
  have hv2 : verifyWord desc35.publicKey 4 3 (encodeSig (t, s2)) = true :=
    verifyWord_signCoreWord_extractKey desc35 (by decide) (by decide) (by decide) 3
  have hmod : desc35.modulus = 35 := rfl
  have he : desc35.e = 5 := rfl
  simp only [verifyWord, hmod, he, decodeSig_encodeSig, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, powMod_of_ne_zero (by decide : (35 : ℕ) ≠ 0)] at hv1 hv2
  rcases hv1 with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, ht⟩, hs1⟩, heq1⟩
  rcases hv2 with ⟨⟨_, hs2⟩, heq2⟩
  have h1 : s1 ^ 5 ≡ 4 * t ^ 1 [MOD 35] := by
    rw [Nat.ModEq]
    simpa only [Nat.mul_mod_mod] using heq1
  have h2 : s2 ^ 5 ≡ 4 * t ^ 3 [MOD 35] := by
    rw [Nat.ModEq]
    simpa only [Nat.mul_mod_mod] using heq2
  exact (forkExtractKeyWord_pow_modEq (by decide) (by decide) (by decide) ht hs1 hs2
    (by decide) h1 h2).2

/-- Negative boundary checks on `desc35`: wrong challenge, tampered signature, trailing `true` or
`false` bits, internal non-canonical padding on `t`, empty wire, wrong public key, degenerate
moduli `N = 0, 1`, shifted/zero/non-unit identities, and out-of-range or non-unit `(t, s)` all fail
verification. -/
example :
    let t := commitWord 35 5 2
    let s := respondWord 35 (extractKeyWord desc35 4) 2 3
    let sig := signCoreWord desc35.modulus desc35.e (extractKeyWord desc35 4) 2 3
    verifyWord desc35.publicKey 4 3 sig = true ∧
      verifyWord desc35.publicKey 4 2 sig = false ∧
      verifyWord desc35.publicKey 4 3 (encodeSig (t, 1)) = false ∧
      verifyWord desc35.publicKey 4 3 (sig ++ [true]) = false ∧
      verifyWord desc35.publicKey 4 3 (sig ++ [false]) = false ∧
      verifyWord desc35.publicKey 4 3
        (encProd encBits encBits (encNat t ++ [false], encNat s)) = false ∧
      verifyWord desc35.publicKey 4 3 [] = false ∧
      verifyWord ⟨33, 5⟩ 4 3 sig = false ∧
      verifyWord ⟨1, 5⟩ 4 3 [] = false ∧
      verifyWord ⟨1, 5⟩ 4 3 (encodeSig (0, 0)) = false ∧
      verifyWord ⟨0, 5⟩ 4 3 [] = false ∧
      verifyWord desc35.publicKey (4 + 35) 3 sig = false ∧
      verifyWord desc35.publicKey 0 3 sig = false ∧
      verifyWord desc35.publicKey 5 3 sig = false ∧
      verifyWord desc35.publicKey 4 3 (encodeSig (t + 35, s)) = false ∧
      verifyWord desc35.publicKey 4 3 (encodeSig (t, s + 35)) = false ∧
      verifyWord desc35.publicKey 4 3 (encodeSig (5, s)) = false ∧
      verifyWord desc35.publicKey 4 3 (encodeSig (t, 7)) = false := by
  decide

private theorem ofBits_append_false (w : List Bool) : ofBits (w ++ [false]) = ofBits w := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
    change Nat.bit b (ofBits (ws ++ [false])) = Nat.bit b (ofBits ws)
    rw [ih]

private theorem decodeSig_encodeSig_append_false (t s : ℕ) :
    decodeSig (encodeSig (t, s) ++ [false]) = (t, s) := by
  change (Decoder.nat.decode (undelimit (encProd encBits encBits (encNat t, encNat s) ++ [false])),
    Decoder.nat.decode (dropDelimited (encProd encBits encBits (encNat t, encNat s) ++ [false]))) =
    (t, s)
  rw [encProd_apply, List.append_assoc, undelimit_delimit_append, dropDelimited_delimit_append]
  exact Prod.ext (Decoder.nat.decode_enc t)
    ((ofBits_append_false (encNat s)).trans (Decoder.nat.decode_enc s))

private theorem verifyWord_encodeSig_append_false (pk : RSAPublicKey) (idVal c t s : ℕ) :
    verifyWord pk idVal c (encodeSig (t, s) ++ [false]) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hcan := ((verifyWord_eq_true_iff_verify pk idVal c _).mp h).2.1
  rw [decodeSig_encodeSig_append_false] at hcan
  have hlen := congrArg List.length hcan
  simp only [List.length_append, List.length_singleton] at hlen
  omega

/-- Universal non-canonical wire-framing rejection: any `sig` failing `encodeSig (decodeSig sig) =
sig`, and in particular every trailing-`false` padded signature `encodeSig (t, s) ++ [false]`, is
rejected by `verifyWord` for all `(pk, idVal, c)`. -/
example (pk : RSAPublicKey) (idVal c t s : ℕ) (sig : List Bool)
    (hnc : encodeSig (decodeSig sig) ≠ sig) :
    verifyWord pk idVal c sig = false ∧
      verifyWord pk idVal c (encodeSig (t, s) ++ [false]) = false := by
  have h1 : verifyWord pk idVal c sig = false := by
    rw [Bool.eq_false_iff]
    intro h
    exact hnc ((verifyWord_eq_true_iff_verify pk idVal c sig).mp h).2.1
  exact ⟨h1, verifyWord_encodeSig_append_false pk idVal c t s⟩

/-- Universal end-to-end positive completeness, trailing-`false` malleability rejection, and
wire-level uniqueness (`verifyWord_eq_of_commit_eq`) across every valid `RSADesc`. -/
example (desc : RSADesc) {idVal r : ℕ} (hid_lt : idVal < desc.modulus)
    (hid : Nat.Coprime idVal desc.modulus) (hr : Nat.Coprime r desc.modulus) (c : ℕ)
    (sig' : List Bool) (hver' : verifyWord desc.publicKey idVal c sig' = true)
    (ht' : (decodeSig sig').1 = commitWord desc.modulus desc.e r) :
    let sig := signCoreWord desc.modulus desc.e (extractKeyWord desc idVal) r c
    verifyWord desc.publicKey idVal c sig = true ∧
      verifyWord desc.publicKey idVal c (sig ++ [false]) = false ∧
      sig' = sig := by
  intro sig
  have hhon : verifyWord desc.publicKey idVal c sig = true :=
    verifyWord_signCoreWord_extractKey desc hid_lt hid hr c
  have hpad : verifyWord desc.publicKey idVal c (sig ++ [false]) = false :=
    verifyWord_encodeSig_append_false desc.publicKey idVal c _ _
  have ht_eq : (decodeSig sig').1 = (decodeSig sig).1 := by
    simpa only [sig, signCoreWord, decodeSig_encodeSig] using ht'
  exact ⟨hhon, hpad, verifyWord_eq_of_commit_eq desc hver' hhon ht_eq⟩

/-- Universal rejection of out-of-range and shifted identities (`idVal ≥ pk.N`, including
`idVal + k * pk.N` for `k > 0`), non-unit identities, and degenerate moduli (`pk.N ≤ 1`, including
`pk = ⟨1, e⟩` on `[]` and `encodeSig (0, 0)`). -/
example (pk : RSAPublicKey) (e idVal k c : ℕ) (hk : 0 < k) (sig : List Bool) :
    (pk.N ≤ idVal → verifyWord pk idVal c sig = false) ∧
      verifyWord pk (idVal + k * pk.N) c sig = false ∧
      (¬ Nat.Coprime idVal pk.N → verifyWord pk idVal c sig = false) ∧
      (pk.N ≤ 1 → verifyWord pk idVal c sig = false) ∧
      verifyWord ⟨1, e⟩ idVal c [] = false ∧
      verifyWord ⟨1, e⟩ idVal c (encodeSig (0, 0)) = false := by
  have hge : ∀ x, pk.N ≤ x → verifyWord pk x c sig = false := fun x hx => by
    rw [Bool.eq_false_iff]
    intro h
    have hlt := ((verifyWord_eq_true_iff_verify pk x c sig).mp h).2.2.1
    omega
  have hshift : verifyWord pk (idVal + k * pk.N) c sig = false := by
    by_cases hN : pk.N = 0
    · rw [Bool.eq_false_iff]
      intro h
      have h1 := ((verifyWord_eq_true_iff_verify pk _ c sig).mp h).1
      omega
    · exact hge (idVal + k * pk.N) (by nlinarith)
  have hcop : ¬ Nat.Coprime idVal pk.N → verifyWord pk idVal c sig = false := fun hnc => by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨_, _, _, _, _, hid, _, _, _⟩ := (verifyWord_eq_true_iff_verify pk idVal c sig).mp h
    exact hnc hid
  have hdeg : ∀ (pk' : RSAPublicKey) (s' : List Bool), pk'.N ≤ 1 →
      verifyWord pk' idVal c s' = false := fun pk' s' hN1 => by
    rw [Bool.eq_false_iff]
    intro h
    have h1 := ((verifyWord_eq_true_iff_verify pk' idVal c s').mp h).1
    omega
  exact ⟨hge idVal, hshift, hcop, hdeg pk sig,
    hdeg ⟨1, e⟩ [] le_rfl, hdeg ⟨1, e⟩ (encodeSig (0, 0)) le_rfl⟩

private def haltingPTM : _root_.Turing.MultiTapePTM 1 Bool Unit ShamirOracleOp where
  initial := ()
  tr := fun _ _ _ _ => pure (_root_.Turing.MultiTapeMachine.Action.step
    { inputTape := SignType.zero
      workTapes := fun _ => (none, SignType.zero)
      output := none
      state := none }
    (fun _ => none) (fun _ => SignType.zero))

/-- Concrete `eval_shamirForkPass` check on a halting machine and pre-sampled `desc35` banks. -/
example :
    let answers : Fin 1 → BitString 2 := fun _ => fun _ => false
    let banks : ShamirForkBanks :=
      { y := 1, targetIdx := 0, uSlots := [2], signNonces := [3],
        signChals := [[false, false]], answers := (List.ofFn answers).map List.ofFn }
    ProbComp.eval (shamirForkPass haltingPTM 0 0 0 0 ⟨0, desc35.publicKey, [], banks⟩) =
      PMF.pure ((OracleComp.runWithAnswersOutput
        (OracleComp.forkingAlgorithm (fun _ => false) 1
          (fun t => shamirTypedProgram haltingPTM 0 0 0 0 0 desc35.publicKey banks t)
          [] answers).2).2) := by
  intro answers banks
  exact eval_shamirForkPass haltingPTM 0 0 0 0 0 desc35.publicKey banks [] answers rfl _

/-! ### Unconditional RSA family via Bertrand's postulate -/

private theorem exists_bertrandPrime (m : ℕ) (hm : m ≠ 0) :
    ∃ p, p.Prime ∧ m < p ∧ p ≤ 2 * m :=
  Nat.exists_prime_lt_and_le_two_mul m hm

private noncomputable def bertrandRSADesc (n : ℕ) : RSADesc :=
  let hpEx := exists_bertrandPrime (2 ^ n) (pow_ne_zero n two_ne_zero)
  let hqEx := exists_bertrandPrime (2 * 2 ^ n) (mul_ne_zero two_ne_zero (pow_ne_zero n two_ne_zero))
  let heEx := exists_bertrandPrime (4 * 2 ^ n)
    (mul_ne_zero (by norm_num) (pow_ne_zero n two_ne_zero))
  let p := hpEx.choose
  let q := hqEx.choose
  let e := heEx.choose
  have hp : p.Prime := hpEx.choose_spec.1
  have hq : q.Prime := hqEx.choose_spec.1
  have heP : e.Prime := heEx.choose_spec.1
  have hp_lt_q : p ≠ q := by
    have h1 : p ≤ 2 * 2 ^ n := hpEx.choose_spec.2.2
    have h2 : 2 * 2 ^ n < q := hqEx.choose_spec.2.1
    omega
  have hp_cop : e.Coprime (p - 1) := heP.coprime_iff_not_dvd.mpr <|
    Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (by
      have h1 : p ≤ 2 * 2 ^ n := hpEx.choose_spec.2.2
      have h2 : 4 * 2 ^ n < e := heEx.choose_spec.2.1
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega)
  have hq_cop : e.Coprime (q - 1) := heP.coprime_iff_not_dvd.mpr <|
    Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hq.one_lt) (by
      have h1 : q ≤ 2 * (2 * 2 ^ n) := hqEx.choose_spec.2.2
      have h2 : 4 * 2 ^ n < e := heEx.choose_spec.2.1
      omega)
  have he_cop : e.Coprime ((p - 1) * (q - 1)) := hp_cop.mul_right hq_cop
  have htot0 : 0 < (p - 1) * (q - 1) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_pos_of_lt hq.one_lt)
  { p := p
    q := q
    e := e
    d := BinaryGcd.modInv e ((p - 1) * (q - 1))
    hp := hp
    hq := hq
    hpq := hp_lt_q
    he := he_cop
    hed := BinaryGcd.mul_modInv_modEq_one htot0 he_cop }

private noncomputable def bertrandRSAGen : RSAGen :=
  fun n => PMF.pure (bertrandRSADesc n)

private theorem bertrandRSADesc_size (n : ℕ) :
    n ≤ (bertrandRSADesc n).p.size ∧ n ≤ (bertrandRSADesc n).q.size := by
  have hp : 2 ^ n ≤ (bertrandRSADesc n).p :=
    (exists_bertrandPrime (2 ^ n) (pow_ne_zero n two_ne_zero)).choose_spec.2.1.le
  have hq : 2 ^ n ≤ (bertrandRSADesc n).q := by
    have h1 : 2 * 2 ^ n < (bertrandRSADesc n).q :=
      (exists_bertrandPrime (2 * 2 ^ n)
        (mul_ne_zero two_ne_zero (pow_ne_zero n two_ne_zero))).choose_spec.2.1
    omega
  exact ⟨Nat.le_of_lt (Nat.lt_size.mpr hp), Nat.le_of_lt (Nat.lt_size.mpr hq)⟩

private theorem bertrandRSADesc_minFac (n : ℕ) :
    2 ^ n < (bertrandRSADesc n).e.minFac := by
  have heEx := exists_bertrandPrime (4 * 2 ^ n)
    (mul_ne_zero (by norm_num) (pow_ne_zero n two_ne_zero))
  have heP : (bertrandRSADesc n).e.Prime := heEx.choose_spec.1
  rw [heP.minFac_eq]
  have he_gt : 4 * 2 ^ n < (bertrandRSADesc n).e := heEx.choose_spec.2.1
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

private theorem bertrandRSADesc_pubKey_len (n : ℕ) :
    (encRSAPublicKey (bertrandRSADesc n).publicKey).length ≤ 5 * n + 13 := by
  have hp_le : (bertrandRSADesc n).p ≤ 2 * 2 ^ n :=
    (exists_bertrandPrime (2 ^ n) (pow_ne_zero n two_ne_zero)).choose_spec.2.2
  have hq_le : (bertrandRSADesc n).q ≤ 4 * 2 ^ n := by
    have hq := (exists_bertrandPrime (2 * 2 ^ n)
      (mul_ne_zero two_ne_zero (pow_ne_zero n two_ne_zero))).choose_spec.2.2
    change (bertrandRSADesc n).q ≤ 2 * (2 * 2 ^ n) at hq
    omega
  have he_le : (bertrandRSADesc n).e ≤ 8 * 2 ^ n := by
    have he := (exists_bertrandPrime (4 * 2 ^ n)
      (mul_ne_zero (by norm_num) (pow_ne_zero n two_ne_zero))).choose_spec.2.2
    change (bertrandRSADesc n).e ≤ 2 * (4 * 2 ^ n) at he
    omega
  have hN_lt : (bertrandRSADesc n).modulus < 2 ^ (2 * n + 4) := by
    have hmul : (bertrandRSADesc n).p * (bertrandRSADesc n).q ≤ (2 * 2 ^ n) * (4 * 2 ^ n) :=
      Nat.mul_le_mul hp_le hq_le
    have hpow : (2 * 2 ^ n) * (4 * 2 ^ n) < 2 ^ (2 * n + 4) := by
      have : (2 : ℕ) ^ (2 * n + 4) = 16 * (2 ^ n * 2 ^ n) := by
        rw [pow_add, two_mul, pow_add]
        ring
      have hpos : 0 < 2 ^ n * 2 ^ n := Nat.mul_pos (Nat.two_pow_pos n) (Nat.two_pow_pos n)
      linarith
    exact lt_of_le_of_lt hmul hpow
  have he_lt : (bertrandRSADesc n).e < 2 ^ (n + 4) := by
    have hpow : (2 : ℕ) ^ (n + 4) = 16 * 2 ^ n := by rw [pow_add]; ring
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  have hN_size : (bertrandRSADesc n).modulus.size ≤ 2 * n + 4 := Nat.size_le.mpr hN_lt
  have he_size : (bertrandRSADesc n).e.size ≤ n + 4 := Nat.size_le.mpr he_lt
  change ((encProd Encoding.encNat Encoding.encNat)
    ((bertrandRSADesc n).modulus, (bertrandRSADesc n).e)).length ≤ _
  rw [length_encProd, Encoding.encNat_apply, Encoding.encNat_apply]
  dsimp only
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  omega

/-- Client application of `RSAUnitOneWay.shamirIBSEufIdCma` on `bertrandRSAGen`. -/
example (h : RSAUnitOneWay bertrandRSAGen) :
    EUFIDCMA bertrandRSAGen id :=
  h.shamirIBSEufIdCma (challengeWidth := id) (by fun_prop)
    (by simpa using negligible_const_div_two_pow 1)
    ⟨fun n => 5 * n + 13, by fun_prop, Filter.Eventually.of_forall fun n desc hdesc => by
      simp only [bertrandRSAGen, PMF.mem_support_pure_iff] at hdesc
      subst hdesc
      exact bertrandRSADesc_pubKey_len n⟩
    (Filter.Eventually.of_forall fun n desc hdesc => by
      simp only [bertrandRSAGen, PMF.mem_support_pure_iff] at hdesc
      subst hdesc
      exact bertrandRSADesc_size n)
    (Filter.Eventually.of_forall fun n desc hdesc => by
      simp only [bertrandRSAGen, PMF.mem_support_pure_iff] at hdesc
      subst hdesc
      exact bertrandRSADesc_minFac n)

/-- Client application of `RSAOneWay.shamirIBSEufIdCma` on `bertrandRSAGen`. -/
example (h : RSAOneWay bertrandRSAGen) :
    EUFIDCMA bertrandRSAGen id :=
  h.shamirIBSEufIdCma (challengeWidth := id) (by fun_prop)
    (by simpa using negligible_const_div_two_pow 1)
    ⟨fun n => 5 * n + 13, by fun_prop, Filter.Eventually.of_forall fun n desc hdesc => by
      simp only [bertrandRSAGen, PMF.mem_support_pure_iff] at hdesc
      subst hdesc
      exact bertrandRSADesc_pubKey_len n⟩
    (Filter.Eventually.of_forall fun n desc hdesc => by
      simp only [bertrandRSAGen, PMF.mem_support_pure_iff] at hdesc
      subst hdesc
      exact bertrandRSADesc_size n)
    (Filter.Eventually.of_forall fun n desc hdesc => by
      simp only [bertrandRSAGen, PMF.mem_support_pure_iff] at hdesc
      subst hdesc
      exact bertrandRSADesc_minFac n)

/-! ### Unconditional non-vacuity refutation on fixed `ZMod 35` -/

private noncomputable def constKeyForger :
    ℕ → List Bool → FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool) :=
  fun _ _ => do
    let uBits ← List.take 64 <$> ProbOracleComp.query (ShamirOracleOp.hashId, ([] : List Bool))
    (fun chBits => ([], [], encodeSig (commitWord 35 5 1,
      respondWord 35 (powMod 35 (Decoder.nat.decode uBits) 5) 1 (challengeVal chBits)))) <$>
      (List.take 2 <$> ProbOracleComp.query (ShamirOracleOp.hashMsg, hashPoint [] 1 []))

private theorem isOraclePPT_constKeyForger : IsOraclePPT encShamirForgery constKeyForger := by
  let E0 := encProd encUnary encBits
  let E1 := encProd E0 encBits
  let E2 := encProd E1 encBits
  have hq1 : IsOraclePPTOn E0 encBits (fun _ =>
      List.take 64 <$> ProbOracleComp.query (ShamirOracleOp.hashId, ([] : List Bool))) :=
    IsOraclePPTOn.query_take_with (opEncoding := encShamirOracleOp)
      (ComputableInPolyTime.const ShamirOracleOp.hashId)
      (ComputableInPolyTime.const ([] : List Bool))
      (ComputableInPolyTime.const 64)
  have hq2 : IsOraclePPTOn E1 encBits (fun _ =>
      List.take 2 <$> ProbOracleComp.query (ShamirOracleOp.hashMsg, hashPoint [] 1 [])) :=
    IsOraclePPTOn.query_take_with (opEncoding := encShamirOracleOp)
      (ComputableInPolyTime.const ShamirOracleOp.hashMsg)
      (ComputableInPolyTime.const (hashPoint [] 1 []))
      (ComputableInPolyTime.const 2)
  have hu : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
      Decoder.nat.decode p.1.2) E2 encNat :=
    (Decoder.computableInPolyTime Decoder.nat).comp (by fun_prop)
  have hsk : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
      powMod 35 (Decoder.nat.decode p.1.2) 5) E2 encNat :=
    computableInPolyTime_powMod (ComputableInPolyTime.const 35) hu (ComputableInPolyTime.const 5)
  have hc : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
      challengeVal p.2) E2 encNat :=
    computableInPolyTime_challengeVal (by fun_prop)
  have hs : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
      respondWord 35 (powMod 35 (Decoder.nat.decode p.1.2) 5) 1 (challengeVal p.2)) E2 encNat :=
    computableInPolyTime_respondWord (ComputableInPolyTime.const 35) hsk
      (ComputableInPolyTime.const 1) hc
  have hsig : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
      encodeSig (commitWord 35 5 1,
        respondWord 35 (powMod 35 (Decoder.nat.decode p.1.2) 5) 1 (challengeVal p.2))) E2 encBits :=
    computableInPolyTime_encodeSig.comp
      ((ComputableInPolyTime.const (commitWord 35 5 1)).prod hs)
  have hout : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
      (([] : List Bool), ([] : List Bool),
        encodeSig (commitWord 35 5 1,
          respondWord 35 (powMod 35 (Decoder.nat.decode p.1.2) 5) 1 (challengeVal p.2))))
      E2 encShamirForgery :=
    (ComputableInPolyTime.const ([] : List Bool)).prod
      ((ComputableInPolyTime.const ([] : List Bool)).prod hsig)
  exact hq1.bind_with (hq2.map_with hout)

private theorem shamirIBSEufIdCmaGame_rsa35_constKeyForger (n : ℕ) :
    (shamirIBSEufIdCmaGame (fun _ => PMF.pure desc35) (fun _ => 2) constKeyForger n) =
      PMF.pure true := by
  dsimp only [shamirIBSEufIdCmaGame, constKeyForger, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]
  rw [PMF.pure_bind]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    PMF.bind_map]
  simp only [realShamirOracle, realH1Query, memoize, List.lookup_nil,
    Function.comp_def, Prod.map, id_eq, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind]
  rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod 35)ˣ) (PMF.pure true)]
  refine congrArg (PMF.bind _) (funext fun u => ?_)
  have hlenU : (encNat (zmodUnitToNat u)).length ≤ 64 := by
    have hlt : zmodUnitToNat u < 2 ^ 64 := (zmodUnitToNat_lt u).trans (by decide)
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hlt
  rw [List.take_of_length_le hlenU, Decoder.nat.decode_enc]
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    PMF.bind_map]
  simp only [realShamirOracle, realH2Query, memoize, List.lookup_nil,
    Function.comp_def, Prod.map, id_eq, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
    shamirFinishCheck, BitString.uniformList, PMF.map]
  rw [← PMF.bind_const (PMF.uniformOfFintype (BitString 2)) (PMF.pure true)]
  refine congrArg (PMF.bind _) (funext fun ch => ?_)
  have hlenC : (List.ofFn ch).length ≤ 2 := by simp
  rw [List.take_of_length_le hlenC]
  have hcom : commitWord 35 5 1 = 1 := by decide
  have hver : verifyWord desc35.publicKey (zmodUnitToNat u) (challengeVal (List.ofFn ch))
      (encodeSig (1, respondWord 35 (powMod 35 (zmodUnitToNat u) 5) 1
        (challengeVal (List.ofFn ch)))) = true := by
    rw [← hcom]
    exact verifyWord_signCoreWord_extractKey desc35 (zmodUnitToNat_lt u)
      (coprime_zmodUnitToNat u) (Nat.coprime_one_left 35) _
  simp only [hcom, decodeSig_encodeSig, realH1Query, memoize, List.lookup_cons,
    beq_self_eq_true, PMF.monad_pure_eq_pure, PMF.pure_bind, hver,
    List.contains_nil, Bool.not_false, Bool.and_true]

/-- Unconditional non-vacuity check: `ShamirIBS.EUFIDCMA` fails on the small fixed `ZMod 35`
instance because `constKeyForger` extracts identity keys directly modulo `35`. -/
theorem not_eufIdCma_rsa35 : ¬ EUFIDCMA (fun _ => PMF.pure desc35) (fun _ => 2) := by
  intro hsec
  have hneg := hsec constKeyForger isOraclePPT_constKeyForger
  have hone : ∀ n, Game.succProbability
      (shamirIBSEufIdCmaGame (fun _ => PMF.pure desc35) (fun _ => 2) constKeyForger n) = 1 :=
    fun n => by
      rw [shamirIBSEufIdCmaGame_rsa35_constKeyForger n]
      simp [Game.succProbability]
  simp_rw [hone] at hneg
  exact not_negligible_const one_ne_zero hneg

private theorem shamirConcreteError_lt_one_sample :
    shamirConcreteError 1 7 15 ((2 ^ 11 : ℝ≥0)⁻¹) < 1 := by
  refine shamirConcreteError_lt_one (by decide) (by decide) ?_
  norm_num

private theorem not_eufIdCma_rsa35_zeroQueryOne :
    ¬ EUFIDCMA (fun _ => PMF.pure desc35) (fun _ => 2) :=
  not_eufIdCma_of_bounded_totient (fun _ => 2) 24
    (Filter.Eventually.of_forall fun _ desc hdesc => by
      simp only [PMF.mem_support_pure_iff] at hdesc
      subst hdesc
      decide).frequently

private theorem not_eufIdCma_bertrand_const_challenge :
    ¬ EUFIDCMA bertrandRSAGen (fun _ => 2) :=
  not_eufIdCma_of_not_negligible_challenge (fun _ => 2) (by
    simpa using not_negligible_const (show (1 / 2 ^ 2 : ℝ≥0) ≠ 0 by norm_num))

private def desc35e1 : RSADesc where
  p := 5
  q := 7
  e := 1
  d := 1
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

private theorem not_eufIdCma_rsa35_e1 :
    ¬ EUFIDCMA (fun _ => PMF.pure desc35e1) (fun _ => 2) :=
  not_eufIdCma_of_e_eq_one (fun _ => 2)
    (Filter.Eventually.of_forall fun _ desc hdesc => by
      simp only [PMF.mem_support_pure_iff] at hdesc
      subst hdesc
      rfl).frequently

private example {εRSA : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame bertrandRSAGen) WithinRSAInversionControl εRSA)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => εRSA n b) :
    EUFIDCMA bertrandRSAGen id :=
  shamirIBSEufIdCma_of_rsaControlWithin hrsa hneg (by fun_prop)
    (by simpa using negligible_const_div_two_pow 1)
    ⟨fun n => 5 * n + 13, by fun_prop, Filter.Eventually.of_forall fun n desc hdesc => by
      simp only [bertrandRSAGen, PMF.mem_support_pure_iff] at hdesc
      subst hdesc
      exact bertrandRSADesc_pubKey_len n⟩
    (Filter.Eventually.of_forall fun n desc hdesc => by
      simp only [bertrandRSAGen, PMF.mem_support_pure_iff] at hdesc
      subst hdesc
      exact bertrandRSADesc_size n)
    (Filter.Eventually.of_forall fun n desc hdesc => by
      simp only [bertrandRSAGen, PMF.mem_support_pure_iff] at hdesc
      subst hdesc
      exact bertrandRSADesc_minFac n)

/-! ### Hoisted `ControlProfile` reuse across `(gen, εRSA)` and concrete `< 1` instantiation -/

private def emptyForgeryPTM : _root_.Turing.MultiTapePTM 1 Bool Bool ShamirOracleOp where
  initial := false
  tr := fun st _ _ _ _ => _root_.Turing.MultiTapeMachine.Action.step
    { inputTape := SignType.zero
      workTapes := fun _ => (none, SignType.zero)
      output := some false
      state := if st then none else some true }
    (fun _ => none) (fun _ => SignType.zero)

private def emptyForger :
    ℕ → List Bool → FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool) :=
  fun _ _ => pure ([], [], [])

private theorem emptyForgeryPTM_runCoins_two {Query : Type} {spec : OracleSpec Query}
    (query : ShamirOracleOp → List Bool → OracleComp spec (List Bool))
    (b0 b1 : Bool) (inp : List Bool) :
    emptyForgeryPTM.runCoins query [b0, b1] inp = pure [false, false] :=
  rfl

private theorem emptyForger_hcoins (n : ℕ) (pk : List Bool) (Store : Type)
    (oracle : ShamirOracleOp × List Bool → StateT Store PMF (List Bool)) (s : Store) :
    ProbOracleComp.runWith oracle (⇑encShamirForgery <$> emptyForger n pk) s =
      (BitString.uniformList (savedCoinBudget 2 0 18 1 n)).bind fun coins =>
        ProbOracleComp.runWith oracle
          (emptyForgeryPTM.runCoins (fun op word => ProbOracleComp.query (op, word))
            (List.take (2 * ((encProd encUnary encBits (n, pk)).length + 1) ^ 0) coins)
            (encProd encUnary encBits (n, pk))) s := by
  have hbud : savedCoinBudget 2 0 18 1 n = 2 := by simp only [savedCoinBudget, pow_zero, mul_one]
  have hfg : Prod.map (⇑encShamirForgery) id ((([] : List Bool), [], []), s) =
      ([false, false], s) := rfl
  rw [hbud, emptyForger, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.pure_map,
    hfg, ← PMF.bind_const (BitString.uniformList 2) (PMF.pure ([false, false], s))]
  refine PMF.ext fun z => ?_
  simp only [PMF.bind_apply]
  refine tsum_congr fun coins => ?_
  by_cases hc : coins ∈ (BitString.uniformList 2).support
  · have hlen : coins.length = 2 := BitString.length_of_mem_support_uniformList hc
    rcases coins with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
    · simp only [List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [pow_zero, mul_one, List.take_succ_cons, List.take_zero,
        emptyForgeryPTM_runCoins_two, ProbOracleComp.runWith_pure]
    · simp only [List.length_cons] at hlen; omega
  · rw [PMF.mem_support_iff, not_not] at hc
    rw [hc, zero_mul, zero_mul]

private theorem bertrandRSAGen_shamirHyps {n m : ℕ} (hnm : n ≤ m)
    (hcap : 5 * m + 13 ≤ 18 * (n + 1) ^ 1) :
    (∀ desc ∈ (bertrandRSAGen m).support,
      (encRSAPublicKey desc.publicKey).length ≤ 18 * (n + 1) ^ 1) ∧
    (∀ desc ∈ (bertrandRSAGen m).support, n ≤ desc.p.size ∧ n ≤ desc.q.size) ∧
    (∀ desc ∈ (bertrandRSAGen m).support, 2 ^ n < desc.e.minFac) := by
  refine ⟨fun desc hd => ?_, fun desc hd => ?_, fun desc hd => ?_⟩ <;>
    (simp only [bertrandRSAGen, PMF.mem_support_pure_iff] at hd; subst hd)
  · exact (bertrandRSADesc_pubKey_len m).trans hcap
  · have hs := bertrandRSADesc_size m; exact ⟨hnm.trans hs.1, hnm.trans hs.2⟩
  · exact (Nat.pow_le_pow_right (by decide) hnm).trans_lt (bertrandRSADesc_minFac m)

private theorem shamirConcreteError_two_18_lt_one {ε : ℝ≥0} (hε : ε ≤ (2 ^ 12 : ℝ≥0)⁻¹) :
    shamirConcreteError 2 18 18 ε < 1 :=
  (shamirConcreteError_mono hε).trans_lt
    (shamirConcreteError_lt_one (by decide) (by decide) (by norm_num))

/-- Positive client check reusing one hoisted `ControlProfile` `b` from
`exists_withinRSAInversionControl_shamirIBSEufIdCma_le` across two distinct `(gen, εRSA)` pairs
(`bertrandRSAGen` and `fun m => bertrandRSAGen (m + 1)`), and composing with
`shamirConcreteError_lt_one` at `n = 18` to obtain a concrete `< 1` bound. -/
private example :
    ∃ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile ∧
      (∀ n : ℕ, WithinRSAInversionControl n b
        (shamirToRSAInverter emptyForgeryPTM 2 0 18 1 id)) ∧
      ∀ {ε₁ ε₂ : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0},
        Game.SuccWithin (rsaUnitInversionGame bertrandRSAGen) WithinRSAInversionControl ε₁ →
        Game.SuccWithin (rsaUnitInversionGame (fun m => bertrandRSAGen (m + 1)))
          WithinRSAInversionControl ε₂ →
        ε₁ 18 b ≤ (2 ^ 12 : ℝ≥0)⁻¹ →
        Game.succProbability (shamirIBSEufIdCmaGame bertrandRSAGen id emptyForger 18) < 1 ∧
        Game.succProbability
          (shamirIBSEufIdCmaGame (fun m => bertrandRSAGen (m + 1)) id emptyForger 18) ≤
          shamirConcreteError 2 18 18 (ε₂ 18 b) := by
  obtain ⟨b, hbPoly, hbw, htrans⟩ :=
    exists_withinRSAInversionControl_shamirIBSEufIdCma_le emptyForgeryPTM 2 0 18 1
      (challengeWidth := id) (by fun_prop)
  refine ⟨b, hbPoly, hbw, fun {ε₁ ε₂} hrsa₁ hrsa₂ hε₁ => ?_⟩
  obtain ⟨hk1, hs1, hw1⟩ := bertrandRSAGen_shamirHyps (n := 18) (m := 18) le_rfl (by decide)
  obtain ⟨hk2, hs2, hw2⟩ := bertrandRSAGen_shamirHyps (n := 18) (m := 19) (by decide) (by decide)
  have h1 := htrans bertrandRSAGen hrsa₁ emptyForger 18 hk1 (fun pk _ => emptyForger_hcoins 18 pk)
    hs1 hw1
  have h2 := htrans (fun m => bertrandRSAGen (m + 1)) hrsa₂ emptyForger 18 hk2
    (fun pk _ => emptyForger_hcoins 18 pk) hs2 hw2
  simp only [savedCoinBudget, pow_zero, mul_one, id_eq] at h1 h2
  exact ⟨h1.trans_lt (shamirConcreteError_two_18_lt_one hε₁), h2⟩

/-- Positive client check reusing one hoisted `ControlProfile` `b` from
`exists_withinRSAInversionControl_shamirIBSEufIdCma_le_rsaInversion` across two distinct
`(gen, εRSA)` pairs for standard `rsaInversionGame`, composing with `shamirConcreteError_lt_one`. -/
private example :
    ∃ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile ∧
      (∀ n : ℕ, WithinRSAInversionControl n b
        (unitRSAToRSA (shamirToRSAInverter emptyForgeryPTM 2 0 18 1 id))) ∧
      ∀ {ε₁ ε₂ : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0},
        Game.SuccWithin (rsaInversionGame bertrandRSAGen) WithinRSAInversionControl ε₁ →
        Game.SuccWithin (rsaInversionGame (fun m => bertrandRSAGen (m + 1)))
          WithinRSAInversionControl ε₂ →
        ε₁ 18 b ≤ (2 ^ 12 : ℝ≥0)⁻¹ →
        Game.succProbability (shamirIBSEufIdCmaGame bertrandRSAGen id emptyForger 18) < 1 ∧
        Game.succProbability
          (shamirIBSEufIdCmaGame (fun m => bertrandRSAGen (m + 1)) id emptyForger 18) ≤
          shamirConcreteError 2 18 18 (ε₂ 18 b) := by
  obtain ⟨b, hbPoly, hbw, htrans⟩ :=
    exists_withinRSAInversionControl_shamirIBSEufIdCma_le_rsaInversion emptyForgeryPTM 2 0 18 1
      (challengeWidth := id) (by fun_prop)
  refine ⟨b, hbPoly, hbw, fun {ε₁ ε₂} hrsa₁ hrsa₂ hε₁ => ?_⟩
  obtain ⟨hk1, hs1, hw1⟩ := bertrandRSAGen_shamirHyps (n := 18) (m := 18) le_rfl (by decide)
  obtain ⟨hk2, hs2, hw2⟩ := bertrandRSAGen_shamirHyps (n := 18) (m := 19) (by decide) (by decide)
  have h1 := htrans bertrandRSAGen hrsa₁ emptyForger 18 hk1 (fun pk _ => emptyForger_hcoins 18 pk)
    hs1 hw1
  have h2 := htrans (fun m => bertrandRSAGen (m + 1)) hrsa₂ emptyForger 18 hk2
    (fun pk _ => emptyForger_hcoins 18 pk) hs2 hw2
  simp only [savedCoinBudget, pow_zero, mul_one, id_eq] at h1 h2
  exact ⟨h1.trans_lt (shamirConcreteError_two_18_lt_one hε₁), h2⟩

end CslibFrontierTests.Crypto.ShamirIBSSecurity
