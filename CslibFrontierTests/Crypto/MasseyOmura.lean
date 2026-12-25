/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Computational.MasseyOmura.Scheme

/-!
# Tests for `Cslib.Crypto.Protocols.MasseyOmura` and word-level Massey–Omura scheme

Concrete checked witnesses, subgroup and non-identity validation regressions, and `enc_structure`
framing guards:
1. Algebraic `(ZMod 11)ˣ` round-trip, passive quadratic-residuosity and subgroup leakage on pass 1,
   non-coprime exponent (`e = 2`) boundary, and additive XOR-OTP cancellation on `Fin 2 → ZMod 2`.
2. Framing-preservation guards for `encMOKeyPair`, `encMOKeyPairs`, `encMOTranscript`,
   `encMOExecOutput`, and `encMOMitMReply`.
3. Word-level Schnorr-group (`p = 23, q = 11, g = 2`) key derivation, unit clamping of `r = 0`,
   positive three-pass round-trip, wrong-key mismatch, active MitM recovery, and randomized
   `masseyOmuraExec_complete` / `masseyOmuraMitM_recovers_exact` completeness witnesses.
4. Universal and concrete negative regression proofs confirming deterministic `none` rejection
   across `masseyOmuraPass2`, `masseyOmuraPass3`, `masseyOmuraDecrypt`, `masseyOmuraRun`, and
   `masseyOmuraMitMChallenge` for canonical `< p` order-2 twist `(d.modulus - 1).bits` (both odd and
   even secret exponents), zero-residue `[]`, identity `F.encode d 0`, trailing-zero non-canonical
   encodings, unreduced residues, and non-subgroup units.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MasseyOmura

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.DecodablePrimeOrderGroupFamily Cslib.Probability.PMF
open Cslib.Crypto.Protocols.MasseyOmura Turing.MultiTapeTM

/-! ### Algebraic `(ZMod 11)ˣ` and XOR-OTP witnesses -/

private def msgQR : (ZMod 11)ˣ := ⟨3, 4, by decide, by decide⟩
private def msgNQR : (ZMod 11)ˣ := ⟨2, 6, by decide, by decide⟩
private def genOrder5 : (ZMod 11)ˣ := ⟨4, 3, by decide, by decide⟩

private theorem validKey_3_7 : ValidKey (ZMod 11)ˣ 3 7 :=
  validKey_zmodUnits (by decide)

example :
    (run 3 9 7 msgQR).pass1 ≠ msgQR ∧
      run 3 9 7 msgQR ≠ run 3 9 7 msgNQR ∧
      ∀ m : (ZMod 11)ˣ, decrypt 9 (run 3 9 7 m) = m := by
  decide

private theorem not_isSquare_msgNQR : ¬ IsSquare msgNQR := by
  rintro ⟨r, hr⟩
  revert r
  decide

example :
    IsSquare (run 3 9 7 msgQR).pass1 ∧ ¬ IsSquare (run 3 9 7 msgNQR).pass1 := by
  refine ⟨⟨genOrder5, by decide⟩, ?_⟩
  exact fun h => not_isSquare_msgNQR ((isSquare_pow_iff validKey_3_7 msgNQR).mp h)

example :
    (run 3 9 7 msgQR).pass1 ∈ Subgroup.zpowers genOrder5 ∧
      (run 3 9 7 msgNQR).pass1 ∉ Subgroup.zpowers genOrder5 := by
  have hQR : msgQR ∈ Subgroup.zpowers genOrder5 := ⟨(4 : ℤ), by decide⟩
  have hNQR : msgNQR ∉ Subgroup.zpowers genOrder5 := by
    rintro ⟨k, hk⟩
    dsimp only at hk
    rw [← zpow_mod_card, ZMod.card_units_eq_totient,
      Nat.totient_prime (by decide : Nat.Prime 11)] at hk
    change genOrder5 ^ (k % (10 : ℤ)) = msgNQR at hk
    have hFin : ∀ r : Fin 10, genOrder5 ^ r.val ≠ msgNQR := by decide
    have hnn : 0 ≤ k % 10 := Int.emod_nonneg k (by decide)
    have hlt : k % 10 < 10 := Int.emod_lt_of_pos k (by decide)
    exact hFin ⟨(k % 10).toNat, by omega⟩ <| by
      rw [← zpow_natCast, Fin.val_mk, Int.toNat_of_nonneg hnn]
      exact hk
  exact ⟨(mem_subgroup_pow_iff (Subgroup.zpowers genOrder5) validKey_3_7 msgQR).mpr hQR,
    fun h => hNQR ((mem_subgroup_pow_iff (Subgroup.zpowers genOrder5) validKey_3_7 msgNQR).mp h)⟩

example : ¬ ∃ d : ℕ, ValidKey (ZMod 11)ˣ 2 d := by
  rintro ⟨d, hd⟩
  have hsq : (-1 : (ZMod 11)ˣ) ^ 2 = (1 : (ZMod 11)ˣ) ^ 2 := by decide
  have hneg : (-1 : (ZMod 11)ˣ) = (1 : (ZMod 11)ˣ) := by
    calc
      (-1 : (ZMod 11)ˣ) = ((-1 : (ZMod 11)ˣ) ^ 2) ^ d := (hd (-1)).symm
      _ = ((1 : (ZMod 11)ˣ) ^ 2) ^ d := congrArg (· ^ d) hsq
      _ = (1 : (ZMod 11)ˣ) := hd 1
  exact (by decide : (-1 : (ZMod 11)ˣ) ≠ 1) hneg

example :
    ((uniformOfFintype (ZMod 11)ˣ).map (· ^ 3)) msgNQR = (10 : ENNReal)⁻¹ ∧
      ((uniformOfFintype (ZMod 11)ˣ).map (· ^ 2)) msgNQR = 0 := by
  refine ⟨?_, ?_⟩
  · rw [map_pow_uniform validKey_3_7, uniformOfFintype_apply, ZMod.card_units_eq_totient,
      Nat.totient_prime (by decide : Nat.Prime 11)]
    change ((10 : ℕ) : ENNReal)⁻¹ = (10 : ENNReal)⁻¹
    rfl
  · rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
    rintro ⟨x, -, hx⟩
    exact not_isSquare_msgNQR ⟨x, by simpa only [pow_two] using hx.symm⟩

private def xorMsg : Fin 2 → ZMod 2 := ![1, 0]
private def xorKeyA : Fin 2 → ZMod 2 := ![1, 1]
private def xorKeyB : Fin 2 → ZMod 2 := ![0, 1]

example :
    (addRun xorKeyA xorKeyB xorMsg).pass1 ≠ xorMsg ∧
      (∀ kA kB m : Fin 2 → ZMod 2,
        addDecrypt kB (addRun kA kB m) = m ∧
          addRecover (addRun kA kB m) = m ∧
          (addRun kA kB m).pass1 + (addRun kA kB m).pass2 + (addRun kA kB m).pass3 = m) := by
  decide

/-! ### Framing-preservation guards for `enc_structure` records -/

example (kp : MasseyOmuraKeyPair) :
    encMOKeyPair kp = encProd encNat encNat (kp.encExp, kp.decExp) :=
  rfl

example (kps : MasseyOmuraKeyPairs) :
    encMOKeyPairs kps = encProd encMOKeyPair encMOKeyPair (kps.alice, kps.bob) :=
  rfl

example (t : Transcript (List Bool)) :
    encMOTranscript t = encProd encBits (encProd encBits encBits) (t.pass1, t.pass2, t.pass3) :=
  rfl

example (out : MasseyOmuraExecOutput) :
    encMOExecOutput out = encProd encMOTranscript encBits (out.transcript, out.plaintext) :=
  rfl

example (r : MasseyOmuraMitMReply) :
    encMOMitMReply r = encProd encBits encNat (r.pass2, r.decExp) :=
  rfl

/-! ### Concrete Schnorr-group checks (`p = 23, q = 11, g = 2`) -/

private def d23 : schnorrDecodableGroups.Desc :=
  (⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩ : SchnorrGroup.Desc)

private def msgWord4 : List Bool := [false, false, true]
private def idWord : List Bool := [true]

example :
    schnorrGroups.masseyOmuraKeyPair d23 0 = ⟨1, 1⟩ ∧
      schnorrGroups.masseyOmuraKeyPair d23 3 = ⟨3, 4⟩ ∧
      schnorrGroups.masseyOmuraKeyPair d23 5 = ⟨5, 9⟩ := by
  have hord : schnorrGroups.order d23 = 11 := rfl
  have hu0 : unitOrOne 11 0 = 1 := by decide
  have hu3 : unitOrOne 11 3 = 3 := by decide
  have hu5 : unitOrOne 11 5 = 5 := by decide
  have h34 : (3 : ZMod 11) * 4 = 1 := by decide
  have h3ne : (3 : ZMod 11) ≠ 0 := by decide
  have h59 : (5 : ZMod 11) * 9 = 1 := by decide
  have h5ne : (5 : ZMod 11) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hi1 : (1 : ZMod 11)⁻¹ = 1 := by simp
  have hi3 : (3 : ZMod 11)⁻¹ = 4 := by
    calc (3 : ZMod 11)⁻¹ = (3 : ZMod 11)⁻¹ * (3 * 4) := by rw [h34, mul_one]
      _ = 4 := inv_mul_cancel_left₀ h3ne 4
  have hi5 : (5 : ZMod 11)⁻¹ = 9 := by
    calc (5 : ZMod 11)⁻¹ = (5 : ZMod 11)⁻¹ * (5 * 9) := by rw [h59, mul_one]
      _ = 9 := inv_mul_cancel_left₀ h5ne 9
  simp only [masseyOmuraKeyPair, hord, hu0, hu3, hu5]
  rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
    BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
    BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
  norm_cast
  rw [hi1, hi3, hi5]
  exact ⟨rfl, rfl, rfl⟩

/-! #### Positive honest round-trip, wrong-key mismatch, and randomized execution checks -/

example :
    let t? := schnorrDecodableGroups.masseyOmuraRun d23 3 5 4 msgWord4
    let c₁ := schnorrDecodableGroups.masseyOmuraPass1 d23 3 msgWord4
    let c₂? := schnorrDecodableGroups.masseyOmuraPass2 d23 7 c₁
    let c₃? := c₂?.bind fun c₂ => schnorrDecodableGroups.masseyOmuraPass3 d23 4 c₂
    t?.isSome = true ∧
      t?.map Transcript.pass1 ≠ some msgWord4 ∧
      (t?.bind fun tr => schnorrDecodableGroups.masseyOmuraDecrypt d23 9 tr) = some msgWord4 ∧
      (t?.bind fun tr => schnorrDecodableGroups.masseyOmuraDecrypt d23 2 tr) ≠ some msgWord4 ∧
      (t?.bind fun tr => schnorrDecodableGroups.masseyOmuraDecrypt d23 2 tr).isSome = true ∧
      c₃?.map (schnorrDecodableGroups.masseyOmuraMitMRecover d23 8) = some msgWord4 := by
  have hz : schnorrDecodableGroups.encode d23 0 = [true] := by
    change (((1 : ZMod 23).val).bits) = [true]; decide
  dsimp only [masseyOmuraRun, masseyOmuraPass1, masseyOmuraPass2, masseyOmuraPass3,
    masseyOmuraDecrypt, masseyOmuraMitMRecover]
  simp only [schnorrDecodableGroups_isElem, SchnorrGroup.isElem, encNat_apply, hz]
  decide

example :
    let gWord := schnorrDecodableGroups.encode d23 (schnorrDecodableGroups.generator d23)
    ∃ (out : MasseyOmuraExecOutput),
      some out ∈ (ProbComp.eval (schnorrDecodableGroups.masseyOmuraExec 4 d23 gWord)).support ∧
      out.plaintext = gWord ∧
      ProbComp.eval (schnorrDecodableGroups.masseyOmuraMitM 4 d23 3 4 gWord) =
        PMF.pure (some gWord) := by
  have hg : schnorrDecodableGroups.generator d23 ≠ 0 := schnorrDecodableGroups.generator_ne_zero d23
  obtain ⟨out?, hout⟩ := (ProbComp.eval
    (schnorrDecodableGroups.masseyOmuraExec 4 d23
      (schnorrDecodableGroups.encode d23 (schnorrDecodableGroups.generator d23)))).support_nonempty
  have hcomp := schnorrDecodableGroups.masseyOmuraExec_complete 4 d23
    (schnorrDecodableGroups.generator d23) hout
  rw [ite_eq_right hg] at hcomp
  cases out? with
  | none => cases hcomp
  | some out =>
    refine ⟨out, hout, Option.some.inj hcomp, ?_⟩
    simpa [hg] using schnorrDecodableGroups.masseyOmuraMitM_recovers_exact 4 d23
      (eA := 3) (dA := 4) (by decide) (schnorrDecodableGroups.generator d23)

/-! #### Negative regression checks: twist parity oracle, zero-residue, and identity -/

/-- Universal identity rejection across every `DecodablePrimeOrderGroupFamily`: `F.encode d 0` is
deterministically rejected (`none`) across `masseyOmuraPass2`, `masseyOmuraPass3`,
`masseyOmuraDecrypt`, `masseyOmuraRun`, `masseyOmuraMitMChallenge`, and `masseyOmuraMitM`. -/
example (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {eA dA : ℕ}
    (hA : eA * dA ≡ 1 [MOD F.order d]) (eB dB : ℕ) (c₁ c₂ : List Bool) :
    let zWord := F.encode d 0
    F.masseyOmuraPass2 d eB zWord = none ∧
      F.masseyOmuraPass3 d dA zWord = none ∧
      F.masseyOmuraDecrypt d dB ⟨c₁, c₂, zWord⟩ = none ∧
      F.masseyOmuraRun d eA eB dA zWord = none ∧
      ProbComp.eval (F.masseyOmuraMitMChallenge n d zWord) = PMF.pure none ∧
      ProbComp.eval (F.masseyOmuraMitM n d eA dA zWord) = PMF.pure none := by
  refine ⟨by simp, by simp,
    (F.masseyOmuraDecrypt_eq_none_iff d dB ⟨c₁, c₂, F.encode d 0⟩).mpr (Or.inr rfl), by simp,
    ?_, by simpa using F.masseyOmuraMitM_recovers_exact n d hA 0⟩
  simp only [masseyOmuraMitMChallenge, masseyOmuraPass2_encode, ↓reduceIte, Option.map_none,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

/-- Universal rejection across all odd-order Schnorr groups (`2 < d.order`) and all exponents
`eB, dA, dB` (both odd and even): canonical `< p` order-2 twist `(d.modulus - 1).bits`,
zero-residue `[]`, and identity `encode d 0` are all rejected with `none` by `masseyOmuraPass2`,
`masseyOmuraPass3`, `masseyOmuraDecrypt`, and `masseyOmuraMitMChallenge`. -/
example (n : ℕ) (d : SchnorrGroup.Desc) (hq : 2 < d.order)
    (eB dA dB : ℕ) (c₁ c₂ : List Bool) :
    let uTwist := (d.modulus - 1).bits
    let zWord := schnorrDecodableGroups.encode d (0 : SchnorrGroup.Carrier d)
    schnorrDecodableGroups.isElem (d, uTwist) = false ∧
      schnorrDecodableGroups.isElem (d, []) = false ∧
      schnorrDecodableGroups.masseyOmuraPass2 d eB uTwist = none ∧
      schnorrDecodableGroups.masseyOmuraPass3 d dA uTwist = none ∧
      schnorrDecodableGroups.masseyOmuraDecrypt d dB ⟨c₁, c₂, uTwist⟩ = none ∧
      schnorrDecodableGroups.masseyOmuraPass2 d eB [] = none ∧
      schnorrDecodableGroups.masseyOmuraPass3 d dA [] = none ∧
      schnorrDecodableGroups.masseyOmuraDecrypt d dB ⟨c₁, c₂, []⟩ = none ∧
      schnorrDecodableGroups.masseyOmuraPass2 d eB zWord = none ∧
      schnorrDecodableGroups.masseyOmuraPass3 d dA zWord = none ∧
      schnorrDecodableGroups.masseyOmuraDecrypt d dB ⟨c₁, c₂, zWord⟩ = none ∧
      ProbComp.eval (schnorrDecodableGroups.masseyOmuraMitMChallenge n d uTwist) =
        PMF.pure none := by
  have htw : schnorrDecodableGroups.isElem (d, (d.modulus - 1).bits) = false :=
    schnorrDecodableGroups_isElem_modulus_sub_one_false d hq
  have hnil : schnorrDecodableGroups.isElem (d, []) = false := by
    rw [schnorrDecodableGroups_isElem]
    have h0 : ofBits [] = 0 := rfl
    simp [SchnorrGroup.isElem, h0]
  refine ⟨htw, hnil,
    (schnorrDecodableGroups.masseyOmuraPass2_eq_none_iff d eB _).mpr (Or.inl htw),
    (schnorrDecodableGroups.masseyOmuraPass3_eq_none_iff d dA _).mpr (Or.inl htw),
    (schnorrDecodableGroups.masseyOmuraDecrypt_eq_none_iff d dB ⟨c₁, c₂, _⟩).mpr (Or.inl htw),
    (schnorrDecodableGroups.masseyOmuraPass2_eq_none_iff d eB []).mpr (Or.inl hnil),
    (schnorrDecodableGroups.masseyOmuraPass3_eq_none_iff d dA []).mpr (Or.inl hnil),
    (schnorrDecodableGroups.masseyOmuraDecrypt_eq_none_iff d dB ⟨c₁, c₂, []⟩).mpr (Or.inl hnil),
    (schnorrDecodableGroups.masseyOmuraPass2_eq_none_iff d eB _).mpr (Or.inr rfl),
    (schnorrDecodableGroups.masseyOmuraPass3_eq_none_iff d dA _).mpr (Or.inr rfl),
    (schnorrDecodableGroups.masseyOmuraDecrypt_eq_none_iff d dB ⟨c₁, c₂, _⟩).mpr (Or.inr rfl),
    ?_⟩
  have hfn : (fun keyM : MasseyOmuraKeyPair => PMF.pure
      ((schnorrDecodableGroups.masseyOmuraPass2 d keyM.encExp (d.modulus - 1).bits).map
        fun c₂ => (⟨c₂, keyM.decExp⟩ : MasseyOmuraMitMReply))) = fun _ => PMF.pure none := by
    funext keyM
    rw [(schnorrDecodableGroups.masseyOmuraPass2_eq_none_iff d keyM.encExp _).mpr (Or.inl htw)]
    rfl
  simp only [masseyOmuraMitMChallenge, ProbComp.eval_bind, ProbComp.eval_pure, hfn, PMF.bind_const]

/-! #### Concrete kernel-checked rejections on `d23` -/

example :
    let twist22 := (23 - 1).bits
    let padded4 := msgWord4 ++ [false]
    let unreduced27 := (23 + 4).bits
    let nonSubgroup5 := (5 : ℕ).bits
    let checkAllRejected (w : List Bool) : Bool :=
      (schnorrDecodableGroups.masseyOmuraPass2 d23 3 w).isNone &&
        (schnorrDecodableGroups.masseyOmuraPass2 d23 2 w).isNone &&
        (schnorrDecodableGroups.masseyOmuraPass3 d23 5 w).isNone &&
        (schnorrDecodableGroups.masseyOmuraPass3 d23 4 w).isNone &&
        (schnorrDecodableGroups.masseyOmuraDecrypt d23 9 ⟨msgWord4, msgWord4, w⟩).isNone &&
        (schnorrDecodableGroups.masseyOmuraDecrypt d23 6 ⟨msgWord4, msgWord4, w⟩).isNone
    checkAllRejected twist22 = true ∧
      checkAllRejected [] = true ∧
      checkAllRejected idWord = true ∧
      checkAllRejected padded4 = true ∧
      checkAllRejected unreduced27 = true ∧
      checkAllRejected nonSubgroup5 = true ∧
      (schnorrDecodableGroups.masseyOmuraRun d23 3 5 4 idWord).isNone = true ∧
      (schnorrDecodableGroups.masseyOmuraRun d23 3 5 4 []).isNone = true := by
  have hz : schnorrDecodableGroups.encode d23 0 = [true] := by
    change (((1 : ZMod 23).val).bits) = [true]; decide
  dsimp only [masseyOmuraRun, masseyOmuraPass1, masseyOmuraPass2, masseyOmuraPass3,
    masseyOmuraDecrypt]
  simp only [schnorrDecodableGroups_isElem, SchnorrGroup.isElem, encNat_apply, hz]
  decide

end CslibFrontierTests.Crypto.MasseyOmura
