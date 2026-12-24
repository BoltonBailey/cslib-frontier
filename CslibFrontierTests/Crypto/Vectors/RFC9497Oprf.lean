/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec
import CslibFrontier.Crypto.Primitives.Curves.HashToCurve
import CslibFrontier.Foundations.Data.KernelForce

/-!
# RFC 9497 `OPRF(P-256, SHA-256)` kernel-verified official test vectors

Pure-kernel (`decide` / `decide +kernel`, zero `native_decide`, zero `sorry`, zero local shadowing)
conformance suite exercising the canonical definitions in `Cslib.Crypto.P256`,
`Cslib.Crypto.HashToCurve`, `Cslib.Crypto.SHA2`, `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire`,
`Cslib.Crypto.Protocols.OPRF.RFC9497.BatchedDLEQ`, and `Cslib.Crypto.Protocols.OPRF.RFC9497`:

1. **Official RFC 9497 Appendix A.3.1–A.3.3 (`OPRF`/`VOPRF`/`POPRF(P-256, SHA-256)`)
   [DavidsonFazHernandezSullivanWood2023]:**
   * Appendix A.3.1 (Mode `0x00` OPRF): `DeriveKeyPair` (`skSm`), `HashToGroup`, `blind`,
     `blindEvaluate`, `finalize`, and `evaluate` on Test Vector 1 (`input = [0x00]`).
   * Appendix A.3.2 (Mode `0x01` VOPRF): `DeriveKeyPair` (`skSm`, compressed `pkSm`), `blind`,
     `voprfBlindEvaluate`, exact 64-byte DLEQ `proof`, `verifyProof = true` (derived from the
     kernel-checked `generateProof` equality via `verifyProof_generateProof`), and `voprfFinalize`.
   * Appendix A.3.3 (Mode `0x02` POPRF): `DeriveKeyPair` (`skSm`, compressed `pkSm`), `tweakedKey`,
     compressed `tweakedPublicKey`, `blind`, `poprfBlindEvaluate`, swapped-role 64-byte DLEQ
     `proof`, and `poprfFinalize` on `info = "test info"`.
2. **Spec-derived tamper and wrong-`info` rejections:**
   * Appendix A.3.2.1 tamper checks: 1-bit LSB flip in proof challenge `c`, 1-bit LSB flip in proof
     response `s`, and negated `evaluatedElement` (`-ev`) each fail `verifyProof` (`false`) and
     `voprfFinalize` (`none`).
   * Appendix A.3.3.1 wrong-`info` check: finalizing under `"test infp"` (differing in the final
     byte from `"test info"`) fails DLEQ verification and returns `none`.
3. **Spec-derived `P256Subgroup` concrete `BatchedDLEQ` witness:**
   * Direct `generateProof` and `verifyProof` execution on `P256Subgroup` using the Appendix A.3.2
     key pair `(voprfSkNat, pkSm)` and `C = 2 • subgroupGenerator`.

Complementary tests already on `main` are not duplicated here:
* `CslibFrontierTests.Crypto.Vectors.ProtocolsAndWire` covers RFC 9497 context strings across all
  five ciphersuites and three modes, all four standalone DSTs, `lenPrefixed`/`frameFields`, and all
  seven raw hash transcripts (including `Wire.framedInfo "test info"`).
* `CslibFrontierTests.Crypto.RFC9497` covers small-group (`ZMod 7`) OPRF/VOPRF/POPRF executions,
  2-element batched DLEQ, 2-special soundness extraction, false-batch probability, and identity /
  zero-key / zero-tweak / degenerate-generator boundaries.
* `CslibFrontier/Crypto/Protocols/OPRF/RFC9497/WireFormat.lean` contains inline framing checks.
-/

-- This test module verifies concrete vectors and exports no library declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.RFC9497Oprf

open Cslib (forceNat forceNat_eq)
open Cslib.Crypto Cslib.Crypto.P256 Cslib.Crypto.ShortWeierstrassRaw
open Cslib.Crypto.Protocols.OPRF.RFC9497

/-! ### `P256` `p256N`-torsion carrier and canonical RFC 9497 `P256-SHA256` wiring -/
private def hexBytes (s : String) : List Byte :=
  (s.toList.foldl (fun (st : Option ℕ × List Byte) c =>
    let n := c.toNat; let d := if n ≤ 57 then n - 48 else if n ≤ 70 then n - 55 else n - 87
    match st.fst with
    | none => (some d, st.snd)
    | some hi => (none, ⟨(hi * 16 + d) % 256, Nat.mod_lt _ (by decide)⟩ :: st.snd))
    (none, [])).snd.reverse
private def p256TorsionSubgroup : AddSubgroup P256Point where
  carrier := {P : P256Point | p256N • P = 0}
  zero_mem' := smul_zero _
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [nsmul_add, ha, hb, add_zero]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have h : p256N • (-a) + p256N • a = 0 := by rw [← nsmul_add, neg_add_cancel, nsmul_zero]
    rwa [ha, add_zero] at h
private abbrev P256Torsion : Type := p256TorsionSubgroup
private theorem nsmul_p256N_torsion (x : P256Torsion) : p256N • x = 0 := Subtype.ext x.property
private instance : Module (ZMod p256N) P256Torsion := AddCommMonoid.zmodModule nsmul_p256N_torsion
private def torsionG : P256Torsion := ⟨P256.G, P256.p256N_smul_G⟩
private def hashToScalarP256 (dst msg : List Byte) : ZMod p256N :=
  (((HashToCurve.hashToFieldPrime HashToCurve.expandMessageXmdSHA256
      p256N 48 dst msg 1).getD []).getD 0 0 : ZMod p256N)
private def h1Torsion (mode : Byte) (msg : List Byte) : P256Torsion :=
  let P := ((HashToCurve.p256HashToCurveSuite
    (Wire.dst .hashToGroup mode Wire.p256Sha256.suiteIDBytes)).hashToCurve msg).getD 0
  if h : p256N • P = 0 then ⟨P, h⟩ else 0
private def h2Oprf (input : List Byte) (unblinded : P256Torsion) : List Byte :=
  SHA2.sha256Bytes ((Wire.finalizeInput input (encodeCompressed unblinded.val)).getD [])
private def h2Poprf (input info : List Byte) (unblinded : P256Torsion) : List Byte :=
  SHA2.sha256Bytes ((Wire.poprfFinalizeInput input info (encodeCompressed unblinded.val)).getD [])
private def h3Poprf (info : List Byte) : ZMod p256N :=
  hashToScalarP256 (Wire.dst .hashToScalar Wire.modePOPRF Wire.p256Sha256.suiteIDBytes)
    ((Wire.framedInfo info).getD [])
private def p256DLEQHashes {G : Type} (enc : G → List Byte) (mode : Byte) :
    DLEQHashes p256N G where
  batchWeight pk i c d :=
    hashToScalarP256 (Wire.dst .hashToScalar mode Wire.p256Sha256.suiteIDBytes)
      ((Wire.compositeInput (SHA2.sha256Bytes ((Wire.seedInput (enc pk) mode
        Wire.p256Sha256.suiteIDBytes).getD [])) i (enc c) (enc d)).getD [])
  challenge pk m z t2 t3 :=
    hashToScalarP256 (Wire.dst .hashToScalar mode Wire.p256Sha256.suiteIDBytes)
      ((Wire.challengeInput (enc pk) (enc m) (enc z) (enc t2) (enc t3)).getD [])
private def encodeProofP256 (p : BatchedProof p256N) : List Byte :=
  (i2osp 32 p.c.val).getD [] ++ (i2osp 32 p.s.val).getD []

/-! ### Private Jacobian P-256 scalar-multiplication accelerator (proved sound vs `P256Point`) -/
section JacAccel
open WeierstrassCurve (toAffine)
open WeierstrassCurve.Affine
private abbrev Pt := AffineNat
private abbrev JacPt := ℕ × ℕ × ℕ
private abbrev mP (n : ℕ) : ℕ := n % p256P
private def forceOptPt {α : Type} : Option Pt → (Option Pt → α) → α
  | none, f => f none
  | some q, f => forceNat q.x fun x => forceNat q.y fun y => f (some ⟨x, y⟩)
private def jacDouble (J : JacPt) : JacPt :=
  let (X, Y, Z) := J; if mP Z == 0 || mP Y == 0 then (1, 1, 0) else
    let Z2 := mP (Z * Z); let Y2 := mP (Y * Y)
    let M := mP (3 * mP (modSub p256P X Z2 * mP (X + Z2))); let S := mP (4 * mP (X * Y2))
    let X3 := modSub p256P (mP (M * M)) (mP (2 * S))
    (X3, modSub p256P (mP (M * modSub p256P S X3)) (mP (8 * mP (Y2 * Y2))), mP (2 * mP (Y * Z)))
private def jacAddMixed (J : JacPt) (x2 y2 : ℕ) : JacPt :=
  let (X1, Y1, Z1) := J; if mP Z1 == 0 then (x2, y2, 1) else
    let Z1sq := mP (Z1 * Z1); let U1 := mP X1; let U2 := mP (x2 * Z1sq)
    let S1 := mP Y1; let S2 := mP (mP (y2 * Z1) * Z1sq)
    if U1 == U2 then if S1 == S2 then jacDouble J else (1, 1, 0) else
      let H := modSub p256P U2 U1; let R := modSub p256P S2 S1
      let H2 := mP (H * H); let H3 := mP (H * H2); let U1H2 := mP (U1 * H2)
      let X3 := modSub p256P (modSub p256P (mP (R * R)) H3) (mP (2 * U1H2))
      (X3, modSub p256P (mP (R * modSub p256P U1H2 X3)) (mP (S1 * H3)), mP (H * Z1))
private def jacSmulAux (px py : ℕ) : ℕ → ℕ → JacPt
  | 0, _ => (1, 1, 0)
  | fuel + 1, k => let dbl := jacDouble (jacSmulAux px py fuel (k / 2))
                   if k % 2 == 1 then jacAddMixed dbl px py else dbl
private def jacToAff (J : JacPt) : Option Pt :=
  let (X, Y, Z) := J; if mP Z == 0 then none else
    let zI := modInv p256P (mP Z); let zI2 := mP (zI * zI)
    some ⟨mP (X * zI2), mP (Y * mP (zI2 * zI))⟩
private def jacSmul : Option Pt → ℕ → Option Pt
  | none, _ => none
  | some p, k => forceNat p.x fun px => forceNat p.y fun py => forceNat k fun k' =>
      jacToAff (jacSmulAux px py 256 k')
private def JacRep : JacPt → P256Point → Prop
  | (_, _, Z), 0 => (Z : Fp256) = 0
  | (X, Y, Z), .some x y _ =>
    (Z : Fp256) ≠ 0 ∧ (X : Fp256) = x * (Z : Fp256) ^ 2 ∧ (Y : Fp256) = y * (Z : Fp256) ^ 3
private theorem forceOptPt_eq {α : Type} (p : Option Pt) (f : Option Pt → α) :
    forceOptPt p f = f p := by
  cases p with | none => rfl | some q => cases q; simp only [forceOptPt, forceNat_eq]
private theorem natCast_mP (a : ℕ) : (mP a : Fp256) = (a : Fp256) := ZMod.natCast_mod a p256P
private theorem mP_lt (n : ℕ) : mP n < p256P := Nat.mod_lt _ (Fact.out : p256P.Prime).pos
private theorem fp256_two_ne_zero : (2 : Fp256) ≠ 0 := fun h => (by decide : 2 % p256P ≠ 0)
  (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff 2 p256P).mp h))
private theorem zmod_zero_iff_mP (n : ℕ) : (n : Fp256) = 0 ↔ mP n = 0 := by
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
private theorem p256_negY (x y : Fp256) : P256Affine.negY x y = -y := by
  simp only [negY, P256Affine, p256Curve, toAffine, zero_mul, sub_zero]
private theorem jacRep_zero : JacRep (1, 1, 0) 0 := by simp only [JacRep, Nat.cast_zero]
private theorem jac_slope_rep {x₁ x₂ y₁ l X3 Y3 Z3 M S : Fp256} (hZ : Z3 ≠ 0) (hM : M = l * Z3)
    (hS : S = x₁ * Z3 ^ 2) (hX : X3 = M ^ 2 - S - x₂ * Z3 ^ 2)
    (hY : Y3 = M * (S - X3) - y₁ * Z3 ^ 3) :
    Z3 ≠ 0 ∧ X3 = P256Affine.addX x₁ x₂ l * Z3 ^ 2 ∧ Y3 = P256Affine.addY x₁ x₂ y₁ l * Z3 ^ 3 :=
  ⟨hZ, by simp only [hX, hM, hS, addX, P256Affine, p256Curve, toAffine]; ring,
    by simp only [hY, hX, hM, hS, addY, negY, negAddY, addX, P256Affine, p256Curve, toAffine]; ring⟩
private theorem modP_eq_iff {a b k : ℕ} {x y z : Fp256} (ha : a < p256P) (hb : b < p256P)
    (hz : z ≠ 0) (h1 : (a : Fp256) = x * z ^ k) (h2 : (b : Fp256) = y * z ^ k) : a = b ↔ x = y :=
  ⟨fun h => mul_right_cancel₀ (pow_ne_zero k hz) (by rw [← h1, ← h2]; exact congrArg Nat.cast h),
   fun h => by have hm := (ZMod.natCast_eq_natCast_iff' a b p256P).mp (by rw [h1, h2, h])
               rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm⟩
private theorem jacDouble_rep {J : JacPt} {P : P256Point} (h : JacRep J P) :
    JacRep (jacDouble J) (P + P) := by
  rcases J with ⟨X, Y, Z⟩
  cases P with
  | zero => change JacRep _ (0 + 0); rw [zero_add]
            simpa only [jacDouble, (zmod_zero_iff_mP Z).mp h, beq_self_eq_true, Bool.true_or,
              ↓reduceIte] using jacRep_zero
  | some x y _ =>
    rcases h with ⟨hZne, hX, hY⟩
    by_cases hy0 : y = 0
    · rw [Point.add_of_Y_eq rfl (by rw [p256_negY, hy0, neg_zero])]
      simpa only [jacDouble, (zmod_zero_iff_mP Y).mp (by rw [hY, hy0, zero_mul]),
        beq_self_eq_true, Bool.or_true, ↓reduceIte] using jacRep_zero
    · have hYm : mP Y ≠ 0 :=
        mt (zmod_zero_iff_mP Y).mpr (by rw [hY]; exact mul_ne_zero hy0 (pow_ne_zero 3 hZne))
      have hyne : y ≠ P256Affine.negY x y := fun heq => (mul_eq_zero.mp
        (show (2 : Fp256) * y = 0 by rw [p256_negY] at heq; linear_combination heq)).elim
        fp256_two_ne_zero hy0
      rw [Point.add_some fun hc => hyne hc.right]
      simp only [jacDouble, Bool.or_eq_true, beq_iff_eq, mt (zmod_zero_iff_mP Z).mpr hZne, hYm,
        or_self, ↓reduceIte, JacRep]
      have hlam : P256Affine.slope x x y y = (3 * x ^ 2 - 3) / (2 * y) := by
        rw [slope_of_Y_ne rfl hyne]; simp only [negY, P256Affine, p256Curve, p256A, toAffine,
          zero_mul, mul_zero, add_zero, sub_zero, sub_neg_eq_add, two_mul]; ring
      set Z2n := mP (Z * Z); set Y2n := mP (Y * Y); set Z3n := mP (2 * mP (Y * Z))
      set Mn := mP (3 * mP (modSub p256P X Z2n * mP (X + Z2n))); set Sn := mP (4 * mP (X * Y2n))
      have hZ3 : (Z3n : Fp256) = 2 * (y * (Z : Fp256) ^ 4) := by
        simp only [Z3n, natCast_mP, Nat.cast_mul, Nat.cast_ofNat, hY]; ring
      have hS : (Sn : Fp256) = x * (Z3n : Fp256) ^ 2 := by
        simp only [Sn, Y2n, natCast_mP, Nat.cast_mul, Nat.cast_ofNat, hX, hY, hZ3]; ring
      exact jac_slope_rep (M := (Mn : Fp256)) (S := (Sn : Fp256))
        (by rw [hZ3]; exact mul_ne_zero fp256_two_ne_zero (mul_ne_zero hy0 (pow_ne_zero 4 hZne)))
        (by simp only [Mn, Z2n, natCast_mP, natCast_modSub, Nat.cast_mul, Nat.cast_add,
          Nat.cast_ofNat, hX, hZ3, hlam]; field_simp [fp256_two_ne_zero, hy0]; ring) hS
        (by simp only [natCast_modSub, natCast_mP, Nat.cast_mul, Nat.cast_ofNat, hS]; ring)
        (by simp only [Y2n, natCast_modSub, natCast_mP, Nat.cast_mul, Nat.cast_ofNat, hY, hZ3]
            ring)
private theorem jacAddMixed_rep {J : JacPt} {P : P256Point} {x2 y2 : Fp256}
    {hns2 : P256Affine.Nonsingular x2 y2} (h1 : JacRep J P) :
    JacRep (jacAddMixed J x2.val y2.val) (P + .some x2 y2 hns2) := by
  rcases J with ⟨X1, Y1, Z1⟩
  cases P with
  | zero => change JacRep _ (0 + _); rw [zero_add]
            simp only [jacAddMixed, (zmod_zero_iff_mP Z1).mp h1, beq_self_eq_true, ↓reduceIte,
              JacRep, Nat.cast_one, one_pow, mul_one, ZMod.natCast_zmod_val, ne_eq, one_ne_zero,
              not_false_eq_true, and_self]
  | some x1 y1 hns1 =>
    rcases h1 with ⟨hZ1ne, hX1, hY1⟩
    simp only [jacAddMixed, beq_iff_eq, mt (zmod_zero_iff_mP Z1).mpr hZ1ne, ↓reduceIte]
    set Z1sq := mP (Z1 * Z1); set U1 := mP X1; set U2 := mP (x2.val * Z1sq)
    set S1 := mP Y1; set S2 := mP (mP (y2.val * Z1) * Z1sq)
    have hU2 : (U2 : Fp256) = x2 * (Z1 : Fp256) ^ 2 := by
      simp only [U2, Z1sq, natCast_mP, Nat.cast_mul, ZMod.natCast_zmod_val]; ring
    have hS2 : (S2 : Fp256) = y2 * (Z1 : Fp256) ^ 3 := by
      simp only [S2, Z1sq, natCast_mP, Nat.cast_mul, ZMod.natCast_zmod_val]; ring
    have hUeq := modP_eq_iff (mP_lt _) (mP_lt _) hZ1ne
      (show (U1 : Fp256) = x1 * (Z1 : Fp256) ^ 2 by simp only [U1, natCast_mP, hX1]) hU2
    have hSeq := modP_eq_iff (mP_lt _) (mP_lt _) hZ1ne
      (show (S1 : Fp256) = y1 * (Z1 : Fp256) ^ 3 by simp only [S1, natCast_mP, hY1]) hS2
    by_cases hU : U1 = U2
    · obtain rfl : x1 = x2 := hUeq.mp hU; rw [ite_eq_left hU]
      by_cases hS : S1 = S2
      · obtain rfl : y1 = y2 := hSeq.mp hS; rw [ite_eq_left hS]
        exact jacDouble_rep ⟨hZ1ne, hX1, hY1⟩
      · rw [ite_eq_right hS, Point.add_of_Y_eq rfl (by
          by_contra hne; exact (mt hSeq.mpr hS) (Y_eq_of_Y_ne hns1.left hns2.left rfl hne))]
        exact jacRep_zero
    · have hxne : x1 ≠ x2 := mt hUeq.mpr hU
      rw [ite_eq_right hU, Point.add_some fun hc => hxne hc.left]; simp only [JacRep]
      set Hn := modSub p256P U2 U1; set Rn := modSub p256P S2 S1; set Z3n := mP (Hn * Z1)
      set H2n := mP (Hn * Hn); set H3n := mP (Hn * H2n); set U1H2n := mP (U1 * H2n)
      have hH : (Hn : Fp256) = (x2 - x1) * (Z1 : Fp256) ^ 2 := by
        simp only [Hn, natCast_modSub, U1, natCast_mP, hX1, hU2]; ring
      have hS : (U1H2n : Fp256) = x1 * (Z3n : Fp256) ^ 2 := by
        simp only [U1H2n, H2n, Z3n, U1, natCast_mP, Nat.cast_mul, hX1]; ring
      exact jac_slope_rep (M := (Rn : Fp256)) (S := (U1H2n : Fp256))
        (by simp only [Z3n, natCast_mP, Nat.cast_mul, hH]
            exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxne.symm) (pow_ne_zero 2 hZ1ne)) hZ1ne)
        (by rw [show P256Affine.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) from slope_of_X_ne hxne]
            simp only [Rn, Z3n, S1, natCast_modSub, natCast_mP, Nat.cast_mul, hY1, hS2, hH]
            field_simp [sub_ne_zero.mpr hxne]; ring) hS
        (by simp only [H3n, H2n, Z3n, natCast_modSub, natCast_mP, Nat.cast_mul, Nat.cast_ofNat,
          hH, hS]; ring)
        (by simp only [H3n, H2n, Z3n, S1, natCast_modSub, natCast_mP, Nat.cast_mul, hY1]; ring)
private theorem jacSmulAux_rep {x y : Fp256} {hns : P256Affine.Nonsingular x y} :
    ∀ (fuel k : ℕ), k < 2 ^ fuel →
      JacRep (jacSmulAux x.val y.val fuel k) (k • (.some x y hns : P256Point))
  | 0, k, hk => by obtain rfl : k = 0 := by omega
                   simpa only [jacSmulAux, zero_nsmul] using jacRep_zero
  | fuel + 1, k, hk => by
    unfold jacSmulAux; have hdm : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
    have hdbl := jacDouble_rep (jacSmulAux_rep (hns := hns) fuel (k / 2)
      (by rw [Nat.pow_succ] at hk; omega))
    simp only [beq_iff_eq]; split_ifs with hodd
    · convert jacAddMixed_rep hdbl using 1
      conv_lhs => rw [hdm, hodd]; rw [add_nsmul, one_nsmul, mul_nsmul', two_nsmul]
    · convert hdbl using 1
      conv_lhs => rw [hdm, show k % 2 = 0 by omega]; rw [add_zero, mul_nsmul', two_nsmul]
private theorem jacToAff_of_rep {J : JacPt} {P : P256Point} (h : JacRep J P) :
    P256.toRaw P = jacToAff J := by
  rcases J with ⟨X, Y, Z⟩
  cases P with
  | zero => change P256.toRaw 0 = _; simp only [P256.toRaw, toRaw_zero, jacToAff,
              (zmod_zero_iff_mP Z).mp h, beq_self_eq_true, ↓reduceIte]
  | some x y _ =>
    rcases h with ⟨hZne, hX, hY⟩; set zI := modInv p256P (mP Z)
    have hinv : (zI : Fp256) = (Z : Fp256)⁻¹ := by
      rw [natCast_modInv (by rwa [natCast_mP]), natCast_mP]
    simp only [P256.toRaw, toRaw_some, jacToAff, beq_iff_eq, mt (zmod_zero_iff_mP Z).mpr hZne,
      ↓reduceIte, Option.some.injEq]
    exact RawAffine.ext
      (by rw [← (show (mP (X * mP (zI * zI)) : Fp256) = x by
        simp only [natCast_mP, Nat.cast_mul, hX, hinv]; field_simp [hZne]),
        ZMod.val_natCast_of_lt (mP_lt _)])
      (by rw [← (show (mP (Y * mP (mP (zI * zI) * zI)) : Fp256) = y by
        simp only [natCast_mP, Nat.cast_mul, hY, hinv]; field_simp [hZne]),
        ZMod.val_natCast_of_lt (mP_lt _)])
private theorem toRaw_nsmul_eq_jacSmul {k : ℕ} (hk : k < 2 ^ 256) (P : P256Point) :
    P256.toRaw (k • P) = jacSmul (P256.toRaw P) k := by
  cases P with
  | zero => change P256.toRaw (k • (0 : P256Point)) = jacSmul (P256.toRaw 0) k
            simp only [nsmul_zero, P256.toRaw, toRaw_zero, jacSmul]
  | some _ _ hns => simp only [P256.toRaw, toRaw_some, jacSmul, forceNat_eq]
                    exact jacToAff_of_rep (jacSmulAux_rep (hns := hns) 256 k hk)
end JacAccel
/-! ### Private RFC 9497 executable raw bridges (proved equal to `RFC9497` / `BatchedDLEQ`) -/
private abbrev sid := Wire.p256Sha256.suiteIDBytes
private abbrev h2fN := HashToCurve.hashToFieldPrime HashToCurve.expandMessageXmdSHA256 p256N 48
private def encOpt : Option Pt → List Byte
  | none => [0x00]
  | some pt => forceNat pt.x fun x => forceNat pt.y fun y =>
      (if y % 2 == 0 then 0x02 else 0x03) :: (natToFixedBytesBE 32 x).toList
private def rawNeg : Option Pt → Option Pt
  | none => none | some p => some ⟨p.x, if p.y == 0 then 0 else p256P - p.y⟩
private def h2sRawNat (mode : Byte) (msg : List Byte) : ℕ :=
  ((h2fN (Wire.dst .hashToScalar mode sid) msg 1).getD []).getD 0 0
private def rawWeight (mode : Byte) (pk c d : Option Pt) : ℕ :=
  let seed := SHA2.sha256Bytes ((Wire.seedInput (encOpt pk) mode sid).getD [])
  h2sRawNat mode ((Wire.compositeInput seed 0 (encOpt c) (encOpt d)).getD [])
private def rawChallenge (mode : Byte) (pk m z t2 t3 : Option Pt) : ℕ := h2sRawNat mode
  ((Wire.challengeInput (encOpt pk) (encOpt m) (encOpt z) (encOpt t2) (encOpt t3)).getD [])
private def rawCompChal (mode : Byte) (rPk rC rD rT2 : Option Pt) (k3 : ℕ) : ℕ :=
  forceOptPt rPk fun rPk' => forceOptPt rC fun rC' => forceOptPt rD fun rD' =>
    forceNat (rawWeight mode rPk' rC' rD') fun d0 =>
      forceOptPt (jacSmul rC' d0) fun rM => forceOptPt (jacSmul rD' d0) fun rZ =>
        rawChallenge mode rPk' rM rZ rT2 (jacSmul rM k3)
private abbrev dleqH {S : AddSubgroup P256Point} (mode : Byte) : DLEQHashes p256N S :=
  p256DLEQHashes (fun x : S => encodeCompressed x.val) mode
private abbrev sStmt {G : Type} (pk C D : G) : BatchedStatement G := .singleton pk C D
private abbrev sComp {S : AddSubgroup P256Point} [Module (ZMod p256N) S]
    (mode : Byte) (pk C D : S) : CompositePair S :=
  computeComposites (sStmt pk C D) ((dleqH mode).weights _)
private theorem rawCompChal_eq (mode : Byte) (rPk rC rD rT2 : Option Pt) (k3 : ℕ) :
    let d0 := rawWeight mode rPk rC rD; let rM := jacSmul rC d0; let rZ := jacSmul rD d0
    rawCompChal mode rPk rC rD rT2 k3 = rawChallenge mode rPk rM rZ rT2 (jacSmul rM k3) := by
  simp only [rawCompChal, forceOptPt_eq, forceNat_eq]
private theorem encodeCompressed_eq_encOpt : ∀ P : P256Point,
    encodeCompressed P = encOpt (P256.toRaw P)
  | .zero => rfl
  | .some _ _ _ => by simp only [P256.toRaw, toRaw_some, encOpt, forceNat_eq]; rfl
private theorem toRaw_neg_eq_rawNeg (P : P256Point) : P256.toRaw (-P) = rawNeg (P256.toRaw P) := by
  cases P with
  | zero => change P256.toRaw (-(0 : P256Point)) = rawNeg (P256.toRaw 0)
            simp only [neg_zero, P256.toRaw, toRaw_zero, rawNeg]
  | some px py _ =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [P256.toRaw, toRaw_some, p256_negY, rawNeg, Option.some.injEq, RawAffine.mk.injEq,
      true_and]
    by_cases hy0 : py = 0
    · simp only [hy0, neg_zero, ZMod.val_zero, beq_self_eq_true, ↓reduceIte]
    · have hne : py.val ≠ 0 := mt (ZMod.val_eq_zero py).mp hy0
      simp only [ZMod.neg_val' py, Nat.mod_eq_of_lt (by have := ZMod.val_lt py; omega :
        p256P - py.val < p256P), beq_iff_eq, hne, ↓reduceIte]
private theorem h2sRawNat_lt (mode : Byte) (msg : List Byte) : h2sRawNat mode msg < 2 ^ 256 := by
  unfold h2sRawNat
  match h : h2fN (Wire.dst .hashToScalar mode sid) msg 1 with
  | none | some [] => decide
  | some (x :: _) =>
    exact lt_trans (HashToCurve.hashToFieldPrime_lt (by decide) h x List.mem_cons_self)
      (by decide +kernel)
private theorem hashToScalarP256_eq {dst msg : List Byte} {k : ℕ}
    (h : h2fN dst msg 1 = some [k]) : hashToScalarP256 dst msg = (k : ZMod p256N) := by
  simp only [hashToScalarP256, h, Option.getD_some, List.getD_cons_zero]
private theorem sub_smul_val {S : AddSubgroup P256Point} [Module (ZMod p256N) S]
    (k : ℕ) (x : S) : ((k : ZMod p256N) • x).val = k • x.val := by rw [Nat.cast_smul_eq_nsmul]; rfl
private theorem toRaw_sub_smul {S : AddSubgroup P256Point} [Module (ZMod p256N) S]
    {k : ℕ} (hk : k < 2 ^ 256) (x : S) :
    P256.toRaw ((k : ZMod p256N) • x).val = jacSmul (P256.toRaw x.val) k :=
  (sub_smul_val k x) ▸ toRaw_nsmul_eq_jacSmul hk x.val
private theorem toRaw_g_smul {S : AddSubgroup P256Point} [Module (ZMod p256N) S] {g : S}
    {k : ℕ} {q : Pt} (hg : g.val = P256.G) (hk : k < 2 ^ 256)
    (h : jacSmul (P256.toRaw P256.G) k = some q) :
    P256.toRaw ((k : ZMod p256N) • g).val = some q := by rw [toRaw_sub_smul hk, hg, h]
private theorem torsion_ne_zero {x : P256Torsion} (h : (P256.toRaw x.val).isSome = true) :
    x ≠ 0 := fun h0 => by
  have h0r := h ▸ congrArg (fun p : P256Torsion => (P256.toRaw p.val).isSome) h0
  simp only [show (0 : P256Torsion).val = 0 from rfl, P256.toRaw, toRaw_zero, Option.isSome_none,
    Bool.true_eq_false] at h0r
private theorem not_or3 {a b c : P256Torsion} (ha : (P256.toRaw a.val).isSome = true)
    (hb : (P256.toRaw b.val).isSome = true) (hc : (P256.toRaw c.val).isSome = true) :
    ¬(a = 0 ∨ b = 0 ∨ c = 0) :=
  not_or.mpr ⟨torsion_ne_zero ha, not_or.mpr ⟨torsion_ne_zero hb, torsion_ne_zero hc⟩⟩
private theorem toRaw_h1Torsion {mode : Byte} {msg : List Byte} (rawP : Pt)
    (hraw : HashToCurve.p256HashToCurveRaw (Wire.dst .hashToGroup mode sid) msg = some (some rawP))
    (hord : jacSmul (some rawP) p256N = none) :
    P256.toRaw (h1Torsion mode msg).val = some rawP ∧ h1Torsion mode msg ≠ 0 := by
  rw [HashToCurve.p256HashToCurveRaw_eq] at hraw
  cases hq : (HashToCurve.p256HashToCurveSuite (Wire.dst .hashToGroup mode sid)).hashToCurve
      msg with
  | none => simp only [hq, Option.map_none, reduceCtorEq] at hraw
  | some P =>
    simp only [hq, Option.map_some, Option.some.injEq] at hraw
    have hN : p256N • P = 0 := by
      cases hQ : p256N • P with | zero => rfl | some _ _ _ =>
        have h0 : P256.toRaw (p256N • P) = none := by
          rw [toRaw_nsmul_eq_jacSmul (by decide +kernel), hraw, hord]
        rw [hQ] at h0; simp only [P256.toRaw, toRaw_some, reduceCtorEq] at h0
    have hv : (h1Torsion mode msg).val = P := by
      simp only [h1Torsion, hq, Option.getD_some, dite_eq_left hN]
    exact ⟨hv ▸ hraw, torsion_ne_zero (by rw [hv, hraw]; rfl)⟩
private theorem zmod_ne_of_mod_ne {a b : ℕ} (h : a % p256N ≠ b % p256N) :
    (a : ZMod p256N) ≠ (b : ZMod p256N) := fun he => h ((ZMod.natCast_eq_natCast_iff' _ _ _).mp he)
private theorem zmod_eq_of_mod_eq {a b : ℕ} (h : a % p256N = b % p256N) :
    (a : ZMod p256N) = (b : ZMod p256N) := (ZMod.natCast_eq_natCast_iff' a b p256N).mpr h
private theorem mod_lt_256 (a : ℕ) : a % p256N < 2 ^ 256 :=
  lt_trans (Nat.mod_lt _ (by decide)) (by decide +kernel)
private theorem encodeProofP256_eq {c s : ℕ} {bs : List Byte} (hc : c < p256N) (hs : s < p256N)
    (hbs : (i2osp 32 c).getD [] ++ (i2osp 32 s).getD [] = bs) :
    encodeProofP256 ⟨(c : ZMod p256N), (s : ZMod p256N)⟩ = bs := by
  simp only [encodeProofP256, ZMod.val_natCast_of_lt hc, ZMod.val_natCast_of_lt hs, hbs]
private theorem smul_add_smul_smul {G : Type} [AddCommGroup G] [Module (ZMod p256N) G]
    (a b k : ZMod p256N) (x : G) : a • x + b • (k • x) = (a + b * k) • x := by
  rw [smul_smul, ← add_smul]
private theorem computeComposites_singleton {G : Type} [AddCommGroup G] [Module (ZMod p256N) G]
    (pk C D : G) (d : Fin (sStmt pk C D).Cs.length → ZMod p256N) :
    computeComposites (sStmt pk C D) d =
      ⟨d ⟨0, Nat.zero_lt_one⟩ • C, d ⟨0, Nat.zero_lt_one⟩ • D⟩ := by
  change CompositePair.mk (∑ i : Fin 1, d i • [C][i]) (∑ i : Fin 1, d i • [D][Fin.cast rfl i]) = _
  congr 1 <;> exact Fin.sum_univ_one _
private theorem singleton_comp_Z_eq {G : Type} [AddCommGroup G] [Module (ZMod p256N) G]
    {pk C D : G} {k : ZMod p256N} (hD : D = k • C) (d : Fin (sStmt pk C D).Cs.length → ZMod p256N) :
    (computeComposites (sStmt pk C D) d).Z = k • (computeComposites (sStmt pk C D) d).M := by
  rw [computeComposites_singleton, hD, smul_comm]
private theorem singleton_comp_raw {S : AddSubgroup P256Point} [Module (ZMod p256N) S]
    (mode : Byte) (pk C D : S) :
    let d0 := rawWeight mode (P256.toRaw pk.val) (P256.toRaw C.val) (P256.toRaw D.val)
    P256.toRaw (sComp mode pk C D).M.val = jacSmul (P256.toRaw C.val) d0 ∧
    P256.toRaw (sComp mode pk C D).Z.val = jacSmul (P256.toRaw D.val) d0 := by
  have hw : (dleqH mode).weights (sStmt pk C D) ⟨0, Nat.zero_lt_one⟩ =
      (rawWeight mode (P256.toRaw pk.val) (P256.toRaw C.val) (P256.toRaw D.val) : ZMod p256N) := by
    change hashToScalarP256 _ ((Wire.compositeInput (SHA2.sha256Bytes ((Wire.seedInput
      (encodeCompressed pk.val) mode sid).getD [])) 0
      (encodeCompressed C.val) (encodeCompressed D.val)).getD []) = _
    simp only [encodeCompressed_eq_encOpt]; rfl
  rw [sComp, computeComposites_singleton, hw]
  exact ⟨toRaw_sub_smul (h2sRawNat_lt _ _) C, toRaw_sub_smul (h2sRawNat_lt _ _) D⟩
private theorem comp_chal_of_raw {S : AddSubgroup P256Point} [Module (ZMod p256N) S]
    {mode : Byte} {pk C D T2 T3 : S} {rPk rM rZ rT2 : Option Pt} {k3 : ℕ}
    (hk3 : k3 < 2 ^ 256) (hPk : P256.toRaw pk.val = rPk)
    (hM : P256.toRaw (sComp mode pk C D).M.val = rM)
    (hZ : P256.toRaw (sComp mode pk C D).Z.val = rZ) (hT2 : P256.toRaw T2.val = rT2)
    (hT3 : T3 = (k3 : ZMod p256N) • (sComp mode pk C D).M) :
    (dleqH mode).challenge pk (sComp mode pk C D).M (sComp mode pk C D).Z T2 T3 =
      (rawChallenge mode rPk rM rZ rT2 (jacSmul rM k3) : ZMod p256N) := by
  change hashToScalarP256 _ ((Wire.challengeInput (encodeCompressed pk.val) (encodeCompressed _)
    (encodeCompressed _) (encodeCompressed _) (encodeCompressed _)).getD []) = _
  simp only [encodeCompressed_eq_encOpt, hT2, hT3, toRaw_sub_smul hk3, hM, hZ, hPk]; rfl
private theorem comp_chal_eq {S : AddSubgroup P256Point} [Module (ZMod p256N) S]
    {mode : Byte} {pk C D T2 T3 : S} {rPk rC rD rT2 : Option Pt} {k3 : ℕ}
    (hk3 : k3 < 2 ^ 256) (hPk : P256.toRaw pk.val = rPk) (hC : P256.toRaw C.val = rC)
    (hD : P256.toRaw D.val = rD) (hT2 : P256.toRaw T2.val = rT2)
    (hT3 : T3 = (k3 : ZMod p256N) • (sComp mode pk C D).M) :
    (dleqH mode).challenge pk (sComp mode pk C D).M (sComp mode pk C D).Z T2 T3 =
      (rawCompChal mode rPk rC rD rT2 k3 : ZMod p256N) := by
  have ⟨hM, hZ⟩ := singleton_comp_raw mode pk C D; rw [rawCompChal_eq]
  exact comp_chal_of_raw hk3 hPk (by rw [hM, hPk, hC, hD]) (by rw [hZ, hPk, hC, hD]) hT2 hT3
private theorem gen_proof_of_chal {S : AddSubgroup P256Point} [Module (ZMod p256N) S]
    {mode : Byte} {g pk C D : S} {sk r c cn s : ℕ}
    (hc : (dleqH mode).challenge pk (sComp mode pk C D).M (sComp mode pk C D).Z
      ((r : ZMod p256N) • g) ((r : ZMod p256N) • (sComp mode pk C D).M) = (cn : ZMod p256N))
    (heq : cn = c) (hs : modSub p256N r (c * sk) = s) :
    generateProof g (dleqH mode).challenge (sStmt pk C D) ((dleqH mode).weights _)
      (sk : ZMod p256N) (r : ZMod p256N) = ⟨(c : ZMod p256N), (s : ZMod p256N)⟩ := by
  dsimp only [generateProof]
  rw [show (sStmt pk C D).pk = pk from rfl, hc, heq, ← hs, natCast_modSub, Nat.cast_mul]
private theorem verify_false_of_chal {mode : Byte} {pk C D : P256Torsion} {c s cn : ℕ}
    (hc : (dleqH mode).challenge pk (sComp mode pk C D).M (sComp mode pk C D).Z
      ((s : ZMod p256N) • torsionG + (c : ZMod p256N) • pk)
      ((s : ZMod p256N) • (sComp mode pk C D).M + (c : ZMod p256N) • (sComp mode pk C D).Z) =
        (cn : ZMod p256N)) (hne : c % p256N ≠ cn % p256N) :
    verifyProof torsionG (dleqH mode).challenge (sStmt pk C D) ((dleqH mode).weights _)
      ⟨(c : ZMod p256N), (s : ZMod p256N)⟩ = false := by
  rw [Bool.eq_false_iff, ne_eq, verifyProof_eq_true_iff]; dsimp only [reconstructCommitment]
  rw [show (sStmt pk C D).pk = pk from rfl, hc]; exact zmod_ne_of_mod_ne hne
/-! ### Shared RFC 9497 Appendix A.3 inputs -/
private def a3Seed : List Byte := List.replicate 32 (0xa3 : Byte)
private def a3KeyInfo : List Byte := asciiBytes "test key"
private def a3Input1 : List Byte := [0x00]
private def a3Blind1Nat : ℕ := 0x3338fa65ec36e0290022b48eb562889d89dbfa691d1cde91517fa222ed7ad364
private def a3ProofNonceNat : ℕ :=
  0xf9db001266677f62c095021db018cd8cbb55941d4073698ce45c405d1348b7b1
private def a3Blind1Unit : (ZMod p256N)ˣ where
  val := (a3Blind1Nat : ZMod p256N)
  inv := ((0xe3f6ac4c24e6b1d362f4d372c35cef6ed047cabef2364d978162fc69818823ee : ℕ) : ZMod p256N)
  val_inv := by simpa only [Nat.cast_mul, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff' (a3Blind1Nat * _) 1 p256N).mpr (by decide +kernel)
  inv_val := by simpa only [Nat.cast_mul, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff' (_ * a3Blind1Nat) 1 p256N).mpr (by decide +kernel)
private def rawR1G : Pt := ⟨0x6b6b7568a58a57a28e5064a81bfcf3ec929d4adba5b89d6959e34b4382d32815,
  0xfc3b8b401e51b4fad39a64d85fee2f93f97479dde379341ef34dee36ec9f16d3⟩
private theorem toRaw_r1G {S : AddSubgroup P256Point} [Module (ZMod p256N) S] {g : S}
    (hg : g.val = P256.G) : P256.toRaw ((a3ProofNonceNat : ZMod p256N) • g).val = some rawR1G :=
  toRaw_g_smul hg (by decide) (by rw [P256.toRaw_G]; decide +kernel)
private theorem toRaw_blind1 (P : P256Torsion) :
    P256.toRaw (a3Blind1Unit • P).val = jacSmul (P256.toRaw P.val) a3Blind1Nat := by
  rw [Units.smul_def, a3Blind1Unit]; exact toRaw_sub_smul (by decide) P
private theorem unblind_smul (k : ZMod p256N) (P : P256Torsion) :
    a3Blind1Unit⁻¹ • (k • (a3Blind1Unit • P)) = k • P := by
  rw [Units.smul_def a3Blind1Unit, smul_comm k, ← Units.smul_def a3Blind1Unit, inv_smul_smul]
/-! ### RFC 9497 Appendix A.3.1: Mode `0x00` OPRF -/
private def oprfSkNat : ℕ := 0x159749d750713afe245d2d39ccfaae8381c53ce92d098a9375ee70739c7ac0bf
/-- Official RFC 9497 Appendix A.3.1 [DavidsonFazHernandezSullivanWood2023]:
`DeriveKeyPair` for Mode `0x00` `OPRF(P-256, SHA-256)`. -/
theorem rfc9497_a31_deriveKeyPair :
    hashToScalarP256 (Wire.dst .deriveKeyPair Wire.modeOPRF Wire.p256Sha256.suiteIDBytes)
      ((Wire.deriveKeyPairInput a3Seed a3KeyInfo 0x00).getD []) = (oprfSkNat : ZMod p256N) :=
  hashToScalarP256_eq (by decide +kernel)
/-- Official RFC 9497 Appendix A.3.1.1 [DavidsonFazHernandezSullivanWood2023]:
Mode `0x00` OPRF Test Vector 1 (`blind`, `blindEvaluate`, `finalize`, `evaluate`). -/
theorem rfc9497_a31_tv1_oprf :
    let H1 := h1Torsion Wire.modeOPRF; let sk : ZMod p256N := (oprfSkNat : ZMod p256N)
    let bl := a3Blind1Unit • H1 a3Input1; let ev := sk • bl
    let out := hexBytes "a0b34de5fa4c5b6da07e72af73cc507cceeb48981b97b7285fc375345fe495dd"
    blind H1 a3Input1 a3Blind1Unit = some bl ∧
    encodeCompressed bl.val =
      hexBytes "03723a1e5c09b8b9c18d1dcbca29e8007e95f14f4732d9346d490ffc195110368d" ∧
    blindEvaluate sk bl = some ev ∧
    encodeCompressed ev.val =
      hexBytes "030de02ffec47a1fd53efcdd1c6faf5bdc270912b8749e783c7ca75bb412958832" ∧
    finalize h2Oprf a3Input1 a3Blind1Unit ev = some out ∧
    evaluate H1 h2Oprf sk a3Input1 = some out := by
  dsimp only
  have ⟨hP, hPne⟩ := toRaw_h1Torsion (mode := Wire.modeOPRF) (msg := a3Input1)
    ⟨0x0787790ffc2146c69cb2d32f9c38312228ee18c63a011041aa3b2180b5512a57,
    0x96cc95172767dd4918fa6b32202fb2747d3cd735a9410f35f9135d96e1143bff⟩
    (by decide +kernel) (by decide +kernel)
  have hBl : P256.toRaw (a3Blind1Unit • h1Torsion Wire.modeOPRF a3Input1).val = some
      ⟨0x723a1e5c09b8b9c18d1dcbca29e8007e95f14f4732d9346d490ffc195110368d,
      0x68159165d2e04bde92c717db279e264442789c205d8a2e10fe71912b6f74ffb5⟩ := by
    rw [toRaw_blind1, hP]; decide +kernel
  have hEv : P256.toRaw ((oprfSkNat : ZMod p256N) • (a3Blind1Unit •
      h1Torsion Wire.modeOPRF a3Input1)).val = some
      ⟨0x0de02ffec47a1fd53efcdd1c6faf5bdc270912b8749e783c7ca75bb412958832,
      0x7a51344e635298a2ff0ee7157a3715adbecb71869628e52756266b2f560d18bb⟩ := by
    rw [toRaw_sub_smul (by decide), hBl]; decide +kernel
  have hOut : h2Oprf a3Input1 ((oprfSkNat : ZMod p256N) • h1Torsion Wire.modeOPRF a3Input1) =
      hexBytes "a0b34de5fa4c5b6da07e72af73cc507cceeb48981b97b7285fc375345fe495dd" := by
    simp only [h2Oprf, encodeCompressed_eq_encOpt]
    rw [toRaw_sub_smul (by decide), hP]; decide +kernel
  exact ⟨by simp only [blind, ite_eq_right hPne],
    by rw [encodeCompressed_eq_encOpt, hBl]; decide +kernel,
    by simp only [blindEvaluate, ite_eq_right (torsion_ne_zero (by rw [hBl]; rfl))],
    by rw [encodeCompressed_eq_encOpt, hEv]; decide +kernel,
    by simp only [finalize, ite_eq_right (torsion_ne_zero (by rw [hEv]; rfl)), unblind_smul, hOut],
    by simp only [evaluate, ite_eq_right hPne, hOut]⟩
/-! ### RFC 9497 Appendix A.3.2: Mode `0x01` VOPRF -/
private def voprfSkNat : ℕ := 0xca5d94c8807817669a51b196c34c1b7f8442fde4334a7121ae4736364312fca6
private def voprfHashes : DLEQHashes p256N P256Torsion :=
  p256DLEQHashes (fun x => encodeCompressed x.val) Wire.modeVOPRF
private def voprfTv1Proof : BatchedProof p256N :=
  ⟨((0xe7c2b3c5c954c035949f1f74e6bce2ed539a3be267d1481e9ddb178533df4c26 : ℕ) : ZMod p256N),
   ((0x64f69d065c604a4fd953e100b856ad83804eb3845189babfa5a702090d6fc5fa : ℕ) : ZMod p256N)⟩
private abbrev vC1 : ℕ := 0xe7c2b3c5c954c035949f1f74e6bce2ed539a3be267d1481e9ddb178533df4c26
private abbrev vS1 : ℕ := 0x64f69d065c604a4fd953e100b856ad83804eb3845189babfa5a702090d6fc5fa
private abbrev vSk : ZMod p256N := (voprfSkNat : ZMod p256N)
private abbrev vPk : P256Torsion := vSk • torsionG
private abbrev vP1 : P256Torsion := h1Torsion Wire.modeVOPRF a3Input1
private abbrev vBl : P256Torsion := a3Blind1Unit • vP1
private abbrev vEv : P256Torsion := vSk • vBl
private def vRawPk : Pt := ⟨0xe17e70604bcabe198882c0a1f27a92441e774224ed9c702e51dd17038b102462,
  0xe0ba88ccdb0248c7d39c60fe718f4f4337d116577fc677fb3de3edc15bb32177⟩
private def vRawBl : Pt := ⟨0xdd05901038bb31a6fae01828fd8d0e49e35a486b5c5d4b4994013648c01277da,
  0x2b89af020fe82fff083918c6b79f9bd4ccab244b3550c93f00c606819427edf6⟩
private def vRawEv : Pt := ⟨0x09f33cab60cf8fe69239b0afbcfcd261af4c1c5632624f2e9ba29b90ae83e4a2,
  0x7b4d4a9ce0917b5d721a023ae31ce90500131591421e9fabf0d7b1f289d541b8⟩
private def vRawM : Pt := ⟨0x76aa5ae468dfbd5e992b1ca9457db773b5dc326a28e6f36a924b741c0f7409e6,
  0x171a03c93da47ae8bdc261ffd614a80255e2496a89058161322c14415ffbc56d⟩
private def vRawZ : Pt := ⟨0x53849a21ad33ed93a726baac967d012f2900a9116862b96a973c9163c15ba816,
  0x5276d6840e303ef165fc9bd8f6548cfef7868bc5e699fc2338819e519fc3c078⟩
private theorem toRaw_vPk {S : AddSubgroup P256Point} [Module (ZMod p256N) S] {g : S}
    (hg : g.val = P256.G) : P256.toRaw ((voprfSkNat : ZMod p256N) • g).val = some vRawPk :=
  toRaw_g_smul hg (by decide) (by rw [P256.toRaw_G]; decide +kernel)
private theorem vP1_toRaw : P256.toRaw vP1.val = some
    ⟨0x6c5b94c12eb4a5f9ff9910f22271a3daf2311524f0dea514c81834637ffef8a7,
    0x10cb1f1f42b958cda0d6cabeca14580a141084ab5a9b6d512b0ed40bd0d351fd⟩ ∧ vP1 ≠ 0 :=
  toRaw_h1Torsion _ (by decide +kernel) (by decide +kernel)
private theorem vBl_toRaw : P256.toRaw vBl.val = some vRawBl := by
  rw [toRaw_blind1, vP1_toRaw.left]; decide +kernel
private theorem vEv_toRaw : P256.toRaw vEv.val = some vRawEv := by
  rw [toRaw_sub_smul (by decide), vBl_toRaw]; decide +kernel
private theorem vComp_raw : P256.toRaw (sComp Wire.modeVOPRF vPk vBl vEv).M.val = some vRawM ∧
    P256.toRaw (sComp Wire.modeVOPRF vPk vBl vEv).Z.val = some vRawZ := by
  have h : (forceNat (rawWeight Wire.modeVOPRF (some vRawPk) (some vRawBl) (some vRawEv)) fun d0 =>
    jacSmul (some vRawBl) d0 == some vRawM && jacSmul (some vRawEv) d0 == some vRawZ) = true := by
    decide +kernel
  rw [forceNat_eq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  have ⟨hM, hZ⟩ := singleton_comp_raw Wire.modeVOPRF vPk vBl vEv
  rw [toRaw_vPk (g := torsionG) rfl, vBl_toRaw, vEv_toRaw] at hM hZ
  exact ⟨hM.trans h.left, hZ.trans h.right⟩
private theorem vFinalize_none {ev : P256Torsion} {p : BatchedProof p256N}
    (hEv : (P256.toRaw ev.val).isSome = true) (hver : verifyProof torsionG voprfHashes.challenge
      (sStmt vPk vBl ev) (voprfHashes.weights _) p = false) :
    voprfFinalize torsionG voprfHashes h2Oprf vPk a3Input1 a3Blind1Unit vBl ⟨ev, p⟩ = none := by
  simp only [voprfFinalize, ite_eq_right (not_or3 (by rw [vBl_toRaw]; rfl)
    (by rw [toRaw_vPk (g := torsionG) rfl]; rfl) hEv), hver, Bool.false_eq_true, ↓reduceIte]
/-- Official RFC 9497 Appendix A.3.2 [DavidsonFazHernandezSullivanWood2023]:
`DeriveKeyPair` for Mode `0x01` `VOPRF(P-256, SHA-256)` (`skSm` and compressed `pkSm`). -/
theorem rfc9497_a32_deriveKeyPair :
    hashToScalarP256 (Wire.dst .deriveKeyPair Wire.modeVOPRF Wire.p256Sha256.suiteIDBytes)
      ((Wire.deriveKeyPairInput a3Seed a3KeyInfo 0x00).getD []) = (voprfSkNat : ZMod p256N) ∧
    encodeCompressed ((voprfSkNat : ZMod p256N) • torsionG).val =
      hexBytes "03e17e70604bcabe198882c0a1f27a92441e774224ed9c702e51dd17038b102462" :=
  ⟨hashToScalarP256_eq (by decide +kernel),
   by rw [encodeCompressed_eq_encOpt, toRaw_vPk (g := torsionG) rfl]; decide +kernel⟩
/-- Official RFC 9497 Appendix A.3.2.1 [DavidsonFazHernandezSullivanWood2023]:
Mode `0x01` VOPRF Test Vector 1 (`blind`, `voprfBlindEvaluate`, 64-byte DLEQ `proof`,
`verifyProof`, and `voprfFinalize`). -/
theorem rfc9497_a32_tv1_voprf :
    let H1 := h1Torsion Wire.modeVOPRF; let sk : ZMod p256N := (voprfSkNat : ZMod p256N)
    let pk := sk • torsionG; let bl := a3Blind1Unit • H1 a3Input1; let ev := sk • bl
    let st := BatchedStatement.singleton pk bl ev
    blind H1 a3Input1 a3Blind1Unit = some bl ∧
    encodeCompressed bl.val =
      hexBytes "02dd05901038bb31a6fae01828fd8d0e49e35a486b5c5d4b4994013648c01277da" ∧
    voprfBlindEvaluate torsionG voprfHashes sk bl (a3ProofNonceNat : ZMod p256N) =
      some ⟨ev, voprfTv1Proof⟩ ∧
    encodeCompressed ev.val =
      hexBytes "0209f33cab60cf8fe69239b0afbcfcd261af4c1c5632624f2e9ba29b90ae83e4a2" ∧
    encodeProofP256 voprfTv1Proof =
      hexBytes ("e7c2b3c5c954c035949f1f74e6bce2ed539a3be267d1481e9ddb178533df4c26" ++
        "64f69d065c604a4fd953e100b856ad83804eb3845189babfa5a702090d6fc5fa") ∧
    verifyProof torsionG voprfHashes.challenge st (voprfHashes.weights st) voprfTv1Proof = true ∧
    voprfFinalize torsionG voprfHashes h2Oprf pk a3Input1 a3Blind1Unit bl ⟨ev, voprfTv1Proof⟩ =
      some (hexBytes "0412e8f78b02c415ab3a288e228978376f99927767ff37c5718d420010a645a1") := by
  have hPk := toRaw_vPk (g := torsionG) rfl
  have hGen : generateProof torsionG voprfHashes.challenge (sStmt vPk vBl vEv)
      (voprfHashes.weights _) vSk (a3ProofNonceNat : ZMod p256N) = voprfTv1Proof :=
    gen_proof_of_chal (c := vC1) (s := vS1)
      (comp_chal_of_raw (by decide) hPk vComp_raw.left vComp_raw.right
        (toRaw_r1G (g := torsionG) rfl) rfl)
      (by decide +kernel) (by decide +kernel)
  have hVer : verifyProof torsionG voprfHashes.challenge (sStmt vPk vBl vEv)
      (voprfHashes.weights _) voprfTv1Proof = true := by
    rw [← hGen]; exact verifyProof_generateProof torsionG voprfHashes.challenge
      ((BatchedStatement.valid_singleton_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) _ _
  have hBlNe := torsion_ne_zero (by rw [vBl_toRaw]; rfl)
  have hEvNe := torsion_ne_zero (by rw [vEv_toRaw]; rfl)
  refine ⟨by simp only [blind, ite_eq_right vP1_toRaw.right],
    by rw [encodeCompressed_eq_encOpt, vBl_toRaw]; decide +kernel,
    by simp only [voprfBlindEvaluate, ite_eq_right hBlNe, hGen],
    by rw [encodeCompressed_eq_encOpt, vEv_toRaw]; decide +kernel,
    encodeProofP256_eq (by decide) (by decide) (by decide +kernel), hVer, ?_⟩
  simp only [voprfFinalize, finalize, ite_eq_right (not_or3 (by rw [vBl_toRaw]; rfl)
    (by rw [hPk]; rfl) (by rw [vEv_toRaw]; rfl)), ite_eq_left hVer, ite_eq_right hEvNe,
    unblind_smul, h2Oprf, encodeCompressed_eq_encOpt]
  rw [toRaw_sub_smul (by decide), vP1_toRaw.left]; decide +kernel
/-- Spec-derived tamper rejections on RFC 9497 Appendix A.3.2.1: 1-bit LSB
flips in proof `c` and `s` (both even in TV 1) and negated `evaluatedElement` (`-ev`) are each
rejected by `verifyProof` (`false`) and `voprfFinalize` (`none`). -/
theorem rfc9497_a32_tv1_tamper_rejections :
    let sk : ZMod p256N := (voprfSkNat : ZMod p256N); let pk := sk • torsionG
    let bl := a3Blind1Unit • h1Torsion Wire.modeVOPRF a3Input1; let ev := sk • bl
    let st := BatchedStatement.singleton pk bl ev
    let stBad := BatchedStatement.singleton pk bl (-ev)
    let pFlipC : BatchedProof p256N := ⟨voprfTv1Proof.c + 1, voprfTv1Proof.s⟩
    let pFlipS : BatchedProof p256N := ⟨voprfTv1Proof.c, voprfTv1Proof.s + 1⟩
    verifyProof torsionG voprfHashes.challenge st (voprfHashes.weights st) pFlipC = false ∧
    voprfFinalize torsionG voprfHashes h2Oprf pk a3Input1 a3Blind1Unit bl ⟨ev, pFlipC⟩ = none ∧
    verifyProof torsionG voprfHashes.challenge st (voprfHashes.weights st) pFlipS = false ∧
    voprfFinalize torsionG voprfHashes h2Oprf pk a3Input1 a3Blind1Unit bl ⟨ev, pFlipS⟩ = none ∧
    verifyProof torsionG voprfHashes.challenge stBad (voprfHashes.weights stBad) voprfTv1Proof =
      false ∧
    voprfFinalize torsionG voprfHashes h2Oprf pk a3Input1 a3Blind1Unit bl ⟨-ev, voprfTv1Proof⟩ =
      none := by
  have hPk := toRaw_vPk (g := torsionG) rfl
  have hRS : (vS1 : ZMod p256N) + (vC1 : ZMod p256N) * vSk = (a3ProofNonceNat : ZMod p256N) := by
    rw [← Nat.cast_mul, ← Nat.cast_add]; exact zmod_eq_of_mod_eq (by decide +kernel)
  have hFlipC : verifyProof torsionG voprfHashes.challenge (sStmt vPk vBl vEv)
      (voprfHashes.weights _) ⟨voprfTv1Proof.c + 1, voprfTv1Proof.s⟩ = false := by
    rw [voprfTv1Proof, ← Nat.cast_succ]
    exact verify_false_of_chal (comp_chal_of_raw (k3 := (a3ProofNonceNat + voprfSkNat) % p256N)
      (mod_lt_256 _) hPk vComp_raw.left vComp_raw.right
      (by rw [Nat.cast_succ vC1, add_smul, one_smul, ← add_assoc, smul_add_smul_smul, hRS,
          AddSubgroup.coe_add, ← P256.rawAdd_toRaw, toRaw_r1G (g := torsionG) rfl, hPk])
      (by rw [singleton_comp_Z_eq (k := vSk) rfl, Nat.cast_succ vC1, add_smul, one_smul,
          ← add_assoc, smul_add_smul_smul, hRS, ← add_smul, ← Nat.cast_add, ← ZMod.natCast_mod]))
      (by decide +kernel)
  have hFlipS : verifyProof torsionG voprfHashes.challenge (sStmt vPk vBl vEv)
      (voprfHashes.weights _) ⟨voprfTv1Proof.c, voprfTv1Proof.s + 1⟩ = false := by
    rw [voprfTv1Proof, ← Nat.cast_succ]
    exact verify_false_of_chal (comp_chal_of_raw (k3 := (a3ProofNonceNat + 1) % p256N)
      (mod_lt_256 _) hPk vComp_raw.left vComp_raw.right
      (by rw [Nat.cast_succ, add_smul, one_smul, add_right_comm, smul_add_smul_smul, hRS,
          AddSubgroup.coe_add, ← P256.rawAdd_toRaw, toRaw_r1G (g := torsionG) rfl,
          show torsionG.val = P256.G from rfl, P256.toRaw_G])
      (by rw [singleton_comp_Z_eq (k := vSk) rfl, Nat.cast_succ, add_smul, add_right_comm,
          smul_add_smul_smul, hRS, ← add_smul, ← Nat.cast_one, ← Nat.cast_add,
          ← ZMod.natCast_mod])) (by decide +kernel)
  have hNegEv : P256.toRaw (-vEv).val = rawNeg (some vRawEv) := by
    rw [AddSubgroup.coe_neg, toRaw_neg_eq_rawNeg, vEv_toRaw]
  have hBad := verify_false_of_chal (comp_chal_eq (mode := Wire.modeVOPRF)
    (k3 := modSub p256N vS1 (vC1 * voprfSkNat)) (by decide +kernel) hPk vBl_toRaw hNegEv
    (by rw [smul_add_smul_smul, hRS, toRaw_r1G (g := torsionG) rfl])
    (by rw [singleton_comp_Z_eq (k := -vSk) (neg_smul _ _).symm, smul_add_smul_smul, natCast_modSub,
        Nat.cast_mul, mul_neg, sub_eq_add_neg])) (by decide +kernel)
  have hEvS : (P256.toRaw vEv.val).isSome = true := by rw [vEv_toRaw]; rfl
  exact ⟨hFlipC, vFinalize_none hEvS hFlipC, hFlipS, vFinalize_none hEvS hFlipS,
    hBad, vFinalize_none (by rw [hNegEv]; rfl) hBad⟩
/-! ### RFC 9497 Appendix A.3.3: Mode `0x02` POPRF -/
private def poprfSkNat : ℕ := 0x6ad2173efa689ef2c27772566ad7ff6e2d59b3b196f00219451fb2c89ee4dae2
private def poprfInfo : List Byte := asciiBytes "test info"
private def poprfWrongInfo : List Byte := asciiBytes "test infp"
private def poprfHashes : DLEQHashes p256N P256Torsion :=
  p256DLEQHashes (fun x => encodeCompressed x.val) Wire.modePOPRF
private def poprfTv1Proof : BatchedProof p256N :=
  ⟨((0xf8a33690b87736c854eadfcaab58a59b8d9c03b569110b6f31f8bf7577f3fbb8 : ℕ) : ZMod p256N),
   ((0x5a8a0c38468ccde1ba942be501654adb106167c8eb178703ccb42bccffb9231a : ℕ) : ZMod p256N)⟩
private abbrev pT2 : ℕ := 0xe61c7390c163405c2a531b3f1892d0b3a2c46a99d4ce909806857db75284eb14
private abbrev pT2Inv : ℕ := 0x8d8c2a51ae45e8471a9906668ff5d5bf50b3afb37f4ec76c9bf41ff078a9baca
private abbrev pTW : ℕ := 0xe0ff67a569d622c2f3f6a0d1d61b30514550986e924c04401a002451d6d647f8
private abbrev pC1 : ℕ := 0xf8a33690b87736c854eadfcaab58a59b8d9c03b569110b6f31f8bf7577f3fbb8
private abbrev pS1 : ℕ := 0x5a8a0c38468ccde1ba942be501654adb106167c8eb178703ccb42bccffb9231a
private abbrev pSk : ZMod p256N := (poprfSkNat : ZMod p256N)
private abbrev pTk : ZMod p256N := tweakedKey h3Poprf pSk poprfInfo
private abbrev pP2 : P256Torsion := h1Torsion Wire.modePOPRF a3Input1
private abbrev pBl : P256Torsion := a3Blind1Unit • pP2
private abbrev pEv : P256Torsion := pTk⁻¹ • pBl
private def pRawTpk : Pt := ⟨0x02cb34d638e1978e2bacfe779702d38c26a412ebd091cf4f4898dee036ceaea6,
  0x68ee8633af42d621e3cdc8a5d8e5ec9ebeb3cb734b3da0e2f64e4fc47ad340f6⟩
private def pRawBl : Pt := ⟨0x1563e127099a8f61ed51eeede05d747a8da2be329b40ba1f0db0b2bd9dd4e2c0,
  0xff480ffff8ad4a6ec4eb208b075faf010f9b7f35cc8d3c6caec9099b9e59489d⟩
private def pRawEv : Pt := ⟨0xc5e5300c2d9e6ba7f3f4ad60500ad93a0157e6288eb04b67e125db024a2c74d2,
  0x5de7f66b485cd789a59daed3c7e69f449f9f625385eaf1c59fdc9430a921c09c⟩
private theorem pP2_toRaw : P256.toRaw pP2.val = some
    ⟨0xc9031cdba9c551fe5dd61761cce41a9ba825a5a7383cf85e258d182a709bfc7a,
    0xf8076b1b2f0f64dfdc9cde62325c68fd961166d43038e92c411380d0c3c414fb⟩ ∧ pP2 ≠ 0 :=
  toRaw_h1Torsion _ (by decide +kernel) (by decide +kernel)
private theorem pTk_eq : pTk = (pT2 : ZMod p256N) := by
  change (poprfSkNat : ZMod p256N) + (h2sRawNat Wire.modePOPRF _ : ZMod p256N) = _
  rw [← Nat.cast_add]; exact zmod_eq_of_mod_eq (by decide +kernel)
private theorem pTk_ne_zero : pTk ≠ 0 := by rw [pTk_eq]; exact zmod_ne_of_mod_ne (by decide +kernel)
private theorem pTk_inv_eq : pTk⁻¹ = (pT2Inv : ZMod p256N) := by
  rw [pTk_eq]; exact inv_eq_of_mul_eq_one_right (by
    rw [← Nat.cast_mul, ← Nat.cast_one]; exact zmod_eq_of_mod_eq (by decide +kernel))
private theorem pPk_ne_zero : pSk • torsionG ≠ 0 :=
  smul_ne_zero (zmod_ne_of_mod_ne (by decide +kernel))
    (torsion_ne_zero (by change (P256.toRaw P256.G).isSome = true; rw [P256.toRaw_G]; rfl))
private theorem pTpk_toRaw : P256.toRaw (pTk • torsionG).val = some pRawTpk := by
  rw [pTk_eq]; exact toRaw_g_smul rfl (by decide) (by rw [P256.toRaw_G]; decide +kernel)
private theorem pBl_toRaw : P256.toRaw pBl.val = some pRawBl := by
  rw [toRaw_blind1, pP2_toRaw.left]; decide +kernel
private theorem pEv_toRaw : P256.toRaw pEv.val = some pRawEv := by
  rw [pEv, pTk_inv_eq, toRaw_sub_smul (by decide), pBl_toRaw]; decide +kernel
/-- Official RFC 9497 Appendix A.3.3 [DavidsonFazHernandezSullivanWood2023]:
`DeriveKeyPair`, `tweakedKey`, and `tweakedPublicKey` verification (Appendix A.3.3 prints `skSm`
and `pkSm` for `DeriveKeyPair`, `Info = "test info"` appears in Appendix A.3.3.1,
`tweakedKey`/`tweakedPublicKey` are spec-derived intermediates, and `Wire.framedInfo "test info"`
is already verified in `CslibFrontierTests.Crypto.Vectors.ProtocolsAndWire`). -/
theorem rfc9497_a33_deriveKeyPair_and_tweak :
    hashToScalarP256 (Wire.dst .deriveKeyPair Wire.modePOPRF Wire.p256Sha256.suiteIDBytes)
      ((Wire.deriveKeyPairInput a3Seed a3KeyInfo 0x00).getD []) = (poprfSkNat : ZMod p256N) ∧
    encodeCompressed ((poprfSkNat : ZMod p256N) • torsionG).val =
      hexBytes "030d7ff077fddeec965db14b794f0cc1ba9019b04a2f4fcc1fa525dedf72e2a3e3" ∧
    tweakedKey h3Poprf (poprfSkNat : ZMod p256N) poprfInfo =
      ((0xe61c7390c163405c2a531b3f1892d0b3a2c46a99d4ce909806857db75284eb14 : ℕ) : ZMod p256N) ∧
    encodeCompressed (tweakedPublicKey torsionG h3Poprf
      ((poprfSkNat : ZMod p256N) • torsionG) poprfInfo).val =
      hexBytes "0202cb34d638e1978e2bacfe779702d38c26a412ebd091cf4f4898dee036ceaea6" :=
  ⟨hashToScalarP256_eq (by decide +kernel),
   by rw [encodeCompressed_eq_encOpt, toRaw_sub_smul (by decide)]
      change encOpt (jacSmul (P256.toRaw P256.G) _) = _; rw [P256.toRaw_G]; decide +kernel,
   pTk_eq,
   by rw [tweakedPublicKey_smul_eq, encodeCompressed_eq_encOpt, pTpk_toRaw]; decide +kernel⟩
/-- Official RFC 9497 Appendix A.3.3.1 [DavidsonFazHernandezSullivanWood2023]:
Mode `0x02` POPRF Test Vector 1 (`blind`, `poprfBlindEvaluate`, swapped-role 64-byte
DLEQ `proof`, and `poprfFinalize`). -/
theorem rfc9497_a33_tv1_poprf :
    let H1 := h1Torsion Wire.modePOPRF; let sk : ZMod p256N := (poprfSkNat : ZMod p256N)
    let pk := sk • torsionG; let tk := tweakedKey h3Poprf sk poprfInfo
    let bl := a3Blind1Unit • H1 a3Input1; let ev := tk⁻¹ • bl
    let out := hexBytes "193a92520bd8fd1f37accb918040a57108daa110dc4f659abe212636d245c592"
    blind H1 a3Input1 a3Blind1Unit = some bl ∧
    encodeCompressed bl.val =
      hexBytes "031563e127099a8f61ed51eeede05d747a8da2be329b40ba1f0db0b2bd9dd4e2c0" ∧
    poprfBlindEvaluate torsionG poprfHashes h3Poprf sk poprfInfo bl (a3ProofNonceNat : ZMod p256N) =
      some ⟨ev, poprfTv1Proof⟩ ∧
    encodeCompressed ev.val =
      hexBytes "02c5e5300c2d9e6ba7f3f4ad60500ad93a0157e6288eb04b67e125db024a2c74d2" ∧
    encodeProofP256 poprfTv1Proof =
      hexBytes ("f8a33690b87736c854eadfcaab58a59b8d9c03b569110b6f31f8bf7577f3fbb8" ++
        "5a8a0c38468ccde1ba942be501654adb106167c8eb178703ccb42bccffb9231a") ∧
    poprfFinalize torsionG poprfHashes h2Poprf h3Poprf pk a3Input1 poprfInfo a3Blind1Unit bl
      ⟨ev, poprfTv1Proof⟩ = some out := by
  have hBlNe := torsion_ne_zero (by rw [pBl_toRaw]; rfl)
  have hGen : generateProof torsionG poprfHashes.challenge (sStmt (pTk • torsionG) pEv pBl)
      (poprfHashes.weights _) pTk (a3ProofNonceNat : ZMod p256N) = poprfTv1Proof := by
    have h0 := gen_proof_of_chal (sk := pT2) (c := pC1) (s := pS1)
      (comp_chal_eq (mode := Wire.modePOPRF) (by decide) pTpk_toRaw pEv_toRaw pBl_toRaw
        (toRaw_r1G (g := torsionG) rfl) rfl) (by decide +kernel) (by decide +kernel)
    rwa [← pTk_eq] at h0
  have hVer : verifyProof torsionG poprfHashes.challenge (sStmt (pTk • torsionG) pEv pBl)
      (poprfHashes.weights _) poprfTv1Proof = true := by
    rw [← hGen]; exact verifyProof_generateProof torsionG poprfHashes.challenge
      ((BatchedStatement.valid_singleton_iff _ _ _ _ _).mpr
        ⟨rfl, by rw [pEv, smul_smul, mul_inv_cancel₀ pTk_ne_zero, one_smul]⟩) _ _
  refine ⟨by simp only [blind, ite_eq_right pP2_toRaw.right],
    by rw [encodeCompressed_eq_encOpt, pBl_toRaw]; decide +kernel,
    by simp only [poprfBlindEvaluate, ite_eq_right (not_or.mpr ⟨hBlNe, pTk_ne_zero⟩), hGen],
    by rw [encodeCompressed_eq_encOpt, pEv_toRaw]; decide +kernel,
    encodeProofP256_eq (by decide) (by decide) (by decide +kernel), ?_⟩
  rw [poprfFinalize, tweakedPublicKey_smul_eq,
    ite_eq_right (not_or.mpr ⟨hBlNe, not_or.mpr ⟨pPk_ne_zero,
      not_or.mpr ⟨torsion_ne_zero (by rw [pTpk_toRaw]; rfl),
        torsion_ne_zero (by rw [pEv_toRaw]; rfl)⟩⟩⟩),
    ite_eq_left hVer, unblind_smul]
  simp only [h2Poprf, encodeCompressed_eq_encOpt, Option.some.injEq]
  rw [pTk_inv_eq, toRaw_sub_smul (by decide), pP2_toRaw.left]; decide +kernel
/-- Spec-derived wrong-`info` rejection on RFC 9497 Appendix A.3.3.1:
finalizing under `poprfWrongInfo` (`"test infp"`, differing in the final byte from `"test info"`)
fails DLEQ verification and returns `none`. -/
theorem rfc9497_a33_tv1_wrong_info_rejection :
    let sk : ZMod p256N := (poprfSkNat : ZMod p256N); let pk := sk • torsionG
    let tk := tweakedKey h3Poprf sk poprfInfo
    let bl := a3Blind1Unit • h1Torsion Wire.modePOPRF a3Input1
    poprfFinalize torsionG poprfHashes h2Poprf h3Poprf pk a3Input1 poprfWrongInfo a3Blind1Unit bl
      ⟨tk⁻¹ • bl, poprfTv1Proof⟩ = none := by
  have htW : tweakedKey h3Poprf pSk poprfWrongInfo = (pTW : ZMod p256N) := by
    change (poprfSkNat : ZMod p256N) + (h2sRawNat Wire.modePOPRF _ : ZMod p256N) = _
    rw [← Nat.cast_add]; exact zmod_eq_of_mod_eq (by decide +kernel)
  have htpkW : P256.toRaw ((pTW : ZMod p256N) • torsionG).val = some
      ⟨0xfa9d5d9c1681f46df715fcf99f743315702529b33441c4a8f728f4a68dd4eaa3,
      0x08de2222ce91cc8ad52cdaa07b09720e265f01212e8f62cfaf7faf8be7ce2e1e⟩ :=
    toRaw_g_smul rfl (by decide) (by rw [P256.toRaw_G]; decide +kernel)
  have hRS : (pS1 : ZMod p256N) + (pC1 : ZMod p256N) * pTk = (a3ProofNonceNat : ZMod p256N) := by
    rw [pTk_eq, ← Nat.cast_mul, ← Nat.cast_add]; exact zmod_eq_of_mod_eq (by decide +kernel)
  have hVerW := verify_false_of_chal (comp_chal_eq (mode := Wire.modePOPRF) (k3 := a3ProofNonceNat)
    (rT2 := jacSmul (P256.toRaw P256.G) ((pS1 + pC1 * pTW) % p256N)) (by decide) htpkW pEv_toRaw
    pBl_toRaw (by rw [smul_add_smul_smul, ← Nat.cast_mul, ← Nat.cast_add, ← ZMod.natCast_mod,
        toRaw_sub_smul (mod_lt_256 _)]; rfl)
    (by rw [singleton_comp_Z_eq (k := pTk) (by
          rw [pEv, smul_smul, mul_inv_cancel₀ pTk_ne_zero, one_smul]), smul_add_smul_smul, hRS]))
    (by rw [P256.toRaw_G]; decide +kernel)
  have hVerW' : verifyProof torsionG poprfHashes.challenge
      (BatchedStatement.singleton ((pTW : ZMod p256N) • torsionG) pEv pBl)
      (poprfHashes.weights _) poprfTv1Proof = false := hVerW
  dsimp only; rw [poprfFinalize, tweakedPublicKey_smul_eq, htW, ite_eq_right (not_or.mpr
    ⟨torsion_ne_zero (by rw [pBl_toRaw]; rfl), not_or.mpr ⟨pPk_ne_zero,
      not_or.mpr ⟨torsion_ne_zero (by rw [htpkW]; rfl),
        torsion_ne_zero (by rw [pEv_toRaw]; rfl)⟩⟩⟩),
    ite_eq_right (Bool.eq_false_iff.mp hVerW')]
/-! ### Spec-derived concrete `BatchedDLEQ` witness directly on `P256Subgroup` -/
private def p256SubgroupVoprfHashes : DLEQHashes p256N P256Subgroup :=
  p256DLEQHashes (fun x => encodeCompressed x.val) Wire.modeVOPRF
/-- Spec-derived concrete `BatchedDLEQ.generateProof` and `verifyProof` witness directly on
`P256Subgroup` using the RFC 9497 Appendix A.3.2 key pair
`(voprfSkNat, pkSm)` and `C = 2 • subgroupGenerator`. -/
theorem rfc9497_p256Subgroup_batchedDLEQ :
    let g := subgroupGenerator; let sk : ZMod p256N := (voprfSkNat : ZMod p256N)
    let C := ((2 : ℕ) : ZMod p256N) • g; let st := BatchedStatement.singleton (sk • g) C (sk • C)
    let expectedProof : BatchedProof p256N :=
      ⟨((0x8150130270891de74dc3399e5a77cffd1829ed7747f79c6a4042ce918b2ad629 : ℕ) : ZMod p256N),
       ((0xf4da765d5aa393b607ec33d6b6e95b04e00cdc6485786420eee324cf5fcd0b16 : ℕ) : ZMod p256N)⟩
    generateProof g p256SubgroupVoprfHashes.challenge st (p256SubgroupVoprfHashes.weights st)
      sk (a3ProofNonceNat : ZMod p256N) = expectedProof ∧
    verifyProof g p256SubgroupVoprfHashes.challenge st (p256SubgroupVoprfHashes.weights st)
      expectedProof = true := by
  extract_lets g sk C st expectedProof
  have hPkRaw : P256.toRaw (sk • g).val = some vRawPk := toRaw_vPk (g := g) rfl
  have hCRaw : P256.toRaw C.val = some
      ⟨0x7cf27b188d034f7e8a52380304b51ac3c08969e277f21b35a60b48fc47669978,
      0x07775510db8ed040293d9ac69f7430dbba7dade63ce982299e04b79d227873d1⟩ := by
    rw [sub_smul_val, two_nsmul, ← P256.rawAdd_toRaw, show g.val = P256.G from rfl, P256.toRaw_G]
    decide +kernel
  have hDRaw : P256.toRaw (sk • C).val = some
      ⟨0xa8f4e226e6701f3eb009690c16971840e0ee913657c69bba4cea0d233f2e6e11,
      0xc68a224271a2012dd81750b5ec91c381a06ea63bf526f76f47ce61c1ef0a61ed⟩ := by
    rw [show sk • C = ((2 : ℕ) : ZMod p256N) • (sk • g) by exact smul_comm _ _ _,
      sub_smul_val, two_nsmul, ← P256.rawAdd_toRaw, hPkRaw]; decide +kernel
  have hGen := gen_proof_of_chal (sk := voprfSkNat)
    (c := 0x8150130270891de74dc3399e5a77cffd1829ed7747f79c6a4042ce918b2ad629)
    (s := 0xf4da765d5aa393b607ec33d6b6e95b04e00cdc6485786420eee324cf5fcd0b16)
    (comp_chal_eq (mode := Wire.modeVOPRF) (by decide) hPkRaw hCRaw hDRaw (toRaw_r1G (g := g) rfl)
      rfl) (by decide +kernel) (by decide +kernel)
  refine ⟨hGen, ?_⟩
  dsimp only [expectedProof, st]; rw [← hGen]
  exact verifyProof_generateProof g p256SubgroupVoprfHashes.challenge
    ((BatchedStatement.valid_singleton_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) _ _

end CslibFrontierTests.Crypto.Vectors.RFC9497Oprf
