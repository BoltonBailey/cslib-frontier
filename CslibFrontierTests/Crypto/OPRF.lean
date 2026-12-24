/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Primitives.Curves.Ristretto255
import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Protocol

/-!
# Diffie–Hellman and RFC 9497 OPRF protocols: checked instances and hypothesis probes

An ordinary `module` client of `CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman`
([BonehShoup2023], Section 11.6.3, pp. 454–456) and
`CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Protocol` (IETF RFC 9497: `OPRF`, `VOPRF`, `POPRF`,
batched Fiat–Shamir Chaum–Pedersen DLEQ proofs, and ROM bounds):

* **Abstract `DiffieHellman` probes (`ZMod 3`, `ZMod 5`, and hypothesis counterexamples):**
  * In `ZMod 3` with generator `1`, the nonzero hashed inputs `2` and `1` induce the same `OPRF1`
    message distribution (`uniformOfFintype_bind_units_smul_of_ne_zero`).
  * In `ZMod 5` with generator `1`, `uniformOfFintype_bind_maskedUnblind_add_of_ne_zero` applies
    with `d v = 2`.
  * `h ≠ 0` is required in `uniformOfFintype_bind_units_smul_of_ne_zero`: in `ZMod 3`, `ρ • 0` is
    always `0`, which `ρ • 1` never is.
  * Primality of `q` is required in `uniformOfFintype_bind_units_smul_of_ne_zero`: in `ZMod 4` with
    generator `1`, the input `2` is nonzero yet `ρ • 2 = 2` for every unit `ρ`, whereas `ρ • 1` can
    be `1`.
  * `g` generating the group is required in `uniformOfFintype_bind_maskedBlind`: in `ZMod 2` with
    `g = 0`, `maskedBlind 0 1 τ 1` is always `1`, whereas `τ • 0` is always `0`.
  * `d v ≠ 0` is required in `uniformOfFintype_bind_maskedUnblind_add_of_ne_zero`: in `ZMod 3`, an
    honest sender (`d = 0`) makes the receiver compute `k • h`, which `k • h + ρ • g` never is.
  * Primality of `q` is required in `uniformOfFintype_bind_maskedUnblind_add_of_ne_zero`: in
    `ZMod 4` with `g = 1`, `d _ = 2`, and `k = h = 0`, the receiver always computes `2`, whereas
    `0 • 0 + ρ • 1` is never `2`.
* **Concrete `schnorrDecodableGroups` / `d23` (`q = 11`, `p = 23`, `g = 2`) `RFC9497.Protocol`
  instances and negative/hypothesis-necessity probes:**
  * Concrete wire serialization (`i2ospSerializeWord`, `GroupWireConfig.ofI2osp`, `d23_hSer`),
    nonzero decoding (`wordCheckNonzero_eq_isSome_decodeNonzero`), composite weight derivation, and
    `BatchedDLEQ` challenge/verifier agreement.
  * Concrete DLEQ proof completeness (`wordDleqVerifyProof_generateProof`), out-of-range challenge
    rejection, mismatched-batch rejection, and forged-proof rejection.
  * Concrete three-mode `.oprf`/`.voprf`/`.poprf` honest correctness (including oversized `info` and
    `H.hash` seed lengths in `.oprf`, and oversized `info` in `.voprf`), singleton
    `wordProtocolFinalizeBatch` equivalence, `Spec` bridges, request blindness, and abort boundaries
    (identity `hashToGroup`, zero/order-multiple server keys across all three modes including empty
    batches, mismatched/identity `pkWord` in `.voprf`/`.poprf` single and batch evaluation,
    zero-tweak `.poprf` on empty batches, identity `st.requestWord`/`evalWord`/`pkWord`/`tpk`,
    `Spec` `finalize`/`voprfFinalize`/`poprfFinalize` zero-`evaluatedElement` rejection even under
    accepting DLEQ proofs, missing/bad DLEQ proofs, and concrete `ristretto255-SHA512` key-pair
    validation regressions).
  * Concrete `d23` batch collision bounds (`1 / 11`), `wireChallengeTranscript` injectivity,
    lazy-ROM completeness (`wordDleqRomVerify_complete`) and forged-proof rejection,
    `SigmaProtocol.chaumPedersen` equivalence, and the `schnorrGroups` / `d23` uniform-weight
    batch Chaum–Pedersen ROM wrong-output soundness instantiation.
-/

public section

-- Regression client module exercising ordinary imports; exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OPRF

open Cslib Cslib.Probability Cslib.Crypto.Protocols.OPRF

/-- The hypotheses of `uniformOfFintype_bind_units_smul_of_ne_zero` hold in `ZMod 3` with generator
`1`: the nonzero inputs `2` and `1` give the sender of `OPRF1` the same view. -/
example (f : ZMod 3 → PMF Bool) :
    ((PMF.uniformOfFintype (ZMod 3)ˣ).bind fun ρ => f (ρ • (2 : ZMod 3))) =
      (PMF.uniformOfFintype (ZMod 3)ˣ).bind fun ρ => f (ρ • (1 : ZMod 3)) :=
  uniformOfFintype_bind_units_smul_of_ne_zero (g := (1 : ZMod 3)) (h := (2 : ZMod 3))
    (fun c => ⟨c, by simp⟩) (by decide) f

/-- The hypotheses of `uniformOfFintype_bind_maskedUnblind_add_of_ne_zero` hold in `ZMod 5` with
generator `1` and deviating offset `d v = 2`. -/
example (f : ZMod 5 → ZMod 5 → PMF Bool) :
    ((PMF.uniformOfFintype (ZMod 5)ˣ).bind fun ρ => (PMF.uniformOfFintype (ZMod 5)).bind fun τ =>
        f (maskedBlind (1 : ZMod 5) ρ τ (3 : ZMod 5))
          (maskedUnblind ((2 : ZMod 5) • (1 : ZMod 5)) ρ τ
            ((2 : ZMod 5) • maskedBlind (1 : ZMod 5) ρ τ (3 : ZMod 5) + 2))) =
      (PMF.uniformOfFintype (ZMod 5)).bind fun τ => (PMF.uniformOfFintype (ZMod 5)ˣ).bind fun ρ =>
        f (τ • (1 : ZMod 5)) ((2 : ZMod 5) • (3 : ZMod 5) + ρ • (1 : ZMod 5)) := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact uniformOfFintype_bind_maskedUnblind_add_of_ne_zero (g := (1 : ZMod 5))
    (fun c => ⟨c, by simp⟩) 2 3 (fun _ => 2) (fun _ => h2) f

/-- `h ≠ 0` is needed in `uniformOfFintype_bind_units_smul_of_ne_zero`: the hashed input `0` is
always sent as `0`, which no nonzero input in `ZMod 3` is. -/
example :
    ((PMF.uniformOfFintype (ZMod 3)ˣ).bind fun ρ => PMF.pure (ρ • (0 : ZMod 3))) ≠
      (PMF.uniformOfFintype (ZMod 3)ˣ).bind fun ρ => PMF.pure (ρ • (1 : ZMod 3)) := by
  intro h
  have hmem : (0 : ZMod 3) ∈
      ((PMF.uniformOfFintype (ZMod 3)ˣ).bind fun ρ => PMF.pure (ρ • (0 : ZMod 3))).support := by
    simp
  rw [h] at hmem
  simp [Units.smul_def] at hmem

/-- Primality of `q` is needed in `uniformOfFintype_bind_units_smul_of_ne_zero`: in `ZMod 4` with
generator `1`, the input `2` is nonzero and is always sent as `2`, which the input `1` never is. -/
example : (2 : ZMod 4) ≠ 0 ∧ (Function.Surjective fun c : ZMod 4 => c • (1 : ZMod 4)) ∧
    ((PMF.uniformOfFintype (ZMod 4)ˣ).bind fun ρ => PMF.pure (ρ • (2 : ZMod 4))) ≠
      (PMF.uniformOfFintype (ZMod 4)ˣ).bind fun ρ => PMF.pure (ρ • (1 : ZMod 4)) := by
  refine ⟨by decide, fun c => ⟨c, by simp⟩, fun h => ?_⟩
  have key : ∀ x : ZMod 4, x * 2 ≠ 1 := by decide
  have hmem : (1 : ZMod 4) ∈
      ((PMF.uniformOfFintype (ZMod 4)ˣ).bind fun ρ => PMF.pure (ρ • (1 : ZMod 4))).support := by
    simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]
    exact ⟨1, by simp, by simp⟩
  rw [← h] at hmem
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff, Units.smul_def,
    smul_eq_mul] at hmem
  obtain ⟨ρ, -, hρ⟩ := hmem
  exact key _ hρ.symm

/-- `g` must generate the group in `uniformOfFintype_bind_maskedBlind`: with `g = 0` in `ZMod 2`,
the message of `OPRF2` equals the blinded input rather than `τ • 0`. -/
example :
    ((PMF.uniformOfFintype (ZMod 2)).bind fun τ => PMF.pure (maskedBlind (0 : ZMod 2) 1 τ 1)) ≠
      (PMF.uniformOfFintype (ZMod 2)).bind fun τ => PMF.pure (τ • (0 : ZMod 2)) := by
  intro h
  have hmem : (1 : ZMod 2) ∈ ((PMF.uniformOfFintype (ZMod 2)).bind fun τ =>
      PMF.pure (maskedBlind (0 : ZMod 2) 1 τ 1)).support := by
    simp [maskedBlind]
  rw [h] at hmem
  simp at hmem

/-- `d v ≠ 0` is needed in `uniformOfFintype_bind_maskedUnblind_add_of_ne_zero`: in `ZMod 3`, an
honest sender (`d = 0`) makes the receiver compute `k • h`, which `k • h + ρ • g` never is. -/
example :
    ((PMF.uniformOfFintype (ZMod 3)ˣ).bind fun ρ => (PMF.uniformOfFintype (ZMod 3)).bind fun τ =>
        PMF.pure (maskedUnblind ((2 : ZMod 3) • (1 : ZMod 3)) ρ τ
          ((2 : ZMod 3) • maskedBlind (1 : ZMod 3) ρ τ (1 : ZMod 3) + 0))) ≠
      (PMF.uniformOfFintype (ZMod 3)).bind fun _ => (PMF.uniformOfFintype (ZMod 3)ˣ).bind fun ρ =>
        PMF.pure ((2 : ZMod 3) • (1 : ZMod 3) + ρ • (1 : ZMod 3)) := by
  intro h
  have hmem : (2 : ZMod 3) • (1 : ZMod 3) ∈
      ((PMF.uniformOfFintype (ZMod 3)ˣ).bind fun ρ => (PMF.uniformOfFintype (ZMod 3)).bind fun τ =>
        PMF.pure (maskedUnblind ((2 : ZMod 3) • (1 : ZMod 3)) ρ τ
          ((2 : ZMod 3) • maskedBlind (1 : ZMod 3) ρ τ (1 : ZMod 3) + 0))).support := by
    simp only [add_zero, maskedUnblind_smul_maskedBlind]
    simp
  rw [h] at hmem
  simp [Units.smul_def] at hmem

/-- Primality of `q` is needed in `uniformOfFintype_bind_maskedUnblind_add_of_ne_zero`: in
`ZMod 4` with generator `1`, `d _ = 2` is nonzero yet the receiver always computes `2`, which
`0 • 0 + ρ • 1` never is. -/
example :
    (Function.Surjective fun c : ZMod 4 => c • (1 : ZMod 4)) ∧
      (∀ _ : ZMod 4, (2 : ZMod 4) ≠ 0) ∧
      ((PMF.uniformOfFintype (ZMod 4)ˣ).bind fun ρ =>
          (PMF.uniformOfFintype (ZMod 4)).bind fun τ =>
            PMF.pure (maskedUnblind ((0 : ZMod 4) • (1 : ZMod 4)) ρ τ
              ((0 : ZMod 4) • maskedBlind (1 : ZMod 4) ρ τ (0 : ZMod 4) + 2))) ≠
        (PMF.uniformOfFintype (ZMod 4)).bind fun _ =>
          (PMF.uniformOfFintype (ZMod 4)ˣ).bind fun ρ =>
            PMF.pure ((0 : ZMod 4) • (0 : ZMod 4) + ρ • (1 : ZMod 4)) := by
  refine ⟨fun c => ⟨c, by simp⟩, fun _ => by decide, fun h => ?_⟩
  have hunit2 : ∀ u : (ZMod 4)ˣ, (u : ZMod 4) * 2 = 2 := by decide
  have hunitne2 : ∀ u : (ZMod 4)ˣ, (u : ZMod 4) ≠ 2 := by decide
  have hmem : (2 : ZMod 4) ∈
      ((PMF.uniformOfFintype (ZMod 4)ˣ).bind fun ρ => (PMF.uniformOfFintype (ZMod 4)).bind fun τ =>
        PMF.pure (maskedUnblind ((0 : ZMod 4) • (1 : ZMod 4)) ρ τ
          ((0 : ZMod 4) • maskedBlind (1 : ZMod 4) ρ τ (0 : ZMod 4) + 2))).support := by
    simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff, maskedUnblind,
      smul_eq_mul, zero_mul, mul_zero, zero_add, sub_zero, Units.smul_def]
    exact ⟨1, by simp, 0, by simp, (hunit2 _).symm⟩
  rw [h] at hmem
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff, smul_eq_mul,
    zero_mul, zero_add, Units.smul_def, mul_one] at hmem
  obtain ⟨_, -, ρ, -, hρ⟩ := hmem
  exact hunitne2 ρ hρ.symm

section RFC9497Protocol

open Cslib.Crypto Cslib.Crypto.Protocols.OPRF Cslib.Crypto.Protocols.OPRF.RFC9497
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped ENNReal NNReal

/-- The Schnorr subgroup of order `11` in `(ZMod 23)ˣ`, generated by `2`. -/
private abbrev d23 : SchnorrGroup.Desc :=
  ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩

private instance : AddCommGroup (schnorrDecodableGroups.Carrier d23) :=
  schnorrDecodableGroups.addCommGroup d23

private instance : Module (ZMod 11) (schnorrDecodableGroups.Carrier d23) :=
  schnorrDecodableGroups.module d23

private instance : Module (ZMod (schnorrDecodableGroups.order d23))
    (schnorrDecodableGroups.Carrier d23) :=
  schnorrDecodableGroups.module d23

private instance : DecidableEq (ZMod (schnorrDecodableGroups.order d23)) :=
  inferInstanceAs (DecidableEq (ZMod 11))

private instance : NeZero (schnorrDecodableGroups.order d23) :=
  ⟨(schnorrDecodableGroups.prime_order d23).ne_zero⟩

private instance : DecidableEq (schnorrDecodableGroups.Carrier d23) := fun x y =>
  decidable_of_iff (schnorrDecodableGroups.encode d23 x = schnorrDecodableGroups.encode d23 y)
    (schnorrDecodableGroups.encode_injective d23).eq_iff

private instance : AddCommGroup (schnorrGroups.Carrier d23) :=
  schnorrGroups.addCommGroup d23

private instance : Module (ZMod 11) (schnorrGroups.Carrier d23) :=
  schnorrGroups.module d23

private instance : DecidableEq (schnorrGroups.Carrier d23) := fun x y =>
  decidable_of_iff (schnorrGroups.encode d23 x = schnorrGroups.encode d23 y)
    (schnorrGroups.encode_injective d23).eq_iff

private abbrev d23Cfg (mode : Mode) : GroupWireConfig schnorrDecodableGroups d23 :=
  GroupWireConfig.ofI2osp schnorrDecodableGroups d23 mode .p256Sha256 2

private abbrev d23H : HashOracles :=
  ⟨fun _ _ => [false, true], fun _ _ => 3, fun _ => [4]⟩

private abbrev d23HId : HashOracles :=
  ⟨fun _ _ => [true], fun _ _ => 3, fun _ => [4]⟩

private abbrev d23HLong : HashOracles :=
  ⟨fun _ _ => [false, true], fun _ _ => 3, fun _ => List.replicate 65536 0⟩

private abbrev d23HTwo : HashOracles :=
  ⟨fun _ inp => if inp = [1] then [false, true] else
      schnorrDecodableGroups.encode d23 ((2 : ZMod 11) • schnorrDecodableGroups.generator d23),
    fun _ _ => 3, fun _ => [4]⟩

private abbrev d23BigInfo : List Byte :=
  List.replicate 65536 0

private theorem d23_hSer (mode : Mode) (x : schnorrDecodableGroups.Carrier d23) :
    ∃ b, (d23Cfg mode).serializeElem (schnorrDecodableGroups.encode d23 x) = some b ∧
      b.length < 65536 := by
  have his := SchnorrGroup.isElem_encode d23 x
  simp only [SchnorrGroup.isElem, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at his
  have hbits : (Turing.MultiTapeTM.ofBits (schnorrDecodableGroups.encode d23 x)).bits =
      schnorrDecodableGroups.encode d23 x := his.1
  have hlt : Turing.MultiTapeTM.ofBits (schnorrDecodableGroups.encode d23 x) < 256 ^ 2 :=
    his.2.2.1.trans (by decide)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr hlt)
  refine ⟨b, ?_, (i2osp_length hb).symm ▸ by decide⟩
  simp [d23Cfg, GroupWireConfig.ofI2osp, i2ospSerializeWord, hbits, hb]

private theorem d23_hSeedLen (x : List Byte) : (d23H.hash x).length < 65536 := by
  simp

private theorem d23H_group_eq_gen (dst inp : List Byte) :
    d23H.hashToGroup dst inp =
      schnorrDecodableGroups.encode d23 (schnorrDecodableGroups.generator d23) :=
  rfl

/-- Concrete `d23` `wordCheckNonzero` vs `Spec.decodeNonzero` on the generator `[false, true]`,
identity `[true]`, and out-of-subgroup `[true, false, true]`, plus `i2ospSerializeWord` positive,
non-canonical, and overflow checks. -/
example :
    WordPPT.wordCheckNonzero schnorrDecodableGroups d23 [false, true] =
        (decodeNonzero schnorrDecodableGroups d23 [false, true]).isSome ∧
      WordPPT.wordCheckNonzero schnorrDecodableGroups d23 [true] = false ∧
      (decodeNonzero schnorrDecodableGroups d23 [true]).isSome = false ∧
      WordPPT.wordCheckNonzero schnorrDecodableGroups d23 [true, false, true] = false ∧
      i2ospSerializeWord 2 [true, false, true] = some [0, 5] ∧
      i2ospSerializeWord 2 [true, false] = none ∧
      i2ospSerializeWord 1 (List.replicate 9 true) = none := by
  rw [wordCheckNonzero_eq_isSome_decodeNonzero schnorrDecodableGroups d23 [false, true],
    ← wordCheckNonzero_eq_isSome_decodeNonzero schnorrDecodableGroups d23 [true]]
  simp only [WordPPT.wordCheckNonzero, schnorrDecodableGroups_isElem]
  decide

/-- Concrete `d23` `GroupWireConfig.ofI2osp`, derived DST separation, composite weight derivation,
wire challenge hashing, and proof reconstruction (`BatchedDLEQ` bridge). -/
example :
    let cfg := d23Cfg .voprf
    let genW := [false, true]
    let g2W := [false, false, true]
    let comp : WordPPT.WordCompositePair := ⟨genW, g2W⟩
    let comm : WordPPT.WordDleqCommitment := ⟨genW, g2W⟩
    let g := schnorrDecodableGroups.generator d23
    cfg.hashToGroupDST ≠ cfg.hashToScalarDST ∧
      wordCompositeCoeffsLoop 11 d23H cfg.hashToScalarDST [4] 0 [[0, 2]] [[0, 4]] = some [3] ∧
      wordDeriveCompositeCoeffs schnorrDecodableGroups d23 cfg d23H genW [genW] [g2W] =
        some [3] ∧
      (wordComputeCompositesWithWire schnorrDecodableGroups d23 cfg d23H genW [genW]
          [g2W]).isSome = true ∧
      (wireChallengeTranscript cfg genW comp comm).isSome = true ∧
      wordDleqChallenge schnorrDecodableGroups d23 cfg d23H genW comp comm = some 3 ∧
      (cfg.toDLEQHashes schnorrDecodableGroups d23 d23H).batchWeight g 0 g ((2 : ZMod 11) • g) =
        (cfg.compositeWeightNat schnorrDecodableGroups d23 d23H g 0 g ((2 : ZMod 11) • g) :
          ZMod 11) ∧
      (cfg.toDLEQHashes schnorrDecodableGroups d23 d23H).challenge g g g g g =
        cfg.challengeHash schnorrDecodableGroups d23 d23H g g g g g ∧
      (⟨3, 2⟩ : WordDleqProof).toBatchedProof 11 = ⟨3, 2⟩ := by
  simp only [wordDeriveCompositeCoeffs, wordComputeCompositesWithWire,
    WordPPT.wordComputeComposites, schnorrDecodableGroups_isElem]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

/-- Concrete `d23` `wordDleqVerifyCompositeProof` and `wordDleqVerifyProof` equivalence with
`BatchedDLEQ` (`reconstructCommitment`, `verifyProof`), plus out-of-range scalar, mismatched-batch,
and forged-proof rejections. -/
example :
    let cfg := d23Cfg .voprf
    let g := schnorrDecodableGroups.generator d23
    let cs : Fin 2 → schnorrDecodableGroups.Carrier d23 := ![g, (2 : ZMod 11) • g]
    let ds : Fin 2 → schnorrDecodableGroups.Carrier d23 := ![(3 : ZMod 11) • g, (6 : ZMod 11) • g]
    let prf : WordDleqProof := ⟨3, 2⟩
    let stmt : BatchedStatement (schnorrDecodableGroups.Carrier d23) :=
      ⟨(3 : ZMod 11) • g, List.ofFn cs, List.ofFn ds, by simp⟩
    let hashes := cfg.toDLEQHashes schnorrDecodableGroups d23 d23H
    let comp : CompositePair (schnorrDecodableGroups.Carrier d23) := ⟨g, (3 : ZMod 11) • g⟩
    let comm := reconstructCommitment g ((3 : ZMod (schnorrDecodableGroups.order d23)) • g)
      comp (prf.toBatchedProof (schnorrDecodableGroups.order d23))
    wordDleqVerifyCompositeProof schnorrDecodableGroups d23 cfg d23H
        (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • g))
        ⟨schnorrDecodableGroups.encode d23 g,
          schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • g)⟩ prf =
      decide ((3 : ZMod (schnorrDecodableGroups.order d23)) =
        cfg.challengeHash schnorrDecodableGroups d23 d23H
          ((3 : ZMod (schnorrDecodableGroups.order d23)) • g) g
          ((3 : ZMod (schnorrDecodableGroups.order d23)) • g) comm.t2 comm.t3) ∧
      wordDleqVerifyProof schnorrDecodableGroups d23 cfg d23H
        (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • g))
        (List.ofFn fun i => schnorrDecodableGroups.encode d23 (cs i))
        (List.ofFn fun i => schnorrDecodableGroups.encode d23 (ds i)) prf =
      verifyProof g hashes.challenge stmt (hashes.weights stmt) (prf.toBatchedProof 11) :=
  ⟨wordDleqVerifyCompositeProof_eq_reconstructCommitment schnorrDecodableGroups d23 (d23Cfg .voprf)
    d23H _ _ _ ⟨3, 2⟩ (by decide) (by decide) (d23_hSer .voprf),
   wordDleqVerifyProof_eq_batchedVerifyProof schnorrDecodableGroups d23 (d23Cfg .voprf) d23H _
    (by decide) _ _ ⟨3, 2⟩ (by decide) (by decide) (d23_hSer .voprf) d23_hSeedLen⟩

example :
    let cfg := d23Cfg .voprf
    let genW := [false, true]
    let pkW :=
      schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • schnorrDecodableGroups.generator d23)
    let comp : WordPPT.WordCompositePair := ⟨genW, pkW⟩
    wordDleqVerifyCompositeProof schnorrDecodableGroups d23 cfg d23H pkW comp ⟨11, 0⟩ = false ∧
      wordDleqVerifyProof schnorrDecodableGroups d23 cfg d23H pkW [genW] [pkW, pkW] ⟨3, 2⟩ =
        false ∧
      wordDleqVerifyProof schnorrDecodableGroups d23 cfg d23H pkW [genW] [pkW] ⟨0, 0⟩ = false := by
  intro cfg genW pkW comp
  refine ⟨by simp [wordDleqVerifyCompositeProof, schnorrDecodableGroups, schnorrGroups, d23],
    by simp [wordDleqVerifyProof, wordComputeCompositesWithWire, wordDeriveCompositeCoeffs], ?_⟩
  cases h : wordDleqVerifyProof schnorrDecodableGroups d23 cfg d23H pkW [genW] [pkW] ⟨0, 0⟩ with
  | false => rfl
  | true =>
    exfalso
    cases hcomp : wordComputeCompositesWithWire schnorrDecodableGroups d23 cfg d23H pkW [genW] [pkW]
    · simp [wordDleqVerifyProof, hcomp] at h
    · simp only [wordDleqVerifyProof, hcomp] at h
      obtain ⟨_, _, _, _, _, _, _, hchal⟩ :=
        (wordDleqVerifyCompositeProof_eq_true_iff schnorrDecodableGroups d23 cfg d23H pkW _
          ⟨0, 0⟩).mp h
      simp only [wordDleqChallenge, Option.map_eq_some_iff] at hchal
      obtain ⟨_, -, hchal⟩ := hchal
      exact absurd hchal (show 3 % schnorrDecodableGroups.order d23 ≠ 0 by decide)

/-- Concrete `d23` `wordDleqVerifyProof_generateProof` completeness on a 2-element valid batch
and `wordDleqVerify_of_wordDleqVerifyCompositeProof` witness extraction on any accepted proof. -/
example {opt : Option WordDleqProof}
    (hopt : opt ∈ (wordDleqGenerateProof schnorrDecodableGroups 4 d23 (d23Cfg .voprf) d23H 3
      (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • schnorrDecodableGroups.generator d23))
      (List.ofFn fun i : Fin 2 =>
        schnorrDecodableGroups.encode d23 ((![schnorrDecodableGroups.generator d23,
          (2 : ZMod 11) • schnorrDecodableGroups.generator d23] : Fin 2 → _) i))
      (List.ofFn fun i : Fin 2 =>
        schnorrDecodableGroups.encode d23 ((![(3 : ZMod 11) • schnorrDecodableGroups.generator d23,
          (6 : ZMod 11) • schnorrDecodableGroups.generator d23] : Fin 2 → _) i))).eval.support) :
    ∃ prf, opt = some prf ∧
      wordDleqVerifyProof schnorrDecodableGroups d23 (d23Cfg .voprf) d23H
        (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • schnorrDecodableGroups.generator d23))
        (List.ofFn fun i : Fin 2 =>
          schnorrDecodableGroups.encode d23 ((![schnorrDecodableGroups.generator d23,
            (2 : ZMod 11) • schnorrDecodableGroups.generator d23] : Fin 2 → _) i))
        (List.ofFn fun i : Fin 2 =>
          schnorrDecodableGroups.encode d23
            ((![(3 : ZMod 11) • schnorrDecodableGroups.generator d23,
              (6 : ZMod 11) • schnorrDecodableGroups.generator d23] : Fin 2 → _) i))
        prf = true :=
  wordDleqVerifyProof_generateProof schnorrDecodableGroups (d23Cfg .voprf) d23H 3 (by decide)
    _ _ (fun i => by
      fin_cases i
      · rfl
      · change (6 : ZMod 11) • schnorrDecodableGroups.generator d23 =
          (3 : ZMod 11) • (2 : ZMod 11) • schnorrDecodableGroups.generator d23
        rw [smul_smul]
        norm_num)
    (d23_hSer .voprf) d23_hSeedLen hopt

example (prf : WordDleqProof)
    (h : wordDleqVerifyCompositeProof schnorrDecodableGroups d23 (d23Cfg .voprf) d23H [false, true]
      ⟨[false, true], [false, true]⟩ prf = true) :
    prf.challenge < 11 ∧ prf.response < 11 ∧
      ∃ comm, wordDleqChallenge schnorrDecodableGroups d23 (d23Cfg .voprf) d23H [false, true]
          ⟨[false, true], [false, true]⟩ comm = some prf.challenge ∧
        WordPPT.wordDleqVerify schnorrDecodableGroups d23 [false, true]
          ⟨[false, true], [false, true]⟩ comm prf.challenge prf.response = true := by
  have hiff := (wordDleqVerifyCompositeProof_eq_true_iff _ _ _ _ _ _ _).mp h
  have hwit := wordDleqVerify_of_wordDleqVerifyCompositeProof h
  exact ⟨hiff.1, hiff.2.1, hwit.2.2⟩

/-- Concrete `d23` end-to-end correctness across `.oprf`, `.voprf`, and `.poprf`, including
hypothesis-relaxation checks: in `.oprf` mode both `info` and `H.hash` outputs may exceed `65536`
bytes, and in `.voprf` mode `info` may exceed `65536` bytes. -/
example {optSt : Option OPRF1BlindState}
    (hSt : optSt ∈
      (wordProtocolBlind schnorrDecodableGroups 4 d23 (d23Cfg .oprf) d23HLong [1]).eval.support)
    {optEval : Option (List Bool × Option WordDleqProof)}
    (hEval : optEval ∈ (match optSt with
      | none => (pure none : ProbComp (Option (List Bool × Option WordDleqProof)))
      | some st => wordProtocolBlindEvaluate schnorrDecodableGroups 4 d23 (d23Cfg .oprf) d23HLong 3
          (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • schnorrDecodableGroups.generator d23))
          st.requestWord d23BigInfo).eval.support) :
    (do
      let st ← optSt
      let (ev, prf) ← optEval
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .oprf) d23HLong
        (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • schnorrDecodableGroups.generator d23))
        [1] d23BigInfo st ev prf) =
      wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .oprf) d23HLong 3 [1] d23BigInfo ∧
    (wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .oprf) d23HLong 3 [1]
        d23BigInfo).isSome = true :=
  wordProtocolFinalize_wordProtocolBlindEvaluate_wordProtocolBlind schnorrDecodableGroups
    (d23Cfg .oprf) d23HLong 3 [1] d23BigInfo (schnorrDecodableGroups.generator_ne_zero d23) rfl
    (by decide) (fun hm => by cases hm) (show (3 : ZMod 11) ≠ 0 by decide) (d23_hSer .oprf)
    (fun hne => absurd rfl hne) hSt hEval

example {optSt : Option OPRF1BlindState}
    (hSt : optSt ∈
      (wordProtocolBlind schnorrDecodableGroups 4 d23 (d23Cfg .voprf) d23H [1]).eval.support)
    {optEval : Option (List Bool × Option WordDleqProof)}
    (hEval : optEval ∈ (match optSt with
      | none => (pure none : ProbComp (Option (List Bool × Option WordDleqProof)))
      | some st => wordProtocolBlindEvaluate schnorrDecodableGroups 4 d23 (d23Cfg .voprf) d23H 3
          (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • schnorrDecodableGroups.generator d23))
          st.requestWord d23BigInfo).eval.support) :
    (do
      let st ← optSt
      let (ev, prf) ← optEval
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .voprf) d23H
        (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • schnorrDecodableGroups.generator d23))
        [1] d23BigInfo st ev prf) =
      wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .voprf) d23H 3 [1] d23BigInfo ∧
    (wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .voprf) d23H 3 [1] d23BigInfo).isSome =
      true :=
  wordProtocolFinalize_wordProtocolBlindEvaluate_wordProtocolBlind schnorrDecodableGroups
    (d23Cfg .voprf) d23H 3 [1] d23BigInfo (schnorrDecodableGroups.generator_ne_zero d23) rfl
    (by decide) (fun hm => by cases hm) (show (3 : ZMod 11) ≠ 0 by decide) (d23_hSer .voprf)
    (fun _ => d23_hSeedLen) hSt hEval

example {optSt : Option OPRF1BlindState}
    (hSt : optSt ∈
      (wordProtocolBlind schnorrDecodableGroups 4 d23 (d23Cfg .poprf) d23H [1]).eval.support)
    {optEval : Option (List Bool × Option WordDleqProof)}
    (hEval : optEval ∈ (match optSt with
      | none => (pure none : ProbComp (Option (List Bool × Option WordDleqProof)))
      | some st => wordProtocolBlindEvaluate schnorrDecodableGroups 4 d23 (d23Cfg .poprf) d23H 3
          (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • schnorrDecodableGroups.generator d23))
          st.requestWord [1, 2]).eval.support) :
    (do
      let st ← optSt
      let (ev, prf) ← optEval
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .poprf) d23H
        (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • schnorrDecodableGroups.generator d23))
        [1] [1, 2] st ev prf) =
      wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .poprf) d23H 3 [1] [1, 2] ∧
    (wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .poprf) d23H 3 [1] [1, 2]).isSome =
      true :=
  wordProtocolFinalize_wordProtocolBlindEvaluate_wordProtocolBlind schnorrDecodableGroups
    (d23Cfg .poprf) d23H 3 [1] [1, 2] (schnorrDecodableGroups.generator_ne_zero d23) rfl
    (by decide) (fun _ => by decide) ⟨by decide, fun _ _ => by
      simp only
      decide⟩ (d23_hSer .poprf)
    (fun _ => d23_hSeedLen) hSt hEval

/-- Concrete `d23` checks of individual mode correctness theorems (`wordProtocol_correct_oprf`,
`wordProtocol_correct_voprf`, `wordProtocol_correct_poprf`) and singleton batch equivalences. -/
example {optSt : Option OPRF1BlindState}
    (hSt : optSt ∈
      (wordProtocolBlind schnorrDecodableGroups 4 d23 (d23Cfg .oprf) d23H [1]).eval.support)
    {optEval : Option (List Bool × Option WordDleqProof)}
    (hEval : optEval ∈ (match optSt with
      | none => (pure none : ProbComp (Option (List Bool × Option WordDleqProof)))
      | some st => wordProtocolBlindEvaluate schnorrDecodableGroups 4 d23 (d23Cfg .oprf) d23H 3
          [false, true] st.requestWord []).eval.support) :
    (do
      let st ← optSt
      let (ev, prf) ← optEval
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .oprf) d23H [false, true]
        [1] [] st ev prf) =
      wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .oprf) d23H 3 [1] [] := by
  obtain ⟨unbB, hSerOut, hLen⟩ :=
    d23_hSer .oprf ((3 : ZMod 11) • schnorrDecodableGroups.generator d23)
  obtain ⟨_, hFin⟩ := Option.isSome_iff_exists.mp
    ((@Wire.finalizeInput_isSome_iff [1] unbB).mpr ⟨by decide, hLen⟩)
  exact (wordProtocol_correct_oprf schnorrDecodableGroups (d23Cfg .oprf) d23H rfl 3 (by decide)
    [false, true] [1] [] (schnorrDecodableGroups.generator_ne_zero d23) rfl hSt hEval
    hSerOut hFin).1

example {optSt : Option OPRF1BlindState}
    (hSt : optSt ∈
      (wordProtocolBlind schnorrDecodableGroups 4 d23 (d23Cfg .voprf) d23H [1]).eval.support)
    {optEval : Option (List Bool × Option WordDleqProof)}
    (hEval : optEval ∈ (match optSt with
      | none => (pure none : ProbComp (Option (List Bool × Option WordDleqProof)))
      | some st => wordProtocolBlindEvaluate schnorrDecodableGroups 4 d23 (d23Cfg .voprf) d23H 3
          (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • schnorrDecodableGroups.generator d23))
          st.requestWord []).eval.support) :
    (do
      let st ← optSt
      let (ev, prf) ← optEval
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .voprf) d23H
        (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • schnorrDecodableGroups.generator d23))
        [1] [] st ev prf) =
      wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .voprf) d23H 3 [1] [] := by
  obtain ⟨unbB, hSerOut, hLen⟩ :=
    d23_hSer .voprf ((3 : ZMod 11) • schnorrDecodableGroups.generator d23)
  obtain ⟨_, hFin⟩ := Option.isSome_iff_exists.mp
    ((@Wire.finalizeInput_isSome_iff [1] unbB).mpr ⟨by decide, hLen⟩)
  exact (wordProtocol_correct_voprf schnorrDecodableGroups (d23Cfg .voprf) d23H rfl 3 (by decide)
    [1] [] (schnorrDecodableGroups.generator_ne_zero d23) rfl (d23_hSer .voprf) d23_hSeedLen
    hSt hEval hSerOut hFin).1

example {optSt : Option OPRF1BlindState}
    (hSt : optSt ∈
      (wordProtocolBlind schnorrDecodableGroups 4 d23 (d23Cfg .poprf) d23H [1]).eval.support)
    {optEval : Option (List Bool × Option WordDleqProof)}
    (hEval : optEval ∈ (match optSt with
      | none => (pure none : ProbComp (Option (List Bool × Option WordDleqProof)))
      | some st => wordProtocolBlindEvaluate schnorrDecodableGroups 4 d23 (d23Cfg .poprf) d23H 3
          (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • schnorrDecodableGroups.generator d23))
          st.requestWord [1, 2]).eval.support) :
    (do
      let st ← optSt
      let (ev, prf) ← optEval
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .poprf) d23H
        (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • schnorrDecodableGroups.generator d23))
        [1] [1, 2] st ev prf) =
      wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .poprf) d23H 3 [1] [1, 2] := by
  obtain ⟨unbB, hSerOut, hLen⟩ := d23_hSer .poprf
    (((3 + 3 : ZMod 11)⁻¹) • schnorrDecodableGroups.generator d23)
  obtain ⟨_, hFin⟩ := Option.isSome_iff_exists.mp
    ((@Wire.poprfFinalizeInput_isSome_iff [1] [1, 2] unbB).mpr ⟨by decide, by decide, hLen⟩)
  exact (wordProtocol_correct_poprf schnorrDecodableGroups (d23Cfg .poprf) d23H rfl 3 (by decide)
    [1] [1, 2] (schnorrDecodableGroups.generator_ne_zero d23) rfl rfl (by decide) (d23_hSer .poprf)
    d23_hSeedLen hSt hEval hSerOut hFin).1

/-- Concrete `d23` abort and nonzero-guard probes: identity `hashToGroup`, zero-tweak `.poprf`
(including empty batch `[]`), identity `st.requestWord` in `.oprf`, identity `evalWord`, identity
`pkWord` in `.voprf` (single and empty-batch), zero `tpk` in `.poprf`, and missing/bad proofs in
`.voprf` and `.poprf`. -/
example :
    let idSt : OPRF1BlindState := ⟨1, [true]⟩
    let okSt : OPRF1BlindState := ⟨1, [false, true]⟩
    let tpkZeroPk :=
      schnorrDecodableGroups.encode d23 ((8 : ZMod 11) • schnorrDecodableGroups.generator d23)
    wordProtocolBlind schnorrDecodableGroups 4 d23 (d23Cfg .oprf) d23HId [1] = pure none ∧
      wordProtocolBlindEvaluate schnorrDecodableGroups 4 d23 (d23Cfg .poprf) d23H 8
        tpkZeroPk [false, true] [1, 2] = pure none ∧
      wordProtocolBlindEvaluateBatch schnorrDecodableGroups 4 d23 (d23Cfg .poprf) d23H 8
        tpkZeroPk [] [1, 2] = pure none ∧
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .oprf) d23H [false, true] [1] []
        idSt [false, true] none = none ∧
      wordProtocolFinalizeBatch schnorrDecodableGroups d23 (d23Cfg .oprf) d23H [false, true] [[1]]
        [] [idSt] [[false, true]] none = none ∧
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .oprf) d23H [false, true] [1] []
        okSt [true] none = none ∧
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .voprf) d23H [false, true] [1] []
        okSt [true] (some ⟨3, 1⟩) = none ∧
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .poprf) d23H [false, true] [1] [1, 2]
        okSt [true] (some ⟨3, 1⟩) = none ∧
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .voprf) d23H [true] [1] []
        okSt [false, true] (some ⟨0, 0⟩) = none ∧
      wordProtocolFinalizeBatch schnorrDecodableGroups d23 (d23Cfg .voprf) d23H [true] [] []
        [] [] (some ⟨0, 0⟩) = none ∧
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .voprf) d23H [false, true] [1] []
        okSt [false, true] none = none ∧
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .poprf) d23H tpkZeroPk [1] [1, 2]
        okSt [false, true] (some ⟨0, 0⟩) = none ∧
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .poprf) d23H [false, true] [1] [1, 2]
        okSt [false, true] (some ⟨0, 0⟩) = none := by
  refine ⟨wordProtocolBlind_eq_pure_none_of_wordCheckNonzero_false 4 (by
      simp only [WordPPT.wordCheckNonzero, schnorrDecodableGroups_isElem]
      decide),
    wordProtocolBlindEvaluate_poprf_eq_none_of_zero_tweak 4 rfl 8 _ _ rfl (by decide),
    wordProtocolBlindEvaluateBatch_poprf_eq_none_of_zero_tweak 4 rfl 8 _ [] rfl (by decide),
    wordProtocolFinalize_eq_none_of_request_wordCheckNonzero_false (d23Cfg .oprf) _ _ _ _ _ _ _
      (by
        simp only [WordPPT.wordCheckNonzero, schnorrDecodableGroups_isElem]
        decide),
    by
      have h1 := wordProtocolFinalizeBatch_singleton schnorrDecodableGroups d23 (d23Cfg .oprf) d23H
        [false, true] [1] [] ⟨1, [true]⟩ [false, true] none
      rw [wordProtocolFinalize_eq_none_of_request_wordCheckNonzero_false (d23Cfg .oprf) _ _ _ _ _ _
        _ (by
          simp only [WordPPT.wordCheckNonzero, schnorrDecodableGroups_isElem]
          decide)] at h1
      exact h1,
    wordProtocolFinalize_eq_none_of_wordCheckNonzero_false (d23Cfg .oprf) _ _ _ _ _ _ (by
      simp only [WordPPT.wordCheckNonzero, schnorrDecodableGroups_isElem]
      decide),
    wordProtocolFinalize_eq_none_of_wordCheckNonzero_false (d23Cfg .voprf) _ _ _ _ _ _ (by
      simp only [WordPPT.wordCheckNonzero, schnorrDecodableGroups_isElem]
      decide),
    wordProtocolFinalize_eq_none_of_wordCheckNonzero_false (d23Cfg .poprf) _ _ _ _ _ _ (by
      simp only [WordPPT.wordCheckNonzero, schnorrDecodableGroups_isElem]
      decide),
    wordProtocolFinalize_voprf_eq_none_of_pk_wordCheckNonzero_false rfl _ _ _ _ _ _ (by
      simp only [WordPPT.wordCheckNonzero, schnorrDecodableGroups_isElem]
      decide),
    by
      simp only [wordProtocolFinalizeBatch, d23Cfg, GroupWireConfig.ofI2osp, List.length_nil,
        List.map_nil, List.all_nil, WordPPT.wordCheckNonzero, schnorrDecodableGroups_isElem]
      decide,
    wordProtocolFinalize_voprf_eq_none_of_bad_proof rfl _ _ _ _ _ _ _ (fun _ h => by cases h),
    wordProtocolFinalize_poprf_eq_none_of_tpk_wordCheckNonzero_false rfl _ _ _ rfl _ _ _ (by
      simp only [WordPPT.wordCheckNonzero, WordPPT.wordPoprfTweakedPK,
        schnorrDecodableGroups_isElem]
      decide),
    wordProtocolFinalize_poprf_eq_none_of_bad_proof rfl _ _ _ rfl _ _ _ (fun _ h => by
      cases h
      cases hv : wordDleqVerifyProof schnorrDecodableGroups d23 (d23Cfg .poprf) d23H
          (WordPPT.wordPoprfTweakedPK schnorrDecodableGroups.toPrimeOrderGroupFamily d23
            [false, true] 3) [[false, true]] [[false, true]] ⟨0, 0⟩ with
      | false => rfl
      | true =>
        exfalso
        cases hcomp : wordComputeCompositesWithWire schnorrDecodableGroups d23 (d23Cfg .poprf) d23H
            (WordPPT.wordPoprfTweakedPK schnorrDecodableGroups.toPrimeOrderGroupFamily d23
              [false, true] 3) [[false, true]] [[false, true]]
        · simp [wordDleqVerifyProof, hcomp] at hv
        · simp only [wordDleqVerifyProof, hcomp] at hv
          obtain ⟨_, _, _, _, _, _, _, hchal⟩ :=
            (wordDleqVerifyCompositeProof_eq_true_iff _ _ _ _ _ _ _).mp hv
          simp only [wordDleqChallenge, Option.map_eq_some_iff] at hchal
          obtain ⟨_, -, hchal⟩ := hchal
          exact absurd hchal (show 3 % schnorrDecodableGroups.order d23 ≠ 0 by decide))⟩

/-- Concrete `d23` `.poprf` invalid and identity `pkWord` rejection probes (single and batch):
non-canonical `[false, true, false]` (`ofBits = 2`), out-of-range `(25 : ℕ).bits` (`25 ≡ 2 mod 23`),
and identity `[true]` (`encode d23 0`) all yield nonzero `wordPoprfTweakedPK` under `h3 = 3`, yet
are rejected by `wordProtocolFinalize` and `wordProtocolFinalizeBatch`. -/
example (prfOpt : Option WordDleqProof) :
    let okSt : OPRF1BlindState := ⟨1, [false, true]⟩
    let badTrail : List Bool := [false, true, false]
    let badRange : List Bool := (25 : ℕ).bits
    let idPk : List Bool := [true]
    WordPPT.wordCheckNonzero schnorrDecodableGroups d23
        (WordPPT.wordPoprfTweakedPK schnorrDecodableGroups.toPrimeOrderGroupFamily d23
          badTrail 3) = true ∧
      WordPPT.wordCheckNonzero schnorrDecodableGroups d23
        (WordPPT.wordPoprfTweakedPK schnorrDecodableGroups.toPrimeOrderGroupFamily d23
          badRange 3) = true ∧
      WordPPT.wordCheckNonzero schnorrDecodableGroups d23
        (WordPPT.wordPoprfTweakedPK schnorrDecodableGroups.toPrimeOrderGroupFamily d23
          idPk 3) = true ∧
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .poprf) d23H badTrail [1] [1, 2]
        okSt [false, true] prfOpt = none ∧
      wordProtocolFinalizeBatch schnorrDecodableGroups d23 (d23Cfg .poprf) d23H badTrail [[1]]
        [1, 2] [okSt] [[false, true]] prfOpt = none ∧
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .poprf) d23H badRange [1] [1, 2]
        okSt [false, true] prfOpt = none ∧
      wordProtocolFinalizeBatch schnorrDecodableGroups d23 (d23Cfg .poprf) d23H badRange [[1]]
        [1, 2] [okSt] [[false, true]] prfOpt = none ∧
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .poprf) d23H idPk [1] [1, 2]
        okSt [false, true] prfOpt = none ∧
      wordProtocolFinalizeBatch schnorrDecodableGroups d23 (d23Cfg .poprf) d23H idPk [[1]] [1, 2]
        [okSt] [[false, true]] prfOpt = none := by
  have hchk (pk : List Bool)
      (hbad : WordPPT.wordCheckNonzero schnorrDecodableGroups d23 pk = false) :
      wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .poprf) d23H pk [1] [1, 2]
        ⟨1, [false, true]⟩ [false, true] prfOpt = none ∧
      wordProtocolFinalizeBatch schnorrDecodableGroups d23 (d23Cfg .poprf) d23H pk [[1]] [1, 2]
        [⟨1, [false, true]⟩] [[false, true]] prfOpt = none := by
    have h1 := wordProtocolFinalize_poprf_eq_none_of_pk_wordCheckNonzero_false
      (cfg := d23Cfg .poprf) rfl d23H [1] [1, 2] ⟨1, [false, true]⟩ [false, true] prfOpt hbad
    have h2 := wordProtocolFinalizeBatch_singleton schnorrDecodableGroups d23 (d23Cfg .poprf) d23H
      pk [1] [1, 2] ⟨1, [false, true]⟩ [false, true] prfOpt
    rw [h1] at h2
    exact ⟨h1, h2⟩
  have h1 := hchk [false, true, false] (by
    simp only [WordPPT.wordCheckNonzero, schnorrDecodableGroups_isElem]
    decide)
  have h2 := hchk (25 : ℕ).bits (by
    simp only [WordPPT.wordCheckNonzero, schnorrDecodableGroups_isElem]
    decide)
  have h3 := hchk [true] (by
    simp only [WordPPT.wordCheckNonzero, schnorrDecodableGroups_isElem]
    decide)
  refine ⟨?_, ?_, ?_, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩ <;>
    · simp only [WordPPT.wordCheckNonzero, WordPPT.wordPoprfTweakedPK,
        schnorrDecodableGroups_isElem]
      decide

/-- Concrete `d23` `Spec.evaluate` / `Spec.poprfEvaluate` bridges and `wordProtocolBlind`
request blindness (`2 / 2 ^ 4`). -/
example :
    let H1 : List Byte → schnorrDecodableGroups.Carrier d23 :=
      fun _ => schnorrDecodableGroups.generator d23
    wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .voprf) d23H 3 [1] [] =
        (evaluate H1 (fun _ u => u) (3 : ZMod 11) [1]).bind (fun evalElem => do
          let evalB ← (d23Cfg .voprf).serializeElem (schnorrDecodableGroups.encode d23 evalElem)
          let finIn ← Wire.finalizeInput [1] evalB
          pure (d23H.hash finIn)) ∧
      wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .poprf) d23H 3 [1] [1, 2] = (do
        let infoIn ← Wire.framedInfo [1, 2]
        let evalElem ← @poprfEvaluate 11 (schnorrDecodableGroups.Carrier d23) _ _ _
          (List Byte) (List Byte) (schnorrDecodableGroups.Carrier d23)
          ⟨schnorrDecodableGroups.prime_order d23⟩ H1 (fun _ _ u => u)
          (fun _ => (d23H.hashToScalar (d23Cfg .poprf).hashToScalarDST infoIn : ZMod 11))
          (3 : ZMod 11) [1] [1, 2]
        let evalB ← (d23Cfg .poprf).serializeElem (schnorrDecodableGroups.encode d23 evalElem)
        let finIn ← Wire.poprfFinalizeInput [1] [1, 2] evalB
        pure (d23H.hash finIn)) :=
  ⟨wordProtocolEvaluate_eq_specEvaluate schnorrDecodableGroups d23 (d23Cfg .voprf) (by decide)
    d23H 3 (by decide) (fun _ => schnorrDecodableGroups.generator d23) [1] []
    (d23H_group_eq_gen _ _),
   wordProtocolEvaluate_poprf_eq_specPoprfEvaluate schnorrDecodableGroups d23 (d23Cfg .poprf)
    rfl d23H 3 (by decide) (fun _ => schnorrDecodableGroups.generator d23) [1] [1, 2]
    (d23H_group_eq_gen _ _)⟩

/-- Concrete `d23` `Spec` zero-evaluation rejection across `finalize`, `voprfFinalize`, and
`poprfFinalize`: with nonzero `blinded = g`, nonzero `pk = 3 • g`, nonzero
`tweakedPublicKey = 6 • g`, and a proof `⟨3, 1⟩` that passes `verifyProof`, all three finalize
functions reject `evaluatedElement = 0` with `none` (and `finalize` accepts nonzero `g`). -/
example :
    let g := schnorrDecodableGroups.generator d23
    let pk := (3 : ZMod (schnorrDecodableGroups.order d23)) • g
    let r : (ZMod (schnorrDecodableGroups.order d23))ˣ := ⟨2, 6, by decide, by decide⟩
    let H3 : List Byte → ZMod (schnorrDecodableGroups.order d23) := fun _ => 3
    let tpk := tweakedPublicKey g H3 pk [1, 2]
    let hashesV := (d23Cfg .voprf).toDLEQHashes schnorrDecodableGroups d23 d23H
    let hashesP := (d23Cfg .poprf).toDLEQHashes schnorrDecodableGroups d23 d23H
    let stmtV := BatchedStatement.singleton pk g 0
    let stmtP := BatchedStatement.singleton tpk 0 g
    let prf : BatchedProof (schnorrDecodableGroups.order d23) := ⟨3, 1⟩
    g ≠ 0 ∧ pk ≠ 0 ∧ tpk ≠ 0 ∧
      verifyProof g hashesV.challenge stmtV (hashesV.weights stmtV) prf = true ∧
      verifyProof g hashesP.challenge stmtP (hashesP.weights stmtP) prf = true ∧
      finalize (fun _ u => u) ([1] : List Byte) r (0 : schnorrDecodableGroups.Carrier d23) =
        none ∧
      finalize (fun _ u => u) ([1] : List Byte) r g = some (r⁻¹ • g) ∧
      voprfFinalize g hashesV (fun _ u => u) pk ([1] : List Byte) r g ⟨0, prf⟩ = none ∧
      poprfFinalize g hashesP (fun _ _ u => u) H3 pk ([1] : List Byte) ([1, 2] : List Byte) r g
        ⟨0, prf⟩ = none ∧
      (∀ p : BatchedProof (schnorrDecodableGroups.order d23),
        voprfFinalize g hashesV (fun _ u => u) pk ([1] : List Byte) r g ⟨0, p⟩ = none) ∧
      (∀ p : BatchedProof (schnorrDecodableGroups.order d23),
        poprfFinalize g hashesP (fun _ _ u => u) H3 pk ([1] : List Byte) ([1, 2] : List Byte) r g
          ⟨0, p⟩ = none) := by
  intro g pk r H3 tpk hashesV hashesP stmtV stmtP prf
  have hgNe : g ≠ 0 := schnorrDecodableGroups.generator_ne_zero d23
  have hpkNe : pk ≠ 0 := fun h => by
    rw [← zero_smul (ZMod (schnorrDecodableGroups.order d23)) g] at h
    exact absurd (schnorrDecodableGroups.smul_generator_injective d23 h)
      (show (3 : ZMod 11) ≠ 0 by decide)
  have htpkNe : tpk ≠ 0 := fun h => by
    have hEq : ((3 : ZMod (schnorrDecodableGroups.order d23)) + 3) • g =
        (0 : ZMod (schnorrDecodableGroups.order d23)) • g := by
      simpa only [tpk, pk, tweakedPublicKey, H3, ← add_smul, zero_smul] using h
    exact absurd (schnorrDecodableGroups.smul_generator_injective d23 hEq)
      (show (3 : ZMod 11) + 3 ≠ 0 by decide)
  have hchal (mode : Mode) (pk' M Z t2 t3 : schnorrDecodableGroups.Carrier d23) :
      (d23Cfg mode).challengeHash schnorrDecodableGroups d23 d23H pk' M Z t2 t3 = 3 := by
    obtain ⟨b1, h1, hl1⟩ := d23_hSer mode pk'
    obtain ⟨b2, h2, hl2⟩ := d23_hSer mode M
    obtain ⟨b3, h3, hl3⟩ := d23_hSer mode Z
    obtain ⟨b4, h4, hl4⟩ := d23_hSer mode t2
    obtain ⟨b5, h5, hl5⟩ := d23_hSer mode t3
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
      (Wire.challengeInput_isSome_iff.mpr ⟨hl1, hl2, hl3, hl4, hl5⟩)
    simp only [GroupWireConfig.challengeHash, wordDleqChallenge, wireChallengeTranscript,
      h1, h2, h3, h4, h5, hc, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    change ((3 % schnorrDecodableGroups.order d23 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) =
      (3 : ZMod (schnorrDecodableGroups.order d23))
    rw [Nat.mod_eq_of_lt (by decide)]
    simp only [Nat.cast_ofNat]
  refine ⟨hgNe, hpkNe, htpkNe,
    by
      rw [verifyProof_eq_true_iff]
      dsimp only [hashesV, GroupWireConfig.toDLEQHashes, prf]
      exact (hchal .voprf _ _ _ _ _).symm,
    by
      rw [verifyProof_eq_true_iff]
      dsimp only [hashesP, GroupWireConfig.toDLEQHashes, prf]
      exact (hchal .poprf _ _ _ _ _).symm,
    by simp only [finalize, ↓reduceIte],
    by simp only [finalize, ite_eq_right hgNe],
    by simp only [voprfFinalize, or_true, ↓reduceIte],
    by simp only [poprfFinalize, or_true, ↓reduceIte],
    fun p => voprfFinalize_of_evaluated_zero g hashesV (fun _ u => u) pk ([1] : List Byte) r g
      (resp := ⟨0, p⟩) rfl,
    fun p => poprfFinalize_of_evaluated_zero g hashesP (fun _ _ u => u) H3 pk ([1] : List Byte)
      ([1, 2] : List Byte) r g (resp := ⟨0, p⟩) rfl⟩

/-- Concrete `d23` server key-pair regression probes: valid nonzero key pair `(3, 3•g)` succeeds
in `wordCheckKeyPair` and `wordProtocolEvaluate`; zero and order-multiple keys (`sk = 0, 11`) are
rejected across `.oprf`, `.voprf`, and `.poprf` (including empty batches and `wordProtocolEvaluate`,
matching `wordProtocolFinalize`); and mismatched nonzero or identity `pkWord` are rejected in
`.voprf` and `.poprf` (single and empty-batch evaluation). -/
example :
    let g := schnorrDecodableGroups.generator d23
    let pk3 := schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • g)
    let pkBad := schnorrDecodableGroups.encode d23 ((2 : ZMod 11) • g)
    let idW := schnorrDecodableGroups.encode d23 0
    let genW := schnorrDecodableGroups.encode d23 g
    WordPPT.wordCheckKeyPair schnorrDecodableGroups.toPrimeOrderGroupFamily d23 3 pk3 = true ∧
      (wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .oprf) d23H 3 [1] []).isSome ∧
      (wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .voprf) d23H 3 [1] []).isSome ∧
      (wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .poprf) d23H 3 [1] [1, 2]).isSome ∧
      wordProtocolBlindEvaluate schnorrDecodableGroups 4 d23 (d23Cfg .oprf) d23H 0 idW genW [] =
        pure none ∧
      wordProtocolBlindEvaluate schnorrDecodableGroups 4 d23 (d23Cfg .voprf) d23H 0 idW genW [] =
        pure none ∧
      wordProtocolBlindEvaluate schnorrDecodableGroups 4 d23 (d23Cfg .poprf) d23H 11 idW genW
        [1, 2] = pure none ∧
      wordProtocolBlindEvaluateBatch schnorrDecodableGroups 4 d23 (d23Cfg .oprf) d23H 0 idW [] [] =
        pure none ∧
      wordProtocolBlindEvaluateBatch schnorrDecodableGroups 4 d23 (d23Cfg .voprf) d23H 0 idW [] [] =
        pure none ∧
      wordProtocolBlindEvaluateBatch schnorrDecodableGroups 4 d23 (d23Cfg .poprf) d23H 11 idW []
        [1, 2] = pure none ∧
      wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .oprf) d23H 0 [1] [] = none ∧
      wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .voprf) d23H 11 [1] [] = none ∧
      wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg .poprf) d23H 0 [1] [1, 2] = none ∧
      wordProtocolBlindEvaluate schnorrDecodableGroups 4 d23 (d23Cfg .voprf) d23H 3 pkBad genW [] =
        pure none ∧
      wordProtocolBlindEvaluateBatch schnorrDecodableGroups 4 d23 (d23Cfg .voprf) d23H 3 pkBad []
        [] = pure none ∧
      wordProtocolBlindEvaluate schnorrDecodableGroups 4 d23 (d23Cfg .poprf) d23H 3 pkBad genW
        [1, 2] = pure none ∧
      wordProtocolBlindEvaluateBatch schnorrDecodableGroups 4 d23 (d23Cfg .poprf) d23H 3 idW []
        [1, 2] = pure none := by
  intro g pk3 pkBad idW genW
  let F := schnorrDecodableGroups.toPrimeOrderGroupFamily
  have hgNe : g ≠ 0 := schnorrDecodableGroups.generator_ne_zero d23
  have hbadPk : WordPPT.wordCheckKeyPair F d23 3 pkBad = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨-, heq⟩ := (WordPPT.wordCheckKeyPair_eq_true_iff F d23 3 pkBad).mp h
      have hEq := schnorrDecodableGroups.encode_injective d23 heq
      exact absurd (schnorrDecodableGroups.smul_generator_injective d23 hEq)
        (show (2 : ZMod 11) ≠ 3 by decide)
  have hbadId : WordPPT.wordCheckKeyPair F d23 3 idW = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨-, heq⟩ := (WordPPT.wordCheckKeyPair_eq_true_iff F d23 3 idW).mp h
      have hEq := schnorrDecodableGroups.encode_injective d23 heq
      rw [← zero_smul (ZMod 11) g] at hEq
      exact absurd (schnorrDecodableGroups.smul_generator_injective d23 hEq)
        (show (0 : ZMod 11) ≠ 3 by decide)
  have hposNePoprf (m : Mode) (hm : m ≠ .poprf) :
      (wordProtocolEvaluate schnorrDecodableGroups d23 (d23Cfg m) d23H 3 [1] []).isSome := by
    obtain ⟨unbB, hSerOut, hLen⟩ := d23_hSer m ((3 : ZMod 11) • g)
    obtain ⟨_, hFin⟩ := Option.isSome_iff_exists.mp
      ((@Wire.finalizeInput_isSome_iff [1] unbB).mpr ⟨by decide, hLen⟩)
    rw [wordProtocolEvaluate_eq_specEvaluate schnorrDecodableGroups d23 (d23Cfg m) hm d23H 3
      (by decide) (fun _ => g) [1] [] (d23H_group_eq_gen _ _)]
    simp only [evaluate, ite_eq_right hgNe, Option.bind_eq_bind, Option.bind_some, Nat.cast_ofNat]
    change (((d23Cfg m).serializeElem (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • g))).bind
      fun evalB => (Wire.finalizeInput [1] evalB).bind fun finIn => some (d23H.hash finIn)).isSome =
      true
    simp [hSerOut, hFin]
  refine ⟨(WordPPT.wordCheckKeyPair_eq_true_iff ..).mpr ⟨by decide, rfl⟩,
    hposNePoprf .oprf (by decide),
    hposNePoprf .voprf (by decide),
    by
      obtain ⟨unbB, hSerOut, hLen⟩ := d23_hSer .poprf (((3 + 3 : ZMod 11)⁻¹) • g)
      obtain ⟨_, hFin⟩ := Option.isSome_iff_exists.mp
        ((@Wire.poprfFinalizeInput_isSome_iff [1] [1, 2] unbB).mpr ⟨by decide, by decide, hLen⟩)
      have hInfo : Wire.framedInfo [1, 2] = some (asciiBytes "Info" ++ [0, 2, 1, 2]) := rfl
      rw [wordProtocolEvaluate_poprf_eq_specPoprfEvaluate schnorrDecodableGroups d23 (d23Cfg .poprf)
        rfl d23H 3 (by decide) (fun _ => g) [1] [1, 2] (d23H_group_eq_gen _ _)]
      have htkNe : (3 : ZMod 11) + 3 ≠ 0 := by decide
      simp only [hInfo, Option.bind_eq_bind, Option.bind_some, poprfEvaluate, tweakedKey,
        Nat.cast_ofNat]
      change (((if g = 0 ∨ (3 : ZMod 11) + 3 = 0 then none
          else some (((3 + 3 : ZMod 11)⁻¹) • g)).bind fun evalElem => _)).isSome = true
      simp [hgNe, htkNe, hSerOut, hFin],
    wordProtocolBlindEvaluate_eq_pure_none_of_zero_key 4 _ _ (by decide) _ _ _,
    wordProtocolBlindEvaluate_eq_pure_none_of_zero_key 4 _ _ (by decide) _ _ _,
    wordProtocolBlindEvaluate_eq_pure_none_of_zero_key 4 _ _ (by decide) _ _ _,
    wordProtocolBlindEvaluateBatch_eq_pure_none_of_zero_key 4 _ _ (by decide) _ _ _,
    wordProtocolBlindEvaluateBatch_eq_pure_none_of_zero_key 4 _ _ (by decide) _ _ _,
    wordProtocolBlindEvaluateBatch_eq_pure_none_of_zero_key 4 _ _ (by decide) _ _ _,
    wordProtocolEvaluate_eq_none_of_zero_key _ _ (by decide) _ _,
    wordProtocolEvaluate_eq_none_of_zero_key _ _ (by decide) _ _,
    wordProtocolEvaluate_eq_none_of_zero_key _ _ (by decide) _ _,
    wordProtocolBlindEvaluate_eq_pure_none_of_bad_keyPair 4 (by decide) _ _ _ _ _ hbadPk,
    wordProtocolBlindEvaluateBatch_eq_pure_none_of_bad_keyPair 4 (by decide) _ _ _ _ _ hbadPk,
    wordProtocolBlindEvaluate_eq_pure_none_of_bad_keyPair 4 (by decide) _ _ _ _ _ hbadPk,
    wordProtocolBlindEvaluateBatch_eq_pure_none_of_bad_keyPair 4 (by decide) _ _ _ _ _ hbadId⟩

/-- Concrete standardized RFC 9497 curve (`ristretto255-SHA512`) regression witness:
positive evaluation at `sk = 1` with matching `pk1 = 1 • g`, and rejection of zero/order-multiple
keys (`sk = 0, ell25519`) and mismatched nonzero public key (`pkBad = 2 • g ≠ 1 • g`) across
`wordBlindEvaluate`, `wordCheckKeyPair`, `wordProtocolBlindEvaluate`,
`wordProtocolBlindEvaluateBatch`, and `wordProtocolEvaluate`. -/
example (cfg : GroupWireConfig ristretto255DecodableGroupFamily ()) (hmode : cfg.mode = .voprf)
    (H : HashOracles) :
    let gWord := Ristretto255.encodeBits Ristretto255.generator
    let zeroWord := Ristretto255.encodeBits 0
    let pk1 := Ristretto255.smulBits ((), 1, gWord)
    let pkBad := Ristretto255.smulBits ((), 2, gWord)
    WordPPT.wordCheckKeyPair ristretto255DecodableGroupFamily.toPrimeOrderGroupFamily () 1 pk1 =
        true ∧
      WordPPT.wordBlindEvaluate ristretto255DecodableGroupFamily () 1 gWord = some gWord ∧
      WordPPT.wordBlindEvaluate ristretto255DecodableGroupFamily () 0 gWord = none ∧
      WordPPT.wordBlindEvaluate ristretto255DecodableGroupFamily () Ed25519.ell25519 gWord = none ∧
      WordPPT.wordCheckKeyPair ristretto255DecodableGroupFamily.toPrimeOrderGroupFamily () 0
        zeroWord = false ∧
      WordPPT.wordCheckKeyPair ristretto255DecodableGroupFamily.toPrimeOrderGroupFamily () 1 pkBad =
        false ∧
      wordProtocolBlindEvaluate ristretto255DecodableGroupFamily 1 () cfg H 0 zeroWord gWord [] =
        pure none ∧
      wordProtocolBlindEvaluate ristretto255DecodableGroupFamily 1 () cfg H 1 pkBad gWord [] =
        pure none ∧
      wordProtocolBlindEvaluateBatch ristretto255DecodableGroupFamily 1 () cfg H 0 zeroWord [] [] =
        pure none ∧
      wordProtocolBlindEvaluateBatch ristretto255DecodableGroupFamily 1 () cfg H 1 pkBad [] [] =
        pure none ∧
      wordProtocolEvaluate ristretto255DecodableGroupFamily () cfg H 0 [] [] = none ∧
      wordProtocolEvaluate ristretto255DecodableGroupFamily () cfg H Ed25519.ell25519 [] [] =
        none := by
  intro gWord zeroWord pk1 pkBad
  have h1ne : (1 : ZMod Ed25519.ell25519) ≠ 0 := by
    intro h
    have hdvd : Ed25519.ell25519 ∣ 1 := (ZMod.natCast_eq_zero_iff 1 Ed25519.ell25519).mp h
    exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by decide)
  have h2ne1 : (2 : ZMod Ed25519.ell25519) ≠ 1 := fun h => h1ne (by linear_combination h)
  have hpk1 :
      pk1 = Ristretto255.encodeBits ((1 : ZMod Ed25519.ell25519) • Ristretto255.generator) :=
    ristretto255DecodableGroupFamily.smul_encode () 1 Ristretto255.generator
  have hpkBad :
      pkBad = Ristretto255.encodeBits ((2 : ZMod Ed25519.ell25519) • Ristretto255.generator) :=
    ristretto255DecodableGroupFamily.smul_encode () 2 Ristretto255.generator
  have hbadKp :
      WordPPT.wordCheckKeyPair ristretto255DecodableGroupFamily.toPrimeOrderGroupFamily () 1
        pkBad = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨-, heq⟩ := (WordPPT.wordCheckKeyPair_eq_true_iff ..).mp h
      have hEq := ristretto255DecodableGroupFamily.encode_injective () (hpkBad.symm.trans heq)
      exact h2ne1 (ristretto255DecodableGroupFamily.smul_generator_injective () hEq)
  have hposEval :
      WordPPT.wordBlindEvaluate ristretto255DecodableGroupFamily () 1 gWord = some gWord := by
    have h1mod : 1 % ristretto255DecodableGroupFamily.order () ≠ 0 := by
      change 1 % Ed25519.ell25519 ≠ 0
      decide
    have hnz : WordPPT.wordCheckNonzero ristretto255DecodableGroupFamily () gWord = true :=
      (WordPPT.wordCheckNonzero_eq_true_iff ristretto255DecodableGroupFamily () gWord).mpr
        ⟨Ristretto255.generator, ristretto255DecodableGroupFamily.generator_ne_zero (), rfl⟩
    have hsmul : ristretto255DecodableGroupFamily.smul ((), 1, gWord) = gWord :=
      (ristretto255DecodableGroupFamily.smul_encode () 1 Ristretto255.generator).trans
        (congrArg Ristretto255.encodeBits (one_smul (ZMod Ed25519.ell25519) _))
    simp only [WordPPT.wordBlindEvaluate, h1mod, ne_eq, not_false_eq_true, decide_true, hnz,
      Bool.and_self, ↓reduceIte, hsmul]
  have hneOprf : cfg.mode ≠ .oprf := by simp [hmode]
  have hmodQ : Ed25519.ell25519 % ristretto255DecodableGroupFamily.order () = 0 :=
    Nat.mod_self Ed25519.ell25519
  refine ⟨(WordPPT.wordCheckKeyPair_eq_true_iff ..).mpr ⟨h1ne, hpk1⟩,
    hposEval,
    (WordPPT.wordBlindEvaluate_eq_none_iff ..).mpr (Or.inl (Nat.zero_mod _)),
    (WordPPT.wordBlindEvaluate_eq_none_iff ..).mpr (Or.inl hmodQ),
    by simp [WordPPT.wordCheckKeyPair],
    hbadKp,
    wordProtocolBlindEvaluate_eq_pure_none_of_zero_key 1 _ _ (Nat.zero_mod _) _ _ _,
    wordProtocolBlindEvaluate_eq_pure_none_of_bad_keyPair 1 hneOprf _ _ _ _ _ hbadKp,
    wordProtocolBlindEvaluateBatch_eq_pure_none_of_zero_key 1 _ _ (Nat.zero_mod _) _ _ _,
    wordProtocolBlindEvaluateBatch_eq_pure_none_of_bad_keyPair 1 hneOprf _ _ _ _ _ hbadKp,
    wordProtocolEvaluate_eq_none_of_zero_key _ _ (Nat.zero_mod _) _ _,
    wordProtocolEvaluate_eq_none_of_zero_key _ _ hmodQ _ _⟩

example :
    CloseTo
      (PMF.map (Option.map OPRF1BlindState.requestWord)
        (wordProtocolBlind schnorrDecodableGroups 4 d23 (d23Cfg .oprf) d23HTwo [1]).eval)
      (PMF.map (Option.map OPRF1BlindState.requestWord)
        (wordProtocolBlind schnorrDecodableGroups 4 d23 (d23Cfg .oprf) d23HTwo [2]).eval)
      (2 / 2 ^ 4 : ℝ≥0) :=
  wordProtocolBlind_receiver_blindness schnorrDecodableGroups 4 d23 (d23Cfg .oprf) d23HTwo
    (h₀ := schnorrDecodableGroups.generator d23)
    (h₁ := (2 : ZMod 11) • schnorrDecodableGroups.generator d23)
    (schnorrDecodableGroups.generator_ne_zero d23)
    (fun h => by
      rw [← zero_smul (ZMod 11) (schnorrDecodableGroups.generator d23)] at h
      exact absurd (schnorrDecodableGroups.smul_generator_injective d23 h)
        (show (2 : ZMod 11) ≠ 0 by decide))
    rfl rfl

/-- Concrete `d23` `1 / 11` uniform-weight collision bounds
(`toOuterMeasure_composite_collision_le` and
`toOuterMeasure_wordComputeComposites_collision_le`) and `wireChallengeTranscript` injectivity. -/
example :
    let g := schnorrDecodableGroups.generator d23
    let cs : Fin 2 → schnorrDecodableGroups.Carrier d23 := ![g, g]
    let ds : Fin 2 → schnorrDecodableGroups.Carrier d23 := ![(2 : ZMod 11) • g, (3 : ZMod 11) • g]
    (PMF.uniformOfFintype (Fin 2 → ZMod 11)).toOuterMeasure
        {c : Fin 2 → ZMod 11 | ∑ i, c i • ds i = (2 : ZMod 11) • ∑ i, c i • cs i} ≤
        (11 : ℝ≥0∞)⁻¹ ∧
      (PMF.uniformOfFintype (Fin 2 → ZMod 11)).toOuterMeasure
        {c : Fin 2 → ZMod 11 |
          ∃ comp, WordPPT.wordComputeComposites schnorrDecodableGroups d23
              (List.ofFn fun i => (c i).val)
              (List.ofFn fun i => schnorrDecodableGroups.encode d23 (cs i))
              (List.ofFn fun i => schnorrDecodableGroups.encode d23 (ds i)) = some comp ∧
            comp.compositeEval = schnorrDecodableGroups.encode d23
              ((2 : ZMod 11) • ∑ i, c i • cs i)} ≤
        (11 : ℝ≥0∞)⁻¹ :=
  ⟨toOuterMeasure_composite_collision_le schnorrDecodableGroups.toPrimeOrderGroupFamily d23 2 _ _
    ⟨1, fun h => by
      simp only [Matrix.cons_val_one] at h
      exact absurd (schnorrDecodableGroups.smul_generator_injective d23 h)
        (show (3 : ZMod 11) ≠ 2 by decide)⟩,
   toOuterMeasure_wordComputeComposites_collision_le schnorrDecodableGroups d23 2 _ _
    ⟨1, fun h => by
      simp only [Matrix.cons_val_one] at h
      exact absurd (schnorrDecodableGroups.smul_generator_injective d23 h)
        (show (3 : ZMod 11) ≠ 2 by decide)⟩⟩

example {pk₂ : schnorrDecodableGroups.Carrier d23}
    {comp₂ : WordPPT.WordCompositePair} {comm₂ : WordPPT.WordDleqCommitment}
    (hm₂ : schnorrDecodableGroups.isElem (d23, comp₂.compositeBase) = true)
    (hz₂ : schnorrDecodableGroups.isElem (d23, comp₂.compositeEval) = true)
    (ht2₂ : schnorrDecodableGroups.isElem (d23, comm₂.t2) = true)
    (ht3₂ : schnorrDecodableGroups.isElem (d23, comm₂.t3) = true)
    {chIn : List Byte}
    (h₁ : wireChallengeTranscript (d23Cfg .voprf) [false, true]
      ⟨[false, true], [false, false, true]⟩ ⟨[false, true], [false, false, true]⟩ = some chIn)
    (h₂ : wireChallengeTranscript (d23Cfg .voprf) (schnorrDecodableGroups.encode d23 pk₂)
      comp₂ comm₂ = some chIn) :
    schnorrDecodableGroups.generator d23 = pk₂ ∧
      (⟨[false, true], [false, false, true]⟩ : WordPPT.WordCompositePair) = comp₂ ∧
      (⟨[false, true], [false, false, true]⟩ : WordPPT.WordDleqCommitment) = comm₂ := by
  have h := wordDleq_wire_challengeInput_injective
    (schnorrDecodableGroups.isElem_encode d23 (schnorrDecodableGroups.generator d23))
    (schnorrDecodableGroups.isElem_encode d23 pk₂)
    (by
      rw [schnorrDecodableGroups_isElem]
      decide) hm₂
    (by
      rw [schnorrDecodableGroups_isElem]
      decide) hz₂
    (by
      rw [schnorrDecodableGroups_isElem]
      decide) ht2₂
    (by
      rw [schnorrDecodableGroups_isElem]
      decide) ht3₂ h₁ h₂
  exact ⟨schnorrDecodableGroups.encode_injective d23 h.1, h.2⟩

/-- Concrete `d23` lazy-ROM completeness (`wordDleqRomVerify_complete`), ROM invalid-scalar
rejection (`wordDleqRomVerify`), and `SigmaProtocol.chaumPedersen` acceptance equivalence. -/
example :
    let g := schnorrDecodableGroups.generator d23
    (do
      let some comp := WordPPT.wordComputeComposites schnorrDecodableGroups d23 [1, 2]
          (List.ofFn fun i : Fin 2 => schnorrDecodableGroups.encode d23
            ((![g, (2 : ZMod 11) • g] : Fin 2 → _) i))
          (List.ofFn fun i : Fin 2 => schnorrDecodableGroups.encode d23
            ((![(3 : ZMod 11) • g, (6 : ZMod 11) • g] : Fin 2 → _) i))
        | return false
      let some st ← (WordPPT.wordDleqCommit schnorrDecodableGroups 4 d23 comp.compositeBase).eval
        | return false
      let (prfOpt, cache') ←
        (Cslib.OracleComp.interpret (Cslib.Crypto.Protocols.ROMSignature.oracle (ZMod 11))
          (wordDleqRomProve schnorrDecodableGroups d23 (d23Cfg .voprf) 3
            (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • g)) comp st)).run []
      let some prf := prfOpt | return false
      let (acc, _) ←
        (Cslib.OracleComp.interpret (Cslib.Crypto.Protocols.ROMSignature.oracle (ZMod 11))
          (wordDleqRomVerify schnorrDecodableGroups d23 (d23Cfg .voprf)
            (schnorrDecodableGroups.encode d23 ((3 : ZMod 11) • g)) comp prf)).run cache'
      return acc) = PMF.pure true :=
  wordDleqRomVerify_complete schnorrDecodableGroups (d23Cfg .voprf) 3 ![1, 2]
    ![schnorrDecodableGroups.generator d23,
      (2 : ZMod 11) • schnorrDecodableGroups.generator d23]
    ![(3 : ZMod 11) • schnorrDecodableGroups.generator d23,
      (6 : ZMod 11) • schnorrDecodableGroups.generator d23]
    (fun i => by
      fin_cases i
      · rfl
      · change (6 : ZMod 11) • schnorrDecodableGroups.generator d23 =
          (3 : ZMod 11) • (2 : ZMod 11) • schnorrDecodableGroups.generator d23
        rw [smul_smul]
        norm_num) (d23_hSer .voprf) []

example (st : WordPPT.WordDleqCommitState) :
    (wordDleqRomProve schnorrDecodableGroups d23 (d23Cfg .voprf) 3 [false]
        ⟨[false, true], [false, true]⟩ st :
        Cslib.OracleComp (WireChallengeSpec schnorrGroups d23) (Option WordDleqProof)) =
      pure none ∧
      (wordDleqRomVerify schnorrDecodableGroups d23 (d23Cfg .voprf) [false, true]
        ⟨[false, true], [false, true]⟩ ⟨11, 0⟩ :
        Cslib.OracleComp (WireChallengeSpec schnorrGroups d23) Bool) =
      pure false := by
  have hnone : (d23Cfg .voprf).serializeElem [false] = none := by decide
  have hlt : ¬ (11 < schnorrDecodableGroups.order d23) := by decide
  simp [wordDleqRomProve, wordDleqRomVerify, wireChallengeTranscript, hnone, hlt]

/-- Negative cross-mode and cross-suite lazy-ROM domain-separation witness: `.voprf` vs `.poprf`
and `.p256Sha256` vs `.p384Sha384` query pairwise distinct `(cfg.hashToScalarDST, chalIn)` oracle
keys, so a proof produced under `cfgV` verifies under `cfgV` (`PMF.pure true`) and is rejected
under `cfgP` and `cfg384` (`PMF.pure false`) on a domain-separating cache. -/
example :
    let cfgV := d23Cfg .voprf
    let cfgP := d23Cfg .poprf
    let cfg384 := GroupWireConfig.ofI2osp schnorrDecodableGroups d23 .voprf .p384Sha384 2
    let g := schnorrDecodableGroups.generator d23
    let pkW := schnorrDecodableGroups.encode d23 g
    let idW := schnorrDecodableGroups.encode d23 0
    let comp : WordPPT.WordCompositePair := ⟨pkW, pkW⟩
    let st : WordPPT.WordDleqCommitState := ⟨0, ⟨idW, idW⟩⟩
    let chalIn := (wireChallengeTranscript cfgV pkW comp st.commitment).getD []
    let cache : List ((List Byte × List Byte) × ZMod (schnorrDecodableGroups.order d23)) :=
      [((cfgV.hashToScalarDST, chalIn), 0),
       ((cfgP.hashToScalarDST, chalIn), 1),
       ((cfg384.hashToScalarDST, chalIn), 2)]
    let rom := Cslib.Crypto.Protocols.ROMSignature.oracle (ZMod (schnorrDecodableGroups.order d23))
    cfgV.hashToScalarDST ≠ cfgP.hashToScalarDST ∧
      cfgV.hashToScalarDST ≠ cfg384.hashToScalarDST ∧
      cfgP.hashToScalarDST ≠ cfg384.hashToScalarDST ∧
      (do
        let (prfOpt, cache') ←
          (Cslib.OracleComp.interpret rom
            (wordDleqRomProve schnorrDecodableGroups d23 cfgV 1 pkW comp st)).run cache
        let some prf := prfOpt | return (false, true, true)
        let (accV, cache₁) ←
          (Cslib.OracleComp.interpret rom
            (wordDleqRomVerify schnorrDecodableGroups d23 cfgV pkW comp prf)).run cache'
        let (accP, cache₂) ←
          (Cslib.OracleComp.interpret rom
            (wordDleqRomVerify schnorrDecodableGroups d23 cfgP pkW comp prf)).run cache₁
        let (acc384, _) ←
          (Cslib.OracleComp.interpret rom
            (wordDleqRomVerify schnorrDecodableGroups d23 cfg384 pkW comp prf)).run cache₂
        return (accV, accP, acc384)) = PMF.pure (true, false, false) := by
  intro cfgV cfgP cfg384 g pkW idW comp st chalIn cache rom
  have hdstVP : cfgV.hashToScalarDST ≠ cfgP.hashToScalarDST := by decide
  have hdstV384 : cfgV.hashToScalarDST ≠ cfg384.hashToScalarDST := by decide
  have hdstP384 : cfgP.hashToScalarDST ≠ cfg384.hashToScalarDST := by decide
  refine ⟨hdstVP, hdstV384, hdstP384, ?_⟩
  have htrV : wireChallengeTranscript cfgV pkW comp st.commitment = some chalIn := by
    obtain ⟨bg, hbg, hbgL⟩ := d23_hSer .voprf g
    obtain ⟨b0, hb0, hb0L⟩ := d23_hSer .voprf 0
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
      (Wire.challengeInput_isSome_iff.mpr ⟨hbgL, hbgL, hbgL, hb0L, hb0L⟩)
    have hb : wireChallengeTranscript cfgV pkW comp st.commitment = some c := by
      dsimp only [wireChallengeTranscript, cfgV, pkW, idW, comp, st, g] at hbg hb0 ⊢
      simp only [hbg, hb0, hc, Option.bind_eq_bind, Option.bind_some]
    simp only [chalIn, hb, Option.getD_some]
  have hresp : WordPPT.wordDleqRespond schnorrDecodableGroups.toPrimeOrderGroupFamily d23
      1 st.nonce 0 = 0 := by decide
  have hrec : WordPPT.wordDleqReconstruct schnorrDecodableGroups d23 pkW comp 0 0 =
      some st.commitment := by
    have h0 := WordPPT.wordDleqReconstruct_encode schnorrDecodableGroups d23 g g g 0 0
    simpa only [Nat.cast_zero, zero_smul, add_zero, pkW, idW, comp, st] using h0
  let _ : BEq (List Byte × List Byte) := instBEqOfDecidableEq
  have hlV : cache.lookup (cfgV.hashToScalarDST, chalIn) =
      some (0 : ZMod (schnorrDecodableGroups.order d23)) := by
    simp only [cache, List.lookup, beq_self_eq_true]
  have hlP : cache.lookup (cfgP.hashToScalarDST, chalIn) =
      some (1 : ZMod (schnorrDecodableGroups.order d23)) := by
    have hne : ((cfgP.hashToScalarDST, chalIn) == (cfgV.hashToScalarDST, chalIn)) = false :=
      decide_eq_false fun h => hdstVP (Prod.mk.inj h).1.symm
    simp only [cache, List.lookup, hne, beq_self_eq_true]
  have hl384 : cache.lookup (cfg384.hashToScalarDST, chalIn) =
      some (2 : ZMod (schnorrDecodableGroups.order d23)) := by
    have hne1 : ((cfg384.hashToScalarDST, chalIn) == (cfgV.hashToScalarDST, chalIn)) = false :=
      decide_eq_false fun h => hdstV384 (Prod.mk.inj h).1.symm
    have hne2 : ((cfg384.hashToScalarDST, chalIn) == (cfgP.hashToScalarDST, chalIn)) = false :=
      decide_eq_false fun h => hdstP384 (Prod.mk.inj h).1.symm
    simp only [cache, List.lookup, hne1, hne2, beq_self_eq_true]
  have htrP : wireChallengeTranscript cfgP pkW comp st.commitment = some chalIn := htrV
  have htr384 : wireChallengeTranscript cfg384 pkW comp st.commitment = some chalIn := htrV
  have hlt0 : 0 < schnorrDecodableGroups.order d23 := by decide
  have h0val : ((0 : ZMod (schnorrDecodableGroups.order d23))).val = 0 := by decide
  have h1val : ((1 : ZMod (schnorrDecodableGroups.order d23))).val = 1 := by decide
  have h2val : ((2 : ZMod (schnorrDecodableGroups.order d23))).val = 2 := by decide
  dsimp only [rom]
  simp only [wordDleqRomProve, htrV, Cslib.OracleComp.interpret_bind,
    Cslib.OracleComp.interpret_query, Cslib.OracleComp.interpret_pure, StateT.run_bind,
    StateT.run_pure, Cslib.Crypto.Protocols.ROMSignature.run_oracle_of_lookup_eq_some hlV,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, h0val, hresp,
    wordDleqRomVerify, hlt0, decide_true, Bool.and_self, ↓reduceIte, hrec, htrP, htr384,
    Cslib.Crypto.Protocols.ROMSignature.run_oracle_of_lookup_eq_some hlP,
    Cslib.Crypto.Protocols.ROMSignature.run_oracle_of_lookup_eq_some hl384, h1val, h2val]
  rfl

example :
    let g := schnorrDecodableGroups.generator d23
    let pk := (3 : ZMod 11) • g
    let z := (3 : ZMod 11) • g
    let t := (5 : ZMod 11) • g + (4 : ZMod 11) • pk
    ((chaumPedersen (Equiv.neg (ZMod 11)).toEmbedding g).Accepts
        (g, pk, z) (t, t) (4 : ZMod 11) (5 : ZMod 11) ↔
      WordPPT.wordDleqVerify schnorrDecodableGroups d23 (schnorrDecodableGroups.encode d23 pk)
        ⟨schnorrDecodableGroups.encode d23 g, schnorrDecodableGroups.encode d23 z⟩
        ⟨schnorrDecodableGroups.encode d23 t, schnorrDecodableGroups.encode d23 t⟩ 4 5 = true) ∧
      WordPPT.wordDleqVerify schnorrDecodableGroups d23 (schnorrDecodableGroups.encode d23 pk)
        ⟨schnorrDecodableGroups.encode d23 g, schnorrDecodableGroups.encode d23 z⟩
        ⟨schnorrDecodableGroups.encode d23 t, schnorrDecodableGroups.encode d23 t⟩ 4 5 = true := by
  refine ⟨wordDleq_chaumPedersen_accepts_iff schnorrDecodableGroups d23 _ _ _ _ _ 4 5, ?_⟩
  refine (wordDleq_chaumPedersen_accepts_iff schnorrDecodableGroups d23 _ _ _ _ _ 4 5).mp ?_
  simp only [Nat.cast_ofNat, chaumPedersen_accepts_iff, Function.Embedding.coeFn_mk,
    Equiv.neg_apply, neg_smul, and_self]
  exact (add_neg_cancel_right _ _).symm

/-- Concrete `schnorrGroups` / `d23` (`PrimeOrderGroupFamily`, order `11`) instantiation of
non-adaptive uniform-weight batch Chaum–Pedersen Fiat–Shamir ROM wrong-output soundness. -/
example :
    let g := schnorrGroups.generator d23
    let A : (Fin 2 → ZMod 11) → NIZKProver (schnorrGroups.Carrier d23 ×
        schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23)
        (schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23) (ZMod 11) (ZMod 11) :=
      fun c => ⟨Unit, PMF.pure (), fun _ _ => pure ((g, g), c 0)⟩
    let cs : Fin 2 → schnorrGroups.Carrier d23 := ![g, g]
    let ds : Fin 2 → schnorrGroups.Carrier d23 := ![(3 : ZMod 11) • g, (2 : ZMod 11) • g]
    (Cslib.Crypto.Game.succProbability
        ((PMF.uniformOfFintype (Fin 2 → ZMod 11)).bind fun coeffs =>
          (chaumPedersen (Equiv.neg (ZMod 11)).toEmbedding g).fiatShamirNIZKPokGame
            (A coeffs) (∑ i, coeffs i • cs i, (3 : ZMod 11) • g, ∑ i, coeffs i • ds i)) : ℝ) ≤
      ((0 : ℕ) + 2) / (11 : ℕ) := by
  intro g A cs ds
  exact chaumPedersen_uniformWeightBatch_fiatShamir_wrongOutput_soundness_rom_le schnorrGroups
    d23 3 cs ds ⟨1, fun h => absurd (schnorrGroups.smul_generator_injective d23 h)
      (show (2 : ZMod 11) ≠ 3 by decide)⟩
    A fun _ _ => Cslib.OracleComp.IsCostBounded.pure _ 0

end RFC9497Protocol

end CslibFrontierTests.Crypto.OPRF
