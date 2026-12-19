/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.CollisionResistant
import CslibFrontier.Crypto.Computational.IndexedSignature
import CslibFrontier.Crypto.Computational.IndexedSignature.Counter
import CslibFrontier.Crypto.Computational.MAC
import CslibFrontier.Crypto.Computational.MAC.Counter
import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
import CslibFrontier.Crypto.Computational.TargetCollisionResistant
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontierTests.Crypto.KeyedHashFixture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.ElGamal.KDF
import CslibFrontier.Crypto.Computational.ElGamal.KeyDerivation
import CslibFrontier.Crypto.Negligible.InversePolynomial
import Mathlib.NumberTheory.Bertrand
import CslibFrontier.Crypto.Computational.KeyDerivation
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Uniform

/-!
# Hash, Authentication, Linear-Hash KDF, and Key-Derivation Nonvacuity Tests

Consolidated non-vacuity and separation tests for hash/auth primitives, linear-hash KDFs,
and key-derivation security.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Merged.HashAndAuthNonvacuity

/-
# Non-vacuity witnesses for hashing, nonce MAC, indexed signature, and ROM signature assumptions

Ordinary `module` test suite supplying refutation non-vacuity checks for:

1. **`CollisionResistantOn`, `CompressionFamily`, and `HashFamily`** (`CollisionResistant.lean`):
   * `zeroHash k _ := List.replicate k.length false` satisfies the deterministic polytime and
     digest-length specifications yet refutes `CollisionResistantOn` (whenever `[false]` and
     `[true]` are valid), `HashFamily`, and `CompressionFamily`.
2. **`KeyedHashFamily.TargetCollisionResistant`** (`TargetCollisionResistant.lean`):
   * Reuses `CslibFrontierTests.Crypto.zeroKeyedHashFamily` to refute `TargetCollisionResistant`.
3. **`NonceMACScheme.EUFCMA`, `NonceMACScheme.SUFCMA`, `NonceMACScheme.CounterSUFCMA`**
   (`MAC.lean`, `MAC/Counter.lean`):
   * `trivialNonceMAC` satisfies `verify_sign` (and rejects `[true]`) while failing `EUFCMA`,
     `SUFCMA`, and `CounterSUFCMA` via a zero-query PPT forger.
4. **`IndexedSignatureScheme.CounterEUFCMA`** (`IndexedSignature/Counter.lean`):
   * `trivialIndexedSig` satisfies `verify_sign` (and rejects `[true]`) while failing
     `CounterEUFCMA`.
5. **`Protocols.ROMSignature.EUFCMA` and `Protocols.ROMSignature.SUFCMA`**
   (`Signature/WordRandomOracle.lean`):
   * `trivialROMScheme` satisfies `ROMSignature.Scheme.Correct` (so it is not vacuously
     always-rejecting) while failing both `EUFCMA` and `SUFCMA`.
-/

namespace CslibFrontierTests.Crypto.HashAndAuthNonvacuity

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Cslib.Crypto.Protocols
open scoped NNReal

private theorem succProbability_pure_true : Game.succProbability (PMF.pure true) = 1 := by
  simp [Game.succProbability]

/- ### 1. `CollisionResistantOn`, `CompressionFamily`, and `HashFamily` -/

/-- Keyed constant-zero compression/hash family: maps every input to `0^{k.length}`. -/
private def zeroHash (k _ : List Bool) : List Bool :=
  List.replicate k.length false

theorem polyTime_zeroHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => zeroHash p.1 p.2)
      (encProd encBits encBits) encBits := by
  have hk : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
      (encProd encBits encBits) encBits := by fun_prop
  exact (ComputableInPolyTime.bitsReplicate false).comp hk.length_bits_comp

theorem length_eq_zeroHash (k msg : List Bool) :
    (zeroHash k msg).length = k.length :=
  List.length_replicate

/-- `zeroHash` fails `CollisionResistantOn zeroHash valid` whenever `[false]` and `[true]` are
accepted at every security parameter. -/
theorem not_collisionResistantOn_zero {valid : ℕ → List Bool → Bool}
    (hv₀ : ∀ n, valid n [false] = true) (hv₁ : ∀ n, valid n [true] = true) :
    ¬ CollisionResistantOn zeroHash valid := by
  have finderPPT : IsPPT (encProd encBits encBits)
      (fun _ _ => (pure ([false], [true]) : ProbComp (List Bool × List Bool))) :=
    (ComputableInPolyTime.const ([false], [true])).isPPTOn.isPPT
  refine not_collisionResistantOn_of_le_succProbability one_ne_zero
    (fun _ _ => pure ([false], [true])) finderPPT fun n => ?_
  have heval :
      ProbComp.eval (collisionGame zeroHash valid (fun _ _ => pure ([false], [true])) n) =
        PMF.pure true := by
    have hbne : ([false] : List Bool) != [true] := rfl
    simp [collisionGame, isCollision, zeroHash, hv₀ n, hv₁ n, hbne,
      PMF.map, Function.comp_def, PMF.bind_const]
  simp only [heval, succProbability_pure_true, le_refl]

/-- `zeroHash` satisfies all deterministic fields of `HashFamily` yet is not a `HashFamily`. -/
theorem not_hashFamily_zero : ¬ HashFamily zeroHash :=
  fun hHash => not_collisionResistantOn_zero (fun _ => rfl) (fun _ => rfl) hHash.collisionResistant

/-- `zeroHash` satisfies all deterministic fields of `CompressionFamily` yet is not a
`CompressionFamily`. -/
theorem not_compressionFamily_zero : ¬ CompressionFamily zeroHash := by
  intro hComp
  let finder : CollisionFinder := fun n _ =>
    pure (List.replicate (2 * n) false, List.replicate (2 * n) true)
  have finderPPT : IsPPT (encProd encBits encBits) finder := by
    have hn : ComputableInPolyTime (fun p : ℕ × List Bool => 2 * p.1)
        (encProd encUnary encBits) encUnary := by polytime
    have hpair : ComputableInPolyTime
        (fun p : ℕ × List Bool => (List.replicate (2 * p.1) false, List.replicate (2 * p.1) true))
        (encProd encUnary encBits) (encProd encBits encBits) :=
      ((ComputableInPolyTime.bitsReplicate false).comp hn).prod
        ((ComputableInPolyTime.bitsReplicate true).comp hn)
    exact hpair.isPPTOn.isPPT
  have hneg := (hComp.collisionResistant.negligible finder finderPPT).shift 1
  have hone (n : ℕ) :
      Game.succProbability
        (ProbComp.eval (collisionGame zeroHash validCompressionInput finder (n + 1))) = 1 := by
    have hbne :
        (List.replicate (2 * (n + 1)) false != List.replicate (2 * (n + 1)) true) = true := by
      rw [bne_iff_ne]
      intro h
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, List.replicate_succ,
        List.replicate_succ] at h
      exact Bool.noConfusion (List.cons.inj h).1
    have heval :
        ProbComp.eval (collisionGame zeroHash validCompressionInput finder (n + 1)) =
          PMF.pure true := by
      simp [collisionGame, finder, isCollision, zeroHash, validCompressionInput, hbne,
        PMF.map, Function.comp_def, PMF.bind_const]
    rw [heval]
    exact succProbability_pure_true
  simp only [hone] at hneg
  exact not_negligible_const one_ne_zero hneg

/- ### 2. `KeyedHashFamily.TargetCollisionResistant` -/

private def constTCFinder : TargetCollisionFinder where
  choose _ := pure ([false], [])
  find _ _ _ := pure [true]

private theorem constTCFinder_isPPT : constTCFinder.IsPPT where
  choose := (ComputableInPolyTime.const ([false], ([] : List Bool))).isPPTOn
  find := (ComputableInPolyTime.const [true]).isPPTOn

/-- `zeroKeyedHashFamily` (from `CslibFrontierTests.Crypto.KeyedHashFixture`) is not target
collision-resistant. -/
theorem not_targetCollisionResistant_zeroKeyedHashFamily :
    ¬ zeroKeyedHashFamily.TargetCollisionResistant := by
  refine not_targetCollisionResistantOn_of_le_succProbability one_ne_zero
    constTCFinder constTCFinder_isPPT fun n => ?_
  have hbne : ([false] : List Bool) != [true] := rfl
  have heval :
      ProbComp.eval (targetCollisionGame zeroKeyedHashFamily.keyLen zeroKeyedHashFamily.eval
        (fun _ _ => true) constTCFinder n) = PMF.pure true := by
    simp [targetCollisionGame, constTCFinder, isCollision, zeroKeyedHashFamily_eval, hbne,
      PMF.map, Function.comp_def, PMF.bind_const]
  rw [heval, succProbability_pure_true]

/- ### 3. `NonceMACScheme`: `EUFCMA`, `SUFCMA`, `CounterSUFCMA` -/

/-- Trivial complete `NonceMACScheme` accepting `tag = [false]` and rejecting all other tags. -/
private noncomputable def trivialNonceMAC : NonceMACScheme where
  msgLen _ := 1
  nonceLen _ := 1
  msgLen_polyTime := by polytime
  nonceLen_polyTime := by polytime
  keyGen _ := pure []
  sign _ _ _ := pure [false]
  verify _ _ _ tag := decide (tag = [false])
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by
    have htag : ComputableInPolyTime
        (fun p : List Bool × List Bool × List Bool × List Bool => p.2.2.2)
        (encProd encBits encBitsTriple) encBits := by fun_prop
    exact (ComputableInPolyTime.decide_eq' htag (ComputableInPolyTime.const [false])).of_enc_eq
      fun _ => rfl
  verify_sign _ _ _ _ _ _ _ tag htag := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    simp [htag]

example : trivialNonceMAC.verify [] [false] [false] [true] = false := rfl

private def constNonceForger : NonceMACForger :=
  fun _ _ => ProbOracleComp.sample (pure ⟨⟨[false], [false]⟩, [false]⟩)

private theorem constNonceForger_isOraclePPT :
    IsOraclePPT encNonceTaggedMessage constNonceForger :=
  (ComputableInPolyTime.const (⟨⟨[false], [false]⟩, [false]⟩ : NonceTaggedMessage)).isPPTOn
    |>.isOraclePPTOn.isOraclePPT

/-- `trivialNonceMAC` fails `NonceMACScheme.EUFCMA`. -/
theorem not_nonceEufCma_trivialNonceMAC : ¬ trivialNonceMAC.EUFCMA := by
  intro hsec
  have hneg := hsec.negligible constNonceForger constNonceForger_isOraclePPT
  have heval (n : ℕ) :
      Game.succProbability (ProbComp.eval (trivialNonceMAC.eufCmaGame constNonceForger n)) = 1 := by
    simp [NonceMACScheme.eufCmaGame, trivialNonceMAC, constNonceForger, Game.succProbability]
  simp only [heval] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- `trivialNonceMAC` fails `NonceMACScheme.SUFCMA`. -/
theorem not_nonceSufCma_trivialNonceMAC : ¬ trivialNonceMAC.SUFCMA :=
  fun h => not_nonceEufCma_trivialNonceMAC h.eufCma

/-- `trivialNonceMAC` fails `NonceMACScheme.CounterSUFCMA`. -/
theorem not_counterSufCma_trivialNonceMAC : ¬ trivialNonceMAC.CounterSUFCMA := by
  intro hsec
  have hneg := hsec.negligible constNonceForger constNonceForger_isOraclePPT
  have heval (n : ℕ) :
      Game.succProbability (ProbComp.eval (trivialNonceMAC.counterSufCmaGame constNonceForger n)) =
        1 := by
    simp [NonceMACScheme.counterSufCmaGame, trivialNonceMAC, constNonceForger, Game.succProbability]
  simp only [heval] at hneg
  exact not_negligible_const one_ne_zero hneg

/- ### 4. `IndexedSignatureScheme.CounterEUFCMA` -/

/-- Trivial complete `IndexedSignatureScheme` with capacity `1` accepting `[false]`. -/
private noncomputable def trivialIndexedSig : IndexedSignatureScheme where
  capacity _ := 1
  keyGen _ := pure ([], [])
  sign _ _ _ := pure [false]
  verify _ _ _ sig := decide (sig = [false])
  capacity_polyTime := by polytime
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by
    have hsig : ComputableInPolyTime
        (fun p : List Bool × ℕ × List Bool × List Bool => p.2.2.2)
        (encProd encBits encIndexedSignedMessage) encBits := by fun_prop
    exact (ComputableInPolyTime.decide_eq' hsig (ComputableInPolyTime.const [false])).of_enc_eq
      fun _ => rfl
  verify_sign _ _ _ _ _ _ sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    simp [hsig]

example : trivialIndexedSig.verify [] 0 [false] [true] = false := rfl

private def constIndexedForger : Forger :=
  fun _ _ => ProbOracleComp.sample (pure ([], encProd encUnary encBits (0, [false])))

private theorem constIndexedForger_isOraclePPT :
    IsOraclePPT (encProd encBits encBits) constIndexedForger :=
  (ComputableInPolyTime.const ([], encProd encUnary encBits (0, [false]))).isPPTOn
    |>.isOraclePPTOn.isOraclePPT

/-- `trivialIndexedSig` fails `IndexedSignatureScheme.CounterEUFCMA`. -/
theorem not_counterEufCma_trivialIndexedSig : ¬ trivialIndexedSig.CounterEUFCMA := by
  intro hsec
  have hneg := hsec.negligible constIndexedForger constIndexedForger_isOraclePPT
  have hdec : IndexedSignatureScheme.requestDecoder.decode [false, false] = (0, [false]) := by
    simpa using IndexedSignatureScheme.requestDecoder.decode_enc (0, [false])
  have heval (n : ℕ) :
      Game.succProbability
        (ProbComp.eval (trivialIndexedSig.counterEufCmaGame constIndexedForger n)) = 1 := by
    simp [IndexedSignatureScheme.counterEufCmaGame, IndexedSignatureScheme.counterVerify,
      trivialIndexedSig, constIndexedForger, hdec, Game.succProbability]
  simp only [heval] at hneg
  exact not_negligible_const one_ne_zero hneg

/- ### 5. `Protocols.ROMSignature.EUFCMA` and `SUFCMA` -/

/-- Complete ROM signature scheme where honest signatures verify as `[false]` and `[true]` is
rejected. -/
private noncomputable def trivialROMScheme :
    ROMSignature.Scheme (List Bool) Unit (List Bool) (List Bool) (List Bool) Bool where
  keyGen := PMF.pure ([], ())
  SignCoins := Unit
  signCoins _ _ := PMF.pure ()
  sign _ _ _ := pure [false]
  verify _ _ sig := pure (decide (sig = [false]))

/-- `trivialROMScheme` satisfies `ROMSignature.Scheme.Correct` (not vacuously always-rejecting). -/
theorem trivialROMScheme_correct : trivialROMScheme.Correct := by
  intro keys _ m coins _ cache signed hsigned verified hverified
  simp only [trivialROMScheme, OracleComp.interpret_pure, StateT.run_pure,
    PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hsigned hverified
  rw [hverified, hsigned]
  rfl

example : trivialROMScheme.verify [] [false] [true] = pure false := rfl

private def constROMForger (_ : ℕ) (_ : List Bool) : FunctionOracleComp Bool
    (List Bool × List Bool) :=
  return ([], [false])

private theorem constROMForger_isOraclePPT :
    IsOraclePPT (encProd encBits encBits) constROMForger :=
  (ComputableInPolyTime.const ([], [false])).isPPTOn.isOraclePPTOn.isOraclePPT

/-- `trivialROMScheme` fails `ROMSignature.EUFCMA`. -/
theorem not_romSignature_eufCMA_trivial :
    ¬ ROMSignature.EUFCMA (fun _ => encBool) (fun _ => trivialROMScheme) := by
  intro hsec
  have hneg := hsec.negligible constROMForger constROMForger_isOraclePPT
  have heval (n : ℕ) :
      ROMSignature.wordEufCmaGame encBool trivialROMScheme (constROMForger n) =
        PMF.pure true := by
    simp only [ROMSignature.wordEufCmaGame, ROMSignature.worldGame, trivialROMScheme,
      PMF.monad_bind_eq_bind, PMF.pure_bind]
    rw [ROMSignature.eval_world_worldRealize]
    simp [constROMForger, ROMSignature.routeWordProgram, ROMSignature.runLoggedForger]
  simp only [heval, succProbability_pure_true] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- `trivialROMScheme` fails `ROMSignature.SUFCMA`. -/
theorem not_romSignature_sufCMA_trivial :
    ¬ ROMSignature.SUFCMA (fun _ => encBool) (fun _ => trivialROMScheme) :=
  fun h => not_romSignature_eufCMA_trivial h.eufCma

end CslibFrontierTests.Crypto.HashAndAuthNonvacuity

end CslibFrontierTests.Crypto.Merged.HashAndAuthNonvacuity

namespace CslibFrontierTests.Crypto.Merged.LinearHashKDFNonvacuity

/-
# Checked non-vacuity witnesses for `PrimeOrderGroupFamily.LinearHashKDFConditions`

Ordinary `module` client (no `import all`) supplying positive and negative non-vacuity checks for
`PrimeOrderGroupFamily.LinearHashKDFConditions` (`ElGamal/KDF.lean`):

1. **Concrete group family (`additivePrimeGroups`):** additive cyclic groups `(ZMod q, +)` of
   prime order `q`, with little-endian residue encoding and binary-arithmetic `ComputableInPolyTime`
   certificates.
2. **Satisfying instance (`linearHashKDFConditions_bertrand`):** picks a prime order
   `q ∈ (2^(2n + 1), 2^(2n + 2))` via Bertrand's postulate (`bertrandPrimeDesc`, `bertrandSetup`)
   and discharges all five fields of `LinearHashKDFConditions` unconditionally for growing key
   length `msgLen n = n + 1`, yielding unconditional `SecureKDF`
   (`secureKDF_additivePrimeGroups_bertrand`) and `KeyDerivation.SecureAgainstTarget`
   (`keyDerivation_secure_additivePrimeGroups`) instantiations.
3. **Refuting instance (`not_linearHashKDFConditions_fixedTwo`):** proves
   `LinearHashKDFConditions` fails when the group order stays fixed at `2` with constant `1`-bit
   output length, regardless of `keyLen`, `bound`, and `qMin`.
-/

namespace CslibFrontierTests.Crypto.LinearHashKDFNonvacuity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Turing.MultiTapeTM
open scoped NNReal

/-- Description of an additive cyclic prime-order group: a prime natural number `q`. -/
private abbrev PrimeDesc : Type := { q : ℕ // q.Prime }

private def encPrimeDesc : PrimeDesc ↪ List Bool :=
  (Function.Embedding.subtype _).trans encNat

private theorem computableInPolyTime_primeDesc_val :
    ComputableInPolyTime (Subtype.val : PrimeDesc → ℕ) encPrimeDesc encNat :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Additive prime-order cyclic groups `(ZMod q, +)` with generator `1` and little-endian binary
residue encoding `x.val.bits`. -/
def additivePrimeGroups : PrimeOrderGroupFamily where
  Desc := PrimeDesc
  encDesc := encPrimeDesc
  order d := d.val
  prime_order d := d.property
  Carrier d := ZMod d.val
  generator _ := 1
  card_carrier d := Nat.card_zmod d.val
  generator_ne_zero d := fun h => by
    have hval := congrArg ZMod.val h
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt d.property.one_lt, ZMod.val_zero] at hval
    exact one_ne_zero hval
  encode _ x := x.val.bits
  encode_injective d _ _ h :=
      @ZMod.val_injective d.val ⟨d.property.ne_zero⟩ _ _ (encNat.injective h)
  add | (d, x, y) => ((ofBits x + ofBits y) % d.val).bits
  add_encode d x y := by
    simp only [ofBits_bits]
    exact (congrArg Nat.bits (@ZMod.val_add d.val ⟨d.property.ne_zero⟩ x y)).symm
  smul | (d, a, x) => ((a * ofBits x) % d.val).bits
  smul_encode d a x := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    simp only [ofBits_bits]
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order := computableInPolyTime_primeDesc_val
  computableInPolyTime_generator := by
    have hconst : ComputableInPolyTime (fun _ : PrimeDesc => ([true] : List Bool))
        encPrimeDesc encBits :=
      ComputableInPolyTime.const [true]
    exact hconst.of_enc_eq fun d => by
      have : Fact (1 < d.val) := ⟨d.property.one_lt⟩
      rw [ZMod.val_one]
      rfl
  computableInPolyTime_add := by
    have hp := ComputableInPolyTime.id'
      (encIn := encDescBitsPair encPrimeDesc)
    have hd := computableInPolyTime_primeDesc_val.comp hp.fst'
    have hx := ComputableInPolyTime.bitsToNat.comp hp.snd'.fst'
    have hy := ComputableInPolyTime.bitsToNat.comp hp.snd'.snd'
    simpa only [encNat_apply, Function.comp_def] using
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hx hy) hd).encoding_comp
  computableInPolyTime_smul := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encPrimeDesc (encProd encNat encBits))
    have hd := computableInPolyTime_primeDesc_val.comp hp.fst'
    have ha := hp.snd'.fst'
    have hx := ComputableInPolyTime.bitsToNat.comp hp.snd'.snd'
    simpa only [encNat_apply, Function.comp_def] using
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' ha hx) hd).encoding_comp

private theorem exists_prime_between_two_pow (n : ℕ) :
    ∃ q : ℕ, q.Prime ∧ 2 ^ (2 * n + 1) < q ∧ q ≤ 2 ^ (2 * n + 2) := by
  obtain ⟨q, hqp, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 ^ (2 * n + 1)) (Nat.ne_of_gt (Nat.two_pow_pos _))
  refine ⟨q, hqp, hlt, ?_⟩
  simpa only [Nat.pow_succ, mul_comm] using hle

/-- Prime description chosen in `(2 ^ (2 * n + 1), 2 ^ (2 * n + 2)]` via Bertrand's postulate. -/
noncomputable def bertrandPrimeDesc (n : ℕ) : additivePrimeGroups.Desc :=
  ⟨Classical.choose (exists_prime_between_two_pow n),
    (Classical.choose_spec (exists_prime_between_two_pow n)).1⟩

private theorem two_pow_lt_bertrandPrimeDesc (n : ℕ) :
    2 ^ (2 * n + 1) < (bertrandPrimeDesc n).val :=
  (Classical.choose_spec (exists_prime_between_two_pow n)).2.1

private theorem bertrandPrimeDesc_lt_two_pow (n : ℕ) :
    (bertrandPrimeDesc n).val < 2 ^ (2 * n + 2) := by
  have hspec := Classical.choose_spec (exists_prime_between_two_pow n)
  have hle : (bertrandPrimeDesc n).val ≤ 2 ^ (2 * n + 2) := hspec.2.2
  refine lt_of_le_of_ne hle fun heq => ?_
  have hp : (2 ^ (2 * n + 2)).Prime := heq ▸ hspec.1
  have hgt : 2 < 2 ^ (2 * n + 2) := by
    have : 2 ^ 1 < 2 ^ (2 * n + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    simpa only [pow_one] using this
  have hdvd : 2 ∣ 2 ^ (2 * n + 2) := dvd_pow_self 2 (by omega)
  exact absurd (hp.eq_one_or_self_of_dvd 2 hdvd) (by omega)

private theorem bits_length_bertrandPrimeDesc (n : ℕ) :
    (bertrandPrimeDesc n).val.bits.length = 2 * n + 2 := by
  have hle : (bertrandPrimeDesc n).val.size ≤ 2 * n + 2 :=
    Nat.size_le.mpr (bertrandPrimeDesc_lt_two_pow n)
  have hlt : 2 * n + 1 < (bertrandPrimeDesc n).val.size :=
    Nat.lt_size.mpr (Nat.le_of_lt (two_pow_lt_bertrandPrimeDesc n))
  rw [← encNat_apply, length_encNat_eq_size]
  omega

/-- Deterministic growing-prime setup law using `bertrandPrimeDesc`. -/
noncomputable def bertrandSetup (n : ℕ) : PMF additivePrimeGroups.Desc :=
  PMF.pure (bertrandPrimeDesc n)

/-- Output key length computed from a group description: half the binary length of its order. -/
def halfOrderBitsLen (d : additivePrimeGroups.Desc) : ℕ :=
  (additivePrimeGroups.encDesc d).length / 2

/-- Encoding length bound computed from a group description: the binary length of its order. -/
def orderBitsBound (d : additivePrimeGroups.Desc) : ℕ :=
  (additivePrimeGroups.encDesc d).length

private theorem computableInPolyTime_halfOrderBitsLen :
    ComputableInPolyTime halfOrderBitsLen additivePrimeGroups.encDesc encUnary := by
  unfold halfOrderBitsLen
  exact (ComputableInPolyTime.unary_div_const 2).comp
    (ComputableInPolyTime.encoding_length additivePrimeGroups.encDesc)

private theorem computableInPolyTime_orderBitsBound :
    ComputableInPolyTime orderBitsBound additivePrimeGroups.encDesc encUnary := by
  unfold orderBitsBound
  exact ComputableInPolyTime.encoding_length additivePrimeGroups.encDesc

/-- Concrete satisfying instance of `PrimeOrderGroupFamily.LinearHashKDFConditions` with
growing output length `msgLen n = n + 1` and group order exceeding `2 ^ (2 * n + 1)`. -/
theorem linearHashKDFConditions_bertrand :
    additivePrimeGroups.LinearHashKDFConditions bertrandSetup halfOrderBitsLen orderBitsBound
      (fun n => n + 1) (fun n => 2 ^ (2 * n + 1)) where
  qMin_pos _ := Nat.two_pow_pos _
  keyLen_eq n d hd := by
    simp only [bertrandSetup, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    change (encNat (bertrandPrimeDesc n).val).length / 2 = n + 1
    rw [encNat_apply, bits_length_bertrandPrimeDesc]
    omega
  length_encode_le _ d _ x := by
    have : NeZero d.val := ⟨d.property.ne_zero⟩
    change (encNat x.val).length ≤ (encNat d.val).length
    exact length_encNat_mono (Nat.le_of_lt x.val_lt)
  qMin_le_order n d hd := by
    simp only [bertrandSetup, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact Nat.le_of_lt (two_pow_lt_bertrandPrimeDesc n)
  negligible := by
    have hfun : (fun n => (2 : ℝ≥0) ^ (n + 1) / ((2 ^ (2 * n + 1) : ℕ) : ℝ≥0)) =
        fun n => (2 ^ n : ℝ≥0)⁻¹ := by
      funext n
      push_cast
      have hpow : (2 : ℝ≥0) ^ (2 * n + 1) = 2 ^ (n + 1) * 2 ^ n := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero _ two_ne_zero), one_div]
    rw [hfun]
    exact negligible_inv_two_pow

/-- Unconditional `SecureKDF` instantiation for positive growing output length `n + 1`, with all
hypotheses of `LinearHashKDFConditions` discharged. -/
theorem secureKDF_additivePrimeGroups_bertrand :
    additivePrimeGroups.withSeed.SecureKDF
      (additivePrimeGroups.seededSetup bertrandSetup
        (additivePrimeGroups.linearHashSeedLen (fun n => n + 1) orderBitsBound))
      (additivePrimeGroups.linearHashKDF halfOrderBitsLen orderBitsBound)
      (fun n => n + 1) :=
  additivePrimeGroups.secureKDF_linearHashKDF linearHashKDFConditions_bertrand

/-- The linear-hash KDF over `additivePrimeGroups` is executable in polynomial time and is an
unconditional `KeyDerivation.SecureAgainstTarget` instance via `secureKDF_iff_keyDerivation`. -/
theorem keyDerivation_secure_additivePrimeGroups :
    ComputableInPolyTime
        (additivePrimeGroups.linearHashKDF halfOrderBitsLen orderBitsBound)
        (encProd additivePrimeGroups.withSeed.encDesc encBits) encBits ∧
      KeyDerivation.SecureAgainstTarget additivePrimeGroups.withSeed.encCDHInput encBits
        (additivePrimeGroups.withSeed.kdfSecret
          (additivePrimeGroups.seededSetup bertrandSetup
            (additivePrimeGroups.linearHashSeedLen (fun n => n + 1) orderBitsBound)))
        CyclicGroupFamily.DDHInputFor.toCDHInput
        (fun x => additivePrimeGroups.linearHashKDF halfOrderBitsLen orderBitsBound
          (x.groupParameters,
            additivePrimeGroups.withSeed.encode x.groupParameters x.candidateShared))
        (fun n => BitString.uniformList (n + 1)) :=
  ⟨additivePrimeGroups.computableInPolyTime_linearHashKDF
      computableInPolyTime_halfOrderBitsLen computableInPolyTime_orderBitsBound,
    (additivePrimeGroups.withSeed.secureKDF_iff_keyDerivation _ _ _).mp
      secureKDF_additivePrimeGroups_bertrand⟩

/-- Fixed group of order `2` in `additivePrimeGroups`. -/
private def fixedTwoDesc : additivePrimeGroups.Desc :=
  ⟨2, Nat.prime_two⟩

private theorem order_fixedTwoDesc : additivePrimeGroups.order fixedTwoDesc = 2 := rfl

/-- Negative witness: `LinearHashKDFConditions` fails when the group order remains fixed at `2`
with constant 1-bit output length, regardless of `keyLen`, `bound`, and `qMin`. -/
theorem not_linearHashKDFConditions_fixedTwo (keyLen _bound : additivePrimeGroups.Desc → ℕ)
    (qMin : ℕ → ℕ) :
    ¬ additivePrimeGroups.LinearHashKDFConditions
        (fun _ => PMF.pure fixedTwoDesc) keyLen _bound (fun _ => 1) qMin := by
  intro h
  have hle : ∀ n, (1 : ℝ≥0) ≤ (2 : ℝ≥0) ^ 1 / (qMin n : ℝ≥0) := fun n => by
    have hq_pos : (0 : ℝ≥0) < qMin n := Nat.cast_pos.mpr (h.qMin_pos n)
    have hq_le : qMin n ≤ 2 := by
      simpa only [order_fixedTwoDesc] using
        h.qMin_le_order n fixedTwoDesc (by simp only [PMF.support_pure, Set.mem_singleton_iff])
    rw [pow_one, one_le_div₀ hq_pos]
    exact_mod_cast hq_le
  exact not_negligible_const one_ne_zero (negligible_of_le h.negligible hle)

end CslibFrontierTests.Crypto.LinearHashKDFNonvacuity

end CslibFrontierTests.Crypto.Merged.LinearHashKDFNonvacuity

section

namespace CslibFrontierTests.Crypto.KeyDerivation

open Cslib Probability Cslib.Crypto Cslib.Crypto.KeyDerivation Turing.MultiTapeTM
open scoped NNReal

/-- Nonvacuity: with no side information, the identity derivation of a key drawn from `key` is
secure, for every `key`. -/
example {Z : Type} (encU : Unit ↪ List Bool) (encZ : Z ↪ List Bool) (key : ℕ → PMF Z) :
    SecureAgainstTarget encU encZ key (fun _ => ()) id key := fun D _ =>
  negligible_zero.congr fun n => by
    simp [realGame, idealGame, realOutput, idealOutput, Game.advantage]

/-- A constant derivation is not secure for a uniform one-bit key. -/
theorem not_secure_const :
    ¬ Secure encUnit encBool (fun _ => PMF.pure ()) id (fun _ => false) := by
  intro h
  have hD : Distinguisher.IsPPT encUnit encBool (fun _ _ z => pure z) := by
    unfold Distinguisher.IsPPT
    ppt
  refine not_negligible_const (c := 1 / 2) (by norm_num) ((h _ hD).congr fun n => ?_)
  have h1 : realGame (fun _ => PMF.pure ()) id (fun _ => false) (fun _ _ z => pure z) n =
      PMF.pure false := by simp [realGame, realOutput]
  have h2 : idealGame (fun _ => PMF.pure ()) (id : Unit → Unit)
      (fun _ => PMF.uniformOfFintype Bool) (fun _ _ z => pure z) n = PMF.uniformOfFintype Bool := by
    simp [idealGame, idealOutput]
  rw [h1, h2]
  apply NNReal.eq
  rw [Game.coe_guessingAdvantage]
  simp

/-- Side information matters: the identity derivation of a uniform bit that is also published is
not secure, although without the side information it is (first example). -/
example : ¬ Secure encBool encBool (fun _ => PMF.uniformOfFintype Bool) id id := by
  intro h
  have hD : Distinguisher.IsPPT encBool encBool (fun _ x z => pure (x == z)) := by
    unfold Distinguisher.IsPPT
    ppt
  refine not_negligible_const (c := 1 / 2) (by norm_num) ((h _ hD).congr fun n => ?_)
  have h1 : realGame (fun _ => PMF.uniformOfFintype Bool) id id (fun _ x z => pure (x == z)) n =
      PMF.pure true := by simp [realGame, realOutput]
  have h2 : idealGame (fun _ => PMF.uniformOfFintype Bool) (id : Bool → Bool)
      (fun _ => PMF.uniformOfFintype Bool) (fun _ x z => pure (x == z)) n =
      PMF.uniformOfFintype Bool := by
    simpa only [idealGame, idealOutput, id_eq, ProbComp.eval_pure, PMF.map, Function.comp_def,
      Bool.beq_comm] using Game.uniform_bool_bind_map_beq_const (PMF.uniformOfFintype Bool)
  rw [h1, h2]
  apply NNReal.eq
  rw [Game.coe_guessingAdvantage]
  simp
  norm_num

/-- Consuming `SecureAgainstTarget.negligible` as a `Game.advantage` bound across the module
boundary. -/
example {S X Z : Type} {encX : X ↪ List Bool} {encZ : Z ↪ List Bool} {sample : ℕ → PMF S}
    {info : S → X} {derive : S → Z} {key : ℕ → PMF Z}
      (h : SecureAgainstTarget encX encZ sample info derive key)
    {D : Distinguisher X Z} (hD : D.IsPPT encX encZ) :
    Negligible fun n => Game.advantage (realGame sample info derive D n)
      (idealGame sample info key D n) :=
  h.negligible hD

/-- `advantage` unfolds across the module boundary: distinguishing a uniform bit from the constant
ideal key `PMF.pure true` has advantage `1 / 2`. -/
example :
    advantage (PMF.uniformOfFintype Bool) (fun _ => ()) id (PMF.pure true)
      (fun _ z => PMF.pure z) = 1 / 2 := by
  unfold advantage realOutput idealOutput
  simp only [id_eq, PMF.bind_const, PMF.bind_pure]
  rw [Game.advantage_comm]
  apply NNReal.eq
  rw [Game.coe_advantage]
  simp [Game.succProbability, ENNReal.toNNReal_ofNat]
  norm_num

/- Positive test with side information: Attack Game 11.3 with `F (x, y) = x + y` on `ZMod 3`
has identical real and ideal experiments, hence is `SecureAgainstTarget` and exercises
`SecureAgainstTarget.comp_info` and
`secure_iff_computationallyIndistinguishable` (plus unfolding `realEnsemble` and
`idealEnsemble`). -/
section ZMod3OTP

private noncomputable def pairLaw : PMF (ZMod 3 × ZMod 3) := do
  let x ← PMF.uniformOfFintype (ZMod 3)
  let y ← PMF.uniformOfFintype (ZMod 3)
  return (x, y)

private theorem realOutput_add (D : ZMod 3 → ZMod 3 → PMF Bool) :
    realOutput pairLaw Prod.fst (fun p => p.1 + p.2) D =
      idealOutput pairLaw Prod.fst (PMF.uniformOfFintype (ZMod 3)) D := by
  simp only [realOutput, idealOutput, pairLaw, pmf_norm, PMF.bind_const]
  refine congrArg _ (funext fun x => ?_)
  exact PMF.uniformOfFintype_bind_add_left x fun z => D x z

private theorem secure_add (encX encZ : ZMod 3 ↪ List Bool) :
    SecureAgainstTarget encX encZ (fun _ => pairLaw) Prod.fst (fun p => p.1 + p.2)
      (fun _ => PMF.uniformOfFintype (ZMod 3)) := fun D _ =>
  negligible_zero.congr fun _ => by
    simp only [realGame, idealGame, realOutput_add, Game.advantage_self]

example (encX encZ : ZMod 3 ↪ List Bool) :
    SecureAgainstTarget encUnit encZ (fun _ => pairLaw) ((fun _ => ()) ∘ Prod.fst)
      (fun p => p.1 + p.2)
      (fun _ => PMF.uniformOfFintype (ZMod 3)) :=
  (secure_add encX encZ).comp_info (by fun_prop)

example (encX encZ : ZMod 3 ↪ List Bool) :
    ComputationallyIndistinguishable
      (realEnsemble encX encZ (fun _ => pairLaw) Prod.fst (fun p => p.1 + p.2))
      (idealEnsemble encX encZ (fun _ => pairLaw) Prod.fst
        (fun _ => PMF.uniformOfFintype (ZMod 3))) :=
  (secure_iff_computationallyIndistinguishable ..).mp (secure_add encX encZ)

example (encX encZ : ZMod 3 ↪ List Bool) (n : ℕ) :
    realEnsemble encX encZ (fun _ => pairLaw) Prod.fst (fun p => p.1 + p.2) n =
      idealEnsemble encX encZ (fun _ => pairLaw) Prod.fst
        (fun _ => PMF.uniformOfFintype (ZMod 3)) n := by
  unfold realEnsemble idealEnsemble
  simp only [pairLaw, pmf_norm, PMF.bind_const]
  refine congrArg _ (funext fun x => ?_)
  exact PMF.uniformOfFintype_bind_add_left x fun z => PMF.pure (encProd encX encZ (x, z))

end ZMod3OTP

/-- Attack Game 11.3 as printed: `F : X × Y → Z`, independent uniform `x` and `y`, and the
adversary sees `x`. It is the instance `info = Prod.fst`, `derive = F`. -/
example {X Y Z : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (F : X × Y → Z)
    (D : X → Z → PMF Bool) :
    realOutput (do
        let x ← PMF.uniformOfFintype X
        let y ← PMF.uniformOfFintype Y
        return (x, y)) Prod.fst F D =
      (PMF.uniformOfFintype X).bind fun x => (PMF.uniformOfFintype Y).bind fun y =>
        D x (F (x, y)) := by
  simp only [realOutput, pmf_norm]

example {X Y Z : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
    (D : X → Z → PMF Bool) :
    idealOutput (do
        let x ← PMF.uniformOfFintype X
        let y ← PMF.uniformOfFintype Y
        return (x, y)) Prod.fst (PMF.uniformOfFintype Z) D =
      (PMF.uniformOfFintype X).bind fun x => (PMF.uniformOfFintype Z).bind fun z => D x z := by
  simp only [idealOutput, pmf_norm, PMF.bind_const]

/-- `secureKDF_linearHashKDF` yields an instance of `KeyDerivation.SecureAgainstTarget` through
`secureKDF_iff_keyDerivation`. -/
example (F : PrimeOrderGroupFamily) {setup : ℕ → PMF F.Desc} {keyLen bound : F.Desc → ℕ}
    {msgLen qMin : ℕ → ℕ} (h : F.LinearHashKDFConditions setup keyLen bound msgLen qMin) :
    SecureAgainstTarget F.withSeed.encCDHInput encBits
      (F.withSeed.kdfSecret (F.seededSetup setup (F.linearHashSeedLen msgLen bound)))
      CyclicGroupFamily.DDHInputFor.toCDHInput
      (fun x => F.linearHashKDF keyLen bound
        (x.groupParameters, F.withSeed.encode x.groupParameters x.candidateShared))
      (fun n => Cslib.BitString.uniformList (msgLen n)) :=
  (F.withSeed.secureKDF_iff_keyDerivation _ _ _).mp (F.secureKDF_linearHashKDF h)

end CslibFrontierTests.Crypto.KeyDerivation

end
