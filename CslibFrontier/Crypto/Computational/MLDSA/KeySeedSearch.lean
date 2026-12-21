/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.MaskSeedQuery
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.QueryDisturbance
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformExtend

/-!
# Private signing-seed prediction and the key-generation query

[FIPS 204][NISTFIPS204], Algorithm 6, line 1, expands the key-generation seed and the
two dimension bytes into 128 bytes. The last 32 bytes are the signing seed `K`.

`keySeedDeviceGame_true` identifies the original prediction experiment with one in which
only the quantum device can access that programmed input. Signing uses the independent
mask-seed rows of `signingSeedPredictionGame`, including its fallback after the tape of `n`
rows is exhausted. The background device predicts `K`
with probability at most `2 / 2^256` and encounters a changed response at each fixed query
with probability at most `1 / 2^256`.

For any retained density matrix independent of the hidden input seed, the mean squared
amplitude displacement of one coherent query by the installed expansion is at most `4 / 2^256`.
The same bound holds for the mean square change in the square root of the acceptance probability
of any seed-dependent measurement after that query.
-/

public section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability Cslib.Quantum ExtendableOutput
open scoped ENNReal

/-- Install the 128-byte Algorithm 6 expansion at its raw SHAKE256 input, preserving the suffix. -/
@[expose] def Xofs.withKeySeedExpansion (H : Xofs) (s : Level) (seed : FixedBytes 32)
    (out : FixedBytes 128) : Xofs :=
  { H with h256 := H.h256.withPrefixes fun x =>
      if x = keySeedInput s seed then some out.toList else none }

/-- Algorithm 6 reads precisely the installed expansion bytes. -/
theorem Xofs.expandKeySeed_withKeySeedExpansion (H : Xofs) (s : Level) (seed : FixedBytes 32)
    (out : FixedBytes 128) :
    (H.withKeySeedExpansion s seed out).expandKeySeed s seed = out.toList := by
  change ((H.withKeySeedExpansion s seed out).h256.read (keySeedInput s seed) 128) = _
  simp [Xofs.withKeySeedExpansion, ExtendableOutput.withPrefixes, ExtendableOutput.readWithPrefix,
    List.take_of_length_le (FixedBytes.length_toList out).le,
    List.drop_eq_nil_of_le (H.h256.length_read (keySeedInput s seed) 128).le]

/-- Installing the 272-bit Algorithm 6 expansion leaves SHAKE256 unchanged on inputs of every other
bit-length. -/
theorem Xofs.read_withKeySeedExpansion_of_length_ne (H : Xofs) (s : Level) (seed : FixedBytes 32)
    (out : FixedBytes 128) {x : List Bool} (h : x.length ≠ 272) (n : ℕ) :
    (H.withKeySeedExpansion s seed out).h256.read x n = H.h256.read x n := by
  have ne : x ≠ keySeedInput s seed := fun eq => h (eq ▸ length_keySeedInput s seed)
  simp [Xofs.withKeySeedExpansion, ExtendableOutput.withPrefixes, ne]

/-- Resampling the 128-byte Algorithm 6 expansion preserves `uniformPrefixes` when the table covers
at least 272-bit inputs and 128 output bytes. -/
theorem Xofs.uniformPrefixes_withKeySeedExpansion (base : Xofs) (s : Level) (seed : FixedBytes 32)
    {a b : ℕ} (ha : 272 ≤ a) (hb : 128 ≤ b) {α : Type} (f : Xofs → PMF α) :
    ((base.uniformPrefixes a b).bind fun H => (PMF.uniformOfFintype (FixedBytes 128)).bind
      fun out => f (H.withKeySeedExpansion s seed out)) = (base.uniformPrefixes a b).bind f := by
  let x := keySeedInput s seed
  have hx : x.length ≤ a := (length_keySeedInput ..).le.trans ha
  let e (i : Fin 128) : Xofs.RawWord a × Fin b := (Xofs.rawWord x hx, i.castLE hb)
  have he : Function.Injective e := fun _ _ eq => Fin.ext (congrArg (fun p => p.2.val) eq)
  have install_eq (U T : Xofs.PrefixTable a b) (out : FixedBytes 128) :
      (base.withPrefixTables U T).withKeySeedExpansion s seed out =
        base.withPrefixTables U (Function.extend e out T) := by
    refine congrArg (Xofs.mk (Xofs.installPrefixTable base.h128 U)) (ext_byteAt fun y i => ?_)
    change byteAt ((Xofs.installPrefixTable base.h256 T).withPrefixes _) y i = _
    rw [byteAt_withPrefixes]
    simp only [Xofs.byteAt_installPrefixTable]
    by_cases same : y = x
    · subst y
      rw [ite_eq_left rfl]
      simp only [Option.bind_some, FixedBytes.toList, List.getElem?_ofFn]
      by_cases hi : i < 128
      · have small := hi.trans_le hb
        simp only [hi, ↓reduceDIte, Option.getD_some, hx, small, and_self]
        exact (he.extend_apply out T ⟨i, hi⟩).symm
      · simp only [hi, ↓reduceDIte, Option.getD_none]
        split
        next => exact (Function.extend_apply' _ _ _ fun ⟨j, eq⟩ =>
          hi ((congrArg (fun p => p.2.val) eq : j.val = i) ▸ j.isLt)).symm
        next => rfl
    · rw [ite_eq_right same]
      simp only [Option.bind_none, Option.getD_none]
      split
      next h => exact (Function.extend_apply' _ _ _ fun ⟨_, eq⟩ =>
        same (Xofs.rawWord_inj (hx := hx) (hy := h.1) (congrArg Prod.fst eq)).symm).symm
      next => rfl
  simp only [Xofs.uniformPrefixes_eq_independentTables, pmf_norm]
  refine Eq.trans ?_ (PMF.uniformOfFintype_bind_bind_extend e
    fun t => (PMF.uniformOfFintype (Xofs.PrefixTable a b)).bind fun u =>
      f (base.withPrefixTables u t))
  simp only [← install_eq]
  refine congrArg (PMF.bind _) (funext fun t => ?_)
  exact PMF.bind_comm ..

/-- Classical signing service bundled with its encoded public key and public-key hash for
decoupling key generation from coherent device queries. -/
structure RowSigner where
  /-- The encoded key passed to the forger. -/
  publicKey : List Byte
  /-- The 64-byte SHAKE256 hash of the encoded public key. -/
  hash : List Byte
  /-- The complete FIPS retry loop with a private mask-seed row. -/
  reply : MaskSeedRow → SigningQuery → Option (List Byte)

/-- Construct the classical `RowSigner` from `H.keyGen s seed`. -/
@[expose] def rowSigner (H : Xofs) (s : Level) (seed : FixedBytes 32) : Option RowSigner :=
  (H.keyGen s seed).map fun k =>
    ⟨k.publicKey, H.h256.readBytes k.publicKey 64, fun row q => H.signWithRow s k.secretKey q row⟩

private theorem decode_rekey {s : Level} (sk : PrivateKey s) (rhoLen : sk.rho.length = 32)
    (keyLen : sk.key.length = 32) (trLen : sk.tr.length = 64) (K : FixedBytes 32) :
    decodePrivate s ({sk with key := K.toList} : PrivateKey s).encode =
      (decodePrivate s sk.encode).map fun v => { v with key := K.toList } := by
  dsimp only [decodePrivate]
  rw [sk.length_encode rhoLen keyLen trLen,
    PrivateKey.length_encode {sk with key := K.toList} rhoLen (FixedBytes.length_toList K) trLen]
  simp only [guard,
    ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some,
    PrivateKey.encode, List.drop_left' rhoLen, List.drop_left' keyLen,
    List.drop_left' (FixedBytes.length_toList K), List.take_left' rhoLen, List.take_left' keyLen,
    List.take_left' (FixedBytes.length_toList K), List.take_left' trLen, List.drop_left' trLen]

private theorem decoded_tr {s : Level} (sk v : PrivateKey s) (rhoLen : sk.rho.length = 32)
    (keyLen : sk.key.length = 32) (trLen : sk.tr.length = 64)
    (hv : decodePrivate s sk.encode = some v) : v.tr = sk.tr := by
  dsimp only [decodePrivate] at hv
  rw [sk.length_encode rhoLen keyLen trLen] at hv
  simp only [guard, ↓reduceIte,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hv
  simpa only [PrivateKey.encode, List.drop_left' rhoLen, List.drop_left' keyLen,
    List.take_left' trLen] using congrArg PrivateKey.tr hv.symm

private def signDecoded (H : Xofs) (s : Level) (m : List Bool) (r : MaskSeedRow)
    (v : PrivateKey s) : Option (List Byte) := do
  let A ← H.expandA s v.rho
  let μ := H.representativeFromTr v.tr m
  H.signingRetries s v A μ (H.expandMask s (r (BitString.ofList 512 μ)).toList)

private theorem signDecoded_plant (H : Xofs) (s : Level) (seed : FixedBytes 32)
    (out : FixedBytes 128) (K : FixedBytes 32) (v : PrivateKey s) (ht : v.tr.length = 64)
    (m : List Bool) (r : MaskSeedRow) :
    signDecoded (H.withKeySeedExpansion s seed out) s m r {v with key := K.toList} =
      signDecoded H s m r v := by
  let μ := H.representativeFromTr v.tr m
  have rep : (H.withKeySeedExpansion s seed out).representativeFromTr v.tr m = μ :=
    congrArg Keccak.bytesToBitsLE <| Xofs.read_withKeySeedExpansion_of_length_ne _ _ _ _ (by
      simp only [representativeInput, List.length_append, Keccak.length_bytesToBitsLE, ht]
      omega) _
  have hμ : μ.length = 512 := by
    simp [μ, Xofs.representativeFromTr, Keccak.length_bytesToBitsLE, H.h256.length_read]
  dsimp only [signDecoded]
  rw [rep, Xofs.expandA_congr (H := H) (K := H.withKeySeedExpansion s seed out) rfl]
  cases H.expandA s v.rho with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some A =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    exact congrArg (fun f => firstAccepted _ f _ _) (funext fun κ =>
      Xofs.attempt_congr_of_agreeOffLength (s := s) (sk := v) (r := r (BitString.ofList 512 μ))
        (fun _ h => Xofs.read_withKeySeedExpansion_of_length_ne H s seed out h) (by decide)
        (fun w => by
          rw [commitmentInput_length s w hμ]
          cases s <;> decide)
        (by cases s <;> decide))

private theorem row_eq_decoded (H : Xofs) (s : Level) (sk : List Byte) (q : SigningQuery)
    (r : MaskSeedRow) (hc : q.context.length ≤ 255) :
    H.signWithRow s sk q r =
      (decodePrivate s sk).bind (signDecoded H s (formatMessage q.message q.context) r) := by
  simp only [Xofs.signWithRow, hc, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, signDecoded]
  cases decodePrivate s sk <;> rfl

private theorem bind_rekey {s : Level} (sk : PrivateKey s) (hr : sk.rho.length = 32)
    (hk : sk.key.length = 32) (ht : sk.tr.length = 64) (K : FixedBytes 32)
    {α : Type} (f g : PrivateKey s → Option α)
    (eq : ∀ v : PrivateKey s, v.tr.length = 64 → f {v with key := K.toList} = g v) :
    (decodePrivate s ({sk with key := K.toList} : PrivateKey s).encode).bind f =
      (decodePrivate s sk.encode).bind g := by
  rw [decode_rekey sk hr hk ht K]
  cases hv : decodePrivate s sk.encode with
  | none => rfl
  | some v => exact eq v ((decoded_tr sk v hr hk ht hv) ▸ ht)

private theorem sign_plant (H : Xofs) (s : Level) (seed : FixedBytes 32) (out : FixedBytes 128)
    (sk : PrivateKey s) (hr : sk.rho.length = 32) (hk : sk.key.length = 32)
    (ht : sk.tr.length = 64) (K : FixedBytes 32) (q : SigningQuery) (r : MaskSeedRow) :
    (H.withKeySeedExpansion s seed out).signWithRow s
      ({sk with key := K.toList} : PrivateKey s).encode q r = H.signWithRow s sk.encode q r := by
  by_cases ctx : q.context.length ≤ 255
  · rw [row_eq_decoded _ _ _ _ _ ctx, row_eq_decoded _ _ _ _ _ ctx]
    exact bind_rekey sk hr hk ht K _ _ fun v hv => signDecoded_plant H s seed out K v hv _ r
  · simp [Xofs.signWithRow, ctx, guard]

/-- Reference setup oracle installing the 96-byte `(ρ, ρ')` prefix with a zero signing seed `K` at
the zero key-generation input. -/
@[expose] def setupOracle (H : Xofs) (s : Level) (p : FixedBytes 96) :=
  H.withKeySeedExpansion s (fun _ => 0) (Fin.append p (fun _ : Fin 32 => 0))

private theorem rowSigner_plant (H : Xofs) (s : Level) (p : FixedBytes 96)
    (seed K : FixedBytes 32) :
    rowSigner (H.withKeySeedExpansion s seed (Fin.append p K)) s seed =
      rowSigner (setupOracle H s p) s (fun _ => 0) := by
  unfold setupOracle
  generalize (fun _ => 0 : FixedBytes 32) = z
  let rho := p.toList.take 32
  let rho' := p.toList.drop 32
  have rh : rho.length = 32 := by simp [rho]
  have rh' : rho'.length = 64 := by simp [rho']
  have fields (t : FixedBytes 32) :
      ((FixedBytes.toList (n := 128) (Fin.append p t)).take 32 = rho) ∧
      (((FixedBytes.toList (n := 128) (Fin.append p t)).drop 32).take 64 = rho') ∧
      ((FixedBytes.toList (n := 128) (Fin.append p t)).drop 96 = t.toList) := by
    have happ : FixedBytes.toList (n := 128) (Fin.append p t) = p.toList ++ t.toList :=
      List.ofFn_fin_append p t
    simp [happ, rho, rho', List.take_append, List.drop_append, List.take_left' rh',
      List.drop_left' (FixedBytes.length_toList p)]
  have short (u v : FixedBytes 32) i :
      (H.withKeySeedExpansion s u (Fin.append p v)).secretPoly s rho' i = H.secretPoly s rho' i :=
    congrArg (rejBoundedPoly s) (Xofs.read_withKeySeedExpansion_of_length_ne _ _ _ _ (by
      simp only [Keccak.length_bytesToBitsLE, nonceInput, List.length_append, rh',
        List.length_cons, List.length_nil]
      decide) _)
  have pkHash (u v : FixedBytes 32) (t : Fin s.params.k → Poly) :
      (H.withKeySeedExpansion s u (Fin.append p v)).h256.readBytes (encodePublic s rho t) 64 =
        H.h256.readBytes (encodePublic s rho t) 64 :=
    Xofs.read_withKeySeedExpansion_of_length_ne _ _ _ _ (by
      rw [Keccak.length_bytesToBitsLE, length_encodePublic, rh]
      cases s <;> decide) _
  simp only [rowSigner, Xofs.keyGen, Xofs.expandS, Xofs.expandKeySeed_withKeySeedExpansion,
    (fields K).1, (fields K).2.1, (fields K).2.2, (fields z).1, (fields z).2.1, (fields z).2.2,
    Xofs.expandA_congr (H := H) (K := H.withKeySeedExpansion s seed (Fin.append p K)) rfl,
    Xofs.expandA_congr (H := H) (K := H.withKeySeedExpansion s z (Fin.append p z)) rfl,
    short, pkHash, Option.pure_def, Option.bind_eq_bind]
  rcases H.expandA s rho with _ | A
  · rfl
  rcases Vector.get <$> Vector.ofFnM (fun i : Fin s.params.ℓ => H.secretPoly s rho' i.val) with
    _ | u
  · rfl
  rcases Vector.get <$> Vector.ofFnM (fun i : Fin s.params.k =>
      H.secretPoly s rho' (s.params.ℓ + i.val)) with _ | v
  · rfl
  simp only [Option.bind_some, Option.map_some, pkHash]
  let t := fun i => (Vector.ofFn (fun i => Vector.ofFn ((moduleSISMap A u + v) i))).get i |>.get
  let sk : PrivateKey s := ⟨rho, FixedBytes.toList z, H.h256.readBytes (encodePublic s rho t) 64,
    u, v, fun i j => ((power2Round 8380417 13 (t i j)).2 : ZMod 8380417)⟩
  let view (reply : MaskSeedRow → SigningQuery → Option (List Byte)) : Option RowSigner :=
    some ⟨encodePublic s rho t, H.h256.readBytes (encodePublic s rho t) 64, reply⟩
  refine congrArg view (funext fun r => funext fun q => ?_)
  have run seed' K' := sign_plant H s seed' (Fin.append p K') sk rh
    (FixedBytes.length_toList z) (H.h256.length_read ..) K' q r
  exact (run seed K).trans (run z z).symm

namespace QuantumSigningForger

/-- Measured coherent address before query `j` when coherent queries use `device` and classical
signing queries are answered by `service` using `rows`. -/
@[expose] noncomputable def serviceAddress (C : QuantumSigningForger) (device : Xofs) (s : Level)
    (service : Option RowSigner) {n : ℕ} (rows : SigningMaskSeeds n) (j : ℕ) :=
  C.addressLaw device s RowSigner.publicKey service (fun _ _ => 0)
    (List.ofFn fun i μ => rows (i, μ)) (fun sv r => C.signingCommand device (sv.reply r)) j

/-- Distribution of the at-most-two signing-seed candidates extracted from `service` and the
measured coherent query address before query `j`. -/
@[expose] noncomputable def observations (C : QuantumSigningForger) (device : Xofs) (s : Level)
    (service : Option RowSigner) {n : ℕ} (rows : SigningMaskSeeds n) (j : ℕ) :=
  (C.serviceAddress device s service rows j).map
    (signingSeedCandidates (C := C) (service.map RowSigner.hash))

private theorem fixedPrediction_eq (C : QuantumSigningForger) (s : Level) (base : Xofs)
    (seed : FixedBytes 32) (a b : ℕ) {n : ℕ} (rows : SigningMaskSeeds n) (j : ℕ) :
    C.fixedPrediction s base seed a b rows j =
      (base.uniformPrefixes a b).bind fun H =>
        (C.observations H s (rowSigner H s seed) rows j).map fun guesses =>
          guesses.contains (Keccak.bytesToBitsLE (signingSeedBytes H s seed)) := by
  refine congrArg (PMF.bind _) (funext fun H => ?_)
  dsimp only [observations, serviceAddress, rowSigner, rowAddress, addressLaw, publicHash]
  cases H.keyGen s seed with
  | none => simp [withTrialSetup]
  | some k =>
    simp only [Option.map_some, withTrialSetup, PMF.map_comp, Function.comp_def]
    cases H.expandA s (k.publicKey.take 32) <;> rfl

/-- Predict the private signing seed in an experiment with an independently drawn expansion.
Both runs use the same generated public key, its hash, and the same independent mask-seed
rows for adaptive signing requests.
With `planted` the device sees the 128 expansion bytes at the FIPS key-generation address.
Otherwise all its coherent queries use the original background table. -/
@[expose] noncomputable def keySeedDeviceGame (C : QuantumSigningForger) (s : Level) (base : Xofs)
    (a b n j : ℕ) (planted : Bool) : Game := do
  let seed ← PMF.uniformOfFintype (FixedBytes 32)
  let rows ← PMF.uniformOfFintype (SigningMaskSeeds n)
  let H ← base.uniformPrefixes a b
  let p ← PMF.uniformOfFintype (FixedBytes 96)
  let K ← PMF.uniformOfFintype (FixedBytes 32)
  let device := if planted then H.withKeySeedExpansion s seed (Fin.append p K) else H
  let service := rowSigner (setupOracle H s p) s fun _ => 0
  let guesses ← C.observations device s service rows j
  return guesses.contains (Keccak.bytesToBitsLE K.toList)

/-- Programming the expansion at the hidden input reproduces the original prediction
experiment exactly, including the encoded public key, signing replies and failed setup. -/
theorem keySeedDeviceGame_true (C : QuantumSigningForger) (s : Level) (base : Xofs)
    {a b : ℕ} (ha : 272 ≤ a) (hb : 128 ≤ b) (n j : ℕ) :
    C.keySeedDeviceGame s base a b n j true = C.signingSeedPredictionGame s base a b n j := by
  simp only [keySeedDeviceGame, signingSeedPredictionGame, pmf_norm, ↓reduceIte, fixedPrediction_eq]
  refine congrArg (PMF.bind _) (funext fun seed => congrArg (PMF.bind _) (funext fun rows => ?_))
  let run (H : Xofs) :=
    (C.observations H s (rowSigner H s seed) rows j).map fun guesses =>
      guesses.contains (Keccak.bytesToBitsLE (signingSeedBytes H s seed))
  refine (congrArg (fun f => (base.uniformPrefixes a b).bind f) <| funext fun H => ?_).trans
    (base.uniformPrefixes_withKeySeedExpansion s seed ha hb run)
  refine (congrArg (PMF.uniformOfFintype (FixedBytes 96)).bind <| funext fun p =>
    congrArg (PMF.uniformOfFintype (FixedBytes 32)).bind <| funext fun K => ?_).trans
    (PMF.uniformOfFintype_bind_bind_equiv (Fin.appendEquiv 96 32 (α := Byte))
      fun out => run (H.withKeySeedExpansion s seed out))
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, run, rowSigner_plant, signingSeedBytes,
    Xofs.expandKeySeed_withKeySeedExpansion, FixedBytes.toList, List.ofFn_fin_append]
  rfl

/-- For any fixed public-key hash and measured query address, the two signing-seed candidates match
an independent uniform 32-byte seed with probability at most `2 / 2^256`. -/
theorem prob_signingSeedCandidates_le {C : QuantumSigningForger} (hash : Option (List Byte))
    (addr : Option (Address C)) :
    ((PMF.uniformOfFintype (FixedBytes 32)).map fun K =>
      (signingSeedCandidates (C := C) hash addr).contains (Keccak.bytesToBitsLE K.toList)) true ≤
        2 * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  let bits (K : FixedBytes 32) := Keccak.bytesToBitsLE K.toList
  let matched (candidate : Option (List Bool)) (K : FixedBytes 32) :=
    decide (candidate = some (bits K))
  have one (candidate) :
      ((PMF.uniformOfFintype (FixedBytes 32)).map (matched candidate)) true ≤
        (2 ^ 256 : ℝ≥0∞)⁻¹ :=
    FixedBytes.uniform_test_le (n := 32) fun _ hx _ hy => List.ofFn_inj.mp
      (Keccak.bytesToBitsLE_injective (Option.some.inj
        ((of_decide_eq_true hx).symm.trans (of_decide_eq_true hy))))
  refine (PMF.map_true_le_add _
    (A := matched (hash.map fun tr => Keccak.bytesToBitsLE (tr.take 32)))
    (B := matched (queryKeyPrefix (C := C) addr)) fun K _ h => ?_).trans
    ((add_le_add (one _) (one _)).trans_eq (two_mul _).symm)
  rw [List.contains_iff_mem, signingSeedCandidates, List.mem_append] at h
  simpa only [Option.mem_toList, Option.mem_def, matched, bits, decide_eq_true_eq] using h

/-- With background coherent access, even an adaptive signed execution gives at most two
guesses for an independent uniform 32-byte private signing seed. -/
theorem keySeedDeviceGame_false_le (C : QuantumSigningForger) (s : Level) (base : Xofs)
    (a b n j : ℕ) :
    (Game.succProbability (C.keySeedDeviceGame s base a b n j false) : ℝ) ≤ 2 / 2 ^ 256 := by
  have bound : C.keySeedDeviceGame s base a b n j false true ≤ 2 * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    simp only [keySeedDeviceGame, observations, pmf_norm, Bool.false_eq_true, ↓reduceIte,
      PMF.bind_const]
    iterate 3 refine PMF.bind_apply_le_on_support _ fun _ _ => ?_
    rw [PMF.bind_comm]
    exact PMF.bind_apply_le_on_support _ fun addr _ => prob_signingSeedCandidates_le _ addr
  rw [Game.coe_succProbability, div_eq_mul_inv]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_inv, ENNReal.toReal_pow]
    using ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero)))
      bound

private theorem queriesKeySeed_of_change {C : QuantumSigningForger} (s : Level) (H : Xofs)
    (seed : FixedBytes 32) (out : FixedBytes 128) (addr : Option (Address C))
    (hit : addr.any (fun v => decide ((H.withKeySeedExpansion s seed out).queryTable C.addressBits
      C.responseBytes v ≠ H.queryTable C.addressBits C.responseBytes v)) = true) :
    Xofs.shake256QueryInput addr = some (keySeedInput s seed) := by
  obtain ⟨x, decoded, ne⟩ :=
    Xofs.shake256QueryInput_of_queryTable_ne (H := H.withKeySeedExpansion s seed out)
      (G := H) (fun _ _ => rfl) hit
  exact decoded.trans (congrArg some (by_contra fun miss => ne (by
    simp only [Xofs.withKeySeedExpansion, ExtendableOutput.withPrefixes, ite_eq_right miss])))

/-- At any fixed coherent query address, installing the Algorithm 6 expansion for a uniform hidden
32-byte key seed changes the XOR response with probability at most `2⁻²⁵⁶`. -/
theorem changed_keySeed_le (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (out : FixedBytes 128) (addr : Option (Address C)) :
    ((PMF.uniformOfFintype (FixedBytes 32)).bind fun seed => PMF.pure
      (addr.any fun v => decide ((H.withKeySeedExpansion s seed out).queryTable
        C.addressBits C.responseBytes v ≠ H.queryTable C.addressBits C.responseBytes v))) true ≤
        (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  refine FixedBytes.uniform_test_le (n := 32) fun x hx y hy => ?_
  have eq := Option.some.inj ((queriesKeySeed_of_change (C := C) s _ x _ addr hx).symm.trans
    (queriesKeySeed_of_change (C := C) s _ y _ addr hy))
  exact List.ofFn_inj.mp (List.append_cancel_right (Keccak.bytesToBitsLE_injective eq))

/-- Measure the selected coherent address of the background device. Test whether the XOR
response at that address would change if the 128-byte key expansion were installed. -/
@[expose]
noncomputable def keySeedQueryHit (C : QuantumSigningForger) (s : Level) (base : Xofs)
    (a b n j : ℕ) : Game := do
  let rows ← PMF.uniformOfFintype (SigningMaskSeeds n)
  let H ← base.uniformPrefixes a b
  let p ← PMF.uniformOfFintype (FixedBytes 96)
  let addr ← C.serviceAddress H s (rowSigner (setupOracle H s p) s fun _ => 0) rows j
  let K ← PMF.uniformOfFintype (FixedBytes 32)
  let seed ← PMF.uniformOfFintype (FixedBytes 32)
  return addr.any fun v => decide ((H.withKeySeedExpansion s seed (Fin.append p K)).queryTable
    C.addressBits C.responseBytes v ≠ H.queryTable C.addressBits C.responseBytes v)

/-- At each query of the background device, the probability of detecting the programmed
key-generation response is at most `2⁻²⁵⁶`, including after adaptive signing and measurements. -/
theorem keySeedQueryHit_le (C : QuantumSigningForger) (s : Level) (base : Xofs)
    (a b n j : ℕ) :
    (Game.succProbability (C.keySeedQueryHit s base a b n j) : ℝ) ≤ 1 / 2 ^ 256 := by
  have bound : C.keySeedQueryHit s base a b n j true ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    simp only [keySeedQueryHit, pmf_norm]
    iterate 4 refine PMF.bind_apply_le_on_support _ fun _ _ => ?_
    exact PMF.bind_apply_le_on_support _ fun K _ => changed_keySeed_le C s _ (Fin.append _ K) _
  rw [Game.coe_succProbability, one_div]
  simpa only [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero)) bound

/-- For any retained reference state independent of the hidden 32-byte key-generation seed,
the mean squared displacement of the actual XOR gate when the 128 expansion bytes are
installed is at most `4 / 2^256`. The state and expansion may depend on the entire
background table. The device can request any number of response bytes. -/
theorem mean_keySeedQueryDisturbance_le (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (out : FixedBytes 128) {κ σ : Type} [Fintype κ] [DecidableEq κ]
    (st : DeviceState (C.addressBits + 2 + 8 * C.responseBytes + C.workQubits) κ σ) :
    let A := Fin.castLEEmb (Nat.le_add_right (C.addressBits + 2 + 8 * C.responseBytes) C.workQubits)
    ∑ seed : FixedBytes 32, ((PMF.uniformOfFintype (FixedBytes 32)) seed).toReal *
      xorQueryDisturbance
        ((H.withKeySeedExpansion s seed out).queryTable C.addressBits C.responseBytes)
        (H.queryTable C.addressBits C.responseBytes) A st.density ≤ 4 / 2 ^ 256 := by
  intro A
  rw [div_eq_mul_inv]
  refine mean_xorQueryDisturbance_le _ _ _ A st.isDensityMatrix fun x => ?_
  rw [← PMF.bind_pure_comp]
  simpa only [Option.any_some, Function.comp_def, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero))
      (changed_keySeed_le C s H out (some x))

/-- Apply any binary measurement after the native query, allowing the measurement to depend on
the hidden seed. For a seed-independent input state, the mean square change in the square root
of the acceptance probability is at most `4 / 2^256`. -/
theorem mean_sq_sqrt_keySeedQuery_readout_le (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (out : FixedBytes 128) {κ σ : Type} [Fintype κ] [DecidableEq κ]
    (st : DeviceState (C.addressBits + 2 + 8 * C.responseBytes + C.workQubits) κ σ)
    (M : FixedBytes 32 → POVM Bool
      ((Fin (C.addressBits + 2 + 8 * C.responseBytes + C.workQubits) → Bool) × κ)) :
    let p := fun seed (G : Xofs) => (M seed).densityProb
      (st.instruction (G.queryTable C.addressBits C.responseBytes) .query).density true
    ∑ seed : FixedBytes 32, ((PMF.uniformOfFintype (FixedBytes 32)) seed).toReal *
      (√(p seed (H.withKeySeedExpansion s seed out)) - √(p seed H)) ^ 2 ≤ 4 / 2 ^ 256 := by
  intro p
  exact (st.mean_sq_sqrt_query_readout_sub_le _ M true _ _).trans
    (C.mean_keySeedQueryDisturbance_le s H out st)

end QuantumSigningForger

end Cslib.Crypto.MLDSA.FIPS204
