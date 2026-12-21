/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.AdaptiveKeySeed
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Probability.PMF.UniformExtend
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.UniformEmbedding
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap

/-!
# Private mask expansion in the signed ML-DSA game

[FIPS 204][NISTFIPS204], Algorithms 7 and 34, expand each call's 64-byte mask seed at
two-byte little-endian nonces. Draw the mask seeds and their raw expansion bytes before
the quantum execution, retaining the same SHAKE stream for signing, key generation,
coherent queries and verification. The strong-forgery bound charges for repeated private seeds,
for overlap with the actual key-generation or message-digest reads, and for coherent queries to
the reserved rows. Its reference signer draws the Algorithm 34 expansion bytes privately and
uses the original shared commitment hash throughout the rejection loop.
-/

public section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability Cslib.Quantum ExtendableOutput
open scoped Cslib.Probability.PMF ENNReal

private abbrev MaskInput (n : ℕ) := Fin n × FixedBytes 2

private def maskWord {n : ℕ} (t : Fin n ↪ FixedBytes 64) (p : MaskInput n) : List Bool :=
  Keccak.bytesToBitsLE ((t p.1).toList ++ p.2.toList)

private theorem maskWord_length {n : ℕ} (t : Fin n ↪ FixedBytes 64) (p : MaskInput n) :
    (maskWord t p).length = 528 := by
  simp [maskWord, Keccak.length_bytesToBitsLE, FixedBytes.toList]

private theorem maskWord_injective {n : ℕ} (t : Fin n ↪ FixedBytes 64) :
    Function.Injective (maskWord t) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ eq
  have he := List.append_inj (Keccak.bytesToBitsLE_injective eq) (by simp [FixedBytes.toList])
  exact Prod.ext (t.injective (List.ofFn_inj.mp he.1)) (List.ofFn_inj.mp he.2)

private def maskCells {a b n : ℕ} (ha : 528 ≤ a) (t : Fin n ↪ FixedBytes 64) :
    MaskInput n × Fin b ↪ Xofs.RawWord a × Fin b where
  toFun p := (Xofs.rawWord (maskWord t p.1) ((maskWord_length ..).le.trans ha), p.2)
  inj' := by
    intro p q h
    apply Prod.ext (maskWord_injective t (Xofs.rawWord_inj
      (hx := (maskWord_length t p.1).le.trans ha)
      (hy := (maskWord_length t q.1).le.trans ha) (congrArg Prod.fst h)))
    exact congrArg (fun v : Xofs.RawWord a × Fin b => v.2) h

private noncomputable def maskStreams {a b n : ℕ} (base : Xofs) (ha : 528 ≤ a)
    (t : Fin n ↪ FixedBytes 64) (T₁ T₂ : Xofs.PrefixTable a b)
    (rows : MaskInput n × Fin b → Byte) : Xofs :=
  base.withPrefixTables T₁ (Function.extend (maskCells ha t) rows T₂)

-- At every private seed, the actual SHAKE stream supplies the reserved bytes at every nonce.
private theorem maskStreams_byteAt {a b n : ℕ} (base : Xofs) (ha : 528 ≤ a)
    (t : Fin n ↪ FixedBytes 64) (T₁ T₂ : Xofs.PrefixTable a b) (rows : MaskInput n × Fin b → Byte)
    (slot : MaskInput n) (j : Fin b) :
    byteAt (maskStreams base ha t T₁ T₂ rows).h256 (maskWord t slot) j = rows (slot, j) := by
  rw [maskStreams, Xofs.withPrefixTables, Xofs.byteAt_installPrefixTable,
    dite_eq_left ⟨(maskWord_length t slot).le.trans ha, j.isLt⟩]
  exact (maskCells ha t).injective.extend_apply rows T₂ (slot, j)

private theorem maskStreams_off {a b n : ℕ} (base : Xofs) (ha : 528 ≤ a)
    (t : Fin n ↪ FixedBytes 64) (T₁ T₂ : Xofs.PrefixTable a b) (rows : MaskInput n × Fin b → Byte)
    (x : List Bool) (miss : ∀ p, maskWord t p ≠ x) (k : ℕ) :
    (maskStreams base ha t T₁ T₂ rows).h256.read x k =
      (base.withPrefixTables T₁ T₂).h256.read x k := by
  refine read_eq_of_byteAt_eq fun i _ => ?_
  simp only [maskStreams, Xofs.withPrefixTables, Xofs.byteAt_installPrefixTable]
  split_ifs with h
  · exact Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => miss p.1 <|
      Xofs.rawWord_inj (hx := (maskWord_length ..).le.trans ha) (hy := h.1) (congrArg Prod.fst hp)
  · rfl

private theorem maskStreams_off_length {a b n : ℕ} (base : Xofs) (ha : 528 ≤ a)
    (t : Fin n ↪ FixedBytes 64) (T₁ T₂ : Xofs.PrefixTable a b) (rows : MaskInput n × Fin b → Byte) :
    (maskStreams base ha t T₁ T₂ rows).AgreeOffLength (base.withPrefixTables T₁ T₂) 528 :=
  fun x len => maskStreams_off base ha t T₁ T₂ rows x fun p h => len (h ▸ maskWord_length t p)

-- A fixed raw word can intersect the reserved rows at only one 64-byte seed.
private noncomputable def prefixSeed (x : List Bool) : FixedBytes 64 :=
  open Classical in
  if h : ∃ r : FixedBytes 64, ∃ y, Keccak.bytesToBitsLE r.toList ++ y = x
  then h.choose else 0

private theorem prefixSeed_append (r : FixedBytes 64) (y : List Bool) :
    prefixSeed (Keccak.bytesToBitsLE r.toList ++ y) = r := by
  classical
  have h : ∃ v : FixedBytes 64, ∃ tail, Keccak.bytesToBitsLE v.toList ++ tail =
      Keccak.bytesToBitsLE r.toList ++ y := ⟨r, y, rfl⟩
  rw [prefixSeed, dite_eq_left h]
  exact List.ofFn_inj.mp (Keccak.bytesToBitsLE_injective (List.append_inj
    h.choose_spec.choose_spec (by simp [Keccak.length_bytesToBitsLE, FixedBytes.toList])).1)

private theorem prefixSeed_bytesToBitsLE_append {xs : List Byte} (h : xs.length = 64)
    (y : List Bool) :
    prefixSeed (Keccak.bytesToBitsLE xs ++ y) = prefixSeed (Keccak.bytesToBitsLE xs) := by
  obtain ⟨r, rfl⟩ := FixedBytes.exists_toList h
  rw [prefixSeed_append, ← List.append_nil (Keccak.bytesToBitsLE r.toList), prefixSeed_append]

private theorem maskStreams_off_prefix {a b n : ℕ} (base : Xofs) (ha : 528 ≤ a)
    (t : Fin n ↪ FixedBytes 64) (T₁ T₂ : Xofs.PrefixTable a b) (rows : MaskInput n × Fin b → Byte)
    (x : List Bool) (miss : prefixSeed x ∉ Set.range t) (k : ℕ) :
    (maskStreams base ha t T₁ T₂ rows).h256.read x k =
      (base.withPrefixTables T₁ T₂).h256.read x k :=
  maskStreams_off base ha t T₁ T₂ rows x (fun ⟨i, nonce⟩ eq => miss ⟨i, by
    rw [← eq, show maskWord t (i, nonce) =
        Keccak.bytesToBitsLE (t i).toList ++ Keccak.bytesToBitsLE nonce.toList from
      List.flatMap_append .., prefixSeed_append]⟩) k

private def secretSeed (H : Xofs) (s : Level) (seed : FixedBytes 32) : List Byte :=
  ((H.expandKeySeed s seed).drop 32).take 64

private theorem keyGen_maskStreams {a b n : ℕ} (base : Xofs) (ha : 528 ≤ a)
    (t : Fin n ↪ FixedBytes 64) (T₁ T₂ : Xofs.PrefixTable a b) (rows : MaskInput n × Fin b → Byte)
    (s : Level) (seed : FixedBytes 32)
    (miss : prefixSeed (Keccak.bytesToBitsLE
      (secretSeed (base.withPrefixTables T₁ T₂) s seed)) ∉ Set.range t) :
    (maskStreams base ha t T₁ T₂ rows).keyGen s seed =
      (base.withPrefixTables T₁ T₂).keyGen s seed :=
  Xofs.keyGen_congr_of_reads (H := base.withPrefixTables T₁ T₂)
    (G := maskStreams base ha t T₁ T₂ rows) s seed rfl
    (maskStreams_off_length _ _ _ _ _ _ _ (by rw [length_keySeedInput]; decide) _)
    (fun _ _ => maskStreams_off_prefix _ _ _ _ _ _ _ (by
      rwa [nonceInput,
        show Keccak.bytesToBitsLE (_ ++ _) = Keccak.bytesToBitsLE _ ++ Keccak.bytesToBitsLE _
          from List.flatMap_append ..,
        prefixSeed_bytesToBitsLE_append (by simp [Xofs.expandKeySeed, length_read])]) _)
    (fun _ len => maskStreams_off_length _ _ _ _ _ _ _
      (by rw [Keccak.length_bytesToBitsLE, len]; cases s <;> decide) _)

/-- Nonce-indexed table of `b`-byte raw Algorithm 34 mask-expansion rows. -/
abbrev ExpansionRow (b : ℕ) := FixedBytes 2 → Fin b → Byte

private def slotRow {n b : ℕ} {s : Level} (hb : maskPolyBytes s ≤ b)
    (rows : MaskInput n × Fin b → Byte) (i : Fin n) : ExpansionRow (maskPolyBytes s) :=
  fun suffix j => rows ((i, suffix), j.castLE hb)

private theorem expandMask_maskStreams {a b n : ℕ} (base : Xofs) (ha : 528 ≤ a)
    (s : Level) (hb : maskPolyBytes s ≤ b) (t : Fin n ↪ FixedBytes 64)
    (T₁ T₂ : Xofs.PrefixTable a b) (rows : MaskInput n × Fin b → Byte) (i : Fin n) (counter : ℕ) :
    ringVectorCoeffs ((maskStreams base ha t T₁ T₂ rows).expandMask s (t i).toList counter) =
      ringVectorCoeffs (maskFromRow s (slotRow hb rows i) counter) := by
  refine congrArg (ringVectorCoeffs ∘ expandMaskFrom s counter) (funext fun v => ?_)
  change (maskStreams base ha t T₁ T₂ rows).h256.read _ _ = List.ofFn _
  refine List.ext_getElem (by rw [length_read, List.length_ofFn]) fun j _ hj => ?_
  rw [List.length_ofFn] at hj
  rw [getElem_read _ _ hj, List.getElem_ofFn,
    show Keccak.bytesToBitsLE (nonceInput (t i).toList v) =
      maskWord t (i, nonceSuffix v) by
      simp [nonceInput, maskWord, FixedBytes.toList, List.ofFn_succ]]
  exact maskStreams_byteAt base ha t T₁ T₂ rows (i, nonceSuffix v) ⟨j, hj.trans_le hb⟩

/-- Sign `q` using a caller-supplied Algorithm 34 raw byte row `row` for mask expansion while
retaining `H` for matrix expansion, message representative, commitment hashes, and challenges. -/
@[expose] def Xofs.signWithExpansionRow (H : Xofs) (s : Level) (key : List Byte)
    (q : SigningQuery) (row : ExpansionRow (maskPolyBytes s)) : Option (List Byte) := do
  guard (q.context.length ≤ 255)
  let sk ← decodePrivate s key
  let A ← H.expandA s sk.rho
  let μ := H.representativeFromTr sk.tr (formatMessage q.message q.context)
  H.signingRetries s sk A μ (maskFromRow s row)

private theorem nonce_commitment_ne (s : Level)
    (w : Fin s.params.k → Fin 256 → ℤ) {μ : List Bool} (len : μ.length = 512) :
    (commitmentInput s w μ).length ≠ 528 := by
  rw [commitmentInput_length s w len]
  cases s <;> decide

-- Every commitment and sparse challenge read in an attempt has a different length from
-- the 66-byte nonce input, at each of the three FIPS levels.
private theorem maskStreams_attempt {a b n : ℕ} (base : Xofs) (ha : 528 ≤ a)
    (s : Level) (hb : maskPolyBytes s ≤ b) (t : Fin n ↪ FixedBytes 64)
    (T₁ T₂ : Xofs.PrefixTable a b) (rows : MaskInput n × Fin b → Byte) (sk : PrivateKey s)
    (A : PublicMatrix s) {μ : List Bool} (hμ : μ.length = 512) (i : Fin n) (counter : ℕ) :
    (maskStreams base ha t T₁ T₂ rows).attempt s sk A μ (t i).toList counter =
      (base.withPrefixTables T₁ T₂).attemptWithMask s sk A μ
        (ringVectorCoeffs (maskFromRow s (slotRow hb rows i) counter)) := by
  have raw := maskStreams_off_length base ha t T₁ T₂ rows
  have digest w : (maskStreams base ha t T₁ T₂ rows).commitmentDigest s w μ =
      (base.withPrefixTables T₁ T₂).commitmentDigest s w μ := raw _ (nonce_commitment_ne s w hμ) _
  simp only [Xofs.attempt, expandMask_maskStreams base ha s hb, Xofs.attemptWithMask, digest,
    fun w => Xofs.sampleInBall_of_agreeOffLength raw s
      (d := (base.withPrefixTables T₁ T₂).commitmentDigest s w μ)
      (by rw [length_commitmentDigest]; cases s <;> decide)]

private noncomputable def trSeed (H : Xofs) (keys : Option KeyPair) : FixedBytes 64 :=
  prefixSeed (Keccak.bytesToBitsLE
    ((keys.map fun key => H.h256.readBytes key.publicKey 64).getD []))

private theorem rep_maskStreams {a b n : ℕ} (base : Xofs) (ha : 528 ≤ a)
    (t : Fin n ↪ FixedBytes 64) (T₁ T₂ : Xofs.PrefixTable a b) (rows : MaskInput n × Fin b → Byte)
    (tr : List Byte) (len : tr.length = 64)
    (miss : prefixSeed (Keccak.bytesToBitsLE tr) ∉ Set.range t) (m : List Bool) :
    (maskStreams base ha t T₁ T₂ rows).representativeFromTr tr m =
      (base.withPrefixTables T₁ T₂).representativeFromTr tr m :=
  congrArg Keccak.bytesToBitsLE <| maskStreams_off_prefix _ _ _ _ _ _ _
    (by rwa [representativeInput, prefixSeed_bytesToBitsLE_append len]) _

private theorem sign_maskStreams {a b n : ℕ} (base : Xofs) (ha : 528 ≤ a)
    (s : Level) (hb : maskPolyBytes s ≤ b) (t : Fin n ↪ FixedBytes 64)
    (T₁ T₂ : Xofs.PrefixTable a b) (rows : MaskInput n × Fin b → Byte) {seed : FixedBytes 32}
    {keys : KeyPair} (hk : (base.withPrefixTables T₁ T₂).keyGen s seed = some keys)
    (miss : trSeed (base.withPrefixTables T₁ T₂) (some keys) ∉ Set.range t) (i : Fin n)
    (q : SigningQuery) :
    (maskStreams base ha t T₁ T₂ rows).signWithRow s keys.secretKey q (fun _ => t i) =
      (base.withPrefixTables T₁ T₂).signWithExpansionRow s keys.secretKey q
        (slotRow hb rows i) := by
  obtain ⟨rho, sk, matrix, _, dec, _⟩ := privateKey_of_keyGen hk
  by_cases ctx : q.context.length ≤ 255
  · simp only [Xofs.signWithRow, Xofs.signWithExpansionRow, Xofs.signingRetries,
      ctx, guard, ↓reduceIte,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some, dec, matrix,
      (Xofs.expandA_congr (K := maskStreams base ha t T₁ T₂ rows) (H := base.withPrefixTables T₁ T₂)
        rfl s rho.toList).trans matrix,
      rep_maskStreams base ha t T₁ T₂ rows
        ((base.withPrefixTables T₁ T₂).h256.readBytes keys.publicKey 64)
        ((base.withPrefixTables T₁ T₂).h256.length_read ..) miss
        (formatMessage q.message q.context)]
    exact congrArg (firstAccepted s.params.ℓ · 814 0) (funext fun counter =>
      maskStreams_attempt base ha s hb t T₁ T₂ rows _ sk.A
        (length_messageRepresentative (base.withPrefixTables T₁ T₂) keys.publicKey _) i counter)
  · simp [Xofs.signWithRow, Xofs.signWithExpansionRow, guard, ctx]

private theorem verify_maskStreams {a b n : ℕ} (base : Xofs) (ha : 528 ≤ a)
    (s : Level) (t : Fin n ↪ FixedBytes 64) (T₁ T₂ : Xofs.PrefixTable a b)
    (rows : MaskInput n × Fin b → Byte) {seed : FixedBytes 32} {keys : KeyPair}
    (hk : (base.withPrefixTables T₁ T₂).keyGen s seed = some keys)
    (miss : trSeed (base.withPrefixTables T₁ T₂) (some keys) ∉ Set.range t) (f : Forgery) :
    (maskStreams base ha t T₁ T₂ rows).verify s keys.publicKey f.message f.context f.signature =
      (base.withPrefixTables T₁ T₂).verify s keys.publicKey f.message f.context f.signature := by
  obtain ⟨_, _, _, enc, _, _⟩ := privateKey_of_keyGen hk
  exact Xofs.verify_congr_of_agreeOffLength (G := maskStreams base ha t T₁ T₂ rows)
    (H := base.withPrefixTables T₁ T₂) s keys.publicKey rfl
    (maskStreams_off_length base ha t T₁ T₂ rows)
    (by cases s <;> decide) (nonce_commitment_ne s) (fun m => by
      rw [Xofs.messageRepresentative, Xofs.messageRepresentative,
        show (maskStreams base ha t T₁ T₂ rows).h256.readBytes keys.publicKey 64 =
            (base.withPrefixTables T₁ T₂).h256.readBytes keys.publicKey 64 from
          maskStreams_off_length base ha t T₁ T₂ rows _ (by
            rw [Keccak.length_bytesToBitsLE, enc, length_encodePublic, FixedBytes.length_toList]
            cases s <;> decide) _]
      exact rep_maskStreams base ha t T₁ T₂ rows _
        ((base.withPrefixTables T₁ T₂).h256.length_read ..) miss m) f

private theorem uniform_maskStreams {a b n : ℕ} (base : Xofs) (ha : 528 ≤ a)
    (t : Fin n ↪ FixedBytes 64) {α : Type} (run : Xofs → PMF α) :
    ((PMF.uniformOfFintype (Xofs.PrefixTable a b)).bind fun T₁ =>
      (PMF.uniformOfFintype (Xofs.PrefixTable a b)).bind fun T₂ =>
      (PMF.uniformOfFintype (MaskInput n × Fin b → Byte)).bind fun rows =>
      run (maskStreams base ha t T₁ T₂ rows)) = (base.uniformPrefixes a b).bind run := by
  simp only [Xofs.uniformPrefixes_eq_independentTables, pmf_norm, maskStreams,
    fun T₁ => PMF.uniformOfFintype_bind_bind_extend (maskCells ha t)
      fun T₂ => run (base.withPrefixTables T₁ T₂)]
  exact PMF.bind_comm _ _ _

namespace QuantumSigningForger

private theorem card_maskSeed : Fintype.card (FixedBytes 64) = 2 ^ 512 := by
  simp only [FixedBytes, Fintype.card_fun, Fintype.card_fin, ← pow_mul]

private theorem maskSeedEmbedding {n : ℕ} (h : n ≤ 2 ^ 512) :
    Nonempty (Fin n ↪ FixedBytes 64) :=
  Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, card_maskSeed] using h)

private noncomputable def seedTapeTranscript (C : QuantumSigningForger) (H : Xofs) (s : Level)
    (keys : KeyPair) (tape : List (FixedBytes 64)) : PMF (Forgery × List Forgery) :=
  C.signingTapeTranscript H keys.publicKey
    (fun r q => H.signWithRow s keys.secretKey q (fun _ => r)) tape

private noncomputable def maskTapeScore (C : QuantumSigningForger) (H : Xofs) (s : Level)
    (tape : List (FixedBytes 64)) : Game :=
  (PMF.uniformOfFintype (FixedBytes 32)).bind fun seed =>
    scoreTranscript H s SignedMatrixTrial.newDigestWin (H.keyGen s seed)
      (fun keys => C.seedTapeTranscript H s keys tape)

private noncomputable def expansionTranscript (C : QuantumSigningForger) (device H : Xofs)
    (s : Level) (keys : KeyPair) (tape : List (ExpansionRow (maskPolyBytes s))) :
    PMF (Forgery × List Forgery) :=
  C.signingTapeTranscript device keys.publicKey
    (fun row q => H.signWithExpansionRow s keys.secretKey q row) tape

private noncomputable def expansionScore (C : QuantumSigningForger) (device H : Xofs)
    (s : Level) (seed : FixedBytes 32) (tape : List (ExpansionRow (maskPolyBytes s))) : Game :=
  scoreTranscript H s SignedMatrixTrial.newDigestWin (H.keyGen s seed)
    (fun keys => C.expansionTranscript device H s keys tape)

private def goodForSetup {n : ℕ} (H : Xofs) (s : Level) (seed : FixedBytes 32)
    (t : Fin n ↪ FixedBytes 64) : Prop :=
  prefixSeed (Keccak.bytesToBitsLE (secretSeed H s seed)) ∉ Set.range t ∧
    trSeed H (H.keyGen s seed) ∉ Set.range t

private theorem maskScore_eq {a b n : ℕ} (C : QuantumSigningForger) (s : Level)
    (base : Xofs) (ha : 528 ≤ a) (hb : maskPolyBytes s ≤ b) (hn : C.SigningCallsLe n)
    (t : Fin n ↪ FixedBytes 64) (T₁ T₂ : Xofs.PrefixTable a b) (rows : MaskInput n × Fin b → Byte)
    (seed : FixedBytes 32) (good : goodForSetup (base.withPrefixTables T₁ T₂) s seed t) :
    let G := maskStreams base ha t T₁ T₂ rows
    let H := base.withPrefixTables T₁ T₂
    scoreTranscript G s SignedMatrixTrial.newDigestWin (G.keyGen s seed)
      (fun keys => C.seedTapeTranscript G s keys (List.ofFn t)) =
      C.expansionScore G H s seed (List.ofFn (slotRow hb rows)) := by
  simp only [expansionScore, scoreTranscript, withTrialSetup,
    keyGen_maskStreams base ha t T₁ T₂ rows s seed good.1,
    Xofs.expandA_congr (H := base.withPrefixTables T₁ T₂)
      (K := maskStreams base ha t T₁ T₂ rows) rfl]
  rcases hk : (base.withPrefixTables T₁ T₂).keyGen s seed with _ | keys
  · rfl
  dsimp only
  rcases (base.withPrefixTables T₁ T₂).expandA s (keys.publicKey.take 32) with _ | A
  · rfl
  refine congrArg₂ PMF.map (funext fun ⟨f, log⟩ => by
      simp only [SignedMatrixTrial.newDigestWin, SignedMatrixTrial.wins,
        SignedMatrixTrial.repeatsDigest,
        Xofs.winsForgery, verify_maskStreams base ha s t T₁ T₂ rows hk (hk ▸ good.2)]) ?_
  simpa only [seedTapeTranscript, expansionTranscript, signingTapeTranscript,
    rowCommand, PMF.map_comp,
    Function.comp_def, Width, probOracleSpec] using congrArg (PMF.map fun x => (x.1, x.2.2)) <|
      OracleComp.IsCostBounded.run_interpret_sampleListWhen_congr isSigningCall (hn keys.publicKey)
        (0 : FixedBytes 64) (0 : ExpansionRow (maskPolyBytes s))
        (fun r => C.rowCommand (maskStreams base ha t T₁ T₂ rows) s keys (fun _ => r))
        (fun row => C.signingCommand (maskStreams base ha t T₁ T₂ rows) fun q =>
          (base.withPrefixTables T₁ T₂).signWithExpansionRow s keys.secretKey q row)
        (by rintro (_ | _ | _) h <;> first | contradiction |
          simp only [rowCommand, signingCommand, OracleComp.sumHandler])
        (List.ofFn t) (List.ofFn (slotRow hb rows)) (by simp)
        (List.forall₂_of_length_eq_of_get (by simp) fun j _ _ c _ => by
          rcases c with _ | _ | _ <;> first | contradiction |
            simp only [List.get_ofFn, Fin.cast_mk, rowCommand, signingCommand,
              OracleComp.sumHandler,
              sign_maskStreams base ha s hb t T₁ T₂ rows hk (hk ▸ good.2)]) C.initial

private theorem prob_maskSeed_mem {n : ℕ} [Nonempty (Fin n ↪ FixedBytes 64)] (x : FixedBytes 64) :
    ((PMF.uniformOfFintype (Fin n ↪ FixedBytes 64)).toOuterMeasure
      {t | x ∈ Set.range t}).toReal = n / 2 ^ 512 := by
  simpa only [Fintype.card_fin, card_maskSeed, Nat.cast_pow, Nat.cast_ofNat] using
    prob_uniformOfFintype_embedding_mem_range (ι := Fin n) x

private theorem setup_advantage_le {a b n : ℕ} [Nonempty (Fin n ↪ FixedBytes 64)]
    (C : QuantumSigningForger) (s : Level) (base : Xofs) (ha : 528 ≤ a) (hb : maskPolyBytes s ≤ b)
    (hn : C.SigningCallsLe n) (T₁ T₂ : Xofs.PrefixTable a b) (rows : MaskInput n × Fin b → Byte)
    (seed : FixedBytes 32) :
    let tapes := PMF.uniformOfFintype (Fin n ↪ FixedBytes 64)
    let H := base.withPrefixTables T₁ T₂
    let G := fun t => maskStreams base ha t T₁ T₂ rows
    (Game.advantage (tapes.bind fun t => scoreTranscript (G t) s SignedMatrixTrial.newDigestWin
      ((G t).keyGen s seed) (fun keys => C.seedTapeTranscript (G t) s keys (List.ofFn t)))
      (tapes.bind fun t => C.expansionScore (G t) H s seed
        (List.ofFn (slotRow hb rows))) : ℝ) ≤ 2 * n / 2 ^ 512 := by
  intro tapes H G
  have hcl := Game.closeTo_iff_coe_advantage_le.mp <| Interactive.CloseTo.bind_of_eq_on tapes _ _
    ({t | prefixSeed (Keccak.bytesToBitsLE (secretSeed H s seed)) ∈ Set.range t} ∪
      {t | trSeed H (H.keyGen s seed) ∈ Set.range t})
    fun t _ h => maskScore_eq C s base ha hb hn t T₁ T₂ rows seed ⟨h ∘ Or.inl, h ∘ Or.inr⟩
  ennreal_to_real at hcl
  exact hcl.trans <| (PMF.toOuterMeasure_toReal_le_add tapes (fun _ h => h)).trans_eq <| by
    rw [prob_maskSeed_mem, prob_maskSeed_mem, ← add_div, two_mul]

private noncomputable def addressSeed (C : QuantumSigningForger) (a : Option (Address C)) :
    FixedBytes 64 :=
  prefixSeed ((Xofs.shake256QueryInput a).getD [])

private theorem fixedHit_le {a b n : ℕ} [Nonempty (Fin n ↪ FixedBytes 64)]
    (C : QuantumSigningForger) (base : Xofs) (ha : 528 ≤ a) (T₁ T₂ : Xofs.PrefixTable a b)
    (rows : MaskInput n × Fin b → Byte) (addr : Option (Address C)) :
    let tapes := PMF.uniformOfFintype (Fin n ↪ FixedBytes 64)
    let H := base.withPrefixTables T₁ T₂
    (tapes.bind fun t => PMF.pure (addr.any
      (changed C (maskStreams base ha t T₁ T₂ rows) H))) true ≤ ENNReal.ofReal (n / 2 ^ 512) := by
  intro tapes H
  change (tapes.map _) true ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (tapes.toOuterMeasure.mono fun t ht => ?_).trans
    ((ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity)).mpr
      (prob_maskSeed_mem (addressSeed C addr)).le)
  obtain ⟨x, hx, ne⟩ := Xofs.shake256QueryInput_of_queryTable_ne
    (H := maskStreams base ha t T₁ T₂ rows) (G := H) (fun _ _ => rfl) (ht : addr.any _ = true)
  exact Classical.byContradiction fun miss => ne <| maskStreams_off_prefix base ha t T₁ T₂ rows x
    (by simpa only [Set.mem_ofPred_eq, addressSeed, hx, Option.getD_some] using miss) _

private theorem expansionScore_gap_le {a b n m : ℕ} [Nonempty (Fin n ↪ FixedBytes 64)]
    (C : QuantumSigningForger) (s : Level) (base : Xofs) (ha : 528 ≤ a) (hb : maskPolyBytes s ≤ b)
    (hm : C.XofCallsLe m)
    (T₁ T₂ : Xofs.PrefixTable a b) (rows : MaskInput n × Fin b → Byte) (seed : FixedBytes 32) :
    let H := base.withPrefixTables T₁ T₂
    let G := fun t => maskStreams base ha t T₁ T₂ rows
    let tape := List.ofFn (slotRow hb rows)
    PMF.sqSqrtDiffAt true ((PMF.uniformOfFintype (Fin n ↪ FixedBytes 64)).bind fun t =>
      C.expansionScore (G t) H s seed tape) (C.expansionScore H H s seed tape) ≤
      (2 * m * √(n / 2 ^ 512)) ^ 2 := by
  intro H G tape
  simp only [expansionScore, scoreTranscript, withTrialSetup]
  rcases H.keyGen s seed with _ | keys
  · simp [PMF.sqSqrtDiffAt, sq_nonneg]
  dsimp only
  rcases H.expandA s (keys.publicKey.take 32) with _ | A
  · simp [PMF.sqSqrtDiffAt, sq_nonneg]
  dsimp only
  let sign row q := H.signWithExpansionRow s keys.secretKey q row
  have law (T : Xofs) : (C.expansionTranscript T H s keys tape).map (fun x =>
        SignedMatrixTrial.newDigestWin ⟨H, A, keys.publicKey, x.1, x.2⟩) =
      scored (C.program keys.publicKey) T sign
        (fun f log _ => POVM.const (SignedMatrixTrial.newDigestWin ⟨H, A, keys.publicKey, f, log⟩))
        C.initial.1 C.initial.2 tape := by
    simp only [expansionTranscript, signingTapeTranscript, scored, POVM.measureDensity_const,
      PMF.map_comp, Function.comp_def]
    rfl
  rw [← PMF.bind_const (PMF.uniformOfFintype (Fin n ↪ FixedBytes 64))
    ((C.expansionTranscript H H s keys tape).map _)]
  simp only [law]
  refine ((PMF.sqSqrtDiffAt_bind_le_mul_sum _ true _ _ (Finset.range m) true _ fun t =>
    scored_gap_le (hm keys.publicKey) (G t) H sign _ C.initial.1 C.initial.2 tape).trans <|
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_card_nsmul (Finset.range m) _ (n / 2 ^ 512 : ℝ) fun j _ => by
        ennreal_to_real using hit_mean_le _ G H (C.program keys.publicKey) sign
          C.initial.1 C.initial.2 tape j (fixedHit_le C base ha T₁ T₂ rows))
      (by positivity)).trans_eq ?_
  rw [Finset.card_range, nsmul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    show (2 : ℝ) ^ 2 = 4 by norm_num, sq, ← mul_assoc, ← mul_assoc]

private theorem bind_scoreTranscript {α : Type} (μ : PMF α) (H : Xofs) (s : Level)
    (setup : Option KeyPair) (f : α → KeyPair → PMF (Forgery × List Forgery))
    (g : KeyPair → PMF (Forgery × List Forgery))
    (h : ∀ keys, μ.bind (fun a => f a keys) = g keys) :
    μ.bind (fun a => scoreTranscript H s SignedMatrixTrial.newDigestWin setup (f a)) =
      scoreTranscript H s SignedMatrixTrial.newDigestWin setup g := by
  rcases setup with _ | keys
  · simp [scoreTranscript, withTrialSetup]
  · simp only [scoreTranscript, withTrialSetup]
    cases H.expandA s (keys.publicKey.take 32) <;> simp [← PMF.map_bind, h]

private theorem privateMaskSeedGame_eq_tape (C : QuantumSigningForger) (s : Level)
    (base : Xofs) (a b : ℕ) {n : ℕ} (hn : C.SigningCallsLe n) :
    C.privateMaskSeedGame s base a b =
      (PMF.uniformOfFintype (Fin n → FixedBytes 64)).bind fun t =>
        (base.uniformPrefixes a b).bind fun H => C.maskTapeScore H s (List.ofFn t) := by
  simp only [privateMaskSeedGame, maskTapeScore, pmf_norm]
  symm
  pmf_swap with H seed
  exact bind_scoreTranscript _ H s _ _ _ fun keys =>
    C.uniform_signingTapeTranscript H keys.publicKey
      (fun (r : FixedBytes 64) q => H.signWithRow s keys.secretKey q (fun _ => r)) hn

private noncomputable def expansionSetup {α : Type} {a b n : ℕ}
    (run : Xofs.PrefixTable a b → Xofs.PrefixTable a b →
      (MaskInput n × Fin b → Byte) → FixedBytes 32 → PMF α) :
    PMF α := do
  let T₁ ← PMF.uniformOfFintype (Xofs.PrefixTable a b)
  let T₂ ← PMF.uniformOfFintype (Xofs.PrefixTable a b)
  let rows ← PMF.uniformOfFintype (MaskInput n × Fin b → Byte)
  let seed ← PMF.uniformOfFintype (FixedBytes 32)
  run T₁ T₂ rows seed

/-- Fresh-digest forgery with distinct private mask seeds and independently sampled SHAKE256
rows at those seeds and all two-byte nonces. The keys, actual signer, quantum device and
verifier all use the oracle containing the reserved rows. -/
private noncomputable def maskExpansionGame (C : QuantumSigningForger) (s : Level) (base : Xofs)
    {a b n : ℕ} (ha : 528 ≤ a) (hsize : n ≤ 2 ^ 512) : Game :=
  let _ : Nonempty (Fin n ↪ FixedBytes 64) := maskSeedEmbedding hsize
  expansionSetup (a := a) (b := b) (n := n) fun T₁ T₂ rows seed =>
    (PMF.uniformOfFintype (Fin n ↪ FixedBytes 64)).bind fun t =>
      let G := maskStreams base ha t T₁ T₂ rows
      scoreTranscript G s SignedMatrixTrial.newDigestWin (G.keyGen s seed)
        (fun keys => C.seedTapeTranscript G s keys (List.ofFn t))

/-- Reserving the private mask expansions in the whole shared-XOF forgery game costs at most
the probability of a collision among the 512-bit per-call mask seeds. -/
private theorem advantage_privateMaskSeedGame_maskExpansionGame (C : QuantumSigningForger)
    (s : Level) (base : Xofs) {a b n : ℕ} (ha : 528 ≤ a) (hn : C.SigningCallsLe n)
    (hsize : n ≤ 2 ^ 512) :
    (Game.advantage (C.privateMaskSeedGame s base a b)
        (C.maskExpansionGame s base (b := b) ha hsize) : ℝ) ≤
      ((n * (n - 1) : ℕ) : ℝ) / 2 ^ 513 := by
  let _ := maskSeedEmbedding hsize
  let run (t : Fin n → FixedBytes 64) :=
    (base.uniformPrefixes a b).bind fun H => C.maskTapeScore H s (List.ofFn t)
  rw [Game.advantage_eq_nnDist, coe_nnDist, C.privateMaskSeedGame_eq_tape s base a b hn,
    show C.maskExpansionGame s base (b := b) ha hsize =
        ((PMF.uniformOfFintype (Fin n ↪ FixedBytes 64)).map DFunLike.coe).bind run by
      simp only [maskExpansionGame, expansionSetup, pmf_norm]
      pmf_swap with t
      simp only [run, ← uniform_maskStreams base ha t, maskTapeScore, pmf_norm], dist_comm]
  simpa only [Fintype.card_fin, card_maskSeed, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ'] using
    (PMF.dist_bind_le _ _ run).trans
      (dist_uniform_embedding_to_fun (by simpa only [Fintype.card_fin, card_maskSeed] using hsize))

/-- Signed forgery transcript when each signing call draws a fresh uniform Algorithm 34 raw byte
row privately. -/
@[expose] noncomputable def freshExpansionTranscript (C : QuantumSigningForger) (s : Level)
    (H : Xofs) (keys : KeyPair) : PMF (Forgery × List Forgery) :=
  C.sampledSigningTranscript H keys.publicKey
    (fun row q => H.signWithExpansionRow s keys.secretKey q row)

/-- Fresh-digest forgery when the signer draws the raw Algorithm 34 expansion bytes
independently for each signing call and two-byte nonce, at the width of the parameter set.
All retries use the FIPS decoder and commitment hash. The device and verifier use the same XOFs. -/
@[expose] noncomputable def freshExpansionGame (C : QuantumSigningForger) (s : Level)
    (base : Xofs) (a b : ℕ) : Game := do
  let H ← base.uniformPrefixes a b
  let seed ← PMF.uniformOfFintype (FixedBytes 32)
  scoreTranscript H s SignedMatrixTrial.newDigestWin (H.keyGen s seed)
    (C.freshExpansionTranscript s H)

private def slotRows {n b : ℕ} : (MaskInput n × Fin b → Byte) ≃ (Fin n → ExpansionRow b) where
  toFun f i suffix j := f ((i, suffix), j)
  invFun f p := f p.1.1 p.1.2 p.2
  left_inv _ := rfl
  right_inv _ := rfl

private theorem uniform_expansionTranscript (C : QuantumSigningForger) (s : Level) (H : Xofs)
    {n b : ℕ} (hb : maskPolyBytes s ≤ b) (keys : KeyPair) (hn : C.SigningCallsLe n) :
    ((PMF.uniformOfFintype (MaskInput n × Fin b → Byte)).bind fun rows =>
      C.expansionTranscript H H s keys (List.ofFn (slotRow hb rows))) =
      C.freshExpansionTranscript s H keys := by
  have law := C.uniform_signingTapeTranscript H keys.publicKey
    (fun row q => H.signWithExpansionRow s keys.secretKey q row) hn
  rw [← PMF.uniformOfFintype_map_equiv (slotRows (n := n) (b := maskPolyBytes s)),
    ← PMF.uniformOfFintype_pi_map_comp_embedding (α := Byte)
      ((Function.Embedding.refl (MaskInput n)).prodMap (Fin.castLEEmb hb))] at law
  simpa only [expansionTranscript, freshExpansionTranscript, pmf_norm,
    show ∀ r : MaskInput n × Fin b → Byte,
      slotRows
        (fun v => r (((Function.Embedding.refl (MaskInput n)).prodMap (Fin.castLEEmb hb)) v)) =
        slotRow hb r from fun _ => rfl] using law

private theorem freshExpansionGame_eq_setup (C : QuantumSigningForger) (s : Level)
    (base : Xofs) {a b n : ℕ} (hb : maskPolyBytes s ≤ b) (hn : C.SigningCallsLe n) :
    C.freshExpansionGame s base a b =
      expansionSetup (a := a) (b := b) (n := n) fun T₁ T₂ rows seed =>
        let H := base.withPrefixTables T₁ T₂
        C.expansionScore H H s seed (List.ofFn (slotRow hb rows)) := by
  simp only [freshExpansionGame, expansionSetup, Xofs.uniformPrefixes_eq_independentTables,
    Xofs.withPrefixTables, pmf_norm]
  symm
  rw [PMF.bind_comm]
  pmf_swap with T₂ T₁ seed
  exact bind_scoreTranscript _ _ s _ _ _ fun keys => C.uniform_expansionTranscript s _ hb keys hn

/-- Changing Algorithm 34 from a private seeded SHAKE expansion to independent private rows
for each call costs a coherent-query amplitude loss, two shared-input collision terms, and
the birthday probability of the 512-bit mask seeds. The reference game still computes
commitment digests and sparse challenges using the shared FIPS hash stream. -/
theorem privateMaskSeedGame_le_freshExpansionGame (C : QuantumSigningForger) (s : Level)
    (base : Xofs) {a b n m : ℕ} (ha : 528 ≤ a) (hb : 32 * (s.params.γ₁.log2 + 1) ≤ b)
    (hn : C.SigningCallsLe n) (hm : C.XofCallsLe m) :
    (Game.succProbability (C.privateMaskSeedGame s base a b) : ℝ) ≤
      (√(Game.succProbability (C.freshExpansionGame s base a b) : ℝ) +
        2 * m * √(n / 2 ^ 512)) ^ 2 + 2 * n / 2 ^ 512 +
        ((n * (n - 1) : ℕ) : ℝ) / 2 ^ 513 := by
  by_cases hsize : n ≤ 2 ^ 512
  · let _ := maskSeedEmbedding hsize
    let middle := expansionSetup (n := n) fun (T₁ T₂ : Xofs.PrefixTable a b) rows seed =>
      (PMF.uniformOfFintype (Fin n ↪ FixedBytes 64)).bind fun t =>
        C.expansionScore (maskStreams base ha t T₁ T₂ rows) (base.withPrefixTables T₁ T₂) s seed
          (List.ofFn (slotRow hb rows))
    have root : √(Game.succProbability middle : ℝ) ≤
        √(Game.succProbability (C.freshExpansionGame s base a b) : ℝ) + 2 * m * √(n / 2 ^ 512) := by
      rw [← sub_le_iff_le_add', Game.coe_succProbability, Game.coe_succProbability]
      refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_)
      rw [sq_abs, ← PMF.sqSqrtDiffAt]
      simp only [middle, C.freshExpansionGame_eq_setup (a := a) s base hb hn,
        expansionSetup, PMF.monad_bind_eq_bind]
      iterate 4 refine PMF.sqSqrtDiffAt_bind_le _ true _ _ fun _ => ?_
      exact expansionScore_gap_le C s base ha hb hm ..
    refine (Game.coe_succProbability_le_add_of_advantage_le
      (C.advantage_privateMaskSeedGame_maskExpansionGame s base (b := b) ha hn hsize)).trans
      (add_le_add ((Game.coe_succProbability_le_add_of_advantage_le (g₁ := middle) ?_).trans
        (add_le_add (by simpa only [Real.sq_sqrt (NNReal.coe_nonneg _)] using
          pow_le_pow_left₀ (Real.sqrt_nonneg _) root 2) le_rfl)) le_rfl)
    simp only [middle, maskExpansionGame, expansionSetup, PMF.monad_bind_eq_bind]
    peel_binds T₁ T₂ rows seed
    exact setup_advantage_le C s base ha hb hn T₁ T₂ rows seed
  · exact ((NNReal.coe_le_one.mpr (Game.succProbability_le_one _)).trans <|
      (one_le_div (pow_pos zero_lt_two 512)).mpr (by exact_mod_cast ((le_of_not_ge hsize).trans
        (Nat.le_mul_of_pos_left n two_pos)) : (2 : ℝ) ^ 512 ≤ 2 * n)).trans <|
      (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

/-- Strong-forgery bound for the original finite random-XOF ML-DSA experiment, with both
Algorithm 7's private mask seed and Algorithm 34's secondary expansions removed from the
fresh-digest term. Signing in that term still reads its commitment digest from the shared
oracle and retains all 814 retry attempts. -/
theorem randomPrefixGame_forgery_le_freshExpansionGame (C : QuantumSigningForger) (s : Level)
    (base : Xofs) {a b n m : ℕ} (ha : 1024 ≤ a) (hb : 894 ≤ b)
    (hn : C.SigningCallsLe n) (hm : C.XofCallsLe m) :
    let R := base.uniformPrefixes a b
    let trial := R.bind (C.matrixTrial s)
    let expansion : ℝ := (√(Game.succProbability (C.freshExpansionGame s base a b) : ℝ) +
      2 * m * √(n / 2 ^ 512)) ^ 2 + 2 * n / 2 ^ 512 + ((n * (n - 1) : ℕ) : ℝ) / 2 ^ 513
    let seedLoss : ℝ := 2 * m * √(2 * n / 2 ^ 256) * (√(2 / 2 ^ 256) + m * (2 / 2 ^ 128))
    (Game.succProbability (C.randomPrefixGame s base a b) : ℝ) ≤
      (√(expansion + n / 2 ^ 256) + seedLoss) ^ 2 + ((n * (n - 1) : ℕ) : ℝ) / 2 ^ 257 +
      Game.succProbability (trial.map (·.any SignedMatrixTrial.hashCollision)) +
      Game.succProbability ((PMF.uniformOfFintype (PublicMatrix s)).bind fun A =>
        (R.bind fun H => C.matrixSolver s H A).map fun v => decide (ModuleSIS.IsSolution
          (ModuleSIS.hermiteMatrix A)
          (max (2 * (s.params.γ₁ - s.params.β)) (4 * s.params.γ₂ + 2)) v)) := by
  refine (C.randomPrefixGame_forgery_le_of_query_budget s base ha hb hn hm).trans ?_
  have := C.privateMaskSeedGame_le_freshExpansionGame s base ((by decide : 528 ≤ 1024).trans ha)
    ((by cases s <;> decide : 32 * (s.params.γ₁.log2 + 1) ≤ 894).trans hb) hn hm
  gcongr

end QuantumSigningForger

end Cslib.Crypto.MLDSA.FIPS204
