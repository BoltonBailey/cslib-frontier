/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.SigningHedges
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformExtend
import CslibFrontier.Probability.UniformEmbedding

/-!
# Coupling the mask-seed reads of all signing requests to the shared SHAKE256 oracle

[FIPS 204][NISTFIPS204], Algorithm 6 line 1 derives the 32-byte private signing seed
from a 272-bit input. Algorithm 7 line 7 reads the first 64 bytes from a 1024-bit input
containing that component, a 32-byte hedge and the message representative. For distinct
hedges, all such inputs admit independent 64-byte values in the *same* raw oracle. The
quantum device can query this table before a signing request determines its representative.
-/

public section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability ExtendableOutput

/-- The 64-byte mask seed for each signing slot and each possible 512-bit representative. -/
abbrev SigningMaskSeeds (n : ℕ) := Fin n × BitString 512 → FixedBytes 64

/-- The 32-byte private signing seed `K` extracted from the tail of `Xofs.expandKeySeed`. -/
@[expose] def signingSeedBytes (H : Xofs) (s : Level) (seed : FixedBytes 32) : List Byte :=
  (H.expandKeySeed s seed).drop 96

/-- `signingSeedBytes` always has length 32 bytes. -/
theorem signingSeedBytes_length (H : Xofs) (s : Level) (seed : FixedBytes 32) :
    (signingSeedBytes H s seed).length = 32 := by
  simp [signingSeedBytes, Xofs.expandKeySeed, H.h256.length_read]

private def seedInput {n : ℕ} (key : List Byte) (t : Fin n ↪ FixedBytes 32)
    (p : Fin n × BitString 512) : List Bool :=
  maskSeedInput key (t p.1) (List.ofFn p.2)

private theorem seedInput_length {n : ℕ} {key : List Byte} (hk : key.length = 32)
    (t : Fin n ↪ FixedBytes 32) (p : Fin n × BitString 512) :
    (seedInput key t p).length = 1024 := by
  simp only [seedInput, length_maskSeedInput, hk, List.length_ofFn]

private theorem seedInput_injective {n : ℕ} (key : List Byte) (t : Fin n ↪ FixedBytes 32) :
    Function.Injective (seedInput key t) := fun ⟨_, _⟩ ⟨_, _⟩ h => by
  obtain rfl := t.injective (hedge_eq_of_maskSeedInput_eq h)
  exact Prod.ext rfl (List.ofFn_inj.mp (List.append_cancel_left h))

private abbrev SeedCell (n : ℕ) := (Fin n × BitString 512) × Fin 64

private abbrev seedBytes (n : ℕ) := (Equiv.curry (Fin n × BitString 512) (Fin 64) Byte).symm

private def seedCells {n a b : ℕ} (t : Fin n ↪ FixedBytes 32) (key : List Byte)
    (hk : key.length = 32) (ha : 1024 ≤ a) (hb : 64 ≤ b) :
    SeedCell n ↪ Xofs.RawWord a × Fin b where
  toFun p := (Xofs.rawWord (seedInput key t p.1) ((seedInput_length hk t p.1).le.trans ha),
    Fin.castLE hb p.2)
  inj' := by
    rintro p q eq
    have he := Xofs.rawWord_inj (hx := (seedInput_length hk t p.1).le.trans ha)
      (hy := (seedInput_length hk t q.1).le.trans ha) (congrArg Prod.fst eq)
    exact Prod.ext (seedInput_injective key t he) (Fin.ext (congrArg (fun z => z.2.val) eq))

private theorem seedCells_eq {a b n : ℕ} (t : Fin n ↪ FixedBytes 32) (ha : 1024 ≤ a)
    (hb : 64 ≤ b) {k l : List Byte} {hk : k.length = 32} {hl : l.length = 32} (h : k = l) :
    seedCells t k hk ha hb = seedCells t l hl ha hb := by subst l; rfl

/-- Two joint raw XOF pairs. The background supplies the ordinary byte table. The shared pair
uses the supplied mask seeds at the selected Algorithm 7 addresses. -/
structure SigningMaskSeedOracles where
  /-- The pair before installing the selected seed values. -/
  background : Xofs
  /-- The pair exposed to both the forger and the honest algorithms in the exact coupling. -/
  shared : Xofs

/-- Install independent finite prefix tables on both SHAKE128 and SHAKE256 of `base`. -/
@[expose] def Xofs.withPrefixTables {a b : ℕ} (base : Xofs)
    (T₁ T₂ : Xofs.PrefixTable a b) : Xofs :=
  ⟨Xofs.installPrefixTable base.h128 T₁, Xofs.installPrefixTable base.h256 T₂⟩

private noncomputable def coupled {a b n : ℕ} (base : Xofs) (s : Level) (seed : FixedBytes 32)
    (t : Fin n ↪ FixedBytes 32) (ha : 1024 ≤ a) (hb : 64 ≤ b) (r : SeedCell n → Byte)
    (T₁ T₂ : Xofs.PrefixTable a b) : SigningMaskSeedOracles :=
  let H := base.withPrefixTables T₁ T₂
  let e := seedCells t (signingSeedBytes H s seed) (signingSeedBytes_length H s seed) ha hb
  ⟨H, base.withPrefixTables T₁ (Function.extend e r T₂)⟩

/-- Sample raw SHAKE tables, derive the private key component at the Algorithm 6 input, then
install the supplied 64-byte values for every slot and every possible message representative.
The experiment retains both the background oracle and the shared signing oracle. -/
noncomputable def Xofs.sampleSigningMaskSeeds (base : Xofs) (s : Level) (seed : FixedBytes 32)
    {a b n : ℕ} (t : Fin n ↪ FixedBytes 32) (ha : 1024 ≤ a) (hb : 64 ≤ b)
    (rows : SigningMaskSeeds n) : PMF SigningMaskSeedOracles := do
  let T₁ ← PMF.uniformOfFintype (Xofs.PrefixTable a b)
  let T₂ ← PMF.uniformOfFintype (Xofs.PrefixTable a b)
  return coupled base s seed t ha hb (seedBytes n rows) T₁ T₂

private theorem h256_withPrefixTables {a b : ℕ} (base : Xofs) (T₁ T₂ : Xofs.PrefixTable a b) :
    (base.withPrefixTables T₁ T₂).h256 = Xofs.installPrefixTable base.h256 T₂ := rfl

private theorem extend_seedCells_off {a b n : ℕ} (t : Fin n ↪ FixedBytes 32) (key : List Byte)
    (hk : key.length = 32) (ha : 1024 ≤ a) (hb : 64 ≤ b) (r : SeedCell n → Byte)
    (T₂ : Xofs.PrefixTable a b) (x : List Bool) (i : ℕ) (hx : x.length ≤ a) (hi : i < b)
    (miss : 64 ≤ i ∨ ∀ p, seedInput key t p ≠ x) :
    Function.extend (seedCells t key hk ha hb) r T₂ (Xofs.rawWord x hx, ⟨i, hi⟩) =
      T₂ (Xofs.rawWord x hx, ⟨i, hi⟩) := by
  apply Function.extend_apply'
  rintro ⟨p, hp⟩
  rcases miss with offset | raw
  · exact Nat.not_lt_of_ge offset ((congrArg (fun z => z.2.val) hp : p.2.val = i) ▸ p.2.isLt)
  · exact raw p.1 (Xofs.rawWord_inj (hx := (seedInput_length hk t p.1).le.trans ha)
      (hy := hx) (congrArg Prod.fst hp))

private theorem coupled_off {a b n : ℕ} (base : Xofs) (s : Level) (seed : FixedBytes 32)
    (t : Fin n ↪ FixedBytes 32) (ha : 1024 ≤ a) (hb : 64 ≤ b) (r : SeedCell n → Byte)
    (T₁ T₂ : Xofs.PrefixTable a b) (x : List Bool) (i : ℕ)
    (miss : 64 ≤ i ∨
      ∀ p, seedInput (signingSeedBytes (base.withPrefixTables T₁ T₂) s seed) t p ≠ x) :
    let pair := coupled base s seed t ha hb r T₁ T₂
    pair.shared.h256.byteAt x i = pair.background.h256.byteAt x i := by
  dsimp only [coupled]
  rw [h256_withPrefixTables, h256_withPrefixTables]
  simp only [Xofs.byteAt_installPrefixTable]
  split_ifs with inside
  · exact extend_seedCells_off t _ _ ha hb r T₂ x i inside.1 inside.2 miss
  · rfl

private theorem coupled_key {a b n : ℕ} (base : Xofs) (s : Level) (seed : FixedBytes 32)
    (t : Fin n ↪ FixedBytes 32) (ha : 1024 ≤ a) (hb : 64 ≤ b) (r : SeedCell n → Byte)
    (T₁ T₂ : Xofs.PrefixTable a b) :
    let pair := coupled base s seed t ha hb r T₁ T₂
    pair.shared.expandKeySeed s seed = pair.background.expandKeySeed s seed := by
  refine read_eq_of_byteAt_eq fun i _ => coupled_off _ _ _ _ _ _ _ _ _ _ _ (.inr fun p eq => ?_)
  have he := congrArg List.length eq
  rw [seedInput_length (signingSeedBytes_length ..), length_keySeedInput] at he
  omega

/-- Algorithm 7 reads exactly the assigned mask seed at each programmed address. The private
key component in that address is derived on the shared XOF through Algorithm 6. -/
theorem read_of_mem_sampleSigningMaskSeeds {base : Xofs} {s : Level} {seed : FixedBytes 32}
    {a b n : ℕ} {t : Fin n ↪ FixedBytes 32} {ha : 1024 ≤ a} {hb : 64 ≤ b}
    {rows : SigningMaskSeeds n} {pair : SigningMaskSeedOracles}
    (h : pair ∈ (base.sampleSigningMaskSeeds s seed t ha hb rows).support)
    (i : Fin n) (μ : BitString 512) :
    pair.shared.h256.read (maskSeedInput ((pair.shared.expandKeySeed s seed).drop 96)
      (t i) (List.ofFn μ)) 64 = (rows (i, μ)).toList := by
  simp only [Xofs.sampleSigningMaskSeeds, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨T₁, -, T₂, -, rfl⟩ := h
  rw [coupled_key]
  let key := signingSeedBytes (base.withPrefixTables T₁ T₂) s seed
  let x := seedInput key t (i, μ)
  let e := seedCells t key (signingSeedBytes_length ..) ha hb
  let G := Xofs.installPrefixTable base.h256 (Function.extend e (seedBytes n rows) T₂)
  rw [show (coupled ..).shared.h256 = G from rfl,
    show maskSeedInput (((coupled ..).background.expandKeySeed s seed).drop 96) (t i)
      (List.ofFn μ) = x from rfl]
  refine List.ext_getElem (by rw [G.length_read, FixedBytes.length_toList]) fun j hj _ => ?_
  have small : j < 64 := hj.trans_le (G.length_read ..).le
  have hx : x.length ≤ a := (seedInput_length (signingSeedBytes_length ..) ..).le.trans ha
  have loc : e ((i, μ), ⟨j, small⟩) = (Xofs.rawWord x hx, ⟨j, small.trans_le hb⟩) := rfl
  rw [getElem_read _ _ small]
  simp only [G, Xofs.byteAt_installPrefixTable, dite_eq_left (And.intro hx (small.trans_le hb)),
    ← loc, e.injective.extend_apply, FixedBytes.toList, List.getElem_ofFn]
  rfl

/-- Exactly where the coherent oracles can differ: SHAKE128 agrees everywhere, and SHAKE256
agrees after byte 63 and at every other raw input. The key in the selected addresses can be
read from the background oracle before installing the rows. -/
theorem agree_off_sampleSigningMaskSeeds {base : Xofs} {s : Level} {seed : FixedBytes 32}
    {a b n : ℕ} {t : Fin n ↪ FixedBytes 32} {ha : 1024 ≤ a} {hb : 64 ≤ b}
    {rows : SigningMaskSeeds n} {pair : SigningMaskSeedOracles}
    (h : pair ∈ (base.sampleSigningMaskSeeds s seed t ha hb rows).support) :
    pair.shared.h128 = pair.background.h128 ∧ ∀ x j,
      (64 ≤ j ∨ ∀ (i : Fin n) (μ : BitString 512),
        maskSeedInput ((pair.background.expandKeySeed s seed).drop 96) (t i) (List.ofFn μ) ≠ x) →
      pair.shared.h256.byteAt x j = pair.background.h256.byteAt x j := by
  simp only [Xofs.sampleSigningMaskSeeds, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨T₁, -, T₂, -, rfl⟩ := h
  refine ⟨rfl, fun x j miss => coupled_off _ _ _ _ _ _ _ _ _ _ _ ?_⟩
  exact miss.imp_right fun m p => m p.1 p.2

/-- Every SHAKE256 input of length different from 1024 bits agrees between the shared and
background oracles of `sampleSigningMaskSeeds`. -/
theorem read_ne_maskSeed_length {base : Xofs} {s : Level} {seed : FixedBytes 32}
    {a b n : ℕ} {t : Fin n ↪ FixedBytes 32} {ha : 1024 ≤ a} {hb : 64 ≤ b}
    {rows : SigningMaskSeeds n} {pair : SigningMaskSeedOracles}
    (h : pair ∈ (base.sampleSigningMaskSeeds s seed t ha hb rows).support)
    (x : List Bool) (hx : x.length ≠ 1024) (k : ℕ) :
    pair.shared.h256.read x k = pair.background.h256.read x k :=
  read_eq_of_byteAt_eq fun _ _ => (agree_off_sampleSigningMaskSeeds h).2 _ _
    (.inr fun _ _ eq => hx (by
      rw [← eq, length_maskSeedInput, List.length_ofFn,
        show ((pair.background.expandKeySeed s seed).drop 96).length = 32 from
          signingSeedBytes_length ..]))

/-- The original and the shared oracles produce identical FIPS key bytes, including on
key-generation failures. The setup seed here can be chosen independently of the one used to
locate the installed rows. -/
theorem keyGen_eq_of_mem_sampleSigningMaskSeeds {base : Xofs} {s : Level} {seed : FixedBytes 32}
    {a b n : ℕ} {t : Fin n ↪ FixedBytes 32} {ha : 1024 ≤ a} {hb : 64 ≤ b}
    {rows : SigningMaskSeeds n} {pair : SigningMaskSeedOracles}
    (h : pair ∈ (base.sampleSigningMaskSeeds s seed t ha hb rows).support)
    (level : Level) (setup : FixedBytes 32) :
    pair.shared.keyGen level setup = pair.background.keyGen level setup := by
  have bytes (x : List Byte) (k : ℕ) (hx : x.length ≠ 128) :
      pair.shared.h256.readBytes x k = pair.background.h256.readBytes x k :=
    read_ne_maskSeed_length h _ (by have := Keccak.length_bytesToBitsLE x; omega) k
  exact Xofs.keyGen_congr_of_reads level setup (agree_off_sampleSigningMaskSeeds h).1
    (bytes _ _ (by simp [FixedBytes.toList]))
    (fun _ _ => bytes _ _
      (by simp [nonceInput, Xofs.expandKeySeed, pair.background.h256.length_read]))
    fun x hx => bytes _ _ (ne_of_eq_of_ne hx (by cases level <;> decide))

/-- The 64-byte public-key hash of a generated key agrees between the shared and background
oracles of `sampleSigningMaskSeeds`. -/
theorem publicKeyHash_eq_of_mem_sampleSigningMaskSeeds
    {base : Xofs} {s : Level} {seed : FixedBytes 32} {a b n : ℕ} {t : Fin n ↪ FixedBytes 32}
    {ha : 1024 ≤ a} {hb : 64 ≤ b} {rows : SigningMaskSeeds n} {p : SigningMaskSeedOracles}
    (hp : p ∈ (base.sampleSigningMaskSeeds s seed t ha hb rows).support)
    {keys : KeyPair} (hg : p.background.keyGen s seed = some keys) :
    p.shared.h256.readBytes keys.publicKey 64 = p.background.h256.readBytes keys.publicKey 64 := by
  have shared := (keyGen_eq_of_mem_sampleSigningMaskSeeds hp s seed).trans hg
  obtain ⟨_, _, _, _, dec, _⟩ := privateKey_of_keyGen shared
  obtain ⟨_, _, _, _, dbg, _⟩ := privateKey_of_keyGen hg
  exact congrArg PrivateKey.tr (Option.some.inj (dec.symm.trans dbg))

private theorem sample_streams (base : Xofs) (a b : ℕ) :
    ((PMF.uniformOfFintype (Xofs.PrefixTable a b)).bind fun T₁ =>
      (PMF.uniformOfFintype (Xofs.PrefixTable a b)).map (base.withPrefixTables T₁)) =
      base.uniformPrefixes a b := by
  rw [Xofs.uniformPrefixes_eq_independentTables]
  exact PMF.bind_comm _ _ _

/-- For each supplied seed table, the background oracle is still the original random XOF pair. -/
theorem Xofs.background_sampleSigningMaskSeeds (base : Xofs) (s : Level) (seed : FixedBytes 32)
    {a b n : ℕ} (t : Fin n ↪ FixedBytes 32) (ha : 1024 ≤ a) (hb : 64 ≤ b)
    (rows : SigningMaskSeeds n) :
    (base.sampleSigningMaskSeeds s seed t ha hb rows).map SigningMaskSeedOracles.background =
      base.uniformPrefixes a b := by
  simp only [← sample_streams, sampleSigningMaskSeeds, pmf_norm]
  rfl

/-- Resampling all selected Algorithm 7 seeds at once preserves the law of the complete
shared raw oracle for each fixed key-generation seed and each fixed injective hedge tape. -/
theorem Xofs.uniform_shared_sampleSigningMaskSeeds (base : Xofs) (s : Level) (seed : FixedBytes 32)
    {a b n : ℕ} (t : Fin n ↪ FixedBytes 32) (ha : 1024 ≤ a) (hb : 64 ≤ b) :
    ((PMF.uniformOfFintype (SigningMaskSeeds n)).bind fun rows =>
      (base.sampleSigningMaskSeeds s seed t ha hb rows).map SigningMaskSeedOracles.shared) =
      base.uniformPrefixes a b := by
  rw [← sample_streams]
  simp only [sampleSigningMaskSeeds, pmf_norm]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun T₁ => ?_)
  let e (T₂ : Xofs.PrefixTable a b) :=
    seedCells t (signingSeedBytes (base.withPrefixTables T₁ T₂) s seed)
      (signingSeedBytes_length ..) ha hb
  have stable (f : Xofs.PrefixTable a b) (r : SeedCell n → Byte) :
      e (Function.extend (e f) r f) = e f :=
    seedCells_eq t ha hb (congrArg (List.drop 96) (coupled_key base s seed t ha hb r T₁ f))
  have law := PMF.uniformOfFintype_bind_bind_adaptiveExtend e stable
    fun f => PMF.pure (base.withPrefixTables T₁ f)
  rw [← PMF.uniformOfFintype_map_equiv (seedBytes n)] at law
  simp only [PMF.bind_map, Function.comp_def] at law
  exact (PMF.bind_comm ..).trans law

/-- A changed representative identifies both halves of the public-key hash as the private
signing seed `K` followed by one of the selected hedges. -/
theorem seed_hedge_of_representative_ne {base : Xofs} {s : Level} {seed : FixedBytes 32}
    {a b n : ℕ} {t : Fin n ↪ FixedBytes 32} {ha : 1024 ≤ a} {hb : 64 ≤ b}
    {rows : SigningMaskSeeds n} {pair : SigningMaskSeedOracles}
    (hp : pair ∈ (base.sampleSigningMaskSeeds s seed t ha hb rows).support)
    (tr : List Byte) (ht : tr.length = 64) (formatted : List Bool)
    (hne : pair.shared.representativeFromTr tr formatted ≠
      pair.background.representativeFromTr tr formatted) :
    ∃ i, tr = (pair.background.expandKeySeed s seed).drop 96 ++ (t i).toList := by
  by_contra! miss
  exact hne (congrArg Keccak.bytesToBitsLE (read_eq_of_byteAt_eq fun _ _ =>
    (agree_off_sampleSigningMaskSeeds hp).2 _ _ (.inr fun i _ eq => miss i
      (Keccak.bytesToBitsLE_injective (List.append_inj eq (by
        rw [Keccak.length_bytesToBitsLE, Keccak.length_bytesToBitsLE, List.length_append,
          FixedBytes.length_toList, ht,
          show ((pair.background.expandKeySeed s seed).drop 96).length = 32 from
            signingSeedBytes_length ..])).1).symm)))

/-- For each setup seed and supplied table of mask seeds, with a uniformly drawn injective
hedge tape, the chance that installing the mask seeds changes the message representative for
*any* formatted input under the generated key is at most `n / 2^256`. This covers messages
chosen after any number of signing replies or measurements. -/
theorem Xofs.prob_representative_ne_sampleSigningMaskSeeds (base : Xofs) (s : Level)
    (seed : FixedBytes 32) {a b n : ℕ} (ha : 1024 ≤ a) (hb : 64 ≤ b)
    (hn : n ≤ 2 ^ 256) (rows : SigningMaskSeeds n) :
    letI : Nonempty (Fin n ↪ FixedBytes 32) := QuantumSigningForger.hedgeEmbedding_nonempty hn
    (((PMF.uniformOfFintype (Fin n ↪ FixedBytes 32)).bind fun t =>
      base.sampleSigningMaskSeeds s seed t ha hb rows).toOuterMeasure
        {pair | ∃ keys, pair.background.keyGen s seed = some keys ∧ ∃ formatted,
          pair.shared.messageRepresentative keys.publicKey formatted ≠
            pair.background.messageRepresentative keys.publicKey formatted}).toReal ≤
      (n : ℝ) / 2 ^ 256 := by
  classical
  let _ : Nonempty (Fin n ↪ FixedBytes 32) := QuantumSigningForger.hedgeEmbedding_nonempty hn
  let tapes := PMF.uniformOfFintype (Fin n ↪ FixedBytes 32)
  let hit (H : Xofs) (t : Fin n ↪ FixedBytes 32) := ∃ keys, H.keyGen s seed = some keys ∧
    ∃ i, (t i).toList = (H.h256.readBytes keys.publicKey 64).drop 32
  rw [← PMF.bind_pure_decide_apply_true, PMF.bind_bind]
  apply (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).mp
  refine le_trans (b := (tapes.bind fun t => (base.uniformPrefixes a b).bind fun H =>
      PMF.pure (decide (hit H t))) true) (PMF.bind_apply_mono_on_support _ _ fun t _ => ?_) ?_
  · rw [← base.background_sampleSigningMaskSeeds s seed t ha hb rows, PMF.bind_map]
    refine PMF.map_true_mono _ fun p hp hbad => decide_eq_true ?_
    obtain ⟨keys, hg, formatted, ne⟩ := of_decide_eq_true hbad
    rw [Xofs.messageRepresentative, publicKeyHash_eq_of_mem_sampleSigningMaskSeeds hp hg] at ne
    obtain ⟨i, eq⟩ := seed_hedge_of_representative_ne hp _ (p.background.h256.length_read ..) _ ne
    refine ⟨keys, hg, i, ?_⟩
    rw [ExtendableOutput.readBytes, eq]
    exact (List.drop_left' (signingSeedBytes_length p.background s seed)).symm
  · rw [PMF.bind_comm]
    refine PMF.bind_apply_le_on_support _ fun H _ => ?_
    change (tapes.bind fun t => PMF.pure (decide (hit H t))) true ≤ _
    rw [PMF.bind_pure_decide_apply_true]
    cases hg : H.keyGen s seed with
    | none => simp [hit, hg]
    | some keys =>
      obtain ⟨target, htarget⟩ := FixedBytes.exists_toList
        (show ((H.h256.readBytes keys.publicKey 64).drop 32).length = 32 by
          rw [List.length_drop, ExtendableOutput.readBytes, H.h256.length_read])
      have eq : {t | hit H t} = {t : Fin n ↪ FixedBytes 32 | target ∈ Set.range t} := by
        ext t
        simp only [Set.mem_ofPred_eq, hit, hg, Option.some.injEq, exists_eq_left',
          Set.mem_range, ← htarget, FixedBytes.toList, List.ofFn_inj]
      rw [eq, ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity),
        prob_uniformOfFintype_embedding_mem_range]
      simp only [Fintype.card_fin, FixedBytes.card, Nat.cast_pow, Nat.cast_ofNat, le_refl]

namespace QuantumSigningForger

/-- Sample a uniform injective hedge tape, key seed, mask-seed rows, and coupled oracle pair,
and feed them to `run`. -/
@[expose] noncomputable def withMaskSeedOracles {α : Type} (s : Level) (base : Xofs) {a b n : ℕ}
    (ha : 1024 ≤ a) (hb : 64 ≤ b) (hsize : n ≤ 2 ^ 256)
    (run : (Fin n ↪ FixedBytes 32) → FixedBytes 32 → SigningMaskSeedOracles → PMF α) : PMF α :=
  let _ : Nonempty (Fin n ↪ FixedBytes 32) := hedgeEmbedding_nonempty hsize
  do
    let t ← PMF.uniformOfFintype (Fin n ↪ FixedBytes 32)
    let seed ← PMF.uniformOfFintype (FixedBytes 32)
    let rows ← PMF.uniformOfFintype (SigningMaskSeeds n)
    let pair ← base.sampleSigningMaskSeeds s seed t ha hb rows
    run t seed pair

/-- The two mask-seed experiments for the signed-game comparison. Key generation uses the
background table, and the signer and scorer use the shared table. With `deviceSeesRows = true`
the device reads the shared table. With `false` it reads the background throughout its execution.
The same setup seed and tape determine the installed addresses and the actual signing run. -/
@[expose] noncomputable def maskSeedGame (C : QuantumSigningForger) (s : Level) (base : Xofs)
    {a b n : ℕ} (ha : 1024 ≤ a) (hb : 64 ≤ b)
    (hsize : n ≤ 2 ^ 256) (deviceSeesRows : Bool) (score : SignedMatrixTrial s → Bool) : Game :=
  withMaskSeedOracles s base ha hb hsize fun t seed pair =>
    C.scoreWithSetup s (if deviceSeesRows then pair.shared else pair.background)
      pair.shared (pair.background.keyGen s seed) (List.ofFn t) score

/-- Installing all mask-seed rows before the adaptive quantum interaction preserves the entire
signed-trial event law of the distinct-hedge game. This is the shared-device side of the
comparison with a background-only device. -/
theorem shared_maskSeedGame_eq_distinctHedgeGame (C : QuantumSigningForger) (s : Level)
    (base : Xofs) {a b n : ℕ} (ha : 1024 ≤ a) (hb : 64 ≤ b)
    (hsize : n ≤ 2 ^ 256) (score : SignedMatrixTrial s → Bool) :
    C.maskSeedGame s base ha hb hsize true score =
      C.distinctHedgeGame s base a b n hsize score := by
  simp only [maskSeedGame, withMaskSeedOracles, distinctHedgeGame, fixedHedgeGame, pmf_norm,
    ↓reduceIte]
  refine congrArg (PMF.bind _) (funext fun t =>
    (PMF.bind_comm (base.uniformPrefixes a b) _ _).symm ▸
      congrArg (PMF.bind _) (funext fun seed => ?_))
  have law := congrArg (PMF.bind · fun H =>
    C.scoreWithSetup s H H (H.keyGen s seed) (List.ofFn t) score)
    (base.uniform_shared_sampleSigningMaskSeeds s seed t ha hb)
  simp only [pmf_norm] at law
  exact (congrArg _ (funext fun _ => PMF.bind_congr_on_support _ _ _ fun _ hp => by
    rw [keyGen_eq_of_mem_sampleSigningMaskSeeds hp s seed])).trans law

end QuantumSigningForger

end Cslib.Crypto.MLDSA.FIPS204
