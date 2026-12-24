/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204.Encoding
import Batteries.Data.Vector.Lemmas

/-!
# ML-DSA SHAKE expansion, key generation, and challenge sampling (FIPS 204)

Defines the FIPS 204 rejection-sampling and expansion routines with Appendix C byte limits:
matrix expansion (Algorithms 14, 30, 32), secret-vector expansion (Algorithms 15, 31, 33),
seeded key generation (Algorithm 6), and sparse challenge sampling (Algorithm 29) ([NISTFIPS204]).

## Main definitions

* `Cslib.Crypto.MLDSA.FIPS204.nttCandidate`, `rejNTTCoefficients`, `asPoly`, `rejNTTPoly`,
  `bitRev8`, `fromNTT`, `Xofs.expandA`, `expandA`: matrix expansion from SHAKE128 in coefficient
  form.
* `Cslib.Crypto.MLDSA.FIPS204.boundedCoeff`, `nonceSuffix`, `nonceInput`, `rejBoundedPoly`,
  `Xofs.secretPoly`: bounded secret-coefficient rejection sampling from SHAKE256.
* `Cslib.Crypto.MLDSA.FIPS204.keySeedInput`, `Xofs.expandKeySeed`, `Xofs.expandS`, `Xofs.keyGen`,
  `keyGen`, `keyGenPublic`: Algorithm 6 seeded key generation.
* `Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.Trace`, `ChallengeRow.parse`, `signedTail`,
  `sampleInBallBytes`, `Xofs.sampleInBall`, `sampleInBall`: Algorithm 29 Fisher–Yates shuffle
  with explicit rejection traces.

## Main results

* `Cslib.Crypto.MLDSA.FIPS204.rejNTTPoly_eq_some_iff`: exact stream-order characterization of
  Algorithm 30.
* `Cslib.Crypto.MLDSA.FIPS204.Xofs.keyGen_congr_of_reads`, `Xofs.keyGen_congr_off_digest`:
  oracle-congruence lemmas isolating the SHAKE reads made by Algorithm 6.
* `Cslib.Crypto.MLDSA.FIPS204.publicSeed_of_keyGen`, `privateKey_of_keyGen`: structural
  recovery of the matrix seed, short secret/error vectors, and decoded private key from a
  successful key generation.
* `Cslib.Crypto.MLDSA.FIPS204.inBall_signedTail`, `inBall_of_sampleInBallBytes`,
  `inBall_of_sampleInBall`: every accepted Algorithm 29 output lies in `InBall s.params.τ`.

## Implementation notes

`Xofs.expandA` applies `fromNTT` immediately after `rejNTTPoly` so all downstream algebraic
statements work in coefficient form. `ChallengeRow.Trace` retains rejected bytes and the
unconsumed tail so later QROM/ROM programming modules can invert and reprogram challenge rows
without re-parsing SHAKE256 streams.

## References

* [NIST FIPS 204, *Module-Lattice-Based Digital Signature Standard*][NISTFIPS204],
  §2.5, §7.5, Algorithms 6, 14, 15, 29–33, Appendix C Table 3.
-/

public section

namespace Cslib.Crypto.MLDSA.FIPS204

/-! ### Matrix expansion (Algorithms 30 and 32) -/

/-- FIPS 204 Algorithm 14 reads the low 23 bits of three little-endian bytes. -/
@[expose] def nttCandidate (a b c : Byte) : ℕ :=
  a.val + 256 * b.val + 65536 * (c.val % 128)

/-- The successive accepted coefficients of Algorithm 30 on a finite XOF prefix. -/
@[expose] def rejNTTCoefficients : List Byte → List (ZMod 8380417)
  | a :: b :: c :: rest =>
    let x := nttCandidate a b c
    if x < 8380417 then (x : ZMod 8380417) :: rejNTTCoefficients rest else rejNTTCoefficients rest
  | _ => []

/-- Package the first 256 accepted coefficients into a polynomial, failing if fewer exist. -/
@[expose] def asPoly (coeffs : List (ZMod 8380417)) : Option Poly :=
  let a := coeffs.toArray
  if a.size < 256 then none else some (fun j => a[j.val]!)

/-- Algorithm 30 on a finite SHAKE128 stream, failing if it supplies fewer than 256
accepted coefficients. The result is still in NTT order. -/
@[expose] def rejNTTPoly (bytes : List Byte) : Option Poly :=
  asPoly (rejNTTCoefficients bytes)

/-- Exhaustion occurs exactly when fewer than 256 coefficients were accepted. -/
theorem rejNTTPoly_eq_none_iff (bytes : List Byte) :
    rejNTTPoly bytes = none ↔ (rejNTTCoefficients bytes).length < 256 := by
  simp [rejNTTPoly, asPoly]

/-- The sampled NTT vector consists of the first 256 accepted coefficients in stream order. -/
theorem rejNTTPoly_eq_some_iff (bytes : List Byte) (v : Poly) :
    rejNTTPoly bytes = some v ↔ (rejNTTCoefficients bytes).take 256 = List.ofFn v := by
  let xs := rejNTTCoefficients bytes
  change asPoly xs = some v ↔ xs.take 256 = List.ofFn v
  by_cases h : xs.length < 256
  · have hne : xs.take 256 ≠ List.ofFn v := fun he => by
      have hlen := congrArg List.length he
      simp only [List.length_take, List.length_ofFn] at hlen
      omega
    simp only [asPoly, List.size_toArray, h, ite_true, reduceCtorEq, hne]
  · simp only [asPoly, List.size_toArray, ite_eq_right h, Option.some.injEq]
    refine ⟨?_, fun hv => funext fun i => ?_⟩
    · rintro rfl
      refine List.ext_getElem (by
        simp only [List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_not_lt h)])
        fun i hi _ => ?_
      have hx : i < xs.toArray.size := by
        simpa only [List.size_toArray] using lt_of_lt_of_le hi (List.length_take_le' 256 xs)
      simp only [List.getElem_take, List.getElem_ofFn, getElem!_pos xs.toArray i hx,
        List.getElem_toArray]
    · have hx : i.val < xs.length := by omega
      have he := congrArg (·[i.val]?) hv
      simp only [List.getElem?_take, i.isLt, ↓reduceIte, List.getElem?_eq_getElem hx,
        List.getElem?_ofFn, ↓reduceDIte, Option.some.injEq] at he
      simpa only [getElem!_pos xs.toArray i.val (by simpa only [List.size_toArray] using hx),
        List.getElem_toArray] using he

/-- Reverse the eight bits of the FIPS evaluation index (§§2.5 and 7.5). -/
@[expose] def bitRev8 (i : Fin 256) : Fin 256 :=
  ⟨BitString.lsbValue (BitString.lowBits 8 i.val).reverse, by
    simpa using BitString.lsbValue_lt (BitString.lowBits 8 i.val).reverse⟩

/-- The coefficient of degree `j` in the inverse NTT, using the evaluation points
`ζ^(2 BitRev8(i)+1)` (FIPS 204 §2.5, equation (2.1)). The inverse of 256 modulo q is 8347681. -/
@[expose] def fromNTT (values : Poly) : Vector (ZMod 8380417) 256 :=
  let roots := Vector.ofFn fun a : Fin 512 => (1753 : ZMod 8380417) ^ a.val
  let inversePowers := Vector.ofFn fun i : Fin 256 =>
    511 - 2 * (bitRev8 i).val
  Vector.ofFn fun j : Fin 256 =>
    8347681 * ∑ i, values i * roots.get (Fin.ofNat 512 (inversePowers.get i * j.val))

/-- Algorithms 30 and 32, returning the matrix in coefficient representation. Each SHAKE128
stream absorbs `ρ || column || row` and may consume 894 bytes (Appendix C, Table 3). -/
@[expose] def Xofs.expandA (H : Xofs) (s : Level) (rho : List Byte) :
    Option (PublicMatrix s) := do
  let matrix ← Vector.ofFnM fun row : Fin s.params.k =>
    Vector.ofFnM fun col : Fin s.params.ℓ =>
      fromNTT <$> rejNTTPoly (H.h128.readBytes
        (rho ++ [Fin.ofNat 256 col.val, Fin.ofNat 256 row.val]) 894)
  return fun i j => ((matrix.get i).get j).get

/-- Algorithm 32 depends only on SHAKE128. -/
theorem Xofs.expandA_congr {H K : Xofs} (ha : K.h128 = H.h128) (s : Level) (rho : List Byte) :
    K.expandA s rho = H.expandA s rho := by
  rw [Xofs.expandA, Xofs.expandA, ha]

/-- FIPS 202 specialization of `Xofs.expandA`. -/
abbrev expandA := Xofs.expandA Xofs.shake

/-! ### Secret vector expansion (Algorithms 31 and 33) -/

/-- Algorithm 15 (CoeffFromHalfByte): map a nibble to a short secret coefficient in `[-η, η]`,
or `none` if rejected. -/
@[expose] def boundedCoeff (η halfByte : ℕ) : Option (ZMod 8380417) :=
  if η = 2 then
    if halfByte < 15 then some ((2 : ZMod 8380417) - ↑(halfByte % 5)) else none
  else if halfByte < 9 then some (4 - (halfByte : ZMod 8380417)) else none

/-- The two counter bytes absorbed by Algorithms 33 and 34, least significant byte first. -/
@[expose] def nonceSuffix (i : ℕ) : FixedBytes 2 := ![Fin.ofNat 256 i, Fin.ofNat 256 (i / 256)]

/-- Algorithms 33 and 34 append the two-byte little-endian counter to the 64-byte seed. -/
@[expose] def nonceInput (seed : List Byte) (nonce : ℕ) : List Byte :=
  seed ++ [nonceSuffix nonce 0, nonceSuffix nonce 1]

/-- A nonce-tagged 64-byte expansion seed occupies 528 SHAKE input bits. -/
theorem length_nonceInput_bits (seed : FixedBytes 64) (nonce : ℕ) :
    (Keccak.bytesToBitsLE (nonceInput seed.toList nonce)).length = 528 := by
  rw [Keccak.length_bytesToBitsLE, nonceInput, List.length_append, FixedBytes.length_toList seed]
  rfl

/-- For a fixed seed, the two-byte little-endian suffix recovers any counter below 65536. -/
theorem eq_of_nonceInput_eq {seed : List Byte} {i j : ℕ} (hi : i < 65536) (hj : j < 65536)
    (eq : nonceInput seed i = nonceInput seed j) : i = j := by
  simp only [nonceInput, List.append_cancel_left_eq, List.cons.injEq, and_true] at eq
  have lo := congrArg Fin.val eq.1
  have high := congrArg Fin.val eq.2
  simp only [nonceSuffix, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_ofNat] at lo high
  lia

/-- An Algorithm 34 mask row has a 64-byte seed and two counter bytes. It cannot alias
the SHAKE input at the 32-, 48-, or 64-byte digest consumed by Algorithm 29. -/
theorem nonceInput_ne_digestInput {s : Level} (seed : FixedBytes 64) (nonce : ℕ)
    {d : List Byte} (hd : d.length = digestBytes s) :
    Keccak.bytesToBitsLE (nonceInput seed.toList nonce) ≠ Keccak.bytesToBitsLE d := by
  intro he
  have h := congrArg List.length he
  simp only [Keccak.length_bytesToBitsLE, nonceInput, List.length_append, List.length_cons,
    List.length_nil, hd] at h
  rw [FixedBytes.length_toList seed] at h
  cases s <;> revert h <;> decide

/-- FIPS 204 Algorithm 31 on a finite SHAKE256 output. The low nibble precedes the high nibble
of each byte. Exhaustion returns `none` when fewer than 256 coefficients were accepted. -/
@[expose] def rejBoundedPoly (s : Level) (bytes : List Byte) : Option Poly :=
  asPoly (bytes.flatMap fun b =>
    ([b.val % 16, b.val / 16].filterMap (boundedCoeff s.params.η)))

/-- Sample one secret or error polynomial at `nonce` from a 64-byte seed using Algorithm 31. -/
@[expose] def Xofs.secretPoly (H : Xofs) (s : Level) (seed : List Byte) (nonce : ℕ) : Option Poly :=
  rejBoundedPoly s (H.h256.readBytes (nonceInput seed nonce) 481)

private theorem boundedCoeff_short {s : Level} {u : ℕ} {z : ZMod 8380417}
    (h : boundedCoeff s.params.η u = some z) : |z.valMinAbs| ≤ s.params.η := by
  have subShort (upper a : ℕ) (ha : a ≤ 2 * upper) (hu : upper ≤ 4) :
      |((upper : ZMod 8380417) - a).valMinAbs| ≤ upper := by
    rw [(ZMod.valMinAbs_spec _ ((upper : ℤ) - a)).2
      ⟨by rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast], by constructor <;> omega⟩]
    exact abs_le.mpr ⟨by omega, by omega⟩
  rcases (by cases s <;> decide : s.params.η = 2 ∨ s.params.η = 4) with he | he <;>
    rw [he] at h ⊢
  · simp only [boundedCoeff, ↓reduceIte, Option.ite_none_right_eq_some, Option.some.injEq] at h
    exact h.2 ▸ subShort 2 (u % 5) (by omega) (by decide)
  · simp only [boundedCoeff, ite_eq_right (by decide : ¬(4 : ℕ) = 2),
      Option.ite_none_right_eq_some, Option.some.injEq] at h
    exact h.2 ▸ subShort 4 u (by omega) (by decide)

private theorem secretPoly_short {H : Xofs} {s : Level} {seed : List Byte} {nonce : ℕ} {v : Poly}
    (h : H.secretPoly s seed nonce = some v) (j : Fin 256) : |(v j).valMinAbs| ≤ s.params.η := by
  let entries := (H.h256.readBytes (nonceInput seed nonce) 481).flatMap fun b =>
    [b.val % 16, b.val / 16].filterMap (boundedCoeff s.params.η)
  change asPoly entries = some v at h
  dsimp only [asPoly] at h
  split_ifs at h with hlen
  cases h
  dsimp only
  rw [getElem!_pos entries.toArray j.val (by omega), List.getElem_toArray]
  obtain ⟨_, _, hmem⟩ := List.mem_flatMap.mp (List.getElem_mem _)
  obtain ⟨_, _, hval⟩ := List.mem_filterMap.mp hmem
  exact boundedCoeff_short hval

private theorem lookup_of_ofFnM {α : Type} {n : ℕ} {f : Fin n → Option α}
    {v : Fin n → α} (h : Vector.get <$> Vector.ofFnM f = some v) (i : Fin n) :
    f i = some (v i) := by
  have lookup {m : ℕ} (g : Fin m → Option α) {arr : Vector α m}
      (ha : Vector.ofFnM g = some arr) (idx : Fin m) : g idx = some (arr.get idx) := by
    induction m with
    | zero => exact idx.elim0
    | succ m ih =>
      simp only [Vector.ofFnM_succ, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ha
      obtain ⟨_, hpre, _, hlast, rfl⟩ := ha
      refine Fin.lastCases (by simpa only [Vector.get_push_last] using hlast)
        (fun j => by simpa only [Vector.get_push_castSucc] using ih _ hpre j) idx
  obtain ⟨arr, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  exact lookup f ha i

/-! ### Key generation (Algorithm 6) -/

/-- Raw SHAKE256 input of FIPS 204 Algorithm 6, line 1. The 32-byte seed is followed by
the one-byte matrix dimensions in row then column order. -/
@[expose] def keySeedInput (s : Level) (seed : FixedBytes 32) : List Bool :=
  Keccak.bytesToBitsLE (seed.toList ++ [Fin.ofNat 256 s.params.k, Fin.ofNat 256 s.params.ℓ])

/-- The Algorithm 6 key expansion uses a 272-bit input at each standardized level. -/
theorem length_keySeedInput (s : Level) (seed : FixedBytes 32) :
    (keySeedInput s seed).length = 272 := by
  rw [keySeedInput, Keccak.length_bytesToBitsLE, List.length_append, FixedBytes.length_toList]
  rfl

/-- Algorithm 6 reads the public matrix seed, the short-vector seed and the signing key
in one 128-byte SHAKE256 expansion of the seed and the two dimension bytes. -/
@[expose] def Xofs.expandKeySeed (H : Xofs) (s : Level) (seed : FixedBytes 32) : List Byte :=
  H.h256.read (keySeedInput s seed) 128

/-- FIPS 204 Algorithm 33 samples both short vectors from SHAKE256. The nonces of the
error vector start immediately after the last nonce of the secret vector. -/
@[expose] def Xofs.expandS (H : Xofs) (s : Level) (rho' : List Byte) :
    Option ((Fin s.params.ℓ → Poly) × (Fin s.params.k → Poly)) := do
  let s₁ ← Vector.get <$> Vector.ofFnM fun i : Fin s.params.ℓ => H.secretPoly s rho' i.val
  let s₂ ← Vector.get <$> Vector.ofFnM fun i : Fin s.params.k =>
    H.secretPoly s rho' (s.params.ℓ + i.val)
  return (s₁, s₂)

/-- Algorithm 6, from the 32-byte seed to both encoded keys (Algorithms 22, 24).
Rejection exhaustion during the matrix or short-vector expansion yields an error. -/
@[expose] def Xofs.keyGen (H : Xofs) (s : Level) (seed : FixedBytes 32) : Option KeyPair := do
  let expanded := H.expandKeySeed s seed
  let rho := expanded.take 32
  let rho' := (expanded.drop 32).take 64
  let matrix ← H.expandA s rho
  let (s₁, s₂) ← H.expandS s rho'
  let full := Vector.ofFn fun i => Vector.ofFn ((moduleSISMap matrix s₁ + s₂) i)
  let t := fun i => (full.get i).get
  let pk := encodePublic s rho t
  let sk : PrivateKey s := ⟨rho, expanded.drop 96, H.h256.readBytes pk 64, s₁, s₂,
    fun i j => ((power2Round 8380417 13 (t i j)).2 : ZMod 8380417)⟩
  return ⟨pk, sk.encode⟩

/-- Algorithm 6 gives the same keys or failure when the matrix stream, key expansion,
secret-vector nonce reads at the generated secret seed, and encoded-public-key hash reads agree. -/
theorem Xofs.keyGen_congr_of_reads {H G : Xofs} (s : Level) (seed : FixedBytes 32)
    (matrixStream : G.h128 = H.h128) (seedRead : G.expandKeySeed s seed = H.expandKeySeed s seed)
    (nonceRead : ∀ i < s.params.ℓ + s.params.k,
      G.h256.readBytes (nonceInput (((H.expandKeySeed s seed).drop 32).take 64) i) 481 =
        H.h256.readBytes (nonceInput (((H.expandKeySeed s seed).drop 32).take 64) i) 481)
    (publicRead : ∀ x : List Byte, x.length = 32 + 320 * s.params.k →
      G.h256.readBytes x 64 = H.h256.readBytes x 64) : G.keyGen s seed = H.keyGen s seed := by
  have hS : G.expandS s (((H.expandKeySeed s seed).drop 32).take 64) =
      H.expandS s (((H.expandKeySeed s seed).drop 32).take 64) := by
    let rho' := ((H.expandKeySeed s seed).drop 32).take 64
    have hshort {i : ℕ} (hi : i < s.params.ℓ + s.params.k) :
        G.secretPoly s rho' i = H.secretPoly s rho' i :=
      congrArg (rejBoundedPoly s) (nonceRead i hi)
    change G.expandS s rho' = H.expandS s rho'
    unfold Xofs.expandS
    have h₁ : (fun i : Fin s.params.ℓ => G.secretPoly s rho' i.val) =
        fun i => H.secretPoly s rho' i.val :=
      funext fun i => hshort (by omega)
    have h₂ : (fun i : Fin s.params.k => G.secretPoly s rho' (s.params.ℓ + i.val)) =
        fun i => H.secretPoly s rho' (s.params.ℓ + i.val) :=
      funext fun i => hshort (by omega)
    rw [h₁, h₂]
  have hpk (v : Fin s.params.k → Poly) :
      G.h256.readBytes (encodePublic s ((H.expandKeySeed s seed).take 32) v) 64 =
        H.h256.readBytes (encodePublic s ((H.expandKeySeed s seed).take 32) v) 64 :=
    publicRead _ (by simp [Xofs.expandKeySeed, H.h256.length_read])
  have hmat := Xofs.expandA_congr matrixStream s ((H.expandKeySeed s seed).take 32)
  simp only [Xofs.keyGen, seedRead, hmat, hS, hpk]

/-- Algorithm 6 is unchanged if SHAKE128 is unchanged and the two SHAKE256 streams agree
on all words outside the parameter set's digest-seed length. The key-seed input is 34 bytes,
secret nonce inputs are 66 bytes, and every encoded public key is longer than a digest. -/
theorem Xofs.keyGen_congr_off_digest {H K : Xofs} (s : Level) (seed : FixedBytes 32)
    (ha : K.h128 = H.h128)
    (agree : ∀ (x : List Bool), x.length ≠ 8 * digestBytes s →
      ∀ n, K.h256.read x n = H.h256.read x n) :
    K.keyGen s seed = H.keyGen s seed := by
  have raw (x : List Byte) (hx : x.length ≠ digestBytes s) (n : ℕ) :
      K.h256.readBytes x n = H.h256.readBytes x n := by
    refine agree _ ?_ n
    rw [Keccak.length_bytesToBitsLE]
    omega
  have hlen : 34 ≠ digestBytes s ∧ 66 ≠ digestBytes s ∧ 32 + 320 * s.params.k ≠ digestBytes s := by
    cases s <;> decide
  refine Xofs.keyGen_congr_of_reads s seed ha
    (raw _ (by simpa using hlen.1) _)
    (fun i _ => raw _ (by
      simpa [nonceInput, Xofs.expandKeySeed, H.h256.length_read] using hlen.2.1) _)
    (fun x hx => raw x (hx ▸ hlen.2.2) _)

/-- FIPS 202 specialization of `Xofs.keyGen`. -/
abbrev keyGen := Xofs.keyGen Xofs.shake

/-- The seed recovered from a successful public key is precisely the prefix used to index
the SHAKE128 matrix streams during this execution of Algorithm 6. -/
theorem publicSeed_of_keyGen {H : Xofs} {s : Level} {seed : FixedBytes 32} {keys : KeyPair}
    (h : H.keyGen s seed = some keys) :
    keys.publicKey.take 32 = (H.expandKeySeed s seed).take 32 := by
  simp only [Xofs.keyGen, Xofs.expandS, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  have hlen : ((H.expandKeySeed s seed).take 32).length = 32 := by
    simp [Xofs.expandKeySeed, H.h256.length_read]
  obtain ⟨rho, hrho⟩ := FixedBytes.exists_toList hlen
  rw [← hrho, take_encodePublic]

private theorem valMinAbs_power2Round_low (r : ZMod 8380417) :
    -4096 < ((power2Round 8380417 13 r).2 : ZMod 8380417).valMinAbs ∧
      ((power2Round 8380417 13 r).2 : ZMod 8380417).valMinAbs ≤ 4096 := by
  have hb : -4096 < (power2Round 8380417 13 r).2 ∧ (power2Round 8380417 13 r).2 ≤ 4096 :=
    power2Round_low_mem_Ioc (by decide : 0 < 13) r
  rw [(ZMod.valMinAbs_spec _ (power2Round 8380417 13 r).2).2 ⟨rfl, by constructor <;> omega⟩]
  exact hb

/-- A generated private key decodes to the same matrix seed, last 32 key-expansion bytes,
short vectors, public-key hash and rounded low part used by Algorithm 6. -/
theorem privateKey_of_keyGen {H : Xofs} {s : Level} {seed : FixedBytes 32} {keys : KeyPair}
    (hg : H.keyGen s seed = some keys) :
    ∃ (rho : FixedBytes 32) (sk : MLDSA.SecretKey s.params),
      H.expandA s rho.toList = some sk.A ∧
      keys.publicKey = encodePublic s rho.toList sk.publicKey.t ∧
      decodePrivate s keys.secretKey = some ⟨rho.toList, (H.expandKeySeed s seed).drop 96,
        H.h256.readBytes keys.publicKey 64,
        sk.s₁, sk.s₂, publicKeyLowPart s.params 13 sk.publicKey⟩ ∧
      (∀ i j, |(sk.s₁ i j).valMinAbs| ≤ s.params.η) ∧
      (∀ i j, |(sk.s₂ i j).valMinAbs| ≤ s.params.η) ∧
      H.expandS s (((H.expandKeySeed s seed).drop 32).take 64) = some (sk.s₁, sk.s₂) := by
  -- Unpack the 128-byte seed expansion and the successful matrix/secret expansions.
  unfold Xofs.keyGen Xofs.expandS Xofs.expandKeySeed at hg
  generalize hh : H.h256.read (keySeedInput s seed) 128 = expanded at hg
  have hex : expanded.length = 128 := hh ▸ H.h256.length_read ..
  have hr : (expanded.take 32).length = 32 := by simp [hex]
  obtain ⟨rho, hrho⟩ := FixedBytes.exists_toList hr
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.exists] at hg
  obtain ⟨A, ha, a, b, ⟨a', h₁, b', h₂, hpair⟩, rfl⟩ := hg
  obtain ⟨rfl, rfl⟩ := hpair
  -- Assemble the algebraic secret key and bound its short and low-part vectors.
  let sk : MLDSA.SecretKey s.params := ⟨A, a, b⟩
  have sa (i j) := secretPoly_short (lookup_of_ofFnM h₁ i) j
  have sb (i j) := secretPoly_short (lookup_of_ofFnM h₂ i) j
  have ht : moduleSISMap A a + b = sk.publicKey.t := (SecretKey.publicKey_t s.params sk).symm
  have low (i j) := valMinAbs_power2Round_low (sk.publicKey.t i j)
  have mat : (fun i => ((Vector.ofFn fun i => Vector.ofFn ((moduleSISMap A a + b) i)).get i).get) =
      sk.publicKey.t :=
    funext₂ fun i j => by simp only [Vector.get_ofFn, ht]
  -- Reconstruct the decoded private key via `decodePrivate_encode`.
  refine ⟨rho, sk, hrho ▸ ha, by rw [hrho, mat], ?_, sa, sb, ?_⟩
  · rw [hrho, mat]
    simp only [Xofs.expandKeySeed, hh, Vector.get_ofFn, ht]
    exact decodePrivate_encode _ hr (by simp only [hex, List.length_drop])
      (H.h256.length_read ..) sa sb low
  · simp [Xofs.expandKeySeed, hh, Xofs.expandS, h₁, h₂, sk]

/-- The encoded public key from Algorithm 6. -/
@[expose] def keyGenPublic (s : Level) (seed : FixedBytes 32) : Option (List Byte) :=
  KeyPair.publicKey <$> keyGen s seed

/-! ### Challenge sampling (Algorithm 29) -/

namespace ChallengeRow

/-- Execution trace of Algorithm 29's rejection-sampling shuffle, retaining each rejected byte
and the unconsumed suffix so raw challenge rows can be programmed reversibly. -/
inductive Trace : ℕ → ℕ → Type where
  /-- All `n` swap positions have been chosen, leaving `tail` unconsumed. -/
  | done {i : ℕ} (tail : List Byte) : Trace i 0
  /-- Candidate byte `b > i` was rejected and skipped. -/
  | reject {i n : ℕ} (b : Byte) (h : i < b.val) (rest : Trace i (n + 1)) : Trace i (n + 1)
  /-- Candidate byte `b ≤ i` was accepted to swap with index `i`. -/
  | accept {i n : ℕ} (b : Byte) (h : b.val ≤ i) (rest : Trace (i + 1) n) : Trace i (n + 1)

/-- The byte permutation produced by replaying the accepted swaps in a challenge trace. -/
@[expose] def Trace.perm {i n : ℕ} : Trace i n → Equiv.Perm Byte
  | .done _ => Equiv.refl _
  | .reject _ _ t => t.perm
  | .accept (i := j) b _ t => (Equiv.swap (Fin.ofNat 256 j) b).trans t.perm

/-- Parse `n` accepted swap indices starting at threshold `i` from a finite byte stream. -/
@[expose] def parse (i n : ℕ) (bytes : List Byte) : Option (Trace i n) :=
  match n, bytes with
  | 0, tail => some (.done tail)
  | _ + 1, [] => none
  | k + 1, b :: rest =>
    if h : i < b.val then (parse i (k + 1) rest).map (.reject b h)
    else (parse (i + 1) k rest).map (.accept b (Nat.le_of_not_gt h))
termination_by bytes.length

/-- Zero remaining swaps terminates immediately with the unconsumed tail. -/
theorem parse_zero (i : ℕ) (tail : List Byte) : parse i 0 tail = some (.done tail) := by
  rw [parse]

/-- Parsing any positive number of swaps from an empty stream fails. -/
theorem parse_nil (i k : ℕ) : parse i (k + 1) [] = none := by
  rw [parse]

/-- One step of `parse` on a nonempty stream rejects bytes above `i` and accepts bytes `≤ i`. -/
theorem parse_cons (i k : ℕ) (b : Byte) (rest : List Byte) :
    parse i (k + 1) (b :: rest) =
      if h : i < b.val then (parse i (k + 1) rest).map (.reject b h)
      else (parse (i + 1) k rest).map (.accept b (Nat.le_of_not_gt h)) := by
  rw [parse]

end ChallengeRow

/-- Preloaded signed tail vector of Algorithm 29 before applying the Fisher–Yates permutation. -/
@[expose] def signedTail (s : Level) (signs : List Bool) (i : Fin 256) : ZMod 8380417 :=
  if i.val < 256 - s.params.τ then 0
  else if signs[i.val - (256 - s.params.τ)]! then -1 else 1

/-- Algorithm 29. Preload the last τ positions with the SHAKE sign bits and exchange each
with its chosen position in increasing order. Future sign positions remain untouched because an
accepted index is at most the current position. The caller supplies the SHAKE256 bytes. The FIPS
wrapper below chooses the minimum permitted 221-byte bound from Appendix C, Table 3. -/
@[expose] def sampleInBallBytes (s : Level) (bytes : List Byte) : Option Poly := do
  let t ← ChallengeRow.parse (256 - s.params.τ) s.params.τ (bytes.drop 8)
  return signedTail s (Keccak.bytesToBitsLE (bytes.take 8)) ∘ t.perm.symm

/-- Bounded Algorithm 29 reads 221 bytes at the challenge digest. This implementation chooses
the minimum cap permitted by FIPS 204, Appendix C, Table 3. -/
@[expose] def Xofs.sampleInBall (H : Xofs) (s : Level) (digest : List Byte) : Option Poly :=
  sampleInBallBytes s (H.h256.readBytes digest 221)

/-- FIPS 202 specialization of `Xofs.sampleInBall`. -/
abbrev sampleInBall := Xofs.sampleInBall Xofs.shake

/-- Any permutation of `signedTail` lies in the sparse challenge ball `InBall s.params.τ`. -/
theorem inBall_signedTail (s : Level) (signs : List Bool) (e : Equiv.Perm (Fin 256)) :
    InBall s.params.τ (signedTail s signs ∘ e.symm) := by
  refine ⟨fun i => ?_, ?_⟩
  · dsimp only [Function.comp_apply, signedTail]
    split_ifs <;> decide
  let start : Fin 256 := ⟨256 - s.params.τ, by cases s <;> decide⟩
  have hs : (Finset.univ.filter fun i => (signedTail s signs ∘ e.symm) i ≠ 0) =
      (Finset.Ici start).map e.toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv, Finset.mem_Ici,
      Fin.le_def]
    dsimp only [Function.comp_apply, signedTail, start]
    by_cases hi : (e.symm i).val < 256 - s.params.τ
    · simp only [hi, ↓reduceIte, ne_eq, not_true_eq_false, false_iff, not_le]
    · simp only [hi, ↓reduceIte, ne_eq, Nat.le_of_not_gt hi, iff_true]
      split_ifs <;> decide
  rw [hs, Finset.card_map, Fin.card_Ici]
  cases s <;> rfl

/-- Every successful Algorithm 29 byte row yields a signed challenge of weight τ. -/
theorem inBall_of_sampleInBallBytes {s : Level} {bytes : List Byte} {c : Poly}
    (h : sampleInBallBytes s bytes = some c) : InBall s.params.τ c := by
  simp only [sampleInBallBytes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨t, _, rfl⟩ := h
  exact inBall_signedTail s _ t.perm

/-- Every successful FIPS expansion gives exactly τ signed unit coefficients. -/
theorem inBall_of_sampleInBall {H : Xofs} {s : Level} {digest : List Byte} {c : Poly}
    (h : H.sampleInBall s digest = some c) : InBall s.params.τ c :=
  inBall_of_sampleInBallBytes h

end Cslib.Crypto.MLDSA.FIPS204
