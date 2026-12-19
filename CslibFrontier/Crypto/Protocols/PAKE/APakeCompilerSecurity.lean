/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Crypto.Game.ROBitString
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# PAKE-to-aPAKE (`PC` Password Confirmation) Compiler Security

Original concrete single-session finite-type and lazy-ROM formalization of the symmetric-PAKE-to-
aPAKE Password Confirmation (`PC`) compiler, following `draft-vos-cfrg-pqpake.md` (commit
`b07674277361`), §8.1 (`§8.1.1` Offline Registration, `§8.1.2` Password Confirmation `PC`), §11.5
(`verifier-compromise`), §11.6 (`timing-attacks`), and §A.3 (`params-oquakeplus`). No mapping to
numbered theorems of uninspected papers is claimed.

## Main results

* `SeededKEM`, `pcEncryptPayload`, `pcDecryptPayload`, `pcChallengeOfEnc`, `pcChallenge`,
  `pcRespond`, `pcVerify`, and `pc_honest_complete`: deterministic `KEM.DeriveKeyPair` over
  `Cslib.Crypto.KEM` and exact completeness of the §8.1.1–§8.1.2 Password Confirmation exchange.
* `pc_encC_uniform_of_uniform_otp`: exact OTP masking under a uniform mask from `KDF(SK, "OTP")`,
  making `enc_c = (ct || kem_blind) ⊕ r` identically uniform and hiding both `ct` and `kem_blind`
  (§8.1.2, §11.6).
* `apake_preCompromise_keyInd_le`, `apake_preCompromise_clientConfirm_auth_le`, and
  `apake_preCompromise_serverConfirm_auth_le`: pre-compromise lazy-ROM security under ideal
  uniform `SK ← U(BitString bSk)` (`tagOtp`, `tagPc`) with session-key advantage `≤ qMax / 2 ^ bSk`
  and server/client impersonation bounds `≤ qMax / 2 ^ bSk + 1 / 2 ^ bKc` (§8.1.2).
* `apake_postCompromise_keyInd_le`, `apake_postCompromise_clientAuth_le`,
  `isPPTOn_apakeKemDistinguisher`, and `isPPTOn_apakeKemForgeDistinguisher`: post-compromise
  single-session IND-CPA reductions given stolen verifier `(v, pk, kem_blind)` and known `SK`
  (`Adv ≤ indCpaAdvantage + qMax / |K|` and `≤ indCpaAdvantage + qMax / |K| + 1 / 2 ^ bKc`), with
  fixed-parameter `IsPPTOn` certificates (§8.1, §11.5).

### Scope caveats

(1) Post-compromise reductions are single-session IND-CPA without a client `PC.Respond`
decapsulation oracle (§11.5 requires IND-CCA when a decapsulation oracle is exposed);
(2) post-compromise games fix `v` independently of `sampleSeed` (reflecting an uninverted KSF as in
§11.5); (3) §8.1.2's public deterministic output transcript hash `th_out = TH("PC", ...)` is
omitted from the simplified ROM games; (4) family-uniform `IsPPTOn` lifting over a security
parameter `n : ℕ` and multi-session UC/QROM extraction remain open in `#18075`.

## References

* `draft-vos-cfrg-pqpake.md` (commit `b07674277361`), §8.1 (§8.1.1, §8.1.2), §11.5, §11.6, §A.3.
* Background: `TEMPO`, `LLH24`, `Gu24`, `ABJ25` (all locators not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PAKE.APakeCompiler

open Cslib Cslib.Crypto Cslib.Crypto.ROBitString Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Seeded Confirmation KEM and `PC` Exchange (§8.1) -/

/-- Deterministically seeded KEM (§8.1.1–§8.1.2) supporting
`KEM.DeriveKeyPair(DeriveKEMSeed(seed, kem_blind))`. -/
structure SeededKEM (Seed Blind PK SK CT K : Type) where
  /-- Derive a KEM seed from client `seed` and `kem_blind` (`DeriveKEMSeed`). -/
  deriveKemSeed : Seed → Blind → Seed
  /-- Deterministic key pair derivation (`KEM.DeriveKeyPair`). -/
  deriveKeyPair : Seed → PK × SK
  /-- Probabilistic encapsulation under `pk`. -/
  encaps : PK → ProbComp (CT × K)
  /-- Deterministic decapsulation under `sk`. -/
  decaps : SK → CT → Option K

namespace SeededKEM

/-- View a `SeededKEM` at fixed `kemBlind` and `sampleSeed` as a `Cslib.Crypto.KEM` (§8.1.1). -/
def toKEMForBlind {Seed Blind PK SK CT K : Type} (S : SeededKEM Seed Blind PK SK CT K)
    (sampleSeed : ProbComp Seed) (kemBlind : Blind) : KEM PK SK CT K where
  keyGen := (fun seed => S.deriveKeyPair (S.deriveKemSeed seed kemBlind)) <$> sampleSeed
  encaps := S.encaps
  decaps := S.decaps

/-- Decapsulation correctness of `SeededKEM` for a fixed `seed` and `kemBlind`. -/
def CorrectFor {Seed Blind PK SK CT K : Type} (S : SeededKEM Seed Blind PK SK CT K)
    (seed : Seed) (kemBlind : Blind) : Prop :=
  let keys := S.deriveKeyPair (S.deriveKemSeed seed kemBlind)
  ∀ ct k, (ct, k) ∈ (ProbComp.eval (S.encaps keys.1)).support → S.decaps keys.2 ct = some k

end SeededKEM

/-- Registered server verifier `(v, pk, kem_blind)` (§8.1.1). -/
structure Verifier (V PK : Type) (bBlind : ℕ) where
  /-- Symmetric PAKE verifier `v`. -/
  v : V
  /-- Client's confirmation KEM public key `pk`. -/
  pk : PK
  /-- Blinding value `kem_blind`. -/
  kemBlind : BitString bBlind

/-- Password confirmation challenge `(enc_c, client_confirm)` sent by server (`PC.Challenge`,
§8.1.2). -/
structure PCChallenge (bCt bBlind bKc : ℕ) where
  /-- OTP-encrypted `(ct || kem_blind)`. -/
  encC : BitString (bCt + bBlind)
  /-- Server-to-client confirmation tag `client_confirm`. -/
  clientConfirm : BitString bKc
  deriving DecidableEq

/-- Opaque server state `(server_confirm, server_key)` held between `PC.Challenge` and
`PC.Verify` (§8.1.2). -/
structure PCServerState (bKc bKey : ℕ) where
  /-- Expected client confirmation tag `server_confirm`. -/
  serverConfirm : BitString bKc
  /-- Candidate session key `server_key` (released only after `PC.Verify` succeeds). -/
  serverKey : BitString bKey
  deriving DecidableEq

/-- Client output `(client_key, server_confirm)` of `PC.Respond` (§8.1.2). -/
structure PCClientOutput (bKc bKey : ℕ) where
  /-- Client output session key `client_key`. -/
  clientKey : BitString bKey
  /-- Client confirmation response `server_confirm`. -/
  serverConfirm : BitString bKc
  deriving DecidableEq

/-- Encrypt `(ct, kem_blind)` with OTP mask `otpPad`: `enc_c = (ct || kem_blind) ⊕ otpPad`. -/
def pcEncryptPayload {bCt bBlind : ℕ} (ct : BitString bCt) (kemBlind : BitString bBlind)
    (otpPad : BitString (bCt + bBlind)) : BitString (bCt + bBlind) :=
  Fin.append ct kemBlind + otpPad

/-- Decrypt `enc_c` with OTP mask `otpPad`, splitting back into `(ct, kem_blind)`. -/
def pcDecryptPayload {bCt bBlind : ℕ} (encC otpPad : BitString (bCt + bBlind)) :
    BitString bCt × BitString bBlind :=
  let plain := encC + otpPad
  (BitString.fstBits plain, BitString.sndBits plain)

/-- Exact round-trip correctness of `pcEncryptPayload` and `pcDecryptPayload`. -/
@[simp, scoped grind =] theorem pcDecryptPayload_pcEncryptPayload {bCt bBlind : ℕ}
    (ct : BitString bCt) (kemBlind : BitString bBlind) (otpPad : BitString (bCt + bBlind)) :
    pcDecryptPayload (pcEncryptPayload ct kemBlind otpPad) otpPad = (ct, kemBlind) := by
  simp only [pcDecryptPayload, pcEncryptPayload, BitString.add_cancel_right,
    BitString.fstBits_append, BitString.sndBits_append]

/-- Split a raw ROM digest `rawPc` into `(client_confirm, server_confirm, session_key)` (§8.1.2). -/
def pcKdfSplit {bKc bKey : ℕ} (rawPc : List Bool) :
    BitString bKc × BitString bKc × BitString bKey :=
  (BitString.ofList bKc rawPc, BitString.ofList bKc (rawPc.drop bKc),
    BitString.ofList bKey (rawPc.drop (bKc + bKc)))

/-- Deterministic `PC.Challenge` computation (§8.1.2) from an encapsulation output `(ct, k)`,
`kem_blind`, OTP pad `otpPad`, and confirmation KDF `kdfPc`. -/
def pcChallengeOfEnc {K : Type} {bCt bBlind bKc bKey : ℕ}
    (enc : BitString bCt × K) (kemBlind : BitString bBlind) (otpPad : BitString (bCt + bBlind))
    (kdfPc : BitString (bCt + bBlind) → K → BitString bKc × BitString bKc × BitString bKey) :
    PCServerState bKc bKey × PCChallenge bCt bBlind bKc :=
  let encC := pcEncryptPayload enc.1 kemBlind otpPad
  let (clientConfirm, serverConfirm, serverKey) := kdfPc encC enc.2
  (⟨serverConfirm, serverKey⟩, ⟨encC, clientConfirm⟩)

/-- `PC.Challenge` (§8.1.2) evaluated with explicit OTP pad `otpPad` and confirmation KDF. -/
def pcChallenge {Seed PK SK K : Type} {bCt bBlind bKc bKey : ℕ}
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (pk : PK) (kemBlind : BitString bBlind) (otpPad : BitString (bCt + bBlind))
    (kdfPc : BitString (bCt + bBlind) → K → BitString bKc × BitString bKc × BitString bKey) :
    ProbComp (PCServerState bKc bKey × PCChallenge bCt bBlind bKc) :=
  (fun enc => pcChallengeOfEnc enc kemBlind otpPad kdfPc) <$> S.encaps pk

/-- `PC.Respond` (§8.1.2): decrypts `(ct, kem_blind)`, re-derives `sk`, decapsulates `ct`, checks
`client_confirm`, and returns `some (client_key, server_confirm)` or `none` on abort. -/
def pcRespond {Seed PK SK K : Type} {bCt bBlind bKc bKey : ℕ}
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (seed : Seed) (otpPad : BitString (bCt + bBlind))
    (kdfPc : BitString (bCt + bBlind) → K → BitString bKc × BitString bKc × BitString bKey)
    (ch : PCChallenge bCt bBlind bKc) : Option (PCClientOutput bKc bKey) :=
  let (ct, kemBlind) := pcDecryptPayload ch.encC otpPad
  let keys := S.deriveKeyPair (S.deriveKemSeed seed kemBlind)
  match S.decaps keys.2 ct with
  | none => none
  | some k =>
    let (clientConfirm, serverConfirm, clientKey) := kdfPc ch.encC k
    if clientConfirm = ch.clientConfirm then some ⟨clientKey, serverConfirm⟩ else none

/-- `PC.Verify` (§8.1.2): checks `state.serverConfirm = serverConfirmTarget` before releasing
`state.serverKey`. -/
def pcVerify {bKc bKey : ℕ} (st : PCServerState bKc bKey) (serverConfirmTarget : BitString bKc) :
    Option (BitString bKey) :=
  if st.serverConfirm = serverConfirmTarget then some st.serverKey else none

/-- `pcVerify st target` succeeds (`isSome = true`) iff `st.serverConfirm = target`. -/
@[simp, scoped grind =] theorem isSome_pcVerify {bKc bKey : ℕ} (st : PCServerState bKc bKey)
    (target : BitString bKc) :
    (pcVerify st target).isSome = decide (st.serverConfirm = target) := by
  unfold pcVerify
  split_ifs with h <;> simp [h]

/-- Exact honest completeness of `PC.Challenge` → `PC.Respond` → `PC.Verify` (§8.1.2): under KEM
correctness, both parties accept and output the identical session key. -/
theorem pc_honest_complete {Seed PK SK K : Type} {bCt bBlind bKc bKey : ℕ}
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (seed : Seed) (kemBlind : BitString bBlind) (hcorr : S.CorrectFor seed kemBlind)
    (otpPad : BitString (bCt + bBlind))
    (kdfPc : BitString (bCt + bBlind) → K → BitString bKc × BitString bKc × BitString bKey)
    (st : PCServerState bKc bKey) (ch : PCChallenge bCt bBlind bKc)
    (hmem : (st, ch) ∈ (ProbComp.eval
      (pcChallenge S (S.deriveKeyPair (S.deriveKemSeed seed kemBlind)).1 kemBlind otpPad
        kdfPc)).support) :
    ∃ out : PCClientOutput bKc bKey,
      pcRespond S seed otpPad kdfPc ch = some out ∧
      pcVerify st out.serverConfirm = some out.clientKey := by
  simp only [pcChallenge, pcChallengeOfEnc, pmf_norm, PMF.mem_support_map_iff] at hmem
  obtain ⟨⟨ct, k⟩, hsupp, hpair⟩ := hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  have hdec := hcorr ct k hsupp
  rcases hkdf : kdfPc (pcEncryptPayload ct kemBlind otpPad) k with ⟨cc, sc, key⟩
  refine ⟨⟨key, sc⟩, ?_, ?_⟩
  · simp only [pcRespond, pcDecryptPayload_pcEncryptPayload, hdec, hkdf, ↓reduceIte]
  · simp only [pcVerify, ↓reduceIte]

/-! ### Section 2: Exact OTP Masking of `(ct, kem_blind)` (§8.1.2, §11.6) -/

/-- **Exact OTP masking (§8.1.2, §11.6):** when `otpPad` is uniform on `BitString (bCt + bBlind)`,
`enc_c = (ct || kem_blind) ⊕ otpPad` is identically uniform, hiding both `ct` and `kem_blind`. -/
theorem pc_encC_uniform_of_uniform_otp {bCt bBlind : ℕ}
    (ct : BitString bCt) (kemBlind : BitString bBlind) :
    (PMF.uniformOfFintype (BitString (bCt + bBlind))).map (pcEncryptPayload ct kemBlind) =
      PMF.uniformOfFintype (BitString (bCt + bBlind)) :=
  PMF.uniformOfFintype_map_add_left (Fin.append ct kemBlind)

/-! ### Section 3: Domain-Separated ROM and Pre-Compromise `PC` Security (§8.1.2) -/

/-- Domain-separation tag for `KDF(SK, "OTP")` (§8.1.2). -/
def tagOtp : List Bool := [false]
/-- Domain-separation tag for `KDF(SK, "PC" || th || enc_c || k)` (§8.1.2). -/
def tagPc : List Bool := [true]

/-- Input tuple `(SK, th, enc_c, k)` for the `PC` confirmation/key KDF query (§8.1.2). -/
structure PCQuery (bSk bCt bBlind : ℕ) (Th K : Type) where
  /-- Symmetric PAKE key `SK`. -/
  sk : BitString bSk
  /-- Symmetric PAKE transcript hash `th`. -/
  th : Th
  /-- Encrypted challenge payload `enc_c`. -/
  encC : BitString (bCt + bBlind)
  /-- KEM shared secret `k`. -/
  k : K

/-- Passive transcript + session-key view `(enc_c, client_confirm, server_confirm, session_key)`. -/
structure PCView (bCt bBlind bKc bKey : ℕ) where
  /-- OTP-encrypted `(ct || kem_blind)`. -/
  encC : BitString (bCt + bBlind)
  /-- Server-to-client confirmation tag `client_confirm`. -/
  clientConfirm : BitString bKc
  /-- Client-to-server confirmation tag `server_confirm`. -/
  serverConfirm : BitString bKc
  /-- Output session key. -/
  sessionKey : BitString bKey

/-- Post-compromise passive view including the stolen verifier `(v, pk, kem_blind)`. -/
structure PCPostCompView (bCt bBlind bKc bKey : ℕ) (V PK : Type) where
  /-- Stolen server verifier `(v, pk, kem_blind)`. -/
  verifier : Verifier V PK bBlind
  /-- Password confirmation transcript and session key. -/
  view : PCView bCt bBlind bKc bKey

/-- Post-compromise forgery view: stolen verifier `(v, pk, kem_blind)` plus challenge
`(enc_c, client_confirm)`. -/
structure PCForgeView (bCt bBlind bKc : ℕ) (V PK : Type) where
  /-- Stolen server verifier `(v, pk, kem_blind)`. -/
  verifier : Verifier V PK bBlind
  /-- Server challenge `(enc_c, client_confirm)`. -/
  challenge : PCChallenge bCt bBlind bKc

section Encodings
variable {bSk bCt bBlind bKc bKey : ℕ} {V PK Th K : Type}

/-- Framed tuple encoding of `Verifier`. -/
enc_structure encVerifier (encV : V ↪ List Bool) (encPK : PK ↪ List Bool) :
    Verifier V PK bBlind where
  v : encV, pk : encPK, kemBlind : (encBitString bBlind)

/-- Framed tuple encoding of `PCChallenge`. -/
enc_structure encPCChallenge : PCChallenge bCt bBlind bKc where
  encC : (encBitString (bCt + bBlind)), clientConfirm : (encBitString bKc)

/-- Framed tuple encoding of `PCQuery`. -/
enc_structure encPCQuery (encTh : Th ↪ List Bool) (encK : K ↪ List Bool) :
    PCQuery bSk bCt bBlind Th K where
  sk : (encBitString bSk), th : encTh, encC : (encBitString (bCt + bBlind)), k : encK

/-- Framed tuple encoding of `PCView`. -/
enc_structure encPCView : PCView bCt bBlind bKc bKey where
  encC : (encBitString (bCt + bBlind)), clientConfirm : (encBitString bKc),
  serverConfirm : (encBitString bKc), sessionKey : (encBitString bKey)

/-- Framed tuple encoding of `PCPostCompView`. -/
enc_structure encPCPostCompView (encV : V ↪ List Bool) (encPK : PK ↪ List Bool) :
    PCPostCompView bCt bBlind bKc bKey V PK where
  verifier : (encVerifier (bBlind := bBlind) encV encPK),
  view : (encPCView (bCt := bCt) (bBlind := bBlind) (bKc := bKc) (bKey := bKey))

/-- Framed tuple encoding of `PCForgeView`. -/
enc_structure encPCForgeView (encV : V ↪ List Bool) (encPK : PK ↪ List Bool) :
    PCForgeView bCt bBlind bKc V PK where
  verifier : (encVerifier (bBlind := bBlind) encV encPK),
  challenge : (encPCChallenge (bCt := bCt) (bBlind := bBlind) (bKc := bKc))

end Encodings

/-- Domain-tagged OTP KDF query word `tagOtp || SK`. -/
def pcOtpKey {bSk : ℕ} (sk : BitString bSk) : List Bool :=
  tagOtp ++ encBitString bSk sk

/-- Domain-tagged `PC` KDF query word `tagPc || (SK, th, enc_c, k)`. -/
def pcConfirmKey {bSk bCt bBlind : ℕ} {Th K : Type} (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (sk : BitString bSk) (th : Th) (encC : BitString (bCt + bBlind)) (k : K) : List Bool :=
  tagPc ++ encPCQuery encTh encK ⟨sk, th, encC, k⟩

/-- Polynomial-time OTP payload encryption `pcEncryptPayload`. -/
@[fun_prop] theorem computable_pcEncryptPayload {α : Type} {enc : α ↪ List Bool} {bCt bBlind : ℕ}
    {fct : α → BitString bCt} {fb : α → BitString bBlind} {fpad : α → BitString (bCt + bBlind)}
    (hct : ComputableInPolyTime fct enc (encBitString bCt))
    (hb : ComputableInPolyTime fb enc (encBitString bBlind))
    (hpad : ComputableInPolyTime fpad enc (encBitString (bCt + bBlind))) :
    ComputableInPolyTime (fun a => pcEncryptPayload (fct a) (fb a) (fpad a)) enc
      (encBitString (bCt + bBlind)) := by
  unfold pcEncryptPayload
  fun_prop

private theorem map_split3Bits_uniformList {a b c w : ℕ} (habcw : a + b + c ≤ w) :
    (BitString.uniformList w).map (fun raw =>
        (BitString.ofList a raw, BitString.ofList b (raw.drop a),
          BitString.ofList c (raw.drop (a + b)))) =
      (PMF.uniformOfFintype (BitString a)).bind fun x =>
        (PMF.uniformOfFintype (BitString b)).bind fun y =>
          (PMF.uniformOfFintype (BitString c)).map fun z => (x, y, z) := by
  have htake : (fun raw : List Bool => (BitString.ofList a raw, BitString.ofList b (raw.drop a),
      BitString.ofList c (raw.drop (a + b)))) =
      (fun u : List Bool => (BitString.ofList a (u.take a),
        BitString.ofList b ((u.drop a).take b), BitString.ofList c ((u.drop a).drop b))) ∘
        List.take (a + (b + c)) := by
    funext raw
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · simp only [Function.comp_apply, BitString.ofList, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt i.isLt,
        List.getElem?_take_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (b + c)))]
    · simp only [Function.comp_apply, BitString.ofList, List.getD_eq_getElem?_getD,
        List.getElem?_drop, List.getElem?_take_of_lt i.isLt,
        List.getElem?_take_of_lt (Nat.add_lt_add_left
          (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right b c)) a)]
    · simp only [Function.comp_apply, BitString.ofList, List.getD_eq_getElem?_getD,
        List.getElem?_drop, Nat.add_assoc,
        List.getElem?_take_of_lt (Nat.add_lt_add_left (Nat.add_lt_add_left i.isLt b) a)]
  rw [htake, ← PMF.map_comp, BitString.uniformList_take (by omega : a + (b + c) ≤ w)]
  simp only [PMF.map, Function.comp_def]
  rw [BitString.uniformList_bind_split (next := fun u v =>
      PMF.pure (BitString.ofList a u, BitString.ofList b (v.take b),
        BitString.ofList c (v.drop b)))]
  have hinner (u : List Bool) := BitString.uniformList_bind_split (first := b) (second := c)
    (next := fun v z => PMF.pure (BitString.ofList a u, BitString.ofList b v, BitString.ofList c z))
  simp_rw [hinner]
  simp only [BitString.uniformList, PMF.bind_map, Function.comp_def, BitString.ofList_ofFn]

section PreCompromise
variable {bSk bCt bBlind bKc bKey w : ℕ} {Seed PK SK Th K : Type}

private theorem pc_tag_disj (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (sk₁ sk₂ : BitString bSk) (th : Th) (encC : BitString (bCt + bBlind)) (k : K) :
    pcOtpKey sk₁ ≠ pcConfirmKey encTh encK sk₂ th encC k := fun he => by
  have ht := congrArg (List.take 1) he
  simp [pcOtpKey, pcConfirmKey, tagOtp, tagPc] at ht

/-- Real pre-compromise `PC` execution over an ideal uniform symmetric PAKE key `SK ← U(BitString
bSk)` (§8.1.2), forming `(st, ch)` directly via `pcChallengeOfEnc`. -/
noncomputable def pcPreCompRealGame (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (encTh : Th ↪ List Bool) (encK : K ↪ List Bool) (pk : PK) (kemBlind : BitString bBlind)
    (th : Th) (A : PCView bCt bBlind bKc bKey → FunctionOracleComp Unit Bool) : Experiment := do
  let sk ← sampleBits bSk
  let enc ← S.encaps pk
  let rawOtp ← BitString.sampleList w
  let rawPc ← BitString.sampleList w
  let (st, ch) := pcChallengeOfEnc enc kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
    (fun _ _ => pcKdfSplit rawPc)
  let initCache : List (List Bool × List Bool) :=
    [(pcConfirmKey encTh encK sk th ch.encC enc.2, rawPc), (pcOtpKey sk, rawOtp)]
  let out ← ((A ⟨ch.encC, ch.clientConfirm, st.serverConfirm, st.serverKey⟩).runState
    (roHandler w)).run initCache
  return out.1

/-- Ideal pre-compromise `PC` game: uniform `(enc_c, client_confirm, server_confirm, session_key)`
and fresh lazy RO. -/
noncomputable def pcPreCompIdealGame
    (A : PCView bCt bBlind bKc bKey → FunctionOracleComp Unit Bool) : Experiment := do
  let encC ← sampleBits (bCt + bBlind)
  let cc ← sampleBits bKc
  let sc ← sampleBits bKc
  let key ← sampleBits bKey
  let out ← ((A ⟨encC, cc, sc, key⟩).runState (roHandler w)).run []
  return out.1

private theorem eval_pcPreCompIdealGame
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (pk : PK) (kemBlind : BitString bBlind) (hbOtp : bCt + bBlind ≤ w) (hbPc : bKc + bKc + bKey ≤ w)
    (A : PCView bCt bBlind bKc bKey → FunctionOracleComp Unit Bool) :
    ProbComp.eval (pcPreCompIdealGame (w := w) A) =
      (ProbComp.eval (S.encaps pk)).bind fun enc =>
      (BitString.uniformList w).bind fun rawOtp => (BitString.uniformList w).bind fun rawPc =>
      let (st, ch) := pcChallengeOfEnc enc kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
        (fun _ _ => pcKdfSplit rawPc)
      (ProbOracleComp.runWith (roDistHandler w)
        (A ⟨ch.encC, ch.clientConfirm, st.serverConfirm, st.serverKey⟩) []).map Prod.fst := by
  simp only [pcPreCompIdealGame, pcChallengeOfEnc, pcKdfSplit, ProbOracleComp.eval_runState,
    eval_roHandler, eval_sampleBits, pmf_norm]
  have hinner (enc : BitString bCt × K) :
      ((BitString.uniformList w).bind fun rawOtp => (BitString.uniformList w).bind fun rawPc =>
        (ProbOracleComp.runWith (roDistHandler w)
          (A ⟨pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp),
            BitString.ofList bKc rawPc, BitString.ofList bKc (rawPc.drop bKc),
            BitString.ofList bKey (rawPc.drop (bKc + bKc))⟩) []).map Prod.fst) =
      ((PMF.uniformOfFintype (BitString (bCt + bBlind))).bind fun encC =>
        (PMF.uniformOfFintype (BitString bKc)).bind fun cc =>
        (PMF.uniformOfFintype (BitString bKc)).bind fun sc =>
        (PMF.uniformOfFintype (BitString bKey)).bind fun key =>
        (ProbOracleComp.runWith (roDistHandler w) (A ⟨encC, cc, sc, key⟩) []).map Prod.fst) := by
    have h1 : (BitString.uniformList w).map
        (fun rawOtp => pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp)) =
        PMF.uniformOfFintype (BitString (bCt + bBlind)) := by
      rw [show (fun rawOtp => pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind)
          rawOtp)) = pcEncryptPayload enc.1 kemBlind ∘ BitString.ofList (bCt + bBlind) from rfl,
        ← PMF.map_comp, map_ofList_uniformList hbOtp, pc_encC_uniform_of_uniform_otp]
    rw [← h1, PMF.bind_map]
    refine congrArg _ (funext fun rawOtp => ?_)
    have h2 := congrArg (fun μ => μ.bind fun p : BitString bKc × BitString bKc × BitString bKey =>
      match p with
      | (cc, sc, key) =>
        (ProbOracleComp.runWith (roDistHandler w)
          (A ⟨pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp),
            cc, sc, key⟩) []).map Prod.fst) (map_split3Bits_uniformList hbPc)
    simpa only [pmf_norm, Function.comp_def] using h2
  simp_rw [hinner, PMF.bind_const, PMF.map, Function.comp_def]

/-- **Pre-compromise session-key & transcript indistinguishability (§8.1.2):** given an ideal
uniform symmetric-PAKE key `SK ← U(BitString bSk)`, any `qMax`-query ROM adversary distinguishes
real `PC` execution from independent uniform transcript and session key with advantage
`≤ qMax / 2 ^ bSk`. -/
theorem apake_preCompromise_keyInd_le
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (encTh : Th ↪ List Bool) (encK : K ↪ List Bool) (pk : PK) (kemBlind : BitString bBlind)
    (th : Th) (hbOtp : bCt + bBlind ≤ w) (hbPc : bKc + bKc + bKey ≤ w)
    (A : PCView bCt bBlind bKc bKey → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (pcPreCompRealGame (bSk := bSk) (w := w) S encTh encK pk kemBlind th A)
        (pcPreCompIdealGame (w := w) A) ≤
      (qMax : ℝ≥0) / (2 ^ bSk : ℝ≥0) := by
  have hreal : ProbComp.eval (pcPreCompRealGame (bSk := bSk) (w := w) S encTh encK pk kemBlind th
      A) =
      (ProbComp.eval (S.encaps pk)).bind fun enc =>
      (BitString.uniformList w).bind fun rawOtp => (BitString.uniformList w).bind fun rawPc =>
      (PMF.uniformOfFintype (BitString bSk)).bind fun sk =>
      let (st, ch) := pcChallengeOfEnc enc kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
        (fun _ _ => pcKdfSplit rawPc)
      (ProbOracleComp.runWith (roDistHandler w)
        (A ⟨ch.encC, ch.clientConfirm, st.serverConfirm, st.serverKey⟩)
        [(pcConfirmKey encTh encK sk th ch.encC enc.2, rawPc), (pcOtpKey sk, rawOtp)]).map
        Prod.fst := by
    simp only [pcPreCompRealGame, ProbOracleComp.eval_runState, eval_roHandler, eval_sampleBits,
      BitString.eval_sampleList, pmf_norm]
    pmf_swap
  rw [Experiment.advantage, hreal, eval_pcPreCompIdealGame S pk kemBlind hbOtp hbPc A,
    ← Game.closeTo_iff_advantage_le, coe_nat_div_pow_eq_mul_inv]
  dsimp only [pcChallengeOfEnc, pcKdfSplit]
  peel_binds enc rawOtp rawPc
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
    closeTo_drop_two_cache_entries (α := BitString bSk) w
      (fun sk => pcConfirmKey encTh encK sk th
        (pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp)) enc.2)
      (pcOtpKey (bSk := bSk))
      (fun _ _ he => congrArg PCQuery.sk
        ((encPCQuery encTh encK).injective (List.append_cancel_left he)))
      (fun _ _ he => (encBitString bSk).injective (List.append_cancel_left he))
      (fun _ _ he => (pc_tag_disj encTh encK _ _ _ _ _ he.symm).elim)
      rawPc rawOtp [] _ (hQ _)

/-- Pre-compromise server-impersonation (`client_confirm` forgery) experiment (§8.1.2): against
uniform `SK`, the adversary speaks first with `ch : PCChallenge`, and the honest client runs
`pcRespond` using lazy-RO `KDF(SK, "OTP")` and `KDF(SK, "PC" || ...)` queries, accepting iff
`pcRespond` returns `some _`. Defined directly as a distribution-level `Game` via `roDistHandler`
so the forgery bound applies `ro_bind_check_le_with_init` directly. -/
noncomputable def pcPreCompClientConfirmForgeGame
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (encTh : Th ↪ List Bool) (encK : K ↪ List Bool) (seed : Seed) (th : Th)
    (F : FunctionOracleComp Unit (PCChallenge bCt bBlind bKc)) : Game :=
  (PMF.uniformOfFintype (BitString bSk)).bind fun sk =>
  (ProbOracleComp.runWith (roDistHandler w) F []).bind fun (ch, cache) =>
  (roDistHandler w ((), pcOtpKey sk) cache).bind fun (rawOtp, cache₁) =>
  let otpPad := BitString.ofList (bCt + bBlind) rawOtp
  let (ct, kemBlind) := pcDecryptPayload ch.encC otpPad
  let keys := S.deriveKeyPair (S.deriveKemSeed seed kemBlind)
  match S.decaps keys.2 ct with
  | none => PMF.pure (pcRespond S seed otpPad (fun _ _ => pcKdfSplit (bKey := 0) []) ch).isSome
  | some k =>
    (roDistHandler w ((), pcConfirmKey encTh encK sk th ch.encC k) cache₁).map fun (rawPc, _) =>
      (pcRespond S seed otpPad (fun _ _ => pcKdfSplit (bKey := 0) rawPc) ch).isSome

private noncomputable def pcClientConfirmCheck
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (encTh : Th ↪ List Bool) (encK : K ↪ List Bool) (seed : Seed) (th : Th)
    (sk : BitString bSk) (ch : PCChallenge bCt bBlind bKc)
    (cache : List (List Bool × List Bool)) : Game :=
  (roDistHandler w ((), pcOtpKey sk) cache).bind fun (rawOtp, cache₁) =>
  let otpPad := BitString.ofList (bCt + bBlind) rawOtp
  let (ct, kemBlind) := pcDecryptPayload ch.encC otpPad
  let keys := S.deriveKeyPair (S.deriveKemSeed seed kemBlind)
  match S.decaps keys.2 ct with
  | none => PMF.pure (pcRespond S seed otpPad (fun _ _ => pcKdfSplit (bKey := 0) []) ch).isSome
  | some k =>
    (roDistHandler w ((), pcConfirmKey encTh encK sk th ch.encC k) cache₁).map fun (rawPc, _) =>
      (pcRespond S seed otpPad (fun _ _ => pcKdfSplit (bKey := 0) rawPc) ch).isSome

private theorem succProbability_rawPc_verify_eq {α : Type} {bKc bKey w : ℕ} (hbKc : bKc + bKc ≤ w)
    (μ : PMF α) (run : α → BitString bKc → PMF (BitString bKc)) :
    Game.succProbability (μ.bind fun a => (BitString.uniformList w).bind fun rawPc =>
        (run a (BitString.ofList bKc rawPc)).map fun sc' =>
          (pcVerify (bKey := bKey) ⟨BitString.ofList bKc (rawPc.drop bKc),
            BitString.ofList bKey (rawPc.drop (bKc + bKc))⟩ sc').isSome) =
      (2 ^ bKc : ℝ≥0)⁻¹ := by
  have hg : (μ.bind fun a => (BitString.uniformList w).bind fun rawPc =>
        (run a (BitString.ofList bKc rawPc)).map fun sc' =>
          (pcVerify (bKey := bKey) ⟨BitString.ofList bKc (rawPc.drop bKc),
            BitString.ofList bKey (rawPc.drop (bKc + bKc))⟩ sc').isSome) =
      (μ.bind fun a => (PMF.uniformOfFintype (BitString bKc)).map fun cc => (a, cc)).bind
        fun st => (PMF.uniformOfFintype (BitString bKc)).bind fun sc =>
          (run st.1 st.2).map fun sc' => decide (sc' = sc) := by
    have hv (sc sc' : BitString bKc) (key : BitString bKey) :
        (pcVerify ⟨sc, key⟩ sc').isSome = decide (sc' = sc) := by
      simp only [isSome_pcVerify, eq_comm]
    simp only [hv, pmf_norm]
    refine congrArg _ (funext fun a => ?_)
    have hsp := congrArg (fun ν => ν.bind fun p : BitString bKc × BitString bKc =>
      (run a p.1).map fun sc' => decide (sc' = p.2)) (map_splitBits_uniformList hbKc)
    simpa only [pmf_norm, Function.comp_def] using hsp
  rw [hg, Game.succProbability_bind_uniformOfFintype_decide_eq, BitString.card, Nat.cast_pow,
    Nat.cast_ofNat]

private theorem pcClientConfirm_miss_le
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (encTh : Th ↪ List Bool) (encK : K ↪ List Bool) (seed : Seed) (th : Th) (hbKc : bKc ≤ w)
    (sk : BitString bSk) (ch : PCChallenge bCt bBlind bKc) (pre : List (List Bool × List Bool))
    (hpre : ∀ e ∈ pre, ¬ (e.1 = pcOtpKey sk ∨
      ∃ (th' : Th) (encC' : BitString (bCt + bBlind)) (k' : K),
        e.1 = pcConfirmKey (bCt := bCt) (bBlind := bBlind) encTh encK sk th' encC' k')) :
    pcClientConfirmCheck (w := w) S encTh encK seed th sk ch pre true ≤ (2 ^ bKc : ℝ≥0∞)⁻¹ := by
  have hlkO : pre.lookup (pcOtpKey sk) = none :=
    List.lookup_eq_none_iff.2 fun e he => bne_iff_ne.2 fun hq => hpre e he (Or.inl hq.symm)
  dsimp only [pcClientConfirmCheck, roDistHandler]
  rw [Cslib.memoize_of_none _ _ _ hlkO]
  simp only [pmf_norm, PMF.bind_apply]
  refine (tsum_le_tsum fun rawOtp => mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  set otpPad := BitString.ofList (bCt + bBlind) rawOtp
  cases hdec : S.decaps (S.deriveKeyPair
      (S.deriveKemSeed seed (pcDecryptPayload ch.encC otpPad).2)).2
      (pcDecryptPayload ch.encC otpPad).1 with
  | none => simp [pcRespond, hdec]
  | some k =>
    have hlkP : pre.lookup (pcConfirmKey encTh encK sk th ch.encC k) = none :=
      List.lookup_eq_none_iff.2 fun e he => bne_iff_ne.2 fun hq =>
        hpre e he (Or.inr ⟨th, ch.encC, k, hq.symm⟩)
    have hlkC : ((pcOtpKey sk, rawOtp) :: pre).lookup
        (pcConfirmKey encTh encK sk th ch.encC k) = none := by
      simp [List.lookup_cons,
        beq_eq_false_iff_ne.mpr (pc_tag_disj encTh encK sk sk th ch.encC k).symm, hlkP]
    dsimp only
    rw [Cslib.memoize_of_none _ _ _ hlkC]
    simp only [pmf_norm]
    have hresp : (fun v => (pcRespond S seed otpPad
        (fun _ _ => pcKdfSplit (bKey := 0) v) ch).isSome) =
        (fun x => decide (x = ch.clientConfirm)) ∘ BitString.ofList bKc := by
      funext v
      simp only [Function.comp_apply, pcRespond, pcKdfSplit, hdec]
      split_ifs with heq <;> simp [heq]
    change ((BitString.uniformList w).map fun v => (pcRespond S seed otpPad
      (fun _ _ => pcKdfSplit (bKey := 0) v) ch).isSome) true ≤ _
    simp only [hresp, ← PMF.map_comp, map_ofList_uniformList hbKc, PMF.map_decide_eq_apply_true,
      PMF.uniformOfFintype_apply, BitString.card, Nat.cast_pow, Nat.cast_ofNat, le_rfl]

/-- **Pre-compromise server-impersonation (`client_confirm` forgery) bound (§8.1.2):** without
knowing uniform `SK`, forging a `PCChallenge` accepted by `pcRespond` succeeds with probability
`≤ qMax / 2 ^ bSk + 1 / 2 ^ bKc`. -/
theorem apake_preCompromise_clientConfirm_auth_le
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (encTh : Th ↪ List Bool) (encK : K ↪ List Bool) (seed : Seed) (th : Th) (hbKc : bKc ≤ w)
    (F : FunctionOracleComp Unit (PCChallenge bCt bBlind bKc))
    {qMax : ℕ} (hQ : F.IsQueryBounded qMax) :
    Game.succProbability (pcPreCompClientConfirmForgeGame (bSk := bSk) (w := w) S encTh encK
        seed th F) ≤
      (qMax : ℝ≥0) / (2 ^ bSk : ℝ≥0) + (2 ^ bKc : ℝ≥0)⁻¹ := by
  let pred (key : List Bool) (sk : BitString bSk) : Prop :=
    key = pcOtpKey sk ∨
    ∃ (th' : Th) (encC' : BitString (bCt + bBlind)) (k' : K),
      key = pcConfirmKey (bCt := bCt) (bBlind := bBlind) encTh encK sk th' encC' k'
  have hsub : ∀ key, {sk : BitString bSk | pred key sk}.Subsingleton := by
    intro key
    rintro s₁ (h₁ | ⟨t₁, e₁, k₁, h₁⟩) s₂ (h₂ | ⟨t₂, e₂, k₂, h₂⟩)
    · exact (encBitString bSk).injective (List.append_cancel_left (h₁.symm.trans h₂))
    · exact (pc_tag_disj encTh encK s₁ s₂ t₂ e₂ k₂ (h₁.symm.trans h₂)).elim
    · exact (pc_tag_disj encTh encK s₂ s₁ t₁ e₁ k₁ (h₂.symm.trans h₁)).elim
    · exact congrArg PCQuery.sk
        ((encPCQuery encTh encK).injective (List.append_cancel_left (h₁.symm.trans h₂)))
  refine ENNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability_ennreal, ENNReal.coe_add, coe_nat_div_pow_eq_mul_inv,
    ENNReal.coe_inv (pow_ne_zero bKc two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat]
  simpa only [pcPreCompClientConfirmForgeGame, pcClientConfirmCheck, BitString.card, Nat.cast_pow,
    Nat.cast_ofNat] using
    ro_bind_check_le_with_init (α := BitString bSk) w (fun _ => [])
      (pcClientConfirmCheck (w := w) S encTh encK seed th)
      pred hsub (fun _ _ h => (List.not_mem_nil h).elim)
      (fun sk ch pre hpre => by
        rw [List.append_nil]
        exact pcClientConfirm_miss_le S encTh encK seed th hbKc sk ch pre hpre)
      F hQ

/-- Pre-compromise client-impersonation (`server_confirm` forgery) experiment (§8.1.2): honest
server runs `pcChallengeOfEnc` over uniform `SK`, populates `H("OTP", SK)` and
`H("PC", SK, th, enc_c, k)` in the lazy RO, sends `ch : PCChallenge` to `F`, and accepts iff
`pcVerify st out.1` succeeds. -/
noncomputable def pcPreCompServerConfirmForgeGame
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (encTh : Th ↪ List Bool) (encK : K ↪ List Bool) (pk : PK) (kemBlind : BitString bBlind)
    (th : Th)
    (F : PCChallenge bCt bBlind bKc → FunctionOracleComp Unit (BitString bKc)) : Experiment := do
  let sk ← sampleBits bSk
  let enc ← S.encaps pk
  let rawOtp ← BitString.sampleList w
  let rawPc ← BitString.sampleList w
  let (st, ch) := pcChallengeOfEnc enc kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
    (fun _ _ => pcKdfSplit (bKey := 0) rawPc)
  let initCache : List (List Bool × List Bool) :=
    [(pcConfirmKey encTh encK sk th ch.encC enc.2, rawPc), (pcOtpKey sk, rawOtp)]
  let out ← ((F ch).runState (roHandler w)).run initCache
  return (pcVerify st out.1).isSome

/-- **Pre-compromise client-impersonation (`server_confirm` forgery) bound (§8.1.2):** after
observing `PC.Challenge` under uniform `SK`, any `qMax`-query ROM forger passes `pcVerify` with
probability `≤ qMax / 2 ^ bSk + 1 / 2 ^ bKc`. -/
theorem apake_preCompromise_serverConfirm_auth_le
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (encTh : Th ↪ List Bool) (encK : K ↪ List Bool) (pk : PK) (kemBlind : BitString bBlind)
    (th : Th) (hbKc : bKc + bKc ≤ w)
    (F : PCChallenge bCt bBlind bKc → FunctionOracleComp Unit (BitString bKc))
    {qMax : ℕ} (hQ : ∀ ch, (F ch).IsQueryBounded qMax) :
    Game.succProbability (ProbComp.eval
        (pcPreCompServerConfirmForgeGame (bSk := bSk) (w := w) S encTh encK pk kemBlind th F)) ≤
      (qMax : ℝ≥0) / (2 ^ bSk : ℝ≥0) + (2 ^ bKc : ℝ≥0)⁻¹ := by
  let mk (enc : BitString bCt × K) (rawOtp rawPc : List Bool) :=
    pcChallengeOfEnc enc kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
      (fun _ _ => pcKdfSplit (bKc := bKc) (bKey := 0) rawPc)
  let gDrop : Game :=
    (ProbComp.eval (S.encaps pk)).bind fun enc =>
    (BitString.uniformList w).bind fun rawOtp => (BitString.uniformList w).bind fun rawPc =>
    ((ProbOracleComp.runWith (roDistHandler w) (F (mk enc rawOtp rawPc).2) []).map Prod.fst).map
      fun sc' => (pcVerify (mk enc rawOtp rawPc).1 sc').isSome
  have hhop : Game.advantage (ProbComp.eval
      (pcPreCompServerConfirmForgeGame (bSk := bSk) (w := w) S encTh encK pk kemBlind th F)) gDrop ≤
      (qMax : ℝ≥0) / (2 ^ bSk : ℝ≥0) := by
    have hreal : ProbComp.eval (pcPreCompServerConfirmForgeGame (bSk := bSk) (w := w) S encTh encK
        pk kemBlind th F) =
        (ProbComp.eval (S.encaps pk)).bind fun enc =>
        (BitString.uniformList w).bind fun rawOtp => (BitString.uniformList w).bind fun rawPc =>
        let p := mk enc rawOtp rawPc
        ((PMF.uniformOfFintype (BitString bSk)).bind fun sk =>
          (ProbOracleComp.runWith (roDistHandler w) (F p.2)
            [(pcConfirmKey encTh encK sk th p.2.encC enc.2, rawPc), (pcOtpKey sk, rawOtp)]).map
            Prod.fst).map fun sc' => (pcVerify p.1 sc').isSome := by
      simp only [pcPreCompServerConfirmForgeGame, mk, ProbOracleComp.eval_runState, eval_roHandler,
        eval_sampleBits, BitString.eval_sampleList, pmf_norm]
      pmf_swap
    rw [hreal, ← Game.closeTo_iff_advantage_le, coe_nat_div_pow_eq_mul_inv]
    dsimp only [gDrop]
    peel_binds enc rawOtp rawPc
    simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
      (closeTo_drop_two_cache_entries (α := BitString bSk) w
        (fun sk => pcConfirmKey encTh encK sk th (mk enc rawOtp rawPc).2.encC enc.2)
        (pcOtpKey (bSk := bSk))
        (fun _ _ he => congrArg PCQuery.sk
          ((encPCQuery encTh encK).injective (List.append_cancel_left he)))
        (fun _ _ he => (encBitString bSk).injective (List.append_cancel_left he))
        (fun _ _ he => (pc_tag_disj encTh encK _ _ _ _ _ he.symm).elim)
        rawPc rawOtp [] _ (hQ _)).map _
  have hguess : Game.succProbability gDrop = (2 ^ bKc : ℝ≥0)⁻¹ := by
    have hg : gDrop =
        ((ProbComp.eval (S.encaps pk)).bind fun enc =>
          (BitString.uniformList w).map fun rawOtp =>
            pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp)).bind
          fun encC => (BitString.uniformList w).bind fun rawPc =>
          ((ProbOracleComp.runWith (roDistHandler w)
            (F ⟨encC, BitString.ofList bKc rawPc⟩) []).map Prod.fst).map fun sc' =>
            (pcVerify (bKey := 0) ⟨BitString.ofList bKc (rawPc.drop bKc),
              BitString.ofList 0 (rawPc.drop (bKc + bKc))⟩ sc').isSome := by
      simp only [gDrop, mk, pcChallengeOfEnc, pcKdfSplit, pmf_norm, Function.comp_def]
    rw [hg]
    exact succProbability_rawPc_verify_eq (bKey := 0) hbKc _
      (fun encC cc => (ProbOracleComp.runWith (roDistHandler w) (F ⟨encC, cc⟩) []).map Prod.fst)
  simpa only [hguess, add_comm] using Game.succProbability_le_add_of_advantage_le hhop

end PreCompromise

/-! ### Section 4: Post-Compromise (Stolen Verifier) Security Reductions (§8.1, §11.5) -/

section PostCompromise
variable {bSk bCt bBlind bKc bKey w : ℕ} {Seed V PK SK Th K : Type}

/-- Explicit single-session KEM `IND-CPA` reduction for post-compromise session-key
indistinguishability (§8.1, §11.5), forming `(st, chPc)` directly via `pcChallengeOfEnc`. -/
noncomputable def apakeKemDistinguisher (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk) (th : Th)
    (A : PCPostCompView bCt bBlind bKc bKey V PK → FunctionOracleComp Unit Bool)
    (ch : KEM.Challenge PK (BitString bCt) K) : Experiment := do
  let rawOtp ← BitString.sampleList w
  let rawPc ← BitString.sampleList w
  let (st, chPc) := pcChallengeOfEnc (ch.ct, ch.key) kemBlind
    (BitString.ofList (bCt + bBlind) rawOtp) (fun _ _ => pcKdfSplit rawPc)
  let initCache : List (List Bool × List Bool) :=
    [(pcConfirmKey encTh encK sk th chPc.encC ch.key, rawPc), (pcOtpKey sk, rawOtp)]
  let out ← ((A ⟨⟨v, ch.pk, kemBlind⟩,
    ⟨chPc.encC, chPc.clientConfirm, st.serverConfirm, st.serverKey⟩⟩).runState
    (roHandler w)).run initCache
  return out.1

/-- Real post-compromise passive `PC` game (§8.1, §11.5): adversary receives stolen verifier
`(v, pk, kem_blind)` (with `v` fixed independently of `sampleSeed`, reflecting an uninverted KSF),
knows `SK` and `th`, and observes the `PC` transcript and session key (`th_out` omitted). -/
noncomputable def pcPostCompRealGame
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (sampleSeed : ProbComp Seed) (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk) (th : Th)
    (A : PCPostCompView bCt bBlind bKc bKey V PK → FunctionOracleComp Unit Bool) : Experiment := do
  let keys ← (S.toKEMForBlind sampleSeed kemBlind).keyGen
  let enc ← S.encaps keys.1
  apakeKemDistinguisher (w := w) encTh encK v kemBlind sk th A ⟨keys.1, enc.1, enc.2⟩

/-- Ideal post-compromise passive `PC` game: real `pk` and `enc_c` (with consistent `H("OTP", SK)`
in the RO cache), but independent uniform `(client_confirm, server_confirm, session_key)`. -/
noncomputable def pcPostCompIdealGame
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (sampleSeed : ProbComp Seed) (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk)
    (A : PCPostCompView bCt bBlind bKc bKey V PK → FunctionOracleComp Unit Bool) : Experiment := do
  let keys ← (S.toKEMForBlind sampleSeed kemBlind).keyGen
  let enc ← S.encaps keys.1
  let rawOtp ← BitString.sampleList w
  let encC := pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
  let cc ← sampleBits bKc
  let sc ← sampleBits bKc
  let key ← sampleBits bKey
  let out ← ((A ⟨⟨v, keys.1, kemBlind⟩, ⟨encC, cc, sc, key⟩⟩).runState (roHandler w)).run
    [(pcOtpKey sk, rawOtp)]
  return out.1

/-- Fixed-parameter strict-PPT (`IsPPTOn`) certificate for `apakeKemDistinguisher` (at fixed bit
widths; family-uniform lifting over a security parameter `n : ℕ` is tracked in `#18075`). -/
theorem isPPTOn_apakeKemDistinguisher (encV : V ↪ List Bool) (encPK : PK ↪ List Bool)
    (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk) (th : Th)
    {A : PCPostCompView bCt bBlind bKc bKey V PK → FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn (encPCPostCompView encV encPK) encBool A) :
    IsPPTOn (encKemChallenge encPK (encBitString bCt) encK) encBool
      (apakeKemDistinguisher (w := w) encTh encK v kemBlind sk th A) := by
  have hrun : IsPPTOn
      (encProd (encPCPostCompView encV encPK) (encMemoCache encBits encBits)) encBool
      (fun p => Prod.fst <$> ((A p.1).runState (roHandler w)).run p.2) :=
    (isPPTOn_runState_roHandler w hA (by fun_prop) (by fun_prop)).map (by fun_prop)
  have hprep : IsPPTOn (encKemChallenge encPK (encBitString bCt) encK)
      (encProd (encPCPostCompView encV encPK) (encMemoCache encBits encBits)) (fun ch => do
        let rawOtp ← BitString.sampleList w; let rawPc ← BitString.sampleList w
        let encC := pcEncryptPayload ch.ct kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
        return (⟨⟨v, ch.pk, kemBlind⟩, ⟨encC, BitString.ofList bKc rawPc,
          BitString.ofList bKc (rawPc.drop bKc), BitString.ofList bKey (rawPc.drop (bKc + bKc))⟩⟩,
          [(pcConfirmKey encTh encK sk th encC ch.key, rawPc), (pcOtpKey sk, rawOtp)])) := by
    realize_ppt [pcConfirmKey, pcOtpKey, tagPc, tagOtp]
  exact (hprep.bind hrun).congr fun ch => by
    simp only [apakeKemDistinguisher, pcChallengeOfEnc, pcKdfSplit, pmf_norm, PMF.map,
      Function.comp_def]

private theorem closeTo_drop_pcConfirmKey [Fintype K] [Nonempty K] {α : Type}
    (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (sk : BitString bSk) (th : Th) (encC : BitString (bCt + bBlind)) (rawPc rawOtp : List Bool)
    (prog : FunctionOracleComp Unit α) {qMax : ℕ} (hQ : prog.IsQueryBounded qMax) :
    CloseTo
      ((PMF.uniformOfFintype K).bind fun k =>
        (ProbOracleComp.runWith (roDistHandler w) prog
          [(pcConfirmKey encTh encK sk th encC k, rawPc), (pcOtpKey sk, rawOtp)]).map Prod.fst)
      ((ProbOracleComp.runWith (roDistHandler w) prog [(pcOtpKey sk, rawOtp)]).map Prod.fst)
      ((qMax : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹) :=
  closeTo_drop_cache_entry w _ (fun _ _ h => congrArg PCQuery.k
    ((encPCQuery encTh encK).injective (List.append_cancel_left h))) _ _ _ hQ

/-- **Single-session post-compromise session-key indistinguishability (§8.1, §11.5):** with stolen
server verifier `(v, pk, kem_blind)` (`v` independent of `sampleSeed`) and known `SK`, without a
client `PC.Respond` decapsulation oracle, session-key secrecy reduces to confirmation KEM `IND-CPA`
plus `qMax / |K|`. -/
theorem apake_postCompromise_keyInd_le [Fintype K] [Nonempty K]
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (sampleSeed : ProbComp Seed) (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk) (th : Th)
    {sampleKey : ProbComp K} (hsampleKey : ProbComp.eval sampleKey = PMF.uniformOfFintype K)
    (hbPc : bKc + bKc + bKey ≤ w)
    (A : PCPostCompView bCt bBlind bKc bKey V PK → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ view, (A view).IsQueryBounded qMax) :
    Experiment.advantage
        (pcPostCompRealGame (w := w) S sampleSeed encTh encK v kemBlind sk th A)
        (pcPostCompIdealGame (w := w) S sampleSeed v kemBlind sk A) ≤
      indCpaAdvantage (S.toKEMForBlind sampleSeed kemBlind) sampleKey
        (apakeKemDistinguisher (w := w) encTh encK v kemBlind sk th A) +
      (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0) := by
  let E := S.toKEMForBlind sampleSeed kemBlind
  let D := apakeKemDistinguisher (w := w) encTh encK v kemBlind sk th A
  have hhop : Game.advantage (ProbComp.eval (E.cpaExperiment sampleKey D true))
      (ProbComp.eval (pcPostCompIdealGame (w := w) S sampleSeed v kemBlind sk A)) ≤
      (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0) := by
    have hlhs : ProbComp.eval (E.cpaExperiment sampleKey D true) =
        (ProbComp.eval E.keyGen).bind fun keys => (ProbComp.eval (S.encaps keys.1)).bind fun enc =>
        (BitString.uniformList w).bind fun rawOtp => (BitString.uniformList w).bind fun rawPc =>
        (PMF.uniformOfFintype K).bind fun k =>
        let encC := pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
        (ProbOracleComp.runWith (roDistHandler w)
          (A ⟨⟨v, keys.1, kemBlind⟩, ⟨encC, BitString.ofList bKc rawPc,
            BitString.ofList bKc (rawPc.drop bKc),
            BitString.ofList bKey (rawPc.drop (bKc + bKc))⟩⟩)
          [(pcConfirmKey encTh encK sk th encC k, rawPc), (pcOtpKey sk, rawOtp)]).map Prod.fst :=
      by
      simp only [KEM.cpaExperiment, D, E, SeededKEM.toKEMForBlind, apakeKemDistinguisher,
        pcChallengeOfEnc, pcKdfSplit, ↓reduceIte, hsampleKey, ProbOracleComp.eval_runState,
        eval_roHandler, BitString.eval_sampleList, pmf_norm]
      pmf_swap
    have hrhs : ProbComp.eval (pcPostCompIdealGame (w := w) S sampleSeed v kemBlind sk A) =
        (ProbComp.eval E.keyGen).bind fun keys => (ProbComp.eval (S.encaps keys.1)).bind fun enc =>
        (BitString.uniformList w).bind fun rawOtp => (BitString.uniformList w).bind fun rawPc =>
        let encC := pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
        (ProbOracleComp.runWith (roDistHandler w)
          (A ⟨⟨v, keys.1, kemBlind⟩, ⟨encC, BitString.ofList bKc rawPc,
            BitString.ofList bKc (rawPc.drop bKc),
            BitString.ofList bKey (rawPc.drop (bKc + bKc))⟩⟩)
          [(pcOtpKey sk, rawOtp)]).map Prod.fst := by
      simp only [pcPostCompIdealGame, E, ProbOracleComp.eval_runState, eval_roHandler,
        eval_sampleBits, BitString.eval_sampleList, pmf_norm]
      refine congrArg _ (funext fun keys => congrArg _ (funext fun enc =>
        congrArg _ (funext fun rawOtp => ?_)))
      have hsp := congrArg (fun μ => μ.bind fun
        (p : BitString bKc × BitString bKc × BitString bKey) =>
        match p with
        | (cc, sc, key) =>
          (ProbOracleComp.runWith (roDistHandler w)
            (A ⟨⟨v, keys.1, kemBlind⟩,
              ⟨pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp),
                cc, sc, key⟩⟩) [(pcOtpKey sk, rawOtp)]).map Prod.fst)
        (map_split3Bits_uniformList hbPc)
      simpa only [pmf_norm, PMF.map, PMF.pure_bind, Function.comp_def] using hsp.symm
    rw [hlhs, hrhs, ← Game.closeTo_iff_advantage_le, coe_nat_div_eq_mul_inv Fintype.card_ne_zero]
    peel_binds keys enc rawOtp rawPc
    exact closeTo_drop_pcConfirmKey encTh encK sk th _ rawPc rawOtp _ (hQ _)
  have hreal : ProbComp.eval (pcPostCompRealGame (w := w) S sampleSeed encTh encK v kemBlind sk th
      A) = ProbComp.eval (E.cpaExperiment sampleKey D false) := by
    simp only [KEM.cpaExperiment, pcPostCompRealGame, E, D, SeededKEM.toKEMForBlind,
      Bool.false_eq_true, ↓reduceIte, pmf_norm]
  simp only [Experiment.advantage, indCpaAdvantage, hreal]
  game_trans [ProbComp.eval (E.cpaExperiment sampleKey D true)] using [le_rfl, hhop]

/-- Explicit single-session KEM `IND-CPA` reduction for post-compromise client impersonation
(`server_confirm` forgery), using `pcChallengeOfEnc` and `pcVerify` directly. -/
noncomputable def apakeKemForgeDistinguisher (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk) (th : Th)
    (F : PCForgeView bCt bBlind bKc V PK → FunctionOracleComp Unit (BitString bKc))
    (ch : KEM.Challenge PK (BitString bCt) K) : Experiment := do
  let rawOtp ← BitString.sampleList w
  let rawPc ← BitString.sampleList w
  let (st, chPc) := pcChallengeOfEnc (ch.ct, ch.key) kemBlind
    (BitString.ofList (bCt + bBlind) rawOtp) (fun _ _ => pcKdfSplit (bKey := 0) rawPc)
  let initCache : List (List Bool × List Bool) :=
    [(pcConfirmKey encTh encK sk th chPc.encC ch.key, rawPc), (pcOtpKey sk, rawOtp)]
  let out ← ((F ⟨⟨v, ch.pk, kemBlind⟩, chPc⟩).runState (roHandler w)).run initCache
  return (pcVerify st out.1).isSome

/-- Single-session post-compromise client-impersonation experiment (§8.1, §11.5): adversary holds
stolen verifier `(v, pk, kem_blind)` (`v` fixed independently of `sampleSeed`) and known `SK`,
receives `PC.Challenge` `(enc_c, client_confirm)` (without a client `PC.Respond` decapsulation
oracle), queries `H`, and attempts to pass `pcVerify`. -/
noncomputable def pcPostCompForgeGame
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (sampleSeed : ProbComp Seed) (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk) (th : Th)
    (F : PCForgeView bCt bBlind bKc V PK → FunctionOracleComp Unit (BitString bKc)) :
    Experiment := do
  let keys ← (S.toKEMForBlind sampleSeed kemBlind).keyGen
  let enc ← S.encaps keys.1
  apakeKemForgeDistinguisher (w := w) encTh encK v kemBlind sk th F ⟨keys.1, enc.1, enc.2⟩

private noncomputable def pcPostCompForgeDropGame
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (sampleSeed : ProbComp Seed) (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk)
    (F : PCForgeView bCt bBlind bKc V PK → FunctionOracleComp Unit (BitString bKc)) : Game :=
  (ProbComp.eval (S.toKEMForBlind sampleSeed kemBlind).keyGen).bind fun keys =>
  (ProbComp.eval (S.encaps keys.1)).bind fun enc =>
  (BitString.uniformList w).bind fun rawOtp => (BitString.uniformList w).bind fun rawPc =>
  let (st, chPc) := pcChallengeOfEnc enc kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
    (fun _ _ => pcKdfSplit (bKey := 0) rawPc)
  ((ProbOracleComp.runWith (roDistHandler w) (F ⟨⟨v, keys.1, kemBlind⟩, chPc⟩)
    [(pcOtpKey sk, rawOtp)]).map Prod.fst).map fun sc' => (pcVerify st sc').isSome

private theorem succProbability_pcPostCompForgeDropGame
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (sampleSeed : ProbComp Seed) (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk)
    (hbKc : bKc + bKc ≤ w)
    (F : PCForgeView bCt bBlind bKc V PK → FunctionOracleComp Unit (BitString bKc)) :
    Game.succProbability (pcPostCompForgeDropGame (w := w) S sampleSeed v kemBlind sk F) =
      (2 ^ bKc : ℝ≥0)⁻¹ := by
  let run (p : PK × BitString (bCt + bBlind) × List Bool) (cc : BitString bKc) :
      PMF (BitString bKc) :=
    let (pk, encC, rawOtp) := p
    (ProbOracleComp.runWith (roDistHandler w) (F ⟨⟨v, pk, kemBlind⟩, ⟨encC, cc⟩⟩)
      [(pcOtpKey sk, rawOtp)]).map Prod.fst
  have hg : pcPostCompForgeDropGame (w := w) S sampleSeed v kemBlind sk F =
      ((ProbComp.eval (S.toKEMForBlind sampleSeed kemBlind).keyGen).bind fun keys =>
        (ProbComp.eval (S.encaps keys.1)).bind fun enc =>
        (BitString.uniformList w).map fun rawOtp =>
          (keys.1, pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp),
            rawOtp)).bind fun p => (BitString.uniformList w).bind fun rawPc =>
        (run p (BitString.ofList bKc rawPc)).map fun sc' =>
          (pcVerify (bKey := 0) ⟨BitString.ofList bKc (rawPc.drop bKc),
            BitString.ofList 0 (rawPc.drop (bKc + bKc))⟩ sc').isSome := by
    simp only [pcPostCompForgeDropGame, run, pcChallengeOfEnc, pcKdfSplit, pmf_norm,
      Function.comp_def]
  rw [hg]
  exact succProbability_rawPc_verify_eq hbKc _ run

private structure PCForgeRunInput (bCt bBlind bKc : ℕ) (V PK : Type) where
  view : PCForgeView bCt bBlind bKc V PK
  cache : List (List Bool × List Bool)
  expectedConfirm : BitString bKc

private enc_structure encPCForgeRunInput (encV : V ↪ List Bool) (encPK : PK ↪ List Bool) :
    PCForgeRunInput bCt bBlind bKc V PK where
  view : (encPCForgeView (bCt := bCt) (bBlind := bBlind) (bKc := bKc) encV encPK),
  cache : (encMemoCache encBits encBits),
  expectedConfirm : (encBitString bKc)

/-- Fixed-parameter strict-PPT (`IsPPTOn`) certificate for `apakeKemForgeDistinguisher` (at fixed
bit widths; family-uniform lifting over a security parameter `n : ℕ` is tracked in `#18075`). -/
theorem isPPTOn_apakeKemForgeDistinguisher (encV : V ↪ List Bool) (encPK : PK ↪ List Bool)
    (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk) (th : Th)
    {F : PCForgeView bCt bBlind bKc V PK → FunctionOracleComp Unit (BitString bKc)}
    (hF : IsOraclePPTOn (encPCForgeView encV encPK) (encBitString bKc) F) :
    IsPPTOn (encKemChallenge encPK (encBitString bCt) encK) encBool
      (apakeKemForgeDistinguisher (w := w) encTh encK v kemBlind sk th F) := by
  have hrun : IsPPTOn (encPCForgeRunInput encV encPK) encBool
      (fun inp => (fun out => decide (inp.expectedConfirm = out.1)) <$>
        ((F inp.view).runState (roHandler w)).run inp.cache) :=
    (isPPTOn_runState_roHandler w hF
      (prepare := PCForgeRunInput.view) (initial := PCForgeRunInput.cache)
      (by fun_prop) (by fun_prop)).map_with
      (ComputableInPolyTime.decide_eq' (encB := encBitString bKc) (by polytime) (by polytime))
  have hprep : IsPPTOn (encKemChallenge encPK (encBitString bCt) encK)
      (encPCForgeRunInput encV encPK) (fun ch => do
        let rawOtp ← BitString.sampleList w; let rawPc ← BitString.sampleList w
        let encC := pcEncryptPayload ch.ct kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
        return ⟨⟨⟨v, ch.pk, kemBlind⟩, ⟨encC, BitString.ofList bKc rawPc⟩⟩,
          [(pcConfirmKey encTh encK sk th encC ch.key, rawPc), (pcOtpKey sk, rawOtp)],
          BitString.ofList bKc (rawPc.drop bKc)⟩) := by
    realize_ppt [pcConfirmKey, pcOtpKey, tagPc, tagOtp]
  exact (hprep.bind hrun).congr fun ch => by
    simp only [apakeKemForgeDistinguisher, pcChallengeOfEnc, pcKdfSplit, isSome_pcVerify,
      pmf_norm, PMF.map, Function.comp_def]

/-- **Single-session post-compromise client-impersonation resistance (§8.1, §11.5):** with stolen
server verifier `(v, pk, kem_blind)` (`v` independent of `sampleSeed`) and known `SK`, without a
client `PC.Respond` decapsulation oracle (§11.5 requires `IND-CCA` when a decapsulation oracle is
exposed), passing `pcVerify` succeeds with probability at most
`indCpaAdvantage + qMax / |K| + 1 / 2 ^ bKc`. -/
theorem apake_postCompromise_clientAuth_le [Fintype K] [Nonempty K]
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (sampleSeed : ProbComp Seed) (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk) (th : Th)
    {sampleKey : ProbComp K} (hsampleKey : ProbComp.eval sampleKey = PMF.uniformOfFintype K)
    (hbKc : bKc + bKc ≤ w)
    (F : PCForgeView bCt bBlind bKc V PK → FunctionOracleComp Unit (BitString bKc))
    {qMax : ℕ} (hQ : ∀ view, (F view).IsQueryBounded qMax) :
    Game.succProbability
        (ProbComp.eval (pcPostCompForgeGame (w := w) S sampleSeed encTh encK v kemBlind sk th F)) ≤
      indCpaAdvantage (S.toKEMForBlind sampleSeed kemBlind) sampleKey
        (apakeKemForgeDistinguisher (w := w) encTh encK v kemBlind sk th F) +
      (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0) + (2 ^ bKc : ℝ≥0)⁻¹ := by
  let E := S.toKEMForBlind sampleSeed kemBlind
  let D := apakeKemForgeDistinguisher (w := w) encTh encK v kemBlind sk th F
  let gIndT := ProbComp.eval (E.cpaExperiment sampleKey D true)
  let gDrop := pcPostCompForgeDropGame (w := w) S sampleSeed v kemBlind sk F
  have hhop : Game.advantage gIndT gDrop ≤ (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0) := by
    have hlhs : gIndT =
        (ProbComp.eval E.keyGen).bind fun keys => (ProbComp.eval (S.encaps keys.1)).bind fun enc =>
        (BitString.uniformList w).bind fun rawOtp => (BitString.uniformList w).bind fun rawPc =>
        let (st, chPc) := pcChallengeOfEnc enc kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
          (fun _ _ => pcKdfSplit (bKey := 0) rawPc)
        ((PMF.uniformOfFintype K).bind fun k =>
          (ProbOracleComp.runWith (roDistHandler w) (F ⟨⟨v, keys.1, kemBlind⟩, chPc⟩)
            [(pcConfirmKey encTh encK sk th chPc.encC k, rawPc), (pcOtpKey sk, rawOtp)]).map
            Prod.fst).map fun sc' => (pcVerify st sc').isSome := by
      simp only [gIndT, KEM.cpaExperiment, D, E, SeededKEM.toKEMForBlind,
        apakeKemForgeDistinguisher, pcChallengeOfEnc, pcKdfSplit, ↓reduceIte, hsampleKey,
        ProbOracleComp.eval_runState, eval_roHandler, BitString.eval_sampleList, pmf_norm]
      pmf_swap
    rw [hlhs, ← Game.closeTo_iff_advantage_le, coe_nat_div_eq_mul_inv Fintype.card_ne_zero]
    dsimp only [gDrop, pcPostCompForgeDropGame]
    peel_binds keys enc rawOtp rawPc
    exact (closeTo_drop_pcConfirmKey encTh encK sk th _ rawPc rawOtp _ (hQ _)).map _
  have hguess := succProbability_pcPostCompForgeDropGame (w := w) S sampleSeed v kemBlind sk hbKc F
  rw [show ProbComp.eval (pcPostCompForgeGame (w := w) S sampleSeed encTh encK v kemBlind sk th F) =
    ProbComp.eval (E.cpaExperiment sampleKey D false) by
    simp only [KEM.cpaExperiment, pcPostCompForgeGame, E, D, SeededKEM.toKEMForBlind,
      Bool.false_eq_true, ↓reduceIte, pmf_norm]]
  calc Game.succProbability (ProbComp.eval (E.cpaExperiment sampleKey D false))
      ≤ Game.succProbability gIndT + indCpaAdvantage E sampleKey D :=
        Game.succProbability_le_add_of_advantage_le le_rfl
    _ ≤ (Game.succProbability gDrop + (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0)) +
          indCpaAdvantage E sampleKey D := by
        gcongr
        exact Game.succProbability_le_add_of_advantage_le hhop
    _ = indCpaAdvantage E sampleKey D + (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0) +
          (2 ^ bKc : ℝ≥0)⁻¹ := by
        rw [hguess]
        ring

end PostCompromise

/-! ### Section 5: Concrete Non-Vacuity Witnesses (Pre- and Post-Compromise) -/

section Witnesses

private noncomputable def toySeededKEM :
    SeededKEM (BitString 8) (BitString 8) (BitString 8) (BitString 8) (BitString 8) (BitString 8)
    where
  deriveKemSeed seed blind := seed + blind
  deriveKeyPair s := (s, s)
  encaps _ := do
    let k ← sampleBits 8
    return (k, k)
  decaps _ ct := some ct

private theorem toySeededKEM_correctFor (seed blind : BitString 8) :
    toySeededKEM.CorrectFor seed blind := by
  intro ct k hmem
  simp only [toySeededKEM, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
  obtain ⟨x, _, hx⟩ := hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
  rfl

private example (seed blind : BitString 8) (otpPad : BitString 16)
    (kdfPc : BitString 16 → BitString 8 → BitString 8 × BitString 8 × BitString 8)
    (st : PCServerState 8 8) (ch : PCChallenge 8 8 8)
    (hmem : (st, ch) ∈ (ProbComp.eval (pcChallenge toySeededKEM
      (toySeededKEM.deriveKeyPair (toySeededKEM.deriveKemSeed seed blind)).1 blind otpPad
      kdfPc)).support) :
    ∃ out : PCClientOutput 8 8,
      pcRespond toySeededKEM seed otpPad kdfPc ch = some out ∧
      pcVerify st out.serverConfirm = some out.clientKey :=
  pc_honest_complete toySeededKEM seed blind (toySeededKEM_correctFor seed blind) otpPad kdfPc st ch
    hmem

private example :
    let z8 : BitString 8 := fun _ => false
    let A1 : PCView 8 8 8 8 → FunctionOracleComp Unit Bool :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure false
    let Fcc : FunctionOracleComp Unit (PCChallenge 8 8 8) :=
      ProbOracleComp.query ((), []) >>= fun _ => pure ⟨fun _ => false, z8⟩
    let Fsc : PCChallenge 8 8 8 → FunctionOracleComp Unit (BitString 8) :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure z8
    Experiment.advantage
        (pcPreCompRealGame (bSk := 8) (w := 24) toySeededKEM (encBitString 8) (encBitString 8)
          z8 z8 z8 A1)
        (pcPreCompIdealGame (w := 24) A1) ≤ (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) ∧
    Game.succProbability
        (pcPreCompClientConfirmForgeGame (bSk := 8) (w := 24) toySeededKEM (encBitString 8)
          (encBitString 8) z8 z8 Fcc) ≤
      (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) + (2 ^ 8 : ℝ≥0)⁻¹ ∧
    Game.succProbability (ProbComp.eval
        (pcPreCompServerConfirmForgeGame (bSk := 8) (w := 24) toySeededKEM (encBitString 8)
          (encBitString 8) z8 z8 z8 Fsc)) ≤
      (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) + (2 ^ 8 : ℝ≥0)⁻¹ ∧
    (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) + (2 ^ 8 : ℝ≥0)⁻¹ < 1 := by
  intro z8 A1 Fcc Fsc
  have hQ1 : ∀ v, (A1 v).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure false 0
  have hQFcc : Fcc.IsQueryBounded 1 :=
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure _ 0
  have hQFsc : ∀ ch, (Fsc ch).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure z8 0
  have h1 := apake_preCompromise_keyInd_le (bSk := 8) (w := 24) toySeededKEM (encBitString 8)
    (encBitString 8) z8 z8 z8 (by decide) (by decide) A1 hQ1
  have h2 := apake_preCompromise_clientConfirm_auth_le (bSk := 8) (w := 24) toySeededKEM
    (encBitString 8) (encBitString 8) z8 z8 (by decide) Fcc hQFcc
  have h3 := apake_preCompromise_serverConfirm_auth_le (bSk := 8) (w := 24) toySeededKEM
    (encBitString 8) (encBitString 8) z8 z8 z8 (by decide) Fsc hQFsc
  exact ⟨by simpa only [Nat.cast_one] using h1, by simpa only [Nat.cast_one] using h2,
    by simpa only [Nat.cast_one] using h3, by norm_num⟩

private example :
    let z8 : BitString 8 := fun _ => false
    let A1 : PCPostCompView 8 8 8 8 (BitString 8) (BitString 8) → FunctionOracleComp Unit Bool :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure false
    let F1 : PCForgeView 8 8 8 (BitString 8) (BitString 8) →
        FunctionOracleComp Unit (BitString 8) :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure z8
    Experiment.advantage
        (pcPostCompRealGame (w := 24) toySeededKEM (sampleBits 8) (encBitString 8) (encBitString 8)
          z8 z8 z8 z8 A1)
        (pcPostCompIdealGame (w := 24) toySeededKEM (sampleBits 8) z8 z8 z8 A1) ≤
      (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) ∧
    Game.succProbability (ProbComp.eval
        (pcPostCompForgeGame (w := 24) toySeededKEM (sampleBits 8) (encBitString 8) (encBitString 8)
          z8 z8 z8 z8 F1)) ≤
      (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) + (2 ^ 8 : ℝ≥0)⁻¹ ∧
    (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) + (2 ^ 8 : ℝ≥0)⁻¹ < 1 := by
  intro z8 A1 F1
  have hQ1 : ∀ v, (A1 v).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure false 0
  have hQF1 : ∀ v, (F1 v).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure z8 0
  have h1 := apake_postCompromise_keyInd_le (w := 24) toySeededKEM (sampleBits 8) (encBitString 8)
    (encBitString 8) z8 z8 z8 z8 (eval_sampleBits 8) (by decide) A1 hQ1
  have h2 := apake_postCompromise_clientAuth_le (w := 24) toySeededKEM (sampleBits 8)
    (encBitString 8) (encBitString 8) z8 z8 z8 z8 (eval_sampleBits 8) (by decide) F1 hQF1
  have hind1 : indCpaAdvantage (toySeededKEM.toKEMForBlind (sampleBits 8) z8) (sampleBits 8)
      (apakeKemDistinguisher (w := 24) (encBitString 8) (encBitString 8) z8 z8 z8 z8 A1) = 0 := by
    simp only [indCpaAdvantage, Experiment.advantage, KEM.cpaExperiment, SeededKEM.toKEMForBlind,
      toySeededKEM, apakeKemDistinguisher, A1, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, eval_roHandler, pmf_norm, PMF.bind_const, Game.advantage_self]
  have hind2 : indCpaAdvantage (toySeededKEM.toKEMForBlind (sampleBits 8) z8) (sampleBits 8)
      (apakeKemForgeDistinguisher (w := 24) (encBitString 8) (encBitString 8) z8 z8 z8 z8 F1) =
      0 := by
    simp only [indCpaAdvantage, Experiment.advantage, KEM.cpaExperiment, SeededKEM.toKEMForBlind,
      toySeededKEM, apakeKemForgeDistinguisher, pcChallengeOfEnc, pcKdfSplit, F1,
      Bool.false_eq_true, ↓reduceIte, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, eval_roHandler, pmf_norm,
      PMF.bind_const, Game.advantage_self]
  rw [hind1, zero_add, BitString.card] at h1
  rw [hind2, zero_add, BitString.card] at h2
  exact ⟨by simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h1,
    by simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h2, by norm_num⟩

private example :
    let enc8 := encBitString 8
    let z8 : BitString 8 := fun _ => false
    let A0 : PCPostCompView 8 8 8 8 (BitString 8) (BitString 8) → FunctionOracleComp Unit Bool :=
      fun _ => pure false
    let F0 : PCForgeView 8 8 8 (BitString 8) (BitString 8) →
        FunctionOracleComp Unit (BitString 8) :=
      fun _ => pure z8
    IsPPTOn (encKemChallenge enc8 enc8 enc8) encBool
      (apakeKemDistinguisher (w := 24) enc8 enc8 z8 z8 z8 z8 A0) ∧
    IsPPTOn (encKemChallenge enc8 enc8 enc8) encBool
      (apakeKemForgeDistinguisher (w := 24) enc8 enc8 z8 z8 z8 z8 F0) :=
  ⟨isPPTOn_apakeKemDistinguisher (encBitString 8) (encBitString 8) (encBitString 8) (encBitString 8)
      (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false)
      ((ComputableInPolyTime.const false).isOraclePPTOn),
    isPPTOn_apakeKemForgeDistinguisher (encBitString 8) (encBitString 8) (encBitString 8)
      (encBitString 8) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false)
      ((ComputableInPolyTime.const (fun _ => false)).isOraclePPTOn)⟩

end Witnesses

end Cslib.Crypto.Protocols.PAKE.APakeCompiler
