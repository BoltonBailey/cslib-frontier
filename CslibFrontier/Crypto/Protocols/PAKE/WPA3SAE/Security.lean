/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Game.ROBitString
public import CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.Protocol
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# WPA3 SAE Passive Key Indistinguishability, Offline Dictionary Resistance, and Confirm Forgery

Concrete single-session classical lazy-ROM security reductions for WPA3 SAE / Dragonfly
(`CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.{Dragonfly, Protocol}`) built directly over the
canonical `Cslib.Crypto.ddhRealExperiment` / `ddhRandomExperiment` / `ddhAdvantage` games
(`CslibFrontier/Crypto/Computational/DiffieHellman/Finite.lean`), `Cslib.Crypto.ROBitString`
(`CslibFrontier/Crypto/Game/ROBitString.lean`), and `Cslib.Crypto.Protocols.PAKE.PAKEView`
(`CslibFrontier/Crypto/Protocols/PAKE/SequentialCombiner.lean`).

## Security model and scope

* **Approximate-PPT DDH embedding (`saeDdhDistinguisher`, `sae_passive_keyInd_le_ddh`):** Given a
  DDH challenge `(u, v, z) = (a • pwe, b • pwe, z)` in a prime-order `ZMod q`-module `G`
  (`Fact q.Prime`, `pwe ≠ 0`), drawing `scaA, scaB` via `ProbComp.sampleModNat sampleWidth q` and
  setting `msgA = ⟨scaA, u - scaA • pwe⟩`, `msgB = ⟨scaB, v - scaB • pwe⟩` simulates the
  unconstrained Dragonfly commit distribution (`commitFullLaw`) within statistical distance
  `2 * (q / 2 ^ sampleWidth)` per DDH world, yielding
  `Adv ≤ ddhAdvantage + 4 * (q / 2 ^ sampleWidth) + qMax / q` in the lazy ROM with genuine
  fixed-parameter strict-PPT certificates (`isPPTOn_saeDdhDistinguisher`,
  `isPPTOn_saeTranscriptDdhDistinguisher`, using fair-coin `sampleModNat` with no exact-uniform
  odd-modulus premise).
* **Passive offline dictionary-attack resistance (`sae_passive_transcript_adv_le`,
  `sae_passive_offline_dict_pwInd_le`, `sae_passive_offline_dict_recovery_le`):** Over any finite
  password dictionary `Dict` with nonzero derived PWEs in a prime-order group `G`
  (`Fintype.card G = q`), a `qMax`-query offline ROM adversary observing a passive
  `WPA3SAETranscript` distinguishes any two passwords with advantage at most
  `ddhAdv₁ + ddhAdv₂ + 8 * (q / 2 ^ sampleWidth) + 2 * (qMax / q) + 2 * (qMax / 2 ^ bKck)` and
  recovers a uniform password with probability at most
  `1 / |Dict| + |Dict|⁻¹ * ∑ pw, ddhAdv(pw) + 4 * (q / 2 ^ sampleWidth) + qMax / q +
  qMax / 2 ^ bKck` — the `1 / |Dict|` term never multiplies by `qMax` (RFC 7664 §1.2.2).
* **Active confirm-tag forgery (`sae_active_confirm_forge_le`):** Under an uncompromised uniform
  `KCK` and distinct peer confirm input (`inPeer ≠ inOwn`, guaranteed unconditionally in
  `.saev2`/`.saev3` and whenever `msgPeer ≠ msgOwn` in `.sae`), forging a valid peer confirm tag in
  `qMax` RO queries succeeds with probability at most `qMax / 2 ^ bKck + 1 / 2 ^ bConfirm`.
* **Model scope and limitations:**
  1. The KDF ROM key `saeKdfQueryKey` hashes an injective group-element encoding
     `encG : G ↪ List Bool` rather than the RFC 7664 §2.1 Short-Weierstrass x-coordinate projection
     `p.encodeShared K` (which is 2-to-1 on nonzero points, multiplying the KDF guessing term from
     `qMax / q` to `2 * qMax / q`).
  2. The ROM games sample unconstrained `ZMod q` commits (`commitFull`) without abort guards;
     unit-sampled commits (`(ZMod q)ˣ`) lie within statistical distance `4 / q` of
     `passiveCommitFullLaw` by `closeTo_passiveCommitUnitLaw_passiveCommitFullLaw`.
  3. The `IsPPTOn` certificates are fixed-parameter at fixed `(q, sampleWidth, bKck, bPmk, bConfirm,
     w)`; family-uniform lifting to `PrimeOrderGroupFamily.DDH`, full active online-dictionary
     modeling of RFC 7664 §4, and SAE-PK / client-privacy reductions remain tracked in `#18402`.

## Main definitions

* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.SAEKdfQuery`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.SAEConfirmQuery`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.SAEPassiveView`: domain-separated lazy-ROM query records and
  passive view (`PAKEView (WPA3SAETranscript q bConfirm G) (BitString bPmk)`) with framed
  `enc_structure` encodings.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saeDdhDistinguisher`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePassiveKeyRealGame`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePassiveKeyIdealGame`: passive session-key
  indistinguishability games and approximate-PPT DDH reduction.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saeTranscriptDdhDistinguisher`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePassiveTranscriptRealGame`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePassiveTranscriptIdealGame`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saeOfflineDictRecoveryGame`: passive transcript simulation
  and offline dictionary recovery games.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saeConfirmForgeGame`: confirm-tag forgery experiment under
  an uncompromised uniform `KCK`.

## Main results

* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.isPPTOn_saeDdhDistinguisher`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.isPPTOn_saeTranscriptDdhDistinguisher`: fixed-parameter
  strict-PPT certificates for both DDH reductions via `ProbComp.sampleModNat`.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.sae_passive_keyInd_le_ddh`: passive session-key
  indistinguishability bound `≤ ddhAdvantage + 4 * (q / 2 ^ sampleWidth) + qMax / q`.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.sae_passive_transcript_adv_le`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.sae_passive_offline_dict_pwInd_le`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.sae_passive_offline_dict_recovery_le`: passive transcript
  password hiding and offline dictionary-attack resistance with average DDH advantage on the RHS.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.sae_active_confirm_forge_le`: active confirm-tag forgery
  bound `≤ qMax / 2 ^ bKck + 1 / 2 ^ bConfirm`.

## References

* `[Harkins2015]` D. Harkins, *Dragonfly Key Exchange*, IRTF RFC 7664 (November 2015), Sections
  1.2.2 and 3.3–3.4.
* `[ChenPanSanina2026]` S. Chen, K. Pan, and O. Sanina, *Provable Security and Privacy Analysis of
  WPA3's SAE and SAE-PK Protocols*, EUROCRYPT 2026 / IACR ePrint 2026/348 (abstract verified;
  internal PDF locators not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PAKE.WPA3SAE

open Cslib Cslib.Crypto Cslib.Crypto.ROBitString Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Domain-separated lazy-ROM query and passive-view framing -/

/-- Domain-separation tag for SAE KDF queries `H_kdf(K, kdfCtx)` (`"SAE KCK and PMK"`). -/
def tagSaeKdf : List Bool := [false]

/-- Domain-separation tag for SAE Confirm MAC queries `H_cn(KCK, confirmInput)`. -/
def tagSaeConfirm : List Bool := [true]

/-- Input tuple `(shared, kdfCtx)` for a lazy-ROM SAE KDF query (hashing the injective group
element encoding `encG shared` rather than a 2-to-1 coordinate projection). -/
structure SAEKdfQuery (G : Type) where
  /-- Derived Dragonfly shared group element `K`. -/
  shared : G
  /-- Bit-encoded KDF context bytes (`saeKdfContext`). -/
  kdfCtx : List Bool
  deriving DecidableEq

/-- Input tuple `(kck, confirmInput)` for a lazy-ROM SAE Confirm query. -/
structure SAEConfirmQuery (bKck : ℕ) where
  /-- Key Confirmation Key `KCK`. -/
  kck : BitString bKck
  /-- Bit-encoded Confirm input bytes (`saeConfirmInput`). -/
  confirmInput : List Bool
  deriving DecidableEq

/-- Passive eavesdropper view plus candidate `PMK`: canonical
`PAKEView (WPA3SAETranscript q bConfirm G) (BitString bPmk)` from `SequentialCombiner`. -/
abbrev SAEPassiveView (q bConfirm bPmk : ℕ) (G : Type) :=
  PAKEView (WPA3SAETranscript q bConfirm G) (BitString bPmk)

section Encodings

variable {q bKck bConfirm bPmk : ℕ} {G : Type}

/-- Framed tuple encoding of `CommitMsg q G`. -/
enc_structure encCommitMsg (encZ : ZMod q ↪ List Bool) (encG : G ↪ List Bool) :
    CommitMsg q G where
  scalar : encZ, element : encG

/-- Framed tuple encoding of `SAEKdfQuery G`. -/
enc_structure encSAEKdfQuery (encG : G ↪ List Bool) : SAEKdfQuery G where
  shared : encG, kdfCtx : encBits

/-- Framed tuple encoding of `SAEConfirmQuery bKck`. -/
enc_structure encSAEConfirmQuery : SAEConfirmQuery bKck where
  kck : (encBitString bKck), confirmInput : encBits

/-- Framed tuple encoding of `WPA3SAETranscript q bConfirm G`. -/
enc_structure encWPA3SAETranscript (encZ : ZMod q ↪ List Bool) (encG : G ↪ List Bool) :
    WPA3SAETranscript q bConfirm G where
  staCommit : (encCommitMsg encZ encG), apCommit : (encCommitMsg encZ encG),
  staConfirm : (encBitString bConfirm), apConfirm : (encBitString bConfirm)

/-- Framed tuple encoding of `SAEPassiveView q bConfirm bPmk G`. -/
abbrev encSAEPassiveView (encZ : ZMod q ↪ List Bool) (encG : G ↪ List Bool) :
    SAEPassiveView q bConfirm bPmk G ↪ List Bool :=
  encPAKEView (encWPA3SAETranscript encZ encG) (encBitString bPmk)

/-- Domain-tagged lazy-ROM key for `H_kdf(K, kdfCtx)` using injective `encG`. -/
def saeKdfQueryKey (encG : G ↪ List Bool) (kElem : G) (kdfCtx : List Bool) : List Bool :=
  tagSaeKdf ++ encSAEKdfQuery encG ⟨kElem, kdfCtx⟩

/-- Domain-tagged lazy-ROM key for `H_cn(KCK, confirmInput)`. -/
def saeConfirmQueryKey (kck : BitString bKck) (confirmInput : List Bool) : List Bool :=
  tagSaeConfirm ++ encSAEConfirmQuery ⟨kck, confirmInput⟩

/-- `saeKdfQueryKey` is injective in the shared group element `kElem`. -/
theorem saeKdfQueryKey_inj_shared (encG : G ↪ List Bool) {k₁ k₂ : G} {c₁ c₂ : List Bool}
    (h : saeKdfQueryKey encG k₁ c₁ = saeKdfQueryKey encG k₂ c₂) : k₁ = k₂ :=
  congrArg SAEKdfQuery.shared ((encSAEKdfQuery encG).injective (List.append_cancel_left h))

/-- `saeConfirmQueryKey` is injective in `kck` and `confirmInput`. -/
theorem saeConfirmQueryKey_inj {k₁ k₂ : BitString bKck} {i₁ i₂ : List Bool}
    (h : saeConfirmQueryKey k₁ i₁ = saeConfirmQueryKey k₂ i₂) : k₁ = k₂ ∧ i₁ = i₂ := by
  have heq := encSAEConfirmQuery.injective (List.append_cancel_left h)
  exact ⟨congrArg SAEConfirmQuery.kck heq, congrArg SAEConfirmQuery.confirmInput heq⟩

end Encodings

/-! ### Helper: consistent confirm-tag cache and polytime helpers -/

/-- Build the consistent 1- or 2-entry `H_cn` lazy-RO cache for the two passive confirm inputs
`(inA, inB)` and raw digests `(rawCA, rawCB)`: if `inB = inA`, both parties share `rawCA` and only
one entry is inserted; otherwise both `(inB, rawCB)` and `(inA, rawCA)` are inserted. -/
def saeConfirmCache {bKck : ℕ} (kck : BitString bKck) (inA inB : List Bool)
    (rawCA rawCB : List Bool) : List (List Bool × List Bool) :=
  if inB = inA then
    [(saeConfirmQueryKey kck inA, rawCA)]
  else
    [(saeConfirmQueryKey kck inB, rawCB), (saeConfirmQueryKey kck inA, rawCA)]

/-- Extract the pair of passive confirm tags `(cA, cB)` consistent with `saeConfirmCache`. -/
def saeConfirmTags (bConfirm : ℕ) (inA inB : List Bool) (rawCA rawCB : List Bool) :
    BitString bConfirm × BitString bConfirm :=
  (BitString.ofList bConfirm rawCA,
    BitString.ofList bConfirm (if inB = inA then rawCA else rawCB))

/-- Each RO query key belongs to at most one `kck : BitString bKck` in `saeConfirmCache`. -/
theorem saeConfirmCache_subsingleton {bKck : ℕ} (inA inB rawCA rawCB : List Bool)
    (key : List Bool) :
    {kck : BitString bKck | ∃ e ∈ saeConfirmCache kck inA inB rawCA rawCB, e.1 = key}.Subsingleton
    := by
  intro k₁ ⟨e₁, hm₁, he₁⟩ k₂ ⟨e₂, hm₂, he₂⟩
  have h12 := he₁.trans he₂.symm
  dsimp only [saeConfirmCache] at hm₁ hm₂
  split_ifs at hm₁ hm₂
  · simp only [List.mem_singleton] at hm₁ hm₂
    subst hm₁; subst hm₂
    exact (saeConfirmQueryKey_inj h12).1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl <;>
      exact (saeConfirmQueryKey_inj h12).1

/-- Reducing a binary natural number modulo a fixed modulus `q` and encoding in `encZ` is
computable in polynomial time (binary division modulo `q`, then finite lookup on `Fin q`). -/
@[local fun_prop]
private theorem computableInPolyTime_natCast_zmod {q : ℕ} [NeZero q] (encZ : ZMod q ↪ List Bool) :
    ComputableInPolyTime (Nat.cast : ℕ → ZMod q) encNat encZ := by
  let encFinNat : Fin q ↪ List Bool :=
    ⟨fun i => encNat i.val, fun _ _ h => Fin.ext (encNat.injective h)⟩
  have hmodNat : ComputableInPolyTime (fun n : ℕ => n % q) encNat encNat :=
    ComputableInPolyTime.binary_mod' ComputableInPolyTime.id'
      (ComputableInPolyTime.const q)
  have hmodFin : ComputableInPolyTime
      (fun n : ℕ => (⟨n % q, Nat.mod_lt n (NeZero.pos q)⟩ : Fin q)) encNat encFinNat :=
    ⟨hmodNat.exists_bounds⟩
  have hcast : ComputableInPolyTime (fun i : Fin q => (i.val : ZMod q)) encFinNat encZ :=
    ComputableInPolyTime.of_finite _
  have hcomp := hcast.comp hmodFin
  have heq : (Nat.cast : ℕ → ZMod q) =
      (fun i : Fin q => (i.val : ZMod q)) ∘
        fun n : ℕ => (⟨n % q, Nat.mod_lt n (NeZero.pos q)⟩ : Fin q) :=
    funext fun n => (ZMod.natCast_mod n q).symm
  rwa [heq]

/-- Polynomial-time construction of the lazy-RO confirm-tag cache `saeConfirmCache`. -/
@[fun_prop]
theorem computableInPolyTime_saeConfirmCache {α : Type} {bKck : ℕ}
    {encIn : α ↪ List Bool}
    {kck : α → BitString bKck} {inA inB rawCA rawCB : α → List Bool}
    (hkck : ComputableInPolyTime kck encIn (encBitString bKck))
    (hA : ComputableInPolyTime inA encIn encBits)
    (hB : ComputableInPolyTime inB encIn encBits)
    (hCA : ComputableInPolyTime rawCA encIn encBits)
    (hCB : ComputableInPolyTime rawCB encIn encBits) :
    ComputableInPolyTime
      (fun x => saeConfirmCache (kck x) (inA x) (inB x) (rawCA x) (rawCB x))
      encIn (encMemoCache encBits encBits) := by
  realize_ppt [saeConfirmCache, saeConfirmQueryKey, tagSaeConfirm]

/-- Polynomial-time extraction of consistent confirm tags `saeConfirmTags`. -/
@[fun_prop]
theorem computableInPolyTime_saeConfirmTags {α : Type} {bConfirm : ℕ}
    {encIn : α ↪ List Bool}
    {inA inB rawCA rawCB : α → List Bool}
    (hA : ComputableInPolyTime inA encIn encBits)
    (hB : ComputableInPolyTime inB encIn encBits)
    (hCA : ComputableInPolyTime rawCA encIn encBits)
    (hCB : ComputableInPolyTime rawCB encIn encBits) :
    ComputableInPolyTime
      (fun x => saeConfirmTags bConfirm (inA x) (inB x) (rawCA x) (rawCB x))
      encIn (encProd (encBitString bConfirm) (encBitString bConfirm)) := by
  realize_ppt [saeConfirmTags]

/-- Replacing two independent `ProbComp.sampleModNat sampleWidth q` draws (cast to `ZMod q`) by
two independent exact uniform draws on `ZMod q` changes Boolean game advantage by at most
`2 * (q / 2 ^ sampleWidth)`. -/
private theorem advantage_sampleModNat_pair_zmod_le {q : ℕ} [NeZero q] (sampleWidth : ℕ)
    (k : ZMod q → ZMod q → Game) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModNat sampleWidth q)).bind fun a =>
        (ProbComp.eval (ProbComp.sampleModNat sampleWidth q)).bind fun b =>
          k (a : ZMod q) (b : ZMod q))
      ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b => k a b) ≤
      2 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) := by
  have h1 := Game.advantage_bind_sampleModNat_fin_fin_le sampleWidth q q
    (fun a b => k (a : ZMod q) (b : ZMod q))
  have h2 :
      ((PMF.uniformOfFintype (Fin q)).bind fun i =>
        (PMF.uniformOfFintype (Fin q)).bind fun j =>
          k (i.val : ZMod q) (j.val : ZMod q)) =
        (PMF.uniformOfFintype (ZMod q)).bind fun a =>
          (PMF.uniformOfFintype (ZMod q)).bind fun b => k a b := by
    rw [Probability.PMF.uniformOfFintype_fin_bind (M := q) (f := fun a : ℕ =>
      (PMF.uniformOfFintype (Fin q)).bind fun j => k (a : ZMod q) (j.val : ZMod q))]
    refine congrArg _ (funext fun a => ?_)
    rw [Probability.PMF.uniformOfFintype_fin_bind (M := q) (f := fun b : ℕ =>
      k (a.val : ZMod q) (b : ZMod q))]
    simp only [ZMod.natCast_zmod_val]
  rw [h2] at h1
  refine h1.trans_eq ?_
  rw [Nat.cast_add, add_div, two_mul]

/-! ### Section 2: Passive Session-Key Indistinguishability from DDH in the Lazy ROM -/

section PassiveKeyInd

variable {q bKck bPmk bConfirm w : ℕ} [NeZero q]
variable {G : Type} [AddCommGroup G] [Module (ZMod q) G]
variable (p : DragonflyParams q G) (encG : G ↪ List Bool)
variable (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ)

/-- Explicit approximate-PPT DDH distinguisher for passive WPA3 SAE session-key
indistinguishability: given a DDH triple `(u, v, z)` over base `pwe`, draws `scaA, scaB` via
fair-coin `ProbComp.sampleModNat sampleWidth q`, embeds `msgA = ⟨scaA, u - scaA • pwe⟩`,
`msgB = ⟨scaB, v - scaB • pwe⟩`, programs `H_kdf(z, kdfCtx)` (under injective `encG`) and `H_cn`,
and runs the ROM adversary `A`. -/
noncomputable def saeDdhDistinguisher (sampleWidth : ℕ) (pwe : G)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool)
    (u v z : G) : Experiment := do
  let scaANat ← ProbComp.sampleModNat sampleWidth q
  let scaBNat ← ProbComp.sampleModNat sampleWidth q
  let scaA : ZMod q := (scaANat : ZMod q)
  let scaB : ZMod q := (scaBNat : ZMod q)
  let rawKdf ← BitString.sampleList w
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let msgA : CommitMsg q G := ⟨scaA, u - scaA • pwe⟩
  let msgB : CommitMsg q G := ⟨scaB, v - scaB • pwe⟩
  let kck := BitString.ofList bKck rawKdf
  let pmk := BitString.ofList bPmk (rawKdf.drop bKck)
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let initCache := (saeKdfQueryKey encG z kdfCtx, rawKdf) ::
    saeConfirmCache kck inA inB rawCA rawCB
  let out ← ((A ⟨⟨msgA, msgB, tags.1, tags.2⟩, pmk⟩).runState (roHandler w)).run initCache
  return out.1

private noncomputable def saeDdhDistinguisherExact (pwe : G)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool)
    (u v z : G) : Experiment := do
  let scaA ← ProbComp.uniform (ZMod q)
  let scaB ← ProbComp.uniform (ZMod q)
  let rawKdf ← BitString.sampleList w
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let msgA : CommitMsg q G := ⟨scaA, u - scaA • pwe⟩
  let msgB : CommitMsg q G := ⟨scaB, v - scaB • pwe⟩
  let kck := BitString.ofList bKck rawKdf
  let pmk := BitString.ofList bPmk (rawKdf.drop bKck)
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let initCache := (saeKdfQueryKey encG z kdfCtx, rawKdf) ::
    saeConfirmCache kck inA inB rawCA rawCB
  let out ← ((A ⟨⟨msgA, msgB, tags.1, tags.2⟩, pmk⟩).runState (roHandler w)).run initCache
  return out.1

/-- Real passive WPA3 SAE key-indistinguishability experiment in the lazy ROM: runs unconstrained
Dragonfly commits (`commitFull`), derives `K = deriveSharedGroup pwe rA msgB`, programs
`H_kdf(encG K, kdfCtx)` and `H_cn(KCK, ...)`, and gives `⟨⟨msgA, msgB, cA, cB⟩, pmk⟩` to `A`. -/
noncomputable def saePassiveKeyRealGame (pwe : G)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool) : Experiment := do
  let rA ← ProbComp.uniform (ZMod q)
  let mA ← ProbComp.uniform (ZMod q)
  let rB ← ProbComp.uniform (ZMod q)
  let mB ← ProbComp.uniform (ZMod q)
  let rawKdf ← BitString.sampleList w
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let msgA := commitFull pwe rA mA
  let msgB := commitFull pwe rB mB
  let kElem := deriveSharedGroup pwe rA msgB
  let kck := BitString.ofList bKck rawKdf
  let pmk := BitString.ofList bPmk (rawKdf.drop bKck)
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let initCache := (saeKdfQueryKey encG kElem kdfCtx, rawKdf) ::
    saeConfirmCache kck inA inB rawCA rawCB
  let out ← ((A ⟨⟨msgA, msgB, tags.1, tags.2⟩, pmk⟩).runState (roHandler w)).run initCache
  return out.1

/-- Ideal passive WPA3 SAE key-indistinguishability experiment: keeps the unconstrained commit
transcript and `H_cn`-consistent confirm tags under an independent uniform `kck`, omits `H_kdf`
from the initial RO cache, and hands `A` an independent uniform session key
`pmk ← sampleBits bPmk`. -/
noncomputable def saePassiveKeyIdealGame (pwe : G)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool) : Experiment := do
  let rA ← ProbComp.uniform (ZMod q)
  let mA ← ProbComp.uniform (ZMod q)
  let rB ← ProbComp.uniform (ZMod q)
  let mB ← ProbComp.uniform (ZMod q)
  let kck ← sampleBits bKck
  let pmk ← sampleBits bPmk
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let msgA := commitFull pwe rA mA
  let msgB := commitFull pwe rB mB
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let initCache := saeConfirmCache kck inA inB rawCA rawCB
  let out ← ((A ⟨⟨msgA, msgB, tags.1, tags.2⟩, pmk⟩).runState (roHandler w)).run initCache
  return out.1

/-- Reparameterize `(rA, mA, rB, mB) ← U(ZMod q)^4` with `commitFull pwe rA mA` into public
scalars `(rA, rB, scaA, scaB) ← U(ZMod q)^4` with `⟨scaA, rA • pwe - scaA • pwe⟩`. -/
theorem bind_commitFull_eq_bind_publicShare {q : ℕ} [NeZero q] {G α : Type}
    [AddCommGroup G] [Module (ZMod q) G] (pwe : G)
    (f : ZMod q → CommitMsg q G → ZMod q → CommitMsg q G → PMF α) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun rA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun mA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
      (PMF.uniformOfFintype (ZMod q)).bind fun mB =>
        f rA (commitFull pwe rA mA) rB (commitFull pwe rB mB)) =
      (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaB =>
        f rA ⟨scaA, rA • pwe - scaA • pwe⟩ rB ⟨scaB, rB • pwe - scaB • pwe⟩ := by
  simp only [commitFull_eq_of_publicShare]
  trans ((PMF.uniformOfFintype (ZMod q)).bind fun rA =>
    (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
    (PMF.uniformOfFintype (ZMod q)).bind fun mA =>
    (PMF.uniformOfFintype (ZMod q)).bind fun mB =>
      f rA ⟨rA + mA, rA • pwe - (rA + mA) • pwe⟩ rB ⟨rB + mB, rB • pwe - (rB + mB) • pwe⟩)
  · pmf_swap
  refine congrArg _ (funext fun rA => congrArg _ (funext fun rB => ?_))
  relabel_uniform (Equiv.addLeft rA) with scaA
  relabel_uniform (Equiv.addLeft rB) with scaB

private theorem eval_ddhReal_saeDdhDistinguisherExact (pwe : G)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool) :
    ProbComp.eval (ddhRealExperiment q pwe
        (saeDdhDistinguisherExact (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe A)) =
      ProbComp.eval (saePassiveKeyRealGame (bKck := bKck) (w := w) p encG variant ctxSTA
        scA scB pwe A) := by
  simp only [ddhRealExperiment, saeDdhDistinguisherExact, saePassiveKeyRealGame,
    deriveSharedGroup_commitFull, ProbComp.eval_uniform, pmf_norm]
  exact (bind_commitFull_eq_bind_publicShare pwe fun rA msgA rB msgB =>
    (BitString.sampleList w).eval.bind fun rawKdf =>
    (BitString.sampleList w).eval.bind fun rawCA =>
    (BitString.sampleList w).eval.bind fun rawCB =>
    let kck := BitString.ofList bKck rawKdf
    let pmk := BitString.ofList bPmk (rawKdf.drop bKck)
    let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
    let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
    let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
    let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
    (((A ⟨⟨msgA, msgB, tags.1, tags.2⟩, pmk⟩).runState (roHandler w)).run
      ((saeKdfQueryKey encG ((rA * rB) • pwe) kdfCtx, rawKdf) ::
        saeConfirmCache kck inA inB rawCA rawCB)).eval.bind fun out => PMF.pure out.1).symm

private theorem advantage_saeDdhDistinguisher_exact_le (sampleWidth : ℕ) (pwe : G)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool) (u v z : G) :
    Game.advantage
        (ProbComp.eval (saeDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
          sampleWidth pwe A u v z))
        (ProbComp.eval (saeDdhDistinguisherExact (bKck := bKck) (w := w) p encG variant ctxSTA
          scA scB pwe A u v z)) ≤
      2 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) := by
  simp only [saeDdhDistinguisher, saeDdhDistinguisherExact, ProbComp.eval_uniform, pmf_norm]
  exact advantage_sampleModNat_pair_zmod_le sampleWidth fun scaA scaB =>
    (BitString.sampleList w).eval.bind fun rawKdf =>
    (BitString.sampleList w).eval.bind fun rawCA =>
    (BitString.sampleList w).eval.bind fun rawCB =>
    let msgA : CommitMsg q G := ⟨scaA, u - scaA • pwe⟩
    let msgB : CommitMsg q G := ⟨scaB, v - scaB • pwe⟩
    let kck := BitString.ofList bKck rawKdf
    let pmk := BitString.ofList bPmk (rawKdf.drop bKck)
    let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
    let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
    let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
    let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
    (((A ⟨⟨msgA, msgB, tags.1, tags.2⟩, pmk⟩).runState (roHandler w)).run
      ((saeKdfQueryKey encG z kdfCtx, rawKdf) ::
        saeConfirmCache kck inA inB rawCA rawCB)).eval.bind fun out => PMF.pure out.1

/-- In the real DDH world, the approximate-PPT `saeDdhDistinguisher` simulates
`saePassiveKeyRealGame` within statistical distance `2 * (q / 2 ^ sampleWidth)`. -/
theorem advantage_ddhReal_saeDdhDistinguisher_le (sampleWidth : ℕ) (pwe : G)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool) :
    Game.advantage
        (ProbComp.eval (ddhRealExperiment q pwe
          (saeDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
            sampleWidth pwe A)))
        (ProbComp.eval (saePassiveKeyRealGame (bKck := bKck) (w := w) p encG variant ctxSTA
          scA scB pwe A)) ≤
      2 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) := by
  rw [← eval_ddhReal_saeDdhDistinguisherExact p encG variant ctxSTA scA scB pwe A]
  simp only [ddhRealExperiment, ProbComp.eval_uniform, pmf_norm, ← Game.closeTo_iff_advantage_le]
  peel_binds a b
  rw [Game.closeTo_iff_advantage_le]
  exact advantage_saeDdhDistinguisher_exact_le p encG variant ctxSTA scA scB sampleWidth pwe A
    (a • pwe) (b • pwe) ((a * b) • pwe)

private theorem advantage_ddhRandom_saeDdhDistinguisher_exact_le (sampleWidth : ℕ) (pwe : G)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool) :
    Game.advantage
        (ProbComp.eval (ddhRandomExperiment q pwe
          (saeDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
            sampleWidth pwe A)))
        (ProbComp.eval (ddhRandomExperiment q pwe
          (saeDdhDistinguisherExact (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe A))) ≤
      2 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) := by
  simp only [ddhRandomExperiment, ProbComp.eval_uniform, pmf_norm, ← Game.closeTo_iff_advantage_le]
  peel_binds a b c
  rw [Game.closeTo_iff_advantage_le]
  exact advantage_saeDdhDistinguisher_exact_le p encG variant ctxSTA scA scB sampleWidth pwe A
    (a • pwe) (b • pwe) (c • pwe)

private theorem advantage_real_ddhRandomExact_le (sampleWidth : ℕ) (pwe : G)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool) :
    Game.advantage
        (ProbComp.eval (saePassiveKeyRealGame (bKck := bKck) (w := w) p encG variant ctxSTA
          scA scB pwe A))
        (ProbComp.eval (ddhRandomExperiment q pwe
          (saeDdhDistinguisherExact (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe A))) ≤
      ddhAdvantage q pwe
          (saeDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
            sampleWidth pwe A) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) := by
  let D := saeDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
    sampleWidth pwe A
  have hreal : Game.advantage
      (ProbComp.eval (saePassiveKeyRealGame (bKck := bKck) (w := w) p encG variant ctxSTA
        scA scB pwe A))
      (ProbComp.eval (ddhRealExperiment q pwe D)) ≤
      2 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) := by
    rw [Game.advantage_comm]
    exact advantage_ddhReal_saeDdhDistinguisher_le p encG variant ctxSTA scA scB sampleWidth pwe A
  have hrand := advantage_ddhRandom_saeDdhDistinguisher_exact_le (bKck := bKck) (w := w) p encG
    variant ctxSTA scA scB sampleWidth pwe A
  have htri : Game.advantage
      (ProbComp.eval (saePassiveKeyRealGame (bKck := bKck) (w := w) p encG variant ctxSTA
        scA scB pwe A))
      (ProbComp.eval (ddhRandomExperiment q pwe
        (saeDdhDistinguisherExact (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe A))) ≤
      2 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        ddhAdvantage q pwe D + 2 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) := by
    simp only [ddhAdvantage, Experiment.advantage]
    game_trans [ProbComp.eval (ddhRealExperiment q pwe D),
      ProbComp.eval (ddhRandomExperiment q pwe D)]
      using [hreal, le_rfl, hrand]
  exact htri.trans_eq (by ring)

private theorem eval_saePassiveKeyIdealGame_raw (pwe : G) (hbKdf : bKck + bPmk ≤ w)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool) :
    ProbComp.eval (saePassiveKeyIdealGame (bKck := bKck) (w := w) p variant ctxSTA
        scA scB pwe A) =
      (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaB =>
      (BitString.uniformList w).bind fun rawKdf =>
      (BitString.uniformList w).bind fun rawCA =>
      (BitString.uniformList w).bind fun rawCB =>
      let msgA : CommitMsg q G := ⟨scaA, rA • pwe - scaA • pwe⟩
      let msgB : CommitMsg q G := ⟨scaB, rB • pwe - scaB • pwe⟩
      let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
      let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
      let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
      (ProbOracleComp.runWith (roDistHandler w)
        (A ⟨⟨msgA, msgB, tags.1, tags.2⟩, BitString.ofList bPmk (rawKdf.drop bKck)⟩)
        (saeConfirmCache (BitString.ofList bKck rawKdf) inA inB rawCA rawCB)).map Prod.fst := by
  simp only [saePassiveKeyIdealGame, ProbOracleComp.eval_runState, eval_roHandler, eval_sampleBits,
    BitString.eval_sampleList, ProbComp.eval_uniform, pmf_norm]
  refine (bind_commitFull_eq_bind_publicShare pwe fun _ msgA _ msgB =>
    (PMF.uniformOfFintype (BitString bKck)).bind fun kck =>
    (PMF.uniformOfFintype (BitString bPmk)).bind fun pmk =>
    (BitString.uniformList w).bind fun rawCA =>
    (BitString.uniformList w).bind fun rawCB =>
    let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
    let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
    let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
    (ProbOracleComp.runWith (roDistHandler w) (A ⟨⟨msgA, msgB, tags.1, tags.2⟩, pmk⟩)
      (saeConfirmCache kck inA inB rawCA rawCB)).bind fun x => PMF.pure x.1).trans ?_
  refine congrArg _ (funext fun rA => congrArg _ (funext fun rB =>
    congrArg _ (funext fun scaA => congrArg _ (funext fun scaB => ?_))))
  let msgA : CommitMsg q G := ⟨scaA, rA • pwe - scaA • pwe⟩
  let msgB : CommitMsg q G := ⟨scaB, rB • pwe - scaB • pwe⟩
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  have hsp := congrArg (fun μ => μ.bind fun kp : BitString bKck × BitString bPmk =>
    (BitString.uniformList w).bind fun rawCA => (BitString.uniformList w).bind fun rawCB =>
      (ProbOracleComp.runWith (roDistHandler w)
        (A ⟨⟨msgA, msgB, (saeConfirmTags bConfirm inA inB rawCA rawCB).1,
          (saeConfirmTags bConfirm inA inB rawCA rawCB).2⟩, kp.2⟩)
        (saeConfirmCache kp.1 inA inB rawCA rawCB)).map Prod.fst)
    (map_splitBits_uniformList hbKdf)
  simpa only [pmf_norm, PMF.map, Function.comp_def] using hsp.symm

private theorem saeDdhRandom_drop_kdf [Fact q.Prime]
    (encG : G ↪ List Bool) {pwe : G} (hpwe : pwe ≠ 0)
    (mkComp : CommitMsg q G → CommitMsg q G → BitString bConfirm × BitString bConfirm →
      List Bool → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ mA mB tags rawKdf, (mkComp mA mB tags rawKdf).IsQueryBounded qMax) :
    Game.advantage
      (ProbComp.eval (ddhRandomExperiment q pwe fun u v z => do
        let scaA ← ProbComp.uniform (ZMod q)
        let scaB ← ProbComp.uniform (ZMod q)
        let rawKdf ← BitString.sampleList w
        let rawCA ← BitString.sampleList w
        let rawCB ← BitString.sampleList w
        let msgA : CommitMsg q G := ⟨scaA, u - scaA • pwe⟩
        let msgB : CommitMsg q G := ⟨scaB, v - scaB • pwe⟩
        let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
        let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
        let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
        let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
        let kck : BitString bKck := BitString.ofList bKck rawKdf
        let initCache : List (List Bool × List Bool) :=
          (saeKdfQueryKey encG z kdfCtx, rawKdf) :: saeConfirmCache kck inA inB rawCA rawCB
        let out ← ((mkComp msgA msgB tags rawKdf).runState (roHandler w)).run initCache
        return out.1))
      ((PMF.uniformOfFintype (ZMod q)).bind fun rA =>
       (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
       (PMF.uniformOfFintype (ZMod q)).bind fun scaA =>
       (PMF.uniformOfFintype (ZMod q)).bind fun scaB =>
       (BitString.uniformList w).bind fun rawKdf =>
       (BitString.uniformList w).bind fun rawCA =>
       (BitString.uniformList w).bind fun rawCB =>
       let msgA : CommitMsg q G := ⟨scaA, rA • pwe - scaA • pwe⟩
       let msgB : CommitMsg q G := ⟨scaB, rB • pwe - scaB • pwe⟩
       let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
       let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
       let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
       (ProbOracleComp.runWith (roDistHandler w) (mkComp msgA msgB tags rawKdf)
         (saeConfirmCache (BitString.ofList bKck rawKdf) inA inB rawCA rawCB)).map Prod.fst) ≤
      (qMax : ℝ≥0) / (q : ℝ≥0) := by
  have hlhs :
      ProbComp.eval (ddhRandomExperiment q pwe fun u v z => do
        let scaA ← ProbComp.uniform (ZMod q)
        let scaB ← ProbComp.uniform (ZMod q)
        let rawKdf ← BitString.sampleList w
        let rawCA ← BitString.sampleList w
        let rawCB ← BitString.sampleList w
        let msgA : CommitMsg q G := ⟨scaA, u - scaA • pwe⟩
        let msgB : CommitMsg q G := ⟨scaB, v - scaB • pwe⟩
        let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
        let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
        let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
        let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
        let kck : BitString bKck := BitString.ofList bKck rawKdf
        let initCache : List (List Bool × List Bool) :=
          (saeKdfQueryKey encG z kdfCtx, rawKdf) :: saeConfirmCache kck inA inB rawCA rawCB
        let out ← ((mkComp msgA msgB tags rawKdf).runState (roHandler w)).run initCache
        return out.1) =
      (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaB =>
      (BitString.uniformList w).bind fun rawKdf =>
      (BitString.uniformList w).bind fun rawCA =>
      (BitString.uniformList w).bind fun rawCB =>
      (PMF.uniformOfFintype (ZMod q)).bind fun c =>
      let msgA : CommitMsg q G := ⟨scaA, rA • pwe - scaA • pwe⟩
      let msgB : CommitMsg q G := ⟨scaB, rB • pwe - scaB • pwe⟩
      let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
      let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
      let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
      let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
      (ProbOracleComp.runWith (roDistHandler w) (mkComp msgA msgB tags rawKdf)
        ((saeKdfQueryKey encG (c • pwe) kdfCtx, rawKdf) ::
          saeConfirmCache (BitString.ofList bKck rawKdf) inA inB rawCA rawCB)).map Prod.fst := by
    simp only [ddhRandomExperiment, ProbOracleComp.eval_runState, eval_roHandler,
      BitString.eval_sampleList, ProbComp.eval_uniform, pmf_norm, PMF.map, Function.comp_def]
    refine congrArg _ (funext fun rA => congrArg _ (funext fun rB => ?_))
    pmf_swap
  rw [hlhs, ← Game.closeTo_iff_advantage_le, coe_nat_div_eq_mul_inv (NeZero.ne q)]
  peel_binds rA rB scaA scaB rawKdf rawCA rawCB
  have hinj : Function.Injective (fun c : ZMod q =>
      saeKdfQueryKey encG (c • pwe)
        (bytesToBitsBE (saeKdfContext p variant ctxSTA
          ⟨scaA, rA • pwe - scaA • pwe⟩ ⟨scaB, rB • pwe - scaB • pwe⟩))) := fun _ _ h =>
    smul_left_injective (ZMod q) hpwe (saeKdfQueryKey_inj_shared encG h)
  simpa only [ZMod.card] using closeTo_drop_cache_entry w _ hinj rawKdf _ _ (hQ _ _ _ _)

/-- **Passive Session-Key Indistinguishability of WPA3 SAE from DDH in the Lazy ROM:**
in any prime-order `ZMod q`-module `G` (`Fact q.Prime`, `pwe ≠ 0`), under unconstrained `commitFull`
sampling and injective KDF group-element encoding `encG`, any `qMax`-query passive ROM distinguisher
`A` separates real `PMK` from uniform `PMK` with advantage at most
`ddhAdvantage q pwe (saeDdhDistinguisher ... sampleWidth pwe A) + 4 * (q / 2 ^ sampleWidth) +
qMax / q`. -/
theorem sae_passive_keyInd_le_ddh [Fact q.Prime]
    (sampleWidth : ℕ) {pwe : G} (hpwe : pwe ≠ 0) (hbKdf : bKck + bPmk ≤ w)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saePassiveKeyRealGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe A)
        (saePassiveKeyIdealGame (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe A) ≤
      ddhAdvantage q pwe
          (saeDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
            sampleWidth pwe A) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) + (qMax : ℝ≥0) / (q : ℝ≥0) := by
  let D₀ := saeDdhDistinguisherExact (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe A
  have hddh := advantage_real_ddhRandomExact_le (bKck := bKck) (w := w) p encG variant ctxSTA
    scA scB sampleWidth pwe A
  have hhop : Game.advantage (ProbComp.eval (ddhRandomExperiment q pwe D₀))
      (ProbComp.eval (saePassiveKeyIdealGame (bKck := bKck) (w := w) p variant ctxSTA scA scB
        pwe A)) ≤ (qMax : ℝ≥0) / (q : ℝ≥0) := by
    rw [eval_saePassiveKeyIdealGame_raw p variant ctxSTA scA scB pwe hbKdf A]
    exact saeDdhRandom_drop_kdf (bKck := bKck) (bConfirm := bConfirm) (w := w) p variant ctxSTA
      scA scB encG hpwe
      (fun msgA msgB tags rawKdf =>
        A ⟨⟨msgA, msgB, tags.1, tags.2⟩, BitString.ofList bPmk (rawKdf.drop bKck)⟩)
      (fun _ _ _ _ => hQ _)
  simp only [Experiment.advantage]
  game_trans [ProbComp.eval (ddhRandomExperiment q pwe D₀)] using [hddh, hhop]

attribute [local fun_prop] isPPTOn_sampleModNat

/-- Fixed-parameter strict-PPT (`IsPPTOn`) certificate for `saeDdhDistinguisher` on encoded DDH
triples `(u, v, z) : G × G × G` using fair-coin `ProbComp.sampleModNat sampleWidth q` (assuming
only polytime group-subtraction and framing operations; family-uniform lifting over a security
parameter is tracked in `#18402`). -/
theorem isPPTOn_saeDdhDistinguisher (encZ : ZMod q ↪ List Bool) (sampleWidth : ℕ) (pwe : G)
    (hsubSmul : ComputableInPolyTime (fun x : G × ZMod q => x.1 - x.2 • pwe)
      (encProd encG encZ) encG)
    (hkdfCtx : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeKdfContext p variant ctxSTA m.1 m.2))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (hinA : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeConfirmInput p variant ctxSTA scA m.1 m.2))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (hinB : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB m.2 m.1))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    {A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn (encSAEPassiveView encZ encG) encBool A) :
    IsPPTOn (encProd encG (encProd encG encG)) encBool
      (fun t => saeDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
        sampleWidth pwe A t.1 t.2.1 t.2.2) := by
  have _ := computableInPolyTime_natCast_zmod (q := q) encZ
  have hrun : IsPPTOn
      (encProd (encSAEPassiveView encZ encG) (encMemoCache encBits encBits)) encBool
      (fun x => Prod.fst <$> ((A x.1).runState (roHandler w)).run x.2) :=
    (isPPTOn_runState_roHandler w hA (by fun_prop) (by fun_prop)).map (by fun_prop)
  have hprep : IsPPTOn (encProd encG (encProd encG encG))
      (encProd (encSAEPassiveView encZ encG) (encMemoCache encBits encBits))
      (fun t => do
        let scaANat ← ProbComp.sampleModNat sampleWidth q
        let scaBNat ← ProbComp.sampleModNat sampleWidth q
        let scaA : ZMod q := (scaANat : ZMod q)
        let scaB : ZMod q := (scaBNat : ZMod q)
        let rawKdf ← BitString.sampleList w
        let rawCA ← BitString.sampleList w
        let rawCB ← BitString.sampleList w
        let msgA : CommitMsg q G := ⟨scaA, t.1 - scaA • pwe⟩
        let msgB : CommitMsg q G := ⟨scaB, t.2.1 - scaB • pwe⟩
        let kck := BitString.ofList bKck rawKdf
        let pmk := BitString.ofList bPmk (rawKdf.drop bKck)
        let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
        let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
        let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
        let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
        return (⟨⟨msgA, msgB, tags.1, tags.2⟩, pmk⟩,
          (saeKdfQueryKey encG t.2.2 kdfCtx, rawKdf) ::
            saeConfirmCache kck inA inB rawCA rawCB)) := by
    realize_ppt [saeKdfQueryKey, tagSaeKdf]
  exact (hprep.bind hrun).congr fun t => by
    simp only [saeDdhDistinguisher, pmf_norm, PMF.map, Function.comp_def]

end PassiveKeyInd

/-! ### Section 3: Passive Transcript Password Hiding & Offline Dictionary Resistance -/

section OfflineDictionary

variable {q bKck bConfirm w : ℕ} [NeZero q]
variable {G : Type} [AddCommGroup G] [Module (ZMod q) G]
variable (p : DragonflyParams q G) (encG : G ↪ List Bool)
variable (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ)

/-- Explicit approximate-PPT DDH distinguisher for passive transcript simulation (without `PMK`),
obtained by specializing `saeDdhDistinguisher` at `bPmk := 0`. -/
noncomputable def saeTranscriptDdhDistinguisher (sampleWidth : ℕ) (pwe : G)
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    (u v z : G) : Experiment :=
  saeDdhDistinguisher (bKck := bKck) (bPmk := 0) (w := w) p encG variant ctxSTA scA scB
    sampleWidth pwe (fun v => A v.transcript) u v z

/-- Real passive WPA3 SAE transcript experiment (no `PMK`) for fixed `pwe`, obtained by
specializing `saePassiveKeyRealGame` at `bPmk := 0`. -/
noncomputable def saePassiveTranscriptRealGame (pwe : G)
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) : Experiment :=
  saePassiveKeyRealGame (bKck := bKck) (bPmk := 0) (w := w) p encG variant ctxSTA scA scB
    pwe (fun v => A v.transcript)

/-- Password-independent ideal passive WPA3 SAE transcript experiment: draws uniform commits
`msgA, msgB ← U(CommitMsg q G)` and uniform confirm digests with an empty initial RO cache.
Notice `saePassiveTranscriptIdealGame` does **not** take `pwe` or `pw` as an argument. -/
noncomputable def saePassiveTranscriptIdealGame [Fintype G]
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) : Experiment := do
  let msgA ← ProbComp.uniform (CommitMsg q G)
  let msgB ← ProbComp.uniform (CommitMsg q G)
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let out ← ((A ⟨msgA, msgB, tags.1, tags.2⟩).runState (roHandler w)).run []
  return out.1

private noncomputable def saeTranscriptMidGame (pwe : G)
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
  (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
  (PMF.uniformOfFintype (ZMod q)).bind fun scaA =>
  (PMF.uniformOfFintype (ZMod q)).bind fun scaB =>
  (BitString.uniformList w).bind fun rawKdf =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
  let msgA : CommitMsg q G := ⟨scaA, rA • pwe - scaA • pwe⟩
  let msgB : CommitMsg q G := ⟨scaB, rB • pwe - scaB • pwe⟩
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, tags.1, tags.2⟩)
    (saeConfirmCache (BitString.ofList bKck rawKdf) inA inB rawCA rawCB)).map Prod.fst

private def mkTranscriptView (msgA msgB : CommitMsg q G) (rawCA rawCB : List Bool) :
    WPA3SAETranscript q bConfirm G :=
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  ⟨msgA, msgB, tags.1, tags.2⟩

private theorem eval_saeTranscriptIdeal_as_commits [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {pwe : G} (hpwe : pwe ≠ 0)
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) :
    ProbComp.eval (saePassiveTranscriptIdealGame (w := w) p variant ctxSTA scA scB A) =
      (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaB =>
      (BitString.uniformList w).bind fun rawCA =>
      (BitString.uniformList w).bind fun rawCB =>
      let msgA : CommitMsg q G := ⟨scaA, rA • pwe - scaA • pwe⟩
      let msgB : CommitMsg q G := ⟨scaB, rB • pwe - scaB • pwe⟩
      (ProbOracleComp.runWith (roDistHandler w)
        (A (mkTranscriptView p variant ctxSTA scA scB msgA msgB rawCA rawCB)) []).map Prod.fst := by
  simp only [saePassiveTranscriptIdealGame, mkTranscriptView, ProbOracleComp.eval_runState,
    eval_roHandler, BitString.eval_sampleList, ProbComp.eval_uniform, pmf_norm, PMF.map,
    Function.comp_def, ← commitFullLaw_uniform q hcard hpwe, commitFullLaw]
  exact bind_commitFull_eq_bind_publicShare pwe fun _ msgA _ msgB =>
    (BitString.uniformList w).bind fun rawCA =>
    (BitString.uniformList w).bind fun rawCB =>
    (ProbOracleComp.runWith (roDistHandler w)
      (A (mkTranscriptView p variant ctxSTA scA scB msgA msgB rawCA rawCB)) []).bind
      fun x => PMF.pure x.1

private theorem sae_transcript_hop_drop_confirm [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {pwe : G} (hpwe : pwe ≠ 0) (hbKck : bKck ≤ w)
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage (saeTranscriptMidGame (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe A)
        (ProbComp.eval (saePassiveTranscriptIdealGame (w := w) p variant ctxSTA scA scB A)) ≤
      (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
  have hmid : saeTranscriptMidGame (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe A =
      (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaB =>
      (BitString.uniformList w).bind fun rawCA =>
      (BitString.uniformList w).bind fun rawCB =>
      (PMF.uniformOfFintype (BitString bKck)).bind fun kck =>
      let msgA : CommitMsg q G := ⟨scaA, rA • pwe - scaA • pwe⟩
      let msgB : CommitMsg q G := ⟨scaB, rB • pwe - scaB • pwe⟩
      (ProbOracleComp.runWith (roDistHandler w)
        (A (mkTranscriptView p variant ctxSTA scA scB msgA msgB rawCA rawCB))
        (saeConfirmCache kck (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
          (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)) rawCA rawCB)).map
        Prod.fst := by
    simp only [saeTranscriptMidGame, mkTranscriptView]
    refine congrArg _ (funext fun rA => congrArg _ (funext fun rB =>
      congrArg _ (funext fun scaA => congrArg _ (funext fun scaB => ?_))))
    rw [← map_ofList_uniformList hbKck]
    simp only [pmf_norm]
    pmf_swap
  rw [hmid, eval_saeTranscriptIdeal_as_commits p variant ctxSTA scA scB hcard hpwe A,
    ← Game.closeTo_iff_advantage_le, coe_nat_div_pow_eq_mul_inv]
  peel_binds rA rB scaA scaB rawCA rawCB
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, List.append_nil] using
    closeTo_drop_cache_entries (α := BitString bKck) w
      (fun kck => saeConfirmCache kck _ _ rawCA rawCB)
      (saeConfirmCache_subsingleton _ _ rawCA rawCB) [] _ (hQ _)

/-- **Passive WPA3 SAE Transcript Simulation Bound (Lazy ROM):** for any nonzero `pwe ≠ 0` in a
prime-order group `G` (`Fintype.card G = q`), under unconstrained `commitFull` sampling and
injective KDF encoding `encG`, a `qMax`-query passive ROM adversary distinguishes the real SAE
transcript from the completely password-independent ideal transcript `saePassiveTranscriptIdealGame`
with advantage at most
`ddhAdvantage + 4 * (q / 2 ^ sampleWidth) + qMax / q + qMax / 2 ^ bKck`. -/
theorem sae_passive_transcript_adv_le [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) {pwe : G} (hpwe : pwe ≠ 0) (hbKck : bKck ≤ w)
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saePassiveTranscriptRealGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe A)
        (saePassiveTranscriptIdealGame (w := w) p variant ctxSTA scA scB A) ≤
      ddhAdvantage q pwe
          (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
            sampleWidth pwe A) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
  let A' : SAEPassiveView q bConfirm 0 G → FunctionOracleComp Unit Bool := fun v => A v.transcript
  let D₀ := saeDdhDistinguisherExact (bKck := bKck) (bPmk := 0) (w := w) p encG variant ctxSTA
    scA scB pwe A'
  have hddh : Game.advantage
      (ProbComp.eval (saePassiveTranscriptRealGame (bKck := bKck) (w := w) p encG variant ctxSTA
        scA scB pwe A))
      (ProbComp.eval (ddhRandomExperiment q pwe D₀)) ≤
      ddhAdvantage q pwe
          (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
            sampleWidth pwe A) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) :=
    advantage_real_ddhRandomExact_le (bKck := bKck) (w := w) p encG variant ctxSTA
      scA scB sampleWidth pwe A'
  have hhop1 : Game.advantage (ProbComp.eval (ddhRandomExperiment q pwe D₀))
      (saeTranscriptMidGame (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe A) ≤
      (qMax : ℝ≥0) / (q : ℝ≥0) :=
    saeDdhRandom_drop_kdf (bKck := bKck) (bConfirm := bConfirm) (w := w) p variant ctxSTA scA scB
      encG hpwe (fun msgA msgB tags _ => A ⟨msgA, msgB, tags.1, tags.2⟩)
      (fun _ _ _ _ => hQ _)
  have hhop2 := sae_transcript_hop_drop_confirm p variant ctxSTA scA scB hcard hpwe hbKck A hQ
  simp only [Experiment.advantage]
  game_trans [ProbComp.eval (ddhRandomExperiment q pwe D₀),
    saeTranscriptMidGame (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe A]
    using [hddh, hhop1, hhop2]

/-- **Passive Password Indistinguishability of WPA3 SAE (Offline Dictionary Resistance):**
for any two nonzero PWEs `pwe₁, pwe₂` in a prime-order group `G` (`Fintype.card G = q`),
distinguishing their unconstrained passive SAE transcripts in `qMax` ROM queries has advantage at
most the sum of their approximate-PPT DDH advantages plus
`8 * (q / 2 ^ sampleWidth) + 2 * (qMax / q) + 2 * (qMax / 2 ^ bKck)`. -/
theorem sae_passive_offline_dict_pwInd_le [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) {pwe₁ pwe₂ : G} (h₁ : pwe₁ ≠ 0) (h₂ : pwe₂ ≠ 0)
    (hbKck : bKck ≤ w)
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saePassiveTranscriptRealGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
          pwe₁ A)
        (saePassiveTranscriptRealGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
          pwe₂ A) ≤
      ddhAdvantage q pwe₁
          (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
            sampleWidth pwe₁ A) +
        ddhAdvantage q pwe₂
          (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
            sampleWidth pwe₂ A) +
        8 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        2 * ((qMax : ℝ≥0) / (q : ℝ≥0)) + 2 * ((qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)) := by
  have hb₁ := sae_passive_transcript_adv_le p encG variant ctxSTA scA scB hcard sampleWidth
    h₁ hbKck A hQ
  have hb₂ := sae_passive_transcript_adv_le p encG variant ctxSTA scA scB hcard sampleWidth
    h₂ hbKck A hQ
  simp only [Experiment.advantage] at hb₁ hb₂ ⊢
  game_trans [ProbComp.eval (saePassiveTranscriptIdealGame (w := w) p variant ctxSTA scA scB A)]
    using [hb₁, hb₂]

/-- Passive offline dictionary recovery game (RFC 7664 §1.2.2): draws a uniform password `pw` from a
finite dictionary `Dict`, runs an honest unconstrained passive SAE session with `pweOf pw`, gives
the `WPA3SAETranscript` and lazy RO to offline attacker `F`, and accepts iff `F` outputs `pw`. -/
noncomputable def saeOfflineDictRecoveryGame {Dict : Type} [Fintype Dict] [Nonempty Dict]
    [DecidableEq Dict] (pweOf : Dict → G)
    (F : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Dict) : Experiment := do
  let pw ← ProbComp.uniform Dict
  saePassiveTranscriptRealGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB (pweOf pw)
    (fun v => F v >>= fun guess => pure (decide (guess = pw)))

/-- **Offline Dictionary-Attack Resistance of WPA3 SAE (RFC 7664 §1.2.2):** against any finite
dictionary `Dict` with nonzero derived PWEs in a prime-order group `G` (`Fintype.card G = q`),
under unconstrained `commitFull` sampling and injective KDF encoding `encG`, a `qMax`-query offline
ROM attacker `F` observing a passive SAE transcript recovers a uniform password with probability at
most `1 / |Dict|` plus the dictionary-averaged approximate-PPT DDH advantage plus
`4 * (q / 2 ^ sampleWidth) + qMax / q + qMax / 2 ^ bKck` — the `1 / |Dict|` term is NOT amplified
by the number of offline hash queries `qMax`. -/
theorem sae_passive_offline_dict_recovery_le [Fact q.Prime] [Fintype G]
    {Dict : Type} [Fintype Dict] [Nonempty Dict] [DecidableEq Dict]
    (hcard : Fintype.card G = q) (sampleWidth : ℕ)
    (pweOf : Dict → G) (hpwe : ∀ pw : Dict, pweOf pw ≠ 0) (hbKck : bKck ≤ w)
    (F : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Dict)
    {qMax : ℕ} (hQ : ∀ v, (F v).IsQueryBounded qMax) :
    Experiment.succProbability
        (saeOfflineDictRecoveryGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pweOf F) ≤
      (Fintype.card Dict : ℝ≥0)⁻¹ +
        (Fintype.card Dict : ℝ≥0)⁻¹ *
          ∑ pw : Dict, ddhAdvantage q (pweOf pw)
            (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
              sampleWidth (pweOf pw)
              (fun v => F v >>= fun guess => pure (decide (guess = pw)))) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
  let test (pw : Dict) (v : WPA3SAETranscript q bConfirm G) : FunctionOracleComp Unit Bool :=
    F v >>= fun guess => pure (decide (guess = pw))
  have hQt (pw : Dict) (v : WPA3SAETranscript q bConfirm G) :
      (test pw v).IsQueryBounded qMax := by
    simpa only [test, add_zero] using (hQ v).bind fun _ => .pure _ 0
  let ddhAdv (pw : Dict) : ℝ≥0 :=
    ddhAdvantage q (pweOf pw)
      (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
        sampleWidth (pweOf pw) (test pw))
  let c : ℝ≥0 := 4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
    (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)
  let idealDict : Game := (PMF.uniformOfFintype Dict).bind fun pw =>
    ProbComp.eval (saePassiveTranscriptIdealGame (w := w) p variant ctxSTA scA scB (test pw))
  have htsum :
      (∑' pw : Dict, (PMF.uniformOfFintype Dict) pw * ((ddhAdv pw + c : ℝ≥0) : ℝ≥0∞)) =
        (((Fintype.card Dict : ℝ≥0)⁻¹ * ∑ pw : Dict, ddhAdv pw + c : ℝ≥0) : ℝ≥0∞) := by
    have hcardNe : (Fintype.card Dict : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, ← ENNReal.coe_natCast, ← ENNReal.coe_inv hcardNe,
      ← ENNReal.coe_mul]
    norm_cast
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_add, ← mul_assoc, inv_mul_cancel₀ hcardNe, one_mul]
  have hclose : CloseTo
      (ProbComp.eval (saeOfflineDictRecoveryGame (bKck := bKck) (w := w) p encG variant ctxSTA
        scA scB pweOf F))
      idealDict
      (((Fintype.card Dict : ℝ≥0)⁻¹ * ∑ pw : Dict, ddhAdv pw + c : ℝ≥0) : ℝ≥0∞) := by
    rw [← htsum]
    simp only [saeOfflineDictRecoveryGame, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine CloseTo.bind_right_tsum (PMF.uniformOfFintype Dict) fun pw _ => ?_
    refine Game.closeTo_iff_advantage_le.mpr ?_
    have hadv := sae_passive_transcript_adv_le p encG variant ctxSTA scA scB hcard sampleWidth
      (hpwe pw) hbKck (test pw) (hQt pw)
    simpa only [ddhAdv, c, add_assoc] using hadv
  have hideal : Game.succProbability idealDict = (Fintype.card Dict : ℝ≥0)⁻¹ := by
    let guessDist : PMF Dict :=
      (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgA =>
      (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgB =>
      (BitString.uniformList w).bind fun rawCA =>
      (BitString.uniformList w).bind fun rawCB =>
      (ProbOracleComp.runWith (roDistHandler w)
        (F (mkTranscriptView p variant ctxSTA scA scB msgA msgB rawCA rawCB)) []).map Prod.fst
    have heq : idealDict =
        guessDist.bind fun guess =>
          (PMF.uniformOfFintype Dict).bind fun pw =>
            (PMF.pure guess).map fun s' => decide (s' = pw) := by
      simp only [idealDict, guessDist, saePassiveTranscriptIdealGame, mkTranscriptView, test,
        ProbOracleComp.eval_runState, eval_roHandler, BitString.eval_sampleList,
        ProbComp.eval_uniform, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, pmf_norm]
      pmf_swap
    rw [heq]
    exact Game.succProbability_bind_uniformOfFintype_decide_eq guessDist PMF.pure
  have hstep :=
    Game.succProbability_le_add_of_advantage_le (Game.closeTo_iff_advantage_le.mp hclose)
  rw [hideal] at hstep
  exact hstep.trans_eq (by dsimp only [ddhAdv, c]; ring)

/-- Fixed-parameter strict-PPT (`IsPPTOn`) certificate for `saeTranscriptDdhDistinguisher` on
encoded DDH triples `(u, v, z) : G × G × G`, obtained by projecting `SAEPassiveView` to
`WPA3SAETranscript` and applying `isPPTOn_saeDdhDistinguisher`. -/
theorem isPPTOn_saeTranscriptDdhDistinguisher (encZ : ZMod q ↪ List Bool) (sampleWidth : ℕ)
    (pwe : G)
    (hsubSmul : ComputableInPolyTime (fun x : G × ZMod q => x.1 - x.2 • pwe)
      (encProd encG encZ) encG)
    (hkdfCtx : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeKdfContext p variant ctxSTA m.1 m.2))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (hinA : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeConfirmInput p variant ctxSTA scA m.1 m.2))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (hinB : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB m.2 m.1))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    {A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn (encWPA3SAETranscript encZ encG) encBool A) :
    IsPPTOn (encProd encG (encProd encG encG)) encBool
      (fun t => saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA
        scA scB sampleWidth pwe A t.1 t.2.1 t.2.2) :=
  isPPTOn_saeDdhDistinguisher (bKck := bKck) (bPmk := 0) (w := w) p encG variant ctxSTA scA scB
    encZ sampleWidth pwe hsubSmul hkdfCtx hinA hinB
    (hA.preprocess (by fun_prop :
      ComputableInPolyTime (PAKEView.transcript (T := WPA3SAETranscript q bConfirm G)
        (K := BitString 0))
        (encSAEPassiveView encZ encG) (encWPA3SAETranscript encZ encG)))

end OfflineDictionary

/-! ### Section 4: Active Confirm-Tag Forgery under Uncompromised `KCK` -/

section ActiveConfirmForgery

variable {bKck bConfirm w : ℕ}

/-- Active SAE confirm-tag forgery experiment under an uncompromised uniform `KCK`: the honest
party's own confirm tag `cOwn = H_cn(KCK, inOwn)` is cached in the lazy RO and handed to active
forger `F`, who wins by outputting a valid peer confirm tag for a distinct confirm input
`inPeer ≠ inOwn` (guaranteed unconditionally for `.saev2`/`.saev3` and whenever `msgPeer ≠ msgOwn`
for `.sae`). -/
noncomputable def saeConfirmForgeGame (inOwn inPeer : List Bool)
    (F : BitString bConfirm → FunctionOracleComp Unit (BitString bConfirm)) : Game :=
  (BitString.uniformList w).bind fun rawOwn =>
  (PMF.uniformOfFintype (BitString bKck)).bind fun kck =>
  (ProbOracleComp.runWith (roDistHandler w) (F (BitString.ofList bConfirm rawOwn))
    [(saeConfirmQueryKey kck inOwn, rawOwn)]).bind fun (tag, cache) =>
  (roDistHandler w ((), saeConfirmQueryKey kck inPeer) cache).map fun (rawPeer, _) =>
    decide (tag = BitString.ofList bConfirm rawPeer)

/-- **Active SAE Confirm-Tag Forgery Bound:** whenever `inPeer ≠ inOwn` and `bConfirm ≤ w`, any
`qMax`-query active ROM forger observing the honest peer's confirm tag forges a valid peer confirm
tag under an uncompromised uniform `KCK` with probability at most
`qMax / 2 ^ bKck + 1 / 2 ^ bConfirm`. -/
theorem sae_active_confirm_forge_le (inOwn inPeer : List Bool) (hne : inPeer ≠ inOwn)
    (hbConf : bConfirm ≤ w)
    (F : BitString bConfirm → FunctionOracleComp Unit (BitString bConfirm))
    {qMax : ℕ} (hQ : ∀ c, (F c).IsQueryBounded qMax) :
    Game.succProbability (saeConfirmForgeGame (bKck := bKck) (w := w) inOwn inPeer F) ≤
      (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) + (2 ^ bConfirm : ℝ≥0)⁻¹ := by
  refine ENNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability_ennreal, ENNReal.coe_add, coe_nat_div_pow_eq_mul_inv,
    ENNReal.coe_inv (pow_ne_zero bConfirm two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat]
  dsimp only [saeConfirmForgeGame]
  refine PMF.bind_apply_le_on_support _ fun rawOwn _ => ?_
  let pred (key : List Bool) (kck : BitString bKck) : Prop :=
    ∃ inp : List Bool, key = saeConfirmQueryKey kck inp
  have hsub : ∀ key, {kck : BitString bKck | pred key kck}.Subsingleton := by
    intro key k₁ ⟨i₁, h₁⟩ k₂ ⟨i₂, h₂⟩
    exact (saeConfirmQueryKey_inj (h₁.symm.trans h₂)).1
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
    ro_bind_check_le_with_init (α := BitString bKck) w
      (fun kck => [(saeConfirmQueryKey kck inOwn, rawOwn)])
      (fun kck tag cache =>
        (roDistHandler w ((), saeConfirmQueryKey kck inPeer) cache).map fun (rawPeer, _) =>
          decide (tag = BitString.ofList bConfirm rawPeer))
      pred hsub
      (fun kck e he => by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨inOwn, rfl⟩)
      (fun kck tag pre hpre => by
        have hlk : (pre ++ [(saeConfirmQueryKey kck inOwn, rawOwn)]).lookup
            (saeConfirmQueryKey kck inPeer) = none :=
          List.lookup_eq_none_iff.2 fun e he => bne_iff_ne.2 fun hq => by
            rcases List.mem_append.mp he with hp | hi
            · exact hpre e hp ⟨inPeer, hq.symm⟩
            · simp only [List.mem_singleton] at hi
              subst hi
              exact hne (saeConfirmQueryKey_inj hq).2
        dsimp only [roDistHandler]
        rw [Cslib.memoize_of_none _ _ _ hlk]
        simp only [pmf_norm, eq_comm (a := tag)]
        change ((BitString.uniformList w).map
          ((fun x => decide (x = tag)) ∘ BitString.ofList bConfirm)) true ≤ _
        simp only [← PMF.map_comp, map_ofList_uniformList hbConf, PMF.map_decide_eq_apply_true,
          PMF.uniformOfFintype_apply, BitString.card, Nat.cast_pow, Nat.cast_ofNat, le_rfl])
      (F (BitString.ofList bConfirm rawOwn)) (hQ _)

end ActiveConfirmForgery

/-! ### Section 5: Concrete Non-Vacuity Witnesses (`ZMod 7`, `Fin 4`, `qMax = 1`) -/

section Witnesses

open Cslib.Crypto.Protocols.PAKE.CPace

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def encodeZ7 (x : ZMod 7) : List Byte :=
  [⟨x.val, by have := x.val_lt; omega⟩]

private def decodeZ7 : List Byte → Option (ZMod 7)
  | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
  | _ => none

private theorem decodeZ7_encodeZ7 (x : ZMod 7) : decodeZ7 (encodeZ7 x) = some x := by
  simp [encodeZ7, decodeZ7, x.val_lt]

private def mapNonzeroZ7 (bs : List Byte) : ZMod 7 :=
  ((bs.foldl (fun acc b => (acc * 3 + b.val) % 6) 0 + 1 : ℕ) : ZMod 7)

private def macScalarZ7 (p : List Byte × List Byte) : (ZMod 7)ˣ :=
  Units.mk0 (mapNonzeroZ7 (p.1 ++ p.2)) (by
    dsimp only [mapNonzeroZ7]
    intro h
    have hlt : (p.1 ++ p.2).foldl (fun acc b => (acc * 3 + b.val) % 6) 0 < 6 := by
      have hmod : ∀ (xs : List Byte) (a : ℕ), a < 6 →
          xs.foldl (fun acc b => (acc * 3 + b.val) % 6) a < 6 := by
        intro xs
        induction xs with
        | nil => intro a ha; exact ha
        | cons _ tl ih => intro a _; exact ih _ (Nat.mod_lt _ (by decide))
      exact hmod (p.1 ++ p.2) 0 (by decide)
    have hval := congrArg ZMod.val h
    simp only [ZMod.val_natCast, ZMod.val_zero] at hval
    omega)

private def paramsZ7 : DragonflyParams 7 (ZMod 7) where
  encode := encodeZ7
  encodeShared := encodeZ7
  decode := decodeZ7
  decode_encode := decodeZ7_encodeZ7
  hashPWE pair pw := mapNonzeroZ7 (pair.1 ++ pair.2 ++ pw)
  hashToPT ssid pw pwId := mapNonzeroZ7 (ssid ++ pw ++ pwId)
  deriveMacScalar := macScalarZ7

private def encZ7Bits : ZMod 7 ↪ List Bool where
  toFun x := bytesToBitsBE (encodeZ7 x)
  inj' x y h := by
    have h1 := congrArg bitsToBytesBE? h
    simp only [bitsToBytesBE?_bytesToBitsBE, Option.some.injEq] at h1
    exact Option.some.inj (by rw [← decodeZ7_encodeZ7 x, ← decodeZ7_encodeZ7 y, h1])

private def testKeySchedule : SAEKeySchedule 4 4 4 4 where
  kdfSAE shared ctx :=
    let b := bytesToBitsBE (shared ++ ctx)
    (BitString.ofList 4 b, BitString.ofList 4 (b.drop 4))
  kdfSAEPK shared ctx :=
    let b := bytesToBitsBE (shared ++ ctx)
    (BitString.ofList 4 b, BitString.ofList 4 (b.drop 4), BitString.ofList 4 (b.drop 8))
  confirmMac kck inp :=
    BitString.ofList 4 (List.ofFn kck ++ bytesToBitsBE inp)

private def macSta : List Byte := [0x01, 0x02, 0x03, 0x04, 0x05, 0x06]
private def macAp : List Byte := [0x10, 0x20, 0x30, 0x40, 0x50, 0x60]

private def ctxSta : SAESessionCtx :=
  ⟨asciiBytes "CafeWiFi", asciiBytes "wifi-pass", [], macSta, macAp, .sta⟩

private def secA : CommitSecrets 7 :=
  ⟨⟨2, 4, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩⟩

private def secB : CommitSecrets 7 :=
  ⟨⟨5, 3, by decide, by decide⟩, ⟨4, 2, by decide, by decide⟩⟩

private def trivialWordSig : WordSignatureScheme where
  keyGen _ := pure (bytesToBitsBE [0xaa], [true])
  sign _ msg := pure msg
  verify _ msg sig := sig == msg
  keyGen_ppt := (ComputableInPolyTime.const (bytesToBitsBE [0xaa], [true])).isPPTOn
  sign_ppt := (ComputableInPolyTime.snd encBits encBits).isPPTOn
  verify_polyTime := by fun_prop
  verify_sign _ _ _ _ msg sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    simp [hsig]

private def trivialModWrap : SAEPKWrap 4 (List Byte) where
  wrap _ m := m
  unwrap _ c := some c
  unwrap_wrap _ _ := rfl

private def encodeBoolBytes (bs : List Bool) : List Byte :=
  bs.map fun b => if b then 1 else 0

private def decodeBoolBytes (bs : List Bool) : List Bool :=
  bs.map fun b => b != 0

private theorem decodeBoolBytes_encodeBoolBytes (bs : List Bool) :
    decodeBoolBytes (encodeBoolBytes bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    cases b
    · change (false :: decodeBoolBytes (encodeBoolBytes tl)) = false :: tl
      exact congrArg (false :: ·) ih
    · change (true :: decodeBoolBytes (encodeBoolBytes tl)) = true :: tl
      exact congrArg (true :: ·) ih

private def trivialBundleWrap : SAEPKWrap 4 SAEPKBundle where
  wrap _ b := lvCat [b.modifier, b.kAp, encodeBoolBytes b.keyAuth]
  unwrap _ c := do
    let (m, r1) ← parsePrependLen c
    let (k, r2) ← parsePrependLen r1
    let (sigB, _) ← parsePrependLen r2
    some ⟨m, k, decodeBoolBytes sigB⟩
  unwrap_wrap _ b := by
    have hlast : parsePrependLen (prependLen (encodeBoolBytes b.keyAuth)) =
        some (encodeBoolBytes b.keyAuth, []) := by
      simpa only [List.append_nil] using parsePrependLen_append (encodeBoolBytes b.keyAuth) []
    simp only [lvCat_cons, lvCat_nil, List.append_nil, Option.bind_eq_bind,
      parsePrependLen_append, Option.bind_some, hlast, decodeBoolBytes_encodeBoolBytes]

private def testSaePkConfig : SAEPKConfig 4 where
  sec := 1
  fpBits := 8
  fpHash _ := List.replicate 16 false
  sigScheme := trivialWordSig
  modWrap := trivialModWrap
  bundleWrap := trivialBundleWrap

private theorem pwe_hnp_ne_zero :
    derivePWE paramsZ7 .huntingAndPecking ctxSta.ssid ctxSta.password ctxSta.passwordId
      ctxSta.ownMac ctxSta.peerMac ≠ 0 := by
  decide

private theorem pwe_h2e_ne_zero :
    derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password ctxSta.passwordId
      ctxSta.ownMac ctxSta.peerMac ≠ 0 := by
  decide

private example :
    derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password [] macSta macAp =
      derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password [] macAp macSta ∧
    processCommitGroup (1 : ZMod 7) secA (commit (1 : ZMod 7) secA) = none ∧
    processCommitWire paramsZ7 (1 : ZMod 7) secA ⟨3, [0x09]⟩ = none ∧
    deriveSharedGroup (1 : ZMod 7) secA.rand
      ⟨(commit (1 : ZMod 7) secB).scalar + 3,
        (commit (1 : ZMod 7) secB).element - (3 : ZMod 7) • (1 : ZMod 7)⟩ =
      deriveSharedGroup (1 : ZMod 7) secA.rand (commit (1 : ZMod 7) secB) ∧
    passiveCommitFullLaw 7 (1 : ZMod 7) = passiveCommitFullLaw 7 (2 : ZMod 7) ∧
    CloseTo (passiveCommitUnitLaw 7 (1 : ZMod 7)) (passiveCommitUnitLaw 7 (2 : ZMod 7))
      (8 * (7 : ℝ≥0∞)⁻¹) :=
  ⟨derivePWE_comm paramsZ7 .hashToElement _ _ _ _ _,
    processCommitGroup_reflection_none (1 : ZMod 7) secA,
    by decide,
    commit_reblind_invariant (1 : ZMod 7) secA.rand 3 (commit (1 : ZMod 7) secB),
    passiveCommitFullLaw_eq_of_ne_zero 7 (ZMod.card 7) (by decide) (by decide),
    closeTo_passiveCommitUnitLaw_of_ne_zero 7 (ZMod.card 7) (by decide) (by decide)⟩

private example (v : SAEVariant) :
    let pwe := derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password ctxSta.passwordId
      ctxSta.ownMac ctxSta.peerMac
    let msgA := commit pwe secA
    let msgB := commit pwe secB
    ∃ kElem : ZMod 7,
      processCommitGroup pwe secA msgB = some kElem ∧
      processCommitGroup pwe secB msgA = some kElem ∧
      saeDeriveKeys paramsZ7 testKeySchedule v false ctxSta msgA msgB kElem =
        saeDeriveKeys paramsZ7 testKeySchedule v false ctxSta.peerCtx msgB msgA kElem := by
  have hne : commit (derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password
      ctxSta.passwordId ctxSta.ownMac ctxSta.peerMac) secB ≠
    commit (derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password
      ctxSta.passwordId ctxSta.ownMac ctxSta.peerMac) secA := by decide
  have hsA : (commit (derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password
      ctxSta.passwordId ctxSta.ownMac ctxSta.peerMac) secA).scalar ≠ 0 := by decide
  have hsB : (commit (derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password
      ctxSta.passwordId ctxSta.ownMac ctxSta.peerMac) secB).scalar ≠ 0 := by decide
  obtain ⟨k, h1, h2, h3, _, _⟩ :=
    sae_honest_key_agreement paramsZ7 testKeySchedule v .hashToElement false ctxSta secA secB
      1 1 pwe_h2e_ne_zero hne hsA hsB
  have hcomm : derivePWE paramsZ7 .hashToElement ctxSta.peerCtx.ssid ctxSta.peerCtx.password
      ctxSta.peerCtx.passwordId ctxSta.peerCtx.ownMac ctxSta.peerCtx.peerMac =
      derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password ctxSta.passwordId
        ctxSta.ownMac ctxSta.peerMac :=
    derivePWE_comm paramsZ7 .hashToElement ctxSta.ssid ctxSta.password ctxSta.passwordId
      ctxSta.peerMac ctxSta.ownMac
  rw [hcomm] at h1 h2 h3
  exact ⟨k, h1, h2, h3⟩

private example :
    let ctxSta2 : SAESessionCtx := { ctxSta with ownMac := macAp, peerMac := macSta, role := .sta }
    let ctxOtherSsid : SAESessionCtx := { ctxSta.peerCtx with ssid := asciiBytes "EvilWiFi" }
    let pwe := derivePWE paramsZ7 .huntingAndPecking ctxSta.ssid ctxSta.password ctxSta.passwordId
      ctxSta.ownMac ctxSta.peerMac
    let msg1 := commit pwe secA
    let msg2 := commit pwe secB
    (∃ kElem : ZMod 7,
      processCommitGroup pwe secA msg2 = some kElem ∧
      saeVerifyConfirm paramsZ7 testKeySchedule .sae ctxSta
        (saeDeriveKeys paramsZ7 testKeySchedule .sae false ctxSta msg1 msg2 kElem).kck 1 msg1 msg2
        (saeMakeConfirm paramsZ7 testKeySchedule .sae ctxSta2
          (saeDeriveKeys paramsZ7 testKeySchedule .sae false ctxSta2 msg2 msg1 kElem).kck
          1 msg2 msg1) = true) ∧
    saeConfirmInput paramsZ7 .saev2 ctxSta2 1 msg2 msg1 ≠
      saeConfirmInput paramsZ7 .saev2 ctxSta.peerCtx 1 msg2 msg1 ∧
    saeConfirmInput paramsZ7 .saev3 ctxSta2 1 msg2 msg1 ≠
      saeConfirmInput paramsZ7 .saev3 ctxSta.peerCtx 1 msg2 msg1 ∧
    saeConfirmInput paramsZ7 .saev3 ctxOtherSsid 1 msg2 msg1 ≠
      saeConfirmInput paramsZ7 .saev3 ctxSta.peerCtx 1 msg2 msg1 := by
  intro ctxSta2 ctxOtherSsid pwe msg1 msg2
  have hne : commit pwe secB ≠ commit pwe secA := by decide
  have hsA : (commit pwe secA).scalar ≠ 0 := by decide
  have hsB : (commit pwe secB).scalar ≠ 0 := by decide
  obtain ⟨k, h1, _, _, hv1, _⟩ :=
    standardSAE_sameRole_relay_attack paramsZ7 testKeySchedule .huntingAndPecking false
      ctxSta ctxSta2 secA secB 1 1 rfl rfl rfl rfl rfl pwe_hnp_ne_zero hne hsA hsB
  have hcomm : derivePWE paramsZ7 .huntingAndPecking ctxSta2.ssid ctxSta2.password
      ctxSta2.passwordId ctxSta2.ownMac ctxSta2.peerMac = pwe :=
    derivePWE_comm paramsZ7 .huntingAndPecking ctxSta.ssid ctxSta.password ctxSta.passwordId
      macAp macSta
  rw [hcomm] at h1 hv1
  refine ⟨⟨k, h1, hv1⟩,
    saev2_blocks_sameRole_relay paramsZ7 (by decide) ctxSta ctxSta2 rfl 1 msg1 msg2,
    saev2_blocks_sameRole_relay paramsZ7 (by decide) ctxSta ctxSta2 rfl 1 msg1 msg2,
    saev3_blocks_crossSsid_relay paramsZ7 ctxSta ctxOtherSsid (by decide) 1 msg1 msg2⟩

private example :
    (wpa3SaeStagePAKE paramsZ7 testKeySchedule .saev3 .hashToElement
      ctxSta.ssid [] macSta macAp).Correct ∧
    saePkCheckFingerprint (fun _ => List.replicate 8 false) 1 8 ctxSta.ssid [0x42] [0xaa]
      [] = false ∧
    saePkCheckFingerprint testSaePkConfig.fpHash testSaePkConfig.sec testSaePkConfig.fpBits
      ctxSta.ssid [0x42] [0xaa] (List.replicate 8 true) = false ∧
    let msgA := commit (1 : ZMod 7) secA
    let msgB := commit (1 : ZMod 7) secB
    let kck : BitString 4 := fun _ => false
    let kek : BitString 4 := fun _ => true
    let fp : List Bool := List.replicate 8 false
    (∀ payload ∈ (ProbComp.eval (saePkApConfirm paramsZ7 testKeySchedule testSaePkConfig .saev3
        ctxSta.peerCtx kck kek 1 msgB msgA [0x42] [0xaa] [true])).support,
      saePkStaVerify paramsZ7 testKeySchedule testSaePkConfig .saev3 ctxSta kck kek 1
        msgA msgB fp payload = true) ∧
    (∀ payload ∈ (ProbComp.eval (saePkPlusApConfirm paramsZ7 testKeySchedule testSaePkConfig .saev3
        ctxSta.peerCtx kck kek 1 msgB msgA [0x42] [0xaa] [true])).support,
      saePkPlusStaVerify paramsZ7 testKeySchedule testSaePkConfig .saev3 ctxSta kck kek 1
        msgA msgB fp payload = true) := by
  have hkey : (bytesToBitsBE [0xaa], [true]) ∈
      (ProbComp.eval (testSaePkConfig.sigScheme.keyGen 1)).support := by
    simp [testSaePkConfig, trivialWordSig]
  have hfp : saePkCheckFingerprint testSaePkConfig.fpHash testSaePkConfig.sec
      testSaePkConfig.fpBits ctxSta.ssid [0x42] [0xaa] (List.replicate 8 false) = true := by
    decide
  exact ⟨wpa3SaeStagePAKE_correct paramsZ7 testKeySchedule .saev3 .hashToElement
      ctxSta.ssid [] macSta macAp,
    by decide, by decide,
    fun p hp => saePk_honest_complete paramsZ7 testKeySchedule testSaePkConfig .saev3 ctxSta
      (fun _ => false) (fun _ => true) 1 _ _ 1 [0x42] [0xaa] [true] _ hkey hfp p hp,
    fun p hp => saePkPlus_honest_complete paramsZ7 testKeySchedule testSaePkConfig .saev3 ctxSta
      (fun _ => false) (fun _ => true) 1 _ _ 1 [0x42] [0xaa] [true] _ hkey hfp p hp⟩

/-- Non-vacuous concrete security witnesses on `ZMod 7` with `sampleWidth = 8`, `qMax = 1`
querying adversaries, evaluated `ddhAdvantage = 0`, and strictly sub-unit (`< 1`) bounds. -/
private example :
    let A1 : SAEPassiveView 7 4 4 (ZMod 7) → FunctionOracleComp Unit Bool :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure false
    let AT1 : WPA3SAETranscript 7 4 (ZMod 7) → FunctionOracleComp Unit Bool :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure false
    let FDict1 : WPA3SAETranscript 7 4 (ZMod 7) → FunctionOracleComp Unit (Fin 4) :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure 0
    let FConf1 : BitString 4 → FunctionOracleComp Unit (BitString 4) :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure (fun _ => false)
    let pweOf : Fin 4 → ZMod 7 := fun i => ((i.val + 1 : ℕ) : ZMod 7)
    Experiment.advantage
        (saePassiveKeyRealGame (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1 1 A1)
        (saePassiveKeyIdealGame (bKck := 4) (w := 8) paramsZ7 .saev3 ctxSta 1 1 1 A1) ≤
      4 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + (1 : ℝ≥0) / (7 : ℝ≥0) ∧
    Experiment.advantage
        (saePassiveTranscriptRealGame (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
          1 AT1)
        (saePassiveTranscriptRealGame (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
          2 AT1) ≤
      8 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + 2 * ((1 : ℝ≥0) / (7 : ℝ≥0)) +
        2 * ((1 : ℝ≥0) / (2 ^ 4 : ℝ≥0)) ∧
    Experiment.succProbability
        (saeOfflineDictRecoveryGame (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
          pweOf FDict1) ≤
      (4 : ℝ≥0)⁻¹ + 4 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + (1 : ℝ≥0) / (7 : ℝ≥0) +
        (1 : ℝ≥0) / (2 ^ 4 : ℝ≥0) ∧
    Game.succProbability
        (saeConfirmForgeGame (bKck := 4) (w := 8) [false] [true] FConf1) ≤
      (1 : ℝ≥0) / (2 ^ 4 : ℝ≥0) + (2 ^ 4 : ℝ≥0)⁻¹ ∧
    (8 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + 2 * ((1 : ℝ≥0) / (7 : ℝ≥0)) +
      2 * ((1 : ℝ≥0) / (2 ^ 4 : ℝ≥0)) < 1) ∧
    ((4 : ℝ≥0)⁻¹ + 4 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + (1 : ℝ≥0) / (7 : ℝ≥0) +
      (1 : ℝ≥0) / (2 ^ 4 : ℝ≥0) < 1) := by
  intro A1 AT1 FDict1 FConf1 pweOf
  have hQ1 : ∀ v, (A1 v).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure false 0
  have hQT1 : ∀ v, (AT1 v).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure false 0
  have hQF1 : ∀ v, (FDict1 v).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure 0 0
  have hQC1 : ∀ c, (FConf1 c).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure _ 0
  have hpwe : ∀ i : Fin 4, pweOf i ≠ 0 := by intro i; fin_cases i <;> decide
  have hddhA1 : ddhAdvantage 7 (1 : ZMod 7)
      (saeDdhDistinguisher (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1 8 1 A1) =
      0 := by
    simp only [ddhAdvantage, Experiment.advantage, ddhRealExperiment, ddhRandomExperiment,
      saeDdhDistinguisher, A1, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, eval_roHandler, pmf_norm,
      PMF.bind_const, Game.advantage_self]
  have hddhAT1 (g : ZMod 7) : ddhAdvantage 7 g
      (saeTranscriptDdhDistinguisher (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1 8
        g AT1) = 0 := by
    simp only [ddhAdvantage, Experiment.advantage, ddhRealExperiment, ddhRandomExperiment,
      saeTranscriptDdhDistinguisher, saeDdhDistinguisher, AT1, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      eval_roHandler, pmf_norm, PMF.bind_const, Game.advantage_self]
  have hddhFD1 (pw : Fin 4) : ddhAdvantage 7 (pweOf pw)
      (saeTranscriptDdhDistinguisher (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1 8
        (pweOf pw) (fun v => FDict1 v >>= fun guess => pure (decide (guess = pw)))) = 0 := by
    have hfd : (fun v : WPA3SAETranscript 7 4 (ZMod 7) =>
        FDict1 v >>= fun guess => pure (decide (guess = pw))) =
        fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure (decide ((0 : Fin 4) = pw)) := by
      funext _
      simp [FDict1]
    rw [hfd]
    simp only [ddhAdvantage, Experiment.advantage, ddhRealExperiment, ddhRandomExperiment,
      saeTranscriptDdhDistinguisher, saeDdhDistinguisher, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      eval_roHandler, pmf_norm, PMF.bind_const, Game.advantage_self]
  have h1 := sae_passive_keyInd_le_ddh (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1 8
    (pwe := (1 : ZMod 7)) (by decide) (by decide) A1 hQ1
  have h2 := sae_passive_offline_dict_pwInd_le (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3
    ctxSta 1 1 (ZMod.card 7) 8 (pwe₁ := (1 : ZMod 7)) (pwe₂ := (2 : ZMod 7)) (by decide)
    (by decide) (by decide) AT1 hQT1
  have h3 := sae_passive_offline_dict_recovery_le (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3
    ctxSta 1 1 (ZMod.card 7) 8 pweOf hpwe (by decide) FDict1 hQF1
  have h4 := sae_active_confirm_forge_le (bKck := 4) (w := 8) [false] [true] (by decide)
    (by decide) FConf1 hQC1
  rw [hddhA1, zero_add] at h1
  rw [hddhAT1 1, hddhAT1 2, zero_add, zero_add] at h2
  simp only [hddhFD1, Finset.sum_const_zero, mul_zero, add_zero, Fintype.card_fin] at h3
  exact ⟨by simpa only [Nat.cast_one, Nat.cast_ofNat] using h1,
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using h2,
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using h3,
    by simpa only [Nat.cast_one] using h4,
    by norm_num, by norm_num⟩

/-- Checked concrete `IsPPTOn` witness on odd prime `ZMod 7` with `sampleWidth = 8`, proving
non-vacuity of both `isPPTOn_saeDdhDistinguisher` and `isPPTOn_saeTranscriptDdhDistinguisher`. -/
private example :
    let A0 : SAEPassiveView 7 4 4 (ZMod 7) → FunctionOracleComp Unit Bool := fun _ => pure false
    let AT0 : WPA3SAETranscript 7 4 (ZMod 7) → FunctionOracleComp Unit Bool := fun _ => pure false
    IsPPTOn (encProd encZ7Bits (encProd encZ7Bits encZ7Bits)) encBool
      (fun t => saeDdhDistinguisher (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1 8
        (1 : ZMod 7) A0 t.1 t.2.1 t.2.2) ∧
    IsPPTOn (encProd encZ7Bits (encProd encZ7Bits encZ7Bits)) encBool
      (fun t => saeTranscriptDdhDistinguisher (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3
        ctxSta 1 1 8 (1 : ZMod 7) AT0 t.1 t.2.1 t.2.2) := by
  intro A0 AT0
  refine ⟨isPPTOn_saeDdhDistinguisher (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
      encZ7Bits 8 (1 : ZMod 7)
      (ComputableInPolyTime.of_finite _) (ComputableInPolyTime.of_finite _)
      (ComputableInPolyTime.of_finite _) (ComputableInPolyTime.of_finite _)
      (ComputableInPolyTime.const false).isOraclePPTOn,
    isPPTOn_saeTranscriptDdhDistinguisher (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
      encZ7Bits 8 (1 : ZMod 7)
      (ComputableInPolyTime.of_finite _) (ComputableInPolyTime.of_finite _)
      (ComputableInPolyTime.of_finite _) (ComputableInPolyTime.of_finite _)
      (ComputableInPolyTime.const false).isOraclePPTOn⟩

end Witnesses

end Cslib.Crypto.Protocols.PAKE.WPA3SAE
