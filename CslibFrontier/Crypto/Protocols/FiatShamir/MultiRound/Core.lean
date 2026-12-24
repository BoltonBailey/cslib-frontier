/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.Hash.Sponge
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Basic
public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.Defs
import Mathlib.Tactic.FinCases

/-!
# Multi-Round Public-Coin Protocols, `SigmaProtocol` Embedding, and Duplex-Sponge Framing

Core protocol and transcript framing layer for the unified multi-round Fiat–Shamir framework
(Refs #18076), consumed by `CslibFrontier.Crypto.Protocols.FiatShamir.MultiRound`:

* **Section 1**: canonical `k`-round (`(2k + 1)`-move) public-coin interactive protocols
  (`MultiRoundProtocol`), `SigmaProtocol` embedded as the `k = 1` instance (`ofSigmaProtocol`),
  and multi-round `(k₀, …, k_{r-1})`-tree special soundness via `TreeSpecialSound.TranscriptTree`.
* **Section 2**: self-delimiting prefix-free length-delimited byte framing over `List Byte`,
  IETF/CFRG duplex-sponge transcript state machine (`DuplexSponge` with `init`, `absorb`,
  `absorbList`, `squeeze`, `ratchet`, `applyOp`, `applyOps`) over `Cslib.Crypto.Sponge`, framing
  and session injectivity (`encodeTranscriptFrame_injective`, `encodeDuplexSession_injective`),
  and direct duplex-sponge collision reductions (`DuplexSponge.badEvent_of_squeeze_eq`,
  `DuplexSponge.badEvent_of_applyOps_capacity_eq`, `DuplexSponge.badEvent_of_applyOps_squeeze_eq`).

## Main definitions

* `MultiRoundTranscript`, `MultiRoundProof`, `language`, `MultiRoundProtocol`,
  `SigmaEmbedState`, `ofSigmaProtocol`, `roundSpec`, `allMsgsToFin`, `allChalsToFin`,
  `MultiRoundProtocol.TreeSpecialSoundness`, `ofSigmaTreeExtract`.
* `encodeVarNat`, `frameBytes`, `frameBytesList`, `SpongeOpTag`, `TranscriptOp`, `encodeOp`,
  `encodeInitHeader`, `TranscriptFrame`, `encodeTranscriptFrame`, `encodeDuplexSession`,
  `DuplexSponge`, `SqueezeResult`, `DuplexSponge.applyOp`, `DuplexSponge.applyOps`,
  `DuplexSponge.IsBlockInput`, `DuplexSponge.IsOpsInput`, `DuplexSponge.IsSessionInput`,
  `byteToRateBlock`, `bytesToRateBlocks`.

## Main results

* `ofSigmaProtocol_transcript`, `ofSigmaProtocol_complete_iff`,
  `ofSigmaProtocol_treeSpecialSoundness_iff`.
* `encodeVarNat_prefix_free`, `frameBytes_prefix_free`, `frameBytesList_prefix_free`,
  `encodeOp_prefix_free`, `encodeInitHeader_prefix_free`, `encodeTranscriptFrame_prefix_free`,
  `encodeTranscriptFrame_injective`, `encodeDuplexSession_injective`,
  `DuplexSponge.squeeze_outputs_eq_hashBlocks`, `DuplexSponge.badEvent_of_squeeze_eq`,
  `DuplexSponge.badEvent_of_applyOps_capacity_eq`, `DuplexSponge.badEvent_of_applyOps_squeeze_eq`,
  `byteToRateBlock_injective`, `bytesToRateBlocks_injective`.

## References

* [FiatShamir1986];
* [AFK2022] (verified against the open-access *J. Cryptol.* 36:36 (2023) extended version of
  TCC 2022: Section 2.1, Definitions 1 and 3, `(2μ + 1)`-move public-coin interactive proofs,
  pp. 7-8; Section 2.2, Definitions 6 and 7, `(k_1, ..., k_μ)`-trees of transcripts and
  special soundness, pp. 8-9);
* [BertoniDaemenPeetersVanAssche2008] (verified against the 17-page author PDF: Section 3.1,
  Definition 2 and Algorithm 1, sponge construction `S[F]`, pp. 5-6; Section 3.3, padded sponge
  construction, p. 7);
* [BonehShoup2023], v0.6, Section 19.4 (Sigma protocols: basic definitions, Section 19.4.1
  Special soundness, and Section 19.4.2 Special honest verifier zero knowledge, printed
  pp. 771-774 / PDF pp. 785-788).
-/

public section

namespace Cslib.Crypto.Protocols.FiatShamir

open Cslib Cslib.Crypto Cslib.Crypto.Protocols

universe u

/-! ## Section 1: Multi-Round Public-Coin Protocols & `SigmaProtocol` Embedding -/

section MultiRoundProtocolDef

/-- Complete transcript of a `k`-round public-coin interactive protocol. -/
@[ext]
structure MultiRoundTranscript (k : ℕ) (Msg Chal Resp : Type u) where
  /-- Prover messages sent before each verifier challenge. -/
  msgs : Fin k → Msg
  /-- Verifier public-coin challenges across the `k` rounds. -/
  chals : Fin k → Chal
  /-- Final prover response sent after all `k` challenges. -/
  resp : Resp

/-- Prover-side non-interactive proof for a `k`-round public-coin protocol. -/
@[ext]
structure MultiRoundProof (k : ℕ) (Msg Resp : Type u) where
  /-- Prover messages across all `k` rounds. -/
  msgs : Fin k → Msg
  /-- Final prover response. -/
  resp : Resp

/-- Pair list `[(msgs 0, chals 0), …, (msgs (k - 1), chals (k - 1))]` of a full transcript. -/
@[expose] def MultiRoundTranscript.roundPairs {k : ℕ} {Msg Chal Resp : Type u}
    (tr : MultiRoundTranscript k Msg Chal Resp) : List (Msg × Chal) :=
  List.ofFn fun j : Fin k => (tr.msgs j, tr.chals j)

/-- The pair list of a `k`-round transcript has exact length `k`. -/
@[simp, scoped grind =] theorem MultiRoundTranscript.length_roundPairs
    {k : ℕ} {Msg Chal Resp : Type u} (tr : MultiRoundTranscript k Msg Chal Resp) :
    tr.roundPairs.length = k := by
  simp only [roundPairs, List.length_ofFn]

/-- Language of statements admitting at least one witness under relation `R`. -/
@[expose] def language {Witness Statement : Type u} (R : Witness → Statement → Prop) :
    Set Statement :=
  {y | ∃ x, R x y}

/-- Membership in `language R` is existence of a witness. -/
@[simp, scoped grind =] theorem mem_language_iff {Witness Statement : Type u}
    {R : Witness → Statement → Prop} {y : Statement} : y ∈ language R ↔ ∃ x, R x y := Iff.rfl

/-- Canonical `k`-round (`(2k + 1)`-move) public-coin interactive protocol. -/
structure MultiRoundProtocol (k : ℕ) (Witness Statement Msg Chal Resp : Type u) where
  /-- Prover's private state carried across rounds. -/
  State : Type u
  /-- Initialize the prover's private state before round `0`. -/
  init : Witness → Statement → PMF State
  /-- Round-`j` prover step sampling message `m_j` and updated state given prior challenges. -/
  proverMsg : (j : Fin k) → Witness → Statement → State → (Fin j.val → Chal) → PMF (Msg × State)
  /-- Deterministic final response produced after all `k` challenges. -/
  finalResponse : Witness → Statement → State → (Fin k → Chal) → Resp
  /-- Deterministic verifier decision on `(statement, msgs, chals, resp)`. -/
  verify : Statement → (Fin k → Msg) → (Fin k → Chal) → Resp → Bool

namespace MultiRoundProtocol

variable {k : ℕ} {Witness Statement Msg Chal Resp : Type u}
variable (P : MultiRoundProtocol k Witness Statement Msg Chal Resp)

/-- The verifier accepts transcript `tr` for statement `y`. -/
@[expose] def Accepts (y : Statement) (tr : MultiRoundTranscript k Msg Chal Resp) : Prop :=
  P.verify y tr.msgs tr.chals tr.resp = true

instance (y : Statement) (tr : MultiRoundTranscript k Msg Chal Resp) : Decidable (P.Accepts y tr) :=
  inferInstanceAs (Decidable (P.verify y tr.msgs tr.chals tr.resp = true))

/-- Execute the first `m ≤ k` prover message rounds against fixed challenges `chals`. -/
@[expose] noncomputable def runRounds (x : Witness) (y : Statement) (chals : Fin k → Chal) :
    (m : ℕ) → (hm : m ≤ k) → PMF ((Fin m → Msg) × P.State)
  | 0, _ => (P.init x y).map fun st => (Fin.elim0, st)
  | m + 1, hm =>
    (runRounds x y chals m (Nat.le_of_succ_le hm)).bind fun (prevMsgs, st) =>
      let prevChals : Fin m → Chal :=
        fun i => chals ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩
      (P.proverMsg ⟨m, hm⟩ x y st prevChals).map fun (msg, st') => (Fin.snoc prevMsgs msg, st')

/-- Honest prover transcript distribution for fixed verifier challenges `chals`. -/
@[expose] noncomputable def transcript (x : Witness) (y : Statement) (chals : Fin k → Chal) :
    PMF (MultiRoundProof k Msg Resp) :=
  (P.runRounds x y chals k le_rfl).map fun (msgs, st) => ⟨msgs, P.finalResponse x y st chals⟩

/-- Perfect completeness for relation `R`. -/
@[expose] def Complete (R : Witness → Statement → Prop) : Prop :=
  ∀ x y, R x y → ∀ chals, ∀ prf ∈ (P.transcript x y chals).support,
    P.Accepts y ⟨prf.msgs, chals, prf.resp⟩

end MultiRoundProtocol

/-- Prover state used when embedding a `SigmaProtocol` into a `1`-round `MultiRoundProtocol`. -/
structure SigmaEmbedState (Commitment State : Type u) where
  /-- Commitment sampled in `SigmaProtocol.commit`. -/
  commitment : Commitment
  /-- Inner Sigma-protocol private state sampled alongside `commitment`. -/
  inner : State

/-- Canonical `k = 1` embedding of a `SigmaProtocol` into `MultiRoundProtocol`. -/
@[expose] noncomputable def ofSigmaProtocol {X Y T C Z : Type u}
    (P : SigmaProtocol X Y T C Z) : MultiRoundProtocol 1 X Y T C Z where
  State := SigmaEmbedState T P.State
  init x y := (P.commit x y).map fun ts => ⟨ts.1, ts.2⟩
  proverMsg _ _ _ st _ := PMF.pure (st.commitment, st)
  finalResponse x y st chals := P.respond x y st.inner (chals 0)
  verify y msgs chals resp := P.verify y (msgs 0) (chals 0) resp

/-- Verification of `ofSigmaProtocol P` reduces directly to `P.verify`. -/
@[simp, scoped grind =] theorem ofSigmaProtocol_verify {X Y T C Z : Type u}
    (P : SigmaProtocol X Y T C Z) (y : Y) (msgs : Fin 1 → T) (chals : Fin 1 → C) (resp : Z) :
    (ofSigmaProtocol P).verify y msgs chals resp = P.verify y (msgs 0) (chals 0) resp := rfl

/-- Acceptance of `ofSigmaProtocol P` is equivalent to `P.Accepts`. -/
@[simp, scoped grind =] theorem ofSigmaProtocol_accepts_iff {X Y T C Z : Type u}
    (P : SigmaProtocol X Y T C Z) (y : Y) (tr : MultiRoundTranscript 1 T C Z) :
    (ofSigmaProtocol P).Accepts y tr ↔ P.Accepts y (tr.msgs 0) (tr.chals 0) tr.resp := Iff.rfl

/-- Honest transcript law of `ofSigmaProtocol P` equals the mapped `P.transcript`. -/
theorem ofSigmaProtocol_transcript {X Y T C Z : Type u}
    (P : SigmaProtocol X Y T C Z) (x : X) (y : Y) (chals : Fin 1 → C) :
    (ofSigmaProtocol P).transcript x y chals =
      (P.transcript x y (chals 0)).map fun tz => ⟨fun _ => tz.1, tz.2⟩ := by
  simp only [MultiRoundProtocol.transcript, MultiRoundProtocol.runRounds, ofSigmaProtocol,
    SigmaProtocol.transcript, PMF.map_bind, PMF.bind_map, PMF.pure_map, PMF.map_comp,
    Function.comp_def]
  refine congrArg (fun f => (P.commit x y).map f) (funext fun ts => ?_)
  refine MultiRoundProof.ext (funext fun i => ?_) rfl
  fin_cases i
  rfl

/-- `ofSigmaProtocol` preserves completeness exactly (`↔`). -/
theorem ofSigmaProtocol_complete_iff {X Y T C Z : Type u}
    (P : SigmaProtocol X Y T C Z) (R : X → Y → Prop) :
    (ofSigmaProtocol P).Complete R ↔ P.Complete R := by
  constructor
  · intro h x y hxy c tz htz
    exact h x y hxy (fun _ => c) ⟨fun _ => tz.1, tz.2⟩
      (by rw [ofSigmaProtocol_transcript]; exact (PMF.mem_support_map_iff _ _ _).mpr ⟨tz, htz, rfl⟩)
  · intro h x y hxy chals prf hprf
    rw [ofSigmaProtocol_transcript] at hprf
    obtain ⟨tz, htz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hprf
    exact h x y hxy (chals 0) tz htz

/-! ### Multi-Round Tree Special Soundness via `TreeSpecialSound.TranscriptTree` -/

/-- Homogeneous `TreeSpecialSound.RoundSpec` for a single round of `MultiRoundProtocol`. -/
@[expose] def roundSpec (Msg Chal : Type) [Fintype Chal] [Nonempty Chal] [DecidableEq Chal] :
    TreeSpecialSound.RoundSpec := ⟨Msg, Chal⟩

/-- Convert nested `TreeSpecialSound.AllMsgs` over `k` homogeneous rounds into `Fin k → Msg`. -/
@[expose] def allMsgsToFin {Msg Chal : Type} [Fintype Chal] [Nonempty Chal] [DecidableEq Chal] :
    {k : ℕ} → TreeSpecialSound.AllMsgs (List.replicate k (roundSpec Msg Chal)) → Fin k → Msg
  | 0, _, i => Fin.elim0 i
  | _ + 1, (m, ms), i => Fin.cases m (allMsgsToFin ms) i

/-- Convert nested `TreeSpecialSound.AllChals` over `k` homogeneous rounds into `Fin k → Chal`. -/
@[expose] def allChalsToFin {Msg Chal : Type} [Fintype Chal] [Nonempty Chal] [DecidableEq Chal] :
    {k : ℕ} → TreeSpecialSound.AllChals (List.replicate k (roundSpec Msg Chal)) → Fin k → Chal
  | 0, _, i => Fin.elim0 i
  | _ + 1, (c, cs), i => Fin.cases c (allChalsToFin cs) i

/-- `(k₀, …, k_{r-1})`-tree special soundness for a `MultiRoundProtocol` with explicit extractor
consuming a `TreeSpecialSound.TranscriptTree`. -/
@[expose] def MultiRoundProtocol.TreeSpecialSoundness {k : ℕ}
    {Witness Statement Msg Chal Resp W : Type} [Fintype Chal] [Nonempty Chal] [DecidableEq Chal]
    (P : MultiRoundProtocol k Witness Statement Msg Chal Resp) (R : W → Statement → Prop)
    (ks : Fin k → ℕ)
    (extract : Statement →
      TreeSpecialSound.TranscriptTree Resp (List.replicate k (roundSpec Msg Chal)) (List.ofFn ks) →
      W) : Prop :=
  ∀ y t, t.AllAccept (fun ms cs r => P.verify y (allMsgsToFin ms) (allChalsToFin cs) r) →
    R (extract y t) y

/-- Lift a `SigmaProtocol` `2`-special-soundness extractor to a `1`-round `2`-tree extractor. -/
@[expose] def ofSigmaTreeExtract {Y T C Z W : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (extract : Y → T → C → Z → C → Z → W) (y : Y) :
    TreeSpecialSound.TranscriptTree Z (List.replicate 1 (roundSpec T C))
      (List.ofFn (fun _ : Fin 1 => 2)) → W
  | .node t chal _ children =>
    match children 0, children 1 with
    | .leaf z₀, .leaf z₁ => extract y t (chal 0) z₀ (chal 1) z₁

/-- `ofSigmaProtocol P` satisfies `(2)`-tree special soundness with `ofSigmaTreeExtract extract`
if and only if `P` satisfies `SigmaProtocol.SpecialSoundness R extract`. -/
theorem ofSigmaProtocol_treeSpecialSoundness_iff {X Y T C Z W : Type}
    [Fintype C] [Nonempty C] [DecidableEq C] (P : SigmaProtocol X Y T C Z)
    (R : W → Y → Prop) (extract : Y → T → C → Z → C → Z → W) :
    (ofSigmaProtocol P).TreeSpecialSoundness R (fun _ => 2) (ofSigmaTreeExtract extract) ↔
      P.SpecialSoundness R extract := by
  constructor
  · intro h y t c z c' z' hne hz hz'
    let chal : Fin 2 → C := fun i => if i = 0 then c else c'
    have hinj : Function.Injective chal := fun i j hij => by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hne
      · exact absurd hij.symm hne
      · rfl
    let ch : Fin 2 → TreeSpecialSound.TranscriptTree Z [] [] :=
      fun i => if i = 0 then .leaf z else .leaf z'
    have hall : (TreeSpecialSound.TranscriptTree.node (hd := roundSpec T C) (tl := [])
        (k := 2) (rest := []) t chal hinj ch).AllAccept (fun ms cs r =>
        (ofSigmaProtocol P).verify y (allMsgsToFin ms) (allChalsToFin cs) r) := fun i => by
      fin_cases i
      · exact hz
      · exact hz'
    exact h y _ hall
  · intro h y tree hall
    cases tree with
    | node t chal inj ch =>
      have h0 := hall 0
      have h1 := hall 1
      cases hc0 : ch 0 with
      | leaf z₀ =>
        cases hc1 : ch 1 with
        | leaf z₁ =>
          rw [hc0] at h0
          rw [hc1] at h1
          change R (match ch 0, ch 1 with
            | .leaf z₀, .leaf z₁ => extract y t (chal 0) z₀ (chal 1) z₁) y
          rw [hc0, hc1]
          exact h y t (chal 0) z₀ (chal 1) z₁ (inj.ne (by decide)) h0 h1

end MultiRoundProtocolDef

/-! ## Section 2: Prefix-Free Byte Framing & IETF/CFRG Duplex-Sponge Transcript Machine -/

section FramingAndSponge

/-- Self-delimiting base-128 continuation-bit varint encoding of a natural number into bytes. -/
@[expose] def encodeVarNat (n : ℕ) : List Byte :=
  if _ : n < 128 then [⟨n, by omega⟩]
  else ⟨128 + n % 128, by omega⟩ :: encodeVarNat (n / 128)
termination_by n
decreasing_by omega

/-- Single-byte encoding for values strictly below `128`. -/
@[simp, scoped grind =] theorem encodeVarNat_of_lt {n : ℕ} (h : n < 128) :
    encodeVarNat n = [⟨n, by omega⟩] := by
  rw [encodeVarNat]
  simp only [h, ↓reduceDIte]

/-- `encodeVarNat` is prefix-free on arbitrary natural numbers and trailing byte suffixes. -/
theorem encodeVarNat_prefix_free :
    ∀ {n₁ n₂ : ℕ} {rest₁ rest₂ : List Byte},
      encodeVarNat n₁ ++ rest₁ = encodeVarNat n₂ ++ rest₂ → n₁ = n₂ ∧ rest₁ = rest₂ := by
  intro n₁
  induction n₁ using Nat.strong_induction_on with
  | ind n₁ ih =>
    intro n₂ rest₁ rest₂ h
    rw [encodeVarNat.eq_def n₁, encodeVarNat.eq_def n₂] at h
    by_cases h₁ : n₁ < 128 <;> by_cases h₂ : n₂ < 128
    · simp only [h₁, h₂, ↓reduceDIte, List.singleton_append, List.cons.injEq, Fin.mk.injEq] at h
      exact h
    · simp only [h₁, h₂, ↓reduceDIte, List.cons_append, List.cons.injEq, Fin.mk.injEq] at h
      omega
    · simp only [h₁, h₂, ↓reduceDIte, List.cons_append, List.cons.injEq, Fin.mk.injEq] at h
      omega
    · simp only [h₁, h₂, ↓reduceDIte, List.cons_append, List.cons.injEq, Fin.mk.injEq] at h
      obtain ⟨hdiv, hrest⟩ := ih (n₁ / 128) (by omega) h.2
      exact ⟨by omega, hrest⟩

/-- Prefix-free length-delimited framing of a byte list: `encodeVarNat bs.length ++ bs`. -/
@[expose] def frameBytes (bs : List Byte) : List Byte := encodeVarNat bs.length ++ bs

/-- `frameBytes` is prefix-free on arbitrary byte lists. -/
theorem frameBytes_prefix_free {a b rest₁ rest₂ : List Byte}
    (h : frameBytes a ++ rest₁ = frameBytes b ++ rest₂) : a = b ∧ rest₁ = rest₂ := by
  simp only [frameBytes, List.append_assoc] at h
  obtain ⟨hlen, htail⟩ := encodeVarNat_prefix_free h
  exact List.append_inj htail hlen

/-- Prefix-free length-delimited framing of a list of byte lists. -/
@[expose] def frameBytesList (xs : List (List Byte)) : List Byte :=
  encodeVarNat xs.length ++ xs.flatMap frameBytes

private theorem flatMap_frameBytes_prefix_free :
    ∀ {xs ys : List (List Byte)} {rest₁ rest₂ : List Byte}, xs.length = ys.length →
      xs.flatMap frameBytes ++ rest₁ = ys.flatMap frameBytes ++ rest₂ → xs = ys ∧ rest₁ = rest₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, _ :: _, _, _, hlen, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, htail⟩ := frameBytes_prefix_free h
    obtain ⟨rfl, hrest⟩ := flatMap_frameBytes_prefix_free (Nat.succ.inj hlen) htail
    exact ⟨rfl, hrest⟩

/-- `frameBytesList` is prefix-free on arbitrary lists of byte strings. -/
theorem frameBytesList_prefix_free {xs ys : List (List Byte)} {rest₁ rest₂ : List Byte}
    (h : frameBytesList xs ++ rest₁ = frameBytesList ys ++ rest₂) : xs = ys ∧ rest₁ = rest₂ := by
  simp only [frameBytesList, List.append_assoc] at h
  obtain ⟨hlen, htail⟩ := encodeVarNat_prefix_free h
  exact flatMap_frameBytes_prefix_free hlen htail

/-- Domain-separation operation tags for an IETF/CFRG duplex-sponge transcript state machine. -/
inductive SpongeOpTag where
  /-- Domain tag for initialization (`IV`, protocol ID, and public statement). -/
  | init
  /-- Domain tag for absorbing a labeled prover message into the sponge rate. -/
  | absorb
  /-- Domain tag for squeezing a labeled challenge of specified length. -/
  | squeeze
  /-- Domain tag for ratcheting (absorbing the ratchet tag and then zeroing the rate). -/
  | ratchet
  deriving DecidableEq, Repr

/-- Canonical single-byte tag for each `SpongeOpTag`. -/
@[expose] def SpongeOpTag.toByte : SpongeOpTag → Byte
  | .init => ⟨0, by decide⟩
  | .absorb => ⟨1, by decide⟩
  | .squeeze => ⟨2, by decide⟩
  | .ratchet => ⟨3, by decide⟩

/-- Duplex-sponge transcript operations recorded after initialization. -/
inductive TranscriptOp where
  /-- Absorb labeled payload bytes into the transcript sponge. -/
  | absorb (label : List Byte) (payload : List Byte)
  /-- Squeeze `outLen` challenge blocks under `label`. -/
  | squeeze (label : List Byte) (outLen : ℕ)
  /-- Ratchet the sponge state (absorbing the ratchet tag and then zeroing the rate). -/
  | ratchet
  deriving DecidableEq, Repr

/-- Prefix-free, domain-separated byte encoding of a single transcript operation. -/
@[expose] def encodeOp : TranscriptOp → List Byte
  | .absorb label payload => SpongeOpTag.absorb.toByte :: (frameBytes label ++ frameBytes payload)
  | .squeeze label outLen => SpongeOpTag.squeeze.toByte :: (frameBytes label ++ encodeVarNat outLen)
  | .ratchet => [SpongeOpTag.ratchet.toByte]

/-- `encodeOp` is prefix-free across `absorb`, `squeeze`, and `ratchet`. -/
theorem encodeOp_prefix_free {op₁ op₂ : TranscriptOp} {rest₁ rest₂ : List Byte}
    (h : encodeOp op₁ ++ rest₁ = encodeOp op₂ ++ rest₂) : op₁ = op₂ ∧ rest₁ = rest₂ := by
  cases op₁ <;> cases op₂ <;> simp only [encodeOp, List.cons_append, List.nil_append,
    List.cons.injEq, List.append_assoc] at h <;> try exact absurd h.1 (by decide)
  · obtain ⟨rfl, htail⟩ := frameBytes_prefix_free h.2
    obtain ⟨rfl, hrest⟩ := frameBytes_prefix_free htail
    exact ⟨rfl, hrest⟩
  · obtain ⟨rfl, htail⟩ := frameBytes_prefix_free h.2
    obtain ⟨rfl, hrest⟩ := encodeVarNat_prefix_free htail
    exact ⟨rfl, hrest⟩
  · exact ⟨rfl, h.2⟩

/-- Domain-separated initialization header framing `(iv, protocolId, statement)`. -/
@[expose] def encodeInitHeader (iv protocolId statement : List Byte) : List Byte :=
  SpongeOpTag.init.toByte :: (frameBytes iv ++ frameBytes protocolId ++ frameBytes statement)

/-- Initialization header framing is prefix-free. -/
theorem encodeInitHeader_prefix_free {iv₁ pid₁ stmt₁ iv₂ pid₂ stmt₂ rest₁ rest₂ : List Byte}
    (h : encodeInitHeader iv₁ pid₁ stmt₁ ++ rest₁ = encodeInitHeader iv₂ pid₂ stmt₂ ++ rest₂) :
    iv₁ = iv₂ ∧ pid₁ = pid₂ ∧ stmt₁ = stmt₂ ∧ rest₁ = rest₂ := by
  simp only [encodeInitHeader, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := frameBytes_prefix_free h
  obtain ⟨rfl, h2⟩ := frameBytes_prefix_free h1
  obtain ⟨rfl, h3⟩ := frameBytes_prefix_free h2
  exact ⟨rfl, rfl, rfl, h3⟩

/-- Structured Fiat–Shamir transcript frame binding `(iv, protocolId, statement, roundMessages)`. -/
@[ext]
structure TranscriptFrame where
  /-- Initialization vector / sponge context tag. -/
  iv : List Byte
  /-- Protocol domain-separation identifier. -/
  protocolId : List Byte
  /-- Serialized public statement. -/
  statement : List Byte
  /-- Serialized prover messages across rounds. -/
  roundMessages : List (List Byte)
  deriving DecidableEq, Repr

/-- Prefix-free length-delimited byte framing of a `TranscriptFrame`. -/
@[expose] def encodeTranscriptFrame (tf : TranscriptFrame) : List Byte :=
  encodeInitHeader tf.iv tf.protocolId tf.statement ++ frameBytesList tf.roundMessages

/-- `encodeTranscriptFrame` is prefix-free. -/
theorem encodeTranscriptFrame_prefix_free {tf₁ tf₂ : TranscriptFrame} {rest₁ rest₂ : List Byte}
    (h : encodeTranscriptFrame tf₁ ++ rest₁ = encodeTranscriptFrame tf₂ ++ rest₂) :
    tf₁ = tf₂ ∧ rest₁ = rest₂ := by
  simp only [encodeTranscriptFrame, List.append_assoc] at h
  obtain ⟨hiv, hpid, hstmt, htail⟩ := encodeInitHeader_prefix_free h
  obtain ⟨hmsgs, hrest⟩ := frameBytesList_prefix_free htail
  exact ⟨TranscriptFrame.ext hiv hpid hstmt hmsgs, hrest⟩

/-- **Transcript framing injectivity**: distinct `TranscriptFrame`s never collide. -/
theorem encodeTranscriptFrame_injective : Function.Injective encodeTranscriptFrame := fun _ _ h =>
  (encodeTranscriptFrame_prefix_free (rest₁ := []) (rest₂ := [])
    (by simpa only [List.append_nil] using h)).1

/-- Full byte stream of an initialize, multi-absorb, and squeeze duplex-sponge session. -/
@[expose] def encodeDuplexSession (iv protocolId statement : List Byte)
    (msgs : List (List Byte × List Byte)) (label : List Byte) (n : ℕ) : List Byte :=
  encodeInitHeader iv protocolId statement ++
    (msgs.flatMap fun mp => encodeOp (.absorb mp.1 mp.2)) ++ encodeOp (.squeeze label n)

private theorem flatMap_absorb_squeeze_inj :
    ∀ {msgs₁ msgs₂ : List (List Byte × List Byte)} {lbl₁ lbl₂ : List Byte} {n₁ n₂ : ℕ},
      (msgs₁.flatMap fun mp => encodeOp (.absorb mp.1 mp.2)) ++ encodeOp (.squeeze lbl₁ n₁) =
        (msgs₂.flatMap fun mp => encodeOp (.absorb mp.1 mp.2)) ++ encodeOp (.squeeze lbl₂ n₂) →
      msgs₁ = msgs₂ ∧ lbl₁ = lbl₂ ∧ n₁ = n₂
  | [], [], _, _, _, _, h => by
    have hop := (encodeOp_prefix_free (rest₁ := []) (rest₂ := [])
      (by simpa only [List.flatMap_nil, List.nil_append, List.append_nil] using h)).1
    cases hop
    exact ⟨rfl, rfl, rfl⟩
  | [], _ :: _, _, _, _, _, h => by
    simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, encodeOp, List.cons_append,
      List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | _ :: _, [], _, _, _, _, h => by
    simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, encodeOp, List.cons_append,
      List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | (l₁, p₁) :: r₁, (l₂, p₂) :: r₂, _, _, _, _, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨hop, htail⟩ := encodeOp_prefix_free h
    cases hop
    obtain ⟨rfl, rfl, rfl⟩ := flatMap_absorb_squeeze_inj htail
    exact ⟨rfl, rfl, rfl⟩

/-- **Duplex-sponge session framing injectivity**: distinct `(iv, protocolId, statement, msgs,
label, n)` sessions serialize to distinct byte streams. -/
theorem encodeDuplexSession_injective {iv₁ pid₁ stmt₁ iv₂ pid₂ stmt₂ lbl₁ lbl₂ : List Byte}
    {msgs₁ msgs₂ : List (List Byte × List Byte)} {n₁ n₂ : ℕ}
    (h : encodeDuplexSession iv₁ pid₁ stmt₁ msgs₁ lbl₁ n₁ =
      encodeDuplexSession iv₂ pid₂ stmt₂ msgs₂ lbl₂ n₂) :
    iv₁ = iv₂ ∧ pid₁ = pid₂ ∧ stmt₁ = stmt₂ ∧ msgs₁ = msgs₂ ∧ lbl₁ = lbl₂ ∧ n₁ = n₂ := by
  simp only [encodeDuplexSession, List.append_assoc] at h
  obtain ⟨rfl, rfl, rfl, htail⟩ := encodeInitHeader_prefix_free h
  obtain ⟨rfl, rfl, rfl⟩ := flatMap_absorb_squeeze_inj htail
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Duplex-Sponge Transcript State Machine over `Cslib.Crypto.Sponge` -/

/-- State of an IETF/CFRG duplex-sponge Fiat–Shamir transcript machine `(rate, capacity)`. -/
@[ext]
structure DuplexSponge (R C : Type*) where
  /-- Outer rate register. -/
  rate : R
  /-- Inner capacity register. -/
  capacity : C

/-- Result of a duplex-sponge squeeze step: squeezed `outputs` and updated `state`. -/
@[ext]
structure SqueezeResult (O R C : Type*) where
  /-- Squeezed output blocks in order. -/
  outputs : List O
  /-- Updated duplex-sponge state. -/
  state : DuplexSponge R C

namespace DuplexSponge

/-- View a `DuplexSponge R C` as a raw `R × C` state pair for `Cslib.Crypto.Sponge`. -/
@[expose] def toPair {R C : Type*} (st : DuplexSponge R C) : R × C := (st.rate, st.capacity)

/-- Construct a `DuplexSponge R C` from a raw `R × C` sponge state pair. -/
@[expose] def ofPair {R C : Type*} (p : R × C) : DuplexSponge R C := ⟨p.1, p.2⟩

variable {R C O : Type*} [AddGroup R] (P : R × C → R × C)
variable (toRateBlocks : List Byte → List R)

/-- Initialize the duplex-sponge state by absorbing `(iv, protocolId, statement)`. -/
@[expose] def init [Zero C] (iv protocolId statement : List Byte) : DuplexSponge R C :=
  ofPair (Sponge.absorb P (toRateBlocks (encodeInitHeader iv protocolId statement)))

/-- Absorb a labeled payload via `Sponge.absorbStep` after domain-separated framing. -/
@[expose] def absorb (st : DuplexSponge R C) (label payload : List Byte) : DuplexSponge R C :=
  ofPair ((toRateBlocks (encodeOp (.absorb label payload))).foldl (Sponge.absorbStep P) st.toPair)

/-- Absorb a sequence of `(label, payload)` pairs sequentially into the duplex sponge. -/
@[expose] def absorbList (st : DuplexSponge R C) (msgs : List (List Byte × List Byte)) :
    DuplexSponge R C :=
  msgs.foldl (fun acc mp => absorb P toRateBlocks acc mp.1 mp.2) st

/-- Squeeze `n` challenge outputs under `label`, advancing `P^[n]`. -/
@[expose] def squeeze (out : R × C → O) (st : DuplexSponge R C) (label : List Byte) (n : ℕ) :
    SqueezeResult O R C :=
  let pre := (toRateBlocks (encodeOp (.squeeze label n))).foldl (Sponge.absorbStep P) st.toPair
  ⟨Sponge.squeeze P out n pre, ofPair (P^[n] pre)⟩

/-- Ratchet the sponge state: first absorb the domain-separated `encodeOp .ratchet` tag into
`st.toPair` and then zero the resulting rate register. Absorbing before zeroing preserves domain
separation from `absorb` and `squeeze`, while erasing the post-permutation rate register provides
`r`-bit forward secrecy (which requires rate width `r ≥ λ` for `λ`-bit forward secrecy;
alternatively, binding the full I/O pattern into `iv` as in SAFE separates operations out of
band). -/
@[expose] def ratchet (st : DuplexSponge R C) : DuplexSponge R C :=
  let s := (toRateBlocks (encodeOp .ratchet)).foldl (Sponge.absorbStep P) st.toPair
  ⟨0, s.2⟩

/-- Execute a single `TranscriptOp` (`absorb`, `squeeze`, or `ratchet`) on a `DuplexSponge`. -/
@[expose] def applyOp (st : DuplexSponge R C) : TranscriptOp → DuplexSponge R C
  | .absorb label payload => absorb P toRateBlocks st label payload
  | .squeeze label n => (squeeze P toRateBlocks (fun _ => Unit.unit) st label n).state
  | .ratchet => ratchet P toRateBlocks st

/-- Execute a sequence of `TranscriptOp`s sequentially on a `DuplexSponge` state. -/
@[expose] def applyOps (st : DuplexSponge R C) (ops : List TranscriptOp) : DuplexSponge R C :=
  ops.foldl (applyOp P toRateBlocks) st

/-- `x` is a permutation input evaluated while folding rate blocks `ms` from state `y₀`. -/
@[expose] def IsBlockInput (y₀ : R × C) (ms : List R) (x : R × C) : Prop :=
  ∃ a m b, ms = a ++ m :: b ∧
    let y := a.foldl (Sponge.absorbStep P) y₀
    x = (y.1 + m, y.2)

/-- `x` is one of the permutation inputs evaluated while executing `ops` from state `st`. -/
@[expose] def IsOpsInput : DuplexSponge R C → List TranscriptOp → R × C → Prop
  | _, [], _ => False
  | st, .absorb label payload :: rest, x =>
    IsBlockInput P st.toPair (toRateBlocks (encodeOp (.absorb label payload))) x ∨
      IsOpsInput (absorb P toRateBlocks st label payload) rest x
  | st, .squeeze label n :: rest, x =>
    let ms := toRateBlocks (encodeOp (.squeeze label n))
    IsBlockInput P st.toPair ms x ∨
      (∃ j < n, x = P^[j] (ms.foldl (Sponge.absorbStep P) st.toPair)) ∨
      IsOpsInput (applyOp P toRateBlocks st (.squeeze label n)) rest x
  | st, .ratchet :: rest, x =>
    IsBlockInput P st.toPair (toRateBlocks (encodeOp .ratchet)) x ∨
      IsOpsInput (ratchet P toRateBlocks st) rest x

/-- `x` is one of the permutation inputs evaluated during a duplex-sponge session initialized with
`(iv, protocolId, statement)` followed by `ops`. -/
@[expose] def IsSessionInput [Zero C] (iv protocolId statement : List Byte)
    (ops : List TranscriptOp) (x : R × C) : Prop :=
  Sponge.IsInput P (toRateBlocks (encodeInitHeader iv protocolId statement)) x ∨
    IsOpsInput P toRateBlocks (init P toRateBlocks iv protocolId statement) ops x

/-- `init` matches `Cslib.Crypto.Sponge.absorb` on the encoded initialization header blocks. -/
@[simp, scoped grind =] theorem init_toPair [Zero C] (iv protocolId statement : List Byte) :
    (init P toRateBlocks iv protocolId statement).toPair =
      Sponge.absorb P (toRateBlocks (encodeInitHeader iv protocolId statement)) := rfl

/-- `absorb` folds `Sponge.absorbStep P` over the domain-separated message blocks. -/
@[simp, scoped grind =] theorem absorb_toPair (st : DuplexSponge R C) (label payload : List Byte) :
    (absorb P toRateBlocks st label payload).toPair =
      (toRateBlocks (encodeOp (.absorb label payload))).foldl (Sponge.absorbStep P) st.toPair := rfl

/-- Absorbing an empty list leaves the sponge state unchanged. -/
@[simp, scoped grind =] theorem absorbList_nil (st : DuplexSponge R C) :
    absorbList P toRateBlocks st [] = st := rfl

/-- Absorbing a cons list absorbs the head pair and then the tail. -/
@[simp, scoped grind =] theorem absorbList_cons (st : DuplexSponge R C)
    (mp : List Byte × List Byte) (rest : List (List Byte × List Byte)) :
    absorbList P toRateBlocks st (mp :: rest) =
      absorbList P toRateBlocks (absorb P toRateBlocks st mp.1 mp.2) rest := rfl

/-- `ratchet` absorbs the domain-separated ratchet tag into `st.toPair` and zeroes the resulting
rate register. -/
@[simp, scoped grind =] theorem ratchet_toPair (st : DuplexSponge R C) :
    (ratchet P toRateBlocks st).toPair =
      (0, ((toRateBlocks (encodeOp .ratchet)).foldl (Sponge.absorbStep P) st.toPair).2) := rfl

/-- `ratchet` zeroes the post-permutation rate register for forward secrecy. -/
theorem ratchet_rate_eq_zero (st : DuplexSponge R C) :
    (ratchet P toRateBlocks st).rate = 0 := rfl

/-- Absorbing a sequence of labeled messages folds `Sponge.absorbStep P` over the flattened block
stream. -/
theorem absorbList_toPair (st : DuplexSponge R C) (msgs : List (List Byte × List Byte)) :
    (absorbList P toRateBlocks st msgs).toPair =
      (msgs.flatMap fun mp => toRateBlocks (encodeOp (.absorb mp.1 mp.2))).foldl
        (Sponge.absorbStep P) st.toPair := by
  induction msgs generalizing st with
  | nil => rfl
  | cons mp rest ih =>
    simp only [absorbList_cons, List.flatMap_cons, List.foldl_append, ih, absorb_toPair]

/-- `squeeze` outputs exactly `n` blocks. -/
@[simp, scoped grind =] theorem length_squeeze_outputs (out : R × C → O)
    (st : DuplexSponge R C) (label : List Byte) (n : ℕ) :
    (squeeze P toRateBlocks out st label n).outputs.length = n :=
  Sponge.length_squeeze P out n _

/-- Running `init`, `absorbList`, and `squeeze` with a concatenation-preserving block encoder
produces the exact `Sponge.hashBlocks` output of `encodeDuplexSession`. -/
theorem squeeze_outputs_eq_hashBlocks [Zero C]
    (hmap : ∀ a b, toRateBlocks (a ++ b) = toRateBlocks a ++ toRateBlocks b)
    (out : R × C → O) (iv protocolId statement : List Byte)
    (msgs : List (List Byte × List Byte)) (label : List Byte) (n : ℕ) :
    (squeeze P toRateBlocks out
        (absorbList P toRateBlocks (init P toRateBlocks iv protocolId statement) msgs)
        label n).outputs =
      Sponge.hashBlocks P out n
        (toRateBlocks (encodeDuplexSession iv protocolId statement msgs label n)) := by
  have hflat : toRateBlocks (msgs.flatMap fun mp => encodeOp (.absorb mp.1 mp.2)) =
      msgs.flatMap fun mp => toRateBlocks (encodeOp (.absorb mp.1 mp.2)) := by
    induction msgs with
    | nil =>
      have hlen := congrArg List.length (hmap [] [])
      simp only [List.append_nil, List.length_append] at hlen
      simp only [List.flatMap_nil]
      exact List.eq_nil_of_length_eq_zero (by omega)
    | cons mp rest ih => simp only [List.flatMap_cons, hmap, ih]
  simp only [squeeze, absorbList_toPair, init_toPair, Sponge.hashBlocks, encodeDuplexSession, hmap,
    hflat, Sponge.absorb_append]

/-- **Duplex-sponge collision reduction**: under any concatenation-preserving injective rate-block
encoder, equal `DuplexSponge.squeeze` outputs on two distinct sessions `(iv, protocolId, statement,
msgs, label)` trigger sponge bad event E1 (`ImageCollision P out`), E2 (`ZeroCapacity P`), or
E3 (`ImageCollision P Prod.snd`) among the evaluated permutation inputs. -/
theorem badEvent_of_squeeze_eq [Zero C]
    (hmap : ∀ a b, toRateBlocks (a ++ b) = toRateBlocks a ++ toRateBlocks b)
    (hinj : Function.Injective toRateBlocks)
    (out : R × C → O) (k : ℕ)
    {iv₁ pid₁ stmt₁ iv₂ pid₂ stmt₂ lbl₁ lbl₂ : List Byte}
    {msgs₁ msgs₂ : List (List Byte × List Byte)}
    (hne : (iv₁, pid₁, stmt₁, msgs₁, lbl₁) ≠ (iv₂, pid₂, stmt₂, msgs₂, lbl₂))
    (h : (squeeze P toRateBlocks out
          (absorbList P toRateBlocks (init P toRateBlocks iv₁ pid₁ stmt₁) msgs₁)
          lbl₁ (k + 1)).outputs =
        (squeeze P toRateBlocks out
          (absorbList P toRateBlocks (init P toRateBlocks iv₂ pid₂ stmt₂) msgs₂)
          lbl₂ (k + 1)).outputs) :
    let b₁ := toRateBlocks (encodeDuplexSession iv₁ pid₁ stmt₁ msgs₁ lbl₁ (k + 1))
    let b₂ := toRateBlocks (encodeDuplexSession iv₂ pid₂ stmt₂ msgs₂ lbl₂ (k + 1))
    Sponge.ImageCollision P out (fun x => Sponge.IsInput P b₁ x ∨ Sponge.IsInput P b₂ x) ∨
      Sponge.ZeroCapacity P (fun x => Sponge.IsInput P b₁ x ∨ Sponge.IsInput P b₂ x) ∨
      Sponge.ImageCollision P Prod.snd
        (fun x => Sponge.IsInput P b₁ x ∨ Sponge.IsInput P b₂ x) := by
  have hnil : toRateBlocks [] = [] := by
    have hlen := congrArg List.length (hmap [] [])
    simp only [List.append_nil, List.length_append] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hne_sess : encodeDuplexSession iv₁ pid₁ stmt₁ msgs₁ lbl₁ (k + 1) ≠
      encodeDuplexSession iv₂ pid₂ stmt₂ msgs₂ lbl₂ (k + 1) := fun heq => by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := encodeDuplexSession_injective heq
    exact hne rfl
  have hne_nil (iv pid stmt : List Byte) (msgs : List (List Byte × List Byte)) (lbl : List Byte) :
      toRateBlocks (encodeDuplexSession iv pid stmt msgs lbl (k + 1)) ≠ [] := fun h0 => by
    have := hinj (h0.trans hnil.symm)
    simp only [encodeDuplexSession, encodeInitHeader, List.cons_append] at this
    exact List.cons_ne_nil _ _ this
  rw [squeeze_outputs_eq_hashBlocks P toRateBlocks hmap,
    squeeze_outputs_eq_hashBlocks P toRateBlocks hmap] at h
  refine Sponge.badEvent_of_out_eq P out (hne_nil _ _ _ _ _) (hne_nil _ _ _ _ _)
    (hinj.ne hne_sess) ?_
  simpa only [Sponge.hashBlocks_succ, List.head?_cons, Option.some.injEq] using
    congrArg List.head? h

private def duplexStep (y : R × C) (s : R × Bool) : R × C :=
  let z := P (y.1 + s.1, y.2)
  if s.2 then (0, z.2) else z

private def runSteps (y₀ : R × C) (steps : List (R × Bool)) : R × C :=
  steps.foldl (duplexStep P) y₀

private def IsStepInput (y₀ : R × C) (steps : List (R × Bool)) (x : R × C) : Prop :=
  ∃ a s b, steps = a ++ s :: b ∧ x = ((runSteps P y₀ a).1 + s.1, (runSteps P y₀ a).2)

private theorem runSteps_append (y₀ : R × C) (a b : List (R × Bool)) :
    runSteps P y₀ (a ++ b) = runSteps P (runSteps P y₀ a) b :=
  List.foldl_append

private theorem runSteps_concat_snd (y₀ : R × C) (a : List (R × Bool)) (s : R × Bool) :
    (runSteps P y₀ (a ++ [s])).2 = (P ((runSteps P y₀ a).1 + s.1, (runSteps P y₀ a).2)).2 := by
  simp only [runSteps, List.foldl_append, List.foldl_cons, List.foldl_nil, duplexStep]
  cases s.2 <;> rfl

private theorem runSteps_map_false_comp {α : Type*} (f : α → R) (y₀ : R × C) (xs : List α) :
    runSteps P y₀ (xs.map fun a => (f a, false)) = (xs.map f).foldl (Sponge.absorbStep P) y₀ := by
  induction xs generalizing y₀ with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, runSteps, List.foldl_cons, duplexStep, Bool.false_eq_true,
      ↓reduceIte, Sponge.absorbStep]
    exact ih _

private theorem runSteps_replicate_zero (y₀ : R × C) (n : ℕ) :
    runSteps P y₀ (List.replicate n (0, false)) = P^[n] y₀ := by
  induction n generalizing y₀ with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, runSteps, List.foldl_cons, duplexStep, add_zero,
      Bool.false_eq_true, ↓reduceIte, Function.iterate_succ_apply]
    exact ih (P y₀)

private theorem isStepInput_append_left {y₀ : R × C} {a : List (R × Bool)} {x : R × C}
    (h : IsStepInput P y₀ a x) (b : List (R × Bool)) : IsStepInput P y₀ (a ++ b) x := by
  obtain ⟨a₀, s, b₀, rfl, rfl⟩ := h
  exact ⟨a₀, s, b₀ ++ b, by simp only [List.append_assoc, List.cons_append], rfl⟩

private theorem isStepInput_append_iff {y₀ : R × C} {a b : List (R × Bool)} {x : R × C} :
    IsStepInput P y₀ (a ++ b) x ↔ IsStepInput P y₀ a x ∨ IsStepInput P (runSteps P y₀ a) b x := by
  constructor
  · rintro ⟨u, s, v, heq, rfl⟩
    rcases List.append_eq_append_iff.mp heq with ⟨w, rfl, h⟩ | ⟨w, rfl, h⟩
    · exact Or.inr ⟨w, s, v, h, by rw [runSteps_append]⟩
    · cases w with
      | nil =>
        simp only [List.nil_append] at h
        exact Or.inr ⟨[], s, v, h.symm, by rw [List.append_nil]; rfl⟩
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inl ⟨u, s, tl, rfl, rfl⟩
  · rintro (h | ⟨u, s, v, rfl, rfl⟩)
    · exact isStepInput_append_left P h b
    · exact ⟨a ++ u, s, v, by simp only [List.append_assoc], by rw [runSteps_append]⟩

private theorem isStepInput_map_false_comp {α : Type*} (f : α → R) {y₀ : R × C} {xs : List α}
    {x : R × C} (h : IsStepInput P y₀ (xs.map fun a => (f a, false)) x) :
    IsBlockInput P y₀ (xs.map f) x := by
  obtain ⟨a, s, b, heq, rfl⟩ := h
  obtain ⟨xs₁, xs₂, rfl, ha, hsb⟩ := List.map_eq_append_iff.mp heq
  cases xs₂ with
  | nil => simp only [List.map_nil] at hsb; exact absurd hsb (List.cons_ne_nil _ _).symm
  | cons hd tl =>
    simp only [List.map_cons, List.cons.injEq] at hsb
    obtain ⟨rfl, rfl⟩ := hsb
    exact ⟨xs₁.map f, f hd, tl.map f, by simp only [List.map_append, List.map_cons],
      by rw [← ha, runSteps_map_false_comp]⟩

private theorem isStepInput_replicate_zero {y₀ : R × C} {n : ℕ} {x : R × C}
    (h : IsStepInput P y₀ (List.replicate n (0, false)) x) : ∃ j < n, x = P^[j] y₀ := by
  obtain ⟨a, s, b, heq, rfl⟩ := h
  have hlen : a.length < n := by
    have := congrArg List.length heq
    simp only [List.length_replicate, List.length_append, List.length_cons] at this
    omega
  have ha : a = List.replicate a.length (0, false) := by
    have htake := congrArg (List.take a.length) heq
    rw [List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hlen), List.take_left] at htake
    exact htake.symm
  have hs : s = (0, false) := by
    have hmem : s ∈ List.replicate n (0, false) := by
      rw [heq]; exact List.mem_append_right _ List.mem_cons_self
    exact List.eq_of_mem_replicate hmem
  refine ⟨a.length, hlen, ?_⟩
  rw [hs, add_zero]
  conv_lhs => rw [ha, runSteps_replicate_zero]

private theorem runSteps_capacityCollision_or_initCapacity (y₀ : R × C) :
    ∀ steps₁ steps₂ : List (R × Bool),
      (∀ a b, a <+: steps₁ → b <+: steps₂ → a.map Prod.fst = b.map Prod.fst → a = b) →
      steps₁.map Prod.fst ≠ steps₂.map Prod.fst →
      (runSteps P y₀ steps₁).2 = (runSteps P y₀ steps₂).2 →
      Sponge.ImageCollision P Prod.snd
          (fun x => IsStepInput P y₀ steps₁ x ∨ IsStepInput P y₀ steps₂ x) ∨
        ∃ x, (IsStepInput P y₀ steps₁ x ∨ IsStepInput P y₀ steps₂ x) ∧ (P x).2 = y₀.2 := by
  intro steps₁
  induction steps₁ using List.reverseRecOn with
  | nil =>
    intro steps₂ _ hne hcap
    obtain rfl | ⟨a', s', rfl⟩ := List.eq_nil_or_concat steps₂
    · exact absurd rfl hne
    rw [List.concat_eq_append] at *
    exact Or.inr ⟨_, Or.inr ⟨a', s', [], rfl, rfl⟩, by rw [← runSteps_concat_snd, ← hcap]; rfl⟩
  | append_singleton a s ih =>
    intro steps₂ hpref hne hcap
    obtain rfl | ⟨a', s', rfl⟩ := List.eq_nil_or_concat steps₂
    · exact Or.inr ⟨_, Or.inl ⟨a, s, [], rfl, rfl⟩, by rw [← runSteps_concat_snd, hcap]; rfl⟩
    rw [List.concat_eq_append] at *
    by_cases hx :
        ((runSteps P y₀ a).1 + s.1, (runSteps P y₀ a).2) =
          ((runSteps P y₀ a').1 + s'.1, (runSteps P y₀ a').2)
    · have ha : a.map Prod.fst ≠ a'.map Prod.fst := fun hma => by
        have haeq : a = a' := hpref a a' ⟨[s], rfl⟩ ⟨[s'], rfl⟩ hma
        subst haeq
        have hs : s.1 = s'.1 := add_left_cancel (Prod.ext_iff.1 hx).1
        exact hne (by simp only [List.map_append, List.map_singleton, hs])
      have hpref' : ∀ u v, u <+: a → v <+: a' → u.map Prod.fst = v.map Prod.fst → u = v :=
        fun u v hu hv => hpref u v (hu.trans ⟨[s], rfl⟩) (hv.trans ⟨[s'], rfl⟩)
      exact (ih a' hpref' ha (Prod.ext_iff.1 hx).2).imp
        (·.mono fun _ h => h.imp (isStepInput_append_left P · _) (isStepInput_append_left P · _))
        (fun ⟨x, hmem, h0⟩ =>
          ⟨x, hmem.imp (isStepInput_append_left P · _) (isStepInput_append_left P · _), h0⟩)
    · exact Or.inl ⟨_, _, Or.inl ⟨a, s, [], rfl, rfl⟩, Or.inr ⟨a', s', [], rfl, rfl⟩, hx, by
        rw [← runSteps_concat_snd, ← runSteps_concat_snd, hcap]⟩

private def opSteps (byteToBlock : Byte → R) : TranscriptOp → List (R × Bool)
  | .absorb label payload =>
    (encodeOp (.absorb label payload)).map fun b => (byteToBlock b, false)
  | .squeeze label n =>
    (encodeOp (.squeeze label n)).map (fun b => (byteToBlock b, false)) ++
      List.replicate n (0, false)
  | .ratchet => [(byteToBlock SpongeOpTag.ratchet.toByte, true)]

private def sessionSteps (byteToBlock : Byte → R) (iv pid stmt : List Byte)
    (ops : List TranscriptOp) : List (R × Bool) :=
  (encodeInitHeader iv pid stmt).map (fun b => (byteToBlock b, false)) ++
    ops.flatMap (opSteps byteToBlock)

private theorem opSteps_map_fst (byteToBlock : Byte → R) (op : TranscriptOp) :
    (opSteps byteToBlock op).map Prod.fst =
      (encodeOp op).map byteToBlock ++
        match op with | .squeeze _ n => List.replicate n 0 | _ => [] := by
  cases op <;>
    simp only [opSteps, encodeOp, List.map_append, List.map_map, List.map_cons, List.map_nil,
      List.map_replicate, List.append_nil, Function.comp_def]

private theorem applyOp_toPair_eq_runSteps (byteToBlock : Byte → R) (st : DuplexSponge R C)
    (op : TranscriptOp) :
    (applyOp P (List.map byteToBlock) st op).toPair =
      runSteps P st.toPair (opSteps byteToBlock op) := by
  cases op with
  | absorb label payload =>
    simp only [applyOp, absorb_toPair, opSteps, runSteps_map_false_comp]
  | squeeze label n =>
    simp only [applyOp, squeeze, ofPair, toPair, opSteps, runSteps_append,
      runSteps_map_false_comp, runSteps_replicate_zero]
  | ratchet =>
    simp only [applyOp, ratchet_toPair, opSteps, encodeOp, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil, Sponge.absorbStep, runSteps, duplexStep, ↓reduceIte]

private theorem applyOps_toPair_eq_runSteps (byteToBlock : Byte → R) (st : DuplexSponge R C)
    (ops : List TranscriptOp) :
    (applyOps P (List.map byteToBlock) st ops).toPair =
      runSteps P st.toPair (ops.flatMap (opSteps byteToBlock)) := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    simp only [applyOps, List.foldl_cons, List.flatMap_cons, runSteps_append,
      ← applyOp_toPair_eq_runSteps]
    exact ih (applyOp P (List.map byteToBlock) st op)

private theorem sessionSteps_runSteps [Zero C] (byteToBlock : Byte → R)
    (iv pid stmt : List Byte) (ops : List TranscriptOp) :
    (applyOps P (List.map byteToBlock) (init P (List.map byteToBlock) iv pid stmt) ops).toPair =
      runSteps P 0 (sessionSteps byteToBlock iv pid stmt ops) := by
  rw [applyOps_toPair_eq_runSteps, init_toPair, sessionSteps, runSteps_append,
    runSteps_map_false_comp]
  rfl

private theorem isOpsInput_of_isStepInput (byteToBlock : Byte → R) :
    ∀ (st : DuplexSponge R C) (ops : List TranscriptOp) {x : R × C},
      IsStepInput P st.toPair (ops.flatMap (opSteps byteToBlock)) x →
        IsOpsInput P (List.map byteToBlock) st ops x
  | _, [], _, ⟨_, _, _, heq, _⟩ => by
    simp only [List.flatMap_nil] at heq
    exact absurd heq (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)).symm
  | st, op :: rest, x, h => by
    simp only [List.flatMap_cons, isStepInput_append_iff, ← applyOp_toPair_eq_runSteps] at h
    cases op with
    | absorb label payload =>
      rcases h with h1 | h2
      · exact Or.inl (isStepInput_map_false_comp P byteToBlock h1)
      · exact Or.inr (isOpsInput_of_isStepInput byteToBlock _ rest h2)
    | squeeze label n =>
      rcases h with h1 | h2
      · simp only [opSteps, isStepInput_append_iff] at h1
        rcases h1 with h1a | h1b
        · exact Or.inl (isStepInput_map_false_comp P byteToBlock h1a)
        · rw [runSteps_map_false_comp] at h1b
          exact Or.inr (Or.inl (isStepInput_replicate_zero P h1b))
      · exact Or.inr (Or.inr (isOpsInput_of_isStepInput byteToBlock _ rest h2))
    | ratchet =>
      rcases h with h1 | h2
      · refine Or.inl ?_
        obtain ⟨a, s, b, heq, rfl⟩ := h1
        cases a with
        | nil =>
          simp only [opSteps, List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨[], byteToBlock SpongeOpTag.ratchet.toByte, [], rfl, rfl⟩
        | cons _ _ =>
          simp only [opSteps, List.cons_append, List.cons.injEq] at heq
          exact absurd heq.2 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)).symm
      · exact Or.inr (isOpsInput_of_isStepInput byteToBlock _ rest h2)

private theorem isSessionInput_of_isStepInput [Zero C] (byteToBlock : Byte → R)
    (iv pid stmt : List Byte) (ops : List TranscriptOp) {x : R × C}
    (h : IsStepInput P 0 (sessionSteps byteToBlock iv pid stmt ops) x) :
    IsSessionInput P (List.map byteToBlock) iv pid stmt ops x := by
  simp only [sessionSteps, isStepInput_append_iff] at h
  rcases h with h1 | h2
  · exact Or.inl (isStepInput_map_false_comp P byteToBlock h1)
  · rw [runSteps_map_false_comp] at h2
    exact Or.inr (isOpsInput_of_isStepInput P byteToBlock _ ops h2)

omit [AddGroup R] in
private theorem map_prefix_free {α : Type*} {f : α → List Byte} {byteToBlock : Byte → R}
    (hf : ∀ {x y r₁ r₂}, f x ++ r₁ = f y ++ r₂ → x = y ∧ r₁ = r₂)
    (hbyte : Function.Injective byteToBlock) {x y : α} {t₁ t₂ : List R}
    (h : (f x).map byteToBlock ++ t₁ = (f y).map byteToBlock ++ t₂) : x = y ∧ t₁ = t₂ := by
  have step : ∀ {u v : α} {s₁ s₂ : List R}, (f u).length ≤ (f v).length →
      (f u).map byteToBlock ++ s₁ = (f v).map byteToBlock ++ s₂ → u = v ∧ s₁ = s₂ := by
    intro u v s₁ s₂ hle heq
    have hpre := congrArg (List.take (f u).length) heq
    rw [List.take_append_of_le_length (by rw [List.length_map]),
      List.take_of_length_le (by rw [List.length_map]),
      List.take_append_of_le_length (by rw [List.length_map]; exact hle), ← List.map_take] at hpre
    have hfu : f u = (f v).take (f u).length := List.map_injective_iff.mpr hbyte hpre
    have heq' : f u ++ (f v).drop (f u).length = f v ++ [] := by
      conv_lhs => arg 1; rw [hfu]
      rw [List.take_append_drop, List.append_nil]
    have huv : u = v := (hf heq').1
    subst huv
    exact ⟨rfl, List.append_cancel_left heq⟩
  rcases le_total (f x).length (f y).length with hle | hle
  · exact step hle h
  · obtain ⟨rfl, ht⟩ := step hle h.symm
    exact ⟨rfl, ht.symm⟩

private theorem opSteps_map_fst_prefix_free {byteToBlock : Byte → R}
    (hbyte : Function.Injective byteToBlock) {op₁ op₂ : TranscriptOp} {t₁ t₂ : List R}
    (h : (opSteps byteToBlock op₁).map Prod.fst ++ t₁ =
      (opSteps byteToBlock op₂).map Prod.fst ++ t₂) : op₁ = op₂ ∧ t₁ = t₂ := by
  rw [opSteps_map_fst, opSteps_map_fst, List.append_assoc, List.append_assoc] at h
  obtain ⟨rfl, htail⟩ := map_prefix_free encodeOp_prefix_free hbyte h
  exact ⟨rfl, List.append_cancel_left htail⟩

omit [AddGroup R] in
private theorem prefix_all_false_eq {u v a b : List (R × Bool)}
    (hu : ∀ p ∈ u, p.2 = false) (hv : ∀ p ∈ v, p.2 = false)
    (ha : a <+: u) (hb : b <+: v) (hm : a.map Prod.fst = b.map Prod.fst) : a = b := by
  have hlen : a.length = b.length := by
    have := congrArg List.length hm
    simpa only [List.length_map] using this
  refine List.ext_getElem hlen fun i hi₁ hi₂ => Prod.ext ?_ ?_
  · have hget := congrArg (fun l => l[i]?) hm
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
      Option.map_some, Option.some.injEq] at hget
    exact hget
  · rw [hu _ (ha.subset (List.getElem_mem hi₁)), hv _ (hb.subset (List.getElem_mem hi₂))]

omit [AddGroup R] in
private theorem prefix_split_append {a u v : List (R × Bool)} (h : a <+: u ++ v) :
    (a.length ≤ u.length → a <+: u) ∧ (u.length ≤ a.length → ∃ w, a = u ++ w ∧ w <+: v) := by
  obtain ⟨t, ht⟩ := h
  constructor
  · intro hle
    rcases List.append_eq_append_iff.mp ht with ⟨w, hw, _⟩ | ⟨w, hw, _⟩
    · exact ⟨w, hw.symm⟩
    · have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length hw; simp only [List.length_append] at this; omega)
      subst hw0; exact ⟨[], by simp only [List.append_nil] at hw ⊢; exact hw⟩
  · intro hle
    rcases List.append_eq_append_iff.mp ht with ⟨w, hw, hr⟩ | ⟨w, hw, hr⟩
    · have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length hw; simp only [List.length_append] at this; omega)
      subst hw0; simp only [List.append_nil, List.nil_append] at hw hr
      exact ⟨[], by rw [hw, List.append_nil], t, hr⟩
    · exact ⟨w, hw, t, hr.symm⟩

omit [AddGroup R] in
private theorem sameFlags_append {α : Type*} {f : α → List (R × Bool)}
    (hpf : ∀ {x y t₁ t₂}, (f x).map Prod.fst ++ t₁ = (f y).map Prod.fst ++ t₂ → x = y ∧ t₁ = t₂)
    (hshort : ∀ x, 1 < (f x).length → ∀ p ∈ f x, p.2 = false)
    {x₁ x₂ : α} {r₁ r₂ a b : List (R × Bool)}
    (ha : a <+: f x₁ ++ r₁) (hb : b <+: f x₂ ++ r₂) (hm : a.map Prod.fst = b.map Prod.fst)
    (hrec : x₁ = x₂ → ∀ a' b', a' <+: r₁ → b' <+: r₂ → a'.map Prod.fst = b'.map Prod.fst →
      a' = b') : a = b := by
  have hlen : a.length = b.length := by
    have := congrArg List.length hm; simpa only [List.length_map] using this
  by_cases h0 : a = []
  · subst h0; exact (List.map_eq_nil_iff.mp hm.symm).symm
  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil h0
  by_cases hlt₁ : a.length < (f x₁).length
  · by_cases hlt₂ : b.length < (f x₂).length
    · exact prefix_all_false_eq (hshort x₁ (by omega)) (hshort x₂ (by omega))
        ((prefix_split_append ha).1 (Nat.le_of_lt hlt₁))
        ((prefix_split_append hb).1 (Nat.le_of_lt hlt₂)) hm
    · obtain ⟨u, rfl, _⟩ := (prefix_split_append hb).2 (Nat.le_of_not_lt hlt₂)
      obtain ⟨v, hv⟩ := ha
      have hpre : (f x₂).map Prod.fst ++ (u.map Prod.fst ++ v.map Prod.fst) =
          (f x₁).map Prod.fst ++ r₁.map Prod.fst := by
        rw [← List.append_assoc, ← List.map_append, ← hm, ← List.map_append, hv, List.map_append]
      obtain ⟨rfl, _⟩ := hpf hpre
      omega
  · obtain ⟨u, rfl, ha'⟩ := (prefix_split_append ha).2 (Nat.le_of_not_lt hlt₁)
    obtain ⟨v, hv⟩ := hb
    have hpre : (f x₁).map Prod.fst ++ (u.map Prod.fst ++ v.map Prod.fst) =
        (f x₂).map Prod.fst ++ r₂.map Prod.fst := by
      rw [← List.append_assoc, ← List.map_append, hm, ← List.map_append, hv, List.map_append]
    obtain ⟨rfl, _⟩ := hpf hpre
    obtain ⟨w, rfl, hb'⟩ := (prefix_split_append ⟨v, hv⟩).2 (by
      simp only [List.length_append] at hlen; omega)
    have hm' : u.map Prod.fst = w.map Prod.fst := by
      simp only [List.map_append] at hm; exact List.append_cancel_left hm
    exact congrArg (f x₁ ++ ·) (hrec rfl u w ha' hb' hm')

private theorem sameFlags_flatMap_opSteps {byteToBlock : Byte → R}
    (hbyte : Function.Injective byteToBlock) :
    ∀ {ops₁ ops₂ : List TranscriptOp} {a b : List (R × Bool)},
      a <+: ops₁.flatMap (opSteps byteToBlock) →
      b <+: ops₂.flatMap (opSteps byteToBlock) →
      a.map Prod.fst = b.map Prod.fst → a = b
  | [], _, a, b, ha, _, hm => by
    obtain rfl : a = [] := List.prefix_nil.mp ha
    exact (List.map_eq_nil_iff.mp hm.symm).symm
  | _, [], a, b, _, hb, hm => by
    obtain rfl : b = [] := List.prefix_nil.mp hb
    exact List.map_eq_nil_iff.mp hm
  | op₁ :: r₁, op₂ :: r₂, _, _, ha, hb, hm => by
    refine sameFlags_append (f := opSteps byteToBlock) (opSteps_map_fst_prefix_free hbyte)
      (fun op hgt p hp => ?_) (by simpa only [List.flatMap_cons] using ha)
      (by simpa only [List.flatMap_cons] using hb) hm
      (fun _ _ _ ha' hb' hm' => sameFlags_flatMap_opSteps hbyte ha' hb' hm')
    cases op with
    | absorb _ _ =>
      simp only [opSteps, List.mem_map] at hp; obtain ⟨_, _, rfl⟩ := hp; rfl
    | squeeze _ _ =>
      simp only [opSteps, List.mem_append, List.mem_map, List.mem_replicate] at hp
      rcases hp with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    | ratchet => simp only [opSteps, List.length_singleton] at hgt; omega

omit [AddGroup R] in
private theorem initHeader_map_prefix_free {byteToBlock : Byte → R}
    (hbyte : Function.Injective byteToBlock)
    {x y : List Byte × List Byte × List Byte} {t₁ t₂ : List R}
    (h : ((encodeInitHeader x.1 x.2.1 x.2.2).map fun c => (byteToBlock c, false)).map Prod.fst ++
        t₁ =
      ((encodeInitHeader y.1 y.2.1 y.2.2).map fun c => (byteToBlock c, false)).map Prod.fst ++
        t₂) : x = y ∧ t₁ = t₂ := by
  have hinitPF : ∀ {u v : List Byte × List Byte × List Byte} {r₁ r₂ : List Byte},
      encodeInitHeader u.1 u.2.1 u.2.2 ++ r₁ = encodeInitHeader v.1 v.2.1 v.2.2 ++ r₂ →
        u = v ∧ r₁ = r₂ := by
    intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ r₁ r₂ heq
    obtain ⟨rfl, rfl, rfl, hr⟩ := encodeInitHeader_prefix_free heq
    exact ⟨rfl, hr⟩
  simp only [List.map_map, Function.comp_def] at h
  exact map_prefix_free (f := fun u : List Byte × List Byte × List Byte =>
    encodeInitHeader u.1 u.2.1 u.2.2) hinitPF hbyte h

private theorem sameFlags_sessionSteps {byteToBlock : Byte → R}
    (hbyte : Function.Injective byteToBlock) {iv₁ pid₁ stmt₁ iv₂ pid₂ stmt₂ : List Byte}
    {ops₁ ops₂ : List TranscriptOp} {a b : List (R × Bool)}
    (ha : a <+: sessionSteps byteToBlock iv₁ pid₁ stmt₁ ops₁)
    (hb : b <+: sessionSteps byteToBlock iv₂ pid₂ stmt₂ ops₂)
    (hm : a.map Prod.fst = b.map Prod.fst) : a = b :=
  sameFlags_append
    (f := fun u : List Byte × List Byte × List Byte =>
      (encodeInitHeader u.1 u.2.1 u.2.2).map fun c => (byteToBlock c, false))
    (initHeader_map_prefix_free hbyte)
    (fun _ _ p hp => by simp only [List.mem_map] at hp; obtain ⟨_, _, rfl⟩ := hp; rfl)
    (x₁ := (iv₁, pid₁, stmt₁)) (x₂ := (iv₂, pid₂, stmt₂)) ha hb hm
    (fun _ _ _ ha' hb' hm' => sameFlags_flatMap_opSteps hbyte ha' hb' hm')

private theorem opSteps_ne_nil (byteToBlock : Byte → R) (op : TranscriptOp) :
    opSteps byteToBlock op ≠ [] := by
  cases op <;> simp only [opSteps, encodeOp, List.map_cons, List.cons_append, ne_eq,
    List.cons_ne_nil, not_false_eq_true]

private theorem flatMap_opSteps_map_fst_inj {byteToBlock : Byte → R}
    (hbyte : Function.Injective byteToBlock) :
    ∀ {ops₁ ops₂ : List TranscriptOp},
      (ops₁.flatMap (opSteps byteToBlock)).map Prod.fst =
        (ops₂.flatMap (opSteps byteToBlock)).map Prod.fst → ops₁ = ops₂
  | [], [], _ => rfl
  | [], op₂ :: _, h => by
    simp only [List.flatMap_nil, List.map_nil, List.flatMap_cons, List.map_append] at h
    exact absurd (List.append_eq_nil_iff.mp h.symm).1 (by
      simpa only [ne_eq, List.map_eq_nil_iff] using opSteps_ne_nil byteToBlock op₂)
  | op₁ :: _, [], h => by
    simp only [List.flatMap_nil, List.map_nil, List.flatMap_cons, List.map_append] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 (by
      simpa only [ne_eq, List.map_eq_nil_iff] using opSteps_ne_nil byteToBlock op₁)
  | op₁ :: r₁, op₂ :: r₂, h => by
    simp only [List.flatMap_cons, List.map_append] at h
    obtain ⟨rfl, htail⟩ := opSteps_map_fst_prefix_free hbyte h
    exact congrArg (op₁ :: ·) (flatMap_opSteps_map_fst_inj hbyte htail)

private theorem sessionSteps_map_fst_inj {byteToBlock : Byte → R}
    (hbyte : Function.Injective byteToBlock) {iv₁ pid₁ stmt₁ iv₂ pid₂ stmt₂ : List Byte}
    {ops₁ ops₂ : List TranscriptOp}
    (h : (sessionSteps byteToBlock iv₁ pid₁ stmt₁ ops₁).map Prod.fst =
      (sessionSteps byteToBlock iv₂ pid₂ stmt₂ ops₂).map Prod.fst) :
    iv₁ = iv₂ ∧ pid₁ = pid₂ ∧ stmt₁ = stmt₂ ∧ ops₁ = ops₂ := by
  simp only [sessionSteps, List.map_append] at h
  obtain ⟨heq, htail⟩ := initHeader_map_prefix_free hbyte
    (x := (iv₁, pid₁, stmt₁)) (y := (iv₂, pid₂, stmt₂)) h
  obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  exact ⟨rfl, rfl, rfl, flatMap_opSteps_map_fst_inj hbyte htail⟩

private theorem runSteps_append_false_last (y₀ : R × C) (a : List (R × Bool))
    (byteToBlock : Byte → R) {bs : List Byte} (hbs : bs ≠ []) :
    ∃ x, IsStepInput P y₀ (a ++ bs.map fun b => (byteToBlock b, false)) x ∧
      runSteps P y₀ (a ++ bs.map fun b => (byteToBlock b, false)) = P x := by
  obtain ⟨initBs, lastB, rfl⟩ := (List.eq_nil_or_concat bs).resolve_left hbs
  rw [List.concat_eq_append, List.map_append, List.map_singleton, ← List.append_assoc]
  refine ⟨((runSteps P y₀ (a ++ initBs.map fun b => (byteToBlock b, false))).1 +
      byteToBlock lastB,
    (runSteps P y₀ (a ++ initBs.map fun b => (byteToBlock b, false))).2),
    ⟨a ++ initBs.map fun b => (byteToBlock b, false), (byteToBlock lastB, false), [], rfl, rfl⟩,
    ?_⟩
  rw [runSteps_append]
  rfl

/-- **Arbitrary-operation duplex-sponge capacity-collision reduction**: under any injective
per-byte rate-block encoder `List.map byteToBlock` (such as `bytesToRateBlocks r` for `r ≥ 8`),
distinct sessions `(iv, protocolId, statement, ops)` freely mixing `absorb`, `squeeze`, and
`ratchet` cannot reach equal capacities without triggering sponge bad event E2
(`ZeroCapacity P`) or E3 (`ImageCollision P Prod.snd`) among the evaluated permutation inputs. -/
theorem badEvent_of_applyOps_capacity_eq [Zero C]
    {byteToBlock : Byte → R} (hbyte : Function.Injective byteToBlock)
    {iv₁ pid₁ stmt₁ iv₂ pid₂ stmt₂ : List Byte}
    {ops₁ ops₂ : List TranscriptOp}
    (hne : (iv₁, pid₁, stmt₁, ops₁) ≠ (iv₂, pid₂, stmt₂, ops₂))
    (hcap : (applyOps P (List.map byteToBlock)
        (init P (List.map byteToBlock) iv₁ pid₁ stmt₁) ops₁).capacity =
      (applyOps P (List.map byteToBlock)
        (init P (List.map byteToBlock) iv₂ pid₂ stmt₂) ops₂).capacity) :
    let Q := fun x =>
      IsSessionInput P (List.map byteToBlock) iv₁ pid₁ stmt₁ ops₁ x ∨
        IsSessionInput P (List.map byteToBlock) iv₂ pid₂ stmt₂ ops₂ x
    Sponge.ZeroCapacity P Q ∨ Sponge.ImageCollision P Prod.snd Q := by
  let s₁ := sessionSteps byteToBlock iv₁ pid₁ stmt₁ ops₁
  let s₂ := sessionSteps byteToBlock iv₂ pid₂ stmt₂ ops₂
  have hne_blk : s₁.map Prod.fst ≠ s₂.map Prod.fst := fun heq => by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := sessionSteps_map_fst_inj hbyte heq
    exact hne rfl
  have hcap' : (runSteps P 0 s₁).2 = (runSteps P 0 s₂).2 := by
    rw [← sessionSteps_runSteps P byteToBlock, ← sessionSteps_runSteps P byteToBlock]
    exact hcap
  have hbad := runSteps_capacityCollision_or_initCapacity P 0 s₁ s₂
    (fun _ _ ha hb hm => sameFlags_sessionSteps hbyte ha hb hm) hne_blk hcap'
  have hmono : ∀ x, (IsStepInput P 0 s₁ x ∨ IsStepInput P 0 s₂ x) →
      IsSessionInput P (List.map byteToBlock) iv₁ pid₁ stmt₁ ops₁ x ∨
        IsSessionInput P (List.map byteToBlock) iv₂ pid₂ stmt₂ ops₂ x :=
    fun _ hx => hx.imp (isSessionInput_of_isStepInput P byteToBlock _ _ _ _)
      (isSessionInput_of_isStepInput P byteToBlock _ _ _ _)
  exact hbad.symm.imp (fun ⟨x, hx, h0⟩ => ⟨x, hmono x hx, h0⟩) (·.mono hmono)

/-- **Arbitrary-operation duplex-sponge collision reduction**: extending `badEvent_of_squeeze_eq`
across arbitrary `List TranscriptOp` sequences (including `ratchet`, `absorb`, and `squeeze`),
equal final `squeeze` outputs on distinct sessions `(iv, protocolId, statement, ops, label)` under
an injective per-byte block encoder trigger sponge bad event E1 (`ImageCollision P out`), E2
(`ZeroCapacity P`), or E3 (`ImageCollision P Prod.snd`) among the evaluated permutation inputs. -/
theorem badEvent_of_applyOps_squeeze_eq [Zero C]
    {byteToBlock : Byte → R} (hbyte : Function.Injective byteToBlock)
    (out : R × C → O) (k : ℕ)
    {iv₁ pid₁ stmt₁ iv₂ pid₂ stmt₂ lbl₁ lbl₂ : List Byte}
    {ops₁ ops₂ : List TranscriptOp}
    (hne : (iv₁, pid₁, stmt₁, ops₁, lbl₁) ≠ (iv₂, pid₂, stmt₂, ops₂, lbl₂))
    (h : (squeeze P (List.map byteToBlock) out
          (applyOps P (List.map byteToBlock)
            (init P (List.map byteToBlock) iv₁ pid₁ stmt₁) ops₁)
          lbl₁ (k + 1)).outputs =
        (squeeze P (List.map byteToBlock) out
          (applyOps P (List.map byteToBlock)
            (init P (List.map byteToBlock) iv₂ pid₂ stmt₂) ops₂)
          lbl₂ (k + 1)).outputs) :
    let Q := fun x =>
      IsSessionInput P (List.map byteToBlock) iv₁ pid₁ stmt₁ (ops₁ ++ [.squeeze lbl₁ (k + 1)]) x ∨
        IsSessionInput P (List.map byteToBlock) iv₂ pid₂ stmt₂ (ops₂ ++ [.squeeze lbl₂ (k + 1)]) x
    Sponge.ImageCollision P out Q ∨
      Sponge.ZeroCapacity P Q ∨
      Sponge.ImageCollision P Prod.snd Q := by
  let s₁ := sessionSteps byteToBlock iv₁ pid₁ stmt₁ ops₁ ++
    (encodeOp (.squeeze lbl₁ (k + 1))).map fun b => (byteToBlock b, false)
  let s₂ := sessionSteps byteToBlock iv₂ pid₂ stmt₂ ops₂ ++
    (encodeOp (.squeeze lbl₂ (k + 1))).map fun b => (byteToBlock b, false)
  have hfull (iv pid stmt lbl : List Byte) (ops : List TranscriptOp) :
      sessionSteps byteToBlock iv pid stmt (ops ++ [.squeeze lbl (k + 1)]) =
        (sessionSteps byteToBlock iv pid stmt ops ++
          (encodeOp (.squeeze lbl (k + 1))).map fun b => (byteToBlock b, false)) ++
          List.replicate (k + 1) (0, false) := by
    simp only [sessionSteps, List.flatMap_append, List.flatMap_singleton, opSteps,
      List.append_assoc]
  have hmono : ∀ x, (IsStepInput P 0 s₁ x ∨ IsStepInput P 0 s₂ x) →
      IsSessionInput P (List.map byteToBlock) iv₁ pid₁ stmt₁ (ops₁ ++ [.squeeze lbl₁ (k + 1)]) x ∨
        IsSessionInput P (List.map byteToBlock) iv₂ pid₂ stmt₂
          (ops₂ ++ [.squeeze lbl₂ (k + 1)]) x :=
    fun _ hx => hx.imp
      (fun h1 => isSessionInput_of_isStepInput P byteToBlock _ _ _ _
        (by rw [hfull]; exact isStepInput_append_left P h1 _))
      (fun h2 => isSessionInput_of_isStepInput P byteToBlock _ _ _ _
        (by rw [hfull]; exact isStepInput_append_left P h2 _))
  have hne_blk : s₁.map Prod.fst ≠ s₂.map Prod.fst := fun heq => by
    have heq' :
        (sessionSteps byteToBlock iv₁ pid₁ stmt₁ (ops₁ ++ [.squeeze lbl₁ (k + 1)])).map Prod.fst =
          (sessionSteps byteToBlock iv₂ pid₂ stmt₂
            (ops₂ ++ [.squeeze lbl₂ (k + 1)])).map Prod.fst := by
      rw [hfull, hfull]
      exact (List.map_append (f := Prod.fst) (l₁ := s₁)).trans
        ((congrArg (· ++ (List.replicate (k + 1) (0, false)).map Prod.fst) heq).trans
          (List.map_append (f := Prod.fst) (l₁ := s₂)).symm)
    obtain ⟨rfl, rfl, rfl, hops⟩ := sessionSteps_map_fst_inj hbyte heq'
    have hops_eq : ops₁ = ops₂ := List.append_inj_left' hops rfl
    subst hops_eq
    have hsq := List.singleton_inj.mp (List.append_cancel_left hops)
    cases hsq
    exact hne rfl
  have hout : out (runSteps P 0 s₁) = out (runSteps P 0 s₂) := by
    have hhead := congrArg List.head? h
    simp only [squeeze, Sponge.squeeze, List.head?_cons, Option.some.injEq,
      sessionSteps_runSteps, ← runSteps_map_false_comp, ← runSteps_append] at hhead
    exact hhead
  by_cases hpre : runSteps P 0 s₁ = runSteps P 0 s₂
  · have hbad := runSteps_capacityCollision_or_initCapacity P 0 s₁ s₂
      (fun _ _ ha hb hm => sameFlags_sessionSteps hbyte
        (ha.trans ⟨_, (hfull _ _ _ _ _).symm⟩) (hb.trans ⟨_, (hfull _ _ _ _ _).symm⟩) hm)
      hne_blk (congrArg Prod.snd hpre)
    exact Or.inr (hbad.symm.imp (fun ⟨x, hx, h0⟩ => ⟨x, hmono x hx, h0⟩) (·.mono hmono))
  · obtain ⟨x₁, hx₁, hp₁⟩ := runSteps_append_false_last P 0 _ byteToBlock
      (bs := encodeOp (.squeeze lbl₁ (k + 1))) (by simp only [encodeOp]; exact List.cons_ne_nil _ _)
    obtain ⟨x₂, hx₂, hp₂⟩ := runSteps_append_false_last P 0 _ byteToBlock
      (bs := encodeOp (.squeeze lbl₂ (k + 1))) (by simp only [encodeOp]; exact List.cons_ne_nil _ _)
    exact Or.inl ⟨x₁, x₂, hmono x₁ (Or.inl hx₁), hmono x₂ (Or.inr hx₂),
      fun hxeq => hpre (hp₁.trans ((congrArg P hxeq).trans hp₂.symm)),
      by rw [← hp₁, ← hp₂, hout]⟩

end DuplexSponge

/-- Embed one byte into an `r`-bit sponge rate block by placing its big-endian bits in positions
`0..7` and zero-padding any remaining bits (injective whenever `8 ≤ r`). -/
@[expose] def byteToRateBlock (r : ℕ) (b : Byte) : BitString r :=
  fun i =>
    if h : i.val < 8 then
      (byteBitsBE b)[i.val]'(by
        rw [byteBitsBE, BitString.length_binaryWord b.isLt]
        exact h)
    else false

/-- Encode a byte string as `r`-bit sponge rate blocks, one byte per block. -/
@[expose] def bytesToRateBlocks (r : ℕ) (bs : List Byte) : List (BitString r) :=
  bs.map (byteToRateBlock r)

/-- `bytesToRateBlocks` preserves list concatenation. -/
@[simp, scoped grind =] theorem bytesToRateBlocks_append (r : ℕ) (a b : List Byte) :
    bytesToRateBlocks r (a ++ b) = bytesToRateBlocks r a ++ bytesToRateBlocks r b :=
  List.map_append

/-- `byteToRateBlock` is injective on bytes for every rate `r ≥ 8`. -/
theorem byteToRateBlock_injective {r : ℕ} (hr : 8 ≤ r) :
    Function.Injective (byteToRateBlock r) := by
  intro b₁ b₂ h
  have hbits : byteBitsBE b₁ = byteBitsBE b₂ :=
    List.ext_getElem
      (by simp only [byteBitsBE, BitString.length_binaryWord b₁.isLt,
        BitString.length_binaryWord b₂.isLt])
      fun i hi _ => by
        simp only [byteBitsBE, BitString.length_binaryWord b₁.isLt] at hi
        simpa only [byteToRateBlock, hi, ↓reduceDIte] using
          congrFun h (⟨i, Nat.lt_of_lt_of_le hi hr⟩ : Fin r)
  simpa only [byteOfBitsBE_byteBitsBE] using congrArg byteOfBitsBE hbits

/-- `bytesToRateBlocks` is injective on byte strings for every rate `r ≥ 8`. -/
theorem bytesToRateBlocks_injective {r : ℕ} (hr : 8 ≤ r) :
    Function.Injective (bytesToRateBlocks r) :=
  List.map_injective_iff.mpr (byteToRateBlock_injective hr)

/-! ### Ratchet Domain-Separation Witnesses -/

-- Negative witness: zeroing `st.rate` before absorbing `encodeOp .ratchet` collapses domain
-- separation at `st.rate = byteToRateBlock 8 2` for every `P`, `C`, `out`, and `c₀`, producing
-- an exact full-state collision with `absorb` even with zero E1/E2/E3 bad events.
private example {C O : Type*} (P : BitString 8 × C → BitString 8 × C)
    (out : BitString 8 × C → O) (c₀ : C) :
    let st : DuplexSponge (BitString 8) C := ⟨byteToRateBlock 8 ⟨2, by decide⟩, c₀⟩
    let zeroFirstRatchet (s : DuplexSponge (BitString 8) C) : DuplexSponge (BitString 8) C :=
      DuplexSponge.ofPair
        ((bytesToRateBlocks 8 (encodeOp .ratchet)).foldl (Sponge.absorbStep P) (0, s.capacity))
    (DuplexSponge.squeeze P (bytesToRateBlocks 8) out (zeroFirstRatchet st) [0] 1).state =
      DuplexSponge.absorb P (bytesToRateBlocks 8) st [1, 0] [0] := by
  have hb0 : byteToRateBlock 8 0 = 0 := by
    funext i; fin_cases i <;> decide
  have hb1 : (⟨1, by decide⟩ : Byte) = 1 := rfl
  have hb2 : (⟨2, by decide⟩ : Byte) = 2 := rfl
  have hb3 : (⟨3, by decide⟩ : Byte) = 3 := rfl
  have hb21 : byteToRateBlock 8 2 + byteToRateBlock 8 1 = byteToRateBlock 8 3 := by
    funext i; fin_cases i <;> decide
  simp only [DuplexSponge.squeeze, DuplexSponge.absorb, DuplexSponge.ofPair, DuplexSponge.toPair,
    bytesToRateBlocks, encodeOp, SpongeOpTag.toByte, frameBytes, List.length_cons, List.length_nil,
    Nat.reduceAdd, encodeVarNat_of_lt (n := 1) (by decide), encodeVarNat_of_lt (n := 2) (by decide),
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
    Sponge.absorbStep, Function.iterate_one, zero_add, hb1, hb2, hb3, hb21, hb0, add_zero]

-- Positive and zero-bad-event contrast witness: on a capacity-tracking permutation `P` where the
-- old zero-first collision incurs zero E1/E2/E3 bad events, the fixed `DuplexSponge.ratchet`
-- zeroes the post-permutation rate and separates `[.ratchet, .squeeze [0] 1]` from
-- `[.absorb [1, 0] [0]]` at `st.rate = byteToRateBlock 8 2` in both state and capacity.
private example :
    let P : BitString 8 × (BitString 8 × ℕ) → BitString 8 × (BitString 8 × ℕ) :=
      fun x => (x.1, (x.2.1 + x.1, x.2.2 + 1))
    let st : DuplexSponge (BitString 8) (BitString 8 × ℕ) :=
      ⟨byteToRateBlock 8 ⟨2, by decide⟩, (0, 1)⟩
    let Q := DuplexSponge.IsBlockInput P st.toPair
      (bytesToRateBlocks 8 (encodeOp (.absorb [1, 0] [0])))
    ¬ Sponge.ZeroCapacity P Q ∧
      ¬ Sponge.ImageCollision P Prod.snd Q ∧
      (DuplexSponge.ratchet P (bytesToRateBlocks 8) st).rate = 0 ∧
      (DuplexSponge.applyOps P (bytesToRateBlocks 8) st [.ratchet, .squeeze [0] 1]).capacity ≠
        (DuplexSponge.applyOps P (bytesToRateBlocks 8) st [.absorb [1, 0] [0]]).capacity := by
  let P : BitString 8 × (BitString 8 × ℕ) → BitString 8 × (BitString 8 × ℕ) :=
    fun x => (x.1, (x.2.1 + x.1, x.2.2 + 1))
  have hstep : ∀ (ms : List (BitString 8)) (y : BitString 8 × (BitString 8 × ℕ)),
      (ms.foldl (Sponge.absorbStep P) y).2.2 = y.2.2 + ms.length := by
    intro ms
    induction ms with
    | nil => intro y; simp only [List.foldl_nil, List.length_nil, add_zero]
    | cons m rest ih =>
      intro y
      simp only [List.foldl_cons, Sponge.absorbStep, P, ih, List.length_cons]
      omega
  refine ⟨?_, ?_, DuplexSponge.ratchet_rate_eq_zero _ _ _, ?_⟩
  · rintro ⟨x, ⟨a, m, b, _, rfl⟩, h0⟩
    have h2 : (P ((a.foldl (Sponge.absorbStep P) _).1 + m,
        (a.foldl (Sponge.absorbStep P) _).2)).2.2 = 0 := congrArg Prod.snd h0
    simp only [P, hstep] at h2
    omega
  · rintro ⟨x, x', ⟨a, m, b, hms, rfl⟩, ⟨a', m', b', hms', rfl⟩, hne, hcap⟩
    have h2 : (P ((a.foldl (Sponge.absorbStep P) _).1 + m,
        (a.foldl (Sponge.absorbStep P) _).2)).2.2 =
      (P ((a'.foldl (Sponge.absorbStep P) _).1 + m',
        (a'.foldl (Sponge.absorbStep P) _).2)).2.2 := congrArg Prod.snd hcap
    simp only [P, hstep] at h2
    have hlen : a.length = a'.length := by omega
    obtain ⟨rfl, htail⟩ := List.append_inj (hms.symm.trans hms') hlen
    obtain ⟨rfl, _⟩ := List.cons.inj htail
    exact hne rfl
  · intro h
    have hne : byteToRateBlock 8 3 ≠ byteToRateBlock 8 2 :=
      (byteToRateBlock_injective (r := 8) (by decide)).ne (by decide)
    have hcalc : (DuplexSponge.applyOps P (bytesToRateBlocks 8)
          ⟨byteToRateBlock 8 2, (0, 1)⟩ [.ratchet, .squeeze [0] 1]).capacity.1 =
          byteToRateBlock 8 3 ∧
        (DuplexSponge.applyOps P (bytesToRateBlocks 8)
          ⟨byteToRateBlock 8 2, (0, 1)⟩ [.absorb [1, 0] [0]]).capacity.1 =
          byteToRateBlock 8 2 := by
      simp only [DuplexSponge.applyOps, DuplexSponge.applyOp, DuplexSponge.ratchet,
        DuplexSponge.squeeze, DuplexSponge.absorb, DuplexSponge.ofPair, DuplexSponge.toPair,
        bytesToRateBlocks, encodeOp, SpongeOpTag.toByte, frameBytes, List.length_cons,
        List.length_nil, Nat.reduceAdd, encodeVarNat_of_lt (n := 1) (by decide),
        encodeVarNat_of_lt (n := 2) (by decide), List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.foldl_cons, List.foldl_nil, Sponge.absorbStep, Function.iterate_one, P]
      constructor <;> funext i <;> fin_cases i <;> decide
    exact hne (hcalc.1.symm.trans ((congrArg Prod.fst h).trans hcalc.2))

end FramingAndSponge

end Cslib.Crypto.Protocols.FiatShamir
