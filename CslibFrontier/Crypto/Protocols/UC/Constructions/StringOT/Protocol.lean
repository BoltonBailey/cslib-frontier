/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT
public import CslibFrontier.Languages.Probabilistic.BitString.UniformBits
public import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Unconditional Bit-OT to String-OT Protocol (`stringOTProtocol`)

This module constructs an unconditional two-party fixed-length string 1-out-of-2 oblivious transfer
protocol `stringOTProtocol len := composeDyn (stringOTHybrid len) (fot Bool).toProtocol` in the
dynamic-SID `fot Bool`-hybrid model using binary two-universal linear hashing
(`Cslib.BitString.LinearHash.wordHash`).

## Construction

At security parameter `κ` with target string length `l := len κ`, let
`M := stringOTHashInput len κ := 6 * l + 3 * (κ + 1)` and
`N := stringOTCount len κ := 2 * l + M = 8 * l + 3 * (κ + 1)`.
The `N` dynamic `fot Bool` sessions `0, …, N - 1` carry independent random bit pairs
`(r_{i,0}, r_{i,1})`:

1. **Sender `0` (input `send msgs`):** samples `r₀, r₁ ← uniformBits N` and feeds
   `⟨r₀[i], r₁[i]⟩` into dynamic `fot Bool` session `i` for `0 ≤ i < N`.
2. **Receiver `1` (input `choose b`):** submits choice bit `b` to dynamic `fot Bool` session `i`
   for `0 ≤ i < N`.
3. **Authenticated `0 → 1` ciphertext (`deliverCipher`):** sender `0` samples independent linear
   hash seeds `H₀, H₁ ← uniformBits (l * M)` and sends `(H₀, H₁, c₀, c₁)` where
   `c₀ = m₀ ⊕ r₀[0..l) ⊕ wordHash l H₀ r₀[l..l+M)` and
   `c₁ = m₁ ⊕ r₁[l+M..2l+M) ⊕ wordHash l H₁ r₁[l..l+M)`.
   In matrix form, branches `0` and `1` apply `[I_l | H₀ | 0]` and `[0 | H₁ | I_l]` to `r₀` and
   `r₁`, guaranteeing full row rank on `C = ∅` (exact `0`-error simulation) and disjoint-support
   non-collapsing security against adaptive corrupted receivers (`C = {1}`) with failure probability
   at most `2^{-(κ + 1)}` even when `(H₀, H₁, c₀, c₁)` is delivered before bit-OT choices are made.
4. **Receiver `1` decryption (input `query`):** once all `N` bit-OT sessions deliver `bits` and
   the wire ciphertext `c` has arrived (with no abort), receiver `1` outputs
   `c_b ⊕ branchMask b l M H_b bits = (fitOTMessages l msgs).select b`.

Honest sender and receiver states (`StringOTSenderState`, `StringOTReceiverState`) are strictly
isolated: party `0`'s activations touch only `sender`, party `1`'s activations touch only
`receiver`, all wire traffic flows over `StringOTNetQ`, and all bit-OT calls flow through
`DynHybridProtocol`'s `dynPartySpec` port.

## Main definitions

* `Cslib.Crypto.Protocols.UC.stringOTHashInput`, `Cslib.Crypto.Protocols.UC.stringOTCount`:
  linear-hash input width `M` and dynamic bit-OT session count `N`.
* `Cslib.Crypto.Protocols.UC.branchMask`, `Cslib.Crypto.Protocols.UC.maskMsg`: systematic
  two-universal linear-hash masking and unmasking built on `Cslib.BitString.LinearHash.wordHash`.
* `Cslib.Crypto.Protocols.UC.StringOTCipher`, `Cslib.Crypto.Protocols.UC.StringOTNetQ`,
  `Cslib.Crypto.Protocols.UC.StringOTNetR`, `Cslib.Crypto.Protocols.UC.StringOTSenderState`,
  `Cslib.Crypto.Protocols.UC.StringOTReceiverState`, `Cslib.Crypto.Protocols.UC.StringOTState`:
  wire payload, network ports, and isolated party states.
* `Cslib.Crypto.Protocols.UC.stringOTHybrid`, `Cslib.Crypto.Protocols.UC.stringOTProtocol`: the
  dynamic-SID `fot Bool`-hybrid protocol and its composed protocol.

## Main results

* `Cslib.Crypto.Protocols.UC.maskMsg_maskMsg`: unmasking recovers width-`l` normalization.
* `Cslib.Crypto.Protocols.UC.stringOTHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.stringOTProtocol_polyBounded`: polynomial call-budget bounds under any
  polynomial length bound `∀ κ, len κ ≤ pLen.eval κ`.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]
  and [C. Crépeau, *Equivalence between Two Flavours of Oblivious Transfers*][Crepeau1988]:
  unconditional reductions from bit OT to string OT via privacy amplification.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid-model composition.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open Cslib.BitString
open Cslib.BitString.LinearHash

/-! ### Parameters and systematic linear-hash masking -/

/-- Linear-hash middle block width `M(κ) = 6 * len κ + 3 * (κ + 1)`. -/
@[expose] def stringOTHashInput (len : ℕ → ℕ) (κ : ℕ) : ℕ :=
  6 * len κ + 3 * (κ + 1)

/-- Linear defining equation for `stringOTHashInput`, exposed to `grind` without `simp`
unfolding. -/
@[scoped grind =] theorem stringOTHashInput_eq (len : ℕ → ℕ) (κ : ℕ) :
    stringOTHashInput len κ = 6 * len κ + 3 * (κ + 1) := rfl

/-- `stringOTHashInput len κ` is always at least `3`. -/
theorem three_le_stringOTHashInput (len : ℕ → ℕ) (κ : ℕ) :
    3 ≤ stringOTHashInput len κ := by
  dsimp only [stringOTHashInput]
  omega

scoped grind_pattern three_le_stringOTHashInput => stringOTHashInput len κ

/-- Number of dynamic `fot Bool` sessions `N(κ) = 2 * len κ + M(κ) = 8 * len κ + 3 * (κ + 1)`. -/
abbrev stringOTCount (len : ℕ → ℕ) (κ : ℕ) : ℕ :=
  2 * len κ + stringOTHashInput len κ

/-- `stringOTCount len κ` is always strictly positive (`≥ 3`). -/
theorem stringOTCount_pos (len : ℕ → ℕ) (κ : ℕ) :
    0 < stringOTCount len κ := by
  grind

/-- Systematic `l`-bit block for branch `b`: prefix `[0, l)` for `false`, suffix `[l + M, 2l + M)`
for `true`. -/
@[expose] def branchHead (b : Bool) (l M : ℕ) (r : List Bool) : List Bool :=
  if b then (r.drop (l + M)).take l else r.take l

/-- Branch-`false` systematic block is the prefix `r.take l`. -/
@[simp, scoped grind =] theorem branchHead_false (l M : ℕ) (r : List Bool) :
    branchHead false l M r = r.take l := rfl

/-- Branch-`true` systematic block is the suffix `(r.drop (l + M)).take l`. -/
@[simp, scoped grind =] theorem branchHead_true (l M : ℕ) (r : List Bool) :
    branchHead true l M r = (r.drop (l + M)).take l := rfl

/-- Shared `M`-bit middle block `[l, l + M)` hashed by `LinearHash.wordHash`. -/
@[expose] def branchMid (l M : ℕ) (r : List Bool) : List Bool :=
  (r.drop l).take M

/-- `l`-bit linear mask `branchHead b l M r ⊕ wordHash l seed (branchMid l M r)`. -/
@[expose] def branchMask (b : Bool) (l M : ℕ) (seed r : List Bool) : List Bool :=
  listXor l [branchHead b l M r, wordHash l seed (branchMid l M r)]

/-- Mask (or unmask) message `m` to width `l` using `branchMask b l M seed r`. -/
@[expose] def maskMsg (b : Bool) (l M : ℕ) (m seed r : List Bool) : List Bool :=
  listXor l [m, branchMask b l M seed r]

/-- `maskMsg` always outputs a bit list of width `l`. -/
@[simp, scoped grind =] theorem length_maskMsg (b : Bool) (l M : ℕ) (m seed r : List Bool) :
    (maskMsg b l M m seed r).length = l :=
  length_listXor l _

/-- Unmasking a masked message recovers its width-`l` normalization `List.ofFn (ofList l m)`. -/
@[simp, scoped grind =] theorem maskMsg_maskMsg (b : Bool) (l M : ℕ) (m seed r : List Bool) :
    maskMsg b l M (maskMsg b l M m seed r) seed r = List.ofFn (ofList l m) := by
  dsimp only [maskMsg]
  rw [listXor_pair_comm l (listXor l [m, branchMask b l M seed r]),
    listXor_pair_comm l m (branchMask b l M seed r), listXor_pair_self_left]

/-! ### Wire, network, and isolated party state types -/

/-- Authenticated `0 → 1` wire message carrying both linear-hash seeds and masked ciphertexts. -/
structure StringOTCipher : Type where
  /-- Linear hash seed `H₀` of width `l * M` for branch `false`. -/
  seed0 : List Bool
  /-- Linear hash seed `H₁` of width `l * M` for branch `true`. -/
  seed1 : List Bool
  /-- Masked ciphertext `c₀` of width `l` for branch `false`. -/
  ct0 : List Bool
  /-- Masked ciphertext `c₁` of width `l` for branch `true`. -/
  ct1 : List Bool
  deriving DecidableEq, Repr

/-- Select the linear-hash seed for branch `b`. -/
@[expose] def StringOTCipher.seed (c : StringOTCipher) (b : Bool) : List Bool :=
  if b then c.seed1 else c.seed0

/-- Branch-`false` seed selector projects `seed0`. -/
@[simp, scoped grind =] theorem StringOTCipher.seed_false (c : StringOTCipher) :
    c.seed false = c.seed0 := rfl

/-- Branch-`true` seed selector projects `seed1`. -/
@[simp, scoped grind =] theorem StringOTCipher.seed_true (c : StringOTCipher) :
    c.seed true = c.seed1 := rfl

/-- Select the masked ciphertext for branch `b`. -/
@[expose] def StringOTCipher.ct (c : StringOTCipher) (b : Bool) : List Bool :=
  if b then c.ct1 else c.ct0

/-- Branch-`false` ciphertext selector projects `ct0`. -/
@[simp, scoped grind =] theorem StringOTCipher.ct_false (c : StringOTCipher) :
    c.ct false = c.ct0 := rfl

/-- Branch-`true` ciphertext selector projects `ct1`. -/
@[simp, scoped grind =] theorem StringOTCipher.ct_true (c : StringOTCipher) :
    c.ct true = c.ct1 := rfl

/-- Outer network queries of `stringOTHybrid`. -/
inductive StringOTNetQ : Type
  /-- Deliver honest sender `0`'s `(H₀, H₁, c₀, c₁)` over the authenticated `0 → 1` channel. -/
  | deliverCipher
  /-- Corrupted sender `0` injects `(H₀, H₁, c₀, c₁)` to honest receiver `1` (`0 ∈ C`). -/
  | corruptCipher (cipher : StringOTCipher)
  /-- Abort before honest receiver `1` obtains output. -/
  | abort
  deriving DecidableEq, Repr

/-- Outer network replies of `stringOTHybrid`. -/
inductive StringOTNetR : Type
  /-- Ciphertext revealed on `deliverCipher` (`none` if sender is corrupted or not ready). -/
  | cipher (c : Option StringOTCipher)
  /-- Acknowledgement reply. -/
  | ack
  deriving DecidableEq, Repr

/-- Result of polling all `N` dynamic `fot Bool` sessions at party `1`. -/
inductive OTPollResult : Type
  /-- Every session `0 ≤ i < N` delivered a bit, collected in order `0, …, N - 1`. -/
  | ready (bits : List Bool)
  /-- At least one session `0 ≤ i < N` returned `some .aborted`. -/
  | aborted
  /-- No session aborted, and at least one session is still pending (`none`). -/
  | pending
  deriving DecidableEq, Repr

/-- Local private state of honest sender `0` (isolated from `StringOTReceiverState`). -/
structure StringOTSenderState : Type where
  /-- Write-once sender message pair normalized to width `len κ`. -/
  msgs : Option (OTMessages (List Bool)) := none
  /-- Random bit-OT mask vectors `(r₀, r₁)` of length `stringOTCount len κ`. -/
  masks : Option (List Bool × List Bool) := none
  /-- Wire ciphertext released on `deliverCipher` (write-once). -/
  sentCipher : Option StringOTCipher := none
  deriving DecidableEq, Repr

/-- Local private state of honest receiver `1` (isolated from `StringOTSenderState`). -/
structure StringOTReceiverState : Type where
  /-- Write-once receiver choice bit `b`. -/
  choice : Option Bool := none
  /-- Wire ciphertext received on the `0 → 1` channel (write-once). -/
  recvCipher : Option StringOTCipher := none
  /-- Sticky explicit abort flag (set only before output becomes deliverable). -/
  aborted : Bool := false
  deriving DecidableEq, Repr

/-- Combined state of `stringOTHybrid`, pairing disjoint sender and receiver states. -/
structure StringOTState : Type where
  /-- Private state of honest sender `0`. -/
  sender : StringOTSenderState := {}
  /-- Private state of honest receiver `1`. -/
  receiver : StringOTReceiverState := {}
  deriving DecidableEq, Repr

/-! ### Dynamic bit-OT subroutine loops -/

/-- Dynamic subroutine party-port specification for `fot Bool` sessions indexed by `ℕ`. -/
abbrev BitOTDynSpec : DynSessionCall ℕ 2 (OTInput Bool) → Type :=
  dynPartySpec ℕ 2 (OTInput Bool) (OTOutput Bool)

/-- Feed bit pairs `⟨r₀[i], r₁[i]⟩` into dynamic `fot Bool` sessions `0, …, k - 1` as sender `0`. -/
@[expose] def sendBitOTLoop (r₀ r₁ : List Bool) : ℕ → ProbOracleComp BitOTDynSpec Unit
  | 0 => pure ()
  | k + 1 => do
    sendBitOTLoop r₀ r₁ k
    let _ ← ProbOracleComp.query (spec := BitOTDynSpec)
      ⟨k, 0, .send ⟨r₀.getD k false, r₁.getD k false⟩⟩
    return ()

/-- Submit choice bit `b` to dynamic `fot Bool` sessions `0, …, k - 1` as receiver `1`. -/
@[expose] def chooseBitOTLoop (b : Bool) : ℕ → ProbOracleComp BitOTDynSpec Unit
  | 0 => pure ()
  | k + 1 => do
    chooseBitOTLoop b k
    let _ ← ProbOracleComp.query (spec := BitOTDynSpec) ⟨k, 1, .choose b⟩
    return ()

/-- Poll dynamic `fot Bool` sessions `0, …, k - 1` as receiver `1`, giving `.aborted` priority over
`.pending` and collecting delivered bits in index order. -/
@[expose] def pollBitOTLoop : ℕ → ProbOracleComp BitOTDynSpec OTPollResult
  | 0 => pure (.ready [])
  | k + 1 => do
    let acc ← pollBitOTLoop k
    let o ← ProbOracleComp.query (spec := BitOTDynSpec) ⟨k, 1, .query⟩
    return match acc, o with
      | .aborted, _ => .aborted
      | _, some .aborted => .aborted
      | .ready bits, some (.delivered bit) => .ready (bits ++ [bit])
      | _, _ => .pending

/-- Zero-iteration `sendBitOTLoop` is `pure ()`. -/
@[simp, scoped grind =] theorem sendBitOTLoop_zero (r₀ r₁ : List Bool) :
    sendBitOTLoop r₀ r₁ 0 = pure () := rfl

/-- Zero-iteration `chooseBitOTLoop` is `pure ()`. -/
@[simp, scoped grind =] theorem chooseBitOTLoop_zero (b : Bool) :
    chooseBitOTLoop b 0 = pure () := rfl

/-- Zero-iteration `pollBitOTLoop` returns `.ready []`. -/
@[simp, scoped grind =] theorem pollBitOTLoop_zero :
    pollBitOTLoop 0 = pure (.ready []) := rfl

private theorem sendBitOTLoop_isQueryBounded (r₀ r₁ : List Bool) :
    ∀ k, OracleComp.IsQueryBounded (sendBitOTLoop r₀ r₁ k) k
  | 0 => OracleComp.IsCostBounded.pure _ 0
  | k + 1 => (sendBitOTLoop_isQueryBounded r₀ r₁ k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind_pure

private theorem chooseBitOTLoop_isQueryBounded (b : Bool) :
    ∀ k, OracleComp.IsQueryBounded (chooseBitOTLoop b k) k
  | 0 => OracleComp.IsCostBounded.pure _ 0
  | k + 1 => (chooseBitOTLoop_isQueryBounded b k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind_pure

private theorem pollBitOTLoop_isQueryBounded : ∀ k, OracleComp.IsQueryBounded (pollBitOTLoop k) k
  | 0 => OracleComp.IsCostBounded.pure _ 0
  | k + 1 => (pollBitOTLoop_isQueryBounded k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind_pure

/-! ### Hybrid protocol `stringOTHybrid` and composed protocol `stringOTProtocol` -/

/-- Dynamic-SID `fot Bool`-hybrid protocol implementing fixed-length string 1-out-of-2 OT for
length schedule `len : ℕ → ℕ`. Honest sender and receiver states are strictly isolated. -/
@[expose] def stringOTHybrid (len : ℕ → ℕ) :
    DynHybridProtocol ℕ 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTNetQ StringOTNetR (OTInput Bool) (OTOutput Bool) :=
  fun κ C =>
    let l := len κ
    let M := stringOTHashInput len κ
    let N := stringOTCount len κ
    { State := StringOTState
      init := pure {}
      handle q s :=
        match q with
        | .inl (i, x) =>
          if i = 0 then
            if (0 : Fin 2) ∈ C then pure (none, s)
            else match x, s.sender.msgs with
              | .send msgs, none => do
                let r0 ← ProbOracleComp.sample (uniformBits N)
                let r1 ← ProbOracleComp.sample (uniformBits N)
                sendBitOTLoop r0 r1 N
                return (none, { s with sender :=
                  { s.sender with msgs := some (fitOTMessages l msgs), masks := some (r0, r1) } })
              | _, _ => pure (none, s)
          else
            if (1 : Fin 2) ∈ C then pure (none, s)
            else match x with
              | .choose b =>
                if s.receiver.choice.isNone then do
                  chooseBitOTLoop b N
                  return (none, { s with receiver := { s.receiver with choice := some b } })
                else pure (none, s)
              | .query =>
                if s.receiver.aborted then pure (some .aborted, s)
                else do
                  match ← pollBitOTLoop N with
                  | .aborted => return (some .aborted, s)
                  | .pending => return (none, s)
                  | .ready bits =>
                    match s.receiver.choice, s.receiver.recvCipher with
                    | some b, some c =>
                      return (some (.delivered (maskMsg b l M (c.ct b) (c.seed b) bits)), s)
                    | _, _ => return (none, s)
              | .send _ => pure (none, s)
        | .inr .deliverCipher =>
          if (0 : Fin 2) ∈ C || s.sender.sentCipher.isSome then pure (.cipher none, s)
          else match s.sender.msgs, s.sender.masks with
            | some msgs, some (r0, r1) => do
              let seed0 ← ProbOracleComp.sample (uniformBits (l * M))
              let seed1 ← ProbOracleComp.sample (uniformBits (l * M))
              let c : StringOTCipher :=
                { seed0, seed1
                  ct0 := maskMsg false l M msgs.m₀ seed0 r0
                  ct1 := maskMsg true l M msgs.m₁ seed1 r1 }
              let sr' :=
                if (1 : Fin 2) ∉ C && !s.receiver.aborted && s.receiver.recvCipher.isNone then
                  { s.receiver with recvCipher := some c }
                else s.receiver
              return (.cipher (some c),
                { sender := { s.sender with sentCipher := some c }, receiver := sr' })
            | _, _ => pure (.cipher none, s)
        | .inr (.corruptCipher c) =>
          if (0 : Fin 2) ∈ C && (1 : Fin 2) ∉ C && !s.receiver.aborted &&
              s.receiver.recvCipher.isNone then
            pure (.ack, { s with receiver := { s.receiver with recvCipher := some c } })
          else pure (.ack, s)
        | .inr .abort =>
          if (1 : Fin 2) ∈ C || s.receiver.aborted then pure (.ack, s)
          else if s.receiver.choice.isSome && s.receiver.recvCipher.isSome then do
            match ← pollBitOTLoop N with
            | .ready _ => return (.ack, s)
            | _ => return (.ack, { s with receiver := { s.receiver with aborted := true } })
          else pure (.ack, { s with receiver := { s.receiver with aborted := true } }) }

/-- Composed fixed-length string OT protocol in the dynamic-SID `fot Bool`-hybrid model. -/
abbrev stringOTProtocol (len : ℕ → ℕ) :=
  composeDyn (stringOTHybrid len) (fot Bool).toProtocol

private theorem isQueryBounded_sample_uniformBits (m : ℕ) :
    OracleComp.IsQueryBounded (ProbOracleComp.sample (spec := BitOTDynSpec) (uniformBits m)) 1 :=
  Machine.isQueryBounded_sample (uniformBits_isQueryBounded m)

private theorem stringOTHybrid_input_isQueryBounded (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : OTInput (List Bool)) (s : StringOTState) :
    OracleComp.IsQueryBounded (((stringOTHybrid len κ C).handle (.inl (i, x))).run s)
      (stringOTCount len κ + 2) := by
  dsimp only [stringOTHybrid, StateT.run]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
    · simp only [h0, ↓reduceIte]
      rcases x with msgs | _ | _ <;> rcases s.sender.msgs with _ | _
      · exact ((isQueryBounded_sample_uniformBits _).bind fun _ =>
          (isQueryBounded_sample_uniformBits _).bind fun _ =>
            (sendBitOTLoop_isQueryBounded _ _ _).bind_pure).mono (by omega)
      all_goals exact OracleComp.IsCostBounded.pure _ _
  · simp only [hi, ↓reduceIte]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
    · simp only [h1, ↓reduceIte]
      rcases x with _ | b | _ <;> dsimp only
      · exact OracleComp.IsCostBounded.pure _ _
      · split_ifs
        · exact ((chooseBitOTLoop_isQueryBounded b _).bind_pure).mono (by omega)
        · exact OracleComp.IsCostBounded.pure _ _
      · split_ifs
        · exact OracleComp.IsCostBounded.pure _ _
        · refine ((pollBitOTLoop_isQueryBounded _).bind_zero_right fun r => ?_).mono (by omega)
          cases r with
          | ready _ => cases s.receiver.choice <;> cases s.receiver.recvCipher <;>
              exact OracleComp.IsCostBounded.pure _ 0
          | aborted | pending => exact OracleComp.IsCostBounded.pure _ 0

private theorem stringOTHybrid_net_isQueryBounded (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : StringOTNetQ) (s : StringOTState) :
    OracleComp.IsQueryBounded (((stringOTHybrid len κ C).handle (.inr nq)).run s)
      (stringOTCount len κ + 2) := by
  cases nq with
  | deliverCipher =>
    dsimp only [stringOTHybrid, StateT.run]
    by_cases hd : ((0 : Fin 2) ∈ C || s.sender.sentCipher.isSome) = true
    · simp only [hd, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      rcases s.sender.msgs with _ | _ <;> rcases s.sender.masks with _ | ⟨_, _⟩
      all_goals first
        | exact OracleComp.IsCostBounded.pure _ _
        | exact ((isQueryBounded_sample_uniformBits _).bind fun _ =>
            (isQueryBounded_sample_uniformBits _).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | corruptCipher _ =>
    dsimp only [stringOTHybrid, StateT.run]
    split_ifs <;> exact OracleComp.IsCostBounded.pure _ _
  | abort =>
    dsimp only [stringOTHybrid, StateT.run]
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ _
    · refine ((pollBitOTLoop_isQueryBounded _).bind_zero_right fun r => ?_).mono (by omega)
      cases r <;> exact OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ _

/-- Call-budget bound for `stringOTHybrid len` when `len κ ≤ pLen.eval κ`. -/
theorem stringOTHybrid_polyBounded {len : ℕ → ℕ} {pLen : Polynomial ℕ}
    (hlen : ∀ κ, len κ ≤ pLen.eval κ) :
    (stringOTHybrid len).PolyBounded (8 * pLen + 3 * Polynomial.X + 5) := by
  intro κ C
  have hN : stringOTCount len κ + 2 ≤ (8 * pLen + 3 * Polynomial.X + 5).eval κ := by
    have hl := hlen κ
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    grind
  refine Machine.IsBounded.mono ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩ hN
  rcases q with ⟨i, x⟩ | nq
  · exact stringOTHybrid_input_isQueryBounded len κ C i x s
  · exact stringOTHybrid_net_isQueryBounded len κ C nq s

/-- Call-budget bound for `stringOTProtocol len` when `len κ ≤ pLen.eval κ`. -/
theorem stringOTProtocol_polyBounded {len : ℕ → ℕ} {pLen : Polynomial ℕ}
    (hlen : ∀ κ, len κ ≤ pLen.eval κ) :
    (stringOTProtocol len).PolyBounded (8 * pLen + 3 * Polynomial.X + 6) :=
  (composeDyn_polyBounded (stringOTHybrid_polyBounded hlen) (fot_polyBounded Bool)).mono fun κ => by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_zero,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    omega

end Cslib.Crypto.Protocols.UC

end

public meta section

/-- Domain simp set for `StringOT` protocol, simulator, and eager-machine stepping equations.
Combined with `uc_norm` (`uc_norm [stringot_simps]`) or `simp only [stringot_simps]`, it normalizes
`StringOT` bit-OT loops, eager router transitions, and ideal-oracle `runWith` steps without
polluting global `@[simp]` or `@[grind]` sets. -/
register_simp_attr stringot_simps

end
