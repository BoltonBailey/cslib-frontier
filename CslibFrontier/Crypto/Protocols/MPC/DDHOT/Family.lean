/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Protocols.MPC.Asymptotic
public import CslibFrontier.Crypto.Protocols.MPC.Composition.ViewEncoding
public import CslibFrontier.Crypto.Protocols.MPC.DDHOT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Fair-coin DDH oblivious transfer as a protocol family, and its reduction to DDH

`Cslib.Crypto.Protocols.MPC.ddhOTProtocolWith` in `CslibFrontier/Crypto/Protocols/MPC/DDHOT.lean`
is a three-message 1-out-of-2 oblivious transfer over a group of prime order, a checked
per-branch-coin variant of the protocol of [BonehShoup2023], Section 23.5.7, Figure 23.17
(p. 1057), parameterized by party coin types, samplers, and exponent projections. Following
Section 23.5.7.2 ("Further assumptions about randomness", Remark 23.5, p. 1059) and [Lindell2017],
Section 4.2, Definition 4.1 (p. 7), this module instantiates the parties' coins as the raw
fair-coin bit strings they actually draw (`sampleExpBits`, width `n + |encNat (F.order d)|`) so
that each party's `PartyView.coins` retains its unreduced bit strings (`DDHOTSenderBitCoins` for
the sender, `List Bool` for the receiver), runs the protocol over a `PrimeOrderGroupFamily` `F` as
`ddhOTProbFamily`, gives the machine encoding `ddhOTEncoding`, and reduces a corrupted receiver to
DDH. `CslibFrontier/Crypto/Protocols/MPC/DDHOT/Simulators.lean` gives PPT simulators across all
static coalitions and proves stand-alone semi-honest security as a step toward Theorem 23.7
(`Cslib.Crypto.PrimeOrderGroupFamily.DDH.ddhOTProbFamily_semiHonestSecure`, #5829, #5293).

`ddhOTEncoding` writes group parameters with `F.encDesc` and group elements as `F.encode d` words.
The sender's input is the pair of words of its two messages and the receiver's input is its choice
bit; the sender's output `()` is the empty word and the receiver's output is the word of its
message. A corrupted party's view is written as its view words (`ddhOTSenderViewWords`,
`ddhOTReceiverViewWords`): the group elements as `F.encode d` words and the party's raw coin bit
strings verbatim (`encBits`). The words determine the view (`ddhOTSenderViewWords_injective`,
`ddhOTReceiverViewWords_injective`).

**Proof of the reduction.** Against a corrupted receiver (`{1}`), `ddhOTReceiverToDDHDistinguisher`
turns an environment `Z` into a DDH distinguisher: it runs `Z`'s input choice, draws the receiver's
raw coin bit string `bBits` from `sampleExpBits` (identical to the real receiver's coin draw, with
zero statistical loss on `PartyView.coins`) together with two chosen-branch bit strings `rBits,
sBits`, and embeds the DDH triple into the unchosen branch via `ddhOTReductionWithCoinsOf`. In the
real game, the honest sender's five bit strings enter the receiver's view only through their
`ZMod (F.order d)` residues, so replacing them with exact uniform exponents costs at most
`5 / 2 ^ n` (`advantage_bind_sampleDDHOTSenderBitCoins_le`), after which the hybrid real and ideal
games equal the real and random DDH experiments of the exact-branch reduction
(`real_receiver_eq_ddhRealExperiment_of`, `ideal_receiver_eq_ddhRandomExperiment_of`). The two
chosen-branch draws in `ddhOTReceiverToDDHDistinguisher` cost at most `2 / 2 ^ n` in each DDH
world, giving `advantage_ddhOTReceiverGame_le` (`≤ ddhAdv + 9 / 2 ^ n`).
`isPPT_ddhOTReceiverToDDHDistinguisher` proves that the reduction is uniform strict PPT whenever
`Z` is.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.DDHOTSenderBitCoins`,
  `Cslib.Crypto.Protocols.MPC.encDDHOTSenderBitCoins`, and
  `Cslib.Crypto.Protocols.MPC.DDHOTSenderBitCoins.toSenderCoins`: the sender's five raw fair-coin
  bit strings, their encoding, and their projection to `DDHOTSenderCoins q`.
* `Cslib.Crypto.Protocols.MPC.DDHOTSenderViewWords`,
  `Cslib.Crypto.Protocols.MPC.DDHOTReceiverViewWords`, their encodings, and
  `Cslib.Crypto.Protocols.MPC.DDHOTViewWords`: a party's view as words, preserving raw coin bit
  strings.
* `Cslib.Crypto.Protocols.MPC.ddhOTMessageEncodings`,
  `Cslib.Crypto.Protocols.MPC.ddhOTSlotCoinsEnc`: plain-model schedule message encodings and
  per-slot coin encodings for `ddhOTProbProtocol`.
* `Cslib.Crypto.PrimeOrderGroupFamily.sampleExpBits`,
  `Cslib.Crypto.PrimeOrderGroupFamily.sampleDDHOTSenderBitCoins`,
  `Cslib.Crypto.PrimeOrderGroupFamily.condSampleExpBits`: raw fair-coin bit-string samplers for
  one exponent, for the sender's five exponents, and for conditional fiber disintegration given a
  `ZMod (F.order d)` residue.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTProbProtocol`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTProbFamily`: the fair-coin DDH OT protocol with raw
  bit-string coins and its `ProtocolFamily` over `F`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTSenderViewWords`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTReceiverViewWords`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTEncoding`: view-word maps and machine encoding of
  `ddhOTProbFamily`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTReceiverToDDHDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTCondReceiverDistinguisher`: the reduction to DDH and its
  conditional bit-string lifting wrapper for `ddhOTReduction`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_sampleExpBits`,
  `Cslib.Crypto.PrimeOrderGroupFamily.eval_map_binaryValue_sampleExpBits`,
  `Cslib.Crypto.PrimeOrderGroupFamily.bind_sampleExp_condSampleExpBits`,
  `Cslib.Crypto.PrimeOrderGroupFamily.eval_ddhOTReduction_condReceiver_eq`,
  `Cslib.Crypto.PrimeOrderGroupFamily.eval_ddhOTReceiverToDDHDistinguisher_eq_ddhOTReduction`:
  `sampleExpBits` is uniform strict PPT, its `ZMod (F.order d)` residue law matches `sampleExp`,
  `condSampleExpBits` disintegrates it exactly over `ZMod (F.order d)`, and
  `ddhOTReceiverToDDHDistinguisher` equals `ddhOTReduction` pointwise across every DDH triple for
  every `d ∈ (setup n).support`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTSenderViewWords_injective`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTReceiverViewWords_injective`: the words determine the
  view, including the unreduced coin bit strings.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_ddhOTReceiverGame_le`: against a corrupted receiver
  and the exact-sender-mask simulator `ddhOTReceiverSimOf`, every environment's advantage is at
  most the DDH advantage of `ddhOTReceiverToDDHDistinguisher setup Z` plus `9 / 2 ^ n`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_ddhOTReceiverToDDHDistinguisher`: the reduction is
  uniform strict PPT.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_ddhOTReduction`: direct uniform strict-PPT certificate
  for `ddhOTReduction` at exponent law `Nat.cast <$> F.sampleExp n d` with
  `F.ddhOTCondReceiverDistinguisher` across the setup support.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 23.5.7 (Figure 23.17, p. 1057; Remark 23.5, p. 1059).
* [Y. Lindell, *How To Simulate It – A Tutorial on the Simulation Proof Technique*, ECCC
  TR17-112][Lindell2017], Section 4.2 (Definition 4.1, p. 7).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Turing.MultiTapeTM

/-! ### Raw fair-coin bit strings and views as words -/

/-- Raw fair-coin bit strings drawn by the sender in `ddhOTProbProtocol`: one bit string for the
Round 1 exponent `a` and two per branch for Round 3 encryption ([BonehShoup2023], Section 23.5.7.2,
"Further assumptions about randomness", p. 1059). -/
structure DDHOTSenderBitCoins where
  /-- Raw bit string from which the Round 1 exponent `a` is derived. -/
  exponentBits : List Bool
  /-- Raw bit string from which branch `0` coin `r₀` is derived. -/
  coinR₀Bits : List Bool
  /-- Raw bit string from which branch `0` coin `s₀` is derived. -/
  coinS₀Bits : List Bool
  /-- Raw bit string from which branch `1` coin `r₁` is derived. -/
  coinR₁Bits : List Bool
  /-- Raw bit string from which branch `1` coin `s₁` is derived. -/
  coinS₁Bits : List Bool

/-- The encoding of the sender's raw coins in the fair-coin DDH transfer: its five bit strings in
turn, all but the last framed. -/
enc_structure encDDHOTSenderBitCoins : DDHOTSenderBitCoins where
  exponentBits : encBits, coinR₀Bits : encBits, coinS₀Bits : encBits, coinR₁Bits : encBits,
  coinS₁Bits : encBits

/-- Project the sender's five raw bit strings into `DDHOTSenderCoins q` by interpreting each bit
string as a binary natural number modulo `q`. -/
@[expose] def DDHOTSenderBitCoins.toSenderCoins (q : ℕ) (c : DDHOTSenderBitCoins) :
    DDHOTSenderCoins q where
  exponent := (BitString.binaryValue c.exponentBits : ZMod q)
  coinR₀ := (BitString.binaryValue c.coinR₀Bits : ZMod q)
  coinS₀ := (BitString.binaryValue c.coinS₀Bits : ZMod q)
  coinR₁ := (BitString.binaryValue c.coinR₁Bits : ZMod q)
  coinS₁ := (BitString.binaryValue c.coinS₁Bits : ZMod q)

/-- The words of a corrupted sender's view in `ddhOTProbProtocol`: its two messages, its five raw
fair-coin bit strings, and the two branch keys of the receiver's Round 2 message. -/
structure DDHOTSenderViewWords where
  /-- The word of the message `m₀`. -/
  message₀ : List Bool
  /-- The word of the message `m₁`. -/
  message₁ : List Bool
  /-- The raw bit string from which the Round 1 exponent `a` is derived. -/
  exponentBits : List Bool
  /-- The raw bit string from which branch `0` coin `r₀` is derived. -/
  coinR₀Bits : List Bool
  /-- The raw bit string from which branch `0` coin `s₀` is derived. -/
  coinS₀Bits : List Bool
  /-- The raw bit string from which branch `1` coin `r₁` is derived. -/
  coinR₁Bits : List Bool
  /-- The raw bit string from which branch `1` coin `s₁` is derived. -/
  coinS₁Bits : List Bool
  /-- The word of the branch key `w₀`. -/
  branchKey₀ : List Bool
  /-- The word of the branch key `w₁`. -/
  branchKey₁ : List Bool

/-- The encoding of a sender's view words: each field in turn, all but the last framed. -/
enc_structure encDDHOTSenderViewWords : DDHOTSenderViewWords where
  message₀ : encBits, message₁ : encBits, exponentBits : encBits, coinR₀Bits : encBits,
  coinS₀Bits : encBits, coinR₁Bits : encBits, coinS₁Bits : encBits, branchKey₀ : encBits,
  branchKey₁ : encBits

/-- The words of a corrupted receiver's view in `ddhOTProbProtocol`: its choice bit, its raw
fair-coin bit string, the sender's first message, and the two components of each branch ciphertext
of the sender's reply. -/
structure DDHOTReceiverViewWords where
  /-- The receiver's choice bit `σ`. -/
  choiceBit : Bool
  /-- The receiver's raw fair-coin bit string. -/
  coinBits : List Bool
  /-- The word of the sender's first message `u`. -/
  firstMessage : List Bool
  /-- The word of the first component of the ciphertext of branch `0`. -/
  ephemeral₀ : List Bool
  /-- The word of the second component of the ciphertext of branch `0`. -/
  body₀ : List Bool
  /-- The word of the first component of the ciphertext of branch `1`. -/
  ephemeral₁ : List Bool
  /-- The word of the second component of the ciphertext of branch `1`. -/
  body₁ : List Bool

/-- The encoding of a receiver's view words: each field in turn, all but the last framed. -/
enc_structure encDDHOTReceiverViewWords : DDHOTReceiverViewWords where
  choiceBit : encBool, coinBits : encBits, firstMessage : encBits, ephemeral₀ : encBits,
  body₀ : encBits, ephemeral₁ : encBits, body₁ : encBits

/-- The view words of the two parties of `ddhOTProbProtocol`: `DDHOTSenderViewWords` for the sender
(party `0`) and `DDHOTReceiverViewWords` for the receiver (party `1`). -/
abbrev DDHOTViewWords : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) DDHOTSenderViewWords
    (fun _ => DDHOTReceiverViewWords) i

/-- Plain-model message encodings for `ddhOTSchedule (F.Carrier d)` using `F.encode d`. -/
@[expose] noncomputable def ddhOTMessageEncodings (F : PrimeOrderGroupFamily) (d : F.Desc) :
    (ddhOTSchedule (F.Carrier d)).MessageEncodings :=
  let g : F.Carrier d ↪ List Bool := ⟨F.encode d, F.encode_injective d⟩
  (g, encProd g g, encProd (encProd g g) (encProd g g), ())

/-- Per-slot coin encodings for `ddhOTProbProtocol`: `encDDHOTSenderBitCoins` for slot `0`
(sender) and `encBits` for slot `1` (receiver). -/
@[expose] def ddhOTSlotCoinsEnc :
    (s : Fin 2) → TwoPartyFamily DDHOTSenderBitCoins (List Bool) s ↪ List Bool :=
  Fin.cases
    (motive := fun s => TwoPartyFamily DDHOTSenderBitCoins (List Bool) s ↪ List Bool)
    encDDHOTSenderBitCoins (fun _ => encBits)

end Cslib.Crypto.Protocols.MPC

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Cslib.Crypto.Protocols.MPC
open scoped NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Raw fair-coin bit-string sampling -/

/-- Sample a raw fair-coin bit string of width `n + |encNat (F.order d)|`, the underlying random
bit string from which `sampleExp n d` derives an approximately uniform residue modulo `F.order d`
([BonehShoup2023], Section 23.5.7.2, Remark 23.5, p. 1059). -/
@[expose] noncomputable def sampleExpBits (n : ℕ) (d : F.Desc) : ProbComp (List Bool) :=
  BitString.sampleList (n + (encNat (F.order d)).length)

/-- `sampleExpBits` is uniform strict PPT whenever `n` and `d` are computable in polynomial
time. -/
theorem isPPTOn_sampleExpBits {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn encBits (fun a => F.sampleExpBits (n a) (d a)) := by
  realize_ppt [sampleExpBits]

attribute [local program_certificate] PrimeOrderGroupFamily.isPPTOn_sampleExpBits

/-- Interpreting a `sampleExpBits n d` bit string via `BitString.binaryValue` in `ZMod (F.order d)`
has the exact same residue law as `sampleExp n d`. -/
theorem eval_map_binaryValue_sampleExpBits (n : ℕ) (d : F.Desc) :
    (ProbComp.eval (F.sampleExpBits n d)).map
      (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) =
    (ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)) := by
  simp only [sampleExpBits, sampleExp, ProbComp.sampleModNat, ProbComp.sampleBinaryNat,
    ProbComp.eval_map, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun _ => (ZMod.natCast_mod _ _).symm)

/-- Replacing the `ZMod (F.order d)` residues of `m` independent `sampleExpBits n d` draws by `m`
independent exact uniform draws changes `Game.advantage` by at most `m / 2 ^ n`, via
`PMF.iid_map` and `advantage_bind_iid_sampleExp_le`. -/
private theorem advantage_bind_iid_sampleExpBits_le (n : ℕ) (d : F.Desc) (m : ℕ)
    (k : (Fin m → ZMod (F.order d)) → Game) :
    Game.advantage
      ((PMF.iid (ProbComp.eval (F.sampleExpBits n d)) m).bind fun v =>
        k fun i => (BitString.binaryValue (v i) : ZMod (F.order d)))
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind k) ≤ m / 2 ^ n := by
  have hiid :
      ((PMF.iid (ProbComp.eval (F.sampleExpBits n d)) m).bind fun v =>
        k fun i => (BitString.binaryValue (v i) : ZMod (F.order d))) =
      ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun v =>
        k fun i => (v i : ZMod (F.order d))) := by
    calc _ = ((PMF.iid (ProbComp.eval (F.sampleExpBits n d)) m).map
          (fun v i => (BitString.binaryValue (v i) : ZMod (F.order d)))).bind k :=
            (PMF.bind_map _ _ _).symm
      _ = ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).map
          (fun v i => (v i : ZMod (F.order d)))).bind k := by
            rw [← PMF.iid_map (ProbComp.eval (F.sampleExpBits n d))
              (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) m,
              F.eval_map_binaryValue_sampleExpBits, PMF.iid_map]
      _ = _ := PMF.bind_map _ _ _
  exact hiid ▸ F.advantage_bind_iid_sampleExp_le n d m k

/-- Replacing the `ZMod (F.order d)` residue of one `sampleExpBits n d` draw by an exact uniform
draw changes `Game.advantage` by at most `1 / 2 ^ n`. -/
theorem advantage_bind_sampleExpBits_le (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleExpBits n d)).bind fun bs =>
        k (BitString.binaryValue bs : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind k) ≤ 1 / 2 ^ n := by
  simpa only [PMF.iid, pmf_norm, Fin.cons_zero, Nat.cast_one] using
    F.advantage_bind_iid_sampleExpBits_le n d 1 fun v => k (v 0)

/-- Replacing the `ZMod (F.order d)` residues of two independent `sampleExpBits n d` draws by two
exact uniform draws changes `Game.advantage` by at most `2 / 2 ^ n`. -/
private theorem advantage_bind_sampleExpBits_pair_le (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleExpBits n d)).bind fun rBits =>
        (ProbComp.eval (F.sampleExpBits n d)).bind fun sBits =>
          k (BitString.binaryValue rBits : ZMod (F.order d))
            (BitString.binaryValue sBits : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun s => k r s) ≤ 2 / 2 ^ n := by
  simpa only [PMF.iid, pmf_norm, Fin.cons_zero, Fin.cons_one, Nat.cast_ofNat] using
    F.advantage_bind_iid_sampleExpBits_le n d 2 fun v => k (v 0) (v 1)

/-- Sample the sender's five raw fair-coin bit strings in `ddhOTProbProtocol` via five independent
`sampleExpBits n d` draws. -/
@[expose] noncomputable def sampleDDHOTSenderBitCoins (n : ℕ) (d : F.Desc) :
    ProbComp DDHOTSenderBitCoins := do
  let aBits ← F.sampleExpBits n d
  let r₀Bits ← F.sampleExpBits n d
  let s₀Bits ← F.sampleExpBits n d
  let r₁Bits ← F.sampleExpBits n d
  let s₁Bits ← F.sampleExpBits n d
  return ⟨aBits, r₀Bits, s₀Bits, r₁Bits, s₁Bits⟩

/-- Replacing the five projected `ZMod (F.order d)` residues of `sampleDDHOTSenderBitCoins n d`
with five exact uniform draws (`sampleDDHOTSenderCoins`) changes `Game.advantage` by at most
`5 / 2 ^ n`. -/
theorem advantage_bind_sampleDDHOTSenderBitCoins_le (n : ℕ) (d : F.Desc)
    (k : DDHOTSenderCoins (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleDDHOTSenderBitCoins n d)).bind fun raw₀ =>
        k (raw₀.toSenderCoins (F.order d)))
      ((ProbComp.eval (sampleDDHOTSenderCoins (F.order d))).bind k) ≤ 5 / 2 ^ n := by
  have h := F.advantage_bind_iid_sampleExpBits_le n d 5 fun v => k ⟨v 0, v 1, v 2, v 3, v 4⟩
  simp only [sampleDDHOTSenderBitCoins, DDHOTSenderBitCoins.toSenderCoins, sampleDDHOTSenderCoins,
    sampleDDHOTSenderCoinsWith, PMF.iid, ProbComp.eval_uniform, pmf_norm, Nat.cast_ofNat] at h ⊢
  exact h

/-! ### The fair-coin protocol family and its encoding -/

/-- Fair-coin three-message DDH 1-out-of-2 Oblivious Transfer protocol over `F.Carrier d` at
security parameter `n`, with raw fair-coin bit strings (`DDHOTSenderBitCoins` and `List Bool`)
stored unreduced in `PartyView.coins` ([BonehShoup2023], Section 23.5.7.2, Remark 23.5, p. 1059). -/
@[expose] noncomputable def ddhOTProbProtocol (n : ℕ) (d : F.Desc) :
    Protocol 2 noOracleSpec (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) :=
  ddhOTProtocolWith (F.generator d) (F.order d)
    (F.sampleDDHOTSenderBitCoins n d) (F.sampleExpBits n d)
    (DDHOTSenderBitCoins.toSenderCoins (F.order d))
    (fun bs => (BitString.binaryValue bs : ZMod (F.order d)))

/-- `ddhOTProbProtocol` over the groups of `F` as a `ProtocolFamily`: at security parameter `n` and
public parameters `d`, both parties draw raw fair-coin bit strings via `sampleExpBits n d` and
retain those bit strings in `PartyView.coins`. -/
noncomputable abbrev ddhOTProbFamily : ProtocolFamily 2 where
  Desc := F.Desc
  spec _ _ := noOracleSpec
  sc _ d := ddhOTSchedule (F.Carrier d)
  In _ d := OTIn (F.Carrier d)
  Coins _ _ := TwoPartyFamily DDHOTSenderBitCoins (List Bool)
  Out _ d := OTOut (F.Carrier d)
  protocol := F.ddhOTProbProtocol

/-- The words of a sender's view in `ddhOTProbProtocol` over `F.Carrier d`: the messages and branch
keys as `F.encode d` words, and the five raw coin bit strings verbatim. -/
@[expose] def ddhOTSenderViewWords (d : F.Desc)
    (view : PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
      (ddhOTSchedule (F.Carrier d)) 0) : DDHOTSenderViewWords :=
  let (m₀, m₁) := view.input
  let c := view.coins
  let (_, w, _) := view.received
  let (w₀, w₁) := w rfl
  ⟨F.encode d m₀, F.encode d m₁, c.exponentBits, c.coinR₀Bits, c.coinS₀Bits, c.coinR₁Bits,
    c.coinS₁Bits, F.encode d w₀, F.encode d w₁⟩

/-- The words of a receiver's view in `ddhOTProbProtocol` over `F.Carrier d`: the choice bit, the
raw coin bit string verbatim, and the received group elements as `F.encode d` words. -/
@[expose] def ddhOTReceiverViewWords (d : F.Desc)
    (view : PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
      (ddhOTSchedule (F.Carrier d)) 1) : DDHOTReceiverViewWords :=
  let (u, _, reply, _) := view.received
  let ((e₀, c₀), (e₁, c₁)) := reply rfl
  ⟨view.input, view.coins, F.encode d (u rfl), F.encode d e₀, F.encode d c₀, F.encode d e₁,
    F.encode d c₁⟩

/-- The words determine a sender's view, including its five unreduced coin bit strings. -/
theorem ddhOTSenderViewWords_injective (d : F.Desc) :
    Function.Injective (F.ddhOTSenderViewWords d) := by
  rintro ⟨⟨m₀, m₁⟩, ⟨a, r₀, s₀, r₁, s₁⟩, ⟨u, w, reply, ⟨⟩⟩⟩
    ⟨⟨m₀', m₁'⟩, ⟨a', r₀', s₀', r₁', s₁'⟩, ⟨u', w', reply', ⟨⟩⟩⟩ h
  rcases DDHOTSenderViewWords.mk.inj h with ⟨hm₀, hm₁, rfl, rfl, rfl, rfl, rfl, hw₀, hw₁⟩
  refine PartyView.ext (Prod.ext (F.encode_injective d hm₀) (F.encode_injective d hm₁)) rfl
    (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _) (Prod.ext ?_
      (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _) rfl)))
  exact Round.received_message_ext fun _ =>
    Prod.ext (F.encode_injective d hw₀) (F.encode_injective d hw₁)

/-- The words determine a receiver's view, including its unreduced coin bit string. -/
theorem ddhOTReceiverViewWords_injective (d : F.Desc) :
    Function.Injective (F.ddhOTReceiverViewWords d) := by
  rintro ⟨σ, bBits, ⟨u, w, reply, ⟨⟩⟩⟩ ⟨σ', bBits', ⟨u', w', reply', ⟨⟩⟩⟩ h
  injection h with hσ hb hu he₀ hc₀ he₁ hc₁
  refine PartyView.ext hσ hb
    (Prod.ext (Round.received_message_ext fun _ => F.encode_injective d hu)
      (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _) (Prod.ext ?_ rfl)))
  exact Round.received_message_ext fun _ =>
    Prod.ext (Prod.ext (F.encode_injective d he₀) (F.encode_injective d hc₀))
      (Prod.ext (F.encode_injective d he₁) (F.encode_injective d hc₁))

/-- The encoding of `ddhOTProbFamily` for machines. Group parameters are written with `F.encDesc`.
The sender's input `(m₀, m₁)` is the pair of words `(F.encode d m₀, F.encode d m₁)`
(`encProd encBits encBits`) and the receiver's input is its choice bit (`encBool`). The sender's
output `()` is the empty word (`encUnit`) and the receiver's output `m_σ` is the word
`F.encode d m_σ`. Each party's view is its view words (`ddhOTSenderViewWords`,
`ddhOTReceiverViewWords`, preserving the raw coin bit strings), encoded by
`encDDHOTSenderViewWords` and `encDDHOTReceiverViewWords`. -/
@[expose] noncomputable def ddhOTEncoding : F.ddhOTProbFamily.Encoding where
  desc := F.encDesc
  input :=
    { Rep := OTIn (List Bool)
      enc := fun i => Fin.cases (motive := fun i => OTIn (List Bool) i ↪ List Bool)
        (encProd encBits encBits) (fun _ => encBool) i
      rep := fun _ d i => Fin.cases (motive := fun i => OTIn (F.Carrier d) i ↪ OTIn (List Bool) i)
        ⟨Prod.map (F.encode d) (F.encode d), (F.encode_injective d).prodMap (F.encode_injective d)⟩
        (fun _ => Function.Embedding.refl Bool) i }
  output :=
    { Rep := OTOut (List Bool)
      enc := fun i => Fin.cases (motive := fun i => OTOut (List Bool) i ↪ List Bool) encUnit
        (fun _ => encBits) i
      rep := fun _ d i =>
        Fin.cases (motive := fun i => OTOut (F.Carrier d) i ↪ OTOut (List Bool) i)
          (Function.Embedding.refl Unit) (fun _ => ⟨F.encode d, F.encode_injective d⟩) i }
  view :=
    { Rep := DDHOTViewWords
      enc := fun i => Fin.cases (motive := fun i => DDHOTViewWords i ↪ List Bool)
        encDDHOTSenderViewWords (fun _ => encDDHOTReceiverViewWords) i
      rep := fun _ d i => Fin.cases (motive := fun i =>
          PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
            (ddhOTSchedule (F.Carrier d)) i ↪ DDHOTViewWords i)
        ⟨F.ddhOTSenderViewWords d, F.ddhOTSenderViewWords_injective d⟩
        (Fin.cases (motive := fun j =>
            PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
              (ddhOTSchedule (F.Carrier d)) j.succ ↪ DDHOTViewWords j.succ)
          ⟨F.ddhOTReceiverViewWords d, F.ddhOTReceiverViewWords_injective d⟩
          fun k => k.elim0) i }

/-! ### Corrupted receiver: word-level view helpers and the reduction to DDH -/

/-- The view words that `ddhOTReceiverToDDHDistinguisher` gives the environment, from the DDH
input `x`, the words `m₀, m₁` of the messages, the choice bit `σ` and the raw bit strings
`bBits, rBits, sBits`. `bBits` is recorded verbatim in `coinBits`, while scalar multiplications use
`BitString.binaryValue`. -/
def ddhOTReceiverViewWordsOf (x : F.DDHInput) (m₀ m₁ : List Bool) (σ : Bool)
    (bBits rBits sBits : List Bool) : DDHOTReceiverViewWords :=
  let d := x.groupParameters
  let q := F.order d
  let b := BitString.binaryValue bBits
  let r := BitString.binaryValue rBits
  let s := BitString.binaryValue sBits
  let e := (r : ZMod q) • F.generator d + (s : ZMod q) • x.leftPublic
  let chosen := F.encode d ((b : ZMod q) • e)
  let other := F.encode d (x.candidateShared - (b : ZMod q) • x.rightPublic)
  ⟨σ, bBits, F.encode d x.leftPublic, if σ then F.encode d x.rightPublic else F.encode d e,
    F.add (d, if σ then other else chosen, m₀),
    if σ then F.encode d e else F.encode d x.rightPublic,
    F.add (d, if σ then chosen else other, m₁)⟩

/-- The word of the outputs that `ddhOTReceiverToDDHDistinguisher` gives the environment, from the
words `m₀, m₁` of the messages and the choice bit `σ`: the table of the empty word for the sender
and the word of `m_σ` for the receiver. -/
private noncomputable def ddhOTOutputWords (m₀ m₁ : List Bool) (σ : Bool) : List Bool :=
  encPi encBits fun i : Fin 2 =>
    Fin.cases (motive := fun _ => List Bool) [] (fun _ => if σ then m₁ else m₀) i

/-- The words of the guessing-stage input that `ddhOTReceiverToDDHDistinguisher` gives the
environment, laid out as `encGuessInputFields`: the security parameter, the group parameters, the
state, the table of the receiver's view words, and the word of the outputs. -/
noncomputable def ddhOTReceiverGuessWords (x : F.DDHInput) (m₀ m₁ : List Bool) (σ : Bool)
    (state bBits rBits sBits : List Bool) : ℕ × F.Desc × List Bool × List Bool × List Bool :=
  (x.secParam, x.groupParameters, state,
    encPi encBits fun _ : ({1} : Finset (Fin 2)) =>
      encDDHOTReceiverViewWords (F.ddhOTReceiverViewWordsOf x m₀ m₁ σ bBits rBits sBits),
    ddhOTOutputWords m₀ m₁ σ)

private noncomputable def decDDHOTChooseWord (w : List Bool) :
    ((i : Fin 2) → OTIn (List Bool) i) × List Bool :=
  let (tbl, st) := (Decoder.pair (Decoder.pi (Index := Fin 2) Decoder.bits) Decoder.bits).decode w
  (Fin.cases (motive := OTIn (List Bool))
    ((Decoder.pair Decoder.bits Decoder.bits).decode (tbl 0))
    (fun _ => Decoder.bool.decode (tbl 1)), st)

private theorem decDDHOTChooseWord_left
    (p : ((i : Fin 2) → F.ddhOTEncoding.input.Rep i) × List Bool) :
    decDDHOTChooseWord (encProd (encDPi F.ddhOTEncoding.input.enc) encBits p) = p := by
  rcases p with ⟨x, st⟩
  have henc : encProd (encDPi F.ddhOTEncoding.input.enc) encBits (x, st) =
      encProd (encPi encBits) encBits (fun i : Fin 2 => F.ddhOTEncoding.input.enc i (x i), st) := by
    simp only [encProd_apply, encDPi_apply, encBits_apply]
  have hpair := (Decoder.pair (Decoder.pi (Index := Fin 2) Decoder.bits) Decoder.bits).decode_enc
    (fun i : Fin 2 => F.ddhOTEncoding.input.enc i (x i), st)
  simp only [decDDHOTChooseWord, henc, hpair]
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i
  · exact (Decoder.pair Decoder.bits Decoder.bits).decode_enc (x 0)
  · exact Decoder.bool.decode_enc (x 1)

private theorem decDDHOTChooseWord_polyTime :
    ComputableInPolyTime decDDHOTChooseWord encBits
      (encProd (encDPi F.ddhOTEncoding.input.enc) encBits) := by
  have hdec := (Decoder.pair (Decoder.pi (Index := Fin 2) Decoder.bits)
    Decoder.bits).computableInPolyTime
  have htbl0 : ComputableInPolyTime
      (fun w => (Decoder.pair Decoder.bits Decoder.bits).decode
        (((Decoder.pair (Decoder.pi (Index := Fin 2) Decoder.bits) Decoder.bits).decode w).1 0))
      encBits (encProd encBits encBits) :=
    (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp
      ((ComputableInPolyTime.pi_apply encBits (0 : Fin 2)).comp hdec.fst')
  have htbl1 : ComputableInPolyTime
      (fun w => Decoder.bool.decode (((Decoder.pair (Decoder.pi (Index := Fin 2) Decoder.bits)
        Decoder.bits).decode w).1 1))
      encBits encBool :=
    Decoder.bool.computableInPolyTime.comp
      ((ComputableInPolyTime.pi_apply encBits (1 : Fin 2)).comp hdec.fst')
  refine (ComputableInPolyTime.dpi fun i : Fin 2 => ?_).prod hdec.snd'
  fin_cases i
  · exact htbl0
  · exact htbl1

/-- Off-support word-level fallback for `ddhOTReceiverToDDHDistinguisher`: when `Z` is uniform
strict PPT for `ddhOTEncoding`, runs the factored total word-level stage-1 extension and stage-2
guesser so that one total uniform strict-PPT machine realizes `ddhOTReceiverToDDHDistinguisher`
across all `DDHInput`s; otherwise returns `false`. Never reached under `setup n`. -/
noncomputable def ddhOTReceiverOffSupport (setup : ℕ → PMF F.Desc)
    (Z : Environment F.ddhOTProbFamily setup {1}) : F.DDHDistinguisher :=
  open scoped Classical in
  if hZ : Z.IsPPT F.ddhOTEncoding then
    let W := Classical.choose (hZ.guess.exists_bool_factor (encGuessInput_apply F.ddhOTEncoding))
    let C := Classical.choose (hZ.choose.exists_factor (words := encProd encUnary F.encDesc)
      (toWords := Subtype.val) (fun _ => rfl) F.decDDHOTChooseWord_polyTime
      F.decDDHOTChooseWord_left)
    fun n d u v w => do
      let cw ← C (n, d)
      let bBits ← F.sampleExpBits n d
      let rBits ← F.sampleExpBits n d
      let sBits ← F.sampleExpBits n d
      W (F.ddhOTReceiverGuessWords ⟨⟨n, d, u, v⟩, w⟩ (cw.1 0).1 (cw.1 0).2 (cw.1 1) cw.2
        bBits rBits sBits)
  else fun _ _ _ _ _ => pure false

/-- The DDH distinguisher built from an environment `Z` that corrupts the receiver: given the
security parameter `n`, group parameters `d` and a DDH triple `(u, v, w)`, run `Z.choose`, draw
the receiver's raw coin bit string `bBits` and two chosen-branch bit strings `rBits, sBits` with
`sampleExpBits n d`, and run `ddhOTReductionWithCoinsOf` with `Z.guess`, recording `bBits`
unreduced in the receiver's `PartyView.coins` and embedding `(u, v, w)` into the unchosen
branch. Off `(setup n).support`, falls back to `ddhOTReceiverOffSupport`. -/
@[expose] noncomputable def ddhOTReceiverToDDHDistinguisher
    (setup : ℕ → PMF F.Desc) (Z : Environment F.ddhOTProbFamily setup {1}) :
    F.DDHDistinguisher := fun n d u v w =>
  open scoped Classical in
  if hd : d ∈ (setup n).support then do
    let c ← Z.choose n d hd
    let bBits ← F.sampleExpBits n d
    let rBits ← F.sampleExpBits n d
    let sBits ← F.sampleExpBits n d
    let q := F.order d
    ddhOTReductionWithCoinsOf (C₀ := DDHOTSenderBitCoins) (F.generator d)
      (fun bs : List Bool => (BitString.binaryValue bs : ZMod q))
      c.inputs (Z.guess n d c.state) bBits
      (BitString.binaryValue rBits : ZMod q) (BitString.binaryValue sBits : ZMod q) u v w
  else F.ddhOTReceiverOffSupport setup Z n d u v w

/-- Intermediate reduction that draws the receiver's raw bit string `bBits ← sampleExpBits n d`
(matching the real receiver) and exact uniform chosen-branch exponents `r, s : ZMod (F.order d)`. -/
private noncomputable def ddhOTReceiverToDDHExact (setup : ℕ → PMF F.Desc)
    (Z : Environment F.ddhOTProbFamily setup {1}) :
    F.DDHDistinguisher := fun n d u v w =>
  open scoped Classical in
  if hd : d ∈ (setup n).support then do
    let c ← Z.choose n d hd
    ddhOTReductionOf (C₀ := DDHOTSenderBitCoins) (F.generator d) (F.order d) (F.sampleExpBits n d)
      (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d)))
      c.inputs (Z.guess n d c.state) (ProbComp.uniform (ZMod (F.order d))) u v w
  else pure false

/-- Replacing the honest sender's five bit strings in `ddhOTProbFamily.realGame` at `{1}` with five
exact uniform exponents yields `ddhRealGame` of `ddhOTReceiverToDDHExact`, within `5 / 2 ^ n`. -/
private theorem advantage_realGame_receiver_ddhRealGame_le (setup : ℕ → PMF F.Desc)
    (Z : Environment F.ddhOTProbFamily setup {1}) (n : ℕ) :
    Game.advantage (F.ddhOTProbFamily.realGame (fun _ _ => noOracleWorld) setup {1} Z n)
      (F.ddhRealGame setup (F.ddhOTReceiverToDDHExact setup Z) n) ≤ 5 / 2 ^ n := by
  simp only [ProtocolFamily.realGame, ddhOTProbProtocol, Protocol.realJoint,
    evalWith_ddhOTProtocolWith, ddhRealGame_eq, Game.withSetup, eval_ddhRealExperiment,
    ddhOTReceiverToDDHExact, pmf_norm, Prod.map, id, restrict_singleton]
  peel_binds d
  simp only [d_mem, ↓reduceDIte]
  peel_binds c
  have hrhs := (real_receiver_eq_ddhRealExperiment_of (C₀ := DDHOTSenderBitCoins) (F.generator d)
    (F.order d) (F.sampleExpBits n d)
    (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d)))
    c.inputs (Z.guess n d c.state)).symm
  simp only [eval_ddhRealExperiment, pmf_norm] at hrhs
  rw [hrhs]
  exact F.advantage_bind_sampleDDHOTSenderBitCoins_le n d fun c₀ =>
    (ProbComp.eval (F.sampleExpBits n d)).bind fun bBits =>
      ProbComp.eval (Z.guess n d c.state
        (singletonView (ddhOTReceiverViewWith (c.inputs 1) bBits (c₀.exponent • F.generator d)
          (ddhOTSenderReplyUnchecked (F.generator d) (c.inputs 0) c₀
            (ddhOTReceiverMsg (F.generator d) (c.inputs 1)
              (BitString.binaryValue bBits : ZMod (F.order d))
              (c₀.exponent • F.generator d)))),
          otOutputs c.inputs))

/-- The ideal game against a corrupted receiver with the exact-sender-mask simulator
`ddhOTReceiverSimOf` equals the random DDH game of `ddhOTReceiverToDDHExact`. -/
private theorem idealGame_receiver_eq (setup : ℕ → PMF F.Desc)
    (Z : Environment F.ddhOTProbFamily setup {1}) (n : ℕ) :
    F.ddhOTProbFamily.idealGame (fun _ d => otFunctionality (F.Carrier d)) setup {1}
        (fun n d => ddhOTReceiverSimOf (F.generator d) (F.order d) (F.sampleExpBits n d)
          (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d)))) Z n =
      F.ddhRandomGame setup (F.ddhOTReceiverToDDHExact setup Z) n := by
  simp only [ProtocolFamily.idealGame, ddhRandomGame_eq, Game.withSetup]
  refine Probability.PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
  simp only [hd, ↓reduceDIte, ← ProbComp.eval_bind,
    ideal_receiver_eq_ddhRandomExperiment_of (C₀ := DDHOTSenderBitCoins) (F.generator d)
      (F.order d) (F.smul_generator_surjective d) (F.sampleExpBits n d)
      (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d)))]
  simp only [eval_ddhRandomExperiment, ddhOTReceiverToDDHExact, hd, ↓reduceDIte, ProbComp.eval_bind]
  pmf_swap

/-- On every supported descriptor and triple, `ddhOTReceiverToDDHExact` and
`ddhOTReceiverToDDHDistinguisher` accept with probabilities within `2 / 2 ^ n` (only the two
chosen-branch coins differ; the receiver's raw coin `bBits ← sampleExpBits n d` is drawn
identically in both). -/
private theorem advantage_ddhOTReceiverToDDHExact_le (setup : ℕ → PMF F.Desc)
    (Z : Environment F.ddhOTProbFamily setup {1}) (n : ℕ)
    (d : F.Desc) (hd : d ∈ (setup n).support) (u v w : F.Carrier d) :
    Game.advantage (ProbComp.eval (F.ddhOTReceiverToDDHExact setup Z n d u v w))
      (ProbComp.eval (F.ddhOTReceiverToDDHDistinguisher setup Z n d u v w)) ≤ 2 / 2 ^ n := by
  simp only [ddhOTReceiverToDDHExact, ddhOTReceiverToDDHDistinguisher, ddhOTReductionOf, hd,
    ↓reduceDIte, pmf_norm, ProbComp.eval_uniform]
  peel_binds c bBits
  rw [Game.advantage_comm]
  exact F.advantage_bind_sampleExpBits_pair_le n d fun r s =>
    ProbComp.eval (ddhOTReductionWithCoinsOf (C₀ := DDHOTSenderBitCoins) (F.generator d)
      (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d)))
      c.inputs (Z.guess n d c.state) bBits r s u v w)

/-- Concrete reduction step for a corrupted receiver in `ddhOTProbFamily` against the
exact-sender-mask simulator `ddhOTReceiverSimOf` (which draws the receiver's raw bit string via
`sampleExpBits n d` and the five sender/mask exponents uniformly): every environment's advantage is
at most the DDH advantage of `ddhOTReceiverToDDHDistinguisher setup Z` plus `9 / 2 ^ n`. For the
certified PPT simulator `ddhOTReceiverSimProb`, see `advantage_ddhOTProbReceiverGame_le` in
`CslibFrontier/Crypto/Protocols/MPC/DDHOT/Simulators.lean`. -/
theorem advantage_ddhOTReceiverGame_le (setup : ℕ → PMF F.Desc)
    (Z : Environment F.ddhOTProbFamily setup {1}) (n : ℕ) :
    Game.advantage (F.ddhOTProbFamily.realGame (fun _ _ => noOracleWorld) setup {1} Z n)
        (F.ddhOTProbFamily.idealGame (fun _ d => otFunctionality (F.Carrier d)) setup {1}
          (fun n d => ddhOTReceiverSimOf (F.generator d) (F.order d) (F.sampleExpBits n d)
            (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d)))) Z n) ≤
      Game.advantage (F.ddhRealGame setup (F.ddhOTReceiverToDDHDistinguisher setup Z) n)
        (F.ddhRandomGame setup (F.ddhOTReceiverToDDHDistinguisher setup Z) n) + 9 / 2 ^ n := by
  rw [idealGame_receiver_eq]
  have hreal1 : Game.advantage (F.ddhRealGame setup (F.ddhOTReceiverToDDHExact setup Z) n)
      (F.ddhRealGame setup (F.ddhOTReceiverToDDHDistinguisher setup Z) n) ≤ 2 / 2 ^ n := by
    simp only [ddhRealGame_eq, Game.withSetup, eval_ddhRealExperiment]
    peel_binds d a b
    exact F.advantage_ddhOTReceiverToDDHExact_le setup Z n d d_mem _ _ _
  have hrandom : Game.advantage (F.ddhRandomGame setup (F.ddhOTReceiverToDDHExact setup Z) n)
      (F.ddhRandomGame setup (F.ddhOTReceiverToDDHDistinguisher setup Z) n) ≤ 2 / 2 ^ n := by
    simp only [ddhRandomGame_eq, Game.withSetup, eval_ddhRandomExperiment]
    peel_binds d a b c
    exact F.advantage_ddhOTReceiverToDDHExact_le setup Z n d d_mem _ _ _
  game_trans using [F.advantage_realGame_receiver_ddhRealGame_le setup Z n, hreal1, le_rfl, hrandom]

/-! ### Corrupted receiver: efficiency of the reduction -/

/-- `ddhOTReceiverViewWordsOf` of computed arguments is computed in polynomial time. -/
@[fun_prop]
theorem ddhOTReceiverViewWordsOf_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {x : γ → F.DDHInput} {m₀ m₁ bBits rBits sBits : γ → List Bool} {σ : γ → Bool}
    (hx : ComputableInPolyTime x enc F.encDDHInput)
    (hm₀ : ComputableInPolyTime m₀ enc encBits) (hm₁ : ComputableInPolyTime m₁ enc encBits)
    (hσ : ComputableInPolyTime σ enc encBool)
    (hb : ComputableInPolyTime bBits enc encBits) (hr : ComputableInPolyTime rBits enc encBits)
    (hs : ComputableInPolyTime sBits enc encBits) :
    ComputableInPolyTime
      (fun c => F.ddhOTReceiverViewWordsOf (x c) (m₀ c) (m₁ c) (σ c) (bBits c) (rBits c) (sBits c))
      enc encDDHOTReceiverViewWords := by
  realize_ppt [ddhOTReceiverViewWordsOf]

/-- `ddhOTReceiverViewWordsOf` on encoded group elements equals `ddhOTReceiverViewWords` of the
view constructed by `ddhOTReductionWithCoinsOf`. -/
theorem ddhOTReceiverViewWordsOf_eq (x : F.DDHInput)
    (m₀ m₁ : F.Carrier x.groupParameters) (σ : Bool) (bBits rBits sBits : List Bool) :
    let d := x.groupParameters
    let q := F.order d
    let b : ZMod q := (BitString.binaryValue bBits : ZMod q)
    let r : ZMod q := (BitString.binaryValue rBits : ZMod q)
    let s : ZMod q := (BitString.binaryValue sBits : ZMod q)
    let e := r • F.generator d + s • x.leftPublic
    let c_σ := b • e + if σ then m₁ else m₀
    let c_other := x.candidateShared - b • x.rightPublic + if σ then m₀ else m₁
    let reply := if σ then ((x.rightPublic, c_other), (e, c_σ))
      else ((e, c_σ), (x.rightPublic, c_other))
    F.ddhOTReceiverViewWordsOf x (F.encode d m₀) (F.encode d m₁) σ bBits rBits sBits =
      F.ddhOTReceiverViewWords d
        (ddhOTReceiverViewWith (C₀ := DDHOTSenderBitCoins) σ bBits x.leftPublic reply) := by
  let lhs := F.ddhOTReceiverViewWordsOf x (F.encode _ m₀) (F.encode _ m₁) σ bBits rBits sBits
  cases σ <;> refine congrArg₂ (fun b₀ b₁ => { lhs with body₀ := b₀, body₁ := b₁ }) ?_ ?_ <;>
    exact F.add_encode _ _ _

/-- `ddhOTReceiverGuessWords` of computed arguments is computed in polynomial time. -/
@[fun_prop]
theorem ddhOTReceiverGuessWords_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {x : γ → F.DDHInput} {m₀ m₁ state bBits rBits sBits : γ → List Bool} {σ : γ → Bool}
    (hx : ComputableInPolyTime x enc F.encDDHInput)
    (hm₀ : ComputableInPolyTime m₀ enc encBits) (hm₁ : ComputableInPolyTime m₁ enc encBits)
    (hσ : ComputableInPolyTime σ enc encBool) (hst : ComputableInPolyTime state enc encBits)
    (hb : ComputableInPolyTime bBits enc encBits) (hr : ComputableInPolyTime rBits enc encBits)
    (hs : ComputableInPolyTime sBits enc encBits) :
    ComputableInPolyTime
      (fun c => F.ddhOTReceiverGuessWords (x c) (m₀ c) (m₁ c) (σ c)
        (state c) (bBits c) (rBits c) (sBits c))
      enc (encGuessInputFields F.ddhOTEncoding) := by
  have _ : ComputableInPolyTime (fun c => ddhOTOutputWords (m₀ c) (m₁ c) (σ c)) enc encBits :=
    (ComputableInPolyTime.pi fun i => by
      refine Fin.cases ?_ (fun _ => ?_) i <;>
        simp only [Fin.cases_zero, Fin.cases_succ] <;> realize_ppt).encoding_comp
  realize_ppt [ddhOTReceiverGuessWords, encGuessInputFields]

/-- `ddhOTReceiverGuessWords` on encoded inputs agrees with the flat field tuple of the
`GuessInput` passed by `ddhOTReductionWithCoinsOf`. -/
theorem ddhOTReceiverGuessWords_eq (x : F.DDHInput)
    (xs : (i : Fin 2) → OTIn (F.Carrier x.groupParameters) i)
    (state bBits rBits sBits : List Bool) :
    let d := x.groupParameters
    let q := F.order d
    let b : ZMod q := (BitString.binaryValue bBits : ZMod q)
    let r : ZMod q := (BitString.binaryValue rBits : ZMod q)
    let s : ZMod q := (BitString.binaryValue sBits : ZMod q)
    let σ : Bool := xs 1
    let e := r • F.generator d + s • x.leftPublic
    let c_σ := b • e + if σ then (xs 0).2 else (xs 0).1
    let c_other := x.candidateShared - b • x.rightPublic + if σ then (xs 0).1 else (xs 0).2
    let reply := if σ then ((x.rightPublic, c_other), (e, c_σ))
      else ((e, c_σ), (x.rightPublic, c_other))
    F.ddhOTReceiverGuessWords x (F.encode d (xs 0).1) (F.encode d (xs 0).2) (xs 1)
        state bBits rBits sBits =
      (x.secParam, d, state,
        F.ddhOTEncoding.view.encCoalition x.secParam d {1}
          (singletonView (ddhOTReceiverViewWith (C₀ := DDHOTSenderBitCoins) σ bBits x.leftPublic
            reply)),
        F.ddhOTEncoding.output.encAll x.secParam d (otOutputs xs)) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
  · refine Eq.trans ?_
      (F.ddhOTEncoding.view.encCoalition_singleton x.secParam x.groupParameters 1 _).symm
    exact congrArg (encPi encBits) (funext fun _ =>
      congrArg encDDHOTReceiverViewWords (F.ddhOTReceiverViewWordsOf_eq x (xs 0).1 (xs 0).2 (xs 1)
        bBits rBits sBits))
  · simp only [ddhOTReceiverGuessWords, ddhOTOutputWords, PartyEncoding.encAll,
      Function.Embedding.coeFn_mk, encDPi_apply]
    exact congrArg (encPi encBits) (funext (Fin.cases rfl fun j => by
      obtain rfl := Fin.fin_one_eq_zero j
      simp only [Fin.cases_succ, ddhOTEncoding, otOutputs]
      cases xs 1 <;> rfl))

/-- `F.ddhOTReceiverToDDHDistinguisher setup Z` is uniform strict PPT whenever `Z` is. -/
theorem isPPT_ddhOTReceiverToDDHDistinguisher {setup : ℕ → PMF F.Desc}
    {Z : Environment F.ddhOTProbFamily setup {1}}
    (hZ : Z.IsPPT F.ddhOTEncoding) :
    (F.ddhOTReceiverToDDHDistinguisher setup Z).IsPPT := by
  let hW_ex := hZ.guess.exists_bool_factor (encGuessInput_apply F.ddhOTEncoding)
  let W := Classical.choose hW_ex
  have hW : IsPPTOn (encGuessInputFields F.ddhOTEncoding) encBool W :=
    (Classical.choose_spec hW_ex).1
  have hWeq := (Classical.choose_spec hW_ex).2
  let hC_ex := hZ.choose.exists_factor (words := encProd encUnary F.encDesc)
    (toWords := Subtype.val) (fun _ => rfl) F.decDDHOTChooseWord_polyTime F.decDDHOTChooseWord_left
  let C := Classical.choose hC_ex
  have hC : IsPPTOn (encProd encUnary F.encDesc)
      (encProd (encDPi F.ddhOTEncoding.input.enc) encBits) C :=
    (Classical.choose_spec hC_ex).1
  have hCeq := (Classical.choose_spec hC_ex).2
  have hprog : IsPPTOn F.encDDHInput encBool (fun x => do
      let cw ← C (x.secParam, x.groupParameters)
      let bBits ← F.sampleExpBits x.secParam x.groupParameters
      let rBits ← F.sampleExpBits x.secParam x.groupParameters
      let sBits ← F.sampleExpBits x.secParam x.groupParameters
      W (F.ddhOTReceiverGuessWords x (cw.1 0).1 (cw.1 0).2 (cw.1 1) cw.2 bBits rBits sBits)) := by
    realize_ppt
  refine hprog.congr fun x => ?_
  by_cases hd : x.groupParameters ∈ (setup x.secParam).support
  · dsimp only [C]
    simp only [← hCeq ⟨(x.secParam, x.groupParameters), hd⟩, ddhOTReceiverToDDHDistinguisher, hd,
      ↓reduceDIte, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun c => congrArg (PMF.bind _) (funext fun bBits =>
      congrArg (PMF.bind _) (funext fun rBits => congrArg (PMF.bind _) (funext fun sBits => ?_))))
    exact congrArg ProbComp.eval (Eq.trans
      (congrArg W (F.ddhOTReceiverGuessWords_eq x c.inputs c.state bBits rBits sBits))
      (hWeq ⟨x.secParam, x.groupParameters, c.state, _, _⟩).symm)
  · simp only [ddhOTReceiverToDDHDistinguisher, hd, ↓reduceDIte, ddhOTReceiverOffSupport,
      dite_eq_left hZ]
    rfl

/-! ### Exact disintegration of `sampleExpBits` and equality with `ddhOTReduction` -/

/-- Every residue `b : ZMod (F.order d)` is realized by some `(n + |encNat (F.order d)|)`-bit
string under `BitString.binaryValue`. -/
private theorem binaryValue_ofFn_surjective (n : ℕ) (d : F.Desc) :
    Function.Surjective fun bs : Fin (n + (encNat (F.order d)).length) → Bool =>
      (BitString.binaryValue (List.ofFn bs) : ZMod (F.order d)) := by
  intro b
  have hmem : b.val ∈ (ProbComp.eval (F.sampleExp n d)).support :=
    F.mem_support_sampleExp_of_lt n d b.val_lt
  have hmemZ : b ∈ ((ProbComp.eval (F.sampleExp n d)).map
      (Nat.cast : ℕ → ZMod (F.order d))).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨b.val, hmem, ZMod.natCast_zmod_val b⟩
  rw [← F.eval_map_binaryValue_sampleExpBits n d, sampleExpBits, BitString.eval_sampleList,
    BitString.uniformList, PMF.map_comp, PMF.mem_support_map_iff] at hmemZ
  rcases hmemZ with ⟨bs, _, hbs⟩
  exact ⟨bs, hbs⟩

/-- Conditional fair-coin bit-string sampler given a residue `b : ZMod (F.order d)`: draws
uniformly from the nonempty fiber of `(n + |encNat (F.order d)|)`-bit strings reducing to `b`
modulo `F.order d`. -/
noncomputable def condSampleExpBits (n : ℕ) (d : F.Desc) (b : ZMod (F.order d)) :
    ProbComp (List Bool) :=
  haveI : Nonempty { bs : Fin (n + (encNat (F.order d)).length) → Bool //
      (BitString.binaryValue (List.ofFn bs) : ZMod (F.order d)) = b } :=
    let ⟨bs, hbs⟩ := F.binaryValue_ofFn_surjective n d b
    ⟨⟨bs, hbs⟩⟩
  (fun x => List.ofFn x.val) <$>
    ProbComp.uniform { bs : Fin (n + (encNat (F.order d)).length) → Bool //
      (BitString.binaryValue (List.ofFn bs) : ZMod (F.order d)) = b }

/-- Every bit string in the support of `F.condSampleExpBits n d b` reduces to `b` modulo
`F.order d`. -/
theorem mem_support_condSampleExpBits (n : ℕ) (d : F.Desc) (b : ZMod (F.order d))
    {bs : List Bool} (hbs : bs ∈ (ProbComp.eval (F.condSampleExpBits n d b)).support) :
    (BitString.binaryValue bs : ZMod (F.order d)) = b := by
  simp only [condSampleExpBits, ProbComp.eval_map, PMF.mem_support_map_iff] at hbs
  rcases hbs with ⟨⟨_, h⟩, _, rfl⟩
  exact h

/-- Exact disintegration of `sampleExpBits n d` over its `ZMod (F.order d)` residue law
`(Nat.cast <$> F.sampleExp n d)`. -/
theorem bind_sampleExp_condSampleExpBits {α : Type} (n : ℕ) (d : F.Desc)
    (f : List Bool → ZMod (F.order d) → PMF α) :
    (ProbComp.eval ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d)).bind
      (fun b => (ProbComp.eval (F.condSampleExpBits n d b)).bind fun bs => f bs b) =
    (ProbComp.eval (F.sampleExpBits n d)).bind fun bs =>
      f bs (BitString.binaryValue bs : ZMod (F.order d)) := by
  let π : (Fin (n + (encNat (F.order d)).length) → Bool) → ZMod (F.order d) :=
    fun bs => (BitString.binaryValue (List.ofFn bs) : ZMod (F.order d))
  let joint := (PMF.uniformOfFintype _).map fun bs => (π bs, bs)
  have hcond (b : ZMod (F.order d)) :
      ProbComp.eval (F.condSampleExpBits n d b) =
        (Cslib.Probability.PMF.conditionalSnd joint b).map List.ofFn := by
    have : Nonempty { bs // π bs = b } :=
      let ⟨bs, hbs⟩ := F.binaryValue_ofFn_surjective n d b
      ⟨⟨bs, hbs⟩⟩
    rw [Cslib.Probability.PMF.conditionalSnd_uniform_map π b]
    simp only [condSampleExpBits, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
    congr 2
    exact Subsingleton.elim _ _
  have hjoint := congrArg (·.bind fun p => f (List.ofFn p.2) p.1)
    (Cslib.Probability.PMF.bind_conditionalSnd joint)
  rw [ProbComp.eval_map, ← F.eval_map_binaryValue_sampleExpBits n d, sampleExpBits,
    BitString.eval_sampleList, BitString.uniformList, PMF.map_comp, PMF.bind_map]
  simpa only [hcond, joint, PMF.map_comp, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    using hjoint

/-- Lift a raw-bit-coin receiver distinguisher of `ddhOTProbProtocol` to a `ZMod q`-coin
distinguisher of `ddhOTReduction` by conditionally sampling the receiver's raw bit string
`bBits ← F.condSampleExpBits n d b` given `b : ZMod (F.order d)`. -/
@[expose] noncomputable def ddhOTCondReceiverDistinguisher (n : ℕ) (d : F.Desc)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (ddhOTSchedule (F.Carrier d)) i) ×
      ((i : Fin 2) → OTOut (F.Carrier d) i) → ProbComp Bool) :
    ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn (F.Carrier d)) (DDHOTCoins (F.order d))
          (ddhOTSchedule (F.Carrier d)) i) ×
      ((i : Fin 2) → OTOut (F.Carrier d) i) → ProbComp Bool :=
  fun r => do
    let v := r.1 ⟨1, Finset.mem_singleton_self 1⟩
    let bBits ← F.condSampleExpBits n d v.coins
    D (singletonView ⟨v.input, bBits, v.received⟩, r.2)

/-- Exact pointwise distributional equality linking `F.ddhOTProbReduction` to `ddhOTReduction`
at exponent law `(Nat.cast <$> F.sampleExp n d)` across every DDH triple `(u, v, w)`. -/
theorem eval_ddhOTReduction_condReceiver_eq (n : ℕ) (d : F.Desc)
    (x : (i : Fin 2) → OTIn (F.Carrier d) i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (ddhOTSchedule (F.Carrier d)) i) ×
      ((i : Fin 2) → OTOut (F.Carrier d) i) → ProbComp Bool)
    (u v w : F.Carrier d) :
    ProbComp.eval (ddhOTReduction (F.generator d) (F.order d) x
        (F.ddhOTCondReceiverDistinguisher n d D)
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) u v w) =
      (ProbComp.eval (F.sampleExpBits n d)).bind fun bBits =>
        (ProbComp.eval (F.sampleExpBits n d)).bind fun rBits =>
          (ProbComp.eval (F.sampleExpBits n d)).bind fun sBits =>
            ProbComp.eval (ddhOTReductionWithCoinsOf (C₀ := DDHOTSenderBitCoins) (F.generator d)
              (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) x D bBits
              (BitString.binaryValue rBits : ZMod (F.order d))
              (BitString.binaryValue sBits : ZMod (F.order d)) u v w) := by
  have hstep (b r s : ZMod (F.order d)) :
      ProbComp.eval (ddhOTReductionWithCoinsOf (F.generator d) id x
          (F.ddhOTCondReceiverDistinguisher n d D) b r s u v w) =
        (ProbComp.eval (F.condSampleExpBits n d b)).bind fun bBits =>
          ProbComp.eval (ddhOTReductionWithCoinsOf (C₀ := DDHOTSenderBitCoins) (F.generator d)
            (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d)))
            x D bBits r s u v w) := by
    simp only [ddhOTReductionWithCoinsOf, ddhOTCondReceiverDistinguisher, ProbComp.eval_bind]
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun bBits hb => by
      simp only [F.mem_support_condSampleExpBits n d b hb, id]
      rfl
  have hdis (f : List Bool → PMF Bool) :
      (ProbComp.eval (F.sampleExpBits n d)).bind f =
        (ProbComp.eval ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d)).bind fun b =>
          (ProbComp.eval (F.condSampleExpBits n d b)).bind f :=
    (F.bind_sampleExp_condSampleExpBits n d fun bs _ => f bs).symm
  simp only [ddhOTReduction, ddhOTReductionOf, ProbComp.eval_bind, hstep]
  conv_lhs =>
    enter [2, b]
    simp only [ProbComp.eval_map, ← F.eval_map_binaryValue_sampleExpBits n d, PMF.bind_map,
      Function.comp_def]
  conv_rhs => rw [hdis]
  pmf_swap

/-- Exact pointwise distributional equality linking `F.ddhOTReceiverToDDHDistinguisher setup Z`
to `ddhOTReduction` at exponent law `(Nat.cast <$> F.sampleExp n d)` across every supported
descriptor `d ∈ (setup n).support` and DDH triple `(u, v, w)`. -/
theorem eval_ddhOTReceiverToDDHDistinguisher_eq_ddhOTReduction {setup : ℕ → PMF F.Desc}
    (Z : Environment F.ddhOTProbFamily setup {1}) (n : ℕ) (d : F.Desc) (hd : d ∈ (setup n).support)
    (u v w : F.Carrier d) :
    ProbComp.eval (F.ddhOTReceiverToDDHDistinguisher setup Z n d u v w) =
      (ProbComp.eval (Z.choose n d hd)).bind fun c =>
        ProbComp.eval (ddhOTReduction (F.generator d) (F.order d) c.inputs
          (F.ddhOTCondReceiverDistinguisher n d (Z.guess n d c.state))
          ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) u v w) := by
  simp only [ddhOTReceiverToDDHDistinguisher, hd, ↓reduceDIte, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun c => ?_)
  exact (F.eval_ddhOTReduction_condReceiver_eq n d c.inputs (Z.guess n d c.state) u v w).symm

/-- Direct uniform strict-PPT certificate for `ddhOTReduction` composed with `Z.choose`,
`F.ddhOTCondReceiverDistinguisher`, and the exponent law `Nat.cast <$> F.sampleExp n d` across the
setup support (falling back to `F.ddhOTReceiverToDDHDistinguisher setup Z` off-support). -/
theorem isPPT_ddhOTReduction {setup : ℕ → PMF F.Desc}
    {Z : Environment F.ddhOTProbFamily setup {1}}
    (hZ : Z.IsPPT F.ddhOTEncoding) :
    DDHDistinguisher.IsPPT (F := F) (fun n d u v w =>
      open scoped Classical in
      if hd : d ∈ (setup n).support then do
        let c ← Z.choose n d hd
        ddhOTReduction (F.generator d) (F.order d) c.inputs
          (F.ddhOTCondReceiverDistinguisher n d (Z.guess n d c.state))
          ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) u v w
      else F.ddhOTReceiverToDDHDistinguisher setup Z n d u v w) :=
  (F.isPPT_ddhOTReceiverToDDHDistinguisher hZ).congr fun x => by
    by_cases hd : x.groupParameters ∈ (setup x.secParam).support
    · simp only [hd, ↓reduceDIte, ProbComp.eval_bind]
      exact F.eval_ddhOTReceiverToDDHDistinguisher_eq_ddhOTReduction Z x.secParam x.groupParameters
        hd x.leftPublic x.rightPublic x.candidateShared
    · simp only [hd, ↓reduceDIte]

end Cslib.Crypto.PrimeOrderGroupFamily
