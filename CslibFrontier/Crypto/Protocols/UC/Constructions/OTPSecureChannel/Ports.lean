/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.Ports
public import CslibFrontier.Crypto.Protocols.UC.PortCodec

/-!
# Binary word ports for the one-time-pad secure channel

This module defines total polynomial-time binary encodings and decoders (`WordPort`) for the query
and reply types of the one-time-pad secure channel construction (`padProtocol`, `fauth`, `fke`, and
`fsmt`): two fixed parties (`Fin 2`), static corruption, pull-based queried backdoors, and
word-level messages. The shared `fauth` ports (`authIn`, `authBack`, `AuthInput.equivOption`,
`AuthBackdoor.equivBool`) are imported from
`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel/Ports.lean`. These definitions are
library infrastructure for the uniform strict-PPT execution model of
`CslibFrontier/Crypto/Protocols/UC/Computational.lean` (#8377, #5293); no equivalence to the
interactive Turing machine formulation of [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SmtInput.equivOption`,
  `Cslib.Crypto.Protocols.UC.SmtBackdoor.equivOptionBool`,
  `Cslib.Crypto.Protocols.UC.SmtStatus.equivProd`,
  `Cslib.Crypto.Protocols.UC.KeBackdoor.equivOptionSum`: equivalences transporting the inductive
  and record port types to standard binary-encoded types.
* `Cslib.Crypto.Protocols.UC.smtIn`, `Cslib.Crypto.Protocols.UC.smtBack`,
  `Cslib.Crypto.Protocols.UC.keIn`, `Cslib.Crypto.Protocols.UC.keBack`: primitive word ports.
* `Cslib.Crypto.Protocols.UC.smtParty`, `Cslib.Crypto.Protocols.UC.keParty`,
  `Cslib.Crypto.Protocols.UC.smtNet`, `Cslib.Crypto.Protocols.UC.keNet`: composite party and
  routed network word ports.
* `Cslib.Crypto.Protocols.UC.PadHetNetQ.equivSum`, `Cslib.Crypto.Protocols.UC.PadHetNetR.equivSum`,
  `Cslib.Crypto.Protocols.UC.padHetNetPort`, `Cslib.Crypto.Protocols.UC.padRealPort`: word ports
  for the `(fke, fauth)` heterogeneous composed network interface `PadHetNetQ` / `PadHetNetR`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Port equivalences -/

/-- Equivalence between `SmtInput` (two-party, pull-based `fsmt` party inputs) and
`Option (List Bool)`, mapping `recv` to `none` and `send m` to `some m`. -/
port_equiv SmtInput.equivOption : SmtInput ≃ Option (List Bool) where
  | .recv <=> none
  | .send m <=> some m

/-- Equivalence between `SmtBackdoor` (pull-based `fsmt` backdoor queries) and `Option Bool`,
mapping `status` to `none`, `arm` to `some false`, and `deliver` to `some true`. -/
port_equiv SmtBackdoor.equivOptionBool : SmtBackdoor ≃ Option Bool where
  | .status <=> none
  | .arm <=> some false
  | .deliver <=> some true

/-- Equivalence between `SmtStatus` (the three flags returned by `fsmt`'s pull-based backdoor)
and `Bool × Bool × Bool` in field order. -/
port_equiv SmtStatus.equivProd : SmtStatus ≃ Bool × Bool × Bool where
  | ⟨submitted, live, receiverActive⟩ <=> (submitted, live, receiverActive)

/-- Equivalence between `KeBackdoor` (pull-based two-party `fke` backdoor queries) and
`Option (Bool ⊕ List Bool)`, mapping `status` to `none`, `deliver i` to
`some (.inl (decide (i = 1)))`, and `setKey k` to `some (.inr k)`. -/
def KeBackdoor.equivOptionSum : KeBackdoor ≃ Option (Bool ⊕ List Bool) where
  toFun
    | .status => none
    | .deliver i => some (.inl (decide (i = 1)))
    | .setKey k => some (.inr k)
  invFun
    | none => .status
    | some (.inl b) => .deliver (if b then 1 else 0)
    | some (.inr k) => .setKey k
  left_inv
    | .status => rfl
    | .deliver i => by fin_cases i <;> rfl
    | .setKey _ => rfl
  right_inv
    | none => rfl
    | some (.inl false) => rfl
    | some (.inl true) => rfl
    | some (.inr _) => rfl

/-! ### Primitive word ports -/

/-- Word port for `fsmt` and `padProtocol` per-party inputs and word outputs. -/
def smtIn : WordPort SmtInput (List Bool) :=
  .ofDecoder ((Decoder.option .bits).mapEquiv SmtInput.equivOption) .bits

/-- Word port for pull-based `fsmt` backdoor queries and `SmtStatus` replies. -/
def smtBack : WordPort SmtBackdoor SmtStatus :=
  .ofEquiv SmtBackdoor.equivOptionBool (.option .bool)
    SmtStatus.equivProd (Decoder.bool.pair (Decoder.bool.pair .bool))

/-- Word port for `fke` per-party `Unit` polling queries and key-word outputs. -/
def keIn : WordPort Unit (List Bool) := .ofDecoder .unit .bits

/-- Word port for pull-based `fke` backdoor queries and request-flag replies. -/
def keBack : WordPort KeBackdoor (Bool × Bool) :=
  .ofDecoder ((Decoder.option (.sum .bool .bits)).mapEquiv KeBackdoor.equivOptionSum)
    (Decoder.bool.pair .bool)

/-! ### Composite party and network word ports -/

/-- Two-party word port for `fsmt` and `padProtocol` (static corruption, pull-based outputs). -/
def smtParty : WordPort (Fin 2 × SmtInput) (Option (List Bool)) :=
  WordPort.party smtIn

/-- Two-party word port for `fke` (static corruption, pull-based outputs). -/
def keParty : WordPort (Fin 2 × Unit) (Option (List Bool)) :=
  WordPort.party keIn

/-- Statically routed network word port of `fsmt`. -/
def smtNet : WordPort (RoutedNetQ 2 SmtInput SmtBackdoor) (RoutedNetR (List Bool) SmtStatus) :=
  WordPort.sum smtParty smtBack

/-- Statically routed network word port of `fke`. -/
def keNet : WordPort (RoutedNetQ 2 Unit KeBackdoor) (RoutedNetR (List Bool) (Bool × Bool)) :=
  WordPort.sum keParty keBack

/-- Equivalence between `PadHetNetQ` and `Unit ⊕ (RoutedNetQ 2 Unit KeBackdoor ⊕ PadNetQ)`,
mapping `.outer u` to `.inl u`, `.sub 0 q` (`fke`) to `.inr (.inl q)`, and `.sub 1 q` (`fauth`)
to `.inr (.inr q)`. -/
def PadHetNetQ.equivSum :
    PadHetNetQ ≃ Unit ⊕ (RoutedNetQ 2 Unit KeBackdoor ⊕ PadNetQ) where
  toFun
    | .outer u => .inl u
    | .sub 0 q => .inr (.inl q)
    | .sub 1 q => .inr (.inr q)
  invFun
    | .inl u => .outer u
    | .inr (.inl q) => .sub 0 q
    | .inr (.inr q) => .sub 1 q
  left_inv
    | .outer _ => rfl
    | .sub j q => by fin_cases j <;> rfl
  right_inv
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl

/-- Equivalence between `PadHetNetR` and
`Unit ⊕ (RoutedNetR (List Bool) (Bool × Bool) ⊕ PadNetR)`. -/
def PadHetNetR.equivSum :
    PadHetNetR ≃ Unit ⊕ (RoutedNetR (List Bool) (Bool × Bool) ⊕ PadNetR) where
  toFun
    | .inl u => .inl u
    | .inr ⟨0, r⟩ => .inr (.inl r)
    | .inr ⟨1, r⟩ => .inr (.inr r)
  invFun
    | .inl u => .inl u
    | .inr (.inl r) => .inr ⟨0, r⟩
    | .inr (.inr r) => .inr ⟨1, r⟩
  left_inv
    | .inl _ => rfl
    | .inr ⟨j, r⟩ => by fin_cases j <;> rfl
  right_inv
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl

/-- Word port for the unrouted `(fke, fauth)`-hybrid network port `PadHetNetQ`/`PadHetNetR`. -/
def padHetNetPort : WordPort PadHetNetQ PadHetNetR :=
  .ofEquiv PadHetNetQ.equivSum
    (Decoder.sum .unit (Decoder.sum keNet.queryDecoder authIdealNetPort.queryDecoder))
    PadHetNetR.equivSum
    (Decoder.sum .unit (Decoder.sum keNet.replyDecoder authIdealNetPort.replyDecoder))

/-- Word port for the statically routed `(fke, fauth)`-hybrid network port
`PadRealQ`/`PadRealR`. -/
def padRealPort : WordPort PadRealQ PadRealR :=
  WordPort.sum smtParty padHetNetPort

/-! ### Reply length equations -/

/-- Encoded length of a party-side reply on `padRealPort`. -/
@[simp]
theorem length_padRealPort_reply_inl (o : Option (List Bool)) :
    (padRealPort.reply (.inl o)).length = (encSilentOption encBits o).length + 1 := rfl

/-- Encoded length of the outer no-op reply on `padRealPort`. -/
@[simp]
theorem length_padRealPort_reply_outer :
    (padRealPort.reply (.inr (.inl ()))).length = 2 := rfl

/-- Encoded length of a session-`0` (`fke`) reply on `padRealPort`. -/
@[simp]
theorem length_padRealPort_reply_sub_zero (r : RoutedNetR (List Bool) (Bool × Bool)) :
    (padRealPort.reply (.inr (.inr ⟨0, r⟩))).length = (keNet.reply r).length + 3 := rfl

/-- Encoded length of a session-`1` (`fauth`) reply on `padRealPort`. -/
@[scoped grind =]
theorem length_padRealPort_reply_sub_one (r : PadNetR) :
    (padRealPort.reply (.inr (.inr ⟨1, r⟩))).length = (authIdealNetPort.reply r).length + 3 := rfl

/-- Encoded length of a party-side reply on `keNet`. -/
@[simp]
theorem length_keNet_reply_inl (o : Option (List Bool)) :
    (keNet.reply (.inl o)).length = (encSilentOption encBits o).length + 1 := rfl

/-- Encoded length of a backdoor status reply on `keNet`. -/
@[simp]
theorem length_keNet_reply_inr (b : Bool × Bool) :
    (keNet.reply (.inr b)).length = 5 := by
  rcases b with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;> rfl

end Cslib.Crypto.Protocols.UC

end
