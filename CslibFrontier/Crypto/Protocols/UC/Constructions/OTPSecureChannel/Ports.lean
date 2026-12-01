/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel
public import CslibFrontier.Crypto.Protocols.UC.WordInterface

/-!
# Binary word ports for the one-time-pad secure channel

This module defines total polynomial-time binary encodings and decoders (`WordPort`) for the query
and reply types of the one-time-pad secure channel construction (`padProtocol`, `fauth`, `fke`, and
`fsmt`): two fixed parties (`Fin 2`), static corruption, pull-based queried backdoors, and
word-level messages. These definitions are library infrastructure for the uniform strict-PPT
execution model of `CslibFrontier/Crypto/Protocols/UC/Computational.lean` (#8377, #5293); no
equivalence to the interactive Turing machine formulation of [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SmtInput.equivOption`,
  `Cslib.Crypto.Protocols.UC.AuthInput.equivOption`,
  `Cslib.Crypto.Protocols.UC.AuthBackdoor.equivBool`,
  `Cslib.Crypto.Protocols.UC.SmtBackdoor.equivOptionBool`,
  `Cslib.Crypto.Protocols.UC.SmtStatus.equivProd`,
  `Cslib.Crypto.Protocols.UC.KeBackdoor.equivOptionSum`: equivalences transporting the inductive
  and record port types to standard binary-encoded types.
* `Cslib.Crypto.Protocols.UC.smtIn`, `Cslib.Crypto.Protocols.UC.authIn`,
  `Cslib.Crypto.Protocols.UC.authBack`, `Cslib.Crypto.Protocols.UC.smtBack`,
  `Cslib.Crypto.Protocols.UC.keIn`, `Cslib.Crypto.Protocols.UC.keBack`: primitive word ports.
* `Cslib.Crypto.Protocols.UC.smtParty`, `Cslib.Crypto.Protocols.UC.keParty`,
  `Cslib.Crypto.Protocols.UC.padRaw`, `Cslib.Crypto.Protocols.UC.smtNet`,
  `Cslib.Crypto.Protocols.UC.keNet`: composite party and routed network word ports.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Port equivalences -/

/-- Equivalence between `SmtInput` (two-party, pull-based `fsmt` party inputs) and
`Option (List Bool)`, mapping `recv` to `none` and `send m` to `some m`. -/
def SmtInput.equivOption : SmtInput ≃ Option (List Bool) where
  toFun
    | .recv => none
    | .send m => some m
  invFun
    | none => .recv
    | some m => .send m
  left_inv
    | .recv => rfl
    | .send _ => rfl
  right_inv
    | none => rfl
    | some _ => rfl

/-- Equivalence between `AuthInput` (two-party, pull-based `fauth` party inputs) and
`Option (List Bool)`, mapping `recv` to `none` and `send w` to `some w`. -/
def AuthInput.equivOption : AuthInput ≃ Option (List Bool) where
  toFun
    | .recv => none
    | .send w => some w
  invFun
    | none => .recv
    | some w => .send w
  left_inv
    | .recv => rfl
    | .send _ => rfl
  right_inv
    | none => rfl
    | some _ => rfl

/-- Equivalence between `AuthBackdoor` (pull-based `fauth` backdoor queries) and `Bool`, mapping
`leak` to `false` and `release` to `true`. -/
def AuthBackdoor.equivBool : AuthBackdoor ≃ Bool where
  toFun
    | .leak => false
    | .release => true
  invFun
    | false => .leak
    | true => .release
  left_inv
    | .leak => rfl
    | .release => rfl
  right_inv
    | false => rfl
    | true => rfl

/-- Equivalence between `SmtBackdoor` (pull-based `fsmt` backdoor queries) and `Option Bool`,
mapping `status` to `none`, `arm` to `some false`, and `deliver` to `some true`. -/
def SmtBackdoor.equivOptionBool : SmtBackdoor ≃ Option Bool where
  toFun
    | .status => none
    | .arm => some false
    | .deliver => some true
  invFun
    | none => .status
    | some false => .arm
    | some true => .deliver
  left_inv
    | .status => rfl
    | .arm => rfl
    | .deliver => rfl
  right_inv
    | none => rfl
    | some false => rfl
    | some true => rfl

/-- Equivalence between `SmtStatus` (the three flags returned by `fsmt`'s pull-based backdoor)
and `Bool × Bool × Bool` in field order. -/
def SmtStatus.equivProd : SmtStatus ≃ Bool × Bool × Bool where
  toFun st := (st.submitted, st.live, st.receiverActive)
  invFun
    | (submitted, live, receiverActive) => ⟨submitted, live, receiverActive⟩
  left_inv _ := rfl
  right_inv
    | (_, _, _) => rfl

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
def smtIn : WordPort SmtInput (List Bool) where
  query := encOfEquiv SmtInput.equivOption (encOption encBits)
  queryDecoder := (Decoder.option Decoder.bits).map SmtInput.equivOption.symm SmtInput.equivOption
    SmtInput.equivOption.symm_apply_apply (fun _ => by simp only [encOfEquiv_apply,
      Equiv.apply_symm_apply])
  reply := encBits
  replyDecoder := Decoder.bits

/-- Word port for `fauth` per-party inputs and word outputs. -/
def authIn : WordPort AuthInput (List Bool) where
  query := encOfEquiv AuthInput.equivOption (encOption encBits)
  queryDecoder := (Decoder.option Decoder.bits).map AuthInput.equivOption.symm AuthInput.equivOption
    AuthInput.equivOption.symm_apply_apply (fun _ => by simp only [encOfEquiv_apply,
      Equiv.apply_symm_apply])
  reply := encBits
  replyDecoder := Decoder.bits

/-- Word port for pull-based `fauth` backdoor queries and optional word replies. -/
def authBack : WordPort AuthBackdoor (Option (List Bool)) where
  query := encOfEquiv AuthBackdoor.equivBool encBool
  queryDecoder := Decoder.bool.map AuthBackdoor.equivBool.symm AuthBackdoor.equivBool
    AuthBackdoor.equivBool.symm_apply_apply (fun _ => by simp only [encOfEquiv_apply,
      Equiv.apply_symm_apply])
  reply := encOption encBits
  replyDecoder := Decoder.option Decoder.bits

/-- Word port for pull-based `fsmt` backdoor queries and `SmtStatus` replies. -/
def smtBack : WordPort SmtBackdoor SmtStatus where
  query := encOfEquiv SmtBackdoor.equivOptionBool (encOption encBool)
  queryDecoder := (Decoder.option Decoder.bool).map SmtBackdoor.equivOptionBool.symm
    SmtBackdoor.equivOptionBool SmtBackdoor.equivOptionBool.symm_apply_apply
    (fun _ => by simp only [encOfEquiv_apply, Equiv.apply_symm_apply])
  reply := encOfEquiv SmtStatus.equivProd (encPair encBool (encPair encBool encBool))
  replyDecoder := (Decoder.bool.pair (Decoder.bool.pair Decoder.bool)).map
    SmtStatus.equivProd.symm SmtStatus.equivProd SmtStatus.equivProd.symm_apply_apply
    (fun _ => by simp only [encOfEquiv_apply, Equiv.apply_symm_apply])

/-- Word port for `fke` per-party `Unit` polling queries and key-word outputs. -/
def keIn : WordPort Unit (List Bool) where
  query := encUnit
  queryDecoder := Decoder.unit
  reply := encBits
  replyDecoder := Decoder.bits

/-- Word port for pull-based `fke` backdoor queries and request-flag replies. -/
def keBack : WordPort KeBackdoor (Bool × Bool) where
  query := encOfEquiv KeBackdoor.equivOptionSum (encOption (encSum encBool encBits))
  queryDecoder := (Decoder.option (Decoder.sum Decoder.bool Decoder.bits)).map
    KeBackdoor.equivOptionSum.symm KeBackdoor.equivOptionSum
    KeBackdoor.equivOptionSum.symm_apply_apply
    (fun _ => by simp only [encOfEquiv_apply, Equiv.apply_symm_apply])
  reply := encPair encBool encBool
  replyDecoder := Decoder.bool.pair Decoder.bool

/-! ### Composite party and network word ports -/

/-- Two-party word port for `fsmt` and `padProtocol` (static corruption, pull-based outputs). -/
def smtParty : WordPort (Fin 2 × SmtInput) (Option (List Bool)) :=
  WordPort.party smtIn

/-- Two-party word port for `fke` (static corruption, pull-based outputs). -/
def keParty : WordPort (Fin 2 × Unit) (Option (List Bool)) :=
  WordPort.party keIn

/-- Raw network word port of `padProtocol`: the statically routed port of its embedded `fauth`
channel. -/
def padRaw : WordPort PadNetQ PadNetR :=
  WordPort.sum (WordPort.party authIn) authBack

/-- Statically routed network word port of `fsmt`. -/
def smtNet : WordPort (RoutedNetQ 2 SmtInput SmtBackdoor) (RoutedNetR (List Bool) SmtStatus) :=
  WordPort.sum smtParty smtBack

/-- Statically routed network word port of `fke`. -/
def keNet : WordPort (RoutedNetQ 2 Unit KeBackdoor) (RoutedNetR (List Bool) (Bool × Bool)) :=
  WordPort.sum keParty keBack

end Cslib.Crypto.Protocols.UC

end
