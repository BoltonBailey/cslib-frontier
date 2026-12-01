/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing
public import CslibFrontier.Crypto.Protocols.UC.WordInterface

/-!
# Certified Binary Word Ports for UC Coin Tossing

Constructs total, polynomial-time-decodable `WordPort` presentations for the finite party,
backdoor, and routed network types of `coinTossProtocol` (commitment-hybrid adaptation of Blum's
coin-tossing protocol [Blum1983]) and `fcoin` in the library's static-corruption, two-party,
single-session, pull-based word model (#8377, #5293; no equivalence with ITM UC [Canetti2020] is
claimed).

Each finite message type is mapped bijectively onto a nested combination of `Bool`, `Option`,
`Sum`, and `Prod` words through one explicit `Equiv`, deriving its encoder by composition with the
representation encoding and its total decoder via `Decoder.mapEquiv`. Every
sub-port uses `WordPort.party` and `WordPort.sum`, so `coinTossRealNetPort` matches the sum layout
of `Computational.outerNetPort` and `coinTossPartyPort` exposes the decoded party index in
polynomial time via `WordPort.computable_partyIndex`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.coinTossPartyPort`: party-port word encoding for
  `Fin 2 × CoinTossInput → Option CoinTossOutput`.
* `Cslib.Crypto.Protocols.UC.coinTossBackPort`: ideal backdoor word encoding for
  `CoinTossBackdoor → Option CoinTossStatus`.
* `Cslib.Crypto.Protocols.UC.coinTossIdealNetPort`: routed ideal network word port for `fcoin`.
* `Cslib.Crypto.Protocols.UC.coinTossRealNetPort`: routed real network word port for
  `coinTossProtocol := compose coinTossHybrid fcom.toProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.finite_coinTossInput`,
  `Cslib.Crypto.Protocols.UC.finite_coinTossOutput`,
  `Cslib.Crypto.Protocols.UC.finite_coinTossStatus`,
  `Cslib.Crypto.Protocols.UC.finite_coinTossNetQ`,
  `Cslib.Crypto.Protocols.UC.finite_commitmentInput`,
  `Cslib.Crypto.Protocols.UC.finite_commitmentBackdoor`: finiteness witnesses derived from the
  port equivalences.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Payload equivalences and finiteness witnesses -/

/-- Bijective payload representation of `CoinTossInput` as `Bool`. -/
@[expose] def CoinTossInput.equivBool : CoinTossInput ≃ Bool where
  toFun
    | .toss => false
    | .query => true
  invFun
    | false => .toss
    | true => .query
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- Bijective payload representation of `CoinTossOutput` as `Option Bool`. -/
@[expose] def CoinTossOutput.equivOptionBool : CoinTossOutput ≃ Option Bool where
  toFun
    | .abort => none
    | .coin b => some b
  invFun
    | none => .abort
    | some b => .coin b
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- Bijective payload representation of `CoinTossStatus` as `Bool × Bool × Option Bool`. -/
@[expose] def CoinTossStatus.equivProd : CoinTossStatus ≃ Bool × Bool × Option Bool where
  toFun st := (st.started0, st.started1, st.coin)
  invFun := fun (started0, started1, coin) => ⟨started0, started1, coin⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

/-- Bijective payload representation of `CoinTossNetQ` as `Option (Bool ⊕ Bool)`. -/
@[expose] def CoinTossNetQ.equivOptionSum : CoinTossNetQ ≃ Option (Bool ⊕ Bool) where
  toFun
    | .readBit => none
    | .deliverBit b => some (.inl b)
    | .abort0 => some (.inr false)
    | .abort1 => some (.inr true)
  invFun
    | none => .readBit
    | some (.inl b) => .deliverBit b
    | some (.inr false) => .abort0
    | some (.inr true) => .abort1
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | (_ | _)) <;> rfl

/-- Bijective payload representation of `CommitmentInput` as `Bool ⊕ Bool`. -/
@[expose] def CommitmentInput.equivSum : CommitmentInput ≃ Bool ⊕ Bool where
  toFun
    | .commit b => .inl b
    | .openCom => .inr false
    | .query => .inr true
  invFun
    | .inl b => .commit b
    | .inr false => .openCom
    | .inr true => .query
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

/-- Bijective payload representation of `CommitmentBackdoor` as `Option Bool`. -/
@[expose] def CommitmentBackdoor.equivOptionBool : CommitmentBackdoor ≃ Option Bool where
  toFun
    | .query => none
    | .deliverCommit => some false
    | .deliverOpen => some true
  invFun
    | none => .query
    | some false => .deliverCommit
    | some true => .deliverOpen
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

/-- Bijective payload representation of `CoinTossNetR` as `Option (Option Bool)`. -/
@[expose] def CoinTossNetR.equivOptionOptionBool : CoinTossNetR ≃ Option (Option Bool) where
  toFun
    | .ack => none
    | .bitMsg o => some o
  invFun
    | none => .ack
    | some o => .bitMsg o
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- Bijective payload representation of `CommitmentOutput` as `Option Bool`. -/
@[expose] def CommitmentOutput.equivOptionBool : CommitmentOutput ≃ Option Bool where
  toFun
    | .receipt => none
    | .opened b => some b
  invFun
    | none => .receipt
    | some b => .opened b
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- `CoinTossInput` is finite, witnessed by `CoinTossInput.equivBool`. -/
theorem finite_coinTossInput : Finite CoinTossInput :=
  Finite.of_equiv _ CoinTossInput.equivBool.symm

/-- `CoinTossOutput` is finite, witnessed by `CoinTossOutput.equivOptionBool`. -/
theorem finite_coinTossOutput : Finite CoinTossOutput :=
  Finite.of_equiv _ CoinTossOutput.equivOptionBool.symm

/-- `CoinTossStatus` is finite, witnessed by `CoinTossStatus.equivProd`. -/
theorem finite_coinTossStatus : Finite CoinTossStatus :=
  Finite.of_equiv _ CoinTossStatus.equivProd.symm

/-- `CoinTossNetQ` is finite, witnessed by `CoinTossNetQ.equivOptionSum`. -/
theorem finite_coinTossNetQ : Finite CoinTossNetQ :=
  Finite.of_equiv _ CoinTossNetQ.equivOptionSum.symm

/-- `CommitmentInput` is finite, witnessed by `CommitmentInput.equivSum`. -/
theorem finite_commitmentInput : Finite CommitmentInput :=
  Finite.of_equiv _ CommitmentInput.equivSum.symm

/-- `CommitmentBackdoor` is finite, witnessed by `CommitmentBackdoor.equivOptionBool`. -/
theorem finite_commitmentBackdoor : Finite CommitmentBackdoor :=
  Finite.of_equiv _ CommitmentBackdoor.equivOptionBool.symm

/-- `CoinTossNetR` is finite, witnessed by `CoinTossNetR.equivOptionOptionBool`. -/
theorem finite_coinTossNetR : Finite CoinTossNetR :=
  Finite.of_equiv _ CoinTossNetR.equivOptionOptionBool.symm

/-- `CommitmentOutput` is finite, witnessed by `CommitmentOutput.equivOptionBool`. -/
theorem finite_commitmentOutput : Finite CommitmentOutput :=
  Finite.of_equiv _ CommitmentOutput.equivOptionBool.symm

/-! ### Certified binary word ports -/

/-- Certified binary word presentation of the two-party `CoinTossInput` / `CoinTossOutput` party
port in the static-corruption, two-party, pull-based word model (#8377, #5293; not ITM UC
[Canetti2020]). Built with `WordPort.party` over inner payload encodings `toss ↦ [false]`,
`query ↦ [true]`, `abort ↦ []`, and `coin b ↦ [true, b]`; on the exported party port, requests
include the framed unary party index (e.g. `(0, .toss) ↦ [false, false]`,
`(1, .query) ↦ [true, true, false, true]`) and replies encode `none ↦ []`, `some .abort ↦ [true]`,
and `some (.coin b) ↦ [true, true, b]`. -/
@[expose] def coinTossPartyPort :
    WordPort (Fin 2 × CoinTossInput) (Option CoinTossOutput) :=
  WordPort.party {
    query := CoinTossInput.equivBool.toEmbedding.trans encBool
    queryDecoder := Decoder.bool.mapEquiv CoinTossInput.equivBool
    reply := CoinTossOutput.equivOptionBool.toEmbedding.trans (encOption encBool)
    replyDecoder := (Decoder.option Decoder.bool).mapEquiv CoinTossOutput.equivOptionBool
  }

/-- Certified binary word presentation of the pull-based `fcoin` backdoor port
`CoinTossBackdoor → Option CoinTossStatus` in the static-corruption, two-party word model (#8377,
#5293; not ITM UC [Canetti2020]). Encodes the five `CoinTossBackdoor` constructors via
`Option (Bool ⊕ Bool)` and `CoinTossStatus` via `Bool × (Bool × Option Bool)`. -/
@[expose] def coinTossBackPort : WordPort CoinTossBackdoor (Option CoinTossStatus) :=
  let eqQ : CoinTossBackdoor ≃ Option (Bool ⊕ Bool) := {
    toFun := fun
      | .query => none
      | .deliver0 => some (.inl false)
      | .deliver1 => some (.inl true)
      | .abort0 => some (.inr false)
      | .abort1 => some (.inr true)
    invFun := fun
      | none => .query
      | some (.inl false) => .deliver0
      | some (.inl true) => .deliver1
      | some (.inr false) => .abort0
      | some (.inr true) => .abort1
    left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
    right_inv := by rintro (_ | (_ | _) | (_ | _)) <;> rfl
  }
  let encSt := CoinTossStatus.equivProd.toEmbedding.trans
    (encPair encBool (encPair encBool (encOption encBool)))
  let decSt : Decoder encSt :=
    (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool (Decoder.option Decoder.bool))).mapEquiv
      CoinTossStatus.equivProd
  { query := eqQ.toEmbedding.trans (encOption (encSum encBool encBool))
    queryDecoder := (Decoder.option (Decoder.sum Decoder.bool Decoder.bool)).mapEquiv eqQ
    reply := encOption encSt
    replyDecoder := Decoder.option decSt }

/-- Certified routed ideal network word port for `fcoin` behind static two-party corruption routing
in the pull-based word model (#8377, #5293; not ITM UC [Canetti2020]). Formed as
`WordPort.sum coinTossPartyPort coinTossBackPort`. -/
@[expose] def coinTossIdealNetPort :
    WordPort (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) :=
  WordPort.sum coinTossPartyPort coinTossBackPort

/-- Certified routed real network word port for `coinTossProtocol := compose coinTossHybrid
fcom.toProtocol` in the static-corruption, two-party, pull-based word model (#8377, #5293; not ITM
UC [Canetti2020]). Matches the nested `WordPort.sum` layout of `Computational.outerNetPort`,
combining `coinTossPartyPort`, raw `CoinTossNetQ`/`CoinTossNetR`, and the routed `fcom` party and
backdoor ports. Every encoded reply has length at most `6` bits. -/
@[expose] def coinTossRealNetPort :
    WordPort (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
      (RoutedNetR CoinTossOutput CoinTossFullNetR) :=
  let rawPort : WordPort CoinTossNetQ CoinTossNetR := {
    query := CoinTossNetQ.equivOptionSum.toEmbedding.trans (encOption (encSum encBool encBool))
    queryDecoder :=
      (Decoder.option (Decoder.sum Decoder.bool Decoder.bool)).mapEquiv CoinTossNetQ.equivOptionSum
    reply := CoinTossNetR.equivOptionOptionBool.toEmbedding.trans (encOption (encOption encBool))
    replyDecoder :=
      (Decoder.option (Decoder.option Decoder.bool)).mapEquiv CoinTossNetR.equivOptionOptionBool
  }
  let encComOut := CommitmentOutput.equivOptionBool.toEmbedding.trans (encOption encBool)
  let decComOut : Decoder encComOut :=
    (Decoder.option Decoder.bool).mapEquiv CommitmentOutput.equivOptionBool
  let comPartyPort : WordPort (Fin 2 × CommitmentInput) (Option CommitmentOutput) :=
    WordPort.party {
      query := CommitmentInput.equivSum.toEmbedding.trans (encSum encBool encBool)
      queryDecoder := (Decoder.sum Decoder.bool Decoder.bool).mapEquiv CommitmentInput.equivSum
      reply := encComOut
      replyDecoder := decComOut
    }
  let comBackPort : WordPort CommitmentBackdoor (Option CommitmentOutput) := {
    query := CommitmentBackdoor.equivOptionBool.toEmbedding.trans (encOption encBool)
    queryDecoder := (Decoder.option Decoder.bool).mapEquiv CommitmentBackdoor.equivOptionBool
    reply := encOption encComOut
    replyDecoder := Decoder.option decComOut
  }
  WordPort.sum coinTossPartyPort
    (WordPort.sum rawPort (WordPort.sum comPartyPort comBackPort))

end Cslib.Crypto.Protocols.UC

end
