/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing
public import CslibFrontier.Crypto.Protocols.UC.PortCodec

/-!
# Certified Binary Word Ports for UC Coin Tossing

Constructs total, polynomial-time-decodable `WordPort` presentations for the finite party,
backdoor, and routed network types of `coinTossProtocol` (commitment-hybrid adaptation of Blum's
coin-tossing protocol [Blum1983]) and `fcoin` in the library's static-corruption, two-party,
single-session, pull-based word model (#8377, #5293; no equivalence with ITM UC [Canetti2020] is
claimed).

Each finite message type is mapped bijectively onto a nested combination of `Bool`, `Option`,
`Sum`, and `Prod` words through one explicit `Equiv`, deriving its encoder and total decoder via
`WordPort.ofEquiv` / `WordPort.ofDecoder`. Every sub-port uses `WordPort.party` and `WordPort.sum`,
so `coinTossRealNetPort` matches the sum layout of `Computational.outerNetPort` and
`coinTossPartyPort` exposes the decoded party index in polynomial time via
`WordPort.computable_partyIndex`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.coinTossPartyPort`: party-port word encoding for
  `Fin 2 × CoinTossInput → Option CoinTossOutput`.
* `Cslib.Crypto.Protocols.UC.coinTossBackPort`: ideal backdoor word encoding for
  `CoinTossBackdoor → Option CoinTossStatus`.
* `Cslib.Crypto.Protocols.UC.coinTossIdealNetPort`: routed ideal network word port for `fcoin`.
* `Cslib.Crypto.Protocols.UC.coinTossProtocolNetPort`: the protocol's network word port before
  adding the corrupt-party port.
* `Cslib.Crypto.Protocols.UC.coinTossRealNetPort`: routed real network word port for
  `coinTossProtocol := compose coinTossHybrid fcom.toProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.finite_coinTossInput`,
  `Cslib.Crypto.Protocols.UC.finite_coinTossOutput`,
  `Cslib.Crypto.Protocols.UC.finite_coinTossStatus`,
  `Cslib.Crypto.Protocols.UC.finite_coinTossNetQ`,
  `Cslib.Crypto.Protocols.UC.finite_coinTossNetR`: finiteness witnesses derived from the
  port equivalences.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Payload equivalences and finiteness witnesses -/

/-- Bijective payload representation of `CoinTossInput` as `Bool`. -/
@[expose] port_equiv CoinTossInput.equivBool : CoinTossInput ≃ Bool where
  | .toss <=> false
  | .query <=> true

/-- Bijective payload representation of `CoinTossOutput` as `Option Bool`. -/
@[expose] port_equiv CoinTossOutput.equivOptionBool : CoinTossOutput ≃ Option Bool where
  | .abort <=> none
  | .coin b <=> some b

/-- Bijective payload representation of `CoinTossStatus` as `Bool × Bool × Option Bool`. -/
@[expose] port_equiv CoinTossStatus.equivProd :
    CoinTossStatus ≃ Bool × Bool × Option Bool where
  | ⟨started0, started1, coin⟩ <=> (started0, started1, coin)

/-- Bijective payload representation of `CoinTossNetQ` as `Option (Bool ⊕ Bool)`. -/
@[expose] port_equiv CoinTossNetQ.equivOptionSum : CoinTossNetQ ≃ Option (Bool ⊕ Bool) where
  | .readBit <=> none
  | .deliverBit b <=> some (.inl b)
  | .abort0 <=> some (.inr false)
  | .abort1 <=> some (.inr true)

/-- Bijective payload representation of `CoinTossNetR` as `Option (Option Bool)`. -/
@[expose] port_equiv CoinTossNetR.equivOptionOptionBool :
    CoinTossNetR ≃ Option (Option Bool) where
  | .ack <=> none
  | .bitMsg o <=> some o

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

/-- `CoinTossNetR` is finite, witnessed by `CoinTossNetR.equivOptionOptionBool`. -/
theorem finite_coinTossNetR : Finite CoinTossNetR :=
  Finite.of_equiv _ CoinTossNetR.equivOptionOptionBool.symm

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
  WordPort.party (.ofEquiv CoinTossInput.equivBool .bool
    CoinTossOutput.equivOptionBool (.option .bool))

/-- Certified binary word presentation of the pull-based `fcoin` backdoor port
`CoinTossBackdoor → Option CoinTossStatus` in the static-corruption, two-party word model (#8377,
#5293; not ITM UC [Canetti2020]). Encodes the five `CoinTossBackdoor` constructors via
`Option (Bool ⊕ Bool)` and `CoinTossStatus` via `Bool × (Bool × Option Bool)`. -/
@[expose] def coinTossBackPort : WordPort CoinTossBackdoor (Option CoinTossStatus) :=
  let eqQ := port_equiv% (CoinTossBackdoor ≃ Option (Bool ⊕ Bool))
    | .query <=> none
    | .deliver0 <=> some (.inl false)
    | .deliver1 <=> some (.inl true)
    | .abort0 <=> some (.inr false)
    | .abort1 <=> some (.inr true)
  let decSt := (Decoder.bool.pair (Decoder.bool.pair (.option .bool))).mapEquiv
    CoinTossStatus.equivProd
  .ofDecoder ((Decoder.option (.sum .bool .bool)).mapEquiv eqQ) (.option decSt)

/-- Certified routed ideal network word port for `fcoin` behind static two-party corruption routing
in the pull-based word model (#8377, #5293; not ITM UC [Canetti2020]). Formed as
`WordPort.sum coinTossPartyPort coinTossBackPort`. -/
@[expose] def coinTossIdealNetPort :
    WordPort (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) :=
  WordPort.sum coinTossPartyPort coinTossBackPort

/-- Network word port exported by `coinTossProtocol`. Its sum combines the coin-tossing network
port with the routed commitment service's party and backdoor ports. -/
@[expose] def coinTossProtocolNetPort : WordPort CoinTossFullNetQ CoinTossFullNetR :=
  let rawPort : WordPort CoinTossNetQ CoinTossNetR :=
    .ofEquiv CoinTossNetQ.equivOptionSum (.option (.sum .bool .bool))
      CoinTossNetR.equivOptionOptionBool (.option (.option .bool))
  WordPort.sum rawPort (WordPort.sum fcomPartyPort fcomBackPort)

/-- Certified routed real network word port for `coinTossProtocol := compose coinTossHybrid
fcom.toProtocol` in the static-corruption, two-party, pull-based word model (#8377, #5293).
The party and protocol network ports use the sum layout of `Computational.outerNetPort`.
Every encoded reply has length at most `6` bits. -/
@[expose] def coinTossRealNetPort :
    WordPort (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
      (RoutedNetR CoinTossOutput CoinTossFullNetR) :=
  WordPort.sum coinTossPartyPort coinTossProtocolNetPort

end Cslib.Crypto.Protocols.UC

end
