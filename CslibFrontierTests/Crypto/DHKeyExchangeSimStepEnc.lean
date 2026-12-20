/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify bit-for-bit `encProd` layout preservation of private
-- `enc_structure` encodings without exposing private declarations to ordinary client tests.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimStep
import all CslibFrontier.Crypto.Computational.IndexedSignature.Double
import all CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
import all CslibFrontier.Crypto.Computational.GMW.Simulator
import all CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.WordReduction
import all CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Simulator
import all CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.Simulator
import all CslibFrontier.Crypto.Computational.MAC.MultiKey

/-!
# Private `enc_structure` Word-Preservation Tests (Crypto)

Consolidated `rfl` encoding-preservation checks for private `enc_structure` definitions across
`UC.Constructions.DHKeyExchange.SimStep`, `IndexedSignature.Double`,
`Encryption.EncryptThenMAC`, `GMW.Simulator`, `FujisakiOkamoto.WordReduction`,
`Garbling.{HalfGates,FreeXOR}.Simulator`, and `MAC.MultiKey`.
Ordinary-import client tests remain in their respective modules without `import all`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Merged.DHKeyExchangeSimStepEnc

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

example (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (st : KeGroupStatus F)
    (e : DhExps) (auth : DuplexState) :
    encSyncAuthIn F ⟨C, st, e, auth⟩ =
      encProd (encFinite (Finset (Fin 2)))
        (encProd (encKeGroupStatus F) (encProd encDhExps encDuplexState)) (C, st, e, auth) :=
  rfl

example (C : Finset (Fin 2)) (auth : DuplexState) (party : Fin 2) (msg : Option (List Bool)) :
    encDuplexPartyIn ⟨C, auth, party, msg⟩ =
      encProd (encFinite (Finset (Fin 2)))
        (encProd encDuplexState (encProd (encFinEnum (Fin 2)) (encSilentOption encBits)))
        (C, auth, party, msg) :=
  rfl

example (auth : DuplexState) (isRelease isOne : Bool) :
    encDuplexBackdoorIn ⟨auth, isRelease, isOne⟩ =
      encProd encDuplexState (encProd encBool encBool) (auth, isRelease, isOne) :=
  rfl

example (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc) (e : DhExps)
    (auth : DuplexState) :
    encFlushSlotsIn F ⟨C, d, e, auth⟩ =
      encProd (encFinite (Finset (Fin 2)))
        (encProd F.encDesc (encProd encDhExps encDuplexState)) (C, d, e, auth) :=
  rfl

example (F : DecodablePrimeOrderGroupFamily) (secParam : ℕ) (d : F.Desc) (prev : Option DhExps) :
    encResolveExpsIn F ⟨secParam, d, prev⟩ =
      encProd encUnary (encProd F.encDesc (encSilentOption encDhExps)) (secParam, d, prev) :=
  rfl

end CslibFrontierTests.Crypto.Merged.DHKeyExchangeSimStepEnc

section

namespace CslibFrontierTests.Crypto.IndexedSignatureDoubleHandlerIn

open Cslib.Crypto Cslib.Crypto.IndexedSignatureScheme Cslib.Probability Turing.MultiTapeTM

-- `encDoubleHandlerIn` agrees bit-for-bit with the former `encHandlerCall` tuple encoding.
example (x : DoubleHandlerIn) :
    encDoubleHandlerIn x =
      encHandlerCall encDoubleCaller (encFinEnum Unit) (encList (encProd encUnary encBits))
        (x.caller, x.request, x.log) := rfl

end CslibFrontierTests.Crypto.IndexedSignatureDoubleHandlerIn

end

section

namespace Cslib.Crypto

open Turing.MultiTapeTM

example (n : ℕ) (aux : List Bool) :
    encETMCallerParam ⟨n, aux⟩ = encProd encUnary encBits (n, aux) := rfl

example (n : ℕ) (aux key : List Bool) :
    encETMCaller ⟨⟨n, aux⟩, key⟩ =
      encProd (encProd encUnary encBits) encBits ((n, aux), key) := rfl

example (tag : Unit) (msg : List Bool) :
    encETMReq ⟨tag, msg⟩ = encProd (encFinEnum Unit) encBits (tag, msg) := rfl

example {S : Type} (encS : S ↪ List Bool) (n : ℕ) (aux key : List Bool) (tag : Unit)
    (msg : List Bool) (state : S) :
    encETMHandlerIn S encS ⟨⟨⟨n, aux⟩, key⟩, ⟨tag, msg⟩, state⟩ =
      encProd (encProd (encProd encUnary encBits) encBits)
        (encProd (encProd (encFinEnum Unit) encBits) encS)
        (((n, aux), key), ((tag, msg), state)) := rfl

example {α S : Type} (encA : α ↪ List Bool) (encS : S ↪ List Bool) (n : ℕ) (aux key : List Bool)
    (out : α) (state : S) :
    encETMPostIn α S encA encS ⟨⟨⟨n, aux⟩, key⟩, out, state⟩ =
      encProd (encProd (encProd encUnary encBits) encBits) (encProd encA encS)
        (((n, aux), key), (out, state)) := rfl

end Cslib.Crypto

end

section

namespace Cslib.Crypto.GMW

open Turing.MultiTapeTM

example {α γ : Type} (enc : α ↪ List Bool) (encAux : γ ↪ List Bool)
    (n : ℕ) (a : α) (w : List Bool) (aux : γ) :
    encViewRedInput α γ enc encAux ⟨n, a, w, aux⟩ =
      encProd encUnary (encProd enc (encProd encBits encAux)) (n, (a, (w, aux))) := rfl

end Cslib.Crypto.GMW

end

section

namespace CslibFrontierTests.Crypto.Merged.FujisakiOkamotoWordReductionEnc

open Cslib.Crypto.Protocols.FujisakiOkamoto Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE
open Cslib.Crypto Turing.MultiTapeTM

example (secParam : ℕ) (pk cStar : List Bool) :
    encSimCaller ⟨secParam, pk, cStar⟩ =
      encProd encUnary (encProd encBits encBits) (secParam, pk, cStar) :=
  rfl

example (op : CCAOp) (payload : List Bool) :
    encSimRequest ⟨op, payload⟩ = encProd (encFinEnum CCAOp) encBits (op, payload) :=
  rfl

example (secParam : ℕ) (pk cStar : List Bool) (op : CCAOp) (payload : List Bool)
    (st : SimState (List Bool) (List Bool) (List Bool) (List Bool)) :
    encSimCallStruct ⟨⟨secParam, pk, cStar⟩, ⟨op, payload⟩, st⟩ =
      encSimCall ((secParam, pk, cStar), (op, payload), st) :=
  rfl

example (secParam : ℕ) (state cStar : List Bool) :
    encGuessInputStruct ⟨secParam, state, cStar⟩ =
      Encryption.encGuessInput (secParam, state, cStar) :=
  rfl

example (secParam : ℕ) (state cStar kStar : List Bool) :
    encGuessKey ⟨⟨secParam, state, cStar⟩, kStar⟩ =
      encProd Encryption.encGuessInput encBits ((secParam, state, cStar), kStar) :=
  rfl

example (secParam : ℕ) (pk : List Bool) (gCache : List (List Bool × List Bool))
    (ciphertext : List Bool) :
    encFilterArgs ⟨secParam, pk, gCache, ciphertext⟩ =
      encFilterInput (secParam, pk, gCache, ciphertext) :=
  rfl

end CslibFrontierTests.Crypto.Merged.FujisakiOkamotoWordReductionEnc

end

section

namespace CslibFrontierTests.Crypto.Merged.GarblingEnc

open Cslib.Crypto.Garbling Turing.MultiTapeTM

example (k : ℕ) (output : List Bool) (circuit : XorAndCircuit) :
    HalfGates.encSimInput ⟨k, output, circuit⟩ =
      encProd encUnary (encProd encBits encXorAndCircuit) (k, output, circuit) :=
  rfl

example (k : ℕ) (output : List Bool) (topology : FreeXOR.XorTopology) :
    FreeXOR.encSimInput ⟨k, output, topology⟩ =
      encProd encUnary (encProd encBits FreeXOR.encXorTopology) (k, output, topology) :=
  rfl

end CslibFrontierTests.Crypto.Merged.GarblingEnc

end

section

namespace CslibFrontierTests.MACMultiKeyEnc

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

example (x : MultiKeyVqHandlerInput) :
    encMultiKeyVqHandlerInput x =
      encHandlerCall encMultiKeyVqCaller encBool encMultiKeyVqState
        (x.caller, x.request, x.state) :=
  rfl

example (x : IndexedWordInput) :
    encIndexedWordInput x =
      encHandlerCall encMultiKeyVqCaller (encProd encUnary encBool) encMultiKeyVqState
        (x.caller, x.request, x.state) :=
  rfl

end CslibFrontierTests.MACMultiKeyEnc

end
