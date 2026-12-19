/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify private `enc_structure` encodings against `encProd`.
import all CslibFrontier.Crypto.Computational.Encryption.PlaintextIntegrity
import all CslibFrontier.Crypto.Primitives.Garbling.OutputSimulatable
import all CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient
import all CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Simulator

/-!
# Encoding word-preservation tests for symmetric primitives and garbling

Checked `rfl` equalities for private `enc_structure` encodings in symmetric primitives
and garbling.
-/

namespace CslibFrontierTests.Crypto.Primitives.EncGuards

open Turing.MultiTapeTM

section PlaintextIntegrity
open Cslib.Crypto.SymmetricCipher

example (n : ℕ) (aux : List Bool) :
    encPICallerParam ⟨n, aux⟩ = encProd encUnary encBits (n, aux) := rfl

example (n : ℕ) (aux rawBits : List Bool) :
    encPICaller ⟨⟨n, aux⟩, rawBits⟩ =
      encProd (encProd encUnary encBits) encBits ((n, aux), rawBits) := rfl

example (tag : Unit) (msg : List Bool) :
    encPIOracleReq ⟨tag, msg⟩ = encProd (encFinEnum Unit) encBits (tag, msg) := rfl

example (n : ℕ) (aux rawBits : List Bool) (tag : Unit) (msg : List Bool)
    (idx : ℕ) (usedMsgs : List (List Bool)) :
    encCCAHandlerInput ⟨⟨⟨n, aux⟩, rawBits⟩, ⟨tag, msg⟩, idx, usedMsgs⟩ =
      encProd (encProd (encProd encUnary encBits) encBits)
        (encProd (encProd (encFinEnum Unit) encBits) (encProd encUnary (encList encBits)))
        (((n, aux), rawBits), ((tag, msg), (idx, usedMsgs))) := rfl

example (n : ℕ) (aux rawBits : List Bool) (tag : Unit) (msg : List Bool) (idx : ℕ) :
    encRandEncForgeInput ⟨⟨⟨n, aux⟩, rawBits⟩, ⟨tag, msg⟩, idx⟩ =
      encProd (encProd (encProd encUnary encBits) encBits)
        (encProd (encProd (encFinEnum Unit) encBits) encUnary)
        (((n, aux), rawBits), ((tag, msg), idx)) := rfl

end PlaintextIntegrity

section Garbling
open Cslib.Crypto.Garbling Cslib.Crypto.Garbling.PointPermute

example (k w : ℕ) (body : List Bool) :
    encEvalGatePar ⟨k, w, body⟩ = encProd encUnary (encProd encUnary encBits) (k, w, body) := rfl

example (k : ℕ) (output : List Bool) (topo : ValidTopo) :
    encSimQuery ⟨k, output, topo⟩ =
      encProd encUnary (encProd encBits encValidTopo) (k, (output, topo)) := rfl

example (k : ℕ) (output : List Bool) (topo : ValidTopo) (coins : List Bool) :
    encSimViewInput ⟨⟨k, output, topo⟩, coins⟩ =
      encProd (encProd encUnary (encProd encBits encValidTopo)) encBits
        ((k, (output, topo)), coins) := rfl

example (k : ℕ) (output : List Bool) (topo : ValidTopo) (coins : List Bool)
    (g a b i : ℕ) :
    encSimRowInput ⟨⟨⟨k, output, topo⟩, coins⟩, g, a, b, i⟩ =
      encProd (encProd (encProd encUnary (encProd encBits encValidTopo)) encBits)
        (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))
        (((k, (output, topo)), coins), (g, (a, (b, i)))) := rfl

example (k n m : ℕ) (gates : List (ℕ × ℕ × List Bool)) (coins : List Bool) :
    encTokenSpecData ⟨k, n, m, gates, coins⟩ =
      encProd encUnary (encProd encUnary (encProd encUnary
        (encProd (encList (encProd encNat (encProd encNat encBits))) encBits)))
        (k, n, m, gates, coins) := rfl

end Garbling

end CslibFrontierTests.Crypto.Primitives.EncGuards
