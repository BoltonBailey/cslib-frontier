/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance
-- of private `enc_structure` declarations against their former tuple layouts.
import all CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.BTTNonSparse
import all CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.Separations
import all CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.ChengHoza
import all CslibFrontier.Computability.Complexity.Classes.PP.AllenderTC0
import all CslibFrontier.Computability.Complexity.Classes.PP.Vinodchandran
import all CslibFrontier.Computability.Complexity.Classes.ParityP.SumCheckCollapse
import all
  CslibFrontier.Computability.Complexity.Classes.Space.HopcroftPaulValiant.Internal.DescendingEval
import all
  CslibFrontier.Computability.Complexity.Classes.Space.HopcroftPaulValiant.Internal.Evaluator
import all CslibFrontier.Computability.Complexity.Classes.Space.PolyLogSeparation

/-!
# Encoding-word regression tests for `Space`, `LogSpace`, `PP`, `ParityP`, and `EXP` records

Checked `rfl` equalities verifying that private `enc_structure` encodings agree bit-for-bit
with their former nested `encProd` tuple encodings.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.Space.HopcroftPaulValiantEnc

open Cslib.Complexity Cslib.Complexity.HopcroftPaulValiant.Internal
open Cslib.Pebbling
open Cslib.Reachability
open Turing.MultiTapeTM
open Turing.MultiTapePTM.BlockComputation

example {α : Type} (encP : α ↪ List Bool) (a : α) (pebbles : ℕ) :
    encDagParam α encP ⟨a, pebbles⟩ = encProd encP encNat (a, pebbles) := rfl

example {α : Type} (encP : α ↪ List Bool) (param : DagParam α) (width : ℕ)
    (walk : Walk.State) (tbl : List (ℕ × List Bool)) :
    encDagRT α encP ⟨param, width, walk, tbl⟩ =
      encProd (encDagParam α encP)
        (encProd encUnary (encProd Walk.encState Descending.encTable))
        (param, width, walk, tbl) := rfl

example {α : Type} (encP : α ↪ List Bool) (prev : DagRT α) (nextWalk : Walk.State) :
    encDagY α encP ⟨prev, nextWalk⟩ =
      encProd (encDagRT α encP) Walk.encState (prev, nextWalk) := rfl

example (cur next : Walk.State) (stepsLeft : ℕ) :
    encHpvWalk ⟨cur, next, stepsLeft⟩ =
      encProd Walk.encState (encProd Walk.encState encNat) (cur, next, stepsLeft) := rfl

example (src : List Bool) (tbl : List (ℕ × List Bool)) (pad : List Bool) :
    encHpvMem ⟨src, tbl, pad⟩ =
      encProd encBits (encProd Descending.encTable encBits) (src, tbl, pad) := rfl

example (args : ScheduleSearch.StartArgs) (phase : ℕ) (walk : HpvWalk) (mem : HpvMem) :
    encHpv ⟨args, phase, walk, mem⟩ =
      encProd ScheduleSearch.encStartArgs (encProd encNat (encProd encHpvWalk encHpvMem))
        (args, phase, walk, mem) := rfl

end CslibFrontierTests.Computability.Complexity.Classes.Space.HopcroftPaulValiantEnc

namespace Cslib.Complexity

open Cslib.Circuits.Boolean Turing.MultiTapeTM

example (n : ℕ) (gs : List (Op × List ℕ)) (outs : List ℕ) :
    encRawCircuit ⟨n, gs, outs⟩ = encProd encUnary encCode (n, (gs, outs)) := rfl

example (n : ℕ) (gs : List (Op × List ℕ)) (outs : List ℕ) (bits : List Bool) :
    encCVRaw ⟨⟨n, gs, outs⟩, bits⟩ =
      encProd (encProd encUnary encCode) encBits ((n, (gs, outs)), bits) := rfl

example (ns : List ℕ) (n : ℕ) (gs : List (Op × List ℕ)) (outs : List ℕ) (u : List Bool) :
    encAltCV ⟨ns, ⟨n, gs, outs⟩, u⟩ =
      encProd (encList encUnary) (encProd (encProd encUnary encCode) encBits)
        (ns, ((n, (gs, outs)), u)) := rfl

example (n : ℕ) (r : List Bool) (gs : List (Op × List ℕ)) :
    encRewriteRaw ⟨n, r, gs⟩ =
      encProd encUnary (encProd encBits (encList encGate)) (n, (r, gs)) := rfl

end Cslib.Complexity

namespace CslibFrontierTests.Computability.Complexity.Classes.LogSpace.ChengHozaEnc

open Cslib.Complexity Turing.MultiTapeTM

example {α : Type} (enc : α ↪ List Bool) (x : CHWalkIn α) :
    encCHWalkIn α enc x =
      encProd encNat (encProd encCHSeedPair enc) (x.round, x.seedPair, x.input) := rfl

end CslibFrontierTests.Computability.Complexity.Classes.LogSpace.ChengHozaEnc

namespace CslibFrontierTests.Computability.Complexity.Classes.PP.AllenderTC0Enc

open Cslib.Complexity
open Turing.MultiTapeTM

example (query : WireQuery) (witness : List Bool) (slotZero hasSlot slotTrue : Bool) :
    encWireStepIn ⟨query, witness, slotZero, hasSlot, slotTrue⟩ =
      encProd encWireQuery (encProd encBits (encProd encBool (encProd encBool encBool)))
        (query, witness, slotZero, hasSlot, slotTrue) := rfl

end CslibFrontierTests.Computability.Complexity.Classes.PP.AllenderTC0Enc

namespace CslibFrontierTests.Computability.Complexity.Classes.PP.VinodchandranEnc

open Cslib.Complexity
open Turing.MultiTapeTM

example (target : SharpSATTarget) (tape : List Bool) (prefixVals : List ℕ) (point : ℕ) :
    encSCOracleCall ⟨target, tape, prefixVals, point⟩ =
      encProd encSharpSATTarget (encProd encBits (encProd (encList encUnary) encUnary))
        (target, tape, prefixVals, point) := rfl

end CslibFrontierTests.Computability.Complexity.Classes.PP.VinodchandranEnc

namespace CslibFrontierTests.Computability.Complexity.Classes.ParityP.SumCheckCollapseEnc

open Cslib.Complexity Cslib.Complexity.ModSumCheck Turing.MultiTapeTM

example {γ : Type} (encIn : γ ↪ List Bool) (x : ExtOracleCall γ) :
    encExtOracleCall γ encIn x =
      encProd encIn (encProd (encList (encList encUnary)) encUnary)
        (x.ctx, x.prefixVals, x.point) := rfl

end CslibFrontierTests.Computability.Complexity.Classes.ParityP.SumCheckCollapseEnc

namespace CslibFrontierTests.Computability.Complexity.Classes.EXP.TruthTableHierarchyEnc

open Cslib.Complexity Turing.MultiTapeTM

example (x : BTTInitIn) :
    encBTTInitIn x =
      encProd encBits (encProd encUnary encUnary) (x.word, x.budget, x.idx) := rfl

example (x : TuringDiagAnswerIn) :
    encTuringDiagAnswerIn x =
      encProd encBits (encProd encUnary (encProd (encList encBits) encBits))
        (x.word, x.budget, x.batch, x.query) := rfl

end CslibFrontierTests.Computability.Complexity.Classes.EXP.TruthTableHierarchyEnc
