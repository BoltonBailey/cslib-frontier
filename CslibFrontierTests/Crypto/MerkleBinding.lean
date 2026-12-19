/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.MerkleDamgard
import CslibFrontier.Crypto.Computational.MerkleTree.ROMExtract
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.MerkleTestHash

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for Merkle Trees, Binding, and ROM Trace Extraction

Consolidates concrete witnesses for `MerkleTree`, `MerkleTree.Binding`, and
`MerkleTree.ROMExtract`:
1. Verification under `polyHash` (accept honest openings; reject wrong leaf, short path,
   out-of-range position, non-digest label, and pair-as-leaf depth confusion; plus trailing
   empty-leaf root ambiguity on non-power-of-two leaf lists).
2. Leaf-level and internal-node collision extraction (`xorHash`, `truncHash`), leaf-space and
   `merkleHashDomain` boundaries, `encMerkleBindingOutput` encoding-layout guard, and non-vacuity
   of `MerklePositionBinding` (`not_merklePositionBinding_constHash`).
3. Straight-line trace extraction on full and partial traces, plus dual collision extraction under
   a colliding leaf hash.
-/

namespace CslibFrontierTests.Crypto.MerkleBinding

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.MerkleTestHash

private abbrev leaves3 : List (List Bool) := [[true], [false, true], [true, true]]
private abbrev leaves4 : List (List Bool) := [[true], [false, true], [true, false], [true, true]]
private abbrev key : List Bool := [false, true]
private def idHash (_ x : List Bool) : List Bool := polyHash x
private abbrev oneBitLeaves (_ : ℕ) (x : List Bool) : Bool := x.length == 1
private abbrev twoBitLeaves (_ : ℕ) (x : List Bool) : Bool := x.length == 2

/-! ### 1. Verification and boundary rejections under a collision-free hash -/

private abbrev pairLeaf : List Bool :=
  encProd encBits encBits (idHash key [true], idHash key [false])

example :
    (∀ i : Fin 4,
      merkleVerify idHash key 2 (merkleRoot idHash key leaves3) i (leaves3.getD i [])
        (merklePath idHash key leaves3 i) = true) ∧
    merkleVerify idHash key 2 (merkleRoot idHash key leaves3) 1 [true, true]
      (merklePath idHash key leaves3 1) = false ∧
    merkleVerify idHash key 2 (merkleRoot idHash key leaves3) 1 [false, true]
      (merklePath idHash key leaves3 1).tail = false ∧
    merkleRootOfPath idHash key [true] 4 (merklePath idHash key leaves3 0) =
      merkleRoot idHash key leaves3 ∧
    merkleVerify idHash key 2 (merkleRoot idHash key leaves3) 4 [true]
      (merklePath idHash key leaves3 0) = false ∧
    merkleVerify idHash key 2 (merkleRoot idHash key leaves3) 1 [false, true]
      ((merklePath idHash key leaves3 1).set 0 []) = false ∧
    merkleRootOfPath idHash key pairLeaf 0 [] = merkleRoot idHash key [[true], [false]] ∧
    merkleVerify idHash key 1 (merkleRoot idHash key [[true], [false]]) 0 pairLeaf [] = false ∧
    leaves3 ≠ leaves3 ++ [[]] ∧
    merkleRoot idHash key leaves3 = merkleRoot idHash key (leaves3 ++ [[]]) := by
  decide +kernel

/-! ### 2. Binding breaks, collision extraction, domain checks, and non-vacuity -/

private def xorHash (k x : List Bool) : List Bool :=
  (padOrTake k.length (x.take k.length)).zipWith Bool.xor
    (padOrTake k.length (x.drop k.length))

private theorem length_xorHash (k x : List Bool) : (xorHash k x).length = k.length := by
  simp [xorHash]

private def truncHash (k x : List Bool) : List Bool :=
  (x ++ List.replicate k.length false).take k.length

private abbrev breakOut : MerkleBindingOutput :=
  { root := merkleRoot xorHash key leaves3, position := 1,
    first := ⟨[false, true], merklePath xorHash key leaves3 1⟩,
    second := ⟨[true, true], merklePath xorHash key leaves3 1⟩ }

private def keyLengthHash (k x : List Bool) : List Bool :=
  if x.length = k.length then x else List.replicate k.length false

private abbrev labelBreak : MerkleBindingOutput :=
  { root := [false], position := 0, first := ⟨[false], [[true, true]]⟩,
    second := ⟨[true], [[true, true]]⟩ }

example :
    merkleBreaksBinding xorHash twoBitLeaves 2 key breakOut = true ∧
    merkleBreaksBinding xorHash twoBitLeaves 2 key
      { breakOut with second := ⟨[true], merklePath xorHash key leaves3 1⟩ } = false ∧
    extractMerkleCollision xorHash key [false, true] [true, true] 1
      (merklePath xorHash key leaves3 1) (merklePath xorHash key leaves3 1) =
        ([true, true, true, false, false, false, true],
          [true, true, true, false, false, true, true]) ∧
    extractMerkleCollision truncHash [false, false] [true, true, false] [true, true, true] 0
      [[false, true]] [[false, true]] = ([true, true, false], [true, true, true]) ∧
    merkleRootOfPath truncHash [false, false] [true, false] 0 [[false, false]] =
      merkleRootOfPath truncHash [false, false] [true, true] 0 [[false, false]] ∧
    (extractMerkleCollision truncHash [false, false] [true, false] [true, true] 0
      [[false, false]] [[false, false]]).1 ≠ [true, false] ∧
    merkleRootOfPath keyLengthHash [true] [false] 0 [[true, true]] = [false] ∧
    merkleRootOfPath keyLengthHash [true] [true] 0 [[true, true]] = [false] ∧
    extractMerkleCollision keyLengthHash [true] [false] [true] 0 [[true, true]] [[true, true]] =
      (encProd encBits encBits ([false], [true, true]),
        encProd encBits encBits ([true], [true, true])) ∧
    merkleHashDomain oneBitLeaves 1 (encProd encBits encBits ([false], [true, true])) = false ∧
    merkleVerify keyLengthHash [true] 1 [false] 0 [false] [[true, true]] = false ∧
    merkleBreaksBinding keyLengthHash oneBitLeaves 1 [true] labelBreak = false ∧
    merkleHashDomain oneBitLeaves 2 [true] = true ∧
    merkleHashDomain oneBitLeaves 2
      (encProd encBits encBits ([true, false], [false, false])) = true ∧
    merkleHashDomain oneBitLeaves 2 [true, false] = false ∧
    merkleHashDomain oneBitLeaves 2 (encProd encBits encBits ([true], [false, false])) = false := by
  decide

example : isCollision xorHash (merkleHashDomain twoBitLeaves) 2 key
    (extractMerkleCollision xorHash key [false, true] [true, true] 1
      (merklePath xorHash key leaves3 1) (merklePath xorHash key leaves3 1)).1
    (extractMerkleCollision xorHash key [false, true] [true, true] 1
      (merklePath xorHash key leaves3 1) (merklePath xorHash key leaves3 1)).2 = true :=
  isCollision_of_merkleBreaksBinding length_xorHash (k := key) rfl (out := breakOut) (by decide)

-- Encoded words unchanged: `encMerkleBindingOutput` preserves the former tuple layout.
example (out : MerkleBindingOutput) :
    encMerkleBindingOutput out =
      encProd (encProd encBits encUnary)
          (encProd (encProd encBits (encList encBits)) (encProd encBits (encList encBits)))
        ((out.root, out.position), (out.first.leaf, out.first.path),
          (out.second.leaf, out.second.path)) := rfl

private def constHash (k _ : List Bool) : List Bool := k

private def constBreaker : MerkleBindingAdversary := fun _ k =>
  pure { root := k, position := 0, first := ⟨[false], []⟩, second := ⟨[true], []⟩ }

private theorem isPPT_constBreaker : IsPPT encMerkleBindingOutput constBreaker := by
  unfold constBreaker
  ppt

/-- Merkle trees over `constHash` with one-bit leaves are not position-binding: `constBreaker`
wins at every parameter. -/
private theorem not_merklePositionBinding_constHash :
    ¬ MerklePositionBinding constHash oneBitLeaves := by
  intro h
  have hwin (n : ℕ) : 1 ≤ Game.succProbability
      (ProbComp.eval (merkleBindingGame constHash oneBitLeaves constBreaker n)) := by
    have hbne : ([false] != [true]) = true := rfl
    have heval : ProbComp.eval (merkleBindingGame constHash oneBitLeaves constBreaker n) =
        PMF.pure true := by
      simp only [merkleBindingGame, constBreaker, merkleBreaksBinding, MerkleOpening.verify_id,
        merkleVerify, merkleRootOfPath, constHash, pure_bind,
        ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
      simp [oneBitLeaves, hbne]
    rw [Game.succProbability, heval, PMF.pure_apply_self, ENNReal.toNNReal_one]
  exact not_negligible_const one_ne_zero
    (negligible_of_le (h.negligible constBreaker isPPT_constBreaker) hwin)

/-! ### 3. Straight-line ROM trace extraction and dual collision extraction -/

private def pathTrace (H : List Bool → List Bool → List Bool) (k : List Bool) (i : ℕ)
    (leaf : List Bool) (path : List (List Bool)) : List (List Bool × List Bool) :=
  (merkleInputs H k leaf i path).map fun q => (q, H k q)

private def fullTreeTrace (H : List Bool → List Bool → List Bool) (k : List Bool) :
    List (List Bool × List Bool) :=
  ((List.range 4).flatMap fun i =>
    pathTrace H k i (leaves4.getD i []) (merklePath H k leaves4 i)).eraseDups

private abbrev rtId : List Bool := merkleRoot idHash key leaves4
private abbrev trId : List (List Bool × List Bool) := fullTreeTrace idHash key
private abbrev trPartial : List (List Bool × List Bool) :=
  pathTrace idHash key 2 [true, false] (merklePath idHash key leaves4 2)

private def collideLeavesHash (_ x : List Bool) : List Bool :=
  polyHash (if x == [true, true] then [false, true] else x)

private abbrev rtCollide : List Bool := merkleRoot collideLeavesHash key leaves4
private abbrev pathCollide1 : List (List Bool) := merklePath collideLeavesHash key leaves4 1
private abbrev trCollide : List (List Bool × List Bool) :=
  pathTrace collideLeavesHash key 1 [false, true] pathCollide1 ++
    pathTrace collideLeavesHash key 1 [true, true] pathCollide1

example :
    TraceConsistentWith (idHash key) trId ∧
    TraceCollisionFree trId ∧
    extractTableFromTrace trId 2 rtId [] = leaves4 ∧
    extractLeafFromTrace trPartial 2 rtId 2 = some [true, false] ∧
    extractLeafFromTrace trPartial 2 rtId 0 = none ∧
    extractTraceCollision idHash key trId 2 [true, false]
      (merklePath idHash key leaves4 2) = ([], []) ∧
    TraceConsistentWith (collideLeavesHash key) trCollide ∧
    ¬ TraceCollisionFree trCollide ∧
    merkleVerify collideLeavesHash key 2 rtCollide 1 [true, true] pathCollide1 = true ∧
    extractLeafFromTrace trCollide 2 rtCollide 1 = some [false, true] ∧
    extractTraceCollision collideLeavesHash key trCollide 1 [true, true] pathCollide1 =
      ([true, true], [false, true]) := by
  decide +kernel

end CslibFrontierTests.Crypto.MerkleBinding
