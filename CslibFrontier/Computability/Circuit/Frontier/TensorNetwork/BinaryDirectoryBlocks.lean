/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeWireWords
public import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Parsing the received blocks of a vertex

A fixed number of blocks can be read without a separate end marker.
For representable widths the parser recovers both the headers and the
words. Concatenating the payloads gives the usual half-wire input.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.DirectoryTape

open BitString

variable {n d r q : ℕ}

/-- A decoded incident word, including the bits used to specify its width. -/
structure Block where
  /-- The little-endian width header. -/
  header : List Bool
  /-- The bits read after the header. -/
  payload : List Bool

/-- Read `k` blocks, each with a `q`-bit header followed by as many bits as its value.
On short input the header or payload is truncated to the available bits. The round trip
requires well-formed blocks, as in `parseBlocks_flatten`. -/
@[expose] def parseBlocks (q : ℕ) : ℕ → List Bool → List Block
  | 0, _ => []
  | k + 1, l => ⟨l.take q, (l.drop q).take (lsbValue (l.take q))⟩ ::
      parseBlocks q k ((l.drop q).drop (lsbValue (l.take q)))

-- A missing payload is truncated, and the remaining block is still read.
private example : parseBlocks 2 2 [true, false] = [⟨[true, false], []⟩, ⟨[], []⟩] := rfl

/-- Parsing a concatenation of well-formed blocks recovers the blocks. -/
theorem parseBlocks_flatten (bs : List Block)
    (hbs : ∀ b ∈ bs, b.header.length = q ∧ b.payload.length = lsbValue b.header)
    (tail : List Bool) :
    parseBlocks q bs.length ((bs.map fun b => b.header ++ b.payload).flatten ++ tail) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨h1, h2⟩ := hbs b List.mem_cons_self
    have rest := ih fun c hc => hbs c (List.mem_cons_of_mem b hc)
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc,
      parseBlocks]
    rw [List.take_left' h1, List.drop_left' h1, ← h2, List.take_left' rfl, List.drop_left' rfl,
      rest]

/-- Insert a width header before each incident word in departure then arrival order. -/
@[expose] def cleanList (q : ℕ) (L : Level n d r) (w : Arc n d r → ℕ) (x : NumberedPosition n r)
    (words : (e : Arc n d r) → BitString (w e)) : List Bool :=
  (List.ofFn fun i : Fin (d + d) =>
    let a := L.halfArc x (finSumFinEquiv.symm i)
    lowBits q (w a) ++ List.ofFn (words a)).flatten

/-- All headers and payloads are recovered when all incident widths fit. -/
theorem parseBlocks_cleanList (L : Level n d r) {w : Arc n d r → ℕ}
    (x : NumberedPosition n r) (hq : ∀ s, w (L.halfArc x s) < 2 ^ q)
    (words : (e : Arc n d r) → BitString (w e)) :
    parseBlocks q (d + d) (cleanList q L w x words) =
      List.ofFn fun i : Fin (d + d) =>
        let a := L.halfArc x (finSumFinEquiv.symm i)
        Block.mk (lowBits q (w a)) (List.ofFn (words a)) := by
  let a := fun i : Fin (d + d) => L.halfArc x (finSumFinEquiv.symm i)
  have h := parseBlocks_flatten (q := q)
    (List.ofFn fun i => Block.mk (lowBits q (w (a i))) (List.ofFn (words (a i)))) (by
      intro b hb
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
      exact ⟨by simp,
        List.length_ofFn.trans (lsbValue_lowBits (hq (finSumFinEquiv.symm i))).symm⟩) []
  rw [List.length_ofFn, List.append_nil, List.map_ofFn] at h
  exact h

/-- The words of the parsed blocks of a clean list are the received bits `levelRec`. -/
theorem flatten_parseBlocks_cleanList (L : Level n d r) {w : Arc n d r → ℕ}
    (x : NumberedPosition n r) (hq : ∀ s, w (L.halfArc x s) < 2 ^ q)
    (words : (e : Arc n d r) → BitString (w e)) :
    ((parseBlocks q (d + d) (cleanList q L w x words)).map Block.payload).flatten =
      levelRec L x words := by
  rw [parseBlocks_cleanList L x hq, List.map_ofFn]
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.DirectoryTape
