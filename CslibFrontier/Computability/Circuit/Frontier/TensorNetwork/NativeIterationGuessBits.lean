/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionDecoder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionBitCharge
public import CslibFrontier.Foundations.Data.BitString.Block

/-!
# Encode an entire selected iteration in its charged number of bits

Each physical block uses a width determined by the public schedule. Every possible binary string
decodes to numerical candidates, while the supplied selection decoder tests their legality.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM

variable {K D : Type} [Fintype D] (T : BlockTables K D) (e : D ≃ Fin (Fintype.card D))
  (growth : ℕ)

/-- Total number of words packed at a single width before advancing to the next block. -/
def headWords (r n : ℕ) :=
  guessRows T.port r T.degrees n * 8 + T.nextBases n * 2 ^ r * Fintype.card D

/-- Flatten one block in shrinking-row order followed by region and labeled arc. -/
def visitOrder (r n : ℕ) : T.SelectionTape n r ≃ (Fin (headWords T r n) → ℕ) :=
  (stageTapes T e r n).trans (Fin.appendEquiv ..)

/-- Numeric range needed to encode each block of an iteration at its own public width. -/
def TapeFits (r : ℕ) : (k n W : ℕ) → T.IterationTape r k n → Prop
  | 0, _, _, _ => True
  | k + 1, n, W, t =>
    (∀ i, Fits (stageBits growth W) (visitOrder T e (T.inputLanes r k) n t.1 i)) ∧
      TapeFits r k (T.nextBases n) (growth * (W + 1)) t.2

/-- Encode the bounded words of one visit as consecutive fixed-width fields. -/
def blockBits (r n W : ℕ) :
    {t : T.SelectionTape n r // ∀ j, Fits (stageBits growth W) (visitOrder T e r n t j)} ≃
      BitString (headWords T r n * stageBits growth W) :=
  let b := stageBits growth W
  let order := visitOrder T e r n
  let words := Equiv.subtypeEquivOfSubtype (p := fun f : Fin (headWords T r n) → ℕ =>
    ∀ j, Fits b (f j)) order
  let finite : {f : Fin (headWords T r n) → ℕ // ∀ j, Fits b (f j)} ≃
      (Fin (headWords T r n) → Fin (2 ^ b)) :=
    ⟨fun f i => ⟨f.val i, f.property i⟩, fun f => ⟨fun i => (f i).val, fun i => (f i).isLt⟩,
      fun _ => rfl, fun _ => rfl⟩
  let fields := Equiv.arrowCongr (Equiv.refl _) (BitString.equivFin b).symm
  ((words.trans finite).trans fields).trans BitString.blocksEquiv.symm

/-- A field read in physical order returns the bits of the corresponding visit word. -/
theorem blockBits_apply (r n W : ℕ)
    (t : {t : T.SelectionTape n r // ∀ j, Fits (stageBits growth W) (visitOrder T e r n t j)})
    (i : Fin (headWords T r n))
    (j : Fin (stageBits growth W)) :
    blockBits T e growth r n W t (finProdFinEquiv (i, j)) =
      (BitString.equivFin _).symm ⟨visitOrder T e r n t.val i, t.property i⟩ j := by
  simp [blockBits, Equiv.subtypeEquivOfSubtype]

/-- Bijection with literal fixed-length bit tapes, including the zero-depth case. -/
def iterationBits (r : ℕ) : (k n W : ℕ) →
    {t : T.IterationTape r k n // TapeFits T e growth r k n W t} ≃
      BitString (guessBitCharge T growth r k n W)
  | 0, _, _ => ⟨fun _ => Fin.elim0, fun _ => ⟨(), trivial⟩, fun _ => rfl,
      fun _ => funext fun j => j.elim0⟩
  | k + 1, n, W =>
    let head := blockBits T e growth (T.inputLanes r k) n W
    let tail := iterationBits r k (T.nextBases n) (growth * (W + 1))
    Equiv.subtypeProdEquivProd.trans ((head.prodCongr tail).trans (Fin.appendEquiv ..))

/-- The selection decoder round-trip law also holds on the exact charged binary interval. -/
def chargedDecoder {r k n W : ℕ} {I : Type*}
    (a : SelectionDecoder (T.IterationTape r k n) I)
    (bound : ∀ i, TapeFits T e growth r k n W (a.write i)) :
    SelectionDecoder (BitString (guessBitCharge T growth r k n W)) I where
  write i := iterationBits T e growth r k n W ⟨a.write i, bound i⟩
  read t := a.read (((iterationBits T e growth r k n W).symm t).val)
  correct i t := by
    dsimp only
    rw [a.correct, ← Equiv.eq_symm_apply]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
