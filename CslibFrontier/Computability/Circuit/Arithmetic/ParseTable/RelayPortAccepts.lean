/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyWidthNetwork
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RelayOldChecks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeWireWords
public import CslibFrontier.Foundations.Data.BitString.Block

/-!
# The relay request of an owner reads its four ports

On the padded numbered butterfly level (`BinaryLane.paddedButterflyLevel`), every position has
two live slots, stay and flip, and every other slot has width zero. So the received bits of a
position, its departures and then its arrivals, are exactly its four port words: outgoing stay,
outgoing flip, incoming stay and incoming flip. A local job reads these bits as the old output
of an owner. Away from cursor zero, the owner verdict sends them to the relay verifier of
`ParseTable/RelayOldChecks`, after a literal lead and with each bit framed as the binary word
of `0` or `1`. This file shows that this request is the relay request of the four ports, so,
under the size premises of `VerifiesOldRelay`, it accepts exactly when the factor of the physical
clock, on the padded level, is one.

## Main definitions

* `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.paddedPorts`: the four port words of a padded
  assignment at a butterfly position.
* `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.relayLead`: the literal relay request of a
  position before its ports.

## Main results

* `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.levelRec_paddedButterfly`: the received bits of
  a padded butterfly position are its four ports side by side (`BitString.blocksEquiv`).
* `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.portRelay_accepts`: at a nonzero cursor, the
  relay verifier accepts the relay lead followed by the four framed ports exactly when the padded
  clock's tensor is one.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Routing the rows” (pp. 61–62) and “Checking the private
  counts” (p. 62)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers SlotDirection BinaryLane
open Butterfly.PhysicalBucket (inputPortSize)
open Turing Turing.MultiTapeTM Universal

/-- The four port words of a padded assignment at a butterfly position, in the order of
`Butterfly.packetArc`: outgoing stay, outgoing flip, incoming stay, incoming flip. -/
def paddedPorts {h d D : ℕ} (hd : 2 ≤ d)
    (words : (a : BinaryLane.Arc h d h) → BitString (paddedButterflyWidth D a))
    (pos : Butterfly.Position h) : Fin 4 → BitString D :=
  fun i => readPaddedButterflyWord hd words (packetArc pos i)

/-- Bit `j` of port `i` is the bit of the `i`-th packet arc at the slot numbered `j`. -/
theorem paddedPorts_apply {h d m : ℕ} {S : Type*} (hd : 2 ≤ d) (e : S ≃ Fin m)
    (words : (a : BinaryLane.Arc h d h) → BitString (paddedButterflyWidth m a))
    (pos : Butterfly.Position h) (i : Fin 4) (j : Fin m) :
    paddedPorts hd words pos i j =
      readPaddedButterflyBits hd e words (packetArc pos i) (e.symm j) := by
  rw [paddedPorts, readPaddedButterflyBits, Equiv.apply_symm_apply]

/-- A list of `d ≥ 2` blocks that are empty from index two on flattens to its first two. -/
private theorem flatten_ofFn_two {α : Type*} {d : ℕ} (hd : 2 ≤ d) (f : Fin d → List α)
    (empty : ∀ i : Fin d, 2 ≤ i.val → f i = []) :
    (List.ofFn f).flatten = f ⟨0, by omega⟩ ++ f ⟨1, by omega⟩ := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons,
    List.flatten_eq_nil_iff.mpr (fun l hm => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm; exact empty _ (by simp only [Fin.val_succ]; omega)),
    List.append_nil]
  rfl

private theorem ofFn_cast {a b : ℕ} (eq : a = b) (x : BitString a) :
    List.ofFn (eq ▸ x : BitString b) = List.ofFn x := by cases eq; rfl

private theorem ofFn_words_congr {I : Type*} {w : I → ℕ} (words : (a : I) → BitString (w a))
    {a b : I} (eq : a = b) : List.ofFn (words a) = List.ofFn (words b) := by subst eq; rfl

/-- Port `i` is the word of the `i`-th selected half-arc of the numbered position. -/
private theorem ofFn_paddedPorts {h d D : ℕ} (hh : 2 ≤ h) (hd : 2 ≤ d)
    (words : (a : BinaryLane.Arc h d h) → BitString (paddedButterflyWidth D a))
    (pos : Butterfly.Position h) (i : Fin 4) :
    List.ofFn (paddedPorts hd words pos i) =
      List.ofFn (words ((paddedButterflyLevel hh d).halfArc (numberedButterflyPosition h pos)
        (bucketHalfSlot hd i))) := by
  rw [paddedPorts, readPaddedButterflyWord, ofFn_cast]
  exact ofFn_words_congr words (paddedButterfly_bucket_arcs hh hd pos i).symm

/-- **The received bits of a padded butterfly position are its four ports.** Padding slots have
width zero, so the departures and arrivals of the position list exactly the outgoing stay,
outgoing flip, incoming stay and incoming flip words, each of width `D`, as the four blocks of
`BitString.blocksEquiv`. -/
theorem levelRec_paddedButterfly {h d D : ℕ} (hh : 2 ≤ h) (hd : 2 ≤ d)
    (words : (a : BinaryLane.Arc h d h) → BitString (paddedButterflyWidth D a))
    (pos : Butterfly.Position h) :
    levelRec (paddedButterflyLevel hh d) (numberedButterflyPosition h pos) words =
      List.ofFn (BitString.blocksEquiv.symm (paddedPorts hd words pos)) := by
  let L := paddedButterflyLevel hh d
  let u := numberedButterflyPosition h pos
  let g (s : Fin d ⊕ Fin d) : List Bool := List.ofFn (words (L.halfArc u s))
  have empty (s : Fin d ⊕ Fin d) (slot : 2 ≤ (s.elim id id).val) : g s = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_ofFn]
    refine ite_eq_right (Nat.not_lt_of_ge ?_)
    cases s with
    | inl i => exact slot
    | inr i =>
      have arrive : (L.route.symm ((u.1, i), u.2)).1.2 = i :=
        (congrArg Prod.snd (paddedButterflyLevel_base hh d _)).symm.trans
          (congrArg (fun a => a.1.2) (L.route.apply_symm_apply ((u.1, i), u.2)))
      exact slot.trans_eq (congrArg Fin.val arrive.symm)
  have split : levelRec L u words = (List.ofFn fun i => g (.inl i)).flatten ++
      (List.ofFn fun i => g (.inr i)).flatten := by
    rw [levelRec, List.ofFn_add, List.flatten_append]
    congr 1
    · exact congrArg List.flatten (congrArg List.ofFn (funext fun i =>
        ofFn_words_congr words (congrArg (L.halfArc u) (finSumFinEquiv_symm_apply_castAdd i))))
    · exact congrArg List.flatten (congrArg List.ofFn (funext fun i =>
        ofFn_words_congr words (congrArg (L.halfArc u) (finSumFinEquiv_symm_apply_natAdd i))))
  rw [split, flatten_ofFn_two hd _ (fun i => empty (.inl i)),
    flatten_ofFn_two hd _ (fun i => empty (.inr i)), BitString.ofFn_blocksEquiv_symm]
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc, ofFn_paddedPorts hh hd]
  rfl

/-- The literal relay request of the position `pos` before its ports: the relay request with the
private word width `W`, the relay processor's clock `55 * inputPortSize h low r k w + 58` and the
initial registers of the relay scan as its only words. -/
@[expose] def relayLead (h low r k w : ℕ) (pos : Position h) (W : ℕ) : List Bool :=
  let L := RelayScan.physical pos.1 low (tickWidth r k w + memoryWidth h low w) relayBase
  RelayScan.requestEncoding
    (W, 55 * inputPortSize h low r k w + 58, List.ofFn (RelayScan.initial L (fun _ => 0)).regs)

/-- The relay lead followed by the four framed ports is the relay request of the ports. -/
private theorem relayLead_append {h low r k w W : ℕ} (pos : Position h)
    (ports : Fin 4 → BitString (inputPortSize h low r k w)) :
    relayLead h low r k w pos W ++ (List.ofFn (BitString.blocksEquiv.symm ports)).flatMap
        (fun b => if b then delimit (encNat 1) else delimit (encNat 0)) =
      RelayScan.requestEncoding (W, 55 * inputPortSize h low r k w + 58, relayWords pos ports) := by
  have framed (bits : List Bool) : encList encNat (bits.map Bool.toNat) =
      bits.flatMap fun b => if b then delimit (encNat 1) else delimit (encNat 0) := by
    change (bits.map Bool.toNat).flatMap (delimit ∘ encNat) = _
    rw [List.flatMap_map]
    exact congrArg (List.flatMap · bits) (funext fun b => by cases b <;> rfl)
  rw [BitString.ofFn_blocksEquiv_symm, List.ofFn_eq_map, ← List.flatMap_def]
  simp only [RelayScan.requestEncoding, relayWords, encProd_apply, encList_append,
    relayLead, List.append_assoc, ← framed, List.map_flatMap, List.map_ofFn]
  rfl

/-- **The relay request on the four ports checks the relay factor.** Let `tm` decide the port
checks from `threshold ≤ n` on, and let `v` be a position at a nonzero cursor with a padded
assignment `words`. Let the end of the four port buffers,
`relayBase + 4 * inputPortSize h low r k w`, plus `2 * (h + low)` fit in the private word width
`W`, let the relay processor's `55 * inputPortSize h low r k w + 58` steps be at most `n ^ 2`,
and let `W < n`. Then the relay verifier `tm`, run for `n ^ 20` steps, accepts the relay lead
followed by the four ports of `v`, each bit framed, exactly when the tensor of the physical clock
on the padded level is one at `v`. This holds over every nontrivial commutative semiring and for
every terminal weight `g`. -/
theorem portRelay_accepts {tapes : ℕ} {Q : Type} [Fintype Q] (e : Q ↪ ℕ)
    {tm : MultiTapeTM tapes Bool Q} {threshold n h d low t r k w W : ℕ} {K : Type*}
    [CommSemiring K] [Nontrivial K] (relay : VerifiesOldRelay threshold tm) (bucket : Desc)
    (hh : 2 ≤ h) (hd : 2 ≤ d)
    (pre : List (BitString (EventOutput.outputWidth w))) (cap : pre.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : PublicWiring.Row r k) (g : Result r → K)
    (v : Position h) (hv : v.1.val ≠ 0)
    (words : (a : BinaryLane.Arc h d h) →
      BitString (paddedButterflyWidth (inputPortSize h low r k w) a))
    (ready : threshold ≤ n)
    (room : Fits W (relayBase + 4 * inputPortSize h low r k w + 2 * (h + low)))
    (clock : 55 * inputPortSize h low r k w + 58 ≤ n ^ 2) (width : W + 1 ≤ n) :
    requestAccepts bucket (desc e eBit tm) (n ^ 20)
        (true, relayLead h low r k w v W ++
          (List.ofFn (BitString.blocksEquiv.symm (paddedPorts hd words v))).flatMap
            (fun b => if b then delimit (encNat 1) else delimit (encNat 0))) = true ↔
      (paddedButterflyNetwork hh hd (ordinalEquiv h low _)
        (Neighbors.mask (physicalSchedule h low r k w)) (fun _ _ => true)
        (FreeInput.localFactor (physicalSchedule h low r k w) (physicalRows pre cap.le start)
          (lastWeight pre.length cap start g)
          (physicalFinish (t := t) pre.length cmp control alu p start))).tensor
        (numberedButterflyPosition h v) words = 1 := by
  rw [relayLead_append, paddedButterflyNetwork_tensor]
  exact VerifiesOldRelay.requestAccepts_iff e relay bucket pre cap cmp control alu p start g v hv
    (readPaddedButterflyBits hd (ordinalEquiv h low _) words) (paddedPorts hd words v)
    (paddedPorts_apply hd _ words v) ready room clock width

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
