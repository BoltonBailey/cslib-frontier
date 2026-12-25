/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalOwnerVerdict
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketInput
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorPrivateMachine
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Realization.Program
import CslibFrontier.Computability.WordRAM.Turing.Overhead
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# One fixed machine checks the relay factors of the physical clock

Away from cursor zero, the tensor of the physical clock
(`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock.physicalNetwork`) is one exactly when the
four port words at the position pass the padding and relay checks, and zero otherwise. The native
scan `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.RelayScan.code` decides these checks from the
four words in memory. This file turns the scan into a single multitape machine that decides the
checks at every position, and runs it as the relay verifier of the owner verdict
`Cslib.Circuits.Frontier.ShrinkPacking.Recipe.requestAccepts`.

The machine reads a request: the private word width in unary, a clock allowance in binary, then
the input words of the relay processor. These words are the 25 initial registers of the scan
followed by the four port words, one word per bit. A fixed loader moves the registers into place
and runs the scan. The framed private clock
`Cslib.Circuits.Frontier.SixPartyLayout.NativeRawLocalJob.exists_framed_privateClock` simulates the
loaded program within `n ^ 20` steps, once the port buffers fit the word width, the relay
processor's steps are at most `n ^ 2` and the word width is below `n`. The relay factors are among
the old factors that a local job checks with its owner verdict, hence the names.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.RelayScan.requestEncoding`: the request
  format of the relay machine.
* `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.relayWords`: the input words of the relay
  processor at a position.
* `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.VerifiesOldRelay`: a machine decides the padding
  and relay checks of the old relay factors at every position.

## Main results

* `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.exists_verifiesOldRelay`: one fixed machine decides
  the checks at every position.
* `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.VerifiesOldRelay.requestAccepts_iff`: at a
  nonzero cursor, the owner verdict's relay request accepts exactly when the clock's tensor is
  one.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Routing the rows” (pp. 61–62) and “Checking the private
  counts” (p. 62)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.RelayScan

open Turing.MultiTapeTM

/-- The request of the relay machine: the word width in unary, the clock allowance in binary,
then the list of input words, each in binary. This is the request of
`Cslib.Circuits.Frontier.SixPartyLayout.NativeRawLocalJob.exists_framed_privateClock` for the
frame encoding `encList encNat`. -/
abbrev requestEncoding := encProd encUnary (encProd encNat (encList encNat))

private abbrev bankReg : Fin 25 → Fin 27 := Fin.castAdd 2

/-- Load the first 25 input words into the scan's registers, then run the scan. -/
private def processor : WordRAM.Program Basis.exact 27 :=
  (Code.seq (Realization.inputPrefix 25 26 bankReg) (code.rename bankReg)).program (bankReg 19)

/-- Loading the registers and halting cost at most 56 steps more than the scan. -/
private theorem processor_exec {w T : ℕ} (words : List ℕ) (x y : Data 25)
    (len : 25 ≤ words.length) (endFits : Fits w (words.length + 1))
    (regs : ∀ j : Fin 25, x.regs j = words.getD j.val 0)
    (mem : x.mem = (Data.init words : Data 25).mem) (run : ExecWithin w code x y T) :
    ∃ t ≤ T + 56, Executes w processor (.init words) (y.regs 19) t := by
  obtain ⟨out, ⟨steps, ht, hr⟩, view⟩ := run.inputPrefix_seq_rename words len endFits regs mem
  have hv : out.regs (bankReg 19) = y.regs 19 := congrFun (congrArg Data.regs view) 19
  exact ⟨steps + 1, by omega, hv ▸ hr.executes (bankReg 19)⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.RelayScan

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers SlotDirection
open Butterfly.PhysicalBucket (inputPortSize)
open Turing Turing.MultiTapeTM Universal

/-- The address of the first port word in the relay processor's memory, after the input length
and the 25 register words. -/
abbrev relayBase : ℕ := 26

/-- The input words of the relay processor at `pos`: the 25 initial registers of the scan, then the
four port words `ports`, one word per bit. -/
@[expose] def relayWords {h low r k w : ℕ} (pos : Position h)
    (ports : Fin 4 → BitString (inputPortSize h low r k w)) : List ℕ :=
  let L := RelayScan.physical pos.1 low (tickWidth r k w + memoryWidth h low w) relayBase
  List.ofFn (RelayScan.initial L (fun _ => 0)).regs ++
    (List.finRange 4).flatMap (fun i => List.ofFn fun j => (ports i j).toNat)

private theorem relayWords_length {h low r k w : ℕ} (pos : Position h)
    (ports : Fin 4 → BitString (inputPortSize h low r k w)) :
    (relayWords pos ports).length = 25 + 4 * inputPortSize h low r k w := by
  simp [relayWords, List.length_flatMap, List.map_const']
  omega

private theorem relayWords_reg {h low r k w : ℕ} (pos : Position h)
    (ports : Fin 4 → BitString (inputPortSize h low r k w)) (j : Fin 25) :
    let L := RelayScan.physical pos.1 low (tickWidth r k w + memoryWidth h low w) relayBase
    (RelayScan.initial L (Data.init (relayWords pos ports) : Data 25).mem).regs j =
      (relayWords pos ports).getD j.val 0 := by
  intro L
  unfold relayWords
  rw [List.getD_append _ _ _ _ (by simpa only [List.length_ofFn] using j.isLt),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
    List.getElem_ofFn]
  rfl

private theorem relayWords_read {h low r k w : ℕ} (pos : Position h)
    (ports : Fin 4 → BitString (inputPortSize h low r k w)) (i : Fin 4)
    (j : Fin (inputPortSize h low r k w)) :
    (Data.init (relayWords pos ports) : Data 25).mem
      (relayBase + i.val * inputPortSize h low r k w + j.val) = (ports i j).toNat := by
  let L := RelayScan.physical pos.1 low (tickWidth r k w + memoryWidth h low w) relayBase
  have read := Data.init_mem_flatMap_finRange (r := 25)
    (List.ofFn (RelayScan.initial L (fun _ => 0)).regs) (fun i j => (ports i j).toNat) i j
  simpa only [relayWords, List.ofFn_eq_map, List.length_map, List.length_finRange,
    ← Nat.add_assoc, L, relayBase] using read

/-- The relay processor's memory holds the outgoing and incoming port bits at the scan's
addresses. -/
private theorem relayRows_ordinal {h low r k w : ℕ} (v : Position h)
    (ports : Fin 4 → BitString (inputPortSize h low r k w))
    (bits : Butterfly.Arc h → Port h low r k w → Bool)
    (reads : ∀ i j, ports i j = bits (packetArc v i) ((ordinalEquiv h low _).symm j)) :
    let L := RelayScan.physical v.1 low (tickWidth r k w + memoryWidth h low w) relayBase
    let mem := (Data.init (relayWords v ports) : Data 25).mem
    (∀ b s, mem (L.outBase b + ordinal s) = (bits (v, b) s).toNat) ∧
      ∀ b s, mem (L.incBase b + ordinal s) = (bits (incoming v b) s).toNat := by
  intro L mem
  have port (i : Fin 4) (a : Butterfly.Arc h) (arc : packetArc v i = a) (s : Port h low r k w) :
      mem (relayBase + i.val * inputPortSize h low r k w + ordinal s) = (bits a s).toNat := by
    rw [← ordinalEquiv_val s, show mem _ = _ from relayWords_read v ports i (ordinalEquiv _ _ _ s),
      reads, Equiv.symm_apply_apply, arc]
  exact ⟨fun b => port ⟨b.toNat, (Bool.toNat_lt b).trans (by decide)⟩ (v, b) (by cases b <;> rfl),
    fun b => port ⟨2 + b.toNat, by have := Bool.toNat_lt b; omega⟩ (incoming v b)
      (by cases b <;> rfl)⟩

/-- A word width that holds the port buffers holds every input word of the relay processor. -/
private theorem relayWords_inputFits {h low r k w W : ℕ} (pos : Position h)
    (ports : Fin 4 → BitString (inputPortSize h low r k w))
    (room : Fits W (relayBase + 4 * inputPortSize h low r k w + 2 * (h + low))) :
    InputFits W (relayWords pos ports) := by
  let width := tickWidth r k w + memoryWidth h low w
  let port := inputPortSize h low r k w
  let L := RelayScan.physical pos.1 low width relayBase
  have cursor := pos.1.isLt
  have previous := ((finRotate _).symm pos.1).isLt
  have cellsLe : cells h low ≤ port := by grind
  have widthLe : width ≤ port := Nat.le_mul_of_pos_left _ (by omega : 0 < cells h low + h)
  have gridLe : 2 ^ low ≤ cells h low := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have register (j : Fin 25) : Fits W ((RelayScan.initial L (fun _ => 0)).regs j) := by
    fin_cases j <;> dsimp [RelayScan.initial, L, RelayScan.physical, relayBase] <;> fits
  constructor
  · rw [relayWords_length]
    dsimp only [relayBase] at room
    fits
  · intro word present
    unfold relayWords at present
    rcases List.mem_append.mp present with initial | payload
    · grind
    · obtain ⟨i, _, atPort⟩ := List.mem_flatMap.mp payload
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp atPort
      cases ports i j <;> fits

/-- Once `W < n` and the request's words fit `W`, the relay request is at most `9 * n ^ 3` long,
so at most `n ^ 18` from `n = 3` on. -/
private theorem length_requestEncoding_le {n W ticks : ℕ} {words : List ℕ} (three : 3 ≤ n)
    (input : InputFits W words) (cells : words.length ≤ n ^ 2) (clock : ticks ≤ n ^ 2)
    (width : W + 1 ≤ n) :
    (RelayScan.requestEncoding (W, ticks, words)).length ≤ n ^ 18 := by
  have argc := length_encList_le_of_inputFits input
  have nativeClock := length_encNat_le_self ticks
  have leSquare : n ≤ n ^ 2 := by nlinarith
  have squareLeCube : n ^ 2 ≤ n ^ 3 := by nlinarith
  have body : (encList encNat words).length ≤ 3 * n ^ 3 := calc
    _ ≤ words.length * (2 * W + 1) := argc
    _ ≤ n ^ 2 * (3 * n) := Nat.mul_le_mul cells (by omega)
    _ = _ := by ring
  have enc : (RelayScan.requestEncoding (W, ticks, words)).length ≤ 9 * n ^ 3 := by
    enc_len [RelayScan.requestEncoding]
  have square : 9 ≤ n ^ 2 := by nlinarith
  calc
    _ ≤ 9 * n ^ 3 := enc
    _ ≤ n ^ 2 * n ^ 3 := Nat.mul_le_mul_right _ square
    _ = n ^ 5 := by rw [← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 18)

/-- `tm` decides the padding and relay checks of the physical clock from `threshold` on. These
are the relay factors among the old factors that a local job checks with
`Cslib.Circuits.Frontier.ShrinkPacking.Recipe.requestAccepts`. Let `v` be a position, with the bits
`bits` on the arcs and the four port words `ports` of the arcs at `v`. Let the end of the four port
buffers, `relayBase + 4 * inputPortSize h low r k w`, plus `2 * (h + low)` fit in `W` bits, let the
relay processor's `55 * inputPortSize h low r k w + 58` steps be at most `n ^ 2`, and let `W < n`.
Then `tm`, run for `n ^ 20` steps on the relay request of `relayWords v ports`, halts, and outputs
the encoding of `1` exactly when the outgoing and incoming ports at `v` pass the checks. -/
def VerifiesOldRelay {tapes : ℕ} {Q : Type} (threshold : ℕ)
    (tm : MultiTapeTM tapes Bool Q) : Prop :=
  ∀ {h low r k w W : ℕ} (n : ℕ) (v : Position h)
    (bits : Butterfly.Arc h → Port h low r k w → Bool)
    (ports : Fin 4 → BitString (inputPortSize h low r k w))
    (_ : ∀ i j, ports i j = bits (packetArc v i) ((ordinalEquiv h low _).symm j)),
    let port := inputPortSize h low r k w
    let ticks := 55 * port + 58
    let last := tm.runFrom
      (tm.initCfg (RelayScan.requestEncoding (W, ticks, relayWords v ports))) (n ^ 20)
    threshold ≤ n → Fits W (relayBase + 4 * port + 2 * (h + low)) → ticks ≤ n ^ 2 →
    W + 1 ≤ n →
    last.Halted ∧ (last.output = encNat 1 ↔
      Butterfly.checks (Neighbors.mask (physicalSchedule h low r k w)) (fun _ _ => true) v
        (fun b => bits (v, b)) (fun b => bits (incoming v b)))

/-- **One fixed machine decides the padding and relay checks at every position of the physical
clock.** It loads the relay request's registers, runs the native scan and is simulated by the
framed private clock. -/
theorem exists_verifiesOldRelay :
    ∃ (threshold tapes : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM tapes Bool Q),
      VerifiesOldRelay threshold tm := by
  obtain ⟨n₀, tapes, Q, finite, tm, machine⟩ :=
    Circuits.Frontier.SixPartyLayout.NativeRawLocalJob.exists_framed_privateClock
      RelayScan.processor (encList encNat) id (fun _ => 0) ComputableInOWithOutput.id'
  refine ⟨n₀, tapes, Q, finite, tm, ?_⟩
  intro h low r k w W n v bits ports reads port ticks last hN room clock width
  let words := relayWords v ports
  obtain ⟨out, inc⟩ := relayRows_ordinal v ports bits reads
  have length : words.length = 25 + 4 * port := relayWords_length v ports
  have input : InputFits W words := relayWords_inputFits v ports room
  have cells : words.length ≤ n ^ 2 := by omega
  obtain ⟨y, run, _, _, ok⟩ := RelayScan.physical_exec (Memory.sortKey (h + low) (w + 1) w) v
    (Data.init words : Data 25).mem (fun b => bits (v, b)) (fun b => bits (incoming v b)) room
    out inc
  obtain ⟨halt, eqn⟩ := machine n W ticks words (y.regs 19) hN input
    (RelayScan.processor_exec words _ y (by omega) (room.of_le (by dsimp only [relayBase]; omega))
      (relayWords_reg v ports) rfl run)
    cells clock width (length_requestEncoding_le (by nlinarith) input cells clock width)
  refine ⟨halt, ?_⟩
  rw [show last.output = encNat (y.regs 19) from eqn, encNat.injective.eq_iff]
  exact ok

/-- **The owner verdict checks a relay factor.** Let `tm` decide the port checks from
`threshold ≤ n` on, and let `ports` be the four port words of the arcs at a position `v` at a
nonzero cursor. Let the end of the four port buffers, `relayBase + 4 * inputPortSize h low r k w`,
plus `2 * (h + low)` fit in the private word width `W`, let the relay processor's
`55 * inputPortSize h low r k w + 58` steps be at most `n ^ 2`, and let `W < n`. Then the relay
request of `relayWords v ports`, tagged for the relay verifier `tm` and run for `n ^ 20` steps,
accepts exactly when the clock's tensor at `v` is one. This holds over every nontrivial
commutative semiring and for every terminal weight `g`. -/
theorem VerifiesOldRelay.requestAccepts_iff {tapes : ℕ} {Q : Type} [Fintype Q] (e : Q ↪ ℕ)
    {tm : MultiTapeTM tapes Bool Q} {threshold n h low t r k w W : ℕ} {K : Type*}
    [CommSemiring K] [Nontrivial K] (relay : VerifiesOldRelay threshold tm) (bucket : Desc)
    (pre : List (BitString (EventOutput.outputWidth w))) (cap : pre.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : PublicWiring.Row r k) (g : Result r → K)
    (v : Position h) (hv : v.1.val ≠ 0) (bits : Butterfly.Arc h → Port h low r k w → Bool)
    (ports : Fin 4 → BitString (inputPortSize h low r k w))
    (reads : ∀ i j, ports i j = bits (packetArc v i) ((ordinalEquiv h low _).symm j))
    (ready : threshold ≤ n)
    (room : Fits W (relayBase + 4 * inputPortSize h low r k w + 2 * (h + low)))
    (clock : 55 * inputPortSize h low r k w + 58 ≤ n ^ 2) (width : W + 1 ≤ n) :
    requestAccepts bucket (desc e eBit tm) (n ^ 20)
        (true, RelayScan.requestEncoding
          (W, 55 * inputPortSize h low r k w + 58, relayWords v ports)) = true ↔
      (physicalNetwork pre cap cmp control alu p start g).tensor v bits = 1 := by
  obtain ⟨halted, verdict⟩ := relay n v bits ports reads ready room clock width
  rw [requestAccepts_desc_of_halted e tm bucket _ _ _ rfl halted, decide_eq_true_eq, verdict]
  unfold physicalNetwork
  rw [tensor_of_relay _ _ _ v hv bits]
  split_ifs with good <;> simp [good]

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
