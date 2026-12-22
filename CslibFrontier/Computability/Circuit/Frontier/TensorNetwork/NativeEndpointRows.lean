/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.ExactNotation
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSlotEndpoint
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGroupedCount
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeyRows
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.Fits
/-!
# Recording the two-word sort input for child endpoints

For either orientation a linear scan emits each numbered endpoint and
the original ordinal of its slot. It reads only the first three words
of each six-word slot row and one descriptor word per motif.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeEndpointRows

open WordRAM ShrinkVertexStep Geometry SixPartyLayout

private abbrev bank : Fin 33 → Fin 57 := Fin.castAdd 24
private abbrev low : Fin 15 → Fin 57 := Fin.castAdd 42
private abbrev saved (h : Fin 15) : Fin 57 := Fin.natAdd 33 (Fin.castAdd 9 h)
private abbrev desc : Fin 57 := 18
private abbrev slotPtr : Fin 57 := 32
private abbrev answer : Fin 57 := bank NativeRoleAddress.result
private abbrev ix : Fin 57 := 48
private abbrev count : Fin 57 := 49
private abbrev slots : Fin 57 := 50
private abbrev descriptors : Fin 57 := 51
private abbrev dest : Fin 57 := 52
private abbrev one : Fin 57 := 53
private abbrev two : Fin 57 := 54
private abbrev six : Fin 57 := 55
private abbrev ptr : Fin 57 := 56

private def setup : Code .exact 57 :=
  ram_exact[slotPtr ← ix * six; slotPtr ← slots + slotPtr; desc ← descriptors]
private def store : Code .exact 57 :=
  ram_exact[ptr ← two * ix; ptr ← dest + ptr; *ptr ← answer; ptr ← ptr + one;
    *ptr ← ix; ix ← ix + one]
private def emit (outgoing : Bool) : Code .exact 57 :=
  .seq (copyBank saved low ptr)
    (.seq setup (.seq ((NativeSlotEndpoint.code outgoing).rename bank) store))

/-- Emit the two-word (position, scratch ordinal) records consumed by counting sort. -/
def scan (outgoing : Bool) : Code .exact 57 := .loop (.lt ix count) (emit outgoing)

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
local notation "M" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "V" => (n * 2 ^ tagBits (2 ^ j) * 2 ^ r)
local notation "S" => (M * (∑ c, cutCounts (2 ^ j) out step.layout c) +
  V * (out - physicalDegree (2 ^ j) out step.layout))

/-- The endpoint bank takes the computed layout bit, the arc count and the physical addresses. -/
@[expose] def initial (T : Tables) (j r : ℕ) (flag : Bool) (arcs slotBase descBase base : ℕ)
    (mem : ℕ → ℕ) : Data 57 :=
  let args := (NativeOwner.queryInitial T j r flag 0 mem).regs
  let controls : Fin 9 → ℕ := ![0, arcs, slotBase, descBase, base, 1, 2, 6, 0]
  ⟨Fin.append (fun _ : Fin 33 => 0) (Fin.append (fun h : Fin 15 =>
    args (Fin.castAdd 3 h)) controls), mem⟩

/-- The emitter constructs each position key by executing the endpoint query on the actual
stored slot row. The original graph, CD descriptors and six-word rows are all framed. -/
theorem scan_exec {w slotBase descBase base : ℕ} (T : Tables) (outgoing : Bool)
    (width : step.geometry.Motif → Supply → ℕ) (mem : ℕ → ℕ)
    (stored : ∀ (i : Fin S) (c : Fin 3), mem (slotBase + i.val * 6 + c.val) =
      NativeSlotRecord.fields step width (step.slotRow i) (Fin.castAdd 3 c))
    (motifs : ∀ i : Fin M, mem (descBase + i.val * 4 + 2) =
      (arcNumber n _ _ (step.motifArc (step.motifAt i))).val)
    (alloc : T.Allocated n (2 ^ j) base) (graph : T.Holds step mem)
    (slotEnd : slotBase + S * 6 ≤ base) (descEnd : descBase + M * 4 ≤ base)
    (space : Fits w (base + 2 * S)) :
    let x := initial T j r step.layout S slotBase descBase base mem
    ∃ y, ExecWithin w (scan outgoing) x y (111 * S + 2) ∧ y.regs 48 = S ∧
      Realization.HoldsRecords 2 base (rows (step.endpointKey outgoing)) y.mem ∧
      ∀ k, k < base ∨ base + 2 * S ≤ k → y.mem k = mem k := by
  intro x
  let C (z : Data 57) := ∀ k : Fin 57, 33 ≤ k.val → k.val ≠ 48 → k.val < 56 →
    z.regs k = x.regs k
  apply scanKeyRows ix count (emit outgoing) (step.endpointKey outgoing) C x
    rfl (fun _ _ _ _ => rfl)
    (fun z hz => hz count (by decide) (by decide) (by decide))
  intro v i idx cfg frame
  have before (k) (h : k < base) : v.mem k = mem k := frame _ h
  obtain ⟨a, cp, am, lowArgs, untouched⟩ := copyBank_exec (B := .exact) saved low ptr
    (Fin.castAdd_injective 15 42)
    (fun h k he => absurd (congrArg Fin.val he) (by change 33 + h.val ≠ k.val; omega)) w v
  have cpHigh (k : Fin 57) (h : 33 ≤ k.val) : a.regs k = v.regs k :=
    untouched _ fun l he => absurd (show l.val = k.val from congrArg Fin.val he) (by omega)
  have arg (k : Fin 57) (h : 33 ≤ k.val := by decide) (ne : k.val ≠ 48 := by decide)
      (lt : k.val < 56 := by decide) := (cpHigh k h).trans (cfg k h ne lt)
  let p := slotBase + i.val * 6
  obtain ⟨b, setupRun, bm, rowAt, descriptorAt⟩ : ∃ b, ExecWithin w setup a b 3 ∧
      b.mem = a.mem ∧ b.regs slotPtr = p ∧ b.regs desc = descBase := by
    wram_exec [setup, (cpHigh ix (by decide)).trans idx,
      show a.regs six = 6 from arg six, show a.regs slots = slotBase from arg slots,
      show a.regs descriptors = descBase from arg descriptors]
    exact ⟨rfl, rfl, rfl⟩
  have below (z) (h : z < base) : b.mem z = mem z :=
    (congrFun bm _).trans ((congrFun am _).trans (before _ h))
  have ready : NativeOwner.QueryReady T j r step.layout 0
      ((b.comap bank).comap (Fin.castAdd 15)) := by
    intro h hh
    let k : Fin 15 := ⟨h.val, hh⟩
    have copied := lowArgs k
    have eq : (Fin.castAdd 3 k : Fin 18) = h := Fin.ext rfl
    have input : x.regs (saved k) = (NativeOwner.queryInitial T j r step.layout 0 mem).regs h := by
      simp only [x, initial, saved, Fin.append_right, Fin.append_left, eq]
    have sv := cfg (saved k) (by change 33 ≤ 33 + k.val; omega)
      (by change 33 + k.val ≠ 48; omega)
      (by change 33 + k.val < 56; omega)
    have kept := setupRun.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun q => q.val < 15) (by decide) (low k) k.isLt)
    exact kept.trans (copied.trans (sv.trans input))
  have vrows (c : Fin 3) : b.mem (p + c.val) =
      NativeSlotRecord.fields step width (step.slotRow i) (Fin.castAdd 3 c) :=
    (below _ (by dsimp [p]; omega)).trans (stored i c)
  have vdesc (j : Fin M) := (below (descBase + j.val * 4 + 2)
    (by omega)).trans (motifs j)
  have vg := graph.of_agree alloc below
  have query := NativeSlotEndpoint.exec (w := w) T step outgoing width (step.slotRow i)
    (b.comap bank) rowAt descriptorAt ready vrows vdesc alloc vg (by fits) (by fits) (by fits)
  obtain ⟨u, called, ⟨um, keyWord⟩, leave⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 33 24) query
  have stable (k : Fin 57) (h : 33 ≤ k.val) : u.regs k = v.regs k :=
    (leave k fun j he => absurd (show j.val = k.val from congrArg Fin.val he) (by omega)).trans
      ((setupRun.regs_eq (Code.preserves_of_preservesAllPred (P := fun q => 33 ≤ q.val)
        (by decide) k h)).trans (cpHigh k h))
  obtain ⟨y, run, idx', write⟩ : ∃ y, ExecWithin w store u y 6 ∧ y.regs ix = i.val + 1 ∧
      y.mem = Function.update (Function.update u.mem (base + 2 * i.val)
        (step.slotGroup outgoing (step.slotRow i)).val)
        (base + 2 * i.val + 1) i.val := by
    wram_exec [store, (stable ix (by decide)).trans idx,
      show u.regs one = 1 from
        (stable _ (by decide)).trans (cfg _ (by decide) (by decide) (by decide)),
      show u.regs two = 2 from
        (stable _ (by decide)).trans (cfg _ (by decide) (by decide) (by decide)),
      show u.regs dest = base from
        (stable _ (by decide)).trans (cfg _ (by decide) (by decide) (by decide)),
      show u.regs answer = (step.slotGroup outgoing (step.slotRow i)).val from keyWord]
    exact ⟨rfl, rfl⟩
  refine ⟨y, cp.seq (setupRun.seq (called.seq run)), idx', fun k hk hne hlt =>
    (run.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => 33 ≤ k.val ∧ k.val ≠ 48 ∧ k.val < 56) (by decide) k ⟨hk, hne, hlt⟩)).trans
      ((stable k hk).trans (cfg k hk hne hlt)), ?_⟩
  rw [endpointKey, Function.comp_apply, write, show u.mem = v.mem from um.trans (bm.trans am)]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeEndpointRows
