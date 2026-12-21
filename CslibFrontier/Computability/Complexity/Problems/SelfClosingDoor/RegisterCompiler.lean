/-
Copyright (c) 2026 Xuyang Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuyang Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SelfClosingDoor.RegisterEncoding
import CslibFrontier.Computability.Complexity.Problems.SelfClosingDoor.Wiring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Compiling Boolean register programs to symmetric self-closing doors

One door stores each register. Its tunnels form a directed cycle with two wiring arcs. Each
instruction opens a private return marker, enters the register's guarded tunnel, and returns
only from the side representing its prescribed written value. Diode doors implement the
wiring. Arbitrary extra core cycles preserve the guard and return contract.

The compiler traverses the explicit register, instruction and jump lists. Enumerated indices
are unary counters converted to binary labels before the constant-size location arithmetic.
This original construction implements [AniBosboomDemaineEtAl2021, Section 2.1].

## Main definitions

* `RegisterProgram.compile`: the explicit door network of a register program.

## Main results

* `RegisterProgram.compile_reachability_iff`: the network accepts exactly the program's runs.
* `RegisterProgram.computableInPolyTime_compile`: compilation is polynomial-time.

## References

* [Ani et al.][AniBosboomDemaineEtAl2021, Section 2.1]
-/

public section

namespace Cslib.Complexity.SelfClosingDoor.RegisterProgram

namespace Compiler

/-- External control labels occupy residue zero modulo six. -/
private def external (v : ℕ) : ℕ := 6 * v

/-- A private instruction entry occupies residue one modulo six. -/
private def entry (j : ℕ) : ℕ := 6 * j + 1

/-- The register tunnel enabled by `b` starts in residue two or four modulo six. -/
private def input (r : ℕ) (b : Bool) : ℕ := 6 * r + if b then 4 else 2

/-- The corresponding tunnel exits in residue three or five modulo six. -/
private def output (r : ℕ) (b : Bool) : ℕ := input r b + 1

/-- A register door flips its bit between the two halves of its directed core cycle. -/
private def registerDoor (r : ℕ) (b : Bool) : Door :=
  ⟨⟨input r false, output r false⟩, ⟨input r true, output r true⟩, b⟩

/-- An instruction's return latch opens only at its private entry. -/
private def markerDoor (j : ℕ) (i : Instruction) : Door :=
  ⟨⟨entry j, entry j⟩,
    ⟨output i.register (!i.write), external i.target⟩, false⟩

/-- Register doors, in the same order as the program's initial registers. -/
private def registerDoors (p : Program) : List Door :=
  p.initial.zipIdx.map fun (b, r) => registerDoor r b

/-- Return markers, in the same order as the program's instructions. -/
private def markerDoors (p : Program) : List Door :=
  p.instructions.zipIdx.map fun (i, j) => markerDoor j i

/-- The two directed connectors of each register's core cycle. -/
private def coreWiring (p : Program) : List Tunnel :=
  (List.range p.initial.length).flatMap fun r =>
    [⟨output r false, input r true⟩, ⟨output r true, input r false⟩]

/-- Each instruction has a one-way entry and a one-way guarded approach to its register. -/
private def instructionWiring (p : Program) : List Tunnel :=
  p.instructions.zipIdx.flatMap fun (i, j) =>
    [⟨external i.source, entry j⟩, ⟨entry j, input i.register i.guard⟩]

/-- Source jumps, register-core connectors and guarded instruction approaches. -/
private def wiring (p : Program) : List Tunnel :=
  p.jumps.map (fun a => ⟨external a.source, external a.target⟩) ++
    coreWiring p ++ instructionWiring p

/-- The registers and return markers, before replacing directed wiring by diode doors. -/
private def principalDoors (p : Program) : List Door := registerDoors p ++ markerDoors p

end Compiler

/-- Compile an arbitrary finite register program to an explicit door network. Out-of-range
register instructions enter a core with no register door and have no successful return. -/
def compile (p : Program) : Instance :=
  Wiring.compile (Compiler.principalDoors p) (Compiler.wiring p)
    (Compiler.external p.start) (Compiler.external p.target)

open Compiler

private inductive Place where
  | external (v : ℕ)
  | entry (j : ℕ)
  | input (r : ℕ) (b : Bool)
  | output (r : ℕ) (b : Bool)
  deriving DecidableEq

private def Place.code : Place → ℕ
  | .external v => Compiler.external v
  | .entry j => Compiler.entry j
  | .input r b => Compiler.input r b
  | .output r b => Compiler.output r b

private theorem Place.code_injective : Function.Injective Place.code := by
  intro x y h
  cases x <;> cases y <;>
    simp only [Place.code, Compiler.external, Compiler.entry, Compiler.input, Compiler.output] at h
  all_goals (try split_ifs at h) <;> simp_all <;> omega

private theorem principalDoors_length (p : Program) :
    (principalDoors p).length = p.initial.length + p.instructions.length := by
  simp [principalDoors, registerDoors, markerDoors]

private theorem register_tunnel (r : ℕ) (initial b : Bool) :
    (registerDoor r initial).tunnel b = ⟨(Place.input r b).code, (Place.output r b).code⟩ := by
  cases b <;> rfl

private theorem principal_register_get (p : Program) (r : Fin p.initial.length) :
    (principalDoors p)[r.val]'(by
      rw [principalDoors_length]
      omega) = registerDoor r.val p.initial[r] := by
  simp [principalDoors, registerDoors, List.getElem_append_left, List.getElem_zipIdx]

private theorem principal_marker_get (p : Program) (j : Fin p.instructions.length) :
    (principalDoors p)[p.initial.length + j.val]'(by
      rw [principalDoors_length]
      omega) = markerDoor j.val p.instructions[j] := by
  simp [principalDoors, registerDoors, markerDoors, List.getElem_append_right, List.getElem_zipIdx]

private def closedMarkers (p : Program) : List Bool :=
  List.replicate p.instructions.length false

private def selectedMarkers (p : Program) (j : Fin p.instructions.length) (b : Bool) :
    List Bool := (closedMarkers p).set j.val b

private theorem selectedMarkers_true {p : Program} {j k : Fin p.instructions.length} {b : Bool}
    (h : (selectedMarkers p j b).getD k.val false = true) : k = j ∧ b = true := by
  rcases eq_or_ne k j with rfl | hkj
  · exact ⟨rfl, by simpa [selectedMarkers, closedMarkers, List.getD_eq_getElem?_getD] using h⟩
  · simp [selectedMarkers, closedMarkers, List.getD_eq_getElem?_getD,
      List.getElem_set_ne (Fin.val_ne_of_ne hkj).symm] at h

private inductive Certified (p : Program) : State → Prop
  | boundary (s : State) (hr : p.Reachable p.initialState s) :
      Certified p ⟨(Place.external s.location).code, s.bits ++ closedMarkers p⟩
  | entry (s : State) (hr : p.Reachable p.initialState s)
      (j : Fin p.instructions.length) (hp : s.location = p.instructions[j].source) (m : Bool) :
      Certified p ⟨(Place.entry j.val).code, s.bits ++ selectedMarkers p j m⟩
  | ready (s : State) (hr : p.Reachable p.initialState s)
      (j : Fin p.instructions.length) (hp : s.location = p.instructions[j].source) (m : Bool) :
      Certified p ⟨(Place.input p.instructions[j].register p.instructions[j].guard).code,
        s.bits ++ selectedMarkers p j m⟩
  | input (s : State) (hr : p.Reachable p.initialState s)
      (j : Fin p.instructions.length) (hp : s.location = p.instructions[j].source)
      (hg : s.bits.getD p.instructions[j].register false = p.instructions[j].guard)
      (hreg : p.instructions[j].register < s.bits.length) (m b : Bool) :
      Certified p ⟨(Place.input p.instructions[j].register b).code,
        s.bits.set p.instructions[j].register b ++ selectedMarkers p j m⟩
  | output (s : State) (hr : p.Reachable p.initialState s)
      (j : Fin p.instructions.length) (hp : s.location = p.instructions[j].source)
      (hg : s.bits.getD p.instructions[j].register false = p.instructions[j].guard)
      (hreg : p.instructions[j].register < s.bits.length) (m b : Bool) :
      Certified p ⟨(Place.output p.instructions[j].register b).code,
        s.bits.set p.instructions[j].register (!b) ++ selectedMarkers p j m⟩

private theorem Certified.step_door {p : Program} {u v : State}
    (hs : Certified p u) (hstep : SelfClosingDoor.Step (principalDoors p) u v) :
    Certified p v := by
  obtain ⟨hval, i, hp, rfl⟩ := hstep
  clear hval
  by_cases hi : i.val < p.initial.length
  · simp only [Fin.getElem_fin, principal_register_get p ⟨i.val, hi⟩, register_tunnel] at hp ⊢
    cases hs <;> dsimp only at hp ⊢
    case ready s hr j hsrc m =>
      have hir : i.val < s.bits.length := hr.length rfl ▸ hi
      rw [List.getD_append _ _ _ _ hir] at hp ⊢
      obtain ⟨hri, hg⟩ := Place.input.inj (Place.code_injective hp)
      simpa only [List.set_append_left _ _ hir, hri, hg] using
        Certified.output s hr j hsrc (hri ▸ hg.symm) (hri ▸ hir) m (s.bits.getD i.val false)
    case input s hr j hsrc hg hreg m b =>
      have hir : i.val < (s.bits.set p.instructions[j].register b).length :=
        (List.length_set.trans (hr.length rfl)) ▸ hi
      rw [List.getD_append _ _ _ _ hir] at hp ⊢
      obtain ⟨hri, hb⟩ := Place.input.inj (Place.code_injective hp)
      rw [List.set_append_left _ _ hir, ← hb]
      simpa only [hri, List.set_set] using Certified.output s hr j hsrc hg hreg m b
    all_goals cases Place.code_injective hp
  · let j : Fin p.instructions.length := ⟨i.val - p.initial.length,
      Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hi) (principalDoors_length p ▸ i.isLt)⟩
    have hd : (principalDoors p)[i.val] = markerDoor j.val p.instructions[j] := by
      simpa only [j, Nat.add_sub_of_le (Nat.not_lt.1 hi)] using principal_marker_get p j
    simp only [Fin.getElem_fin, hd, markerDoor, Door.tunnel] at hp ⊢
    cases hbit : u.bits.getD i.val false <;>
      simp only [hbit, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] at hp ⊢
    · change u.location = (Place.entry j.val).code at hp
      cases hs <;> dsimp only at hp ⊢
      case entry s hr k hsrc m =>
        obtain rfl : k = j := Fin.ext (Place.entry.inj (Place.code_injective hp))
        simpa only [List.set_append_right _ _ (hr.length rfl ▸ Nat.not_lt.1 hi), hr.length rfl,
          selectedMarkers, j, List.set_set, Place.code] using Certified.entry s hr j hsrc true
      all_goals cases Place.code_injective hp
    · change u.location =
        (Place.output p.instructions[j].register (!p.instructions[j].write)).code at hp
      cases hs <;> dsimp only at hp hbit ⊢
      case output s hr k hsrc hg hreg m b =>
        have hge : (s.bits.set p.instructions[k].register (!b)).length ≤ i.val :=
          (List.length_set.trans (hr.length rfl)) ▸ Nat.not_lt.1 hi
        simp only [List.getD_append_right _ _ _ _ hge, List.set_append_right _ _ hge,
          List.length_set, hr.length rfl] at hbit ⊢
        obtain ⟨rfl, rfl⟩ := selectedMarkers_true (k := j) hbit
        obtain ⟨_, hb⟩ := Place.output.inj (Place.code_injective hp)
        simpa only [hb, Bool.not_not, selectedMarkers, j, List.set_set, closedMarkers,
          List.set_replicate_self, Place.code, Fin.getElem_fin] using
          Certified.boundary _ (hr.tail ⟨hr.length rfl,
            .inr ⟨_, List.getElem_mem j.isLt, hreg, hsrc, hg, rfl⟩⟩)
      all_goals cases Place.code_injective hp

private theorem Certified.step_wire {p : Program} {u : State} {a : Tunnel}
    (hs : Certified p u) (ha : a ∈ wiring p) (hp : u.location = a.source) :
    Certified p ⟨a.target, u.bits⟩ := by
  simp only [wiring, coreWiring, instructionWiring, List.mem_append, List.mem_map,
    List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with ((⟨b, hb, rfl⟩ | ⟨r, _, hcore⟩) | ⟨⟨inst, j⟩, hj, hia⟩)
  · change u.location = (Place.external b.source).code at hp
    cases hs <;> dsimp only at hp ⊢
    case boundary s hr => exact .boundary _ (hr.tail ⟨hr.length rfl,
      .inl ⟨b, hb, Place.external.inj (Place.code_injective hp), rfl⟩⟩)
    all_goals cases Place.code_injective hp
  · obtain ⟨b, rfl⟩ : ∃ b, a = ⟨(Place.output r b).code, (Place.input r (!b)).code⟩ :=
      hcore.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    cases hs <;> dsimp only at hp ⊢
    case output s hr k hsrc hg hreg m b' =>
      obtain ⟨hri, rfl⟩ := Place.output.inj (Place.code_injective hp)
      simpa only [hri] using Certified.input s hr k hsrc hg hreg m (!b')
    all_goals cases Place.code_injective hp
  · obtain ⟨hb, hinst⟩ := List.mem_zipIdx' hj
    rcases hia with rfl | rfl
    · change u.location = (Place.external inst.source).code at hp
      cases hs <;> dsimp only at hp ⊢
      case boundary s hr =>
        simpa only [selectedMarkers, closedMarkers, List.set_replicate_self, Place.code] using
          Certified.entry s hr ⟨j, hb⟩ (hinst ▸ Place.external.inj (Place.code_injective hp)) false
      all_goals cases Place.code_injective hp
    · change u.location = (Place.entry j).code at hp
      cases hs <;> dsimp only at hp ⊢
      case entry s hr k hsrc m =>
        obtain rfl : k = ⟨j, hb⟩ := Fin.ext (Place.entry.inj (Place.code_injective hp))
        simpa only [Place.code, hinst, Fin.getElem_fin] using Certified.ready s hr ⟨j, hb⟩ hsrc m
      all_goals cases Place.code_injective hp

private theorem wire_step {p : Program} {bits : List Bool}
    (hv : bits.length = p.initial.length + p.instructions.length) {a : Tunnel} (ha : a ∈ wiring p) :
    Wiring.Step (principalDoors p) (wiring p) ⟨a.source, bits⟩ ⟨a.target, bits⟩ :=
  .inr ⟨by simp [State.Valid, principalDoors_length, hv], a, ha, rfl, rfl⟩

private theorem reg_step {p : Program} {regs marks : List Bool}
    (hr : regs.length = p.initial.length) (hm : marks.length = p.instructions.length)
    (r : Fin p.initial.length) (b : Bool) (hb : regs.getD r.val false = b) :
    Wiring.Step (principalDoors p) (wiring p)
      ⟨input r.val b, regs ++ marks⟩ ⟨output r.val b, regs.set r.val (!b) ++ marks⟩ := by
  have hi : r.val < regs.length := by omega
  have hbits := (List.getD_append regs marks false r.val hi).trans hb
  exact .inl ⟨by simp [State.Valid, principalDoors_length, hr, hm],
    ⟨r.val, by simp [principalDoors_length, Nat.lt_add_right _ r.isLt]⟩,
    by simp only [Fin.getElem_fin, principal_register_get, hbits, register_tunnel, Place.code],
    by simp only [Fin.getElem_fin, principal_register_get, hbits, register_tunnel, Place.code,
      List.set_append_left _ _ hi]⟩

private theorem marker_step {p : Program} {regs marks : List Bool}
    (hr : regs.length = p.initial.length) (hm : marks.length = p.instructions.length)
    (j : Fin p.instructions.length) (b : Bool) (hb : marks.getD j.val false = b) :
    let d := markerDoor j.val p.instructions[j]
    Wiring.Step (principalDoors p) (wiring p)
      ⟨(d.tunnel b).source, regs ++ marks⟩ ⟨(d.tunnel b).target, regs ++ marks.set j.val (!b)⟩ := by
  have hi : regs.length ≤ p.initial.length + j.val := by omega
  have hbits : (regs ++ marks).getD (p.initial.length + j.val) false = b := by
    rw [List.getD_append_right _ _ _ _ hi, hr, Nat.add_sub_cancel_left, hb]
  exact .inl ⟨by simp [State.Valid, principalDoors_length, hr, hm],
    ⟨p.initial.length + j.val, by simp [principalDoors_length]⟩,
    by simp only [Fin.getElem_fin, principal_marker_get, hbits],
    by simp only [Fin.getElem_fin, principal_marker_get, hbits, List.set_append_right _ _ hi, hr,
      Nat.add_sub_cancel_left]⟩

private def boundary (p : Program) (s : State) : State :=
  ⟨external s.location, s.bits ++ closedMarkers p⟩

private theorem wiring_instruction_path (p : Program) (j : Fin p.instructions.length)
    (s t : State) (hs : s.bits.length = p.initial.length) (hi : p.instructions[j].Step s t) :
    Wiring.Reachable (principalDoors p) (wiring p) (boundary p s) (boundary p t) := by
  let inst := p.instructions[j]
  obtain ⟨hr, hsource, hguard, rfl⟩ := hi
  let r : Fin p.initial.length := ⟨inst.register, hs ▸ hr⟩
  have hmem {a} (ha : a ∈ [⟨external inst.source, entry j.val⟩,
      ⟨entry j.val, input inst.register inst.guard⟩]) : a ∈ wiring p := List.mem_append_right _
    (List.mem_flatMap.mpr ⟨(inst, j.val), by simp [inst, List.mk_mem_zipIdx_iff_getElem?], ha⟩)
  have hm : (selectedMarkers p j true).length = p.instructions.length :=
    List.length_set.trans List.length_replicate
  have hfirst := (((Relation.ReflTransGen.single (a := boundary p s) (by
      simpa only [boundary, hsource, markerDoor, Door.tunnel, Bool.false_eq_true, ↓reduceIte] using
        wire_step (by simp [hs, closedMarkers]) (hmem List.mem_cons_self))).tail
    (marker_step (marks := closedMarkers p) hs List.length_replicate j false
      (by simp [closedMarkers, List.getD_eq_getElem?_getD]))).tail
    (wire_step (by simp [hs, hm]) (hmem (List.mem_cons_of_mem _ List.mem_cons_self)))).tail
    (reg_step hs hm r inst.guard hguard)
  suffices Wiring.Reachable (principalDoors p) (wiring p) (boundary p s)
      ⟨output inst.register (!inst.write),
        s.bits.set inst.register inst.write ++ selectedMarkers p j true⟩ by
    simpa only [boundary, selectedMarkers, closedMarkers, markerDoor, Door.tunnel, ↓reduceIte,
      Bool.not_true, List.set_set, List.set_replicate_self] using this.tail (marker_step
      (by simp [hs]) hm j true
      (by simp [selectedMarkers, closedMarkers, List.getD_eq_getElem?_getD, j.isLt]))
  by_cases hsame : inst.guard = inst.write
  · simpa only [r, hsame, Bool.not_not, List.set_set, selectedMarkers] using
      (hfirst.tail (wire_step (a := ⟨output r.val inst.guard, input r.val (!inst.guard)⟩)
        (by simp [hs, hm]) (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨r.val, List.mem_range.mpr r.isLt, by cases inst.guard <;> simp⟩))))).tail
        (reg_step (by simp [hs]) hm r (!inst.guard)
          (by rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hr, Option.getD_some]))
  · simpa only [r, Bool.eq_not_of_ne hsame, Bool.not_not, selectedMarkers] using hfirst

private theorem wiring_program_path {p : Program} {s t : State}
    (hs : s.bits.length = p.initial.length) (hr : p.Reachable s t) :
    Wiring.Reachable (principalDoors p) (wiring p) (boundary p s) (boundary p t) := by
  induction hr with
  | refl => exact .refl
  | @tail u v hprefix hstep ih =>
    have hu := Program.Reachable.length hprefix hs
    rcases hstep.2 with ⟨a, ha, hsrc, rfl⟩ | ⟨i, hi, hist⟩
    · exact ih.tail (by
        simpa only [boundary, hsrc] using wire_step (by simp [hu, closedMarkers])
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, ha, rfl⟩))))
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
      exact ih.trans (wiring_instruction_path p ⟨j, hj⟩ u v hu hist)

private theorem principal_initial (p : Program) :
    (principalDoors p).map Door.initial = p.initial ++ closedMarkers p := by
  simp [principalDoors, registerDoors, markerDoors, registerDoor, markerDoor,
    List.zipIdx_map_fst, List.map_const', Function.comp_def, closedMarkers]

/-- The explicit symmetric-door network accepts precisely the executions of its register
program, including instructions with out-of-range register indices. -/
theorem compile_reachability_iff (p : Program) :
    compile p ∈ SelfClosingDoor.Reachability ↔ p.Accepts := by
  rw [compile, Wiring.compile_reachability_iff, principal_initial]
  refine ⟨fun ⟨t, hr, hp⟩ => ?_,
    fun ⟨t, hr, hp⟩ => ⟨boundary p t, wiring_program_path rfl hr, congrArg external hp⟩⟩
  have hc : Certified p t := hr.rec (.boundary _ .refl) fun _ hstep ih =>
    hstep.elim ih.step_door fun ⟨_, _, ha, hloc, h⟩ => h ▸ ih.step_wire ha hloc
  change t.location = (Place.external p.target).code at hp
  cases hc <;> dsimp only at hp
  case boundary source hr' => exact ⟨source, hr', Place.external.inj (Place.code_injective hp)⟩
  all_goals cases Place.code_injective hp

open _root_.Turing.MultiTapeTM Compiler

/-- The complete explicit door network of a finite register program is computable in
polynomial time, with binary labels and the explicitly listed register contents. -/
@[fun_prop] theorem computableInPolyTime_compile :
    ComputableInPolyTime compile encProgram encInstance := by
  have _ : ComputableInPolyTime Program.initial encProgram (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp (by polytime)
  have _ : ComputableInPolyTime (fun q : Bool × ℕ => registerDoor q.2 q.1)
      (encProd encBool encUnary) encDoor := by polytime [registerDoor, output, input]
  have _ : ComputableInPolyTime (fun q : Instruction × ℕ => markerDoor q.2 q.1)
      (encProd encInstruction encUnary) encDoor :=
    by polytime [markerDoor, entry, external, output, input]
  have _ : ComputableInPolyTime coreWiring encProgram (encList encTunnel) :=
    by polytime [coreWiring, output, input]
  have _ : ComputableInPolyTime instructionWiring encProgram (encList encTunnel) :=
    by polytime [instructionWiring, external, entry, input]
  polytime [compile, Wiring.compile, Wiring.diode, principalDoors, registerDoors, markerDoors,
    wiring, external]

end Cslib.Complexity.SelfClosingDoor.RegisterProgram
