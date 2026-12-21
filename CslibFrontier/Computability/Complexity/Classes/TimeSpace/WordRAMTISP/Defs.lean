/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time.WordRAM
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.WordRAM.Footprint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Nat.LogRpow

/-!
# Simultaneous Time and Space on the Word RAM (`RAMTISP`) and Sparse Snapshots

Core definitions and structural closure properties for simultaneous deterministic time and
write-footprint space on the canonical word RAM (`Cslib.WordRAM.RAMTISP`), together with sparse
memory snapshots (`RAMWriteEntry`, `RAMSparseSnapshot`) and their `enc_structure` binary encodings.

## Main definitions

* `Cslib.WordRAM.RAMWriteEntry`, `Cslib.WordRAM.RAMSparseSnapshot`: sparse memory snapshots over a
  read-only input array, with canonical `enc_structure` encodings `encRAMWriteEntry` and
  `encRAMSparseSnapshot`, and the `Prop`-valued `RAMSparseSnapshot.WellFormed` structure.
* `Cslib.WordRAM.RunsInWriteSet`, `Cslib.WordRAM.ExecutesInWriteSpace`,
  `Cslib.WordRAM.Program.AnswersInTimeAndSpace`, `Cslib.WordRAM.Program.DecidesInTimeAndSpace`,
  `Cslib.WordRAM.UniformDecidableInTimeAndSpace`,
  `Cslib.WordRAM.UniformDecidableInTimeAndSpaceLogWord`, `Cslib.WordRAM.RAMTISP`: simultaneous
  time and write-footprint space classes on the word RAM.

## Main results

* `Cslib.WordRAM.RunsInWriteSet.runs`, `Cslib.WordRAM.RunsInWriteSet.mono`,
  `Cslib.WordRAM.RunsInWriteSet.trans`, `Cslib.WordRAM.RunsInWriteSet.modifies`,
  `Cslib.WordRAM.Runs.det`, `Cslib.WordRAM.RunsInWriteSet.inter`,
  `Cslib.WordRAM.RunsInWriteSet.split`: structural lemmas for write-footprint-bounded runs.
* `Cslib.WordRAM.RAMTISP_subset_RAMTIME`, `Cslib.WordRAM.RAMTISP_mono_of_le_mul_add`,
  `Cslib.WordRAM.RAMTISP_mono`, `Cslib.WordRAM.RAMTISP_subset_of_hom`,
  `Cslib.WordRAM.RAMTISP_self_eq_RAMTIME`, `Cslib.WordRAM.compl_mem_RAMTISP`,
  `Cslib.WordRAM.RAMTISP_polylog_subset_rpow`: closure and inclusion properties of `RAMTISP`.

## Implementation notes

* `RAMSparseSnapshot.WellFormed` is modeled as a `Prop`-valued `structure` with named fields
  (`regs_fit`, `writes_sorted`, `addr_fit`, `val_fit`) rather than a nested conjunction.
* Complement closure (`compl_mem_RAMTISP`) adds a single scratch register (initially `0`, preserved
  throughout the original program's run) and replaces each `halt i` instruction with a jump to a
  negation epilogue, preserving the exact memory write set `W` while adding at most 3 steps.
-/

public section

namespace Cslib.WordRAM

open Turing Turing.MultiTapeTM Cslib.Complexity

variable {B : Basis} {r : ℕ} {α : Type} {enc : α ↪ List Bool}

/-! ### 1. Sparse memory snapshots and encodings -/

/-- A single overwritten memory cell `(addr, val)` in a sparse word-RAM memory snapshot. -/
structure RAMWriteEntry where
  /-- Memory address written during execution. -/
  addr : ℕ
  /-- Word value stored at `addr`. -/
  val : ℕ
  deriving DecidableEq, Repr

/-- Framed binary pair encoding of `RAMWriteEntry`. -/
enc_structure encRAMWriteEntry : RAMWriteEntry where
  addr : encNat, val : encNat

/-- Sparse execution snapshot of a word-RAM program with `r` registers: program counter, register
file, and an explicit list of modified memory cells relative to the read-only input. -/
structure RAMSparseSnapshot (r : ℕ) where
  /-- Current program counter. -/
  pc : ℕ
  /-- Current register contents. -/
  regs : Fin r → ℕ
  /-- Overwritten memory entries relative to the initial input memory. -/
  writes : List RAMWriteEntry
  deriving DecidableEq

/-- Framed tuple encoding of `RAMSparseSnapshot r`. -/
enc_structure encRAMSparseSnapshot (r : ℕ) : RAMSparseSnapshot r where
  pc : encNat, regs : (encFinFn r encNat), writes : (encList encRAMWriteEntry)

namespace RAMSparseSnapshot

/-- Apply a list of memory write entries sequentially to a base memory function. -/
@[expose] def applyWrites (mem : ℕ → ℕ) : List RAMWriteEntry → ℕ → ℕ
  | [] => mem
  | e :: rest => applyWrites (Function.update mem e.addr e.val) rest

/-- Initial word-RAM memory for an input of total length `totalLen` whose nonzero prefix is `pref`
(with `mem[0] = totalLen`, `mem[j + 1] = pref.getD j 0`). -/
@[expose] def initMemOfPrefix (totalLen : ℕ) (pref : List ℕ) (a : ℕ) : ℕ :=
  match a with
  | 0 => totalLen
  | j + 1 => pref.getD j 0

/-- Reconstruct a full flat `State r` from a sparse snapshot over an input prefix and total
length. -/
@[expose] def toStatePref (totalLen : ℕ) (pref : List ℕ) (snap : RAMSparseSnapshot r) :
    State r :=
  ⟨snap.pc, ⟨snap.regs, applyWrites (initMemOfPrefix totalLen pref) snap.writes⟩⟩

/-- Reconstruct a full flat `State r` from a sparse snapshot over an explicit `input : List ℕ`. -/
@[expose] def toState (input : List ℕ) (snap : RAMSparseSnapshot r) : State r :=
  snap.toStatePref input.length input

/-- Finite set of addresses listed in a sparse snapshot. -/
@[expose] def addrSet (snap : RAMSparseSnapshot r) : Finset ℕ :=
  (snap.writes.map RAMWriteEntry.addr).toFinset

/-- Boolean check that write entries have strictly increasing addresses. -/
@[expose] def writesStrictlySorted : List RAMWriteEntry → Bool
  | [] => true
  | [_] => true
  | e₁ :: e₂ :: rest => decide (e₁.addr < e₂.addr) && writesStrictlySorted (e₂ :: rest)

/-- Well-formedness of a sparse snapshot at word width `w`: all register values, written addresses,
and written values fit in `w` bits, and write addresses are strictly increasing. -/
structure WellFormed (w : ℕ) (snap : RAMSparseSnapshot r) : Prop where
  /-- Every register value fits in `w` bits. -/
  regs_fit : ∀ i : Fin r, Fits w (snap.regs i)
  /-- Write entries are listed in strictly increasing order of address. -/
  writes_sorted : writesStrictlySorted snap.writes = true
  /-- Every written address fits in `w` bits. -/
  addr_fit : ∀ e ∈ snap.writes, Fits w e.addr
  /-- Every written value fits in `w` bits. -/
  val_fit : ∀ e ∈ snap.writes, Fits w e.val

/-- The canonical initial sparse snapshot (`pc = 0`, all registers `0`, empty write list). -/
@[expose] def init (r : ℕ) : RAMSparseSnapshot r :=
  ⟨0, fun _ => 0, []⟩

end RAMSparseSnapshot

/-! ### 2. Write-footprint space semantics and `RAMTISP` -/

/-- `RunsInWriteSet w p W s t n`: running `p` at word size `w` leads from `s` to `t` in `n`
continuing steps, and every memory store along the run writes to an address in `W`. -/
inductive RunsInWriteSet (w : ℕ) (p : Program B r) (W : Finset ℕ) :
    State r → State r → ℕ → Prop where
  /-- Zero continuing steps write no memory cells. -/
  | refl (s : State r) : RunsInWriteSet w p W s s 0
  /-- Appending one continuing step whose write footprint lies in `W`. -/
  | tail {s u t : State r} {n : ℕ} :
      RunsInWriteSet w p W s u n → Next w p u t → Probe.writes (probes p u) ⊆ W →
      RunsInWriteSet w p W s t (n + 1)

/-- `ExecutesInWriteSpace w p W s v n`: running `p` at word size `w` from `s` halts with output
`v` after `n` instructions (including the final `halt`), and every store along the run targets an
address in `W`. -/
@[expose] def ExecutesInWriteSpace (w : ℕ) (p : Program B r) (W : Finset ℕ) (s : State r)
    (v n : ℕ) : Prop :=
  ∃ t m, RunsInWriteSet w p W s t m ∧ step w p t = .halt v ∧ n = m + 1

/-- `p.AnswersInTimeAndSpace w input b time space`: run at word size `w` on `input`, the program
`p` halts after at most `time` instructions with output `1` iff `b` holds (`0` otherwise), writing
to at most `space` distinct memory addresses. -/
@[expose] def Program.AnswersInTimeAndSpace (p : Program B r) (w : ℕ) (input : List ℕ)
    (b : Prop) (time space : ℕ) : Prop :=
  ∃ v n W, ExecutesInWriteSpace w p W (.init input) v n ∧ n ≤ time ∧ W.card ≤ space ∧
    v ≤ 1 ∧ (v = 1 ↔ b)

/-- One fixed program decides `A` simultaneously within `time` instructions and `space` written
memory words at every admitted fitting word width. -/
@[expose] def Program.DecidesInTimeAndSpace (p : Program B r) (encode : ℕ → α → List ℕ)
    (A : Set α) (time space : α → ℕ → ℕ) (allowed : α → ℕ → Prop) : Prop :=
  ∀ a w, allowed a w → InputFits w (encode w a) →
    p.AnswersInTimeAndSpace w (encode w a) (a ∈ A) (time a w) (space a w)

/-- Uniform simultaneous time-and-space decision by one fixed program over basis `B`. -/
@[expose] def UniformDecidableInTimeAndSpace (B : Basis) (A : Set α) (encode : ℕ → α → List ℕ)
    (time space : α → ℕ → ℕ) (allowed : α → ℕ → Prop) : Prop :=
  ∃ r, ∃ p : Program B r,
    p.DecidesInTimeAndSpace encode A time space allowed ∧ InputAdmissible encode allowed

/-- Uniform simultaneous time-and-space decision under the logarithmic word-size threshold
`w ≥ logWidth k (size a)` for a constant `k > 0`. -/
@[expose] def UniformDecidableInTimeAndSpaceLogWord (B : Basis) (A : Set α)
    (encode : ℕ → α → List ℕ) (size : α → ℕ) (time space : α → ℕ → ℕ) : Prop :=
  ∃ k, 0 < k ∧
    UniformDecidableInTimeAndSpace B A encode time space (fun a w => logWidth k (size a) ≤ w)

/-- **Simultaneous deterministic time and write-footprint space on the word RAM.** The problems
decided by one fixed program over basis `B` within `c * t n + c` instructions and writing to at
most `c * s n + c` distinct memory words, on instances whose encoding under `enc` has length `n`,
at every word size `w ≥ logWidth k n` for some `k > 0`. -/
@[expose] def RAMTISP (B : Basis) (enc : α ↪ List Bool) (t s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c, UniformDecidableInTimeAndSpaceLogWord B A (fun _ a => (enc a).map Bool.toNat)
    (fun a => (enc a).length) (fun a _ => c * t (enc a).length + c)
    (fun a _ => c * s (enc a).length + c)}

/-! ### 3. Structural lemmas on `RunsInWriteSet` and `ExecutesInWriteSpace` -/

section WriteSetLemmas

variable {w m n v : ℕ} {p : Program B r} {W W' : Finset ℕ} {s u t : State r}

/-- A run inside write set `W` is a canonical `WordRAM.Runs`. -/
theorem RunsInWriteSet.runs (h : RunsInWriteSet w p W s t n) : Runs w p s t n := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep _ ih => exact ih.tail _ _ _ _ hstep

/-- Monotonicity of `RunsInWriteSet` in the write set `W`. -/
theorem RunsInWriteSet.mono (hW : W ⊆ W') (h : RunsInWriteSet w p W s t n) :
    RunsInWriteSet w p W' s t n := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep hw ih => exact .tail ih hstep (hw.trans hW)

/-- Transitivity of `RunsInWriteSet` across consecutive segments. -/
theorem RunsInWriteSet.trans (h₁ : RunsInWriteSet w p W s u m) (h₂ : RunsInWriteSet w p W u t n) :
    RunsInWriteSet w p W s t (m + n) := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hstep hw ih => exact .tail ih hstep hw

/-- Prepend a single write-set-respecting step to `RunsInWriteSet`. -/
theorem RunsInWriteSet.head (hstep : Next w p s u) (hw : Probe.writes (probes p s) ⊆ W)
    (hrest : RunsInWriteSet w p W u t n) : RunsInWriteSet w p W s t (n + 1) := by
  simpa only [Nat.zero_add, Nat.one_add] using (RunsInWriteSet.tail (.refl s) hstep hw).trans hrest

private theorem RunsInWriteSet.of_runs (h : Runs w p s t n) :
    ∃ W : Finset ℕ, W.card ≤ n ∧ RunsInWriteSet w p W s t n := by
  induction h with
  | refl => exact ⟨∅, Nat.zero_le _, .refl s⟩
  | @tail u t n _ hstep ih =>
    obtain ⟨W, hW, hr⟩ := ih
    have hcard : (Probe.writes (probes p u)).card ≤ 1 := by
      rcases hp : p[u.pc]? with _ | (o | _ | _ | _ | _) <;> try cases o
      all_goals simp [probes, hp, Op.probes, Probe.writes]
    exact ⟨W ∪ Probe.writes (probes p u),
      (Finset.card_union_le _ _).trans (Nat.add_le_add hW hcard),
      .tail (hr.mono Finset.subset_union_left) hstep Finset.subset_union_right⟩

/-- A run inside `W` only modifies memory addresses in `W`. -/
theorem RunsInWriteSet.modifies (h : RunsInWriteSet w p W s t n) :
    Modifies W s.data.mem t.data.mem := by
  induction h with
  | refl => exact Modifies.refl W _
  | tail _ hstep hw ih =>
    exact Finset.union_self W ▸ ih.trans fun a ha => hstep.modifies a fun hmem => ha (hw hmem)

/-- Determinism of canonical `WordRAM.Runs` of fixed length. -/
theorem Runs.det {t₁ t₂ : State r} (h₁ : Runs w p s t₁ n) (h₂ : Runs w p s t₂ n) : t₁ = t₂ := by
  induction h₁ generalizing t₂ with
  | refl => exact match h₂ with | .refl _ => rfl
  | tail _ _ _ _ hs₁ ih =>
    let .tail _ _ _ _ hp₂ hs₂ := h₂
    exact Outcome.next.inj ((ih hp₂ ▸ hs₁).symm.trans hs₂)

/-- Intersection of two valid write sets for the same run. -/
theorem RunsInWriteSet.inter {W₁ W₂ : Finset ℕ}
    (h₁ : RunsInWriteSet w p W₁ s t n) (h₂ : RunsInWriteSet w p W₂ s t n) :
    RunsInWriteSet w p (W₁ ∩ W₂) s t n := by
  induction h₁ with
  | refl => exact .refl s
  | tail hp₁ hs₁ hw₁ ih =>
    let .tail hp₂ _ hw₂ := h₂
    cases hp₁.runs.det hp₂.runs
    exact .tail (ih hp₂) hs₁ (Finset.subset_inter hw₁ hw₂)

/-- Split an `(m₁ + m₂)`-step run in write set `W` at step `m₁`. -/
theorem RunsInWriteSet.split {m₁ m₂ : ℕ} (h : RunsInWriteSet w p W s t (m₁ + m₂)) :
    ∃ u, RunsInWriteSet w p W s u m₁ ∧ RunsInWriteSet w p W u t m₂ := by
  induction m₂ generalizing t with
  | zero => exact ⟨t, h, .refl t⟩
  | succ m₂ ih =>
    let .tail hp hs hw := h
    exact (ih hp).imp fun _ ⟨h1, h2⟩ => ⟨h1, .tail h2 hs hw⟩

/-- Forget the write-set witness of `ExecutesInWriteSpace`. -/
theorem ExecutesInWriteSpace.executes (h : ExecutesInWriteSpace w p W s v n) :
    Executes w p s v n :=
  h.imp fun _ ⟨m, hr, hh, hn⟩ => ⟨m, hr.runs, hh, hn⟩

/-- Monotonicity of `ExecutesInWriteSpace` in `W`. -/
theorem ExecutesInWriteSpace.mono (hW : W ⊆ W') (h : ExecutesInWriteSpace w p W s v n) :
    ExecutesInWriteSpace w p W' s v n :=
  h.imp fun _ ⟨m, hr, hh, hn⟩ => ⟨m, hr.mono hW, hh, hn⟩

private theorem RunsInWriteSet.mapOp {B' : Basis} (φ : B.Hom B')
    (h : RunsInWriteSet w p W s t n) : RunsInWriteSet w (p.mapOp φ) W s t n := by
  induction h with
  | refl => exact .refl _
  | @tail u _ _ _ hstep hw ih =>
    have hpr : Probe.writes (probes (p.mapOp φ) u) = Probe.writes (probes p u) := by
      simp only [probes, Program.mapOp, List.getElem?_map]
      rcases p[u.pc]? with _ | (o | _ | _ | _ | _) <;> try cases o
      all_goals rfl
    exact .tail ih ((step_mapOp φ _ _ _).trans hstep) (hpr ▸ hw)

end WriteSetLemmas

/-! ### 4. Complement closure gadget (`negateProgram`) -/

section NegateProgram

private def liftOp (o : Op B r) : Op B (r + 1) :=
  match o with
  | .const d v => .const d.castSucc v
  | .copy d s => .copy d.castSucc s.castSucc
  | .alu f d args => .alu f d.castSucc (fun k => (args k).castSucc)
  | .load d a => .load d.castSucc a.castSucc
  | .store a s => .store a.castSucc s.castSucc

private def liftCond (c : Cond r) : Cond (r + 1) :=
  match c with
  | .eq i j => .eq i.castSucc j.castSucc
  | .lt i j => .lt i.castSucc j.castSucc

private def negateInstr (base : ℕ) : Instr B r → Instr B (r + 1)
  | .op o => .op (liftOp o)
  | .jump k => .jump k
  | .branch c k => .branch (liftCond c) k
  | .halt i => .jump (base + (2 * i.val + 2))
  | .rand d s => .rand d.castSucc s.castSucc

private def negTailInstr (base : ℕ) : Fin (2 * r + 2) → Instr B (r + 1)
  | ⟨0, _⟩ => .op (.const (Fin.last r) 1)
  | ⟨1, _⟩ => .halt (Fin.last r)
  | ⟨k + 2, hk⟩ =>
    if k % 2 = 0 then .branch (.eq (⟨k / 2, by omega⟩ : Fin r).castSucc (Fin.last r)) base
    else .halt (Fin.last r)

private def negateProgram (p : Program B r) : Program B (r + 1) :=
  p.map (negateInstr p.length) ++ List.ofFn (negTailInstr p.length)

private def liftData (d : Data r) (extra : ℕ) : Data (r + 1) :=
  ⟨Fin.snoc d.regs extra, d.mem⟩

private def liftState (s : State r) (extra : ℕ) : State (r + 1) :=
  ⟨s.pc, liftData s.data extra⟩

private theorem eval_liftOp {w : ℕ} {o : Op B r} {x y : Data r} {extra : ℕ}
    (h : o.eval w x = some y) : (liftOp o).eval w (liftData x extra) = some (liftData y extra) := by
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp h
    simp [liftOp, Op.eval, Data.put_of_fits hv, Data.set, liftData]
  | alu f d args =>
    obtain ⟨v, hv, hfit, rfl⟩ := Op.eval_alu_eq_some.mp h
    exact Op.eval_alu_eq_some.mpr ⟨v, by simpa [liftData, Function.comp_def] using hv, hfit,
      by simp [Data.set, liftData]⟩
  | copy | load | store =>
    cases h
    simp [liftOp, Op.eval, Data.set, Data.write, liftData]

private theorem negateProgram_getElem?_of_eq (p : Program B r) {pc : ℕ} {ins : Instr B r}
    (hp : p[pc]? = some ins) : (negateProgram p)[pc]? = some (negateInstr p.length ins) := by
  have hpc : pc < p.length := (List.getElem?_eq_some_iff.mp hp).1
  rw [negateProgram, List.getElem?_append_left (by simp [hpc]), List.getElem?_map, hp]
  rfl

private theorem negateProgram_tail (p : Program B r) {k : ℕ} (hk : k < 2 * r + 2) :
    (negateProgram p)[p.length + k]? = some (negTailInstr p.length ⟨k, hk⟩) := by
  rw [negateProgram, List.getElem?_append_right (by simp), List.length_map,
    Nat.add_sub_cancel_left, List.getElem?_ofFn, dite_eq_left hk]

private theorem runsInWriteSet_negateProgram {w n : ℕ} {p : Program B r} {W : Finset ℕ}
    {s t : State r} {extra : ℕ} (h : RunsInWriteSet w p W s t n) :
    RunsInWriteSet w (negateProgram p) W (liftState s extra) (liftState t extra) n := by
  induction h with
  | refl => exact .refl _
  | @tail u t _ _ hstep hw ih =>
    rcases hp : p[u.pc]? with _ | ins
    · simp [Next, step, hp] at hstep
    have hneg := negateProgram_getElem?_of_eq p hp
    have hpr : Probe.writes (probes (negateProgram p) (liftState u extra)) =
        Probe.writes (probes p u) := by
      rcases ins with o | _ | _ | _ | _ <;> try cases o
      all_goals simp [probes, liftState, hneg, hp, negateInstr, liftOp, Op.probes,
        Probe.writes, liftData]
    refine .tail ih ?_ (hpr ▸ hw)
    rcases ins with o | k | ⟨c, k⟩ | _ | _
    · cases ho : o.eval w u.data with
      | none => simp [Next, step, hp, ho] at hstep
      | some d =>
        obtain rfl := Outcome.next.inj (by simpa [Next, step, hp, ho] using hstep)
        exact step_op hneg (eval_liftOp ho)
    · obtain rfl := Outcome.next.inj (by simpa [Next, step, hp] using hstep)
      exact step_jump hneg
    · obtain rfl := Outcome.next.inj (by simpa [Next, step, hp] using hstep)
      simpa [Next, liftState, negateInstr,
        (show (liftCond c).Holds (liftData u.data extra) ↔ c.Holds u.data by
          cases c <;> simp [liftCond, Cond.Holds, liftData])] using
        step_branch (w := w) (s := liftState u extra) hneg
    all_goals simp [Next, step, hp] at hstep

private theorem executesInWriteSpace_negateProgram {w v n : ℕ} {p : Program B r} {W : Finset ℕ}
    {input : List ℕ} (hw1 : Fits w 1) (hv : v ≤ 1)
    (h : ExecutesInWriteSpace w p W (.init input) v n) :
    ∃ n' ≤ n + 3, ExecutesInWriteSpace w (negateProgram p) W (.init input) (1 - v) n' := by
  obtain ⟨t, m, hr, hh, rfl⟩ := h
  have hr' : RunsInWriteSet w (negateProgram p) W (.init input) (liftState t 0) m :=
    (State.ext rfl (Data.ext (funext fun k => by
      refine Fin.lastCases ?_ ?_ k <;> simp [liftState, liftData, State.init, Data.init]) rfl) :
      liftState (State.init input : State r) 0 = State.init input) ▸ runsInWriteSet_negateProgram hr
  rcases hp : p[t.pc]? with _ | (o | _ | _ | i | _)
  case some.op => cases ho : o.eval w t.data <;> simp [step, hp, ho] at hh
  case some.halt =>
    obtain rfl : t.data.regs i = v := by simpa [step, hp] using hh
    have hjump := negateProgram_getElem?_of_eq p hp
    have hgbr : (negateProgram p)[p.length + (2 * i.val + 2)]? =
        some (.branch (.eq i.castSucc (Fin.last r)) p.length) := by
      simpa [negTailInstr] using negateProgram_tail p (k := 2 * i.val + 2) (by omega)
    let d := liftData t.data 0
    let s₁ : State (r + 1) := ⟨p.length + (2 * i.val + 2), d⟩
    have hr₂ : RunsInWriteSet w (negateProgram p) W (.init input)
        ⟨if t.data.regs i = 0 then p.length else s₁.pc + 1, d⟩ (m + 2) :=
      .tail (.tail hr' (step_jump hjump)
          (by simp [probes, liftState, hjump, negateInstr, Probe.writes]))
        (by simpa [Next, s₁, d, Cond.Holds, liftState, liftData] using
          step_branch (w := w) (s := s₁) hgbr)
        (by simp [probes, hgbr, Probe.writes])
    by_cases hv0 : t.data.regs i = 0
    · have hg0 : (negateProgram p)[p.length]? = some (.op (.const (Fin.last r) 1)) :=
        negateProgram_tail p (k := 0) (by omega)
      exact ⟨m + 4, by omega, ⟨p.length + 1, d.set (Fin.last r) 1⟩, m + 3,
        .tail (by simpa only [hv0, ↓reduceIte] using hr₂)
          (step_op (s := ⟨p.length, d⟩) hg0 (by simp [Op.eval, Data.put_of_fits hw1]))
          (by simp [probes, hg0, Op.probes, Probe.writes]),
        by simpa [Data.set, hv0] using
          step_halt (w := w) (s := ⟨p.length + 1, d.set (Fin.last r) 1⟩)
            (negateProgram_tail p (k := 1) (by omega)), rfl⟩
    · have hv1 : t.data.regs i = 1 := by omega
      have hghalt : (negateProgram p)[s₁.pc + 1]? = some (.halt (Fin.last r)) := by
        simpa [s₁, negTailInstr, Nat.add_assoc] using
          negateProgram_tail p (k := 2 * i.val + 3) (by omega)
      exact ⟨m + 3, by omega, ⟨s₁.pc + 1, d⟩, m + 2, by simpa only [hv0, ↓reduceIte] using hr₂,
        by simpa [s₁, d, liftData, hv1] using step_halt (w := w) (s := ⟨s₁.pc + 1, d⟩) hghalt, rfl⟩
  all_goals simp [step, hp] at hh

end NegateProgram

/-! ### 5. Structural closure properties of `RAMTISP` -/

section RAMTISPClosure

/-- Forgetting the write-space bound embeds `RAMTISP` into `RAMTIME`. -/
theorem RAMTISP_subset_RAMTIME {B : Basis} {t s : ℕ → ℕ} :
    RAMTISP B enc t s ⊆ RAMTIME B enc t := fun
  | _, ⟨c, k, hk, r, p, hp, hadm⟩ =>
    ⟨c, k, hk, r, p, fun a w hw hfit =>
      let ⟨v, n, _, hex, hn, _, hv, hiff⟩ := hp a w hw hfit
      ⟨v, n, hex.executes, hn, hv, hiff⟩, hadm⟩

/-- `RAMTISP` depends on both bounds only up to a constant factor and an additive constant. -/
theorem RAMTISP_mono_of_le_mul_add {B : Basis} {t₁ t₂ s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (hs : ∀ n, s₁ n ≤ C * s₂ n + C) :
    RAMTISP B enc t₁ s₁ ⊆ RAMTISP B enc t₂ s₂ := fun _ ⟨c, k, hk, r, p, hp, hadm⟩ =>
  ⟨c * C + c, k, hk, r, p, fun a w hw hfit =>
    let ⟨v, n, W, hex, hn, hW, hv, hiff⟩ := hp a w hw hfit
    ⟨v, n, W, hex, hn.trans (by nlinarith [ht (enc a).length]),
      hW.trans (by nlinarith [hs (enc a).length]), hv, hiff⟩, hadm⟩

/-- `RAMTISP` is monotone in both time and space bounds. -/
theorem RAMTISP_mono {B : Basis} {t₁ t₂ s₁ s₂ : ℕ → ℕ}
    (ht : ∀ n, t₁ n ≤ t₂ n) (hs : ∀ n, s₁ n ≤ s₂ n) :
    RAMTISP B enc t₁ s₁ ⊆ RAMTISP B enc t₂ s₂ :=
  RAMTISP_mono_of_le_mul_add (C := 1)
    (fun n => by linarith [ht n]) (fun n => by linarith [hs n])

/-- `RAMTISP` grows with the basis along any basis homomorphism. -/
theorem RAMTISP_subset_of_hom {B B' : Basis} (φ : B.Hom B') {t s : ℕ → ℕ} :
    RAMTISP B enc t s ⊆ RAMTISP B' enc t s := fun
  | _, ⟨c, k, hk, r, p, hp, hadm⟩ =>
    ⟨c, k, hk, r, p.mapOp φ, fun a w hw hfit =>
      let ⟨v, n, W, ⟨t, m, hr, hh, hn'⟩, hn, hW, hv, hiff⟩ := hp a w hw hfit
      ⟨v, n, W, ⟨t, m, hr.mapOp φ, (step_mapOp φ _ _ _).trans hh, hn'⟩, hn, hW, hv, hiff⟩, hadm⟩

/-- With equal time and space bounds, `RAMTISP` coincides with `RAMTIME`. -/
theorem RAMTISP_self_eq_RAMTIME {B : Basis} {t : ℕ → ℕ} :
    RAMTISP B enc t t = RAMTIME B enc t :=
  Set.Subset.antisymm RAMTISP_subset_RAMTIME fun _ ⟨c, k, hk, r, p, hp, hadm⟩ =>
    ⟨c, k, hk, r, p, fun a w hw hfit =>
      let ⟨v, _, ⟨t, m, hr, hh, rfl⟩, hn, hv, hiff⟩ := hp a w hw hfit
      let ⟨W, hW, hrW⟩ := RunsInWriteSet.of_runs hr
      ⟨v, m + 1, W, ⟨t, m, hrW, hh, rfl⟩, hn, (hW.trans (Nat.le_succ m)).trans hn, hv, hiff⟩, hadm⟩

/-- `RAMTISP` is closed under complement over every basis `B`. -/
theorem compl_mem_RAMTISP {B : Basis} {t s : ℕ → ℕ} {A : Set α} (hA : A ∈ RAMTISP B enc t s) :
    Aᶜ ∈ RAMTISP B enc t s := by
  obtain ⟨c, k, hk, r, p, hp, hadm⟩ := hA
  refine ⟨c + 3, k, hk, r + 1, negateProgram p, fun a w hw hfit => ?_, hadm⟩
  obtain ⟨v, n, W, hex, hn, hW, hv, hiff⟩ := hp a w hw hfit
  dsimp only at hw hn hW ⊢
  obtain ⟨n', hn', hex'⟩ := executesInWriteSpace_negateProgram
    (fits_one (lt_of_lt_of_le (Nat.mul_pos hk (Nat.succ_pos _)) hw).ne') hv hex
  exact ⟨1 - v, n', W, hex', by nlinarith, by nlinarith, by omega,
    (show 1 - v = 1 ↔ v ≠ 1 by omega).trans (hiff.not.trans (Set.mem_compl_iff A a).symm)⟩

/-- Polylogarithmic space `(⌊log₂ n⌋ + 1) ^ d` lies inside `⌊n ^ δ⌋₊` space for every `δ > 0`. -/
theorem RAMTISP_polylog_subset_rpow {B : Basis} {t : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    RAMTISP B enc t (fun n => (Nat.log2 n + 1) ^ d) ⊆
      RAMTISP B enc t (fun n => ⌊(n : ℝ) ^ δ⌋₊) := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (Nat.eventually_mul_log_add_pow_le_rpow one_lt_two 0 1 d one_pos hδ)
  refine RAMTISP_mono_of_le_mul_add (C := (Nat.log2 M + 1) ^ d + 1)
    (fun n => (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)) fun n => ?_
  rcases lt_or_ge n M with hn | hn
  · exact ((Nat.pow_le_pow_left (Nat.add_le_add_right
      (@Nat.log2_eq_log_two n ▸ @Nat.log2_eq_log_two M ▸ Nat.log_mono_right hn.le) 1) d).trans
      (Nat.le_succ _)).trans (Nat.le_add_left _ _)
  · exact ((Nat.le_floor (by simpa [Nat.log2_eq_log_two] using hM n hn)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (Nat.le_add_right _ _)

end RAMTISPClosure

end Cslib.WordRAM
