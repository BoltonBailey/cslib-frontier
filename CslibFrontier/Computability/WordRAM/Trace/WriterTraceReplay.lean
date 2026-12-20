/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BinaryJobs

/-!
# Recovering final memory from a checked native job trace

This comparison applies to programs with no `appendBit` instructions. The hypothesis that
`Jobs.emit` succeeds at every register state is equivalent to that restriction. At any
`appendBit` instruction, a state with the selected register set to 2 would fail, even if
the actual path never visits that state. Native instructions, `beginJob` and `endJob`
always emit successfully.

## Main definitions

* `haltMemory` replays the probes of a generated path and retains its halt word and memory.
* `haltedMemory` reads the word and memory from a halted native configuration.

## Main results

* `haltMemory_generate_eq_replay` gives equality of the two optional results for every
  slot assignment under the instruction restriction above.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.BinaryChoice

open Jobs Probe

variable {B : Basis} {r : ℕ}

/-- Retain a halted run's actual word together with its replayed final memory. -/
@[expose] def haltMemory (mem : ℕ → ℕ) (path : Option (Generated r)) : Option (ℕ × (ℕ → ℕ)) :=
  path.bind fun z =>
    match z.result with
    | .halt v => (replayMemory z.log mem).map fun m => (v, m)
    | _ => none

/-- Retain the output word and all memory when the native clock has halted. -/
@[expose] def haltedMemory : RandCfg r → Option (ℕ × (ℕ → ℕ))
  | .halted v d => some (v, d.mem)
  | _ => none

private def MemoryAgrees (c : RandCfg r) (mem : ℕ → ℕ) : Prop :=
  match c with
  | .running s => s.data.mem = mem
  | .halted _ d => d.mem = mem
  | .faulted => True

private theorem haltMemory_cons (mem : ℕ → ℕ) (es : List Command) (ps : List Probe)
    (o : Option (Generated r)) :
    haltMemory mem (o.map (consLog es ps)) = (replayMemory ps mem).bind
      (fun m => haltMemory m o) := by
  cases o with
  | none => cases replayMemory ps mem <;> simp [haltMemory]
  | some z =>
    cases hz : z.result <;> cases hm : replayMemory ps mem <;>
      simp [haltMemory, consLog, replayMemory_append, hz, hm]

private theorem local_halt_memory (w : ℕ) (p : Program B r) (s : Registers r)
    (q : ℕ) (b : Bool) (v : ℕ) (h : localTick w p s q b = some (.halt v))
    (mem : ℕ → ℕ) : memoryAfter p s mem = mem := by
  cases he : p[s.pc]? with
  | none => simp [memoryAfter, he]
  | some i =>
    cases i with
    | halt | jump | branch | rand => simp [memoryAfter, he]
    | op o =>
      cases o with
      | copy | load | const | alu => simp [memoryAfter, he]
      | store a k =>
        rw [localTick_fetch, he] at h
        cases b <;> simp [tick, Registers.attach, step, he, Op.eval, forget] at h

private theorem restored_mem_agrees (w : ℕ) (p : Program B r) (s : Registers r)
    (q : ℕ) (b : Bool) (u : Result r) (h : localTick w p s q b = some u)
    (mem next : ℕ → ℕ) (hg : (loadAddress p s).isSome ∨ q = 0)
    (hr : replayMemory (probes p s q) mem = some next) :
    MemoryAgrees (.ofOutcome (s.attach mem).data (restore next u)) next := by
  cases u with
  | next z => simp [MemoryAgrees, restore, RandCfg.ofOutcome, Registers.attach]
  | fault => simp [MemoryAgrees, restore, RandCfg.ofOutcome]
  | halt v =>
    have ht := replay_tick p s mem q
    simp only [ite_eq_left hg, hr] at ht
    split at ht
    · have hu : next = memoryAfter p s mem := Option.some.inj ht
      simp [MemoryAgrees, restore, RandCfg.ofOutcome, Registers.attach, hu,
        local_halt_memory w p s q b v h mem]
    · contradiction

private theorem generate_halt_replay (w : ℕ) (p : List (Instruction B r))
    (hcmd : ∀ s : Registers r, ∃ es, emit p s = some es) (t : ℕ) (xs : Fin t → Slot w)
    (c : RandCfg r) (mem : ℕ → ℕ) (hc : MemoryAgrees c mem) :
    haltMemory mem (generate w p t xs (view c)) =
      (replay w (erase p) t xs c).bind haltedMemory := by
  induction t generalizing c mem with
  | zero => cases c <;> simp_all [generate, generateWith, replay, view, haltMemory,
      haltedMemory, MemoryAgrees, replayMemory]
  | succ t ih =>
    cases c with
    | halted v d | faulted =>
      rw [replay, checkSlot_terminal _ _ _ (by simp) (xs 0)]
      simp only [view, generate, generateWith]
      split
      · simp only [Option.bind_some]
        exact ih _ _ _ hc
      · rfl
    | running st =>
      have hm : st.data.mem = mem := hc
      obtain ⟨pc, rs, m⟩ := st
      change m = mem at hm
      subst m
      let s : Registers r := ⟨pc, rs⟩
      let x := xs 0
      let qs := Fin.tail xs
      change haltMemory mem (generate w p (t + 1) xs (.next s)) =
        (replay w (erase p) (t + 1) xs (.running (s.attach mem))).bind haltedMemory
      rw [replay, checkSlot_running]
      obtain ⟨es, he⟩ := hcmd s
      simp only [generate, generateWith, nativeEvent, he, Option.bind_eq_bind, Option.bind_some]
      by_cases hg : (loadAddress (erase p) s).isSome ∨ x.2.val = 0
      · rw [ite_eq_left hg, ite_eq_left hg]
        cases hu : localTick w (erase p) s x.2.val x.1 with
        | none =>
          cases replayMemory (probes (erase p) s x.2.val) mem <;> simp [haltMemory]
        | some u =>
          simp only [Option.bind_some, haltMemory_cons]
          cases hm : replayMemory (probes (erase p) s x.2.val) mem with
          | none => rfl
          | some m' =>
            have hb := restored_mem_agrees w (erase p) s x.2.val x.1 u hu mem m' hg hm
            have hh := ih qs _ m' hb
            cases u <;> simpa only [Option.bind_some, Option.map_some, view, restore,
              RandCfg.ofOutcome, Registers.attach, generate] using hh
      · rw [ite_eq_right hg, ite_eq_right hg]
        rfl

/-- For programs without `appendBit`, checking the generated probe log gives the same halt
word and final memory as native slot replay. The premise requires emission to succeed at
every register state, equivalently excluding every `appendBit` instruction, even off the path. -/
theorem haltMemory_generate_eq_replay (w : ℕ) (p : List (Instruction B r))
    (hcmd : ∀ s : Registers r, ∃ es, emit p s = some es) (t : ℕ) (xs : Fin t → Slot w)
    (s : Registers r) (mem : ℕ → ℕ) :
    haltMemory mem (generate w p t xs (.next s)) =
      (replay w (erase p) t xs (.running (s.attach mem))).bind haltedMemory :=
  generate_halt_replay w p hcmd t xs (.running (s.attach mem)) mem rfl

end Cslib.WordRAM.RegisterTrace.BinaryChoice
