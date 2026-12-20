/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobEmission

/-!
# Placing a native job issuer inside a larger register bank

The register map acts on data operands. Absolute instruction addresses and command
delimiters stay fixed. Placement covers instructions admitting a running-to-running step.

## Main results

* `Emission.rename` lifts a segment while preserving the commands and tick count.
* `Emission.rename_at` applies the lift to a block installed at its original address.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Cslib.Probability

variable {B : Basis} {r r' : ℕ}

/-- Rename a job instruction's data operands, leaving its absolute labels and
output delimiters intact. -/
@[expose] def Instruction.rename (bank : Fin r → Fin r') :
    Instruction B r → Instruction B r'
  | .native (.op op) => .native (.op (op.rename bank))
  | .native (.jump pc) => .native (.jump pc)
  | .native (.branch cond pc) => .native (.branch (cond.rename bank) pc)
  | .native (.halt out) => .native (.halt (bank out))
  | .native (.rand dst src) => .native (.rand (bank dst) (bank src))
  | .appendBit i => .appendBit (bank i)
  | .beginJob => .beginJob
  | .endJob => .endJob

private noncomputable def RandCfg.extendBank (bank : Fin r → Fin r') (x : Data r') :
    RandCfg r → RandCfg r'
  | .running s => .running ⟨s.pc, s.data.extend bank x⟩
  | .halted v y => .halted v (y.extend bank x)
  | .faulted => .faulted

private theorem stepRand_rename {w pc : ℕ} {p : List (Instruction B r)}
    {q : List (Instruction B r')} {i : Instruction B r} {bank : Fin r → Fin r'}
    (hi : p[pc]? = some i) (hq : q[pc]? = some (i.rename bank))
    (hb : bank.Injective) (x : Data r') :
    stepRand w (erase q) (.running ⟨pc, x⟩) =
      RandCfg.extendBank bank x <$> stepRand w (erase p) (.running ⟨pc, x.comap bank⟩) := by
  have he := getElem?_erase p pc
  have hf := getElem?_erase q pc
  rw [hi, Option.map_some] at he
  rw [hq, Option.map_some] at hf
  cases i with
  | beginJob | endJob | appendBit _ =>
    rw [stepRand_jump (s := ⟨pc, x⟩) hf, stepRand_jump (s := ⟨pc, x.comap bank⟩) he, map_pure]
    simp only [RandCfg.extendBank, Data.extend_comap hb]
  | native i =>
    cases i with
    | op op =>
      have hr := op.eval_rename hb w x
      cases hE : op.eval w (x.comap bank) with
      | none =>
        rw [hE, Option.map_none] at hr
        rw [stepRand_op_fault (s := ⟨pc, x⟩) hf hr,
          stepRand_op_fault (s := ⟨pc, x.comap bank⟩) he hE, map_pure]
        rfl
      | some y =>
        rw [hE, Option.map_some] at hr
        rw [stepRand_op (s := ⟨pc, x⟩) hf hr, stepRand_op (s := ⟨pc, x.comap bank⟩) he hE,
          map_pure]
        rfl
    | jump target =>
      rw [stepRand_jump (s := ⟨pc, x⟩) hf, stepRand_jump (s := ⟨pc, x.comap bank⟩) he, map_pure]
      simp only [RandCfg.extendBank, Data.extend_comap hb]
    | branch cond target =>
      rw [stepRand_branch (s := ⟨pc, x⟩) hf, stepRand_branch (s := ⟨pc, x.comap bank⟩) he,
        map_pure]
      simp only [RandCfg.extendBank, Data.extend_comap hb, Cond.holds_rename]
    | halt out =>
      rw [stepRand_halt (s := ⟨pc, x⟩) hf, stepRand_halt (s := ⟨pc, x.comap bank⟩) he, map_pure]
      simp only [RandCfg.extendBank, Data.extend_comap hb, Data.comap_regs]
    | rand dst src =>
      by_cases hfit : Fits w (x.regs (bank src))
      · rw [stepRand_rand_of_fits (s := ⟨pc, x⟩) hf hfit,
          stepRand_rand_of_fits (s := ⟨pc, x.comap bank⟩) he hfit]
        simp only [← bind_pure_comp, bind_assoc, pure_bind]
        apply congrArg (fun f => ProbComp.unifFin (x.regs (bank src)) >>= f)
        funext a
        simp only [RandCfg.extendBank, Data.extend_set hb, Data.extend_comap hb]
      · rw [stepRand_rand_of_not_fits (s := ⟨pc, x⟩) hf hfit,
          stepRand_rand_of_not_fits (s := ⟨pc, x.comap bank⟩) he hfit, map_pure]
        rfl

private theorem emit_rename {pc : ℕ} {p : List (Instruction B r)}
    {q : List (Instruction B r')} {i : Instruction B r} {bank : Fin r → Fin r'}
    (hi : p[pc]? = some i) (hq : q[pc]? = some (i.rename bank)) (x : Data r') :
    emit q ⟨pc, x.regs⟩ = emit p ⟨pc, (x.comap bank).regs⟩ := by
  cases i with
  | native i => cases i <;> simp only [emit, hq, hi, Instruction.rename]
  | appendBit i => simp only [emit, hq, hi, Instruction.rename, Data.comap_regs]
  | beginJob | endJob => simp only [emit, hq, hi, Instruction.rename]

/-- An actual issue segment runs in any injected register bank with the same time,
same emitted commands and same memory. The placement covers each instruction
admitting a running-to-running step, leaving other instructions arbitrary. -/
theorem Emission.rename {w n : ℕ} {p : List (Instruction B r)} {s t : State r}
    {cs : List Command} (h : Emission w p s t n cs)
    {q : List (Instruction B r')} {bank : Fin r → Fin r'} (hb : bank.Injective)
    (placed : ∀ (u v : State r) (i : Instruction B r), p[u.pc]? = some i →
      stepRand w (erase p) (.running u) = pure (.running v) → q[u.pc]? = some (i.rename bank))
    (x : Data r') (hx : x.comap bank = s.data) :
    Emission w q ⟨s.pc, x⟩ ⟨t.pc, t.data.extend bank x⟩ n cs := by
  induction h generalizing x with
  | nil s =>
    rw [← hx, Data.extend_comap hb]
    exact .nil _
  | @tick s t cs out run =>
    cases f : p[s.pc]? with
    | none =>
      have he : (erase p)[s.pc]? = none := by simp only [getElem?_erase, f, Option.map_none]
      rw [stepRand_none he] at run
      cases run
    | some i =>
      have hq := placed _ _ i f run
      apply Emission.tick
      · rw [emit_rename f hq, hx]
        exact out
      · rw [stepRand_rename f hq hb, hx, run, map_pure]
        rfl
  | @seq s u t m n ys zs _ _ ihL ihR =>
    have hl := ihL x hx
    have hr := ihR (u.data.extend bank x) (Data.comap_extend hb _ _)
    rw [Data.extend_extend hb] at hr
    exact hl.seq hr

/-- To prove a block in isolation, initialize the source program with halts
before its base and leave it empty after the block. Such padding cannot execute
a successful running step, so the caller need only install the renamed block. -/
theorem Emission.rename_at {w n pc : ℕ} {block : List (Instruction B r)} {s t : State r}
    {cs : List Command} (stop : Fin r)
    (h : Emission w (List.replicate pc (.native (.halt stop)) ++ block) s t n cs)
    {q : List (Instruction B r')} {bank : Fin r → Fin r'}
    (hb : bank.Injective) (placed : Cslib.Program.Contains q pc (block.map
      (Instruction.rename bank))) (x : Data r') (hx : x.comap bank = s.data) :
    Emission w q ⟨s.pc, x⟩ ⟨t.pc, t.data.extend bank x⟩ n cs := by
  apply h.rename hb _ x hx
  intro u v i hi run
  let pad : List (Instruction B r) := List.replicate pc (.native (.halt stop))
  change (pad ++ block)[u.pc]? = some i at hi
  by_cases hl : u.pc < pc
  · have hi' : (pad ++ block)[u.pc]? = some (.native (.halt stop)) := by
      rw [List.getElem?_append_left (by simpa only [pad, List.length_replicate] using hl)]
      simp only [pad, List.getElem?_replicate, ite_eq_left hl]
    have he : (erase (pad ++ block))[u.pc]? = some (.halt stop) := by
      simp only [getElem?_erase, hi', Option.map_some, Instruction.erase_native]
    rw [stepRand_halt he] at run
    cases run
  · have hle : pc ≤ u.pc := Nat.le_of_not_gt hl
    rw [List.getElem?_append_right (by simpa only [pad, List.length_replicate] using hle)] at hi
    simp only [pad, List.length_replicate] at hi
    obtain ⟨pre, post, rfl, hlen⟩ := placed
    have hj : u.pc - pc < (block.map (Instruction.rename bank)).length := by
      rw [List.length_map]
      exact (List.getElem?_eq_some_iff.mp hi).1
    rw [List.append_assoc, List.getElem?_append_right (hlen.symm ▸ hle), hlen,
      List.getElem?_append_left hj, List.getElem?_map, hi, Option.map_some]

end Cslib.WordRAM.RegisterTrace.Jobs
