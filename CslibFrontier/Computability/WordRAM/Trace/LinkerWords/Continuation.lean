/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords
public import CslibFrontier.Computability.WordRAM.Randomized.SampleBits
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Probability.PMF.Map

/-!
# Complete public paths over linker assignments

The linker stage and a subsequent computation reserve separate register banks. Their native
binary depths add. The linker installs a uniform assignment. Distinct assignments
may yield the same memory. If each suffix verdict has the law induced by a uniform
witness, the number of replay paths for each verdict equals the number of assignment
and witness pairs giving that verdict.

## Main definitions

* `linked` runs the linker in the high bank and the suffix in the low bank.
* `linkedInput` initializes those banks over a common memory.

## Main results

* `linkedInput_bounded` bounds the initial state.
* `count_of_install` counts completed replay paths for either verdict.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

open Cslib.Probability BinaryChoice

/-- One linker stage followed by a fixed verifier or counting suffix. -/
@[expose] def linked {r : ℕ} (tail : Code .exact r) : Code .exact (r + 10) :=
  .seq (code.rename (Fin.natAdd r)) (tail.rename (Fin.castAdd 10))

/-- The suffix's own register bank is supplied before guessing any link assignments. -/
@[expose] def linkedInput {r : ℕ} (src links base n : ℕ) (x : Data r) : Data (r + 10) :=
  x.banks (initial src links base n x.mem).regs

/-- Native linker setup preserves word-boundedness of both register banks. -/
theorem linkedInput_bounded {r n links w : ℕ} (src base : ℕ) (x : Data r)
    (hsep : src + 4 * links ≤ base) (hfit : Fits w base)
    (hn : Fits w n) (h₁ : Fits w 1) (hx : x.Bounded w) :
    (linkedInput src links base n x).Bounded w := by
  refine ⟨fun i => ?_, hx.2⟩
  refine Fin.addCases (motive := fun j => Fits w ((linkedInput src links base n x).regs j)) ?_ ?_ i
  · intro j
    simpa only [linkedInput, Data.banks, Fin.addCases_left] using hx.1 j
  · intro j
    simpa only [linkedInput, Data.banks, Fin.addCases_right] using
      initial_fits src base x.mem hsep hfit hn h₁ j

private theorem linked_exec_of_install {n links r : ℕ} {P₀ : Data 10 → Prop} {P₁ : Data r → Prop}
    (tail : Code .exact r) (out : Fin r) (w src base T R depth : ℕ) (x : Data r)
    (ν : BitString links → PMF Bool)
    (frame : BitString links → ℕ → ℕ)
    (hprefix : ExecRandLaw w code (initial src links base n x.mem) P₀ (ticks links) links
      (·.mem) ((PMF.uniformOfFintype (BitString links)).map frame) ∧
      AtDepth links (codeComp w code (initial src links base n x.mem)))
    (htail : ∀ bits : BitString links,
      let a : Data r := ⟨x.regs, frame bits⟩
      ExecRandLaw w tail a P₁ T R (fun y => decide (y.regs out = 1)) (ν bits) ∧
      AtDepth depth (codeComp w tail a)) :
    ExecRandLaw w (linked tail) (linkedInput src links base n x)
      (fun _ => True)
      (ticks links + T) (links + R) (fun y => decide (y.regs (Fin.castAdd 10 out) = 1))
      ((PMF.uniformOfFintype (BitString links)).bind ν) ∧
    AtDepth (links + depth) (codeComp w (linked tail) (linkedInput src links base n x)) := by
  let low : Fin r → Fin (r + 10) := Fin.castAdd 10
  let μ := PMF.uniformOfFintype (BitString links)
  let κ (mem : ℕ → ℕ) : PMF Bool :=
    ((fun z : Data r × ℕ => decide (z.1.regs out = 1)) <$> codeComp w tail ⟨x.regs, mem⟩).eval
  have hκ : κ ∘ frame = ν := by
    funext bits
    obtain ⟨m, hm, _, _, hlaw⟩ := (htail bits).1
    unfold Function.comp κ
    rw [hm.codeComp_eq]
    exact hlaw
  have draw := hprefix.1.congr_law (PMF.map_id (μ.map frame)).symm
  obtain ⟨hp, hdepth⟩ := draw.rename_high_mem hprefix.2 Function.injective_id x.regs
  let obs (y : Data (r + 10)) := decide (y.regs (Fin.castAdd 10 out) = 1)
  have hrest (y : Data (r + 10)) {mem : ℕ → ℕ}
      (hy : y.comap low = ⟨x.regs, mem⟩) (hs : mem ∈ (μ.map frame).support) :
      ExecRandLaw w (tail.rename low) y (fun _ => True) T R obs (κ mem) ∧
        AtDepth depth (codeComp w (tail.rename low) y) := by
    obtain ⟨bits, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    obtain ⟨ha, had⟩ := htail bits
    rw [← hy] at ha had
    rw [show κ (frame bits) = ν bits from congrFun hκ bits]
    exact ⟨(ha.rename (x' := y) (Fin.castAdd_injective r 10)).mono
      (fun _ _ => trivial) le_rfl le_rfl,
      ha.execRandWithin.atDepth_rename (Fin.castAdd_injective r 10) had⟩
  have seq := hp.withSupport.seq (κ := κ) (fun y hy => (hrest y hy.1 hy.2).1)
  rw [PMF.bind_map, hκ] at seq
  exact ⟨seq, hp.withSupport.execRandWithin.atDepth_seq hdepth
    (fun y hy => (hrest y hy.1 hy.2).1.execRandWithin) (fun y hy => (hrest y hy.1 hy.2).2)⟩

private theorem sum_map_eq_count {α β : Type*} [DecidableEq α]
    (xs : List β) (f : β → α) (a : α) :
    (xs.map (fun y => if f y = a then 1 else 0)).sum = (xs.map f).count a := by
  rw [List.count_eq_countP, List.countP_map]
  exact List.sum_map_eq_countP fun _ _ => by simp

/-- If the linker installs a uniform bit assignment and the suffix verdict has the law of
`accept` on a uniform witness, the replay count equals the number of assignment and witness
pairs producing that verdict. Assignments installing the same memory count separately. -/
theorem count_of_install {α : Type} [Fintype α] [Nonempty α] {n links r : ℕ}
    {P₀ : Data 10 → Prop} {P₁ : Data r → Prop}
    (tail : Code .exact r) (out : Fin r) (w src base T R depth clock : ℕ)
    (x : Data r) (accept : BitString links → α → Bool) (hcard : Fintype.card α = 2 ^ depth)
    (frame : BitString links → ℕ → ℕ)
    (hprefix : ExecRandLaw w code (initial src links base n x.mem) P₀ (ticks links) links
      (·.mem) ((PMF.uniformOfFintype (BitString links)).map frame) ∧
      AtDepth links (codeComp w code (initial src links base n x.mem)))
    (hb : RandCfg.Bounded w (.running ⟨0, linkedInput src links base n x⟩))
    (hclock : ticks links + T + 1 ≤ clock)
    (htail : ∀ bits : BitString links,
      let a : Data r := ⟨x.regs, frame bits⟩
      ExecRandLaw w tail a P₁ T R (fun y => decide (y.regs out = 1))
        ((PMF.uniformOfFintype α).map (accept bits)) ∧ AtDepth depth (codeComp w tail a))
    (wanted : Bool) :
    (∑ slots : Fin clock → BinaryChoice.Slot w,
      (replay w ((linked tail).program (Fin.castAdd 10 out)) clock slots
        (.running ⟨0, linkedInput src links base n x⟩)).elim 0
        fun c => if c.accepts = wanted then 1 else 0) =
      Nat.card {ab : BitString links × α // accept ab.1 ab.2 = wanted} := by
  obtain ⟨hlaw, hd⟩ := linked_exec_of_install tail out w src base T R depth x
    (fun bits => (PMF.uniformOfFintype α).map (accept bits)) frame hprefix htail
  have hLaw : (PMF.uniformOfFintype (BitString links)).bind
        (fun bits => (PMF.uniformOfFintype α).map (accept bits)) =
      (PMF.uniformOfFintype (BitString links × α)).map (fun ab => accept ab.1 ab.2) := by
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp [PMF.map_comp, Function.comp_def]
  have hh := (hlaw.congr_law hLaw).program_count hd (Fin.castAdd 10 out) hclock RandCfg.accepts
    (by intro y _; rfl) wanted
  have hsize : Fintype.card (BitString links × α) = 2 ^ (links + depth) := by
    rw [Fintype.card_prod, BitString.card, hcard, pow_add]
  rw [PMF.uniformOfFintype_map_apply, hsize, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.div_mul_cancel (by simp) (by simp)] at hh
  rw [sum_replay _ _ _ _ hb, sum_map_eq_count]
  exact_mod_cast hh

end Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

end
