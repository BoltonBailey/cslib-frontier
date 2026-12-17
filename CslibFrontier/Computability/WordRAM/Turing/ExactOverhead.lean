/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.WordRAM.ExactDegree
import CslibFrontier.Computability.WordRAM.Turing.Overhead

/-!
# Width-sensitive simulation overhead for the exact basis

All exact primitives fit the same cubic estimate as sparse-memory scanning.
Initial input length, time allowance and word width remain distinct inputs to
the bound.

## Main results

* `Program.computableInO_of_executes_exact` turns a bounded execution at a chosen width
  into a multitape computation without a separate predicate on allowed widths.
* `Program.exists_clocked_tm_of_executes_exact`: one fixed machine reads the width, step
  allowance and input of an exact program from its request, and has halted with the program's
  value at every clock of at least a constant times the cubic simulation cost.
-/

public section

namespace Cslib.WordRAM

open Turing.MultiTapeTM

/-- Exact word-RAM execution on a fixed program has cubic overhead per step in
the product of word width and a bound on the number of stored cells. -/
theorem Program.computableInO_of_executes_exact
    {α : Type} {encIn : α ↪ List Bool} {r : ℕ}
    (p : Program .exact r) {words : α → List ℕ} {f width steps Tw Sw Te Se Ts Ss : α → ℕ}
    (runs : ∀ a, ∃ t ≤ steps a, Executes (width a) p (.init (words a)) (f a) t)
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hencode : Turing.MultiTapeTM.ComputableInOWithOutput words encIn
      (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encIn encNat Ts Ss) :
    Turing.MultiTapeTM.ComputableInOWithOutput f encIn encNat
      (fun a => (encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1)) ^ 3)
      (fun a => (encIn a).length + Sw a + Se a + Ss a +
        (((words a).length + steps a + 1) * (width a + 1)) ^ 3) := by
  have h : p.ComputesInTime (fun _ => words) (fun a _ => steps a)
      (fun a w => w = width a) f := by
    rintro a _ rfl _
    obtain ⟨t, ht, hex⟩ := runs a
    exact ⟨t, hex, ht⟩
  exact h.computableInO_of_width Basis.exact.cubicPrimitives_hasDegree hwidth
    (fun _ => rfl) hfits hencode hsteps (fun _ => le_rfl)

/-- One fixed binary multitape machine simulates `program` on every admitted request. A request
is a unary word width `w`, a binary step allowance `T` and an encoded frame `f`, from which the
program's input words are computed within time `O(|f| + cost f)`. If the input words fit in `w`
bits and the program halts with `value` within `T` steps at width `w`, then at every clock `t` of
at least `C` times the request length, `cost f` and the cubic simulation cost, the machine has
halted with output `value`. -/
theorem Program.exists_clocked_tm_of_executes_exact {r : ℕ} (program : Program .exact r)
    {Frame : Type} (encFrame : Frame ↪ List Bool) (words : Frame → List ℕ) (cost : Frame → ℕ)
    {space : Frame → ℕ} (hwords : ComputableInOWithOutput words encFrame (encList encNat)
      (fun f => (encFrame f).length + cost f) space) :
    let request := encProd encUnary (encProd encNat encFrame)
    ∃ (C k : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM k Bool Q),
      ∀ w T f value t, InputFits w (words f) →
        (∃ s ≤ T, Executes w program (.init (words f)) value s) →
        C * ((request (w, T, f)).length + cost f +
          (T + 1) * (((words f).length + T + 1) * (w + 1)) ^ 3 + 1) ≤ t →
        let last := tm.runFrom (tm.initCfg (request (w, T, f))) t
        last.Halted ∧ last.output = encNat value := by
  intro request
  let Admitted : ℕ × ℕ × Frame → Prop := fun (w, T, f) =>
    InputFits w (words f) ∧ ∃ value, ∃ t ≤ T, Executes w program (.init (words f)) value t
  let A := {p // Admitted p}
  let enc : A ↪ List Bool := (Function.Embedding.subtype Admitted).trans request
  let size := fun a : A => (enc a).length
  let width := fun a : A => a.val.1
  let steps := fun a : A => a.val.2.1
  let frame := fun a : A => a.val.2.2
  have good (a : A) : InputFits (width a) (words (frame a)) ∧
      ∃ v, ∃ t ≤ steps a, Executes (width a) program (.init (words (frame a))) v t := a.property
  have res (a : A) := Classical.choose_spec (good a).2
  have view : ComputableInOWithOutput (fun a : A => a.val) enc request size size :=
    .of_eq fun _ => rfl
  have hFrame (a : A) : (encFrame (frame a)).length ≤ size a := by
    change (encFrame a.val.2.2).length ≤ (request a.val).length
    simp only [request, length_encProd]
    omega
  have vwords := (hwords.comp view.snd'.snd').mono_time 2
    (T' := fun a => size a + cost (frame a)) fun a => by
      have := hFrame a
      simp only [frame] at this ⊢
      omega
  have sim := Program.computableInO_of_executes_exact program res view.fst' (fun a => (good a).1)
    vwords view.snd'.fst'
  obtain ⟨C, ⟨k, Q, hQ, tm, ht⟩, _⟩ := sim.mono_time 4 (T' := fun a => size a + cost (frame a) +
    (steps a + 1) * (((words (frame a)).length + steps a + 1) * (width a + 1)) ^ 3) fun _ => by
      simp only [size, frame, steps, width]
      omega
  refine ⟨C, k, Q, hQ, tm, fun w T f value t hfits hrun hclock => ?_⟩
  let a : A := ⟨(w, T, f), hfits, value, hrun⟩
  have same : Classical.choose (good a).2 = value := by
    obtain ⟨_, _, first⟩ := res a
    obtain ⟨_, _, other⟩ := hrun
    exact (first.unique other).1
  rw [← same]
  exact (ht a).runFrom_of_le hclock

end Cslib.WordRAM
