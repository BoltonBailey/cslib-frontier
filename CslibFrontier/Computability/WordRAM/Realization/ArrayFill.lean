/-
Copyright (c) 2026 vvauted, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.Tactic.Realize

/-!
# Constant fill of a Word-RAM memory range

`fillConstProg` writes one value into each cell of a contiguous range. Its state and cost
specifications hold for the total memory interpreter. Admissible execution additionally
requires an allocated range and a word-sized value.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure
open StateTransitionSpec (clientState_bind clientState_pure)

attribute [local client_simps] runClient_write

/-- Write one cell and advance the index. The odd-cycle-transversal solver starts each
augmentation round with a positive-length fill. The realization compiler unfolds this step
to show that the first write pays for the enclosing loop iteration. -/
@[expose] def fillConstStep (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((base, val), idx) := d
  Memory.write (base + idx) val
  pure (idx + 1)

/-- Fill `count` consecutive cells `[base, base + count)` with `val`. -/
@[expose] def fillConstProg (base val count : ℕ) : Memory.Prog Unit := do
  let _ ← iterate fillConstStep (base, val) count 0
  pure ()

private theorem realizes_fillConstStep :
    Realizes .exact fillConstStep WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (d.1.1 + d.2) ∧ Fits w (d.2 + 1)) (fun _ _ => 0) := by
  unfold fillConstStep
  realize
  · exact h.1
  · exact h.2

/-- Realization with a word-size bound on the endpoint of the range. The memory allocation
requirement is supplied by history admissibility. -/
theorem realizes_fillConstProg_of_fits :
    Realizes .exact (fun ((base, val), count) => fillConstProg base val count)
      WordEncoding.encode WordEncoding.encode
      (fun w ((base, _), count) _ => Fits w (base + count)) (fun _ _ => 0) := by
  have hraw : Realizes .exact (fun d : (ℕ × ℕ) × ℕ => fillConstProg d.1.1 d.1.2 d.2)
      WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (d.1.1 + d.2)) (fun _ _ => 0) := by
    unfold fillConstProg
    realize [realizes_fillConstStep]
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (idx : ℕ) _ => idx + rem = d.2) ?_ (Nat.zero_add _)
    intro rem idx t hsum
    dsimp only [fillConstStep]
    simp only [client_simps]
    exact ⟨⟨h.of_le (by omega), h.of_le (by omega)⟩, by omega⟩
  exact hraw.congr (fun ⟨⟨_, _⟩, _⟩ => rfl)

/-- Uniform `Realizes .exact` certificate for an allocated range, with `work = 0`. -/
theorem realizes_fillConstProg :
    Realizes .exact (fun ((base, val), count) => fillConstProg base val count)
      WordEncoding.encode WordEncoding.encode
      (fun _ ((base, _), count) s => base + count ≤ s.frontier) (fun _ _ => 0) :=
  realizes_fillConstProg_of_fits.consequence
    (fun _ ⟨⟨_, _⟩, _⟩ _ _ hwf h => hwf.frontier_fits.of_le h) (fun _ _ => le_rfl)

private theorem fillConstProg_effect (base val count : ℕ) (s : Memory.State) :
    let t := (Memory.spec 0).clientState s (fillConstProg base val count)
    (∀ i < count, t.mem (base + i) = val) ∧
      (∀ a, a < base ∨ base + count ≤ a → t.mem a = s.mem a) ∧
      t.frontier = s.frontier := by
  unfold fillConstProg
  rw [clientState_bind, clientState_pure]
  exact (iterate_nat_inv fillConstStep (base, val) count
    (fun idx t => (∀ i < idx, t.mem (base + i) = val) ∧
      (∀ a, a < base ∨ base + count ≤ a → t.mem a = s.mem a) ∧ t.frontier = s.frontier)
    (fun idx hidx t ⟨hprev, hframe, hfrontier⟩ => by
      dsimp only [fillConstStep]
      rw [clientResult_bind_write, clientState_bind_write,
        StateTransitionSpec.clientResult_pure, clientState_pure]
      exact ⟨rfl, fun i hi => by grind [Function.update_apply],
        fun a ha => by grind [Function.update_apply], hfrontier⟩)
    s ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩).2

/-- In the total memory interpreter, the selected range is filled and all other cells are
preserved. -/
theorem fillConstProg_state (base val count : ℕ) (s : Memory.State) :
    let t := (Memory.spec 0).clientState s (fillConstProg base val count)
    (∀ i < count, t.mem (base + i) = val) ∧
      (∀ a, a < base ∨ base + count ≤ a → t.mem a = s.mem a) :=
  let h := fillConstProg_effect base val count s
  ⟨h.1, h.2.1⟩

/-- The fill program preserves a cell outside its addressed range. -/
theorem preservesAt_fillConstProg {base val count a : ℕ}
    (ha : a < base ∨ base + count ≤ a) : PreservesAt a (fillConstProg base val count) :=
  fun s => (fillConstProg_state base val count s).2 a ha

/-- The memory cost of the fill program is bounded by the number of cells it writes. -/
theorem memoryCost_fillConstProg_le (base val count : ℕ) (s : Memory.State) :
    memoryCost (fillConstProg base val count) s ≤ count := by
  unfold fillConstProg
  exact (memoryCost_bind_le (memoryCost_iterate_le_of fillConstStep 1 (base, val)
    (fun _ _ => le_rfl) count 0 s) fun _ t => (memoryCost_pure () t).le).trans (by omega)

/-- The fill program is admissible on an allocated range when the stored value fits a word. -/
theorem validHistory_fillConstProg {w base val count : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hend : base + count ≤ s.frontier) (hval : Fits w val) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillConstProg base val count)) := by
  unfold fillConstProg
  exact validHistory_iterate_nat_bind
    (Inv := fun t => Memory.WellFormed w t ∧ base + count ≤ t.frontier) ⟨hwf, hend⟩
    (fun idx hidx t ht =>
      ⟨validHistory_write_bind (by grind) hval (validHistory_pure _ _ _), rfl⟩)
    fun _ _ _ => validHistory_pure _ _ _

/-- Framed specification for `fillConstProg`: fills `[base, base + count)` with `val`, preserves
frontier and all cells outside `[base, base + count)`, costs at most `count`, and preserves
`WellFormed`. -/
theorem fillConstProg_spec {w base val count : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hval : Fits w val) (_hcount : Fits w count)
    (hbound : base + count ≤ s.frontier) :
    Memory.FramedTriple w s (fillConstProg base val count) count (Set.Ico base (base + count))
      fun _ s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        ∀ j < count, s'.mem (base + j) = val := by
  have heffect := fillConstProg_effect base val count s
  have hv := validHistory_fillConstProg hwf hbound hval
  exact framedTriple_iff_realization.mpr ⟨hv, memoryCost_fillConstProg_le _ _ _ s,
    ⟨heffect.2.2.ge, fun a _ ha => heffect.2.1 a (by grind)⟩,
    heffect.2.2, wellFormed_clientState hwf hv, heffect.1⟩

end Cslib.WordRAM.Realization
