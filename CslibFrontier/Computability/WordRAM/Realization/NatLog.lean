/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
public import CslibFrontier.Foundations.Data.Nat.IterLog
import CslibFrontier.Tactic.Realize

/-!
# Pure-register Word-RAM logarithm and iterated logarithm routines

This module provides zero-memory-cost (`memoryCost = 0`) Word-RAM programs computing `Nat.log 2 x`
and `Nat.iterLog k x` via pure register arithmetic (`boundedWhile` and `iterate`), certified with
both `Memory.FramedTriple` (`cost = 0`, `S = ∅`) and `Realizes .exact`.

## Main definitions

* `natLog2Prog`: compute `⌊log₂ x⌋` using register right-shifts with zero memory accesses.
* `iterLogProg`: compute the `k`-fold iterated floor logarithm `Nat.iterLog k x` with zero memory
  accesses.

## Main results

* `natLog2Prog_spec`, `realizes_natLog2Prog`: `Memory.FramedTriple` (`cost = 0`) and
  `Realizes .exact` (`work = Nat.log 2 x + 2`) certificates for `natLog2Prog`.
* `iterLogProg_spec`, `realizes_iterLogProg`: `Memory.FramedTriple` (`cost = 0`) and
  `Realizes .exact` (`work = k * (Nat.log 2 x + 3)`) certificates for `iterLogProg`.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

private def natLog2Step (q : Unit × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  pure (q.2.1 >>> 1, q.2.2 + 1)

/-- Compute `⌊log₂ x⌋` using register shifts with zero memory accesses (`memoryCost = 0`). -/
def natLog2Prog (x : ℕ) : Memory.Prog ℕ := do
  let p ← boundedWhile (fun _ (p : ℕ × ℕ) => 1 < p.1) natLog2Step () (Nat.log 2 x) (x, 0)
  pure p.2

private theorem natLog2_loop_spec (w fuel a b : ℕ) (hfuel : Nat.log 2 a ≤ fuel)
    (s : Memory.State) :
    let prog := boundedWhile (fun _ (p : ℕ × ℕ) => 1 < p.1) natLog2Step () fuel (a, b)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    ((Memory.spec 0).clientResult s prog).2 = b + Nat.log 2 a ∧
    (Memory.spec 0).clientState s prog = s ∧
    memoryCost prog s = 0 := by
  induction fuel generalizing a b with
  | zero =>
    have hlog : Nat.log 2 a = 0 := Nat.eq_zero_of_le_zero hfuel
    simp [boundedWhile, client_simps, hlog, StateTransitionSpec.validHistory_nil]
  | succ fuel ih =>
    by_cases ha : 1 < a
    · have hdiv : a >>> 1 = a / 2 := Nat.shiftRight_eq_div_pow a 1
      have hlog : Nat.log 2 a = Nat.log 2 (a / 2) + 1 := Nat.log_of_one_lt_of_le (by decide) ha
      have hrec := ih (a / 2) (b + 1) (by omega)
      have hprog : boundedWhile (fun _ (p : ℕ × ℕ) => 1 < p.1) natLog2Step () (fuel + 1) (a, b) =
          boundedWhile (fun _ (p : ℕ × ℕ) => 1 < p.1) natLog2Step () fuel (a / 2, b + 1) := by
        simp only [boundedWhile, natLog2Step, ha, ↓reduceIte, pure_bind, hdiv]
      rw [hprog]
      grind
    · have hlog : Nat.log 2 a = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
      simp [boundedWhile, ha, client_simps, hlog, StateTransitionSpec.validHistory_nil]

/-- Framed specification for `natLog2Prog`: returns `Nat.log 2 x` in `memoryCost = 0` and leaves
memory unchanged (`s' = s`). -/
theorem natLog2Prog_spec (w x : ℕ) (s : Memory.State) :
    Memory.FramedTriple w s (natLog2Prog x) 0 ∅ fun res s' =>
      s' = s ∧ res = Nat.log 2 x := by
  obtain ⟨hv, hres, hst, hcost⟩ := natLog2_loop_spec w (Nat.log 2 x) x 0 le_rfl s
  refine framedTriple_iff_realization.mpr ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by simp [natLog2Prog, client_simps, hcost],
    by simpa [natLog2Prog, client_simps, hst] using Memory.Modifies.refl ∅ s,
    by simp [natLog2Prog, client_simps, hst],
    by simp [natLog2Prog, client_simps, hres]⟩

/-- Uniform `Realizes .exact` certificate for `natLog2Prog` with zero memory accesses and
`O(Nat.log 2 x + 1)` local register work. -/
theorem realizes_natLog2Prog :
    Realizes .exact natLog2Prog WordEncoding.encode WordEncoding.encode
      (fun w _ _ => Fits w 1) (fun x _ => Nat.log 2 x + 2) := by
  have hraw : Realizes .exact natLog2Prog WordEncoding.encode WordEncoding.encode
      (fun w x s =>
        Fits w 1 ∧
        whileSafe (fun _ (p : ℕ × ℕ) => 1 < p.1) natLog2Step
          (fun w (q : Unit × (ℕ × ℕ)) _ => Fits w (q.2.2 + 1)) w () (Nat.log 2 x) (x, 0) s)
      (fun x s =>
        whileWork (fun _ (p : ℕ × ℕ) => 1 < p.1) natLog2Step
          (fun _ _ => 0) () (Nat.log 2 x) (x, 0) s + 1) := by
    unfold natLog2Prog natLog2Step
    realize
    · exact h.1
    · exact fun _ => whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl)
        (fun _ _ _ hp => ⟨h.1, hp⟩) h.2
    · exact Nat.le_succ _
  refine hraw.consequence_work (fun w x s hwords _ hv h1 => ⟨h1, ?_⟩)
    (fun _ x s _ _ _ _ => ?_)
  · refine whileSafe_of_measure (fun _ (p : ℕ × ℕ) => 1 < p.1) natLog2Step
      (fun w (q : Unit × (ℕ × ℕ)) _ => Fits w (q.2.2 + 1)) w ()
      (fun p _ => p.2 + Nat.log 2 p.1 ≤ Nat.log 2 x) (fun p _ => Nat.log 2 p.1)
      (fun p _ _ hr hg => by
        have hpos : 0 < Nat.log 2 p.1 := Nat.log_pos (by decide) hg
        omega)
      (fun p _ hI hg _ => ?_)
      (by simp) le_rfl ((validHistory_bind' w _ _ s).mp hv).1
    have hdiv : p.1 >>> 1 = p.1 / 2 := Nat.shiftRight_eq_div_pow p.1 1
    have hlog : Nat.log 2 p.1 = Nat.log 2 (p.1 / 2) + 1 := Nat.log_of_one_lt_of_le (by decide) hg
    have hx : Fits w x := hwords 0
    have hlogx : Nat.log 2 x ≤ x := Nat.log_le_self 2 x
    dsimp only [natLog2Step, StateTransitionSpec.clientResult_pure]
    exact ⟨hx.of_le (by omega), by grind, by grind⟩
  · have hle := whileWork_le (fun _ (p : ℕ × ℕ) => 1 < p.1) natLog2Step
      (work := fun _ _ => 0) (K := 0) (fun _ _ => le_rfl) () (Nat.log 2 x) (x, 0) s
    omega

/-- Compute the iterated base-2 floor logarithm `Nat.iterLog k x` with zero memory accesses
(`memoryCost = 0`). -/
def iterLogProg (k x : ℕ) : Memory.Prog ℕ :=
  iterate (fun (q : Unit × ℕ) => natLog2Prog q.2) () k x

/-- Framed specification for `iterLogProg`: returns `Nat.iterLog k x` in `memoryCost = 0` and
leaves memory unchanged (`s' = s`). -/
theorem iterLogProg_spec (w k x : ℕ) (s : Memory.State) :
    Memory.FramedTriple w s (iterLogProg k x) 0 ∅ fun res s' =>
      s' = s ∧ res = Nat.iterLog k x := by
  induction k generalizing x with
  | zero => exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  | succ k ih =>
    refine Memory.FramedTriple.bind_same (c₁ := 0) (c₂ := 0)
      ((natLog2Prog_spec w x s).mono le_rfl ?_)
    rintro a s₁ ⟨rfl, rfl⟩
    exact (ih (Nat.log 2 x)).mono le_rfl fun res s' ⟨hs', hres⟩ =>
      ⟨hs', hres.trans (Nat.iterLog_succ_apply k x).symm⟩

private theorem iterLog_work_le (x k a : ℕ) (ha : a ≤ x) (s : Memory.State) :
    iterationWork (fun (q : Unit × ℕ) => natLog2Prog q.2)
      (fun q _ => Nat.log 2 q.2 + 2) () k a s ≤ k * (Nat.log 2 x + 3) := by
  induction k generalizing a s with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨_, _, _, _, hres⟩ := Memory.framedTriple_iff.mp (natLog2Prog_spec 0 a s)
    have ha_log : Nat.log 2 a ≤ Nat.log 2 x := Nat.log_mono_right ha
    have ih' := ih _ (hres ▸ (Nat.log_le_self 2 a).trans ha)
      ((Memory.spec 0).clientState s (natLog2Prog a))
    simp only [iterationWork, Nat.succ_mul] at ih' ⊢
    omega

/-- Uniform `Realizes .exact` certificate for `iterLogProg` with zero memory accesses and
`O(k * (Nat.log 2 x + 3))` local register work. -/
theorem realizes_iterLogProg :
    Realizes .exact (fun (k, x) => iterLogProg k x) WordEncoding.encode WordEncoding.encode
      (fun w _ _ => Fits w 1) (fun (k, x) _ => k * (Nat.log 2 x + 3)) := by
  realize [realizes_natLog2Prog]
  · exact iterationSafe_of_stepInv _ _ w _ (fun _ _ _ => True)
      (fun _ _ _ _ => ⟨h, trivial⟩) trivial
  · exact iterLog_work_le d.2 d.1 d.2 le_rfl s

end Cslib.WordRAM.Realization
