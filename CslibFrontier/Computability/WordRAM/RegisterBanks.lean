/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.RegisterFrame
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Sequencing two programs in disjoint register banks

Two programs with their own register files run one after the other over one shared memory: the
first in the low registers, the second in the high registers. The second program starts from the
memory left by the first.

## Main results

* `Code.followedBy`: run the first program in the low bank, then the second in the high bank.
* `Data.banks`: the starting state, with the first program's state and the second bank's registers.
* `ExecWithin.banks_left` and `ExecWithin.banks_right` lift one stage at a time.
* `ExecWithin.followedBy`: the two stage clocks add, and the high bank of the final state is the
  second program's result.
-/

@[expose] public section

namespace Cslib.WordRAM

variable {B : Basis} {r s : ℕ}

/-- Run `a` in the low register bank, then `b` in the high bank, over one shared memory. -/
def Code.followedBy (a : Code B r) (b : Code B s) : Code B (r + s) :=
  .seq (a.rename (Fin.castAdd s)) (b.rename (Fin.natAdd r))

/-- The state `x` in the low bank, the registers `regs` in the high bank, and the memory of `x`. -/
def Data.banks (x : Data r) (regs : Fin s → ℕ) : Data (r + s) :=
  ⟨Fin.addCases x.regs regs, x.mem⟩

/-- The combined registers fit a word exactly when each bank fits separately.
The shared memory is unrestricted. -/
theorem Data.banks_fits_iff {w : ℕ} (x : Data r) (regs : Fin s → ℕ) :
    (∀ i, Fits w ((x.banks regs).regs i)) ↔
      (∀ i, Fits w (x.regs i)) ∧ (∀ i, Fits w (regs i)) := by
  rw [Fin.forall_fin_add]
  simp only [Data.banks, Fin.addCases_left, Fin.addCases_right]

/-- A low-bank program updates the shared memory and preserves every high register. -/
theorem ExecWithin.banks_left {w T : ℕ} {a : Code B r} {x y : Data r}
    (h : ExecWithin w a x y T) (regs : Fin s → ℕ) :
    ExecWithin w (a.rename (Fin.castAdd s)) (x.banks regs) (y.banks regs) T := by
  have view : (x.banks regs).comap (Fin.castAdd s) = x :=
    Data.ext (funext fun _ => by simp only [Data.comap_regs, Data.banks, Fin.addCases_left]) rfl
  have frame : y.extend (Fin.castAdd s) (x.banks regs) = y.banks regs := by
    refine Data.ext (funext (Fin.addCases (m := r) (n := s) (fun j => ?_) (fun j => ?_))) rfl
    · rw [Data.extend_regs_of_eq (Fin.castAdd_injective r s) _ _ j _ rfl]
      simp only [Data.banks, Fin.addCases_left]
    · rw [Data.extend_regs_of_forall_ne y _ _ (fun k eq =>
        (Nat.ne_of_lt (Nat.lt_add_right j.val k.isLt)) (congrArg Fin.val eq))]
      simp only [Data.banks, Fin.addCases_right]
  rw [← view] at h
  exact frame ▸ h.rename (Fin.castAdd_injective r s)

/-- Lift a high-bank execution that starts with the shared memory of the low bank. -/
theorem ExecWithin.banks_right {w T : ℕ} {b : Code B s} {v : Data s}
    (x : Data r) (regs : Fin s → ℕ) (h : ExecWithin w b ⟨regs, x.mem⟩ v T) :
    ExecWithin w (b.rename (Fin.natAdd r)) (x.banks regs)
      (v.extend (Fin.natAdd r) (x.banks regs)) T := by
  have view : (x.banks regs).comap (Fin.natAdd r) = (⟨regs, x.mem⟩ : Data s) :=
    Data.ext (funext fun _ => by simp only [Data.comap_regs, Data.banks, Fin.addCases_right]) rfl
  rw [← view] at h
  exact h.rename (Fin.natAdd_injective s r)

/-- If `b` starts from the memory left by `a`, the high bank of the final state is the result
of `b`, and the clocks add. -/
theorem ExecWithin.followedBy {w T U : ℕ} {a : Code B r} {b : Code B s}
    {x y : Data r} {u v : Data s} (hA : ExecWithin w a x y T) (hB : ExecWithin w b u v U)
    (hMem : u.mem = y.mem) :
    ∃ z, ExecWithin w (a.followedBy b) (x.banks u.regs) z (T + U) ∧
      z.comap (Fin.natAdd r) = v := by
  have h : ExecWithin w b ⟨u.regs, y.mem⟩ v U := by rwa [← hMem]
  exact ⟨_, (hA.banks_left u.regs).seq (h.banks_right y u.regs),
    Data.comap_extend (Fin.natAdd_injective s r) _ _⟩

/-- If the second stage leaves the shared memory intact, retain both output banks
in the combined state. The first stage may change memory. -/
theorem ExecWithin.followedBy_banks {m T U : ℕ} {p : Code B r} {q : Code B s}
    {a a' : Data r} {b b' : Data s}
    (ha : ExecWithin m p a a' T) (hb : ExecWithin m q b b' U)
    (hm : b.mem = a'.mem) (hmb : b'.mem = a'.mem) :
    ExecWithin m (p.followedBy q) (a.banks b.regs) (a'.banks b'.regs) (T + U) := by
  have h : ExecWithin m q ⟨b.regs, a'.mem⟩ b' U := by rwa [← hm]
  have frame : b'.extend (Fin.natAdd r) (a'.banks b.regs) = a'.banks b'.regs := by
    refine Data.ext (funext <| Fin.addCases (fun i => ?_) fun i => ?_)
      hmb
    · rw [Data.extend_regs_of_forall_ne b' _ _ fun j => (Fin.castAdd_ne_natAdd i j).symm]
      simp only [Data.banks, Fin.addCases_left]
    · rw [Data.extend_regs_of_eq (Fin.natAdd_injective s r) _ _ i _ rfl]
      simp only [Data.banks, Fin.addCases_right]
  exact frame ▸ (ha.banks_left b.regs).seq (h.banks_right a' b.regs)

end Cslib.WordRAM
