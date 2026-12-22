/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.Call
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# A native short-circuit branch for dependent history decoders

The first verdict controls entry to a child program. On acceptance the child may itself
reject, in which case its returned zero is carried back to the original verdict register.
A writer instead leaves the original verdict in place and returns its full high-bank state.

## Main results

* `guarded` and `dispatch` share the admission test for a combined-bank continuation.
* `exec` combines two decisions, propagating a possible child rejection.
* `exec_writer` guards an output pass and preserves the prefix verdict.
-/

public section

namespace Cslib.WordRAM.CheckedChoice

variable {B : Basis} {r s : ℕ}

/-- Lift a prefix to the low bank and enter the combined-bank body only on acceptance. -/
@[expose] def guarded (p : Code B r) (result : Fin r) (zero : Fin s) (body : Code B (r + s)) :
    Code B (r + s) :=
  .seq (p.rename (Fin.castAdd s))
    (.branch (.lt (Fin.natAdd r zero) (result.castAdd s)) body .skip)

/-- Establish a common postcondition after rejection or after running the chosen body. -/
theorem dispatch {I : Type*} {w t u : ℕ} {p : Code B r} {x y : Data r}
    (result : Fin r) (zero : Fin s) (regs : Fin s → ℕ)
    (first : ExecWithin w p x y t) (zeroAt : regs zero = 0)
    (choice : Option I) (verdict : y.regs result = choice.isSome.toNat)
    (body : Code B (r + s)) (P : Data (r + s) → Prop)
    (reject : choice = none → P (y.banks regs))
    (accept : ∀ i, choice = some i → ∃ z, ExecWithin w body (y.banks regs) z u ∧ P z) :
    ∃ z, ExecWithin w (guarded p result zero body)
        (x.banks regs) z (t + (if choice.isSome then u + 1 else 2)) ∧ P z := by
  let mid := Data.banks y regs
  have run := first.banks_left regs
  have flag : mid.regs (result.castAdd s) = choice.isSome.toNat := by
    simpa only [mid, Data.banks, Fin.addCases_left] using verdict
  have ref : mid.regs (Fin.natAdd r zero) = 0 := by
    simpa only [mid, Data.banks, Fin.addCases_right] using zeroAt
  cases h : choice with
  | none =>
    have no : ¬(Cond.lt (Fin.natAdd r zero) (result.castAdd s)).Holds mid := by
      change ¬mid.regs _ < mid.regs _
      rw [ref, flag, h]
      exact Nat.lt_irrefl 0
    exact ⟨mid, run.seq (ExecWithin.branch_neg no Cslib.Program.ExecWithin.skip), reject h⟩
  | some i =>
    have yes : (Cond.lt (Fin.natAdd r zero) (result.castAdd s)).Holds mid := by
      change mid.regs _ < mid.regs _
      rw [ref, flag, h]
      exact Nat.zero_lt_one
    obtain ⟨z, child, hz⟩ := accept i h
    exact ⟨z, run.seq (ExecWithin.branch_pos yes child), hz⟩

/-- Run the writer in the high bank after a successful low-bank decision. -/
@[expose] def writer (p : Code B r) (result : Fin r) (q : Code B s) (zero : Fin s) :
    Code B (r + s) :=
  guarded p result zero (q.rename (Fin.natAdd r))

/-- Rejection leaves the whole state at the end of the prefix. On success the writer
receives that memory and returns its high-bank state without changing the verdict. -/
theorem exec_writer {I : Type*} {w t u : ℕ} {p : Code B r} {q : Code B s}
    (result : Fin r) (zero : Fin s) {x y : Data r} (regs : Fin s → ℕ)
    (first : ExecWithin w p x y t) (zeroAt : regs zero = 0)
    (choice : Option I) (verdict : y.regs result = choice.isSome.toNat)
    (P : I → Data s → Prop)
    (write : ∀ i, choice = some i → ∃ z, ExecWithin w q ⟨regs, y.mem⟩ z u ∧ P i z) :
    ∃ z, ExecWithin w (writer p result q zero) (x.banks regs) z
        (t + (if choice.isSome then u + 1 else 2)) ∧
      z.regs (result.castAdd s) = choice.isSome.toNat ∧
      (choice = none → z = y.banks regs) ∧
      ∀ i, choice = some i → P i (z.comap (Fin.natAdd r)) := by
  have flag : (y.banks regs).regs (result.castAdd s) = choice.isSome.toNat := by
    simpa only [Data.banks, Fin.addCases_left] using verdict
  refine dispatch result zero regs first zeroAt choice verdict (q.rename (Fin.natAdd r))
    (fun z => z.regs (result.castAdd s) = choice.isSome.toNat ∧
      (choice = none → z = y.banks regs) ∧
      ∀ i, choice = some i → P i (z.comap (Fin.natAdd r))) ?_ ?_
  · rintro rfl
    exact ⟨flag, fun _ => rfl, fun _ h => by cases h⟩
  · intro i h
    obtain ⟨z, run, payload⟩ := write i h
    refine ⟨_, run.banks_right y regs, ?_, fun he => by simp [h] at he, ?_⟩
    · exact (Data.extend_regs_of_forall_ne z (y.banks regs) _
        (fun j => (Fin.castAdd_ne_natAdd result j).symm)).trans flag
    · intro j hj
      obtain rfl := Option.some.inj (h.symm.trans hj)
      rw [Data.comap_extend (Fin.natAdd_injective s r)]
      exact payload

/-- Run the high bank only on a positive low-bank verdict and copy back its flag. -/
@[expose] def code (p : Code B r) (result : Fin r) (q : Code B s) (zero childResult : Fin s) :
    Code B (r + s) :=
  let flag := result.castAdd s
  guarded p result zero
    (.seq (q.rename (Fin.natAdd r)) (.op (.copy flag (Fin.natAdd r childResult))))

/-- A rejected prefix skips all child work and retains the full state at the instant of
rejection. A successful prefix runs only its decoded child's continuation on that memory. -/
theorem exec {I J : Type*} {w t u : ℕ} {p : Code B r} {q : Code B s}
    (result : Fin r) (zero childResult : Fin s) {x y : Data r} (regs : Fin s → ℕ)
    (first : ExecWithin w p x y t) (zeroAt : regs zero = 0)
    (choice : Option I) (tail : I → Option J) (verdict : y.regs result = choice.isSome.toNat)
    (P : I → Data s → Prop)
    (next : ∀ i, choice = some i → ∃ z, ExecWithin w q ⟨regs, y.mem⟩ z u ∧
      z.regs childResult = (tail i).isSome.toNat ∧ P i z) :
    ∃ z, ExecWithin w (code p result q zero childResult) (Data.banks x regs) z
        (t + (if choice.isSome then u + 2 else 2)) ∧
      z.regs (result.castAdd s) = (choice.bind tail).isSome.toNat ∧
      (choice = none → z = y.banks regs) ∧
      ∀ i, choice = some i → P i (z.comap (Fin.natAdd r)) := by
  let mid := y.banks regs
  let body : Code B (r + s) := .seq (q.rename (Fin.natAdd r))
    (.op (.copy (result.castAdd s) (Fin.natAdd r childResult)))
  refine dispatch (u := u + 1) result zero regs first zeroAt choice verdict body
    (fun z => z.regs (result.castAdd s) = (choice.bind tail).isSome.toNat ∧
      (choice = none → z = y.banks regs) ∧
      ∀ i, choice = some i → P i (z.comap (Fin.natAdd r))) ?_ ?_
  · rintro rfl
    refine ⟨?_, fun _ => rfl, fun _ eq => by cases eq⟩
    simpa only [Data.banks, Fin.addCases_left, Option.bind_none, Option.isSome_none] using verdict
  · intro i h
    obtain ⟨z, child, ans, payload⟩ := next i h
    let hi : Fin s → Fin (r + s) := Fin.natAdd r
    let out := z.extend hi mid
    have called := child.banks_right y regs
    have back : out.regs (hi childResult) = (tail i).isSome.toNat :=
      (Data.extend_regs_of_eq (Fin.natAdd_injective s r) z mid childResult _ rfl).trans ans
    let final := out.set (result.castAdd s) (out.regs (hi childResult))
    have cp : ExecWithin (B := B) w (.op (.copy (result.castAdd s) (hi childResult)))
        out final 1 := ExecWithin.copy
    have finalView : final.comap hi = z := by
      unfold final
      rw [Data.comap_set_of_forall_ne _ _ _ (fun j => (Fin.castAdd_ne_natAdd result j).symm)]
      exact Data.comap_extend (Fin.natAdd_injective s r) z mid
    refine ⟨final, called.seq cp, ?_, ?_, ?_⟩
    · simpa only [final, Data.set, Function.update_self, h, Option.bind_some] using back
    · intro eq
      simp [h] at eq
    · intro j eq
      obtain rfl := Option.some.inj (h.symm.trans eq)
      exact finalView.symm ▸ payload

end Cslib.WordRAM.CheckedChoice
