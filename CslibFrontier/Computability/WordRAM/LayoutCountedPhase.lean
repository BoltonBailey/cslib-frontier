/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.LayoutExpressionBank
import CslibFrontier.Computability.WordRAM.LayoutRowPhase
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Writing a row in a countdown loop

The repeating and final phases of a schedule may require different amounts
of scratch space. Reserve a common bank large enough for either phase, with
two preserved registers above it. Only the repeating phase uses the last
register, which supplies one for the decrement.

## Main results

* `Bank.write_counted` optionally decrements a counter before evaluating
  the row and successor expressions. Both control registers survive the write.
-/

public section

namespace Cslib.WordRAM.LayoutExpression

private def tick {n : ℕ} (counter : Fin n) (extra : ℕ) (dec : Bool) :
    Code .exact ((n + extra) + 2) :=
  let i := (counter.castAdd extra).castAdd 2
  if dec then .op (.exactBin .sub i i (Fin.natAdd (n + extra) 1)) else .skip

private theorem tick_exec {n extra w : ℕ} (counter : Fin n) (dec : Bool)
    (x : Data ((n + extra) + 2)) (env : Fin n → ℕ)
    (words : ∀ i : Fin n, x.regs ((i.castAdd extra).castAdd 2) =
      env i + if i = counter then dec.toNat else 0)
    (unit : dec = true → x.regs (Fin.natAdd (n + extra) 1) = 1)
    (fits : dec = true → Fits w (env counter)) :
    ∃ y, ExecWithin w (tick counter extra dec) x y dec.toNat ∧ y.mem = x.mem ∧
      (∀ i : Fin n, y.regs ((i.castAdd extra).castAdd 2) = env i) ∧
      ∀ i : Fin 2, y.regs (Fin.natAdd (n + extra) i) = x.regs (Fin.natAdd (n + extra) i) := by
  cases dec with
  | false =>
    exact ⟨x, ⟨0, le_rfl, .skip⟩, rfl, fun i => by simpa using words i, fun _ => rfl⟩
  | true =>
    let low (i : Fin n) := (i.castAdd extra).castAdd 2
    have one : x.regs (Fin.natAdd (n + extra) 1) = 1 := unit rfl
    have hc : x.regs (low counter) = env counter + 1 := by simpa [low] using words counter
    have hf := fits rfl
    refine ⟨x.set (low counter) (env counter), ?_, rfl, ?_, ?_⟩
    · change ExecWithin w (.op (.exactBin .sub (low counter) (low counter)
        (Fin.natAdd (n + extra) 1))) _ _ 1
      apply WP.execWithin
      wram_exec [hc, one, hf]
      rfl
    · intro i
      by_cases h : i = counter
      · subst i
        exact Function.update_self ..
      · have ne : low i ≠ low counter :=
          fun eq => h (Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ eq))
        exact (Function.update_of_ne ne ..).trans (by simpa [h] using words i)
    · intro i
      exact Function.update_of_ne (Fin.castAdd_ne_natAdd (counter.castAdd extra) i).symm ..

/-- Choose any sufficiently large scratch bank after compiling the expressions.
The input expressions see the counter after the optional decrement. The row
and successor bank use that same environment. A repeating phase must also
have room for the subtraction result, even if it immediately overwrites it. -/
theorem Bank.write_counted {α : Type*} {n r : ℕ} {env next : α → Fin n → ℕ}
    {row : α → Fin r → ℕ} {dst : α → ℕ}
    (values : Bank env row) (address : Scalar env dst) (counter : Fin n) (dec : Bool)
    (advance : Bank env next) :
    ∃ need ticks : ℕ, ∀ extra ≥ need, ∃ p : Code .exact ((n + extra) + 2),
      ∀ a (x : Data ((n + extra) + 2)) w,
        (∀ i : Fin n, x.regs ((i.castAdd extra).castAdd 2) =
          env a i + if i = counter then dec.toNat else 0) →
        (dec = true → x.regs (Fin.natAdd (n + extra) 1) = 1) →
        (dec = true → Fits w (env a counter)) →
        (∀ i, Fits w (next a i)) → (∀ i, Fits w (row a i)) → Fits w (dst a + r) →
        ∃ y, ExecWithin w p x y ticks ∧
          y.mem = ScratchInput.installPrefix x.mem ((List.ofFn (row a)).getD · 0) (dst a) r ∧
          (∀ i : Fin n, y.regs ((i.castAdd extra).castAdd 2) = next a i) ∧
          ∀ i : Fin 2, y.regs (Fin.natAdd (n + extra) i) =
            x.regs (Fin.natAdd (n + extra) i) := by
  obtain ⟨need, ticks, body, run⟩ := values.write_and_advance address advance
  refine ⟨need, dec.toNat + ticks, ?_⟩
  intro extra room
  let inc := (Fin.castLEEmb (Nat.add_le_add_left room n)).trans (Fin.castAddEmb 2)
  refine ⟨.seq (tick counter extra dec) (body.rename inc), ?_⟩
  intro a x w words unit fits hn hr hd
  obtain ⟨z, step, mem, live, keep⟩ := tick_exec counter dec x (env a) words unit fits
  have eq (i : Fin n) : inc (i.castAdd need) = (i.castAdd extra).castAdd 2 := Fin.ext rfl
  obtain ⟨y, go, write, outputs⟩ := run a (z.comap inc) w
    (fun i => (congrArg z.regs (eq i)).trans (live i)) hn hr hd
  refine ⟨_, step.seq (go.rename inc.injective), ?_, ?_, ?_⟩
  · rw [Data.extend_mem, write, Data.comap_mem, mem]
  · intro i
    exact (Data.extend_regs_of_eq inc.injective y z _ _ (eq i)).trans (outputs i)
  · intro i
    exact (Data.extend_regs_of_forall_ne y z _ (fun _ => Fin.castAdd_ne_natAdd _ i)).trans (keep i)

end Cslib.WordRAM.LayoutExpression
