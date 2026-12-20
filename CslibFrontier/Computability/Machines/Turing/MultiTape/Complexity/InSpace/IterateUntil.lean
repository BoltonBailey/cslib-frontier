/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelComp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelIterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.SpaceNormalForm
import CslibFrontier.Tactic.Space

/-!
# Iterating until a test holds, within space

`Turing.MultiTapeTM.ComputableInSpaceWithOutput.iterate` runs a step a computed number of times, and
charges
the binary counter. A simulation whose running time is not computable needs a loop that stops when
a test on the state holds instead. Such a loop is computable within the space of the start, of the
rounds and of the states, whatever the number of rounds.

The loop runs on options: a round (`Turing.MultiTapeTM.ComputableInSpaceWithOutput.untilStep`) takes
a step
unless the test holds, and then returns `none`, whose encoding is empty. The machine is
`Turing.MultiTapeTM.iterateWhile`, which repeats a round until the empty word.

## Main results

* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.iterateWhileSome`: iterating a round on options
  until it
  returns `none`.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.iterateUntil`: iterating a step until a test
  holds, within
  the space of the start, of the rounds and of the states.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpaceWithOutput

open BigOLe

variable {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}

section Round

variable [Inhabited β]

/-- A round of the loop: a state that is done ends the loop, any other state takes a step. -/
private def untilStep (step : β → β) (done : β → Bool) (o : Option β) : Option β :=
  if o.isSome && !done (o.getD default) then some (step (o.getD default)) else none

private theorem untilStep_some (step : β → β) (done : β → Bool) (b : β) :
    untilStep step done (some b) = if done b then none else some (step b) := by
  cases h : done b <;> simp [untilStep, h]

private theorem iterate_untilStep (step : β → β) (done : β → Bool) (b : β) {m : ℕ}
    (hm : ∀ j < m, done (step^[j] b) = false) :
    (untilStep step done)^[m] (some b) = some (step^[m] b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih fun j hj => hm j (by omega), untilStep_some,
      hm m (by omega), Function.iterate_succ_apply']
    rfl

/-- A round of the loop is computable within the space of the step and of the test. -/
private theorem untilStep_inSpace {step : β → β} {done : β → Bool} {Ss Sd : β → ℕ}
    (hstep : ComputableInSpaceWithOutput step encB encB Ss)
    (hdone : ComputableInSpaceWithOutput done encB encBool Sd) :
    ComputableInSpaceWithOutput (untilStep step done) (encSilentOption encB) (encSilentOption encB)
      fun o => (encSilentOption encB o).length + Ss (o.getD default) + Sd (o.getD default) := by
  have hget :
    ComputableInSpaceWithOutput (fun o : Option β => o.getD default) (encSilentOption encB) encB
      fun o => (encSilentOption encB o).length + Ss (o.getD default) + Sd (o.getD default) := by
    space
  have _ := budget_comp hdone hget (.of_le fun _ => by omega)
  have _ := budget_comp hstep hget (.of_le fun _ => by omega)
  space [untilStep]

end Round

/-- **Iterating a round on options until it returns `none`**, within the space of the start, of
the rounds and of the states. The number of rounds `r x` need not be computable. -/
theorem iterateWhileSome {f : Option β → Option β} {Sf : Option β → ℕ}
    (hf : ComputableInSpaceWithOutput f (encSilentOption encB) (encSilentOption encB) Sf)
    {start : α → Option β} {Si : α → ℕ}
    (hstart : ComputableInSpaceWithOutput start encIn (encSilentOption encB) Si) {r Q B : α → ℕ}
    (hr : ∀ x, f^[r x + 1] (start x) = none) (hlt : ∀ x, ∀ j ≤ r x, f^[j] (start x) ≠ none)
    (hspace : ∀ x, ∀ j ≤ r x, Sf (f^[j] (start x)) ≤ Q x)
    (hstate : ∀ x, ∀ j ≤ r x, (encSilentOption encB (f^[j] (start x))).length ≤ B x) :
    ComputableInSpaceWithOutput (fun x => f^[r x] (start x)) encIn (encSilentOption encB)
      fun x => Si x + Q x + B x := by
  obtain ⟨T, c, ⟨k, St, hSt, tm, htm⟩, -⟩ := Internal.NormalForm.space hf
  obtain ⟨Ti, ci, ⟨ki, Sti, hSti, tmi, htmi⟩, -⟩ := Internal.NormalForm.space hstart
  let : Finite St := hSt
  let : Finite Sti := hSti
  let tmax (x : α) := (Finset.Iic (r x)).sup fun n => c * (T (f^[n] (start x)) + 1)
  let C := ci + 2 * (k + 3) * (c + 6 * k + 54) + 10 * k + 6 * max ki (k + 1 + 2) + 60
  refine ⟨fun x => ci * (Ti x + 1) + ((r x + 1) * (tmax x + 10 * B x + 24) + 8 * B x + 17) +
      4 * (encSilentOption encB (start x)).length + 9,
    C, ⟨_, _, inferInstance, (tm.iterateWhile true).comp tmi true, fun x => ?_⟩,
    fun x => (hstate x (r x) le_rfl).trans
      ((by omega : B x ≤ 1 * (Si x + Q x + B x + 1)).trans
        (Nat.mul_le_mul_right _ (by dsimp only [C]; omega)))⟩
  have hloop := computesTidily_iterateWhile (tm := tm)
    (w := fun n => encSilentOption encB (f^[n] (start x))) (r := r x)
    (t := tmax x) (s := c * (Q x + 1)) (l := B x)
    (fun n hn => by
      simpa only [Function.iterate_succ_apply'] using TransformsTapes.mono
        (htm (f^[n] (start x)))
        (Finset.le_sup (f := fun n => c * (T (f^[n] (start x)) + 1)) (Finset.mem_Iic.mpr hn))
        (Nat.mul_le_mul_left c (Nat.add_le_add_right (hspace x n hn) 1)))
    (hstate x)
    (fun n hn hnil => hlt x (n + 1) (by omega) ((encSilentOption encB).injective hnil))
    (by rw [hr x]; rfl) true
  have h0 := hstate x 0 (Nat.zero_le _)
  simp only [Function.iterate_zero, id_eq] at h0
  refine (((htmi x).comp hloop true).mono le_rfl ?_).computesInTimeAndSpace
  set S := Si x + Q x + B x + 1
  change _ ≤ C * S
  have hci : ci * (Si x + 1) ≤ ci * S := Nat.mul_le_mul_left ci (by omega)
  have hc : c * (Q x + 1) ≤ c * S := Nat.mul_le_mul_left c (by omega)
  have h1 : c * (Q x + 1) + 10 * B x + 6 * k + 44 ≤ (c + 6 * k + 54) * S := by
    have hk : 6 * k * 1 ≤ 6 * k * S := Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.add_mul, Nat.mul_one] at hk ⊢
    omega
  have h2 := (Nat.mul_le_mul_left (2 * (k + 3)) h1).trans_eq (Nat.mul_assoc ..).symm
  have h3 : 5 * B x + 4 * k + 26 + 5 * (encSilentOption encB (start x)).length +
      (6 * max ki (k + 1 + 2) + 20) ≤ (10 * k + 6 * max ki (k + 1 + 2) + 60) * S := by
    have hm : (10 * k + 6 * max ki (k + 1 + 2) + 50) * 1 ≤
        (10 * k + 6 * max ki (k + 1 + 2) + 50) * S := Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.add_mul, Nat.mul_one] at hm ⊢
    omega
  have hC : C * S = ci * S + 2 * (k + 3) * (c + 6 * k + 54) * S +
      (10 * k + 6 * max ki (k + 1 + 2) + 60) * S := by
    dsimp only [C]
    simp only [Nat.add_mul]
    omega
  omega

/-- **Iterating a step until a test holds**, within the space of the start, of the rounds and of
the states. The number of steps `n x`, the first at which the test holds, need not be
computable. -/
theorem iterateUntil {init : α → β} {step : β → β} {done : β → Bool} {n : α → ℕ}
    {Si Q B : α → ℕ} {Ss Sd : β → ℕ}
    (hinit : ComputableInSpaceWithOutput init encIn encB Si)
    (hstep : ComputableInSpaceWithOutput step encB encB Ss)
    (hdone : ComputableInSpaceWithOutput done encB encBool Sd)
    (hn : ∀ x, done (step^[n x] (init x)) = true)
    (hlt : ∀ x, ∀ j < n x, done (step^[j] (init x)) = false)
    (hspace : ∀ x, ∀ j ≤ n x, Ss (step^[j] (init x)) + Sd (step^[j] (init x)) ≤ Q x)
    (hstate : ∀ x, ∀ j ≤ n x, (encB (step^[j] (init x))).length ≤ B x) :
    ComputableInSpaceWithOutput (fun x => step^[n x] (init x)) encIn encB fun x =>
      Si x + Q x + B x := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
  · exact (hinit.of_enc_eq (g := fun x => step^[n x] (init x)) fun x => isEmptyElim x).weaken
      ⟨0, fun x => isEmptyElim x⟩
  let : Inhabited β := ⟨init x₀⟩
  have hit (x : α) {j : ℕ} (hj : j ≤ n x) :
      (untilStep step done)^[j] (some (init x)) = some (step^[j] (init x)) :=
    iterate_untilStep step done _ fun i hi => hlt x i (by omega)
  have h := iterateWhileSome (untilStep_inSpace hstep hdone)
    (budget_optionSome hinit) (r := n) (Q := fun x => Q x + B x + 1) (B := fun x => B x + 1)
    (fun x => by rw [Function.iterate_succ_apply', hit x le_rfl, untilStep_some, hn]; rfl)
    (fun x j hj => by rw [hit x hj]; exact Option.some_ne_none _)
    (fun x j hj => by
      rw [hit x hj]
      have := hspace x j hj
      have := hstate x j hj
      simp only [encSilentOption_some, List.length_cons, Option.getD_some]
      omega)
    (fun x j hj => by
      rw [hit x hj]
      have := hstate x j hj
      simp only [encSilentOption_some, List.length_cons]
      omega)
  refine ((budget_optionGetD default h).of_enc_eq (g := fun x => step^[n x] (init x))
    fun x => ?_).weaken ⟨2, fun x => ?_⟩
  · rw [hit x le_rfl]; rfl
  · dsimp only; omega

end Turing.MultiTapeTM.ComputableInSpaceWithOutput
