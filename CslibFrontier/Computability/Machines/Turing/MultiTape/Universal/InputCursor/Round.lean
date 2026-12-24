/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Correct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Move
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Read
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.WordSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # A universal transition on work words and the physical input cursor -/

@[expose] public section

namespace Turing.MultiTapeTM.Universal.InputCursor

variable {K : ℕ}

/-- Work words between transitions. One tape holds the delimited cache, another a flag,
a unary capacity, or an encoded direction as the transition progresses. -/
def registers (V N : Fin K) (v n : List Bool) : Fin K → List Bool :=
  Function.update (Function.update (fun _ => []) V v) N n

/-- Clear scratch register `N` while preserving register `V` and the physical input head. -/
theorem clear_register (V N : Fin K) (hVN : V ≠ N) (v n x : List Bool) (p : ℕ) :
    TransformsWordsAt ((clearWork Bool).extendTapes (tapeEmb N)).freezeInput x p p
      (registers V N v n) (Function.update (fun _ => []) V v) []
      (3 * (n.length + 1)) (n.length + 1 + K) := by
  apply TransformsWords.freezeInput
  apply (transformsTapes_clearWork_tapeEmb N n).words (fun _ => by simp [registers])
  rintro _ _ _ ⟨rfl, rfl⟩
  refine ⟨?_, rfl⟩
  funext i
  by_cases hi : i = N <;> simp [registers, Function.update_apply, hi, hVN.symm]

/-- Write `encB (f a)` into scratch register `N` from `encA a` in register `V`, preserving
register `V` and the physical input head. -/
theorem write_register {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInSpaceWithOutput f encA encB fun a => (encA a).length) :
    ∃ k, ∀ K ≥ k, ∀ V N : Fin K, V ≠ N →
      ∃ (S : Type) (_ : Finite S) (tm : MultiTapeTM K Bool S) (c : ℕ),
        ∀ a x p, ∃ t, TransformsWordsAt tm x p p (Function.update (fun _ => []) V (encA a))
          (registers V N (encA a) (encB (f a))) [] t (c * ((encA a).length + 1)) := by
  obtain ⟨k, hk⟩ := hf.exists_writeWork
  refine ⟨k, fun K hK V N hVN => ?_⟩
  obtain ⟨S, hS, tm, time, c, ht⟩ := hk K hK V N hVN
  refine ⟨S, hS, tm.freezeInput, c, fun a x p => ⟨time a, ?_⟩⟩
  exact ((ht a).words (fun _ => rfl) (fun _ _ _ h => h)).freezeInput x p

private theorem sample_register (V N : Fin K) (hVN : V ≠ N) (e : Fin 2 ↪ Fin K)
    (e₀ : e 0 = N) (e₁ : e 1 = V) (d : Desc) (x : List ℕ) (j : ℕ) :
    let p := (run d x j).inputPos
    let cap := descLen d + 1
    let v := eStored (snapshot d x j)
    let budget := encUnary cap
    TransformsWordsAt (sampleInput.extendTapes e) (eCursorInput (d, x))
      (physicalInputPos d x p) (physicalInputPos d x p)
      (registers V N v budget) (registers V N (eRequest (request d x j)) budget) []
      (4 * descLen d + 4 * v.length + 5 * cap + 17)
      (10 * (v.length + cap + 4) + (K - 2)) := by
  dsimp only
  have ht := transformsWordsAt_sampleInput_run d x j (descLen d + 1) (eStored (snapshot d x j))
  have reg (v n : List Bool) (i : Fin 2) :
      registers V N v n (e i) = Fin.snoc (α := fun _ => List Bool) (fun _ : Fin 1 => n) v i := by
    fin_cases i
    · change registers V N v n (e 0) = n
      simp [e₀, registers]
    · change registers V N v n (e 1) = v
      simp [e₁, registers, hVN]
  apply ht.extendTapes e (reg _ _)
  · rw [encode_request]
    exact reg _ _
  · intro i hi
    have h : i ≠ V := fun he => hi ⟨1, e₁.trans he.symm⟩
    simp [registers, Function.update_apply, h]

private theorem move_register (V N : Fin K) (v : List Bool) (d : Desc) (x : List ℕ) (j : ℕ) :
    let m := (snapshot d x (j + 1)).move
    let ws := registers V N v (encSign m)
    TransformsWordsAt (MultiTapeMachine.directedUnaryCursor.toTM.extendTapes (tapeEmb N))
      (eCursorInput (d, x)) (physicalInputPos d x (run d x j).inputPos)
      (physicalInputPos d x (run d x (j + 1)).inputPos) ws ws []
      (4 * (descLen d + 1)) (1 + (K - 1)) := by
  dsimp only
  have ht := transformsWordsAt_directedUnaryCursor_run d x j
  apply ht.extendTapes (tapeEmb N) _ _ (fun _ _ => rfl) <;>
    intro i <;> exact Function.update_self _ _ _

/-- The workspace of a live simulation prefix, before the interpreter's fixed constant. -/
def spaceWeight (d : Desc) (x : List ℕ) (j : ℕ) :=
  (descLen d + 1) * (simSpace d x j + 1)

/-- Persistent work words at a source checkpoint. -/
def checkpointWords (V N : Fin K) (d : Desc) (x : List ℕ) (j : ℕ) :=
  registers V N (eStored (snapshot d x j)) (encBool (run d x j).state.isSome)

/-- Space arithmetic shared by 9-step register rounds: if the scratch budget has length
`bLen ≤ a * B` and the probe step uses space `probeSpace ≤ p * B + (K - 2)` for
`B = spaceWeight d x (j + 1)`, then the combined 9-step workspace is at most
`300 * (C + U + M + G + a + p + K + 1) * B`. -/
theorem round_space_le {K C U M G a p bLen probeSpace : ℕ} (d : Desc) (x : List ℕ) (j : ℕ)
    (hb : bLen ≤ a * spaceWeight d x (j + 1))
    (hp : 1 ≤ spaceWeight d x (j + 1) →
      (eStored (snapshot d x j)).length ≤ 256 * spaceWeight d x (j + 1) →
      (eRequest (request d x j)).length ≤ 256 * spaceWeight d x (j + 1) →
      probeSpace ≤ p * spaceWeight d x (j + 1) + (K - 2)) :
    (encBool (run d x j).state.isSome).length + 1 + K +
      (C * ((eStored (snapshot d x j)).length + 1) +
      (probeSpace +
      (bLen + 1 + K +
      (U * ((eRequest (request d x j)).length + 1) +
      (M * ((eStored (snapshot d x (j + 1))).length + 1) +
      (1 + (K - 1) +
      ((encSign (snapshot d x (j + 1)).move).length + 1 + K +
      G * ((eStored (snapshot d x (j + 1))).length + 1)))))))) ≤
      300 * (C + U + M + G + a + p + K + 1) * spaceWeight d x (j + 1) := by
  let B := spaceWeight d x (j + 1)
  have hB : 1 ≤ B := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hq : (eRequest (request d x j)).length ≤ 256 * B :=
    (length_request_le d x j).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (simSpace_mono d x (Nat.le_succ j)) 1)))
  have hw : (eStored (snapshot d x j)).length ≤ 256 * B :=
    (length_stored_le_request d x j).trans hq
  have hn : (eStored (snapshot d x (j + 1))).length ≤ 256 * B :=
    (length_stored_le_request d x _).trans (length_request_le d x _)
  have hd : (encSign (snapshot d x (j + 1)).move).length ≤ 1 := by
    cases (snapshot d x (j + 1)).move <;> decide
  have hprobe := hp hB hw hq
  have hmark : (encBool (run d x j).state.isSome).length = 1 := rfl
  rw [hmark]
  nlinarith [Nat.mul_le_mul_left C (show (eStored (snapshot d x j)).length + 1 ≤ 257 * B by omega),
    Nat.mul_le_mul_left U (show (eRequest (request d x j)).length + 1 ≤ 257 * B by omega),
    Nat.mul_le_mul_left M (show (eStored (snapshot d x (j + 1))).length + 1 ≤ 257 * B by omega),
    Nat.mul_le_mul_left G (show (eStored (snapshot d x (j + 1))).length + 1 ≤ 257 * B by omega),
    Nat.le_mul_of_pos_right K hB, Nat.sub_le K 1, Nat.sub_le K 2]

/-- One fixed finite-control native round reproduces the source on every input and prefix.
The cached configuration, symbol, flag and direction are exchanged through actual work tapes.
The physical input head starts and ends at the two corresponding separators. -/
theorem exists_round :
    ∃ k, ∀ K ≥ k, ∀ V N F : Fin K, V ≠ N → V ≠ F → N ≠ F →
      ∃ (S : Type) (_ : Finite S) (tm : MultiTapeTM K Bool S) (c : ℕ),
        ∀ d x j, ∃ t, TransformsWordsAt tm (eCursorInput (d, x))
          (physicalInputPos d x (run d x j).inputPos)
          (physicalInputPos d x (run d x (j + 1)).inputPos)
          (checkpointWords V N d x j) (checkpointWords V N d x (j + 1))
          ((step d x (run d x j)).2.elim [] (fun n => delimit (encUnary n)))
          t (c * spaceWeight d x (j + 1)) := by
  obtain ⟨kc, hcap⟩ := write_register capacity_space
  obtain ⟨ku, hup⟩ := ComputableInSpaceWithOutput.exists_replaceWork update_space emit_space
  obtain ⟨km, hmove⟩ := write_register move_space
  obtain ⟨kf, hflag⟩ := write_register continue_space
  refine ⟨kc + ku + km + kf + 2, fun K hK V N F hVN hVF hNF => ?_⟩
  obtain ⟨SC, _, cap, C, hc⟩ := hcap K (by omega) V N hVN
  obtain ⟨SU, _, upd, time, U, hu⟩ := hup K (by omega) V N F hVN hVF hNF
  obtain ⟨SM, _, mov, M, hm⟩ := hmove K (by omega) V N hVN
  obtain ⟨SF, _, flag, G, hg⟩ := hflag K (by omega) V N hVN
  obtain ⟨e, e₀, e₁⟩ := Fin.exists_embedding_eq₂ (show 2 ≤ K by omega)
    (show (0 : Fin 2) ≠ 1 by decide) hVN.symm
  let clear := ((clearWork Bool).extendTapes (tapeEmb N)).freezeInput
  let moveHead := MultiTapeMachine.directedUnaryCursor.toTM.extendTapes (tapeEmb N)
  let tm := clear.seq (cap.seq ((sampleInput.extendTapes e).seq (clear.seq
    (upd.freezeInput.seq (mov.seq (moveHead.seq (clear.seq flag)))))))
  refine ⟨_, inferInstance, tm, 300 * (C + U + M + G + 1 + 2610 + K + 1), fun d x j => ?_⟩
  let i := eCursorInput (d, x)
  let p (n : ℕ) := physicalInputPos d x (run d x n).inputPos
  let w (n : ℕ) := eStored (snapshot d x n)
  let q := eRequest (request d x j)
  let budget := encUnary (descLen d + 1)
  let mark (n : ℕ) := encBool (run d x n).state.isSome
  let direction := encSign (snapshot d x (j+1)).move
  have h₁ := clear_register V N hVN (w j) (mark j) i (p j)
  obtain ⟨_, h₂⟩ := hc (snapshot d x j) i (p j)
  have h₃ := sample_register V N hVN e e₀ e₁ d x j
  have h₄ := clear_register V N hVN q budget i (p j)
  have h₅ := (hu (request d x j)).freezeInput i (p j)
  rw [update_request, emit_request] at h₅
  obtain ⟨_, h₆⟩ := hm (snapshot d x (j+1)) i (p j)
  have h₇ := move_register V N (w (j+1)) d x j
  have h₈ := clear_register V N hVN (w (j+1)) direction i (p (j+1))
  obtain ⟨_, h₉⟩ := hg (snapshot d x (j+1)) i (p (j+1))
  have h := h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq (h₆.seq (h₇.seq (h₈.seq h₉)))))))
  refine ⟨_, (h.congr rfl rfl rfl rfl (by simp)).mono le_rfl ?_⟩
  have hD : descLen d + 1 ≤ spaceWeight d x (j + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine round_space_le d x j (by simpa [budget] using hD) (fun hB hw _ => by omega)

end Turing.MultiTapeTM.Universal.InputCursor
