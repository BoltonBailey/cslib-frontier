/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Correct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.WordSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-!
# Initializing the physical-input interpreter

Only the initial description frame is decoded. The input head then backs up to the separator
representing simulated position one. Frozen native word computations initialize the cache and
its continuation flag while preserving that position and the empty output.

## Main results

* `exists_init_registers`: initializes the cache and continuation flag in registers `V` and `N`
  from `eDesc d` stored in register `V`, preserving any physical input and head position.
* `exists_initialize`: a native initializer with a description-dependent step bound
  and linear visited work space in the description length, uniformly over input suffixes.
-/

public section

namespace Turing.MultiTapeTM.Universal.InputCursor

private def backOne (K : ℕ) : MultiTapeTM K Bool Unit :=
  ofTr () fun _ _ _ => ⟨-1, fun _ => (none, 0), none, none⟩

private theorem backOne_words {K : ℕ} (x : List Bool) (q : ℕ) (ws : Fin K → List Bool) :
    TransformsWordsAt (backOne K) x (q + 1) q ws ws [] 1 K := by
  rintro input p words out ⟨hx, hp, hw⟩
  subst input words
  let c := wordsCfgAt x p (some (backOne K).q₀) ws out
  have hstep : (backOne K).step c = wordsCfgAt x (moveInputPos p (-1)) none ws out := by
    rw [step_of_state rfl]
    tm_step [backOne, c, wordsCfgAt]
  refine ⟨moveInputPos p (-1), ws, [], ?_, ⟨rfl, ?_, rfl, rfl⟩, ?_⟩
  · simpa only [runFrom_one, List.append_nil] using hstep
  · simp [val_moveInputPos_neg, hp]
  · apply space_le_of_workTapePos_const
    intro j hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rfl
    · change ((backOne K).runFrom c 1).workTapePos = _
      rw [runFrom_one, hstep]
      rfl

private theorem physical_one_eq (d : Desc) (x : List ℕ) :
    physicalInputPos d x 1 = (delimit (eDesc d)).length := by
  change 2 * descLen d + (encList encUnary [0]).length = _
  rw [length_delimit]
  rfl

private theorem read_description {K : ℕ} (V : Fin K) (d : Desc) (x : List ℕ) :
    TransformsWordsAt ((appendRead frameValueReader V).seq (backOne K)) (eCursorInput (d, x))
      1 (physicalInputPos d x 1) (fun _ => []) (Function.update (fun _ => []) V (eDesc d))
      [] (3 * descLen d + 6) ((eDesc d).length + 2 + (K - 1) + K) := by
  let u := eDesc d
  let rest := encList encUnary x
  let xs := delimit u ++ rest
  have hr : frameValueReader.read frameValueReader.q₀ xs = (u, (delimit u).length) :=
    read_frameValueReader _ _
  have h := (transformsTapesAt_appendRead frameValueReader V xs ⟨1, by simp⟩ (by simp) []).wordsAt
    (p := 1) (p' := (delimit u).length + 1) (ws := fun _ => [])
    (ws' := Function.update (fun _ => []) V u) (e := [])
    (fun _ hq => ⟨rfl, hq, rfl⟩) (by
      intro p p' ws e _ hq
      simpa only [Nat.sub_self, List.drop_zero, hr, List.nil_append, Nat.add_comm 1] using hq)
  simp only [Nat.sub_self, List.drop_zero, hr, List.nil_append] at h
  have htime : 0 + 1 + (((delimit u).length + 1) + (u.length + 2)) + 1 =
      3 * descLen d + 6 := by
    rw [length_delimit]
    change _ = 3 * u.length + 6
    omega
  rw [← htime]
  exact (h.seq (backOne_words xs (delimit u).length _)).congr rfl
    (physical_one_eq d x).symm rfl rfl rfl

/-- Initialize the cache and continuation flag in registers `V` and `N` from `eDesc d` stored
in register `V`, preserving any physical input and head position `p`. -/
theorem exists_init_registers :
    ∃ k, ∀ K ≥ k, ∀ V N F : Fin K, V ≠ N → V ≠ F → N ≠ F →
      ∃ (S : Type) (_ : Finite S) (tm : MultiTapeTM K Bool S) (time : Desc → ℕ) (c : ℕ),
        ∀ d x input p, TransformsWordsAt tm input p p
          (Function.update (fun _ => []) V (eDesc d))
          (Function.update (Function.update (fun _ => []) V (eStored (snapshot d x 0)))
            N (encBool (run d x 0).state.isSome)) [] (time d) (c * (descLen d + 1)) := by
  obtain ⟨kU, hU⟩ := ComputableInSpaceWithOutput.exists_replaceWork initCache_space
    (ComputableInSpaceWithOutput.budget_const ([] : List Bool))
  obtain ⟨kF, hF⟩ := continue_space.exists_writeWork
  obtain ⟨b, hb⟩ := initCache_space.length_le
  refine ⟨max kU kF, fun K hK V N F hVN hVF hNF => ?_⟩
  obtain ⟨SU, _, upd, tU, u, hu⟩ := hU K (by omega) V N F hVN hVF hNF
  obtain ⟨SF, _, flag, tF, f, hf⟩ := hF K (by omega) V N hVN
  refine ⟨_, inferInstance, upd.freezeInput.seq flag.freezeInput, fun d => tU d + tF (initCache d),
    u + f * (b + 1), fun d x input p => ?_⟩
  have hi := (hu d).freezeInput input p
  have hflag := ((hf (initCache d)).words (fun _ => rfl) (fun _ _ _ h => h)).freezeInput input p
  refine ((hi.seq hflag).congr rfl rfl rfl rfl (by simp)).mono le_rfl ?_
  have hmul := Nat.mul_le_mul_left f (Nat.add_le_add_right (hb d) 1)
  nlinarith only [hmul, Nat.zero_le (f * descLen d)]

/-- One finite native initializer reaches the initial cache and flag with the input head at
simulated position one. The same step bound `time d` works for every input suffix of `d`, with
visited work space bounded at that observation by a constant times `descLen d + 1`. Reading the
description and positioning the head takes at most `3 * descLen d + 6` steps. The remaining
steps execute the cache and flag computations with the input head frozen. -/
theorem exists_initialize :
    ∃ k, ∀ K ≥ k, ∀ V N F : Fin K, V ≠ N → V ≠ F → N ≠ F →
      ∃ (S : Type) (_ : Finite S) (tm : MultiTapeTM K Bool S) (time : Desc → ℕ) (c : ℕ),
        ∀ d x, TransformsWordsAt tm (eCursorInput (d, x)) 1 (physicalInputPos d x 1)
          (fun _ => []) (Function.update
            (Function.update (fun _ => []) V (eStored (snapshot d x 0)))
            N (encBool (run d x 0).state.isSome)) [] (time d) (c * (descLen d + 1)) := by
  obtain ⟨k, hk⟩ := exists_init_registers
  refine ⟨k, fun K hK V N F hVN hVF hNF => ?_⟩
  obtain ⟨S, _, initRegs, tR, r, hr⟩ := hk K hK V N F hVN hVF hNF
  let read := (appendRead frameValueReader V).seq (backOne K)
  refine ⟨_, inferInstance, read.seq initRegs, fun d => 3 * descLen d + 6 + tR d,
    r + 2 * K + 3, fun d x => ?_⟩
  refine (((read_description V d x).seq (hr d x (eCursorInput (d, x))
    (physicalInputPos d x 1))).congr rfl rfl rfl rfl (by simp)).mono le_rfl ?_
  change descLen d + 2 + (K - 1) + K + r * (descLen d + 1) ≤ _
  nlinarith only [Nat.sub_le K 1, Nat.zero_le (K * descLen d)]

end Turing.MultiTapeTM.Universal.InputCursor
