/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Round
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WhileCond
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SpaceBudget
import Mathlib.Tactic.Linarith

/-! # Output and confined work heads at each unclocked interpreter checkpoint -/

@[expose] public section

namespace Turing.MultiTapeTM.Universal.InputCursor

variable {K : ℕ} {S : Type}

/-- Read the continuing-state bit from the first cell of the flag word. -/
def continueTest (N : Fin K) (_ : Option Bool) (ws : Fin K → Option Bool) : Bool :=
  (ws N).getD false

/-- Coordinate of an actual simulated checkpoint as a head position on the finite physical input. -/
def checkpointPos (d : Desc) (x : List ℕ) (j : ℕ) : Fin ((eCursorInput (d, x)).length + 2) :=
  ⟨physicalInputPos d x (run d x j).inputPos, physicalInputPos_lt d x _⟩

private theorem output_succ (d : Desc) (x : List ℕ) (j : ℕ) :
    encList encUnary (simulate d x (j + 1)).1 = encList encUnary (simulate d x j).1 ++
      (step d x (run d x j)).2.elim [] (fun n => delimit (encUnary n)) := by
  simp only [simulate, stepOut_iterate_succ, encList_append]
  cases (step d x (run d x j)).2 <;> simp

/-- The loop check at prefix `j`, including the source machine's exact framed output. -/
def checkpoint (V N : Fin K) (d : Desc) (x : List ℕ) (j : ℕ) (q : Option S) :=
  wordsCfgAt (eCursorInput (d, x)) (checkpointPos d x j) q (checkpointWords V N d x j)
    (encList encUnary (simulate d x j).1)

/-- General confined loop for a verified native simulation round on any physical input `I`,
checkpoint head schedule `pos`, and cumulative output encoding `output` satisfying `output 0 = []`
and `output (n + 1) = output n ++ emit n`. -/
theorem confined_loop_of_round (V N : Fin K) (tm : MultiTapeTM K Bool S) (c : ℕ)
    (d : Desc) (x : List ℕ) (I : List Bool) (pos : ℕ → Fin (I.length + 2))
    (output emit : ℕ → List Bool) (hzero : output 0 = [])
    (hstep : ∀ n, output (n + 1) = output n ++ emit n) (j : ℕ)
    (hround : ∀ n < j, ∃ t, TransformsWordsAt tm I (pos n).val (pos (n + 1)).val
      (checkpointWords V N d x n) (checkpointWords V N d x (n + 1)) (emit n) t
      (c * spaceWeight d x (n + 1)))
    (live : ∀ i < j, (run d x i).state.isSome) :
    ∃ t ≥ j, ConfinedRun (whileCond (continueTest N) tm)
      (wordsCfgAt I (pos 0) (some (.inr ())) (checkpointWords V N d x 0) [])
      (wordsCfgAt I (pos j) (some (.inr ())) (checkpointWords V N d x j) (output j)) t
      (c * spaceWeight d x j) := by
  classical
  let words := checkpointWords V N d x
  let P (n : ℕ) (input : List Bool) (p : Fin (input.length + 2))
      (ws : Fin K → List Bool) (acc : List Bool) :=
    input = I ∧ p.val = (pos n).val ∧ ws = words n ∧ acc = output n
  choose t ht using hround
  have body (n : ℕ) (hn : n < j) (acc : List Bool) : TransformsTapesAt tm
      (fun input p ws => P n input p ws acc)
      (fun input _ _ p' ws' e => P (n + 1) input p' ws' (acc ++ e))
      (if h : n < j then t n h else 0) (c * spaceWeight d x j) := by
    simp only [hn, ↓reduceDIte]
    refine (ht n hn).imp (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) ?_ le_rfl ?_
    · rintro input p ws p' ws' e ⟨_, _, _, rfl⟩ ⟨hin, hp, hw, he⟩
      exact ⟨hin, hp, hw, he ▸ (hstep n).symm⟩
    · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (simSpace_mono d x hn) 1))
  have go (n : ℕ) (hn : n < j) (input : List Bool) (p : Fin (input.length + 2)) ws acc
      (h : P n input p ws acc) : condAt (continueTest N) input p ws := by
    rcases h with ⟨rfl, _, rfl, _⟩
    simpa [condAt, continueTest, words, checkpointWords, registers] using live n hn
  obtain ⟨t', hlow, _, pf, wf, acc, hc, ⟨_, hp, rfl, rfl⟩⟩ :=
    confinedRun_combine_test_prefix (tm := tm) (WhileCond.step_check (c := continueTest N))
      body go (pos 0) (words 0) []
      (show P 0 I (pos 0) (words 0) [] from ⟨rfl, rfl, rfl, hzero.symm⟩)
  obtain rfl : pf = pos j := Fin.ext hp
  exact ⟨t', hlow, by simpa only [List.nil_append, whileCond] using hc⟩

/-- A verified native round, repeated under the actual continuation bit, reaches every active
source prefix. Its confinement radius is the bound for that single prefix, for both finite and
infinite source runs. -/
theorem confined_loop (V N : Fin K) (tm : MultiTapeTM K Bool S) (c : ℕ)
    (hround : ∀ d x j, ∃ t, TransformsWordsAt tm (eCursorInput (d, x))
      (physicalInputPos d x (run d x j).inputPos) (physicalInputPos d x (run d x (j + 1)).inputPos)
      (checkpointWords V N d x j) (checkpointWords V N d x (j + 1))
      ((step d x (run d x j)).2.elim [] (fun n => delimit (encUnary n))) t
      (c * spaceWeight d x (j + 1)))
    (d : Desc) (x : List ℕ) (j : ℕ) (live : ∀ i < j, (run d x i).state.isSome) :
    ∃ t ≥ j, ConfinedRun (whileCond (continueTest N) tm)
      (checkpoint V N d x 0 (some (.inr ()))) (checkpoint V N d x j (some (.inr ()))) t
      (c * spaceWeight d x j) :=
  confined_loop_of_round V N tm c d x (eCursorInput (d, x)) (checkpointPos d x)
    (fun n => encList encUnary (simulate d x n).1)
    (fun n => (step d x (run d x n)).2.elim [] fun m => delimit (encUnary m))
    rfl (output_succ d x) j (fun n _ => hround d x n) live

/-- Composing a verified initializer `prep` with `whileCond (continueTest N) body` produces the
cumulative output, halt status, and `O(spaceWeight d x j)` visited work space at every live
prefix `j`. -/
theorem seq_confined_loop_of_round {SI SR : Type} (V N : Fin K)
    (prep : MultiTapeTM K Bool SI) (body : MultiTapeTM K Bool SR) (a b : ℕ)
    (d : Desc) (x : List ℕ) (I : List Bool) (pos : ℕ → Fin (I.length + 2))
    (output emit : ℕ → List Bool) (hzero : output 0 = [])
    (hstep : ∀ n, output (n + 1) = output n ++ emit n) (j tinit : ℕ)
    (hinit : TransformsWordsAt prep I 1 (pos 0).val (fun _ => [])
      (checkpointWords V N d x 0) [] tinit (a * (descLen d + 1)))
    (hround : ∀ n < j, ∃ t, TransformsWordsAt body I (pos n).val (pos (n + 1)).val
      (checkpointWords V N d x n) (checkpointWords V N d x (n + 1)) (emit n) t
      (b * spaceWeight d x (n + 1)))
    (live : ∀ n < j, (simulate d x n).2 = false) :
    let tm := prep.seq (whileCond (continueTest N) body)
    ∃ t ≥ j, let cfg := tm.runFrom (tm.initCfg I) t
      cfg.output = output j ∧ cfg.state.isNone = (simulate d x j).2 ∧
      (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg I) t).space ≤
        (a + 2 * K * b + 3 * K) * spaceWeight d x j := by
  let loop := whileCond (continueTest N) body
  let words (n : ℕ) := checkpointWords V N d x n
  let start := prep.initCfg I
  obtain ⟨pi, _, _, hrun, ⟨_, hp, rfl, rfl⟩, hspace⟩ :=
    hinit I (1 : Fin (I.length + 2)) (fun _ => []) [] ⟨rfl, rfl, rfl⟩
  obtain rfl : pi = pos 0 := Fin.ext hp
  have hstart : start = wordsCfgAt I 1 (some prep.q₀) (fun _ => []) [] :=
    prep.initCfg_eq_wordsCfg _
  obtain ⟨u, hu, hhalt⟩ := exists_haltsAt (tm := prep) (cfg := start)
    (show (prep.runFrom start tinit).Halted from (hstart ▸ hrun) ▸ rfl)
  have hentry : prep.runFrom start u = wordsCfgAt I (pos 0) none (words 0) [] :=
    (hhalt.runFrom_eq hu).symm.trans (hstart ▸ hrun)
  obtain ⟨v, hv, hc⟩ := confined_loop_of_round V N body b d x I pos output emit hzero hstep j
    hround fun n hn => by
      have hl : (run d x n).state.isNone = false := live n hn
      cases h : (run d x n).state <;> simp_all
  let entry : Cfg K Bool (SR ⊕ Unit) I := wordsCfgAt I (pos 0) (some (.inr ())) (words 0) []
  have hcheck : loop.runFrom entry (v + 1) = wordsCfgAt I (pos j)
      (if (run d x j).state.isSome then some (.inl body.q₀) else none) (words j) (output j) := by
    rw [runFrom_succ, hc.reaches]
    change (whileCond _ _).step (wordsCfgAt _ _ _ _ _) = _
    simp [WhileCond.step_check, condAt, continueTest, words, checkpointWords, registers]
  have hsLoop : (MultiTapeNTM.RunPath.ofDeterministic loop entry (v + 1)).space ≤
      2 * K * (b * spaceWeight d x j) + K + 2 * K :=
    (space_add_le _ _ _).trans (Nat.add_le_add (space_le_of_visited_subset_Icc _ _ hc.confined)
      ((MultiTapeNTM.RunPath.space_le_mul_time_add_one _).trans_eq (Nat.mul_comm K 2)))
  have hfinal := hhalt.runFrom_seq (tm₁ := loop) (v + 1)
  rw [hentry] at hfinal
  change (prep.seq loop).runFrom ((prep.seq loop).initCfg I) (u + (v + 1)) =
    (loop.runFrom entry (v + 1)).mapState _ at hfinal
  rw [hcheck] at hfinal
  refine ⟨u + (v + 1), by omega, by rw [hfinal]; rfl, ?_, ?_⟩
  · rw [hfinal]
    change (Option.map Sum.inr _).isNone = (run d x j).state.isNone
    cases (run d x j).state <;> simp
  · have hs := hhalt.space_seq_prefix_le loop (v + 1)
    rw [hentry] at hs
    refine hs.trans ((Nat.add_le_add ((space_mono prep _ hu).trans (hstart ▸ hspace)) hsLoop).trans
      ?_)
    have hB : 1 ≤ spaceWeight d x j := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hD : descLen d + 1 ≤ spaceWeight d x j := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    change _ ≤ (a + 2 * K * b + 3 * K) * spaceWeight d x j
    nlinarith [Nat.mul_le_mul_left a hD, Nat.le_mul_of_pos_right K hB]

end Turing.MultiTapeTM.Universal.InputCursor
