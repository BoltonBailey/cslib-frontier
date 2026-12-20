/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonEncodedStep
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Iteration.Add
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Encoded additive Reed–Solomon path sampling

Iterate the encoded branch sampler down to at most six basis words, recording the frames in
root-to-leaf order for query routing. The iteration ceiling is the same shifted ceiling
logarithm used for the typed path, and iterations after reaching the leaf draw no bits.
The traversal is strict PPT on arbitrary input words and spends at most
`k + 4 * Nat.clog 2 (k - 5)` fair bits for `k` root basis words.

A fixed tape can drive the same traversal in deterministic polynomial time while retaining
its unused suffix.
Averaging replay over a uniform tape of the coin budget recovers the sampler's law.
-/

public section

namespace Cslib.PCP

open Probability Turing.MultiTapeTM

/-- A traversal's frames in root-to-current order and the ordered basis at its current node. -/
structure ReedSolomonEncodedPath where
  /-- Frames of the traversed branches. -/
  frames : List ReedSolomonPathFrame
  /-- Ambient coordinate words of the current basis. -/
  basis : List (List Bool)

namespace ReedSolomonEncodedPath

/-- The framed list of path frames followed by the framed list of current basis words. -/
enc_structure enc : ReedSolomonEncodedPath where
  frames : (encList ReedSolomonPathFrame.enc), basis : (encList encBits)

private def extend (path : ReedSolomonEncodedPath) (step : ReedSolomonPathStep) :
    ReedSolomonEncodedPath :=
  ⟨path.frames ++ [step.frame], step.child⟩

private noncomputable def advance (width : ℕ) (table : List (List (List Bool)))
    (path : ReedSolomonEncodedPath) : ProbComp ReedSolomonEncodedPath :=
  if 6 < path.basis.length then
    path.extend <$> sampleReedSolomonPathStep width table path.basis
  else pure path

end ReedSolomonEncodedPath

/-- Compute the encoded verifier's tape width from the unary root rank. -/
@[fun_prop]
theorem computableInPolyTime_reedSolomonTapeBudget :
    ComputableInPolyTime reedSolomonTapeBudget encUnary encUnary := by
  have _ := ComputableInPolyTime.unary_clog_const 2
  realize_ppt [reedSolomonTapeBudget]

/-- Sample encoded path frames and a terminal basis using a logarithmic number of rounds.
An input basis with at most six words is returned unchanged with no frames or draws. -/
noncomputable def sampleReedSolomonEncodedPath (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) : ProbComp ReedSolomonEncodedPath :=
  OracleComp.iterate (Nat.clog 2 (parent.length - 5))
    (ReedSolomonEncodedPath.advance width table) ⟨[], parent⟩

/-- An already terminal basis is returned with no frames or random draws. -/
theorem sampleReedSolomonEncodedPath_of_small (width : ℕ) (table : List (List (List Bool)))
    {parent : List (List Bool)} (hsmall : parent.length ≤ 6) :
    sampleReedSolomonEncodedPath width table parent = pure ⟨[], parent⟩ := by
  rw [sampleReedSolomonEncodedPath,
    Nat.clog_of_right_le_one (b := 2) (by omega : parent.length - 5 ≤ 1),
    OracleComp.iterate_zero]

private theorem encodedBranch_budget_le (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (row : Bool) (mask : List Bool) (h : 6 < parent.length) :
    reedSolomonMaskLength parent.length row +
      reedSolomonTapeBudget (reedSolomonPathStep width table parent row mask).child.length ≤
        reedSolomonTapeBudget parent.length - 1 := by
  apply AdditiveReedSolomonPath.label_add_child_budget_le h
  · rw [length_reedSolomonPathStep_child]
    split <;> omega
  · rw [length_reedSolomonPathStep_child, reedSolomonMaskLength]
    split <;> omega

/-- The encoded traversal spends at most `k + 4 * Nat.clog 2 (k - 5)` binary requests
on any sequence of replies, where `k` is the number of root basis words. The cost
of each request is `cost 1`. No validity assumption on the encoding is needed. -/
theorem isCostBounded_sampleReedSolomonEncodedPath (cost : ℕ → ℕ) (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) :
    OracleComp.IsCostBounded cost (sampleReedSolomonEncodedPath width table parent)
      (reedSolomonTapeBudget parent.length * cost 1) := by
  have loop (rounds : ℕ) (path : ReedSolomonEncodedPath) :
      OracleComp.IsCostBounded cost
        (OracleComp.iterate rounds (ReedSolomonEncodedPath.advance width table) path)
        (reedSolomonTapeBudget path.basis.length * cost 1) := by
    induction rounds generalizing path with
    | zero => exact .pure _ _
    | succ rounds ih =>
      rw [OracleComp.iterate_succ_bind, ReedSolomonEncodedPath.advance]
      split_ifs with hactive
      · rw [bind_map_left]
        refine (isCostBounded_bind_sampleReedSolomonPathStep cost width table path.basis
          (budget := (reedSolomonTapeBudget path.basis.length - 1) * cost 1)
          (tailCost := fun row => reedSolomonTapeBudget
            (reedSolomonPathStep width table path.basis row []).child.length * cost 1)
          (fun row => by
            rw [← Nat.add_mul]
            exact Nat.mul_le_mul_right _
              (encodedBranch_budget_le width table path.basis row [] hactive))
          (fun row mask => by
            simpa only [ReedSolomonEncodedPath.extend, length_reedSolomonPathStep_child]
              using ih (path.extend (reedSolomonPathStep width table path.basis row mask)))).mono ?_
        have h1 : 1 ≤ reedSolomonTapeBudget path.basis.length :=
          (show 1 ≤ path.basis.length by omega).trans (Nat.le_add_right _ _)
        rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      · rw [pure_bind, OracleComp.iterate_eq_pure rounds _ path
          (by simp only [ReedSolomonEncodedPath.advance, ite_eq_right hactive])]
        exact .pure _ _
  exact loop _ ⟨[], parent⟩

private def replayAdvance (width : ℕ) (table : List (List (List Bool)))
    (state : ReedSolomonEncodedPath × List Bool) : ReedSolomonEncodedPath × List Bool :=
  let (path, tape) := state
  if 6 < path.basis.length then
    let row := tape.headD false
    let maskLength := reedSolomonMaskLength path.basis.length row
    let step := reedSolomonPathStep width table path.basis row (tape.tail.take maskLength)
    (path.extend step, tape.tail.drop maskLength)
  else
    state

attribute [local fun_prop]
  ReedSolomonPathStep.enc_frame_polyTime
  ReedSolomonPathStep.enc_child_polyTime
  ReedSolomonEncodedPath.enc_frames_polyTime
  ReedSolomonEncodedPath.enc_basis_polyTime
  ReedSolomonEncodedPath.enc_mk_polyTime
  computableInPolyTime_reedSolomonMaskLength
  computableInPolyTime_reedSolomonPathStep

private theorem computableInPolyTime_replayAdvance :
    ComputableInPolyTime (fun p : (ℕ × List (List (List Bool))) ×
        (ReedSolomonEncodedPath × List Bool) => replayAdvance p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary BinaryField.encTable)
        (encProd ReedSolomonEncodedPath.enc encBits))
      (encProd ReedSolomonEncodedPath.enc encBits) := by
  realize_ppt [replayAdvance, ReedSolomonEncodedPath.extend]

/-- Use a saved tape to choose branches and masks, keeping the unused suffix. A terminal
path leaves the tape untouched. At each nonterminal node the first available bit selects
the branch. A missing branch bit defaults to false, and missing mask coefficients are zero. -/
def replayReedSolomonEncodedPath (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) : StateM (List Bool) ReedSolomonEncodedPath :=
  fun tape =>
    (replayAdvance width table)^[Nat.clog 2 (parent.length - 5)] (⟨[], parent⟩, tape)

private theorem eval_iterate_advance_eq_replay (width : ℕ) (table : List (List (List Bool)))
    (rounds : ℕ) (path : ReedSolomonEncodedPath) {tapeLength : ℕ}
    (hbudget : reedSolomonTapeBudget path.basis.length ≤ tapeLength) :
    ProbComp.eval (OracleComp.iterate rounds (ReedSolomonEncodedPath.advance width table) path) =
      (BitString.uniformList tapeLength).map (fun tape =>
        ((replayAdvance width table)^[rounds] (path, tape)).1) := by
  induction rounds generalizing path tapeLength with
  | zero =>
    rw [OracleComp.iterate_zero, ProbComp.eval_pure]
    exact (PMF.map_const _ _).symm
  | succ rounds ih =>
    by_cases hactive : 6 < path.basis.length
    · have hrank : path.basis.length ≤ tapeLength := (Nat.le_add_right _ _).trans hbudget
      obtain ⟨rest, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : tapeLength ≠ 0)
      rw [OracleComp.iterate_succ_bind, ReedSolomonEncodedPath.advance, ite_eq_left hactive,
        bind_map_left, BitString.uniformList_succ]
      simp only [eval_sampleReedSolomonPathStep, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun row => ?_)
      let maskLength := reedSolomonMaskLength path.basis.length row
      have hbr (mask) := encodedBranch_budget_le width table path.basis row mask hactive
      let next (mask tail : List Bool) :=
        ((replayAdvance width table)^[rounds]
          (path.extend (reedSolomonPathStep width table path.basis row mask), tail)).1
      have hreplay :
          (fun tape => ((replayAdvance width table)^[rounds + 1] (path, row :: tape)).1) =
          fun tape => next (tape.take maskLength) (tape.drop maskLength) := funext fun tape => by
        simp only [Function.iterate_succ_apply, replayAdvance, ite_eq_left hactive,
          List.headD_cons, List.tail_cons, maskLength, next]
      rw [hreplay,
        (Nat.add_sub_of_le ((Nat.le_add_right _ _).trans
          ((hbr []).trans (Nat.sub_le_of_le_add hbudget)))).symm,
        BitString.uniformList_map_split]
      exact congrArg (PMF.bind _) (funext fun mask =>
        ih _ (Nat.le_sub_of_add_le' ((hbr mask).trans (Nat.sub_le_of_le_add hbudget))))
    · rw [OracleComp.iterate_eq_pure _ _ _
          (by simp only [ReedSolomonEncodedPath.advance, ite_eq_right hactive]), ProbComp.eval_pure,
        show (fun tape => ((replayAdvance width table)^[rounds + 1] (path, tape)).1) =
          Function.const _ path from funext fun tape => congrArg Prod.fst <|
            Function.iterate_fixed (by simp only [replayAdvance, ite_eq_right hactive]) _,
        PMF.map_const]

/-- Averaging the fixed-tape traversal recovers the sampler with the same coin budget.
Only the path is returned by the sampler, so the law discards the unused suffix. -/
theorem eval_sampleReedSolomonEncodedPath_eq_replay (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) :
    ProbComp.eval (sampleReedSolomonEncodedPath width table parent) =
      (BitString.uniformList (reedSolomonTapeBudget parent.length)).map
        (fun tape => ((replayReedSolomonEncodedPath width table parent).run tape).1) :=
  eval_iterate_advance_eq_replay width table _ ⟨[], parent⟩ le_rfl

private abbrev pathRounds (rank : ℕ) : ℕ := Nat.clog 2 (rank - 5)

private def pathWordBound (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) : ℕ := (encList encBits parent).length + width + table.length

private def basisEncodingBound (rank wordBound : ℕ) : ℕ := rank * (2 * wordBound + 1)

private def frameEncodingBound (rank wordBound : ℕ) : ℕ :=
  2 * basisEncodingBound rank wordBound + 4 + wordBound

private def pathEncodingBound (rank wordBound : ℕ) : ℕ :=
  2 * (pathRounds rank * (2 * frameEncodingBound rank wordBound + 1)) + 1 +
    basisEncodingBound rank wordBound

private def pathInvariant (rank wordBound i : ℕ) (path : ReedSolomonEncodedPath) : Prop :=
  path.basis.length ≤ rank ∧
  (∀ word ∈ path.basis, word.length ≤ wordBound) ∧
  path.frames.length ≤ i ∧
  (∀ frame ∈ path.frames, (ReedSolomonPathFrame.enc frame).length ≤
    frameEncodingBound rank wordBound) ∧
  pathRounds path.basis.length ≤ pathRounds rank - i

private theorem pathInvariant_extend {rank wordBound i : ℕ} {path : ReedSolomonEncodedPath}
    (hpath : pathInvariant rank wordBound i path) (hactive : 6 < path.basis.length)
    {width : ℕ} {table : List (List (List Bool))} (hwidth : width ≤ wordBound)
    (htable : table.length ≤ wordBound) (row : Bool) (mask : List Bool) :
    pathInvariant rank wordBound (i + 1)
      (path.extend (reedSolomonPathStep width table path.basis row mask)) := by
  rcases hpath with ⟨hr, hw, hlen, hframes, hbudget⟩
  let step := reedSolomonPathStep width table path.basis row mask
  obtain ⟨hparent, hchoice, hchild, hwords⟩ :=
    reedSolomonPathStep_bounds width table path.basis row mask hw hwidth htable
  have hdecrease := AdditiveReedSolomonPath.child_clog_lt hactive hchild
  refine ⟨hchild.trans (by omega), hwords,
    by simpa only [ReedSolomonEncodedPath.extend, List.length_append, List.length_singleton] using
      Nat.add_le_add_right hlen 1,
    fun frame hframe => ?_, ?_⟩
  · rcases List.mem_append.mp hframe with hframe | hframe
    · exact hframes frame hframe
    · have henc := hparent ▸ length_encList_le_mul encBits hr hw
      rw [List.mem_singleton.mp hframe, ReedSolomonPathFrame.enc_apply, length_encProd,
        length_encProd]
      change 2 * (encList encBits step.frame.parent).length + 1 +
        (2 * 1 + 1 + step.frame.choice.length) ≤
        2 * basisEncodingBound rank wordBound + 4 + wordBound
      dsimp only [step, basisEncodingBound]
      omega
  · dsimp only [ReedSolomonEncodedPath.extend, pathRounds] at hbudget ⊢
    omega

private theorem replayReedSolomonEncodedPath_spec {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    {tape : γ → List Bool}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits))
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun x => (replayReedSolomonEncodedPath (width x) (table x)
      (parent x)).run (tape x)) input (encProd ReedSolomonEncodedPath.enc encBits) ∧
    ∀ x,
      ((replayReedSolomonEncodedPath (width x) (table x) (parent x)).run (tape x)).1.basis.length ≤
        6 := by
  have _ := ComputableInPolyTime.unary_clog_const 2
  have hloop := ComputableInPolyTime.iterateWith_spec (step := fun p => replayAdvance p.1 p.2)
    (hwidth.prod htable)
    (by realize_ppt : ComputableInPolyTime (fun x => pathRounds (parent x).length) input encUnary)
    (by realize_ppt : ComputableInPolyTime (fun x => (⟨[], parent x⟩, tape x)) input
      (encProd ReedSolomonEncodedPath.enc encBits))
    computableInPolyTime_replayAdvance
    (fun x i state =>
      pathInvariant (parent x).length (pathWordBound (width x) (table x) (parent x)) i state.1 ∧
        state.2.length ≤ (tape x).length)
    (fun x => ⟨⟨le_rfl, fun _ hw => (length_le_encList_of_mem encBits hw).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)), Nat.zero_le _, by simp, by simp⟩,
      le_rfl⟩)
    (fun x i ⟨path, remaining⟩ _ ⟨hpath, hrem⟩ => by
      dsimp only at hpath hrem
      simp only [replayAdvance]
      split_ifs with hactive
      · refine ⟨pathInvariant_extend hpath hactive
          ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _) _ _, ?_⟩
        simp only [List.length_drop, List.length_tail]
        omega
      · obtain ⟨hr, hw, hlen, hframes, _⟩ := hpath
        dsimp only
        exact ⟨⟨hr, hw, hlen.trans (Nat.le_succ _), hframes,
          (Nat.clog_of_right_le_one (b := 2) (by omega)).le.trans (Nat.zero_le _)⟩, hrem⟩)
    (size := fun x => 2 * pathEncodingBound (parent x).length
      (pathWordBound (width x) (table x) (parent x)) + 1 + (tape x).length)
    (by growth_poly)
    fun _ _ ⟨path, rem⟩ hi ⟨⟨hr, hw, hlen, hframes, _⟩, hrem⟩ => by
      dsimp only at hr hw hlen hframes hrem
      have hb := length_encList_le_mul encBits hr hw
      have hf := length_encList_le_mul ReedSolomonPathFrame.enc (hlen.trans hi) hframes
      simp only [length_encProd, ReedSolomonEncodedPath.enc_apply,
        ReedSolomonEncodedPath.encFields, pathEncodingBound, basisEncodingBound]
      change _ + rem.length ≤ _
      omega
  refine ⟨hloop.1, fun x => ?_⟩
  obtain ⟨⟨_, _, _, _, hr⟩, _⟩ := hloop.2 x
  have hterminal := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (Nat.sub_self _ ▸ hr)
  dsimp only [replayReedSolomonEncodedPath, StateT.run, pathRounds] at hterminal ⊢
  omega

/-- Replay, including its unused suffix, takes deterministic polynomial time in the unary
width, multiplication table, framed root basis and tape. Arbitrary tape lengths are admitted. -/
theorem computableInPolyTime_replayReedSolomonEncodedPath {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    {tape : γ → List Bool}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits))
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun x => (replayReedSolomonEncodedPath (width x) (table x)
      (parent x)).run (tape x)) input (encProd ReedSolomonEncodedPath.enc encBits) :=
  (replayReedSolomonEncodedPath_spec hwidth htable hparent htape).1

/-- Sampling the whole encoded path is strict PPT in the unary width, multiplication table,
and framed root basis. -/
theorem isPPTOn_sampleReedSolomonEncodedPath {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits)) :
    IsPPTOn input ReedSolomonEncodedPath.enc
      (fun x => sampleReedSolomonEncodedPath (width x) (table x) (parent x)) := by
  refine (IsPPTOn.of_seeded
    (by realize_ppt : ComputableInPolyTime (fun x => reedSolomonTapeBudget (parent x).length)
      input encUnary)
    ((ComputableInPolyTime.fst ReedSolomonEncodedPath.enc encBits).comp
      (computableInPolyTime_replayReedSolomonEncodedPath
        (hwidth.comp (.fst input encBits)) (htable.comp (.fst input encBits))
        (hparent.comp (.fst input encBits)) (.snd input encBits)))).congr fun x => ?_
  rw [eval_sampleReedSolomonEncodedPath_eq_replay, ProbComp.eval_map, BitString.eval_sampleList]
  rfl

/-- Every supported traversal reaches a basis of at most six words. -/
theorem length_basis_le_of_mem_support_sampleReedSolomonEncodedPath
    {width : ℕ} {table : List (List (List Bool))} {parent : List (List Bool)}
    {path : ReedSolomonEncodedPath}
    (h : path ∈ (ProbComp.eval (sampleReedSolomonEncodedPath width table parent)).support) :
    path.basis.length ≤ 6 := by
  rw [eval_sampleReedSolomonEncodedPath_eq_replay, PMF.mem_support_map_iff] at h
  obtain ⟨tape, -, rfl⟩ := h
  exact (replayReedSolomonEncodedPath_spec (input := encBool) (.const width) (.const table)
    (.const parent) (.const tape)).2 false

private theorem eval_iterate_advance_of_ge (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) {rounds : ℕ} (hrounds : Nat.clog 2 (parent.length - 5) ≤ rounds) :
    ProbComp.eval (OracleComp.iterate rounds (ReedSolomonEncodedPath.advance width table)
      ⟨[], parent⟩) = ProbComp.eval (sampleReedSolomonEncodedPath width table parent) := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hrounds
  rw [OracleComp.iterate_add, ProbComp.eval_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun path hpath => ?_).trans (PMF.bind_pure _)
  rw [OracleComp.iterate_eq_pure _ _ _ (by
    simp only [ReedSolomonEncodedPath.advance, ite_eq_right
      (Nat.not_lt.mpr (length_basis_le_of_mem_support_sampleReedSolomonEncodedPath hpath))]),
    ProbComp.eval_pure]

/-- At a nonterminal node, the verifier's clocked traversal has the law of one sampled
descent followed by a fresh traversal from the child. The first frame precedes the
child's frames. The equation holds for arbitrary words and multiplication tables. -/
theorem eval_sampleReedSolomonEncodedPath_of_large (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (hlarge : 6 < parent.length) :
    ProbComp.eval (sampleReedSolomonEncodedPath width table parent) =
      (ProbComp.eval (sampleReedSolomonPathStep width table parent)).bind fun step =>
        (ProbComp.eval (sampleReedSolomonEncodedPath width table step.child)).map
          fun child => ⟨step.frame :: child.frames, child.basis⟩ := by
  change ProbComp.eval (OracleComp.iterate (Nat.clog 2 (parent.length - 5))
    (ReedSolomonEncodedPath.advance width table) ⟨[], parent⟩) = _
  rw [← Nat.sub_add_cancel (Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < parent.length - 5)),
    OracleComp.iterate_succ_bind, ReedSolomonEncodedPath.advance, ite_eq_left hlarge,
    bind_map_left, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun step hstep => ?_
  have hchild : step.child.length ≤ parent.length / 2 + 3 := by
    obtain ⟨row, mask, rfl⟩ := mem_support_sampleReedSolomonPathStep hstep
    simp only [length_reedSolomonPathStep_child]
    split <;> omega
  let prepend (path : ReedSolomonEncodedPath) : ReedSolomonEncodedPath :=
    ⟨step.frame :: path.frames, path.basis⟩
  have hprepend (path : ReedSolomonEncodedPath) :
      ReedSolomonEncodedPath.advance width table (prepend path) =
        prepend <$> ReedSolomonEncodedPath.advance width table path := by
    simp only [prepend, ReedSolomonEncodedPath.advance]
    split_ifs
    · rw [Functor.map_map]
      rfl
    · simp only [map_pure]
  change ProbComp.eval (OracleComp.iterate _ _ (prepend ⟨[], step.child⟩)) = _
  rw [OracleComp.iterate_map _ _ _ prepend hprepend, ProbComp.eval_map,
    eval_iterate_advance_of_ge width table step.child
      (Nat.le_sub_one_of_lt (AdditiveReedSolomonPath.child_clog_lt hlarge hchild))]

end Cslib.PCP
