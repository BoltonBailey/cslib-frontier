/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.ReplayMachine
import CslibFrontier.Foundations.Data.List.Fold
import Mathlib.Algebra.BigOperators.Fin

/-!
# Native verification of parsed private job batches

The verifier accepts a framed list of parsed jobs paired with their indexed private words
when every replay accepts. A single native multitape machine checks the list using the
same job verifier at each occurrence. Its time bound uses the number of jobs and the
largest framed job and word, with their framing charged.

## Main definitions

* `Turing.MultiTapeTM.Universal.Signed.checkReplayJobs`: the parsed batch verifier.

## Main results

* `Turing.MultiTapeTM.Universal.Signed.sum_checkReplayJobs`: the Boolean witness sum
  is the product of the native per-job accepting counts.
* `Turing.MultiTapeTM.Universal.Signed.checkReplayJobs_inO`: the native scan with its
  charged time and space, for composition with the chunk processor.
* `Turing.MultiTapeTM.Universal.Signed.exists_checkReplayJobs_machine`: physical time
  and workspace `C * n ^ 81` for a batch of at most `n` short private jobs.
-/

public section

namespace Turing.MultiTapeTM.Universal.Signed

open Turing.SignedReplay

/-- A framed list of pairs of a unary-encoded job and its chronological Boolean guess word. -/
abbrev eReplayJobs : List (List ℕ × List Bool) ↪ List Bool := encList eReplayArgs

private def checkOne (d : Desc) (p : Bool × (List ℕ × List Bool)) : Bool :=
  p.1 && decide (replaySign d p.2 = .pos)

/-- Accept exactly when every verified private job accepts. -/
def checkReplayJobs (d : Desc) (js : List (List ℕ × List Bool)) : Bool :=
  js.foldl (fun ok p => checkOne d (ok, p)) true

/-- The scan succeeds exactly when every replay returns the positive sign. -/
theorem checkReplayJobs_eq_all (d : Desc) (js : List (List ℕ × List Bool)) :
    checkReplayJobs d js = js.all (fun p => decide (replaySign d p = .pos)) := by
  exact (foldl_and_eq_and_all (fun p => decide (replaySign d p = .pos)) js true).trans
    (Bool.true_and _)

/-- Each job contributes independently to the accepting witness sum of the native batch test. -/
theorem sum_checkReplayJobs (d : Desc) (js : List (List Bool)) (t : ℕ) :
    (∑ words : Fin js.length → Fin t → Bool,
      if checkReplayJobs d (List.ofFn fun i => ((js.get i).map eBit, List.ofFn (words i)))
      then (1 : ℤ) else 0) =
      (js.map fun j =>
        count (PrivateBatch.accepting (move d (j.map eBit))) t (initial d)).prod := by
  let f (j : List Bool) := count (PrivateBatch.accepting (move d (j.map eBit))) t (initial d)
  have hprod : (js.map f).prod = ∏ i : Fin js.length, f (js.get i) := by
    rw [← Fin.prod_ofFn]
    change _ = (List.ofFn (f ∘ js.get)).prod
    rw [← List.map_ofFn, List.ofFn_get]
  change _ = (js.map f).prod
  rw [hprod]
  simp only [f, count_accepting_eq_sum_replaySign]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro words _
  rw [checkReplayJobs_eq_all, Fintype.prod_boole]
  simp [List.all_eq_true, List.mem_ofFn]

private theorem checkOne_degree (d : Desc) :
    ComputableInDegree (checkOne d) (encProd encBool eReplayArgs) encBool 4 0 := by
  have hi := ComputableInDegree.fst encBool eReplayArgs
  have hj := (replaySign_degree d).comp (ComputableInDegree.snd encBool eReplayArgs)
  have hf := ComputableInDegree.of_finite (encIn := encProd encBool encSign)
    (encMid := encBool) (fun p : Bool × SignType => p.1 && decide (p.2 = .pos))
  exact (hf.comp (hi.prod hj)).mono (by decide) (by decide)

private abbrev maxSize (js : List (List ℕ × List Bool)) : ℕ :=
  listMax (fun p => (eReplayArgs p).length) js

/-- Charged time bound for the framed job scan. -/
def replayJobsTime (js : List (List ℕ × List Bool)) : ℕ :=
  2 * (eReplayJobs js).length +
    (js.length + 1) * ((maxSize js + 4) ^ 4 + 1 + (eReplayJobs js).length)

/-- Charged work space bound for the framed job scan. -/
def replayJobsSpace (js : List (List ℕ × List Bool)) : ℕ :=
  3 * (eReplayJobs js).length + (maxSize js + 4) ^ 4 + 1

/-- The charged workspace covers the entire input frame. -/
theorem length_eReplayJobs_le_space (js : List (List ℕ × List Bool)) :
    (eReplayJobs js).length ≤ replayJobsSpace js := by
  unfold replayJobsSpace
  omega

/-- One native scan checks the framed jobs with time and space charged explicitly. -/
theorem checkReplayJobs_inO (d : Desc) :
    ComputableInOWithOutput
      (checkReplayJobs d) eReplayJobs encBool replayJobsTime replayJobsSpace := by
  have hround (js : List (List ℕ × List Bool)) (i : ℕ) (hi : i < js.length) (bit : Bool) :
      ((encProd encBool eReplayArgs (bit, js[i])).length + 1) ^ 4 ≤ (maxSize js + 4) ^ 4 := by
    unfold maxSize
    have hm := le_listMax (f := fun p => (eReplayArgs p).length) (List.getElem_mem hi)
    apply Nat.pow_le_pow_left _ 4
    simp only [eReplayArgs, length_encProd, encBool_apply, List.length_singleton] at hm ⊢
    omega
  have hf :=
    ComputableInOWithOutput.foldl (encA := eReplayArgs) (encL := eReplayJobs) (encB := encBool)
    (list := fun js => js) (init := fun _ => true) (step := fun ok p => checkOne d (ok, p))
    ComputableInOWithOutput.id' (ComputableInOWithOutput.const true) (checkOne_degree d).inO
    (R := fun js => (maxSize js + 4) ^ 4) (Q := fun js => (maxSize js + 4) ^ 4) (B := fun _ => 1)
    (fun js i hi => hround js i hi _) (fun js i hi => hround js i hi _)
    (fun _ _ _ => by simp)
  refine hf.mono 1 (fun js => ?_) fun js => ?_
  · unfold replayJobsTime
    omega
  · unfold replayJobsSpace
    omega

private theorem replayArgs_bound (n : ℕ) (hn : 1 ≤ n) (p : List ℕ × List Bool)
    (hl : p.1.length ≤ n) (hv : ∀ a ∈ p.1, a ≤ 1) (ht : p.2.length ≤ n ^ 20) :
    (eReplayArgs p).length + 4 ≤ 14 * n ^ 20 := by
  have hn' := Nat.le_self_pow (by decide : 20 ≠ 0) n
  have hJ := length_encList_le encUnary p.1 (b := 1) fun a ha => by
    simpa only [encUnary_apply, List.length_replicate] using hv a ha
  have hW := length_encList_le encBool p.2 (b := 1) fun a _ => by
    simp only [encBool_apply, List.length_singleton, le_refl]
  simp only [eReplayArgs, length_encProd] at hW ⊢
  omega

/-- The cost of the batch scan at the private per-job clock, including framing and
constant per-job work. The machine permits up to `n` jobs of at most `n` payload bits. -/
theorem replayJobs_resources_le (n : ℕ) (hn : 1 ≤ n) (js : List (List ℕ × List Bool))
    (hj : js.length ≤ n)
    (hvalid : ∀ p ∈ js, p.1.length ≤ n ∧ (∀ a ∈ p.1, a ≤ 1) ∧ p.2.length ≤ n ^ 20) :
    replayJobsTime js + 1 ≤ 100000 * n ^ 81 ∧
      replayJobsSpace js + 1 ≤ 100000 * n ^ 81 := by
  let L := (eReplayJobs js).length
  let P := n ^ 80
  let R := (maxSize js + 4) ^ 4
  have hM : 1 ≤ n ^ 20 := Nat.one_le_pow _ _ hn
  have hp : 1 ≤ P := Nat.one_le_pow _ _ hn
  have hjs (p : List ℕ × List Bool) (hm : p ∈ js) :
      (eReplayArgs p).length + 4 ≤ 14 * n ^ 20 := by
    obtain ⟨hl, hv, ht⟩ := hvalid p hm
    exact replayArgs_bound n hn p hl hv ht
  have hmax : maxSize js + 4 ≤ 14 * n ^ 20 := by
    unfold maxSize
    have hm := listMax_le (f := fun p => (eReplayArgs p).length) (l := js)
      (b := 14 * n ^ 20 - 4) fun p hm => by have := hjs p hm; omega
    omega
  have hR : R ≤ 14 ^ 4 * P := by
    dsimp only [R, P]
    exact (Nat.pow_le_pow_left hmax 4).trans_eq (by rw [Nat.mul_pow, ← pow_mul])
  have hL : L ≤ 29 * P := by
    calc
      _ ≤ js.length * (2 * (14 * n ^ 20) + 1) :=
        length_encList_le eReplayArgs js fun p hp => by have := hjs p hp; omega
      _ ≤ n * (29 * n ^ 20) := Nat.mul_le_mul hj (by omega)
      _ = 29 * n ^ 21 := by rw [pow_succ']; ring
      _ ≤ _ := Nat.mul_le_mul_left 29 (Nat.pow_le_pow_right hn (by decide))
  have hP : P ≤ n * P := Nat.le_mul_of_pos_left _ hn
  have hround : (js.length + 1) * (R + 1 + L) ≤ 2 * (14 ^ 4 + 30) * (n * P) :=
    (Nat.mul_le_mul (show js.length + 1 ≤ 2 * n by omega)
      (show R + 1 + L ≤ (14 ^ 4 + 30) * P by omega)).trans_eq (by ring)
  have htime : 2 * L + (js.length + 1) * (R + 1 + L) + 1 ≤ 100000 * (n * P) := by omega
  have hspace : 3 * L + R + 1 + 1 ≤ 100000 * (n * P) := by omega
  simpa only [replayJobsTime, replayJobsSpace, ← pow_succ' n 80, L, R, P] using
    And.intro htime hspace

/-- One fixed native multitape machine verifies a list of at most `n` parsed private jobs
and indexed words of length at most n^20 with physical time and space at most C * n^81. -/
theorem exists_checkReplayJobs_machine (d : Desc) :
    ∃ (C k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM k Bool Q),
      ∀ (n : ℕ), 1 ≤ n → ∀ (js : List (List ℕ × List Bool)), js.length ≤ n →
        (∀ p ∈ js, p.1.length ≤ n ∧ (∀ a ∈ p.1, a ≤ 1) ∧ p.2.length ≤ n ^ 20) →
        tm.ComputesInTimeAndSpace (eReplayJobs js) (encBool (checkReplayJobs d js))
          (C * n ^ 81) (C * n ^ 81) := by
  obtain ⟨c, ⟨k, Q, _, tm, htm⟩, _⟩ := checkReplayJobs_inO d
  refine ⟨c * 100000, k, Q, inferInstance, tm, fun n hn js hj hvalid => ?_⟩
  obtain ⟨hT, hS⟩ := replayJobs_resources_le n hn js hj hvalid
  obtain ⟨hout, ht, hs⟩ := htm js
  exact ⟨hout, ht.mono ((Nat.mul_le_mul_left c hT).trans_eq (Nat.mul_assoc ..).symm),
    hs.mono ((Nat.mul_le_mul_left c hS).trans_eq (Nat.mul_assoc ..).symm)⟩

end Turing.MultiTapeTM.Universal.Signed
