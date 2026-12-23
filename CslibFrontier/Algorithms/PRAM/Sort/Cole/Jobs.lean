/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Sort.Cole.Layout
public import Mathlib.Data.List.Nodup
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.NodupFlatMap

/-!
# Lane assignment for the merge tree

A processor executes at most one job at each barrier. The filtered lists are
part of the supplied code. Their lengths account for idle processors and
the node blocks needed at the current stage.

## Main results

* `mappedStage_spec` implements a list of jobs with pairwise exclusive writes.
  For at most *k* jobs with *t* steps and *r* registers each it bounds the stage
  by `1 + t` steps, `1 + k * t` work and `M + k * r` live words.
* `sampleTable_length` bounds each list of sample jobs by a single bank.
  Both the cross-rank stage and the two rank updates use this bound.
-/

public section

namespace Cslib.PRAM.Cole

open Cslib.Algorithms.Cole

variable {H M P : ℕ}

/-- A prefix of processors executes the listed lanes in order of processor ID. -/
@[expose] def stageOf (code : List Lane) : Stage P :=
  Stage.prefix P code.get

/-- The stage performs exactly the scheduled stores, with optional idle lanes. -/
theorem mappedStage_spec {Job : Type*} {w t r : ℕ} {memory : Memory M w}
    (jobs : List Job) (code : Job → Lane) {slots : ℕ} (count : jobs.length ≤ slots)
    (capacity : slots ≤ P)
    (nodup : jobs.Nodup) {written : Set (Fin M)}
    (effect : ∀ j ∈ jobs, Option (ℕ × ℕ))
    (eval : ∀ j (h : j ∈ jobs), ∃ out, (code j).eval memory = some out ∧
      out.value.map (fun wr : Write M w => (wr.address.val, wr.word.val)) = effect j h ∧
      out.steps ≤ t ∧ out.registers ≤ r)
    (unique : ∀ j (hj : j ∈ jobs) k (hk : k ∈ jobs), ∀ a x y,
      effect j hj = some (a, x) → effect k hk = some (a, y) → j = k)
    (frame : ∀ j (hj : j ∈ jobs) (a : Fin M) x, effect j hj = some (a.val, x) → a ∈ written) :
    (Program.stage (stageOf (jobs.map code) : Stage P)).FramedSpec .crew memory written
      ⟨1 + t, 1 + slots * t, M + slots * r⟩
      (fun out => ∀ j (hj : j ∈ jobs) (a : Fin M) x,
        effect j hj = some (a.val, x) → (out a).val = x) := by
  classical
  let codeList := jobs.map code
  let job (i : Fin codeList.length) := jobs.get (i.cast (List.length_map ..))
  have mem (i : Fin codeList.length) : job i ∈ jobs := List.get_mem _ _
  have workers : codeList.length ≤ P := by
    simpa only [codeList, List.length_map] using count.trans capacity
  have run (i : Fin codeList.length) :
      ∃ out, (codeList.get i).eval memory = some out ∧
        out.value.map (fun wr : Write M w => (wr.address.val, wr.word.val)) =
          effect (job i) (mem i) ∧
        out.steps ≤ t ∧ out.registers ≤ r := by
    simpa only [codeList, job, List.get_eq_getElem, List.getElem_map, Fin.val_cast]
      using eval (job i) (mem i)
  choose output executed effects time live using run
  have output_unique : Stage.Exclusive output := by
    intro p q a b pa qb same
    have pa' : effect (job p) (mem p) = some (a.address.val, a.word.val) := by
      rw [← effects, pa, Option.map_some]
    have qb' : effect (job q) (mem q) = some (a.address.val, b.word.val) := by
      rw [← effects, qb, Option.map_some, same]
    have sameJob := unique (job p) (mem p) (job q) (mem q) _ _ _ pa' qb'
    exact Fin.ext (nodup.eq_of_getElem_eq _ _ sameJob)
  have inFrame {p : Fin codeList.length} {wr : Write M w} (submit : (output p).value = some wr) :
      wr.address ∈ written := by
    apply frame (job p) (mem p) _ wr.word.val
    rw [← effects, submit, Option.map_some]
  obtain ⟨out, ran, kept, charged, assigned⟩ :=
    Stage.prefix_framedSpec (lanes := codeList.get) (rule := .crew) (before := memory)
      (written := written) (post := fun m => ∀ ⦃i wr⦄, (output i).value = some wr →
        m wr.address = wr.word) workers output executed (fun _ => output_unique) (fun _ _ h =>
          inFrame h) time live (fun _ commit _ _ sent => commit.written output_unique sent)
  refine ⟨out, ran, kept, ?_, ?_⟩
  · simp only [codeList, List.length_map] at charged
    exact ⟨charged.1, charged.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _),
      charged.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)⟩
  · intro j hj a x effectAt
    obtain ⟨k, hk⟩ := List.get_of_mem hj
    let lane : Fin codeList.length := k.cast ((List.length_map (as := jobs) code).symm)
    have atLane : effect (job lane) (mem lane) = some (a.val, x) := by
      have same : job lane = j := hk
      exact same.symm ▸ effectAt
    have submitted := (effects lane).trans atLane
    cases sent : (output lane).value with
    | none => simp only [sent, Option.map_none, reduceCtorEq] at submitted
    | some wr =>
      rw [sent, Option.map_some, Option.some.injEq, Prod.mk.injEq] at submitted
      rw [← Fin.ext submitted.1, assigned sent, submitted.2]

/-- When every job stores a word, it suffices to give injective destinations
in the frame and prove the evaluation at each scheduled index. -/
theorem storeStage_spec {Job : Type*} {w t r slots : ℕ} {memory : Memory M w}
    (jobs : List Job) (code : Job → Lane) (count : jobs.length ≤ slots) (capacity : slots ≤ P)
    (nodup : jobs.Nodup) {written : Set (Fin M)}
    (dest : ∀ j ∈ jobs, Fin M) (value : ∀ j ∈ jobs, ℕ)
    (eval : ∀ j (h : j ∈ jobs), ∃ out, (code j).eval memory = some out ∧
      (∃ wr, out.value = some wr ∧ wr.address = dest j h ∧ wr.word.val = value j h) ∧
      out.steps ≤ t ∧ out.registers ≤ r)
    (unique : ∀ j (hj : j ∈ jobs) k (hk : k ∈ jobs), dest j hj = dest k hk → j = k)
    (frame : ∀ j (h : j ∈ jobs), dest j h ∈ written) :
    (Program.stage (stageOf (jobs.map code) : Stage P)).FramedSpec .crew memory written
      ⟨1 + t, 1 + slots * t, M + slots * r⟩
      (fun out => ∀ j (h : j ∈ jobs), (out (dest j h)).val = value j h) := by
  refine (mappedStage_spec (t := t) (r := r) jobs code count capacity nodup
    (fun j h => some ((dest j h).val, value j h)) ?_ ?_ ?_).map ?_
  · intro j h
    obtain ⟨out, ran, ⟨wr, sent, addr, val⟩, steps, regs⟩ := eval j h
    exact ⟨out, ran, by rw [sent, Option.map_some, addr, val], steps, regs⟩
  · intro j hj k hk a x y e f
    have same := (congrArg Prod.fst (Option.some.inj e)).trans
      (congrArg Prod.fst (Option.some.inj f)).symm
    exact unique j hj k hk (Fin.ext same)
  · intro j h a x e
    have same : dest j h = a := Fin.ext (congrArg Prod.fst (Option.some.inj e))
    exact same ▸ frame j h
  · exact fun _ done j h => done j h _ _ rfl

/-- Each outer index is paired with every inner index scheduled under it. -/
@[expose] def jobsWith {α β : Type*} (outer : List α) (inner : α → List β) : List (α × β) :=
  outer.flatMap fun a => (inner a).map (a, ·)

theorem mem_jobsWith {α β : Type*} {outer : List α} {inner : α → List β}
    {job : α × β} : job ∈ jobsWith outer inner ↔ job.1 ∈ outer ∧ job.2 ∈ inner job.1 := by
  rcases job with ⟨a, b⟩
  simp [jobsWith]

theorem nodup_jobsWith {α β : Type*} {outer : List α} {inner : α → List β}
    (nodup : outer.Nodup) (locally : ∀ a, (inner a).Nodup) :
    (jobsWith outer inner).Nodup :=
  List.nodup_flatMap_map nodup locally (f := Prod.mk) fun _ _ _ _ => Prod.mk.inj

/-- Nodes whose slices fit and whose final sample has yet to be consumed. -/
@[expose] def activeNodes (H : ℕ) (stage : ℕ) : List ℕ :=
  (List.range (bankSize H / 2 ^ (stage / 3))).filter (fun node =>
    decide (0 < node ∧ stage ≤ 3 * heightOf H node + 2))

/-- Completed nodes that still have to send a sample in the next stage. -/
@[expose] def copyingNodes (H stage : ℕ) : List ℕ :=
  (activeNodes H (stage + 1)).filter (fun node => decide (3 * heightOf H node ≤ stage))

/-- Nodes whose next keys come from merging their children. -/
@[expose] def mergingNodes (H stage : ℕ) : List ℕ :=
  (activeNodes H stage).filter (fun node => decide (stage < 3 * heightOf H node))

/-- Merging nodes that also need rank columns for the next merge. -/
@[expose] def continuingNodes (H stage : ℕ) : List ℕ :=
  (mergingNodes H stage).filter (fun node => decide (stage + 1 < 3 * heightOf H node))

theorem mem_activeNodes {H stage node : ℕ} :
    node ∈ activeNodes H stage ↔
      0 < node ∧ node < bankSize H ∧ stage ≤ 3 * heightOf H node + 2 := by
  simp only [activeNodes, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨lt, pos, active⟩
    exact ⟨pos, lt.trans_le (Nat.div_le_self _ _), active⟩
  · rintro ⟨pos, bound, active⟩
    have included := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
      (active_bound pos active bound)
    exact ⟨included, pos, active⟩

theorem Active.mem_nodes {stage : ℕ} (loc : Active H stage) :
    loc.node ∈ activeNodes H stage :=
  mem_activeNodes.mpr ⟨loc.positive, loc.heap, loc.active⟩

/-- Membership in the active list supplies the lifetime and heap bounds. -/
@[expose] def Active.ofMem {stage node : ℕ} (mem : node ∈ activeNodes H stage) :
    Active H stage := ⟨node, (mem_activeNodes.mp mem).1, (mem_activeNodes.mp mem).2.1,
      (mem_activeNodes.mp mem).2.2⟩

theorem mem_mergingNodes {H stage node : ℕ} :
    node ∈ mergingNodes H stage ↔
      node ∈ activeNodes H stage ∧ stage < 3 * heightOf H node := by
  simp only [mergingNodes, List.mem_filter, decide_eq_true_eq]

theorem mem_copyingNodes {H stage node : ℕ} :
    node ∈ copyingNodes H stage ↔
      node ∈ activeNodes H (stage + 1) ∧ 3 * heightOf H node ≤ stage := by
  simp only [copyingNodes, List.mem_filter, decide_eq_true_eq]

theorem mem_continuingNodes {H stage node : ℕ} :
    node ∈ continuingNodes H stage ↔
      node ∈ activeNodes H stage ∧ stage + 1 < 3 * heightOf H node := by
  simp only [continuingNodes, List.mem_filter, decide_eq_true_eq, mem_mergingNodes]
  exact ⟨fun ⟨⟨mem, _⟩, lt⟩ => ⟨mem, lt⟩, fun ⟨mem, lt⟩ => ⟨⟨mem, by omega⟩, lt⟩⟩

theorem merging_nodup (H stage : ℕ) : (mergingNodes H stage).Nodup :=
  ((List.nodup_range).filter _).filter _

theorem copying_nodup (H stage : ℕ) : (copyingNodes H stage).Nodup :=
  ((List.nodup_range).filter _).filter _

theorem continuing_nodup (H stage : ℕ) : (continuingNodes H stage).Nodup :=
  (merging_nodup H stage).filter _

theorem jobsWith_length_le {α β : Type*} {outer : List α} {inner : α → List β}
    {k : ℕ} (limit : ∀ a ∈ outer, (inner a).length ≤ k) :
    (jobsWith outer inner).length ≤ outer.length * k :=
  List.length_flatMap_le fun a ha => by simpa only [List.length_map] using limit a ha

theorem activeNodes_length (H stage : ℕ) :
    (activeNodes H stage).length ≤ bankSize H / 2 ^ (stage / 3) := by
  simpa only [activeNodes, List.length_range] using
    (List.length_filter_le (l := List.range (bankSize H / 2 ^ (stage / 3)))
      (p := fun node => decide (0 < node ∧ stage ≤ 3 * heightOf H node + 2)))

/-- The two children of each merging node are active. Thus the number of
merging nodes times two full slices is at most one bank. -/
theorem merging_length (H stage : ℕ) :
    (mergingNodes H stage).length * (2 * 2 ^ (stage / 3)) ≤ bankSize H := by
  rw [← Nat.mul_assoc]
  have half : (mergingNodes H stage).length ≤ (bankSize H / 2 ^ (stage / 3)) / 2 := by
    refine ((merging_nodup H stage).length_le_of_subset ?_).trans_eq List.length_range
    intro node mem
    obtain ⟨active, merge⟩ := mem_mergingNodes.mp mem
    have right := ((Active.ofMem active).childView merge true).mem_nodes
    have inside := List.mem_range.mp (List.mem_filter.mp right).1
    change 2 * node + 1 < bankSize H / 2 ^ (stage / 3) at inside
    exact List.mem_range.mpr (by omega)
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp half

/-- A sample job processes one entry sent to a node by one of its two children. -/
structure SampleJob where
  /-- Heap index of the parent merging the two samples. -/
  node : ℕ
  /-- The right child sends the entry when this is true, the left child otherwise. -/
  side : Bool
  /-- Zero-based position within the sending child's sample. -/
  index : ℕ

private def sampleJobOfIndex : ℕ × Bool × ℕ → SampleJob
  | (node, side, index) => ⟨node, side, index⟩

private theorem sampleJobOfIndex_injective : Function.Injective sampleJobOfIndex := by
  rintro ⟨n, r, i⟩ ⟨m, l, j⟩ h
  simpa [sampleJobOfIndex] using h

/-- There is one entry for every child sample, in node and then side order. -/
def sampleTable (H stage : ℕ) (nodes : List ℕ) : List SampleJob :=
  (jobsWith nodes fun node => jobsWith [false, true] fun right =>
    List.range (sampleCount (heightOf H (Nat.bit right node)) stage)).map sampleJobOfIndex

theorem sampleTable_nodup {stage : ℕ} {nodes : List ℕ} (nodup : nodes.Nodup) :
    (sampleTable H stage nodes).Nodup :=
  (nodup_jobsWith nodup (fun _ =>
    nodup_jobsWith (by decide) (fun _ => List.nodup_range))).map sampleJobOfIndex_injective

theorem sampleTable_mem {stage : ℕ} {nodes : List ℕ} {node : ℕ} {side : Bool} {i : ℕ} :
    SampleJob.mk node side i ∈ sampleTable H stage nodes ↔
      node ∈ nodes ∧ i < sampleCount (heightOf H (Nat.bit side node)) stage := by
  change sampleJobOfIndex (node, side, i) ∈ _ ↔ _
  rw [sampleTable, List.mem_map_of_injective sampleJobOfIndex_injective, mem_jobsWith]
  cases side <;> simp [mem_jobsWith]

/-- One bank suffices for all samples sent to any sublist of merging nodes. -/
theorem sampleTable_length {nodes : List ℕ} {stage : ℕ}
    (merges : nodes.Sublist (mergingNodes H stage)) :
    (sampleTable H stage nodes).length ≤ bankSize H := by
  rw [sampleTable, List.length_map]
  refine (jobsWith_length_le (k := 2 * 2 ^ (stage / 3)) ?_).trans
    ((Nat.mul_le_mul_right _ merges.length_le).trans (merging_length H stage))
  intro a mem
  obtain ⟨h, merging⟩ := mem_mergingNodes.mp (merges.subset mem)
  apply jobsWith_length_le
  intro b _
  let child := (Active.ofMem h).childView merging b
  rw [List.length_range]
  exact child.sampleCapacity

end Cslib.PRAM.Cole
