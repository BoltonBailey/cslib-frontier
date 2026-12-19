/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnceParity

/-!
# Syntactic read-`k`-times branching programs

Defines the syntactic read-`k`-times predicate for nondeterministic (`NBP.IsReadK`) and
deterministic (`BranchingProgram.IsReadK`) branching programs
[Borodin, Razborov and Smolensky, Section 1][BorodinRazborovSmolensky1993],
[Okol'nishnikova][Okolnishnikova1993], [Jukna, Part V][Jukna2012], together with computable
`Decidable` instances, output complementation (`BranchingProgram.compl`), and the read-`k`
preserving translation `BranchingProgram.IsReadK.toNBP`.

## Main definitions

* `Cslib.BranchingPrograms.NBP.IsReadK`: syntactic read-`k`-times condition for `NBP`.
* `Cslib.BranchingPrograms.BranchingProgram.HasSinkWalk`: syntactic walks to any sink.
* `Cslib.BranchingPrograms.BranchingProgram.IsReadK`: syntactic read-`k`-times condition for
  deterministic `BranchingProgram`.
* `Cslib.BranchingPrograms.BranchingProgram.compl`: sink-output complementation.

## Main results

* `Cslib.BranchingPrograms.NBP.isReadK_one_iff_isReadOnce`: `IsReadK 1` coincides with
  `IsReadOnce`.
* `Cslib.BranchingPrograms.BranchingProgram.isReadK_compl_iff`: `IsReadK` is invariant under
  output negation.
* `Cslib.BranchingPrograms.BranchingProgram.IsReadK.toNBP`: every syntactic read-`k` deterministic
  branching program compiles to a syntactic read-`k` `NBP`.
* `Cslib.BranchingPrograms.BranchingProgram.wireCount_toNBP_le_card_add_one`: wire-count bound for
  `BranchingProgram.toNBP`.

## References

* [A. Borodin, A. A. Razborov, R. Smolensky, *On Lower Bounds for Read-$k$-Times Branching
  Programs*][BorodinRazborovSmolensky1993]
* [E. A. Okol'nishnikova, *On Lower Bounds for Branching Programs*][Okolnishnikova1993]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Part V][Jukna2012]
-/

public section

namespace Cslib.BranchingPrograms

/-! ### Syntactic read-`k`-times nondeterministic branching programs -/

namespace NBP

variable {ι α : Type*}

/-- A nondeterministic branching program is *syntactically read-`k`-times* when no coordinate is
tested more than `k` times on any path from the source to the target, whether or not the path is
consistent with an input
[Borodin, Razborov and Smolensky, Section 1][BorodinRazborovSmolensky1993]. -/
@[expose]
def IsReadK [DecidableEq ι] (k : ℕ) {n : ℕ} (P : NBP ι α n) : Prop :=
  ∀ l ∈ P.routes, ∀ i : ι, (l.map Prod.fst).count i ≤ k

instance [DecidableEq ι] [Fintype ι] {k n : ℕ} (P : NBP ι α n) : Decidable (P.IsReadK k) :=
  inferInstanceAs (Decidable (∀ l ∈ P.routes, ∀ i : ι, (l.map Prod.fst).count i ≤ k))

/-- Every syntactic read-`k₁`-times program is also syntactically read-`k₂`-times for `k₁ ≤ k₂`. -/
theorem isReadK_mono [DecidableEq ι] {k₁ k₂ n : ℕ} {P : NBP ι α n} (hk : k₁ ≤ k₂)
    (h : P.IsReadK k₁) : P.IsReadK k₂ :=
  fun l hl i => (h l hl i).trans hk

/-- Syntactic read-once (`NBP.IsReadOnce`) is equivalent to `NBP.IsReadK 1`. -/
theorem isReadK_one_iff_isReadOnce [DecidableEq ι] {n : ℕ} (P : NBP ι α n) :
    P.IsReadK 1 ↔ P.IsReadOnce := by
  simp only [IsReadK, IsReadOnce, List.nodup_iff_count_le_one]

end NBP

/-! ### Syntactic read-`k`-times deterministic branching programs -/

namespace BranchingProgram

variable {ι α : Type*}

/-- Syntactic directed walks from node `v` to any sink (`.sink true` or `.sink false`) in a
topological node table `Nodes ι α n`, recording the `(coordinate, value)` query labels tested along
the walk whether or not the walk is consistent with an input. -/
@[expose]
def Nodes.HasSinkWalk : {n : ℕ} → Nodes ι α n → Fin n → List (ι × α) → Prop
  | 0, .empty, v, _ => v.elim0
  | _ + 1, .node P (.sink _), v, l =>
      Fin.lastCases (l = []) (fun u => Nodes.HasSinkWalk P u l) v
  | _ + 1, .node P (.branch i next), v, l =>
      Fin.lastCases
        (∃ (a : α) (l' : List (ι × α)), l = (i, a) :: l' ∧ Nodes.HasSinkWalk P (next a) l')
        (fun u => Nodes.HasSinkWalk P u l) v

/-- Syntactic directed walks from `P.start` to any sink (`.sink true` or `.sink false`). -/
@[expose]
def HasSinkWalk (P : BranchingProgram ι α) (l : List (ι × α)) : Prop :=
  Nodes.HasSinkWalk P.nodes P.start l

/-- A deterministic branching program is *syntactically read-`k`-times* when no coordinate is
tested more than `k` times along any directed walk from `P.start` to any sink (`.sink true` or
`.sink false`), whether or not the walk is consistent with an input
[Borodin, Razborov and Smolensky, Section 1][BorodinRazborovSmolensky1993]. -/
@[expose]
def IsReadK [DecidableEq ι] (k : ℕ) (P : BranchingProgram ι α) : Prop :=
  ∀ l, P.HasSinkWalk l → ∀ i : ι, (l.map Prod.fst).count i ≤ k

theorem isReadK_mono [DecidableEq ι] {k₁ k₂ : ℕ} {P : BranchingProgram ι α} (hk : k₁ ≤ k₂)
    (h : P.IsReadK k₁) : P.IsReadK k₂ :=
  fun l hl i => (h l hl i).trans hk

/-- Structural accumulator predicate deciding `Nodes.HasSinkWalk` count bounds without
`Finset.toList` or `Classical.choice`. -/
@[expose]
def Nodes.allSinkWalksWithin [DecidableEq ι] (k : ℕ) :
    {n : ℕ} → Nodes ι α n → Fin n → (ι → ℕ) → Prop
  | 0, .empty, v, _ => v.elim0
  | _ + 1, .node P (.sink _), v, acc =>
      Fin.lastCases (∀ i : ι, acc i ≤ k) (fun u => Nodes.allSinkWalksWithin k P u acc) v
  | _ + 1, .node P (.branch j next), v, acc =>
      Fin.lastCases
        (∀ a : α, Nodes.allSinkWalksWithin k P (next a)
          (fun i => if i = j then acc i + 1 else acc i))
        (fun u => Nodes.allSinkWalksWithin k P u acc) v

/-- Computable decision procedure for `Nodes.allSinkWalksWithin`. -/
@[expose]
def decidableAllSinkWalksWithin [DecidableEq ι] [Fintype ι] [Fintype α] (k : ℕ) :
    ∀ {n : ℕ} (P : Nodes ι α n) (v : Fin n) (acc : ι → ℕ),
      Decidable (Nodes.allSinkWalksWithin k P v acc)
  | 0, .empty, v, _ => v.elim0
  | _ + 1, .node P (.sink _), v, acc =>
      Fin.lastCases
        (motive := fun v => Decidable (Nodes.allSinkWalksWithin k (.node P (.sink _)) v acc))
        (decidable_of_iff (∀ i : ι, acc i ≤ k)
          (by simp only [Nodes.allSinkWalksWithin, Fin.lastCases_last]))
        (fun u =>
          letI := decidableAllSinkWalksWithin k P u acc
          decidable_of_iff (Nodes.allSinkWalksWithin k P u acc)
            (by simp only [Nodes.allSinkWalksWithin, Fin.lastCases_castSucc])) v
  | _ + 1, .node P (.branch j next), v, acc =>
      Fin.lastCases
        (motive := fun v => Decidable (Nodes.allSinkWalksWithin k (.node P (.branch j next)) v acc))
        (letI := fun a => decidableAllSinkWalksWithin k P (next a)
          (fun i => if i = j then acc i + 1 else acc i)
        decidable_of_iff
          (∀ a : α, Nodes.allSinkWalksWithin k P (next a)
            (fun i => if i = j then acc i + 1 else acc i))
          (by simp only [Nodes.allSinkWalksWithin, Fin.lastCases_last]))
        (fun u =>
          letI := decidableAllSinkWalksWithin k P u acc
          decidable_of_iff (Nodes.allSinkWalksWithin k P u acc)
            (by simp only [Nodes.allSinkWalksWithin, Fin.lastCases_castSucc])) v

theorem allSinkWalksWithin_iff [DecidableEq ι] (k : ℕ) :
    ∀ {n : ℕ} (P : Nodes ι α n) (v : Fin n) (acc : ι → ℕ),
      Nodes.allSinkWalksWithin k P v acc ↔
        ∀ l, Nodes.HasSinkWalk P v l → ∀ i : ι, acc i + (l.map Prod.fst).count i ≤ k
  | 0, .empty, v, _ => v.elim0
  | _ + 1, .node P (.sink _), v, acc => by
      induction v using Fin.lastCases with
      | last =>
        simp only [Nodes.allSinkWalksWithin, Nodes.HasSinkWalk, Fin.lastCases_last, forall_eq,
          List.map_nil, List.count_nil, add_zero]
      | cast u =>
        simpa only [Nodes.allSinkWalksWithin, Nodes.HasSinkWalk, Fin.lastCases_castSucc] using
          allSinkWalksWithin_iff k P u acc
  | _ + 1, .node P (.branch j next), v, acc => by
      induction v using Fin.lastCases with
      | last =>
        simp only [Nodes.allSinkWalksWithin, Nodes.HasSinkWalk, Fin.lastCases_last]
        have hstep (a : α) (l : List (ι × α)) (i : ι) :
            (if i = j then acc i + 1 else acc i) + (l.map Prod.fst).count i =
              acc i + (((j, a) :: l).map Prod.fst).count i := by
          simp only [List.map_cons, List.count_cons, beq_iff_eq]
          grind
        constructor
        · rintro h _ ⟨a, l', rfl, hla⟩ i
          rw [← hstep a l' i]
          exact (allSinkWalksWithin_iff k P (next a) _).mp (h a) l' hla i
        · intro h a
          rw [allSinkWalksWithin_iff k P (next a)]
          intro l' hla i
          rw [hstep]
          exact h ((j, a) :: l') ⟨a, l', rfl, hla⟩ i
      | cast u =>
        simpa only [Nodes.allSinkWalksWithin, Nodes.HasSinkWalk, Fin.lastCases_castSucc] using
          allSinkWalksWithin_iff k P u acc

instance [DecidableEq ι] [Fintype ι] [Fintype α] {k : ℕ} (P : BranchingProgram ι α) :
    Decidable (P.IsReadK k) :=
  letI := decidableAllSinkWalksWithin k P.nodes P.start (fun _ => 0)
  decidable_of_iff (Nodes.allSinkWalksWithin k P.nodes P.start (fun _ => 0))
    ((allSinkWalksWithin_iff k P.nodes P.start (fun _ => 0)).trans <| by
      simp only [IsReadK, HasSinkWalk, zero_add])

/-- Complement a single deterministic step by negating sink outputs. -/
@[expose]
def Step.compl {Node : Type*} : Step ι α Node → Step ι α Node
  | .sink b => .sink (!b)
  | .branch i next => .branch i next

/-- Complement a deterministic node sequence by negating all sink outputs. -/
@[expose]
def Nodes.compl : {n : ℕ} → Nodes ι α n → Nodes ι α n
  | _, .empty => .empty
  | _, .node P step => .node P.compl step.compl

/-- Complement a deterministic branching program by negating all sink outputs (preserving node
topology, `size`, and syntactic walks). -/
@[expose]
def compl (P : BranchingProgram ι α) : BranchingProgram ι α where
  size := P.size
  nodes := P.nodes.compl
  start := P.start

@[simp] theorem size_compl (P : BranchingProgram ι α) : P.compl.size = P.size := rfl

@[simp] theorem eval_compl (P : BranchingProgram ι α) (x : ι → α) :
    P.compl.eval x = !P.eval x := by
  suffices ∀ {n : ℕ} (Q : Nodes ι α n) (v : Fin n), Q.compl.eval x v = !Q.eval x v from
    this P.nodes P.start
  intro n Q
  induction Q with
  | empty => exact fun v => v.elim0
  | node Q step ih =>
    intro v
    induction v using Fin.lastCases with
    | last => cases step <;> simp [Nodes.compl, Step.compl, Nodes.eval, ih]
    | cast u => simp [Nodes.compl, Nodes.eval, ih]

theorem Nodes.hasSinkWalk_compl_iff :
    ∀ {n : ℕ} (Q : Nodes ι α n) (v : Fin n) (l : List (ι × α)),
      Nodes.HasSinkWalk Q.compl v l ↔ Nodes.HasSinkWalk Q v l
  | 0, .empty, v, _ => v.elim0
  | _ + 1, .node Q step, v, l => by
      induction v using Fin.lastCases with
      | last =>
        cases step with
        | sink b => simp [Nodes.compl, Step.compl, Nodes.HasSinkWalk]
        | branch i next =>
          simp only [Nodes.compl, Step.compl, Nodes.HasSinkWalk, Fin.lastCases_last]
          exact exists_congr fun a => exists_congr fun l' =>
            and_congr_right fun _ => Nodes.hasSinkWalk_compl_iff Q (next a) l'
      | cast u =>
        cases step <;>
          simp only [Nodes.compl, Step.compl, Nodes.HasSinkWalk, Fin.lastCases_castSucc] <;>
          exact Nodes.hasSinkWalk_compl_iff Q u l

@[simp] theorem isReadK_compl_iff [DecidableEq ι] (k : ℕ) (P : BranchingProgram ι α) :
    P.compl.IsReadK k ↔ P.IsReadK k := by
  simp only [IsReadK, HasSinkWalk, compl, Nodes.hasSinkWalk_compl_iff]

private theorem tests_toNBP_zero [Fintype α] :
    ∀ {n : ℕ} (Q : Nodes ι α n), Q.toNBP.tests 0 = [[]]
  | 0, .empty => rfl
  | n + 1, .node Q _ => by
      have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [Nodes.toNBP, h0, NBP.tests_node_castSucc, tests_toNBP_zero Q]

private theorem hasSinkWalk_of_mem_tests_toNBP [Fintype α] :
    ∀ {n : ℕ} (Q : Nodes ι α n) (v : Fin n) {l : List (ι × α)},
      l ∈ Q.toNBP.tests v.succ → Nodes.HasSinkWalk Q v l
  | 0, .empty, v, _, _ => v.elim0
  | n + 1, .node Q step, v, l, hl => by
      induction v using Fin.lastCases with
      | last =>
        have hlast : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext (by simp)
        rw [Nodes.toNBP, hlast, NBP.tests_node_last, List.mem_flatMap] at hl
        obtain ⟨w, hw, hlw⟩ := hl
        cases step with
        | sink b =>
          cases b
          · simp [Step.wires] at hw
          · simp only [Step.wires, List.mem_singleton] at hw
            subst hw
            simpa [Option.toList, tests_toNBP_zero Q, Nodes.HasSinkWalk] using hlw
        | branch i next =>
          simp only [Step.wires, List.mem_map] at hw
          obtain ⟨a, _, rfl⟩ := hw
          simp only [Option.toList, List.singleton_append, List.mem_map] at hlw
          obtain ⟨l', hl', rfl⟩ := hlw
          simp only [Nodes.HasSinkWalk, Fin.lastCases_last]
          exact ⟨a, l', rfl, hasSinkWalk_of_mem_tests_toNBP Q (next a) hl'⟩
      | cast u =>
        rw [Nodes.toNBP, Fin.succ_castSucc, NBP.tests_node_castSucc] at hl
        cases step <;>
          simp only [Nodes.HasSinkWalk, Fin.lastCases_castSucc] <;>
          exact hasSinkWalk_of_mem_tests_toNBP Q u hl

/-- Every accepting walk in `P.toNBP` is a syntactic sink walk of `P`, so `P.IsReadK k` implies
`P.toNBP.IsReadK k` (the converse fails because `P.toNBP` drops `.sink false` walks). -/
theorem IsReadK.toNBP [Fintype α] [DecidableEq ι] {k : ℕ} {P : BranchingProgram ι α}
    (h : P.IsReadK k) : P.toNBP.IsReadK k := by
  intro l hl
  simp only [BranchingProgram.toNBP, NBP.routes, List.flatMap_singleton, Option.toList,
    List.nil_append, List.map_id'] at hl
  exact h l (hasSinkWalk_of_mem_tests_toNBP P.nodes P.start hl)

/-- The wire count of `Nodes.toNBP` is at most `(|α| + 1) * n`. -/
theorem Nodes.wireCount_toNBP_le_card_add_one [Fintype α] :
    ∀ {n : ℕ} (P : Nodes ι α n), P.toNBP.wireCount ≤ (Fintype.card α + 1) * n
  | _, .empty => Nat.zero_le _
  | _, .node P step => by
    rw [toNBP, NBP.wireCount, Nat.mul_succ]
    refine Nat.add_le_add (wireCount_toNBP_le_card_add_one P) ?_
    cases step with
    | sink b => cases b <;> simp [Step.wires]
    | branch i next => simp [Step.wires]

/-- The wire count of `P.toNBP` is at most `(|α| + 1) * P.size + 1`. -/
theorem wireCount_toNBP_le_card_add_one [Fintype α] (P : BranchingProgram ι α) :
    P.toNBP.wireCount ≤ (Fintype.card α + 1) * P.size + 1 := by
  simpa [toNBP, NBP.wireCount] using
    Nat.add_le_add_right (Nodes.wireCount_toNBP_le_card_add_one P.nodes) 1

/-- `P.toNBP` accepts `x` if and only if `P.eval x = true`. -/
theorem accepts_toNBP_iff [Fintype α] [DecidableEq α] (P : BranchingProgram ι α) (x : ι → α) :
    P.toNBP.Accepts x ↔ P.eval x = true := by
  rw [NBP.Accepts, pathCount_toNBP]
  cases P.eval x <;> simp

end BranchingProgram

end Cslib.BranchingPrograms
