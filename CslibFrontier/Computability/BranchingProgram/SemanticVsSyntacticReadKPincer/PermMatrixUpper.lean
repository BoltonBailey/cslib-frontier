/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.TimeSpace
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.SemanticReadK
import Mathlib.Tactic.Ring

/-!
# Permutation-Matrix Predicate and Oblivious Read-`2` Upper Bound

Defines the row-major `n × n` permutation-matrix predicate `isPermMatrix n` on `Fin (n * n) → Bool`
together with its linear-size (`≤ 4 * n ^ 2 + 2`), oblivious (`2 * n ^ 2` steps) syntactic read-`2`
deterministic branching program upper bound `exists_oblivious_readTwo_bp_isPermMatrix`.

## Main definitions

* `Cslib.BranchingPrograms.isPermMatrix`: computable Boolean predicate recognizing `n × n`
  permutation matrices in row-major encoding on `Fin (n * n)`.
* `Cslib.BranchingPrograms.pmCell`: row-major cell index `i * n + j` in `Fin (n * n)`.

## Main results

* `Cslib.BranchingPrograms.exists_oblivious_readTwo_bp_isPermMatrix`: linear-size oblivious
  syntactic read-`2` deterministic branching program computing `isPermMatrix n`.

## Implementation notes

* `isPermMatrix` is defined directly by elementary `ℕ` arithmetic and `List.finRange` operations so
  it remains completely axiom-free (`#print axioms isPermMatrix` is empty).
* For `n = m + 1`, the oblivious read-`2` program compiles a two-pass width-`2` ranked graph
  (`permScanGraph m`) via `exists_compiled_scheduled_graph` along the deterministic row-then-column
  schedule `permScanSched m`: pass `false` scans rows left-to-right and pass `true` scans columns
  top-to-bottom, visiting each cell twice to yield syntactic `IsReadK 2`, `RunsInTime`, and
  `IsOblivious` simultaneously.
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Row-major matrix indexing and `isPermMatrix` -/

/-- Boolean predicate recognizing `n × n` permutation matrices in row-major encoding on
`Fin (n * n)`: every row and every column contains a unique `true` entry. -/
@[expose]
def isPermMatrix (n : ℕ) (x : Fin (n * n) → Bool) : Bool :=
  let cell (i j : Fin n) : Fin (n * n) :=
    ⟨i.val * n + j.val,
      lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (i.val * n))
        ((Nat.succ_mul i.val n).symm ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt))⟩
  (List.finRange n).all (fun i => ((List.finRange n).countP fun j => x (cell i j)) == 1) &&
  (List.finRange n).all (fun j => ((List.finRange n).countP fun i => x (cell i j)) == 1)

/-- Row-major flat coordinate `i * n + j` in `Fin (n * n)` for an `n × n` matrix entry `(i, j)`. -/
@[expose]
def pmCell (n : ℕ) (i j : Fin n) : Fin (n * n) :=
  ⟨i.val * n + j.val,
    lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (i.val * n))
      ((Nat.succ_mul i.val n).symm ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt))⟩

/-- Dividing the row-major cell index `pmCell n i j` by `n` recovers the row index `i`. -/
theorem pmCell_val_div {n : ℕ} (i j : Fin n) : (pmCell n i j).val / n = i.val := by
  simp [pmCell, Nat.mul_comm i.val n, Nat.mul_add_div (Nat.zero_lt_of_lt i.isLt),
    Nat.div_eq_of_lt j.isLt]

/-- Taking the row-major cell index `pmCell n i j` modulo `n` recovers the column index `j`. -/
theorem pmCell_val_mod {n : ℕ} (i j : Fin n) : (pmCell n i j).val % n = j.val := by
  simp [pmCell, Nat.mul_comm i.val n, Nat.mod_eq_of_lt j.isLt]

/-- Row-major cell indexing `pmCell n` is injective in `(i, j)`. -/
theorem pmCell_injective (n : ℕ) (i₁ j₁ i₂ j₂ : Fin n)
    (h : pmCell n i₁ j₁ = pmCell n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨Fin.ext (by rw [← pmCell_val_div i₁ j₁, h, pmCell_val_div]),
   Fin.ext (by rw [← pmCell_val_mod i₁ j₁, h, pmCell_val_mod])⟩

/-- Stepwise recurrence for counting `true` entries in `(List.finRange n).drop k` when tracking a
one-bit `seen` flag for uniqueness (`countP = 1`). -/
theorem countP_drop_finRange_eq_one_iff (n : ℕ) (f : Fin n → Bool) :
    ∀ (k : ℕ) (seen : Bool),
      (if seen then ((List.finRange n).drop k).countP f = 0
       else ((List.finRange n).drop k).countP f = 1) ↔
      (if hlt : k < n then
        match f ⟨k, hlt⟩, seen with
        | true, true => False
        | true, false => ((List.finRange n).drop (k + 1)).countP f = 0
        | false, true => ((List.finRange n).drop (k + 1)).countP f = 0
        | false, false => ((List.finRange n).drop (k + 1)).countP f = 1
       else seen = true) := by
  intro k seen
  by_cases hlt : k < n
  · rw [List.drop_eq_getElem_cons (by simp [hlt])]
    simp only [hlt, ↓reduceDIte, List.countP_cons, List.getElem_finRange, Fin.cast_mk]
    cases f ⟨k, hlt⟩ <;> cases seen <;> simp
  · rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hlt)]
    simp only [hlt, ↓reduceDIte, List.countP_nil]
    cases seen <;> simp

/-! ### Scheduled-graph compiler and two-pass oblivious width-`2` scan graph -/

section PermScanGraph

/-- Compile a finite ranked graph whose active states advance along a fixed schedule `sched`
with arbitrary early sinks into a syntactically read-`k`, `T`-time, oblivious branching program
preserving node count, start node, and transitions. -/
private theorem exists_compiled_scheduled_graph {ι α Node : Type*} [Fintype Node] [DecidableEq ι]
    (G : BranchingProgram.Graph ι α Node) {T k : ℕ} (sched : Fin T → ι)
    (active : ℕ → Node → Prop)
    (hsched : ∀ i, #{s : Fin T | sched s = i} ≤ k)
    (hstart : active 0 G.start ∨ ∃ b, G.node G.start = .sink b)
    (hstep : ∀ t v, active t v →
      ∃ (ht : t < T) (next : α → Node),
        G.node v = .branch (sched ⟨t, ht⟩) next ∧
        ∀ a, active (t + 1) (next a) ∨ ∃ b, G.node (next a) = .sink b) :
    ∃ (P : BranchingProgram ι α) (idx : Node ≃ Fin P.size),
      P.size = Fintype.card Node ∧ P.start = idx G.start ∧
      (∀ {v b}, G.node v = .sink b → P.stepOf (idx v) = .sink b) ∧
      (∀ {v i next}, G.node v = .branch i next →
        P.stepOf (idx v) = .branch i fun a => idx (next a)) ∧
      P.IsReadK k ∧ P.RunsInTime T ∧ P.IsOblivious T := by
  obtain ⟨P, idx, hs, hsink, hbranch⟩ := G.exists_branchingProgram_stepOf
  let rem (t : ℕ) (c : ι) : Finset (Fin T) := univ.filter fun s => t ≤ s.val ∧ sched s = c
  -- Step 1: every sink walk from an active state at step `t` has length `≤ T - t` and queries
  -- each coordinate at most as often as it remains in `sched[t..T-1]`.
  have hwalk (l : List (ι × α)) : ∀ (t : ℕ) (v : Node),
      (active t v ∨ ∃ b, G.node v = .sink b) →
      BranchingProgram.Nodes.HasSinkWalk P.nodes (idx v) l →
      l.length ≤ T - t ∧ ∀ c, (l.map Prod.fst).count c ≤ #(rem t c) := by
    induction l with
    | nil => simp
    | cons z l ih =>
      rintro t v (ha | ⟨b, hb⟩) hl
      · obtain ⟨ht, next, he, hgo⟩ := hstep t v ha
        rw [BranchingProgram.Nodes.hasSinkWalk_iff_stepOf,
          show P.nodes.stepOf (idx v) = _ from hbranch he] at hl
        obtain ⟨a, l', hz, hw'⟩ := hl
        cases hz
        obtain ⟨hlen, hc⟩ := ih _ _ (hgo a) hw'
        refine ⟨?_, fun c => ?_⟩
        · rw [List.length_cons]
          omega
        have hsub : rem (t + 1) c ⊆ rem t c := fun _ hs' => by
          simp only [rem, mem_filter, mem_univ, true_and] at hs' ⊢
          exact ⟨by omega, hs'.2⟩
        rw [List.map_cons, List.count_cons]
        by_cases heq : sched ⟨t, ht⟩ = c
        · have hlt := (Finset.card_le_card
            (Finset.subset_erase (a := ⟨t, ht⟩).mpr ⟨hsub, by simp [rem]⟩)).trans_lt
            (Finset.card_erase_lt_of_mem (by simp [rem, heq]))
          simp only [beq_iff_eq.mpr heq, ↓reduceIte]
          exact Nat.succ_le_of_lt ((hc c).trans_lt hlt)
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, add_zero]
          exact (hc c).trans (Finset.card_le_card hsub)
      · rw [BranchingProgram.Nodes.hasSinkWalk_iff_stepOf,
          show P.nodes.stepOf (idx v) = _ from hsink hb] at hl
        cases hl
  have hroot (l : List (ι × α)) (hl : P.HasSinkWalk l) := hwalk l 0 G.start hstart (hs ▸ hl)
  -- Step 2: after `j` steps from `P.start`, the execution is either active at `j` or at a sink.
  have hiter (x : ι → α) (j : ℕ) : ∃ v, P.iterStep x j P.start = idx v ∧
      (active j v ∨ ∃ b, G.node v = .sink b) := by
    induction j with
    | zero => exact ⟨G.start, hs, hstart⟩
    | succ j ih =>
      obtain ⟨v, hv, ha | ⟨b, hb⟩⟩ := ih
      · obtain ⟨_, go, hg, hgo⟩ := hstep j v ha
        exact ⟨go (x _), by
          rw [BranchingProgram.iterStep_add, BranchingProgram.iterStep_succ,
            BranchingProgram.iterStep_zero, hv, BranchingProgram.oneStep, hbranch hg], hgo _⟩
      · exact ⟨v, by
          rw [BranchingProgram.iterStep_add, BranchingProgram.iterStep_succ,
            BranchingProgram.iterStep_zero, hv, BranchingProgram.oneStep, hsink hb], .inr ⟨b, hb⟩⟩
  refine ⟨P, idx, by simpa using (Fintype.card_congr idx).symm, hs, hsink, hbranch,
    fun l hl c => ((hroot l hl).2 c).trans (by simpa [rem] using hsched c),
    fun x => by
      simpa [← P.length_queryTrace, BranchingProgram.queryTrace] using
        (hroot _ (BranchingProgram.Nodes.hasSinkWalk_queryTrace x P.nodes P.start)).1,
    sched, fun x t ht i next he => ?_⟩
  obtain ⟨v, hv, ha | ⟨b, hb⟩⟩ := hiter x t
  · obtain ⟨_, go, hg, _⟩ := hstep t v ha
    rw [hv, hbranch hg] at he
    exact (BranchingProgram.Step.branch.inj he).1.symm
  · rw [hv, hsink hb] at he
    cases he

private abbrev PermScanNode (m : ℕ) :=
  Bool ⊕ (Bool × Fin (m + 1) × Fin (m + 1) × Bool)

private def permScanCoord (m : ℕ) (pass : Bool) (outer inner : Fin (m + 1)) :
    Fin ((m + 1) * (m + 1)) :=
  if pass then pmCell (m + 1) inner outer else pmCell (m + 1) outer inner

private def permScanStepNum (m : ℕ) (pass : Bool) (outer inner : Fin (m + 1)) : ℕ :=
  (if pass then (m + 1) * (m + 1) else 0) + outer.val * (m + 1) + inner.val

private theorem permScanStepNum_lt (m : ℕ) (pass : Bool) (outer inner : Fin (m + 1)) :
    permScanStepNum m pass outer inner < 2 * (m + 1) ^ 2 := by
  dsimp only [permScanStepNum]
  have h1 : outer.val * (m + 1) + inner.val < (m + 1) * (m + 1) := (pmCell (m + 1) outer inner).isLt
  have hsq : (m + 1) ^ 2 = (m + 1) * (m + 1) := sq (m + 1)
  cases pass <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private def permScanRank (m : ℕ) : PermScanNode m → ℕ
  | .inl _ => 0
  | .inr (pass, outer, inner, _) => 2 * (m + 1) ^ 2 - permScanStepNum m pass outer inner

private def permScanNext (m : ℕ) (pass : Bool) (outer inner : Fin (m + 1))
    (seen b : Bool) : PermScanNode m :=
  if seen && b then .inl false
  else
    let seen' := seen || b
    if hi : inner.val + 1 < m + 1 then
      .inr (pass, outer, ⟨inner.val + 1, hi⟩, seen')
    else if !seen' then .inl false
    else if ho : outer.val + 1 < m + 1 then
      .inr (pass, ⟨outer.val + 1, ho⟩, ⟨0, Nat.succ_pos m⟩, false)
    else if !pass then
      .inr (true, ⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos m⟩, false)
    else .inl true

private theorem permScanNext_cases (m : ℕ) (pass : Bool) (outer inner : Fin (m + 1))
    (seen a : Bool) :
    (∃ b, permScanNext m pass outer inner seen a = .inl b) ∨
    (∃ pass' outer' inner' seen',
      permScanNext m pass outer inner seen a = .inr (pass', outer', inner', seen') ∧
      permScanStepNum m pass' outer' inner' = permScanStepNum m pass outer inner + 1) := by
  dsimp only [permScanNext]
  split_ifs with h1 hi h2 ho h3
  · exact .inl ⟨false, rfl⟩
  · exact .inr ⟨pass, outer, ⟨inner.val + 1, hi⟩, seen || a, rfl, by
      cases pass <;> simp only [permScanStepNum, Bool.false_eq_true, ↓reduceIte, zero_add] <;>
        omega⟩
  · exact .inl ⟨false, rfl⟩
  · refine .inr ⟨pass, ⟨outer.val + 1, ho⟩, ⟨0, Nat.succ_pos m⟩, false, rfl, ?_⟩
    have : (outer.val + 1) * (m + 1) = outer.val * (m + 1) + (m + 1) :=
      Nat.succ_mul outer.val (m + 1)
    cases pass <;> simp only [permScanStepNum, Bool.false_eq_true, ↓reduceIte, zero_add] <;> omega
  · cases pass
    · refine .inr ⟨true, ⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos m⟩, false, rfl, ?_⟩
      have hmul : outer.val * (m + 1) + (m + 1) = (m + 1) * (m + 1) := by
        rw [show outer.val = m by omega]
        exact (Nat.succ_mul m (m + 1)).symm
      simp only [permScanStepNum, Bool.false_eq_true, ↓reduceIte, zero_add, zero_mul, add_zero]
      omega
    · simp at h3
  · exact .inl ⟨true, rfl⟩

private theorem permScanRank_next_lt (m : ℕ) (pass : Bool) (outer inner : Fin (m + 1))
    (seen a : Bool) :
    permScanRank m (permScanNext m pass outer inner seen a) <
      permScanRank m (.inr (pass, outer, inner, seen)) := by
  have hlt := permScanStepNum_lt m pass outer inner
  rcases permScanNext_cases m pass outer inner seen a with ⟨b, hb⟩ | ⟨_, _, _, _, hst, hinc⟩
  · simp only [hb, permScanRank]
    omega
  · simp only [hst, permScanRank, hinc]
    omega

private def permScanGraph (m : ℕ) :
    BranchingProgram.Graph (Fin ((m + 1) * (m + 1))) Bool (PermScanNode m) where
  start := .inr (false, ⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos m⟩, false)
  node v :=
    match v with
    | .inl b => .sink b
    | .inr (pass, outer, inner, seen) =>
      .branch (permScanCoord m pass outer inner) (permScanNext m pass outer inner seen)
  rank := permScanRank m
  rank_lt v i next a hv := by
    cases v with
    | inl b => simp at hv
    | inr st =>
      rcases st with ⟨pass, outer, inner, seen⟩
      cases hv
      exact permScanRank_next_lt m pass outer inner seen a

private def permScanSched (m : ℕ) (s : Fin (2 * (m + 1) ^ 2)) : Fin ((m + 1) * (m + 1)) :=
  if h : s.val < (m + 1) * (m + 1) then ⟨s.val, h⟩
  else
    let r := s.val - (m + 1) * (m + 1)
    pmCell (m + 1) ⟨r % (m + 1), Nat.mod_lt r (Nat.succ_pos m)⟩
      ⟨r / (m + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr (by
        have h1 : s.val < 2 * (m + 1) ^ 2 := s.isLt
        have hsq : (m + 1) ^ 2 = (m + 1) * (m + 1) := sq (m + 1)
        have hnm : (m + 1) * m.succ = (m + 1) * (m + 1) := rfl
        dsimp only [r]
        omega)⟩

private theorem permScanSched_count_le (m : ℕ) (c : Fin ((m + 1) * (m + 1))) :
    #{s : Fin (2 * (m + 1) ^ 2) | permScanSched m s = c} ≤ 2 := by
  refine (Finset.card_le_card_of_injOn (fun s => decide (s.val < (m + 1) * (m + 1)))
    (fun _ _ => Finset.mem_univ _) fun s₁ hs₁ s₂ hs₂ hdec => ?_).trans
    (by rw [Finset.card_univ, Fintype.card_bool])
  have heq : permScanSched m s₁ = permScanSched m s₂ :=
    (Finset.mem_filter.mp hs₁).2.trans (Finset.mem_filter.mp hs₂).2.symm
  by_cases h₁ : s₁.val < (m + 1) * (m + 1)
  · have h₂ : s₂.val < (m + 1) * (m + 1) :=
      of_decide_eq_true (hdec.symm.trans (decide_eq_true h₁))
    simp only [permScanSched, h₁, h₂, ↓reduceDIte, Fin.mk.injEq] at heq
    exact Fin.ext heq
  · have h₂ : ¬ s₂.val < (m + 1) * (m + 1) :=
      fun h => h₁ (of_decide_eq_true (hdec.trans (decide_eq_true h)))
    simp only [permScanSched, h₁, h₂, ↓reduceDIte] at heq
    obtain ⟨hmod, hdiv⟩ := pmCell_injective (m + 1) _ _ _ _ heq
    simp only [Fin.mk.injEq] at hmod hdiv
    have hsub : s₁.val - (m + 1) * (m + 1) = s₂.val - (m + 1) * (m + 1) := by
      rw [← Nat.div_add_mod (s₁.val - (m + 1) * (m + 1)) (m + 1), hdiv, hmod, Nat.div_add_mod]
    exact Fin.ext (by omega)

private theorem permScanCoord_eq_sched (m : ℕ) (pass : Bool) (outer inner : Fin (m + 1)) :
    permScanCoord m pass outer inner =
      permScanSched m
        ⟨permScanStepNum m pass outer inner, permScanStepNum_lt m pass outer inner⟩ := by
  cases pass
  · have hlt : outer.val * (m + 1) + inner.val < (m + 1) * (m + 1) :=
      (pmCell (m + 1) outer inner).isLt
    simp only [permScanSched, permScanCoord, permScanStepNum, pmCell, Bool.false_eq_true,
      ↓reduceIte, zero_add, hlt, ↓reduceDIte]
  · have hge : ¬ permScanStepNum m true outer inner < (m + 1) * (m + 1) := by
      simp only [permScanStepNum, ↓reduceIte]
      omega
    have hr : permScanStepNum m true outer inner - (m + 1) * (m + 1) =
        (pmCell (m + 1) outer inner).val := by
      simp only [permScanStepNum, pmCell, ↓reduceIte]
      omega
    simp only [permScanSched, hge, ↓reduceDIte, permScanCoord, ↓reduceIte, hr, pmCell_val_mod,
      pmCell_val_div]

private def permScanLine (m : ℕ) (x : Fin ((m + 1) * (m + 1)) → Bool) (p : Bool)
    (o j : Fin (m + 1)) : Bool :=
  if p then x (pmCell (m + 1) j o) else x (pmCell (m + 1) o j)

private def permScanRestOuters (m : ℕ) (x : Fin ((m + 1) * (m + 1)) → Bool) (p : Bool)
    (o0 : ℕ) : Prop :=
  ∀ o : Fin (m + 1), o0 ≤ o.val → (List.finRange (m + 1)).countP (permScanLine m x p o) = 1

private theorem permScanRestOuters_step (m : ℕ) (x : Fin ((m + 1) * (m + 1)) → Bool) (p : Bool)
    (k : ℕ) (hk : k < m + 1) :
    permScanRestOuters m x p k ↔
      (List.finRange (m + 1)).countP (permScanLine m x p ⟨k, hk⟩) = 1 ∧
        permScanRestOuters m x p (k + 1) :=
  ⟨fun h => ⟨h ⟨k, hk⟩ le_rfl, fun o ho => h o (by omega)⟩,
    fun ⟨h1, h2⟩ o ho =>
      if heq : o.val = k then (Fin.ext heq : o = ⟨k, hk⟩) ▸ h1 else h2 o (by omega)⟩

/-- Evaluation invariant for a compiled `permScanGraph`: from state `(pass, outer, inner, seen)`,
the program accepts iff the remaining tail of line `outer` plus `seen` totals `1`, all subsequent
lines of `pass` have count `1`, and (if in pass `false`) all lines of pass `true` have count `1`. -/
private def permScanEvalSpec (m : ℕ) (x : Fin ((m + 1) * (m + 1)) → Bool) :
    PermScanNode m → Prop
  | .inl b => b = true
  | .inr (pass, outer, inner, seen) =>
    ((List.finRange (m + 1)).drop inner.val).countP (permScanLine m x pass outer) + seen.toNat = 1 ∧
    permScanRestOuters m x pass (outer.val + 1) ∧
    (pass = false → permScanRestOuters m x true 0)

private theorem permScanGraph_eval (m : ℕ)
    (Q : BranchingProgram (Fin ((m + 1) * (m + 1))) Bool)
    (idx : PermScanNode m ≃ Fin Q.size)
    (hQsink : ∀ {v b}, (permScanGraph m).node v = .sink b → Q.stepOf (idx v) = .sink b)
    (hQbranch : ∀ {v i next}, (permScanGraph m).node v = .branch i next →
      Q.stepOf (idx v) = .branch i fun a => idx (next a))
    (x : Fin ((m + 1) * (m + 1)) → Bool) :
    ∀ (r : ℕ) (v : PermScanNode m), permScanRank m v = r →
      (Q.nodes.eval x (idx v) = true ↔ permScanEvalSpec m x v) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rintro (_ | ⟨pass, outer, inner, seen⟩) hr
    · rw [BranchingProgram.Nodes.eval_eq_of_stepOf_sink Q.nodes x (hQsink rfl)]
      rfl
    · rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch Q.nodes x (hQbranch rfl),
        ih _ (hr ▸ permScanRank_next_lt m pass outer inner seen _) _ rfl]
      set b := x (permScanCoord m pass outer inner)
      have hb_eq : permScanLine m x pass outer inner = b := by cases pass <;> rfl
      have hdrop : ((List.finRange (m + 1)).drop inner.val).countP (permScanLine m x pass outer) =
          ((List.finRange (m + 1)).drop (inner.val + 1)).countP (permScanLine m x pass outer) +
            b.toNat := by
        rw [List.drop_eq_getElem_cons (by simp [inner.isLt]), List.countP_cons]
        simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, hb_eq]
        cases b <;> rfl
      have htail_end : ¬ inner.val + 1 < m + 1 → ¬ (seen && b) = true →
          (((List.finRange (m + 1)).drop inner.val).countP (permScanLine m x pass outer) +
              seen.toNat = 1 ↔ (seen || b) = true) := fun hni hnsb => by
        rw [hdrop, List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hni), List.countP_nil]
        cases seen <;> cases hb : b <;> rw [hb] at hnsb <;>
          first | exact absurd rfl hnsb | decide
      dsimp only [permScanNext, permScanEvalSpec]
      split_ifs with h1 hi h2 ho h3
      · obtain ⟨rfl, hb⟩ := Bool.and_eq_true_iff.mp h1
        simp only [Bool.false_eq_true, false_iff]
        intro ⟨h, _⟩
        rw [hdrop, hb] at h
        simp only [Bool.toNat_true] at h
        omega
      · refine and_congr_left fun _ => ?_
        rw [hdrop]
        cases seen <;> cases hb : b <;> rw [hb] at h1 <;>
          first
          | exact absurd rfl h1
          | simp only [Bool.or_false, Bool.false_or, Bool.toNat_false, Bool.toNat_true, add_zero]
      · simp only [Bool.not_eq_true'] at h2
        simp only [htail_end hi h1, h2, Bool.false_eq_true, false_and]
      · simp only [Bool.not_eq_true', Bool.not_eq_false] at h2
        simp only [htail_end hi h1, h2, true_and, List.drop_zero, Bool.toNat_false, add_zero,
          permScanRestOuters_step m x pass (outer.val + 1) ho, and_assoc]
      · simp only [Bool.not_eq_true', Bool.not_eq_false] at h2 h3
        subst h3
        have hvac : permScanRestOuters m x false (outer.val + 1) :=
          fun o hle => absurd (lt_of_le_of_lt hle o.isLt) ho
        simp only [htail_end hi h1, h2, hvac, true_and, true_implies, List.drop_zero,
          Bool.toNat_false, add_zero, Bool.true_eq_false, false_implies, and_true,
          permScanRestOuters_step m x true 0 (Nat.succ_pos m)]
      · simp only [Bool.not_eq_true', Bool.not_eq_false] at h2 h3
        subst h3
        have hvac : permScanRestOuters m x true (outer.val + 1) :=
          fun o hle => absurd (lt_of_le_of_lt hle o.isLt) ho
        simp only [htail_end hi h1, h2, hvac, true_and, Bool.true_eq_false, false_implies]

end PermScanGraph

/-- **Linear-size oblivious syntactic read-`2` upper bound for `isPermMatrix n`**: row-major then
column-major width-`2` verification computes `isPermMatrix n` in size `≤ 4 * n ^ 2 + 2` and
oblivious time `≤ 2 * n ^ 2` while querying every entry at most twice syntactically. -/
theorem exists_oblivious_readTwo_bp_isPermMatrix (n : ℕ) :
    ∃ Q : BranchingProgram (Fin (n * n)) Bool,
      Q.IsReadK 2 ∧ Q.IsSemanticReadK 2 ∧
      Q.RunsInTime (2 * n ^ 2) ∧ Q.IsOblivious (2 * n ^ 2) ∧
      Q.size ≤ 4 * n ^ 2 + 2 ∧
      ∀ x : Fin (n * n) → Bool, Q.eval x = isPermMatrix n x := by
  cases n with
  | zero =>
    refine ⟨BranchingProgram.const (Fin 0) Bool true, fun _ _ i => i.elim0, fun _ i => i.elim0,
      fun _ => le_rfl, ⟨Fin.elim0, fun _ _ ht => absurd ht (Nat.not_lt_zero _)⟩, by decide,
      fun _ => rfl⟩
  | succ m =>
    -- Compile `permScanGraph m` along `permScanSched m` for read-`2`, time, and obliviousness.
    let active (t : ℕ) (v : PermScanNode m) : Prop := ∃ pass outer inner seen,
      v = .inr (pass, outer, inner, seen) ∧ permScanStepNum m pass outer inner = t
    have hstep : ∀ t v, active t v →
        ∃ (ht : t < 2 * (m + 1) ^ 2) (next : Bool → PermScanNode m),
          (permScanGraph m).node v = .branch (permScanSched m ⟨t, ht⟩) next ∧
          ∀ a, active (t + 1) (next a) ∨ ∃ b, (permScanGraph m).node (next a) = .sink b := by
      rintro t v ⟨pass, outer, inner, seen, rfl, rfl⟩
      refine ⟨permScanStepNum_lt m pass outer inner, permScanNext m pass outer inner seen,
        congrArg (fun c => BranchingProgram.Step.branch c _)
          (permScanCoord_eq_sched m pass outer inner),
        fun a => ?_⟩
      rcases permScanNext_cases m pass outer inner seen a with ⟨b, hb⟩ | ⟨p', o', i', s', hst, hinc⟩
      · exact .inr ⟨b, by simp only [permScanGraph, hb]⟩
      · exact .inl ⟨p', o', i', s', hst, by omega⟩
    obtain ⟨Q, idx, hQsz, hQstart, hQsink, hQbranch, hread2, htime, hobl⟩ :=
      exists_compiled_scheduled_graph (permScanGraph m) (permScanSched m) active
        (permScanSched_count_le m)
        (.inl ⟨false, ⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos m⟩, false, rfl, by
          simp [permScanStepNum]⟩) hstep
    have hcard : Q.size = 4 * (m + 1) ^ 2 + 2 := by
      rw [hQsz]
      simp only [PermScanNode, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin]
      ring
    -- Evaluation correctness at the start node.
    refine ⟨Q, hread2, hread2.isSemanticReadK, htime, hobl, hcard.le, fun x => ?_⟩
    rw [Bool.eq_iff_iff, BranchingProgram.eval, hQstart,
      permScanGraph_eval m Q idx hQsink hQbranch x _ _ rfl]
    dsimp only [permScanGraph, permScanEvalSpec]
    simp only [List.drop_zero, Bool.toNat_false, add_zero, true_implies]
    rw [← and_assoc, ← permScanRestOuters_step m x false 0 (Nat.succ_pos m)]
    simp only [permScanRestOuters, isPermMatrix, Nat.zero_le, true_implies, Bool.and_eq_true,
      List.all_eq_true, List.mem_finRange, beq_iff_eq]
    rfl

end Cslib.BranchingPrograms
