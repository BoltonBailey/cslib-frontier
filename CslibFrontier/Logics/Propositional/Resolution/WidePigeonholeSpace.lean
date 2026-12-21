/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Pigeonhole
public import CslibFrontier.Logics.Propositional.Resolution.Space
import CslibFrontier.Computability.Circuit.BipartiteMatching
import CslibFrontier.Logics.Propositional.Resolution.TreeLikeSpace

/-!
# Clause space of the wide pigeonhole formula

**Torán's pigeonhole space bound**: the wide pigeonhole formula `PHP^m_n`
(`Cslib.Logic.PL.CNF.pigeonhole`) with `n ≥ 1` holes needs clause space `n + 2`, and it is
refutable in this space when `m > n`, whatever the number `m` of pigeons:

* `Cslib.Logic.PL.CNF.add_two_le_of_refutableInSpace_pigeonhole`: for `0 < n`, a refutation in
  clause space `s` has `n + 2 ≤ s`;
* `Cslib.Logic.PL.CNF.refutableInSpace_pigeonhole`: for `n < m`, `PHP^m_n` is refutable in clause
  space `n + 2`;
* `Cslib.Logic.PL.CNF.refutableInSpace_pigeonhole_iff`: for `0 < n < m`, `PHP^m_n` is refutable
  in clause space `s` exactly when `n + 2 ≤ s`.

The clauses of `PHP^m_n` have width `n`, so the Atserias–Dalmau inequality
(`Cslib.Logic.PL.CNF.RefutableInSpace.add_four_le`) gives nothing here. It gives the bound for the
`3`-CNF encoding instead (`Cslib.Logic.PL.CNF.le_of_refutableInSpace_pigeonholeExt`). With no
holes, `PHP^m_0` contains the empty clause for `m ≥ 1` and is refutable in clause space `1`.

**Source and convention.** Torán's survey [Torán, Section 4][Toran2004] states that the
pigeonhole formulas with `m > n` have resolution space exactly `n + 1`, independently of the number
of pigeons. It credits this to Torán's paper *Lower bounds for the space used in resolution* (CSL
1999), which was not inspected for this formalization; the proofs below are a reconstruction and
are not claimed to follow it. The survey's numbers are those of a pebble game that may shift a
pebble from a premise to the resolvent [Torán, Definition 7 and Lemma 8][Toran2004].
Configurations here (`Cslib.Logic.PL.CNF.configLTS`, following the survey's Definition 2) keep
both premises while they add the resolvent, which costs at most one extra clause (see
`CslibFrontier.Logics.Propositional.Resolution.TreeLikeSpace`). Both bounds below are proved
directly
for `configLTS`: Torán's shift-game value `n + 1` is attained here with one extra clause, `n + 2`.

**Lower bound.** A partial matching of pigeons to holes *implies* a clause if every matching
containing it satisfies the clause, reading a matching as the assignment that is `true` exactly
on its pairs. Every matching implies the hole clauses; a matching containing a pair of pigeon `i`
implies the pigeon clause of `i`; implication is closed under resolution; and no matching implies
the empty clause. A clause implied by a matching is implied by at most one of its pairs, so the
clauses of a configuration of `k` clauses implied by a matching are implied by at most `k` of its
pairs. In a refutation in clause space at most `n + 1`, every configuration is implied by a
matching except perhaps for one pigeon clause. When a configuration of at most `n` clauses grows,
the exceptional pigeon clause is first sent to a hole left free by the at most `n - 1` pairs
implying the rest; a configuration of `n + 1` clauses can only shrink. So the empty clause never
appears.

**Upper bound.** A DPLL tree queries pigeon `i` in each free hole `h` in turn. If `i` is in no
free hole, the pigeon clause of `i` is falsified. If `i` is in `h`, it queries the later pigeons in
`h`, reaching a falsified hole clause if one of them is there, and otherwise continues with the
next pigeon and the free holes other than `h`. By induction on the number of free holes, the tree
has Ehrenfeucht–Haussler rank at most `n`, so it gives clause space `n + 2`
(`Cslib.DecisionTree.FindsFalsifiedClause.refutableInSpace`).

## Main results

* `Cslib.Logic.PL.CNF.add_two_le_of_refutableInSpace_pigeonhole`: the lower bound `n + 2`.
* `Cslib.Logic.PL.CNF.refutableInSpace_pigeonhole`: the upper bound `n + 2`.
* `Cslib.Logic.PL.CNF.refutableInSpace_pigeonhole_iff`: the exact clause space.

## References

* [J. Torán, *Space and width in propositional resolution*][Toran2004]
-/

public section

namespace Cslib.Logic.PL

open Finset

namespace WidePigeonhole

open Cslib.Circuits.BipartiteMatching (IsMatching)

variable {m n : ℕ}

/-! ### Implication by partial matchings

A partial matching of pigeons to holes is a matching `Cslib.Circuits.BipartiteMatching.IsMatching`
of the complete bipartite graph on pigeons and holes. -/

/-- `α` implies `c` if every matching containing `α`, read as an assignment, satisfies `c`. -/
private def MatchImplies (α : Finset (Fin m × Fin n)) (c : Clause (Fin m × Fin n)) : Prop :=
  ∀ β : Finset (Fin m × Fin n), IsMatching β → α ⊆ β → c.eval (fun x => decide (x ∈ β)) = true

private theorem MatchImplies.mono {α β : Finset (Fin m × Fin n)} {c : Clause (Fin m × Fin n)}
    (h : MatchImplies α c) (hαβ : α ⊆ β) : MatchImplies β c :=
  fun γ hγ hβγ => h γ hγ (hαβ.trans hβγ)

/-- **Locality**: a clause implied by a matching is implied by at most one of its pairs. Otherwise
the empty set and each pair have a matching extension falsifying the clause; then the matching
together with the variables of the negative literals is a matching extension falsifying it. -/
private theorem MatchImplies.exists_card_le_one {α : Finset (Fin m × Fin n)}
    {c : Clause (Fin m × Fin n)} (hα : IsMatching α) (h : MatchImplies α c) :
    ∃ e ⊆ α, #e ≤ 1 ∧ MatchImplies e c := by
  by_contra! hne
  obtain ⟨β₀, hβ₀, hc₀⟩ := by simpa [MatchImplies] using hne ∅ (empty_subset _) (by simp)
  choose! β hβ hxβ hcβ using fun x (hx : x ∈ α) => by
    simpa [MatchImplies] using hne {x} (singleton_subset_iff.2 hx) (by simp)
  let N : Finset (Fin m × Fin n) := univ.filter fun z => (z, false) ∈ c
  have hlit {γ : Finset (Fin m × Fin n)} (hγ : c.eval (fun x => decide (x ∈ γ)) = false) {l}
      (hl : l ∈ c) : decide (l.1 ∈ γ) ≠ l.2 := fun heq => by
    simpa [hγ] using (Clause.eval_eq_true_iff (fun x => decide (x ∈ γ)) c).2 ⟨l, hl, heq⟩
  have hNβ {γ} (hγ : c.eval (fun x => decide (x ∈ γ)) = false) : N ⊆ γ := fun _ hz => by
    simpa using hlit hγ (mem_filter.1 hz).2
  have hmatch : IsMatching (α ∪ N) := fun x hx y hy hxy => by
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
    · exact hα x hx y hy hxy
    · exact hβ x hx x (hxβ x hx) y (hNβ (hcβ x hx) hy) hxy
    · exact (hβ y hy y (hxβ y hy) x (hNβ (hcβ y hy) hx) (hxy.imp Eq.symm Eq.symm)).symm
    · exact hβ₀ x (hNβ hc₀ hx) y (hNβ hc₀ hy) hxy
  obtain ⟨⟨z, _ | _⟩, hz, hzb⟩ := (Clause.eval_eq_true_iff _ c).1 (h _ hmatch subset_union_left)
  · simp_all [N]
  · exact (mem_union.1 (of_decide_eq_true hzb)).elim
      (fun h => hlit (hcβ _ h) hz (by simpa using hxβ _ h))
      fun h => hlit hc₀ hz (by simpa using hNβ hc₀ h)

/-- **Shrinking**: the clauses of `M` implied by a matching are implied by at most `#M` of its
pairs. -/
private theorem exists_subset_card_le {α : Finset (Fin m × Fin n)} (hα : IsMatching α)
    (M : Finset (Clause (Fin m × Fin n))) (hM : ∀ c ∈ M, MatchImplies α c) :
    ∃ α' ⊆ α, #α' ≤ #M ∧ ∀ c ∈ M, MatchImplies α' c := by
  induction M using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | @insert c M hcM ih =>
    obtain ⟨α', hα'α, hα'M, hα'⟩ := ih fun d hd => hM d (mem_insert_of_mem hd)
    obtain ⟨e, heα, he, hec⟩ := (hM c (mem_insert_self _ _)).exists_card_le_one hα
    exact ⟨α' ∪ e, union_subset hα'α heα,
      (card_union_le _ _).trans (by rw [card_insert_of_notMem hcM]; omega),
      fun d hd => (mem_insert.1 hd).elim (· ▸ hec.mono subset_union_right)
        fun hd => (hα' d hd).mono subset_union_left⟩

/-- No matching implies the empty clause. -/
private theorem not_matchImplies_nil {α : Finset (Fin m × Fin n)} (hα : IsMatching α) :
    ¬ MatchImplies α [] := fun h => by simpa using h α hα subset_rfl

/-! ### The invariant of refutations in clause space `n + 1` -/

/-- A matching implying every clause of `M`. -/
private def Good (α : Finset (Fin m × Fin n)) (M : Finset (Clause (Fin m × Fin n))) : Prop :=
  IsMatching α ∧ ∀ c ∈ M, MatchImplies α c

/-- The invariant: a configuration is implied by a matching, except perhaps for one pigeon
clause. -/
private def Inv (M : Finset (Clause (Fin m × Fin n))) : Prop :=
  (∃ α, Good α M) ∨ ∃ i : Fin m, ∃ α, Good α (M.erase (CNF.pigeonClause n i))

private theorem Good.mono {α : Finset (Fin m × Fin n)} {M N : Finset (Clause (Fin m × Fin n))}
    (h : Good α M) (hNM : N ⊆ M) : Good α N :=
  ⟨h.1, fun c hc => h.2 c (hNM hc)⟩

/-- A configuration of at most `n` clauses satisfying the invariant is implied by a matching: the
pairs implying the other clauses leave a hole free for the exceptional pigeon clause. -/
private theorem Inv.exists_good {M : Finset (Clause (Fin m × Fin n))} (h : Inv M)
    (hM : #M ≤ n) : ∃ α, Good α M :=
  h.elim id fun ⟨i, α, hα, hαM⟩ => by
    by_cases hiM : CNF.pigeonClause n i ∈ M
    · obtain ⟨α', hα'α, hα'card, hα'⟩ := exists_subset_card_le hα _ hαM
      obtain ⟨α'', hα'', hsub, x, hx, rfl⟩ :
          ∃ α'', IsMatching α'' ∧ α' ⊆ α'' ∧ ∃ x ∈ α'', x.1 = i := by
        if hi : ∃ x ∈ α', x.1 = i then exact ⟨α', hα.mono hα'α, subset_rfl, hi⟩
        else
          obtain ⟨j, _, hj⟩ :=
            exists_mem_notMem_of_card_lt_card (s := α'.image Prod.snd) (t := univ) <|
              card_image_le.trans_lt <| (card_univ.trans (Fintype.card_fin n)).symm ▸
                hα'card.trans_lt ((card_erase_lt_of_mem hiM).trans_le hM)
          exact ⟨insert (i, j) α', (hα.mono hα'α).insert (fun x hx hxi => hi ⟨x, hx, hxi⟩)
            (fun x hx hxj => hj (mem_image.2 ⟨x, hx, hxj⟩)),
            subset_insert _ _, (i, j), mem_insert_self _ _, rfl⟩
      exact ⟨α'', hα'', fun c hc => (eq_or_ne c _).elim
        (· ▸ fun _ _ hαβ => (CNF.eval_pigeonClause _ _).2 ⟨x.2, by simpa using hαβ hx⟩)
        fun hne => (hα' c (mem_erase.2 ⟨hne, hc⟩)).mono hsub⟩
    · exact ⟨α, hα, by rwa [erase_eq_of_notMem hiM] at hαM⟩

/-- A step of a refutation in clause space at most `n + 1` preserves the invariant. A step that
adds a new clause starts from at most `n` clauses, which are implied by a matching; a new pigeon
clause becomes the exceptional clause. -/
private theorem Inv.step {s : ℕ} (hs : s ≤ n + 1) {M M' : Finset (Clause (Fin m × Fin n))}
    {mv : ConfigMove (Fin m × Fin n)} (h : ((CNF.pigeonhole m n).configLTS s).Tr M mv M')
    (hM : Inv M) : Inv M' := by
  have hins {x} (hc : #(insert x M) ≤ s) (f : ∀ α, Good α M → Inv (insert x M)) :
      Inv (insert x M) :=
    if hx : x ∈ M then (insert_eq_of_mem hx).symm ▸ hM
    else
      let ⟨α, hα⟩ := hM.exists_good <|
        Nat.le_of_succ_le_succ ((card_insert_of_notMem hx ▸ hc).trans hs)
      f α hα
  cases h.1 with
  | erase c =>
    exact hM.imp (fun ⟨α, hα⟩ => ⟨α, hα.mono (erase_subset _ _)⟩)
      fun ⟨i, α, hα⟩ => ⟨i, α, hα.mono (erase_right_comm (s := M) ▸ erase_subset _ _)⟩
  | download hc =>
    exact hins h.2 fun α hα => (CNF.mem_pigeonhole.1 hc).elim
      (fun ⟨i, hi⟩ => .inr ⟨i, α, hi ▸ hα.mono (erase_insert_subset _ _)⟩)
      fun ⟨i, i', j, hii', hhi⟩ =>
        .inl ⟨α, hα.1, (forall_mem_insert _ _ _).2 ⟨hhi ▸ fun β hβ _ => by
          rw [CNF.eval_holeClause]
          by_contra! h
          exact hii'.ne (congrArg Prod.fst <|
            hβ (i, j) (by simpa using h.1) (i', j) (by simpa using h.2) (.inr rfl)), hα.2⟩⟩
  | infer v h₁ h₂ _ _ =>
    exact hins h.2 fun α hα => .inl ⟨α, hα.1, (forall_mem_insert _ _ _).2
      ⟨fun β hβ hαβ => Clause.eval_resolvent v (hα.2 _ h₁ β hβ hαβ) (hα.2 _ h₂ β hβ hαβ), hα.2⟩⟩

/-- With at least one hole, a configuration satisfying the invariant does not contain the empty
clause. -/
private theorem Inv.nil_notMem (hn : 0 < n) {M : Finset (Clause (Fin m × Fin n))} (h : Inv M) :
    [] ∉ M := fun hnil =>
  h.elim (fun ⟨_, hα⟩ => not_matchImplies_nil hα.1 (hα.2 _ hnil)) fun ⟨i, _, hα⟩ =>
    not_matchImplies_nil hα.1 (hα.2 _ (mem_erase.2
      ⟨fun h => hn.ne (by simpa [CNF.length_pigeonClause] using congrArg List.length h), hnil⟩))

/-! ### A DPLL tree of rank `n` -/

/-- Query variables `q a` for `a ∈ L` in turn, branching to `r a` on `true` and continuing to
`base` if all queries return `false`. -/
private def branchChain {α : Type*} (q : α → Fin m × Fin n)
    (r : α → DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)))
    (base : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))) :
    List α → DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))
  | [] => base
  | a :: L => .node (q a) (branchChain q r base L) (r a)

/-- The DPLL tree for the pigeons `P` and the free holes `H`. -/
private def phpTree :
    List (Fin m) → List (Fin n) → DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))
  | [], _ => .leaf []
  | i :: rest, H =>
    branchChain (i, ·)
      (fun h => branchChain (·, h) (fun i' => .leaf (CNF.holeClause i i' h))
        (phpTree rest (H.erase h)) rest)
      (.leaf (CNF.pigeonClause n i)) H

/-- `t` reaches a clause of `PHP^m_n` falsified by `σ`. -/
private def Finds (σ : Fin m × Fin n → Bool)
    (t : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))) : Prop :=
  t.eval σ ∈ CNF.pigeonhole m n ∧ (t.eval σ).eval σ = false

private theorem finds_branchChain {α : Type*} {σ : Fin m × Fin n → Bool}
    {q : α → Fin m × Fin n} {r : α → DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))}
    {base : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))} :
    ∀ {L : List α}, (∀ a ∈ L, σ (q a) = true → Finds σ (r a)) →
      ((∀ a ∈ L, σ (q a) = false) → Finds σ base) → Finds σ (branchChain q r base L)
  | [], _, hb => hb (by simp)
  | a :: L, hr, hb => by
    cases hσ : σ (q a)
    · simpa only [branchChain, Finds, DecisionTree.eval, hσ, Bool.cond_false] using
        finds_branchChain (fun _ h => hr _ (.tail _ h)) fun h' =>
          hb (List.forall_mem_cons.2 ⟨hσ, h'⟩)
    · simpa only [branchChain, Finds, DecisionTree.eval, hσ, Bool.cond_true] using hr a (.head _) hσ

/-- The DPLL tree finds a falsified clause on every assignment that puts the pigeons `P`, in
increasing order and more numerous than the free holes `H`, in no other hole. -/
private theorem finds_phpTree {σ : Fin m × Fin n → Bool} :
    ∀ {P : List (Fin m)} {H : List (Fin n)}, P.Pairwise (· < ·) → H.length < P.length →
      (∀ i ∈ P, ∀ j ∉ H, σ (i, j) = false) → Finds σ (phpTree P H)
  | [], _, _, hlen, _ => absurd hlen (Nat.not_lt_zero _)
  | i :: rest, H, hP, hlen, hσ => by
    rw [List.pairwise_cons] at hP
    refine finds_branchChain (fun h hhH hih => finds_branchChain
      (fun i' hi' hi'h => ⟨CNF.mem_pigeonhole.2 (.inr ⟨i, i', h, hP.1 i' hi', rfl⟩),
        by simp [DecisionTree.eval, CNF.holeClause, hih, hi'h]⟩)
      (fun hR => finds_phpTree hP.2 ?_ fun i' hi' j hj => (eq_or_ne j h).elim (· ▸ hR i' hi')
        fun hne => hσ i' (.tail _ hi') j fun hjH => hj ((List.mem_erase_of_ne hne).2 hjH)))
      fun hH => ⟨CNF.mem_pigeonhole.2 (.inl ⟨i, rfl⟩), ?_⟩
    · have := List.length_pos_of_mem hhH
      rw [List.length_erase_of_mem hhH, List.length_cons] at *
      omega
    · simp only [DecisionTree.eval, Bool.eq_false_iff, ne_eq, CNF.eval_pigeonClause, not_exists]
      exact fun j hj => by by_cases hjH : j ∈ H <;> simp [hjH, hH, hσ] at hj

private theorem rank_branchChain_le {α : Type*} (q : α → Fin m × Fin n)
    (r : α → DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)))
    (base : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))) {c : ℕ} :
    ∀ L : List α, (∀ a ∈ L, (r a).rank ≤ c) → (branchChain q r base L).rank ≤ max (c + 1) base.rank
  | [], _ => le_max_right _ _
  | a :: L, hL => by
    have := rank_branchChain_le q r base L fun _ h => hL _ (.tail _ h)
    have := hL a (.head _)
    grind [branchChain, DecisionTree.rank_node]

/-- The DPLL tree has rank at most the number of free holes. -/
private theorem rank_phpTree_le :
    ∀ (P : List (Fin m)) (H : List (Fin n)), (phpTree P H).rank ≤ H.length
  | [], _ => by simp [phpTree]
  | _ :: _, [] => by simp [phpTree, branchChain]
  | i :: rest, [h] => by
    have := rank_phpTree_le rest []
    have := rank_branchChain_le (·, h) (fun i' => .leaf (CNF.holeClause i i' h))
      (phpTree rest []) (c := 0) rest (by simp)
    grind [phpTree, branchChain, List.erase_cons_head, DecisionTree.rank_node,
      DecisionTree.rank_leaf]
  | i :: rest, h₁ :: h₂ :: H =>
    (rank_branchChain_le (i, ·) _ _ (c := H.length + 1) (h₁ :: h₂ :: H) fun h hh =>
      (rank_branchChain_le (·, h) _ _ (c := 0) rest (by simp)).trans <| max_le (by omega) <| by
        simpa [List.length_erase_of_mem hh] using
          rank_phpTree_le rest ((h₁ :: h₂ :: H).erase h)).trans (by simp)

end WidePigeonhole

namespace CNF

/-- **Torán's lower bound** [Torán, Section 4][Toran2004]: with at least one hole, every resolution
refutation of the pigeonhole formula `PHP^m_n` in clause space `s` has `n + 2 ≤ s`, whatever the
number `m` of pigeons. The survey states space `n + 1` for a pebble game that shifts a pebble from
a premise to the resolvent, credited to Torán's CSL 1999 paper, which was not inspected; the bound
`n + 2` is proved directly for `Cslib.Logic.PL.CNF.configLTS`, and the proof is a
reconstruction. -/
theorem add_two_le_of_refutableInSpace_pigeonhole {m n s : ℕ} (hn : 0 < n)
    (h : (pigeonhole m n).RefutableInSpace s) : n + 2 ≤ s := by
  by_contra! hs
  obtain ⟨_, _, hM, hnil⟩ := h
  have hinv : ∀ {A B ns}, ((pigeonhole m n).configLTS s).MTr A ns B →
      WidePigeonhole.Inv A → WidePigeonhole.Inv B := fun htr hA => by
    induction htr with
    | refl => exact hA
    | stepL hstep _ ih => exact ih (hA.step (by omega) hstep)
  exact (hinv hM (.inl ⟨∅, fun _ hx => by simp at hx, by simp⟩)).nil_notMem hn hnil

/-- **Torán's upper bound** [Torán, Section 4][Toran2004]: with more pigeons than holes, the
pigeonhole formula `PHP^m_n` is refutable in clause space `n + 2`, whatever the number `m` of
pigeons. The survey states space `n + 1` for a pebble game that shifts a pebble from a premise to
the resolvent; in the convention of `Cslib.Logic.PL.CNF.configLTS` it is attained with one extra
clause. The proof, by a DPLL tree of rank at most `n`, is a reconstruction. -/
theorem refutableInSpace_pigeonhole {m n : ℕ} (h : n < m) :
    (pigeonhole m n).RefutableInSpace (n + 2) :=
  (DecisionTree.FindsFalsifiedClause.refutableInSpace fun _ =>
    WidePigeonhole.finds_phpTree (List.pairwise_lt_finRange m) (by simpa using h)
      fun _ _ j hj => absurd (List.mem_finRange j) hj).mono <| by
    simpa using Nat.add_le_add_right
      (WidePigeonhole.rank_phpTree_le (List.finRange m) (List.finRange n)) 2

/-- **The clause space of the pigeonhole formula is `n + 2`** [Torán, Section 4][Toran2004]: for
`0 < n < m`, `PHP^m_n` is refutable in clause space `s` exactly when `n + 2 ≤ s`. -/
theorem refutableInSpace_pigeonhole_iff {m n s : ℕ} (hn : 0 < n) (h : n < m) :
    (pigeonhole m n).RefutableInSpace s ↔ n + 2 ≤ s :=
  ⟨add_two_le_of_refutableInSpace_pigeonhole hn, (refutableInSpace_pigeonhole h).mono⟩

end CNF

end Cslib.Logic.PL
