/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

/-!
# Ogden's Lemma and Pumping Lemma for Regular Tree Languages

This module establishes the standard and generalized (multi-context) forms of Ogden's lemma for
regular tree languages following Kuhlmann [Kuhlmann2008] (cf. Ogden [Ogden1968] and Bader–Moura
[BaderMoura1982] for context-free word languages, and Comon et al. [ComonEtAl2008] for the tree
pumping lemma):

* **Context chains and synchronized pumping** (`Context.substList`, `Context.iterList`,
  `TreeAutomaton.eval_iterList_eq`): sequential substitution of a list of single-hole contexts,
  synchronized `n`-fold pumping `c₁^n ⋯ c_m^n · t`, and invariance of bottom-up automaton
  evaluation when every context preserves the state at its hole.
* **Marked ranked trees and marked contexts** (`MarkedRTree`, `MarkedContext`, `RTree.markBy`):
  ranked trees and single-hole contexts carrying Boolean node markings, together with forgetful
  projections and additive marked-node counts.
* **Interesting-node chain decomposition** (`MarkedRTree.exists_marked_chain_decomposition`;
  [Kuhlmann2008]): for every finite ranked alphabet `A` and `k : ℕ`, there exists `p ≥ 1`
  (explicitly `∑_{i=0}^k A.maxRank ^ i` when `A.maxRank ≥ 1`, and `2` when `A.maxRank = 0`) such
  that every marked tree with at least `p` marked nodes decomposes into `c' · c₁ ⋯ c_k · t'` with
  at least one marked node in each `c_i` and at most `p` marked nodes in `c₁ ⋯ c_k · t'`.
* **Generalized and standard Ogden's lemmas and pumping lemma** (`IsRegular.ogden_strong`,
  `IsRegular.ogden`, `IsRegular.ogden_countSym`, `IsRegular.pumping`; [Kuhlmann2008],
  [ComonEtAl2008]): synchronized pumping of `m` marked contexts along a spine (for all `n : ℕ`,
  including `n = 0`), single-context Ogden's lemma, its direct unmarked symbol-predicate
  specialization, the classical size pumping lemma, and a balanced binary-root non-regularity
  criterion (`not_isRegular_of_balanced_countSym`).

## Main definitions

* `Cslib.Automata.Tree.Context.substList`, `Cslib.Automata.Tree.Context.iterList`: sequential
  context substitution and synchronized `n`-fold iteration.
* `Cslib.Automata.Tree.MarkedRTree`, `Cslib.Automata.Tree.MarkedContext`: ranked trees and
  single-hole contexts with Boolean node markings.
* `Cslib.Automata.Tree.RTree.markBy`: marking nodes of a ranked tree by a symbol predicate.

## Main results

* `Cslib.Automata.Tree.MarkedRTree.exists_marked_chain_decomposition`: marked-tree chain
  decomposition [Kuhlmann2008].
* `Cslib.Automata.Tree.IsRegular.ogden_strong`: generalized multi-context Ogden's lemma for regular
  tree languages ([Kuhlmann2008]; cf. [BaderMoura1982]).
* `Cslib.Automata.Tree.IsRegular.ogden`: Ogden's lemma for regular tree languages ([Kuhlmann2008];
  cf. [Ogden1968]).
* `Cslib.Automata.Tree.IsRegular.ogden_countSym`: symbol-predicate Ogden's lemma stated directly on
  unmarked trees and contexts.
* `Cslib.Automata.Tree.IsRegular.pumping`: pumping lemma for regular tree languages
  ([ComonEtAl2008], [Kuhlmann2008]).
* `Cslib.Automata.Tree.not_isRegular_of_balanced_countSym`: non-regularity criterion for tree
  languages enforcing equal symbol-predicate counts across the two children of a binary root.

## References

* [C. Bader and A. Moura, *A Generalization of Ogden's Lemma*][BaderMoura1982]
* [H. Comon, M. Dauchet, R. Gilleron, C. Löding, F. Jacquemard, D. Lugiez, S. Tison, and
  M. Tommasi, *Tree Automata Techniques and Applications*][ComonEtAl2008]
* [M. Kuhlmann, *Ogden's Lemma for Regular Tree Languages*][Kuhlmann2008]
* [W. Ogden, *A Helpful Result for Proving Inherent Ambiguity*][Ogden1968]
-/

public section

universe u

namespace Cslib.Automata.Tree

/-! ### Context chains and synchronized pumping -/

section ContextChains

variable {A : RankedAlphabet.{u}}

/-- Sequential substitution `c₁ · (c₂ · ⋯ (c_m · t))` of a list of contexts around a tree `t`. -/
@[expose] def Context.substList : List (Context A) → RTree A → RTree A
  | [], t => t
  | c :: cs, t => c.subst (Context.substList cs t)

/-- Synchronized `n`-fold pumping `c₁^n · (c₂^n · ⋯ (c_m^n · t))` of a context chain. -/
@[expose] def Context.iterList (cs : List (Context A)) (n : ℕ) (t : RTree A) : RTree A :=
  cs.foldr (fun c acc => c.iter n acc) t

/-- Synchronized `1`-fold iteration equals sequential substitution. -/
@[simp] theorem Context.iterList_one (cs : List (Context A)) (t : RTree A) :
    Context.iterList cs 1 t = Context.substList cs t := by
  fun_induction Context.substList cs t <;> simp_all [Context.iterList, Context.iter]

/-- If every context in `cs` fixes `M.eval t`, then synchronized `n`-fold pumping preserves
`M.eval` for every `n : ℕ`. -/
theorem TreeAutomaton.eval_iterList_eq (M : TreeAutomaton A) (cs : List (Context A)) (t : RTree A)
    (hfix : ∀ c ∈ cs, M.evalCtx c (M.eval t) = M.eval t) (n : ℕ) :
    M.eval (Context.iterList cs n t) = M.eval t := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have htail := ih fun d hd => hfix d (List.mem_cons_of_mem c hd)
    simp only [Context.iterList, List.foldr_cons] at htail ⊢
    rw [M.eval_iter_eq c _ (by simpa [htail] using hfix c List.mem_cons_self) n, htail]

end ContextChains

/-! ### Marked ranked trees and marked contexts -/

/-- A ranked tree over `A` in which each node carries a Boolean marking indicating whether
it is distinguished. -/
inductive MarkedRTree (A : RankedAlphabet.{u}) : Type u
  /-- A node labeled by `f`, marked iff `marked = true`, with `A.rank f` marked children. -/
  | node (f : A.Symbol) (marked : Bool)
      (children : Fin (A.rank f) → MarkedRTree A) : MarkedRTree A

namespace MarkedRTree

variable {A : RankedAlphabet.{u}}

/-- Forget the Boolean markings of a `MarkedRTree`, yielding the underlying `RTree`. -/
@[expose] def forget : MarkedRTree A → RTree A
  | .node f _ children => .node f (fun i => (children i).forget)

/-- The number of marked (distinguished) nodes in a `MarkedRTree`. -/
@[expose] def markedCount : MarkedRTree A → ℕ
  | .node _ m children => (if m then 1 else 0) + ∑ i, (children i).markedCount

end MarkedRTree

namespace RTree

variable {A : RankedAlphabet.{u}}

/-- Mark every node of a ranked tree according to a symbol predicate `p`. -/
@[expose] def markBy (p : A.Symbol → Bool) : RTree A → MarkedRTree A
  | .node f children => .node f (p f) (fun i => (children i).markBy p)

/-- Forgetting markings after `markBy` recovers the original tree. -/
theorem forget_markBy (p : A.Symbol → Bool) (t : RTree A) :
    (t.markBy p).forget = t := by
  fun_induction t.markBy p; simp_all [MarkedRTree.forget]

/-- The marked-node count of `t.markBy p` equals `t.countSym p`. -/
theorem markedCount_markBy (p : A.Symbol → Bool) (t : RTree A) :
    (t.markBy p).markedCount = t.countSym p := by
  fun_induction t.markBy p; simp_all [MarkedRTree.markedCount, countSym]

end RTree

/-- A single-hole context over `A` whose non-hole nodes carry Boolean markings. -/
inductive MarkedContext (A : RankedAlphabet.{u}) : Type u
  /-- The empty marked context consisting solely of the hole. -/
  | hole : MarkedContext A
  /-- A marked node labeled by `f`, with the hole occurring in child `holeIdx`. -/
  | node (f : A.Symbol) (marked : Bool) (holeIdx : Fin (A.rank f))
      (holeChild : MarkedContext A)
      (otherChildren : (i : Fin (A.rank f)) → i ≠ holeIdx → MarkedRTree A) :
      MarkedContext A

namespace MarkedContext

variable {A : RankedAlphabet.{u}}

/-- Forget the Boolean markings of a `MarkedContext`, yielding a `Context`. -/
@[expose] def forget : MarkedContext A → Context A
  | .hole => .hole
  | .node f _ idx hc oc => .node f idx hc.forget (fun i h => (oc i h).forget)

/-- The number of marked non-hole nodes in a `MarkedContext`. -/
@[expose] def markedCount : MarkedContext A → ℕ
  | .hole => 0
  | .node f m idx hc oc =>
      (if m then 1 else 0) + hc.markedCount +
        ∑ i : Fin (A.rank f), if h : i = idx then 0 else (oc i h).markedCount

/-- Substitution of a marked tree into the hole of a marked context. -/
@[expose] def subst : MarkedContext A → MarkedRTree A → MarkedRTree A
  | .hole, t => t
  | .node f m idx hc oc, t =>
      .node f m (fun i => if h : i = idx then hc.subst t else oc i h)

/-- Sequential substitution of a list of marked contexts into a marked tree. -/
@[expose] def substList : List (MarkedContext A) → MarkedRTree A → MarkedRTree A
  | [], t => t
  | c :: cs, t => c.subst (substList cs t)

private def comp : MarkedContext A → MarkedContext A → MarkedContext A
  | .hole, c₂ => c₂
  | .node f m idx hc oc, c₂ => .node f m idx (hc.comp c₂) oc

private def compList : List (MarkedContext A) → MarkedContext A
  | [] => .hole
  | c :: cs => c.comp (compList cs)

private def suffixTree (cs : List (MarkedContext A)) (t' : MarkedRTree A) (i : ℕ) :
    MarkedRTree A :=
  substList (cs.drop i) t'

private def segment (cs : List (MarkedContext A)) (i j : ℕ) : MarkedContext A :=
  compList ((cs.drop i).take (j - i))

/-- Forgetting markings commutes with context substitution. -/
theorem forget_subst (c : MarkedContext A) (t : MarkedRTree A) :
    (c.subst t).forget = c.forget.subst t.forget := by
  fun_induction c.subst t <;> simp_all [MarkedRTree.forget, forget, apply_dite]

private theorem comp_subst (c₁ c₂ : MarkedContext A) (t : MarkedRTree A) :
    (c₁.comp c₂).subst t = c₁.subst (c₂.subst t) := by
  fun_induction c₁.comp c₂ <;> simp_all [subst]

/-- Marked-node counts are additive under marked-context substitution. -/
theorem markedCount_subst (c : MarkedContext A) (t : MarkedRTree A) :
    (c.subst t).markedCount = c.markedCount + t.markedCount := by
  fun_induction c.subst t with
  | case1 => simp [markedCount]
  | case2 f m idx hc oc t ih =>
    simp only [MarkedRTree.markedCount, markedCount]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
      ← Finset.add_sum_erase (f := fun i => if h : i = idx then 0 else (oc i h).markedCount)
        Finset.univ (Finset.mem_univ idx),
      dite_eq_left rfl, dite_eq_left rfl, ih,
      show (∑ i ∈ Finset.univ.erase idx, (if h : i = idx then hc.subst t else oc i h).markedCount) =
          ∑ i ∈ Finset.univ.erase idx, if h : i = idx then 0 else (oc i h).markedCount from
        Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]]
    omega

private theorem markedCount_comp (c₁ c₂ : MarkedContext A) :
    (c₁.comp c₂).markedCount = c₁.markedCount + c₂.markedCount := by
  fun_induction MarkedContext.markedCount c₁ <;> simp_all [comp, markedCount]
  omega

/-- Forgetting markings commutes with sequential substitution of a context list. -/
theorem forget_substList (cs : List (MarkedContext A)) (t : MarkedRTree A) :
    (substList cs t).forget = Context.substList (cs.map forget) t.forget := by
  fun_induction substList cs t <;> simp_all [Context.substList, forget_subst]

private theorem substList_append (cs₁ cs₂ : List (MarkedContext A)) (t : MarkedRTree A) :
    substList (cs₁ ++ cs₂) t = (compList cs₁).subst (substList cs₂ t) := by
  fun_induction compList cs₁ <;> simp_all [substList, comp_subst, subst]

private theorem segment_subst_suffixTree (cs : List (MarkedContext A)) (t' : MarkedRTree A)
    {i j : ℕ} (hij : i ≤ j) :
    (segment cs i j).subst (suffixTree cs t' j) = suffixTree cs t' i := by
  simp only [segment, suffixTree, ← substList_append]
  rw [show cs.drop j = (cs.drop i).drop (j - i) by rw [List.drop_drop, Nat.add_sub_of_le hij],
    List.take_append_drop]

private theorem one_le_markedCount_segment (cs : List (MarkedContext A))
    (hcs : ∀ c ∈ cs, 1 ≤ c.markedCount)
    {i j : ℕ} (hij : i < j) (hj : j ≤ cs.length) :
    1 ≤ (segment cs i j).markedCount := by
  rcases h : (cs.drop i).take (j - i) with _ | ⟨c, l⟩
  · have := congrArg List.length h
    simp only [List.length_take, List.length_drop, List.length_nil] at this
    omega
  · have hc := hcs c (List.mem_of_mem_drop (List.mem_of_mem_take (h ▸ List.mem_cons_self)))
    simp only [segment, h, compList, markedCount_comp]
    omega

private theorem markedCount_suffixTree_le (cs : List (MarkedContext A)) (t' : MarkedRTree A)
    (i : ℕ) : (suffixTree cs t' i).markedCount ≤ (substList cs t').markedCount := by
  have h : (segment cs 0 i).subst (suffixTree cs t' i) = substList cs t' :=
    segment_subst_suffixTree cs t' (Nat.zero_le i)
  grind [markedCount_subst]

private theorem eq_markBy_of_subst_eq_markBy {q : A.Symbol → Bool} {c : MarkedContext A}
    {u : MarkedRTree A} {t : RTree A} (h : c.subst u = t.markBy q) :
    u = u.forget.markBy q := by
  fun_induction c.subst u generalizing t with
  | case1 => rw [h, RTree.forget_markBy]
  | case2 _ _ idx _ _ _ ih =>
    cases t with
    | node _ ch =>
      obtain ⟨rfl, _, hch⟩ := MarkedRTree.node.inj h
      exact ih (by simpa using congrFun (eq_of_heq hch) idx)

end MarkedContext

/-! ### Geometric bound and interesting-node decomposition -/

private def geometricBound (m n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), m ^ i

private theorem geometricBound_succ (m n : ℕ) :
    geometricBound m (n + 1) = 1 + m * geometricBound m n := by
  unfold geometricBound
  rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
  simp only [pow_succ']

private theorem geometricBound_pos (m n : ℕ) : 1 ≤ geometricBound m n :=
  (pow_zero m).symm.trans_le <| Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)

namespace MarkedRTree

variable {A : RankedAlphabet.{u}}

private def isInteresting : MarkedRTree A → Bool
  | .node _ m children =>
      m || decide (2 ≤ (Finset.univ.filter (fun i => 1 ≤ (children i).markedCount)).card)

private def maxInteresting : MarkedRTree A → ℕ
  | t@(.node _ _ children) =>
      (if t.isInteresting then 1 else 0) +
        Finset.univ.sup (fun i => (children i).maxInteresting)

private theorem maxInteresting_zero_iff (t : MarkedRTree A) :
    t.maxInteresting = 0 ↔ t.markedCount = 0 := by
  fun_induction MarkedRTree.markedCount t with
  | case1 f m children ih =>
    simp only [maxInteresting, isInteresting, Nat.add_eq_zero_iff, Finset.sup_eq_zero,
      Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, ite_eq_right_iff, one_ne_zero,
      imp_false, Bool.or_eq_true, not_or, decide_eq_true_eq, ih]
    refine ⟨fun ⟨⟨hm, _⟩, hch⟩ => ⟨hm, hch⟩, fun ⟨hm, hch⟩ => ⟨⟨hm, ?_⟩, hch⟩⟩
    rw [Finset.filter_eq_empty_iff.mpr fun i _ => by have := hch i; omega]
    simp

private theorem markedCount_le_geometricBound (t : MarkedRTree A) (n : ℕ)
    (h : t.maxInteresting ≤ n + 1) :
    t.markedCount ≤ geometricBound A.maxRank n := by
  fun_induction MarkedRTree.maxInteresting t generalizing n with
  | case1 f m children ih =>
    have hmax (i) := Finset.le_sup (f := fun j => (children j).maxInteresting) (Finset.mem_univ i)
    cases hint : (MarkedRTree.node f m children).isInteresting with
    | false =>
      simp only [hint, Bool.false_eq_true, ↓reduceIte, zero_add] at h
      simp only [isInteresting, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at hint
      set S := Finset.univ.filter (fun i : Fin (A.rank f) => 1 ≤ (children i).markedCount)
      have hsum : ∑ i, (children i).markedCount ≤ S.card * geometricBound A.maxRank n := by
        rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _) fun i _ hi =>
          Nat.eq_zero_of_not_pos fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)]
        simpa [Finset.sum_const] using
          Finset.sum_le_sum (s := S) fun i _ => ih i n (le_trans (hmax i) h)
      have := Nat.mul_le_mul_right (geometricBound A.maxRank n) (Nat.lt_succ_iff.mp hint.2)
      simp only [markedCount, hint.1, Bool.false_eq_true, ↓reduceIte, zero_add]
      omega
    | true =>
      simp only [hint, ↓reduceIte] at h
      cases n with
      | zero =>
        have hzero (i) := (maxInteresting_zero_iff _).mp
          (Nat.eq_zero_of_le_zero (le_trans (hmax i) (by omega)))
        simp only [markedCount, hzero, Finset.sum_const_zero, add_zero, geometricBound, zero_add,
          Finset.sum_range_one, pow_zero]
        split_ifs <;> omega
      | succ n' =>
        have hle : ∑ i, (children i).markedCount ≤ A.rank f * geometricBound A.maxRank n' := by
          simpa [Finset.sum_const] using
            Finset.sum_le_sum (s := Finset.univ) fun i _ => ih i n' (le_trans (hmax i) (by omega))
        have := Nat.mul_le_mul_right (geometricBound A.maxRank n') (A.rank_le_maxRank f)
        simp only [markedCount, geometricBound_succ]
        split_ifs <;> omega

private theorem subst_node_children {f : A.Symbol} {m : Bool}
    {children : Fin (A.rank f) → MarkedRTree A} {i₀ : Fin (A.rank f)}
    {c : MarkedContext A} {u : MarkedRTree A} (h : children i₀ = c.subst u) :
    MarkedRTree.node f m children =
      (MarkedContext.node f m i₀ c (fun i _ => children i)).subst u := by
  simp only [MarkedContext.subst]
  exact congrArg (MarkedRTree.node f m) <| funext fun i => by split_ifs with hi <;> simp_all

private theorem extract_marked_chain (r : ℕ) (t : MarkedRTree A) (h : r + 1 ≤ t.maxInteresting) :
    ∃ (c' : MarkedContext A) (cs : List (MarkedContext A)) (t' : MarkedRTree A),
      cs.length = r ∧ t = c'.subst (MarkedContext.substList cs t') ∧
      (∀ c ∈ cs, 1 ≤ c.markedCount) ∧ (MarkedContext.substList cs t').maxInteresting ≤ r + 1 := by
  fun_induction MarkedRTree.maxInteresting t generalizing r with
  | case1 f m children ih =>
    rcases (Finset.univ : Finset (Fin (A.rank f))).eq_empty_or_nonempty with hemp | hne
    · simp only [hemp, Finset.sup_empty, bot_eq_zero'] at h
      obtain rfl : r = 0 := by split_ifs at h <;> omega
      exact ⟨.hole, [], .node f m children, rfl, rfl, (fun _ hc => nomatch hc), by
        simp only [MarkedContext.substList, maxInteresting, hemp, Finset.sup_empty, bot_eq_zero']
        split_ifs <;> omega⟩
    · obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup Finset.univ hne (fun i => (children i).maxInteresting)
      rw [hi₀] at h
      by_cases hsup : r + 1 ≤ (children i₀).maxInteresting
      · obtain ⟨c'₀, cs, t', hlen, heq, hmc, hmax⟩ := ih i₀ r hsup
        exact ⟨MarkedContext.node f m i₀ c'₀ (fun i _ => children i), cs, t',
          hlen, subst_node_children heq, hmc, hmax⟩
      · have hm_int : (MarkedRTree.node f m children).isInteresting = true := by
          cases h' : (MarkedRTree.node f m children).isInteresting <;> simp_all
        rcases r with _ | r
        · exact ⟨.hole, [], .node f m children, rfl, rfl, (fun _ hc => nomatch hc), by
            simp only [MarkedContext.substList, maxInteresting, hi₀, hm_int, ↓reduceIte]
            omega⟩
        · obtain ⟨c'₀, cs, t', hlen, heq, hmc, _⟩ :=
            ih i₀ r (by simp only [hm_int, ↓reduceIte] at h; omega)
          refine ⟨.hole, MarkedContext.node f m i₀ c'₀ (fun i _ => children i) :: cs, t',
            by simp [hlen], subst_node_children heq, fun c hc => ?_, by
              rw [MarkedContext.substList, ← subst_node_children heq, maxInteresting, hi₀]
              simp only [hm_int, ↓reduceIte]
              omega⟩
          rcases List.mem_cons.mp hc with rfl | hc
          · simp only [isInteresting, Bool.or_eq_true, decide_eq_true_eq] at hm_int
            rcases hm_int with rfl | hcard
            · grind [MarkedContext.markedCount]
            · obtain ⟨j, hj, hjne⟩ := Finset.exists_mem_ne
                (s := Finset.univ.filter fun i => 1 ≤ (children i).markedCount) (by omega) i₀
              have hle := Finset.single_le_sum
                (f := fun i : Fin (A.rank f) => if _ : i = i₀ then 0 else (children i).markedCount)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              grind [MarkedContext.markedCount]
          · exact hmc c hc

/-- **Marked-tree chain decomposition** [Kuhlmann2008]:
For every ranked alphabet `A` and every `k : ℕ`, there exists `p ≥ 1` such that every marked tree
`tm` with at least `p` marked nodes decomposes as `tm = c' · c₁ ⋯ c_k · t'` where each `c_i`
contains at least one marked node and `c₁ ⋯ c_k · t'` contains at most `p` marked nodes. -/
theorem exists_marked_chain_decomposition (A : RankedAlphabet.{u}) (k : ℕ) :
    ∃ p : ℕ, 1 ≤ p ∧
      ∀ (tm : MarkedRTree A), p ≤ tm.markedCount →
        ∃ (c' : MarkedContext A) (cs : List (MarkedContext A)) (t' : MarkedRTree A),
          cs.length = k ∧
          tm = c'.subst (MarkedContext.substList cs t') ∧
          (∀ c ∈ cs, 1 ≤ c.markedCount) ∧
          (MarkedContext.substList cs t').markedCount ≤ p := by
  by_cases hm : A.maxRank = 0
  · refine ⟨2, by omega, fun (.node f m children) hmc => ?_⟩
    have : IsEmpty (Fin (A.rank f)) :=
      ⟨fun i => absurd (lt_of_lt_of_le i.isLt (A.rank_le_maxRank f)) (by omega)⟩
    simp only [MarkedRTree.markedCount, Fintype.sum_empty, add_zero] at hmc
    split_ifs at hmc <;> omega
  · refine ⟨geometricBound A.maxRank k, geometricBound_pos A.maxRank k, fun tm hmc => ?_⟩
    have hk_max : k + 1 ≤ tm.maxInteresting := by
      by_contra hlt
      rcases Nat.eq_zero_or_pos tm.maxInteresting with hz | hpos
      · have := tm.maxInteresting_zero_iff.mp hz
        have := geometricBound_pos A.maxRank k
        omega
      · have := tm.markedCount_le_geometricBound (k - 1) (by omega)
        have := Nat.mul_le_mul_right (geometricBound A.maxRank (k - 1)) (Nat.pos_of_ne_zero hm)
        rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), geometricBound_succ] at hmc
        omega
    obtain ⟨c', cs, t', hlen, htm, hmc', hmax⟩ := extract_marked_chain k tm hk_max
    exact ⟨c', cs, t', hlen, htm, hmc', markedCount_le_geometricBound _ k hmax⟩

end MarkedRTree

/-! ### Generalized Ogden's lemma, Ogden's lemma, and pumping lemma -/

private theorem split_marked_chain {A : RankedAlphabet.{u}} (M : TreeAutomaton A)
    (cs : List (MarkedContext A)) (t' : MarkedRTree A)
    (m : ℕ) (g : Fin (m + 1) → Fin (cs.length + 1)) (hg : StrictMono g)
    (hcs : ∀ c ∈ cs, 1 ≤ c.markedCount)
    (hstate : ∀ r : Fin (m + 1),
      M.eval (MarkedContext.suffixTree cs t' (g r)).forget =
        M.eval (MarkedContext.suffixTree cs t' (g 0)).forget) :
    ∃ (cPre : MarkedContext A) (ds : List (MarkedContext A))
      (tTail : MarkedRTree A),
      ds.length = m ∧
      MarkedContext.substList cs t' =
        cPre.subst (MarkedContext.substList ds tTail) ∧
      (∀ d ∈ ds, 1 ≤ d.markedCount) ∧
      (MarkedContext.substList ds tTail).markedCount ≤
        (MarkedContext.substList cs t').markedCount ∧
      (∀ d ∈ ds, M.evalCtx d.forget (M.eval tTail.forget) =
        M.eval tTail.forget) := by
  have hsubst_eq : ∀ (k : ℕ) (g' : Fin (k + 1) → Fin (cs.length + 1)), StrictMono g' →
      MarkedContext.substList
        (List.ofFn fun i : Fin k => MarkedContext.segment cs (g' i.castSucc) (g' i.succ))
        (MarkedContext.suffixTree cs t' (g' (Fin.last k))) =
        MarkedContext.suffixTree cs t' (g' 0) := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro g' hg'
      rw [List.ofFn_succ, MarkedContext.substList, ← Fin.succ_last]
      simp only [Fin.castSucc_succ]
      rw [ih (fun i => g' i.succ) (fun _ _ h => hg' (Nat.succ_lt_succ h))]
      exact MarkedContext.segment_subst_suffixTree cs t' (hg'.monotone (Fin.zero_le _))
  refine ⟨MarkedContext.segment cs 0 (g 0),
    List.ofFn fun i : Fin m => MarkedContext.segment cs (g i.castSucc) (g i.succ),
    MarkedContext.suffixTree cs t' (g (Fin.last m)), List.length_ofFn,
    hsubst_eq m g hg ▸ (MarkedContext.segment_subst_suffixTree cs t' (Nat.zero_le _)).symm,
    fun d hd => ?_,
    hsubst_eq m g hg ▸ MarkedContext.markedCount_suffixTree_le cs t' (g 0),
    fun d hd => ?_⟩
  · rcases List.mem_ofFn.mp hd with ⟨i, rfl⟩
    exact MarkedContext.one_le_markedCount_segment cs hcs
      (hg Fin.castSucc_lt_succ) (Nat.lt_succ_iff.mp (g i.succ).isLt)
  · rcases List.mem_ofFn.mp hd with ⟨i, rfl⟩
    rw [hstate (Fin.last m), ← hstate i.succ, ← TreeAutomaton.eval_subst,
      ← MarkedContext.forget_subst,
      MarkedContext.segment_subst_suffixTree cs t' (Nat.le_of_lt (hg Fin.castSucc_lt_succ)),
      hstate i.castSucc, hstate i.succ]

namespace IsRegular

variable {A : RankedAlphabet.{u}}

/-- **Generalized Ogden's lemma for regular tree languages** ([Kuhlmann2008]; cf.
[BaderMoura1982]): For every regular tree language `L` and every `m : ℕ`, there exists `p ≥ 1`
such that every marked tree `tm` whose underlying tree lies in `L` and that has at least `p` marked
nodes decomposes as `tm = c' · c₁ ⋯ c_m · t'` where each `c_i` contains at least one marked node,
`c₁ ⋯ c_m · t'` contains at most `p` marked nodes, and `c' · c₁^n ⋯ c_m^n · t' ∈ L` for every
`n : ℕ`. -/
theorem ogden_strong {L : Set (RTree A)} (hL : IsRegular L) (m : ℕ) :
    ∃ p : ℕ, 1 ≤ p ∧
      ∀ (tm : MarkedRTree A), tm.forget ∈ L → p ≤ tm.markedCount →
        ∃ (c' : MarkedContext A) (cs : List (MarkedContext A)) (t' : MarkedRTree A),
          cs.length = m ∧
          tm = c'.subst (MarkedContext.substList cs t') ∧
          (∀ c ∈ cs, 1 ≤ c.markedCount) ∧
          (MarkedContext.substList cs t').markedCount ≤ p ∧
          (∀ n : ℕ,
            c'.forget.subst
              (Context.iterList (cs.map MarkedContext.forget) n t'.forget) ∈ L) := by
  classical
  rcases hL with ⟨M, rfl⟩
  by_cases hcard : Fintype.card M.State = 0
  · exact ⟨1, le_rfl, fun tm _ _ => (Fintype.card_eq_zero_iff.mp hcard).elim (M.eval tm.forget)⟩
  · obtain ⟨p, hp, htech⟩ :=
      MarkedRTree.exists_marked_chain_decomposition A (m * Fintype.card M.State)
    refine ⟨p, hp, fun tm htm hmarked => ?_⟩
    obtain ⟨c₀, cs₀, t₀, hlen, htm_eq, hcs₀_marked, hsub_le⟩ := htech tm hmarked
    let f : Fin (m * Fintype.card M.State + 1) → M.State :=
      fun i => M.eval (MarkedContext.suffixTree cs₀ t₀ i).forget
    obtain ⟨q, hq⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := f) (n := m)
      (by simp [Nat.mul_comm])
    let S := Finset.univ.filter fun a => f a = q
    have hq' : m + 1 ≤ S.card := by simpa [S] using Nat.succ_le_of_lt hq
    let g : Fin (m + 1) → Fin (cs₀.length + 1) :=
      fun r => (S.orderEmbOfFin rfl (Fin.castLE hq' r)).cast (by rw [hlen])
    obtain ⟨cPre, ds, tTail, hds_len, hsub_eq, hds_marked, hds_le, hfix⟩ :=
      split_marked_chain M cs₀ t₀ m g (fun _ _ hab => (S.orderEmbOfFin rfl).strictMono hab)
        hcs₀_marked fun r => by
          simpa [g, f] using ((Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl _)).2).trans
            ((Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl _)).2).symm
    have hiter (n) := TreeAutomaton.eval_iterList_eq M (ds.map MarkedContext.forget) tTail.forget
      (fun c hc => (List.mem_map.mp hc).elim fun d ⟨hd, hcd⟩ => hcd ▸ hfix d hd) n
    refine ⟨c₀.comp cPre, ds, tTail, hds_len, by rw [htm_eq, hsub_eq, MarkedContext.comp_subst],
      hds_marked, le_trans hds_le hsub_le, fun n => ?_⟩
    change M.eval _ ∈ M.accept
    rw [TreeAutomaton.eval_subst, hiter n, ← hiter 1, Context.iterList_one,
      ← MarkedContext.forget_substList, ← TreeAutomaton.eval_subst, ← MarkedContext.forget_subst,
      MarkedContext.comp_subst, ← hsub_eq, ← htm_eq]
    exact htm

/-- **Ogden's lemma for regular tree languages** ([Kuhlmann2008]; cf. [Ogden1968]):
For every regular tree language `L`, there exists `p ≥ 1` such that every marked tree `tm` with
`tm.forget ∈ L` and at least `p` marked nodes decomposes as `tm = c' · c · t'` where `c` contains
at least one marked node, `c · t'` contains at most `p` marked nodes, and `c' · c^n · t' ∈ L` for
all `n : ℕ`. -/
theorem ogden {L : Set (RTree A)} (hL : IsRegular L) :
    ∃ p : ℕ, 1 ≤ p ∧
      ∀ (tm : MarkedRTree A), tm.forget ∈ L → p ≤ tm.markedCount →
        ∃ (c' c : MarkedContext A) (t' : MarkedRTree A),
          tm = c'.subst (c.subst t') ∧
          1 ≤ c.markedCount ∧
          (c.subst t').markedCount ≤ p ∧
          (∀ n : ℕ, c'.forget.subst (c.forget.iter n t'.forget) ∈ L) := by
  obtain ⟨p, hp, h⟩ := hL.ogden_strong 1
  refine ⟨p, hp, fun tm htm hcnt => ?_⟩
  obtain ⟨c', cs, t', hlen, htm_eq, hcs_cnt, hsub_cnt, hL_iter⟩ := h tm htm hcnt
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hlen
  exact ⟨c', c, t', htm_eq, hcs_cnt c List.mem_cons_self, hsub_cnt,
    fun n => by simpa [Context.iterList] using hL_iter n⟩

/-- **Symbol-predicate Ogden's lemma**: For every regular tree language `L` and every
symbol predicate `q : A.Symbol → Bool`, there exists `p ≥ 1` such that every `t ∈ L`
with at least `p` nodes satisfying `q` decomposes as `t = c' · c · t'` where `c` contains
at least one `q`-node, `c · t'` contains at most `p` `q`-nodes, and `c' · c^n · t' ∈ L`
for all `n : ℕ`. -/
theorem ogden_countSym {L : Set (RTree A)} (hL : IsRegular L) (q : A.Symbol → Bool) :
    ∃ p : ℕ, 1 ≤ p ∧
      ∀ t ∈ L, p ≤ t.countSym q →
        ∃ (c' c : Context A) (t' : RTree A),
          t = c'.subst (c.subst t') ∧
          1 ≤ c.countSym q ∧
          (c.subst t').countSym q ≤ p ∧
          (∀ n : ℕ, c'.subst (c.iter n t') ∈ L) := by
  obtain ⟨p, hp, hOgden⟩ := hL.ogden
  refine ⟨p, hp, fun t ht hcnt => ?_⟩
  obtain ⟨c', c, t', htm, hc_pos, hct_le, hpump⟩ :=
    hOgden (t.markBy q) (by rwa [RTree.forget_markBy]) (by rwa [RTree.markedCount_markBy])
  have hct_mark := MarkedContext.eq_markBy_of_subst_eq_markBy htm.symm
  have ht'_mark := MarkedContext.eq_markBy_of_subst_eq_markBy hct_mark
  have hct_cnt : (c.subst t').markedCount = (c.forget.subst t'.forget).countSym q := by
    rw [← MarkedContext.forget_subst, ← RTree.markedCount_markBy q, ← hct_mark]
  have ht'_cnt : t'.markedCount = t'.forget.countSym q := by
    rw [← RTree.markedCount_markBy q, ← ht'_mark]
  refine ⟨c'.forget, c.forget, t'.forget,
    by simpa [RTree.forget_markBy, MarkedContext.forget_subst] using congrArg (·.forget) htm,
    by grind [MarkedContext.markedCount_subst, Context.countSym_subst], by omega, hpump⟩

/-- **Standard pumping lemma for regular tree languages** ([ComonEtAl2008], [Kuhlmann2008]):
obtained from `IsRegular.ogden_countSym` by taking the constantly true symbol predicate. -/
theorem pumping {L : Set (RTree A)} (hL : IsRegular L) :
    ∃ p : ℕ, 1 ≤ p ∧
      ∀ t ∈ L, p ≤ t.size →
        ∃ (c' c : Context A) (t' : RTree A),
          t = c'.subst (c.subst t') ∧
          1 ≤ c.size ∧
          (c.subst t').size ≤ p ∧
          (∀ n : ℕ, c'.subst (c.iter n t') ∈ L) := by
  obtain ⟨p, hp, h⟩ := hL.ogden_countSym (fun _ => true)
  refine ⟨p, hp, fun t ht hsz => ?_⟩
  obtain ⟨c', c, t', hteq, hcsz, hctsz, hpump⟩ := h t ht (by rwa [RTree.countSym_true])
  exact ⟨c', c, t', hteq, by rwa [Context.countSym_true] at hcsz,
    by rwa [RTree.countSym_true] at hctsz, hpump⟩

end IsRegular

/-! ### General non-regularity criterion -/

/-- **Balanced-subtree non-regularity criterion**: Let `f` be a binary symbol (`A.rank f = 2`)
and `q : A.Symbol → Bool` a symbol predicate. If every `f`-rooted tree in `L` has equal
`q`-counts in its left and right subtrees, while `L` contains `f`-rooted trees with
arbitrarily large `q`-count in both subtrees, then `L` is not regular. -/
theorem not_isRegular_of_balanced_countSym {A : RankedAlphabet.{u}}
    (f : A.Symbol) (hf : A.rank f = 2) (q : A.Symbol → Bool) {L : Set (RTree A)}
    (hbal : ∀ ch : Fin (A.rank f) → RTree A,
      RTree.node f ch ∈ L →
      (ch ⟨0, by omega⟩).countSym q = (ch ⟨1, by omega⟩).countSym q)
    (hunb : ∀ p : ℕ, 1 ≤ p →
      ∃ ch : Fin (A.rank f) → RTree A,
        RTree.node f ch ∈ L ∧
        p ≤ (ch ⟨0, by omega⟩).countSym q ∧
        p ≤ (ch ⟨1, by omega⟩).countSym q) :
    ¬ IsRegular L := by
  intro hL
  obtain ⟨p, hp, hOgden⟩ := hL.ogden_countSym q
  obtain ⟨ch, hmem, hl, hr⟩ := hunb p hp
  have htotal : 2 * p ≤ (RTree.node f ch).countSym q := by
    have hsum2 : ∑ i : Fin (A.rank f), (ch i).countSym q =
        (ch ⟨0, by omega⟩).countSym q + (ch ⟨1, by omega⟩).countSym q :=
      (Fintype.sum_equiv (finCongr hf) _
        (fun i : Fin 2 => (ch (i.cast hf.symm)).countSym q) fun _ => rfl).trans (Fin.sum_univ_two _)
    simp only [RTree.countSym, hsum2]
    omega
  obtain ⟨c', c, t', hteq, hc_pos, hct_le, hpump⟩ := hOgden (RTree.node f ch) hmem (by omega)
  cases c' with
  | hole =>
    rw [Context.subst_hole] at hteq
    rw [← hteq] at hct_le
    omega
  | node s idx hc' oc' =>
    obtain rfl : s = f := congrArg (fun | RTree.node sym _ => sym) hteq.symm
    have h1 := hbal _ (hpump 1)
    have h2 := hbal _ (hpump 2)
    grind [Context.countSym_subst, Context.countSym_iter, Fin.ext_iff]

end Cslib.Automata.Tree
