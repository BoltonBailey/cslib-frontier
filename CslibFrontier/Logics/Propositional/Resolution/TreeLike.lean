/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import CslibFrontier.Computability.DecisionTree.Leaves
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.Resolution.SizeWidth

/-!
# Tree-like resolution

A *tree-like* resolution derivation (`Cslib.Logic.PL.CNF.Derivation`) is a derivation by
resolution in which every derived clause is used once: a tree whose leaves are clauses of the
formula and whose inner nodes resolve the clauses of their two children. Its size is its number of
nodes (`Cslib.Logic.PL.CNF.Derivation.size`). A tree-like derivation unfolds a resolution proof in
which a line may be used many times, and conversely gives a proof with at most as many lines
(`Cslib.Logic.PL.CNF.Derivation.exists_isProof`).

**Tree-like resolution and DPLL search trees.** A decision tree whose leaves are clauses *finds a
falsified clause* of `φ` (`Cslib.DecisionTree.FindsFalsifiedClause`) if, on every assignment,
the leaf it reaches is a clause of `φ` that the assignment falsifies. This models the search-tree
certificates of [Davis, Logemann and Loveland][DavisLogemannLoveland1962], allowing repeated
queries.
The correspondence concerns certificates; no solver implementation or runtime bound is given.
A tree-like refutation is such a tree, with one leaf for each leaf of the refutation, querying
the variable resolved at each node
(`Cslib.Logic.PL.CNF.Derivation.findsFalsifiedClause_toDecisionTree`).
Conversely, a decision tree finding falsified clauses gives a tree-like refutation with fewer
nodes than twice its number of leaves, whose decision tree has at most its Ehrenfeucht–Haussler
rank (`Cslib.DecisionTree.FindsFalsifiedClause.exists_derivation_rank_le`): along a path, the
clauses reached below each node resolve on the variable queried there to a clause falsified by the
answers above it.

**Short tree-like refutations are narrow** [Ben-Sasson and Wigderson, Theorem 3.3]
[BenSassonWigderson2001]: a formula with clauses of width at most `k` and a tree-like refutation of
at most `2 ^ b` nodes is refutable in width at most `k + b`
(`Cslib.Logic.PL.CNF.RefutableInWidth.of_derivation`). The two subtrees of the root refute the two
restrictions of the formula by the variable resolved there; the smaller has at most half the
nodes, so by induction its restriction is refutable in width `k + b - 1`, and the other in width
`k + b`, which `Cslib.Logic.PL.CNF.RefutableInWidth.of_restrict` combines.

## Main definitions

* `Cslib.Logic.PL.CNF.Derivation`, `Cslib.Logic.PL.CNF.Derivation.size`: tree-like derivations
  and their number of nodes, providing `Cslib.Logic.InferenceSystem` (`{d | d ∈ φ}⇓c`) and
  `Cslib.Logic.HasInferenceSystem` (`⇓(φ, c)`) instances.
* `Cslib.Logic.PL.CNF.Derivation.toDecisionTree`: the decision tree of a tree-like derivation.
* `Cslib.DecisionTree.FindsFalsifiedClause`: decision trees finding falsified clauses.

## Main results

* `Cslib.Logic.PL.CNF.derives_iff_nonempty_derivation`,
  `Cslib.Logic.PL.CNF.derives_iff_derivableIn`,
  `Cslib.Logic.PL.CNF.derives_iff_derivable`: `φ.Derives c` is equivalent to
  `Nonempty (φ.Derivation c)` and to `InferenceSystem.DerivableIn` / `InferenceSystem.Derivable`.
* `Cslib.Logic.PL.CNF.Derivation.restrict`: restricting a tree-like derivation.
* `Cslib.Logic.PL.CNF.Derivation.exists_size_eq_of_relabel`: a tree-like refutation of a formula
  relabelled along an injective map gives one of the formula with the same number of nodes.
* `Cslib.Logic.PL.CNF.Derivation.findsFalsifiedClause_toDecisionTree`,
  `Cslib.DecisionTree.FindsFalsifiedClause.exists_derivation`,
  `Cslib.DecisionTree.FindsFalsifiedClause.exists_derivation_leafCount_le`: tree-like refutations
  and decision trees finding falsified clauses convert into each other;
  `Cslib.DecisionTree.FindsFalsifiedClause.exists_derivation_rank_le` also bounds the rank.
* `Cslib.Logic.PL.CNF.RefutableInWidth.of_derivation`: short tree-like refutations are narrow.

## References

* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [M. Davis, G. Logemann, D. Loveland, *A machine program for
  theorem-proving*][DavisLogemannLoveland1962]
-/

@[expose] public section

namespace Cslib.Logic.PL

variable {V : Type*} [DecidableEq V]

/-- A **tree-like resolution derivation** of `c` from `φ`: a clause of `φ`, or the resolvent of
the conclusions of two tree-like derivations on a variable occurring positively in the first and
negatively in the second. -/
inductive CNF.Derivation (φ : CNF V) : Clause V → Type _
  /-- A clause of `φ`. -/
  | mem {c : Clause V} (hc : c ∈ φ) : CNF.Derivation φ c
  /-- The resolvent of the conclusions of two derivations. -/
  | resolvent {c₁ c₂ : Clause V} (v : V) (d₁ : CNF.Derivation φ c₁) (d₂ : CNF.Derivation φ c₂)
      (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) : CNF.Derivation φ (c₁.resolvent c₂ v)

namespace CNF

variable {φ : CNF V} {c : Clause V}

namespace Derivation

/-- The number of nodes of a tree-like derivation. -/
def size : {c : Clause V} → φ.Derivation c → ℕ
  | _, mem _ => 1
  | _, resolvent _ d₁ d₂ _ _ => d₁.size + d₂.size + 1

/-- A leaf derivation of a clause of `φ` has size `1`. -/
@[simp] theorem size_mem (hc : c ∈ φ) : (mem hc).size = 1 := rfl

/-- The size of a resolution step is the sum of the sizes of its two subderivations plus `1`. -/
@[simp] theorem size_resolvent {c₁ c₂ : Clause V} (v : V) (d₁ : φ.Derivation c₁)
    (d₂ : φ.Derivation c₂) (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
    (resolvent v d₁ d₂ hv₁ hv₂).size = d₁.size + d₂.size + 1 := rfl

/-- A tree-like derivation has a node. -/
theorem size_pos : {c : Clause V} → (d : φ.Derivation c) → 0 < d.size
  | _, mem _ => Nat.one_pos
  | _, resolvent .. => Nat.succ_pos _

/-- The conclusion of a tree-like derivation is derivable. -/
theorem derives : {c : Clause V} → φ.Derivation c → φ.Derives c
  | _, mem hc => .mem hc
  | _, resolvent v d₁ d₂ hv₁ hv₂ => .resolvent v d₁.derives d₂.derives hv₁ hv₂

/-- A tree-like derivation gives a proof with at most as many lines as it has nodes. -/
theorem exists_isProof : {c : Clause V} → (d : φ.Derivation c) →
    ∃ ls, φ.IsProof ls ∧ c ∈ ls ∧ ls.length ≤ d.size
  | _, mem hc => ⟨[_], IsProof.nil.mem hc, .head _, le_rfl⟩
  | _, resolvent v d₁ d₂ hv₁ hv₂ =>
    let ⟨_, h₁, hc₁, hl₁⟩ := d₁.exists_isProof
    let ⟨_, h₂, hc₂, hl₂⟩ := d₂.exists_isProof
    ⟨_, (h₁.append h₂).resolvent v (List.mem_append_left _ hc₁)
      (List.mem_append_right _ hc₂) hv₁ hv₂, .head _,
      by grind [List.length_cons, List.length_append, size_resolvent]⟩

/-- A tree-like refutation of `s` nodes gives a refutation of at most `s` lines. -/
theorem refutableInSize (d : φ.Derivation []) : φ.RefutableInSize d.size :=
  d.exists_isProof

/-- A clause derived from `φ` with `v` fixed does not mention `v`. -/
theorem fst_ne_of_restrict {v : V} {b : Bool} (d : (φ.restrict v b).Derivation c)
    {l : Literal V} (hl : l ∈ c) : l.1 ≠ v :=
  d.exists_isProof.elim fun _ ⟨h, hc, _⟩ => h.fst_ne_of_restrict hc hl

/-- **Restricting a tree-like derivation.** A tree-like derivation from `φ` of a clause without the
literal `(v, b)` becomes a tree-like derivation from `φ` with `v` fixed to `b`, with at most as many
nodes, of a clause with a subset of its literals. -/
theorem restrict (v : V) (b : Bool) (d : φ.Derivation c) (hvc : (v, b) ∉ c) :
    ∃ (c' : Clause V) (d' : (φ.restrict v b).Derivation c'), (∀ l ∈ c', l ∈ c) ∧
      d'.size ≤ d.size := by
  induction d with
  | mem hc =>
    exact ⟨_, .mem (mem_restrict.2 ⟨_, hc, hvc, rfl⟩), fun _ h => (List.mem_filter.1 h).1, le_rfl⟩
  | @resolvent c₁ c₂ u d₁ d₂ _ _ ih₁ ih₂ =>
    if hv₁ : (v, b) ∈ c₁ then
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Clause.eq_of_mem_of_notMem_resolvent_left hv₁ hvc)
      exact (ih₂ fun h => hvc (Clause.mem_resolvent.2 (.inr ⟨h, by simp⟩))).imp fun _ ⟨e, h, _⟩ =>
        ⟨e, Clause.subset_resolvent_right h (e.fst_ne_of_restrict · rfl), by grind [size_resolvent]⟩
    else if hv₂ : (v, b) ∈ c₂ then
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Clause.eq_of_mem_of_notMem_resolvent_right hv₂ hvc)
      exact (ih₁ hv₁).imp fun _ ⟨e, h, _⟩ =>
        ⟨e, Clause.subset_resolvent_left h (e.fst_ne_of_restrict · rfl), by grind [size_resolvent]⟩
    else
      obtain ⟨c₁', e₁, h₁, _⟩ := ih₁ hv₁
      obtain ⟨c₂', e₂, h₂, _⟩ := ih₂ hv₂
      if hu₁' : (u, true) ∈ c₁' then
        if hu₂' : (u, false) ∈ c₂' then
          exact ⟨_, .resolvent u e₁ e₂ hu₁' hu₂', Clause.resolvent_subset_resolvent h₁ h₂,
            by grind [size_resolvent]⟩
        else exact ⟨c₂', e₂, Clause.subset_resolvent_right h₂ hu₂', by grind [size_resolvent]⟩
      else exact ⟨c₁', e₁, Clause.subset_resolvent_left h₁ hu₁', by grind [size_resolvent]⟩

/-- **Relabelling back a tree-like derivation.** Along an injective map `f`, a tree-like derivation
from `φ.relabel f` is a relabelled tree-like derivation from `φ` with the same number of nodes:
every variable it mentions is `f` of a variable of `φ`, and resolving on `f u` is resolving on
`u`. -/
theorem exists_of_relabel {W : Type*} [DecidableEq W] {f : V → W} (hf : Function.Injective f) :
    {c : Clause W} → (d : (φ.relabel f).Derivation c) →
      ∃ (c' : Clause V) (d' : φ.Derivation c'), c'.relabel f = c ∧ d'.size = d.size
  | _, mem hc => (List.mem_map.1 hc).imp fun _ ⟨hc', heq⟩ => ⟨.mem hc', heq, rfl⟩
  | _, resolvent v d₁ d₂ hv₁ hv₂ => by
    obtain ⟨_, d₁', rfl, hs₁⟩ := exists_of_relabel hf d₁
    obtain ⟨_, d₂', rfl, hs₂⟩ := exists_of_relabel hf d₂
    obtain ⟨u, hu₁, rfl⟩ := Clause.mem_relabel_iff.1 hv₁
    obtain ⟨u', hu₂, hfu⟩ := Clause.mem_relabel_iff.1 hv₂
    exact ⟨_, .resolvent u d₁' d₂' hu₁ (hf hfu ▸ hu₂),
      Clause.relabel_resolvent hf .., by simp [hs₁, hs₂]⟩

/-- A tree-like refutation of `φ.relabel f`, for injective `f`, gives a tree-like refutation of `φ`
with the same number of nodes. -/
theorem exists_size_eq_of_relabel {W : Type*} [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) (d : (φ.relabel f).Derivation []) :
    ∃ d' : φ.Derivation [], d'.size = d.size := by
  obtain ⟨_, d', hc', hs⟩ := exists_of_relabel hf d
  obtain rfl := List.map_eq_nil_iff.1 hc'
  exact ⟨d', hs⟩

/-! ### Decision trees -/

/-- The decision tree of a tree-like derivation: a leaf for each clause of the formula used, and a
query of the resolved variable at each resolution step, answering `false` towards the premise
with the variable positive. -/
def toDecisionTree : {c : Clause V} → φ.Derivation c → DecisionTree V (Clause V)
  | _, mem (c := c) _ => .leaf c
  | _, resolvent v d₁ d₂ _ _ => .node v d₁.toDecisionTree d₂.toDecisionTree

/-- The decision tree of a tree-like derivation has one leaf for each leaf of the derivation. -/
theorem two_mul_leafCount_toDecisionTree :
    {c : Clause V} → (d : φ.Derivation c) → 2 * d.toDecisionTree.leafCount = d.size + 1
  | _, mem _ => rfl
  | _, resolvent _ d₁ d₂ _ _ => by
    grind [toDecisionTree, DecisionTree.leafCount, size_resolvent,
      d₁.two_mul_leafCount_toDecisionTree, d₂.two_mul_leafCount_toDecisionTree]

/-- A tree-like derivation has at most as many leaves as nodes. -/
theorem leafCount_toDecisionTree_le_size {c : Clause V} (d : φ.Derivation c) :
    d.toDecisionTree.leafCount ≤ d.size := by
  grind [d.two_mul_leafCount_toDecisionTree, d.size_pos]

/-- On an assignment falsifying the conclusion of a tree-like derivation, its decision tree reaches
a clause of the formula falsified by the assignment. -/
theorem eval_toDecisionTree : {c : Clause V} → (d : φ.Derivation c) → {σ : V → Bool} →
    c.eval σ = false →
      d.toDecisionTree.eval σ ∈ φ ∧ (d.toDecisionTree.eval σ).eval σ = false
  | _, mem hc, _, hσ => ⟨hc, hσ⟩
  | _, resolvent v d₁ d₂ _ _, σ, hσ => by
    have h0 := (Clause.eval_eq_false_iff σ _).1 hσ
    simp only [toDecisionTree, DecisionTree.eval]
    cases hv : σ v
    · exact d₁.eval_toDecisionTree <| (Clause.eval_eq_false_iff σ _).2 fun l hl =>
        if h : l = (v, true) then by simp [h, hv] else h0 l (Clause.mem_resolvent.2 (.inl ⟨hl, h⟩))
    · exact d₂.eval_toDecisionTree <| (Clause.eval_eq_false_iff σ _).2 fun l hl =>
        if h : l = (v, false) then by simp [h, hv] else h0 l (Clause.mem_resolvent.2 (.inr ⟨hl, h⟩))

end Derivation

/-- A derivable clause has a tree-like derivation, unfolding each shared premise into its own
subtree. -/
theorem Derives.nonempty_derivation (h : φ.Derives c) : Nonempty (φ.Derivation c) :=
  h.rec (fun hc => ⟨.mem hc⟩) fun v _ _ hv₁ hv₂ ih₁ ih₂ =>
    ih₁.elim fun d₁ => ih₂.elim fun d₂ => ⟨.resolvent v d₁ d₂ hv₁ hv₂⟩

/-- A clause is derivable from `φ` if and only if it has a tree-like derivation from `φ`. -/
theorem derives_iff_nonempty_derivation : φ.Derives c ↔ Nonempty (φ.Derivation c) :=
  ⟨Derives.nonempty_derivation, fun ⟨d⟩ => d.derives⟩

/-- Tree-like resolution derivations from `φ` as a `Cslib.Logic.InferenceSystem` indexed by the
clauses of `φ` (`{d // d ∈ φ}⇓c`). -/
instance (φ : CNF V) : InferenceSystem {d // d ∈ φ} (Clause V) where
  derivation := φ.Derivation

/-- Tree-like resolution derivations from `φ` as a `Cslib.Logic.InferenceSystem` indexed by the
clause set `{d | d ∈ φ}` (`{d | d ∈ φ}⇓c`). -/
instance (φ : CNF V) : InferenceSystem ({d | d ∈ φ} : Set (Clause V)) (Clause V) where
  derivation := φ.Derivation

/-- Tree-like resolution derivations as a canonical `Cslib.Logic.HasInferenceSystem` on
formula–clause pairs (`⇓(φ, c)`). -/
instance : HasInferenceSystem (CNF V × Clause V) where
  derivation p := p.1.Derivation p.2

/-- Derivability by resolution is `Cslib.Logic.InferenceSystem.DerivableIn` for the clauses of
`φ`. -/
theorem derives_iff_derivableIn :
    φ.Derives c ↔ InferenceSystem.DerivableIn {d | d ∈ φ} c :=
  derives_iff_nonempty_derivation

/-- Derivability by resolution is `Cslib.Logic.InferenceSystem.Derivable` for the pair `(φ, c)`. -/
theorem derives_iff_derivable :
    φ.Derives c ↔ InferenceSystem.Derivable (φ, c) :=
  derives_iff_nonempty_derivation

end CNF

/-- A decision tree with clauses at its leaves **finds a falsified clause** of `φ` if, on every
assignment, the clause at the leaf it reaches is a clause of `φ` that the assignment falsifies.
These are the search trees of the DPLL procedure on `φ`. -/
def _root_.Cslib.DecisionTree.FindsFalsifiedClause (t : DecisionTree V (Clause V)) (φ : CNF V) :
    Prop :=
  ∀ σ : V → Bool, t.eval σ ∈ φ ∧ (t.eval σ).eval σ = false

namespace CNF

variable {φ : CNF V}

/-- **A tree-like refutation is a DPLL tree**: its decision tree finds a falsified clause. -/
theorem Derivation.findsFalsifiedClause_toDecisionTree (d : φ.Derivation []) :
    d.toDecisionTree.FindsFalsifiedClause φ :=
  fun _ => d.eval_toDecisionTree rfl

omit [DecidableEq V] in
/-- If the negation of `l` is among `(u, s) :: π` and `l` is not `(u, !s)`, it is among `π`. -/
theorem _root_.Cslib.Logic.PL.Literal.negate_mem_of_mem_cons {π : List (Literal V)} {u : V}
    {s : Bool} {l : Literal V} (h : Std.Internal.Sat.Literal.negate l ∈ (u, s) :: π)
    (hne : l ≠ (u, !s)) :
    Std.Internal.Sat.Literal.negate l ∈ π :=
  (List.mem_cons.1 h).resolve_left fun heq => hne <|
    Prod.ext (congrArg Prod.fst heq : l.1 = u)
      ((Bool.not_not l.2).symm.trans (congrArg Bool.not (congrArg Prod.snd heq : (!l.2) = s)))

/-- The induction behind `DecisionTree.FindsFalsifiedClause.exists_derivation`: if `t` finds a
falsified clause of `φ` on the assignments extending the consistent literals `π`, then it
gives a tree-like derivation of a clause falsified by `π`, with at most twice as many nodes as `t`
has leaves and a decision tree of rank at most that of `t`. -/
private theorem exists_derivation_of_eval (φ : CNF V) :
    ∀ (t : DecisionTree V (Clause V)) (π : List (Literal V)),
      (∀ v, (v, true) ∈ π → (v, false) ∉ π) →
      (∀ σ : V → Bool, (∀ l ∈ π, σ l.1 = l.2) → t.eval σ ∈ φ ∧ (t.eval σ).eval σ = false) →
      ∃ (c : Clause V) (d : φ.Derivation c), (∀ l ∈ c, (l.1, !l.2) ∈ π) ∧
        d.size + 1 ≤ 2 * t.leafCount ∧ d.toDecisionTree.rank ≤ t.rank
  | .leaf c, π, hπ, ht => by
    let σ₀ : V → Bool := fun x => decide ((x, true) ∈ π)
    have hσ₀ : ∀ l ∈ π, σ₀ l.1 = l.2 := fun ⟨_, b⟩ _ => by
      cases b <;> simp only [σ₀, decide_eq_false_iff_not, decide_eq_true_eq] <;> grind
    refine ⟨c, .mem (ht σ₀ hσ₀).1, fun ⟨u, a⟩ hl => by_contra fun hna => ?_, le_rfl, le_rfl⟩
    have := (ht (Function.update σ₀ u a) fun ⟨_, _⟩ _ => by grind [Function.update_apply]).2
    simpa using (Clause.eval_eq_false_iff _ c).1 this _ hl
  | .node u t₀ t₁, π, hπ, ht => by
    have hr₀ := DecisionTree.rank_left_le_rank_node u t₀ t₁
    have hr₁ := DecisionTree.rank_right_le_rank_node u t₀ t₁
    if hu₁ : (u, true) ∈ π then
      exact (exists_derivation_of_eval φ t₁ π hπ fun σ hσ => by
        simpa [DecisionTree.eval, hσ _ hu₁] using ht σ hσ).imp fun _ ⟨d, hc, _, hr⟩ =>
        ⟨d, hc, by grind [DecisionTree.leafCount], hr.trans hr₁⟩
    else if hu₀ : (u, false) ∈ π then
      exact (exists_derivation_of_eval φ t₀ π hπ fun σ hσ => by
        simpa [DecisionTree.eval, hσ _ hu₀] using ht σ hσ).imp fun _ ⟨d, hc, _, hr⟩ =>
        ⟨d, hc, by grind [DecisionTree.leafCount], hr.trans hr₀⟩
    else
      obtain ⟨c₀, d₀, hc₀, _, hk₀⟩ := exists_derivation_of_eval φ t₀ ((u, false) :: π) (by grind)
        fun σ hσ => by simpa [DecisionTree.eval, hσ _ (.head _)] using ht σ (hσ · <| .tail _ ·)
      obtain ⟨c₁, d₁, hc₁, _, hk₁⟩ := exists_derivation_of_eval φ t₁ ((u, true) :: π) (by grind)
        fun σ hσ => by simpa [DecisionTree.eval, hσ _ (.head _)] using ht σ (hσ · <| .tail _ ·)
      if hv₀ : (u, true) ∈ c₀ then
        if hv₁ : (u, false) ∈ c₁ then
          exact ⟨_, .resolvent u d₀ d₁ hv₀ hv₁,
            fun _ _ => by grind [Clause.mem_resolvent, Literal.negate_mem_of_mem_cons],
            by grind [Derivation.size_resolvent, DecisionTree.leafCount],
            DecisionTree.rank_node_le_rank_node hk₀ hk₁⟩
        else exact ⟨c₁, d₁, fun _ _ => by grind [Literal.negate_mem_of_mem_cons],
          by grind [DecisionTree.leafCount], hk₁.trans hr₁⟩
      else exact ⟨c₀, d₀, fun _ _ => by grind [Literal.negate_mem_of_mem_cons],
        by grind [DecisionTree.leafCount], hk₀.trans hr₀⟩

end CNF

/-- **A DPLL tree is a tree-like refutation, preserving rank**: a decision tree finding a
falsified clause of `φ` gives a tree-like refutation of `φ` with fewer nodes than twice its number
of leaves, whose decision tree has rank at most that of the given tree. -/
theorem _root_.Cslib.DecisionTree.FindsFalsifiedClause.exists_derivation_rank_le {φ : CNF V}
    {t : DecisionTree V (Clause V)} (ht : t.FindsFalsifiedClause φ) :
    ∃ d : φ.Derivation [], d.size + 1 ≤ 2 * t.leafCount ∧ d.toDecisionTree.rank ≤ t.rank := by
  obtain ⟨c, d, hc, hsize, hrank⟩ := CNF.exists_derivation_of_eval φ t [] (by simp) fun σ _ => ht σ
  obtain rfl : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by simpa using hc l hl
  exact ⟨d, hsize, hrank⟩

/-- **A DPLL tree is a tree-like refutation**: a decision tree finding a falsified clause of `φ`
gives a tree-like refutation of `φ` with fewer nodes than twice its number of leaves. -/
theorem _root_.Cslib.DecisionTree.FindsFalsifiedClause.exists_derivation {φ : CNF V}
    {t : DecisionTree V (Clause V)} (ht : t.FindsFalsifiedClause φ) :
    ∃ d : φ.Derivation [], d.size + 1 ≤ 2 * t.leafCount :=
  ht.exists_derivation_rank_le.imp fun _ h => h.1

/-- **A DPLL tree has as many leaves as a tree-like refutation**: a decision tree finding a
falsified clause of `φ` gives a tree-like refutation of `φ` with at most as many leaves. -/
theorem _root_.Cslib.DecisionTree.FindsFalsifiedClause.exists_derivation_leafCount_le
    {φ : CNF V} {t : DecisionTree V (Clause V)} (ht : t.FindsFalsifiedClause φ) :
    ∃ d : φ.Derivation [], d.toDecisionTree.leafCount ≤ t.leafCount :=
  ht.exists_derivation.imp fun d h => by have := d.two_mul_leafCount_toDecisionTree; omega

namespace CNF

/-! ### Short tree-like refutations are narrow -/

/-- **Short tree-like refutations are narrow** [Ben-Sasson and Wigderson, Theorem 3.3]
[BenSassonWigderson2001]. A formula whose clauses have width at most `k`, with a tree-like
refutation of at most `2 ^ b` nodes, is refutable in width at most `k + b`. -/
theorem RefutableInWidth.of_derivation {φ : CNF V} {k b : ℕ}
    (hk : ∀ c ∈ φ, c.width ≤ k) {c : Clause V} (d : φ.Derivation c) (hc : c = [])
    (hd : d.size ≤ 2 ^ b) : φ.RefutableInWidth (k + b) :=
  match c, d, hc, hd with
  | _, .mem hmem, rfl, _ => ⟨[[]], IsProof.nil.mem hmem, .head _, by simp⟩
  | _, @Derivation.resolvent _ _ _ c₁ c₂ v d₁ d₂ _ _, hc, hd => by
    simp only [Derivation.size_resolvent] at hd
    have rnil (γ : Bool) {c : Clause V} (d' : φ.Derivation c) (hl : ∀ l ∈ c, l = (v, !γ)) :
        ∃ d'' : (φ.restrict v γ).Derivation [], d''.size ≤ d'.size := by
      obtain ⟨c', d'', hs, hsz⟩ := d'.restrict v γ fun h => by simpa using hl _ h
      obtain rfl := List.eq_nil_iff_forall_not_mem.2 fun l hm =>
        d''.fst_ne_of_restrict hm (by rw [hl l (hs l hm)])
      exact ⟨d'', hsz⟩
    obtain ⟨d₁', _⟩ := rnil false d₁ fun _ hl =>
      Clause.eq_of_mem_of_notMem_resolvent_left hl (hc ▸ List.not_mem_nil)
    obtain ⟨d₂', _⟩ := rnil true d₂ fun _ hl =>
      Clause.eq_of_mem_of_notMem_resolvent_right hl (hc ▸ List.not_mem_nil)
    rcases b with _ | b
    · grind [d₁.size_pos]
    have go (γ : Bool) (e₁ : (φ.restrict v γ).Derivation []) (e₂ : (φ.restrict v !γ).Derivation [])
        (h1 : e₁.size < d₁.size + d₂.size + 1) (h2 : e₂.size < d₁.size + d₂.size + 1)
        (hb1 : e₁.size ≤ 2 ^ b) (hb2 : e₂.size ≤ 2 ^ (b + 1)) :=
      RefutableInWidth.of_restrict (w := k + b) (b := γ) (fun c hc => (hk c hc).trans (by omega))
        (of_derivation (k := k) (b := b) (fun _ => width_le_of_mem_restrict hk) e₁ rfl hb1)
        (of_derivation (k := k) (b := b + 1) (fun _ => width_le_of_mem_restrict hk) e₂ rfl hb2)
    if h₁ : d₁.size ≤ 2 ^ b then
      exact go false d₁' d₂' (by omega) (by omega) (by omega) (by omega)
    else exact go true d₂' d₁' (by omega) (by omega) (by rw [pow_succ] at hd; omega) (by omega)
termination_by d.size
decreasing_by all_goals simpa only [Derivation.size_resolvent] using ‹_›

end CNF

end Cslib.Logic.PL
