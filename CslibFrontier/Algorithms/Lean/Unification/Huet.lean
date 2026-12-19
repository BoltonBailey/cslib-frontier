/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.TermRewriting.RankedTermGraph
import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
import CslibFrontier.Foundations.TermRewriting.TermGraph

/-!
# Sequential term-graph unification

This implementation adapts `RATIO` and `CYCLE` from [Huet1976],
§§5.7.2–5.7.3, printed pp. 5-45–5-51. The worklist implementation stores a flat
labeling of the current classes. A class containing a constructor is represented by a constructor
vertex. On a merge of two constructor classes, the discarded constructor supplies
one request per argument. The final cycle test takes a depth-first finishing
order and checks the quotient's edges against it. The resource bound counts
worklist pops.

## Main definitions

* `RankedTermGraph.Sequential.run`: worklist saturation followed by the cycle test.

## Main results

* `Cslib.TermRewriting.RankedTermGraph.Sequential.run_isSome_iff`: acceptance is equivalent to
  finite solvability.
* `Cslib.TermRewriting.RankedTermGraph.Sequential.run_labels_spec`: the returned flat labels
  represent the least downward equivalence.
* `Cslib.TermRewriting.RankedTermGraph.Sequential.run_pops_le`: original requests and constructor
  slots bound the number of worklist pops.
-/

public section

namespace Cslib.TermRewriting.RankedTermGraph

open FirstOrder FirstOrder.Language
open scoped BigOperators

variable {L : Language} {n : ℕ}

namespace Sequential

/-- The result of a sequential unification run, with the number of popped requests. -/
structure Result (n : ℕ) where
  /-- The flat representative map on success. -/
  labels : Option (Fin n → Fin n)
  /-- The number of requests removed from the worklist. -/
  pops : ℕ

open Node (arity)

private def redirect (labels : Fin n → Fin n) (drop keep : Fin n) : Fin n → Fin n :=
  fun x => if labels x = drop then keep else labels x

private def Contains (labels : Fin n → Fin n) (requests : List (Fin n × Fin n))
    (s : Setoid (Fin n)) : Prop :=
  (∀ v, s.r v (labels v)) ∧ ∀ ⦃a b⦄, (a, b) ∈ requests → s.r a b

private structure Join (G : RankedTermGraph L (Fin n)) (left right : Fin n) where
  drop : Fin n
  keep : Fin n
  orientation : (drop = left ∧ keep = right) ∨ (drop = right ∧ keep = left)
  equations : List (Fin n × Fin n)
  length_eq : equations.length = arity (G.node drop)
  preservesAnchor {k} {f : L.Functions k} {children : Fin k → Fin n} :
    G.node drop = .app f children →
      ∃ other, G.node keep = .app f other ∧ ∀ i, (children i, other i) ∈ equations
  implied (s : Setoid (Fin n)) :
    G.ChildClosed s → s.r drop keep → ∀ ⦃a b⦄, (a, b) ∈ equations → s.r a b

private inductive Comparison (G : RankedTermGraph L (Fin n)) (left right : Fin n) where
  | clash (incompatible : ∀ s : Setoid (Fin n), G.ClashFree s → s.r left right → False)
  | join (plan : Join G left right)

private def discardVariable (G : RankedTermGraph L (Fin n)) (left right drop keep : Fin n)
    (orientation : (drop = left ∧ keep = right) ∨ (drop = right ∧ keep = left))
    (h : G.node drop = .var) : Join G left right where
  drop := drop
  keep := keep
  orientation := orientation
  equations := []
  length_eq := by simp [h, arity]
  preservesAnchor he := by rw [h] at he; cases he
  implied _ _ _ _ _ he := by simp at he

section Worklist

variable [∀ k, DecidableEq (L.Functions k)]

private def compare (G : RankedTermGraph L (Fin n)) (left right : Fin n) :
    Comparison G left right :=
  match hl : G.node left, hr : G.node right with
  | .var, _ => .join (discardVariable G left right left right (Or.inl ⟨rfl, rfl⟩) hl)
  | _, .var => .join (discardVariable G left right right left (Or.inr ⟨rfl, rfl⟩) hr)
  | .app (arity := k) f xs, .app (arity := m) g ys =>
    if same : (⟨k, f⟩ : Σ j, L.Functions j) = ⟨m, g⟩ then by
      obtain ⟨rfl, rfl⟩ := Sigma.mk.inj same
      exact .join
        { drop := right
          keep := left
          orientation := Or.inr ⟨rfl, rfl⟩
          equations := List.ofFn fun i => (ys i, xs i)
          length_eq := by simp [hr, arity]
          preservesAnchor := by
            intro j symbol children hn
            rw [hr] at hn
            cases hn
            exact ⟨xs, hl, fun i => List.mem_ofFn.mpr ⟨i, rfl⟩⟩
          implied := by
            intro s closed hRelated a b hPair
            obtain ⟨i, hi⟩ := List.mem_ofFn.mp hPair
            cases hi
            exact closed hr hl hRelated i }
    else .clash fun _ compatible related => same (compatible hl hr related)

private def worklist (G : RankedTermGraph L (Fin n)) :
    ℕ → (Fin n → Fin n) → List (Fin n × Fin n) → Result n
  | _, labels, [] => ⟨some labels, 0⟩
  | 0, _, _ :: _ => ⟨none, 0⟩
  | fuel + 1, labels, (a, b) :: pending =>
      let left := labels a
      let right := labels b
      let result :=
        if left = right then worklist G fuel labels pending
        else
          match compare G left right with
          | .clash _ => ⟨none, 0⟩
          | .join plan =>
            worklist G fuel (redirect labels plan.drop plan.keep) (plan.equations ++ pending)
      ⟨result.labels, result.pops + 1⟩

/-- Saturate the requests or reject a constructor clash, without checking for cycles. -/
private def ratio (G : RankedTermGraph L (Fin n)) (requests : List (Fin n × Fin n)) : Result n :=
  worklist G (requests.length + childSlots G) id requests

private theorem worklist_pops_le (G : RankedTermGraph L (Fin n)) (fuel : ℕ)
    (labels : Fin n → Fin n) (pending : List (Fin n × Fin n)) :
    (worklist G fuel labels pending).pops ≤ fuel := by
  induction fuel generalizing labels pending with
  | zero => cases pending <;> simp [worklist]
  | succ fuel ih =>
    cases pending with
    | nil => simp [worklist]
    | cons request pending =>
      rcases request with ⟨a, b⟩
      simp only [worklist]
      split
      · exact Nat.succ_le_succ (ih _ _)
      · split
        · exact Nat.succ_le_succ (Nat.zero_le _)
        · exact Nat.succ_le_succ (ih _ _)

end Worklist

private structure Invariant (G : RankedTermGraph L (Fin n)) (original : List (Fin n × Fin n))
    (labels : Fin n → Fin n) (pending : List (Fin n × Fin n)) : Prop where
  flat : ∀ v, labels (labels v) = labels v
  keepsOriginal (s : Setoid (Fin n)) (h : Contains labels pending s) :
    ∀ ⦃a b⦄, (a, b) ∈ original → s.r a b
  anchor (s : Setoid (Fin n)) (h : Contains labels pending s)
      {vertex k} {f : L.Functions k} {xs : Fin k → Fin n} :
    G.node vertex = .app f xs →
      ∃ ys, G.node (labels vertex) = .app f ys ∧ ∀ i, s.r (xs i) (ys i)
  below : Contains labels pending (G.closure original)

private theorem invariant_id (G : RankedTermGraph L (Fin n)) (requests : List (Fin n × Fin n)) :
    Invariant G requests id requests where
  flat := fun _ => rfl
  keepsOriginal _ h := h.2
  anchor s _ := by
    intro vertex k symbol children hn
    exact ⟨_, hn, fun _ => s.refl _⟩
  below := ⟨fun _ => (G.closure requests).refl _, fun {_ _} h => closure_request h⟩

private theorem contains_cons_of_same {labels : Fin n → Fin n} {s : Setoid (Fin n)}
    {a b : Fin n} {pending : List (Fin n × Fin n)}
    (he : labels a = labels b) (h : Contains labels pending s) :
    Contains labels ((a, b) :: pending) s := by
  refine ⟨h.1, ?_⟩
  intro x y hx
  rcases List.mem_cons.mp hx with hxy | hp
  · cases hxy
    exact s.trans (h.1 a) (s.symm (he ▸ h.1 b))
  · exact h.2 hp

private theorem invariant_tail {G : RankedTermGraph L (Fin n)}
    {original pending : List (Fin n × Fin n)}
    {labels : Fin n → Fin n} {a b : Fin n} (he : labels a = labels b)
    (h : Invariant G original labels ((a, b) :: pending)) :
    Invariant G original labels pending where
  flat := h.flat
  keepsOriginal s hs := h.keepsOriginal s (contains_cons_of_same he hs)
  anchor s hs := h.anchor s (contains_cons_of_same he hs)
  below := ⟨h.below.1, fun {_ _} hp => h.below.2 (List.mem_cons_of_mem _ hp)⟩

private theorem Join.related {G : RankedTermGraph L (Fin n)} {left right : Fin n}
    (plan : Join G left right) (s : Setoid (Fin n)) :
    s.r plan.drop plan.keep ↔ s.r left right := by
  rcases plan.orientation with ⟨hd, hk⟩ | ⟨hd, hk⟩
  · rw [hd, hk]
  · rw [hd, hk]
    exact ⟨s.symm, s.symm⟩

private theorem Join.fixed {G : RankedTermGraph L (Fin n)} {labels : Fin n → Fin n}
    {a b : Fin n} (plan : Join G (labels a) (labels b)) (h : ∀ v, labels (labels v) = labels v) :
    labels plan.drop = plan.drop ∧ labels plan.keep = plan.keep := by
  rcases plan.orientation with ⟨hd, hk⟩ | ⟨hd, hk⟩
  · rw [hd, hk]
    exact ⟨h a, h b⟩
  · rw [hd, hk]
    exact ⟨h b, h a⟩

private theorem Join.ne {G : RankedTermGraph L (Fin n)} {left right : Fin n}
    (plan : Join G left right) (h : left ≠ right) : plan.drop ≠ plan.keep := by
  rcases plan.orientation with ⟨hd, hk⟩ | ⟨hd, hk⟩
  · simpa [hd, hk] using h
  · simpa [hd, hk] using h.symm

private theorem redirect_flat {labels : Fin n → Fin n} {drop keep : Fin n}
    (flat : ∀ v, labels (labels v) = labels v)
    (hkeep : labels keep = keep) (hne : drop ≠ keep) :
    ∀ v, redirect labels drop keep (redirect labels drop keep v) =
      redirect labels drop keep v := by
  intro x
  by_cases hx : labels x = drop
  · simp [redirect, hx, hkeep, hne.symm]
  · simp [redirect, hx, flat x]

private theorem Join.contains_before {G : RankedTermGraph L (Fin n)} {labels : Fin n → Fin n}
    {a b : Fin n} {pending : List (Fin n × Fin n)}
    (plan : Join G (labels a) (labels b)) (hdrop : labels plan.drop = plan.drop)
    {s : Setoid (Fin n)}
    (h : Contains (redirect labels plan.drop plan.keep) (plan.equations ++ pending) s) :
    Contains labels ((a, b) :: pending) s := by
  have hdk : s.r plan.drop plan.keep := by simpa [redirect, hdrop] using h.1 plan.drop
  have hlabels (v : Fin n) : s.r v (labels v) := by
    by_cases hv : labels v = plan.drop
    · have hvk : s.r v plan.keep := by simpa [redirect, hv] using h.1 v
      rw [hv]
      exact s.trans hvk (s.symm hdk)
    · simpa [redirect, hv] using h.1 v
  refine ⟨hlabels, ?_⟩
  intro x y hxy
  rcases List.mem_cons.mp hxy with he | hp
  · cases he
    exact s.trans (hlabels a) (s.trans ((plan.related s).mp hdk) (s.symm (hlabels b)))
  · exact h.2 (List.mem_append_right _ hp)

private theorem Join.contains_after {G : RankedTermGraph L (Fin n)} {labels : Fin n → Fin n}
    {a b : Fin n} {pending : List (Fin n × Fin n)} (plan : Join G (labels a) (labels b))
    {s : Setoid (Fin n)} (hclosed : G.ChildClosed s)
    (h : Contains labels ((a, b) :: pending) s) :
    Contains (redirect labels plan.drop plan.keep) (plan.equations ++ pending) s := by
  have hroot : s.r (labels a) (labels b) :=
    s.trans (s.symm (h.1 a)) (s.trans (h.2 (List.mem_cons_self ..)) (h.1 b))
  have hdk := (plan.related s).mpr hroot
  constructor
  · intro v
    by_cases hv : labels v = plan.drop
    · simpa [redirect, hv] using s.trans (h.1 v) (hv ▸ hdk)
    · simpa [redirect, hv] using h.1 v
  · intro a b hp
    rcases List.mem_append.mp hp with hnew | hold
    · exact plan.implied s hclosed hdk hnew
    · exact h.2 (List.mem_cons_of_mem _ hold)

private theorem Join.invariant {G : RankedTermGraph L (Fin n)}
    {original pending : List (Fin n × Fin n)}
    {labels : Fin n → Fin n} {a b : Fin n} (plan : Join G (labels a) (labels b))
    (hne : labels a ≠ labels b) (h : Invariant G original labels ((a, b) :: pending)) :
    Invariant G original (redirect labels plan.drop plan.keep) (plan.equations ++ pending) := by
  obtain ⟨hdrop, hkeep⟩ := plan.fixed h.flat
  refine ⟨redirect_flat h.flat hkeep (plan.ne hne), ?_, ?_, ?_⟩
  · intro s hs
    exact h.keepsOriginal s (plan.contains_before hdrop hs)
  · intro s hs vertex k f xs hn
    obtain ⟨ys, hy, hchildren⟩ := h.anchor s (plan.contains_before hdrop hs) hn
    by_cases hv : labels vertex = plan.drop
    · obtain ⟨zs, hz, hchild⟩ := plan.preservesAnchor (hv ▸ hy)
      exact ⟨zs, by simpa [redirect, hv] using hz,
        fun i => s.trans (hchildren i) (hs.2 (List.mem_append_left _ (hchild i)))⟩
    · exact ⟨ys, by simpa [redirect, hv] using hy, hchildren⟩
  · exact plan.contains_after (G.closure_childClosed original) h.below

private def liveSlots (G : RankedTermGraph L (Fin n)) (labels : Fin n → Fin n) : ℕ :=
  ∑ v, if labels v = v then arity (G.node v) else 0

private def potential (G : RankedTermGraph L (Fin n)) (labels : Fin n → Fin n)
    (pending : List (Fin n × Fin n)) : ℕ :=
  pending.length + liveSlots G labels

private theorem liveSlots_redirect (G : RankedTermGraph L (Fin n)) {labels : Fin n → Fin n}
    {drop keep : Fin n} (hdrop : labels drop = drop) (hkeep : labels keep = keep)
    (hne : drop ≠ keep) :
    liveSlots G (redirect labels drop keep) + arity (G.node drop) = liveSlots G labels := by
  let before (v : Fin n) := if labels v = v then arity (G.node v) else 0
  let after (v : Fin n) := if redirect labels drop keep v = v then arity (G.node v) else 0
  have heq : (∑ v ∈ Finset.univ.erase drop, after v) =
      ∑ v ∈ Finset.univ.erase drop, before v := by
    apply Finset.sum_congr rfl
    intro v hv
    have hvd := (Finset.mem_erase.mp hv).1
    by_cases h : labels v = drop
    · have hkv : keep ≠ v := by
        intro he
        exact hne (h.symm.trans (he ▸ hkeep))
      simp [before, after, redirect, h, hkv, hvd.symm]
    · simp [before, after, redirect, h]
  have hBefore : before drop = arity (G.node drop) := by simp [before, hdrop]
  have hAfter : after drop = 0 := by simp [after, redirect, hdrop, hne.symm]
  change (∑ v, after v) + arity (G.node drop) = ∑ v, before v
  rw [← Finset.sum_erase_add Finset.univ after (Finset.mem_univ drop),
    ← Finset.sum_erase_add Finset.univ before (Finset.mem_univ drop), heq, hBefore, hAfter,
    add_zero]

private theorem Join.potential_decreases {G : RankedTermGraph L (Fin n)} {labels : Fin n → Fin n}
    {a b : Fin n} {pending : List (Fin n × Fin n)} (plan : Join G (labels a) (labels b))
    (flat : ∀ v, labels (labels v) = labels v) (hne : labels a ≠ labels b) :
    potential G (redirect labels plan.drop plan.keep) (plan.equations ++ pending) + 1 =
      potential G labels ((a, b) :: pending) := by
  obtain ⟨hdrop, hkeep⟩ := plan.fixed flat
  have hsum := liveSlots_redirect G hdrop hkeep (plan.ne hne)
  simp only [potential, List.length_append, List.length_cons, plan.length_eq]
  omega

private structure Saturated (G : RankedTermGraph L (Fin n)) (requests : List (Fin n × Fin n))
    (labels : Fin n → Fin n) : Prop where
  flat : ∀ v, labels (labels v) = labels v
  sameClasses : Setoid.ker labels = G.closure requests
  clashFree : G.ClashFree (Setoid.ker labels)
  anchor {vertex k} {symbol : L.Functions k} {children : Fin k → Fin n} :
    G.node vertex = .app symbol children →
      ∃ other, G.node (labels vertex) = .app symbol other

private theorem saturated_of_empty {G : RankedTermGraph L (Fin n)} {requests : List (Fin n × Fin n)}
    {labels : Fin n → Fin n} (inv : Invariant G requests labels []) :
    Saturated G requests labels := by
  let s := Setoid.ker labels
  have hs : Contains labels [] s := ⟨fun v => (inv.flat v).symm, by simp⟩
  have hclosed : G.ChildClosed s := by
    intro a b k f xs ys ha hb he i
    obtain ⟨as', ha', hxa⟩ := inv.anchor s hs ha
    obtain ⟨bs', hb', hyb⟩ := inv.anchor s hs hb
    have hAnchor : Node.app f as' = .app f bs' := ha'.symm.trans (he ▸ hb')
    have hArgs : as' = bs' := eq_of_heq (Node.app.inj hAnchor).2.2
    subst bs'
    exact s.trans (hxa i) (s.symm (hyb i))
  refine ⟨inv.flat, ?_, ?_, ?_⟩
  · apply Setoid.ext
    intro a b
    constructor
    · intro he
      exact (G.closure requests).trans (inv.below.1 a)
        ((G.closure requests).symm (he ▸ inv.below.1 b))
    · intro he
      exact G.closure_le (inv.keepsOriginal s hs) hclosed he
  · intro a b k m f g xs ys ha hb he
    obtain ⟨_, ha', _⟩ := inv.anchor s hs ha
    obtain ⟨_, hb', _⟩ := inv.anchor s hs hb
    have hAnchor := ha'.symm.trans (he ▸ hb')
    let head : Node L (Fin n) → Option (Σ k, L.Functions k)
      | .var => none
      | .app (arity := arity) symbol _ => some ⟨arity, symbol⟩
    exact Option.some.inj (congrArg head hAnchor)
  · intro vertex k symbol children hn
    obtain ⟨other, he, _⟩ := inv.anchor s hs hn
    exact ⟨other, he⟩

private def CorrectRatio (G : RankedTermGraph L (Fin n)) (requests : List (Fin n × Fin n))
    (result : Result n) : Prop :=
  match result.labels with
  | none => ¬G.ClashFree (G.closure requests)
  | some labels => Saturated G requests labels

section WorklistCorrect

variable [∀ k, DecidableEq (L.Functions k)]

private theorem correct_worklist (G : RankedTermGraph L (Fin n)) (original : List (Fin n × Fin n))
    (fuel : ℕ) (labels : Fin n → Fin n) (pending : List (Fin n × Fin n))
    (inv : Invariant G original labels pending) (hFuel : potential G labels pending ≤ fuel) :
    CorrectRatio G original (worklist G fuel labels pending) := by
  induction fuel generalizing labels pending with
  | zero =>
    cases pending with
    | nil => exact saturated_of_empty inv
    | cons request pending => simp [potential] at hFuel
  | succ fuel ih =>
    cases pending with
    | nil => exact saturated_of_empty inv
    | cons request pending =>
      rcases request with ⟨a, b⟩
      by_cases he : labels a = labels b
      · have hh := ih labels pending (invariant_tail he inv) (by
          simp only [potential, List.length_cons] at hFuel ⊢
          omega)
        simpa only [worklist, ite_eq_left he, CorrectRatio] using hh
      · cases hPlan : compare G (labels a) (labels b) with
        | clash incompatible =>
          simp only [worklist, ite_eq_right he, hPlan, CorrectRatio]
          intro hclash
          let s := G.closure original
          have h := inv.below
          exact incompatible s hclash
            (s.trans (s.symm (h.1 a)) (s.trans (h.2 (List.mem_cons_self ..)) (h.1 b)))
        | join plan =>
          have hstep := plan.potential_decreases (pending := pending) inv.flat he
          have hh := ih _ _ (plan.invariant he inv) (by omega)
          simpa only [worklist, ite_eq_right he, hPlan, CorrectRatio] using hh

private theorem correct_ratio (G : RankedTermGraph L (Fin n)) (requests : List (Fin n × Fin n)) :
    CorrectRatio G requests (ratio G requests) := by
  apply correct_worklist G requests _ _ _ (invariant_id G requests)
  simp [potential, liveSlots, childSlots, id]

end WorklistCorrect

open Cslib.Algorithms.Lean.DFS
open scoped List

private def representativeChildren (G : RankedTermGraph L (Fin n)) (labels : Fin n → Fin n)
    (parent : Fin n) : List (Fin n) :=
  if labels parent = parent then
    match G.node parent with
    | .var => []
    | .app _ children => List.ofFn (labels ∘ children)
  else []

private theorem edge_to_swappedChild {G : RankedTermGraph L (Fin n)}
    {requests : List (Fin n × Fin n)}
    {labels : Fin n → Fin n} (sat : Saturated G requests labels)
    {parent child : Fin n} (h : Edge (representativeChildren G labels) parent child) :
    (G.quotientGraph (Setoid.ker labels)).Child
      (Quotient.mk (Setoid.ker labels) child) (Quotient.mk (Setoid.ker labels) parent) := by
  change child ∈ representativeChildren G labels parent at h
  by_cases hParent : labels parent = parent
  · cases hg : G.node parent with
    | var => simp [representativeChildren, hParent, hg] at h
    | app f children =>
      have hm : child ∈ List.ofFn (labels ∘ children) := by
        simpa [representativeChildren, hParent, hg] using h
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      have hClosed : G.ChildClosed (Setoid.ker labels) :=
        sat.sameClasses ▸ G.closure_childClosed requests
      exact ⟨_, f, _, quotientGraph_app sat.clashFree hClosed hg, i,
        Quotient.sound (sat.flat (children i)).symm⟩
  · simp [representativeChildren, hParent] at h

private theorem swappedChild_to_edge
    {G : RankedTermGraph L (Fin n)} {requests : List (Fin n × Fin n)}
    {labels : Fin n → Fin n} (sat : Saturated G requests labels)
    {parent child : Quotient (Setoid.ker labels)}
    (h : (G.quotientGraph (Setoid.ker labels)).Child child parent) :
    Edge (representativeChildren G labels) (Setoid.kerLift labels parent)
      (Setoid.kerLift labels child) := by
  obtain ⟨k, f, children, hnode, i, rfl⟩ := h
  obtain ⟨v, args, hv, rfl, rfl⟩ := app_of_quotientGraph_app hnode
  obtain ⟨other, hroot⟩ := sat.anchor hv
  change labels (args i) ∈ representativeChildren G labels (labels v)
  simp only [representativeChildren, sat.flat v, ite_eq_left, hroot, List.mem_ofFn]
  have hClosed : G.ChildClosed (Setoid.ker labels) :=
    sat.sameClasses ▸ G.closure_childClosed requests
  exact ⟨i, hClosed hroot hv (sat.flat v) i⟩

private theorem acyclic_representativeChildren_iff
    {G : RankedTermGraph L (Fin n)} {requests : List (Fin n × Fin n)}
    {labels : Fin n → Fin n} (sat : Saturated G requests labels) :
    Relation.Acyclic (Edge (representativeChildren G labels)) ↔
      Relation.Acyclic (G.quotientGraph (Setoid.ker labels)).Child := by
  let child := (G.quotientGraph (Setoid.ker labels)).Child
  constructor
  · intro h
    constructor
    intro vertex cycle
    have back : Relation.TransGen (Function.swap child) vertex vertex :=
      Relation.TransGen.swap vertex vertex cycle
    exact h.irrefl (Setoid.kerLift labels vertex)
      (Relation.TransGen.lift (Setoid.kerLift labels) (fun _ _ => swappedChild_to_edge sat)
        vertex vertex back)
  · intro h
    constructor
    intro vertex cycle
    let q := Quotient.mk (Setoid.ker labels) vertex
    have back : Relation.TransGen (Function.swap child) q q :=
      Relation.TransGen.lift (p := Function.swap child) (Quotient.mk (Setoid.ker labels))
        (fun _ _ => edge_to_swappedChild sat) vertex vertex cycle
    exact h.irrefl q (Relation.TransGen.swap q q back)

/-- Check the edge-order condition on the reverse finishing order of a serial DFS. -/
private def cycleFree (adj : Fin n → List (Fin n)) : Bool :=
  let vertices := List.finRange n
  let order := topologicalSort adj vertices
  vertices.all fun a => (adj a).all fun b => decide ([a, b] <+ order)

private theorem cycleFree_iff (adj : Fin n → List (Fin n)) :
    cycleFree adj = true ↔ Relation.Acyclic (Edge adj) := by
  let vertices := List.finRange n
  let order := topologicalSort adj vertices
  have hall : ∀ v, v ∈ vertices := List.mem_finRange
  change vertices.all (fun a => (adj a).all (fun b => decide ([a, b] <+ order))) = true ↔ _
  rw [← isTopologicalOrder_topologicalSort_iff (adj := adj) hall]
  constructor
  · intro h
    refine ⟨nodup_topologicalSort hall, mem_topologicalSort hall, ?_⟩
    intro a b hab
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h a (hall a)) b hab)
  · intro h
    exact List.all_eq_true.mpr fun a _ =>
      List.all_eq_true.mpr fun b hab => decide_eq_true (h.sublist a b hab)

private theorem cycleFree_representatives_iff
    {G : RankedTermGraph L (Fin n)} {requests : List (Fin n × Fin n)}
    {labels : Fin n → Fin n} (sat : Saturated G requests labels) :
    cycleFree (representativeChildren G labels) = true ↔
      Relation.Acyclic (G.quotientGraph (G.closure requests)).Child := by
  rw [cycleFree_iff, acyclic_representativeChildren_iff sat, sat.sameClasses]

section Run

variable [∀ k, DecidableEq (L.Functions k)]

/-- An adaptation of Huet's worklist with flat class labels and a final DFS cycle check. -/
def run (G : RankedTermGraph L (Fin n)) (requests : List (Fin n × Fin n)) : Result n :=
  let result := ratio G requests
  match result.labels with
  | none => result
  | some labels =>
      if cycleFree (representativeChildren G labels) then result else {result with labels := none}

/-- The sequential worklist pops at most the initial requests plus the graph's
child slots. A pop counts one worklist iteration, which can relabel a class. -/
theorem run_pops_le (G : RankedTermGraph L (Fin n)) (requests : List (Fin n × Fin n)) :
    (run G requests).pops ≤ requests.length + childSlots G := by
  have bound : (ratio G requests).pops ≤ requests.length + childSlots G :=
    worklist_pops_le G _ _ _
  simp only [run]
  split
  · exact bound
  · split <;> exact bound

/-- The sequential algorithm accepts exactly the graphs with a finite solution. -/
theorem run_isSome_iff (G : RankedTermGraph L (Fin n)) (requests : List (Fin n × Fin n)) :
    (run G requests).labels.isSome = true ↔
      ∃ value : Fin n → L.Term (Quotient (G.closure requests)), G.IsModel requests value := by
  rw [G.exists_isModel_iff_clashFree_acyclic]
  cases hr : (ratio G requests).labels with
  | none =>
    have hNoClash : ¬G.ClashFree (G.closure requests) := by
      simpa only [CorrectRatio, hr] using correct_ratio G requests
    simp [run, hr, hNoClash]
  | some labels =>
    have sat : Saturated G requests labels := by
      simpa only [CorrectRatio, hr] using correct_ratio G requests
    have hClash : G.ClashFree (G.closure requests) := sat.sameClasses ▸ sat.clashFree
    by_cases hc : cycleFree (representativeChildren G labels) = true
    · simp [run, hr, hc, hClash, (cycleFree_representatives_iff sat).mp hc]
    · simp [run, hr, hc, hClash, mt (cycleFree_representatives_iff sat).mpr hc]

/-- An accepted labeling chooses a fixed representative in each class of the least downward
equivalence. -/
theorem run_labels_spec {G : RankedTermGraph L (Fin n)} {requests : List (Fin n × Fin n)}
    {labels : Fin n → Fin n} (h : (run G requests).labels = some labels) :
    (∀ v, labels (labels v) = labels v) ∧ Setoid.ker labels = G.closure requests := by
  cases hr : (ratio G requests).labels with
  | none => simp [run, hr] at h
  | some out =>
    by_cases hc : cycleFree (representativeChildren G out) = true
    · have hs : Saturated G requests out := by
        simpa only [CorrectRatio, hr] using correct_ratio G requests
      have he : out = labels := by simpa [run, hr, hc] using h
      exact he ▸ ⟨hs.flat, hs.sameClasses⟩
    · simp [run, hr, hc] at h

end Run

private example :
    (run (L := TermGraph.language Bool) (n := 0) ⟨Fin.elim0⟩ []).labels.isSome = true := by
  decide

private def unaryExample : RankedTermGraph (TermGraph.language Bool) (Fin 4) where
  node vertex :=
    if vertex = 2 then .app true (fun _ : Fin 1 => 0)
    else if vertex = 3 then .app true (fun _ : Fin 1 => 1)
    else .var

-- Merging the constructors enqueues exactly one new request and merges its children.
private example :
    let result := run unaryExample [(2, 3)]
    result.pops = 2 ∧ (result.labels.map fun label => decide (label 0 = label 1)) = some true :=
  by decide

-- The worklist permits a self-reference which the terminal cycle check rejects.
private example :
    (ratio unaryExample [(0, 2)]).labels.isSome = true ∧
      (run unaryExample [(0, 2)]).labels.isSome = false := by
  decide

private def conflictingConstants : RankedTermGraph (TermGraph.language Bool) (Fin 2) where
  node vertex := .app (decide (vertex = 0)) Fin.elim0

-- A constructor clash rejects during the worklist stage.
private example : (ratio conflictingConstants [(0, 1)]).labels.isNone = true := by
  decide

-- The same name used at two different arities also clashes, before cycle testing.
private example :
    let G : RankedTermGraph (TermGraph.language Bool) (Fin 2) :=
      ⟨fun v => if v = 0 then .app true Fin.elim0 else .app true (fun _ : Fin 1 => 0)⟩
    (ratio G [(0, 1)]).labels.isNone = true := by
  decide

end Sequential
end Cslib.TermRewriting.RankedTermGraph
