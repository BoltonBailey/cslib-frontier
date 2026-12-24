/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/CFI/General.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.FinCases

/-!
# Cai–Fürer–Immerman graphs over arbitrary finite base graphs

For an arbitrary finite simple base graph `B : SimpleGraph V` and a twist function
`f : V → ZMod 2`, the **Cai–Fürer–Immerman graph** `SimpleGraph.cfiGraphOn B f` replaces each base
vertex `v : V` by the parity gadget of assignments `α : {w : V // B.Adj v w} → ZMod 2` summing to
`f v`, and replaces each undirected edge `e ∈ B.edgeSet` by a pair of edge vertices
`edge e he 0`, `edge e he 1` joined to one another and to a dedicated uncoloring triangle apex
`apex e he` ([CaiFurerImmerman1992], Section 6).

* **Specialization to `K_m`.** `CslibFrontier.Foundations.Combinatorics.SimpleGraph.CFI`
  specializes this construction to the complete graph `⊤ : SimpleGraph (Fin m)` via the
  abbreviations `SimpleGraph.CFIVertex` and `SimpleGraph.cfiGraph`.
* **Edge- and walk-twist isomorphisms.** Twisting `f` at both endpoints of an edge `B.Adj u w`
  yields an isomorphic graph (`SimpleGraph.cfiFlipIsoOn`), and composing along any walk
  `p : B.Walk u w` shifts a single-vertex twist from `u` to `w` (`SimpleGraph.cfiSingleWalkIso p`).
  Each walk-twist isomorphism preserves every gadget, edge, and apex fiber
  (`SimpleGraph.fiber_cfiSingleWalkIso`) and acts as `CFIVertexOn.castAway` on every vertex whose
  base-vertex support is disjoint from `p.support`
  (`SimpleGraph.cfiSingleWalkIso_castAway_of_disjoint`).
* **Exact isomorphism classification.** When `B` is connected, `cfiGraphOn B f` and `cfiGraphOn B g`
  are isomorphic if and only if `∑ v, f v = ∑ v, g v`
  (`SimpleGraph.nonempty_iso_cfiGraphOn_iff_sum_eq`, [CaiFurerImmerman1992], Section 6). For
  `Fintype.card V = 1` the two parity classes have `1` and `0` vertices; for `Fintype.card V = 2`
  (`K_2`) the even twist has a universal vertex while the odd twist does not; and for
  `3 ≤ Fintype.card V`, every edge has at least one endpoint of degree `≥ 2`, so uncoloring via
  triangles recovers the three vertex sorts (`gadget`, `edge`, `apex`) and induces an automorphism
  `B ≃g B` without requiring minimum degree `≥ 2`.
* **Exact vertex count.** When every vertex of `B` has at least one neighbor (in particular, when
  `B` is connected on at least `2` vertices), the number of vertices of `cfiGraphOn B f` is
  `(∑ v, 2 ^ (B.degree v - 1)) + 3 * B.edgeFinset.card` (`SimpleGraph.card_cfiVertexOn_eq`),
  independent of `f`.

## Main definitions

* `SimpleGraph.CFIVertexOn`: vertices of the CFI graph over `B : SimpleGraph V` with twist `f`.
* `SimpleGraph.cfiGraphOn`: the uncolored simple CFI graph on `CFIVertexOn B f`.
* `SimpleGraph.CFIVertexOn.support`: the base-vertex support (`{v}` or `e.toFinset`).
* `SimpleGraph.CFIVertexOn.fiber`: the fiber tag (`gadget v`, `edge e`, or `apex e`).
* `SimpleGraph.CFIVertexOn.castAway`: retyping a vertex across twists that agree off `u`.
* `SimpleGraph.cfiFlipIsoOn`, `SimpleGraph.cfiSingleFlipIsoOn`, `SimpleGraph.cfiWalkFlipIso`,
  `SimpleGraph.cfiSingleWalkIso`: graph isomorphisms shifting twists along edges and walks of `B`.

## Main results

* `SimpleGraph.CFIVertexOn.card_support_le_two`: every vertex has support of size at most `2`.
* `SimpleGraph.card_cfiVertexOn_eq`: exact vertex count of `CFIVertexOn B f`.
* `Cslib.ForMathlib.SimpleGraph.exists_adj_cfiGraphOn`: every vertex of `cfiGraphOn B f` has a
  neighbor whenever every vertex of `B` has a neighbor.
* `Cslib.ForMathlib.SimpleGraph.degree_cfiGraphOn_le`: maximum degree bound `2 * 2 ^ (Δ - 1) + 2`
  from base degree bound `Δ`.
* `SimpleGraph.fiber_cfiSingleWalkIso`, `SimpleGraph.cfiSingleWalkIso_castAway_of_disjoint`:
  fiber preservation and support-disjoint invariance of walk-twist isomorphisms.
* `SimpleGraph.isEmpty_iso_cfiGraphOn_of_sum_ne`,
  `SimpleGraph.nonempty_iso_cfiGraphOn_iff_sum_eq`: `cfiGraphOn B f` and `cfiGraphOn B g` are
  isomorphic iff `∑ v, f v = ∑ v, g v` for any connected finite base graph `B`.

## References

* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Section 6.
-/

public section

namespace SimpleGraph

/-! ### Vertices and adjacency of general CFI graphs -/

/-- Vertices of the uncolored Cai–Fürer–Immerman graph over a finite simple base graph
`B : SimpleGraph V` with twist `f : V → ZMod 2`:
* `gadget v α hα`: an assignment `α` on `B`-neighbors of `v` whose `ZMod 2`-sum equals `f v`;
* `edge e he b`: one of the two vertices on the undirected edge `e ∈ B.edgeSet`, labeled by `b`;
* `apex e he`: the uncoloring triangle apex joined to both `edge e he 0` and `edge e he 1`. -/
inductive CFIVertexOn {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (f : V → ZMod 2) : Type _
  /-- A parity-`f v` gadget vertex over base vertex `v : V`. -/
  | gadget (v : V) (α : {w : V // B.Adj v w} → ZMod 2) (hα : ∑ w, α w = f v)
  /-- One of the two vertices associated with an undirected edge `e ∈ B.edgeSet`. -/
  | edge (e : Sym2 V) (he : e ∈ B.edgeSet) (b : ZMod 2)
  /-- The uncoloring triangle apex associated with an undirected edge `e ∈ B.edgeSet`. -/
  | apex (e : Sym2 V) (he : e ∈ B.edgeSet)

section FintypeAndCard

variable {V : Type*} [Fintype V] [DecidableEq V] (B : SimpleGraph V) [DecidableRel B.Adj]

instance {f : V → ZMod 2} : DecidableEq (CFIVertexOn B f)
  | .gadget v₁ α₁ _, .gadget v₂ α₂ _ =>
    if hv : v₁ = v₂ then by
      subst hv
      exact decidable_of_iff (α₁ = α₂) (by simp)
    else isFalse (by intro h; injection h with h'; exact hv h')
  | .edge e₁ _ b₁, .edge e₂ _ b₂ =>
    decidable_of_iff (e₁ = e₂ ∧ b₁ = b₂) (by simp)
  | .apex e₁ _, .apex e₂ _ =>
    decidable_of_iff (e₁ = e₂) (by simp)
  | .gadget _ _ _, .edge _ _ _ | .gadget _ _ _, .apex _ _
  | .edge _ _ _, .gadget _ _ _ | .edge _ _ _, .apex _ _
  | .apex _ _, .gadget _ _ _ | .apex _ _, .edge _ _ _ =>
    isFalse (by intro h; cases h)

instance {f : V → ZMod 2} : Fintype (CFIVertexOn B f) :=
  Fintype.ofEquiv
    (((v : V) × {α : {w : V // B.Adj v w} → ZMod 2 // ∑ w, α w = f v}) ⊕
      (({e : Sym2 V // e ∈ B.edgeSet} × ZMod 2) ⊕ {e : Sym2 V // e ∈ B.edgeSet}))
    { toFun
        | .inl ⟨v, ⟨α, hα⟩⟩ => .gadget v α hα
        | .inr (.inl ⟨⟨e, he⟩, b⟩) => .edge e he b
        | .inr (.inr ⟨e, he⟩) => .apex e he
      invFun
        | .gadget v α hα => .inl ⟨v, ⟨α, hα⟩⟩
        | .edge e he b => .inr (.inl ⟨⟨e, he⟩, b⟩)
        | .apex e he => .inr (.inr ⟨e, he⟩)
      left_inv y := by rcases y with ⟨_, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv x := by cases x <;> rfl }

private theorem card_gadgetAssignments_eq {f : V → ZMod 2} (v : V) (hdeg : ∃ w : V, B.Adj v w) :
    Fintype.card {α : {w : V // B.Adj v w} → ZMod 2 // ∑ w, α w = f v} = 2 ^ (B.degree v - 1) := by
  obtain ⟨w, hvw⟩ := hdeg
  let sumHom : ({w : V // B.Adj v w} → ZMod 2) →+ ZMod 2 :=
    AddMonoidHom.mk' (fun α => ∑ x, α x) fun _ _ => Finset.sum_add_distrib
  have hmul := AddMonoidHom.card_filter_eq_mul_card_of_surjective sumHom
    (fun b => ⟨Pi.single ⟨w, hvw⟩ b, by simp [sumHom]⟩) (f v)
  have hdegv : Fintype.card {w : V // B.Adj v w} = B.degree v := B.card_neighborSet_eq_degree v
  have hpos : 1 ≤ B.degree v := hdegv ▸ Fintype.card_pos_iff.mpr ⟨⟨w, hvw⟩⟩
  rw [ZMod.card, Fintype.card_fun, ZMod.card, ← Fintype.card_subtype, hdegv,
    ← Nat.sub_add_cancel hpos, pow_succ] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul

/-- Exact vertex count of `CFIVertexOn B f` when every vertex of `B` has at least one neighbor:
each vertex `v` contributes `2 ^ (B.degree v - 1)` gadget vertices and each edge of `B` contributes
`3` vertices (two edge vertices and one apex). -/
theorem card_cfiVertexOn_eq {f : V → ZMod 2} (hdeg : ∀ v : V, ∃ w : V, B.Adj v w) :
    Fintype.card (CFIVertexOn B f) = (∑ v : V, 2 ^ (B.degree v - 1)) + 3 * B.edgeFinset.card := by
  have hcard : Fintype.card (CFIVertexOn B f) =
      Fintype.card (((v : V) × {α : {w : V // B.Adj v w} → ZMod 2 // ∑ w, α w = f v}) ⊕
        (({e : Sym2 V // e ∈ B.edgeSet} × ZMod 2) ⊕ {e : Sym2 V // e ∈ B.edgeSet})) :=
    Finset.card_map _
  rw [hcard, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sum, Fintype.card_prod, ZMod.card,
    show Fintype.card {e : Sym2 V // e ∈ B.edgeSet} = B.edgeFinset.card from
      (Set.toFinset_card _).symm]
  suffices (∑ v : V, Fintype.card {α : {w : V // B.Adj v w} → ZMod 2 // ∑ w, α w = f v}) =
      ∑ v : V, 2 ^ (B.degree v - 1) by omega
  exact Finset.sum_congr rfl fun v _ => card_gadgetAssignments_eq B v (hdeg v)

omit [DecidableEq V] in
private theorem connected_exists_adj {B : SimpleGraph V} (hB : B.Connected)
    (hV : 2 ≤ Fintype.card V) (v : V) : ∃ w : V, B.Adj v w := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  exact B.mem_support.1 (hB.preconnected.support_eq_univ.symm ▸ Set.mem_univ v)

/-- Whenever `B` is connected on at least `2` vertices, `CFIVertexOn B f` is nonempty. -/
theorem CFIVertexOn.nonempty_of_connected {B : SimpleGraph V} [DecidableRel B.Adj]
    (hB : B.Connected) (hV : 2 ≤ Fintype.card V) (f : V → ZMod 2) :
    Nonempty (CFIVertexOn B f) := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card V)
  obtain ⟨w, hvw⟩ := connected_exists_adj hB hV v
  exact ⟨.apex s(v, w) hvw⟩

end FintypeAndCard

section GraphDef

variable {V : Type*} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]

private def cfiAdjOn {f : V → ZMod 2} : CFIVertexOn B f → CFIVertexOn B f → Prop
  | .gadget v α _, .edge e _ b => ∃ w : {w : V // B.Adj v w}, e = s(v, w.val) ∧ b = α w
  | .edge e _ b, .gadget v α _ => ∃ w : {w : V // B.Adj v w}, e = s(v, w.val) ∧ b = α w
  | .edge e₁ _ b₁, .edge e₂ _ b₂ => e₁ = e₂ ∧ b₁ ≠ b₂
  | .edge e₁ _ _, .apex e₂ _ => e₁ = e₂
  | .apex e₁ _, .edge e₂ _ _ => e₁ = e₂
  | _, _ => False

private theorem cfiAdjOn_symm {f : V → ZMod 2} {x y : CFIVertexOn B f}
    (h : cfiAdjOn x y) : cfiAdjOn y x := by
  cases x <;> cases y <;> simp only [cfiAdjOn] at h ⊢
  all_goals first | exact h | exact h.symm | exact ⟨h.1.symm, h.2.symm⟩

private theorem cfiAdjOn_irrefl {f : V → ZMod 2} (x : CFIVertexOn B f) :
    ¬ cfiAdjOn x x := by
  cases x <;> simp only [cfiAdjOn, ne_eq, not_true_eq_false, and_false, not_false_eq_true]

/-- The uncolored Cai–Fürer–Immerman simple graph over base graph `B : SimpleGraph V` with twist
`f : V → ZMod 2`. -/
def cfiGraphOn (B : SimpleGraph V) [DecidableRel B.Adj] (f : V → ZMod 2) :
    SimpleGraph (CFIVertexOn B f) where
  Adj := cfiAdjOn
  symm := ⟨fun _ _ => cfiAdjOn_symm⟩
  loopless := ⟨cfiAdjOn_irrefl⟩

variable {f : V → ZMod 2}

@[simp] theorem cfiGraphOn_adj_gadget_edge (v : V) (α : {w : V // B.Adj v w} → ZMod 2)
    (hα : ∑ w, α w = f v) (e : Sym2 V) (he : e ∈ B.edgeSet) (b : ZMod 2) :
    (cfiGraphOn B f).Adj (.gadget v α hα) (.edge e he b) ↔
      ∃ w : {w : V // B.Adj v w}, e = s(v, w.val) ∧ b = α w :=
  Iff.rfl

@[simp] theorem cfiGraphOn_adj_edge_gadget (e : Sym2 V) (he : e ∈ B.edgeSet) (b : ZMod 2)
    (v : V) (α : {w : V // B.Adj v w} → ZMod 2) (hα : ∑ w, α w = f v) :
    (cfiGraphOn B f).Adj (.edge e he b) (.gadget v α hα) ↔
      ∃ w : {w : V // B.Adj v w}, e = s(v, w.val) ∧ b = α w :=
  Iff.rfl

@[simp] theorem cfiGraphOn_adj_edge_edge (e₁ : Sym2 V) (he₁ : e₁ ∈ B.edgeSet) (b₁ : ZMod 2)
    (e₂ : Sym2 V) (he₂ : e₂ ∈ B.edgeSet) (b₂ : ZMod 2) :
    (cfiGraphOn B f).Adj (.edge e₁ he₁ b₁) (.edge e₂ he₂ b₂) ↔ e₁ = e₂ ∧ b₁ ≠ b₂ :=
  Iff.rfl

@[simp] theorem cfiGraphOn_adj_edge_apex (e₁ : Sym2 V) (he₁ : e₁ ∈ B.edgeSet) (b : ZMod 2)
    (e₂ : Sym2 V) (he₂ : e₂ ∈ B.edgeSet) :
    (cfiGraphOn B f).Adj (.edge e₁ he₁ b) (.apex e₂ he₂) ↔ e₁ = e₂ :=
  Iff.rfl

@[simp] theorem cfiGraphOn_adj_apex_edge (e₁ : Sym2 V) (he₁ : e₁ ∈ B.edgeSet)
    (e₂ : Sym2 V) (he₂ : e₂ ∈ B.edgeSet) (b : ZMod 2) :
    (cfiGraphOn B f).Adj (.apex e₁ he₁) (.edge e₂ he₂ b) ↔ e₁ = e₂ :=
  Iff.rfl

@[simp] theorem not_cfiGraphOn_adj_gadget_gadget (v₁ : V) (α₁ : {w : V // B.Adj v₁ w} → ZMod 2)
    (hα₁ : ∑ w, α₁ w = f v₁) (v₂ : V) (α₂ : {w : V // B.Adj v₂ w} → ZMod 2)
    (hα₂ : ∑ w, α₂ w = f v₂) :
    ¬ (cfiGraphOn B f).Adj (.gadget v₁ α₁ hα₁) (.gadget v₂ α₂ hα₂) :=
  id

@[simp] theorem not_cfiGraphOn_adj_gadget_apex (v : V) (α : {w : V // B.Adj v w} → ZMod 2)
    (hα : ∑ w, α w = f v) (e : Sym2 V) (he : e ∈ B.edgeSet) :
    ¬ (cfiGraphOn B f).Adj (.gadget v α hα) (.apex e he) :=
  id

@[simp] theorem not_cfiGraphOn_adj_apex_gadget (e : Sym2 V) (he : e ∈ B.edgeSet)
    (v : V) (α : {w : V // B.Adj v w} → ZMod 2) (hα : ∑ w, α w = f v) :
    ¬ (cfiGraphOn B f).Adj (.apex e he) (.gadget v α hα) :=
  id

@[simp] theorem not_cfiGraphOn_adj_apex_apex (e₁ : Sym2 V) (he₁ : e₁ ∈ B.edgeSet)
    (e₂ : Sym2 V) (he₂ : e₂ ∈ B.edgeSet) :
    ¬ (cfiGraphOn B f).Adj (.apex e₁ he₁) (.apex e₂ he₂) :=
  id

instance : DecidableRel (cfiGraphOn B f).Adj
  | .gadget v α hα, .edge e he b => decidable_of_iff' _ (cfiGraphOn_adj_gadget_edge v α hα e he b)
  | .edge e he b, .gadget v α hα => decidable_of_iff' _ (cfiGraphOn_adj_edge_gadget e he b v α hα)
  | .edge e₁ he₁ b₁, .edge e₂ he₂ b₂ =>
    decidable_of_iff' _ (cfiGraphOn_adj_edge_edge e₁ he₁ b₁ e₂ he₂ b₂)
  | .edge e₁ he₁ b, .apex e₂ he₂ => decidable_of_iff' _ (cfiGraphOn_adj_edge_apex e₁ he₁ b e₂ he₂)
  | .apex e₁ he₁, .edge e₂ he₂ b => decidable_of_iff' _ (cfiGraphOn_adj_apex_edge e₁ he₁ e₂ he₂ b)
  | .gadget v₁ α₁ hα₁, .gadget v₂ α₂ hα₂ =>
    isFalse (not_cfiGraphOn_adj_gadget_gadget v₁ α₁ hα₁ v₂ α₂ hα₂)
  | .gadget v α hα, .apex e he => isFalse (not_cfiGraphOn_adj_gadget_apex v α hα e he)
  | .apex e he, .gadget v α hα => isFalse (not_cfiGraphOn_adj_apex_gadget e he v α hα)
  | .apex e₁ he₁, .apex e₂ he₂ => isFalse (not_cfiGraphOn_adj_apex_apex e₁ he₁ e₂ he₂)

end GraphDef

/-! ### Base-vertex support, fiber tags, and twist retyping -/

section SupportFiberCast

variable {V : Type*} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]
  {f g : V → ZMod 2}

/-- The set of base vertices in `V` on which a CFI vertex lives (`{v}` on `gadget v`, and the
two endpoints `e.toFinset` on `edge e` and `apex e`). -/
def CFIVertexOn.support : CFIVertexOn B f → Finset V
  | .gadget v _ _ => {v}
  | .edge e _ _ => e.toFinset
  | .apex e _ => e.toFinset

@[simp] theorem CFIVertexOn.support_gadget (v : V) (α : {w : V // B.Adj v w} → ZMod 2)
    (hα : ∑ w, α w = f v) : (CFIVertexOn.gadget v α hα).support = {v} := by
  rw [CFIVertexOn.support]

@[simp] theorem CFIVertexOn.support_edge (e : Sym2 V) (he : e ∈ B.edgeSet) (b : ZMod 2) :
    (CFIVertexOn.edge e he b : CFIVertexOn B f).support = e.toFinset := by
  rw [CFIVertexOn.support]

@[simp] theorem CFIVertexOn.support_apex (e : Sym2 V) (he : e ∈ B.edgeSet) :
    (CFIVertexOn.apex e he : CFIVertexOn B f).support = e.toFinset := by
  rw [CFIVertexOn.support]

/-- Every CFI vertex has base-vertex support of size at most `2`. -/
theorem CFIVertexOn.card_support_le_two (x : CFIVertexOn B f) : x.support.card ≤ 2 := by
  cases x with
  | gadget v _ _ => simp
  | edge e he _ | apex e he =>
    exact (Sym2.card_toFinset_of_not_isDiag e (B.not_isDiag_of_mem_edgeSet he)).le

/-- The fiber tag of a CFI vertex, identifying whether it lies in `gadget v`, `edge e`, or
`apex e`. -/
def CFIVertexOn.fiber : CFIVertexOn B f →
    V ⊕ ({e : Sym2 V // e ∈ B.edgeSet} ⊕ {e : Sym2 V // e ∈ B.edgeSet})
  | .gadget v _ _ => .inl v
  | .edge e he _ => .inr (.inl ⟨e, he⟩)
  | .apex e he => .inr (.inr ⟨e, he⟩)

@[simp] theorem CFIVertexOn.fiber_gadget (v : V) (α : {w : V // B.Adj v w} → ZMod 2)
    (hα : ∑ w, α w = f v) : (CFIVertexOn.gadget v α hα).fiber = .inl v := by
  rw [CFIVertexOn.fiber]

@[simp] theorem CFIVertexOn.fiber_edge (e : Sym2 V) (he : e ∈ B.edgeSet) (b : ZMod 2) :
    (CFIVertexOn.edge e he b : CFIVertexOn B f).fiber = .inr (.inl ⟨e, he⟩) := by
  rw [CFIVertexOn.fiber]

@[simp] theorem CFIVertexOn.fiber_apex (e : Sym2 V) (he : e ∈ B.edgeSet) :
    (CFIVertexOn.apex e he : CFIVertexOn B f).fiber = .inr (.inr ⟨e, he⟩) := by
  rw [CFIVertexOn.fiber]

/-- Two CFI vertices (possibly with different twists) in the same fiber have the same base-vertex
support. -/
theorem CFIVertexOn.support_eq_of_fiber_eq {x : CFIVertexOn B f} {y : CFIVertexOn B g}
    (h : x.fiber = y.fiber) : x.support = y.support := by
  cases x <;> cases y <;> simp only [fiber, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq,
    reduceCtorEq] at h
  all_goals subst h; rfl

/-- Retype a CFI vertex from twist `f` to twist `g` when `f` and `g` agree outside `u` and
`u ∉ x.support`. -/
def CFIVertexOn.castAway (u : V) (hfg : ∀ v ≠ u, f v = g v) :
    (x : CFIVertexOn B f) → u ∉ x.support → CFIVertexOn B g
  | .gadget v α hα, hu =>
    .gadget v α (hα.trans (hfg v fun hvu => hu (by simp only [support_gadget,
      Finset.mem_singleton, hvu.symm])))
  | .edge e he b, _ => .edge e he b
  | .apex e he, _ => .apex e he

@[simp] theorem CFIVertexOn.support_castAway {u : V} {hfg : ∀ v ≠ u, f v = g v}
    (x : CFIVertexOn B f) (hu : u ∉ x.support) :
    (x.castAway u hfg hu).support = x.support := by
  cases x <;> rfl

@[simp] theorem CFIVertexOn.fiber_castAway {u : V} {hfg : ∀ v ≠ u, f v = g v}
    (x : CFIVertexOn B f) (hu : u ∉ x.support) :
    (x.castAway u hfg hu).fiber = x.fiber := by
  cases x <;> rfl

/-- `CFIVertexOn.castAway` is injective on vertices avoiding `u`. -/
theorem CFIVertexOn.castAway_inj {u : V} {hfg : ∀ v ≠ u, f v = g v}
    {x y : CFIVertexOn B f} (hx : u ∉ x.support) (hy : u ∉ y.support) :
    x.castAway u hfg hx = y.castAway u hfg hy ↔ x = y :=
  ⟨fun h => by cases x <;> cases y <;> simp_all [castAway], fun h => h ▸ rfl⟩

/-- Retyping via `castAway` and then back recovers the original vertex. -/
theorem CFIVertexOn.castAway_castAway {u : V} {hfg : ∀ v ≠ u, f v = g v}
    {hgf : ∀ v ≠ u, g v = f v} (x : CFIVertexOn B f) (hx : u ∉ x.support) :
    (x.castAway u hfg hx).castAway u hgf (by rwa [support_castAway]) = x := by
  cases x <;> rfl

/-- `CFIVertexOn.castAway` preserves and reflects adjacency in `cfiGraphOn`. -/
theorem cfiGraphOn_adj_castAway_iff {u : V} {hfg : ∀ v ≠ u, f v = g v}
    {x y : CFIVertexOn B f} (hx : u ∉ x.support) (hy : u ∉ y.support) :
    (cfiGraphOn B g).Adj (x.castAway u hfg hx) (y.castAway u hfg hy) ↔
      (cfiGraphOn B f).Adj x y := by
  cases x <;> cases y <;>
    rw [CFIVertexOn.castAway, CFIVertexOn.castAway, cfiGraphOn, cfiGraphOn] <;> rfl

end SupportFiberCast

/-! ### Edge-twist and walk-twist isomorphisms -/

section EdgeAndWalkTwist

open scoped CharTwo

variable {V : Type*} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]

private theorem sum_add_single_one_on {v : V} (α : {z : V // B.Adj v z} → ZMod 2)
    (w : {z : V // B.Adj v z}) :
    (∑ z, (α + Pi.single w 1 : {z : V // B.Adj v z} → ZMod 2) z) = (∑ z, α z) + 1 := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single']

private theorem pi_add_cancel_right_on {ι : Type*} (α β : ι → ZMod 2) : α + β + β = α :=
  funext fun i => CharTwo.add_cancel_right (α i) (β i)

private theorem zmod_two_add_add_cancel_on (x a b : ZMod 2) : x + a + b + a + b = x := by
  decide +revert

private def cfiFlipMapOn {f g : V → ZMod 2} {u w : V} (huw : B.Adj u w)
    (hfg : g = f + Pi.single u 1 + Pi.single w 1) : CFIVertexOn B f → CFIVertexOn B g
  | .gadget v α hα =>
    if hvu : v = u then
      .gadget v (α + Pi.single ⟨w, hvu ▸ huw⟩ 1) (by
        rw [sum_add_single_one_on, hα, hfg, Pi.add_apply, Pi.add_apply, hvu,
          Pi.single_eq_same, Pi.single_eq_of_ne huw.ne, add_zero])
    else if hvw : v = w then
      .gadget v (α + Pi.single ⟨u, hvw ▸ huw.symm⟩ 1) (by
        rw [sum_add_single_one_on, hα, hfg, Pi.add_apply, Pi.add_apply, hvw,
          Pi.single_eq_of_ne huw.ne.symm, Pi.single_eq_same, add_zero])
    else
      .gadget v α (by
        rw [hα, hfg, Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hvu,
          Pi.single_eq_of_ne hvw, add_zero, add_zero])
  | .edge e he b =>
    if e = s(u, w) then .edge e he (b + 1) else .edge e he b
  | .apex e he => .apex e he

private theorem fiber_cfiFlipMapOn {f g : V → ZMod 2} {u w : V} (huw : B.Adj u w)
    (hfg : g = f + Pi.single u 1 + Pi.single w 1) (x : CFIVertexOn B f) :
    (cfiFlipMapOn huw hfg x).fiber = x.fiber := by
  cases x <;> dsimp only [cfiFlipMapOn] <;> (try split_ifs) <;> rfl

private theorem cfiFlipMapOn_comp {f g : V → ZMod 2} {u w : V} (huw : B.Adj u w)
    (hfg : g = f + Pi.single u 1 + Pi.single w 1)
    (hgf : f = g + Pi.single u 1 + Pi.single w 1) (x : CFIVertexOn B f) :
    cfiFlipMapOn huw hgf (cfiFlipMapOn huw hfg x) = x := by
  cases x with
  | gadget _ _ _ =>
    dsimp only [cfiFlipMapOn]
    split_ifs <;> simp_all [pi_add_cancel_right_on]
  | edge _ _ _ =>
    dsimp only [cfiFlipMapOn]
    split_ifs <;> simp_all [CharTwo.add_cancel_right]
  | apex _ _ => rfl

private theorem cfiFlipMapOn_adj_gadget_edge {f g : V → ZMod 2} {u w : V} (huw : B.Adj u w)
    (hfg : g = f + Pi.single u 1 + Pi.single w 1) (v : V)
    (α : {z : V // B.Adj v z} → ZMod 2) (hα : ∑ z, α z = f v)
    (e : Sym2 V) (he : e ∈ B.edgeSet) (b : ZMod 2)
    (hadj : (cfiGraphOn B f).Adj (.gadget v α hα) (.edge e he b)) :
    (cfiGraphOn B g).Adj (cfiFlipMapOn huw hfg (.gadget v α hα))
      (cfiFlipMapOn huw hfg (.edge e he b)) := by
  obtain ⟨z, rfl, rfl⟩ := (cfiGraphOn_adj_gadget_edge ..).1 hadj
  have hz (d : {z : V // B.Adj v z}) : s(v, z.val) = s(v, d.val) ↔ z = d := by
    rw [Sym2.congr_right, Subtype.ext_iff]
  rw [cfiFlipMapOn, cfiFlipMapOn]
  split_ifs with hvu heq hvw heq' heq''
  all_goals refine ⟨z, rfl, ?_⟩
  · subst hvu
    simp [(hz ⟨w, huw⟩).1 heq]
  · subst hvu
    simp [mt (hz ⟨w, huw⟩).2 heq]
  · subst hvw
    simp [(hz ⟨u, huw.symm⟩).1 (heq'.trans Sym2.eq_swap)]
  · subst hvw
    simp [mt (fun h => ((hz ⟨u, huw.symm⟩).2 h).trans Sym2.eq_swap) heq']
  · exact absurd (heq'' ▸ Sym2.mem_mk_left v z.val) (by simp [hvu, hvw])
  · rfl

private theorem cfiFlipMapOn_adj {f g : V → ZMod 2} {u w : V} (huw : B.Adj u w)
    (hfg : g = f + Pi.single u 1 + Pi.single w 1) {x y : CFIVertexOn B f}
    (hadj : (cfiGraphOn B f).Adj x y) :
    (cfiGraphOn B g).Adj (cfiFlipMapOn huw hfg x) (cfiFlipMapOn huw hfg y) := by
  cases x <;> cases y <;> try exact absurd hadj id
  · exact cfiFlipMapOn_adj_gadget_edge huw hfg _ _ _ _ _ _ hadj
  · exact (cfiFlipMapOn_adj_gadget_edge huw hfg _ _ _ _ _ _ hadj.symm).symm
  · rcases hadj with ⟨rfl, hne⟩
    dsimp only [cfiFlipMapOn]
    split_ifs <;> simp [hne]
  · dsimp only [cfiFlipMapOn]
    split_ifs <;> exact hadj
  · dsimp only [cfiFlipMapOn]
    split_ifs <;> exact hadj

/-- **Edge-twist isomorphism** ([CaiFurerImmerman1992], Section 6): twisting `f` by `1` at both
endpoints of an edge `B.Adj u w` yields an isomorphic CFI graph. -/
def cfiFlipIsoOn {f g : V → ZMod 2} {u w : V} (huw : B.Adj u w)
    (hfg : g = f + Pi.single u 1 + Pi.single w 1) :
    cfiGraphOn B f ≃g cfiGraphOn B g :=
  have hgf : f = g + Pi.single u 1 + Pi.single w 1 := by
    ext v
    simp only [hfg, Pi.add_apply]
    exact (zmod_two_add_add_cancel_on _ _ _).symm
  { toFun := cfiFlipMapOn huw hfg
    invFun := cfiFlipMapOn huw hgf
    left_inv := cfiFlipMapOn_comp huw hfg hgf
    right_inv := cfiFlipMapOn_comp huw hgf hfg
    map_rel_iff' := fun {x y} => ⟨fun h => by
      change (cfiGraphOn B g).Adj (cfiFlipMapOn huw hfg x) (cfiFlipMapOn huw hfg y) at h
      have h' := cfiFlipMapOn_adj huw hgf h
      rwa [cfiFlipMapOn_comp huw hfg hgf, cfiFlipMapOn_comp huw hfg hgf] at h',
      cfiFlipMapOn_adj huw hfg⟩ }

theorem fiber_cfiFlipIsoOn {f g : V → ZMod 2} {u w : V} (huw : B.Adj u w)
    (hfg : g = f + Pi.single u 1 + Pi.single w 1) (x : CFIVertexOn B f) :
    (cfiFlipIsoOn huw hfg x).fiber = x.fiber :=
  fiber_cfiFlipMapOn huw hfg x

/-- Action of `cfiFlipIsoOn` on a gadget vertex at the first endpoint `u`. -/
theorem cfiFlipIsoOn_gadget_left {f g : V → ZMod 2} {u w : V} (huw : B.Adj u w)
    (hfg : g = f + Pi.single u 1 + Pi.single w 1)
    (α : {z : V // B.Adj u z} → ZMod 2) (hα : ∑ z, α z = f u) :
    cfiFlipIsoOn huw hfg (.gadget u α hα) =
      .gadget u (α + Pi.single ⟨w, huw⟩ 1) (by
        rw [sum_add_single_one_on, hα, hfg, Pi.add_apply, Pi.add_apply,
          Pi.single_eq_same, Pi.single_eq_of_ne huw.ne, add_zero]) := by
  change cfiFlipMapOn huw hfg (.gadget u α hα) = _
  simp only [cfiFlipMapOn, ↓reduceDIte]

/-- Action of `cfiFlipIsoOn` on a gadget vertex away from both endpoints `u` and `w`. -/
theorem cfiFlipIsoOn_gadget_of_ne {f g : V → ZMod 2} {u w v : V} (huw : B.Adj u w)
    (hfg : g = f + Pi.single u 1 + Pi.single w 1) (hvu : v ≠ u) (hvw : v ≠ w)
    (α : {z : V // B.Adj v z} → ZMod 2) (hα : ∑ z, α z = f v) :
    cfiFlipIsoOn huw hfg (.gadget v α hα) =
      .gadget v α (by
        rw [hα, hfg, Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hvu,
          Pi.single_eq_of_ne hvw, add_zero, add_zero]) := by
  change cfiFlipMapOn huw hfg (.gadget v α hα) = _
  simp only [cfiFlipMapOn, dite_eq_right hvu, dite_eq_right hvw]

/-- Action of `cfiFlipIsoOn` on an edge vertex off `s(u, w)`. -/
theorem cfiFlipIsoOn_edge_of_ne {f g : V → ZMod 2} {u w : V} (huw : B.Adj u w)
    (hfg : g = f + Pi.single u 1 + Pi.single w 1)
    {e : Sym2 V} (he : e ∈ B.edgeSet) (hne : e ≠ s(u, w)) (b : ZMod 2) :
    cfiFlipIsoOn huw hfg (.edge e he b) = .edge e he b := by
  change cfiFlipMapOn huw hfg (.edge e he b) = _
  simp only [cfiFlipMapOn, ite_eq_right hne]

/-- Action of `cfiFlipIsoOn` on an apex vertex. -/
theorem cfiFlipIsoOn_apex {f g : V → ZMod 2} {u w : V} (huw : B.Adj u w)
    (hfg : g = f + Pi.single u 1 + Pi.single w 1)
    (e : Sym2 V) (he : e ∈ B.edgeSet) :
    cfiFlipIsoOn huw hfg (.apex e he) = .apex e he := by
  change cfiFlipMapOn huw hfg (.apex e he) = _
  rfl

/-- Shifting a single-vertex twist along an edge `B.Adj u w` from `u` to `w`. -/
def cfiSingleFlipIsoOn {u w : V} (huw : B.Adj u w) :
    cfiGraphOn B (Pi.single u 1) ≃g cfiGraphOn B (Pi.single w 1) :=
  cfiFlipIsoOn huw (by
    ext v
    simp only [Pi.add_apply, CharTwo.add_self_eq_zero, zero_add])

theorem fiber_cfiSingleFlipIsoOn {u w : V} (huw : B.Adj u w)
    (x : CFIVertexOn B (Pi.single u 1)) :
    (cfiSingleFlipIsoOn huw x).fiber = x.fiber :=
  fiber_cfiFlipIsoOn huw _ x

/-- On vertices whose base-vertex support avoids both `u` and `w`, `cfiSingleFlipIsoOn huw`
commutes with `CFIVertexOn.castAway`. -/
theorem cfiSingleFlipIsoOn_castAway_of_notMem {u w : V} (huw : B.Adj u w)
    (hfu : ∀ v ≠ u, (0 : V → ZMod 2) v = (Pi.single u 1 : V → ZMod 2) v)
    (hfw : ∀ v ≠ w, (0 : V → ZMod 2) v = (Pi.single w 1 : V → ZMod 2) v)
    (x : CFIVertexOn B 0) (hu : u ∉ x.support) (hw : w ∉ x.support) :
    cfiSingleFlipIsoOn huw (x.castAway u hfu hu) = x.castAway w hfw hw := by
  cases x with
  | gadget v α hα =>
    simp only [CFIVertexOn.support_gadget, Finset.mem_singleton] at hu hw
    simp [cfiSingleFlipIsoOn, cfiFlipIsoOn, CFIVertexOn.castAway, cfiFlipMapOn,
      Ne.symm hu, Ne.symm hw]
  | edge e he b =>
    simp [cfiSingleFlipIsoOn, cfiFlipIsoOn, CFIVertexOn.castAway, cfiFlipMapOn,
      show e ≠ s(u, w) from fun h => hu (by simp [h])]
  | apex _ _ => rfl

private theorem zmod_two_walk_step (x a b c : ZMod 2) : x + a + c = x + a + b + b + c := by
  decide +revert

/-- **Walk-twist isomorphism**: twisting `f` at both endpoints of any walk `p : B.Walk u w`
produces an isomorphic CFI graph. -/
def cfiWalkFlipIso {f g : V → ZMod 2} {u w : V} :
    B.Walk u w → g = f + Pi.single u 1 + Pi.single w 1 → (cfiGraphOn B f ≃g cfiGraphOn B g)
  | .nil, hfg =>
    have hEq : f = g := by
      ext v
      simp only [hfg, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    hEq ▸ Iso.refl
  | @Walk.cons _ _ a b c hab q, hfg =>
    let f' : V → ZMod 2 := f + Pi.single a 1 + Pi.single b 1
    have hfg' : g = f' + Pi.single b 1 + Pi.single c 1 := by
      ext v
      simp only [f', hfg, Pi.add_apply]
      exact zmod_two_walk_step _ _ _ _
    (cfiFlipIsoOn hab rfl).trans (cfiWalkFlipIso q hfg')

/-- Shifting a single-vertex twist along a walk `p : B.Walk u w` from `u` to `w`. -/
def cfiSingleWalkIso {u w : V} :
    B.Walk u w → (cfiGraphOn B (Pi.single u 1) ≃g cfiGraphOn B (Pi.single w 1))
  | .nil => Iso.refl
  | .cons hadj q => (cfiSingleFlipIsoOn hadj).trans (cfiSingleWalkIso q)

/-- Every walk-twist isomorphism preserves the fiber tag (`gadget v`, `edge e`, or `apex e`). -/
theorem fiber_cfiSingleWalkIso {u w : V} (p : B.Walk u w) (x : CFIVertexOn B (Pi.single u 1)) :
    (cfiSingleWalkIso p x).fiber = x.fiber := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    rw [cfiSingleWalkIso, RelIso.trans_apply, ih, fiber_cfiSingleFlipIsoOn]

/-- The inverse of a walk-twist isomorphism also preserves the fiber tag. -/
theorem fiber_cfiSingleWalkIso_symm {u w : V} (p : B.Walk u w)
    (y : CFIVertexOn B (Pi.single w 1)) :
    ((cfiSingleWalkIso p).symm y).fiber = y.fiber := by
  rw [← fiber_cfiSingleWalkIso p ((cfiSingleWalkIso p).symm y), RelIso.apply_symm_apply]

/-- Every walk-twist isomorphism preserves base-vertex supports. -/
theorem support_cfiSingleWalkIso {u w : V} (p : B.Walk u w) (x : CFIVertexOn B (Pi.single u 1)) :
    (cfiSingleWalkIso p x).support = x.support :=
  CFIVertexOn.support_eq_of_fiber_eq (fiber_cfiSingleWalkIso p x)

/-- The inverse of a walk-twist isomorphism preserves base-vertex supports. -/
theorem support_cfiSingleWalkIso_symm {u w : V} (p : B.Walk u w)
    (y : CFIVertexOn B (Pi.single w 1)) :
    ((cfiSingleWalkIso p).symm y).support = y.support :=
  CFIVertexOn.support_eq_of_fiber_eq (fiber_cfiSingleWalkIso_symm p y)

/-- On any vertex `x` whose support is disjoint from `p.support`, `cfiSingleWalkIso p` acts as
`CFIVertexOn.castAway`. -/
theorem cfiSingleWalkIso_castAway_of_disjoint {u w : V} (p : B.Walk u w)
    (hfu : ∀ v ≠ u, (0 : V → ZMod 2) v = (Pi.single u 1 : V → ZMod 2) v)
    (hfw : ∀ v ≠ w, (0 : V → ZMod 2) v = (Pi.single w 1 : V → ZMod 2) v)
    (x : CFIVertexOn B 0) (hp : ∀ z ∈ p.support, z ∉ x.support) :
    cfiSingleWalkIso p (x.castAway u hfu (hp u p.start_mem_support)) =
      x.castAway w hfw (hp w p.end_mem_support) := by
  induction p with
  | nil => rfl
  | @cons a b c hab q ih =>
    have hfb : ∀ v ≠ b, (0 : V → ZMod 2) v = (Pi.single b 1 : V → ZMod 2) v :=
      fun v hv => by simp only [Pi.zero_apply, Pi.single_eq_of_ne hv]
    rw [cfiSingleWalkIso, RelIso.trans_apply, cfiSingleFlipIsoOn_castAway_of_notMem hab hfu hfb x
      (hp a (Walk.cons hab q).start_mem_support)
      (hp b (List.mem_cons_of_mem _ q.start_mem_support))]
    exact ih hfb hfw fun z hz => hp z (List.mem_cons_of_mem _ hz)

end EdgeAndWalkTwist

/-! ### Exact isomorphism classification by parity sum -/

section NonIsomorphism

open scoped CharTwo

variable {V : Type*} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]

private def InTriangleOn {W : Type*} (G : SimpleGraph W) (x : W) : Prop :=
  ∃ y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z

private def IsApexLikeOn {W : Type*} (G : SimpleGraph W) (x : W) : Prop :=
  InTriangleOn G x ∧ ∀ y, G.Adj x y → InTriangleOn G y

private def NearApexOn {W : Type*} (G : SimpleGraph W) (x a : W) : Prop :=
  ∃ y, G.Adj x y ∧ G.Adj y a

private theorem Iso.inTriangleOn_iff {W₁ W₂ : Type*} {G : SimpleGraph W₁} {H : SimpleGraph W₂}
    (φ : G ≃g H) {x : W₁} : InTriangleOn H (φ x) ↔ InTriangleOn G x := by
  simp only [InTriangleOn, φ.surjective.exists, φ.map_adj_iff]

private theorem Iso.isApexLikeOn_iff {W₁ W₂ : Type*} {G : SimpleGraph W₁} {H : SimpleGraph W₂}
    (φ : G ≃g H) {x : W₁} : IsApexLikeOn H (φ x) ↔ IsApexLikeOn G x := by
  simp only [IsApexLikeOn, φ.surjective.forall, φ.map_adj_iff, φ.inTriangleOn_iff]

private theorem Iso.nearApexOn_iff {W₁ W₂ : Type*} {G : SimpleGraph W₁} {H : SimpleGraph W₂}
    (φ : G ≃g H) {x a : W₁} : NearApexOn H (φ x) (φ a) ↔ NearApexOn G x a := by
  simp only [NearApexOn, φ.surjective.exists, φ.map_adj_iff]

private theorem not_inTriangleOn_gadget {f : V → ZMod 2} (v : V)
    (α : {w : V // B.Adj v w} → ZMod 2) (hα : ∑ w, α w = f v) :
    ¬ InTriangleOn (cfiGraphOn B f) (.gadget v α hα) := by
  rintro ⟨y, z, hxy, hyz, hxz⟩
  cases y <;> cases z <;> simp only [cfiGraphOn_adj_gadget_edge, cfiGraphOn_adj_edge_edge,
    not_cfiGraphOn_adj_gadget_gadget, not_cfiGraphOn_adj_gadget_apex] at hxy hyz hxz
  obtain ⟨w₁, rfl, rfl⟩ := hxy
  obtain ⟨w₂, rfl, rfl⟩ := hxz
  exact hyz.2 (congrArg α (Subtype.ext (Sym2.congr_right.1 hyz.1)))

private theorem inTriangleOn_edge {f : V → ZMod 2} (e : Sym2 V) (he : e ∈ B.edgeSet) (b : ZMod 2) :
    InTriangleOn (cfiGraphOn B f) (.edge e he b) :=
  ⟨.edge e he (b + 1), .apex e he, ⟨rfl, (by decide : ∀ b : ZMod 2, b ≠ b + 1) b⟩, rfl, rfl⟩

private theorem inTriangleOn_apex {f : V → ZMod 2} (e : Sym2 V) (he : e ∈ B.edgeSet) :
    InTriangleOn (cfiGraphOn B f) (.apex e he) :=
  ⟨.edge e he 0, .edge e he 1, rfl, ⟨rfl, by decide⟩, rfl⟩

private theorem isApexLikeOn_apex {f : V → ZMod 2} (e : Sym2 V) (he : e ∈ B.edgeSet) :
    IsApexLikeOn (cfiGraphOn B f) (.apex e he) :=
  ⟨inTriangleOn_apex e he, fun y hy => by
    cases y with
    | edge e' he' b => exact inTriangleOn_edge e' he' b
    | _ => cases hy⟩

omit [DecidableEq V] [DecidableRel B.Adj] in
/-- In a connected graph on at least `3` vertices, every pair of vertices `{v, w}` has a boundary
edge to some third vertex outside `{v, w}`. -/
private theorem exists_boundary_edge_of_pair (hB : B.Connected) (hV : 3 ≤ Fintype.card V)
    (v w : V) : ∃ x ∈ ({v, w} : Set V), ∃ y ∉ ({v, w} : Set V), B.Adj x y := by
  classical
  have hlt : ({v, w} : Finset V).card < (Finset.univ : Finset V).card :=
    lt_of_le_of_lt Finset.card_le_two (by rw [Finset.card_univ]; omega)
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨d, -, hd₁, hd₂⟩ := (hB v z).some.exists_boundary_dart ({v, w} : Set V)
    (.inl rfl) (by simpa using hz)
  exact ⟨d.fst, hd₁, d.snd, hd₂, d.adj⟩

private theorem not_isApexLikeOn_edge (hB : B.Connected) (hV : 3 ≤ Fintype.card V)
    {f : V → ZMod 2} (e : Sym2 V) (he : e ∈ B.edgeSet) (b : ZMod 2) :
    ¬ IsApexLikeOn (cfiGraphOn B f) (.edge e he b) := by
  induction e using Sym2.ind with
  | _ v w =>
    obtain ⟨x, hx, u, hu, hxu⟩ := exists_boundary_edge_of_pair hB hV v w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx hu
    suffices ∀ a c (hac : B.Adj a c) (hau : B.Adj a u) (_ : u ≠ c) (he' : s(a, c) ∈ B.edgeSet),
        ¬ IsApexLikeOn (cfiGraphOn B f) (.edge s(a, c) he' b) by
      rcases hx with rfl | rfl
      · exact this x w he hxu hu.2 he
      · simpa only [Sym2.eq_swap (a := v)] using this x v he.symm hxu hu.1 (Sym2.eq_swap ▸ he)
    intro a c hac hau huc he' hapex
    let α : {z : V // B.Adj a z} → ZMod 2 := Pi.single ⟨c, hac⟩ b + Pi.single ⟨u, hau⟩ (f a + b)
    have hα : ∑ z, α z = f a := by
      simp [α, Finset.sum_add_distrib, ← add_assoc, add_comm b (f a), CharTwo.add_cancel_right]
    exact not_inTriangleOn_gadget a α hα (hapex.2 (.gadget a α hα)
      ⟨⟨c, hac⟩, rfl, by simp [α, Subtype.ext_iff, huc.symm]⟩)

private theorem nearApexOn_gadget_apex {f : V → ZMod 2} (v : V)
    (α : {w : V // B.Adj v w} → ZMod 2) (hα : ∑ w, α w = f v)
    (e : Sym2 V) (he : e ∈ B.edgeSet) :
    NearApexOn (cfiGraphOn B f) (.gadget v α hα) (.apex e he) ↔ v ∈ e := by
  constructor
  · rintro ⟨_ | ⟨e', he', b⟩ | _, hxy, hya⟩
    · cases hxy
    · obtain ⟨w, rfl, -⟩ := hxy
      exact hya ▸ Sym2.mem_mk_left v w.val
    · cases hxy
  · intro hv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
    exact ⟨.edge s(v, w) he (α ⟨w, he⟩), ⟨⟨w, he⟩, rfl, rfl⟩, rfl⟩

omit [DecidableEq V] [DecidableRel B.Adj] in
private theorem eq_of_forall_mem_edgeSet_iff (hB : B.Connected) (hV : 3 ≤ Fintype.card V)
    {v₁ v₂ : V} (h : ∀ e : Sym2 V, e ∈ B.edgeSet → (v₁ ∈ e ↔ v₂ ∈ e)) : v₁ = v₂ := by
  by_contra hne
  obtain ⟨x, hx, u, hu, hxu⟩ := exists_boundary_edge_of_pair hB hV v₁ v₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx hu
  rcases hx with rfl | rfl
  · simpa [Sym2.mem_iff, Ne.symm hne, Ne.symm hu.2] using (h s(x, u) hxu).1 (Sym2.mem_mk_left x u)
  · simpa [Sym2.mem_iff, hne, Ne.symm hu.1] using (h s(x, u) hxu).2 (Sym2.mem_mk_left x u)

private noncomputable def defaultDirOn (hB : B.Connected) (hV : 3 ≤ Fintype.card V) (v : V) :
    {w : V // B.Adj v w} :=
  ⟨(connected_exists_adj hB (by omega) v).choose,
    (connected_exists_adj hB (by omega) v).choose_spec⟩

private noncomputable def defaultGadgetOn (hB : B.Connected) (hV : 3 ≤ Fintype.card V)
    (f : V → ZMod 2) (v : V) : CFIVertexOn B f :=
  .gadget v (Pi.single (defaultDirOn hB hV v) (f v))
    (Fintype.sum_pi_single' (defaultDirOn hB hV v) (f v))

private noncomputable def gadgetBaseOn (hV : 3 ≤ Fintype.card V) {f : V → ZMod 2} :
    CFIVertexOn B f → V
  | .gadget v _ _ => v
  | _ => (Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card V)).some

private def edgeBitOn {f : V → ZMod 2} : CFIVertexOn B f → ZMod 2
  | .edge _ _ b => b
  | _ => 0

private theorem exists_iso_gadgetOn_eq {f g : V → ZMod 2} (φ : cfiGraphOn B f ≃g cfiGraphOn B g)
    (v : V) (α : {w : V // B.Adj v w} → ZMod 2) (hα : ∑ w, α w = f v) :
    ∃ v' β hβ, φ (.gadget v α hα) = .gadget v' β hβ := by
  have hx := φ.inTriangleOn_iff.not.2 (not_inTriangleOn_gadget v α hα)
  cases h : φ (.gadget v α hα) with
  | gadget v' β hβ => exact ⟨v', β, hβ, rfl⟩
  | edge e he b => exact absurd (inTriangleOn_edge e he b) (h ▸ hx)
  | apex e he => exact absurd (inTriangleOn_apex e he) (h ▸ hx)

private theorem exists_iso_apex_eq (hB : B.Connected) (hV : 3 ≤ Fintype.card V)
    {f g : V → ZMod 2} (φ : cfiGraphOn B f ≃g cfiGraphOn B g) (e : Sym2 V) (he : e ∈ B.edgeSet) :
    ∃ (e' : Sym2 V) (he' : e' ∈ B.edgeSet), φ (.apex e he) = .apex e' he' := by
  have hx := φ.isApexLikeOn_iff.2 (isApexLikeOn_apex e he)
  cases h : φ (.apex e he) with
  | gadget v α hα => exact absurd (h ▸ hx).1 (not_inTriangleOn_gadget v α hα)
  | edge e' he' b => exact absurd (h ▸ hx) (not_isApexLikeOn_edge hB hV e' he' b)
  | apex e' he' => exact ⟨e', he', rfl⟩

private theorem exists_edge_eq_of_inTriangleOn_not_isApexLikeOn {f : V → ZMod 2}
    {x : CFIVertexOn B f} (ht : InTriangleOn (cfiGraphOn B f) x)
    (ha : ¬ IsApexLikeOn (cfiGraphOn B f) x) :
    ∃ (e : Sym2 V) (he : e ∈ B.edgeSet) (b : ZMod 2), x = .edge e he b := by
  cases x with
  | gadget v α hα => exact absurd ht (not_inTriangleOn_gadget v α hα)
  | edge e he b => exact ⟨e, he, b, rfl⟩
  | apex e he => exact absurd (isApexLikeOn_apex e he) ha

private theorem exists_iso_defaultGadgetOn_eq (hB : B.Connected) (hV : 3 ≤ Fintype.card V)
    {f g : V → ZMod 2} (φ : cfiGraphOn B f ≃g cfiGraphOn B g) {v v' : V}
    (hv : gadgetBaseOn hV (φ (defaultGadgetOn hB hV f v)) = v') :
    ∃ β hβ, φ (defaultGadgetOn hB hV f v) = .gadget v' β hβ := by
  obtain ⟨v'', β, hβ, hv''⟩ := exists_iso_gadgetOn_eq φ v (Pi.single (defaultDirOn hB hV v) (f v)) _
  obtain rfl : v'' = v' := by simpa only [defaultGadgetOn, hv'', gadgetBaseOn] using hv
  exact ⟨β, hβ, hv''⟩

private theorem iso_gadgetBaseOn_eq (hB : B.Connected) (hV : 3 ≤ Fintype.card V)
    {f g : V → ZMod 2} (φ : cfiGraphOn B f ≃g cfiGraphOn B g) (v : V)
    (α : {w : V // B.Adj v w} → ZMod 2) (hα : ∑ w, α w = f v) :
    gadgetBaseOn hV (φ (.gadget v α hα)) = gadgetBaseOn hV (φ (defaultGadgetOn hB hV f v)) := by
  obtain ⟨v₁, α₁, hα₁, hv₁⟩ := exists_iso_gadgetOn_eq φ v α hα
  obtain ⟨β, hβ, hv₂⟩ := exists_iso_defaultGadgetOn_eq hB hV φ (v := v) rfl
  rw [hv₁, gadgetBaseOn]
  refine eq_of_forall_mem_edgeSet_iff hB hV fun e he => ?_
  obtain ⟨e', he', hea⟩ := exists_iso_apex_eq hB hV φ.symm e he
  rw [← nearApexOn_gadget_apex v₁ α₁ hα₁ e he, ← nearApexOn_gadget_apex _ β hβ e he, ← hv₁, ← hv₂]
  simp only [← φ.symm.nearApexOn_iff, hea, φ.symm_apply_apply, defaultGadgetOn,
    nearApexOn_gadget_apex]

private theorem gadgetBaseOn_symm_defaultGadgetOn (hB : B.Connected) (hV : 3 ≤ Fintype.card V)
    {f g : V → ZMod 2} (φ : cfiGraphOn B f ≃g cfiGraphOn B g) (v : V) :
    gadgetBaseOn hV
      (φ.symm (defaultGadgetOn hB hV g (gadgetBaseOn hV (φ (defaultGadgetOn hB hV f v))))) = v := by
  obtain ⟨β, hβ, hv'⟩ := exists_iso_defaultGadgetOn_eq hB hV φ rfl
  rw [← iso_gadgetBaseOn_eq hB hV φ.symm _ β hβ, ← hv', φ.symm_apply_apply,
    defaultGadgetOn, gadgetBaseOn]

private noncomputable def isoBaseEquivOn (hB : B.Connected) (hV : 3 ≤ Fintype.card V)
    {f g : V → ZMod 2} (φ : cfiGraphOn B f ≃g cfiGraphOn B g) : V ≃ V where
  toFun v := gadgetBaseOn hV (φ (defaultGadgetOn hB hV f v))
  invFun v' := gadgetBaseOn hV (φ.symm (defaultGadgetOn hB hV g v'))
  left_inv := gadgetBaseOn_symm_defaultGadgetOn hB hV φ
  right_inv := gadgetBaseOn_symm_defaultGadgetOn hB hV φ.symm

private theorem exists_iso_apexOn_eq (hB : B.Connected) (hV : 3 ≤ Fintype.card V)
    {f g : V → ZMod 2} (φ : cfiGraphOn B f ≃g cfiGraphOn B g) {e : Sym2 V} (he : e ∈ B.edgeSet) :
    ∃ he' : e.map (isoBaseEquivOn hB hV φ) ∈ B.edgeSet,
      φ (.apex e he) = .apex (e.map (isoBaseEquivOn hB hV φ)) he' := by
  set π := isoBaseEquivOn hB hV φ
  obtain ⟨e', he', hφe⟩ := exists_iso_apex_eq hB hV φ e he
  obtain rfl : e' = e.map π := by
    ext z
    obtain ⟨u, rfl⟩ := π.surjective z
    obtain ⟨β, hβ, hv'⟩ := exists_iso_defaultGadgetOn_eq hB hV φ (v' := π u) rfl
    simp only [← nearApexOn_gadget_apex (π u) β hβ e' he', ← hv', ← hφe, φ.nearApexOn_iff,
      defaultGadgetOn, nearApexOn_gadget_apex, Sym2.mem_map, π.injective.eq_iff, exists_eq_right]
  exact ⟨he', hφe⟩

private theorem map_mem_edgeSet_isoBaseEquivOn (hB : B.Connected) (hV : 3 ≤ Fintype.card V)
    {f g : V → ZMod 2} (φ : cfiGraphOn B f ≃g cfiGraphOn B g) {e : Sym2 V} (he : e ∈ B.edgeSet) :
    e.map (isoBaseEquivOn hB hV φ) ∈ B.edgeSet :=
  (exists_iso_apexOn_eq hB hV φ he).1

private theorem isoBaseEquivOn_adj_iff (hB : B.Connected) (hV : 3 ≤ Fintype.card V)
    {f g : V → ZMod 2} (φ : cfiGraphOn B f ≃g cfiGraphOn B g) (v w : V) :
    B.Adj (isoBaseEquivOn hB hV φ v) (isoBaseEquivOn hB hV φ w) ↔ B.Adj v w :=
  ⟨fun h => by
    have h' := map_mem_edgeSet_isoBaseEquivOn hB hV φ.symm (e := s(_, _)) h
    have hl : ∀ x, isoBaseEquivOn hB hV φ.symm (isoBaseEquivOn hB hV φ x) = x :=
      gadgetBaseOn_symm_defaultGadgetOn hB hV φ
    simpa only [Sym2.map_mk, hl, B.mem_edgeSet] using h',
   fun h => map_mem_edgeSet_isoBaseEquivOn hB hV φ (e := s(v, w)) h⟩

private theorem iso_apply_apexOn (hB : B.Connected) (hV : 3 ≤ Fintype.card V)
    {f g : V → ZMod 2} (φ : cfiGraphOn B f ≃g cfiGraphOn B g) (e : Sym2 V) (he : e ∈ B.edgeSet) :
    φ (.apex e he) =
      .apex (e.map (isoBaseEquivOn hB hV φ)) (map_mem_edgeSet_isoBaseEquivOn hB hV φ he) :=
  (exists_iso_apexOn_eq hB hV φ he).2

private theorem zmod_two_eq_add_of_ne_on {c₀ c₁ : ZMod 2} (hne : c₀ ≠ c₁) (b : ZMod 2) :
    (if b = 0 then c₀ else c₁) = b + c₀ := by
  decide +revert

private theorem iso_apply_edgeOn (hB : B.Connected) (hV : 3 ≤ Fintype.card V)
    {f g : V → ZMod 2} (φ : cfiGraphOn B f ≃g cfiGraphOn B g)
    (e : Sym2 V) (he : e ∈ B.edgeSet) (b : ZMod 2) :
    φ (.edge e he b) =
      .edge (e.map (isoBaseEquivOn hB hV φ)) (map_mem_edgeSet_isoBaseEquivOn hB hV φ he)
        (b + edgeBitOn (φ (.edge e he 0))) := by
  set π := isoBaseEquivOn hB hV φ
  have hbit (c : ZMod 2) : φ (.edge e he c) =
      .edge (e.map π) (map_mem_edgeSet_isoBaseEquivOn hB hV φ he)
        (edgeBitOn (φ (.edge e he c))) := by
    obtain ⟨e', he', b', hφc⟩ := exists_edge_eq_of_inTriangleOn_not_isApexLikeOn
      (φ.inTriangleOn_iff.2 (inTriangleOn_edge e he c))
      (φ.isApexLikeOn_iff.not.2 (not_isApexLikeOn_edge hB hV e he c))
    have hadj : e' = e.map π := by
      simpa only [hφc, iso_apply_apexOn hB hV φ e he, cfiGraphOn_adj_edge_apex] using
        φ.map_adj_iff.2 ((cfiGraphOn_adj_edge_apex e he c e he).2 rfl)
    subst hadj
    rw [hφc, edgeBitOn]
  have hne : edgeBitOn (φ (.edge e he 0)) ≠ edgeBitOn (φ (.edge e he 1)) := by
    have hadj := φ.map_adj_iff.2 ((cfiGraphOn_adj_edge_edge e he 0 e he 1).2 ⟨rfl, by decide⟩)
    rw [hbit 0, hbit 1, cfiGraphOn_adj_edge_edge] at hadj
    exact hadj.2
  rw [hbit b]
  exact congrArg _ <| (by fin_cases b <;> rfl : edgeBitOn (φ (.edge e he b)) = _).trans
    (zmod_two_eq_add_of_ne_on hne b)

omit [DecidableEq V] in
private theorem sum_symm_zero_diag_on (F : V → V → ZMod 2)
    (hsymm : ∀ v w, F v w = F w v) (hdiag : ∀ v, F v v = 0) :
    ∑ v : V, ∑ w : V, F v w = 0 :=
  Fintype.sum_prod_type' F ▸ Finset.sum_involution (fun p _ => p.swap)
    (fun p _ => hsymm p.2 p.1 ▸ CharTwo.add_self_eq_zero (F p.1 p.2))
    (fun ⟨_, w⟩ _ hne h => hne ((congrArg Prod.fst h).symm ▸ hdiag w))
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Prod.swap_swap _)

private theorem sum_eq_of_iso_on_of_three_le (hB : B.Connected) (hV : 3 ≤ Fintype.card V)
    {f g : V → ZMod 2} (φ : cfiGraphOn B f ≃g cfiGraphOn B g) :
    ∑ v : V, f v = ∑ v : V, g v := by
  set π := isoBaseEquivOn hB hV φ
  let F (v w : V) : ZMod 2 := if h : B.Adj v w then edgeBitOn (φ (.edge s(v, w) h 0)) else 0
  have hF_symm (v w : V) : F v w = F w v := by
    by_cases h : B.Adj v w
    · simp only [F, dite_eq_left h, dite_eq_left h.symm]
      congr 1
      simp [Sym2.eq_swap]
    · simp only [F, dite_eq_right h, dite_eq_right (fun (hw : B.Adj w v) => h hw.symm)]
  have hv_eq (v : V) : g (π v) = f v + ∑ w : V, F v w := by
    let α₀ : {w : V // B.Adj v w} → ZMod 2 := Pi.single (defaultDirOn hB hV v) (f v)
    have hα₀ : ∑ w, α₀ w = f v := Fintype.sum_pi_single' _ _
    obtain ⟨β, hβ, hv'⟩ := exists_iso_defaultGadgetOn_eq hB hV φ (v' := π v) rfl
    let eDir : {w : V // B.Adj v w} ≃ {z : V // B.Adj (π v) z} :=
      π.subtypeEquiv fun w => (isoBaseEquivOn_adj_iff hB hV φ v w).symm
    have hβ_apply (w : {w : V // B.Adj v w}) : β (eDir w) = α₀ w + F v w.val := by
      have hadj : (cfiGraphOn B g).Adj (φ (defaultGadgetOn hB hV f v))
          (φ (.edge s(v, w.val) w.property (α₀ w))) :=
        φ.map_adj_iff.2 ((cfiGraphOn_adj_gadget_edge v α₀ hα₀ s(v, w.val) w.property (α₀ w)).2
          ⟨w, rfl, rfl⟩)
      rw [hv', iso_apply_edgeOn hB hV φ s(v, w.val) w.property (α₀ w), cfiGraphOn_adj_gadget_edge]
        at hadj
      obtain ⟨z, hez, hbz⟩ := hadj
      obtain rfl : z = eDir w := Subtype.ext (Sym2.congr_right.1 hez.symm)
      simpa only [F, dite_eq_left w.property] using hbz.symm
    rw [← hβ, ← eDir.sum_comp β]
    simp only [hβ_apply, Finset.sum_add_distrib, hα₀, ← Fintype.sum_subtype_add_sum_subtype
      (fun w => B.Adj v w) (F v), Fintype.sum_eq_zero (fun w : {w // ¬ B.Adj v w} => F v w)
      (fun w => dite_eq_right w.property), add_zero]
  rw [← π.sum_comp g]
  simp only [hv_eq, Finset.sum_add_distrib, sum_symm_zero_diag_on F hF_symm
    (fun v => by simp only [F, B.loopless.irrefl v, ↓reduceDIte]), add_zero]

private theorem sum_eq_of_iso_on_of_card_eq_one (hcard : Fintype.card V = 1)
    {f g : V → ZMod 2} (φ : cfiGraphOn B f ≃g cfiGraphOn B g) :
    ∑ v : V, f v = ∑ v : V, g v := by
  obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.1 hcard
  have hnoAdj (v w : V) : ¬ B.Adj v w := fun h => B.ne_of_adj h ((hu v).trans (hu w).symm)
  have hne (h : V → ZMod 2) : Nonempty (CFIVertexOn B h) ↔ h u = 0 := by
    have : IsEmpty {w : V // B.Adj u w} := ⟨fun w => hnoAdj u w.val w.property⟩
    refine ⟨fun ⟨x⟩ => ?_, fun h0 => ⟨.gadget u isEmptyElim (by simp [h0])⟩⟩
    cases x with
    | gadget v α hα =>
      obtain rfl := hu v
      simpa using hα.symm
    | edge e he _ | apex e he =>
      induction e using Sym2.ind with | _ v w => exact absurd he (hnoAdj v w)
  have hiff : f u = 0 ↔ g u = 0 := by
    rw [← hne f, ← hne g]
    exact ⟨fun ⟨x⟩ => ⟨φ x⟩, fun ⟨y⟩ => ⟨φ.symm y⟩⟩
  rw [Fintype.sum_eq_single u fun v hv => absurd (hu v) hv,
    Fintype.sum_eq_single u fun v hv => absurd (hu v) hv]
  exact (by decide : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b) _ _ hiff

private theorem sum_eq_of_iso_on_of_card_eq_two (hB : B.Connected) (hcard : Fintype.card V = 2)
    {f g : V → ZMod 2} (φ : cfiGraphOn B f ≃g cfiGraphOn B g) :
    ∑ v : V, f v = ∑ v : V, g v := by
  obtain ⟨u, v, huv, huniv⟩ :=
    Finset.card_eq_two.1 (show (Finset.univ : Finset V).card = 2 from hcard)
  have hmem (z : V) : z = u ∨ z = v := by simpa [huniv] using Finset.mem_univ z
  have hadj : B.Adj u v := by
    obtain ⟨w, huw⟩ := connected_exists_adj hB (by omega) u
    exact (hmem w).resolve_left (B.ne_of_adj huw).symm ▸ huw
  have hedge (e : Sym2 V) (he : e ∈ B.edgeSet) : e = s(u, v) := by
    induction e using Sym2.ind with
    | _ a b =>
      have hab : B.Adj a b := he
      rcases hmem a with rfl | rfl <;> rcases hmem b with rfl | rfl <;>
        first | exact absurd hab (B.loopless.irrefl _) | rfl | exact Sym2.eq_swap
  have hsum1 {a b : V} (hab : B.Adj a b) (α : {w : V // B.Adj a w} → ZMod 2) :
      ∑ w, α w = α ⟨b, hab⟩ := Fintype.sum_eq_single ⟨b, hab⟩ fun w hw => absurd (Subtype.ext <| by
    have := B.ne_of_adj w.property
    have := B.ne_of_adj hab
    rcases hmem a with rfl | rfl <;> rcases hmem b with rfl | rfl <;>
      rcases hmem w.val with h | h <;> simp_all) hw
  let gu (h : V → ZMod 2) : CFIVertexOn B h := .gadget u (fun _ => h u) (hsum1 hadj _)
  let gv (h : V → ZMod 2) : CFIVertexOn B h := .gadget v (fun _ => h v) (hsum1 hadj.symm _)
  have huni (h : V → ZMod 2) :
      (∃ x : CFIVertexOn B h, ∀ y, y ≠ x → (cfiGraphOn B h).Adj x y) ↔ h u = h v := by
    refine ⟨fun ⟨x, hx⟩ => by_contra fun hne => ?_,
      fun huv_eq => ⟨.edge s(u, v) hadj (h u), fun y hy => ?_⟩⟩
    · cases x with
      | gadget _ _ _ => exact hx (.apex s(u, v) hadj) (by simp)
      | apex _ _ => exact hx (gu h) (by simp [gu])
      | edge _ _ b =>
        by_cases hbu : b = h u
        · obtain ⟨-, -, hbw⟩ := (cfiGraphOn_adj_edge_gadget ..).1 (hx (gv h) (by simp [gv]))
          exact hne (hbu.symm.trans hbw)
        · obtain ⟨-, -, hbw⟩ := (cfiGraphOn_adj_edge_gadget ..).1 (hx (gu h) (by simp [gu]))
          exact hbu hbw
    · cases y with
      | gadget w α hα =>
        rcases hmem w with rfl | rfl
        · exact ⟨⟨v, hadj⟩, rfl, hα.symm.trans (hsum1 hadj α)⟩
        · exact ⟨⟨u, hadj.symm⟩, Sym2.eq_swap, huv_eq.trans (hα.symm.trans (hsum1 hadj.symm α))⟩
      | edge e' he' b =>
        obtain rfl := hedge e' he'
        exact ⟨rfl, fun hbu => hy (by rw [hbu])⟩
      | apex e' he' => exact (hedge e' he').symm
  have hpres {h₁ h₂} (ψ : cfiGraphOn B h₁ ≃g cfiGraphOn B h₂) :
      (∃ x, ∀ y ≠ x, (cfiGraphOn B h₁).Adj x y) → (∃ x, ∀ y ≠ x, (cfiGraphOn B h₂).Adj x y) :=
    fun ⟨x, hx⟩ => ⟨ψ x, fun y hy => by
      simpa using ψ.map_adj_iff.2 (hx (ψ.symm y) fun h => hy (by rw [← h, ψ.apply_symm_apply]))⟩
  have hiff : f u = f v ↔ g u = g v := by
    rw [← huni f, ← huni g]
    exact ⟨hpres φ, hpres φ.symm⟩
  rw [huniv, Finset.sum_pair huv, Finset.sum_pair huv]
  exact (by decide : ∀ a b c d : ZMod 2, (a = b ↔ c = d) → a + b = c + d) _ _ _ _ hiff

private theorem sum_eq_of_iso_on (hB : B.Connected) {f g : V → ZMod 2}
    (φ : cfiGraphOn B f ≃g cfiGraphOn B g) :
    ∑ v : V, f v = ∑ v : V, g v := by
  have := Fintype.card_pos_iff.2 hB.nonempty
  rcases lt_trichotomy (Fintype.card V) 2 with h | h | h
  · exact sum_eq_of_iso_on_of_card_eq_one (by omega) φ
  · exact sum_eq_of_iso_on_of_card_eq_two hB h φ
  · exact sum_eq_of_iso_on_of_three_le hB h φ

/-- **Cai–Fürer–Immerman non-isomorphism over arbitrary connected base graphs**
([CaiFurerImmerman1992], Section 6): when `B` is connected and `∑ v, f v ≠ ∑ v, g v`,
`cfiGraphOn B f` and `cfiGraphOn B g` have no graph isomorphism. -/
theorem isEmpty_iso_cfiGraphOn_of_sum_ne (hB : B.Connected)
    {f g : V → ZMod 2} (hsum : ∑ v, f v ≠ ∑ v, g v) :
    IsEmpty (cfiGraphOn B f ≃g cfiGraphOn B g) :=
  ⟨fun φ => hsum (sum_eq_of_iso_on hB φ)⟩

private theorem zmod_two_add_one_eq_of_ne_on {a b : ZMod 2} (h : a ≠ b) : a + 1 = b := by
  decide +revert

private theorem nonempty_iso_cfiGraphOn_of_sum_eq_aux (hB : B.Connected) :
    ∀ (d : ℕ) {f g : V → ZMod 2},
      (Finset.univ.filter fun v => f v ≠ g v).card = d →
      ∑ v, f v = ∑ v, g v →
      Nonempty (cfiGraphOn B f ≃g cfiGraphOn B g)
  | 0, f, g, hd, _ => by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hd
    have hfg : f = g := funext fun v => not_ne_iff.1 (hd (Finset.mem_univ v))
    exact ⟨hfg ▸ Iso.refl⟩
  | 1, f, g, hd, hsum => by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hd
    have hu' (v) : f v ≠ g v ↔ v = u := by simpa using Finset.ext_iff.1 hu v
    have hsum' : ∑ v, g v = ∑ v, f v + 1 := by
      rw [← Finset.add_sum_erase _ g (Finset.mem_univ u),
        ← Finset.add_sum_erase _ f (Finset.mem_univ u),
        Finset.sum_congr rfl fun v hv =>
          (not_ne_iff.1 (mt (hu' v).1 (Finset.ne_of_mem_erase hv))).symm,
        ← zmod_two_add_one_eq_of_ne_on ((hu' u).2 rfl), add_right_comm]
    simp [hsum] at hsum'
  | d + 2, f, g, hd, hsum => by
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.1
      (show 1 < (Finset.univ.filter fun v => f v ≠ g v).card by omega)
    let f' : V → ZMod 2 := f + Pi.single u 1 + Pi.single w 1
    have hfu := zmod_two_add_one_eq_of_ne_on (Finset.mem_filter.1 hu).2
    have hfw := zmod_two_add_one_eq_of_ne_on (Finset.mem_filter.1 hw).2
    have hfilt : (Finset.univ.filter fun v => f' v ≠ g v) =
        ((Finset.univ.filter fun v => f v ≠ g v).erase u).erase w := by
      ext v
      rcases eq_or_ne v w with rfl | hvw
      · simp [f', huw.symm, hfw]
      · rcases eq_or_ne v u with rfl | hvu
        · simp [f', hvw, hfu]
        · simp [f', hvw, hvu]
    have hd' : (Finset.univ.filter fun v => f' v ≠ g v).card = d := by finset_card [hfilt]
    have hsum' : ∑ v, f' v = ∑ v, g v := by
      simp [f', Finset.sum_add_distrib, CharTwo.add_cancel_right, hsum]
    obtain ⟨ψ⟩ := nonempty_iso_cfiGraphOn_of_sum_eq_aux hB d hd' hsum'
    exact ⟨(cfiWalkFlipIso (hB u w).some rfl).trans ψ⟩

/-- Whenever `B` is connected and `∑ v, f v = ∑ v, g v`, `cfiGraphOn B f` and `cfiGraphOn B g`
are isomorphic. -/
theorem nonempty_iso_cfiGraphOn_of_sum_eq (hB : B.Connected) {f g : V → ZMod 2}
    (hsum : ∑ v, f v = ∑ v, g v) :
    Nonempty (cfiGraphOn B f ≃g cfiGraphOn B g) :=
  nonempty_iso_cfiGraphOn_of_sum_eq_aux hB _ rfl hsum

/-- **Cai–Fürer–Immerman isomorphism classification over arbitrary connected base graphs**
([CaiFurerImmerman1992], Section 6): for any connected `B`, `cfiGraphOn B f` and `cfiGraphOn B g`
are isomorphic if and only if their twist functions have the same `ZMod 2`-sum. -/
theorem nonempty_iso_cfiGraphOn_iff_sum_eq (hB : B.Connected) {f g : V → ZMod 2} :
    Nonempty (cfiGraphOn B f ≃g cfiGraphOn B g) ↔ ∑ v, f v = ∑ v, g v :=
  ⟨fun ⟨φ⟩ => sum_eq_of_iso_on hB φ, nonempty_iso_cfiGraphOn_of_sum_eq hB⟩

end NonIsomorphism

end SimpleGraph

section DegreeBound

open _root_.SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

/-- Every vertex of `cfiGraphOn B f` has at least one neighbor whenever every vertex of `B` has
at least one neighbor. -/
theorem exists_adj_cfiGraphOn {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] (hdeg : ∀ v : V, ∃ w : V, B.Adj v w)
    (f : V → ZMod 2) (x : CFIVertexOn B f) : ∃ y, (cfiGraphOn B f).Adj x y := by
  cases x with
  | gadget v α hα =>
    obtain ⟨w, hvw⟩ := hdeg v
    exact ⟨.edge s(v, w) hvw (α ⟨w, hvw⟩), (cfiGraphOn_adj_gadget_edge ..).2 ⟨⟨w, hvw⟩, rfl, rfl⟩⟩
  | edge e he _ => exact ⟨.apex e he, (cfiGraphOn_adj_edge_apex ..).2 rfl⟩
  | apex e he => exact ⟨.edge e he 0, (cfiGraphOn_adj_apex_edge ..).2 rfl⟩

/-- Every vertex of `cfiGraphOn B f` has degree at most `2 * 2 ^ (Δ - 1) + 2` whenever every vertex
of `B` has degree at most `Δ`: apex vertices have degree `2`, gadget vertices over `v` have degree
`B.degree v ≤ Δ`, and edge vertices on `s(u, v)` are adjacent to the paired edge vertex, the apex,
and at most `2 ^ (B.degree u - 1)` gadget vertices over `u` plus `2 ^ (B.degree v - 1)` over `v`. -/
theorem degree_cfiGraphOn_le {V : Type*} [Fintype V] [DecidableEq V] {B : SimpleGraph V}
    [DecidableRel B.Adj] {Δ : ℕ} (hdeg : ∀ v : V, B.degree v ≤ Δ)
    (f : V → ZMod 2) (x : CFIVertexOn B f) :
    (cfiGraphOn B f).degree x ≤ 2 * 2 ^ (Δ - 1) + 2 := by
  cases x with
  | apex e he =>
    have hsub : (cfiGraphOn B f).neighborFinset (.apex e he) ⊆
        {.edge e he 0, .edge e he 1} := fun y hy => by
      rw [mem_neighborFinset] at hy
      cases y with
      | edge e' he' b =>
        obtain rfl := (cfiGraphOn_adj_apex_edge ..).1 hy
        rw [Finset.mem_insert, Finset.mem_singleton]
        fin_cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      | _ => cases hy
    exact ((Finset.card_le_card hsub).trans Finset.card_le_two).trans (by omega)
  | gadget v α hα =>
    have hsub : (cfiGraphOn B f).neighborFinset (.gadget v α hα) ⊆
        Finset.univ.image fun w : {w : V // B.Adj v w} =>
          (CFIVertexOn.edge s(v, w.val) w.property (α w) : CFIVertexOn B f) := fun y hy => by
      rw [mem_neighborFinset] at hy
      cases y with
      | edge e he b =>
        obtain ⟨w, rfl, rfl⟩ := (cfiGraphOn_adj_gadget_edge ..).1 hy
        exact Finset.mem_image.2 ⟨w, Finset.mem_univ w, rfl⟩
      | _ => cases hy
    have hcard : (cfiGraphOn B f).degree (.gadget v α hα) ≤ B.degree v := by
      rw [← card_neighborFinset_eq_degree, ← B.card_neighborSet_eq_degree v]
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans_eq (Finset.card_univ))
    have hΔ : Δ ≤ 2 * 2 ^ (Δ - 1) + 2 := by
      rcases Δ with _ | d
      · omega
      · have hlt : d + 1 < 2 ^ (d + 1) := Nat.lt_two_pow_self
        rw [pow_succ'] at hlt
        simp only [Nat.add_sub_cancel]
        omega
    exact (hcard.trans (hdeg v)).trans hΔ
  | edge e he b =>
    induction e using Sym2.ind with
    | _ u v =>
      let N := (cfiGraphOn B f).neighborFinset (.edge s(u, v) he b)
      have hside (z w₀ : V) (hzw : B.Adj z w₀) :
          (N.filter fun y => y.fiber = .inl z).card ≤ 2 ^ (Δ - 1) := by
        have hsub : N.filter (fun y => y.fiber = .inl z) ⊆
            Finset.univ.image fun p : {α : {w : V // B.Adj z w} → ZMod 2 // ∑ w, α w = f z} =>
              CFIVertexOn.gadget z p.val p.property := fun y hy => by
          cases y with
          | gadget z' α hα =>
            obtain rfl : z' = z := by simpa using (Finset.mem_filter.1 hy).2
            exact Finset.mem_image.2 ⟨⟨α, hα⟩, Finset.mem_univ _, rfl⟩
          | _ => simp at hy
        refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
        rw [Finset.card_univ, SimpleGraph.card_gadgetAssignments_eq B z ⟨w₀, hzw⟩]
        exact Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right (hdeg z) 1)
      have hsub : N ⊆ ({.edge s(u, v) he (b + 1), .apex s(u, v) he} ∪
          N.filter (fun y => y.fiber = .inl u)) ∪ N.filter (fun y => y.fiber = .inl v) := by
        intro y hy
        have hadj := (mem_neighborFinset ..).1 hy
        cases y with
        | apex e' he' =>
          obtain rfl := (cfiGraphOn_adj_edge_apex ..).1 hadj
          simp
        | edge e' he' b' =>
          obtain ⟨rfl, hne⟩ := (cfiGraphOn_adj_edge_edge ..).1 hadj
          have hb' : b' = b + 1 := (by decide : ∀ x y : ZMod 2, x ≠ y → y = x + 1) b b' hne
          subst hb'
          simp
        | gadget z α hα =>
          obtain ⟨w, hew, -⟩ := (cfiGraphOn_adj_edge_gadget ..).1 hadj
          rcases Sym2.eq_iff.1 hew with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> simp [hy]
      have hcard := (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two
            (hside u v he))) _))
      have hv := hside v u he.symm
      rw [← card_neighborFinset_eq_degree]
      change N.card ≤ _
      omega

end Cslib.ForMathlib.SimpleGraph

end DegreeBound
