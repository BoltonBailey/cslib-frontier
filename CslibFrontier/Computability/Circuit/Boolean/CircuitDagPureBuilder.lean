/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagSortBuilder

/-!
# Pure circuit-DAG builders

A circuit DAG is built by a sequence of builders, each of which appends nodes to a
`DagState`. To read the final DAG back, one needs to know which of its nodes each builder
appended. This module gives two tools for that.

`DagState.InDag s D` says that the nodes of the state `s` are a prefix of the nodes of the
DAG `D`. Peeling one append off a state that sits in `D` gives the node lookup of that append
in `D` and leaves the earlier state in `D`.

A builder is pure (`PureBuilder`) if it ignores the contents of the state: the nodes it appends
and the value it returns depend only on the number of nodes already present. Such
a builder extends every state, so a state in `D` after the builder was already in `D` before
it. The traced sorter builders of `CircuitDagSortBuilder` and their steps are pure.

## Main definitions

* `DagState.InDag`: the nodes of a state are a prefix of the nodes of a DAG.
* `PureBuilder`: a builder whose appended nodes and return value depend only on the number of
  nodes of the incoming state.

## Main results

* `DagState.InDag.of_push`: if the state after an append sits in `D`, so does the state before
  it, and `D` has the appended node at the returned index.
* `PureBuilder.extends`, `PureBuilder.inDag`: a pure builder extends every state, so a state
  in `D` after it was in `D` before it.
* `PureBuilder.of_eq`: a builder that agrees on every state with its run on a dummy state of the
  same length is pure.
* `PureBuilder.buildSortTraceAux`, `PureBuilder.buildSortTrace`, `PureBuilder.buildUnsortAux`,
  `PureBuilder.buildUnsort` and their steps: the traced sorter builders and their reversals are
  pure.

## Notation

The scoped tactic `peel_pushes h => [x₁, ..., xₙ]` peels the last `n` appends off a state in a DAG
and names their node lookups.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

variable {W S F : Type*}

/-! ### States inside a DAG -/

namespace DagState

/-- `s.InDag D` means that the nodes of `s` are a prefix of the nodes of `D`. -/
def InDag (s : DagState W S F) (D : Dag W S F) : Prop := s.nodes <+: D.nodes

/-- A state sits in each of its own DAGs. -/
theorem inDag_toDag (s : DagState W S F) (r : ℕ) : s.InDag (s.toDag r) :=
  List.prefix_refl _

/-- If `s₁` extends to `s₂` and `s₂` sits in `D`, then `s₁` sits in `D`. -/
theorem Extends.inDag {s₁ s₂ : DagState W S F} {D : Dag W S F}
    (he : s₁.Extends s₂) (h : s₂.InDag D) : s₁.InDag D :=
  List.IsPrefix.trans he h

/-- If the state after an append sits in `D`, then `D` has the appended node at its index. -/
theorem inDag_push_getElem? {s : DagState W S F} {x : DagNode W S F} {D : Dag W S F}
    (h : (s.push x).1.InDag D) : D.nodes[(s.push x).2]? = some x := by
  simpa [push] using List.prefix_iff_getElem?.1 h _ (push_lt s x)

/-- If the state after an append sits in `D`, so does the state before it. -/
theorem inDag_push_prev {s : DagState W S F} {x : DagNode W S F} {D : Dag W S F}
    (h : (s.push x).1.InDag D) : s.InDag D :=
  (push_extends s x).inDag h

/-- Split an append whose result sits in `D` into the state before it, which sits in `D`, and
the lookup of the appended node. -/
theorem InDag.of_push {s s' : DagState W S F} {x : DagNode W S F} {D : Dag W S F} {i : ℕ}
    (h : s'.InDag D) (hp : s.push x = (s', i)) :
    s.InDag D ∧ D.nodes[i]? = some x := by
  have h' : (s.push x).1.InDag D := hp ▸ h
  refine ⟨inDag_push_prev h', ?_⟩
  simpa only [hp] using inDag_push_getElem? h'

/-- `peel_pushes h => [x₁, ..., xₙ]` peels the last `n` appends off the membership `h` and names
their node lookups `x₁`, ..., `xₙ` in append order. -/
scoped syntax "peel_pushes " ident " => " "[" ident,* "]" : tactic
scoped macro_rules
  | `(tactic| peel_pushes $h => [$x]) =>
    `(tactic| (have $x := DagState.inDag_push_getElem? $h
               replace $h := DagState.inDag_push_prev $h))
  | `(tactic| peel_pushes $h => [$x, $xs,*]) =>
    `(tactic| (peel_pushes $h => [$xs,*]
               have $x := DagState.inDag_push_getElem? $h
               replace $h := DagState.inDag_push_prev $h))

end DagState

/-! ### Pure builders -/

/-- A builder is pure if there are `tail` and `ret` such that on every state `s` it appends
`tail s.nodes.length` and returns `ret s.nodes.length`. -/
def PureBuilder {α : Type*} (build : DagState W S F → DagState W S F × α) : Prop :=
  ∃ (tail : ℕ → List (DagNode W S F)) (ret : ℕ → α),
    ∀ s : DagState W S F, build s = (⟨s.nodes ++ tail s.nodes.length⟩, ret s.nodes.length)

namespace PureBuilder

variable {α : Type*} {build : DagState W S F → DagState W S F × α}

/-- A pure builder extends every state. -/
theorem «extends» (hb : PureBuilder build) (s : DagState W S F) : s.Extends (build s).1 := by
  obtain ⟨tail, ret, hbuild⟩ := hb
  rw [hbuild s]
  exact List.prefix_append _ _

/-- If the state after a pure builder sits in `D`, so does the state before it. -/
theorem inDag (hb : PureBuilder build) {s t : DagState W S F} {x : α} {D : Dag W S F}
    (heq : build s = (t, x)) (ht : t.InDag D) : s.InDag D :=
  (hb.extends s).inDag (by rw [heq]; exact ht)

/-- A builder is pure if, on every state `s`, its result is `s` followed by the nodes past
position `s.nodes.length` of its result on the dummy state of `s.nodes.length` copies of
`propagate 0`, together with its return value on that dummy state. -/
theorem of_eq
    (h : ∀ s : DagState W S F,
      let dummy : DagState W S F := ⟨List.replicate s.nodes.length (.propagate 0)⟩
      build s = (⟨s.nodes ++ (build dummy).1.nodes.drop s.nodes.length⟩, (build dummy).2)) :
    PureBuilder build :=
  let dummy (m : ℕ) : DagState W S F := ⟨List.replicate m (.propagate 0)⟩
  ⟨fun m => (build (dummy m)).1.nodes.drop m, fun m => (build (dummy m)).2, h⟩

/-! ### The traced sorter builders are pure -/

section

attribute [local simp] DagState.push

/-- `DagState.buildLayer` is pure. -/
theorem buildLayer (r n cmp : ℕ) :
    PureBuilder (fun s : DagState WireExpr S F => s.buildLayer r n cmp) :=
  of_eq fun _ => by simp [DagState.buildLayer]

/-- `DagState.buildHalves` is pure. -/
theorem buildHalves (a b n r l rt : ℕ) :
    PureBuilder (fun s : DagState WireExpr S F => s.buildHalves a b n r l rt) :=
  of_eq fun _ => by simp [DagState.buildHalves]

/-- `DagState.buildChain` is pure. -/
theorem buildChain (input a b n m r fst snd : ℕ) :
    PureBuilder (fun s : DagState WireExpr S F => s.buildChain input a b n m r fst snd) :=
  of_eq fun _ => by simp [DagState.buildChain]

/-- `DagState.buildSortTraceAux` is pure. -/
theorem buildSortTraceAux (r cmpT cmpF : ℕ) :
    ∀ d, PureBuilder (fun s : DagState WireExpr S F => DagState.buildSortTraceAux r cmpT cmpF d s)
  | 0 => of_eq fun _ => by simp [DagState.buildSortTraceAux]
  | d + 1 => by
    obtain ⟨_, _, ih⟩ := buildSortTraceAux r cmpT cmpF d
    choose _ _ hLayer using @buildLayer S F
    choose _ _ hHalves using @buildHalves S F
    choose _ _ hChain using @buildChain S F
    exact of_eq fun _ => by simp [DagState.buildSortTraceAux, ih, hLayer, hHalves, hChain]

/-- `DagState.buildSortTrace` is pure. -/
theorem buildSortTrace {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) :
    PureBuilder (fun s : DagState WireExpr S F => s.buildSortTrace key d) := by
  choose _ _ hsort using @buildSortTraceAux S F
  exact of_eq fun _ => by simp [DagState.buildSortTrace, hsort]

/-- `DagState.buildUnlayer` is pure. -/
theorem buildUnlayer (r n sw : ℕ) :
    PureBuilder (fun s : DagState WireExpr S F => s.buildUnlayer r n sw) :=
  of_eq fun _ => by simp [DagState.buildUnlayer]

/-- `DagState.buildUnhalves` is pure. -/
theorem buildUnhalves (a b n r l rt : ℕ) :
    PureBuilder (fun s : DagState WireExpr S F => s.buildUnhalves a b n r l rt) :=
  of_eq fun _ => by simp [DagState.buildUnhalves]

/-- `DagState.buildUnchain` is pure. -/
theorem buildUnchain (a b n r fst snd : ℕ) :
    PureBuilder (fun s : DagState WireExpr S F => s.buildUnchain a b n r fst snd) :=
  of_eq fun _ => by simp [DagState.buildUnchain]

/-- `DagState.buildUnsortAux` is pure. -/
theorem buildUnsortAux (r sw : ℕ) :
    ∀ d, PureBuilder (fun s : DagState WireExpr S F => DagState.buildUnsortAux r sw d s)
  | 0 => of_eq fun _ => by simp [DagState.buildUnsortAux]
  | d + 1 => by
    obtain ⟨_, _, ih⟩ := buildUnsortAux r sw d
    choose _ _ hUnlayer using @buildUnlayer S F
    choose _ _ hUnhalves using @buildUnhalves S F
    choose _ _ hUnchain using @buildUnchain S F
    exact of_eq fun _ => by simp [DagState.buildUnsortAux, ih, hUnlayer, hUnhalves, hUnchain]

/-- `DagState.buildUnsort` is pure. -/
theorem buildUnsort (width d : ℕ) :
    PureBuilder (fun s : DagState WireExpr S F => s.buildUnsort width d) := by
  choose _ _ hunsort using @buildUnsortAux S F
  exact of_eq fun _ => by simp [DagState.buildUnsort, hunsort]

end

end PureBuilder

end Cslib.Circuits.Boolean
