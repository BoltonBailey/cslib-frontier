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
* `DagState.buildSortTraceAux_succ_cases`: a traced sorter of depth `d + 1` whose state sits in
  `D` splits into the sorter of depth `d` and its nine steps, each of whose states sits in `D`.
* `DagState.buildSortTraceAux_one_cases`: the same split at depth one, down to the comparator
  layer and the identity wiring at each sort root.
* `DagState.buildHalves_nodes`, `DagState.buildChain_nodes`: the nodes that a pairing of halves
  and a chain append; `Dag.buildHalves_id_code`: pairing two identity wirings is the identity.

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

/-! ### Steps of a traced sorter inside a DAG -/

namespace DagState

open BitonicSort (arity mergeTraceSize sortTraceSize)

/-- Split a traced sorter of depth `d + 1` whose state sits in `D` into its steps: the sorter of
depth `d`, the two comparator layers, the three paired halves and the four chains, in build order.
To prove `P`, it suffices to prove it from the equation of each step and the fact that the state
after it sits in `D`, together with the equation of the whole sorter. -/
theorem buildSortTraceAux_succ_cases {D : Dag WireExpr S F} {r cmpT cmpF d : ℕ}
    {st : DagState WireExpr S F} (hIn : (buildSortTraceAux r cmpT cmpF (d + 1) st).1.InDag D)
    {P : Prop}
    (step :
      let n := arity d
      let mt := mergeTraceSize d
      let stz := sortTraceSize d
      ∀ s₀ mT mF sT sF, buildSortTraceAux r cmpT cmpF d st = (s₀, mT, mF, sT, sF) →
        s₀.InDag D →
      ∀ s₁ lT, s₀.buildLayer r n cmpT = (s₁, lT) → s₁.InDag D →
      ∀ s₂ lF, s₁.buildLayer r n cmpF = (s₂, lF) → s₂.InDag D →
      ∀ s₃ hmT, s₂.buildHalves mt mt n r mT mT = (s₃, hmT) → s₃.InDag D →
      ∀ s₄ hmF, s₃.buildHalves mt mt n r mF mF = (s₄, hmF) → s₄.InDag D →
      ∀ s₅ mT', s₄.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r lT hmT = (s₅, mT') →
        s₅.InDag D →
      ∀ s₆ mF', s₅.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r lF hmF = (s₆, mF') →
        s₆.InDag D →
      ∀ s₇ hs, s₆.buildHalves stz stz n r sT sF = (s₇, hs) → s₇.InDag D →
      ∀ s₈ sT', s₇.buildChain ((n + n) * r) (stz + stz) (mergeTraceSize (d + 1)) (n + n) (n + n) r
        hs mT' = (s₈, sT') → s₈.InDag D →
      ∀ s₉ sF', s₈.buildChain ((n + n) * r) (stz + stz) (mergeTraceSize (d + 1)) (n + n) (n + n) r
        hs mF' = (s₉, sF') → s₉.InDag D →
      buildSortTraceAux r cmpT cmpF (d + 1) st = (s₉, mT', mF', sT', sF') → P) : P := by
  dsimp only [buildSortTraceAux] at hIn
  have hIn8 := ((PureBuilder.buildChain ..).extends _).inDag hIn
  have hIn7 := ((PureBuilder.buildChain ..).extends _).inDag hIn8
  have hIn6 := ((PureBuilder.buildHalves ..).extends _).inDag hIn7
  have hIn5 := ((PureBuilder.buildChain ..).extends _).inDag hIn6
  have hIn4 := ((PureBuilder.buildChain ..).extends _).inDag hIn5
  have hIn3 := ((PureBuilder.buildHalves ..).extends _).inDag hIn4
  have hIn2 := ((PureBuilder.buildHalves ..).extends _).inDag hIn3
  have hIn1 := ((PureBuilder.buildLayer ..).extends _).inDag hIn2
  have hIn0 := ((PureBuilder.buildLayer ..).extends _).inDag hIn1
  refine step _ _ _ _ _ rfl hIn0 _ _ Prod.mk.eta.symm hIn1 _ _ Prod.mk.eta.symm hIn2
    _ _ Prod.mk.eta.symm hIn3 _ _ Prod.mk.eta.symm hIn4 _ _ Prod.mk.eta.symm hIn5
    _ _ Prod.mk.eta.symm hIn6 _ _ Prod.mk.eta.symm hIn7 _ _ Prod.mk.eta.symm hIn8
    _ _ Prod.mk.eta.symm hIn ?_
  dsimp only [buildSortTraceAux]

/-- Split a traced sorter of depth one whose state sits in `D` at its two sort roots `x`: each is a
sort chain over a pairing `hs` of the identity wiring `id0` and a merge chain `m` over the
comparator layer `l` and a pairing `hm` of `id0`. To prove `P` at both comparators and roots, it
suffices to prove it from these steps, each of whose states sits in `D`. -/
theorem buildSortTraceAux_one_cases {D : Dag WireExpr S F} {r cmpT cmpF : ℕ}
    {st next : DagState WireExpr S F} {mergeT mergeF sortT sortF : ℕ}
    (h : buildSortTraceAux r cmpT cmpF 1 st = (next, mergeT, mergeF, sortT, sortF))
    (hIn : next.InDag D) {P : ℕ → ℕ → Prop}
    (step : ∀ {cmp id0 l hm m hs x : ℕ} {sa sb sc sd se sf sg sh si sj : DagState WireExpr S F},
      D.nodes[id0]? = some (.wire r r WireExpr.idE) →
      sa.buildLayer r 1 cmp = (sb, l) → sb.InDag D →
      sc.buildHalves 0 0 1 r id0 id0 = (sd, hm) → sd.InDag D →
      se.buildChain ((1 + 1) * r) 1 (0 + 0) (1 + 1) (1 + 1) r l hm = (sf, m) → sf.InDag D →
      sg.buildHalves 0 0 1 r id0 id0 = (sh, hs) → sh.InDag D →
      si.buildChain ((1 + 1) * r) (0 + 0) 1 (1 + 1) (1 + 1) r hs m = (sj, x) → sj.InDag D →
      P cmp x) :
    P cmpT sortT ∧ P cmpF sortF := by
  have hIn' : (buildSortTraceAux r cmpT cmpF (0 + 1) st).1.InDag D := by
    rw [show 0 + 1 = 1 from rfl, h]
    exact hIn
  refine buildSortTraceAux_succ_cases hIn' ?_
  intro n mt stz s0 mT mF sT sF hr0 hIn0 s1 lT hr1 hIn1 s2 lF hr2 hIn2
    s3 hmT hr3 hIn3 s4 hmF hr4 hIn4 s5 mT' hr5 hIn5 s6 mF' hr6 hIn6
    s7 hs hr7 hIn7 s8 sT' hr8 hIn8 s9 sF' hr9 hIn9 hres
  have hroots := h.symm.trans hres
  simp only [Prod.mk.injEq] at hroots
  obtain ⟨-, -, -, rfl, rfl⟩ := hroots
  rcases hp : st.push (.wire r r WireExpr.idE) with ⟨s, id0⟩
  simp only [buildSortTraceAux, hp, Prod.mk.injEq] at hr0
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hr0
  obtain ⟨-, hid0x⟩ := hIn0.of_push hp
  exact ⟨step hid0x hr1 hIn1 hr3 hIn3 hr5 hIn5 hr7 hIn7 hr8 hIn8,
    step hid0x hr2 hIn2 hr4 hIn4 hr6 hIn6 hr7 hIn7 hr9 hIn9⟩

/-- The three nodes that `DagState.buildHalves` appends, once its final state sits in `D`: the
parallel pair of the halves, the collecting wiring and their composition at the returned index. -/
theorem buildHalves_nodes {D : Dag WireExpr S F} {s s' : DagState WireExpr S F} {a b n r l rt x : ℕ}
    (h : s.buildHalves a b n r l rt = (s', x)) (hIn : s'.InDag D) :
    ∃ par w, D.nodes[par]? = some (.parallel (n * r) (n * r) l rt) ∧
      D.nodes[w]? = some (.wire (a * 2 + n * r + (b * 2 + n * r)) ((a + b) * 2 + (n + n) * r)
        (DagSort.collectExpr a b n r)) ∧
      D.nodes[x]? = some (.comp ((n + n) * r) w par) := by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
  dsimp only [buildHalves] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x]
  exact ⟨_, _, h1x, h2x, h3x⟩

/-- The five nodes that `DagState.buildChain` appends, once its final state sits in `D`: an
identity wiring, its parallel pair with `snd`, the composition with `fst`, the output wiring and
the outer composition at the returned index. -/
theorem buildChain_nodes {D : Dag WireExpr S F} {s s' : DagState WireExpr S F}
    {input a b n m r fst snd x : ℕ} (h : s.buildChain input a b n m r fst snd = (s', x))
    (hIn : s'.InDag D) :
    ∃ idn par inner w, D.nodes[idn]? = some (.wire (a * 2) (a * 2) WireExpr.idE) ∧
      D.nodes[par]? = some (.parallel (a * 2) (n * r) idn snd) ∧
      D.nodes[inner]? = some (.comp input par fst) ∧
      D.nodes[w]? = some (.wire (a * 2 + (b * 2 + m * r)) ((a + b) * 2 + m * r) WireExpr.idE) ∧
      D.nodes[x]? = some (.comp input w inner) := by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
  dsimp only [buildChain] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  exact ⟨_, _, _, _, h1x, h2x, h3x, h4x, h5x⟩

end DagState

/-! ### Identity wirings -/

namespace Dag

open Circuit WireExpr

/-- Pairing two copies of the identity wiring `id0` of width `r` with the trivial collection
`DagSort.collectExpr 0 0 1 r` gives the identity code of width `2 * r`. -/
theorem buildHalves_id_code [DagSubstMap S] [DagCodeFamily F] {D : Dag WireExpr S F}
    (hD : D.ChildrenEarlier) {r id0 : ℕ} (hid0x : D.nodes[id0]? = some (.wire r r idE))
    {st s : DagState WireExpr S F} {hs : ℕ} (h : st.buildHalves 0 0 1 r id0 id0 = (s, hs))
    (hIn : s.InDag D) :
    D.code hs = ([], List.range (2 * r)) := by
  have hidWire : (DagWireMap.wire idE : ℕ → ℕ) = _root_.id :=
    funext fun x => by simp [idE, WireExpr.eval_affine]
  have hIdCode : D.code id0 = ([], List.range r) := by
    rw [hD.code_eq hid0x]
    simp [DagNode.eval, hidWire]
  obtain ⟨par, w, h1x, h2x, h3x⟩ := DagState.buildHalves_nodes h hIn
  have hpar : D.code par = ([], List.range (2 * r)) := by
    rw [hD.code_eq h1x]
    simp only [DagNode.eval, hIdCode, Nat.one_mul, parallelCode_eq_shift, appendCode,
      Circuit.appendCode, shiftCode, List.map_nil, List.nil_append, List.length_nil,
      shiftCodeWire_zero, List.map_id, Prod.mk.injEq, true_and]
    rw [show 2 * r = r + r by omega, List.range_add]
    congr 1
    · conv_rhs => rw [← List.map_id (List.range r)]
      exact List.map_congr_left fun j hj => by simp [shiftCodeWire, List.mem_range.mp hj]
    · exact List.map_congr_left fun j _ => by simp [shiftCodeWire, Nat.add_comm]
  have collectWire : (DagWireMap.wire (DagSort.collectExpr 0 0 1 r) : ℕ → ℕ) = _root_.id :=
    funext fun j => by
      simp only [WireExpr.wire_eq_eval, DagSort.collectExpr, WireExpr.eval, Nat.mod_zero, id_eq]
      split_ifs <;> omega
  rw [hD.code_eq h3x, DagNode.eval, hD.code_eq h2x, hpar]
  simp only [DagNode.eval, collectWire, List.map_id]
  exact compCode_range_left _ _ _ (by simp)

end Dag

end Cslib.Circuits.Boolean
