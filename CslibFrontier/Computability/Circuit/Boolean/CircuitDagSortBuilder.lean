/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagBuilder
public import CslibFrontier.Computability.Circuit.Boolean.Sorting.LayerWireExpr
import CslibFrontier.Computability.Circuit.Boolean.BatcherPayload
import CslibFrontier.Computability.Circuit.Boolean.CircuitDagSortTrace

/-!
# Circuit-DAG builders for traced bitonic sorters

A `DagState` builds a `Dag` with shared subcircuits by appending one node at a time. This module
gives builders that append the nodes of the traced bitonic sorters and of their reversal. Each
builder reuses earlier nodes instead of copying their subcircuits: a traced bitonic sorter of
depth `d` takes a number of nodes linear in `d`, because each level points to the nodes of the
level below. The halves step is a `parallel` node followed by a reordering, which has the code of
`halves` by `bitonicSortTraceCircuit.code_append_halves_eq_parallel`.

Each `_spec` theorem says that, from a valid state, the builder returns a state that extends it,
is still valid, has a node realizing the target circuit, and has exactly the stated number of
new nodes. The builders work for any substitution map and code family.

## Main definitions

* `DagState.buildSortTraceAux`, `DagState.buildSortTrace`, `DagState.buildBitonicSort`: the
  traced bitonic merge and sort circuits, and the plain bitonic sorter, from the layer, halves and
  chain steps `DagState.buildLayer`, `DagState.buildHalves`, `DagState.buildChain`.
* `DagState.buildUnsortAux`, `DagState.buildUnsort`: the reverse traced sorter
  `bitonicUnsortCircuit`, from the steps `DagState.buildUnlayer`, `DagState.buildUnhalves`,
  `DagState.buildUnchain`.

## Main results

* `DagState.buildSortTraceAux_spec`: the traced merge and sort circuits of depth `d` in
  `1 + 39 * d` nodes, given nodes for the two comparators.
* `DagState.buildSortTrace_spec`, `DagState.buildBitonicSort_spec`: the traced sorter and, for
  positive record width, the plain bitonic sorter of depth `d`, in `3 + 39 * d` and `5 + 39 * d`
  nodes.
* `DagState.buildUnsort_spec`: the reverse traced sorter of depth `d` in `2 + 29 * d` nodes.

## Notation

The scoped term `chain_ext [e₁, ..., eₙ]` composes extensions, and the scoped tactic
`dag_push e v h := pf` names the extension, validity and realization facts of one append.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.DagState

open BitonicSort (arity mergeTraceSize sortTraceSize)
open bitonicSortTraceCircuit (comparator halves layer unlayer unhalves)
open WireExpr (idE shiftE)

/-- `chain_ext [e₁, ..., eₙ]` composes the extensions `e₁`, ..., `eₙ` in order. -/
scoped syntax "chain_ext" "[" term,+ "]" : term
scoped macro_rules
  | `(chain_ext [$e]) => `($e)
  | `(chain_ext [$e, $es,*]) => `(DagState.Extends.trans $e (chain_ext [$es,*]))

/-- `dag_push e v h := pf` names the extension, validity and node facts of a push. -/
scoped macro "dag_push " e:ident v:ident h:ident " := " pf:term : tactic =>
  `(tactic| obtain ⟨$e, $v, $h⟩ := push_with_extension ($pf))

variable {S F : Type*}

/-! ### Traced bitonic sorters -/

/-- Append a traced comparison layer `layer key n ascending`, given a node for its comparator. -/
def buildLayer (s : DagState WireExpr S F) (r n cmp : ℕ) : DagState WireExpr S F × ℕ :=
  let (s, g) := s.push (.wire ((n + n) * r) (n * (r + r)) (DagSort.gatherExpr n r))
  let (s, rep) := s.push (.replicate (r + r) n cmp)
  let (s, inner) := s.push (.comp ((n + n) * r) rep g)
  let (s, w) := s.push (.wire (n * (2 + (r + r))) (n * 2 + (n + n) * r)
    (DagSort.layerScatterExpr n r))
  s.push (.comp ((n + n) * r) w inner)

private theorem buildLayer_spec [DagSubstMap S] [DagCodeFamily F]
    {s : DagState WireExpr S F} (hV : s.Valid) {k r : ℕ} (key : Fin k → Fin r)
    (n : ℕ) (ascending : Bool) {cmp : ℕ} (hcmp : s.Has cmp (comparator key ascending)) :
    let res := s.buildLayer r n cmp
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (layer key n ascending) ∧
      res.1.nodes.length = s.nodes.length + 5 := by
  dsimp only [buildLayer]
  dag_push e1 v1 hg := push_wire hV (DagSort.gatherExpr n r) _ (DagSort.eval_gatherExpr n r)
  dag_push e2 v2 hrep := push_replicate v1 n (e1.has hcmp)
  dag_push e3 v3 hinner := push_comp v2 (e2.has hg) hrep
  dag_push e4 v4 hw :=
    push_wire v3 (DagSort.layerScatterExpr n r) _ (DagSort.eval_layerScatterExpr n r)
  dag_push e5 v5 hres := push_comp v4 (e4.has hinner) hw
  exact ⟨chain_ext [e1, e2, e3, e4, e5], v5, hres, by simp only [push_length]⟩

/-- Append `halves left right`, given nodes for `left` and `right`: a `parallel` node followed by
the `collectWiring` reordering. -/
def buildHalves (s : DagState WireExpr S F) (a b n r l rt : ℕ) : DagState WireExpr S F × ℕ :=
  let (s, par) := s.push (.parallel (n * r) (n * r) l rt)
  let (s, w) := s.push (.wire (a * 2 + n * r + (b * 2 + n * r))
    ((a + b) * 2 + (n + n) * r) (DagSort.collectExpr a b n r))
  s.push (.comp ((n + n) * r) w par)

private theorem buildHalves_spec [DagSubstMap S] [DagCodeFamily F]
    {s : DagState WireExpr S F} (hV : s.Valid) {a b n r l rt : ℕ}
    {left : Circuit signature (n * r) (a * 2 + n * r)}
    {right : Circuit signature (n * r) (b * 2 + n * r)}
    (hl : s.Has l left) (hr : s.Has rt right) :
    let res := s.buildHalves a b n r l rt
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (halves left right) ∧
      res.1.nodes.length = s.nodes.length + 3 := by
  dsimp only [buildHalves]
  dag_push e1 v1 hpar := push_parallel hV hl hr
  have hpar' :=
    hpar.congr_inputs (Nat.add_mul n n r).symm
      (bitonicSortTraceCircuit.code_append_halves_eq_parallel left right).symm
  dag_push e2 v2 hw := push_wire_of_realizes v1 (DagSort.collectExpr a b n r) _
    (Dag.realizes_collectWiring (push_getElem?_self _ _))
  dag_push e3 v3 hres := push_comp v2 (e2.has hpar') hw
  exact ⟨chain_ext [e1, e2, e3], v3, hres, by simp only [push_length]⟩

/-- Append `chain first second`, given nodes for `first` and `second`. -/
def buildChain (s : DagState WireExpr S F) (input a b n m r fst snd : ℕ) :
    DagState WireExpr S F × ℕ :=
  let (s, idn) := s.push (.wire (a * 2) (a * 2) idE)
  let (s, par) := s.push (.parallel (a * 2) (n * r) idn snd)
  let (s, inner) := s.push (.comp input par fst)
  let (s, w) := s.push (.wire (a * 2 + (b * 2 + m * r)) ((a + b) * 2 + m * r) idE)
  s.push (.comp input w inner)

private theorem buildChain_spec [DagSubstMap S] [DagCodeFamily F]
    {s : DagState WireExpr S F} (hV : s.Valid) {input a b n m r fst snd : ℕ}
    {first : Circuit signature input (a * 2 + n * r)}
    {second : Circuit signature (n * r) (b * 2 + m * r)}
    (hf : s.Has fst first) (hs : s.Has snd second) :
    let res := s.buildChain input a b n m r fst snd
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (bitonicSortTraceCircuit.chain first second) ∧
      res.1.nodes.length = s.nodes.length + 5 := by
  dsimp only [buildChain]
  dag_push e1 v1 hid := push_id hV (a * 2)
  dag_push e2 v2 hpar := push_parallel v1 hid (e1.has hs)
  dag_push e3 v3 hinner := push_comp v2 ((chain_ext [e1, e2]).has hf) hpar
  dag_push e4 v4 hw :=
    push_wire_of_realizes v3 idE _ (Dag.realizes_chainWiring (push_getElem?_self _ _))
  dag_push e5 v5 hres := push_comp v4 (e4.has hinner) hw
  exact ⟨chain_ext [e1, e2, e3, e4, e5], v5, hres, by simp only [push_length]⟩

/-- Append the traced merge and sort circuits of depth `d`, given the comparator nodes `cmpT`
(ascending) and `cmpF` (descending). Returns the new state and the nodes of the ascending and
descending merges and sorts. -/
def buildSortTraceAux (r cmpT cmpF : ℕ) :
    ℕ → DagState WireExpr S F → DagState WireExpr S F × ℕ × ℕ × ℕ × ℕ
  | 0, s =>
    let (s, id0) := s.push (.wire r r idE)
    (s, id0, id0, id0, id0)
  | d + 1, s =>
    let (s, mT, mF, sT, sF) := buildSortTraceAux r cmpT cmpF d s
    let n := arity d
    let mt := mergeTraceSize d
    let st := sortTraceSize d
    let (s, lT) := s.buildLayer r n cmpT
    let (s, lF) := s.buildLayer r n cmpF
    let (s, hmT) := s.buildHalves mt mt n r mT mT
    let (s, hmF) := s.buildHalves mt mt n r mF mF
    let (s, mT') := s.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r lT hmT
    let (s, mF') := s.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r lF hmF
    let (s, hs) := s.buildHalves st st n r sT sF
    let (s, sT') := s.buildChain ((n + n) * r) (st + st) (mergeTraceSize (d + 1))
      (n + n) (n + n) r hs mT'
    let (s, sF') := s.buildChain ((n + n) * r) (st + st) (mergeTraceSize (d + 1))
      (n + n) (n + n) r hs mF'
    (s, mT', mF', sT', sF')

/-- From a valid state with nodes for the two comparators, `buildSortTraceAux` appends
`1 + 39 * d` nodes, among them the traced merges and sorts of depth `d` in both directions. -/
theorem buildSortTraceAux_spec [DagSubstMap S] [DagCodeFamily F]
    {k r : ℕ} (key : Fin k → Fin r) {cmpT cmpF : ℕ} :
    ∀ d (s : DagState WireExpr S F), s.Valid →
      s.Has cmpT (comparator key true) →
      s.Has cmpF (comparator key false) →
      let (next, mergeT, mergeF, sortT, sortF) := buildSortTraceAux r cmpT cmpF d s
      s.Extends next ∧ next.Valid ∧
        next.Has mergeT (bitonicMergeTraceCircuit key d true) ∧
        next.Has mergeF (bitonicMergeTraceCircuit key d false) ∧
        next.Has sortT (bitonicSortTraceCircuit key d true) ∧
        next.Has sortF (bitonicSortTraceCircuit key d false) ∧
        next.nodes.length = s.nodes.length + 1 + 39 * d
  | 0, s, hV, _, _ => by
    dsimp only [buildSortTraceAux]
    dag_push e1 v1 hid := push_id hV r
    exact ⟨e1, v1,
      Dag.realizes_mergeTrace_zero key true hid,
      Dag.realizes_mergeTrace_zero key false hid,
      Dag.realizes_sortTrace_zero key true hid,
      Dag.realizes_sortTrace_zero key false hid,
      by simp [push_length]⟩
  | d + 1, s, hV, hcT, hcF => by
    dsimp only [buildSortTraceAux]
    obtain ⟨e0, v0, hmT, hmF, hsT, hsF, hlen0⟩ := buildSortTraceAux_spec key d s hV hcT hcF
    obtain ⟨e1, v1, hlT, hlen1⟩ := buildLayer_spec v0 key (arity d) true (e0.has hcT)
    obtain ⟨e2, v2, hlF, hlen2⟩ :=
      buildLayer_spec v1 key (arity d) false ((chain_ext [e0, e1]).has hcF)
    obtain ⟨e3, v3, hhmT, hlen3⟩ :=
      buildHalves_spec v2 ((chain_ext [e1, e2]).has hmT) ((chain_ext [e1, e2]).has hmT)
    obtain ⟨e4, v4, hhmF, hlen4⟩ := buildHalves_spec v3
      ((chain_ext [e1, e2, e3]).has hmF) ((chain_ext [e1, e2, e3]).has hmF)
    obtain ⟨e5, v5, hmT', hlen5⟩ :=
      buildChain_spec v4 ((chain_ext [e2, e3, e4]).has hlT) (e4.has hhmT)
    obtain ⟨e6, v6, hmF', hlen6⟩ :=
      buildChain_spec v5 ((chain_ext [e3, e4, e5]).has hlF) (e5.has hhmF)
    have e06 := chain_ext [e1, e2, e3, e4, e5, e6]
    obtain ⟨e7, v7, hhs, hlen7⟩ := buildHalves_spec v6 (e06.has hsT) (e06.has hsF)
    have hmT'c : Has _ _ (bitonicMergeTraceCircuit key (d + 1) true) :=
      (chain_ext [e6, e7]).has hmT'
    obtain ⟨e8, v8, hsT', hlen8⟩ := buildChain_spec v7 hhs hmT'c
    have hmF'c : Has _ _ (bitonicMergeTraceCircuit key (d + 1) false) :=
      (chain_ext [e7, e8]).has hmF'
    obtain ⟨e9, v9, hsF', hlen9⟩ := buildChain_spec v8 (e8.has hhs) hmF'c
    refine ⟨chain_ext [e0, e06, e7, e8, e9], v9, (chain_ext [e6, e7, e8, e9]).has hmT',
      (chain_ext [e7, e8, e9]).has hmF', e9.has hsT', hsF', ?_⟩
    dsimp only [arity] at *; omega

/-- Append `bitonicSortTraceCircuit key d true`, together with leaves for its two comparators. -/
def buildSortTrace (s : DagState WireExpr S F) {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) :
    DagState WireExpr S F × ℕ :=
  let (s, cmpT) := s.push (.leaf (r + r) (comparator key true).code)
  let (s, cmpF) := s.push (.leaf (r + r) (comparator key false).code)
  let (s, _, _, sT, _) := buildSortTraceAux r cmpT cmpF d s
  (s, sT)

/-- From a valid state, `buildSortTrace` appends `3 + 39 * d` nodes and realizes the traced
ascending bitonic sorter of depth `d`. -/
theorem buildSortTrace_spec [DagSubstMap S] [DagCodeFamily F]
    {s : DagState WireExpr S F} (hV : s.Valid) {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) :
    let res := s.buildSortTrace key d
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (bitonicSortTraceCircuit key d true) ∧
      res.1.nodes.length = s.nodes.length + 3 + 39 * d := by
  dsimp only [buildSortTrace]
  dag_push e1 v1 hcT := push_leaf hV (comparator key true)
  dag_push e2 v2 hcF := push_leaf v1 (comparator key false)
  obtain ⟨e3, v3, _, _, hsT, _, hlen⟩ := buildSortTraceAux_spec key d _ v2 (e2.has hcT) hcF
  exact ⟨chain_ext [e1, e2, e3], v3, hsT, by simp only [push_length] at hlen; omega⟩

/-- Append the traced sorter of depth `d` followed by a wiring that drops its controls. For
`r ≠ 0` this is `bitonicSortCircuit key d true` (`buildBitonicSort_spec`). -/
def buildBitonicSort (s : DagState WireExpr S F) {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) :
    DagState WireExpr S F × ℕ :=
  let (s, st) := s.buildSortTrace key d
  let (s, w) := s.push (.wire (sortTraceSize d * 2 + arity d * r) (arity d * r)
    (shiftE (sortTraceSize d * 2)))
  s.push (.comp (arity d * r) w st)

/-- From a valid state, `buildBitonicSort` appends `5 + 39 * d` nodes and realizes the ascending
bitonic sorter of depth `d` on records of positive width `r`. -/
theorem buildBitonicSort_spec [DagSubstMap S] [DagCodeFamily F]
    {s : DagState WireExpr S F} (hV : s.Valid) {k r : ℕ} (key : Fin k → Fin r)
    (hr : r ≠ 0) (d : ℕ) :
    let res := s.buildBitonicSort key d
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (bitonicSortCircuit key d true) ∧
      res.1.nodes.length = s.nodes.length + 5 + 39 * d := by
  dsimp only [buildBitonicSort]
  obtain ⟨e1, v1, hst, hlen1⟩ := buildSortTrace_spec hV key d
  dag_push e2 v2 hw := push_wire v1 (shiftE (sortTraceSize d * 2))
    (Fin.natAdd (sortTraceSize d * 2) : Fin (arity d * r) → Fin _) (fun _ => by simp [Nat.add_comm])
  dag_push e3 v3 hres := push_comp v2 (e2.has hst) hw
  exact ⟨chain_ext [e1, e2, e3], v3, by simpa only [bitonicSortCircuit, ite_eq_right hr] using hres,
    by simp only [push_length]; omega⟩

/-! ### Reverse traced sorters -/

/-- Append a reverse comparison layer `unlayer n r`, given a node for the switch. -/
def buildUnlayer (s : DagState WireExpr S F) (r n sw : ℕ) : DagState WireExpr S F × ℕ :=
  let (s, g) := s.push (.wire (n * 2 + (n + n) * r) (n * (2 + (r + r)))
    (DagSort.unlayerGatherExpr n r))
  let (s, rep) := s.push (.replicate (2 + (r + r)) n sw)
  let (s, inner) := s.push (.comp (n * 2 + (n + n) * r) rep g)
  let (s, w) := s.push (.wire (n * (r + r)) ((n + n) * r) (DagSort.scatterExpr n r))
  s.push (.comp (n * 2 + (n + n) * r) w inner)

private theorem buildUnlayer_spec [DagSubstMap S] [DagCodeFamily F]
    {s : DagState WireExpr S F} (hV : s.Valid) (r n : ℕ) {sw : ℕ}
    (hsw : s.Has sw (compareSwapCircuit.switch r)) :
    let res := s.buildUnlayer r n sw
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (unlayer n r) ∧
      res.1.nodes.length = s.nodes.length + 5 := by
  dsimp only [buildUnlayer]
  dag_push e1 v1 hg :=
    push_wire hV (DagSort.unlayerGatherExpr n r) _ (DagSort.eval_unlayerGatherExpr n r)
  dag_push e2 v2 hrep := push_replicate v1 n (e1.has hsw)
  dag_push e3 v3 hinner := push_comp v2 (e2.has hg) hrep
  dag_push e4 v4 hw := push_wire v3 (DagSort.scatterExpr n r) _ (DagSort.eval_scatterExpr n r)
  dag_push e5 v5 hres := push_comp v4 (e4.has hinner) hw
  exact ⟨chain_ext [e1, e2, e3, e4, e5], v5, hres, by simp only [push_length]⟩

/-- Append `unhalves left right`, given nodes for `left` and `right`. -/
def buildUnhalves (s : DagState WireExpr S F) (a b n r l rt : ℕ) : DagState WireExpr S F × ℕ :=
  let inp := (a + b) * 2 + (n + n) * r
  let (s, sl) := s.push (.wire inp (a * 2 + n * r) (DagSort.selectExpr a (a + b) r 0 0))
  let (s, sr) := s.push (.wire inp (b * 2 + n * r) (DagSort.selectExpr b (a + b) r a n))
  let (s, lc) := s.push (.comp inp l sl)
  let (s, rc) := s.push (.comp inp rt sr)
  let (s, app) := s.push (.append inp lc rc)
  let (s, w) := s.push (.wire (n * r + n * r) ((n + n) * r) idE)
  s.push (.comp inp w app)

private theorem buildUnhalves_spec [DagSubstMap S] [DagCodeFamily F]
    {s : DagState WireExpr S F} (hV : s.Valid) {a b n r l rt : ℕ}
    {left : Circuit signature (a * 2 + n * r) (n * r)}
    {right : Circuit signature (b * 2 + n * r) (n * r)}
    (hl : s.Has l left) (hr : s.Has rt right) :
    let res := s.buildUnhalves a b n r l rt
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (unhalves left right) ∧
      res.1.nodes.length = s.nodes.length + 7 := by
  dsimp only [buildUnhalves]
  dag_push e1 v1 hsl := push_wire_of_realizes hV (DagSort.selectExpr a (a + b) r 0 0) _
    (Dag.realizes_select (Fin.castAdd b) (Fin.castAdd n) (fun _ => by simp) (fun _ => by simp)
      (push_getElem?_self s _))
  dag_push e2 v2 hsr := push_wire_of_realizes v1 (DagSort.selectExpr b (a + b) r a n) _
    (Dag.realizes_select (Fin.natAdd a) (Fin.natAdd n) (fun _ => by simp) (fun _ => by simp)
      (push_getElem?_self _ _))
  dag_push e3 v3 hlc := push_comp v2 (e2.has hsl) ((chain_ext [e1, e2]).has hl)
  dag_push e4 v4 hrc := push_comp v3 (e3.has hsr) ((chain_ext [e1, e2, e3]).has hr)
  dag_push e5 v5 happ := push_append v4 (e4.has hlc) hrc
  dag_push e6 v6 hw :=
    push_wire_of_realizes v5 idE _ (Dag.realizes_unhalvesWiring (push_getElem?_self _ _))
  dag_push e7 v7 hres := push_comp v6 (e6.has happ) hw
  exact ⟨chain_ext [e1, e2, e3, e4, e5, e6, e7], v7, hres, by simp only [push_length]⟩

/-- Append `unchain first second`, given nodes for `first` and `second`. -/
def buildUnchain (s : DagState WireExpr S F) (a b n r fst snd : ℕ) : DagState WireExpr S F × ℕ :=
  let inp := (a + b) * 2 + n * r
  let (s, w) := s.push (.wire inp (a * 2) idE)
  let (s, sel) := s.push (.wire inp (b * 2 + n * r) (DagSort.selectExpr b (a + b) r a 0))
  let (s, sc) := s.push (.comp inp snd sel)
  let (s, app) := s.push (.append inp w sc)
  s.push (.comp inp fst app)

private theorem buildUnchain_spec [DagSubstMap S] [DagCodeFamily F]
    {s : DagState WireExpr S F} (hV : s.Valid) {a b n r fst snd : ℕ}
    {first : Circuit signature (a * 2 + n * r) (n * r)}
    {second : Circuit signature (b * 2 + n * r) (n * r)}
    (hf : s.Has fst first) (hs : s.Has snd second) :
    let res := s.buildUnchain a b n r fst snd
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (bitonicSortTraceCircuit.unchain first second) ∧
      res.1.nodes.length = s.nodes.length + 5 := by
  dsimp only [buildUnchain]
  dag_push e1 v1 hw :=
    push_wire_of_realizes hV idE _ (Dag.realizes_unchainWiring (push_getElem?_self s _))
  dag_push e2 v2 hsel := push_wire_of_realizes v1 (DagSort.selectExpr b (a + b) r a 0) _
    (Dag.realizes_select (Fin.natAdd a) (id : Fin n → Fin n) (fun _ => by simp) (fun _ => by simp)
      (push_getElem?_self _ _))
  dag_push e3 v3 hsc := push_comp v2 hsel ((chain_ext [e1, e2]).has hs)
  dag_push e4 v4 happ := push_append v3 ((chain_ext [e2, e3]).has hw) hsc
  dag_push e5 v5 hres := push_comp v4 happ ((chain_ext [e1, e2, e3, e4]).has hf)
  exact ⟨chain_ext [e1, e2, e3, e4, e5], v5, hres, by simp only [push_length]⟩

/-- Append the reverse traced merge and sort circuits of depth `d`, given the switch node `sw`.
Returns the new state and the nodes of the reverse merge and the reverse sort. -/
def buildUnsortAux (r sw : ℕ) : ℕ → DagState WireExpr S F → DagState WireExpr S F × ℕ × ℕ
  | 0, s =>
    let (s, id0) := s.push (.wire r r idE)
    (s, id0, id0)
  | d + 1, s =>
    let (s, um, us) := buildUnsortAux r sw d s
    let n := arity d
    let mt := mergeTraceSize d
    let st := sortTraceSize d
    let (s, ul) := s.buildUnlayer r n sw
    let (s, uhm) := s.buildUnhalves mt mt n r um um
    let (s, um') := s.buildUnchain n (mt + mt) (n + n) r ul uhm
    let (s, uhs) := s.buildUnhalves st st n r us us
    let (s, us') := s.buildUnchain (st + st) (mergeTraceSize (d + 1)) (n + n) r uhs um'
    (s, um', us')

private theorem buildUnsortAux_spec [DagSubstMap S] [DagCodeFamily F] (r sw : ℕ) :
    ∀ d (s : DagState WireExpr S F), s.Valid → s.Has sw (compareSwapCircuit.switch r) →
      let (next, unmerge, unsort) := buildUnsortAux r sw d s
      s.Extends next ∧ next.Valid ∧
        next.Has unmerge (bitonicUnmergeCircuit r d) ∧
        next.Has unsort (bitonicUnsortCircuit r d) ∧
        next.nodes.length = s.nodes.length + 1 + 29 * d
  | 0, s, hV, _ => by
    dsimp only [buildUnsortAux]
    dag_push e1 v1 hid := push_id hV r
    exact ⟨e1, v1,
      Dag.realizes_unmerge_zero r hid,
      Dag.realizes_unsort_zero r hid,
      by simp [push_length]⟩
  | d + 1, s, hV, hsw => by
    dsimp only [buildUnsortAux]
    obtain ⟨e0, v0, hum, hus, hlen0⟩ := buildUnsortAux_spec r sw d s hV hsw
    obtain ⟨e1, v1, hul, hlen1⟩ := buildUnlayer_spec v0 r (arity d) (e0.has hsw)
    obtain ⟨e2, v2, huhm, hlen2⟩ := buildUnhalves_spec v1 (e1.has hum) (e1.has hum)
    obtain ⟨e3, v3, hum', hlen3⟩ := buildUnchain_spec v2 (e2.has hul) huhm
    have e03 := chain_ext [e1, e2, e3]
    obtain ⟨e4, v4, huhs, hlen4⟩ := buildUnhalves_spec v3 (e03.has hus) (e03.has hus)
    have hum'c : Has _ _ (bitonicUnmergeCircuit r (d + 1)) := e4.has hum'
    obtain ⟨e5, v5, hus', hlen5⟩ := buildUnchain_spec v4 huhs hum'c
    exact ⟨chain_ext [e0, e03, e4, e5], v5, (chain_ext [e4, e5]).has hum', hus', by omega⟩

/-- Append `bitonicUnsortCircuit width d`, together with a leaf for its switch. -/
def buildUnsort (s : DagState WireExpr S F) (width d : ℕ) : DagState WireExpr S F × ℕ :=
  let (s, sw) := s.push (.leaf (2 + (width + width)) (compareSwapCircuit.switch width).code)
  let (s, _, us) := buildUnsortAux width sw d s
  (s, us)

/-- From a valid state, `buildUnsort` appends `2 + 29 * d` nodes and realizes the reverse traced
sorter of depth `d` on records of width `width`. -/
theorem buildUnsort_spec [DagSubstMap S] [DagCodeFamily F]
    {s : DagState WireExpr S F} (hV : s.Valid) (width d : ℕ) :
    let res := s.buildUnsort width d
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (bitonicUnsortCircuit width d) ∧
      res.1.nodes.length = s.nodes.length + 2 + 29 * d := by
  dsimp only [buildUnsort]
  dag_push e1 v1 hsw := push_leaf hV (compareSwapCircuit.switch width)
  obtain ⟨e2, v2, _, hus, hlen⟩ := buildUnsortAux_spec width _ d _ v1 hsw
  exact ⟨e1.trans e2, v2, hus, by simp only [push_length] at hlen; omega⟩

end Cslib.Circuits.Boolean.DagState
