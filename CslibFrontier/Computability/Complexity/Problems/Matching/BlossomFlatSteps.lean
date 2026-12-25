/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matching.Blossom.State
public import CslibFrontier.Computability.Complexity.Problems.Matching.BlossomFlat
public import CslibFrontier.Computability.Complexity.Problems.TSP
public import CslibFrontier.Foundations.Data.List.CommonPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.List.Range
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Primal-Dual Phase Transitions and Step Certificate for Flat Edmonds' Blossom Arena

This module defines the primal-dual search, root-path tracing, and transition operations
(`flatExpandStep`, `flatContractStep`, `flatReroot`, `flatAugmentStep`, `flatGrowStep`,
`flatDualStep`, `flatPhaseStep`) over the flat blossom arena in
`CslibFrontier.Computability.Complexity.Problems.Matching.BlossomFlat`, and certifies
`ComputableInPolyTime` for `flatPhaseStep`.

Every inner loop (`flatRootPath`, `flatReroot`) and the reused shared helpers
(`Cslib.ForMathlib.List.splitCommonPrefix`, `Cslib.Algorithms.Lean.Matching.findMatchedPartner`,
and `Cslib.Algorithms.Lean.Matching.removeMatchingEdges`) are guarded or certified to be
**unconditionally** polynomial-time on arbitrary `FlatPhaseState` values, so `flatPhaseStep` can be
iterated with `ComputableInPolyTime.iterateWith_spec` in downstream proofs.

This module is the transition-step layer of Milestone 4 in the polynomial-time weighted blossom
matching effort (tracking issue #20970). Simulation/correctness against the inductive `PhaseState`,
iterated `encFlatPhaseState` size bounds, and the end-to-end polynomial-time weighted matching
certificate follow in subsequent modules.

## Main definitions

* `Cslib.Complexity.Matching.OuterOuterCand`, `OuterFreeCand`, `AugPathData`: candidate and
  augmentation records for primal-dual phase steps.
* `Cslib.Complexity.Matching.flatPhaseStep`: single primal-dual transition step on `FlatPhaseState`.

## Main results

* `Cslib.Complexity.Matching.computableInPolyTime_flatPhaseStep`

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Chapter 11.
-/

public section

namespace Cslib.Complexity.Matching

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Candidate and augmentation records -/

/-- Candidate tight edge between two distinct outer entries `(i₁, i₂)`. -/
structure OuterOuterCand where
  /-- First outer entry index. -/
  i₁ : ℕ
  /-- Second outer entry index. -/
  i₂ : ℕ
  /-- Endpoint in entry `i₁`. -/
  u : ℕ
  /-- Endpoint in entry `i₂`. -/
  v : ℕ
  deriving DecidableEq

/-- Framed outer–outer candidate encoding. -/
private enc_structure encOuterOuterCand : OuterOuterCand where
  i₁ : encUnary, i₂ : encUnary, u : encUnary, v : encUnary

/-- Candidate tight edge from an outer entry to a free entry `y` matched to `z`. -/
structure OuterFreeCand where
  /-- Endpoint in the outer entry. -/
  u : ℕ
  /-- Endpoint in the free entry `y`. -/
  v : ℕ
  /-- Free entry. -/
  y : FlatEntry
  /-- Matched partner entry of `y`. -/
  z : FlatEntry
  deriving DecidableEq

/-- Framed outer–free candidate encoding. -/
private enc_structure encOuterFreeCand : OuterFreeCand where
  u : encUnary, v : encUnary, y : encFlatEntry, z : encFlatEntry

/-- Reroot tasks and flipped external matching edges along an augmenting path. -/
structure AugPathData where
  /-- `(entryIdx, targetVertex)` pairs to reroot in place. -/
  reroots : List (ℕ × ℕ)
  /-- Old external matching edges to remove. -/
  oldMs : List (ℕ × ℕ)
  /-- New external matching edges to insert. -/
  newMs : List (ℕ × ℕ)
  deriving DecidableEq

/-- Framed augmenting-path data encoding. -/
private enc_structure encAugPathData : AugPathData where
  reroots : (encList (encProd encUnary encUnary)),
  oldMs : (encList (encProd encUnary encUnary)),
  newMs : (encList (encProd encUnary encUnary))

/-! ### Arithmetic and distance-matrix helpers -/

/-- Symmetrized distance matrix lookup `(u, v) ↦ dist D (min u v) (max u v)`. -/
@[expose] def flatSymmDist (D : List (List ℕ)) (u v : ℕ) : ℕ :=
  if u ≤ v then Cslib.Complexity.TSP.dist D u v else Cslib.Complexity.TSP.dist D v u

@[local fun_prop]
private theorem computableInPolyTime_flatSymmDist {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → List (List ℕ)} {u v : γ → ℕ}
    (hD : ComputableInPolyTime D encIn (encList (encList encNat)))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => flatSymmDist (D x) (u x) (v x)) encIn encNat := by
  polytime [flatSymmDist, Cslib.Complexity.TSP.dist]


/-! ### Edge dual evaluation and action search -/

/-- Whether an undirected edge `(u, v)` crosses the vertex list `S`
(exactly one endpoint in `S`). -/
@[expose] def flatCrossesVerts (S : List ℕ) (u v : ℕ) : Bool :=
  S.contains u != S.contains v

/-- Computable edge-dual value `y_u + y_v + ∑_{B crossing (u,v)} z_B` on `FlatPhaseState`. -/
@[expose] def flatRawEdgeDual (n : ℕ) (st : FlatPhaseState) (u v : ℕ) : ℤ :=
  let oddContrib : List ℤ := st.entries.flatMap fun fe =>
    (flatAllSubNodes st.nodes n fe.nodeId).flatMap fun k =>
      let nd := st.nodes.getD k defaultFlatNode
      if !nd.isLeaf && flatCrossesVerts (flatVerts st.nodes n k) u v then
        [(nd.weight : ℤ)]
      else []
  st.vertexPot.getD u 0 + st.vertexPot.getD v 0 + oddContrib.sum

@[local fun_prop]
private theorem computableInPolyTime_flatRawEdgeDual {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {st : γ → FlatPhaseState} {u v : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hst : ComputableInPolyTime st encIn encFlatPhaseState)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => flatRawEdgeDual (n x) (st x) (u x) (v x)) encIn encIntBin := by
  polytime [flatRawEdgeDual, flatCrossesVerts, defaultFlatNode]

private theorem findMatchedPartner_eq_find? (M : List (ℕ × ℕ)) (v : ℕ) :
    Cslib.Algorithms.Lean.Matching.findMatchedPartner M v =
      (M.find? fun e => e.1 == v || e.2 == v).map fun e => if e.1 == v then e.2 else e.1 := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    simp only [Cslib.Algorithms.Lean.Matching.findMatchedPartner, List.findSome?_cons,
      List.find?_cons] at ih ⊢
    by_cases h1 : e.1 = v
    · simp [h1]
    · by_cases h2 : e.2 = v
      · simp [h1, h2, beq_false_of_ne h1]
      · simp [h1, h2, beq_false_of_ne h1, beq_false_of_ne h2, ih]

@[local fun_prop]
private theorem computableInPolyTime_findMatchedPartner {γ : Type} {encIn : γ ↪ List Bool}
    {M : γ → List (ℕ × ℕ)} {v : γ → ℕ}
    (hM : ComputableInPolyTime M encIn (encList (encProd encUnary encUnary)))
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => Cslib.Algorithms.Lean.Matching.findMatchedPartner (M x) (v x))
      encIn (encSilentOption encUnary) := by
  have heq : (fun x => Cslib.Algorithms.Lean.Matching.findMatchedPartner (M x) (v x)) = fun x =>
      ((M x).find? fun e => e.1 == v x || e.2 == v x).map fun e =>
        if e.1 == v x then e.2 else e.1 :=
    funext fun x => findMatchedPartner_eq_find? (M x) (v x)
  rw [heq]
  polytime

/-- Find the index of a zero-weight non-trivial `inner` blossom (`label = 1`, `!isLeaf`,
`weight = 0`). -/
@[expose] def flatFindExpandIdx (st : FlatPhaseState) : Option ℕ :=
  (st.entries.zipIdx.find? fun p =>
    let nd := st.nodes.getD p.1.nodeId defaultFlatNode
    p.1.label == 1 && !nd.isLeaf && nd.weight == 0).map Prod.snd

@[local fun_prop]
private theorem computableInPolyTime_flatFindExpandIdx {γ : Type} {encIn : γ ↪ List Bool}
    {st : γ → FlatPhaseState} (hst : ComputableInPolyTime st encIn encFlatPhaseState) :
    ComputableInPolyTime (fun x => flatFindExpandIdx (st x)) encIn (encSilentOption encUnary) := by
  polytime [flatFindExpandIdx, defaultFlatNode]

/-- All outer–outer candidates between distinct `outer` (`label = 0`) entries. -/
@[expose] def flatOuterOuterCandidates (n : ℕ) (st : FlatPhaseState) :
    List OuterOuterCand :=
  st.entries.zipIdx.flatMap fun p₁ =>
    if p₁.1.label == 0 then
      st.entries.zipIdx.flatMap fun p₂ =>
        if p₂.1.label == 0 && p₁.2 != p₂.2 then
          let vs₁ := flatVerts st.nodes n p₁.1.nodeId
          let vs₂ := flatVerts st.nodes n p₂.1.nodeId
          ((List.range n).filter fun u => vs₁.contains u).flatMap fun u =>
            ((List.range n).filter fun v => vs₂.contains v).map fun v =>
              ⟨p₁.2, p₂.2, u, v⟩
        else []
    else []

@[local fun_prop]
private theorem computableInPolyTime_flatOuterOuterCandidates {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {st : γ → FlatPhaseState}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hst : ComputableInPolyTime st encIn encFlatPhaseState) :
    ComputableInPolyTime (fun x => flatOuterOuterCandidates (n x) (st x))
      encIn (encList encOuterOuterCand) := by
  polytime [flatOuterOuterCandidates]

/-- Find a tight edge `(u, v)` between two distinct `outer` entries `(i₁, i₂)`. -/
@[expose] def flatFindTightOuterOuter (D : List (List ℕ)) (st : FlatPhaseState) :
    Option OuterOuterCand :=
  (flatOuterOuterCandidates D.length st).find? fun c =>
    decide (flatRawEdgeDual D.length st c.u c.v = 2 * (flatSymmDist D c.u c.v : ℤ))

@[local fun_prop]
private theorem computableInPolyTime_flatFindTightOuterOuter {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → List (List ℕ)} {st : γ → FlatPhaseState}
    (hD : ComputableInPolyTime D encIn (encList (encList encNat)))
    (hst : ComputableInPolyTime st encIn encFlatPhaseState) :
    ComputableInPolyTime (fun x => flatFindTightOuterOuter (D x) (st x))
      encIn (encSilentOption encOuterOuterCand) := by
  polytime [flatFindTightOuterOuter]

/-- All outer–free candidates from an `outer` entry to a `free` (`label = 2`) entry `y` matched
to `z`. -/
@[expose] def flatOuterFreeCandidates (n : ℕ) (st : FlatPhaseState) :
    List OuterFreeCand :=
  st.entries.flatMap fun x =>
    if x.label == 0 then
      st.entries.flatMap fun y =>
        if y.label == 2 then
          (Cslib.Algorithms.Lean.Matching.findMatchedPartner st.extMatch
              (flatBase st.nodes n y.nodeId)).elim [] fun zb =>
            (st.entries.find? fun z => flatBase st.nodes n z.nodeId == zb).elim [] fun z =>
              let vx := flatVerts st.nodes n x.nodeId
              let vy := flatVerts st.nodes n y.nodeId
              ((List.range n).filter fun u => vx.contains u).flatMap fun u =>
                ((List.range n).filter fun v => vy.contains v).map fun v =>
                  ⟨u, v, y, z⟩
        else []
    else []

@[local fun_prop]
private theorem computableInPolyTime_flatOuterFreeCandidates {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {st : γ → FlatPhaseState}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hst : ComputableInPolyTime st encIn encFlatPhaseState) :
    ComputableInPolyTime (fun x => flatOuterFreeCandidates (n x) (st x))
      encIn (encList encOuterFreeCand) := by
  polytime [flatOuterFreeCandidates]

/-- Find a tight edge `(u, v)` from an `outer` entry to a `free` entry `y` matched to `z`. -/
@[expose] def flatFindTightOuterFree (D : List (List ℕ)) (st : FlatPhaseState) :
    Option OuterFreeCand :=
  (flatOuterFreeCandidates D.length st).find? fun c =>
    decide (flatRawEdgeDual D.length st c.u c.v = 2 * (flatSymmDist D c.u c.v : ℤ))

@[local fun_prop]
private theorem computableInPolyTime_flatFindTightOuterFree {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → List (List ℕ)} {st : γ → FlatPhaseState}
    (hD : ComputableInPolyTime D encIn (encList (encList encNat)))
    (hst : ComputableInPolyTime st encIn encFlatPhaseState) :
    ComputableInPolyTime (fun x => flatFindTightOuterFree (D x) (st x))
      encIn (encSilentOption encOuterFreeCand) := by
  polytime [flatFindTightOuterFree]

/-- Half-slack `((2 * w - ed).toNat) / 2` in binary. -/
@[expose] def flatHalfSlack (w : ℕ) (ed : ℤ) : ℕ :=
  (2 * (w : ℤ) - ed).toNat / 2

@[local fun_prop]
private theorem computableInPolyTime_flatHalfSlack {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → ℕ} {ed : γ → ℤ}
    (hw : ComputableInPolyTime w encIn encNat)
    (hed : ComputableInPolyTime ed encIn encIntBin) :
    ComputableInPolyTime (fun x => flatHalfSlack (w x) (ed x)) encIn encNat :=
  binary_div' (intBin_toNat.comp (by polytime)) (by polytime)

/-- Candidate dual step sizes (inner blossom weights, outer–free slacks,
outer–outer half-slacks). -/
@[expose] def flatDualDeltaCandidates (D : List (List ℕ)) (st : FlatPhaseState) : List ℕ :=
  let n := D.length
  let innerW := st.entries.flatMap fun fe =>
    let nd := st.nodes.getD fe.nodeId defaultFlatNode
    if fe.label == 1 && !nd.isLeaf then [nd.weight] else []
  let ofSlack := (flatOuterFreeCandidates n st).map fun c =>
    (2 * (flatSymmDist D c.u c.v : ℤ) - flatRawEdgeDual n st c.u c.v).toNat
  let ooHalf := (flatOuterOuterCandidates n st).map fun c =>
    flatHalfSlack (flatSymmDist D c.u c.v) (flatRawEdgeDual n st c.u c.v)
  innerW ++ ofSlack ++ ooHalf

/-- Minimum candidate dual step size from `flatDualDeltaCandidates D st`, defaulting to `0` when
the candidate list is empty. -/
@[expose] def flatComputeDualDelta (D : List (List ℕ)) (st : FlatPhaseState) : ℕ :=
  (flatDualDeltaCandidates D st).min?.getD 0

@[local fun_prop]
private theorem computableInPolyTime_flatComputeDualDelta {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → List (List ℕ)} {st : γ → FlatPhaseState}
    (hD : ComputableInPolyTime D encIn (encList (encList encNat)))
    (hst : ComputableInPolyTime st encIn encFlatPhaseState) :
    ComputableInPolyTime (fun x => flatComputeDualDelta (D x) (st x)) encIn encNat :=
  binary_min?_getD 0 (by polytime [flatDualDeltaCandidates, defaultFlatNode])

/-! ### Alternating-tree paths, LCA, and matching edge removal -/

/-- One parent-pointer step for `flatRootPath` (strictly decreasing index guard). -/
@[expose] def flatAncestorsStep (nodes : List FlatNode) (entries : List FlatEntry) (n : ℕ)
    (acc : List ℕ) : List ℕ :=
  if acc.isEmpty then []
  else
    let i := acc.headD 0
    (entries.getD i defaultFlatEntry).parentEdge.elim acc fun e =>
      ((entries.take i).zipIdx.find? fun p =>
          (flatVerts nodes n p.1.nodeId).contains e.1).elim acc fun p =>
        if p.2 < i then p.2 :: acc else acc

/-- Root-to-`i` path of forest entry indices in `entries` (returning `[i]` when `i` is out of
range or has no parent edge; in-range transition callers always pass valid entry indices). -/
@[expose] def flatRootPath (nodes : List FlatNode) (entries : List FlatEntry) (n i : ℕ) :
    List ℕ :=
  (flatAncestorsStep nodes entries n)^[entries.length] [i]

@[local fun_prop]
private theorem computableInPolyTime_flatRootPath {γ : Type} {encIn : γ ↪ List Bool}
    {nodes : γ → List FlatNode} {entries : γ → List FlatEntry} {n i : γ → ℕ}
    (hnodes : ComputableInPolyTime nodes encIn (encList encFlatNode))
    (hentries : ComputableInPolyTime entries encIn (encList encFlatEntry))
    (hn : ComputableInPolyTime n encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => flatRootPath (nodes x) (entries x) (n x) (i x))
      encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : ((List FlatNode × List FlatEntry) × ℕ) × List ℕ =>
        flatAncestorsStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encList encFlatNode) (encList encFlatEntry)) encUnary)
        (encList encUnary))
      (encList encUnary) := by
    polytime [flatAncestorsStep, defaultFlatEntry]
  have hinit : ComputableInPolyTime (fun x => [i x]) encIn (encList encUnary) := by
    polytime
  have hsteps : ComputableInPolyTime (fun x => (entries x).length) encIn encUnary := by
    polytime
  refine (iterateWith_spec (par := fun x => ((nodes x, entries x), n x))
    (step := fun par acc => flatAncestorsStep par.1.1 par.1.2 par.2 acc)
    (by polytime) hsteps hinit hstep
    (fun x k (acc : List ℕ) => acc.length ≤ k + 1 ∧ ∀ a ∈ acc, a ≤ i x)
    (fun x => ⟨le_rfl, fun a ha => by simp only [List.mem_singleton] at ha; omega⟩)
    (fun x k acc _ hinv => by
      obtain ⟨hlen, hle⟩ := hinv
      simp only [flatAncestorsStep]
      cases acc with
      | nil => exact ⟨by simp, (fun _ h => by cases h)⟩
      | cons hd tl =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
        cases (entries x).getD hd defaultFlatEntry |>.parentEdge with
        | none =>
          simp only [Option.elim_none]
          exact ⟨by simp only [List.length_cons] at hlen ⊢; omega, hle⟩
        | some e =>
          simp only [Option.elim_some]
          cases ((entries x).take hd).zipIdx.find? fun p =>
              (flatVerts (nodes x) (n x) p.1.nodeId).contains e.1 with
          | none =>
            simp only [Option.elim_none]
            exact ⟨by simp only [List.length_cons] at hlen ⊢; omega, hle⟩
          | some p =>
            simp only [Option.elim_some]
            by_cases hlt : p.2 < hd
            · simp only [hlt, ↓reduceIte]
              refine ⟨by simp only [List.length_cons] at hlen ⊢; omega, fun a ha => ?_⟩
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact Nat.le_trans (Nat.le_of_lt hlt) (hle hd List.mem_cons_self)
              · exact hle a ha'
            · simp only [hlt, ↓reduceIte]
              exact ⟨by simp only [List.length_cons] at hlen ⊢; omega, hle⟩)
    (size := fun x => ((entries x).length + 1) * (2 * (i x) + 1))
    (by growth_poly [hentries, hi])
    (fun x k acc hk hinv =>
      length_encList_unary_le (by omega) hinv.2)).1

private theorem removeMatchingEdges_eq_foldl_reverse (M es : List (ℕ × ℕ)) :
    Cslib.Algorithms.Lean.Matching.removeMatchingEdges M es =
      es.reverse.foldl
        (fun acc e => Cslib.Algorithms.Lean.Matching.removeMatchingEdge acc e.1 e.2) M := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    simp [Cslib.Algorithms.Lean.Matching.removeMatchingEdges, ih]

@[local fun_prop]
private theorem computableInPolyTime_removeMatchingEdges {γ : Type} {encIn : γ ↪ List Bool}
    {M es : γ → List (ℕ × ℕ)}
    (hM : ComputableInPolyTime M encIn (encList (encProd encUnary encUnary)))
    (hes : ComputableInPolyTime es encIn (encList (encProd encUnary encUnary))) :
    ComputableInPolyTime
      (fun x => Cslib.Algorithms.Lean.Matching.removeMatchingEdges (M x) (es x))
      encIn (encList (encProd encUnary encUnary)) := by
  have hstep : ComputableInPolyTime
      (fun q : (Bool × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        Cslib.Algorithms.Lean.Matching.removeMatchingEdge q.1.2 q.2.1 q.2.2)
      (encProd (encProd encBool (encList (encProd encUnary encUnary))) (encProd encUnary encUnary))
      (encList (encProd encUnary encUnary)) := by
    have heq : (fun q : (Bool × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        Cslib.Algorithms.Lean.Matching.removeMatchingEdge q.1.2 q.2.1 q.2.2) =
        fun q => q.1.2.eraseP fun e =>
          (e.1 == q.2.1 && e.2 == q.2.2) || (e.1 == q.2.2 && e.2 == q.2.1) := by
      funext q
      rfl
    rw [heq]
    polytime
  have hfold : ComputableInPolyTime
      (fun x => (es x).reverse.foldl
        (fun acc e => Cslib.Algorithms.Lean.Matching.removeMatchingEdge acc e.1 e.2) (M x))
      encIn (encList (encProd encUnary encUnary)) :=
    foldlWith_of_bounded_growth (encA := encProd encUnary encUnary) (encP := encBool)
      (par := fun _ => false) (list := fun x => (es x).reverse) (init := M)
      (step := fun _ acc e => Cslib.Algorithms.Lean.Matching.removeMatchingEdge acc e.1 e.2)
      (by polytime) (by polytime) hM hstep (growth := fun _ => 0) (by growth_poly)
      fun _ acc e _ => by
        rw [Cslib.Algorithms.Lean.Matching.removeMatchingEdge]
        simpa using length_encList_sublist (encProd encUnary encUnary)
          (List.eraseP_sublist (l := acc))
  exact (funext fun x => (removeMatchingEdges_eq_foldl_reverse (M x) (es x)).symm) ▸ hfold

/-! ### Primal-dual transitions (`flatExpandStep`, `flatContractStep`, `flatReroot`,
`flatAugmentStep`, `flatGrowStep`, `flatDualStep`) -/

/-- Flat non-recursive indexed version of `expandWalk` over `walk` (`isDown = true` for the
even-index downward walk, `isDown = false` for the odd-index upward walk). -/
@[expose] def flatExpandWalk (isDown : Bool) (nodes : List FlatNode) (n u v : ℕ)
    (walk : List FlatSlot) : List FlatEntry :=
  let L := walk.length
  (List.range L).map fun t =>
    let s := walk.getD t defaultFlatSlot
    if t == 0 then ⟨s.child, 1, some (u, v)⟩
    else if t == 1 && L == 2 then ⟨s.child, 1, some (u, v)⟩
    else if t % 2 == 1 then
      let prev := walk.getD (t - 1) defaultFlatSlot
      ⟨s.child, 0, some (flatBase nodes n prev.child, flatBase nodes n s.child)⟩
    else if isDown then
      ⟨s.child, 1, some (s.nextEntry, s.exitVert)⟩
    else
      let prev := walk.getD (t - 1) defaultFlatSlot
      ⟨s.child, 1, some (prev.exitVert, prev.nextEntry)⟩

@[local fun_prop]
private theorem computableInPolyTime_flatExpandWalk {γ : Type} {encIn : γ ↪ List Bool}
    {isDown : γ → Bool} {nodes : γ → List FlatNode} {n u v : γ → ℕ} {walk : γ → List FlatSlot}
    (hisDown : ComputableInPolyTime isDown encIn encBool)
    (hnodes : ComputableInPolyTime nodes encIn (encList encFlatNode))
    (hn : ComputableInPolyTime n encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary)
    (hwalk : ComputableInPolyTime walk encIn (encList encFlatSlot)) :
    ComputableInPolyTime
      (fun x => flatExpandWalk (isDown x) (nodes x) (n x) (u x) (v x) (walk x))
      encIn (encList encFlatEntry) := by
  polytime [flatExpandWalk, defaultFlatSlot]

/-- Inner helper for `flatExpandStep` once `head`, `tail`, and the entry index `j` are found. -/
@[expose] def flatExpandAt (n : ℕ) (st : FlatPhaseState) (idx u v : ℕ)
    (head : FlatSlot) (tail : List FlatSlot) (j : ℕ) : FlatPhaseState :=
  let ring := head :: tail
  let onPath :=
    if j % 2 == 0 then flatExpandWalk true st.nodes n u v (ring.take (j + 1)).reverse
    else flatExpandWalk false st.nodes n u v (ring.drop j ++ [head])
  let offPath :=
    if j % 2 == 0 then (tail.drop j).map fun s => ⟨s.child, 2, none⟩
    else (tail.take (j - 1)).map fun s => ⟨s.child, 2, none⟩
  { nodes := st.nodes
    vertexPot := st.vertexPot
    entries := st.entries.take idx ++ onPath ++ st.entries.drop (idx + 1) ++ offPath
    extMatch := flatOddSlotEdges tail ++ st.extMatch }

@[local fun_prop]
private theorem computableInPolyTime_flatExpandAt {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {st : γ → FlatPhaseState} {idx u v : γ → ℕ}
    {head : γ → FlatSlot} {tail : γ → List FlatSlot} {j : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hst : ComputableInPolyTime st encIn encFlatPhaseState)
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary)
    (hhead : ComputableInPolyTime head encIn encFlatSlot)
    (htail : ComputableInPolyTime tail encIn (encList encFlatSlot))
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime
      (fun x => flatExpandAt (n x) (st x) (idx x) (u x) (v x) (head x) (tail x) (j x))
      encIn encFlatPhaseState := by
  polytime [flatExpandAt]

/-- Flat blossom expansion step. -/
@[expose] def flatExpandStep (n : ℕ) (st : FlatPhaseState) (idx : ℕ) : FlatPhaseState :=
  st.entries[idx]?.elim st fun fe =>
    let nd := st.nodes.getD fe.nodeId defaultFlatNode
    if fe.label == 1 && !nd.isLeaf && nd.weight == 0 then
      fe.parentEdge.elim st fun uv =>
        if nd.slots.isEmpty then st
        else
          let head := nd.slots.headD defaultFlatSlot
          let tail := nd.slots.tail
          let j := (head :: tail).findIdx fun s => (flatVerts st.nodes n s.child).contains uv.2
          flatExpandAt n st idx uv.1 uv.2 head tail j
    else st

/-- Lookup `entries[k].parentEdge` with fallback `(u, v)`. -/
@[expose] def flatEntryParentEdge (entries : List FlatEntry) (k u v : ℕ) : ℕ × ℕ :=
  (entries.getD k defaultFlatEntry).parentEdge.getD (u, v)

@[local fun_prop]
private theorem computableInPolyTime_flatEntryParentEdge {γ : Type} {encIn : γ ↪ List Bool}
    {entries : γ → List FlatEntry} {k u v : γ → ℕ}
    (hentries : ComputableInPolyTime entries encIn (encList encFlatEntry))
    (hk : ComputableInPolyTime k encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => flatEntryParentEdge (entries x) (k x) (u x) (v x))
      encIn (encProd encUnary encUnary) := by
  polytime [flatEntryParentEdge, defaultFlatEntry]

/-- Flat forward slot construction along `lca :: rem₁`. -/
@[expose] def flatBuildForwardSlots (entries : List FlatEntry) (u v : ℕ) (l : List ℕ) :
    List FlatSlot :=
  (List.range l.length).map fun t =>
    let k := l.getD t 0
    let fe := entries.getD k defaultFlatEntry
    let edge :=
      if t + 1 < l.length then flatEntryParentEdge entries (l.getD (t + 1) 0) u v
      else (u, v)
    ⟨fe.nodeId, edge.1, edge.2⟩

@[local fun_prop]
private theorem computableInPolyTime_flatBuildForwardSlots {γ : Type} {encIn : γ ↪ List Bool}
    {entries : γ → List FlatEntry} {u v : γ → ℕ} {l : γ → List ℕ}
    (hentries : ComputableInPolyTime entries encIn (encList encFlatEntry))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary)
    (hl : ComputableInPolyTime l encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => flatBuildForwardSlots (entries x) (u x) (v x) (l x))
      encIn (encList encFlatSlot) := by
  polytime [flatBuildForwardSlots, defaultFlatEntry]

/-- Flat backward slot construction along `rem₂.reverse`. -/
@[expose] def flatBuildBackwardSlots (entries : List FlatEntry) (u v : ℕ) (l : List ℕ) :
    List FlatSlot :=
  l.map fun k =>
    let fe := entries.getD k defaultFlatEntry
    let edge := fe.parentEdge.elim (u, v) fun ab => (ab.2, ab.1)
    ⟨fe.nodeId, edge.1, edge.2⟩

@[local fun_prop]
private theorem computableInPolyTime_flatBuildBackwardSlots {γ : Type} {encIn : γ ↪ List Bool}
    {entries : γ → List FlatEntry} {u v : γ → ℕ} {l : γ → List ℕ}
    (hentries : ComputableInPolyTime entries encIn (encList encFlatEntry))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary)
    (hl : ComputableInPolyTime l encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => flatBuildBackwardSlots (entries x) (u x) (v x) (l x))
      encIn (encList encFlatSlot) := by
  polytime [flatBuildBackwardSlots, defaultFlatEntry]

/-- Inner helper for `flatContractStep` once `lca`, `rem₁`, `rem₂` are computed. -/
@[expose] def flatContractAt (st : FlatPhaseState) (u v lca : ℕ) (rem₁ rem₂ : List ℕ) :
    FlatPhaseState :=
  let slots := flatBuildForwardSlots st.entries u v (lca :: rem₁) ++
    flatBuildBackwardSlots st.entries u v rem₂.reverse
  let newId := st.nodes.length
  let newNode : FlatNode := ⟨false, 0, 0, slots⟩
  let dropSet := rem₁ ++ rem₂
  let entries' := st.entries.zipIdx.flatMap fun p =>
    if p.2 == lca then [⟨newId, 0, p.1.parentEdge⟩]
    else if dropSet.contains p.2 then []
    else [p.1]
  { nodes := st.nodes ++ [newNode]
    vertexPot := st.vertexPot
    entries := entries'
    extMatch := Cslib.Algorithms.Lean.Matching.removeMatchingEdges st.extMatch
      (flatOddSlotEdges slots.tail) }

@[local fun_prop]
private theorem computableInPolyTime_flatContractAt {γ : Type} {encIn : γ ↪ List Bool}
    {st : γ → FlatPhaseState} {u v lca : γ → ℕ} {rem₁ rem₂ : γ → List ℕ}
    (hst : ComputableInPolyTime st encIn encFlatPhaseState)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary)
    (hlca : ComputableInPolyTime lca encIn encUnary)
    (hrem₁ : ComputableInPolyTime rem₁ encIn (encList encUnary))
    (hrem₂ : ComputableInPolyTime rem₂ encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => flatContractAt (st x) (u x) (v x) (lca x) (rem₁ x) (rem₂ x))
      encIn encFlatPhaseState := by
  polytime [flatContractAt]

/-- Flat blossom contraction step (appends one new zero-weight node to `st.nodes`). -/
@[expose] def flatContractStep (n : ℕ) (st : FlatPhaseState) (i₁ i₂ u v : ℕ) : FlatPhaseState :=
  let p₁ := flatRootPath st.nodes st.entries n i₁
  let p₂ := flatRootPath st.nodes st.entries n i₂
  let (common, rem₁, rem₂) := Cslib.ForMathlib.List.splitCommonPrefix p₁ p₂
  if common.isEmpty then st
  else flatContractAt st u v (common.getD (common.length - 1) 0) rem₁ rem₂

/-- Flat `reverseRing` preserving the multiset of slot fields. -/
@[expose] def flatReverseRing (ring : List FlatSlot) : List FlatSlot :=
  let L := ring.length
  if L == 0 then []
  else
    (List.range L).map fun idx =>
      let orig := ring.getD ((L - idx) % L) defaultFlatSlot
      let prev := ring.getD ((L - idx - 1) % L) defaultFlatSlot
      ⟨orig.child, prev.nextEntry, prev.exitVert⟩

@[local fun_prop]
private theorem computableInPolyTime_flatReverseRing {γ : Type} {encIn : γ ↪ List Bool}
    {ring : γ → List FlatSlot} (hring : ComputableInPolyTime ring encIn (encList encFlatSlot)) :
    ComputableInPolyTime (fun x => flatReverseRing (ring x)) encIn (encList encFlatSlot) := by
  polytime [flatReverseRing, defaultFlatSlot]

/-- Child reroot tasks for consecutive pairs in an even-length prefix. -/
@[expose] def flatRerootEvenTasks (pref : List FlatSlot) : List (ℕ × ℕ) :=
  (List.range (pref.length / 2)).flatMap fun k =>
    let e₁ := pref.getD (2 * k) defaultFlatSlot
    let e₂ := pref.getD (2 * k + 1) defaultFlatSlot
    [(e₁.child, e₁.exitVert), (e₂.child, e₁.nextEntry)]

@[local fun_prop]
private theorem computableInPolyTime_flatRerootEvenTasks {γ : Type} {encIn : γ ↪ List Bool}
    {pref : γ → List FlatSlot} (hpref : ComputableInPolyTime pref encIn (encList encFlatSlot)) :
    ComputableInPolyTime (fun x => flatRerootEvenTasks (pref x))
      encIn (encList (encProd encUnary encUnary)) := by
  polytime [flatRerootEvenTasks, defaultFlatSlot]

/-- Inner worklist update for `flatRerootStep` given the target slot index `idx` in `nd.slots`. -/
@[expose] def flatRerootAt (nodes : List FlatNode) (rest : List (ℕ × ℕ)) (nid w : ℕ)
    (nd : FlatNode) (idx : ℕ) :
    List FlatNode × List (ℕ × ℕ) :=
  let ring := nd.slots
  let aligned := if idx % 2 == 0 then ring else flatReverseRing ring
  let j := if idx % 2 == 0 then idx else
    if idx < ring.length then ring.length - idx else ring.length
  let pref := aligned.take j
  let after := aligned.drop j
  if after.isEmpty then (nodes, rest)
  else
    let pivot := after.headD defaultFlatSlot
    let suff := after.tail
    let nd' : FlatNode := ⟨false, nd.vert, nd.weight, pivot :: (suff ++ pref)⟩
    let nodes' := nodes.set nid nd'
    let rawTasks := (pivot.child, w) :: flatRerootEvenTasks pref
    let validTasks := rawTasks.filter fun q =>
      decide (q.1 < nid) && decide (q.1 < nodes'.length)
    let queue' := (rest ++ validTasks).eraseDupsBy fun a b => decide (a.1 = b.1)
    (nodes', queue')

@[local fun_prop]
private theorem computableInPolyTime_flatRerootAt {γ : Type} {encIn : γ ↪ List Bool}
    {nodes : γ → List FlatNode} {rest : γ → List (ℕ × ℕ)} {nid w : γ → ℕ}
    {nd : γ → FlatNode} {idx : γ → ℕ}
    (hnodes : ComputableInPolyTime nodes encIn (encList encFlatNode))
    (hrest : ComputableInPolyTime rest encIn (encList (encProd encUnary encUnary)))
    (hnid : ComputableInPolyTime nid encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hnd : ComputableInPolyTime nd encIn encFlatNode)
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime
      (fun x => flatRerootAt (nodes x) (rest x) (nid x) (w x) (nd x) (idx x))
      encIn (encProd (encList encFlatNode) (encList (encProd encUnary encUnary))) := by
  have herase : ComputableInPolyTime
      (fun l : List (ℕ × ℕ) => l.eraseDupsBy fun a b => decide (a.1 = b.1))
      (encList (encProd encUnary encUnary)) (encList (encProd encUnary encUnary)) :=
    eraseDupsByWithInput (encIn := encList (encProd encUnary encUnary))
      (encA := encProd encUnary encUnary) id' (by polytime)
  polytime [flatRerootAt, defaultFlatSlot]

/-- One worklist step of in-place `flatReroot`: pops `(nid, w)` from `queue`, rotates/reverses
`nodes[nid].slots` in place, and pushes strictly smaller child IDs `< nid` (deduplicated). -/
@[expose] def flatRerootStep (n : ℕ) (st : List FlatNode × List (ℕ × ℕ)) :
    List FlatNode × List (ℕ × ℕ) :=
  if st.2.isEmpty then st
  else
    let hd := st.2.headD (0, 0)
    let rest := st.2.tail
    let nid := hd.1
    let w := hd.2
    if nid < st.1.length then
      let nd := st.1.getD nid defaultFlatNode
      if nd.isLeaf then (st.1, rest)
      else
        let idx := nd.slots.findIdx fun s => (flatVerts st.1 n s.child).contains w
        flatRerootAt st.1 rest nid w nd idx
    else (st.1, rest)

/-- In-place reroot of blossom `rootId` to vertex `target` in `nodes` (bounded by `2 * n` steps). -/
@[expose] def flatReroot (nodes : List FlatNode) (n rootId target : ℕ) : List FlatNode :=
  let init : List FlatNode × List (ℕ × ℕ) :=
    (nodes, if rootId < nodes.length then [(rootId, target)] else [])
  ((flatRerootStep n)^[2 * n] init).1

private def flatSlotWeight (s : FlatSlot) : ℕ :=
  s.child + s.exitVert + s.nextEntry + 1

private def flatNodeWeight (nd : FlatNode) : ℕ :=
  nd.vert + (encNat nd.weight).length + (nd.slots.map flatSlotWeight).sum + 1

private def flatNodesWeight (nodes : List FlatNode) : ℕ :=
  (nodes.map flatNodeWeight).sum

private theorem flatSlotWeight_bounds (s : FlatSlot) :
    flatSlotWeight s ≤ (encFlatSlot s).length ∧ (encFlatSlot s).length ≤ 2 * flatSlotWeight s := by
  have hlen : (encFlatSlot s).length = 2 * s.child + 2 * s.exitVert + s.nextEntry + 2 := by
    simp only [encFlatSlot_apply, encFlatSlotFields, length_encProd, encUnary_apply,
      List.length_replicate]
    omega
  unfold flatSlotWeight
  omega

private theorem flatSlotsWeight_bounds (slots : List FlatSlot) :
    (slots.map flatSlotWeight).sum ≤ (encList encFlatSlot slots).length ∧
    (encList encFlatSlot slots).length ≤ 5 * (slots.map flatSlotWeight).sum := by
  induction slots with
  | nil => simp [encList_nil]
  | cons s ss ih =>
    have hs := flatSlotWeight_bounds s
    have hpos : 1 ≤ flatSlotWeight s := by unfold flatSlotWeight; omega
    simp only [encList_cons, List.length_append, Cslib.Encoding.length_delimit, List.map_cons,
      List.sum_cons]
    omega

private theorem flatNodeWeight_bounds (nd : FlatNode) :
    flatNodeWeight nd ≤ (encFlatNode nd).length ∧
    (encFlatNode nd).length ≤ 5 * flatNodeWeight nd := by
  have hslots := flatSlotsWeight_bounds nd.slots
  have hlen : (encFlatNode nd).length =
      2 * nd.vert + 2 * (encNat nd.weight).length + (encList encFlatSlot nd.slots).length + 5 := by
    simp only [encFlatNode_apply, encFlatNodeFields, length_encProd, encBool_apply,
      encUnary_apply, List.length_replicate, List.length_singleton]
    omega
  unfold flatNodeWeight
  omega

private theorem flatNodesWeight_bounds (nodes : List FlatNode) :
    flatNodesWeight nodes ≤ (encList encFlatNode nodes).length ∧
    (encList encFlatNode nodes).length ≤ 11 * flatNodesWeight nodes := by
  induction nodes with
  | nil => simp [flatNodesWeight, encList_nil]
  | cons nd ns ih =>
    have hnd := flatNodeWeight_bounds nd
    have hpos : 1 ≤ flatNodeWeight nd := by unfold flatNodeWeight; omega
    simp only [flatNodesWeight, encList_cons, List.length_append, Cslib.Encoding.length_delimit,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem flatSlotWeight_sum_reverseRing (ring : List FlatSlot) :
    ((flatReverseRing ring).map flatSlotWeight).sum = (ring.map flatSlotWeight).sum := by
  unfold flatReverseRing
  cases hlen : ring.length with
  | zero =>
    obtain rfl : ring = [] := List.eq_nil_of_length_eq_zero hlen
    simp
  | succ k =>
    set L := k + 1
    have hne : (L == 0) = false := by simp [L]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hperm_idx : ∀ (f : ℕ → ℕ),
        ((List.range L).map f).Perm (List.range L) →
        ∀ g : FlatSlot → ℕ,
          ((List.range L).map fun i => g (ring.getD (f i) defaultFlatSlot)).sum =
          (ring.map g).sum := by
      intro f hpf g
      rw [show ((List.range L).map fun i => g (ring.getD (f i) defaultFlatSlot)) =
            ((List.range L).map f).map fun j => g (ring.getD j defaultFlatSlot) by
            simp [List.map_map, Function.comp_def], (hpf.map _).sum_eq]
      congr 1
      refine List.ext_getElem (by simp [L, hlen]) fun i hi _ => ?_
      have hiL : i < ring.length := by simpa [L, hlen] using hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]
    have hperm1 : ((List.range L).map fun i => (L - i) % L).Perm (List.range L) := by
      have heq : ((List.range L).map fun i => (L - i) % L) =
          0 :: ((List.range k).map Nat.succ).reverse := by
        refine List.ext_getElem (by simp [L]) fun i hi _ => ?_
        cases i with
        | zero => simp [L]
        | succ i =>
          have hi' : i < k := by simpa [L] using hi
          have hmod : (k + 1 - (i + 1)) % (k + 1) = k - i := by
            rw [show k + 1 - (i + 1) = k - i by omega]
            exact Nat.mod_eq_of_lt (by omega)
          simp only [List.getElem_map, List.getElem_range, List.getElem_cons_succ,
            List.getElem_reverse, List.length_map, List.length_range, L, hmod]
          omega
      rw [heq, List.range_succ_eq_map]
      exact (List.reverse_perm _).cons 0
    have hperm2 : ((List.range L).map fun i => (L - i - 1) % L).Perm (List.range L) := by
      have heq : ((List.range L).map fun i => (L - i - 1) % L) = (List.range L).reverse := by
        refine List.ext_getElem (by simp [L]) fun i hi _ => ?_
        have hi' : i < L := by simpa using hi
        simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range,
          Nat.mod_eq_of_lt (by omega : L - i - 1 < L)]
        omega
      exact heq.symm ▸ List.reverse_perm _
    rw [show (ring.map flatSlotWeight).sum =
        (ring.map fun s => s.child + s.exitVert + s.nextEntry + 1).sum from rfl]
    simp only [List.map_map, Function.comp_def, flatSlotWeight, List.sum_map_add,
      List.map_const', List.sum_replicate, smul_eq_mul, mul_one, List.length_range]
    rw [hperm_idx _ hperm1 FlatSlot.child, hperm_idx _ hperm2 FlatSlot.nextEntry,
      hperm_idx _ hperm2 FlatSlot.exitVert, hlen]
    omega

private theorem flatSlotWeight_sum_rotate (aligned : List FlatSlot) (j : ℕ) :
    ((aligned.drop j ++ aligned.take j).map flatSlotWeight).sum =
      (aligned.map flatSlotWeight).sum := by
  have hperm : (aligned.drop j ++ aligned.take j).Perm aligned :=
    List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop j aligned))
  exact (hperm.map flatSlotWeight).sum_eq

private theorem flatRerootStep_weight_len (n : ℕ) (st : List FlatNode × List (ℕ × ℕ)) :
    flatNodesWeight (flatRerootStep n st).1 = flatNodesWeight st.1 ∧
    (flatRerootStep n st).1.length = st.1.length := by
  rcases st with ⟨nodes, queue⟩
  dsimp only [flatRerootStep]
  cases queue with
  | nil => exact ⟨rfl, rfl⟩
  | cons hd rest =>
    rcases hd with ⟨nid, w⟩
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
    by_cases hnid : nid < nodes.length
    · simp only [hnid, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnid,
        Option.getD_some]
      by_cases hleaf : (nodes[nid]'hnid).isLeaf = true
      · simp [hleaf]
      · simp only [hleaf, flatRerootAt]
        set ring := (nodes[nid]'hnid).slots
        set idx := ring.findIdx fun s => (flatVerts nodes n s.child).contains w
        set aligned := if idx % 2 == 0 then ring else flatReverseRing ring
        set j := if idx % 2 == 0 then idx else
          if idx < ring.length then ring.length - idx else ring.length
        cases hafter : aligned.drop j with
        | nil => simp
        | cons pivot suff =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
            List.tail_cons]
          set nd' : FlatNode :=
            ⟨false, (nodes[nid]'hnid).vert, (nodes[nid]'hnid).weight,
              pivot :: (suff ++ aligned.take j)⟩
          have haligned_w : (aligned.map flatSlotWeight).sum = (ring.map flatSlotWeight).sum := by
            dsimp only [aligned]
            split_ifs
            · rfl
            · exact flatSlotWeight_sum_reverseRing ring
          have hslots_w : ((pivot :: (suff ++ aligned.take j)).map flatSlotWeight).sum =
              (ring.map flatSlotWeight).sum := by
            have h1 : pivot :: (suff ++ aligned.take j) = aligned.drop j ++ aligned.take j := by
              simp [hafter]
            rw [h1, flatSlotWeight_sum_rotate, haligned_w]
          have hnd_w : flatNodeWeight nd' = flatNodeWeight (nodes[nid]'hnid) := by
            simp only [nd', flatNodeWeight, hslots_w, ring]
          refine ⟨?_, List.length_set⟩
          have hnid' : nid < (nodes.map flatNodeWeight).length := by simpa using hnid
          simp only [flatNodesWeight, List.map_set, hnd_w]
          rw [← List.getElem_map (f := flatNodeWeight) (h := hnid'), List.set_getElem_self hnid']
    · simp [hnid]

private theorem flatRerootStep_queue (n : ℕ) (nodes : List FlatNode) (queue : List (ℕ × ℕ))
    (B : ℕ) (hB : flatNodesWeight nodes ≤ B)
    (hq_nd : (queue.map Prod.fst).Nodup)
    (hq_lt : ∀ p ∈ queue, p.1 < nodes.length ∧ p.2 ≤ B) :
    let res := flatRerootStep n (nodes, queue)
    (res.2.map Prod.fst).Nodup ∧ (∀ p ∈ res.2, p.1 < res.1.length ∧ p.2 ≤ B) := by
  dsimp only [flatRerootStep]
  cases queue with
  | nil => exact ⟨hq_nd, hq_lt⟩
  | cons hd rest =>
    rcases hd with ⟨nid, w⟩
    have hnid : nid < nodes.length := (hq_lt (nid, w) List.mem_cons_self).1
    have hrest : (rest.map Prod.fst).Nodup ∧ ∀ p ∈ rest, p.1 < nodes.length ∧ p.2 ≤ B :=
      ⟨(List.nodup_cons.mp hq_nd).2, fun p hp => hq_lt p (List.mem_cons_of_mem _ hp)⟩
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
      hnid, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnid, Option.getD_some]
    by_cases hleaf : (nodes[nid]'hnid).isLeaf = true
    · simpa only [hleaf, ↓reduceIte] using hrest
    · simp only [hleaf, flatRerootAt]
      set ring := (nodes[nid]'hnid).slots
      set idx := ring.findIdx fun s => (flatVerts nodes n s.child).contains w
      set aligned := if idx % 2 == 0 then ring else flatReverseRing ring
      set j := if idx % 2 == 0 then idx else
        if idx < ring.length then ring.length - idx else ring.length
      cases hafter : aligned.drop j with
      | nil => simpa only [List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true] using hrest
      | cons pivot suff =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
          List.tail_cons]
        have haligned_le : (aligned.map flatSlotWeight).sum ≤ B := by
          have hmem : flatNodeWeight (nodes[nid]'hnid) ≤ flatNodesWeight nodes :=
            List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hnid))
          have hnw : flatNodeWeight (nodes[nid]'hnid) = (nodes[nid]'hnid).vert +
              (encNat (nodes[nid]'hnid).weight).length + (ring.map flatSlotWeight).sum + 1 := rfl
          dsimp only [aligned]
          split_ifs
          · omega
          · rw [flatSlotWeight_sum_reverseRing]; omega
        refine ⟨List.nodup_map_eraseDupsBy Prod.fst _, fun p hp => ?_⟩
        rcases List.mem_append.mp (List.Sublist.subset List.eraseDupsBy_sublist hp) with h1 | h2
        · obtain ⟨h1a, h1b⟩ := hrest.2 p h1
          exact ⟨by simpa [List.length_set] using h1a, h1b⟩
        · obtain ⟨hp_raw, hp_cond⟩ := List.mem_filter.mp h2
          refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hp_cond).2, ?_⟩
          rcases List.mem_cons.mp hp_raw with rfl | hp_ev
          · exact (hq_lt (nid, w) List.mem_cons_self).2
          · simp only [flatRerootEvenTasks, List.mem_flatMap, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false] at hp_ev
            obtain ⟨k, hk, hpair⟩ := hp_ev
            set s := (aligned.take j).getD (2 * k) defaultFlatSlot
            have hk_lt : 2 * k < (aligned.take j).length := by omega
            have hs_mem : s ∈ aligned := by
              simp only [s, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt,
                Option.getD_some]
              exact List.mem_of_mem_take (List.getElem_mem hk_lt)
            have hsl := List.le_sum_of_mem (List.mem_map_of_mem (f := flatSlotWeight) hs_mem)
            have hsw : flatSlotWeight s = s.child + s.exitVert + s.nextEntry + 1 := rfl
            rcases hpair with rfl | rfl <;> omega

@[local fun_prop]
private theorem computableInPolyTime_flatReroot {γ : Type} {encIn : γ ↪ List Bool}
    {nodes : γ → List FlatNode} {n rootId target : γ → ℕ}
    (hnodes : ComputableInPolyTime nodes encIn (encList encFlatNode))
    (hn : ComputableInPolyTime n encIn encUnary)
    (hroot : ComputableInPolyTime rootId encIn encUnary)
    (htarg : ComputableInPolyTime target encIn encUnary) :
    ComputableInPolyTime (fun x => flatReroot (nodes x) (n x) (rootId x) (target x))
      encIn (encList encFlatNode) := by
  unfold flatReroot
  dsimp only
  refine (ComputableInPolyTime.fst (encList encFlatNode) _).comp
    (iterateWith_spec (encState := encProd (encList encFlatNode)
      (encList (encProd encUnary encUnary)))
    (count := fun x => 2 * n x) (step := flatRerootStep)
    (init := fun x => (nodes x, if rootId x < (nodes x).length then [(rootId x, target x)] else []))
    hn (by polytime) (by polytime) (by polytime [flatRerootStep, defaultFlatNode])
    (fun x _ st =>
      let B := flatNodesWeight (nodes x) + target x
      flatNodesWeight st.1 = flatNodesWeight (nodes x) ∧ st.1.length = (nodes x).length ∧
      (st.2.map Prod.fst).Nodup ∧ (∀ p ∈ st.2, p.1 < st.1.length ∧ p.2 ≤ B))
    (fun x => ⟨rfl, rfl, by split_ifs <;> simp, fun p hp => by
      split_ifs at hp with hlt
      · rcases List.mem_singleton.mp hp with rfl
        exact ⟨hlt, by omega⟩
      · cases hp⟩)
    (fun x _ st _ hinv =>
      let ⟨h1, h2⟩ := flatRerootStep_weight_len (n x) st
      let ⟨h3, h4⟩ := flatRerootStep_queue (n x) st.1 st.2 _ (by omega) hinv.2.2.1 hinv.2.2.2
      ⟨h1.trans hinv.1, h2.trans hinv.2.1, h3, h4⟩)
    (size := fun x =>
      let B := (encList encFlatNode (nodes x)).length + target x
      22 * B + 2 * (B * (2 * (4 * B + 2) + 1)) + 4)
    (by growth_poly [hnodes, htarg])
    (fun x _ st _ hinv => by
      have hw_le := (flatNodesWeight_bounds (nodes x)).1
      set B := (encList encFlatNode (nodes x)).length + target x
      have hst_enc : (encList encFlatNode st.1).length ≤ 11 * B := by
        have := (flatNodesWeight_bounds st.1).2; omega
      have hlen_le : st.1.length ≤ B := by
        have := length_le_length_encList encFlatNode (nodes x); omega
      have hq_len : st.2.length ≤ B :=
        ((List.length_map (f := Prod.fst)).symm.trans_le
          (List.length_le_of_nodup_lt hinv.2.2.1 fun a ha => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
            exact (hinv.2.2.2 p hp).1)).trans hlen_le
      have hq_enc := length_encList_le_mul (encProd encUnary encUnary) (b := 4 * B + 2)
        hq_len fun p hp => by
          obtain ⟨h1, h2⟩ := hinv.2.2.2 p hp
          enc_len
      enc_len)).1

/-- Inner helper for `flatAugmentPathData` parameterized by `k = (p.length - 1) / 2`. -/
@[expose] def flatAugmentPathDataAt (entries : List FlatEntry) (t : ℕ) (p : List ℕ) (k : ℕ) :
    AugPathData :=
  let pairReroots := (List.range k).flatMap fun j =>
    let r₀ := p.getD (2 * j) 0
    let r₁ := p.getD (2 * j + 1) 0
    let ab := flatEntryParentEdge entries r₁ t t
    [(r₀, ab.1), (r₁, ab.2)]
  let tailReroots :=
    if p.isEmpty then []
    else if p.length % 2 == 1 then [(p.getD (2 * k) 0, t)]
    else [(p.getD (2 * k) 0, t), (p.getD (2 * k + 1) 0, t)]
  let oldMs := (List.range k).map fun j =>
    flatEntryParentEdge entries (p.getD (2 * j + 2) 0) t t
  let newMs := (List.range k).map fun j =>
    flatEntryParentEdge entries (p.getD (2 * j + 1) 0) t t
  ⟨pairReroots ++ tailReroots, oldMs, newMs⟩

@[local fun_prop]
private theorem computableInPolyTime_flatAugmentPathDataAt {γ : Type} {encIn : γ ↪ List Bool}
    {entries : γ → List FlatEntry} {t k : γ → ℕ} {p : γ → List ℕ}
    (hentries : ComputableInPolyTime entries encIn (encList encFlatEntry))
    (ht : ComputableInPolyTime t encIn encUnary)
    (hp : ComputableInPolyTime p encIn (encList encUnary))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => flatAugmentPathDataAt (entries x) (t x) (p x) (k x))
      encIn encAugPathData := by
  polytime [flatAugmentPathDataAt]

/-- Non-recursive indexed augmenting-path data (reroot pairs and flipped external edges) along
`p`. -/
@[expose] def flatAugmentPathData (entries : List FlatEntry) (t : ℕ) (p : List ℕ) :
    AugPathData :=
  flatAugmentPathDataAt entries t p ((p.length - 1) / 2)

@[local fun_prop]
private theorem computableInPolyTime_flatAugmentPathData {γ : Type} {encIn : γ ↪ List Bool}
    {entries : γ → List FlatEntry} {t : γ → ℕ} {p : γ → List ℕ}
    (hentries : ComputableInPolyTime entries encIn (encList encFlatEntry))
    (ht : ComputableInPolyTime t encIn encUnary)
    (hp : ComputableInPolyTime p encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => flatAugmentPathData (entries x) (t x) (p x))
      encIn encAugPathData := by
  polytime [flatAugmentPathData]

/-- Sequentially reroot a list of `(entryIdx, targetVertex)` pairs in `nodes`. -/
@[expose] def flatRerootAll (n : ℕ) (entries : List FlatEntry) (nodes : List FlatNode)
    (reroots : List (ℕ × ℕ)) : List FlatNode :=
  reroots.foldl (fun acc q =>
    entries[q.1]?.elim acc fun fe => flatReroot acc n fe.nodeId q.2) nodes

/-- Flat augmentation step: reroots all blossoms along both root paths in place, flips the
matching edges, and resets labels for the next phase. -/
@[expose] def flatAugmentStep (n : ℕ) (st : FlatPhaseState) (i₁ i₂ u v : ℕ) : FlatPhaseState :=
  let p₁ := flatRootPath st.nodes st.entries n i₁
  let p₂ := flatRootPath st.nodes st.entries n i₂
  let d₁ := flatAugmentPathData st.entries u p₁
  let d₂ := flatAugmentPathData st.entries v p₂
  let nodes' := flatRerootAll n st.entries st.nodes (d₁.reroots ++ d₂.reroots)
  let extMatch' := (u, v) :: (d₁.newMs ++ d₂.newMs) ++
    Cslib.Algorithms.Lean.Matching.removeMatchingEdges st.extMatch (d₁.oldMs ++ d₂.oldMs)
  let eps := extMatch'.flatMap fun e => [e.1, e.2]
  let entries' := st.entries.map fun fe =>
    let lbl := if eps.contains (flatBase nodes' n fe.nodeId) then 2 else 0
    ⟨fe.nodeId, lbl, none⟩
  { nodes := nodes', vertexPot := st.vertexPot, entries := entries', extMatch := extMatch' }

private theorem flatNodesWeight_flatReroot (nodes : List FlatNode) (n rootId target : ℕ) :
    flatNodesWeight (flatReroot nodes n rootId target) = flatNodesWeight nodes := by
  unfold flatReroot
  dsimp only
  generalize 2 * n = m
  induction m with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', (flatRerootStep_weight_len n _).1, ih]

@[local fun_prop]
private theorem computableInPolyTime_flatRerootAll {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {entries : γ → List FlatEntry} {nodes : γ → List FlatNode}
    {reroots : γ → List (ℕ × ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hentries : ComputableInPolyTime entries encIn (encList encFlatEntry))
    (hnodes : ComputableInPolyTime nodes encIn (encList encFlatNode))
    (hreroots : ComputableInPolyTime reroots encIn (encList (encProd encUnary encUnary))) :
    ComputableInPolyTime (fun x => flatRerootAll (n x) (entries x) (nodes x) (reroots x))
      encIn (encList encFlatNode) := by
  refine foldlWith_inv (encA := encProd encUnary encUnary)
    (encP := encProd encUnary (encList encFlatEntry))
    (par := fun x => (n x, entries x))
    (list := reroots) (init := nodes)
    (step := fun par acc q =>
      par.2[q.1]?.elim acc fun fe => flatReroot acc par.1 fe.nodeId q.2)
    (by polytime) hreroots hnodes (by polytime)
    (fun x acc => flatNodesWeight acc = flatNodesWeight (nodes x))
    (fun _ => rfl)
    (fun x acc q _ hinv => by
      cases (entries x)[q.1]? with
      | none => exact hinv
      | some fe => simpa only [Option.elim_some, flatNodesWeight_flatReroot] using hinv)
    (size := fun x => 11 * (encList encFlatNode (nodes x)).length)
    (by growth_poly [hnodes])
    (fun x acc hinv => by
      have h1 := (flatNodesWeight_bounds acc).2
      have h2 := (flatNodesWeight_bounds (nodes x)).1
      omega)

@[local fun_prop]
private theorem computableInPolyTime_flatAugmentStep {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {st : γ → FlatPhaseState} {i₁ i₂ u v : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hst : ComputableInPolyTime st encIn encFlatPhaseState)
    (hi₁ : ComputableInPolyTime i₁ encIn encUnary)
    (hi₂ : ComputableInPolyTime i₂ encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime
      (fun x => flatAugmentStep (n x) (st x) (i₁ x) (i₂ x) (u x) (v x))
      encIn encFlatPhaseState := by
  polytime [flatAugmentStep]

/-- Flat tree-growth step. -/
@[expose] def flatGrowStep (n : ℕ) (st : FlatPhaseState) (u v : ℕ) (y z : FlatEntry) :
    FlatPhaseState :=
  let yb := flatBase st.nodes n y.nodeId
  let zb := flatBase st.nodes n z.nodeId
  { nodes := st.nodes
    vertexPot := st.vertexPot
    entries := (st.entries.filter fun fe =>
        let b := flatBase st.nodes n fe.nodeId
        b != yb && b != zb) ++
      [⟨y.nodeId, 1, some (u, v)⟩, ⟨z.nodeId, 0, some (yb, zb)⟩]
    extMatch := st.extMatch }

/-- Flat integer dual update step of size `Δ`. -/
@[expose] def flatDualStep (n : ℕ) (st : FlatPhaseState) (Δ : ℕ) : FlatPhaseState :=
  let vertexPot' := (List.range n).map fun v =>
    let y := st.vertexPot.getD v 0
    (st.entries.find? fun fe => (flatVerts st.nodes n fe.nodeId).contains v).elim y fun fe =>
      let nd := st.nodes.getD fe.nodeId defaultFlatNode
      if nd.isLeaf then
        if fe.label == 0 then y + (Δ : ℤ)
        else if fe.label == 1 then y - (Δ : ℤ)
        else y
      else y
  let nodes' := st.nodes.zipIdx.map fun p =>
    let nd := p.1
    if nd.isLeaf then nd
    else
      (st.entries.find? fun fe => fe.nodeId == p.2).elim nd fun fe =>
        if fe.label == 0 then ⟨false, nd.vert, nd.weight + Δ, nd.slots⟩
        else if fe.label == 1 then ⟨false, nd.vert, nd.weight - Δ, nd.slots⟩
        else nd
  { nodes := nodes', vertexPot := vertexPot', entries := st.entries, extMatch := st.extMatch }

/-- One elementary primal-dual step on `FlatPhaseState`; returns `(st', augmented)`. -/
@[expose] def flatPhaseStep (D : List (List ℕ)) (st : FlatPhaseState) :
    FlatPhaseState × Bool :=
  let n := D.length
  (flatFindExpandIdx st).elim
    ((flatFindTightOuterOuter D st).elim
      ((flatFindTightOuterFree D st).elim
        (flatDualStep n st (flatComputeDualDelta D st), false)
        fun c => (flatGrowStep n st c.u c.v c.y c.z, false))
      fun c =>
        let p₁ := flatRootPath st.nodes st.entries n c.i₁
        let p₂ := flatRootPath st.nodes st.entries n c.i₂
        if p₁.headD 0 == p₂.headD 0 then
          (flatContractStep n st c.i₁ c.i₂ c.u c.v, false)
        else
          (flatAugmentStep n st c.i₁ c.i₂ c.u c.v, true))
    fun idx => (flatExpandStep n st idx, false)

@[local fun_prop]
private theorem computableInPolyTime_flatExpandStep {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {st : γ → FlatPhaseState} {idx : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hst : ComputableInPolyTime st encIn encFlatPhaseState)
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => flatExpandStep (n x) (st x) (idx x))
      encIn encFlatPhaseState := by
  polytime [flatExpandStep, defaultFlatNode, defaultFlatSlot]

@[local fun_prop]
private theorem computableInPolyTime_flatContractStep {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {st : γ → FlatPhaseState} {i₁ i₂ u v : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hst : ComputableInPolyTime st encIn encFlatPhaseState)
    (hi₁ : ComputableInPolyTime i₁ encIn encUnary)
    (hi₂ : ComputableInPolyTime i₂ encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => flatContractStep (n x) (st x) (i₁ x) (i₂ x) (u x) (v x))
      encIn encFlatPhaseState := by
  polytime [flatContractStep]

@[local fun_prop]
private theorem computableInPolyTime_flatGrowStep {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {st : γ → FlatPhaseState} {u v : γ → ℕ} {y z : γ → FlatEntry}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hst : ComputableInPolyTime st encIn encFlatPhaseState)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary)
    (hy : ComputableInPolyTime y encIn encFlatEntry)
    (hz : ComputableInPolyTime z encIn encFlatEntry) :
    ComputableInPolyTime (fun x => flatGrowStep (n x) (st x) (u x) (v x) (y x) (z x))
      encIn encFlatPhaseState := by
  polytime [flatGrowStep]

@[local fun_prop]
private theorem computableInPolyTime_flatDualStep {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {st : γ → FlatPhaseState} {Δ : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hst : ComputableInPolyTime st encIn encFlatPhaseState)
    (hΔ : ComputableInPolyTime Δ encIn encNat) :
    ComputableInPolyTime (fun x => flatDualStep (n x) (st x) (Δ x))
      encIn encFlatPhaseState := by
  polytime [flatDualStep, defaultFlatNode]

@[fun_prop]
theorem computableInPolyTime_flatPhaseStep :
    ComputableInPolyTime (fun p : List (List ℕ) × FlatPhaseState => flatPhaseStep p.1 p.2)
      (encProd (encList (encList encNat)) encFlatPhaseState)
      (encProd encFlatPhaseState encBool) := by
  polytime [flatPhaseStep]

/-! ### Checked boundary witness -/

/-- Out-of-range totalization boundary: on an empty forest, `flatRootPath` begins with `[i]` and
terminates at `[i]` (unlike the inductive `PhaseState.rootPath`, which returns `[]` for a missing
entry); in-range transition callers always pass valid entry indices. -/
private example : flatRootPath [] [] 0 9 = [9] := by decide

end Cslib.Complexity.Matching
