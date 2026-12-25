/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CircleOneTwoDomination.Gadget
public import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Problems.CircleOneTwoDomination.Proofs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# `NP`-Completeness of `[1, 2]`-Domination on Circle Graphs

This module proves Theorem 2 of [Alambardar Meybodi and Poureidi][AlambardarMeybodiPoureidi2024]
(§3, pp. 18–22): the encoded decision problem `Cslib.Complexity.CircleOneTwoDomination`—given a
graph `G` (`Cslib.Complexity.Graph`) and a binary bound `k : ℕ`, decide whether `G.induced` is a
circle graph (`IsCircleChordGraph G.induced`) admitting a `[1, 2]`-dominating set `D`
(`IsOneTwoDominatingSet G D`) of size at most `k`—is `NP`-complete under
`Cslib.Complexity.encCircleOneTwoDomination`.

## Proof overview

1. **`NP` membership (`CircleOneTwoDomination.mem_NP`).** By
   `CircleOneTwoDomination.exists_canonical_circleChordPlacement`, any finite circle graph admits a
   discrete circle-chord placement into `[0, 2 * |V|)`. A witness pairs a list of `(left, right)`
   chord endpoints indexed by `G.distinctVertices` with a selection bitmask over `G.vertices`
   selecting the `[1, 2]`-dominating set via `selectDistinct`. Both placement validity and
   `[1, 2]`-domination (plus `|D| ≤ k` in binary) are checked in polynomial time with quadratic
   witness length, giving `CircleOneTwoDomination ∈ NP encCircleOneTwoDomination` via
   `mem_NP_of_check`.
2. **Polynomial-time reduction from `EUThreeSAT`.** `CircleOneTwoDomination.toInstance` checks
   exact-three distinct-variable syntax (`EUThreeSAT.syntaxCheck`) and maps valid formulas `φ` to
   `⟨reductionGraph φ, reductionBound φ⟩` (and malformed formulas to the fixed non-member
   `⟨⟨[0], []⟩, 0⟩`). All vertex IDs and chord endpoints of `reductionGraph φ` are bounded linearly
   in `φ.length`, so `redVertices`, `chordL`, `chordR`, `redEdges`, and `reductionBound` are
   certified in unary before re-encoding vertices, edges, and the target bound to binary (`encNat`).
3. **Correctness and `NP`-completeness.** Combining `reductionGraph_isCircleChordGraph`,
   `sat_imp_dom`, and `dom_imp_sat` yields `polyTimeReducible_EUThreeSAT_CircleOneTwoDomination`,
   `CircleOneTwoDomination_npHard`, and `CircleOneTwoDomination_npComplete`.

## Main definitions

* `Cslib.Complexity.CircleOneTwoDominationInstance`,
  `Cslib.Complexity.encCircleOneTwoDomination`: encoded instances `(graph, bound)`.
* `Cslib.Complexity.CircleOneTwoDomination`: the circle-graph `[1, 2]`-domination decision problem.
* `Cslib.Complexity.CircleOneTwoDomination.toInstance`: total reduction from `EUThreeSAT`.

## Main results

* `Cslib.Complexity.CircleOneTwoDomination.mem_NP`: `NP` membership under
  `encCircleOneTwoDomination`.
* `Cslib.Complexity.CircleOneTwoDomination.computableInPolyTime_reductionGraph`,
  `Cslib.Complexity.CircleOneTwoDomination.computableInPolyTime_reductionBound`,
  `Cslib.Complexity.CircleOneTwoDomination.computableInPolyTime_toInstance`: native polynomial-time
  certificates for the `EUThreeSAT` reduction.
* `Cslib.Complexity.polyTimeReducible_EUThreeSAT_CircleOneTwoDomination`,
  `Cslib.Complexity.CircleOneTwoDomination_npHard`,
  `Cslib.Complexity.CircleOneTwoDomination_npComplete`: Theorem 2 of
  [Alambardar Meybodi and Poureidi][AlambardarMeybodiPoureidi2024].

## References

* [M. Alambardar Meybodi and A. Poureidi, *On $[1, 2]$-Domination in Interval and Circle Graphs*,
  DMTCS 26:3 #6 (2024)][AlambardarMeybodiPoureidi2024], §3, Theorem 2 (pp. 18–22).
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime CircleOneTwoDomination

/-- An instance `(graph, bound)` of **Circle-Graph `[1, 2]`-Domination**. -/
@[ext]
structure CircleOneTwoDominationInstance where
  /-- The undirected graph, given by its declared vertex list and edge list. -/
  graph : Graph
  /-- The upper bound on the size of a `[1, 2]`-dominating set (in binary). -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `CircleOneTwoDominationInstance` as `(graph, bound)`. -/
enc_structure encCircleOneTwoDomination : CircleOneTwoDominationInstance where
  graph : encGraph,
  bound : encNat

attribute [fun_prop] encCircleOneTwoDomination_graph_polyTime
  encCircleOneTwoDomination_bound_polyTime encCircleOneTwoDomination_mk_polyTime

/-- **Circle-Graph `[1, 2]`-Domination** ([Alambardar Meybodi and Poureidi, §3,
Theorem 2][AlambardarMeybodiPoureidi2024]): pairs `(G, k)` where `G.induced` is a circle graph
(`IsCircleChordGraph G.induced`) and `G` admits a `[1, 2]`-dominating set `D`
(`IsOneTwoDominatingSet G D`) of size at most `k`. -/
@[expose]
def CircleOneTwoDomination : Set CircleOneTwoDominationInstance :=
  {x | IsCircleChordGraph x.graph.induced ∧
    ∃ D : Finset ℕ, IsOneTwoDominatingSet x.graph D ∧ D.card ≤ x.bound}

/-- Unfolding membership in `CircleOneTwoDomination`. -/
@[simp]
theorem mem_CircleOneTwoDomination_iff {G : Graph} {k : ℕ} :
    (⟨G, k⟩ : CircleOneTwoDominationInstance) ∈ CircleOneTwoDomination ↔
      IsCircleChordGraph G.induced ∧
        ∃ D : Finset ℕ, IsOneTwoDominatingSet G D ∧ D.card ≤ k :=
  Iff.rfl

namespace CircleOneTwoDomination

/-! ### 1. `NP` Membership via Canonical Circle-Chord Placements -/

private abbrev Witness : Type := List (ℕ × ℕ) × List Bool

private abbrev encWitness : Witness ↪ List Bool :=
  encProd (encList (encProd encNat encNat)) encBits

private def decoderWitness : Decoder encWitness :=
  (Decoder.list (Decoder.nat.pair Decoder.nat)).pair Decoder.bits

/-- Check that `chords` encodes a discrete circle-chord placement of `G.induced` in `[0, 2|V|)`,
indexed by `G.distinctVertices`. -/
private def isChordPlacementBool (G : Graph) (chords : List (ℕ × ℕ)) : Bool :=
  let V := G.distinctVertices
  let n := V.length
  decide (chords.length = n) &&
    (List.range n).all (fun i =>
      let p := chords.getD i (0, 0)
      decide (p.1 < p.2) && decide (p.2 < 2 * n)) &&
    (List.range n).all (fun i =>
      (List.range n).all fun j =>
        decide (i = j) ||
          (let p := chords.getD i (0, 0)
           let q := chords.getD j (0, 0)
           decide (p.1 ≠ q.1) && decide (p.1 ≠ q.2) &&
             decide (p.2 ≠ q.1) && decide (p.2 ≠ q.2) &&
             (G.adjBool (V.getD i 0) (V.getD j 0) == chordsAlternateBool p.1 p.2 q.1 q.2)))

/-- Check that a duplicate-free vertex list `D` is a `[1, 2]`-dominating set of `G`. -/
private def isOneTwoDomList (G : Graph) (D : List ℕ) : Bool :=
  G.vertices.all fun v =>
    decide (v ∈ D) ||
      (let c := D.countP fun u => G.adjBool v u
       decide (1 ≤ c) && decide (c ≤ 2))

/-- Polynomial-time witness check for `CircleOneTwoDomination`. -/
private def verifierCheck (p : CircleOneTwoDominationInstance × Witness) : Bool :=
  let D := selectDistinct p.1.graph.vertices p.2.2
  isChordPlacementBool p.1.graph p.2.1 &&
    decide (D.length ≤ p.1.bound) &&
    isOneTwoDomList p.1.graph D

private theorem isChordPlacementBool_sound {G : Graph} {chords : List (ℕ × ℕ)}
    (h : isChordPlacementBool G chords = true) : IsCircleChordGraph G.induced := by
  let V := G.distinctVertices
  let n := V.length
  let e := G.vertexEquiv
  simp only [isChordPlacementBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨_, hbounds⟩, hpairs⟩ := h
  refine ⟨2 * n, fun v => (chords.getD (e.symm v).val (0, 0)).1,
    fun v => (chords.getD (e.symm v).val (0, 0)).2,
    fun v => hbounds (e.symm v).val (e.symm v).isLt, fun u v huv => ?_, fun u v huv => ?_⟩
  · have hne : (e.symm u).val ≠ (e.symm v).val :=
      fun heq => huv (e.symm.injective (Fin.ext heq))
    have hp := (hpairs _ (e.symm u).isLt _ (e.symm v).isLt).resolve_left hne
    exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2⟩
  · have hne : (e.symm u).val ≠ (e.symm v).val :=
      fun heq => huv (e.symm.injective (Fin.ext heq))
    have hadj := (hpairs _ (e.symm u).isLt _ (e.symm v).isLt).resolve_left hne |>.2
    have hu : V.getD (e.symm u).val 0 = u.val := by
      simpa [V, e] using (G.vertexEquiv_apply (e.symm u)).symm
    have hv : V.getD (e.symm v).val 0 = v.val := by
      simpa [V, e] using (G.vertexEquiv_apply (e.symm v)).symm
    rw [hu, hv] at hadj
    rw [Graph.induced_adj, ← Graph.adjBool_eq_true_iff, hadj, chordsAlternateBool_eq_true_iff]

private theorem exists_chordPlacement_witness {G : Graph} (hG : IsCircleChordGraph G.induced) :
    ∃ chords : List (ℕ × ℕ), isChordPlacementBool G chords = true ∧
      chords.length = G.distinctVertices.length ∧
      ∀ p ∈ chords, p.1 < 2 * G.distinctVertices.length ∧ p.2 < 2 * G.distinctVertices.length := by
  obtain ⟨l, r, hlr, hdisj, hadj⟩ := exists_canonical_circleChordPlacement hG
  let V := G.distinctVertices
  let n := V.length
  let e := G.vertexEquiv
  have hcard : Fintype.card {v // v ∈ G.vertices} = n :=
    (Fintype.card_congr e.symm).trans (Fintype.card_fin n)
  rw [hcard] at hlr
  let chords : List (ℕ × ℕ) := List.ofFn fun i : Fin n => (l (e i), r (e i))
  have hget {i : ℕ} (hi : i < n) : chords.getD i (0, 0) = (l (e ⟨i, hi⟩), r (e ⟨i, hi⟩)) := by
    simp [chords, List.getD_eq_getElem?_getD, hi]
  refine ⟨chords, ?_, by simp [chords, n, V], fun p hp => ?_⟩
  · simp only [isChordPlacementBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range, beq_iff_eq]
    refine ⟨⟨by simp [chords, n, V], fun i hi => by rw [hget hi]; exact hlr (e ⟨i, hi⟩)⟩,
      fun i hi j hj => ?_⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · refine Or.inr ?_
      have hne : e ⟨i, hi⟩ ≠ e ⟨j, hj⟩ := fun heq => hij (congrArg Fin.val (e.injective heq))
      have hd := hdisj _ _ hne
      rw [hget hi, hget hj]
      refine ⟨⟨⟨⟨hd.1, hd.2.1⟩, hd.2.2.1⟩, hd.2.2.2⟩, Bool.eq_iff_iff.mpr ?_⟩
      have hui : V.getD i 0 = (e ⟨i, hi⟩).val := (G.vertexEquiv_apply ⟨i, hi⟩).symm
      have hvj : V.getD j 0 = (e ⟨j, hj⟩).val := (G.vertexEquiv_apply ⟨j, hj⟩).symm
      rw [hui, hvj, Graph.adjBool_eq_true_iff, chordsAlternateBool_eq_true_iff, ← Graph.induced_adj]
      exact hadj _ _ hne
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    have := hlr (e i)
    exact ⟨this.1.trans this.2, this.2⟩

private theorem isOneTwoDomList_iff {G : Graph} {D : List ℕ}
    (hnd : D.Nodup) (hsub : ∀ v ∈ D, v ∈ G.vertices) :
    isOneTwoDomList G D = true ↔ IsOneTwoDominatingSet G D.toFinset := by
  have hcount (v : ℕ) :
      D.countP (fun u => G.adjBool v u) =
        (D.toFinset.filter fun u => G.adjBool v u = true).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext u; simp
  simp only [isOneTwoDomList, IsOneTwoDominatingSet, List.all_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, List.mem_toFinset, hcount]
  exact ⟨fun h => ⟨hsub, fun v hv hvD => (h v hv).resolve_left hvD⟩,
    fun h v hv => (em (v ∈ D)).imp_right (h.2 v hv)⟩

private theorem verifierCheck_sound {x : CircleOneTwoDominationInstance} {w : Witness}
    (h : verifierCheck (x, w) = true) : x ∈ CircleOneTwoDomination := by
  simp only [verifierCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hchord, hlen⟩, hdom⟩ := h
  let D := selectDistinct x.graph.vertices w.2
  have hnd : D.Nodup := nodup_selectDistinct _ _
  have hsub : ∀ v ∈ D, v ∈ x.graph.vertices := fun _ hv => (mem_selectDistinct.mp hv).1
  refine ⟨isChordPlacementBool_sound hchord, D.toFinset,
    (isOneTwoDomList_iff hnd hsub).mp hdom, ?_⟩
  rwa [List.toFinset_card_of_nodup hnd]

private theorem length_encWitness_le {x : CircleOneTwoDominationInstance}
    {chords : List (ℕ × ℕ)} {mask : List Bool}
    (hlen : chords.length = x.graph.distinctVertices.length)
    (hch : ∀ p ∈ chords, p.1 < 2 * x.graph.distinctVertices.length ∧
      p.2 < 2 * x.graph.distinctVertices.length)
    (hmask : mask.length = x.graph.vertices.length) :
    (encWitness (chords, mask)).length ≤
      (24 * Polynomial.X ^ 2 + 7 * Polynomial.X + 1 : Polynomial ℕ).eval
        (encCircleOneTwoDomination x).length := by
  set L := (encCircleOneTwoDomination x).length
  have hGL : (encGraph x.graph).length ≤ L := by
    dsimp only [L]; rw [encCircleOneTwoDomination_apply, encCircleOneTwoDominationFields]; enc_len
  have hnL : x.graph.distinctVertices.length ≤ L := x.graph.length_distinctVertices_le.trans hGL
  have hvL : x.graph.vertices.length ≤ L := x.graph.length_vertices_le_encGraph.trans hGL
  have helem : ∀ p ∈ chords, (encProd encNat encNat p).length ≤ 6 * L + 1 := fun p hp => by
    have ⟨h1, h2⟩ := hch p hp
    have hl1 : (encNat p.1).length ≤ 2 * L := (length_encNat_le_self p.1).trans (by omega)
    have hl2 : (encNat p.2).length ≤ 2 * L := (length_encNat_le_self p.2).trans (by omega)
    rw [length_encProd]; omega
  have hcl : (encList (encProd encNat encNat) chords).length ≤ L * (12 * L + 3) :=
    (length_encList_le_mul (encProd encNat encNat) (hlen.le.trans hnL) helem).trans (by nlinarith)
  simp only [encWitness, length_encProd, encBits_apply, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

private theorem verifierCheck_complete {x : CircleOneTwoDominationInstance}
    (hx : x ∈ CircleOneTwoDomination) :
    ∃ w : Witness, verifierCheck (x, w) = true ∧
      (encWitness w).length ≤
        (24 * Polynomial.X ^ 2 + 7 * Polynomial.X + 1 : Polynomial ℕ).eval
          (encCircleOneTwoDomination x).length := by
  obtain ⟨hG, D, hD, hDcard⟩ := hx
  obtain ⟨chords, hchord, hclen, hch⟩ := exists_chordPlacement_witness hG
  let mask := x.graph.vertices.map fun v => decide (v ∈ D)
  have hsel : (selectDistinct x.graph.vertices mask).toFinset = D := by
    simpa [mask] using toFinset_selectDistinct_map_append hD.1 []
  have hnd : (selectDistinct x.graph.vertices mask).Nodup := nodup_selectDistinct _ _
  have hsub : ∀ v ∈ selectDistinct x.graph.vertices mask, v ∈ x.graph.vertices :=
    fun _ hv => (mem_selectDistinct.mp hv).1
  refine ⟨(chords, mask), ?_, length_encWitness_le hclen hch (by simp [mask])⟩
  simp only [verifierCheck, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hchord, ?_⟩, (isOneTwoDomList_iff hnd hsub).mpr (hsel.symm ▸ hD)⟩
  rwa [← List.toFinset_card_of_nodup hnd, hsel]

section

attribute [local fun_prop] binary_lt' binary_le'

private theorem cpt_chordsAlternateBool_binary {γ : Type} {enc : γ ↪ List Bool}
    {a b c d : γ → ℕ}
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hc : ComputableInPolyTime c enc encNat) (hd : ComputableInPolyTime d enc encNat) :
    ComputableInPolyTime (fun x => chordsAlternateBool (a x) (b x) (c x) (d x)) enc encBool := by
  polytime [chordsAlternateBool]

private theorem cpt_chordsAlternateBool_unary {γ : Type} {enc : γ ↪ List Bool}
    {a b c d : γ → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x => chordsAlternateBool (a x) (b x) (c x) (d x)) enc encBool := by
  polytime [chordsAlternateBool]

private theorem cpt_isChordPlacementBool :
    ComputableInPolyTime (fun p : Graph × List (ℕ × ℕ) => isChordPlacementBool p.1 p.2)
      (encProd encGraph (encList (encProd encNat encNat))) encBool := by
  let enc0 := encProd encGraph (encList (encProd encNat encNat))
  let enc1 := encProd enc0 encUnary
  let enc2 := encProd enc1 encUnary
  have hrange : ComputableInPolyTime
      (fun p : Graph × List (ℕ × ℕ) => List.range p.1.distinctVertices.length)
      enc0 (encList encUnary) := by polytime
  have hrange1 := hrange.comp (fst enc0 encUnary)
  have h2n : ComputableInPolyTime
      (fun q : (Graph × List (ℕ × ℕ)) × ℕ => 2 * q.1.1.distinctVertices.length) enc1 encNat :=
    unary_to_binary.comp (by polytime)
  have hp1 : ComputableInPolyTime (fun q : (Graph × List (ℕ × ℕ)) × ℕ => q.1.2.getD q.2 (0, 0))
      enc1 (encProd encNat encNat) := by polytime
  let bdPred (p : Graph × List (ℕ × ℕ)) (i : ℕ) : Bool :=
    let c := p.2.getD i (0, 0)
    decide (c.1 < c.2) && decide (c.2 < 2 * p.1.distinctVertices.length)
  have hbd : ComputableInPolyTime (fun q : (Graph × List (ℕ × ℕ)) × ℕ => bdPred q.1 q.2)
      enc1 encBool := by
    have _ := binary_lt' hp1.fst' hp1.snd'
    have _ := binary_lt' hp1.snd' h2n
    polytime [bdPred]
  have hpi : ComputableInPolyTime
      (fun r : ((Graph × List (ℕ × ℕ)) × ℕ) × ℕ => r.1.1.2.getD r.1.2 (0, 0))
      enc2 (encProd encNat encNat) := by polytime
  have hpj : ComputableInPolyTime
      (fun r : ((Graph × List (ℕ × ℕ)) × ℕ) × ℕ => r.1.1.2.getD r.2 (0, 0))
      enc2 (encProd encNat encNat) := by polytime
  have halt := cpt_chordsAlternateBool_binary hpi.fst' hpi.snd' hpj.fst' hpj.snd'
  have hpair : ComputableInPolyTime
      (fun r : ((Graph × List (ℕ × ℕ)) × ℕ) × ℕ =>
        decide (r.1.2 = r.2) ||
          (let p := r.1.1.2.getD r.1.2 (0, 0)
           let q := r.1.1.2.getD r.2 (0, 0)
           decide (p.1 ≠ q.1) && decide (p.1 ≠ q.2) && decide (p.2 ≠ q.1) && decide (p.2 ≠ q.2) &&
             (r.1.1.1.adjBool (r.1.1.1.distinctVertices.getD r.1.2 0)
               (r.1.1.1.distinctVertices.getD r.2 0) ==
               chordsAlternateBool p.1 p.2 q.1 q.2))) enc2 encBool := by polytime
  let innerPred (p : Graph × List (ℕ × ℕ)) (i : ℕ) : Bool :=
    (List.range p.1.distinctVertices.length).all fun j =>
      decide (i = j) ||
        (let a := p.2.getD i (0, 0)
         let b := p.2.getD j (0, 0)
         decide (a.1 ≠ b.1) && decide (a.1 ≠ b.2) && decide (a.2 ≠ b.1) && decide (a.2 ≠ b.2) &&
           (p.1.adjBool (p.1.distinctVertices.getD i 0) (p.1.distinctVertices.getD j 0) ==
             chordsAlternateBool a.1 a.2 b.1 b.2))
  have hinner : ComputableInPolyTime
      (fun q : (Graph × List (ℕ × ℕ)) × ℕ => innerPred q.1 q.2) enc1 encBool :=
    allWithInput hrange1 hpair
  have houter := allWithInput hrange hinner
  have hbdAll := allWithInput hrange hbd
  dsimp only [bdPred] at hbdAll
  dsimp only [innerPred] at houter
  polytime [isChordPlacementBool]

private theorem cpt_isOneTwoDomList :
    ComputableInPolyTime (fun p : Graph × List ℕ => isOneTwoDomList p.1 p.2)
      (encProd encGraph (encList encNat)) encBool := by
  let enc0 := encProd encGraph (encList encNat)
  let enc1 := encProd enc0 encNat
  have hcnt : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ => q.1.2.countP fun u => q.1.1.adjBool q.2 u)
      enc1 encUnary :=
    countPWithInput (by polytime) (by polytime)
  polytime [isOneTwoDomList]

private theorem cpt_verifierCheck :
    ComputableInPolyTime verifierCheck (encProd encCircleOneTwoDomination encWitness) encBool := by
  let encIn := encProd encCircleOneTwoDomination encWitness
  have hD : ComputableInPolyTime
      (fun p : CircleOneTwoDominationInstance × Witness => selectDistinct p.1.graph.vertices p.2.2)
      encIn (encList encNat) := by polytime
  have hDlen : ComputableInPolyTime
      (fun p : CircleOneTwoDominationInstance × Witness =>
        (selectDistinct p.1.graph.vertices p.2.2).length) encIn encNat :=
    unary_to_binary.comp (length_list' hD)
  have h1 := cpt_isChordPlacementBool.comp (by polytime : ComputableInPolyTime
    (fun p : CircleOneTwoDominationInstance × Witness => (p.1.graph, p.2.1)) encIn _)
  have h2 := binary_le' hDlen (by polytime)
  have h3 := cpt_isOneTwoDomList.comp (by polytime : ComputableInPolyTime
    (fun p : CircleOneTwoDominationInstance × Witness =>
      (p.1.graph, selectDistinct p.1.graph.vertices p.2.2)) encIn _)
  polytime [verifierCheck]

/-- `CircleOneTwoDomination` lies in `NP encCircleOneTwoDomination`, witnessed by a canonical
circle-chord placement in `[0, 2|V|)` and a vertex-selection mask. -/
theorem mem_NP : CircleOneTwoDomination ∈ NP encCircleOneTwoDomination :=
  mem_NP_of_check decoderWitness cpt_verifierCheck
    (fun _ _ h => verifierCheck_sound h)
    (fun _ hx => verifierCheck_complete hx)

end

/-! ### 2. Polynomial-Time Computability of the `EUThreeSAT` Reduction -/

private theorem cpt_literalAt :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => literalAt p.1 p.2)
      (encProd encCNF encUnary) (encProd encNat encBool) := by
  have hdiv : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2 / 3)
      (encProd encCNF encUnary) encUnary := unary_div' (snd encCNF encUnary) (const 3)
  have hmod : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2 % 3)
      (encProd encCNF encUnary) encUnary := unary_mod' (snd encCNF encUnary) (const 3)
  polytime [literalAt]

private theorem cpt_nextOcc :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => nextOcc p.1 p.2)
      (encProd encCNF encUnary) (encSilentOption encUnary) := by
  let enc0 := encProd encCNF encUnary
  let enc1 := encProd enc0 encUnary
  have hlit1 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => literalAt q.1.1 q.2)
      enc1 (encProd encNat encBool) :=
    cpt_literalAt.comp (((fst encCNF encUnary).comp (fst enc0 encUnary)).prod (snd enc0 encUnary))
  have hlit2 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => literalAt q.1.1 q.1.2)
      enc1 (encProd encNat encBool) := cpt_literalAt.comp (fst enc0 encUnary)
  have hpred : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ℕ =>
        decide (q.1.2 < q.2) && decide ((literalAt q.1.1 q.2).1 = (literalAt q.1.1 q.1.2).1))
      enc1 encBool := by polytime
  exact findWithInput (by polytime) hpred

private theorem cpt_repetitionCount :
    ComputableInPolyTime repetitionCount encCNF encUnary := by
  have htest : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (nextOcc p.1 p.2).isSome)
      (encProd encCNF encUnary) encBool := optionIsSome cpt_nextOcc
  exact countPWithInput (by polytime) htest

/-- The reduction target bound `reductionBound φ = 7m + 2t` is computable in polynomial time
(binary output `encNat`). -/
@[fun_prop]
theorem computableInPolyTime_reductionBound :
    ComputableInPolyTime reductionBound encCNF encNat := by
  have hrep := cpt_repetitionCount
  exact unary_to_binary.comp (by polytime [reductionBound] :
    ComputableInPolyTime reductionBound encCNF encUnary)

private theorem cpt_redVertices_unary :
    ComputableInPolyTime redVertices encCNF (encList encUnary) := by
  have htest : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (nextOcc p.1 p.2).isSome)
      (encProd encCNF encUnary) encBool := optionIsSome cpt_nextOcc
  have hfilt : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range (3 * φ.length)).filter fun idx => (nextOcc φ idx).isSome)
      encCNF (encList encUnary) := filterWithInput (by polytime) htest
  have hblock : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        [0, 1].flatMap fun b =>
          (List.range 5).map fun q => 34 * p.1.length + 5 * (2 * p.2 + b) + q)
      (encProd encCNF encUnary) (encList encUnary) := by
    refine flatMapConst [0, 1] fun b _ => ?_
    exact mapConst (List.range 5) fun q _ => by polytime
  have htail := flatMapWithInput
    (f := fun (φ : CNF ℕ) (idx : ℕ) =>
      [0, 1].flatMap fun b =>
        (List.range 5).map fun q => 34 * φ.length + 5 * (2 * idx + b) + q) hfilt hblock
  exact (listAppend encUnary).comp ((by polytime :
    ComputableInPolyTime (fun φ : CNF ℕ => List.range (34 * φ.length)) encCNF _).prod htail)

private def baseLTable : List ℕ := (List.finRange 34).map baseL
private def baseRTable : List ℕ := (List.finRange 34).map baseR

private theorem baseL_mod_eq (v : ℕ) :
    baseL ⟨v % 34, Nat.mod_lt _ (by decide)⟩ = baseLTable.getD (v % 34) 0 := by
  have h : ∀ g : Fin 34, baseL g = baseLTable.getD g.val 0 := by decide
  exact h ⟨v % 34, Nat.mod_lt _ (by decide)⟩

private theorem baseR_mod_eq (v : ℕ) :
    baseR ⟨v % 34, Nat.mod_lt _ (by decide)⟩ = baseRTable.getD (v % 34) 0 := by
  have h : ∀ g : Fin 34, baseR g = baseRTable.getD g.val 0 := by decide
  exact h ⟨v % 34, Nat.mod_lt _ (by decide)⟩

private theorem cpt_slotBase {γ : Type} {enc : γ ↪ List Bool} {r : γ → ℕ} {b : γ → Bool}
    (hr : ComputableInPolyTime r enc encUnary) (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => slotBase (r x) (b x)) enc encUnary := by
  polytime [slotBase]

private def gadgetSlotBase (φ : CNF ℕ) (v : ℕ) : ℕ :=
  let off := v - 34 * φ.length
  let s := off / 5
  let idx := s / 2
  128 * (idx / 3) + slotBase (idx % 3) (decide (s % 2 = 0))

private theorem cpt_gadgetSlotBase :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => gadgetSlotBase p.1 p.2)
      (encProd encCNF encUnary) encUnary := by
  let enc0 := encProd encCNF encUnary
  have hoff : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2 - 34 * p.1.length) enc0 encUnary := by
    polytime
  have hs := unary_div' hoff (const 5)
  have hidx := unary_div' hs (const 2)
  have hmod2 := unary_mod' hs (const 2)
  have hisT : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => decide ((p.2 - 34 * p.1.length) / 5 % 2 = 0)) enc0 encBool := by
    polytime
  have _ := unary_div' hidx (const 3)
  have _ := cpt_slotBase (unary_mod' hidx (const 3)) hisT
  polytime [gadgetSlotBase]

private theorem chordL_eq_table (φ : CNF ℕ) (v : ℕ) :
    chordL φ v =
      if v < 34 * φ.length then
        128 * (v / 34) + baseLTable.getD (v % 34) 0
      else
        gadgetSlotBase φ v + [8, 4, 1, 2, 3].getD ((v - 34 * φ.length) % 5) 3 := by
  dsimp only [chordL, gadgetSlotBase]
  split_ifs
  · rw [baseL_mod_eq]
  · rcases (v - 34 * φ.length) % 5 with _ | _ | _ | _ | _ | _ <;> rfl

private theorem chordR_eq_table (φ : CNF ℕ) (v : ℕ) :
    chordR φ v =
      if v < 34 * φ.length then
        128 * (v / 34) + baseRTable.getD (v % 34) 0
      else
        let off := v - 34 * φ.length
        let s := off / 5
        let q := off % 5
        let idx := s / 2
        let isTrue := decide (s % 2 = 0)
        if q = 0 then
          (nextOcc φ idx).elim (gadgetSlotBase φ v + 9) fun idx' =>
            let isTrue' := if (literalAt φ idx).2 = (literalAt φ idx').2 then !isTrue else isTrue
            128 * (idx' / 3) + slotBase (idx' % 3) isTrue'
        else gadgetSlotBase φ v + [9, 9, 7, 6, 5].getD q 5 := by
  dsimp only [chordR, gadgetSlotBase]
  split_ifs with hlt hq
  · rw [baseR_mod_eq]
  · rw [hq]
    cases nextOcc φ ((v - 34 * φ.length) / 5 / 2) <;> simp
  · rcases hq' : (v - 34 * φ.length) % 5 with _ | _ | _ | _ | _ | _
    · exact absurd hq' hq
    all_goals rfl

private theorem cpt_clauseBaseTable (t : List ℕ) :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => 128 * (p.2 / 34) + t.getD (p.2 % 34) 0)
      (encProd encCNF encUnary) encUnary := by
  have _ := unary_div' (snd encCNF encUnary) (const 34)
  have _ := listGetDWithInput (encA := encUnary)
    (const t) (unary_mod' (snd encCNF encUnary) (const 34)) 0
  polytime

private theorem cpt_chordL :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => chordL p.1 p.2)
      (encProd encCNF encUnary) encUnary := by
  have heq : (fun p : CNF ℕ × ℕ => chordL p.1 p.2) = fun p =>
      if p.2 < 34 * p.1.length then 128 * (p.2 / 34) + baseLTable.getD (p.2 % 34) 0
      else gadgetSlotBase p.1 p.2 + [8, 4, 1, 2, 3].getD ((p.2 - 34 * p.1.length) % 5) 3 :=
    funext fun p => chordL_eq_table p.1 p.2
  rw [heq]; clear heq
  have _ := cpt_clauseBaseTable baseLTable
  have hoff : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2 - 34 * p.1.length)
      (encProd encCNF encUnary) encUnary := by polytime
  have _ := listGetDWithInput (encA := encUnary)
    (const [8, 4, 1, 2, 3]) (unary_mod' hoff (const 5)) 3
  have _ := cpt_gadgetSlotBase
  polytime

private theorem cpt_chordR_nextBody :
    ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ℕ =>
        let idx := (q.1.2 - 34 * q.1.1.length) / 5 / 2
        let isTrue := decide ((q.1.2 - 34 * q.1.1.length) / 5 % 2 = 0)
        let isTrue' :=
          if (literalAt q.1.1 idx).2 = (literalAt q.1.1 q.2).2 then !isTrue else isTrue
        128 * (q.2 / 3) + slotBase (q.2 % 3) isTrue')
      (encProd (encProd encCNF encUnary) encUnary) encUnary := by
  let enc0 := encProd encCNF encUnary
  let enc1 := encProd enc0 encUnary
  have hoff : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2 - 34 * p.1.length) enc0 encUnary := by
    polytime
  have hs := unary_div' hoff (const 5)
  have hidx1 := (unary_div' hs (const 2)).comp (fst enc0 encUnary)
  have hmod2 := (unary_mod' hs (const 2)).comp (fst enc0 encUnary)
  have hisT1 : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ℕ => decide ((q.1.2 - 34 * q.1.1.length) / 5 % 2 = 0))
      enc1 encBool := by polytime
  have hlit1 := cpt_literalAt.comp (((fst encCNF encUnary).comp (fst enc0 encUnary)).prod hidx1)
  have hlit2 := cpt_literalAt.comp (((fst encCNF encUnary).comp (fst enc0 encUnary)).prod
    (snd enc0 encUnary))
  have hisT' : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ℕ =>
        if (literalAt q.1.1 ((q.1.2 - 34 * q.1.1.length) / 5 / 2)).2 = (literalAt q.1.1 q.2).2
        then !decide ((q.1.2 - 34 * q.1.1.length) / 5 % 2 = 0)
        else decide ((q.1.2 - 34 * q.1.1.length) / 5 % 2 = 0)) enc1 encBool := by polytime
  have _ := unary_div' (snd enc0 encUnary) (const 3)
  have _ := cpt_slotBase (unary_mod' (snd enc0 encUnary) (const 3)) hisT'
  polytime

private theorem cpt_chordR :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => chordR p.1 p.2)
      (encProd encCNF encUnary) encUnary := by
  have heq : (fun p : CNF ℕ × ℕ => chordR p.1 p.2) = fun p =>
      if p.2 < 34 * p.1.length then 128 * (p.2 / 34) + baseRTable.getD (p.2 % 34) 0
      else
        let off := p.2 - 34 * p.1.length
        let s := off / 5
        let q := off % 5
        let idx := s / 2
        let isTrue := decide (s % 2 = 0)
        if q = 0 then
          (nextOcc p.1 idx).elim (gadgetSlotBase p.1 p.2 + 9) fun idx' =>
            let isTrue' :=
              if (literalAt p.1 idx).2 = (literalAt p.1 idx').2 then !isTrue else isTrue
            128 * (idx' / 3) + slotBase (idx' % 3) isTrue'
        else gadgetSlotBase p.1 p.2 + [9, 9, 7, 6, 5].getD q 5 :=
    funext fun p => chordR_eq_table p.1 p.2
  rw [heq]; clear heq
  let enc0 := encProd encCNF encUnary
  have _ := cpt_clauseBaseTable baseRTable
  have hoff : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2 - 34 * p.1.length) enc0 encUnary := by
    polytime
  have hs := unary_div' hoff (const 5)
  have hq := unary_mod' hoff (const 5)
  have htab := listGetDWithInput (encA := encUnary) (const [9, 9, 7, 6, 5]) hq 5
  have hidx := unary_div' hs (const 2)
  have hsb := cpt_gadgetSlotBase
  have hnext : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => nextOcc p.1 ((p.2 - 34 * p.1.length) / 5 / 2))
      enc0 (encSilentOption encUnary) :=
    cpt_nextOcc.comp ((fst encCNF encUnary).prod hidx)
  have hfb : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => gadgetSlotBase p.1 p.2 + 9) enc0 encUnary := by polytime
  have _ := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (idx' : ℕ) =>
      let idx := (p.2 - 34 * p.1.length) / 5 / 2
      let isTrue := decide ((p.2 - 34 * p.1.length) / 5 % 2 = 0)
      let isTrue' := if (literalAt p.1 idx).2 = (literalAt p.1 idx').2 then !isTrue else isTrue
      128 * (idx' / 3) + slotBase (idx' % 3) isTrue')
    hnext hfb cpt_chordR_nextBody
  polytime

private theorem cpt_redEdges_unary :
    ComputableInPolyTime redEdges encCNF (encList (encProd encUnary encUnary)) := by
  let enc1 := encProd encCNF encUnary
  let enc2 := encProd enc1 encUnary
  have hV := cpt_redVertices_unary
  have hV1 := hV.comp (fst encCNF encUnary)
  have hLu := cpt_chordL.comp (fst enc1 encUnary)
  have hRu := cpt_chordR.comp (fst enc1 encUnary)
  have hLv := cpt_chordL.comp
    (((fst encCNF encUnary).comp (fst enc1 encUnary)).prod (snd enc1 encUnary))
  have hRv := cpt_chordR.comp
    (((fst encCNF encUnary).comp (fst enc1 encUnary)).prod (snd enc1 encUnary))
  have halt := cpt_chordsAlternateBool_unary hLu hRu hLv hRv
  have htest : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ℕ =>
        decide (q.1.2 < q.2) &&
          chordsAlternateBool (chordL q.1.1 q.1.2) (chordR q.1.1 q.1.2)
            (chordL q.1.1 q.2) (chordR q.1.1 q.2)) enc2 encBool := by polytime
  have hfilt := filterWithInput
    (test := fun (p : CNF ℕ × ℕ) (v : ℕ) =>
      decide (p.2 < v) &&
        chordsAlternateBool (chordL p.1 p.2) (chordR p.1 p.2)
          (chordL p.1 v) (chordR p.1 v)) hV1 htest
  have hmap := mapWithInput (f := fun (p : CNF ℕ × ℕ) (v : ℕ) => (p.2, v)) hfilt (by polytime)
  exact flatMapWithInput hV hmap

/-- The reduction circle graph `reductionGraph φ` is computable in polynomial time under
`encCNF` and `encGraph`. -/
@[fun_prop]
theorem computableInPolyTime_reductionGraph :
    ComputableInPolyTime reductionGraph encCNF encGraph := by
  have _ : ComputableInPolyTime redVertices encCNF (encList encNat) :=
    reencodeList cpt_redVertices_unary unary_to_binary
  have hpair : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1, p.2))
      (encProd encUnary encUnary) (encProd encNat encNat) := by
    have _ := unary_to_binary.comp (fst encUnary encUnary)
    have _ := unary_to_binary.comp (snd encUnary encUnary)
    polytime
  have _ : ComputableInPolyTime redEdges encCNF encEdgeList :=
    reencodeList cpt_redEdges_unary hpair
  polytime [reductionGraph]

/-! ### 3. Total Reduction and Theorem 2 (`NP`-Completeness) -/

private theorem rejectionInstance_notMem :
    (⟨⟨[0], []⟩, 0⟩ : CircleOneTwoDominationInstance) ∉ CircleOneTwoDomination := by
  rintro ⟨-, D, hD, hcard⟩
  have hD0 : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
  subst hD0
  have h1 := (hD.2 0 (by simp) (by simp)).1
  simp at h1

/-- Total reduction from `EUThreeSAT` to `CircleOneTwoDomination`: valid exact-three
distinct-variable formulas map to `⟨reductionGraph φ, reductionBound φ⟩`, and malformed formulas
map to the fixed non-member `⟨⟨[0], []⟩, 0⟩`. -/
@[expose]
def toInstance (φ : CNF ℕ) : CircleOneTwoDominationInstance :=
  if EUThreeSAT.syntaxCheck φ then ⟨reductionGraph φ, reductionBound φ⟩ else ⟨⟨[0], []⟩, 0⟩

/-- The total reduction `toInstance` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toInstance :
    ComputableInPolyTime toInstance encCNF encCircleOneTwoDomination := by
  polytime [toInstance]

/-- Correctness of the total reduction `toInstance` across both valid and malformed CNF inputs. -/
theorem toInstance_mem_iff (φ : CNF ℕ) :
    toInstance φ ∈ CircleOneTwoDomination ↔ φ ∈ EUThreeSAT := by
  unfold toInstance
  split_ifs with hsyn
  · have hφ : φ.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff φ).mp hsyn
    rw [mem_CircleOneTwoDomination_iff, and_iff_right (reductionGraph_isCircleChordGraph hφ)]
    refine ⟨fun ⟨D, hD, hcard⟩ => ⟨hφ, dom_imp_sat hφ hD hcard⟩, fun ⟨_, hsat⟩ => ?_⟩
    obtain ⟨D, hD, hcard⟩ := sat_imp_dom hφ hsat
    exact ⟨D, hD, hcard.le⟩
  · exact iff_of_false rejectionInstance_notMem fun h =>
      hsyn ((EUThreeSAT.syntaxCheck_iff φ).mpr h.1)

end CircleOneTwoDomination

/-- `EUThreeSAT` reduces in polynomial time to `CircleOneTwoDomination`. -/
theorem polyTimeReducible_EUThreeSAT_CircleOneTwoDomination :
    PolyTimeReducible encCNF encCircleOneTwoDomination EUThreeSAT CircleOneTwoDomination :=
  ⟨CircleOneTwoDomination.toInstance, CircleOneTwoDomination.computableInPolyTime_toInstance,
    fun φ => (CircleOneTwoDomination.toInstance_mem_iff φ).symm⟩

/-- `CircleOneTwoDomination` is `NP`-hard under `encCircleOneTwoDomination`. -/
theorem CircleOneTwoDomination_npHard :
    NPHard encCircleOneTwoDomination CircleOneTwoDomination :=
  EUThreeSAT_npHard.trans polyTimeReducible_EUThreeSAT_CircleOneTwoDomination

/-- **Theorem 2 of [Alambardar Meybodi and Poureidi][AlambardarMeybodiPoureidi2024] (§3,
pp. 18–22):** `[1, 2]`-domination on circle graphs is `NP`-complete under
`encCircleOneTwoDomination`. -/
theorem CircleOneTwoDomination_npComplete :
    NPComplete encCircleOneTwoDomination CircleOneTwoDomination :=
  ⟨CircleOneTwoDomination.mem_NP, CircleOneTwoDomination_npHard⟩

end Cslib.Complexity
