/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.GraphIsomorphism
public import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense

/-!
# Twin-affine coset Graph Isomorphism solver and soundness

Defines the self-reducible dense `𝔽₂` witness extractor (`prefixUnitRow`, `withPrefix`,
`solveBitsStep`, `solveBits`), joint `1`-WL color refinement on `GraphIsomorphismInstance`
(`WL1PairState`, `wl1Sig`, `jointWL1Step`, `jointWL1Init`, `jointWL1Final`), twin/gadget class
extractors (`classVerts`, `isTwinColor`, `isGadgetColor`, `twinColors`, `gadgetColors`), the
primal `𝔽₂` coset system (`twinAffineEqRow`, `twinAffineSystem`, `width_twinAffineSystem`),
candidate bijection reconstruction (`twinAffineCandidatePerm`), and the unconditionally sound
verifier and decider (`verifyPermIdx`, `twinAffineGIDecide`, `verifyPermIdx_sound`,
`twinAffineGIDecide_sound`).

## Main definitions

* `solveBits`: lexicographically first satisfying assignment extracted via self-reducibility.
* `WL1PairState`, `jointWL1Final`: `2 * n`-round joint `1`-WL color refinement on graph pairs.
* `twinAffineSystem`, `twinAffineCandidatePerm`, `verifyPermIdx`, `twinAffineGIDecide`: dense `𝔽₂`
  twin-flip coset extractor, candidate permutation decoder, adjacency verifier, and GI decider.

## Main results

* `width_twinAffineSystem`: every extracted equation row has width `2 * n`.
* `verifyPermIdx_sound`, `twinAffineGIDecide_sound`: unconditional soundness on all graph pairs.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset

open Cslib.Complexity
open Cslib.Complexity.XORSAT.Dense

/-! ### Self-reducible witness extraction for dense `𝔽₂` systems -/

/-- Single-variable parity equation row `x_{idx} = val` of width `w`. -/
@[expose] def prefixUnitRow (w idx : ℕ) (val : Bool) : Row :=
  ⟨(List.range w).map (fun j => decide (j = idx)), val⟩

/-- Dense `𝔽₂` system `q` augmented with unit equations fixing a prefix `acc` of variables. -/
@[expose] def withPrefix (q : Input) (acc : List Bool) : Input :=
  ⟨q.width, q.rows ++ (List.range acc.length).map (fun idx =>
    prefixUnitRow q.width idx (acc.getD idx false))⟩

/-- One self-reducible bit-extension step for `XORSAT.Dense.decide`. -/
@[expose] def solveBitsStep (q : Input) (acc : List Bool) (_ : ℕ) : List Bool :=
  if XORSAT.Dense.decide (withPrefix q (acc ++ [false])) then acc ++ [false] else acc ++ [true]

/-- Lexicographically first satisfying assignment of `q` extracted by self-reducibility. -/
@[expose] def solveBits (q : Input) : List Bool :=
  (List.range q.width).foldl (solveBitsStep q) []

/-! ### Joint `1`-WL color refinement and Twin-Affine GI solver -/

/-- Joint 1-WL color arrays `(colorsG, colorsH)` on an `n`-vertex graph pair. -/
@[ext] structure WL1PairState where
  /-- Color IDs `< 2 * n` of positions `0, …, n - 1` of `first`. -/
  colorsG : List ℕ
  /-- Color IDs `< 2 * n` of positions `0, …, n - 1` of `second`. -/
  colorsH : List ℕ
  deriving DecidableEq

/-- 1-WL neighbor-color histogram signature of position `u` in `G`. -/
@[expose] def wl1Sig (G : Graph) (n : ℕ) (c : List ℕ) (u : ℕ) : List ℕ :=
  c.getD u 0 :: (List.range (n + n)).map fun k =>
    (List.range n).countP fun v => G.adjIndex u v && decide (c.getD v 0 = k)

/-- One round of joint 1-WL color refinement on `(x.first, x.second)`. -/
@[expose] def jointWL1Step (x : GraphIsomorphismInstance) (st : WL1PairState) : WL1PairState :=
  let n := x.first.distinctVertices.length
  let sigsG := (List.range n).map (wl1Sig x.first n st.colorsG)
  let sigsH := (List.range n).map (wl1Sig x.second n st.colorsH)
  let palette := sigsG ++ sigsH
  ⟨sigsG.map palette.idxOf, sigsH.map palette.idxOf⟩

/-- Initial uniform `0`-coloring of `(x.first, x.second)`. -/
@[expose] def jointWL1Init (x : GraphIsomorphismInstance) : WL1PairState :=
  let n := x.first.distinctVertices.length
  ⟨List.replicate n 0, List.replicate n 0⟩

/-- Joint 1-WL coloring after `2 * n` stabilization rounds. -/
@[expose] def jointWL1Final (x : GraphIsomorphismInstance) : WL1PairState :=
  (jointWL1Step x)^[x.first.distinctVertices.length + x.first.distinctVertices.length]
    (jointWL1Init x)

/-- Sorted list of vertex positions `< n` having color `k` in `c`. -/
@[expose] def classVerts (n : ℕ) (c : List ℕ) (k : ℕ) : List ℕ :=
  (List.range n).filter fun u => decide (c.getD u 0 = k)

/-- Whether color `k` forms a 2-vertex `K₂` twin clique in `G`. -/
@[expose] def isTwinColor (G : Graph) (n : ℕ) (c : List ℕ) (k : ℕ) : Bool :=
  let vs := classVerts n c k
  decide (vs.length = 2) && G.adjIndex (vs.getD 0 0) (vs.getD 1 0)

/-- Whether color `k` forms a multi-vertex non-twin gadget class in `G`. -/
@[expose] def isGadgetColor (G : Graph) (n : ℕ) (c : List ℕ) (k : ℕ) : Bool :=
  let vs := classVerts n c k
  decide (2 ≤ vs.length) && !isTwinColor G n c k

/-- Color IDs `< 2 * n` of `K₂` twin pairs in `G`. -/
@[expose] def twinColors (G : Graph) (n : ℕ) (c : List ℕ) : List ℕ :=
  (List.range (n + n)).filter (isTwinColor G n c)

/-- Color IDs `< 2 * n` of multi-vertex non-twin gadget classes in `G`. -/
@[expose] def gadgetColors (G : Graph) (n : ℕ) (c : List ℕ) : List ℕ :=
  (List.range (n + n)).filter (isGadgetColor G n c)

/-- Primal `𝔽₂` affine-shift equation row for gadget class `gk` and active twin pair `tk`. -/
@[expose] def twinAffineEqRow (G H : Graph) (n : ℕ) (cG cH : List ℕ) (gk tk : ℕ) : Row :=
  let CG := classVerts n cG gk
  let CH := classVerts n cH gk
  let TG := classVerts n cG tk
  let TH := classVerts n cH tk
  let v₀ := CG.headD 0
  let z₀ := CH.headD 0
  let u₀ := TG.getD 0 0
  let u₁ := TG.getD 1 0
  let w₁ := TH.getD 1 0
  ⟨(List.range n).map (fun i => decide (i = u₀)) ++
     (List.range n).map (fun v =>
       CG.any (fun w => decide (v = w)) && (G.adjIndex v u₁ != G.adjIndex v₀ u₁)),
   G.adjIndex v₀ u₁ != H.adjIndex z₀ w₁⟩

/-- Dense `𝔽₂` linear system of width `2 * n` encoding twin-flip compatibility across all
non-twin multi-vertex 1-WL color classes of `x`. -/
@[expose] def twinAffineSystem (x : GraphIsomorphismInstance) : Input :=
  let G := x.first
  let H := x.second
  let n := G.distinctVertices.length
  let st := jointWL1Final x
  ⟨n + n,
   (gadgetColors G n st.colorsG).flatMap fun gk =>
     let v₀ := (classVerts n st.colorsG gk).headD 0
     ((twinColors G n st.colorsG).filter fun tk =>
       let TG := classVerts n st.colorsG tk
       G.adjIndex v₀ (TG.getD 0 0) != G.adjIndex v₀ (TG.getD 1 0)).map
         (twinAffineEqRow G H n st.colorsG st.colorsH gk)⟩

/-- Every row of `twinAffineSystem x` has exact width `2 * n`. -/
theorem width_twinAffineSystem (x : GraphIsomorphismInstance) :
    Width (twinAffineSystem x).width (twinAffineSystem x).rows := by
  intro e he
  dsimp only [twinAffineSystem] at he ⊢
  obtain ⟨gk, _, he'⟩ := List.mem_flatMap.1 he
  obtain ⟨tk, _, rfl⟩ := List.mem_map.1 he'
  simp [twinAffineEqRow]

/-- Candidate vertex-position bijection reconstructed from a solution `a` of `twinAffineSystem`. -/
@[expose] def twinAffineCandidatePerm (x : GraphIsomorphismInstance) (a : List Bool) : List ℕ :=
  let G := x.first
  let H := x.second
  let n := G.distinctVertices.length
  let st := jointWL1Final x
  let tCols := twinColors G n st.colorsG
  (List.range n).map fun u =>
    let k := st.colorsG.getD u 0
    let CG := classVerts n st.colorsG k
    let CH := classVerts n st.colorsH k
    if decide (CG.length = 1) then CH.headD 0
    else if isTwinColor G n st.colorsG k then
      let u₀ := CG.getD 0 0
      if ((!decide (u = u₀)) ^^ a.getD u₀ false) then CH.getD 1 0 else CH.getD 0 0
    else
      (CH.find? fun z => tCols.all fun tk =>
        let TG := classVerts n st.colorsG tk
        let TH := classVerts n st.colorsH tk
        let u₀ := TG.getD 0 0
        let u₁ := TG.getD 1 0
        let w₁ := TH.getD 1 0
        if G.adjIndex (CG.headD 0) u₀ != G.adjIndex (CG.headD 0) u₁ then
          H.adjIndex z w₁ == (G.adjIndex u u₁ ^^ a.getD u₀ false)
        else true).getD 0

/-- Exact `O(n²)` bijection and adjacency check on vertex-position map `perm`. -/
@[expose] def verifyPermIdx (G H : Graph) (perm : List ℕ) : Bool :=
  let n := G.distinctVertices.length
  decide (H.distinctVertices.length = n) &&
    decide (perm.length = n) &&
    (List.range n).all (fun i =>
      decide (perm.getD i 0 < n) &&
        (List.range n).all (fun j => decide (i = j) || decide (perm.getD i 0 ≠ perm.getD j 0))) &&
    (List.range n).all (fun i =>
      (List.range n).all (fun j =>
        H.adjIndex (perm.getD i 0) (perm.getD j 0) == G.adjIndex i j))

/-- Deterministic polynomial-time twin-affine coset test for Graph Isomorphism: acceptance is sound
on all graph pairs, and rejection is conclusive only on `TwinAffineResolvedGI`. Runs joint 1-WL,
solves the `𝔽₂` twin-flip affine coset system via `XORSAT.Dense.decide`, reconstructs a
candidate bijection across singletons, flipped twins, and affine gadgets, and verifies exact
`n × n` adjacency preservation. -/
@[expose] def twinAffineGIDecide (x : GraphIsomorphismInstance) : Bool :=
  XORSAT.Dense.decide (twinAffineSystem x) &&
    verifyPermIdx x.first x.second (twinAffineCandidatePerm x (solveBits (twinAffineSystem x)))

/-- **Unconditional soundness of `verifyPermIdx` on all graph pairs:** acceptance certifies
an explicit adjacency-preserving bijection, hence `⟨G, H⟩ ∈ GraphIsomorphism`. -/
theorem verifyPermIdx_sound {G H : Graph} {perm : List ℕ}
    (h : verifyPermIdx G H perm = true) :
    (⟨G, H⟩ : GraphIsomorphismInstance) ∈ GraphIsomorphism := by
  simp only [verifyPermIdx, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hnH, _⟩, hbij⟩, hadj⟩ := h
  set n := G.distinctVertices.length
  let f : Fin n → Fin H.distinctVertices.length :=
    fun i => ⟨perm.getD i.val 0, (hbij i.val i.isLt).1.trans_eq hnH.symm⟩
  have hinj : Function.Injective f := by
    intro i₁ i₂ heq
    have hval : perm.getD i₁.val 0 = perm.getD i₂.val 0 := congrArg Fin.val heq
    rcases (hbij i₁.val i₁.isLt).2 i₂.val i₂.isLt with hij | hne
    · exact Fin.ext hij
    · exact absurd hval hne
  let σ : Fin n ≃ Fin H.distinctVertices.length :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp [hnH]⟩)
  exact mem_GraphIsomorphism_iff.2 ⟨σ, fun i j => hadj i.val i.isLt j.val j.isLt⟩

/-- **Unconditional soundness of `twinAffineGIDecide` on ALL graph pairs:** acceptance certifies
an explicit adjacency-preserving bijection, hence `x ∈ GraphIsomorphism`. -/
theorem twinAffineGIDecide_sound {x : GraphIsomorphismInstance}
    (h : twinAffineGIDecide x = true) : x ∈ GraphIsomorphism :=
  verifyPermIdx_sound (Bool.and_eq_true_iff.mp h).2

end Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset
