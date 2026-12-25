/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matching.Blossom.Algorithm
public import CslibFrontier.Computability.Complexity.Problems.TSP.Approximation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Problems.Matching.BlossomSimReroot
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Computability of Edmonds' Weighted Blossom Matching Algorithm

This module certifies that Edmonds' weighted blossom algorithm
(`Cslib.Algorithms.Lean.Matching.edmondsMinPerfectMatching`) and its induced-sublist wrapper
(`edmondsMinPerfectMatchingOn`), run on binary distance matrices `D : List (List ℕ)`, are
computable in polynomial time on a multi-tape Turing machine (`ComputableInPolyTime`).

The flat arena transitions in `BlossomFlat` are executed in a single outer loop
`flatEdmondsRun` of `(D.length / 2) * (4 * D.length + 2)` steps. One call to
`ComputableInPolyTime.iterateWith_spec` simultaneously proves polynomial running time (via the
arena and dual magnitude bounds in `RepState` and `PhaseState.Valid.vertexPot_natAbs_le`) and exact
agreement with `edmondsMinPerfectMatching (finDist D)`.

## Main definitions

* `Cslib.Complexity.Matching.edmondsMatching`: minimum-weight perfect matching on
  `0, …, D.length - 1` computed by Edmonds' weighted blossom algorithm on `finDist D`.
* `Cslib.Complexity.Matching.edmondsMatchingOn`: minimum-weight perfect matching on an arbitrary
  vertex list `O` under the distances of `D`.

## Main results

* `Cslib.Complexity.Matching.computableInPolyTime_edmondsMatching_unary`: `edmondsMatching` is
  computable in polynomial time with unary vertex-index output.
* `Cslib.Complexity.Matching.computableInPolyTime_edmondsMatching`: `edmondsMatching` is computable
  in polynomial time with binary vertex-index output.
* `Cslib.Complexity.Matching.computableInPolyTime_edmondsMatchingOn_unary`: `edmondsMatchingOn` is
  computable in polynomial time for unary vertex lists `O`.
* `Cslib.Complexity.Matching.edmondsMatchingOn_map_val`: `edmondsMatchingOn D (O.map Fin.val)`
  matches `(edmondsMinPerfectMatchingOn (finDist D) O).map fun e => (e.1.val, e.2.val)`.

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Chapter 11.
-/

public section

namespace Cslib.Complexity.Matching

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Algorithms.Lean.Matching
  Cslib.Algorithms.Lean.VertexCover Cslib.Complexity Cslib.Complexity.TSP

/-! ### Top-level distance-matrix wrappers -/

/-- Minimum-weight perfect matching on the vertices `0, …, D.length - 1` of a distance matrix `D`,
computed by Edmonds' weighted blossom algorithm (`edmondsMinPerfectMatching (finDist D)`). -/
@[expose] def edmondsMatching (D : List (List ℕ)) : List (ℕ × ℕ) :=
  (edmondsMinPerfectMatching (finDist D)).map fun e => (e.1.val, e.2.val)

/-- Minimum-weight perfect matching on a vertex list `O` under the distances of `D`, computed by
running `edmondsMatching` on the induced distance submatrix. -/
@[expose] def edmondsMatchingOn (D : List (List ℕ)) (O : List ℕ) : List (ℕ × ℕ) :=
  let subD := O.map fun u => O.map fun v => dist D u v
  (edmondsMatching subD).map fun e => (O.getD e.1 0, O.getD e.2 0)

/-- `edmondsMatchingOn` on `O.map Fin.val` agrees exactly with `edmondsMinPerfectMatchingOn` on
`finDist D` and `O`. -/
theorem edmondsMatchingOn_map_val (D : List (List ℕ)) (O : List (Fin D.length)) :
    edmondsMatchingOn D (O.map Fin.val) =
      (edmondsMinPerfectMatchingOn (finDist D) O).map fun e => (e.1.val, e.2.val) := by
  set subD := (O.map Fin.val).map fun u => (O.map Fin.val).map fun v => dist D u v
  have hlen : subD.length = O.length := by simp [subD]
  have hdist : ∀ (i j : Fin subD.length),
      finDist subD i j = inducedCost O (finDist D) (i.cast hlen) (j.cast hlen) := by
    intro i j
    have hi : i.val < O.length := hlen ▸ i.isLt
    have hj : j.val < O.length := hlen ▸ j.isLt
    simp only [finDist, inducedCost, Cslib.Complexity.TSP.dist, subD, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some]
    rfl
  have hmatch : edmondsMatching subD =
      (edmondsMinPerfectMatching (inducedCost O (finDist D))).map fun e => (e.1.val, e.2.val) :=
    edmondsMinPerfectMatching_congr hlen hdist
  rw [edmondsMatchingOn, edmondsMinPerfectMatchingOn, liftEdges]
  change (edmondsMatching subD).map (fun e => ((O.map Fin.val).getD e.1 0,
      (O.map Fin.val).getD e.2 0)) = _
  rw [hmatch]
  simp only [List.map_map, Function.comp_def]
  refine List.map_congr_left fun e _ => ?_
  simp

/-! ### Encoding-length bounds for valid `FlatPhaseState` values -/

/-- Polynomial size upper bound on `encProd encFlatPhaseState encUnary (fst, rem)` as a function of
the encoded input length `L = (encDistMatrix D).length`. -/
private def stateEncBound (L : ℕ) : ℕ :=
  let M := L * (4 * L + 3)
  let nodeB := 4 * L + 9 + L * (4 * M + 6 * L + 5)
  let nodesB := M * (2 * nodeB + 1)
  let vpB := L * (4 * L + 9)
  let entB := L * (4 * M + 6 * L + 17)
  let extB := L * (6 * L + 3)
  let stB := 2 * nodesB + 1 + (2 * vpB + 1 + (2 * entB + 1 + extB))
  2 * stB + 1 + L

private theorem length_encFlatPhaseState_le {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) {rem : ℕ}
    (hnodes : fst.nodes.length ≤ (encList (encList encNat) D).length *
      (4 * (encList (encList encNat) D).length + 3))
    (hent : fst.entries.length ≤ D.length) (hext : fst.extMatch.length ≤ D.length)
    (hrem : rem ≤ D.length)
    (hvp : ∀ v : Fin D.length, (st.vertexPot v).natAbs ≤
      2 * (D.length + 1) * Turing.MultiTapeTM.listMax (Turing.MultiTapeTM.listMax id) D) :
    (encProd encFlatPhaseState encUnary (fst, rem)).length ≤
      stateEncBound (encList (encList encNat) D).length := by
  set L := (encList (encList encNat) D).length
  set M := L * (4 * L + 3)
  have hDL : D.length ≤ L := length_le_length_encList (encList encNat) D
  have hW : (Turing.MultiTapeTM.listMax (Turing.MultiTapeTM.listMax id) D).size ≤ L :=
    size_listMax_le D
  have h2sz : (2 : ℕ).size = 2 := by decide
  have hnodes_len : (encList encFlatNode fst.nodes).length ≤
      M * (2 * (4 * L + 9 + L * (4 * M + 6 * L + 5)) + 1) := by
    refine length_encList_le_mul encFlatNode hnodes fun nd hnd => ?_
    obtain ⟨hv_b, hw_b, hsl_b, hs_b⟩ := hrep.nodes_bounds nd hnd
    have hw_sz : (encNat nd.weight).length ≤ L + 2 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have h1 := (Nat.size_le_size hw_b).trans (Nat.size_mul_le 2 _)
      omega
    have hslots_len : (encList encFlatSlot nd.slots).length ≤ L * (4 * M + 6 * L + 5) := by
      refine (length_encList_le_mul encFlatSlot (b := 2 * M + 3 * L + 2) (hsl_b.trans hDL)
        fun s hs => ?_).trans (Nat.mul_le_mul_left L (by omega))
      obtain ⟨hc, he, hn⟩ := hs_b s hs
      have hc' : s.child ≤ M := Nat.le_of_lt (hc.trans_le hnodes)
      have he' : s.exitVert ≤ L := Nat.le_of_lt (he.trans_le hDL)
      have hn' : s.nextEntry ≤ L := Nat.le_of_lt (hn.trans_le hDL)
      enc_len [encFlatSlot_apply]
    have hv' : nd.vert ≤ L := hv_b.trans hDL
    enc_len [encFlatNode_apply]
  have hvp_len : (encList encIntBin fst.vertexPot).length ≤ L * (4 * L + 9) := by
    refine (length_encList_le_mul encIntBin (b := 2 * L + 4)
      (hrep.vertexPot_len.le.trans hDL) fun z hz => ?_).trans (Nat.mul_le_mul_left L (by omega))
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    have hi' : i < D.length := hrep.vertexPot_len ▸ hi
    have hget : fst.vertexPot[i]'hi = st.vertexPot ⟨i, hi'⟩ := by
      have h := hrep.vertexPot_eq ⟨i, hi'⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h
    rw [hget, length_encIntBin]
    have hs1 := (Nat.size_le_size (hvp ⟨i, hi'⟩)).trans (Nat.size_mul_le (2 * (D.length + 1)) _)
    have hs2 := Nat.size_mul_le 2 (D.length + 1)
    have hs3 := Nat.size_le_self (D.length + 1)
    omega
  have hent_len : (encList encFlatEntry fst.entries).length ≤ L * (4 * M + 6 * L + 17) := by
    refine (length_encList_le_mul encFlatEntry (b := 2 * M + 3 * L + 8)
      (hent.trans hDL) fun fe hfe => ?_).trans (Nat.mul_le_mul_left L (by omega))
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfe
    obtain ⟨ht, hlbl, hpar⟩ := hrep.entries_rep i (hrep.entries_len ▸ hi) hi
    have hnid : (fst.entries[i]'hi).nodeId ≤ M := Nat.le_of_lt (ht.id_lt.trans_le hnodes)
    have hlbl_le : (fst.entries[i]'hi).label ≤ 2 := by
      rw [hlbl]
      cases (st.entries[i]'(hrep.entries_len ▸ hi)).label <;> decide
    have hpar_len : (encSilentOption (encProd encUnary encUnary)
        (fst.entries[i]'hi).parentEdge).length ≤ 3 * L + 2 := by
      refine length_encOption_le (encProd encUnary encUnary) fun ab hab => ?_
      rw [hpar] at hab
      obtain ⟨e, _, heq⟩ := Option.map_eq_some_iff.mp hab
      have h1 : ab.1 ≤ L := by
        have hfst := congrArg Prod.fst heq
        rw [← hfst]
        exact Nat.le_of_lt (e.1.isLt.trans_le hDL)
      have h2 : ab.2 ≤ L := by
        have hsnd := congrArg Prod.snd heq
        rw [← hsnd]
        exact Nat.le_of_lt (e.2.isLt.trans_le hDL)
      enc_len
    enc_len [encFlatEntry_apply]
  have hext_len : (encList (encProd encUnary encUnary) fst.extMatch).length ≤ L * (6 * L + 3) := by
    refine (length_encList_le_mul (encProd encUnary encUnary) (b := 3 * L + 1)
      (hext.trans hDL) fun e he => ?_).trans (Nat.mul_le_mul_left L (by omega))
    rw [hrep.extMatch_eq, List.mem_map] at he
    obtain ⟨e₀, _, rfl⟩ := he
    have h1 : e₀.1.val ≤ L := Nat.le_of_lt (e₀.1.isLt.trans_le hDL)
    have h2 : e₀.2.val ≤ L := Nat.le_of_lt (e₀.2.isLt.trans_le hDL)
    enc_len
  have hst_len : (encFlatPhaseState fst).length ≤
      2 * (M * (2 * (4 * L + 9 + L * (4 * M + 6 * L + 5)) + 1)) + 1 +
      (2 * (L * (4 * L + 9)) + 1 +
       (2 * (L * (4 * M + 6 * L + 17)) + 1 + L * (6 * L + 3))) := by
    enc_len [encFlatPhaseState_apply]
  have hremL : rem ≤ L := hrem.trans hDL
  unfold stateEncBound
  dsimp only [M] at hst_len ⊢
  enc_len

/-! ### Single-loop flat Edmonds algorithm and simulation invariant -/

/-- One step of the flattened Edmonds loop: runs `flatPhaseStep` while `rem > 0` and decrements
`rem` whenever an augmentation completes. -/
private def flatEdmondsStep (D : List (List ℕ)) (acc : FlatPhaseState × ℕ) :
    FlatPhaseState × ℕ :=
  if acc.2 == 0 then acc
  else
    let res := flatPhaseStep D acc.1
    if res.2 then (res.1, acc.2 - 1) else (res.1, acc.2)

private def flatEdmondsTotalSteps (D : List (List ℕ)) : ℕ :=
  (D.length / 2) * (4 * D.length + 2)

private def flatEdmondsRun (D : List (List ℕ)) : FlatPhaseState × ℕ :=
  (flatEdmondsStep D)^[flatEdmondsTotalSteps D]
    (flatInitState D.length, if D.length % 2 == 0 then D.length / 2 else 0)

private def flatEdmondsMatching (D : List (List ℕ)) : List (ℕ × ℕ) :=
  if D.length % 2 == 0 then flatFullMatching D.length (flatEdmondsRun D).1 else []

private theorem flatPhaseStep_vertexPot_of_true {D : List (List ℕ)} {fst : FlatPhaseState}
    (h : (flatPhaseStep D fst).2 = true) : (flatPhaseStep D fst).1.vertexPot = fst.vertexPot := by
  unfold flatPhaseStep at h ⊢
  cases hexp : flatFindExpandIdx fst with
  | some _ => simp [hexp] at h
  | none =>
    simp only [hexp, Option.elim_none] at h ⊢
    cases hoo : flatFindTightOuterOuter D fst with
    | some c =>
      simp only [hoo, Option.elim_some] at h ⊢
      split_ifs at h ⊢
      simp_all [flatAugmentStep]
    | none =>
      simp only [hoo, Option.elim_none] at h ⊢
      cases hof : flatFindTightOuterFree D fst <;> simp [hof] at h

/-- Loop invariant for `flatEdmondsRun D` at step `k`. -/
private def FlatEdmondsInv (D : List (List ℕ)) (k : ℕ) (acc : FlatPhaseState × ℕ) : Prop :=
  if D.length % 2 = 0 then
    ∃ st : PhaseState D.length,
      st.Valid (symmCost (finDist D)) ∧
      RepState D st acc.1 ∧
      st.exposedCount = 2 * acc.2 ∧
      acc.2 ≤ D.length / 2 ∧
      acc.1.nodes.length ≤ D.length + k ∧
      (∀ v : Fin D.length, (st.vertexPot v).natAbs ≤
        2 * (D.length + 1) * Turing.MultiTapeTM.listMax (Turing.MultiTapeTM.listMax id) D) ∧
      PhaseState.edmondsLoop acc.2 st (symmCost (finDist D)) =
        PhaseState.edmondsLoop (D.length / 2) (PhaseState.initState D.length)
          (symmCost (finDist D)) ∧
      (acc.2 = 0 ∨
        (acc.2 - 1) * (4 * D.length + 2) + st.phaseMeasure (symmCost (finDist D)) + 1 + k ≤
          flatEdmondsTotalSteps D)
  else
    acc = (flatInitState D.length, 0)

private theorem flatEdmondsInv_base (D : List (List ℕ)) :
    FlatEdmondsInv D 0
      (flatInitState D.length, if D.length % 2 == 0 then D.length / 2 else 0) := by
  unfold FlatEdmondsInv
  by_cases heven : D.length % 2 = 0
  · simp only [heven, beq_self_eq_true, ↓reduceIte]
    have hv := PhaseState.valid_initState D.length (symmCost (finDist D)) (Nat.even_iff.mpr heven)
    refine ⟨PhaseState.initState D.length, hv, repState_initState D,
      by rw [PhaseState.exposedCount_initState]; omega, le_rfl,
      by simp [flatInitState], fun v => by simp [PhaseState.initState], rfl, ?_⟩
    by_cases hz : D.length / 2 = 0
    · exact Or.inl hz
    · have hpm := hv.phaseMeasure_lt
      have hmul : (D.length / 2 - 1) * (4 * D.length + 2) + (4 * D.length + 2) =
          (D.length / 2) * (4 * D.length + 2) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]
      unfold flatEdmondsTotalSteps
      exact Or.inr (by omega)
  · simp only [heven, beq_false_of_ne heven, Bool.false_eq_true, ↓reduceIte]

private theorem flatEdmondsInv_step (D : List (List ℕ)) (k : ℕ) (acc : FlatPhaseState × ℕ)
    (hinv : FlatEdmondsInv D k acc) : FlatEdmondsInv D (k + 1) (flatEdmondsStep D acc) := by
  unfold FlatEdmondsInv at hinv ⊢
  by_cases heven : D.length % 2 = 0 <;> simp only [heven, ↓reduceIte] at hinv ⊢
  · obtain ⟨st, hv, hrep, hexp_eq, hrem_le, hnodes_le, hvp_le, hloop, hprog⟩ := hinv
    rcases acc with ⟨fst, rem⟩
    dsimp only at hrep hexp_eq hrem_le hnodes_le hloop hprog ⊢
    unfold flatEdmondsStep
    by_cases hrem0 : rem = 0
    · subst hrem0
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨st, hv, hrep, hexp_eq, hrem_le, by omega, hvp_le, hloop, Or.inl trivial⟩
    · simp only [beq_false_of_ne hrem0, Bool.false_eq_true, ↓reduceIte]
      have hexp : 0 < st.exposedCount := by omega
      have hsym := symmCost_symm (finDist D)
      obtain ⟨hv', hcase⟩ := PhaseState.phaseStep_spec hv hsym hexp
      obtain ⟨hbool_eq, hrep', hnodes'⟩ := repState_phaseStep hrep hv
      have hprog' := hprog.resolve_left hrem0
      have hrem_eq : rem = (rem - 1) + 1 := by omega
      rcases hcase with ⟨hdone, hdec⟩ | ⟨hnot, hsame_exp, hlt⟩
      · have hf_true : (flatPhaseStep D fst).2 = true := hbool_eq.trans hdone
        simp only [hf_true, ↓reduceIte]
        have hvp' : ∀ v : Fin D.length,
            ((st.phaseStep (symmCost (finDist D))).1.vertexPot v).natAbs ≤
              2 * (D.length + 1) *
                Turing.MultiTapeTM.listMax (Turing.MultiTapeTM.listMax id) D := fun v => by
          have h1 := hrep'.vertexPot_eq v
          rw [flatPhaseStep_vertexPot_of_true hf_true, hrep.vertexPot_eq v] at h1
          exact h1 ▸ hvp_le v
        have hloop' : PhaseState.edmondsLoop (rem - 1) (st.phaseStep (symmCost (finDist D))).1
            (symmCost (finDist D)) =
            PhaseState.edmondsLoop (D.length / 2) (PhaseState.initState D.length)
              (symmCost (finDist D)) := by
          rw [← hloop]
          conv_rhs => rw [hrem_eq]
          simp only [PhaseState.edmondsLoop, PhaseState.runPhase, hdone, ↓reduceIte]
        refine ⟨_, hv', hrep', by omega, by omega, by omega, hvp', hloop', ?_⟩
        by_cases hrem1 : rem - 1 = 0
        · exact Or.inl hrem1
        · have hpm' := hv'.phaseMeasure_lt
          have hmul : (rem - 1 - 1) * (4 * D.length + 2) + (4 * D.length + 2) =
              (rem - 1) * (4 * D.length + 2) := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hrem1)]
          exact Or.inr (by omega)
      · simp only [hbool_eq.trans hnot, Bool.false_eq_true, ↓reduceIte]
        have hexp' : 0 < (st.phaseStep (symmCost (finDist D))).1.exposedCount := by omega
        have hloop' : PhaseState.edmondsLoop rem (st.phaseStep (symmCost (finDist D))).1
            (symmCost (finDist D)) =
            PhaseState.edmondsLoop (D.length / 2) (PhaseState.initState D.length)
              (symmCost (finDist D)) := by
          rw [← hloop]
          conv_lhs => rw [hrem_eq]
          conv_rhs => rw [hrem_eq]
          simp only [PhaseState.edmondsLoop]
          congr 1
          have hpm_st := hv.phaseMeasure_lt
          have hrp : PhaseState.runPhase (4 * D.length + 2) st (symmCost (finDist D)) =
              PhaseState.runPhase (4 * D.length + 1) (st.phaseStep (symmCost (finDist D))).1
                (symmCost (finDist D)) := by
            simp only [PhaseState.runPhase, hnot, Bool.false_eq_true, ↓reduceIte]
          rw [hrp]
          exact (PhaseState.runPhase_eq_of_lt hv' hsym hexp' (by omega) (by omega)).symm
        exact ⟨_, hv', hrep', by omega, hrem_le, by omega,
          hv'.vertexPot_natAbs_le hexp' (symmCost_finDist_le_listMax D), hloop', Or.inr (by omega)⟩
  · rw [hinv]
    simp [flatEdmondsStep]

private theorem flatEdmondsRun_poly_and_inv :
    ComputableInPolyTime flatEdmondsRun (encList (encList encNat))
      (encProd encFlatPhaseState encUnary) ∧
    ∀ D, FlatEdmondsInv D (flatEdmondsTotalSteps D) (flatEdmondsRun D) := by
  refine iterateWith_spec (par := fun D : List (List ℕ) => D) (by polytime)
    (by polytime [flatEdmondsTotalSteps]) (by polytime) (by polytime [flatEdmondsStep])
    FlatEdmondsInv flatEdmondsInv_base (fun D k acc _ hinv => flatEdmondsInv_step D k acc hinv)
    (size := fun D => stateEncBound (encList (encList encNat) D).length)
    (by unfold stateEncBound; growth_poly) fun D k acc hk hinv => ?_
  set L := (encList (encList encNat) D).length
  have hDL : D.length ≤ L := length_le_length_encList (encList encNat) D
  have htot : D.length + flatEdmondsTotalSteps D ≤ L * (4 * L + 3) := by
    unfold flatEdmondsTotalSteps
    have hmul : (D.length / 2) * (4 * D.length + 2) ≤ L * (4 * L + 2) :=
      Nat.mul_le_mul ((Nat.div_le_self _ _).trans hDL) (by omega)
    have hadd : L + L * (4 * L + 2) = L * (4 * L + 3) := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    omega
  unfold FlatEdmondsInv at hinv
  split_ifs at hinv with heven
  · obtain ⟨st, hv, hrep, _, hrem_le, hnodes_le, hvp_le, _, _⟩ := hinv
    exact length_encFlatPhaseState_le hrep (hnodes_le.trans ((Nat.add_le_add_left hk _).trans htot))
      (hrep.entries_len.le.trans hv.length_entries_le)
      (by rw [hrep.extMatch_eq, List.length_map]; exact hv.extMatch_length_le)
      (hrem_le.trans (Nat.div_le_self _ _)) hvp_le
  · rw [hinv]
    exact length_encFlatPhaseState_le (repState_initState D)
      (by simp only [flatInitState, List.length_map, List.length_range]
          exact (Nat.le_add_right _ _).trans htot)
      (by simp [flatInitState]) (by simp [flatInitState]) (Nat.zero_le _)
      (fun _ => by simp [PhaseState.initState])

private theorem flatEdmondsMatching_eq (D : List (List ℕ)) :
    flatEdmondsMatching D = edmondsMatching D := by
  unfold flatEdmondsMatching edmondsMatching edmondsMinPerfectMatching
  by_cases heven : D.length % 2 = 0
  · simp only [heven, beq_self_eq_true, ↓reduceIte]
    have hinv := flatEdmondsRun_poly_and_inv.2 D
    unfold FlatEdmondsInv at hinv
    simp only [heven, ↓reduceIte] at hinv
    obtain ⟨st, hv, hrep, _, _, _, _, hloop, hprog⟩ := hinv
    have hrem0 : (flatEdmondsRun D).2 = 0 := by
      rcases hprog with h | h
      · exact h
      · omega
    rw [hrem0, PhaseState.edmondsLoop] at hloop
    rw [← hloop]
    exact flatFullMatching_eq hrep fun _ h => hv.entry_structValid h
  · have hbeq : (D.length % 2 == 0) = false := beq_false_of_ne heven
    simp [hbeq, heven]

/-! ### Polynomial-time certificates for `edmondsMatching` and `edmondsMatchingOn` -/

/-- **Edmonds' weighted blossom matching algorithm is computable in polynomial time**
([Edmonds1965]; [KorteVygen2018], Chapter 11), with unary vertex-index output. -/
@[fun_prop]
theorem computableInPolyTime_edmondsMatching_unary :
    ComputableInPolyTime edmondsMatching encDistMatrix
      (encList (encProd encUnary encUnary)) := by
  have hrun : ComputableInPolyTime flatEdmondsRun encDistMatrix
      (encProd encFlatPhaseState encUnary) := flatEdmondsRun_poly_and_inv.1
  have hflat : ComputableInPolyTime flatEdmondsMatching encDistMatrix
      (encList (encProd encUnary encUnary)) := by
    polytime [flatEdmondsMatching]
  have heq : flatEdmondsMatching = edmondsMatching := funext flatEdmondsMatching_eq
  exact heq ▸ hflat

/-- **Edmonds' weighted blossom matching algorithm is computable in polynomial time**
([Edmonds1965]; [KorteVygen2018], Chapter 11), with binary vertex-index output. -/
@[fun_prop]
theorem computableInPolyTime_edmondsMatching :
    ComputableInPolyTime edmondsMatching encDistMatrix
      (encList (encProd encNat encNat)) := by
  have h1 : ComputableInPolyTime
      (fun D => (edmondsMatching D).map fun e => (e.1, e.2))
      encDistMatrix (encList (encProd encNat encNat)) := by
    polytime
  simpa only [Prod.eta, List.map_id'] using h1

/-- **Induced-sublist Edmonds matching is computable in polynomial time** for unary vertex lists `O`
and binary distance matrices `D`. -/
@[fun_prop]
theorem computableInPolyTime_edmondsMatchingOn_unary :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => edmondsMatchingOn p.1 p.2)
      (encProd encDistMatrix (encList encUnary))
      (encList (encProd encUnary encUnary)) := by
  have hsub : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ => p.2.map fun u => p.2.map fun v => dist p.1 u v)
      (encProd encDistMatrix (encList encUnary)) encDistMatrix := by
    polytime [Cslib.Complexity.TSP.dist]
  have hmatch : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ =>
        edmondsMatching (p.2.map fun u => p.2.map fun v => dist p.1 u v))
      (encProd encDistMatrix (encList encUnary))
      (encList (encProd encUnary encUnary)) :=
    computableInPolyTime_edmondsMatching_unary.comp hsub
  have hlift : ComputableInPolyTime
      (fun q : List ℕ × List (ℕ × ℕ) => q.2.map fun e => (q.1.getD e.1 0, q.1.getD e.2 0))
      (encProd (encList encUnary) (encList (encProd encUnary encUnary)))
      (encList (encProd encUnary encUnary)) := by
    polytime
  exact hlift.comp (pair (snd _ _) hmatch)

/-! ### Non-vacuity witness -/

section Witness

/-- Non-vacuity witness: `edmondsMatching` agrees with `edmondsMinPerfectMatching` on a concrete
4-vertex distance matrix and returns a perfect matching of weight `2`. -/
private example :
    let D : List (List ℕ) :=
      [[0, 1, 3, 3],
       [1, 0, 3, 3],
       [3, 3, 0, 1],
       [3, 3, 1, 0]]
    (edmondsMatching D).length = 2 ∧
      ((edmondsMatching D).map fun e => dist D e.1 e.2).sum = 2 := by
  intro D
  have hsym : ∀ a b : Fin D.length, finDist D a b = finDist D b a := by decide
  have hperm := endpoints_edmondsMinPerfectMatching_perm (δ := finDist D) (by decide)
  have hlen : (edmondsMatching D).length = 2 := by
    have h1 := hperm.length_eq
    rw [length_endpoints, List.length_finRange] at h1
    simp only [edmondsMatching, List.length_map]
    have hDlen : D.length = 4 := rfl
    omega
  have hsum_eq : ((edmondsMatching D).map fun e => dist D e.1 e.2).sum =
      ((edmondsMinPerfectMatching (finDist D)).map fun e => finDist D e.1 e.2).sum := by
    simp [edmondsMatching, finDist, List.map_map, Function.comp_def]
  have hle : ((edmondsMinPerfectMatching (finDist D)).map fun e => finDist D e.1 e.2).sum ≤ 2 := by
    have h := sum_edmondsMinPerfectMatching_le (δ := finDist D) hsym
      (M' := [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩)]) (by decide)
    exact h.trans (by decide)
  have hge : 2 ≤ ((edmondsMinPerfectMatching (finDist D)).map fun e => finDist D e.1 e.2).sum := by
    let d : OddSetDual D.length := ⟨fun _ => 1, []⟩
    have hfeas : d.IsFeasible fun u v => 2 * (finDist D u v : ℤ) := by
      change ∀ u v : Fin D.length, u ≠ v → d.edgeDual (u, v) ≤ 2 * (finDist D u v : ℤ)
      decide
    have hopt := OddSetDual.sum_le_of_scaledDual (δ := finDist D) hfeas
      (M := [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩)]) (by decide)
      (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)
      (by intro B hB; cases hB) hperm
    exact le_trans (by decide) hopt
  exact ⟨hlen, by omega⟩

end Witness

end Cslib.Complexity.Matching
