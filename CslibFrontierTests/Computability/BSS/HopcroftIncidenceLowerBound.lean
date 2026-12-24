/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Hopcroft Incidence Lower Bounds and Range Searching

Concrete witnesses and non-vacuity checks across `Cslib.BSS.OrdAlgTree`,
`Cslib.Circuits.SumOfTerms`, and `Cslib.Circuits.Monotone` for
`CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound`.
-/

public section

open Cslib.Incidence

section ConcreteWitnesses

/-- Collinear 3-point witness satisfying disjunct 1 of `beck_two_extremes_r2`. -/
theorem beck_collinear_witness :
    let P : Finset (ℝ × ℝ) := {(0, 0), (1, 0), (2, 0)}
    2 ≤ P.card ∧ P.card ≤ 48 * maxCollinear P := by
  classical
  dsimp only
  set P : Finset (ℝ × ℝ) := {(0, 0), (1, 0), (2, 0)}
  have hP3 : P.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp
    · simp
  refine ⟨by omega, ?_⟩
  have h2 := two_le_maxCollinear_of_two_le_card (P := P) (by omega)
  omega

/-- Elekes lattice witness at `k = 2` and `k = 3`. -/
theorem elekesLattice_witness_two_three :
    incidenceCount (elekesLatticePoints 2) (elekesLatticeLines 2) = 16 ∧
    (elekesLatticePoints 2).card = 16 ∧
    (elekesLatticeLines 2).card = 8 ∧
    incidenceCount (elekesLatticePoints 3) (elekesLatticeLines 3) = 81 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using (elekesLattice_incidenceCount_eq 2).left
  · simpa using card_elekesLatticePoints 2
  · simpa using card_elekesLatticeLines 2
  · simpa using (elekesLattice_incidenceCount_eq 3).left

/-- Exact Reiman equality witness on `AG(2, ZMod 2)` and `AG(2, ZMod 3)`. -/
theorem ag2_small_witness :
    incidenceCount2 (ag2Points (ZMod 2)) (ag2Lines (ZMod 2)) = 12 ∧
    incidenceCount2 (ag2Points (ZMod 3)) (ag2Lines (ZMod 3)) = 36 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_, ?_⟩
  · rw [(ag2_reiman_eq (ZMod 2)).left, ZMod.card]; norm_num
  · rw [(ag2_reiman_eq (ZMod 3)).left, ZMod.card]; norm_num

/-- Non-vacuity witness for `MonochromaticSignCover` on `(shiftedElekesPts 1, shiftedElekesHyps 1)`:
a single `+1`-monochromatic rectangle covers all pairs with work `3 ≥ 1 = 1 ^ 4`. -/
theorem shiftedElekes_one_signCover_witness :
    ∃ C : MonochromaticSignCover (shiftedElekesPts 1) (shiftedElekesHyps 1),
      1 ^ 4 ≤ C.work ∧ C.work = 3 := by
  let C : MonochromaticSignCover (shiftedElekesPts 1) (shiftedElekesHyps 1) :=
    { numRects := 1
      ptsRect := fun _ => Finset.univ
      hypRect := fun _ => Finset.univ
      covers_all := fun i j => ⟨0, Finset.mem_univ i, Finset.mem_univ j⟩
      monochromatic := fun _ => Or.inl fun i _ j _ => by
        fin_cases i <;> fin_cases j <;>
        · unfold shiftedElekesPts shiftedElekesHyps
          rw [Fin.sum_univ_two]
          norm_num [finProdFinEquiv] }
  refine ⟨C, hopcroft_signCover_work_ge_elekes 1 C, ?_⟩
  unfold MonochromaticSignCover.work
  dsimp only [C]
  simp

/-- Non-vacuity witness for `SignCoverCertifiedOrdAlgTree 2 1 1`: an explicit canonical
`Cslib.BSS.OrdAlgTree` deciding incidence of `1` point and `1` line in `ℝ²`, with rejecting leaves
paired with caller-supplied strict-sign monochromatic rectangle `{0} × {0}` of work `2`. -/
theorem signCoverCertifiedOrdAlgTree_one_one_witness :
    ∃ A : SignCoverCertifiedOrdAlgTree 2 1 1,
      A.tree.depth = 7 ∧
      ∀ (P : Fin 1 → Fin 2 → ℝ) (H : Fin 1 → AffineHyperplane 2),
        ¬ HasIncidence P H →
        ∃ π : List Bool,
          ordTreeLeafPath (hopcroftInput P H) Fin.elim0 A.tree = some (false, π) ∧
          A.leafWork π = 2 := by
  -- Compute `v0 = n0 * p0`, `v1 = n1 * p1`, `v2 = v0 + v1`, `v3 = v2 - rhs`, branch `0 < v3`;
  -- else `v4 = rhs - v2`, branch `0 < v4`; else incidence (`true`).
  let T : Cslib.BSS.OrdAlgTree ℝ (HopcroftCoord 2 1 1) (fun _ => Bool) :=
    .comp .mul (.input (.normal 0 0)) (.input (.pt 0 0))
      (.comp .mul (.input (.normal 0 1)) (.input (.pt 0 1))
        (.comp .add (.val 0) (.val 1)
          (.comp .sub (.val 2) (.input (.rhs 0))
            (.branch .pos (.val 3)
              (.leaf false)
              (.comp .sub (.input (.rhs 0)) (.val 2)
                (.branch .pos (.val 4)
                  (.leaf false)
                  (.leaf true)))))))
  have htrace : ∀ (P : Fin 1 → Fin 2 → ℝ) (H : Fin 1 → AffineHyperplane 2),
      let s := (H 0).normal 0 * P 0 0 + (H 0).normal 1 * P 0 1
      let r := (H 0).rhs
      ordTreeLeafPath (hopcroftInput P H) Fin.elim0 T =
        if r < s then some (false, [true])
        else if s < r then some (false, [false, true])
        else some (true, [false, false]) := by
    intro P H
    classical
    let s0 := (H 0).normal 0 * P 0 0
    let s1 := (H 0).normal 1 * P 0 1
    let s := s0 + s1
    let r := (H 0).rhs
    let v1 : Fin 1 → ℝ := Fin.snoc Fin.elim0 s0
    let v2 : Fin 2 → ℝ := Fin.snoc v1 s1
    let v3 : Fin 3 → ℝ := Fin.snoc v2 s
    let v4 : Fin 4 → ℝ := Fin.snoc v3 (s - r)
    let v5 : Fin 5 → ℝ := Fin.snoc v4 (r - s)
    have hv42 : v4 2 = s := rfl
    have hv43 : v4 3 = s - r := rfl
    have hv54 : v5 4 = r - s := rfl
    simp only [T, ordTreeLeafPath, Cslib.BSS.AlgArg.eval_input, Cslib.BSS.AlgArg.eval_val,
      hopcroftInput, Cslib.BSS.branchPred_pos]
    change (if 0 < v4 3 then some (false, [true])
      else Option.map (fun p => (p.1, false :: p.2))
        (if 0 < (Fin.snoc v4 (r - v4 2) : Fin 5 → ℝ) 4 then some (false, [true])
        else some (true, [false]))) = _
    rw [hv43, hv42]
    change (if 0 < s - r then some (false, [true])
      else Option.map (fun p => (p.1, false :: p.2))
        (if 0 < v5 4 then some (false, [true])
        else some (true, [false]))) = _
    rw [hv54]
    simp only [sub_pos]
    split_ifs <;> rfl
  let singleRect : List (IndexRect 1 1) := [⟨Finset.univ, Finset.univ⟩]
  let A : SignCoverCertifiedOrdAlgTree 2 1 1 :=
    { tree := T
      decides := fun P H => by
        classical
        have hfst := ordTreeLeafPath_fst_eq_evalFrom T (hopcroftInput P H) Fin.elim0
        change (ordTreeLeafPath (hopcroftInput P H) Fin.elim0 T).map Prod.fst =
          T.eval (hopcroftInput P H) at hfst
        rw [← hfst, htrace P H]
        have hinc_iff : HasIncidence P H ↔
            (H 0).normal 0 * P 0 0 + (H 0).normal 1 * P 0 1 = (H 0).rhs := by
          simp only [HasIncidence, AffineHyperplane.Contains, Fin.exists_fin_one, Fin.sum_univ_two]
        split_ifs with hgt hlt
        · simp only [Option.map_some, Option.some.injEq]
          symm
          rw [decide_eq_false_iff_not, hinc_iff]
          linarith
        · simp only [Option.map_some, Option.some.injEq]
          symm
          rw [decide_eq_false_iff_not, hinc_iff]
          linarith
        · simp only [Option.map_some, Option.some.injEq]
          symm
          rw [decide_eq_true_iff, hinc_iff]
          linarith
      leafRects := fun _ => singleRect
      leaf_covers := fun _ _ _ _ i j =>
        ⟨⟨Finset.univ, Finset.univ⟩, List.mem_singleton.mpr rfl,
          Finset.mem_univ i, Finset.mem_univ j⟩
      input_monochromatic := fun P H π hpath r hr => by
        have hr_eq : r = ⟨Finset.univ, Finset.univ⟩ := List.mem_singleton.mp hr
        subst hr_eq
        rw [htrace P H] at hpath
        split_ifs at hpath with hgt hlt
        · left
          intro i _ j _
          fin_cases i; fin_cases j
          rw [Fin.sum_univ_two]
          exact hgt
        · right
          intro i _ j _
          fin_cases i; fin_cases j
          rw [Fin.sum_univ_two]
          exact hlt
        · simp at hpath }
  refine ⟨A, rfl, fun P H hno => ?_⟩
  obtain ⟨π, C, hpath, hwork⟩ := A.extract_signCover hno
  refine ⟨π, hpath, ?_⟩
  simp [SignCoverCertifiedOrdAlgTree.leafWork, A, singleRect]

/-- Asymptotic non-vacuity instantiation of `signCoverCertifiedOrdAlgTree_leafWork_ge_elekes` for
every `k : ℕ`, combining `nonempty_signCoverCertifiedOrdAlgTree` with the `k ^ 4` lower bound. -/
theorem signCoverCertifiedOrdAlgTree_elekes_nonvacuous (k : ℕ) :
    ∃ (A : SignCoverCertifiedOrdAlgTree 2 (2 * k ^ 3) (k ^ 3)) (π : List Bool),
      ordTreeLeafPath (hopcroftInput (shiftedElekesPts k) (shiftedElekesHyps k)) Fin.elim0 A.tree =
        some (false, π) ∧
      k ^ 4 ≤ A.leafWork π := by
  obtain ⟨A⟩ := nonempty_signCoverCertifiedOrdAlgTree 2 (2 * k ^ 3) (k ^ 3)
  obtain ⟨π, hpath, hwork⟩ := signCoverCertifiedOrdAlgTree_leafWork_ge_elekes k A
  exact ⟨A, π, hpath, hwork⟩

/-- Concrete `k = 2` (`16` points, `8` lines, `leafWork ≥ 16`) instantiation of
`signCoverCertifiedOrdAlgTree_leafWork_ge_elekes`. -/
theorem signCoverCertifiedOrdAlgTree_elekes_two_witness :
    ∃ (A : SignCoverCertifiedOrdAlgTree 2 16 8) (π : List Bool),
      ordTreeLeafPath (hopcroftInput (shiftedElekesPts 2) (shiftedElekesHyps 2)) Fin.elim0 A.tree =
        some (false, π) ∧
      16 ≤ A.leafWork π :=
  signCoverCertifiedOrdAlgTree_elekes_nonvacuous 2

/-- Concrete non-vacuity witness for `IncidenceBicliqueCover` and
`bicliqueCover_work_ge_of_incidenceBound` on `2` collinear points and `1` line in `ℝ²`
(`incidenceIdxCount = 2`, covered by a single `2 × 1` biclique of work `3`). -/
theorem incidenceBicliqueCover_small_witness :
    ∃ (P : Fin 2 ↪ Fin 2 → ℝ) (H : Fin 1 ↪ AffineHyperplane 2)
      (C : IncidenceBicliqueCover P H),
      incidenceIdxCount P H = 2 ∧
      C.work = 3 ∧
      (incidenceIdxCount P H : ℝ) ≤
        max (4 * (4 : ℝ)) ((2 * (4 : ℝ)) ^ (1 / (1 - (2 / 3 : ℝ)))) * (C.work : ℝ) := by
  let P : Fin 2 ↪ Fin 2 → ℝ :=
    ⟨fun i => toR2Vec (if i = 0 then (0, 0) else (1, 0)), by
      intro a b h
      have h' := toR2Vec_injective h
      fin_cases a <;> fin_cases b <;> first | rfl | (simp at h')⟩
  let H : Fin 1 ↪ AffineHyperplane 2 :=
    ⟨fun _ => (AffineLineR2.nonvert 0 0).toHyperplane, fun a b _ => Subsingleton.elim a b⟩
  have hcont : ∀ (i : Fin 2) (j : Fin 1), (H j).Contains (P i) := fun i j => by
    fin_cases j
    change (AffineLineR2.nonvert 0 0).toHyperplane.Contains
      (toR2Vec (if i = 0 then (0, 0) else (1, 0)))
    rw [AffineLineR2.toHyperplane_contains_iff, AffineLineR2.contains_nonvert_iff]
    fin_cases i <;> norm_num
  let C : IncidenceBicliqueCover P H :=
    { numRects := 1
      ptsRect := fun _ => Finset.univ
      hypRect := fun _ => Finset.univ
      covers_inc := fun i j _ => ⟨0, Finset.mem_univ i, Finset.mem_univ j⟩
      all_inc := fun _ i _ j _ => hcont i j }
  have hP_img : Finset.univ.map P = ({(0, 0), (1, 0)} : Finset (ℝ × ℝ)).image toR2Vec := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton, P]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨(0, 0), Or.inl rfl, rfl⟩
      · exact ⟨(1, 0), Or.inr rfl, rfl⟩
    · rintro ⟨p, rfl | rfl, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hH_img :
      letI := Classical.decEq (AffineHyperplane 2)
      Finset.univ.map H =
        ({AffineLineR2.nonvert 0 0} : Finset AffineLineR2).image AffineLineR2.toHyperplane := by
    classical
    ext h
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.exists_fin_one, Finset.mem_image,
      Finset.mem_singleton, exists_eq_left]
    exact Iff.rfl
  have hinc : SatisfiesIncidenceBound (Finset.univ.map P) (Finset.univ.map H)
      (2 / 3 : ℝ) (2 / 3 : ℝ) 4 := by
    classical
    rw [hP_img, hH_img]
    exact satisfiesIncidenceBound_r2_of_szemerediTrotter _ _
  have hbound := bicliqueCover_work_ge_of_incidenceBound
    (by norm_num : (2 / 3 : ℝ) < 1) (by norm_num : (2 / 3 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 4) hinc C
  have hidx : incidenceIdxCount P H = 2 := by
    classical
    unfold incidenceIdxCount
    have hfilt : ((Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin 1))).filter
        (fun ij => (H ij.snd).Contains (P ij.fst)) =
        (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin 1)) := by
      rw [Finset.filter_eq_self]
      intro ij _
      exact hcont ij.fst ij.snd
    rw [hfilt, Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin]
  have hwork : C.work = 3 := by
    unfold IncidenceBicliqueCover.work
    dsimp only [C]
    simp
  exact ⟨P, H, C, hidx, hwork, hbound⟩

/-- Non-vacuity witness for `hyperplaneSemigroupRange_tradeoff_of_incidenceBound` on a 2-point,
1-line configuration in `ℝ²` (`s = 1`, `termCost = 1`). -/
theorem hyperplaneSemigroupRange_small_witness :
    let P : Fin 2 ↪ Fin 2 → ℝ :=
      ⟨fun i => toR2Vec (if i = 0 then (0, 0) else (1, 0)), by
        intro a b h
        have h' := toR2Vec_injective h
        fin_cases a <;> fin_cases b <;> first | rfl | (simp at h')⟩
    let H : Fin 1 ↪ AffineHyperplane 2 :=
      ⟨fun _ => (AffineLineR2.nonvert 0 0).toHyperplane, fun a b _ => Subsingleton.elim a b⟩
    let qCirc : Cslib.Circuits.Circuit
        (Cslib.Circuits.SumOfTerms.signature (Fin 1)) 0 1 :=
      ⟨Cslib.Circuits.Program.empty.gate ⟨.term 0, Fin.elim0⟩, fun _ => .gate 0⟩
    (incidenceIdxCount P H : ℝ) ≤
      4 * (4 : ℝ) * (2 : ℝ) * (1 : ℝ) +
        max (4 * (4 : ℝ)) ((2 * (4 : ℝ)) ^ (1 / (1 - (2 / 3 : ℝ)))) *
          ((∑ _j : Fin 1, qCirc.program.cost Cslib.Circuits.SumOfTerms.termCost : ℕ) : ℝ) := by
  let P : Fin 2 ↪ Fin 2 → ℝ :=
    ⟨fun i => toR2Vec (if i = 0 then (0, 0) else (1, 0)), by
      intro a b h
      have h' := toR2Vec_injective h
      fin_cases a <;> fin_cases b <;> first | rfl | (simp at h')⟩
  let H : Fin 1 ↪ AffineHyperplane 2 :=
    ⟨fun _ => (AffineLineR2.nonvert 0 0).toHyperplane, fun a b _ => Subsingleton.elim a b⟩
  let cells : Fin 1 → Finset (Fin 2) := fun _ => Finset.univ
  let qCirc : Cslib.Circuits.Circuit
      (Cslib.Circuits.SumOfTerms.signature (Fin 1)) 0 1 :=
    ⟨Cslib.Circuits.Program.empty.gate ⟨.term 0, Fin.elim0⟩, fun _ => .gate 0⟩
  have hP_img : Finset.univ.map P = ({(0, 0), (1, 0)} : Finset (ℝ × ℝ)).image toR2Vec := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton, P]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨(0, 0), Or.inl rfl, rfl⟩
      · exact ⟨(1, 0), Or.inr rfl, rfl⟩
    · rintro ⟨p, rfl | rfl, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hH_img :
      letI := Classical.decEq (AffineHyperplane 2)
      Finset.univ.map H =
        ({AffineLineR2.nonvert 0 0} : Finset AffineLineR2).image AffineLineR2.toHyperplane := by
    classical
    ext h
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.exists_fin_one, Finset.mem_image,
      Finset.mem_singleton, exists_eq_left]
    exact Iff.rfl
  have hinc : SatisfiesIncidenceBound (Finset.univ.map P) (Finset.univ.map H)
      (2 / 3 : ℝ) (2 / 3 : ℝ) 4 := by
    classical
    rw [hP_img, hH_img]
    exact satisfiesIncidenceBound_r2_of_szemerediTrotter _ _
  have hbound := hyperplaneSemigroupRange_tradeoff_of_incidenceBound (B := 2)
    (by norm_num : (2 / 3 : ℝ) < 1) (by norm_num : (2 / 3 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 4) hinc (fun _ => by
      classical
      exact (Finset.card_filter_le _ _).trans (by simp))
    cells (fun _ => qCirc) (fun j => by
      intro x
      funext o
      fin_cases j; fin_cases o
      classical
      ext i
      change i ∈ Finset.univ ↔ i ∈ Finset.univ.filter fun i : Fin 2 => (H 0).Contains (P i)
      simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
      change (AffineLineR2.nonvert 0 0).toHyperplane.Contains
        (toR2Vec (if i = 0 then (0, 0) else (1, 0)))
      rw [AffineLineR2.toHyperplane_contains_iff, AffineLineR2.contains_nonvert_iff]
      fin_cases i <;> norm_num)
  simpa only [Nat.cast_ofNat, Nat.cast_one] using hbound

/-- Sharp `1 = 1` witness for `monotone_orCost_ge_incidence_sub_lines` on `2` collinear points and
`1` line (`I - m = 2 - 1 = 1 = orCost`). -/
theorem monotone_orCost_sharp_witness :
    ∃ (P : Fin 2 ↪ ℝ × ℝ) (L : Fin 1 ↪ AffineLineR2)
      (c : Cslib.Circuits.Circuit Cslib.Circuits.Monotone.signature 2 1),
      c.program.cost Cslib.Circuits.Monotone.andCost = 0 ∧
      c.program.cost Cslib.Circuits.Monotone.orCost = 1 ∧
      incidenceCount (Finset.univ.map P) (Finset.univ.map L) - 1 = 1 ∧
      incidenceCount (Finset.univ.map P) (Finset.univ.map L) - 1 ≤
        c.program.cost Cslib.Circuits.Monotone.orCost ∧
      c.Computes Cslib.Circuits.Monotone.interpretation
        (fun x j => open scoped Classical in
          decide (∃ i : Fin 2, (L j).Contains (P i) ∧ x i = true)) := by
  let P : Fin 2 ↪ ℝ × ℝ :=
    ⟨fun i => if i = 0 then (0, 0) else (1, 0), by
      intro a b h
      fin_cases a <;> fin_cases b <;> first | rfl | (simp at h)⟩
  let L : Fin 1 ↪ AffineLineR2 :=
    ⟨fun _ => AffineLineR2.nonvert 0 0, fun a b _ => Subsingleton.elim a b⟩
  let c : Cslib.Circuits.Circuit Cslib.Circuits.Monotone.signature 2 1 :=
    ⟨Cslib.Circuits.Program.empty.gate ⟨.or, ![.input 0, .input 1]⟩, fun _ => .gate 0⟩
  have hand : c.program.cost Cslib.Circuits.Monotone.andCost = 0 := rfl
  have hor : c.program.cost Cslib.Circuits.Monotone.orCost = 1 := rfl
  have hcomp : c.Computes Cslib.Circuits.Monotone.interpretation
      (fun x j => open scoped Classical in
        decide (∃ i : Fin 2, (L j).Contains (P i) ∧ x i = true)) := by
    classical
    intro x
    funext j
    fin_cases j
    change (x 0 || x 1) = decide (∃ i : Fin 2, (L 0).Contains (P i) ∧ x i = true)
    have hcont : ∀ i : Fin 2, (L 0).Contains (P i) := fun i => by
      change (AffineLineR2.nonvert 0 0).Contains (if i = 0 then (0, 0) else (1, 0))
      rw [AffineLineR2.contains_nonvert_iff]
      fin_cases i <;> norm_num
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hcont, Fin.exists_fin_two, hx0, hx1]
  have hlb := monotone_orCost_ge_incidence_sub_lines P L c hand hcomp
  have hinc2 : incidenceCount (Finset.univ.map P) (Finset.univ.map L) = 2 := by
    classical
    rw [incidenceCount_eq_sum_lines]
    have hL : Finset.univ.map L = {AffineLineR2.nonvert 0 0} := by
      ext ℓ
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.exists_fin_one,
        Finset.mem_singleton]
      exact eq_comm
    rw [hL, Finset.sum_singleton]
    have hfilt : (Finset.univ.map P).filter
        (fun p => (AffineLineR2.nonvert 0 0).Contains p) = Finset.univ.map P := by
      rw [Finset.filter_eq_self]
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨i, _, rfl⟩
      change (AffineLineR2.nonvert 0 0).Contains (if i = 0 then (0, 0) else (1, 0))
      rw [AffineLineR2.contains_nonvert_iff]
      fin_cases i <;> norm_num
    rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine ⟨P, L, c, hand, hor, ?_, hlb, hcomp⟩
  rw [hinc2]

/-- Non-vacuity witness for `lineSemigroupRange_tradeoff_r2` at `q = 1`, `n = 2 * 1024 ^ 2`:
certifies the singleton-per-line `s = m` `SumOfTerms.supportInterpretation` scheme satisfies
`8 ≤ s`, `m ≤ n ^ 2`, every line meets `P`, and all lines are distinct and non-degenerate. -/
theorem lineSemigroupRange_tradeoff_r2_nonvacuous_witness :
    ∃ (P : Fin (2 * 1024 ^ 2) ↪ ℝ × ℝ) (m : ℕ) (L : Fin m ↪ AffineLineR2),
      8 ≤ m ∧
      m ≤ (2 * 1024 ^ 2) ^ 2 ∧
      (∀ j : Fin m, ∃ i : Fin (2 * 1024 ^ 2), (L j).Contains (P i)) ∧
      (∀ j : Fin m, (L j).toHyperplane.normal ≠ 0) ∧
      Function.Injective (fun j : Fin m => (L j).toHyperplane) := by
  classical
  obtain ⟨P, m, L, hm_le, hnonempty, htrade⟩ :=
    lineSemigroupRange_tradeoff_r2 (n := 2 * 1024 ^ 2) (q := 1) le_rfl (by norm_num)
  let cells : Fin m → Finset (Fin (2 * 1024 ^ 2)) :=
    fun j => Finset.univ.filter fun i : Fin (2 * 1024 ^ 2) => (L j).Contains (P i)
  let queries : Fin m → Cslib.Circuits.Circuit
      (Cslib.Circuits.SumOfTerms.signature (Fin m)) 0 1 :=
    fun j => ⟨Cslib.Circuits.Program.empty.gate ⟨.term j, Fin.elim0⟩, fun _ => .gate 0⟩
  have hq_bound : ∀ j : Fin m,
      (queries j).program.cost Cslib.Circuits.SumOfTerms.termCost ≤ 1 := fun _ => le_rfl
  have hcomp : ∀ j : Fin m,
      (queries j).Computes (Cslib.Circuits.SumOfTerms.supportInterpretation cells)
        (fun _ _ => open scoped Classical in
          Finset.univ.filter fun i : Fin (2 * 1024 ^ 2) => (L j).Contains (P i)) := by
    intro j _
    funext o
    fin_cases o
    rfl
  have hlb := htrade m cells queries hq_bound hcomp
  have hm8 : 8 ≤ m := by omega
  exact ⟨P, m, L, hm8, hm_le, hnonempty,
    fun j => (L j).toHyperplane_normal_ne_zero,
    AffineLineR2.toHyperplane_injective.comp L.injective⟩

/-- Negative boundary witness: both the degenerate zero-normal hyperplane `⟨![0, 0], 0⟩` and the
non-normalized scalar multiple `⟨![0, 2], 0⟩` are excluded from
`Set.range AffineLineR2.toHyperplane`. -/
theorem degenerate_and_scaled_hyperplanes_notMem_range_toHyperplane :
    (⟨![0, 0], 0⟩ : AffineHyperplane 2) ∉ Set.range AffineLineR2.toHyperplane ∧
    (⟨![0, 2], 0⟩ : AffineHyperplane 2) ∉ Set.range AffineLineR2.toHyperplane := by
  constructor
  · rintro ⟨ℓ, hℓ⟩
    cases ℓ with
    | nonvert m c =>
      have h1 : (1 : ℝ) = 0 := by
        simpa only [AffineLineR2.toHyperplane, Matrix.cons_val_one, Matrix.cons_val_zero] using
          congrFun (congrArg AffineHyperplane.normal hℓ) 1
      norm_num at h1
    | vert x₀ =>
      have h0 : (1 : ℝ) = 0 := by
        simpa only [AffineLineR2.toHyperplane, Matrix.cons_val_zero] using
          congrFun (congrArg AffineHyperplane.normal hℓ) 0
      norm_num at h0
  · rintro ⟨ℓ, hℓ⟩
    cases ℓ with
    | nonvert m c =>
      have h1 : (1 : ℝ) = 2 := by
        simpa only [AffineLineR2.toHyperplane, Matrix.cons_val_one, Matrix.cons_val_zero] using
          congrFun (congrArg AffineHyperplane.normal hℓ) 1
      norm_num at h1
    | vert x₀ =>
      have h0 : (1 : ℝ) = 0 := by
        simpa only [AffineLineR2.toHyperplane, Matrix.cons_val_zero] using
          congrFun (congrArg AffineHyperplane.normal hℓ) 0
      norm_num at h0

end ConcreteWitnesses
