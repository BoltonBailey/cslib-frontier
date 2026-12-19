/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.AverageCase
public import CslibFrontier.Computability.Circuit.Frontier.ThresholdTop.HalfspaceComb
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Components
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound
import CslibFrontier.Computability.Circuit.Frontier.PolynomialWitness
import CslibFrontier.Computability.Circuit.Frontier.ThresholdTop.Internal.LiveCut
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Foundations.Data.Set.Card
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Average-case and quartic lower bounds for threshold tops

Realized-edge peeling on the unconstrained live network proves the `4.575972 n` median-switched
average-case lower bound for `ThresholdTop` circuits against any `HalfspaceCombBias` target, as
well as a single nonuniform quartic family against linearly many thresholds at the matched-pair
coefficient.

## Main results

* `Cslib.Circuits.Frontier.eventually_agreement_thresholdTop_le_of_layoutBound`,
  `Cslib.Circuits.Frontier.eventually_agreement_thresholdTop_le_switched`,
  `Cslib.Circuits.Frontier.eventually_agreement_thresholdTop_le_457597`: average-case lower
  bounds for `ThresholdTop`.
* `Cslib.Circuits.Frontier.exists_quartic_agreement_thresholdTop_le`: quartic witnesses against
  linearly many real thresholds at the matched-pair coefficient.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Filter Asymptotics Real ThresholdTop.Internal
open scoped Finset

universe u v

/-! ### Realized-edge peeling on the unconstrained live network -/

section RealizedPeeling

variable {ι U M : Type*} [Finite ι] [Finite U]

@[nolint unusedArguments]
private noncomputable def realizedSize (B : ReadOnceNBP ι U M) : ℕ :=
  ∑ s ∈ Finset.range B.length, (B.edgeOf s '' B.accepted).ncard

private theorem ncard_accepted_le_mul_realizedSize {B : ReadOnceNBP ι U M} (hL : 0 < B.length)
    {K : ℕ} (hS : B.SmallSides K) : B.accepted.ncard ≤ (K - 1) ^ 2 * realizedSize B := by
  rcases B.accepted.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  have hK1 := hS.one_lt ⟨x, hx⟩
  by_cases hK : K ≤ B.accepted.ncard
  · have htr : B.sweep.transitionCount ≤ realizedSize B := Finset.sum_le_sum fun _ _ =>
      ncard_image_le_ncard_image_of_factorsThrough (toFinite _) fun _ _ _ _ h => by
        simp only [ReadOnceNBP.edgeOf, Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
    exact (B.sweep.ncard_le_mul_transitionCount hK1 hK fun t ht x hx =>
        (hS t ht x hx).imp (fun h => (encard_lt_coe_iff_finite_ncard_lt.mp h).2)
          (fun h => (encard_lt_coe_iff_finite_ncard_lt.mp h).2)).trans
      (sq (K - 1) ▸ Nat.mul_le_mul_left _ htr)
  · have h1 : 1 ≤ realizedSize B :=
      ((ncard_pos (s := B.edgeOf 0 '' B.accepted) (toFinite _)).mpr
        ⟨B.edgeOf 0 x, x, hx, rfl⟩).trans_le
        (Finset.single_le_sum (f := fun s => (B.edgeOf s '' B.accepted).ncard)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hL))
    exact (sq (K - 1) ▸ le_trans (by omega)
      (Nat.le_mul_of_pos_left (K - 1) (by omega))).trans (Nat.le_mul_of_pos_right _ h1)

private theorem realizedSize_eraseNode_le {B : ReadOnceNBP ι U M} (hB : B.Unambiguous)
    (hL : 0 < B.length) {t : ℕ} (ht : t ≤ B.length) (m : M) :
    realizedSize (B.eraseNode t m) ≤ realizedSize B := by
  refine Finset.sum_le_sum fun s hs => ?_
  have hs' : s < B.length := Finset.mem_range.mp hs
  refine ncard_le_ncard ?_ ((toFinite B.accepted).image _)
  rintro _ ⟨x, hx, rfl⟩
  have hpath := ((B.isAcceptingPath_eraseNode_iff hL ht).mp
    ((B.eraseNode t m).isAcceptingPath_path hx)).1
  have hxB : x ∈ B.accepted := ⟨_, hpath⟩
  exact ⟨x, hxB, Prod.ext (hB x _ _ hpath (B.isAcceptingPath_path hxB) s (by omega)).symm
    (Prod.ext rfl (hB x _ _ hpath (B.isAcceptingPath_path hxB) (s + 1) (by omega)).symm)⟩

private theorem abs_signedCount_le_of_root_peers {B₀ : ReadOnceNBP ι U M} (hB₀ : B₀.Unambiguous)
    (hL : 0 < B₀.length) (D : Set (ι → U)) {K : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hpeer : ∀ s ≤ B₀.length, ∀ x ∈ B₀.accepted,
      ∀ (A : Set (B₀.revealed s → U)) (C : Set (↥(B₀.revealed s)ᶜ → U)),
        K ≤ A.ncard → K ≤ C.ncard → rectangle (B₀.revealed s) A C ⊆ B₀.sweep.peers s x →
          |signedCount D (rectangle (B₀.revealed s) A C)| ≤
            2 * b * (rectangle (B₀.revealed s) A C).ncard) :
    |signedCount D B₀.accepted| ≤
      2 * b * B₀.accepted.ncard + ((K - 1) ^ 2 * realizedSize B₀ : ℕ) := by
  let Inv : ReadOnceNBP ι U M → Prop := fun B =>
    B.length = B₀.length ∧ B.revealed = B₀.revealed ∧
      ∀ x ∈ B.accepted, x ∈ B₀.accepted ∧ ∀ s ≤ B₀.length, B.path x s = B₀.path x s
  refine ReadOnceNBP.abs_signedCount_accepted_le_of_peeling (Inv := Inv) (sz := realizedSize) hb
    ?_ (fun hB hL _ hs _ => realizedSize_eraseNode_le hB hL hs _) ?_
    (fun _ hL _ hsm => ncard_accepted_le_mul_realizedSize hL hsm) hB₀ hL
    ⟨rfl, rfl, fun x hx => ⟨hx, fun _ _ => rfl⟩⟩
  · rintro B s x hB hL ⟨hLen, hRev, hsub⟩ hs _
    refine ⟨hLen, hRev, fun y hy => ?_⟩
    have hpy := ((B.isAcceptingPath_eraseNode_iff hL hs).mp
      ((B.eraseNode s (B.path x s)).isAcceptingPath_path hy)).1
    exact ⟨(hsub y ⟨_, hpy⟩).1, fun u hu => by
      rw [hB y _ _ hpy (B.isAcceptingPath_path ⟨_, hpy⟩) u (hLen ▸ hu)]
      exact (hsub y ⟨_, hpy⟩).2 u hu⟩
  · rintro B s x hB _ ⟨hLen, hRev, hsub⟩ hs hx hA hC
    have hs0 : s ≤ B₀.length := hLen ▸ hs
    have hpeers_sub : B.sweep.peers s x ⊆ B₀.sweep.peers s x := fun y hy =>
      ⟨(hsub y hy.1).1, by
        change B₀.path y s = B₀.path x s
        rw [← (hsub y hy.1).2 s hs0, ← (hsub x hx).2 s hs0]
        exact hy.2⟩
    rw [hB.peers_eq_rectangle hs x] at hpeers_sub ⊢
    exact (show ∀ (X : Set ι), X = B₀.revealed s → ∀ (A : Set (X → U)) (C : Set (↥Xᶜ → U)),
        K ≤ A.ncard → K ≤ C.ncard → rectangle X A C ⊆ B₀.sweep.peers s x →
        |signedCount D (rectangle X A C)| ≤ 2 * b * (rectangle X A C).ncard by
      rintro _ rfl
      exact hpeer s hs0 x (hsub x hx).1) (B.revealed s) (congrFun hRev s) _ _ hA hC hpeers_sub

end RealizedPeeling

private theorem unitLedger_path_eq_trace {σ : Signature.{v}} {U : Type u} {n g : ℕ}
    (p : Program σ n g) (I : Interpretation σ U) (lay : Layout (Compiler.Vertex (liveCirc p)))
    (x : Fin n → U) (hx : x ∈ (((unitLedger p I).network ()).branchingProgram lay).accepted)
    (s : ℕ) (hs : s ≤ Nat.card (Compiler.Vertex (liveCirc p))) :
    (((unitLedger p I).network ()).branchingProgram lay).path x s =
      ((unitLedger p I).network ()).frontierValues lay s (fun e => p.trace I x e.signal.val) := by
  set L := unitLedger p I
  obtain ⟨α, hα, hfv⟩ := (L.network ()).exists_satisfies_of_isAcceptingPath lay
    (((L.network ()).branchingProgram lay).isAcceptingPath_path hx)
  rw [hfv s (Nat.le_succ_of_le hs), Network.frontierValues_eq_iff]
  exact fun e _ => (Compiler.eq_trace hα e).trans (congrFun (L.run_eq_trace rfl) _)

private theorem ncard_realizedEdge_le_min {σ : Signature.{v}} {U : Type u} [Finite U] [Nonempty U]
    {n g : ℕ} (p : Program σ n g) (I : Interpretation σ U) (hfan : (liveCirc p).FanInAtMost 2)
    (lay : Layout (Compiler.Vertex (liveCirc p)))
    {s : ℕ} (hs : s < Nat.card (Compiler.Vertex (liveCirc p)))
    (hcomp : (liveNet p U).frontier lay s ∪ (liveNet p U).frontier lay (s + 1) ⊆
      (liveNet p U).touching ((liveNet p U).component (lay.symm ⟨s, hs⟩))) :
    ((((unitLedger p I).network ()).branchingProgram lay).edgeOf s ''
        (((unitLedger p I).network ()).branchingProgram lay).accepted).ncard ≤
      min (Nat.card U ^ (((liveNet p U).frontier lay s).ncard + 4))
        (Nat.card U ^ ((liveNet p U).readIn ((liveNet p U).component (lay.symm ⟨s, hs⟩))).ncard) :=
  by
  set L := unitLedger p I
  set B₀ := (L.network ()).branchingProgram lay
  set W := (liveNet p U).component (lay.symm ⟨s, hs⟩)
  refine le_min ?_ ?_
  · exact (ncard_le_ncard (t := B₀.edges s) (image_subset_iff.mpr fun _ hx =>
        B₀.edgeOf_mem_edges hx (Nat.lt_succ_of_lt hs)) (toFinite _)).trans <|
      ((L.network ()).ncard_edges_le lay hs).trans <| Nat.pow_le_pow_right Nat.card_pos <|
        Compiler.ncard_frontier_union_add_ncard_readAt_le
          (I.withConstants (L.readout ())) (fun _ => univ) le_rfl hfan lay hs
  · have hnewly_sub : B₀.newly s ⊆ (liveNet p U).readIn W := fun i hi =>
      ⟨lay.symm ⟨s, hs⟩, (liveNet p U).mem_component_self _,
        (L.network ()).revealedBy_succ_diff_subset lay hs hi⟩
    calc (B₀.edgeOf s '' B₀.accepted).ncard
        ≤ (((liveNet p U).readIn W).domRestrict '' B₀.accepted).ncard := by
          refine ncard_image_le_ncard_image_of_factorsThrough (toFinite _) fun x hx y hy hxy => ?_
          have hxx' := domRestrict_eq_domRestrict_iff.mp hxy
          have hfv (t : ℕ) (ht : t ≤ Nat.card (Compiler.Vertex (liveCirc p)))
              (hft : (liveNet p U).frontier lay t ⊆ (liveNet p U).touching W) :
              B₀.path x t = B₀.path y t := by
            rw [unitLedger_path_eq_trace p I lay x hx t ht,
              unitLedger_path_eq_trace p I lay y hy t ht, Network.frontierValues_eq_iff]
            intro e he
            have h := L.run_eq_of_eqOn_readIn () ((liveNet p U).edgeCut_component _) hxx' (hft he)
            rwa [L.run_eq_trace rfl, L.run_eq_trace rfl] at h
          exact Prod.ext (hfv s hs.le (subset_union_left.trans hcomp))
            (Prod.ext (domRestrict_eq_domRestrict_iff.mpr (hxx'.mono hnewly_sub))
              (hfv (s + 1) hs (subset_union_right.trans hcomp)))
      _ ≤ Nat.card (((liveNet p U).readIn W) → U) := ncard_le_card _
      _ = Nat.card U ^ ((liveNet p U).readIn W).ncard := by rw [Nat.card_fun, Nat.card_coe_set_eq]

private theorem step_exponent_le {A ε₀ η μ C : ℝ} (hA : 0 < A) (hε₀ : 0 ≤ ε₀) (hη : 0 < η)
    (hηB : η * (8 * (1 + 1 / A) + 3) = A * ε₀ / 8) (hμ : 4 * (1 + A) * μ = A * ε₀)
    {n se V f ρ nW : ℕ} (hsize : (se : ℝ) ≤ (1 + 1 / A - ε₀) * n) (hV : V ≤ 7 * se + 3 * n)
    (hf : (f : ℝ) ≤ (A + η) * ρ + η * V + C) (hρ : ρ + nW ≤ se + 1) :
    min ((f : ℝ) + 4) nW ≤ (1 - 3 * μ) * n + (|C| + A + η + 4) := by
  have hρ' : (ρ : ℝ) + nW ≤ se + 1 := by exact_mod_cast hρ
  have hV' : (V : ℝ) ≤ 7 * se + 3 * n := by exact_mod_cast hV
  have hAse : A * se ≤ (A + 1 - A * ε₀) * n := by
    have := mul_le_mul_of_nonneg_left hsize hA.le
    rwa [show A * ((1 + 1 / A - ε₀) * n) = (A + 1 - A * ε₀) * n by field_simp] at this
  have hn := Nat.cast_nonneg (α := ℝ) n
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 1 + A)
  linarith [min_le_left ((f : ℝ) + 4) nW,
    mul_le_mul_of_nonneg_left (min_le_right ((f : ℝ) + 4) nW) hA.le,
    mul_le_mul_of_nonneg_left (by linarith : (ρ : ℝ) ≤ se + 1 - nW) (by positivity : 0 ≤ A + η),
    mul_le_mul_of_nonneg_left hV' hη.le, mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) nW),
    mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hε₀ hn] : (se : ℝ) ≤ (1 + 1 / A) * n)
      hη.le, congrArg (· * (n : ℝ)) hηB, congrArg (· * (n : ℝ)) hμ,
    mul_nonneg (mul_nonneg hA.le hε₀) hn, le_abs_self C,
    mul_nonneg hA.le (by positivity : (0 : ℝ) ≤ |C| + A + η + 4)]

private theorem realizedSize_liveBranchingProgram_le {σ : Signature.{v}} {U : Type u} [Finite U]
    [Nontrivial U] {A ε₀ η μ C : ℝ} (hA : 0 < A) (hε₀ : 0 ≤ ε₀) (hη : 0 < η)
    (hηB : η * (8 * (1 + 1 / A) + 3) = A * ε₀ / 8) (hμ : 4 * (1 + A) * μ = A * ε₀)
    (hμ_le : μ ≤ 1 / 4) {n g : ℕ} (p : Program σ n g) (I : Interpretation σ U)
    (hfan : p.FanInAtMost 2) (hsize : (p.innerGates.card : ℝ) ≤ (1 + 1 / A - ε₀) * n)
    (lay : Layout (Compiler.Vertex (liveCirc p)))
    (hlay : ∀ t (ht : t < Nat.card (Compiler.Vertex (liveCirc p))), ∀ s, t ≤ s → s ≤ t + 1 →
      (Compiler.graph (liveCirc p)).frontier lay s ⊆
        (Compiler.graph (liveCirc p)).touching
          ((Compiler.graph (liveCirc p)).component (lay.symm ⟨t, ht⟩)) ∧
      (((Compiler.graph (liveCirc p)).frontier lay s).ncard : ℝ) ≤
        (A + η) * (Compiler.graph (liveCirc p)).connectedRankOn
          ((Compiler.graph (liveCirc p)).component (lay.symm ⟨t, ht⟩)) +
        η * Nat.card (Compiler.Vertex (liveCirc p)) + C) :
    (realizedSize (((unitLedger p I).network ()).branchingProgram lay) : ℝ) ≤
      ((8 * (1 + 1 / A) + 3) * n + 1) *
        (Nat.card U : ℝ) ^ ((1 - 3 * μ) * n + (|C| + A + η + 4)) := by
  set L := unitLedger p I
  set B₀ := (L.network ()).branchingProgram lay
  set V := Nat.card (Compiler.Vertex (liveCirc p))
  have hq1 : 1 < Nat.card U := Finite.one_lt_card
  have hq1' : (1 : ℝ) < Nat.card U := by exact_mod_cast hq1
  have hV : (V : ℝ) + 1 ≤ (8 * (1 + 1 / A) + 3) * n + 1 := by
    cast_linarith only [card_vertex_liveCircuit_le hfan, hsize,
      mul_nonneg hε₀ (Nat.cast_nonneg (α := ℝ) n), show (0 : ℝ) ≤ (1 + 1 / A) * n by positivity]
  rw [realizedSize, show B₀.length = V + 1 from rfl, Nat.cast_sum]
  refine ((Finset.sum_le_card_nsmul _ _
      ((Nat.card U : ℝ) ^ ((1 - 3 * μ) * n + (|C| + A + η + 4))) fun s hs => ?_).trans_eq
      (by simp)).trans (mul_le_mul_of_nonneg_right hV (by positivity))
  rcases (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)).lt_or_eq with hs | rfl
  · refine ((Nat.cast_le.mpr (ncard_realizedEdge_le_min p I (fanInAtMost_liveCircuit hfan) lay hs
        (union_subset (hlay s hs s le_rfl (by omega)).1
          (hlay s hs (s + 1) (by omega) le_rfl).1))).trans_eq
      (by rw [← (pow_right_mono₀ hq1.le).map_min, Nat.cast_pow, ← Real.rpow_natCast])).trans <|
      Real.rpow_le_rpow_of_exponent_le hq1'.le <| by
        push_cast
        exact step_exponent_le hA hε₀ hη hηB hμ hsize (card_vertex_liveCircuit_le hfan)
          (hlay s hs s le_rfl (by omega)).2 (connectedRankOn_component_add_ncard_readIn_le I hfan _)
  · refine (Nat.cast_le_one.mpr <| (ncard_le_ncard (t := B₀.edges V)
      (image_subset_iff.mpr fun _ hx => B₀.edgeOf_mem_edges hx V.lt_succ_self) (toFinite _)).trans
      (((L.network ()).ncard_edges_last_le lay).trans_eq <| by
        rw [show (L.network ()).read = univ from read_liveNetwork (U := U), compl_univ,
          ncard_empty, pow_zero])).trans
      (Real.one_le_rpow hq1'.le (by
        linarith [mul_le_mul_of_nonneg_right hμ_le (Nat.cast_nonneg (α := ℝ) n), abs_nonneg C]))

private theorem agreement_thresholdTop_le_of_layout {σ : Signature.{v}} {U : Type u} [Finite U]
    [Nontrivial U] {n g t K : ℕ} {b : ℝ} {S : Set (Fin n → U)}
    (hS : HalfspaceCombBias t S K b) (hK2 : 2 ≤ K) (hb : 0 ≤ b)
    (p : Program σ n g) (I : Interpretation σ U) (T : ThresholdTop U n g t)
    (lay : Layout (Compiler.Vertex (liveCirc p))) :
    agreement S {x | T.eval p I x = true} ≤ 1 / 2 + b +
      (((K - 1) ^ 2 * realizedSize (((unitLedger p I).network ()).branchingProgram lay) : ℕ) : ℝ) /
        Nat.card (Fin n → U) := by
  set B₀ := ((unitLedger p I).network ()).branchingProgram lay
  have hB₀_acc : B₀.accepted = univ := by
    simp [B₀, Network.accepted_branchingProgram, Compiler.accepted_network]
  set D : Set (Fin n → U) := {x | x ∈ S ↔ T.eval p I x = true}
  have hpeel := abs_signedCount_le_of_root_peers
    (((unitLedger p I).network ()).unambiguous_branchingProgram lay fun _ _ _ =>
      Compiler.satisfies_unique) (Nat.succ_pos _) D hb
    fun s hs x _ Aset Cset hAset hCset hrect_sub => by
      by_cases hsV : s ≤ Nat.card (Compiler.Vertex (liveCirc p))
      · obtain ⟨fcomb, hfcomb, hfeval⟩ := exists_isHalfspaceComb_on_cut T p I (lay.initial s)
          (fun e => p.trace I x e.val.signal.val)
        generalize hX : B₀.revealed s = X at Aset Cset hAset hCset hrect_sub ⊢
        obtain rfl : X = (liveNet p U).readIn (lay.initial s) := hX.symm.trans (ite_eq_left hsV)
        convert hS _ Aset Cset hAset hCset fcomb hfcomb using 2
        refine signedCount_congr fun y hy => ?_
        have hpath z := unitLedger_path_eq_trace p I lay z (hB₀_acc.symm ▸ mem_univ z) s hsV
        have hyx := (Network.frontierValues_eq_iff _ _).mp <|
          (hpath y).symm.trans ((hrect_sub hy).2.trans (hpath x))
        simp only [D, mem_ofPred_eq, hfeval y (funext fun e => hyx e.property)]
      · have hC1 : Cset.ncard ≤ 1 := (ncard_le_card Cset).trans_eq <| by
          rw [le_antisymm hs (Nat.succ_le_of_lt (not_le.mp hsV)), B₀.revealed_length, compl_univ,
            Nat.card_fun, Nat.card_coe_set_eq, ncard_empty, pow_zero]
        omega
  have hsc := signedCount_eq_two_mul D univ
  simp only [univ_inter, ncard_univ] at hsc
  rw [hB₀_acc, ncard_univ] at hpeel
  have hN : (0 : ℝ) < Nat.card (Fin n → U) := by exact_mod_cast Nat.card_pos
  rw [agreement, div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
  change (D.ncard : ℝ) ≤ _
  linarith [le_abs_self (signedCount D univ),
    Nat.cast_nonneg (α := ℝ) ((K - 1) ^ 2 * realizedSize B₀)]

private theorem eventually_agreement_thresholdTop_le_of_rate {A : ℝ} (hA : 0 < A)
    (hlayout : LayoutBound 3 A) {ε r : ℝ} (hε : 0 < ε)
    (hr : r < A * min ε (1 + 1 / A) / (4 * (1 + A))) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (K : ℕ → ℕ)
      (S : ∀ n, Set (Fin n → U)),
      (∀ᶠ n in atTop, Real.logb (Nat.card U) (max (K n) 2 : ℕ) ≤ r * n) →
      ∀ᶠ n in atTop, ∀ (t : ℕ) (b : ℝ), HalfspaceCombBias t (S n) (K n) b →
        ∀ (σ : Signature.{v}) (I : Interpretation σ U) (g : ℕ)
          (p : Program σ n g) (T : ThresholdTop U n g t),
          p.FanInAtMost 2 → (p.innerGates.card : ℝ) ≤ (1 + 1 / A - ε) * n →
            agreement (S n) {x | T.eval p I x = true} ≤ 1 / 2 + b + Real.exp (-(γ * n)) := by
  set ε₀ := min ε (1 + 1 / A)
  have hε₀ : 0 < ε₀ := lt_min hε (by positivity)
  set μ := A * ε₀ / (4 * (1 + A))
  have hμ_le : μ ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr <| by
    linarith [(mul_le_mul_of_nonneg_left (min_le_right ε (1 + 1 / A)) hA.le).trans_eq
      (by rw [mul_add, mul_one, mul_one_div_cancel hA.ne'])]
  refine ⟨μ * Real.log 2, by positivity, fun U _ _ K S hK => ?_⟩
  set q := Nat.card U
  have hq1 : 1 < q := Finite.one_lt_card
  have hq1' : (1 : ℝ) < q := by exact_mod_cast hq1
  set B : ℝ := 8 * (1 + 1 / A) + 3
  set η : ℝ := A * ε₀ / 8 / B
  have hη : 0 < η := by positivity
  obtain ⟨C, hC⟩ := hlayout.exists_layout_componentwise hη
  filter_upwards [hK, Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_le_mul
      (((isLittleO_log_affine (by positivity : (0 : ℝ) ≤ B) le_rfl).logb q).add
        (isLittleO_const_id_atTop (|C| + A + η + 4)).natCast_atTop)
      (mul_pos two_pos (sub_pos.mpr hr))] with n hKn herrn t b hbiasn σ I g p T hfan hsize
  have hn := Nat.cast_nonneg (α := ℝ) n
  replace hsize : (p.innerGates.card : ℝ) ≤ (1 + 1 / A - ε₀) * n :=
    hsize.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) _) hn)
  have hS : HalfspaceCombBias t (S n) (max (K n) 2) b := hbiasn.mono (le_max_left _ _)
  have hb : 0 ≤ b := hS.rectangleBias.nonneg <| le_pow_half_of_logb hq1 (by positivity) <| by
    rw [Nat.card_fin]
    linarith [mul_le_mul_of_nonneg_right hμ_le hn, abs_nonneg C,
      Real.logb_nonneg hq1' (le_add_of_nonneg_left (show (0 : ℝ) ≤ B * n by positivity))]
  obtain ⟨lay, hlay⟩ := hC _ _ _ Compiler.loopless
    (Compiler.maxDegreeLE le_rfl (fanInAtMost_liveCircuit hfan))
  refine (agreement_thresholdTop_le_of_layout hS (le_max_right _ _) hb p I T lay).trans
    (add_le_add le_rfl ?_)
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  refine (div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (show (((max (K n) 2 - 1 : ℕ) : ℝ)) ≤ (max (K n) 2 : ℕ) by exact_mod_cast Nat.sub_le _ 1) 2)
    (realizedSize_liveBranchingProgram_le hA hε₀.le hη (div_mul_cancel₀ _ (by positivity))
      (mul_div_cancel₀ _ (by positivity)) hμ_le p I hfan hsize lay hlay)
    (Nat.cast_nonneg _) (by positivity)) (by positivity)).trans <|
    div_pow_le_exp (q := q) (n := n) (μ := μ) (by exact_mod_cast hq1) (by positivity)
      (by positivity) <| by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
        (by positivity), Real.logb_pow, Nat.cast_ofNat, Real.logb_rpow (by positivity) hq1'.ne']
      dsimp only [q, μ, B] at hKn herrn ⊢
      linarith only [hKn, herrn]

/-- **Average-case lower bound for `ThresholdTop` under `LayoutBound 3 A`.** Fix `A > 0` with
`LayoutBound 3 A`. For every `ε > 0` there is `γ > 0` such that for every finite nontrivial
alphabet `U`, every `t : ℕ → ℕ`, `K : ℕ → ℕ` with `log K_n = o(n)`, `b : ℕ → ℝ`, and `S_n ⊆ U^n`
eventually satisfying `HalfspaceCombBias (t n) (S n) (K n) (b n)`, for all large `n`, every
program `p : Program σ n g` of fan-in at most `2` with `(p.innerGates.card : ℝ) ≤ (1 + 1/A - ε) n`
and every `T : ThresholdTop U n g (t n)` (with arbitrary unbounded real weights!) has
`agreement (S n) {x | T.eval p I x = true} ≤ 1 / 2 + b n + exp (-γ n)`. -/
theorem eventually_agreement_thresholdTop_le_of_layoutBound {A : ℝ} (hA : 0 < A)
    (hlayout : LayoutBound 3 A) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (t K : ℕ → ℕ) (b : ℕ → ℝ)
      (S : ∀ n, Set (Fin n → U)),
      (∀ᶠ n in atTop, HalfspaceCombBias (t n) (S n) (K n) (b n)) →
      (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)) →
      ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (g : ℕ)
        (p : Program σ n g) (T : ThresholdTop U n g (t n)),
        p.FanInAtMost 2 → (p.innerGates.card : ℝ) ≤ (1 + 1 / A - ε) * n →
          agreement (S n) {x | T.eval p I x = true} ≤ 1 / 2 + b n + Real.exp (-(γ * n)) := by
  let r := A * min ε (1 + 1 / A) / (4 * (1 + A)) / 2
  obtain ⟨γ, hγ, H⟩ := eventually_agreement_thresholdTop_le_of_rate.{u, v} hA hlayout hε
    (r := r) (half_lt_self (by positivity))
  refine ⟨γ, hγ, fun U _ _ t K b S hbias hK => ?_⟩
  filter_upwards [H U K S (Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_le_mul
    (isLittleO_logb_max_two hK (Nat.card U)) (by positivity : 0 < r)), hbias] with n hn hb
  exact hn (t n) (b n) hb

/-! ### Quartic witnesses at the matched-pair coefficient -/

private theorem eventually_logb_comparison_threshold {K : ℕ → ℕ}
    (hK : (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      logb (Nat.card Bool) (max (2 ^ (⌈543 / 10000 * ε * n⌉₊ + ⌈ε / 100000 * n⌉₊) *
        max (K n) 2) 2 : ℕ) ≤ 5432 / 100000 * ε * n := by
  have haux : (fun n : ℕ => logb 2 (max (K n) 2 : ℕ) + 2) =o[atTop] (fun n => (n : ℝ)) :=
    (isLittleO_logb_max_two hK 2).add (isLittleO_const_id_atTop _).natCast_atTop
  filter_upwards [Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_le_mul haux
    (by positivity : 0 < ε / 100000)] with n hn
  have h2 (k : ℕ) : 2 ≤ 2 ^ k * max (K n) 2 :=
    (le_max_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [max_eq_left (h2 _), Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, logb_mul (by positivity) (by positivity), logb_pow,
    logb_self_eq_one one_lt_two, mul_one, Nat.cast_add]
  linarith only [(Nat.ceil_lt_add_one (by positivity : 0 ≤ 543 / 10000 * ε * n)).le,
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ ε / 100000 * n)).le, hn]

/-- **Quartic witnesses against linearly many real thresholds.** For each fixed
`0 < β < 1/2`, a single nonuniform family of degree-at-most-four polynomials over the binary
field has agreement at most `1/2 + (n+1)^(-β) + exp (-γ n)` with every Boolean combination
of up to `ε n / 37` threshold units reading the wires of a fan-in-two program with at most
`(1277773 / 277773 - ε) n` inner gates. The family is independent of `ε` and of the number
of threshold units. -/
theorem exists_quartic_agreement_thresholdTop_le {β : ℝ} (hβ0 : 0 < β) (hβ_half : β < 1 / 2) :
    ∃ f : ∀ n, (Fin n → Bool) → ZMod 2,
      (∀ n, f n ∈ BitString.lowDegree (ZMod 2) (Fin n) 4) ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ γ > 0, ∀ᶠ n : ℕ in atTop, ∀ (t : ℕ), (t : ℝ) ≤ ε * n / 37 →
        ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (g : ℕ)
          (p : Program σ n g) (T : ThresholdTop Bool n g t),
          p.FanInAtMost 2 → (p.innerGates.card : ℝ) ≤ (1277773 / 277773 - ε) * n →
            agreement {x | f n x = 1} {x | T.eval p I x = true} ≤
              1 / 2 + ((n : ℝ) + 1) ^ (-β) + exp (-(γ * n)) := by
  obtain ⟨f, K, hf_deg, hbias, hlogK⟩ :=
    exists_lowDegree_rectangleBias_family (p := 2) le_rfl hβ0 (by cast_linarith)
  refine ⟨f, by simpa using hf_deg, fun {ε} hε => ?_⟩
  by_cases hε_big : 1277773 / 277773 < ε
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn t _ σ I g p T _ hsize
    cast_nlinarith [hn]
  push Not at hε_big
  let d (n : ℕ) := ⌈543 / 10000 * ε * n⌉₊
  let e (n : ℕ) := ⌈ε / 100000 * n⌉₊
  let K' (n : ℕ) := 2 ^ (d n + e n) * max (K n) 2
  have hcoef := Gaussian.PairBound.one_add_inv_two_mul_pairBoundCoefficient
  have hr : 5432 / 100000 * ε <
      2 * Gaussian.PairBound.pairBoundCoefficient *
        min ε (1 + 1 / (2 * Gaussian.PairBound.pairBoundCoefficient)) /
      (4 * (1 + 2 * Gaussian.PairBound.pairBoundCoefficient)) := by
    rw [hcoef, min_eq_left hε_big]
    norm_num [Gaussian.PairBound.pairBoundCoefficient]
    linarith
  obtain ⟨δ, hδ, H⟩ := eventually_agreement_thresholdTop_le_of_rate.{0, v}
    (mul_pos two_pos Gaussian.PairBound.pairBoundCoefficient_pos) layoutBound_pairBound hε hr
  rw [hcoef] at H
  let γ₀ := min δ (min (ε / 2000000) (Real.log 2 * (ε / 100000)))
  have hγ₀ : 0 < γ₀ := lt_min hδ (lt_min (by positivity) (by positivity))
  refine ⟨γ₀ / 2, half_pos hγ₀, ?_⟩
  filter_upwards [H Bool K' (fun n => {x | f n x = 1})
      (eventually_logb_comparison_threshold hlogK hε),
    eventually_ge_atTop 1, eventually_const_le_mul (Real.log 3) (half_pos hγ₀)]
    with n hn hn1 hlog3 t ht σ I g p T hfan hsize
  have hn₀ := Nat.cast_nonneg (α := ℝ) n
  have hd : 543 / 10000 * ε * n ≤ (d n : ℝ) := Nat.le_ceil _
  have hd_pos : 0 < d n :=
    Nat.ceil_pos.mpr (mul_pos (mul_pos (by norm_num) hε) (Nat.cast_pos.mpr hn1))
  have hB := ((hbias n).mono (le_max_left (K n) 2)).halfspaceCombBias (by positivity) (K' := K' n)
    (Nat.mul_pos (by positivity) (by positivity)) hd_pos
    (by exact_mod_cast (by linarith : (2 * t : ℝ) ≤ d n))
  have h := hn t _ hB σ I g p T hfan hsize
  have hδ' : exp (-(δ * n)) ≤ exp (-(γ₀ * n)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hn₀))
  have htail : exp (-(((d n : ℝ) - 2 * t) ^ 2 / (2 * d n))) ≤ exp (-(γ₀ * n)) := by
    rw [exp_le_exp]
    have hquad : -(((d n : ℝ) - 2 * t) ^ 2 / (2 * d n)) ≤
        2 * (1 / 200) * t - (1 / 200 - (1 / 200) ^ 2 / 2) * d n := by
      rw [neg_le, le_div_iff₀ (mul_pos two_pos (Nat.cast_pos.mpr hd_pos))]
      nlinarith [sq_nonneg ((d n : ℝ) - 2 * t - (1 / 200 : ℝ) * d n)]
    linarith only [hquad, hd, ht, mul_nonneg hε.le hn₀, mul_le_mul_of_nonneg_right
      (show γ₀ ≤ ε / 2000000 from (min_le_right _ _).trans (min_le_left _ _)) hn₀]
  have hshort : (2 : ℝ) ^ d n * (max (K n) 2 : ℕ) / K' n ≤ exp (-(γ₀ * n)) := by
    have he : ε / 100000 * n ≤ (e n : ℝ) := Nat.le_ceil _
    have hγ' : γ₀ ≤ Real.log 2 * (ε / 100000) := (min_le_right _ _).trans (min_le_right _ _)
    real_log [K', he, hγ', hn₀]
  have h3exp : 3 * exp (-(γ₀ * n)) ≤ exp (-(γ₀ / 2 * n)) := by real_log [hlog3]
  linarith only [h, htail, hshort, hδ', h3exp, exp_pos (-(γ₀ * n))]

/-! ### Unconditional median-switched average-case bounds (`4.575972 n`) -/

/-- **Median-switched average-case bound for `ThresholdTop` (`4.575972 n`).** Below
`(L₃ - ε) n` inner gates, where `L₃ = 1 + 2π / (3 arccos (5 / 6)) ≈ 4.575972`, every fan-in-two
program topped with `t_n` arbitrary-real-weight linear threshold units agrees with any
`HalfspaceCombBias` target `S_n` on at most `1/2 + b_n + exp (-γ n)` of the inputs. -/
theorem eventually_agreement_thresholdTop_le_switched {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (t K : ℕ → ℕ) (b : ℕ → ℝ)
      (S : ∀ n, Set (Fin n → U)),
      (∀ᶠ n in atTop, HalfspaceCombBias (t n) (S n) (K n) (b n)) →
      (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)) →
      ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (g : ℕ)
        (p : Program σ n g) (T : ThresholdTop U n g (t n)),
        p.FanInAtMost 2 →
        (p.innerGates.card : ℝ) ≤ (1 + 2 * π / (3 * arccos (5 / 6)) - ε) * n →
          agreement (S n) {x | T.eval p I x = true} ≤ 1 / 2 + b n + Real.exp (-(γ * n)) := by
  have h := eventually_agreement_thresholdTop_le_of_layoutBound.{u, v}
    (mul_pos two_pos Switched.switchedCoefficient_pos) layoutBound_switched hε
  rwa [Switched.one_add_inv_two_mul_switchedCoefficient] at h

/-- **Rational `(4.57597 - ε) n` average-case bound for `ThresholdTop`.** -/
theorem eventually_agreement_thresholdTop_le_457597 {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (t K : ℕ → ℕ) (b : ℕ → ℝ)
      (S : ∀ n, Set (Fin n → U)),
      (∀ᶠ n in atTop, HalfspaceCombBias (t n) (S n) (K n) (b n)) →
      (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)) →
      ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (g : ℕ)
        (p : Program σ n g) (T : ThresholdTop U n g (t n)),
        p.FanInAtMost 2 → (p.innerGates.card : ℝ) ≤ (457597 / 100000 - ε) * n →
          agreement (S n) {x | T.eval p I x = true} ≤ 1 / 2 + b n + Real.exp (-(γ * n)) := by
  obtain ⟨γ, hγ, H⟩ := eventually_agreement_thresholdTop_le_switched.{u, v} hε
  refine ⟨γ, hγ, fun U _ _ t K b S hbias hK => ?_⟩
  filter_upwards [H U t K b S hbias hK] with n hn σ I g p T hfan hsize
  exact hn σ I g p T hfan (hsize.trans (mul_le_mul_of_nonneg_right
    (by linarith [Switched.circuitCoefficient_ge_457597]) (Nat.cast_nonneg n)))

end Cslib.Circuits.Frontier
