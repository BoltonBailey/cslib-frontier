/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.ODE.DescriptorIndex
public import CslibFrontier.Languages.Electrical.NetlistParameterBox
import CslibFrontier.Languages.Electrical.NetlistBoxCompleteness
import CslibFrontier.Languages.Electrical.NetlistBoxCriterion

/-!
# Which declarations have a certificate over their parameters

`Cslib.Electrical.Text.ParameterBoxCert` certifies that a circuit is stable for all admitted values
of the parameters of a tolerance declaration. This module states when such a certificate exists.

A parameter `i` with the value `θ i` gives the element that it sets the value `k * θ i`, with the
coefficient `k` of the declaration (`Text.ToleranceDecl.realValue`). For a well-formed netlist, a
certificate is accepted **if and only if** (`Text.ParameterBoxCert.exists_check_iff`)

1. the range of every parameter has `lo ≤ hi`;
2. every declared branch is a resistor, capacitor or inductor whose values over the range of its
   parameter are positive; and
3. for all real parameter values in the ranges the modified nodal equations with these element
   values are stable from every differential state
   (`Cslib.ForMathlib.DescriptorSystem.IsStableFromEveryState`).

For `Text.NetlistBoxCert` the corresponding criterion (`Text.NetlistBoxCert.exists_check_iff`) asks
for stability at all values of the **elements** in their ranges, each on its own. If every parameter
sets one element, the second and the third condition are the same there. If a parameter sets
several, the third condition here is weaker.

## The argument

Every leaf is a certificate for the ranges of the elements over a part of the parameter box, so a
certificate proves stability there. Conversely, the element values that the parameters give form a
compact set, and stability is open with one radius for a compact set
(`ValueRangeCert.exists_forall_abs_sub_lt_isStableWith`). Over a small enough part of the parameter
box all element values in their ranges, independent ones included, are within this radius, so the
criterion for `ValueRangeCert` gives a certificate for the leaf. The reduction is that of the
instance at the lower ends of the ranges; it exists because this instance is stable.

## Limits

* There is no bound on the number of leaves, and none is computed.
* The third condition is about all real parameter values, not only the rational ones of an instance.
* Parameters cannot set sources or controlled sources.

## Main results

* `Cslib.Electrical.Text.ParameterBoxCert.exists_check_iff`: the criterion.
-/

public section

open Set Cslib.LinearAlgebra
open Cslib.LinearAlgebra.BoxGain (BoxTree)
open Cslib.ForMathlib.DescriptorSystem (IsStableFromEveryState)

namespace Cslib.Electrical

namespace Text

namespace ToleranceDecl

variable {D : ToleranceDecl} {P : ParsedNetlist}

private theorem continuous_realValue : Continuous (D.realValue P) := by
  refine continuous_pi fun b => ?_
  unfold realValue
  cases P.branchNames[b]?.bind D.setterOf with
  | none => exact continuous_const
  | some s => exact continuous_const.mul (continuous_apply s.index)

end ToleranceDecl

namespace ParameterBoxCert

variable {cert : ParameterBoxCert} {D : ToleranceDecl} {P : ParsedNetlist}

/-- One positive `ε` keeps the multiples by finitely many factors small. -/
private theorem exists_rat_pos_forall_mul_lt {α : Type*} (l : List α) (f : α → ℚ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε : ℚ, 0 < ε ∧ ∀ x ∈ l, |(f x : ℝ)| * ε < δ := by
  have h0 : ∀ y ∈ l.map fun x => |(f x : ℝ)|, 0 ≤ y := by simp
  have hS := List.sum_nonneg h0
  obtain ⟨ε, hε, h⟩ := exists_rat_btwn
    (show 0 < δ / ((l.map fun x => |(f x : ℝ)|).sum + 1) by positivity)
  rw [lt_div_iff₀ (by positivity)] at h
  refine ⟨ε, Rat.cast_pos.1 hε, fun x hx => ?_⟩
  have := List.single_le_sum h0 _ (List.mem_map_of_mem hx)
  nlinarith

/-- A tree over the parameters exists for a reduction, if the circuit is stable for all real
parameter values: near one of them the values of the elements are near those of a stable circuit. -/
private theorem exists_tree {cert : ValueRangeCert} {c : Netlist}
    (hr : cert.checkReduction c (D.valueRanges P) = true) (hbox : D.lowerEnd ≤ D.upperEnd)
    (hs : ∀ θ, D.AdmitsReal θ → ∃ M α : ℝ, 0 < α ∧ IsStableFromEveryState
      (c.mnaWithValues ((D.valueRanges P).map (·.branch)) (D.realValue P θ)) M α) :
    ∃ t : BoxTree (BoxTree BoxLyapunovCert),
      t.check (checkLeaf cert.dec cert.real D P c) D.lowerEnd D.upperEnd = true := by
  obtain ⟨-, hrs, -⟩ := ValueRangeCert.checkReduction_iff.1 hr
  have hval : ∀ θ, D.AdmitsReal θ → ∀ r ∈ D.valueRanges P, 0 < D.realValue P θ r.branch :=
    fun θ hθ r hr => (Rat.cast_pos.2 (hrs.2 r hr).2.2.1).trans_le (ToleranceDecl.realValue_mem hθ
      (by rwa [ToleranceDecl.onBox_lowerEnd_upperEnd])).1
  -- one radius for all parameter values
  obtain ⟨δ, hδ, hopen⟩ := ValueRangeCert.exists_forall_abs_sub_lt_isStableWith hr
    ((isCompact_Icc (a := fun i => (D.lowerEnd i : ℝ)) (b := fun i => (D.upperEnd i : ℝ))).image
      (ToleranceDecl.continuous_realValue (D := D) (P := P))) (by
      rintro _ ⟨θ, hθ, rfl⟩
      obtain ⟨M, α, hα, H⟩ := hs θ fun i _ => ⟨hθ.1 i, hθ.2 i⟩
      exact ⟨M, α, hα, (ValueRangeCert.isStableWith_iff hr fun r hr =>
        (hval θ (fun i _ => ⟨hθ.1 i, hθ.2 i⟩) r hr).ne').2 H⟩)
  obtain ⟨ε, hε, hεδ⟩ := exists_rat_pos_forall_mul_lt (D.valueRanges P)
    (fun r => (P.branchNames[r.branch]?.bind D.setterOf).elim 0 (·.coeff)) hδ
  refine BoxTree.exists_check (m := D.length) hε hbox fun a b ha hab hb hw => ?_
  have hpos : ∀ r ∈ (D.onBox a b).valueRanges P, 0 < r.lo := fun ⟨i, _, _⟩ hr => by
    obtain ⟨hb', s, hs, hlo, -⟩ := ToleranceDecl.mem_valueRanges_onBox.1 hr
    dsimp only at hb' hs
    have h0 := (hrs.2 _ ((ToleranceDecl.mem_valueRanges (r := ⟨i, _, _⟩)).2
      ⟨hb', s, hs, rfl, rfl⟩)).2.2.1
    have hmem := fun x (hx : x ∈ Icc (D.lowerEnd s.index) (D.upperEnd s.index)) =>
      h0.trans_le ((image_const_mul_uIcc s.coeff _ _).subset
        (mem_image_of_mem _ (Icc_subset_uIcc hx))).1
    exact (lt_min (hmem _ ⟨ha _, (hab _).trans (hb _)⟩)
      (hmem _ ⟨(ha _).trans (hab _), hb _⟩)).trans_eq hlo.symm
  have hr' := checkReduction_onBox hr hpos
  obtain ⟨t, ht⟩ := (ValueRangeCert.exists_check_iff hr').2 fun w hw' => by
    rw [ToleranceDecl.map_branch_valueRanges_onBox]
    refine hopen _ (mem_image_of_mem _ (x := fun i => (a i : ℝ)) ?_) w fun ⟨i, _, _⟩ hr => ?_
    · exact ⟨fun i => Rat.cast_le.2 (ha i), fun i => Rat.cast_le.2 ((hab i).trans (hb i))⟩
    · obtain ⟨hb', s, hs, -⟩ := ToleranceDecl.mem_valueRanges.1 hr
      dsimp only at hb' hs
      obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.1 hs
      have h1 := hw' _ ((ToleranceDecl.mem_valueRanges_onBox (r := ⟨i, _, _⟩)).2
        ⟨hb', s, hs, rfl, rfl⟩)
      push_cast at h1
      have h2 := abs_sub_left_of_mem_uIcc h1
      have h3 := hεδ _ hr
      have h4 := hw _ (ToleranceDecl.lt_length_of_setterOf hn)
      rw [hs, Option.elim_some] at h3
      rw [ToleranceDecl.realValue, hs]
      refine (h2.trans ?_).trans_lt h3
      rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 (Rat.cast_le.2 (hab _)))]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h4.le) (abs_nonneg _)
  refine ⟨t, ?_⟩
  rw [ValueRangeCert.check, Bool.and_eq_true] at ht
  rw [checkLeaf, Bool.and_eq_true]
  exact ⟨by simpa using hpos, ht.2⟩

/-- **When a certificate exists.** For a well-formed netlist, some certificate over the parameters
is accepted if and only if

1. the range of every parameter has `lo ≤ hi`;
2. every declared branch is a resistor, capacitor or inductor whose values over the range of its
   parameter are positive; and
3. for **all real parameter values** in the declared ranges the modified nodal equations with the
   values that they give are stable from every differential state. -/
theorem exists_check_iff (hP : P.netlist.check = true) :
    (∃ cert : ParameterBoxCert, cert.check D P = true) ↔
      (∀ t ∈ D, t.lo ≤ t.hi) ∧
      (∀ r ∈ D.valueRanges P, (P.netlist.branch r.branch).elem.value?.isSome ∧ 0 < r.lo) ∧
      ∀ θ, D.AdmitsReal θ → ∃ M α : ℝ, 0 < α ∧ IsStableFromEveryState
        (P.netlist.mnaWithValues ((D.valueRanges P).map (·.branch)) (D.realValue P θ)) M α := by
  constructor
  · rintro ⟨cert, h⟩
    obtain ⟨M, α, hα, H⟩ := exists_stable_of_check_real h
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    have hrs := (ValueRangeCert.checkReduction_iff.1 h.1.2).2.1.2
    exact ⟨h.1.1, fun r hr => ⟨ToleranceDecl.isSome_value?_of_substitute
      (hrs r hr).2.1, (hrs r hr).2.2.1⟩,
      fun θ hθ => ⟨M, α, hα, H θ hθ⟩⟩
  · rintro ⟨hlo, hrs, hs⟩
    have hbox : D.lowerEnd ≤ D.upperEnd := fun i => by
      by_cases hi : i < D.length
      · simpa [ToleranceDecl.lowerEnd, ToleranceDecl.upperEnd, List.getD_eq_getElem?_getD, hi]
          using hlo _ (List.getElem_mem hi)
      · simp [ToleranceDecl.lowerEnd, ToleranceDecl.upperEnd, List.getD_eq_getElem?_getD,
          not_lt.1 hi]
    -- the centre: all parameters at their `lo`
    obtain ⟨hc, hrs', hval⟩ := ToleranceDecl.substitute_lo hP hrs
    have hvar := ToleranceDecl.variesTo_netlist D P (D.map (·.lo)) fun r hr => (hrs r hr).1
    have hs' := fun θ hθ => (hs θ hθ).imp fun M h => h.imp fun α h =>
      And.intro h.1 ((hvar.isStableFromEveryState_iff
        (List.forall_mem_map.2 fun r hr => (hrs r hr).1) (D.realValue P θ)).2 h.2)
    obtain ⟨_, _, -, H⟩ := hs' (fun i => D.lowerEnd i) fun i _ =>
      ⟨le_rfl, Rat.cast_le.2 (hbox i)⟩
    have hvalue : ∀ b ∈ (D.valueRanges P).map (·.branch), D.realValue P (fun i => D.lowerEnd i) b =
        (D.substitute (D.map (·.lo)) P).netlist.value b := List.forall_mem_map.2 fun r hr => by
      obtain ⟨-, s, hs, -⟩ := ToleranceDecl.mem_valueRanges.1 hr
      obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.1 hs
      rw [(hval r hr).1, ToleranceDecl.bind_valueOf, ToleranceDecl.realValue, hs]
      simp [ToleranceDecl.lowerEnd, List.getD_eq_getElem?_getD,
        ToleranceDecl.lt_length_of_setterOf hn]
    rw [Netlist.mnaWithValues_congr hvalue, Netlist.mnaWithValues_value] at H
    obtain ⟨cert, hr⟩ := ValueRangeCert.exists_checkReduction hc hrs' H.hasIndexLEOne
    obtain ⟨t, ht⟩ := exists_tree hr hbox hs'
    refine ⟨⟨D.map (·.lo), cert.dec, cert.real, t⟩, ?_⟩
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨⟨hlo, hr⟩, ht⟩

end ParameterBoxCert

end Text

end Cslib.Electrical
