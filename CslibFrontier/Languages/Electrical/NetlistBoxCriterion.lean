/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.ODE.DescriptorIndex
public import CslibFrontier.Languages.Electrical.NetlistBoxStability
import CslibFrontier.Algorithms.LinearAlgebra.SparseDescriptorCompleteness
import CslibFrontier.Languages.Electrical.NetlistBoxCompleteness

/-!
# Which circuits have a box certificate

`Cslib.Electrical.Text.NetlistBoxCert` certifies that a circuit is exponentially stable for all
values of some resistors, capacitors and inductors in given ranges. This module states exactly when
such a certificate exists, in terms of the circuit alone. For a well-formed netlist
(`Text.NetlistBoxCert.exists_check_iff`), **a certificate is accepted for some choice of its data if
and only if**

1. every declared branch is a resistor, a capacitor or an inductor, and its range is positive; and
2. for all real values in the ranges, the modified nodal equations are stable from every
   differential state (`Cslib.ForMathlib.DescriptorSystem.IsStableFromEveryState`): they have an
   equilibrium, every solution converges to it exponentially, and every value of `E z`, that is, of
   the charges and fluxes that node potentials and branch currents can express, starts a solution.

So the method is complete: a box without a certificate has an element of the wrong kind, a range
that is not positive, or values at which the circuit is not stable in this sense.

## Why no condition on the index appears

A certificate contains a reduction of one instance, the centre, and this exists exactly when the
equations of the centre have index at most one
(`Cslib.ForMathlib.DescriptorSystem.HasIndexLEOne`). For a centre in the box this follows from the
second condition: stability from every differential state implies index at most one
(`IsStableFromEveryState.hasIndexLEOne`). The certificate of a tolerance declaration chooses its
centre, for example all parameters at their lower ends.

`ValueRangeCert.check` takes the netlist itself as the centre. Its values need not lie in the
ranges, and stability in the box says nothing about them, so there the index of the centre is a
condition of its own (`ValueRangeCert.exists_check_iff_isStable`), which is dropped if the centre
lies in the box (`ValueRangeCert.exists_check_iff_of_value_mem`).

## Limits

* **Shared parameters.** The box is the product of the ranges of the declared branches. If each
  parameter sets one element, its points are the real parameter values. If a parameter sets several,
  the box also contains circuits in which these elements have unrelated values. Then the second
  condition asks for more than stability at all parameter values, and a declaration may have only
  stable instances and no certificate.
* **Real values.** The second condition is about all real values, not only the rational ones that an
  instance of a declaration can have.
* **Swapped ends.** The values of a parameter with `lo > hi` are read as the range between the two
  ends, although such a declaration admits no instance.
* There is no bound on the size of the certificate, and none is computed.

## Main results

* `Cslib.Electrical.Text.NetlistBoxCert.exists_check_iff`: the criterion for a tolerance
  declaration.
* `Cslib.Electrical.ValueRangeCert.exists_check_iff_isStable`,
  `Cslib.Electrical.ValueRangeCert.exists_check_iff_of_value_mem`: the criterion for a netlist as
  the centre.
* `Cslib.Electrical.ValueRangeCert.exists_checkReduction`: every centre of index at most one has an
  accepted reduction.
* `Cslib.Electrical.ValueRangeCert.isStableWith_iff`: the differential states of a reduction are
  those of the circuit.
-/

public section

open Set Matrix Cslib.LinearAlgebra
open Cslib.ForMathlib.DescriptorSystem

namespace Cslib.Electrical

namespace Netlist

variable {c : Netlist} {rs : List ValueRange}

/-- **The ranges are ranges of values of `c`**: they belong to different branches of `c` with a
resistor, capacitor or inductor, and are nonempty with positive lower ends. -/
@[expose] def ValidRanges (c : Netlist) (rs : List ValueRange) : Prop :=
  (rs.map (·.branch)).Nodup ∧ ∀ r ∈ rs, r.branch < c.branches.length ∧
    (c.branch r.branch).elem.value?.isSome ∧ 0 < r.lo ∧ r.lo ≤ r.hi

/-- The equations with real values, and so their stability, do not depend on the rational values
that they replace. -/
private theorem VariesTo.isStableFromEveryState_iff {w : ℕ → ℚ} {c' : Netlist}
    (h : c.VariesTo rs w c')
    (hrs : ∀ b ∈ rs.map (·.branch), (c.branch b).elem.value?.isSome) (v : ℕ → ℝ) {M α : ℝ} :
    IsStableFromEveryState (c'.mnaWithValues (rs.map (·.branch)) v) M α ↔
      IsStableFromEveryState (c.mnaWithValues (rs.map (·.branch)) v) M α := by
  have key : ∀ (N q : ℕ) (T : DescriptorSystem (Fin N) (Fin q)), N = c.size → q = c.inputs →
      (∀ r j, T.E r j = c.eEntryWithValues (rs.map (·.branch)) v r j) →
      (∀ r j, T.F r j = c.fEntryWithValues (rs.map (·.branch)) v r j) →
      (∀ r j, T.G r j = c.gEntry r j) → (∀ r, T.b r = c.bEntry r) →
      (IsStableFromEveryState T M α ↔
        IsStableFromEveryState (c.mnaWithValues (rs.map (·.branch)) v) M α) := by
    rintro _ _ ⟨E, F, G, b⟩ rfl rfl hE hF hG hb
    obtain rfl : E = _ := Matrix.ext hE
    obtain rfl : F = _ := Matrix.ext hF
    obtain rfl : G = c.mna.G := Matrix.ext fun r j => (hG r j).trans (G_apply r j).symm
    obtain rfl : b = c.mna.b := funext fun r => (hb r).trans (b_apply r).symm
    rfl
  have hN : c'.size = c.size := by simp only [size, h.nodes, h.length]
  have hent := fun {r : ℕ} (hr : r < c.size) => h.entries hrs hr
  have hel : ∀ b < c.branches.length, b ∈ rs.map (·.branch) →
      c'.branch b = { c.branch b with elem := (c.branch b).elem.withValue (w b) } :=
    fun b hb hm => by rw [h.branch b hb, ite_eq_left hm]
  refine key _ _ _ hN h.inputs (fun r j => ?_) (fun r j => ?_)
    (fun r j => (G_apply r j).trans (by rw [(hent (r.is_lt.trans_eq hN)).2.2.1 j]))
    fun r => (b_apply r).trans (by rw [(hent (r.is_lt.trans_eq hN)).2.2.2])
  · have hr := r.is_lt.trans_eq hN
    have he := (hent hr).1 j
    by_cases hl : c.nodes ≤ r ∧ (r : ℕ) - c.nodes ∈ rs.map (·.branch)
    · have hv := hrs _ hl.2
      have hb := hel _ (by simp only [size] at hr; omega) hl.2
      clear he hent hel key
      simp only [mnaWithValues, of_apply, eEntryWithValues, eEntry, valueRow, h.nodes, hb, hl,
        true_and, not_lt.2 hl.1, ↓reduceIte]
      cases he : (c.branch (r - c.nodes)).elem <;>
        simp_all only [Element.withValue, Element.value?, Element.stamp, Element.isReactive,
          Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero_mul,
          Rat.cast_zero, add_zero]
    · simp only [mnaWithValues, of_apply, eEntryWithValues, h.nodes, ← and_assoc, hl, false_and,
        ↓reduceIte] at he ⊢
      exact he
  · have hr := r.is_lt.trans_eq hN
    have he := (hent hr).2.1 j (j.is_lt.trans_eq hN)
    by_cases hl : c.nodes ≤ r ∧ (r : ℕ) - c.nodes ∈ rs.map (·.branch)
    · have hv := hrs _ hl.2
      have hb := hel _ (by simp only [size] at hr; omega) hl.2
      clear he hent hel key
      simp only [mnaWithValues, of_apply, fEntryWithValues, fEntry, h.nodes, hb, hl,
        true_and, not_lt.2 hl.1, ↓reduceIte]
      cases he : (c.branch (r - c.nodes)).elem <;>
        simp_all only [Element.withValue, Element.value?, Element.stamp,
          Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero_mul,
          add_zero]
    · simp only [mnaWithValues, of_apply, fEntryWithValues, h.nodes, ← and_assoc, hl, false_and,
        ↓reduceIte] at he ⊢
      exact he

end Netlist

namespace ValueRangeCert

variable {cert : ValueRangeCert} {c : Netlist} {rs : List ValueRange}

private theorem checkReduction_iff : cert.checkReduction c rs = true ↔
    c.check = true ∧ c.ValidRanges rs ∧ cert.dec.check c.size c.eSparse c.fSparse = true ∧
      cert.real.check cert.dec c.size c.eSparse c.fSparse (c.valueInputs rs) = true := by
  simp only [checkReduction, Netlist.ValidRanges, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, and_assoc]

/-- **The differential states of a reduction are those of the circuit.** For an accepted reduction
and nonzero values, stability with the differential state read by the certificate is stability from
every differential state. -/
theorem isStableWith_iff (hr : cert.checkReduction c rs = true) {v : ℕ → ℝ}
    (hv : ∀ r ∈ rs, v r.branch ≠ 0) {M α : ℝ} :
    IsStableWith (c.mnaWithValues (rs.map (·.branch)) v)
        (realOfSparse cert.dec.k c.size cert.dec.Uᵢ) M α ↔
      IsStableFromEveryState (c.mnaWithValues (rs.map (·.branch)) v) M α := by
  obtain ⟨hc, hrs, hd, -⟩ := checkReduction_iff.1 hr
  rw [← SparseDecouplingCert.Q₁'_toDecoupling Netlist.mna_E_eq Netlist.mna_F_eq hd]
  refine isStableWith_iff_isStableFromEveryState _ fun ζ => ?_
  have hv' : ∀ b ∈ rs.map (·.branch), v b ≠ 0 := fun b hb => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
    exact hv r hr
  have hw : ∀ b ∈ rs.map (·.branch), (c.value b : ℝ) ≠ 0 := fun b hb => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
    exact Rat.cast_ne_zero.2 (Netlist.value_pos hc (hrs.2 r hr).1 (hrs.2 r hr).2.1).ne'
  rw [← Netlist.mnaWithValues_value (rs.map (·.branch))]
  exact ⟨Netlist.mnaWithValues_E_mulVec_eq_zero hv', Netlist.mnaWithValues_E_mulVec_eq_zero hw⟩

/-- **Every centre of index at most one has an accepted reduction.** -/
theorem exists_checkReduction (hc : c.check = true) (hrs : c.ValidRanges rs)
    (hidx : HasIndexLEOne c.mna) : ∃ cert : ValueRangeCert, cert.checkReduction c rs = true := by
  obtain ⟨d, hd⟩ := SparseDecouplingCert.exists_check
    Netlist.length_eSparse.le Netlist.length_fSparse.le fun ζ η h₁ h₂ => by
    have hcast : ∀ (X : List (List (ℕ × ℚ))) (ζ : Fin c.size → ℚ),
        realOfSparse c.size c.size X *ᵥ (fun i => (ζ i : ℝ)) =
          fun i => ((ofSparse c.size c.size X *ᵥ ζ) i : ℝ) := fun X ζ => by
      ext i
      exact (RingHom.map_mulVec (Rat.castHom ℝ) (ofSparse c.size c.size X) ζ i).symm
    have := hidx (fun i => ζ i) (fun i => η i) (by rw [Netlist.mna_E_eq, hcast, h₁]; ext; simp)
      (by rw [Netlist.mna_F_eq, Netlist.mna_E_eq, hcast, hcast, h₂])
    exact funext fun i => Rat.cast_eq_zero.1 (congrFun this i)
  obtain ⟨e, he⟩ := SparseRealizationCert.exists_check (G := c.valueInputs rs) hd
    (by simp [Netlist.valueInputs, Netlist.size])
  exact ⟨⟨d, e, .leaf ⟨[], [], [], ⟨[], []⟩, [], ⟨[], []⟩, []⟩⟩,
    checkReduction_iff.2 ⟨hc, hrs, hd, he⟩⟩

/-- **When a certificate exists for the centre `c`**: exactly when `c` is well formed, the ranges
are ranges of its values, its equations have index at most one, and the equations are stable from
every differential state for all real values in the ranges. The values of `c` need not lie in the
ranges.
-/
theorem exists_check_iff_isStable : (∃ cert : ValueRangeCert, cert.check c rs = true) ↔
    c.check = true ∧ c.ValidRanges rs ∧ HasIndexLEOne c.mna ∧
      ∀ v : ℕ → ℝ, (∀ r ∈ rs, (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi) →
        ∃ M α : ℝ, 0 < α ∧ IsStableFromEveryState (c.mnaWithValues (rs.map (·.branch)) v) M α := by
  have hpos : c.ValidRanges rs → ∀ v : ℕ → ℝ,
      (∀ r ∈ rs, (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi) → ∀ r ∈ rs, v r.branch ≠ 0 :=
    fun hrs v hv r hr => (Rat.cast_pos.2 (hrs.2 r hr).2.2.1).trans_le (hv r hr).1 |>.ne'
  constructor
  · rintro ⟨cert, h⟩
    have hr : cert.checkReduction c rs = true := by
      rw [check, Bool.and_eq_true] at h
      exact h.1
    obtain ⟨hc, hrs, hd, -⟩ := checkReduction_iff.1 hr
    refine ⟨hc, hrs, hasIndexLEOne_of_decoupling
      (SparseDecouplingCert.toDecoupling Netlist.mna_E_eq Netlist.mna_F_eq hd), fun v hv => ?_⟩
    obtain ⟨M, α, hα, H⟩ := exists_stable_of_check_real h
    exact ⟨M, α, hα, (isStableWith_iff hr (hpos hrs v hv)).1 (H v hv)⟩
  · rintro ⟨hc, hrs, hidx, hs⟩
    obtain ⟨cert, hr⟩ := exists_checkReduction hc hrs hidx
    refine ((exists_check_iff hr).2 fun v hv => ?_).imp' (fun t => { cert with lyap := t })
      fun _ h => h
    obtain ⟨M, α, hα, H⟩ := hs v hv
    exact ⟨M, α, hα, (isStableWith_iff hr (hpos hrs v hv)).2 H⟩

/-- **When a certificate exists for a centre in the box.** The index condition of
`exists_check_iff_isStable` is then implied by the stability of `c` itself. -/
theorem exists_check_iff_of_value_mem
    (hbox : ∀ r ∈ rs, r.lo ≤ c.value r.branch ∧ c.value r.branch ≤ r.hi) :
    (∃ cert : ValueRangeCert, cert.check c rs = true) ↔ c.check = true ∧ c.ValidRanges rs ∧
      ∀ v : ℕ → ℝ, (∀ r ∈ rs, (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi) →
        ∃ M α : ℝ, 0 < α ∧ IsStableFromEveryState (c.mnaWithValues (rs.map (·.branch)) v) M α := by
  rw [exists_check_iff_isStable]
  refine and_congr_right fun _ => and_congr_right fun _ => and_iff_right_of_imp fun hs => ?_
  obtain ⟨M, α, hα, H⟩ := hs (fun b => c.value b) fun r hr => by exact_mod_cast hbox r hr
  rw [Netlist.mnaWithValues_value] at H
  exact H.hasIndexLEOne hα

end ValueRangeCert

namespace Text

variable {D : ToleranceDecl} {P : ParsedNetlist}

/-- An instance has the branches of the netlist, except for the values of the declared ones. -/
private theorem variesTo_netlist (D : ToleranceDecl) (P : ParsedNetlist) (θ : List ℚ)
    (hrs : ∀ r ∈ D.valueRanges P, (P.netlist.branch r.branch).elem.value?.isSome) :
    P.netlist.VariesTo (D.valueRanges P)
      (fun b => (P.branchNames[b]?.bind (D.valueOf θ)).getD (P.netlist.value b))
      (D.substitute θ P).netlist := by
  refine ⟨rfl, rfl, (ToleranceDecl.substitute_probes D θ P).2.2.2.2.2, fun b hb => ?_⟩
  rw [ToleranceDecl.branch_substitute θ hb]
  split_ifs with hm
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
    have := hrs r hr
    cases P.branchNames[r.branch]?.bind (D.valueOf θ) with
    | some x => rfl
    | none =>
      simp only [Option.elim, Option.getD_none, Netlist.value]
      cases h : (P.netlist.branch r.branch) with
      | mk p q e => cases e <;> simp_all [Element.value?, Element.withValue]
  · rw [ToleranceDecl.bind_valueOf_eq_none hb hm]
    rfl

/-- **When a certificate exists for a tolerance declaration.** For a well-formed netlist, some
certificate is accepted if and only if the declared branches are resistors, capacitors or inductors
with positive ranges, and for all real values in these ranges the modified nodal equations are
stable from every differential state. The value of each declared branch varies on its own; see the
module documentation for parameters that set several elements. -/
theorem NetlistBoxCert.exists_check_iff (hP : P.netlist.check = true) :
    (∃ cert : NetlistBoxCert, cert.check D P = true) ↔
      (∀ r ∈ D.valueRanges P, (P.netlist.branch r.branch).elem.value?.isSome ∧ 0 < r.lo) ∧
      ∀ v : ℕ → ℝ,
        (∀ r ∈ D.valueRanges P, (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi) →
        ∃ M α : ℝ, 0 < α ∧ IsStableFromEveryState
          (P.netlist.mnaWithValues ((D.valueRanges P).map (·.branch)) v) M α := by
  constructor
  · rintro ⟨cert, h⟩
    obtain ⟨-, hrs, -, hs⟩ := ValueRangeCert.exists_check_iff_isStable.1 ⟨_, h⟩
    have hrs' : ∀ r ∈ D.valueRanges P, (P.netlist.branch r.branch).elem.value?.isSome :=
      fun r hr => by
        have := (hrs.2 r hr).2.1
        rw [ToleranceDecl.branch_substitute _ (ToleranceDecl.mem_valueRanges.1 hr).1] at this
        cases h : P.branchNames[r.branch]?.bind (D.valueOf cert.centre) <;>
          cases h' : (P.netlist.branch r.branch).elem <;>
          simp_all [Element.value?, Element.withValue]
    refine ⟨fun r hr => ⟨hrs' r hr, (hrs.2 r hr).2.2.1⟩, fun v hv => ?_⟩
    obtain ⟨M, α, hα, H⟩ := hs v hv
    exact ⟨M, α, hα, ((variesTo_netlist D P _ hrs').isStableFromEveryState_iff
      (List.forall_mem_map.2 hrs') v).1 H⟩
  · rintro ⟨hrs, hs⟩
    -- the centre: all parameters at their lower ends
    set θ := D.map (·.lo)
    have hvar := variesTo_netlist D P θ fun r hr => (hrs r hr).1
    have hbr : ∀ r ∈ D.valueRanges P, ((D.substitute θ P).netlist.branch r.branch).elem =
        (P.netlist.branch r.branch).elem.withValue
          ((P.branchNames[r.branch]?.bind (D.valueOf θ)).getD (P.netlist.value r.branch)) :=
      fun r hr => by
        rw [hvar.branch _ (ToleranceDecl.mem_valueRanges.1 hr).1,
          ite_eq_left (List.mem_map_of_mem hr)]
    have hval : ∀ r ∈ D.valueRanges P,
        r.lo ≤ (P.branchNames[r.branch]?.bind (D.valueOf θ)).getD (P.netlist.value r.branch) ∧
          (P.branchNames[r.branch]?.bind (D.valueOf θ)).getD (P.netlist.value r.branch) ≤ r.hi :=
      fun r hr => by
        obtain ⟨-, x, y, hx, -, hlo, hhi⟩ := ToleranceDecl.mem_valueRanges.1 hr
        rw [hx, hlo, hhi]
        exact ⟨min_le_left _ _, le_max_left _ _⟩
    have hc := hvar.check hP fun b hb => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
      exact (hrs r hr).2.trans_le (hval r hr).1
    have hrs' : (D.substitute θ P).netlist.ValidRanges (D.valueRanges P) :=
      ⟨ToleranceDecl.nodup_valueRanges, fun r hr =>
        ⟨(ToleranceDecl.mem_valueRanges.1 hr).1.trans_eq hvar.length.symm,
          by rw [hbr r hr, Element.value?_withValue (hrs r hr).1, Option.isSome_some],
          (hrs r hr).2, (hval r hr).1.trans (hval r hr).2⟩⟩
    obtain ⟨cert, h⟩ := (ValueRangeCert.exists_check_iff_of_value_mem fun r hr => by
      rw [Netlist.value, hbr r hr, Element.value?_withValue (hrs r hr).1]
      exact hval r hr).2 ⟨hc, hrs', fun v hv => (hs v hv).imp fun M h => h.imp fun α h =>
        ⟨h.1, (hvar.isStableFromEveryState_iff
          (List.forall_mem_map.2 fun r hr => (hrs r hr).1) v).2 h.2⟩⟩
    exact ⟨{ cert with centre := θ }, h⟩

end Text

end Cslib.Electrical
