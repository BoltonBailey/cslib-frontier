/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.ODE.DescriptorIndex
public import CslibFrontier.Languages.Electrical.NetlistBoxStability
import CslibFrontier.Languages.Electrical.NetlistBoxCriterion

/-!
# Stability certificates over the parameters of a declaration

A parameter of a `ToleranceDecl` can set several elements, for example two matched resistors.
`Text.NetlistBoxCert` treats the values of these elements as independent, so it can fail for a
circuit that is stable at every value of its parameters. `Text.ParameterBoxCert` subdivides the
ranges of the **parameters** instead. Over a small part of a parameter's range the elements that it
sets have small ranges, and there it does little harm to treat them as independent.

## The certificate

* **One reduction.** One instance, the centre, is reduced to a state equation, as for
  `NetlistBoxCert`. All leaves share this reduction.
* **An outer tree** over the parameters (`BoxTree`). Coordinate `i` is the value of parameter `i`.
* **At each leaf, the tree of a `ValueRangeCert`**, unchanged, for the ranges of the elements over
  the parameter box of the leaf (`Text.ToleranceDecl.onBox`).

An accepted leaf is therefore an accepted `NetlistBoxCert` for the declaration on its box, and the
stability of every instance follows from the theorem for `NetlistBoxCert`. Conversely, an accepted
`NetlistBoxCert` is an accepted certificate with one leaf, if every range has `lo ≤ hi`
(`Text.NetlistBoxCert.check_toParameterBoxCert`).

The same holds for **real** parameter values. A parameter `i` with the value `θ i` gives the element
that it sets the value `k * θ i`, with the coefficient `k` of the declaration
(`Text.ToleranceDecl.realValue`), and the modified nodal equations with these element values are
stable from every differential state (`Cslib.ForMathlib.DescriptorSystem.IsStableFromEveryState`).

## Assumptions and limits

* **Ranges.** `lo ≤ hi` is checked for every parameter. `lo = hi` is a fixed value.
* **Elements.** A parameter may set resistors, capacitors and inductors, with positive values. If it
  sets a source or a controlled source, the check fails. A parameter that names no element of the
  netlist changes nothing. If two parameters list the same name, the first one sets it, as for
  `ToleranceDecl.valueOf`.
* **Constant values, zero input**, as for `NetlistBoxCert`.
* A rejection says nothing about the circuit. When a certificate exists is the subject of
  `CslibFrontier.Languages.Electrical.NetlistParameterBoxCriterion`.

## Main definitions

* `Cslib.Electrical.Text.ToleranceDecl.onBox`: a declaration with other ranges.
* `Cslib.Electrical.Text.ToleranceDecl.AdmitsReal`, `Cslib.Electrical.Text.ToleranceDecl.realValue`:
  real parameter values in the ranges, and the element values that they give.
* `Cslib.Electrical.Text.ParameterBoxCert`, `Cslib.Electrical.Text.ParameterBoxCert.check`.

## Main results

* `Cslib.Electrical.Text.ParameterBoxCert.exists_stable_of_check`: stability of every instance.
* `Cslib.Electrical.Text.ParameterBoxCert.exists_stable_of_check_real`: stability for all real
  parameter values, with one pair of constants.
* `Cslib.Electrical.Text.ParameterBoxCert.check_eq_false_of_instability`: an unstable instance rules
  out every certificate.
* `Cslib.Electrical.Text.NetlistBoxCert.check_toParameterBoxCert`.
-/

public section

open Set Cslib.LinearAlgebra
open Cslib.LinearAlgebra.BoxGain (BoxTree)
open Cslib.ForMathlib.DescriptorSystem (IsStableFromEveryState)

namespace Cslib.Electrical.Text

namespace ToleranceDecl

variable (D : ToleranceDecl) (P : ParsedNetlist)

/-- The declaration `D` with the range `[a i, b i]` for parameter `i`. -/
@[expose] def onBox (a b : ℕ → ℚ) : ToleranceDecl :=
  D.mapIdx fun i t => { t with lo := a i, hi := b i }

variable {D P}

/-- The ranges do not matter for which parameter sets an element. -/
theorem setterOf_onBox (a b : ℕ → ℚ) (n : List Char) : (D.onBox a b).setterOf n = D.setterOf n := by
  induction D generalizing a b with
  | nil => rfl
  | cons t D ih =>
    have := ih (fun i => a (i + 1)) fun i => b (i + 1)
    simp only [onBox] at this
    simp only [onBox, List.mapIdx_cons, setterOf, this]

/-- The ranges do not matter for the instances. -/
theorem substitute_onBox (a b : ℕ → ℚ) (θ : List ℚ) :
    (D.onBox a b).substitute θ P = D.substitute θ P := by
  have : (D.onBox a b).valueOf θ = D.valueOf θ := by
    funext n
    rw [valueOf_eq_bind_setterOf, valueOf_eq_bind_setterOf, setterOf_onBox]
  simp only [substitute, this]

private theorem ends_onBox (a b : ℕ → ℚ) {i : ℕ} (hi : i < D.length) :
    (D.onBox a b).lowerEnd i = a i ∧ (D.onBox a b).upperEnd i = b i := by
  simp [lowerEnd, upperEnd, onBox, List.getD_eq_getElem?_getD, hi]

/-- The ranges of the elements over a box of parameters. -/
theorem mem_valueRanges_onBox {a b : ℕ → ℚ} {r : ValueRange} :
    r ∈ (D.onBox a b).valueRanges P ↔ r.branch < P.netlist.branches.length ∧
      ∃ s, P.branchNames[r.branch]?.bind D.setterOf = some s ∧
        r.lo = min (s.coeff * a s.index) (s.coeff * b s.index) ∧
        r.hi = max (s.coeff * a s.index) (s.coeff * b s.index) := by
  rw [mem_valueRanges, funext (setterOf_onBox (D := D) a b)]
  refine and_congr_right fun _ => exists_congr fun s => and_congr_right fun hs => ?_
  obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨h₁, h₂⟩ := ends_onBox a b (lt_length_of_setterOf hn)
  rw [h₁, h₂]

/-- The declared branches do not depend on the ranges. -/
theorem map_branch_valueRanges_onBox (a b : ℕ → ℚ) :
    ((D.onBox a b).valueRanges P).map (·.branch) = (D.valueRanges P).map (·.branch) := by
  simp only [valueRanges_eq, List.map_filterMap, Option.map_map,
    funext (setterOf_onBox (D := D) a b), Function.comp_def]

/-- The values `θ` are admitted on a box if there is one per parameter and they lie in the box. -/
theorem admits_onBox_iff {θ : List ℚ} {a b : ℕ → ℚ} : (D.onBox a b).Admits θ ↔
    D.length = θ.length ∧ ∀ i < D.length, a i ≤ θ.getD i 0 ∧ θ.getD i 0 ≤ b i := by
  have hl : (D.onBox a b).length = D.length := by simp [onBox]
  rw [admits_iff_forall_getD, hl]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
  rw [(ends_onBox a b hi).1, (ends_onBox a b hi).2]

/-- With its own ranges, a declaration is unchanged. -/
theorem onBox_lowerEnd_upperEnd (D : ToleranceDecl) : D.onBox D.lowerEnd D.upperEnd = D := by
  refine List.ext_getElem (by simp [onBox]) fun i h₁ h₂ => ?_
  simp [onBox, lowerEnd, upperEnd, List.getD_eq_getElem?_getD, h₂]

/-- The real parameter values `θ i` lie in the declared ranges. -/
@[expose] def AdmitsReal (D : ToleranceDecl) (θ : ℕ → ℝ) : Prop :=
  ∀ i < D.length, (D.lowerEnd i : ℝ) ≤ θ i ∧ θ i ≤ D.upperEnd i

/-- The value that the real parameter values `θ` give to branch `b` of `P`: the coefficient times
the value of the parameter that sets it, and `0` for a branch that no parameter sets. -/
@[expose] noncomputable def realValue (D : ToleranceDecl) (P : ParsedNetlist) (θ : ℕ → ℝ) (b : ℕ) :
    ℝ :=
  (P.branchNames[b]?.bind D.setterOf).elim 0 fun s => s.coeff * θ s.index

/-- Real parameter values in a box give the elements values in their ranges over that box. -/
theorem realValue_mem {a b : ℕ → ℚ} {θ : ℕ → ℝ} (h : ∀ i < D.length, (a i : ℝ) ≤ θ i ∧ θ i ≤ b i)
    {r : ValueRange} (hr : r ∈ (D.onBox a b).valueRanges P) :
    (r.lo : ℝ) ≤ D.realValue P θ r.branch ∧ D.realValue P θ r.branch ≤ r.hi := by
  obtain ⟨-, s, hs, hlo, hhi⟩ := mem_valueRanges_onBox.1 hr
  obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.1 hs
  rw [realValue, hs, hlo, hhi]
  push_cast
  exact (image_const_mul_uIcc (s.coeff : ℝ) _ _).subset
    (mem_image_of_mem _ (Icc_subset_uIcc (h _ (lt_length_of_setterOf hn))))

end ToleranceDecl

/-- **A certificate of stability over the parameters of a tolerance declaration**, untrusted: one
reduction of an instance, the centre, and for each part of a subdivision of the ranges of the
**parameters** a tree of Lyapunov certificates for the ranges of the elements over that part. -/
structure ParameterBoxCert where
  /-- The parameter values of the instance that is reduced. -/
  centre : List ℚ
  /-- The structured decoupling of the modified nodal equations of the centre. -/
  dec : SparseDecouplingCert
  /-- The input data of the realization for the inputs `Netlist.valueInputs`. -/
  real : SparseRealizationCert
  /-- The subdivision: coordinate `i` is the value of parameter `i`. The tree at a leaf is that of a
  `ValueRangeCert`, whose coordinates are the gains of the elements. -/
  lyap : BoxTree (BoxTree BoxLyapunovCert)

namespace ParameterBoxCert

/-- The check of a leaf on the box `[a, b]` of parameters, for the centre `c` and its reduction: the
elements have positive values, and the Lyapunov certificates are accepted for their ranges. -/
@[expose] def checkLeaf (dec : SparseDecouplingCert) (real : SparseRealizationCert)
    (D : ToleranceDecl) (P : ParsedNetlist) (c : Netlist) (t : BoxTree BoxLyapunovCert)
    (a b : ℕ → ℚ) : Bool :=
  let rs := (D.onBox a b).valueRanges P
  rs.all (fun r => decide (0 < r.lo)) && ValueRangeCert.checkLyap ⟨dec, real, t⟩ c rs

variable (cert : ParameterBoxCert) (D : ToleranceDecl) (P : ParsedNetlist)

/-- **The checker**: the range of each parameter has `lo ≤ hi`, the reduction of the centre is
accepted for the declared elements, and every leaf is accepted. -/
@[expose] def check : Bool :=
  let c := (D.substitute cert.centre P).netlist
  D.all (fun t => decide (t.lo ≤ t.hi)) &&
    ValueRangeCert.checkReduction ⟨cert.dec, cert.real, .leaf default⟩ c (D.valueRanges P) &&
    cert.lyap.check (checkLeaf cert.dec cert.real D P c) D.lowerEnd D.upperEnd

variable {cert D P}

/-- The reduction is shared by all leaves: it depends on the ranges only through their branches. -/
theorem checkReduction_onBox {cert' : ValueRangeCert} {c : Netlist} {a b : ℕ → ℚ}
    (h : cert'.checkReduction c (D.valueRanges P) = true)
    (hpos : ∀ r ∈ (D.onBox a b).valueRanges P, 0 < r.lo) :
    cert'.checkReduction c ((D.onBox a b).valueRanges P) = true := by
  have hmap := ToleranceDecl.map_branch_valueRanges_onBox (D := D) (P := P) a b
  have hin : c.valueInputs ((D.onBox a b).valueRanges P) = c.valueInputs (D.valueRanges P) := by
    simp only [Netlist.valueInputs, hmap]
  simp only [ValueRangeCert.checkReduction, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    hmap, hin] at h ⊢
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  refine ⟨⟨⟨h₁, fun r hr => ?_⟩, h₃⟩, h₄⟩
  have hm := List.mem_map_of_mem (f := fun r : ValueRange => r.branch) hr
  rw [hmap] at hm
  obtain ⟨r', hr', hb⟩ := List.mem_map.1 hm
  have := (h₂ r' hr').1.1
  rw [hb] at this
  obtain ⟨-, s, -, hlo, hhi⟩ := ToleranceDecl.mem_valueRanges_onBox.1 hr
  exact ⟨⟨this, hpos r hr⟩, hlo ▸ hhi ▸ min_le_max⟩

/-- **An accepted leaf is an accepted certificate for its box**: for the ranges of the elements over
the box `[a, b]` of parameters, with the shared reduction. -/
theorem check_leaf {cert' : ValueRangeCert} {c : Netlist} {t : BoxTree BoxLyapunovCert}
    {a b : ℕ → ℚ} (h : cert'.checkReduction c (D.valueRanges P) = true)
    (ht : checkLeaf cert'.dec cert'.real D P c t a b = true) :
    ValueRangeCert.check ⟨cert'.dec, cert'.real, t⟩ c ((D.onBox a b).valueRanges P) = true := by
  simp only [checkLeaf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ht
  rw [ValueRangeCert.check, Bool.and_eq_true]
  exact ⟨checkReduction_onBox (cert' := ⟨cert'.dec, cert'.real, t⟩) h ht.1, ht.2⟩

/-- **Stability of every instance.** If `cert` is accepted for the netlist `P` and the declaration
`D`, there are `M` and `α > 0` such that for **every** admitted `θ` the circuit of
`D.substitute θ P` is stable with these constants (`Netlist.IsStableWith`): it has an operating
point, every differential state starts a trajectory with zero input, and every trajectory with zero
input converges to the operating point exponentially. -/
theorem exists_stable_of_check (h : cert.check D P = true) :
    ∃ M α : ℝ, 0 < α ∧ ∀ θ, D.Admits θ → (D.substitute θ P).netlist.IsStableWith
      (realOfSparse cert.dec.k _ cert.dec.Uᵢ) M α := by
  have ht := h
  simp only [check, Bool.and_eq_true] at ht
  obtain ⟨M, α, hα, H⟩ := BoxTree.exists_uniform (Q := fun M α x => ∀ θ, D.Admits θ →
      (∀ i, ((θ.getD i 0 : ℚ) : ℝ) = x i) → (D.substitute θ P).netlist.IsStableWith
        (realOfSparse cert.dec.k _ cert.dec.Uᵢ) M α)
    (fun hM hβ hQ θ hθ hx => (hQ θ hθ hx).mono hM hβ)
    (fun t a b hab => by
      have hc : NetlistBoxCert.check ⟨⟨cert.dec, cert.real, t⟩, cert.centre⟩ (D.onBox a b) P =
          true := by
        rw [NetlistBoxCert.check, ToleranceDecl.substitute_onBox]
        exact check_leaf (cert' := ⟨cert.dec, cert.real, .leaf default⟩) ht.1.2 hab
      obtain ⟨M, α, hα, H⟩ := NetlistBoxCert.exists_stable_of_check hc
      refine ⟨M, α, hα, fun x hx θ hθ hxθ => ?_⟩
      have := H θ (ToleranceDecl.admits_onBox_iff.2
        ⟨hθ.length_eq, fun i _ => by exact_mod_cast hxθ i ▸ hx i⟩)
      rwa [ToleranceDecl.substitute_onBox] at this)
    cert.lyap ht.2
  refine ⟨M, α, hα, fun θ hθ => H (fun i => θ.getD i 0) (fun i => ?_) θ hθ fun _ => rfl⟩
  obtain ⟨hl, hle⟩ := ToleranceDecl.admits_iff_forall_getD.1 hθ
  by_cases hi : i < D.length
  · exact_mod_cast hle i hi
  · simp [ToleranceDecl.lowerEnd, ToleranceDecl.upperEnd, List.getD_eq_getElem?_getD, not_lt.1 hi,
      hl ▸ not_lt.1 hi]

/-- **Stability for all real parameter values.** If `cert` is accepted for the netlist `P` and the
declaration `D`, there are `M` and `α > 0` such that for all real parameter values in the declared
ranges the modified nodal equations of `P` with the values that they give are stable from every
differential state with these constants. -/
theorem exists_stable_of_check_real (h : cert.check D P = true) :
    ∃ M α : ℝ, 0 < α ∧ ∀ θ, D.AdmitsReal θ → IsStableFromEveryState
      (P.netlist.mnaWithValues ((D.valueRanges P).map (·.branch)) (D.realValue P θ)) M α := by
  have ht := h
  simp only [check, Bool.and_eq_true] at ht
  obtain ⟨⟨-, hr⟩, ht⟩ := ht
  have hrs := (ValueRangeCert.checkReduction_iff.1 hr).2.1.2
  have hrs' := fun r hr => ToleranceDecl.isSome_value?_of_substitute (hrs r hr).2.1
  have hvar := ToleranceDecl.variesTo_netlist D P cert.centre hrs'
  let T := fun θ => P.netlist.mnaWithValues ((D.valueRanges P).map (·.branch)) (D.realValue P θ)
  obtain ⟨M, α, hα, H⟩ := BoxTree.exists_uniform (Q := fun M α x => ∀ θ, D.AdmitsReal θ →
      (∀ i < D.length, θ i = x i) → IsStableFromEveryState (T θ) M α)
    (fun hM hβ hQ θ hθ hx => (hQ θ hθ hx).mono hM hβ)
    (fun t a b hab => by
      have hc := check_leaf hr hab
      obtain ⟨M, α, hα, H⟩ := ValueRangeCert.exists_stable_of_check_real hc
      refine ⟨M, α, hα, fun x hx θ hθ hxθ => ?_⟩
      have hv := fun r (hr : r ∈ (D.onBox a b).valueRanges P) =>
        ToleranceDecl.realValue_mem (θ := θ) (fun i hi => by simpa only [hxθ i hi] using hx i) hr
      rw [ValueRangeCert.check, Bool.and_eq_true] at hc
      have hpos := (ValueRangeCert.checkReduction_iff.1 hc.1).2.1.2
      have := (ValueRangeCert.isStableWith_iff hc.1 fun r hr =>
        ((Rat.cast_pos.2 (hpos r hr).2.2.1).trans_le (hv r hr).1).ne').1 (H _ hv)
      rw [ToleranceDecl.map_branch_valueRanges_onBox] at this
      exact (hvar.isStableFromEveryState_iff (List.forall_mem_map.2 hrs') _).1 this)
    cert.lyap ht
  refine ⟨M, α, hα, fun θ hθ => H (fun i => if i < D.length then θ i else 0) (fun i => ?_) θ hθ
    fun i hi => (ite_eq_left hi).symm⟩
  by_cases hi : i < D.length
  · simpa only [hi, ↓reduceIte] using hθ i hi
  · simp [hi, ToleranceDecl.lowerEnd, ToleranceDecl.upperEnd, List.getD_eq_getElem?_getD]

/-- **An unstable instance rules out every certificate.** If an admitted instance has an accepted
instability certificate with a nonnegative rate, no certificate over the parameters is accepted. -/
theorem check_eq_false_of_instability {θ : List ℚ} (hθ : D.Admits θ)
    {unst : NetlistInstabilityCert} (h : unst.check (D.substitute θ P).netlist = true)
    (hr : 0 ≤ unst.inst.rate) (cert : ParameterBoxCert) : cert.check D P = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  obtain ⟨M, α, hα, hs⟩ := cert.exists_stable_of_check hc
  exact NetlistInstabilityCert.not_isStableWith h
    (add_pos_of_pos_of_nonneg hα (by exact_mod_cast hr)) (hs θ hθ)

end ParameterBoxCert

/-- The certificate over the parameters with one leaf. -/
@[expose] def NetlistBoxCert.toParameterBoxCert (cert : NetlistBoxCert) : ParameterBoxCert :=
  ⟨cert.centre, cert.dec, cert.real, .leaf cert.lyap⟩

/-- **An accepted `NetlistBoxCert` is an accepted certificate over the parameters**, if every range
has `lo ≤ hi`. -/
theorem NetlistBoxCert.check_toParameterBoxCert {cert : NetlistBoxCert} {D : ToleranceDecl}
    {P : ParsedNetlist} (h : cert.check D P = true) (hD : ∀ t ∈ D, t.lo ≤ t.hi) :
    cert.toParameterBoxCert.check D P = true := by
  rw [NetlistBoxCert.check, ValueRangeCert.check, Bool.and_eq_true] at h
  obtain ⟨hr, hl⟩ := h
  have hpos : ∀ r ∈ D.valueRanges P, 0 < r.lo := by
    simp only [ValueRangeCert.checkReduction, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hr
    exact fun r hr' => (hr.1.1.2 r hr').1.2
  simp only [ParameterBoxCert.check, toParameterBoxCert, BoxTree.check, ParameterBoxCert.checkLeaf,
    ToleranceDecl.onBox_lowerEnd_upperEnd, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨⟨hD, hr⟩, hpos, hl⟩

end Cslib.Electrical.Text
