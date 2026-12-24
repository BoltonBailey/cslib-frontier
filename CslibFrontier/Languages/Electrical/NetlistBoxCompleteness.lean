/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistBoxStability
import CslibFrontier.Algorithms.LinearAlgebra.BoxLyapunovCompleteness

/-!
# Completeness of circuit box certificates under subdivision, for a given reduction

`Cslib.Electrical.ValueRangeCert` certifies that a netlist is exponentially stable for all values of
some resistors, capacitors and inductors in given ranges. It has two parts: a reduction of one
instance of the netlist, the centre, and a tree of Lyapunov certificates that subdivides the box of
values. This module shows that nothing is lost in the second part. **Fix a reduction that is
accepted** (`Cslib.Electrical.ValueRangeCert.checkReduction`). Then some tree is accepted **exactly
when** the circuit is stable at every point of the box: for all real values `v` in the ranges, the
modified nodal equations `Netlist.mnaWithValues` have an equilibrium, every differential state
starts a solution, and every solution converges to the equilibrium exponentially
(`Cslib.Electrical.ValueRangeCert.exists_check_iff`). The constants of the convergence may depend
on `v`; it follows that they need not
(`Cslib.Electrical.ValueRangeCert.exists_isStableWith_of_forall`).

The proof goes through the reduced system. A circuit that is stable in this sense has a solvable
reduced loop with a Hurwitz closed loop
(`Cslib.ForMathlib.DescriptorSystem.IsStableWith.exists_isHurwitz_closedLoop`), and for such loops
`CslibFrontier.Algorithms.LinearAlgebra.BoxLyapunovCompleteness` gives a finite subdivision.

For a tolerance declaration whose parameters each set one element, `Text.NetlistBoxCert.check` is
this check for the centre and `ToleranceDecl.valueRanges`.

## What the hypothesis `checkReduction` contains

* The centre is a well-formed netlist, every range belongs to a different resistor, capacitor or
  inductor, and `0 < lo ≤ hi`. So a range with `lo > hi` is excluded, not vacuously true. A range
  with `lo = hi` is allowed and is a fixed value.
* The decoupling and the realization of the certificate are accepted: the equations of the centre
  have index at most one, and the certificate has the correct rational data.

That is all: every other condition of the theory follows from these. If the centre has a higher
index, no reduction of it is accepted, and the theorem says nothing about the circuit; the
certificate may use another centre.

## Main results

* `Cslib.Electrical.ValueRangeCert.exists_check_iff`: some tree is accepted exactly when the circuit
  is stable for all real values in the ranges.
* `Cslib.Electrical.ValueRangeCert.exists_forall_abs_sub_lt_isStableWith`: stability is open, with
  one radius for a compact set of values.
* `Cslib.Electrical.ValueRangeCert.exists_isStableWith_of_forall`: stability at every point of the
  box is uniform.

## Limits

* The reduction is fixed. That one exists for every centre of index at most one, and the resulting
  criterion without a reduction, is proved in
  `CslibFrontier.Languages.Electrical.NetlistBoxCriterion`.
* There is no bound on the number of sub-boxes, and the proof computes none.
* The values of a `ToleranceDecl` are treated as independent. If a parameter sets several elements,
  the box also contains circuits that the declaration does not admit, and one of these may be the
  reason that no certificate exists.
-/

public section

open Cslib.LinearAlgebra
open Cslib.ForMathlib (ParametricLoop)
open Cslib.ForMathlib.DescriptorSystem (IsStableWith)

namespace Cslib.Electrical.ValueRangeCert

variable {cert : ValueRangeCert} {c : Netlist} {rs : List ValueRange}

/-- **Soundness and completeness under subdivision, for a given reduction.** If the reduction of the
certificate is accepted (`hr`; the module documentation says what this contains), then some tree of
Lyapunov certificates is accepted exactly when the circuit is stable for all real values `v` in the
ranges: with some `M` and `α > 0`, which may depend on `v`, the modified nodal equations have an
equilibrium, every differential state starts a solution, and every solution converges to the
equilibrium with the bound `M exp (-α t)` (`IsStableWith`). -/
theorem exists_check_iff (hr : cert.checkReduction c rs = true) :
    (∃ t, { cert with lyap := t }.check c rs = true) ↔
      ∀ v : ℕ → ℝ, (∀ r ∈ rs, (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi) →
        ∃ M α : ℝ, 0 < α ∧ IsStableWith (c.mnaWithValues (rs.map (·.branch)) v)
          (realOfSparse cert.dec.k c.size cert.dec.Uᵢ) M α := by
  constructor
  · rintro ⟨t, ht⟩ v hv
    obtain ⟨M, α, hα, H⟩ := exists_stable_of_check_real ht
    exact ⟨M, α, hα, H v hv⟩
  intro hs
  obtain ⟨S, D, H, hQ, hloop, hD, hT⟩ := exists_loop_of_checkReduction hr
  have hr' := hr
  simp only [checkReduction, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr'
  obtain ⟨⟨⟨⟨-, hn⟩, hrs⟩, -⟩, -⟩ := hr'
  have hget : ∀ k : Fin rs.length, rs.getD k default = rs[k] := fun k => by
    simp [List.getD_eq_getElem?_getD]
  have hgain := fun k : Fin rs.length => hget k ▸ Netlist.gainRanges_getD (c := c) k
  obtain ⟨t, ht⟩ := (BoxLyapunovCert.exists_boxTree_check_iff (G := cert.system c rs)
    (rate := fun k : Fin rs.length => ((c.gainRanges rs).getD k default).rate)
    (lo := fun k => ((c.gainRanges rs).getD k default).lo)
    (hi := fun k => ((c.gainRanges rs).getD k default).hi) fun k hk => by
      simp only [hgain ⟨k, hk⟩]
      exact sub_le_sub_left (hrs _ (List.getElem_mem hk)).2 _).2 fun g hg => by
    -- the values with the gains `g`
    let v : ℕ → ℝ := fun b => c.value b - if hb : (rs.map (·.branch)).idxOf b < rs.length then
      g ⟨_, hb⟩ else 0
    have hv : ∀ k : Fin rs.length, v rs[k].branch = c.value rs[k].branch - g k := fun k => by
      have : (rs.map (·.branch)).idxOf rs[k].branch = k := by
        simpa using hn.idxOf_getElem (k : ℕ) (by simp)
      simp only [v, this, Fin.is_lt, ↓reduceDIte, Fin.eta]
    obtain ⟨M, α, hα, hst⟩ := hs v fun r hr => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
      have := hg ⟨k, hk⟩
      simp only [hgain ⟨k, hk⟩] at this
      push_cast at this
      have h' := hv ⟨k, hk⟩
      simp only [Fin.getElem_fin] at h' this
      rw [h']
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    have hg' : (fun k : Fin rs.length => (c.value (rs.getD k default).branch : ℝ) -
        v (rs.getD k default).branch) = g := funext fun k => by rw [hget, hv, sub_sub_cancel]
    rw [← hQ] at hst
    have := hst.exists_isHurwitz_closedLoop hα (hT v) hD
    rwa [hloop, hg'] at this
  refine ⟨t, ?_⟩
  rw [check, Bool.and_eq_true]
  exact ⟨hr, ht⟩

/-- **Stability is open.** If the reduction is accepted and the circuit is stable for every `v` of a
compact set `K` of values, there is `δ > 0` such that it is stable for all values within `δ` of a
point of `K`. -/
theorem exists_forall_abs_sub_lt_isStableWith (hr : cert.checkReduction c rs = true)
    {K : Set (ℕ → ℝ)} (hK : IsCompact K)
    (hs : ∀ v ∈ K, ∃ M α : ℝ, 0 < α ∧ IsStableWith (c.mnaWithValues (rs.map (·.branch)) v)
      (realOfSparse cert.dec.k c.size cert.dec.Uᵢ) M α) :
    ∃ δ > 0, ∀ v ∈ K, ∀ w : ℕ → ℝ, (∀ r ∈ rs, |w r.branch - v r.branch| < δ) →
      ∃ M α : ℝ, 0 < α ∧ IsStableWith (c.mnaWithValues (rs.map (·.branch)) w)
        (realOfSparse cert.dec.k c.size cert.dec.Uᵢ) M α := by
  obtain ⟨S, D, H, hQ, -, hD, hT⟩ := exists_loop_of_checkReduction hr
  rw [← hQ] at hs ⊢
  let g : (ℕ → ℝ) → Fin rs.length → ℝ := fun v k =>
    c.value (rs.getD k default).branch - v (rs.getD k default).branch
  obtain ⟨δ, hδ, hsmall⟩ := ParametricLoop.exists_rat_isLyapunov_of_isCompact
    (hK.image (f := g) (by fun_prop)) (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨M, α, hα, hst⟩ := hs v hv
      exact hst.exists_isHurwitz_closedLoop hα (hT v) hD)
  refine ⟨δ, hδ, fun v hv w hw => ?_⟩
  obtain ⟨P, τ, hL⟩ := hsmall _ (Set.mem_image_of_mem g hv)
  have hd : dist (g w) (g v) < δ := (dist_pi_lt_iff hδ).2 fun k => by
    rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
    exact hw _ (by simp [List.getD_eq_getElem?_getD])
  obtain ⟨M, α, hα, H⟩ := Cslib.ForMathlib.DescriptorSystem.exists_stable_of_isLyapunov
    (q := Fin c.inputs) (hL _ _ hd hd) hD
  exact ⟨M, α, hα, H _ ⟨le_rfl, le_rfl⟩ _ (hT w)⟩

/-- **Stability at every point of the box is uniform.** If the centre has an accepted reduction and
the circuit is stable for all real values in the ranges, with constants that may depend on the
values, then one pair `M`, `α > 0` serves the whole box. -/
theorem exists_isStableWith_of_forall (hr : cert.checkReduction c rs = true)
    (hs : ∀ v : ℕ → ℝ, (∀ r ∈ rs, (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi) →
      ∃ M α : ℝ, 0 < α ∧ IsStableWith (c.mnaWithValues (rs.map (·.branch)) v)
        (realOfSparse cert.dec.k c.size cert.dec.Uᵢ) M α) :
    ∃ M α : ℝ, 0 < α ∧ ∀ v : ℕ → ℝ, (∀ r ∈ rs, (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi) →
      IsStableWith (c.mnaWithValues (rs.map (·.branch)) v)
        (realOfSparse cert.dec.k c.size cert.dec.Uᵢ) M α :=
  ((exists_check_iff hr).2 hs).elim fun t ht =>
    exists_stable_of_check_real (cert := { cert with lyap := t }) ht

end Cslib.Electrical.ValueRangeCert
