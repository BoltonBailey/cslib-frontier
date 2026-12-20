/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.LinearCircuit
public import CslibFrontier.Foundations.Analysis.ODE.TransferFunctionDegree

/-!
# Index-one linear circuits: transfer-function degree at most the number of capacitors and inductors

For a linear netlist whose modified nodal equations `E ż = F z + G u + b`
(`Cslib.Electrical.Netlist.mna`) have an index-one decoupling `D`, every entry of the transfer
function of the realization `D.realization H`, from any input port to any output of any output map
`H`, is a real-rational function `P(s) / Q(s)` whose degree `max (deg P) (deg Q)` is at most the
number of capacitors and inductors (`Netlist.exists_transferFunction_eq_div`). `Q` is the
characteristic polynomial of the reduced state matrix, so its roots are the eigenvalues of `A`.
The bound is algebraic: it does not assume that the netlist is well formed (`c.check = true`),
which is needed only to read the realization as the circuit's dynamics
(`Netlist.isTrajectoryOn_iff_realization`). The degree of the reduced fraction (the McMillan
degree of the entry) is at most that of any representation, so it obeys the same bound. The bound
is for one entry and can be far from attained: cancellation can lower an entry's degree (a probe
from ground to ground has the zero transfer function), and `Q` is not reduced, so it can vanish
where the entry does not.

Only index-one circuits are covered: the hypothesis is an index-one decoupling of
`E ż = F z + G u + b`, of any form. An accepted dense certificate `DecouplingCert` gives one
(`Netlist.exists_transferFunction_eq_div_of_check` states the bound for the checked realization
`Netlist.realization c d probes`), and so does an accepted sparse certificate
(`Cslib.LinearAlgebra.SparseDecouplingCert.toDecoupling`).

The proof has two steps.

* The state dimension of every index-one decoupling is `rank E`
  (`Cslib.ForMathlib.DescriptorSystem.IndexOneDecoupling.card_eq_rank`), so it does not depend on
  the decoupling.
* A row of `E` vanishes unless it is the element equation of a capacitor or an inductor, so
  `rank E ≤ #C + #L` (`Netlist.rank_E_le_reactiveCount`).

The degree bound for a system with `rank E` states is
`Cslib.ForMathlib.LTISystem.transferFunction_eq_div`.

`rank E` is the sharp count, and it can be smaller than `#C + #L`: two capacitors in parallel
give one state (the tests check this). For RLC networks the classical count is the number of
reactive elements less the number of independent capacitor-only loops and inductor-only cut-sets
([Bryant1959], §2.7, eq. (21), p. 179, locator not verified). [DesoerKuh1969], Ch. 14, §3,
pp. 602–603 (locator not verified), bounds the number of natural frequencies by the number of
energy-storing elements. That is a bound on natural frequencies, not on the degree of one transfer
entry. The identification of `rank E` with Bryant's graph-theoretic count is not proved here.
Because the bound does not assume `c.check = true` (a zero-valued inductor stamps a zero row in
`E`, so an inductor-only cut-set does not by itself force `rank E` above Bryant's count or rule out
`IndexOneDecoupling`), comparing `rank E` with Bryant's formula or topological DAE index-one
criteria requires additional nondegeneracy and topology hypotheses. The theorem here also covers
circuits with controlled sources, whose `E` has the same capacitor and inductor stamps; Bryant's
formula is stated for RLC networks.

## Main definitions

* `Cslib.Electrical.Element.isReactive`: capacitors and inductors.
* `Cslib.Electrical.Netlist.reactiveCount`: the number of capacitor and inductor branches.

## Main results

* `Cslib.Electrical.Netlist.rank_E_le_reactiveCount`: `rank E ≤ #C + #L`.
* `Cslib.Electrical.Netlist.exists_transferFunction_eq_div_rank`: for an index-one decoupling,
  each transfer-function entry is `P / Q` with `deg P ≤ rank E` and `Q` the characteristic
  polynomial, of degree `rank E`.
* `Cslib.Electrical.Netlist.exists_transferFunction_eq_div`: the degree is at most `#C + #L`.
* `Cslib.Electrical.Netlist.exists_transferFunction_eq_div_of_check`: the rank form for the
  realization checked from an accepted `DecouplingCert`.

## References

* [Bryant1959], §2.7, eq. (21), p. 179 (locator not verified).
* [DesoerKuh1969], Ch. 14, §3, pp. 602–603 (locator not verified).
-/

public section

open Matrix Polynomial Cslib.LinearAlgebra
open Cslib.ForMathlib.LTISystem (numerator transferFunction_eq_div natDegree_numerator_le)
open Cslib.ForMathlib.DescriptorSystem.IndexOneDecoupling (card_eq_rank)

namespace Cslib.Electrical

/-- Whether an element stores energy: a capacitor or an inductor. -/
@[expose] def Element.isReactive : Element → Bool
  | .capacitor _ | .inductor _ => true
  | _ => false

namespace Netlist

variable (c : Netlist)

/-- The number of capacitor and inductor branches of a netlist. -/
@[expose] def reactiveCount : ℕ := c.branches.countP (·.elem.isReactive)

variable {c}

/-- A row of `E` that is not the equation of a capacitor or an inductor vanishes. -/
private theorem eEntry_eq_zero {r : ℕ} (hr : r < c.nodes ∨
    (c.branch (r - c.nodes)).elem.isReactive = false) (j : ℕ) : c.eEntry r j = 0 := by
  unfold eEntry
  split_ifs with h
  · rfl
  · have hr' := hr.resolve_left h
    cases hb : (c.branch (r - c.nodes)).elem <;> simp_all [Element.isReactive, Element.stamp]

/-- **`rank E` is at most the number of capacitors and inductors.** -/
theorem rank_E_le_reactiveCount : c.mna.E.rank ≤ c.reactiveCount := by
  let s : Finset (Fin c.size) := ({b : Fin c.branches.length |
    (c.branches.get b).elem.isReactive} : Finset _).map (Fin.natAddEmb c.nodes)
  refine (rank_le_card_of_support_subset _ s fun r hr => ?_).trans ?_
  · by_contra hs
    refine hr (funext fun j => ?_)
    rw [row_apply, E_apply, eEntry_eq_zero _ j, Rat.cast_zero, Pi.zero_apply]
    by_cases h : (r : ℕ) < c.nodes
    · exact .inl h
    refine .inr (Bool.eq_false_iff.2 fun hb => hs ?_)
    have hlt : (r : ℕ) - c.nodes < c.branches.length := by
      have := r.is_lt; change (r : ℕ) < c.nodes + c.branches.length at this; omega
    refine Finset.mem_map.2 ⟨⟨_, hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      Fin.ext (by simp only [Fin.natAddEmb_apply, Fin.val_natAdd]; omega)⟩
    rwa [← branch_eq]
  · rw [Finset.card_map]
    exact (List.Vector.countP_toList (fun br : Branch => br.elem.isReactive)
      ⟨c.branches, rfl⟩).ge

variable {κ ρ p : Type*} [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]

/-- **The transfer function has degree at most the number of states.** For an index-one
decoupling `D` of a netlist's modified nodal equations and an output map `H`, each entry of the
transfer function of `D.realization H`, from input port `q` to output `o`, is `P(s) / Q(s)` off
the roots of `Q`, where `Q` is the characteristic polynomial of the reduced state matrix (degree
`rank E`) and `deg P ≤ rank E`. -/
theorem exists_transferFunction_eq_div_rank (D : c.mna.IndexOneDecoupling κ ρ)
    (H : Matrix p (Fin c.size) ℝ) (o : p) (q : Fin c.inputs) :
    ∃ P Q : ℝ[X], Q = (D.realization H).A.charpoly ∧ P.natDegree ≤ c.mna.E.rank ∧
      Q.natDegree = c.mna.E.rank ∧ ∀ s : ℂ, aeval s Q ≠ 0 →
        (D.realization H).transferFunction s o q = aeval s P / aeval s Q := by
  refine ⟨numerator (D.realization H) o q, (D.realization H).A.charpoly, rfl, ?_, ?_,
    fun s hs => transferFunction_eq_div (D.realization H) hs o q⟩
  · exact card_eq_rank D ▸ natDegree_numerator_le (D.realization H) o q
  · rw [charpoly_natDegree_eq_dim, card_eq_rank D]

/-- **Each transfer entry of an index-one linear circuit has degree at most `#C + #L`.** For an
index-one decoupling `D` of a netlist's modified nodal equations and an output map `H`, each entry
of the transfer function of `D.realization H`, from input port `q` to output `o`, is `P(s) / Q(s)`
off the roots of `Q`, with `Q` the characteristic polynomial of the reduced state matrix and
`max (deg P) (deg Q) ≤ #C + #L`. -/
theorem exists_transferFunction_eq_div (D : c.mna.IndexOneDecoupling κ ρ)
    (H : Matrix p (Fin c.size) ℝ) (o : p) (q : Fin c.inputs) :
    ∃ P Q : ℝ[X], Q = (D.realization H).A.charpoly ∧
      max P.natDegree Q.natDegree ≤ c.reactiveCount ∧ ∀ s : ℂ, aeval s Q ≠ 0 →
        (D.realization H).transferFunction s o q = aeval s P / aeval s Q := by
  obtain ⟨P, Q, hQ, hP, hQd, h⟩ := exists_transferFunction_eq_div_rank D H o q
  exact ⟨P, Q, hQ, max_le (hP.trans rank_E_le_reactiveCount)
    (hQd.trans_le rank_E_le_reactiveCount), h⟩

/-- **The checked realization has transfer degree at most `rank E`.** For an accepted index-one
decoupling certificate `d`, each entry of the transfer function of `c.realization d probes`, from
input port `q` to probe `o`, is `P(s) / Q(s)` off the roots of `Q`, where `Q` is the
characteristic polynomial of the reduced state matrix (degree `rank E`) and `deg P ≤ rank E`.
This is `exists_transferFunction_eq_div_rank` for `DecouplingCert.toDecoupling`. -/
theorem exists_transferFunction_eq_div_of_check {d : DecouplingCert}
    (hd : d.check c.size c.eRows c.fRows = true) (probes : List Probe) (o : Fin probes.length)
    (q : Fin c.inputs) :
    ∃ P Q : ℝ[X], Q = (c.realization d probes).A.charpoly ∧ P.natDegree ≤ c.mna.E.rank ∧
      Q.natDegree = c.mna.E.rank ∧ ∀ s : ℂ, aeval s Q ≠ 0 →
        (c.realization d probes).transferFunction s o q = aeval s P / aeval s Q := by
  have he : c.realization d probes =
      (DecouplingCert.toDecoupling (m := c.inputs) (G := c.gRows) (b := c.bList) hd).realization
        (realOfRows probes.length c.size (c.probeRows probes)) :=
    (DecouplingCert.realization_toDecoupling hd _ _).symm
  rw [he]
  exact exists_transferFunction_eq_div_rank _ _ o q

end Netlist

end Cslib.Electrical
