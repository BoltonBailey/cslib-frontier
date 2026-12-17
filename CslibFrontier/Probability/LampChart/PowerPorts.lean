/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.TableSubclass
public import CslibFrontier.Probability.LampChart.LampClass
public import CslibFrontier.Probability.MarkovChain.OrbitPlacement
import CslibFrontier.Foundations.Combinatorics.Expander.Existence
import CslibFrontier.Foundations.Combinatorics.Expander.PoincareSuperposition
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Geometry.CAT0.PowerSubclass
import CslibFrontier.Probability.MarkovChain.GraphObstruction

/-!
# The power-realizable subclass has no ports

Let `M` be a class of Hadamard spaces without ports. The proof of Theorem 6.1 of
[OpenAI2026HamiltonianPermanent] passes to the subclass `M.powerSubclass` of spaces whose finite
distance tables are all power-realizable in `M`, and needs that this subclass has no ports
either. Suppose regular graphs of unbounded order had a common Poincaré bound in every member of
the subclass. Superpose on each of them a `120`-regular spectral expander. The superposition keeps
a Poincaré bound on every member of the subclass, and the expander supplies one in every
Euclidean space. Since every power-realizable table is realized in the subclass, the resulting
graphs have a common comparison between the pair variance and the mean squared arc length on all
power-realizable tables and all Euclidean tables of their vertices. The graph obstruction
`Cslib.CAT0.GridLaw.false_of_graphs` rules this out when `M` has no ports.

The superposition is the first paragraph of the proof of Lemma 6.3 of the source, and it
discharges the comparison on Euclidean tables that `Cslib.CAT0.GridLaw.false_of_graphs` assumes.
It is carried out inside `Cslib.CAT0.HadamardClass.not_hasPorts_powerSubclass`; Lemma 6.3
itself, for graph families, is not stated separately.

A Poincaré bound for a graph in every member of a class is the same as the comparison on every
distance table the class realizes on its vertices
(`Cslib.CAT0.HadamardClass.forall_hasPoincareBound_iff_forall_allowed`); this is how the bound is
transported between members and tables.

## Main results

* `Cslib.CAT0.HadamardClass.forall_hasPoincareBound_iff_forall_allowed`: a graph has a Poincaré
  bound in every member of a class if and only if the comparison holds on every table the class
  realizes on its vertices.
* `Cslib.CAT0.HadamardClass.not_hasPorts_powerSubclass`: if a class has no ports, neither does
  its power-realizable subclass.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma 6.3 and the
  first paragraph of its proof, p. 26, and Section 6.3, the paragraph after the proof of
  Lemma 6.4, p. 29][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.CAT0.HadamardClass

open Cslib.Probability.LampChart Cslib.RotationOrbit Cslib.CAT0.GridLaw

private theorem comparison {A D : Type} [Fintype A] [DecidableEq A] [Fintype D]
    (G : RotationMap A D) {Y : Type*} [MetricSpace Y]
    {b : ℝ} (hG : G.HasPoincareBound Y b) (f : A → Y) {d : A → A → ℝ}
    (hf : ∀ i j, dist (f i) (f j) = d i j) :
    profVar d ≤ b * profEnergy (energyW G) d := by
  rw [profVar, profEnergy, sum_energyW_mul]
  have hh := hG f
  rw [Fintype.expect_prod_type] at hh
  simpa only [← hf, RotationMap.neighbor] using hh

/-- A graph `G` has the Poincaré bound `b` in every member of a class if and only if
`profVar d ≤ b * profEnergy (energyW G) d` for every distance table `d` on the vertices of `G`
that the class realizes. -/
theorem forall_hasPoincareBound_iff_forall_allowed (M : HadamardClass) {A D : Type} [Fintype A]
    [DecidableEq A] [Fintype D] (G : RotationMap A D) (b : ℝ) :
    (∀ i : Member M, G.HasPoincareBound i.Y b) ↔
      ∀ d, M.Allowed d → profVar d ≤ b * profEnergy (energyW G) d := by
  constructor
  · rintro h d ⟨Y, _, f, hY, hf⟩
    rcases isEmpty_or_nonempty A with _ | _
    · simp [profVar, profEnergy]
    exact comparison G (h ⟨Y, hY, Nonempty.map f inferInstance⟩) f hf
  · intro h i f
    have hh := h _ (allowed_dist i.mem f)
    rw [profEnergy, sum_energyW_mul] at hh
    rw [Fintype.expect_prod_type]
    exact hh

/-- If a class of Hadamard spaces has no ports, neither does its power-realizable subclass
([OpenAI2026HamiltonianPermanent], Section 6.3, the paragraph after the proof of Lemma 6.4).
The proof superposes a `120`-regular expander on each graph of a proposed port family. -/
theorem not_hasPorts_powerSubclass (M : HadamardClass)
    (hno : ¬RotationMap.HasPorts fun i : Member M => i.Y) :
    ¬RotationMap.HasPorts fun i : Member M.powerSubclass => i.Y := by
  classical
  rintro ⟨D, _, _, b, hb, family⟩
  -- `(1 / 360000)⁻¹` is the Euclidean Poincaré constant of the expander,
  -- from its spectral bound `spectralExpansion_expander_le`.
  let C := max b (1 / 360000 : ℝ)⁻¹
  have hc : 0 ≤ C := hb.trans (le_max_left _ _)
  let B := C * (Fintype.card D + Fintype.card (Fin 120) : ℝ)
  apply false_of_graphs (M := M) (fun i : Member M => i.Y) (fun i => i.mem) hno
    (Dg := D ⊕ Fin 120) (b := B)
  intro N
  obtain ⟨A, _, _, G, hcard, bound⟩ := family N
  let H := RotationMap.expander A
  have widen {Y : Type} [MetricSpace Y] (d : ℕ) (hd : 0 < d)
      (h : (G.union H).HasPoincareBound Y
        (C * ((Fintype.card D + Fintype.card (Fin 120)) / (d : ℝ)))) :
      (G.union H).HasPoincareBound Y B :=
    h.mono (mul_le_mul_of_nonneg_left (div_le_self (by positivity) (by exact_mod_cast hd)) hc)
  refine ⟨A, inferInstance, inferInstance, G.union H, hcard, fun ρ hρ => ?_, fun v => ?_⟩
  · exact (M.powerSubclass.forall_hasPoincareBound_iff_forall_allowed (G.union H) B).mp
      (fun i => widen _ Fintype.card_pos
        ((G.hasPoincareBound_union H hc).1 ((bound i).mono (le_max_left _ _))))
      ρ hρ.allowed_powerSubclass
  · have hE := H.hasPoincareBound_euclidean (by norm_num : (0 : ℝ) < 1 / 360000)
      (RotationMap.spectralExpansion_expander_le A) (A × A)
    exact comparison _ (widen _ Fintype.card_pos
      ((G.hasPoincareBound_union H hc).2 (hE.mono (le_max_right _ _)))) v fun i j =>
      (dist_comm _ _).trans (dist_eq_norm _ _)

end Cslib.CAT0.HadamardClass
