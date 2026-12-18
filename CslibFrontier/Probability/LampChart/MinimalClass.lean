/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.ClassIntersection
public import CslibFrontier.Probability.LampChart.PowerPorts

/-!
# A minimal Hadamard subclass without ports

In the proof of Theorem 6.1 of [OpenAI2026HamiltonianPermanent], each sufficiently large graph
has a witness against the proposed Poincaré bound in every class in a decreasing chain.
Normalize each table to diameter one and use a bound with slack. The resulting compact sets
of witnesses intersect, including for a disconnected graph. This supplies the lower bound for
Zorn's lemma.

## Main results

* `not_hasPorts_intersection` preserves the obstruction under directed intersections.
* `exists_minimal_noPorts` finds a minimal subclass closed under isometries and ultralimits.
* `powerRealizable_of_minimal` realizes the powers of every allowed finite table.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Theorem 6.1,
  pp. 29–30][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Set
open scoped BigOperators

namespace Cslib.CAT0.HadamardClass

open Cslib.Probability.LampChart Cslib.RotationOrbit Cslib.CAT0.GridLaw

variable {A D : Type} [Fintype A] [Nonempty A] [DecidableEq A] [Fintype D] [Nonempty D]

private def witnesses (G : RotationMap A D) (b : ℝ) : Set (A → A → ℝ) :=
  {d | (∀ i j, 0 ≤ d i j) ∧ BadProf (energyW G) (b + 1) 0 1 d} ∩ {d | ∃ i j, d i j = 1}

omit [Nonempty A] [Nonempty D] in
private theorem compact_witnesses (G : RotationMap A D) (b : ℝ) : IsCompact (witnesses G b) := by
  have hc : IsCompact (Icc (0 : A → A → ℝ) 1) := isCompact_Icc
  refine (hc.of_isClosed_subset (isClosed_badProf (energyW G) (b + 1) 0 1)
    (fun _ hd => ⟨hd.1, hd.2.2⟩)).inter_right ?_
  simp only [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const

omit [Nonempty D] in
private theorem exists_witness {C : HadamardClass} (G : RotationMap A D) {b : ℝ}
    (h : ¬∀ i : Member C, G.HasPoincareBound i.Y (b + 1)) :
    ∃ d ∈ witnesses G b, C.Allowed d := by
  classical
  rw [C.forall_hasPoincareBound_iff_forall_allowed] at h
  push Not at h
  obtain ⟨d, hd, hbad⟩ := h
  obtain ⟨p, _, hmax⟩ := Finset.exists_max_image univ (fun p : A × A => d p.1 p.2) univ_nonempty
  let r := d p.1 p.2
  have bd (i j : A) : d i j ≤ r := hmax (i, j) (mem_univ _)
  have hr : 0 < r := by
    by_contra! hn
    have hz (i j : A) : d i j = 0 := le_antisymm ((bd i j).trans hn) (hd.nonneg i j)
    simp [profVar, profEnergy, hz] at hbad
  let e (i j : A) := r⁻¹ * d i j
  have hvar : profVar e = r⁻¹ ^ 2 * profVar d := by
    simp only [profVar, e, mul_pow, ← mul_expect]
  have henergy : profEnergy (energyW G) e = r⁻¹ ^ 2 * profEnergy (energyW G) d := by
    simp only [profEnergy, e, mul_pow, mul_left_comm (energyW G _ _) (r⁻¹ ^ 2), ← mul_sum]
  refine ⟨e, ⟨⟨fun i j => mul_nonneg (inv_nonneg.mpr hr.le) (hd.nonneg i j), ?_, fun i j => ?_⟩,
    ⟨p.1, p.2, ?_⟩⟩, hd.smul (inv_pos.mpr hr)⟩
  · rw [add_zero, henergy, hvar, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hbad.le (sq_nonneg _)
  · change r⁻¹ * d i j ≤ 1
    rw [← div_eq_inv_mul, div_le_one hr]
    exact bd i j
  · exact inv_mul_cancel₀ hr.ne'

omit [Nonempty A] [Nonempty D] in
private theorem violates_of_mem_witnesses {G : RotationMap A D} {b : ℝ} {d : A → A → ℝ}
    (hd : d ∈ witnesses G b) : b * profEnergy (energyW G) d < profVar d := by
  obtain ⟨⟨_, hbad, _⟩, i, j, h1⟩ := hd
  have hpos : 0 < profVar d := by
    apply expect_pos' (fun x _ => expect_nonneg fun y _ => sq_nonneg _)
    apply Exists.intro i
    exact ⟨mem_univ _, expect_pos' (fun y _ => sq_nonneg _) ⟨j, mem_univ _, by rw [h1]; norm_num⟩⟩
  have he := profEnergy_nonneg (energyW_nonneg G) d
  rcases he.eq_or_lt with hz | h
  · simpa [← hz] using hpos
  · linarith

/-- A nonempty downward-directed intersection of closed subclasses without ports still has no
ports. Distance tables of diameter one keep the compact witnesses nonconstant in the limit. -/
theorem not_hasPorts_intersection
    {F : Set HadamardClass} (hne : F.Nonempty) (hdir : DirectedOn (· ≥ ·) F)
    (hi : ∀ C ∈ F, IsometryInvariant C)
    (hcl : ∀ C ∈ F, ClosedUnderUltralimits C)
    (hno : ∀ C ∈ F, ¬RotationMap.HasPorts fun i : Member C => i.Y) :
    ¬RotationMap.HasPorts fun i : Member (intersection F hne) => i.Y := by
  classical
  rintro ⟨D, _, _, b, hb, fam⟩
  let N := (8 * Fintype.card D) ^ (2 * ⌈7000 * (1 + (b + 1))⌉₊)
  obtain ⟨A, _, _, G, hN, hG⟩ := fam (max 2 N)
  let W (C : F) := witnesses G b ∩ {d | C.val.Allowed d}
  have hn (C : F) : (W C).Nonempty := by
    apply exists_witness G
    intro hC
    let (i : Member C.val) : CompleteCAT0Space i.Y := C.val.cat0 i.Y i.mem
    have hlt := G.card_lt_pow_of_not_hasPorts (by linarith : 0 ≤ b + 1)
      ((le_max_left _ _).trans hN) hC (hno C C.property)
    exact (not_lt_of_ge ((le_max_right _ _).trans hN)) hlt
  have hcomp (C : F) : IsCompact (W C) := (compact_witnesses G b).inter_right C.val.isClosed_allowed
  have dir : Directed (· ⊇ ·) W := by
    intro C D
    obtain ⟨P, hP, hPC, hPD⟩ := hdir _ C.property _ D.property
    exact ⟨⟨P, hP⟩, fun _ h => ⟨h.1, h.2.mono hPC⟩, fun _ h => ⟨h.1, h.2.mono hPD⟩⟩
  let := hne.to_subtype
  obtain ⟨d, hd⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed W dir hn
    hcomp (fun C => (hcomp C).isClosed)
  have hall (C : F) : d ∈ W C := Set.mem_iInter.mp hd C
  have real := allowed_intersection_of_directed hne hdir hi hcl
    (fun C hC => (hall ⟨C, hC⟩).2)
  exact (not_lt_of_ge
    (((intersection F hne).forall_hasPoincareBound_iff_forall_allowed G b).mp hG d real))
    (violates_of_mem_witnesses (hall ⟨hne.choose, hne.choose_spec⟩).1)

/-- The subclasses ordered by inclusion in the minimal-class argument of Theorem 6.1. -/
structure IsNoPortsSubclass (M C : HadamardClass) : Prop where
  /-- Every member belongs to the ambient class. -/
  le : C ≤ M
  /-- The subclass is invariant under isometry. -/
  isometry : C.IsometryInvariant
  /-- The subclass is closed under all pointed ultralimits. -/
  ultralimits : C.ClosedUnderUltralimits
  /-- No port family works for all members. -/
  noPorts : ¬RotationMap.HasPorts fun i : Member C => i.Y

/-- The minimal-class step in Theorem 6.1. The ambient no-ports class has a minimal no-ports
subclass with the same isometry and pointed-ultralimit closure properties. -/
theorem exists_minimal_noPorts (M : HadamardClass) (hi : M.IsometryInvariant)
    (hu : M.ClosedUnderUltralimits) (hno : ¬RotationMap.HasPorts fun i : Member M => i.Y) :
    ∃ C : HadamardClass, Minimal (IsNoPortsSubclass M) C := by
  let S := {K : HadamardClass | IsNoPortsSubclass M K}
  apply zorn_ge₀ S
  intro F hF hchain
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨M, ⟨le_rfl, hi, hu, hno⟩, fun _ h => False.elim h⟩
  have iso : ∀ C ∈ F, IsometryInvariant C := fun _ hC => (hF hC).isometry
  have ult : ∀ C ∈ F, ClosedUnderUltralimits C := fun _ hC => (hF hC).ultralimits
  exact ⟨intersection F hne, ⟨(intersection_le hne hne.choose_spec).trans (hF hne.choose_spec).le,
    isometryInvariant_intersection hne iso, closedUnderUltralimits_intersection hne ult,
    not_hasPorts_intersection hne hchain.directedOn iso ult (fun _ hC => (hF hC).noPorts)⟩,
    fun C hC => intersection_le hne hC⟩

/-- Every allowed finite table in a minimal subclass without ports is power-realizable there. -/
theorem powerRealizable_of_minimal {M C : HadamardClass} (hmin : Minimal (IsNoPortsSubclass M) C)
    {A : Type*} [Finite A] {d : A → A → ℝ} (hd : C.Allowed d) : C.PowerRealizable d := by
  have sub : C.powerSubclass ≤ C := fun _ _ hY => hY.1
  have hpow : IsNoPortsSubclass M C.powerSubclass :=
    ⟨sub.trans hmin.1.le, IsometryInvariant.restrictTables hmin.1.isometry,
      ClosedUnderUltralimits.restrictTables hmin.1.ultralimits,
      C.not_hasPorts_powerSubclass hmin.1.noPorts⟩
  exact powerRealizable_of_allowed_powerSubclass (hd.mono (hmin.2 hpow sub))

end Cslib.CAT0.HadamardClass
