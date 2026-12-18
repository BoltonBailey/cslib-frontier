/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.LampChart.MinimalClass

/-!
# Simultaneously approximating two finite tables

Given neighborhoods of two allowed distance tables, `exists_joint_placements` finds
two tuples in a single space of a minimal subclass without ports. Their distance
tables can be scaled independently into the two neighborhoods.

This is the simultaneous approximation step in the proof of Theorem 6.1 of
[OpenAI2026HamiltonianPermanent]. The paper normalizes nonzero tables by diameter.
Testing all positive scales directly also covers a zero table. A space that misses one
neighborhood lies in a proper subclass with ports. If no space works for both, a common
port family for those two subclasses gives ports for the entire minimal class.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  proof of Theorem 6.1, pp. 29–30][OpenAI2026HamiltonianPermanent]
-/

public section

open Set

namespace Cslib.CAT0.HadamardClass

open Cslib.Probability.LampChart

variable {M C : HadamardClass} {n : ℕ}

private def avoidance (U : Set (Fin n → Fin n → ℝ)) (k : ℕ) : Set (Fin k → Fin k → ℝ) :=
  {t | ∀ (σ : Fin n → Fin k) (c : ℝ), 0 < c → (fun i j => c * t (σ i) (σ j)) ∉ U}

private theorem closed_avoidance {U : Set (Fin n → Fin n → ℝ)} (hU : IsOpen U) (k : ℕ) :
    IsClosed (avoidance U k) := by
  simp only [avoidance, Set.ofPred_forall]
  refine isClosed_iInter fun σ => isClosed_iInter fun c => isClosed_iInter fun _ => ?_
  change IsClosed ((fun (t : Fin k → Fin k → ℝ) i j => c * t (σ i) (σ j)) ⁻¹' Uᶜ)
  have cont : Continuous (fun (t : Fin k → Fin k → ℝ) i j => c * t (σ i) (σ j)) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_const.mul ((continuous_apply (σ j)).comp (continuous_apply (σ i)))
  exact hU.isClosed_compl.preimage cont

private def avoiding (C : HadamardClass) {U : Set (Fin n → Fin n → ℝ)} (hU : IsOpen U) :=
  C.restrictTables (avoidance U) (closed_avoidance hU) (by
    intro k t ht c hc σ r hr
    simpa only [mul_assoc] using ht σ (r * c) (mul_pos hr hc))

private theorem mem_avoiding {U : Set (Fin n → Fin n → ℝ)} (hU : IsOpen U) {Y : Type}
    [MetricSpace Y] (hY : C.Mem Y) :
    (avoiding C hU).Mem Y ↔ ∀ (f : Fin n → Y) (c : ℝ), 0 < c →
      (fun i j => c * dist (f i) (f j)) ∉ U :=
  ⟨fun h f c hc => h.2 n f id c hc,
    fun h => ⟨hY, fun _ f σ c hc => h (f ∘ σ) c hc⟩⟩

private theorem hasPorts_avoiding (hmin : Minimal (IsNoPortsSubclass M) C)
    {d : Fin n → Fin n → ℝ} {U : Set (Fin n → Fin n → ℝ)} (hd : C.Allowed d)
    (hU : IsOpen U) (hdu : d ∈ U) : RotationMap.HasPorts fun i : Member (avoiding C hU) => i.Y := by
  by_contra hn
  have sub : avoiding C hU ≤ C := fun _ _ hY => hY.1
  have rev := hmin.2 (y := avoiding C hU)
    ⟨sub.trans hmin.1.le, IsometryInvariant.restrictTables hmin.1.isometry,
      ClosedUnderUltralimits.restrictTables hmin.1.ultralimits, hn⟩ sub
  obtain ⟨Y, _, f, hY, hf⟩ := hd
  have miss := (mem_avoiding hU hY).mp (rev hY) f 1 zero_lt_one
  exact miss (by simpa only [one_mul, hf, show (fun i j => d i j) = d from rfl] using hdu)

/-- One member of a minimal no-ports class approximates both allowed tables, up to a
possibly different positive scale for each tuple. -/
theorem exists_joint_placements {k : ℕ} (hmin : Minimal (IsNoPortsSubclass M) C)
    {d : Fin n → Fin n → ℝ} {t : Fin k → Fin k → ℝ} (hd : C.Allowed d) (ht : C.Allowed t)
    {U : Set (Fin n → Fin n → ℝ)} {V : Set (Fin k → Fin k → ℝ)}
    (hU : IsOpen U) (hdU : d ∈ U) (hV : IsOpen V) (htV : t ∈ V) :
    ∃ (i : Member C) (f : Fin n → i.Y) (g : Fin k → i.Y) (a b : ℝ), 0 < a ∧ 0 < b ∧
      (fun x y => a * dist (f x) (f y)) ∈ U ∧ (fun x y => b * dist (g x) (g y)) ∈ V := by
  classical
  let P := avoiding C hU
  let Q := avoiding C hV
  let (i : Member P) : CompleteCAT0Space i.Y := P.cat0 i.Y i.mem
  let (i : Member Q) : CompleteCAT0Space i.Y := Q.cat0 i.Y i.mem
  obtain ⟨D, _, _, b, hb, family⟩ := RotationMap.HasPorts.exists_common
    (hasPorts_avoiding hmin hd hU hdU) (hasPorts_avoiding hmin ht hV htV)
  by_contra h
  apply hmin.1.noPorts
  refine ⟨D, inferInstance, inferInstance, b, hb, fun m => ?_⟩
  obtain ⟨G, hP, hQ⟩ := family (m + 1) (by omega)
  refine ⟨Fin (m + 1), inferInstance, inferInstance, G, by simp, fun i => ?_⟩
  by_cases hp : P.Mem i.Y
  · exact hP ⟨i.Y, hp, i.ne⟩
  by_cases hq : Q.Mem i.Y
  · exact hQ ⟨i.Y, hq, i.ne⟩
  rw [show P = avoiding C hU from rfl, mem_avoiding hU i.mem] at hp
  rw [show Q = avoiding C hV from rfl, mem_avoiding hV i.mem] at hq
  push Not at hp hq
  obtain ⟨f, a, ha, hf⟩ := hp
  obtain ⟨g, c, hc, hg⟩ := hq
  exact False.elim (h ⟨i, f, g, a, c, ha, hc, hf, hg⟩)

end Cslib.CAT0.HadamardClass
