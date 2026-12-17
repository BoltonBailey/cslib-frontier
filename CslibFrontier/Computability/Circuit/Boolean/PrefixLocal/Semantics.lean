/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PrefixLocal.Basic
public import CslibFrontier.Probability.KLocality.Exposure
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Coordinate
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Probability.PMF.UniformImage

/-!
# Maximum entropy of prefix-local traces

For uniformly random inputs and a prefix retaining the input bits, the next gate is
legal exactly when the joint law of the past wires and new bit is `k`-local.
The original argument below allows the gate energy to be negative off the reachable
past. Adding a sufficiently large multiple of the old energy makes the combined
penalty strictly positive there and leaves every reachable row unchanged.

## Main results

* `step_iff_hasSupportEnergy` characterizes steps on an injectively encoded past.
* `Extends.hasSupportEnergy` propagates a degree bound through all earlier gates.
* `Extends.step_iff_isKLocal` characterizes legal continuations from independent input bits.
* `eval_indexInputs_bijective` verifies the initial condition for indexing.
-/

public section

namespace Cslib.BitString.PrefixLocal

open Cslib.Probability.PMF

variable {X : Type} {S T : Set (X → Bool)} {f : X → Bool} {k n : ℕ}

/-- The trace of the wires in `S` on input `x`. -/
@[expose] def eval (S : Set (X → Bool)) (x : X) (w : S) : Bool := w.val x

private theorem Step.graph_energy (h : Step k S f)
    (hS : HasSupportEnergy k (Set.range (eval S))) :
    HasSupportEnergy k (Set.range (fun x => row S x (f x))) := by
  classical
  obtain ⟨E, hd, he⟩ := h
  obtain ⟨P, hp, hn, hz⟩ := hS
  let Q (y : Option S → Bool) := P (y ∘ some)
  have hq : Q ∈ lowDegree ℝ (Option S) k :=
    comp_mem_lowDegree (φ := (· ∘ some)) (fun i => bitVal_mem_lowDegree (some i)) hp
  -- Even on an infinite cube the two polynomials see only finitely many coordinates.
  obtain ⟨s, _, hs⟩ := exists_finset_dependsOn_lowDegree (A := {E, Q}) (P := id)
    (k := fun _ => k) (by simp [hd, hq]) ∅
  have hdep : DependsOn (fun y => -E y / Q y) s := fun _ _ hy =>
    congrArg₂ (fun a b : ℝ => -a / b) (hs E (by simp) hy) (hs Q (by simp) hy)
  obtain ⟨g, hg⟩ := dependsOn_iff_exists_comp.mp hdep
  obtain ⟨c, hc⟩ := (Set.finite_range g).bddAbove
  refine ⟨_, Submodule.add_mem _ hd (Submodule.smul_mem _ (c + 1) hq), ?_⟩
  rw [← forall_and]
  intro y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases ho : Q y = 0
  · rw [ho, mul_zero, add_zero]
    obtain ⟨x, hx⟩ := (hz _).mp ho
    have hy : row S x (y none) = y := by
      funext i
      cases i with
      | none => rfl
      | some w => exact congrFun hx w
    have hh := he x (y none)
    rw [hy] at hh
    refine ⟨hh.1, fun hzero => ⟨x, ?_⟩, ?_⟩
    · exact (congrArg (row S x) (hh.2.mp hzero).symm).trans hy
    rintro ⟨z, rfl⟩
    exact (he z _).2.mpr rfl
  have hpos : 0 < Q y := lt_of_le_of_ne (hn _) (Ne.symm ho)
  have hb : -E y / Q y ≤ c := hc ⟨_, (congrFun hg y).symm⟩
  have ht := (div_lt_iff₀ hpos).mp (hb.trans_lt (lt_add_one c))
  have hgt := neg_lt_iff_pos_add'.mp ht
  refine ⟨hgt.le, fun hzero => (hgt.ne' hzero).elim, ?_⟩
  rintro ⟨x, rfl⟩
  exact (ho ((hz _).mpr ⟨x, rfl⟩)).elim

private theorem energy_insert
    (h : HasSupportEnergy k (Set.range (fun x => row S x (f x)))) :
    HasSupportEnergy k (Set.range (eval (insert f S))) := by
  let ρ : Option S → ↥(insert f S : Set (X → Bool))
    | none => ⟨f, Set.mem_insert _ _⟩
    | some w => ⟨w.val, Set.mem_insert_of_mem _ w.property⟩
  have hs : Function.Surjective ρ := by
    rintro ⟨w, hw⟩
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact ⟨none, rfl⟩
    exact ⟨some ⟨w, hw⟩, rfl⟩
  have he (x : X) : eval (insert f S) x ∘ ρ = row S x (f x) := by
    funext i
    cases i <;> rfl
  have hr : Set.range (eval (insert f S)) =
      (· ∘ ρ) ⁻¹' Set.range (fun x => row S x (f x)) := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => ⟨x, hx ▸ (he x).symm⟩,
      fun ⟨x, hx⟩ => ⟨x, hs.injective_comp_right ((he x).trans hx)⟩⟩
  rw [hr, ← Nat.mul_one k]
  exact h.preimage _ fun i => bitVal_mem_lowDegree (ρ i)

/-- A prefix with a degree-`k` support energy retains one after any legal extension.
This includes steps that compute the same function as an earlier wire. -/
theorem Extends.hasSupportEnergy (h : Extends k S n T)
    (hS : HasSupportEnergy k (Set.range (eval S))) :
    HasSupportEnergy k (Set.range (eval T)) := by
  induction h with
  | refl => exact hS
  | snoc _ hf ih => exact energy_insert (hf.graph_energy ih)

/-- If the earlier wires determine the input and their reachable assignments have a
degree-`k` support energy, a legal step is exactly a degree-`k` exposure of the graph
with a separate coordinate for the new bit. -/
theorem step_iff_hasSupportEnergy (hi : Function.Injective (eval S))
    (hS : HasSupportEnergy k (Set.range (eval S))) :
    Step k S f ↔ HasSupportEnergy k (Set.range fun x => row S x (f x)) := by
  refine ⟨fun h => h.graph_energy hS, ?_⟩
  rintro ⟨E, hd, hn, hz⟩
  refine ⟨E, hd, fun x b => ⟨hn _, (hz _).trans ?_⟩⟩
  constructor
  · rintro ⟨y, hy⟩
    have hxy : y = x := hi (funext fun w => congrFun hy (some w))
    subst y
    exact (congrFun hy none).symm
  rintro rfl
  exact ⟨x, rfl⟩

/-- Starting from a full cube of independent input bits, a step after any legal prefix
is equivalent to maximum entropy of the trace including the new bit, among all laws
with the same marginals of order at most `k`. The input law is uniform. -/
theorem Extends.step_iff_isKLocal [Fintype X] [Nonempty X] (h : Extends k S n T)
    (hb : Function.Bijective (eval S)) :
    Step k T f ↔ IsKLocal k ((uniformOfFintype X).map fun x => row T x (f x)) := by
  classical
  have hi : Function.Injective (eval T) := fun _ _ he =>
    hb.injective (funext fun w => congrFun he (Set.inclusion h.subset w))
  have hr : Function.Injective (fun x => row T x (f x)) := fun _ _ he =>
    hi (funext fun w => congrFun he (some w))
  have hS : HasSupportEnergy k (Set.range (eval S)) :=
    ⟨0, Submodule.zero_mem _, fun _ => le_rfl, fun y => iff_of_true rfl (hb.surjective y)⟩
  rw [step_iff_hasSupportEnergy hi (h.hasSupportEnergy hS), uniformOfFintype,
    map_uniformOfFinset_of_injOn _ _ hr.injOn, isKLocal_uniformOfFinset_iff,
    Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- Adding a fresh block of input bits preserves bijectivity of input evaluation. -/
theorem eval_prod_bijective {ι : Type} (h : Function.Bijective (eval S)) :
    Function.Bijective (eval ((fun w (x : X × (ι → Bool)) => w x.1) '' S ∪
      Set.range (fun i (x : X × (ι → Bool)) => x.2 i))) := by
  let T : Set (X × (ι → Bool) → Bool) :=
    (fun w x => w x.1) '' S ∪ Set.range (fun i x => x.2 i)
  let left (w : S) : T := ⟨fun x => w.val x.1, Or.inl ⟨w.val, w.property, rfl⟩⟩
  let right (i : ι) : T := ⟨fun x => x.2 i, Or.inr ⟨i, rfl⟩⟩
  constructor
  · exact fun _ _ he => Prod.ext (h.injective (funext fun w => congrFun he (left w)))
      (funext fun i => congrFun he (right i))
  intro y
  obtain ⟨x, hx⟩ := h.surjective (y ∘ left)
  refine ⟨(x, y ∘ right), funext ?_⟩
  rintro ⟨w, hw⟩
  rcases hw with ⟨w, hw, rfl⟩ | ⟨i, rfl⟩
  · exact congrFun hx ⟨w, hw⟩
  rfl

/-- Every assignment to the visible table entries and address bits is realized by
exactly one indexing input, also for the empty address. -/
theorem eval_indexInputs_bijective (d : ℕ) :
    Function.Bijective (eval (indexInputs d)) := by
  let S := Set.range (fun i (x : (Fin d → Bool) → Bool) => x i)
  have h : Function.Bijective (eval S) := by
    constructor
    · exact fun _ _ he => funext fun i => congrFun he ⟨_, ⟨i, rfl⟩⟩
    intro y
    refine ⟨fun i => y ⟨_, ⟨i, rfl⟩⟩, funext ?_⟩
    rintro ⟨_, i, rfl⟩
    rfl
  have he : indexInputs d = (fun w (x : IndexInput d) => w x.1) '' S ∪
      Set.range (fun i (x : IndexInput d) => x.2 i) := by
    unfold S
    rw [← Set.range_comp']
    rfl
  rw [he]
  exact eval_prod_bijective h

end Cslib.BitString.PrefixLocal
