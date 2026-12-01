/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.MetricSpace.Bounded
import CslibFrontier.Foundations.Topology.FirstContact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Arc stars and paths out of disks

A finite family of simple arcs meeting only at their common start contracts to
that start. For path problems outside a support, a bounded part of the support
with path-connected complement suffices to reach a disk boundary if it contains
every support point in that disk.
-/

public section

namespace Cslib

open Bornology Filter Metric Set

/-- A finite family of embedded arcs meeting only at their common start
contracts to that start. The inserted center covers the empty family. -/
theorem contractibleSpace_insert_iUnion_range_of_paths
    {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*} [Finite ι]
    {a : X} {b : ι → X} (p : ∀ i, Path a (b i)) (hinj : ∀ i, Function.Injective (p i))
    (hmeet : ∀ i j, i ≠ j → ∀ t u, p i t = p j u → p i t = a) :
    ContractibleSpace ↥(insert a (⋃ i, range (p i))) := by
  classical
  let A := insert a (⋃ i, range (p i))
  let center : ↥A := ⟨a, mem_insert a _⟩
  let point (i : ι) (t : unitInterval) : ↥A :=
    ⟨p i t, mem_insert_of_mem _ (mem_iUnion.mpr ⟨i, mem_range_self t⟩)⟩
  have hpoint (i : ι) : point i 0 = center := Subtype.ext (p i).source
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hA : A = {a} := by simp [A]
    change ContractibleSpace ↥A
    rw [hA]
    let : Nonempty ↥({a} : Set X) := (singleton_nonempty a).coe_sort
    let : Subsingleton ↥({a} : Set X) := subsingleton_singleton.coe_sort
    infer_instance
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let T := ι × (unitInterval × unitInterval)
  let q : T → unitInterval × ↥A := fun (i, s, t) => (s, point i t)
  let f : T → ↥A := fun (i, s, t) => point i (unitInterval.symm s * t)
  have hscale : Continuous (fun st : unitInterval × unitInterval =>
      unitInterval.symm st.1 * st.2) :=
    (((continuous_subtypeVal.comp unitInterval.continuous_symm).comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  have hpointc (i : ι) : Continuous (point i) := (p i).continuous.subtype_mk _
  have hq : Continuous q := continuous_prod_of_discrete_left.mpr
    fun i => continuous_fst.prodMk ((hpointc i).comp continuous_snd)
  have hf : Continuous f := continuous_prod_of_discrete_left.mpr
    fun i => (hpointc i).comp hscale
  have hrepresent (z : ↥A) : ∃ i t, point i t = z := by
    obtain ⟨z, hz⟩ := z
    rcases hz with rfl | hz
    · obtain ⟨i⟩ := hι
      exact ⟨i, 0, hpoint i⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hz
      exact ⟨i, t, rfl⟩
  let Q : C(T, unitInterval × ↥A) := ⟨q, hq⟩
  have hquot : Topology.IsQuotientMap Q :=
    Topology.IsQuotientMap.of_surjective_continuous (by
      rintro ⟨s, z⟩
      obtain ⟨i, t, rfl⟩ := hrepresent z
      exact ⟨(i, s, t), rfl⟩) hq
  have hfactor : f.FactorsThrough q := by
    rintro ⟨i, s, t⟩ ⟨j, r, u⟩ he
    have hsr : s = r := congrArg Prod.fst he
    subst r
    have heq : p i t = p j u := congrArg (fun st => st.2.val) he
    change point i (unitInterval.symm s * t) = point j (unitInterval.symm s * u)
    by_cases hij : i = j
    · subst j
      rw [hinj i heq]
    · have ht := hmeet i j hij t u heq
      have hat (k : ι) {v : unitInterval} (hv : p k v = a) : v = 0 :=
        hinj k (hv.trans (p k).source.symm)
      rw [hat i ht, hat j (heq.symm.trans ht), mul_zero, hpoint, hpoint]
  let F := hquot.lift (f := Q) ⟨f, hf⟩ hfactor
  have hval (w : T) : F (q w) = f w :=
    DFunLike.congr_fun (hquot.lift_comp (f := Q) ⟨f, hf⟩ hfactor) w
  apply (contractible_iff_id_nullhomotopic ↥A).mpr
  refine ⟨center, ⟨{
    toFun := F
    continuous_toFun := F.continuous
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro z
    obtain ⟨i, t, rfl⟩ := hrepresent z
    change F (q (i, 0, t)) = point i t
    rw [hval (i, 0, t)]
    simp [f]
  · intro z
    obtain ⟨i, t, rfl⟩ := hrepresent z
    change F (q (i, 1, t)) = center
    rw [hval (i, 1, t)]
    simp [f, hpoint]

/-- If the part of a support inside a closed disk is covered by a bounded subset
with path-connected complement, a complementary point can reach the circle
without leaving the disk. -/
theorem exists_joinedIn_sphere_of_local_cover
    {X : Type*} [PseudoMetricSpace X] [NeBot (cobounded X)] {A B : Set X}
    (hB : IsBounded B) (hconn : IsPathConnected Bᶜ) (hBA : B ⊆ A)
    {x c : X} {r : ℝ} (hcover : A ∩ closedBall c r ⊆ B)
    (hx : x ∉ A) (hxr : dist x c ≤ r) :
    ∃ y ∈ sphere c r, JoinedIn (Aᶜ ∩ closedBall c r) x y := by
  have hfar : ∀ᶠ y in cobounded X, y ∉ B ∪ closedBall c r :=
    isBounded_def.mp (hB.union isBounded_closedBall)
  obtain ⟨y, hy⟩ := hfar.exists
  have hj := hconn.joinedIn x (fun hxB => hx (hBA hxB)) y (fun hyB => hy (Or.inl hyB))
  obtain ⟨z, hz, hpath⟩ := hj.exists_joinedIn_closedBall_sphere hxr
    (lt_of_not_ge fun h => hy (Or.inr (mem_closedBall.mpr h)))
  exact ⟨z, hz, hpath.mono fun _ hw => ⟨fun hwA => hw.1 (hcover ⟨hwA, hw.2⟩), hw.2⟩⟩

/-- Local covers by bounded sets with path-connected complements allow each
component to reach outside a disjoint family of open disks. -/
theorem exists_joinedIn_outside_disjoint_disks_of_local_covers
    {X : Type*} [PseudoMetricSpace X] [NeBot (cobounded X)] {A : Set X}
    {ι : Type*} (center : ι → X) (radius : ι → ℝ)
    (hd : Pairwise fun i j => Disjoint (closedBall (center i) (radius i))
      (closedBall (center j) (radius j)))
    (hcover : ∀ i, ∃ B : Set X, IsBounded B ∧ IsPathConnected Bᶜ ∧ B ⊆ A ∧
      A ∩ closedBall (center i) (radius i) ⊆ B)
    {x : X} (hx : x ∉ A) :
    ∃ y, JoinedIn Aᶜ x y ∧ ∀ i, y ∉ ball (center i) (radius i) := by
  by_cases hin : ∃ i, x ∈ ball (center i) (radius i)
  · obtain ⟨i, hi⟩ := hin
    obtain ⟨B, hB, hpc, hs, hc⟩ := hcover i
    obtain ⟨y, hy, hj⟩ :=
      exists_joinedIn_sphere_of_local_cover hB hpc hs hc hx (mem_ball.mp hi).le
    refine ⟨y, hj.mono inter_subset_left, fun j hjin => ?_⟩
    by_cases he : i = j
    · subst j
      exact (mem_ball.mp hjin).ne (mem_sphere.mp hy)
    · exact Set.disjoint_left.mp (hd he) (sphere_subset_closedBall hy)
        (ball_subset_closedBall hjin)
  · exact ⟨x, JoinedIn.refl hx, fun i hi => hin ⟨i, hi⟩⟩

end Cslib
