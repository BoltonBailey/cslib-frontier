/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Contractible
import CslibFrontier.Foundations.Analysis.Kakutani
import CslibFrontier.Foundations.Topology.RelativeComponents
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Lifting

/-!
# A logarithm criterion for components of a plane complement

For two points outside a compact plane set, consider the ratio of the
displacements from the two points, as a function on the set. A path in the
complement gives a logarithm of the ratio by lifting through the complex
exponential. Conversely, a logarithm extends off the compact set. If the points
were separated, exponentiating the extension inside a bounded component would
remove a zero of a map that agrees with the identity outside a bounded set.
Contracting a compact set gives the logarithm needed to connect any two points
in its complement.
This criterion also transports complement connections along a homotopy from
the inclusion of the compact set to a homeomorphism onto its replacement.
A fixed compact obstacle can be carried along in the homotopy. Taking a
sphere as the obstacle preserves joins confined to its open ball. A compact
obstacle can also be collapsed radially onto the sphere while preserving
joins between points in a smaller concentric ball.
-/

public section

namespace Cslib

open Bornology Metric Set
open Cslib.ForMathlib.IsOpen (joinedIn_iff_connectedComponentIn_eq)

/-- A continuous logarithm at the start of a nonvanishing homotopy extends
to a continuous logarithm of its final map. -/
theorem exists_log_at_one_of_exists_log_at_zero {X : Type*} [TopologicalSpace X]
    (F : C(unitInterval × X, ℂ)) (hF : ∀ p, F p ≠ 0)
    (g : C(X, ℂ)) (hg : ∀ z, Complex.exp (g z) = F (0, z)) :
    ∃ g' : C(X, ℂ), ∀ z, Complex.exp (g' z) = F (1, z) := by
  let H : C(unitInterval × X, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨F p, hF p⟩, F.continuous.subtype_mk _⟩
  have h0 (z : X) : H (0, z) = ⟨Complex.exp (g z), Complex.exp_ne_zero _⟩ :=
    Subtype.ext (hg z).symm
  let H' := Complex.isCoveringMap_exp.liftHomotopy H g h0
  exact ⟨H'.curry 1, fun z => congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H g h0) (1, z))⟩

private theorem exists_log_of_joinedIn_compl {A : Set ℂ} {a b : ℂ}
    (h : JoinedIn Aᶜ a b) :
    ∃ g : C(↥A, ℂ), ∀ z, Complex.exp (g z) = ((z : ℂ) - a) / ((z : ℂ) - b) := by
  let γ := h.somePath
  let ratio (tz : unitInterval × ↥A) : ℂ :=
    ((tz.2 : ℂ) - a) / ((tz.2 : ℂ) - γ tz.1)
  have hleft (z : ↥A) : (z : ℂ) - a ≠ 0 :=
    sub_ne_zero.mpr fun he => h.source_mem (he ▸ z.property)
  have hright (tz : unitInterval × ↥A) : (tz.2 : ℂ) - γ tz.1 ≠ 0 :=
    sub_ne_zero.mpr fun he => h.somePath_mem tz.1 (he ▸ tz.2.property)
  have hratio : Continuous ratio :=
    (continuous_subtypeVal.comp continuous_snd |>.sub continuous_const).div
      ((continuous_subtypeVal.comp continuous_snd).sub (γ.continuous.comp continuous_fst)) hright
  let F : C(unitInterval × ↥A, ℂ) := ⟨ratio, hratio⟩
  let g₀ : C(↥A, ℂ) := ContinuousMap.const _ 0
  have h0 (z : ↥A) : Complex.exp (g₀ z) = F (0, z) := by
    change Complex.exp 0 = ((z : ℂ) - a) / ((z : ℂ) - γ 0)
    rw [γ.source, div_self (hleft z), Complex.exp_zero]
  obtain ⟨g, hg⟩ := exists_log_at_one_of_exists_log_at_zero F
    (fun tz => div_ne_zero (hleft tz.2) (hright tz)) g₀ h0
  refine ⟨g, fun z => ?_⟩
  have he := hg z
  change Complex.exp (g z) = ((z : ℂ) - a) / ((z : ℂ) - γ 1) at he
  rwa [γ.target] at he

/-- The boundary of a component of the complement of a closed set lies in that closed set. -/
private theorem frontier_connectedComponentIn_compl_subset {X : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X] {A : Set X} (hA : IsClosed A) (x : X) :
    frontier (connectedComponentIn Aᶜ x) ⊆ A := by
  intro z hz
  by_contra hzA
  have hzo : z ∈ connectedComponentIn Aᶜ z := mem_connectedComponentIn hzA
  obtain ⟨w, hzw, hxw⟩ := mem_closure_iff.mp (frontier_subset_closure hz) _
    (hA.isOpen_compl.connectedComponentIn) hzo
  have he : connectedComponentIn Aᶜ x = connectedComponentIn Aᶜ z :=
    (connectedComponentIn_eq hxw).trans (connectedComponentIn_eq hzw).symm
  rw [he, (hA.isOpen_compl.connectedComponentIn).frontier_eq] at hz
  exact hz.2 hzo

/-- A point in an unbounded component of an open set can be joined within the
component to every sphere whose closed ball contains that point. -/
private theorem exists_joinedIn_sphere_of_unbounded_component
    {X : Type*} [PseudoMetricSpace X] [LocallyPathConnectedSpace X] {U : Set X}
    (hU : IsOpen U) {x c : X} (hx : x ∈ U) {r : ℝ} (hr : dist x c ≤ r)
    (hu : ¬ IsBounded (connectedComponentIn U x)) :
    ∃ w ∈ sphere c r, JoinedIn U x w := by
  let K := connectedComponentIn U x
  have hxK : x ∈ K := mem_connectedComponentIn hx
  have hK := isConnected_connectedComponentIn_iff.mpr hx
  obtain ⟨y, hyK, hyr⟩ : ∃ y ∈ K, r < dist y c := by
    by_contra! hsmall
    exact hu (isBounded_closedBall.subset fun y hy => mem_closedBall.mpr (hsmall y hy))
  obtain ⟨w, hwK, hw⟩ := hK.isPreconnected.intermediate_value hxK hyK
    (continuous_id.dist continuous_const).continuousOn
      (show r ∈ Icc (dist x c) (dist y c) from ⟨hr, hyr.le⟩)
  exact ⟨w, mem_sphere.mpr hw,
    (joinedIn_iff_connectedComponentIn_eq hU hx (connectedComponentIn_subset _ _ hwK)).mpr
      (connectedComponentIn_eq hwK)⟩

private theorem isBounded_component_or_of_not_joinedIn_compl {A : Set ℂ}
    (hA : IsCompact A) {a b : ℂ} (ha : a ∉ A) (hb : b ∉ A) (h : ¬ JoinedIn Aᶜ a b) :
    IsBounded (connectedComponentIn Aᶜ a) ∨ IsBounded (connectedComponentIn Aᶜ b) := by
  obtain ⟨r, hr⟩ := hA.isBounded.subset_closedBall (0 : ℂ)
  let R := max r (max ‖a‖ ‖b‖) + 1
  have hR : max ‖a‖ ‖b‖ ≤ R :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hrR : r < R := (le_max_left _ _).trans_lt (lt_add_one _)
  have hsphere : sphere (0 : ℂ) R ⊆ Aᶜ := by
    intro z hz hza
    exact hrR.not_ge ((mem_sphere_zero_iff_norm.mp hz) ▸ mem_closedBall_zero_iff.mp (hr hza))
  by_contra! hunbounded
  have hopen := hA.isClosed.isOpen_compl
  obtain ⟨u, hu, hau⟩ := exists_joinedIn_sphere_of_unbounded_component
    hopen ha (c := 0) (r := R) (by simpa only [dist_zero_right] using
      ((le_max_left _ _).trans hR)) hunbounded.1
  obtain ⟨v, hv, hbv⟩ := exists_joinedIn_sphere_of_unbounded_component
    hopen hb (c := 0) (r := R) (by simpa only [dist_zero_right] using
      ((le_max_right _ _).trans hR)) hunbounded.2
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hs := isPathConnected_sphere hrank (0 : ℂ) ((norm_nonneg a).trans
    ((le_max_left _ _).trans hR))
  exact h (hau.trans (((hs.joinedIn u hu v hv).mono hsphere).trans hbv.symm))

private theorem not_exists_log_of_bounded_component {A : Set ℂ} (hA : IsClosed A)
    {a b : ℂ} (ha : a ∉ A) (hb : b ∉ A)
    (hbounded : IsBounded (connectedComponentIn Aᶜ a)) (hbout : b ∉ connectedComponentIn Aᶜ a)
    (g : C(↥A, ℂ)) (hg : ∀ z, Complex.exp (g z) = ((z : ℂ) - a) / ((z : ℂ) - b)) :
    False := by
  classical
  let K := connectedComponentIn Aᶜ a
  have hfront : frontier K ⊆ A := frontier_connectedComponentIn_compl_subset hA a
  obtain ⟨G, hG⟩ := g.exists_restrict_eq hA
  let inside (z : ℂ) := (z - b) * Complex.exp (G z) + a
  have hinside : Continuous inside :=
    ((continuous_id.sub continuous_const).mul (Complex.continuous_exp.comp G.continuous)).add
      continuous_const
  let F := K.piecewise inside id
  have hF : Continuous F := by
    apply Continuous.piecewise _ hinside continuous_id
    intro z hz
    have hGz : G z = g ⟨z, hfront hz⟩ := DFunLike.congr_fun hG ⟨z, hfront hz⟩
    have hne : z - b ≠ 0 := sub_ne_zero.mpr fun he => hb (he ▸ hfront hz)
    change (z - b) * Complex.exp (G z) + a = z
    rw [hGz, hg, mul_div_cancel₀ _ hne, sub_add_cancel]
  have hfix : ∀ z ∉ K, F z = z := fun z hz => piecewise_eq_of_notMem _ _ _ hz
  obtain ⟨z, hz⟩ := Brouwer.surjective_of_eq_id_off_bounded hbounded hF hfix a
  by_cases hzK : z ∈ K
  · have he : (z - b) * Complex.exp (G z) = 0 := by
      rw [show F z = inside z from piecewise_eq_of_mem _ _ _ hzK] at hz
      exact add_right_cancel (hz.trans (zero_add a).symm)
    have hzb : z ≠ b := fun hz => hbout (hz ▸ hzK)
    exact (mul_ne_zero (sub_ne_zero.mpr hzb) (Complex.exp_ne_zero _)) he
  · exact hzK ((hfix z hzK).symm.trans hz ▸ mem_connectedComponentIn ha)

/-- Two points in the complement of a compact plane set can be joined there
exactly when the ratio of their displacement functions on the set has a continuous logarithm. -/
theorem joinedIn_compl_iff_exists_log_ratio {A : Set ℂ} (hA : IsCompact A)
    {a b : ℂ} (ha : a ∉ A) (hb : b ∉ A) :
    JoinedIn Aᶜ a b ↔
      ∃ g : C(↥A, ℂ), ∀ z, Complex.exp (g z) = ((z : ℂ) - a) / ((z : ℂ) - b) := by
  refine ⟨exists_log_of_joinedIn_compl, ?_⟩
  rintro ⟨g, hg⟩
  by_contra h
  have hsep {x y : ℂ} (hx : x ∉ A) (hxy : ¬ JoinedIn Aᶜ x y) :
      y ∉ connectedComponentIn Aᶜ x := fun hy =>
    hxy ((joinedIn_iff_connectedComponentIn_eq hA.isClosed.isOpen_compl
      hx (connectedComponentIn_subset _ _ hy)).mpr (connectedComponentIn_eq hy))
  rcases isBounded_component_or_of_not_joinedIn_compl hA ha hb h with hk | hk
  · exact not_exists_log_of_bounded_component hA.isClosed ha hb hk (hsep ha h) g hg
  · refine not_exists_log_of_bounded_component hA.isClosed hb ha hk (hsep hb (h ∘ JoinedIn.symm))
      ⟨fun z => -g z, g.continuous.neg⟩ ?_
    intro z
    change Complex.exp (-g z) = _
    rw [Complex.exp_neg, hg, inv_div]

private theorem exists_log_ratio_at_one {X : Type*} [TopologicalSpace X]
    (F : C(unitInterval × X, ℂ)) {a b : ℂ} (ha : ∀ p, F p ≠ a) (hb : ∀ p, F p ≠ b)
    (g : C(X, ℂ)) (hg : ∀ z, Complex.exp (g z) = (F (0, z) - a) / (F (0, z) - b)) :
    ∃ g' : C(X, ℂ), ∀ z, Complex.exp (g' z) = (F (1, z) - a) / (F (1, z) - b) := by
  let ratio : C(unitInterval × X, ℂ) := ⟨fun z => (F z - a) / (F z - b),
    (F.continuous.sub continuous_const).div (F.continuous.sub continuous_const)
      (fun z => sub_ne_zero.mpr (hb z))⟩
  exact exists_log_at_one_of_exists_log_at_zero ratio
    (fun z => div_ne_zero (sub_ne_zero.mpr (ha z)) (sub_ne_zero.mpr (hb z))) g hg

/-- A homotopy from a compact plane set into a second set pulls complement joins
back to the first complement for points avoided throughout the homotopy. -/
private theorem joinedIn_compl_of_homotopy_into {A B : Set ℂ} (hA : IsCompact A)
    (F : C(unitInterval × ↥A, ℂ)) (h0 : ∀ z : ↥A, F (0, z) = z)
    (h1 : ∀ z : ↥A, F (1, z) ∈ B)
    {a b : ℂ} (ha : ∀ p, F p ≠ a) (hb : ∀ p, F p ≠ b)
    (hj : JoinedIn Bᶜ a b) : JoinedIn Aᶜ a b := by
  have hnotA {x : ℂ} (hx : ∀ p, F p ≠ x) : x ∉ A := fun hxA =>
    hx (0, ⟨x, hxA⟩) (h0 ⟨x, hxA⟩)
  apply (joinedIn_compl_iff_exists_log_ratio hA (hnotA ha) (hnotA hb)).mpr
  obtain ⟨g, hg⟩ := exists_log_of_joinedIn_compl hj
  let e : C(↥A, ↥B) := ⟨fun z => ⟨F (1, z), h1 z⟩,
    (F.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let R : C(unitInterval × ↥A, ℂ) :=
    F.comp ⟨fun st => (unitInterval.symm st.1, st.2), by fun_prop⟩
  obtain ⟨g', hg'⟩ := exists_log_ratio_at_one R
    (fun st => ha (unitInterval.symm st.1, st.2)) (fun st => hb (unitInterval.symm st.1, st.2))
    (g.comp e) (fun z => by
      change Complex.exp (g (e z)) =
        (F (unitInterval.symm 0, z) - a) / (F (unitInterval.symm 0, z) - b)
      rw [unitInterval.symm_zero]
      exact hg (e z))
  refine ⟨g', fun z => ?_⟩
  have hz := hg' z
  change Complex.exp (g' z) =
    (F (unitInterval.symm 1, z) - a) / (F (unitInterval.symm 1, z) - b) at hz
  rwa [unitInterval.symm_one, h0] at hz

/-- A compact contractible subset of the complex plane has path-connected complement. -/
theorem isPathConnected_compl_of_compact_contractible {A : Set ℂ}
    (hA : IsCompact A) [ContractibleSpace ↥A] : IsPathConnected Aᶜ := by
  have hproper : A ≠ univ :=
    fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hA.isBounded)
  refine isPathConnected_iff.mpr ⟨ssubset_univ_iff_nonempty_compl.mp
    (ssubset_of_subset_of_ne (subset_univ A) hproper), fun a ha b hb => ?_⟩
  obtain ⟨z₀, ⟨H⟩⟩ := id_nullhomotopic ↥A
  let F : C(unitInterval × ↥A, ℂ) :=
    ⟨fun p => (H p : ℂ), continuous_subtypeVal.comp H.continuous⟩
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hjoin := (isPathConnected_compl_singleton_of_one_lt_rank hrank (z₀ : ℂ)).joinedIn
    a (fun he => ha ((mem_singleton_iff.mp he).symm ▸ z₀.property))
    b (fun he => hb ((mem_singleton_iff.mp he).symm ▸ z₀.property))
  exact joinedIn_compl_of_homotopy_into hA F
    (fun z => congrArg Subtype.val (H.apply_zero z))
    (fun z => mem_singleton_iff.mpr (congrArg Subtype.val (H.apply_one z)))
    (fun p he => ha (he ▸ (H p).property))
    (fun p he => hb (he ▸ (H p).property)) hjoin

/-- A homotopy from the inclusion of a compact plane set to a homeomorphism onto
another one preserves whether any two points avoided throughout are joined in
the complements. -/
theorem joinedIn_compl_iff_of_homotopy_homeomorph {A B : Set ℂ} (hA : IsCompact A)
    (E : ↥A ≃ₜ ↥B) (F : C(unitInterval × ↥A, ℂ))
    (h0 : ∀ z : ↥A, F (0, z) = z) (h1 : ∀ z : ↥A, F (1, z) = (E z).val)
    {a b : ℂ} (ha : ∀ p, F p ≠ a) (hb : ∀ p, F p ≠ b) :
    JoinedIn Aᶜ a b ↔ JoinedIn Bᶜ a b := by
  have hnotA {x : ℂ} (hx : ∀ p, F p ≠ x) : x ∉ A := fun hxA =>
    hx (0, ⟨x, hxA⟩) (h0 ⟨x, hxA⟩)
  have hnotB {x : ℂ} (hx : ∀ p, F p ≠ x) : x ∉ B := fun hxB =>
    hx (1, E.symm ⟨x, hxB⟩)
      ((h1 _).trans (congrArg Subtype.val (E.apply_symm_apply ⟨x, hxB⟩)))
  let : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA
  let : CompactSpace ↥B := E.compactSpace
  have hB : IsCompact B := isCompact_iff_compactSpace.mpr inferInstance
  refine ⟨fun hj => ?_, joinedIn_compl_of_homotopy_into hA F h0
    (fun z => h1 z ▸ (E z).property) ha hb⟩
  obtain ⟨g, hg⟩ := (joinedIn_compl_iff_exists_log_ratio hA (hnotA ha) (hnotA hb)).mp hj
  obtain ⟨g', hg'⟩ := exists_log_ratio_at_one F ha hb g (fun z => by rw [h0]; exact hg z)
  refine (joinedIn_compl_iff_exists_log_ratio hB (hnotB ha) (hnotB hb)).mpr
    ⟨g'.comp ⟨E.symm, E.symm.continuous⟩, fun z => ?_⟩
  change Complex.exp (g' (E.symm z)) = _
  rw [hg', h1, E.apply_symm_apply]

/-- Complement joins are preserved in the presence of a fixed compact obstacle.
The homotopy fixes points of the support on the obstacle and keeps the other
points off it. The two query points must also be avoided throughout. -/
theorem joinedIn_compl_union_iff_of_homotopy_homeomorph {A B K : Set ℂ}
    (hA : IsCompact A) (hK : IsCompact K)
    (E : ↥A ≃ₜ ↥B) (F : C(unitInterval × ↥A, ℂ))
    (h0 : ∀ z : ↥A, F (0, z) = z) (h1 : ∀ z : ↥A, F (1, z) = (E z).val)
    (hKmove : ∀ s (z : ↥A), F (s, z) = z ∨ (z.val ∉ K ∧ F (s, z) ∉ K))
    {a b : ℂ} (haK : a ∉ K) (hbK : b ∉ K)
    (ha : ∀ p, F p ≠ a) (hb : ∀ p, F p ≠ b) :
    JoinedIn (A ∪ K)ᶜ a b ↔ JoinedIn (B ∪ K)ᶜ a b := by
  classical
  let U := ↥(A ∪ K)
  let g (p : unitInterval × U) : ℂ :=
    if h : p.2.val ∈ A then F (p.1, ⟨p.2.val, h⟩) else p.2.val
  have hgA (s : unitInterval) (z : U) (hz : z.val ∈ A) :
      g (s, z) = F (s, ⟨z.val, hz⟩) := dite_eq_left hz
  have hgK (s : unitInterval) (z : U) (hz : z.val ∈ K) : g (s, z) = z := by
    by_cases h : z.val ∈ A
    · rw [hgA s z h]
      exact (hKmove s ⟨z.val, h⟩).resolve_right (fun hm => hm.1 hz)
    · exact dite_eq_right h
  let P : Set (unitInterval × U) := {p | p.2.val ∈ A}
  let Q : Set (unitInterval × U) := {p | p.2.val ∈ K}
  have hval : Continuous (fun p : unitInterval × U => p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have hgP : ContinuousOn g P := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f (p : ↥P) : unitInterval × ↥A := (p.val.1, ⟨p.val.2.val, p.property⟩)
    have hf : Continuous f := (continuous_fst.comp continuous_subtypeVal).prodMk
      ((hval.comp continuous_subtypeVal).subtype_mk _)
    exact (F.continuous.comp hf).congr (fun p => (hgA p.val.1 p.val.2 p.property).symm)
  have hgQ : ContinuousOn g Q := hval.continuousOn.congr (fun p hp => hgK p.1 p.2 hp)
  have hcover : P ∪ Q = univ := eq_univ_of_forall fun p => p.2.property
  have hg : Continuous g := continuousOn_univ.mp (hcover ▸
    hgP.union_of_isClosed hgQ (hA.isClosed.preimage hval) (hK.isClosed.preimage hval))
  have htarget (z : U) : g (1, z) ∈ B ∪ K := by
    rcases z.property with hz | hz
    · rw [hgA 1 z hz, h1]
      exact Or.inl (E ⟨z.val, hz⟩).property
    · rw [hgK 1 z hz]
      exact Or.inr hz
  let e (z : U) : ↥(B ∪ K) := ⟨g (1, z), htarget z⟩
  have heA (z : U) (hz : z.val ∈ A) : (e z).val = (E ⟨z.val, hz⟩).val :=
    (hgA 1 z hz).trans (h1 _)
  have hefix (z : U) (hz : z.val ∈ K) : (e z).val = z := hgK 1 z hz
  have heK (z : U) (hz : (e z).val ∈ K) : (e z).val = z := by
    rcases z.property with hA' | hK'
    · rw [heA z hA'] at hz ⊢
      rcases hKmove 1 ⟨z.val, hA'⟩ with h | h
      · exact (h1 _).symm.trans h
      · exact (h.2 ((h1 _) ▸ hz)).elim
    · exact hefix z hK'
  have hinj : Function.Injective e := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    by_cases hk : (e x).val ∈ K
    · exact Subtype.ext ((heK x hk).symm.trans (h.trans (heK y (h ▸ hk))))
    · have hx : x.val ∈ A := x.property.resolve_right (fun hx => hk ((hefix x hx).symm ▸ hx))
      have hy : y.val ∈ A := y.property.resolve_right
        (fun hy => hk (h.symm ▸ ((hefix y hy).symm ▸ hy)))
      rw [heA x hx, heA y hy] at h
      exact Subtype.ext (congrArg (fun z : ↥A => z.val) (E.injective (Subtype.ext h)))
  have hsurj : Function.Surjective e := by
    intro y
    rcases y.property with hy | hy
    · let z := E.symm ⟨y.val, hy⟩
      refine ⟨⟨z.val, Or.inl z.property⟩, Subtype.ext ?_⟩
      exact (heA _ z.property).trans (congrArg Subtype.val (E.apply_symm_apply _))
    · exact ⟨⟨y.val, Or.inr hy⟩, Subtype.ext (hgK 1 _ hy)⟩
  let : CompactSpace U := isCompact_iff_compactSpace.mp (hA.union hK)
  let e' := Equiv.ofBijective e ⟨hinj, hsurj⟩
  have he' : Continuous e' := (hg.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  have hg0 (z : U) : g (0, z) = z := by
    rcases z.property with hz | hz
    · exact (hgA 0 z hz).trans (h0 _)
    · exact hgK 0 z hz
  have havoid {x : ℂ} (hxK : x ∉ K) (hx : ∀ p, F p ≠ x) (p) : g p ≠ x := by
    rcases p with ⟨s, z⟩
    rcases z.property with hz | hz
    · rw [hgA s z hz]
      exact hx _
    · rw [hgK s z hz]
      exact fun h => hxK (h ▸ hz)
  exact joinedIn_compl_iff_of_homotopy_homeomorph (hA.union hK)
    (he'.homeoOfEquivCompactToT2) ⟨g, hg⟩ hg0 (fun _ => rfl) (havoid haK ha) (havoid hbK hb)

/-- A join starting inside a ball stays there if it avoids the boundary sphere. -/
theorem joinedIn_ball_sdiff_iff_compl_union_sphere {A : Set ℂ} {c x y : ℂ} {R : ℝ}
    (hx : x ∈ Metric.ball c R) :
    JoinedIn (Metric.ball c R \ A) x y ↔ JoinedIn (A ∪ Metric.sphere c R)ᶜ x y := by
  refine ⟨fun h => h.mono (fun z hz hm => ?_), fun h => ⟨h.somePath, fun t => ?_⟩⟩
  · rcases hm with hm | hm
    · exact hz.2 hm
    · exact (Metric.mem_ball.mp hz.1).ne (Metric.mem_sphere.mp hm)
  refine ⟨Metric.mem_ball.mpr (lt_of_not_ge fun ht => ?_), fun ht => h.somePath_mem t (Or.inl ht)⟩
  have hp := isPreconnected_range h.somePath.continuous
  obtain ⟨z, ⟨s, rfl⟩, hz⟩ := hp.intermediate_value
    (⟨0, h.somePath.source⟩ : x ∈ range h.somePath) (mem_range_self t)
    (continuous_id.dist continuous_const).continuousOn ⟨(Metric.mem_ball.mp hx).le, ht⟩
  exact h.somePath_mem s (Or.inr (Metric.mem_sphere.mpr hz))

/-- If the support moves without crossing or changing the boundary sphere,
the homotopy also preserves complement joins within the ball. -/
theorem joinedIn_ball_sdiff_iff_of_homotopy_homeomorph {A B : Set ℂ}
    (hA : IsCompact A) (E : ↥A ≃ₜ ↥B) (F : C(unitInterval × ↥A, ℂ))
    (h0 : ∀ z : ↥A, F (0, z) = z) (h1 : ∀ z : ↥A, F (1, z) = (E z).val)
    {c a b : ℂ} {R : ℝ}
    (hfixed : ∀ t (z : ↥A), F (t, z) = z ∨ z.val ∉ sphere c R ∧ F (t, z) ∉ sphere c R)
    (ha : a ∈ ball c R) (hb : b ∈ ball c R)
    (haF : ∀ p, F p ≠ a) (hbF : ∀ p, F p ≠ b) :
    JoinedIn (ball c R \ A) a b ↔ JoinedIn (ball c R \ B) a b := by
  have hs {z : ℂ} (hz : z ∈ ball c R) : z ∉ sphere c R :=
    fun hm => (mem_ball.mp hz).ne (mem_sphere.mp hm)
  exact (joinedIn_ball_sdiff_iff_compl_union_sphere ha).trans
    ((joinedIn_compl_union_iff_of_homotopy_homeomorph hA (isCompact_sphere c R)
      E F h0 h1 hfixed (hs ha) (hs hb) haF hbF).trans
        (joinedIn_ball_sdiff_iff_compl_union_sphere ha).symm)

/-- Suppose that compact obstacles meet only on an outer sphere, and the second
obstacle misses a smaller concentric ball. For points in the smaller ball, the
second obstacle can be projected radially onto the outer sphere without changing
whether the points join in the complement inside the outer ball. -/
theorem joinedIn_ball_sdiff_union_iff_of_radial_collapse {P T : Set ℂ}
    (hP : IsCompact P) (hT : IsCompact T) {c a b : ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (haway : Disjoint T (ball c r))
    (hmeet : P ∩ T ⊆ sphere c R) (ha : a ∈ ball c r) (hb : b ∈ ball c r) :
    JoinedIn (ball c R \ (P ∪ T)) a b ↔ JoinedIn (ball c R \ P) a b := by
  let B := P ∪ sphere c R
  let A := B ∪ T
  have hB : IsCompact B := hP.union (isCompact_sphere c R)
  let X := unitInterval × ↥A
  let z (p : X) := p.2.val
  let radiate (p : X) : ℂ :=
    c + ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * (R / dist (z p) c)) • (z p - c)
  classical
  let f (p : X) : ℂ := if z p ∈ T then radiate p else z p
  have hz : Continuous z := continuous_subtypeVal.comp continuous_snd
  have hR : 0 < R := hr.trans_le hrR
  have hdist {w : ℂ} (hw : w ∈ T) : r ≤ dist w c :=
    le_of_not_gt fun h => Set.disjoint_left.mp haway hw (mem_ball.mpr h)
  have hfix (p : X) (hp : z p ∈ B) : f p = z p := by
    by_cases ht : z p ∈ T
    · have hs : z p ∈ sphere c R := hp.elim (fun hp' => hmeet ⟨hp', ht⟩) id
      simp [f, ht, radiate, mem_sphere.mp hs, hR.ne']
    · exact ite_eq_right ht
  have hmove (p : X) (hp : z p ∈ T) : f p = radiate p := ite_eq_left hp
  have hin (p : X) (hp : z p ∈ T) :
      dist (f p) c = (1 - (p.1 : ℝ)) * dist (z p) c + (p.1 : ℝ) * R := by
    have hd := hr.trans_le (hdist hp)
    have hcoeff : 0 ≤ (1 - (p.1 : ℝ)) + (p.1 : ℝ) * (R / dist (z p) c) :=
      add_nonneg (sub_nonneg.mpr p.1.property.2)
        (mul_nonneg p.1.property.1 (div_nonneg hR.le hd.le))
    rw [hmove p hp]
    dsimp only [radiate]
    rw [dist_eq_norm, add_comm c, add_sub_cancel_right,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff, ← dist_eq_norm,
      add_mul, mul_assoc (p.1 : ℝ), div_mul_cancel₀ _ hd.ne']
  have hcont : Continuous f := by
    let U := z ⁻¹' B
    let V := z ⁻¹' T
    have hcover : U ∪ V = univ :=
      eq_univ_of_forall fun p => p.2.property
    apply continuousOn_univ.mp
    rw [← hcover, continuousOn_union_iff_of_isClosed (hB.isClosed.preimage hz)
      (hT.isClosed.preimage hz)]
    refine ⟨hz.continuousOn.congr (fun p hp => hfix p hp), ?_⟩
    have htime : ContinuousOn (fun p : X => (p.1 : ℝ)) V :=
      (continuous_subtypeVal.comp continuous_fst).continuousOn
    have hrad : ContinuousOn (fun p : X => R / dist (z p) c) V :=
      continuous_const.continuousOn.div (hz.dist continuous_const).continuousOn
        (fun p hp => (hr.trans_le (hdist hp)).ne')
    exact (continuousOn_const.add (((continuousOn_const.sub htime).add (htime.mul hrad)).smul
      (hz.sub continuous_const).continuousOn)).congr hmove
  have h0 (x : ↥A) : f (0, x) = x := by
    simp [f, radiate, z]
  have h1 (x : ↥A) : f (1, x) ∈ B := by
    rcases x.property with hx | ht
    · exact hfix (1, x) hx ▸ hx
    · exact Or.inr (by simpa only [mem_sphere, Set.Icc.coe_one, sub_self, zero_mul,
        one_mul, zero_add] using hin (1, x) ht)
  refine ⟨fun h => h.mono (fun _ hq => ⟨hq.1, fun hm => hq.2 (Or.inl hm)⟩), fun hj => ?_⟩
  have haR : a ∈ ball c R := ball_subset_ball hrR ha
  have hj' : JoinedIn Bᶜ a b := (joinedIn_ball_sdiff_iff_compl_union_sphere haR).mp hj
  have havoid {w : ℂ} (hwr : w ∈ ball c r) (hwB : w ∉ B) (p : X) : f p ≠ w := by
    rcases p.2.property with hp | hp
    · rw [hfix p hp]
      exact fun he => hwB (he ▸ hp)
    · have hfar : r ≤ dist (f p) c := by
        rw [hin p hp]
        nlinarith [mul_nonneg p.1.property.1 (sub_nonneg.mpr hrR),
          mul_nonneg (sub_nonneg.mpr p.1.property.2) (sub_nonneg.mpr (hdist hp))]
      exact fun he => (mem_ball.mp hwr).not_ge (he ▸ hfar)
  have hA := joinedIn_compl_of_homotopy_into (hB.union hT) ⟨f, hcont⟩ h0 h1
    (havoid ha hj'.source_mem) (havoid hb hj'.target_mem) hj'
  apply (joinedIn_ball_sdiff_iff_compl_union_sphere haR).mpr
  simpa only [A, B, union_right_comm P T (sphere c R)] using hA

end Cslib
