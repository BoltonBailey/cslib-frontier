/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Topology/MetricSpace/Brouwer.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Homotopy.Contractible
import CslibFrontier.Foundations.Analysis.Brouwer.NoRetraction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma

/-!
# Topological consequences of the no-retraction theorem

Using `Cslib.Brouwer.subset_image_of_eqOn_frontier` from
`CslibFrontier.Foundations.Analysis.Brouwer.NoRetraction`, we establish standard topological
consequences:

* `Cslib.Brouwer.not_contractibleSpace_frontier`: the frontier of a compact set with nonempty
  interior in a real normed space is not contractible (proved by pasting a nullhomotopy of the
  identity on `frontier K` with a constant map on `{1} × K`, extending to `[0, 1] × K` via
  Tietze's extension theorem, separating the preimage of an interior point from `frontier K` via
  Urysohn's lemma, and applying `Cslib.Brouwer.subset_image_of_eqOn_frontier`).
* `Cslib.Brouwer.not_contractibleSpace_sphere`: a sphere of positive radius in a
  finite-dimensional real normed space is not contractible.
-/

public section

open Set Function Metric Topology

namespace Cslib.Brouwer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The frontier of a compact set with nonempty interior in a real normed space is not
contractible. -/
theorem not_contractibleSpace_frontier {K : Set E} (hcomp : IsCompact K)
    (hint : (interior K).Nonempty) : ¬ ContractibleSpace ↥(frontier K) := by
  classical
  intro _
  obtain ⟨c, hc⟩ := hint
  obtain ⟨p₀, ⟨H⟩⟩ := id_nullhomotopic ↥(frontier K)
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  have : FiniteDimensional ℝ E := FiniteDimensional.of_isCompact_closedBall ℝ hε
    (hcomp.of_isClosed_subset isClosed_closedBall hball)
  have : TietzeExtension E :=
    .of_homeo (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hcomp
  let frK : Set ↥K := Subtype.val ⁻¹' frontier K
  have hfrK : IsClosed frK := isClosed_frontier.preimage continuous_subtypeVal
  let s₁ : Set (unitInterval × ↥K) := univ ×ˢ frK
  let s₂ : Set (unitInterval × ↥K) := ({1} : Set unitInterval) ×ˢ univ
  let h₀ : unitInterval × ↥K → E := fun p =>
    if hx : p.2.val ∈ frontier K then (H (p.1, ⟨p.2.val, hx⟩)).val else p₀.val
  have h₀_one {p : unitInterval × ↥K} (hp : p.1 = 1) : h₀ p = p₀.val := by
    dsimp only [h₀]
    split_ifs with hx
    · rw [hp, H.apply_one]; rfl
    · rfl
  have hs₁_cont : ContinuousOn h₀ s₁ := continuousOn_iff_continuous_domRestrict.mpr <| by
    have hdom : s₁.domRestrict h₀ = fun p => (H (p.val.1, ⟨p.val.2.val, p.property.2⟩)).val :=
      funext fun p => dite_eq_left p.property.2
    exact hdom ▸ by fun_prop
  have hs₂_cont : ContinuousOn h₀ s₂ :=
    (continuousOn_const : ContinuousOn (fun _ => p₀.val) s₂).congr fun _ hp => h₀_one hp.1
  let hS : C(↥(s₁ ∪ s₂), E) := ⟨(s₁ ∪ s₂).domRestrict h₀,
    continuousOn_iff_continuous_domRestrict.mp (hs₁_cont.union_of_isClosed hs₂_cont
      (isClosed_univ.prod hfrK) (isClosed_singleton.prod isClosed_univ))⟩
  obtain ⟨G, hG⟩ := hS.exists_restrict_eq
    ((isClosed_univ.prod hfrK).union (isClosed_singleton.prod isClosed_univ))
  have hG_fr (t : unitInterval) (x : ↥K) (hx : x.val ∈ frontier K) :
      G (t, x) = (H (t, ⟨x.val, hx⟩)).val := by
    simpa [hS, h₀, hx] using DFunLike.congr_fun hG ⟨(t, x), Or.inl ⟨mem_univ _, hx⟩⟩
  have hG_one (x : ↥K) : G (1, x) = p₀.val :=
    (DFunLike.congr_fun hG ⟨(1, x), Or.inr ⟨rfl, mem_univ _⟩⟩).trans (h₀_one rfl)
  let F : Set ↥K := Prod.snd '' {p : unitInterval × ↥K | G p = c}
  have hF_closed : IsClosed F :=
    ((isClosed_singleton.preimage G.continuous).isCompact.image continuous_snd).isClosed
  have hF_disj : Disjoint F frK := Set.disjoint_left.2 fun x ⟨⟨t, _⟩, hGc, rfl⟩ hxfr =>
    ((hGc ▸ hG_fr t x hxfr ▸ (H (t, ⟨x.val, hxfr⟩)).property : c ∈ frontier K)).2 hc
  obtain ⟨ψ₀, hψ₀, hψ₁, hψ_mem⟩ :=
    exists_continuous_zero_one_of_isClosed hfrK hF_closed hF_disj.symm
  let ψ : C(↥K, unitInterval) := ⟨fun x => ⟨ψ₀ x, hψ_mem x⟩, ψ₀.continuous.subtype_mk _⟩
  let f : E → E := fun x => if hx : x ∈ K then G (ψ ⟨x, hx⟩, ⟨x, hx⟩) else x
  have hf_cont : ContinuousOn f K := continuousOn_iff_continuous_domRestrict.mpr <| by
    have hdom : K.domRestrict f = fun x => G (ψ x, x) := funext fun x => by simp [f, x.property]
    exact hdom ▸ G.continuous.comp (ψ.continuous.prodMk continuous_id)
  have hf_fix : ∀ x ∈ frontier K, f x = x := fun x hx => by
    have hxK : x ∈ K := hcomp.isClosed.frontier_subset hx
    have hψx : ψ ⟨x, hxK⟩ = 0 := Subtype.ext (hψ₀ hx)
    simp [f, hxK, hψx, hG_fr 0 ⟨x, hxK⟩ hx, H.apply_zero]
  obtain ⟨x, hxK, hfx⟩ := subset_image_of_eqOn_frontier hcomp hf_cont hf_fix (interior_subset hc)
  have hψx : ψ ⟨x, hxK⟩ = 1 :=
    Subtype.ext (hψ₁ ⟨(ψ ⟨x, hxK⟩, ⟨x, hxK⟩), by simpa [f, hxK] using hfx, rfl⟩)
  exact p₀.property.2 ((by simpa [f, hxK, hψx, hG_one] using hfx.symm : c = p₀.val) ▸ hc)

/-- A sphere of positive radius in a finite-dimensional real normed space is not contractible. -/
theorem not_contractibleSpace_sphere [FiniteDimensional ℝ E] (c : E) {R : ℝ} (hR : 0 < R) :
    ¬ ContractibleSpace ↥(sphere c R) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  rw [← frontier_closedBall c hR.ne']
  exact not_contractibleSpace_frontier (isCompact_closedBall c R)
    ⟨c, ball_subset_interior_closedBall (mem_ball_self hR)⟩

end Cslib.Brouwer
