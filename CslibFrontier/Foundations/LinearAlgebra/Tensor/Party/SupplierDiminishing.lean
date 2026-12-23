/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierCone
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierSpecialization
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierTransport

/-!
# Diminishing increments for exterior suppliers

Over an infinite field the exterior supplier value has diminishing increments: if two lists
`B` and `D` of suppliers are added to a common list `A` that spans the space, then the value
of `A, B, D` plus the value of `A` is at most the value of `A, B` plus the value of `A, D`.
This is the last rule that `Cslib.PartyTensor.SpectralSpace.toAdditiveSupplierValue` needs to
make the exterior value an additive supplier value for the threshold-rank calculus.

Place `A, B` in the first summand of `E × E` and `A, D` in the second. For nonzero `t` the
change of coordinates `(u, v) ↦ (u + v, t • v)` keeps the first summand and sends the second
to the graph of multiplication by `t`. The common suppliers also sit in the first summand
with the same labels, so their copies may stay in the second summand, and additivity on
direct sums gives the value of the right-hand side at every nonzero `t`. At `t = 0` the
suppliers of `D` land in the first summand, and the system splits as `A, B, D` in the first
summand and `A` in the second. The specialization bound at zero
(`Cslib.PartyTensor.SpectralSpace.supplierValue_range_le_at_zero`) compares the two.

## Main results

* `Cslib.PartyTensor.SpectralSpace.hasDiminishingIncrements`: over an infinite field the
  exterior supplier value has diminishing increments.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §8.1, “Exterior price rules”, last paragraph (p. 38)][OpenAI2026HamiltonianPermanent]
-/

public section

open Cslib.SubspaceExpr

universe u

namespace Cslib.PartyTensor.SpectralSpace

variable {K : Type u} {E X : Type*} [Field K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace K X)

private abbrev leftMap := LinearMap.inl K E E
private abbrev rightMap := LinearMap.inr K E E
private abbrev graphMap (t : K) := leftMap (K := K) (E := E) + t • rightMap

private def shear (t : K) (ht : t ≠ 0) : (E × E) ≃ₗ[K] (E × E) where
  toFun v := (v.1 + v.2, t • v.2)
  invFun v := (v.1 - t⁻¹ • v.2, t⁻¹ • v.2)
  left_inv v := by ext <;> simp [smul_smul, ht]
  right_inv v := by ext <;> simp [smul_smul, ht]
  map_add' v w := by ext <;> simp [smul_add, add_add_add_comm]
  map_smul' c v := by ext <;> simp [smul_add, smul_smul, mul_comm]

omit [FiniteDimensional K E] in
private theorem sup_graph (W : Submodule K E) (t : K) (ht : t ≠ 0) :
    W.map leftMap ⊔ W.map (graphMap t) = W.map leftMap ⊔ W.map rightMap := by
  rw [← LinearMap.prod_eq_sup_map W W]
  apply le_antisymm
  · apply sup_le
    · exact Submodule.map_le_iff_le_comap.mpr fun x hx => ⟨hx, W.zero_mem⟩
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := hv
      simpa [graphMap, leftMap, rightMap] using
        (show (x, t • x) ∈ W.prod W from ⟨hx, W.smul_mem t hx⟩)
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    let y' := t⁻¹ • y
    have hy' : y' ∈ W := W.smul_mem _ hy
    refine Submodule.mem_sup.mpr ⟨leftMap (x - y'), ⟨_, W.sub_mem hx hy', rfl⟩,
      graphMap t y', ⟨_, hy', rfl⟩, ?_⟩
    ext <;> simp [graphMap, leftMap, rightMap, y', smul_smul, ht]

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  (A : α → Submodule K E) (B : β → Submodule K E) (D : γ → Submodule K E)

/-- `A, B` in the first summand, then `A` along `u` and `D` along `v`. -/
private def four (u v : E →ₗ[K] E × E) : (α ⊕ β) ⊕ (α ⊕ γ) → Submodule K (E × E) :=
  Sum.elim (Sum.elim (fun i => (A i).map leftMap) (fun i => (B i).map leftMap))
    (Sum.elim (fun i => (A i).map u) (fun i => (D i).map v))

omit [FiniteDimensional K E] [Fintype α] [Fintype β] [Fintype γ] in
private theorem four_lab {L : Type*} (a : α → L) (b : β → L) (d : γ → L) (l : L) (u v) :
    labSum (four A B D u v) (Sum.elim (Sum.elim a b) (Sum.elim a d)) l =
      ((labSum A a l).map leftMap ⊔ (labSum B b l).map leftMap) ⊔
        ((labSum A a l).map u ⊔ (labSum D d l).map v) := by
  simp only [four, labSum_sumElim, labSum_map]

/-- Over an infinite field the exterior supplier value has diminishing increments: adding
lists `B` and `D` to a common spanning list `A`, the value of `A, B, D` plus the value of `A`
is at most the value of `A, B` plus the value of `A, D`. -/
theorem hasDiminishingIncrements [Infinite K] : S.HasDiminishingIncrements := by
  classical
  intro E _ _ _ α β γ _ _ _ A B D a b d hA
  let U := Sum.elim A B
  let V := Sum.elim A D
  let Z := Sum.elim U V
  let l := Sum.elim (Sum.elim a b) (Sum.elim a d)
  let both := Sum.elim U D
  let m := Sum.elim (Sum.elim a b) d
  let T₀ := Sum.elim (fun i => (both i).map leftMap) (fun j => (A j).map rightMap)
  have hb : ⨆ i, both i = ⊤ := by simp [both, U, iSup_sum, hA]
  have hzero (s) : labSum (four A B D rightMap leftMap) l s = labSum T₀ (Sum.elim m a) s := by
    simp only [l, four_lab, T₀, m, both, U, labSum_sumElim, labSum_map, Submodule.map_sup]
    ac_rfl
  have hspan : ⨆ i, four A B D rightMap leftMap i = ⊤ := by
    rw [← iSup_labSum _ l, funext hzero, iSup_labSum, iSup_sum]
    change (⨆ i, (both i).map leftMap) ⊔ (⨆ j, (A j).map rightMap) = ⊤
    rw [← Submodule.map_iSup, ← Submodule.map_iSup, hb, hA, Submodule.map_top, Submodule.map_top,
      LinearMap.range_inl, LinearMap.range_inr, Submodule.fst_sup_snd]
  let fBase : (α ⊕ β) ⊕ (α ⊕ γ) → E →ₗ[K] E × E :=
    Sum.elim (fun _ => leftMap) (Sum.elim (fun _ => rightMap) (fun _ => leftMap))
  let gBase : (α ⊕ β) ⊕ (α ⊕ γ) → E →ₗ[K] E × E :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => rightMap))
  let f i := (fBase i).comp (Z i).subtype
  let g i := (gBase i).comp (Z i).subtype
  have hf : (fun i => (f i).range) = four A B D rightMap leftMap := by
    funext i
    rcases i with (i | j) | (i | k) <;> simp [f, fBase, U, V, Z, four, LinearMap.range_comp]
  have hg (t : K) : (fun i => (f i + t • g i).range) = four A B D rightMap (graphMap t) := by
    funext i
    change ((fBase i).comp _ + t • (gBase i).comp _).range = _
    rw [← LinearMap.smul_comp, ← LinearMap.add_comp, LinearMap.range_comp]
    rcases i with (i | j) | (i | k) <;> simp [fBase, gBase, Z, U, V, four, graphMap]
  have hgeneric (t : K) (ht : t ≠ 0) : S.supplierValue (four A B D rightMap (graphMap t)) l =
      S.supplierValue U (Sum.elim a b) + S.supplierValue V (Sum.elim a d) := by
    let T := Sum.elim (fun i => (U i).map leftMap) (fun j => (V j).map rightMap)
    let e := shear (E := E) t ht
    have hl : e.toLinearMap.comp leftMap = leftMap := by ext x <;> simp [e, shear, leftMap]
    have hr : e.toLinearMap.comp rightMap = graphMap t := by
      ext x <;> simp [e, shear, graphMap, leftMap, rightMap]
    have he : (fun i => (T i).map e.toLinearMap) = four A B D (graphMap t) (graphMap t) := by
      funext i
      rcases i with (i | j) | (i | k) <;>
        simp only [T, U, V, four, Sum.elim_inl, Sum.elim_inr, ← Submodule.map_comp, hl, hr]
    have hcon (s) : labSum (four A B D rightMap (graphMap t)) l s =
        labSum (four A B D (graphMap t) (graphMap t)) l s := by
      simp only [l, four_lab]
      rw [sup_sup_sup_comm, sup_sup_sup_comm _ _ ((labSum A a s).map (graphMap t)),
        sup_graph _ t ht]
    rw [S.supplierValue_congr_labels _ _ _ _ hcon, ← he, S.supplierValue_map]
    exact S.supplierValue_productSummands U V _ _ (by simp [U, iSup_sum, hA])
      (by simp [V, iSup_sum, hA])
  have hval := S.supplierValue_range_le_at_zero f g l
    (fun t ht => (hg t) ▸ (hgeneric t ht).le) (hf ▸ hspan)
  rw [hf, S.supplierValue_congr_labels _ _ _ _ hzero] at hval
  exact (S.supplierValue_productSummands both A m a hb hA).symm.le.trans hval

end Cslib.PartyTensor.SpectralSpace
