/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.GroupFirstTwo
import CslibFrontier.Foundations.LinearAlgebra.ExteriorPower.SplitWedge
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Equivalent
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierProductSectors
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierSector

/-!
# Exterior sectors of a merged supplier

A tensor sector for a sum of two subspaces is covered by the sectors for the two
individual subspaces, after grouping their two legs. The cover has one term for each
split of the exterior degree at the merged supplier.

## Main definitions

* `supplierSplitSector` groups the two supplier legs for one split of the degree.

## Main results

* `supplierSector_degreeSplits` gives the cover and the reverse restrictions.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Module Finset exteriorPower
open Cslib.ForMathlib.exteriorPower (exists_splitWedgeMap_sum splitWedgeMap splitWedgeMap_tmul)

namespace Cslib.PartyTensor

variable {K : Type*} [Field K] {n : ℕ}
variable {E : Type*} [AddCommGroup E] [Module K E]

private def copyIncl {A B : Submodule K E} (hAB : A ≤ B) (h : ℕ) :
    (Fin h → A) →ₗ[K] (Fin h → B) :=
  LinearMap.piMap (fun _ => Submodule.inclusion hAB)

private theorem copyIncl_joint (A B : Submodule K E) (h : ℕ) :
    (copyIncl (le_sup_left : A ≤ A ⊔ B) h).range ⊔
      (copyIncl (le_sup_right : B ≤ A ⊔ B) h).range = ⊤ := by
  apply top_unique
  intro z _
  have hsplit (i : Fin h) := (Submodule.mem_sup.mp (z i).property)
  choose x hx y hy he using hsplit
  apply Submodule.mem_sup.mpr
  exact ⟨_, ⟨fun i => ⟨x i, hx i⟩, rfl⟩, _, ⟨fun i => ⟨y i, hy i⟩, rfl⟩,
    funext (fun i => Subtype.ext (he i))⟩

private theorem split_input_product (A B : Submodule K E) (h d : ℕ) (j : Fin (d + 1))
    (x : ⋀[K]^(j : ℕ) (Fin h → A)) (y : ⋀[K]^(d - j) (Fin h → B)) :
    let f := copyIncl (le_sup_left : A ≤ A ⊔ B) h
    let g := copyIncl (le_sup_right : B ≤ A ⊔ B) h
    let inc := fun (U : Submodule K E) => LinearMap.piMap (fun _ : Fin h => U.subtype)
    (exteriorPower.map d (inc (A ⊔ B)) (splitWedgeMap f g d j (x ⊗ₜ[K] y)) :
      ExteriorAlgebra K (Fin h → E)) =
      (exteriorPower.map j (inc A) x : ExteriorAlgebra K (Fin h → E)) *
        exteriorPower.map (d - j) (inc B) y := by
  dsimp only
  rw [exteriorPower.coe_map, splitWedgeMap_tmul]
  simp only [map_mul, exteriorPower.coe_map, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  rfl

private theorem head_basis_cover
    {X : Type*} [AddCommGroup X] [Module K X]
    {ι : Type} [Fintype ι] (S : PartyTensor K (Fin (n + 1))) (T : ι → PartyTensor K (Fin (n + 1)))
    (e : ∀ j (i : Fin n), S.Index i.succ ≃ (T j).Index i.succ)
    (L : (∀ i : Fin n, S.Index i.succ) → X →ₗ[K] K)
    (w : Basis (S.Index 0) K X) (b : ∀ j, (T j).Index 0 → X)
    (span : ∀ u, ∃ c : ∀ j, (T j).Index 0 → K, w u = ∑ j, ∑ t, c j t • b j t)
    (hs : ∀ x, S.entry x = L (fun i => x i.succ) (w (x 0)))
    (ht : ∀ j t z, (T j).entry (Fin.cons t (fun i => e j i (z i))) = L z (b j t)) :
    S.CoveredBy T ∧ ∀ j, T j ≤ S := by
  constructor
  · choose c hc using span
    apply coveredBy_of_head_expansion S T (fun j u t => c u j t) (fun j i => e j i)
    intro x
    rw [hs, hc (x 0)]
    simp only [map_sum, map_smul, smul_eq_mul, ht]
  · intro j
    apply le_of_head_matrix (T j) S (fun u t => w.repr (b j u) t) (fun i => (e j i).symm)
    intro x
    let z (i : Fin n) := (e j i).symm (x i.succ)
    have he : Fin.cons (x 0) (fun i => e j i (z i)) = x := by
      simp only [z, Equiv.apply_symm_apply]
      exact Fin.cons_self_tail x
    rw [← he, ht]
    simp only [hs, Fin.cons_zero, Fin.cons_succ, Equiv.symm_apply_apply]
    conv_lhs => rw [← w.sum_repr (b j (x 0))]
    simp only [map_sum, map_smul, smul_eq_mul]

variable [FiniteDimensional K E]

private abbrev WedgeSpace (U : Submodule K E) (h p : ℕ) := ⋀[K]^p (Fin h → U)

private abbrev Letter (U : Submodule K E) (h p : ℕ) := Fin (finrank K (WedgeSpace U h p))

private noncomputable def letters (U : Submodule K E) (h p : ℕ) :
    Basis (Letter U h p) K (WedgeSpace U h p) := finBasis K _

private noncomputable def inclusion (U : Submodule K E) (h p : ℕ) :
    WedgeSpace U h p →ₗ[K] ExteriorAlgebra K (Fin h → E) :=
  (⋀[K]^p (Fin h → E)).subtype.comp (exteriorPower.map p (LinearMap.piMap fun _ => U.subtype))

private noncomputable def letterImage (U : Submodule K E) (h p : ℕ) (t : Letter U h p) :=
  inclusion U h p (letters U h p t)

private theorem supplierSector_entry (C : Fin n → Submodule K E) (h : ℕ) (p : Fin n → ℕ)
    (v : ⋀[K]^(finrank K (Fin h → E)) (Fin h → E) ≃ₗ[K] K)
    (x : ∀ i, (supplierSector C h p v).Index i) :
    (supplierSector C h p v).entry x =
      topFunctional v (List.ofFn (fun i => letterImage (C i) h (p i) (x i))).prod := rfl

private def headTable (α : Type) (β : Fin n → Type) [Fintype α] [DecidableEq α]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (val : α → (∀ i, β i) → K) : PartyTensor K (Fin (n + 1)) where
  Index := Fin.cases (motive := fun _ => Type) α β
  fintype := Fin.cases ‹Fintype α› (fun i => inferInstanceAs (Fintype (β i)))
  decEq := Fin.cases ‹DecidableEq α› (fun i => inferInstanceAs (DecidableEq (β i)))
  entry x := val (x 0) (fun i => x i.succ)

private noncomputable def tailProduct (C : Fin n → Submodule K E) (h : ℕ) (q : Fin n → ℕ)
    (z : ∀ i, Letter (C i) h (q i)) : ExteriorAlgebra K (Fin h → E) :=
  (List.ofFn fun i => letterImage (C i) h (q i) (z i)).prod

private theorem one_head (A : Submodule K E) (C : Fin n → Submodule K E) (h d : ℕ)
    (q : Fin n → ℕ) (v : ⋀[K]^(finrank K (Fin h → E)) (Fin h → E) ≃ₗ[K] K) :
    AntisymmRel (· ≤ ·) (supplierSector (Fin.cases A C) h (Fin.cases d q) v)
      (headTable (Letter A h d) (fun i => Letter (C i) h (q i))
        (fun t z => topFunctional v (letterImage A h d t * tailProduct C h q z))) := by
  let S := supplierSector (Fin.cases A C) h (Fin.cases d q) v
  let T := headTable (Letter A h d) (fun i => Letter (C i) h (q i))
    (fun t z => topFunctional v (letterImage A h d t * tailProduct C h q z))
  let e : ∀ i, S.Index i ≃ T.Index i := by
    intro i
    cases i using Fin.cases <;>
      dsimp only [S, T, supplierSector, exteriorSectorTensor, multilinearTensor, headTable,
        groupFirstTwo, Fin.cases_zero, Fin.cases_succ] <;> exact Equiv.refl _
  apply antisymmRel_of_equiv e
  intro x
  dsimp only [S, T, e, headTable]
  rw [supplierSector_entry]
  simp only [List.ofFn_succ, List.prod_cons, Fin.cases_zero, Fin.cases_succ]
  rfl

private theorem two_heads (A B : Submodule K E) (C : Fin n → Submodule K E) (h a b : ℕ)
    (q : Fin n → ℕ) (v : ⋀[K]^(finrank K (Fin h → E)) (Fin h → E) ≃ₗ[K] K) :
    AntisymmRel (· ≤ ·) (groupFirstTwo (supplierSector (Fin.cases A (Fin.cases B C)) h
      (Fin.cases a (Fin.cases b q)) v))
      (headTable (Letter A h a × Letter B h b) (fun i => Letter (C i) h (q i))
        (fun t z => topFunctional v (letterImage A h a t.1 * (letterImage B h b t.2 *
          tailProduct C h q z)))) := by
  let S := groupFirstTwo (supplierSector (Fin.cases A (Fin.cases B C)) h
    (Fin.cases a (Fin.cases b q)) v)
  let T := headTable (Letter A h a × Letter B h b) (fun i => Letter (C i) h (q i))
    (fun t z => topFunctional v (letterImage A h a t.1 * (letterImage B h b t.2 *
      tailProduct C h q z)))
  let e : ∀ i, S.Index i ≃ T.Index i := by
    intro i
    cases i using Fin.cases <;>
      dsimp only [S, T, supplierSector, exteriorSectorTensor, multilinearTensor, headTable,
        groupFirstTwo, Fin.cases_zero, Fin.cases_succ] <;> exact Equiv.refl _
  apply antisymmRel_of_equiv e
  intro x
  dsimp only [S, T, e, groupFirstTwo, headTable]
  rw [supplierSector_entry]
  simp only [List.ofFn_succ, List.prod_cons, Fin.cases_zero, Fin.cases_succ]
  rfl

/-- The two separate supplier sectors with degrees summing to `d`, viewed as a tensor
with one joint leg for the two suppliers. -/
@[expose] noncomputable def supplierSplitSector (A B : Submodule K E) (C : Fin n → Submodule K E)
    (h d : ℕ) (q : Fin n → ℕ) (v : ⋀[K]^(finrank K (Fin h → E)) (Fin h → E) ≃ₗ[K] K)
    (j : Fin (d + 1)) : PartyTensor K (Fin (n + 1)) :=
  groupFirstTwo (supplierSector (Fin.cases A (Fin.cases B C)) h
    (Fin.cases (j : ℕ) (Fin.cases (d - j) q)) v)

/-- At fixed merged degree, the separate degree splits cover the merged supplier sector,
and each individual split is a restriction of that merged sector. -/
theorem supplierSector_degreeSplits (A B : Submodule K E) (C : Fin n → Submodule K E)
    (h d : ℕ) (q : Fin n → ℕ) (v : ⋀[K]^(finrank K (Fin h → E)) (Fin h → E) ≃ₗ[K] K) :
    let S := supplierSector (Fin.cases (A ⊔ B) C) h (Fin.cases d q) v
    let T := supplierSplitSector A B C h d q v
    S.CoveredBy T ∧ ∀ j, T j ≤ S := by
  let tail (i : Fin n) := Letter (C i) h (q i)
  let L (z : ∀ i, tail i) :=
    (topFunctional v).comp
      ((LinearMap.mulRight K (tailProduct C h q z)).comp (inclusion (A ⊔ B) h d))
  let w := letters (A ⊔ B) h d
  let f := copyIncl (le_sup_left : A ≤ A ⊔ B) h
  let g := copyIncl (le_sup_right : B ≤ A ⊔ B) h
  let a (j : Fin (d + 1)) := letters A h (j : ℕ)
  let b (j : Fin (d + 1)) := letters B h (d - j)
  let block (j : Fin (d + 1)) (t : Letter A h j × Letter B h (d - j)) :=
    splitWedgeMap f g d j (a j t.1 ⊗ₜ[K] b j t.2)
  let S := headTable (Letter (A ⊔ B) h d) tail (fun t z => L z (w t))
  let T (j : Fin (d + 1)) := headTable (Letter A h j × Letter B h (d - j)) tail
    (fun t z => topFunctional v (letterImage A h j t.1 * (letterImage B h (d - j) t.2 *
      tailProduct C h q z)))
  have hS := one_head (A ⊔ B) C h d q v
  have hT (j : Fin (d + 1)) := two_heads A B C h j (d - j) q v
  suffices main : S.CoveredBy T ∧ ∀ j, T j ≤ S from
    ⟨(main.1.mono (fun j => (hT j).2)).of_le hS.1,
      fun j => (hT j).1.trans ((main.2 j).trans hS.2)⟩
  apply head_basis_cover S T (fun _ _ => Equiv.refl _) L w block
  · intro u
    exact exists_splitWedgeMap_sum f g (copyIncl_joint A B h) d a b (w u)
  · intro x
    rfl
  · intro j t z
    have hh := split_input_product A B h d j (a j t.1) (b j t.2)
    exact congrArg (topFunctional v) ((mul_assoc _ _ _).symm.trans
      (congrArg (· * tailProduct C h q z) hh.symm))

end Cslib.PartyTensor
