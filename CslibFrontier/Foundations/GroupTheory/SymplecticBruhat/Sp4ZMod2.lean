/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.SymplecticBasic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.SymplecticGroup
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Dickson's Exceptional Isomorphism `Sp_4(𝔽_2) ≃* S_6`

Computable construction of L. E. Dickson's exceptional isomorphism
`SympMatGroup 2 (ZMod 2) ≃* Equiv.Perm (Fin 6)` and the resulting structural properties of
`Sp_4(𝔽_2)`.

## Main definitions

* `sympMatGroup_two_zmod2_mulEquiv_perm6`: computable multiplicative equivalence
  `SympMatGroup 2 (ZMod 2) ≃* Equiv.Perm (Fin 6)`.

## Main results

* `sympMatGroup_two_zmod2_card`: `Fintype.card (SympMatGroup 2 (ZMod 2)) = 720`.
* `not_isSimpleGroup_sympMatGroup_two_zmod2`: `Sp_4(𝔽_2)` is not simple.
* `nonempty_sympMatGroup_two_zmod2_derived_mulEquiv_alternating`: the derived subgroup of
  `Sp_4(𝔽_2)` is isomorphic to `alternatingGroup (Fin 6)`.
* `isSimpleGroup_sympMatGroup_two_zmod2_derived`: the derived subgroup of `Sp_4(𝔽_2)` is simple.
* `natCard_sympMatGroup_two_zmod2_derived`: the derived subgroup of `Sp_4(𝔽_2)` has order `360`.

## Implementation notes

`S_6` acts by coordinate permutation on the 4-dimensional symplectic quotient `E / ⟨1⟩` of the
even-weight hyperplane `E ⊆ (ZMod 2)^6`, equipped with the standard dot product. An explicit
Darboux basis `sp4Basis6` gives an injective homomorphism `permToSp4Hom : S_6 →* Sp_4(𝔽_2)`;
combining injectivity with `|Sp_4(𝔽_2)| = 720 = |S_6|` yields bijectivity, and `finsetUnique`
inverts the bijection computably without `Classical.choose`.

## References

* L. E. Dickson, *Linear Groups with an Exposition of the Galois Field Theory*, Teubner (1901).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.SymplecticPSLAndBruhat

open scoped BigOperators Matrix

section ComputableUnique

private lemma ndrec_heq {α : Sort*} {a b : α} (h : a = b) {motive : α → Sort*} (x : motive a) :
    HEq (Eq.ndrec x h) x := by
  subst h
  rfl

private def multisetUnique {α : Type*} (m : Multiset α) : (∃! a : α, a ∈ m) → α :=
  Quot.rec
    (motive := fun m : Multiset α => (∃! a : α, a ∈ m) → α)
    (fun l hl => match l with
      | a :: _ => a
      | [] => False.elim (by
          rcases hl with ⟨_, ha, _⟩
          exact List.not_mem_nil (Multiset.mem_coe.mp ha)))
    (fun l₁ l₂ hperm => by
      apply eq_of_heq
      refine (ndrec_heq (motive := fun m : Multiset α => (∃! a : α, a ∈ m) → α)
        (Quot.sound hperm) _).trans ?_
      have hcast : ∀ {p q : Prop} (hpq : p = q) (f : p → α) (g : q → α),
          (∀ (x : p) (y : q), f x = g y) → HEq f g := by
        rintro p _ rfl f g hfg
        exact heq_of_eq (funext fun x => hfg x x)
      refine hcast (propext (existsUnique_congr fun a => ?_)) _ _ ?_
      · exact Multiset.mem_coe.trans (hperm.mem_iff.trans Multiset.mem_coe.symm)
      · intro hl₁ hl₂
        cases l₁ with
        | nil =>
          exact False.elim (by
            rcases hl₁ with ⟨_, ha, _⟩
            exact List.not_mem_nil (Multiset.mem_coe.mp ha))
        | cons a₁ t₁ =>
          cases l₂ with
          | nil =>
            exact False.elim (by
              rcases hl₂ with ⟨_, ha, _⟩
              exact List.not_mem_nil (Multiset.mem_coe.mp ha))
          | cons a₂ t₂ =>
            rcases hl₁ with ⟨a, _, huniq⟩
            exact (huniq a₁ (Multiset.mem_coe.mpr List.mem_cons_self)).trans
              (huniq a₂ (Multiset.mem_coe.mpr (hperm.symm.subset List.mem_cons_self))).symm)
    m

private lemma multisetUnique_mem {α : Type*} (m : Multiset α) (h : ∃! a : α, a ∈ m) :
    multisetUnique m h ∈ m := by
  induction m using Quot.ind with
  | _ l =>
    cases l with
    | nil =>
      exact False.elim (by
        rcases h with ⟨_, ha, _⟩
        exact List.not_mem_nil ha)
    | cons a t => exact Multiset.mem_coe.mpr List.mem_cons_self

private def finsetUnique {α : Type*} (s : Finset α) (h : ∃! a : α, a ∈ s) : α :=
  multisetUnique s.val h

private lemma finsetUnique_mem {α : Type*} (s : Finset α) (h : ∃! a : α, a ∈ s) :
    finsetUnique s h ∈ s :=
  multisetUnique_mem s.val h

end ComputableUnique

section PermAction

/-- Darboux basis of the even-weight quotient `E / ⟨1⟩ ⊆ (ZMod 2)^6`. -/
private def sp4Basis6 : Fin 4 → Fin 6 → ZMod 2
  | 0 => ![1, 1, 0, 0, 0, 0]
  | 1 => ![0, 0, 1, 1, 0, 0]
  | 2 => ![0, 1, 0, 0, 0, 1]
  | 3 => ![0, 0, 0, 1, 1, 0]

private def sp4JIdx : Fin 4 → Fin 4
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1

private def permAct6 (σ : Equiv.Perm (Fin 6)) (v : Fin 6 → ZMod 2) : Fin 6 → ZMod 2 :=
  fun x => v (σ⁻¹ x)

private lemma sp4Basis6_sum (i : Fin 4) : ∑ x : Fin 6, sp4Basis6 i x = 0 := by
  fin_cases i <;> decide

private lemma sp4Basis6_dot (i j : Fin 4) :
    sp4Basis6 i ⬝ᵥ sp4Basis6 j = darbouxSympForm 2 (ZMod 2) i j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma decomp_even6 : ∀ v : Fin 6 → ZMod 2, ∑ x : Fin 6, v x = 0 →
    v = (∑ i : Fin 4, (v ⬝ᵥ sp4Basis6 (sp4JIdx i)) • sp4Basis6 i) +
      (v 0 + v 1 + v 5) • (fun _ : Fin 6 => (1 : ZMod 2)) := by
  decide

private lemma permAct6_dot (σ : Equiv.Perm (Fin 6)) (u v : Fin 6 → ZMod 2) :
    permAct6 σ u ⬝ᵥ permAct6 σ v = u ⬝ᵥ v := by
  simp only [dotProduct, permAct6]
  exact Equiv.sum_comp σ⁻¹ (fun x => u x * v x)

private lemma permAct6_sum (σ : Equiv.Perm (Fin 6)) (v : Fin 6 → ZMod 2) :
    ∑ x : Fin 6, permAct6 σ v x = ∑ x : Fin 6, v x :=
  Equiv.sum_comp σ⁻¹ v

private def permToSp4Mat (σ : Equiv.Perm (Fin 6)) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j => permAct6 σ (sp4Basis6 j) ⬝ᵥ sp4Basis6 (sp4JIdx i)

private lemma permToSp4Mat_one : permToSp4Mat 1 = 1 := by
  ext i j
  simp only [permToSp4Mat, Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma permAct6_decomp_dot (σ : Equiv.Perm (Fin 6)) {v : Fin 6 → ZMod 2}
    (hv : ∑ x : Fin 6, v x = 0) (k : Fin 4) :
    permAct6 σ v ⬝ᵥ sp4Basis6 (sp4JIdx k) =
      ∑ i : Fin 4, (v ⬝ᵥ sp4Basis6 (sp4JIdx i)) * permToSp4Mat σ k i := by
  have hlin : permAct6 σ
      ((∑ i : Fin 4, (v ⬝ᵥ sp4Basis6 (sp4JIdx i)) • sp4Basis6 i) +
        (v 0 + v 1 + v 5) • fun _ => (1 : ZMod 2)) =
      (∑ i : Fin 4, (v ⬝ᵥ sp4Basis6 (sp4JIdx i)) • permAct6 σ (sp4Basis6 i)) +
        (v 0 + v 1 + v 5) • fun _ => (1 : ZMod 2) := by
    ext x
    simp [permAct6]
  have hconst0 : (fun _ : Fin 6 => (1 : ZMod 2)) ⬝ᵥ sp4Basis6 (sp4JIdx k) = 0 := by
    simp [dotProduct, sp4Basis6_sum]
  conv_lhs => rw [decomp_even6 v hv]
  rw [hlin, add_dotProduct, smul_dotProduct, sum_dotProduct, hconst0, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct, smul_eq_mul]
  rfl

private lemma permToSp4Mat_mul (σ τ : Equiv.Perm (Fin 6)) :
    permToSp4Mat (σ * τ) = permToSp4Mat σ * permToSp4Mat τ := by
  ext i j
  simp only [permToSp4Mat, Matrix.of_apply, Matrix.mul_apply]
  have hact : permAct6 (σ * τ) (sp4Basis6 j) = permAct6 σ (permAct6 τ (sp4Basis6 j)) :=
    funext fun x => rfl
  have heven : ∑ x : Fin 6, permAct6 τ (sp4Basis6 j) x = 0 := by
    rw [permAct6_sum, sp4Basis6_sum]
  rw [hact, permAct6_decomp_dot σ heven i]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

private lemma permToSp4Mat_isSymp (σ : Equiv.Perm (Fin 6)) :
    IsSympMatrix (m := 2) (permToSp4Mat σ) := by
  unfold IsSympMatrix
  ext i j
  rw [← sp4Basis6_dot i j, ← permAct6_dot σ]
  have hev (k : Fin 4) : ∑ x : Fin 6, permAct6 σ (sp4Basis6 k) x = 0 := by
    rw [permAct6_sum, sp4Basis6_sum]
  have hc0 (k : Fin 4) : (fun _ : Fin 6 => (1 : ZMod 2)) ⬝ᵥ sp4Basis6 k = 0 := by
    simp [dotProduct, sp4Basis6_sum]
  have hc0' (k : Fin 4) : sp4Basis6 k ⬝ᵥ (fun _ : Fin 6 => (1 : ZMod 2)) = 0 := by
    rw [dotProduct_comm]
    exact hc0 k
  have hcc : (fun _ : Fin 6 => (1 : ZMod 2)) ⬝ᵥ (fun _ : Fin 6 => (1 : ZMod 2)) = 0 := by decide
  conv_rhs =>
    rw [decomp_even6 (permAct6 σ (sp4Basis6 i)) (hev i),
        decomp_even6 (permAct6 σ (sp4Basis6 j)) (hev j)]
  simp only [add_dotProduct, dotProduct_add, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hc0, hc0', hcc, mul_zero, Finset.sum_const_zero, add_zero,
    sp4Basis6_dot]
  sum_ring [Matrix.mul_apply, Matrix.transpose_apply, permToSp4Mat, Matrix.of_apply]

private def permToSp4Hom : Equiv.Perm (Fin 6) →* SympMatGroup 2 (ZMod 2) where
  toFun σ := ⟨sympMatrixToUnit (m := 2) (permToSp4Mat σ) (permToSp4Mat_isSymp σ),
    (mem_sympMatGroup_iff _).mpr <| by
      rw [sympMatrixToUnit_val]
      exact permToSp4Mat_isSymp σ⟩
  map_one' := Subtype.ext <| Units.ext <| by
    rw [sympMatrixToUnit_val]
    exact permToSp4Mat_one
  map_mul' σ τ := Subtype.ext <| Units.ext <| by
    change (sympMatrixToUnit (m := 2) (permToSp4Mat (σ * τ)) _).val =
      (sympMatrixToUnit (m := 2) (permToSp4Mat σ) _).val *
        (sympMatrixToUnit (m := 2) (permToSp4Mat τ) _).val
    simp only [sympMatrixToUnit_val]
    exact permToSp4Mat_mul σ τ

private lemma permToSp4Hom_injective : Function.Injective permToSp4Hom := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hmat : permToSp4Mat σ = 1 := by
    simpa only [permToSp4Hom, MonoidHom.coe_mk, OneHom.coe_mk, sympMatrixToUnit_val,
      Subgroup.coe_one, Units.val_one] using
      congrArg (fun g : SympMatGroup 2 (ZMod 2) => g.val.val) hσ
  let ones : Fin 6 → ZMod 2 := fun _ => 1
  have hfix : ∀ v : Fin 6 → ZMod 2, ∑ x : Fin 6, v x = 0 →
      permAct6 σ v = v ∨ permAct6 σ v = v + ones := by
    intro v hv
    have hcoord (k : Fin 4) : permAct6 σ v ⬝ᵥ sp4Basis6 (sp4JIdx k) =
        v ⬝ᵥ sp4Basis6 (sp4JIdx k) := by
      rw [permAct6_decomp_dot σ hv k, hmat]
      simp [Matrix.one_apply]
    have hv1 := decomp_even6 v hv
    have hv2 := decomp_even6 (permAct6 σ v) (by rw [permAct6_sum, hv])
    simp_rw [hcoord] at hv2
    have hcases : ∀ x y : ZMod 2, y = x ∨ y = x + 1 := by decide
    rcases hcases (v 0 + v 1 + v 5) (permAct6 σ v 0 + permAct6 σ v 1 + permAct6 σ v 5) with hd | hd
    · left
      rw [hv2, hd, ← hv1]
    · right
      rw [hv2, hd, add_smul, one_smul, ← add_assoc, ← hv1]
  -- Test on `e_a + e_c`: evaluating at `σ a` rules out `v`, and evaluating at a point outside
  -- `{a, c, σ a, σ c}` rules out `v + ones`.
  by_contra hne
  obtain ⟨a, ha⟩ : ∃ a : Fin 6, σ a ≠ a := by
    by_contra hall
    push Not at hall
    exact hne (Equiv.ext hall)
  have hex_c : ∀ x y : Fin 6, ∃ c : Fin 6, c ≠ x ∧ c ≠ y := by decide
  obtain ⟨c, hca, hcsa⟩ := hex_c a (σ a)
  let v : Fin 6 → ZMod 2 := Pi.single a 1 + Pi.single c 1
  have hv_sum : ∑ x : Fin 6, v x = 0 := by
    simp only [v, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    decide
  rcases hfix v hv_sum with heq | heq
  · have hval := congrFun heq (σ a)
    simp [permAct6, v, ha, hcsa.symm, hca.symm] at hval
  · have hcard :
        ({a, c, σ a, σ c} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card :=
      calc ({a, c, σ a, σ c} : Finset (Fin 6)).card
          ≤ 4 := (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
            (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
            (Finset.card_insert_le _ _).trans (by simp)
        _ < (Finset.univ : Finset (Fin 6)).card := by decide
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    obtain ⟨hda, hdc, hdsa, hdsc⟩ := hd
    have hinv_a : σ.symm d ≠ a := fun h => hdsa ((Equiv.symm_apply_eq σ).mp h)
    have hinv_c : σ.symm d ≠ c := fun h => hdsc ((Equiv.symm_apply_eq σ).mp h)
    have hval := congrFun heq d
    simp [permAct6, v, ones, hda, hdc, hinv_a, hinv_c] at hval

end PermAction

/-- Exact finite-field order `|Sp_4(𝔽_2)| = 720`. -/
theorem sympMatGroup_two_zmod2_card : Fintype.card (SympMatGroup 2 (ZMod 2)) = 720 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [sympMatGroup_card 2 (ZMod 2), ZMod.card 2]
  decide

private lemma permToSp4Hom_bijective : Function.Bijective permToSp4Hom := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨permToSp4Hom_injective, ?_⟩
  rw [sympMatGroup_two_zmod2_card, Fintype.card_perm, Fintype.card_fin]
  decide

private lemma permToSp4Hom_fiber_unique (g : SympMatGroup 2 (ZMod 2)) :
    ∃! σ : Equiv.Perm (Fin 6),
      σ ∈ Finset.univ.filter fun τ : Equiv.Perm (Fin 6) => permToSp4Hom τ = g := by
  obtain ⟨σ, hσ⟩ := permToSp4Hom_bijective.right g
  refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩, fun τ hτ => ?_⟩
  exact permToSp4Hom_injective ((Finset.mem_filter.mp hτ).right.trans hσ.symm)

/-- L. E. Dickson's exceptional isomorphism `Sp_4(ZMod 2) ≃* S_6` (1901). -/
@[nolint defsWithUnderscore]
def sympMatGroup_two_zmod2_mulEquiv_perm6 :
    SympMatGroup 2 (ZMod 2) ≃* Equiv.Perm (Fin 6) where
  toFun g := finsetUnique
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 6) => permToSp4Hom σ = g)
    (permToSp4Hom_fiber_unique g)
  invFun := permToSp4Hom
  left_inv g := by
    have hmem := finsetUnique_mem
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 6) => permToSp4Hom σ = g)
      (permToSp4Hom_fiber_unique g)
    exact (Finset.mem_filter.mp hmem).right
  right_inv σ := by
    have hmem := finsetUnique_mem
      (Finset.univ.filter fun τ : Equiv.Perm (Fin 6) => permToSp4Hom τ = permToSp4Hom σ)
      (permToSp4Hom_fiber_unique (permToSp4Hom σ))
    exact permToSp4Hom_injective (Finset.mem_filter.mp hmem).right
  map_mul' g₁ g₂ := by
    apply permToSp4Hom_injective
    have hleft : ∀ g : SympMatGroup 2 (ZMod 2),
        permToSp4Hom (finsetUnique
          (Finset.univ.filter fun σ : Equiv.Perm (Fin 6) => permToSp4Hom σ = g)
          (permToSp4Hom_fiber_unique g)) = g := fun g =>
      (Finset.mem_filter.mp (finsetUnique_mem _ (permToSp4Hom_fiber_unique g))).right
    rw [map_mul, hleft (g₁ * g₂), hleft g₁, hleft g₂]

private def sp4DerivedMulEquivAlternating :
    (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))),
      (⊤ : Subgroup (SympMatGroup 2 (ZMod 2)))⁆ : Subgroup (SympMatGroup 2 (ZMod 2))) ≃*
      alternatingGroup (Fin 6) :=
  let e := sympMatGroup_two_zmod2_mulEquiv_perm6
  have h5 : 5 ≤ Nat.card (Fin 6) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hcomm_map :
      ((⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))), ⊤⁆ :
        Subgroup (SympMatGroup 2 (ZMod 2)))).map e.toMonoidHom =
      alternatingGroup (Fin 6) := by
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ e.surjective]
    exact alternatingGroup.commutator_perm_eq h5
  (e.subgroupMap (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))), ⊤⁆ :
    Subgroup (SympMatGroup 2 (ZMod 2)))).trans (MulEquiv.subgroupCongr hcomm_map)

/-- The derived subgroup of `Sp_4(𝔽_2)` is isomorphic to `alternatingGroup (Fin 6)`. -/
theorem nonempty_sympMatGroup_two_zmod2_derived_mulEquiv_alternating :
    Nonempty ((⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))),
      (⊤ : Subgroup (SympMatGroup 2 (ZMod 2)))⁆ : Subgroup (SympMatGroup 2 (ZMod 2))) ≃*
        alternatingGroup (Fin 6)) :=
  ⟨sp4DerivedMulEquivAlternating⟩

/-- `Sp_4(𝔽_2)` is not simple (it has the index-`2` alternating derived subgroup). -/
theorem not_isSimpleGroup_sympMatGroup_two_zmod2 : ¬ IsSimpleGroup (SympMatGroup 2 (ZMod 2)) := by
  intro hS
  have hS6 : IsSimpleGroup (Equiv.Perm (Fin 6)) :=
    sympMatGroup_two_zmod2_mulEquiv_perm6.symm.isSimpleGroup
  have hA6_card : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  rcases hS6.eq_bot_or_eq_top_of_normal (alternatingGroup (Fin 6)) with hbot | htop
  · have h1 : Nat.card (alternatingGroup (Fin 6)) = 1 := by
      rw [hbot]
      exact Nat.card_unique
    omega
  · have h2 : (alternatingGroup (Fin 6)).index = 1 := by
      rw [htop, Subgroup.index_top]
    have hidx : (alternatingGroup (Fin 6)).index = 2 := alternatingGroup.index_eq_two
    omega

/-- The derived subgroup of `Sp_4(𝔽_2)` is simple. -/
theorem isSimpleGroup_sympMatGroup_two_zmod2_derived :
    IsSimpleGroup (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))),
      (⊤ : Subgroup (SympMatGroup 2 (ZMod 2)))⁆ : Subgroup (SympMatGroup 2 (ZMod 2))) := by
  have h5 : 5 ≤ Nat.card (Fin 6) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup h5
  exact sp4DerivedMulEquivAlternating.isSimpleGroup

/-- The derived subgroup of `Sp_4(𝔽_2)` has order `360`. -/
theorem natCard_sympMatGroup_two_zmod2_derived :
    Nat.card (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))),
      (⊤ : Subgroup (SympMatGroup 2 (ZMod 2)))⁆ : Subgroup (SympMatGroup 2 (ZMod 2))) = 360 := by
  rw [Nat.card_congr sp4DerivedMulEquivAlternating.toEquiv,
    nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

end Cslib.GroupTheory.SymplecticPSLAndBruhat
