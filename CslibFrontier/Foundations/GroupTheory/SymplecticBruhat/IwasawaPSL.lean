/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Iwasawa's Simplicity Criterion and All-Field Simplicity of `PSL_n(K)`

Iwasawa's primitive-action simplicity criterion (1941), all-field perfectness and center of
`SL_n(K)`, Jordan–Dickson–Iwasawa simplicity of `ProjSL n K` for `3 ≤ n`, finite-field orders of
`SL_n(F)` and `PSL_n(F)`, and Klein's simple group `PSL_3(𝔽_2)` of order `168`.

## Main definitions

* `ProjSL`: projective special linear group `PSL_n(K) := ProjectiveSpecialLinearGroup (Fin n) K`.

## Main results

* `iwasawa_primitive_simplicity`: Iwasawa's primitive-action simplicity criterion.
* `sl_commutator_eq_top`: `SL_n(K)` is perfect for `3 ≤ n` over every field `K`.
* `mem_center_sl_iff`: exact scalar center characterization of `SL_n(K)`.
* `projSL_isSimpleGroup_all_fields`: `PSL_n(K)` is simple for every `3 ≤ n` and every field `K`.
* `natCard_sl_finite`, `natCard_center_sl_finite`, `natCard_projSL_mul_gcd`: finite-field order
  formulas for `SL_n(F)`, its center, and `PSL_n(F)`.
* `projSL_three_zmod2_isSimpleGroup`, `projSL_three_zmod2_card`: simplicity and order `168` of
  Klein's simple group `PSL_3(𝔽_2)`.

## Implementation notes

Projective special linear groups, projective space actions, and Iwasawa's criterion delegate
directly to `Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup`,
`Mathlib.LinearAlgebra.Projectivization`, and `Mathlib.GroupTheory.GroupAction.Iwasawa`.
Transvection generation of `SL_n(K)` is obtained from `diagonal_transvection_induction'` via the
standard six-transvection factorization of diagonal `2 × 2` blocks.

## References

* L. E. Dickson, *Linear Groups with an Exposition of the Galois Field Theory*, Teubner (1901).
* K. Iwasawa, *Über die Einfachheit der speziellen projektiven Gruppen*, Proc. Imp. Acad. Tokyo
  (1941).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.SymplecticPSLAndBruhat

open scoped BigOperators LinearAlgebra.Projectivization Matrix Pointwise

universe u v

/-- Projective special linear group `PSL_n(K) := SL_n(K) ⧸ Z(SL_n(K))`. -/
abbrev ProjSL (n : ℕ) (K : Type u) [CommRing K] : Type u :=
  Matrix.ProjectiveSpecialLinearGroup (Fin n) K

section Iwasawa

/-- K. Iwasawa's primitive-action simplicity criterion (1941), delegated to Mathlib's
`MulAction.IwasawaStructure.isSimpleGroup`. As in Mathlib's criterion, `A` need only be an abelian
subgroup normalized by `MulAction.stabilizer G x₀` whose conjugates generate `G` (inclusion
`A ≤ MulAction.stabilizer G x₀` is not required). -/
theorem iwasawa_primitive_simplicity {G : Type u} {Ω : Type v} [Group G] [MulAction G Ω]
    (hfaith : ∀ g : G, (∀ x : Ω, g • x = x) → g = 1)
    (x₀ : Ω) (htrans : ∀ x : Ω, ∃ g : G, g • x₀ = x)
    (hstab_ne_top : MulAction.stabilizer G x₀ ≠ ⊤)
    (hstab_max : ∀ H : Subgroup G, MulAction.stabilizer G x₀ < H → H = ⊤)
    (hperf : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤)
    (A : Subgroup G)
    (hAnorm : ∀ s ∈ MulAction.stabilizer G x₀, ∀ a ∈ A, s * a * s⁻¹ ∈ A)
    (hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hAgen : Subgroup.closure {y : G | ∃ g : G, ∃ a ∈ A, y = g * a * g⁻¹} = ⊤) :
    IsSimpleGroup G := by
  -- Assemble faithfulness, transitivity, nontriviality, and preprimitivity instances.
  have : FaithfulSMul G Ω := ⟨fun {g₁ g₂} h => eq_of_inv_mul_eq_one (hfaith _ fun x => by
    rw [mul_smul, ← h x, inv_smul_smul])⟩
  have : MulAction.IsPretransitive G Ω := (MulAction.isPretransitive_iff_base x₀).mpr htrans
  have hex_move : ∃ g : G, g • x₀ ≠ x₀ := by
    by_contra hall
    push Not at hall
    exact hstab_ne_top (eq_top_iff.mpr fun g _ => hall g)
  obtain ⟨g₀, hg₀⟩ := hex_move
  have : Nontrivial Ω := ⟨⟨g₀ • x₀, x₀, hg₀⟩⟩
  have : Nontrivial G := ⟨⟨g₀, 1, fun h => hg₀ (by rw [h, one_smul])⟩⟩
  have : MulAction.IsPreprimitive G Ω :=
    (MulAction.isCoatom_stabilizer_iff_preprimitive G x₀).mp ⟨hstab_ne_top, hstab_max⟩
  have : IsMulCommutative A := ⟨⟨fun a b => Subtype.ext (hAab a.val a.property b.val b.property)⟩⟩
  -- Transport `A` around `Ω` by conjugation; well-definedness follows from stabilizer normality.
  have hconj_stab : ∀ s ∈ MulAction.stabilizer G x₀, MulAut.conj s • A = A := fun s hs => by
    ext y
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.inv_apply,
      MulAut.conj_symm_apply]
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using hAnorm s hs _ hy
    · simpa only [inv_inv] using hAnorm s⁻¹ ((MulAction.stabilizer G x₀).inv_mem hs) y hy
  let T : Ω → Subgroup G := fun x => MulAut.conj (htrans x).choose • A
  have hT_eq : ∀ g : G, T (g • x₀) = MulAut.conj g • A := fun g => by
    let h := (htrans (g • x₀)).choose
    have hs : g⁻¹ * h ∈ MulAction.stabilizer G x₀ := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, (htrans (g • x₀)).choose_spec, inv_smul_smul]
    change MulAut.conj h • A = MulAut.conj g • A
    rw [← mul_inv_cancel_left g h, map_mul, mul_smul, hconj_stab _ hs]
  let iwa : MulAction.IwasawaStructure G Ω :=
    { T := T
      is_comm := fun x => by
        rw [show T x = A.map ((MulDistribMulAction.toMonoidEnd (MulAut G) G)
          (MulAut.conj (htrans x).choose)) from (Subgroup.pointwise_smul_def A).symm]
        exact Subgroup.map_isMulCommutative _ _
      is_conj := fun g x => by
        conv_lhs => rw [← (htrans x).choose_spec, ← mul_smul, hT_eq]
        rw [map_mul, mul_smul]
      is_generator := by
        rw [eq_top_iff, ← hAgen, Subgroup.closure_le]
        rintro _ ⟨g, a, ha, rfl⟩
        exact Subgroup.mem_iSup_of_mem (g • x₀) (by rw [hT_eq g]; exact ⟨a, ha, rfl⟩) }
  exact MulAction.IwasawaStructure.isSimpleGroup (by rw [_root_.commutator_def]; exact hperf)
    iwa inferInstance

end Iwasawa

section ProjSLSimplicity

variable {K : Type u} [Field K]

private lemma sl_transvection_commutator {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (c : K) :
    Matrix.SpecialLinearGroup.transvection hik c *
      Matrix.SpecialLinearGroup.transvection hkj 1 *
      (Matrix.SpecialLinearGroup.transvection hik c)⁻¹ *
      (Matrix.SpecialLinearGroup.transvection hkj 1)⁻¹ =
    Matrix.SpecialLinearGroup.transvection hij c := by
  rw [Matrix.SpecialLinearGroup.transvection_inv, Matrix.SpecialLinearGroup.transvection_inv]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.SpecialLinearGroup.transvection_coe]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hik.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hkj.symm,
    mul_neg, mul_one, one_mul, neg_neg, add_zero]
  ext a b
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> ring

private lemma sl_transvection_induction {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (P : Matrix.SpecialLinearGroup ι K → Prop)
    (htransvec : ∀ (i j : ι) (hij : i ≠ j) (a : K),
      P (Matrix.SpecialLinearGroup.transvection hij a))
    (hmul : ∀ A B, P A → P B → P (A * B)) (M : Matrix.SpecialLinearGroup ι K) : P M := by
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction' P M
    (fun i j hij c hc => ?_) htransvec hmul
  -- Factor every `diag2n` block into six transvections via
  -- `W(x) = T_{ij}(x) T_{ji}(-x⁻¹) T_{ij}(x)`.
  have hW : ∀ (x : K) (hx : x ≠ 0),
      (Matrix.SpecialLinearGroup.transvection hij x *
        Matrix.SpecialLinearGroup.transvection hij.symm (-x⁻¹) *
        Matrix.SpecialLinearGroup.transvection hij x).val =
      1 + Matrix.single i j x + Matrix.single j i (-x⁻¹) -
        Matrix.single i i 1 - Matrix.single j j 1 := fun x hx => by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      mul_neg, neg_mul, mul_inv_cancel₀ hx, inv_mul_cancel₀ hx, add_zero]
    ext r s
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> ring
  have hdiag : Matrix.SpecialLinearGroup.diag2n hij c hc =
      (Matrix.SpecialLinearGroup.transvection hij c *
        Matrix.SpecialLinearGroup.transvection hij.symm (-c⁻¹) *
        Matrix.SpecialLinearGroup.transvection hij c) *
      (Matrix.SpecialLinearGroup.transvection hij (-1) *
        Matrix.SpecialLinearGroup.transvection hij.symm (-(-1 : K)⁻¹) *
        Matrix.SpecialLinearGroup.transvection hij (-1)) := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.diag2n_coe, Matrix.SpecialLinearGroup.coe_mul,
      hW c hc, hW (-1) (neg_ne_zero.mpr one_ne_zero)]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      mul_neg, mul_one, one_mul, inv_neg, inv_one, neg_neg, add_zero, sub_zero]
    ext r s
    simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.single_apply]
    rcases eq_or_ne r s with rfl | hrs
    · by_cases hri : r = i
      · subst hri
        simp [hij.symm]
      · by_cases hrj : r = j
        · subst hrj
          simp [hij, hri]
        · simp [hri, hrj, Ne.symm hri, Ne.symm hrj]
    · have hi : ¬(i = r ∧ i = s) := fun h => hrs (h.1.symm.trans h.2)
      have hj : ¬(j = r ∧ j = s) := fun h => hrs (h.1.symm.trans h.2)
      simp only [hrs, hi, hj, ↓reduceIte]
      split_ifs <;> ring
  rw [hdiag]
  exact hmul _ _
    (hmul _ _ (hmul _ _ (htransvec _ _ _ _) (htransvec _ _ _ _)) (htransvec _ _ _ _))
    (hmul _ _ (hmul _ _ (htransvec _ _ _ _) (htransvec _ _ _ _)) (htransvec _ _ _ _))

/-- `SL_n(K)` is perfect for every `3 ≤ n` and every field `K`. -/
theorem sl_commutator_eq_top (n : ℕ) (K : Type u) [Field K] (hn : 3 ≤ n) :
    (⁅(⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin n) K)),
      (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin n) K))⁆ :
      Subgroup (Matrix.SpecialLinearGroup (Fin n) K)) = ⊤ := by
  have : Nontrivial (Fin n) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne Nat.zero_ne_one⟩⟩
  rw [eq_top_iff]
  intro g _
  refine sl_transvection_induction (fun x => x ∈
      (⁅(⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin n) K)),
        (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin n) K))⁆ :
        Subgroup (Matrix.SpecialLinearGroup (Fin n) K)))
    (fun i j hij c => ?_) (fun _ _ hx hy => Subgroup.mul_mem _ hx hy) g
  have hlt : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have hle : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rw [← sl_transvection_commutator hij (Ne.symm hk.left) hk.right c]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Exact center characterization of `SL_n(K)`: scalar matrices `c • 1` with `c ^ n = 1`. -/
theorem mem_center_sl_iff {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) K) :
    g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K) ↔
      ∃ c : K, c ^ n = 1 ∧ g.val = c • 1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  exact exists_congr fun c => and_congr_right fun _ => by
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, eq_comm]

/-- Jordan–Dickson–Iwasawa all-field simplicity of `PSL_n(K)` for every `3 ≤ n`. -/
theorem projSL_isSimpleGroup_all_fields (n : ℕ) (K : Type u) [Field K] (hn : 3 ≤ n) :
    IsSimpleGroup (ProjSL n K) := by
  have : Nontrivial (Fin n) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne Nat.zero_ne_one⟩⟩
  have hperf_SL := sl_commutator_eq_top n K hn
  have hperf_PSL : commutator (ProjSL n K) = ⊤ := by
    rw [_root_.commutator_def]
    have hmap : ((⁅(⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin n) K)),
        (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin n) K))⁆ :
        Subgroup (Matrix.SpecialLinearGroup (Fin n) K))).map
        (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K))) =
        (⁅(⊤ : Subgroup (ProjSL n K)), (⊤ : Subgroup (ProjSL n K))⁆ : Subgroup (ProjSL n K)) := by
      rw [Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ QuotientGroup.mk_surjective]
    rw [hperf_SL, Subgroup.map_top_of_surjective _ QuotientGroup.mk_surjective] at hmap
    exact hmap.symm
  have hiSup_SL : (⨆ p : ℙ K (Fin n → K),
      Matrix.SpecialLinearGroup.lineStab (F := K) (ι := Fin n) p.submodule) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    refine sl_transvection_induction (fun x => x ∈ ⨆ p : ℙ K (Fin n → K),
        Matrix.SpecialLinearGroup.lineStab (F := K) (ι := Fin n) p.submodule)
      (fun i j hij c => ?_) (fun _ _ hx hy => Subgroup.mul_mem _ hx hy) g
    let p : ℙ K (Fin n → K) :=
      Projectivization.mk K (Pi.single i 1) (Pi.single_ne_zero_iff.mpr one_ne_zero)
    exact Subgroup.mem_iSup_of_mem p (SL2Gen.transvection_mem_lineStab hij c)
  let iwa : MulAction.IwasawaStructure (ProjSL n K) (ℙ K (Fin n → K)) :=
    { T := PSL.iwasawaT
      is_comm := fun p => by
        have : IsMulCommutative
            (Matrix.SpecialLinearGroup.lineStab (F := K) (ι := Fin n) p.submodule) := by
          rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
          exact Matrix.SpecialLinearGroup.lineStab_isMulCommutative_of_span p.rep
        exact Subgroup.map_isMulCommutative _ _
      is_conj := fun g p => by
        obtain ⟨g_SL, rfl⟩ := QuotientGroup.mk_surjective g
        rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
        change Subgroup.map _ _ = _
        rw [PSL.smul_submodule, Matrix.SpecialLinearGroup.lineStab_smul, PSL.iwasawaT_map_conj]
      is_generator := by
        change iSup (fun p : ℙ K (Fin n → K) => Subgroup.map
          (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K)))
          (Matrix.SpecialLinearGroup.lineStab p.submodule)) = ⊤
        rw [← Subgroup.map_iSup, hiSup_SL]
        exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _) }
  exact MulAction.IwasawaStructure.isSimpleGroup hperf_PSL iwa inferInstance

end ProjSLSimplicity

section FiniteOrders

variable {F : Type u} [Field F] [Fintype F]

/-- Number of `n`-th roots of unity in a finite field `F` equals `gcd(n, |F| - 1)`. -/
lemma nat_card_rootsOfUnity_eq_gcd (n : ℕ) :
    Nat.card (rootsOfUnity n F) = Nat.gcd n (Fintype.card F - 1) := by
  let _ : DecidableEq F := Classical.decEq F
  set m := Fintype.card F - 1
  have hm : Nat.card Fˣ = m := by rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hm_pos : 0 < m := hm ▸ Nat.card_pos
  have : NeZero (Nat.gcd n m) := ⟨(Nat.gcd_pos_of_pos_right n hm_pos).ne'⟩
  have htop : rootsOfUnity m F = ⊤ := eq_top_iff.mpr fun u _ => by
    rw [mem_rootsOfUnity, ← hm]
    exact pow_card_eq_one'
  have heq : rootsOfUnity n F = rootsOfUnity (Nat.gcd n m) F := by
    rw [← rootsOfUnity_inf_rootsOfUnity, htop, inf_top_eq]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hord : orderOf (g ^ (m / Nat.gcd n m)) = Nat.gcd n m := by
    have hdvd : m / Nat.gcd n m ∣ orderOf g := by
      rw [hg, hm]
      exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right n m)
    rw [orderOf_pow_of_dvd (Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_right n m))
        (Nat.gcd_pos_of_pos_right n hm_pos)).ne' hdvd,
      hg, hm, Nat.div_div_self (Nat.gcd_dvd_right n m) hm_pos.ne']
  rw [heq]
  exact (IsPrimitiveRoot.iff_orderOf.mpr hord).card_rootsOfUnity'

/-- Finite-field order formula for `SL_n(F)` (`1 ≤ n`). -/
theorem natCard_sl_finite (n : ℕ) (F : Type u) [Field F] [Fintype F] (hn : 1 ≤ n) :
    Nat.card (Matrix.SpecialLinearGroup (Fin n) F) =
      Fintype.card F ^ (n * (n - 1) / 2) *
        ∏ k ∈ Finset.range (n - 1), (Fintype.card F ^ (k + 2) - 1) := by
  have : NeZero n := ⟨by omega⟩
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hprod_GL : ∏ i : Fin n, (q ^ n - q ^ i.val) =
      q ^ (n * (n - 1) / 2) * (q - 1) * ∏ k ∈ Finset.range (n - 1), (q ^ (k + 2) - 1) := by
    have hfac (i : Fin n) : q ^ n - q ^ i.val = q ^ i.val * (q ^ (n - i.val) - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le i.isLt.le]
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Fin.sum_univ_eq_sum_range (fun x => x) n, Finset.sum_range_id]
    have hrev : ∏ i : Fin n, (q ^ (n - i.val) - 1) =
        ∏ j ∈ Finset.range n, (q ^ (j + 1) - 1) := by
      rw [Fin.prod_univ_eq_prod_range (fun i => q ^ (n - i) - 1) n,
        ← Finset.prod_range_reflect (fun j => q ^ (j + 1) - 1) n]
      exact Finset.prod_congr rfl fun i hi => by
        have := Finset.mem_range.mp hi
        congr 2
        omega
    have hsplit : ∏ j ∈ Finset.range n, (q ^ (j + 1) - 1) =
        (q - 1) * ∏ k ∈ Finset.range (n - 1), (q ^ (k + 2) - 1) := by
      have hn_eq : n = (n - 1) + 1 := by omega
      rw [hn_eq, Finset.prod_range_succ']
      simp only [zero_add, pow_one, mul_comm]
      rfl
    rw [hrev, hsplit]
    ring
  rw [Matrix.card_SL_field n, hprod_GL, mul_right_comm, Nat.mul_div_cancel _ (by omega : 0 < q - 1)]

/-- Finite-field order of the center of `SL_n(F)` (`1 ≤ n`). -/
theorem natCard_center_sl_finite (n : ℕ) (F : Type u) [Field F] [Fintype F] (hn : 1 ≤ n) :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)) =
      Nat.gcd n (Fintype.card F - 1) := by
  have : NeZero n := ⟨by omega⟩
  rw [Nat.card_congr
    (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (⟨0, by omega⟩ : Fin n)).toEquiv,
    Fintype.card_fin, nat_card_rootsOfUnity_eq_gcd n]

/-- Lagrange order relation for `PSL_n(F)` (`1 ≤ n`). -/
theorem natCard_projSL_mul_gcd (n : ℕ) (F : Type u) [Field F] [Fintype F] (hn : 1 ≤ n) :
    Nat.card (ProjSL n F) * Nat.gcd n (Fintype.card F - 1) =
      Nat.card (Matrix.SpecialLinearGroup (Fin n) F) := by
  rw [← natCard_center_sl_finite n F hn]
  have hidx := Subgroup.index_mul_card (Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F))
  rw [Subgroup.index_eq_card] at hidx
  exact hidx

/-- Klein's simple group `PSL_3(𝔽_2)` is simple. -/
theorem projSL_three_zmod2_isSimpleGroup : IsSimpleGroup (ProjSL 3 (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact projSL_isSimpleGroup_all_fields 3 (ZMod 2) le_rfl

/-- Klein's simple group `PSL_3(𝔽_2)` has order `168`. -/
theorem projSL_three_zmod2_card : Nat.card (ProjSL 3 (ZMod 2)) = 168 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hSL3 : Nat.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)) = 168 := by
    rw [natCard_sl_finite 3 (ZMod 2) (by omega), ZMod.card]
    decide
  have hmul := natCard_projSL_mul_gcd 3 (ZMod 2) (by omega)
  rw [hSL3, ZMod.card, Nat.add_sub_cancel_right 1 1, Nat.gcd_one_right, mul_one] at hmul
  exact hmul

end FiniteOrders

end Cslib.GroupTheory.SymplecticPSLAndBruhat
