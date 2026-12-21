/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.CentralSimpleAlgebras.Wedderburn

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Double Centralizer Theorem, CSA Degree, Maximal Subfields, and Splitting

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
structure theory for subalgebras and splitting fields of finite-dimensional central simple algebras
over an arbitrary field `K`:

1. **Noether–Brauer–Artin Double Centralizer Theorem (`csa_double_centralizer`):** for every simple
   `K`-subalgebra `B` of a finite-dimensional central simple `K`-algebra `A`, its centralizer
   `C_A(B)` is simple, `finrank K B * finrank K C_A(B) = finrank K A`, and `C_A(C_A(B)) = B`.
2. **Degree and maximal subfields (`csaDegree`, `csa_exists_maximal_subfield_eq_degree`,
   `csa_finrank_eq_sq`):** every finite-dimensional central simple `K`-algebra has exact square
   dimension `finrank K A = (csaDegree K A) ^ 2` with `1 ≤ csaDegree K A`, and every maximal
   commutative `K`-subalgebra of a central division algebra `D` is a self-centralizing subfield of
   degree `csaDegree K D`.
3. **All-characteristic splitting (`csa_divAlg_split_of_subfield`):** any field extension `L / K`
   of degree `[L : K] = csaDegree K D` embedding into `D` splits `D` over `L`:
   `TensorProduct K L D ≃ₐ[L] Matrix (Fin (csaDegree K D)) (Fin (csaDegree K D)) L`.

## Main definitions

* `Cslib.Algebra.BrauerAndCentralSimple.csaDegree`: degree `√(finrank K A)` of a central simple
  `K`-algebra `A`.

## Main results

* `Cslib.Algebra.BrauerAndCentralSimple.csa_double_centralizer`.
* `Cslib.Algebra.BrauerAndCentralSimple.csa_exists_maximal_subfield_eq_degree`,
  `Cslib.Algebra.BrauerAndCentralSimple.csa_finrank_eq_sq`.
* `Cslib.Algebra.BrauerAndCentralSimple.csa_divAlg_split_of_subfield`.

## Implementation notes

* The Double Centralizer proof is factored into three conceptual stages:
  1. semisimple decomposition of finite-dimensional left `M_r(Δ)`-modules into direct sums of the
     unique simple column module (`finDim_module_equiv_pi_simple`),
  2. the enveloping endomorphism identification `C_A(B) ≃ₐ[K] End_{B ⊗_K Aᵐᵒᵖ}(A)`
     (`centralizer_algEquiv_end_tensor_mop`) and Morita matrix identification
     `End_R(A) ≃ₐ[K] M_s(Δᵐᵒᵖ)` (`end_pi_simple_algEquiv_matrix`),
  3. simplicity and dimension counting (`centralizer_isSimple_and_finrank_mul`), applied twice to
     `B` and `C_A(B)` to deduce `C_A(C_A(B)) = B`.
* Every proof works uniformly in all characteristics without separability assumptions.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.BrauerAndCentralSimple

open scoped TensorProduct BigOperators

universe u v w

/-! ### Semisimple decomposition over matrix rings `M_r(Δ)` -/

section SemisimpleDecomposition

variable {K : Type u} [Field K]

/-- Every `A`-submodule of a finite-dimensional module whose proper submodules admit an external
simple submodule has an `A`-submodule complement. -/
private theorem submodule_complement_of_sum_simple {A : Type v} {M : Type w}
    [Ring A] [Algebra K A] [AddCommGroup M] [Module A M] [Module K M]
    [IsScalarTower K A M] [FiniteDimensional K M]
    (hgen : ∀ U : Submodule A M, U ≠ ⊤ →
      ∃ S : Submodule A M, S ≠ ⊥ ∧ (∀ L : Submodule A M, L ≤ S → L = ⊥ ∨ L = S) ∧ ¬ S ≤ U)
    (W : Submodule A M) : ∃ W' : Submodule A M, W ⊓ W' = ⊥ ∧ W ⊔ W' = ⊤ := by
  classical
  -- Choose `U` disjoint from `W` maximizing `finrank K U`.
  let dims : Finset ℕ :=
    Finset.filter (fun k => ∃ U : Submodule A M, W ⊓ U = ⊥ ∧
      Module.finrank K (U.restrictScalars K) = k) (Finset.range (Module.finrank K M + 1))
  have hne : dims.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      ⟨⊥, inf_bot_eq W, by rw [Submodule.restrictScalars_bot, finrank_bot]⟩⟩⟩
  obtain ⟨U, hWU, hUfin⟩ := (Finset.mem_filter.mp (Finset.max'_mem dims hne)).right
  have hUmax : ∀ U' : Submodule A M, W ⊓ U' = ⊥ →
      Module.finrank K (U'.restrictScalars K) ≤ Module.finrank K (U.restrictScalars K) := by
    intro U' hWU'
    have hle : Module.finrank K (U'.restrictScalars K) ≤ dims.max' hne :=
      Finset.le_max' dims _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le _)), ⟨U', hWU', rfl⟩⟩)
    omega
  refine ⟨U, hWU, ?_⟩
  -- If `W ⊔ U ≠ ⊤`, adding a simple submodule `S ⊄ W ⊔ U` strictly enlarges `U` while staying
  -- disjoint from `W`.
  by_contra hne_top
  obtain ⟨S, _, hSsimp, hSnot⟩ := hgen (W ⊔ U) hne_top
  have hSdisj : (W ⊔ U) ⊓ S = ⊥ :=
    (hSsimp ((W ⊔ U) ⊓ S) inf_le_right).resolve_right fun heq => hSnot (heq ▸ inf_le_left)
  have hWU' : W ⊓ (U ⊔ S) = ⊥ := eq_bot_iff.mpr fun x ⟨hxW, hxUS⟩ => by
    rcases Submodule.mem_sup.mp hxUS with ⟨u, hu, s, hs, rfl⟩
    have hsWU : s ∈ W ⊔ U := by
      simpa only [add_sub_cancel_left] using
        Submodule.sub_mem _ (Submodule.mem_sup_left hxW) (Submodule.mem_sup_right hu)
    have hs0 : s = 0 := by
      have hmem : s ∈ (⊥ : Submodule A M) := hSdisj ▸ ⟨hsWU, hs⟩
      rwa [Submodule.mem_bot] at hmem
    subst hs0
    rw [add_zero] at hxW ⊢
    have hmem : u ∈ (⊥ : Submodule A M) := hWU ▸ ⟨hxW, hu⟩
    exact hmem
  have hU_lt : U < U ⊔ S := lt_of_le_of_ne le_sup_left fun heq =>
    hSnot (le_trans (le_sup_right.trans heq.symm.le) le_sup_right)
  have hfin_lt : Module.finrank K (U.restrictScalars K) <
      Module.finrank K ((U ⊔ S).restrictScalars K) :=
    Submodule.finrank_lt_finrank_of_lt hU_lt
  have hle := hUmax (U ⊔ S) hWU'
  omega

/-- Every proper left `M_r(Δ)`-submodule `U ≠ ⊤` admits a simple submodule not contained in `U`. -/
private theorem exists_simple_submodule_not_le {Δ : Type v} {N : Type w}
    [DivisionRing Δ] {r : ℕ}
    [AddCommGroup N] [Module (Matrix (Fin r) (Fin r) Δ) N]
    (U : Submodule (Matrix (Fin r) (Fin r) Δ) N) (hU : U ≠ ⊤) :
    ∃ S : Submodule (Matrix (Fin r) (Fin r) Δ) N,
      S ≠ ⊥ ∧ (∀ L : Submodule (Matrix (Fin r) (Fin r) Δ) N, L ≤ S → L = ⊥ ∨ L = S) ∧
        ¬ S ≤ U := by
  let R := Matrix (Fin r) (Fin r) Δ
  let V := Fin r → Δ
  let : Module R V := Matrix.Module.matrixModule
  let e_col (j : Fin r) : V →ₗ[R] R :=
    { toFun := fun v => Matrix.of fun a b => if b = j then v a else 0
      map_add' := fun v w => by
        dsimp only [R, V]
        ext a b
        simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun A v => by
        dsimp only [R, V]
        ext a b
        simp only [RingHom.id_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply,
          Matrix.Module.smul_apply]
        by_cases hbj : b = j <;> simp [hbj] }
  obtain ⟨x, hxU⟩ : ∃ x : N, x ∉ U := by
    by_contra hall
    push Not at hall
    exact hU (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨j, v₀, hv₀⟩ : ∃ j : Fin r, ∃ v : V, (e_col j v) • x ∉ U := by
    by_contra hall
    push Not at hall
    have h1 : (1 : R) = ∑ j : Fin r, e_col j (Pi.single j 1) := by
      ext a b
      rw [Matrix.one_apply, Matrix.sum_apply]
      simp [e_col, Pi.single_apply, eq_comm]
    exact hxU (by
      rw [← one_smul R x, h1, Finset.sum_smul]
      exact U.sum_mem fun j _ => hall j (Pi.single j 1))
  let φ : V →ₗ[R] N :=
    { toFun := fun v => (e_col j v) • x
      map_add' := fun v w => by rw [map_add, add_smul]
      map_smul' := fun A v => by
        simp only [RingHom.id_apply, map_smul, smul_eq_mul, mul_smul] }
  let S : Submodule R N := LinearMap.range φ
  have hSne : S ≠ ⊥ := fun hbot => by
    have hmem : (e_col j v₀) • x = 0 := by
      have h : φ v₀ ∈ (⊥ : Submodule R N) := hbot ▸ LinearMap.mem_range_self φ v₀
      rwa [Submodule.mem_bot] at h
    exact hv₀ (hmem.symm ▸ U.zero_mem)
  have hSsimp (L : Submodule R N) (hLS : L ≤ S) : L = ⊥ ∨ L = S :=
    (BrauerAndCentralSimple.matrixCol_isSimple (L.comap φ)).imp
      (fun hbot => eq_bot_iff.mpr fun y hy => by
        obtain ⟨v, rfl⟩ := hLS hy
        have hv : v ∈ (⊥ : Submodule R V) := hbot ▸ (hy : v ∈ L.comap φ)
        rw [Submodule.mem_bot] at hv
        rw [hv, map_zero]
        exact Submodule.zero_mem _)
      (fun htop => le_antisymm hLS <| by
        rintro _ ⟨v, rfl⟩
        exact (htop ▸ Submodule.mem_top : v ∈ L.comap φ))
  exact ⟨S, hSne, hSsimp, fun hSU => hv₀ (hSU ⟨v₀, rfl⟩)⟩

section PiSimple

attribute [local instance] Matrix.Module.matrixModule

/-- Every finite-dimensional left module over a matrix ring `M_r(Δ)` (`r ≥ 1`, `Δ` division
`K`-algebra) decomposes as a finite direct sum `Fin s → (Fin r → Δ)` of copies of the unique simple
column module `Fin r → Δ`. -/
private theorem finDim_module_equiv_pi_simple {Δ : Type v} {M : Type w}
    [DivisionRing Δ] [Algebra K Δ] {r : ℕ}
    [AddCommGroup M] [Module (Matrix (Fin r) (Fin r) Δ) M] [Module K M]
    [IsScalarTower K (Matrix (Fin r) (Fin r) Δ) M] [FiniteDimensional K M] :
    ∃ s : ℕ, Nonempty (M ≃ₗ[Matrix (Fin r) (Fin r) Δ] (Fin s → (Fin r → Δ))) := by
  let R := Matrix (Fin r) (Fin r) Δ
  let V := Fin r → Δ
  -- Strong induction on `Module.finrank K M`.
  suffices hind : ∀ d : ℕ, ∀ (N : Type w) [AddCommGroup N] [Module R N] [Module K N]
      [IsScalarTower K R N] [FiniteDimensional K N],
      Module.finrank K N = d → ∃ s : ℕ, Nonempty (N ≃ₗ[R] (Fin s → V)) from
    hind (Module.finrank K M) M rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro N _ _ _ _ _ hfin
    by_cases hN0 : d = 0
    · subst hN0
      have : Subsingleton N := by
        by_contra hns
        rw [not_subsingleton_iff_nontrivial] at hns
        exact (Module.finrank_pos (R := K) (M := N)).ne' hfin
      exact ⟨0, ⟨{ toFun := fun _ => Fin.elim0
                   invFun := fun _ => 0
                   left_inv := fun _ => Subsingleton.elim _ _
                   right_inv := fun _ => funext fun i => i.elim0
                   map_add' := fun _ _ => funext fun i => i.elim0
                   map_smul' := fun _ _ => funext fun i => i.elim0 }⟩⟩
    · -- Peel off one simple submodule `S ≃ V` and its complement `W`, then recurse on `W`.
      have htop_ne : (⊥ : Submodule R N) ≠ ⊤ := fun hbot => hN0 <| by
        have htop : (⊤ : Submodule R N).restrictScalars K = (⊤ : Submodule K N) := rfl
        rw [← hfin, ← finrank_top (R := K) (M := N), ← htop, ← hbot,
          Submodule.restrictScalars_bot, finrank_bot]
      obtain ⟨S, hSne, hSsimp, _⟩ := exists_simple_submodule_not_le (Δ := Δ) (N := N) ⊥ htop_ne
      obtain ⟨W, hSW, hSsup⟩ := submodule_complement_of_sum_simple (K := K) (A := R)
        (fun U hU => exists_simple_submodule_not_le (Δ := Δ) U hU) S
      have hSnt : Nontrivial S := by
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSne
        exact ⟨⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
      have hS_sub_simp (L : Submodule R S) : L = ⊥ ∨ L = ⊤ :=
        (hSsimp (L.map S.subtype) (Submodule.map_subtype_le S L)).imp
          (fun hbot => eq_bot_iff.mpr fun x hx => by
            have hmem : (x : N) ∈ (⊥ : Submodule R N) := hbot ▸ Submodule.mem_map_of_mem hx
            rw [Submodule.mem_bot] at hmem
            rw [Submodule.mem_bot]
            exact Subtype.ext hmem)
          (fun htop => eq_top_iff.mpr fun x _ => by
            have hx : (x : N) ∈ L.map S.subtype := htop.symm ▸ x.property
            obtain ⟨y, hy, hyx⟩ := hx
            exact Subtype.ext hyx ▸ hy)
      obtain ⟨eS⟩ := BrauerAndCentralSimple.matrixCol_linearEquiv_of_simple hSnt hS_sub_simp
      have hSW_equiv : N ≃ₗ[R] (S × W) :=
        (Submodule.prodEquivOfIsCompl S W ⟨disjoint_iff.mpr hSW, codisjoint_iff.mpr hSsup⟩).symm
      have : Nontrivial (S.restrictScalars K) := hSnt
      have hSpos : 1 ≤ Module.finrank K (S.restrictScalars K) :=
        Module.finrank_pos (R := K) (M := S.restrictScalars K)
      have hfin_add : Module.finrank K (S.restrictScalars K) +
          Module.finrank K (W.restrictScalars K) = d := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq
          (S.restrictScalars K) (W.restrictScalars K)
        rw [← Submodule.restrictScalars_sup, hSsup, Submodule.restrictScalars_top,
          ← Submodule.restrictScalars_inf, hSW, Submodule.restrictScalars_bot,
          finrank_top, finrank_bot, add_zero, hfin] at h1
        exact h1.symm
      let instWK : Module K W := (W.restrictScalars K).module
      have : IsScalarTower K R W := ⟨fun c r x => Subtype.ext (smul_assoc c r x.val)⟩
      have hWfd : @FiniteDimensional K W _ _ instWK :=
        FiniteDimensional.finiteDimensional_submodule (W.restrictScalars K)
      obtain ⟨s, ⟨eW⟩⟩ := @ih (Module.finrank K (W.restrictScalars K)) (by omega) W _ _ instWK
        ‹IsScalarTower K R W› hWfd rfl
      -- Assemble `N ≃ₗ[R] S × W ≃ₗ[R] V × (Fin s → V) ≃ₗ[R] (Fin (s + 1) → V)`.
      let eCons : (V × (Fin s → V)) ≃ₗ[R] (Fin (s + 1) → V) :=
        { toFun := fun p => Fin.cons p.fst p.snd
          invFun := fun f => (f 0, fun i => f i.succ)
          left_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun _ => by simp)
          right_inv := fun _ => funext fun i =>
            Fin.cases (by simp) (fun _ => by simp) i
          map_add' := fun _ _ => funext fun i =>
            Fin.cases (by simp only [Pi.add_apply, Prod.fst_add, Fin.cons_zero])
              (fun _ => by simp only [Pi.add_apply, Prod.snd_add, Fin.cons_succ]) i
          map_smul' := fun _ _ => funext fun i =>
            Fin.cases (by simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Fin.cons_zero])
              (fun _ => by
                simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_snd, Fin.cons_succ]) i }
      exact ⟨s + 1, ⟨(hSW_equiv.trans (eS.symm.prodCongr eW)).trans eCons⟩⟩

end PiSimple

end SemisimpleDecomposition

/-! ### Noether–Brauer–Artin Double Centralizer Theorem -/

section DoubleCentralizer

variable {K : Type u} [Field K]

attribute [local instance] Matrix.Module.matrixModule

/-- Left-right enveloping action `B ⊗_K Aᵐᵒᵖ →ₐ[K] End_K(A)` sending
`b ⊗ op a ↦ (x ↦ b * x * a)`. -/
private def envelopingActHom {A : Type v} [Ring A] [Algebra K A] (B : Subalgebra K A) :
    TensorProduct K B Aᵐᵒᵖ →ₐ[K] Module.End K A :=
  (AlgHom.mulLeftRight K A).comp (Algebra.TensorProduct.map B.val (AlgHom.id K Aᵐᵒᵖ))

/-- Scalar-tower compatibility for `Module.compHom` along a `K`-algebra map into `End_K(A)`. -/
private theorem isScalarTower_compHom_end {R : Type*} {A : Type v}
    [Ring R] [Algebra K R] [AddCommGroup A] [Module K A] (f : R →ₐ[K] Module.End K A) :
    letI : Module R A := Module.compHom A f.toRingHom
    IsScalarTower K R A := by
  let : Module R A := Module.compHom A f.toRingHom
  exact ⟨fun c r x => congrFun (congrArg DFunLike.coe (map_smul f c r)) x⟩

/-- Scalar-tower compatibility for `Module.compHom` along a `K`-algebra map `S →ₐ[K] R`. -/
private theorem isScalarTower_compHom_algHom {R S : Type*} {A : Type v}
    [Ring R] [Algebra K R] [Ring S] [Algebra K S] [AddCommGroup A] [Module K A]
    [Module R A] [IsScalarTower K R A] (f : S →ₐ[K] R) :
    letI : Module S A := Module.compHom A f.toRingHom
    IsScalarTower K S A := by
  let : Module S A := Module.compHom A f.toRingHom
  exact ⟨fun c s x => (congrArg (· • x) (map_smul f c s)).trans (smul_assoc c (f s) x)⟩

/-- Enveloping identification of the centralizer: under the action `(b ⊗ₜ op a) • x = b * x * a` of
`R = B ⊗_K Aᵐᵒᵖ` on `A`, left multiplication gives a `K`-algebra isomorphism
`C_A(B) ≃ₐ[K] Module.End R A`. -/
private theorem centralizer_algEquiv_end_tensor_mop {A : Type v} [Ring A] [Algebra K A]
    (B : Subalgebra K A)
    [Module (TensorProduct K B Aᵐᵒᵖ) A] [IsScalarTower K (TensorProduct K B Aᵐᵒᵖ) A]
    [SMulCommClass (TensorProduct K B Aᵐᵒᵖ) K A]
    (hact : ∀ (b : B) (a' : Aᵐᵒᵖ) (y : A),
      (b ⊗ₜ[K] a') • y = b.val * y * MulOpposite.unop a') :
    Nonempty (Subalgebra.centralizer K (B : Set A) ≃ₐ[K]
      Module.End (TensorProduct K B Aᵐᵒᵖ) A) := by
  let R := TensorProduct K B Aᵐᵒᵖ
  let C := Subalgebra.centralizer K (B : Set A)
  let toEnd : C →ₐ[K] Module.End R A :=
    { toFun := fun c =>
        { toFun := fun x => c.val * x
          map_add' := fun x y => mul_add c.val x y
          map_smul' := fun r x => by
            simp only [RingHom.id_apply]
            induction r using TensorProduct.inductionOn with
            | tmul b a' =>
              rw [hact, hact, ← mul_assoc, ← mul_assoc, ← mul_assoc, c.property b.val b.property]
            | add r₁ r₂ h₁ h₂ =>
              rw [add_smul, add_smul, mul_add, h₁, h₂] }
      map_one' := LinearMap.ext fun x => one_mul x
      map_mul' := fun c₁ c₂ => LinearMap.ext fun x => mul_assoc c₁.val c₂.val x
      map_zero' := LinearMap.ext fun x => zero_mul x
      map_add' := fun c₁ c₂ => LinearMap.ext fun x => add_mul c₁.val c₂.val x
      commutes' := fun k => LinearMap.ext fun x => (Algebra.smul_def k x).symm }
  have hbij : Function.Bijective toEnd := by
    refine ⟨fun c₁ c₂ h => Subtype.ext ?_, fun f => ?_⟩
    · simpa only [toEnd, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, mul_one] using congrArg (fun f : Module.End R A => f 1) h
    · have hright (a : A) : f a = f 1 * a := by
        simpa only [hact, MulOpposite.unop_op, Subalgebra.coe_one, one_mul] using
          map_smul f ((1 : B) ⊗ₜ[K] MulOpposite.op a) (1 : A)
      have hf1_mem : f 1 ∈ C := by
        rw [Subalgebra.mem_centralizer_iff]
        intro b hb
        have h1 := map_smul f ((⟨b, hb⟩ : B) ⊗ₜ[K] (1 : Aᵐᵒᵖ)) (1 : A)
        simp only [hact, MulOpposite.unop_one, mul_one, hright b] at h1
        exact h1.symm
      exact ⟨⟨f 1, hf1_mem⟩, LinearMap.ext fun a => (hright a).symm⟩
  exact ⟨AlgEquiv.ofBijective toEnd hbij⟩

/-- Morita endomorphism-ring identification: if `eR : R ≃ₐ[K] M_r(Δ)` and `A` decomposes over
`M_r(Δ)` into `s` copies of the simple column module `V = Fin r → Δ`, then
`Module.End R A ≃ₐ[K] M_s(Δᵐᵒᵖ)`. -/
private theorem end_pi_simple_algEquiv_matrix {R : Type*} {A : Type v} {Δ : Type u}
    [Ring R] [Algebra K R] [AddCommGroup A] [Module K A] [Module R A]
    [SMulCommClass R K A]
    [DivisionRing Δ] [Algebra K Δ] {r s : ℕ}
    [Module (Matrix (Fin r) (Fin r) Δ) A] [IsScalarTower K (Matrix (Fin r) (Fin r) Δ) A]
    (eR : R ≃ₐ[K] Matrix (Fin r) (Fin r) Δ)
    (hsmul : ∀ (r₀ : R) (x : A), eR r₀ • x = r₀ • x)
    (eA : A ≃ₗ[Matrix (Fin r) (Fin r) Δ] (Fin s → (Fin r → Δ))) :
    letI : Algebra K (Module.End (Matrix (Fin r) (Fin r) Δ) (Fin r → Δ)) :=
      BrauerAndCentralSimple.matrixColEndAlgebra K Δ r
    (Module.End (Matrix (Fin r) (Fin r) Δ) (Fin r → Δ) ≃ₐ[K] Δᵐᵒᵖ) →
    Nonempty (Module.End R A ≃ₐ[K] Matrix (Fin s) (Fin s) Δᵐᵒᵖ) := fun eEndV => by
  let : Algebra K (Module.End (Matrix (Fin r) (Fin r) Δ) (Fin r → Δ)) :=
    BrauerAndCentralSimple.matrixColEndAlgebra K Δ r
  have hsmul_symm (M : Matrix (Fin r) (Fin r) Δ) (x : A) : M • x = eR.symm M • x := by
    simpa only [AlgEquiv.apply_symm_apply] using hsmul (eR.symm M) x
  have hdecomp (x : A) :
      x = ∑ j : Fin s, eA.symm (Pi.single j (eA x j) : Fin s → (Fin r → Δ)) :=
    eA.injective <| by
      rw [map_sum]
      simpa only [LinearEquiv.apply_symm_apply] using (Finset.univ_sum_single (eA x)).symm
  let entry (f : Module.End R A) (i j : Fin s) :
      Module.End (Matrix (Fin r) (Fin r) Δ) (Fin r → Δ) :=
    { toFun := fun v => eA (f (eA.symm (Pi.single j v))) i
      map_add' := fun v w => by simp only [Pi.single_add, map_add, Pi.add_apply]
      map_smul' := fun M v => by
        simp only [RingHom.id_apply, Pi.single_smul, map_smul, hsmul_symm M]
        rw [← hsmul_symm M]
        exact congrFun (map_smul eA M (f (eA.symm (Pi.single j v)))) i }
  refine ⟨
    { toFun := fun f => Matrix.of fun i j => eEndV (entry f i j)
      invFun := fun N =>
        { toFun := fun x => eA.symm fun i => ∑ j : Fin s, (eEndV.symm (N i j)) (eA x j)
          map_add' := fun x y => by
            rw [← map_add]
            congr 1
            ext i t
            simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply]
          map_smul' := fun r₀ x => by
            simp only [RingHom.id_apply]
            have hx : eA (r₀ • x) = eR r₀ • eA x := by rw [← hsmul r₀ x, map_smul]
            have hsum : (fun i => ∑ j : Fin s, (eEndV.symm (N i j)) (eA (r₀ • x) j)) =
                eR r₀ • (fun i => ∑ j : Fin s, (eEndV.symm (N i j)) (eA x j)) := by
              rw [hx]
              ext i
              simp only [Pi.smul_apply, map_smul, Finset.smul_sum]
            rw [hsum, map_smul, hsmul r₀] }
      left_inv := fun f => LinearMap.ext fun x => eA.injective <| funext fun i => by
        conv_rhs => rw [hdecomp x, map_sum, map_sum]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, Matrix.of_apply,
          AlgEquiv.symm_apply_apply, entry, Finset.sum_apply]
      right_inv := fun N => Matrix.ext fun i j => eEndV.symm.injective <| by
        simp only [Matrix.of_apply, AlgEquiv.symm_apply_apply]
        refine LinearMap.ext fun v => ?_
        simp only [entry, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
          Pi.single_apply, apply_ite, map_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      map_mul' := fun f g => Matrix.ext fun i k => by
        simp only [Matrix.of_apply, Matrix.mul_apply, ← map_sum, ← map_mul]
        congr 1
        refine LinearMap.ext fun v => ?_
        simp only [entry, LinearMap.coe_sum, Finset.sum_apply, mul_apply_eq_comp,
          LinearMap.coe_mk, AddHom.coe_mk]
        conv_lhs =>
          rw [hdecomp (g (eA.symm (Pi.single k v))), map_sum, map_sum, Finset.sum_apply]
      map_add' := fun f g => Matrix.ext fun i j => by
        simp only [Matrix.of_apply, Matrix.add_apply, ← map_add]
        congr 1
        exact LinearMap.ext fun _ => by simp only [entry, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply, map_add, Pi.add_apply]
      map_smul' := fun c f => Matrix.ext fun i j => by
        simp only [Matrix.of_apply, Matrix.smul_apply, ← map_smul eEndV]
        congr 1
        refine LinearMap.ext fun v => ?_
        dsimp only [entry, LinearMap.coe_mk, AddHom.coe_mk]
        rw [LinearMap.smul_apply, ← algebraMap_smul (Matrix (Fin r) (Fin r) Δ) c, map_smul]
        exact BrauerAndCentralSimple.matrixCol_algebraMap_smul c _ }⟩

/-- First half of the Double Centralizer Theorem: for any simple subalgebra `B` of a central simple
`K`-algebra `A`, its centralizer `C_A(B)` is simple and
`finrank K B * finrank K C_A(B) = finrank K A`. -/
private theorem centralizer_isSimple_and_finrank_mul {A : Type v} [Ring A] [Algebra K A]
    [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A]
    (B : Subalgebra K A) [IsSimpleRing B] :
    IsSimpleRing (Subalgebra.centralizer K (B : Set A)) ∧
      Module.finrank K B * Module.finrank K (Subalgebra.centralizer K (B : Set A)) =
        Module.finrank K A := by
  let C := Subalgebra.centralizer K (B : Set A)
  let R := TensorProduct K B Aᵐᵒᵖ
  have : IsSimpleRing (TensorProduct K Aᵐᵒᵖ B) := isSimpleRing_tensorProduct
  have hR_simp : IsSimpleRing R :=
    IsSimpleRing.of_ringEquiv (Algebra.TensorProduct.comm K Aᵐᵒᵖ B).toRingEquiv inferInstance
  -- Action of `R = B ⊗_K Aᵐᵒᵖ` on `A` and centralizer identification `C ≃ₐ[K] End_R(A)`.
  let : Module R A := Module.compHom A (envelopingActHom B).toRingHom
  have : IsScalarTower K R A := isScalarTower_compHom_end (envelopingActHom B)
  have : SMulCommClass R K A := ⟨fun r c x => by
    rw [← algebraMap_smul R c x, ← mul_smul, ← Algebra.commutes, ← Algebra.smul_def, smul_assoc]⟩
  obtain ⟨eC⟩ := centralizer_algEquiv_end_tensor_mop B
    (fun b a' y => AlgHom.mulLeftRight_apply K A b.val a' y)
  -- Apply Artin–Wedderburn to `R ≃ₐ[K] M_r(Δ)` and decompose `A ≃ₗ[M_r(Δ)] (Fin s → V)`.
  have : IsArtinianRing R := IsArtinianRing.of_finite K R
  obtain ⟨r, hr0, Δ₀, rest⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K R
  obtain ⟨instΔ₀, instAlgΔ₀, hΔ₀fd, ⟨eR₀⟩⟩ := rest
  let _ : DivisionRing Δ₀ := instΔ₀
  let _ : Algebra K Δ₀ := instAlgΔ₀
  have : FiniteDimensional K Δ₀ := hΔ₀fd
  obtain ⟨Δ, instΔ, instAlgΔ, ⟨eΔ⟩⟩ := BrauerAndCentralSimple.transportDivAlg (K := K) (D₀ := Δ₀)
  let _ : DivisionRing Δ := instΔ
  let _ : Algebra K Δ := instAlgΔ
  have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0.out
  have hΔfd : FiniteDimensional K Δ := Module.Finite.equiv eΔ.toLinearEquiv
  let eR : R ≃ₐ[K] Matrix (Fin r) (Fin r) Δ := eR₀.trans eΔ.mapMatrix
  let MΔ := Matrix (Fin r) (Fin r) Δ
  let V := Fin r → Δ
  let : Module MΔ A := Module.compHom A eR.symm.toRingHom
  have : IsScalarTower K MΔ A := isScalarTower_compHom_algHom eR.symm.toAlgHom
  let : Algebra K (Module.End MΔ V) := BrauerAndCentralSimple.matrixColEndAlgebra K Δ r
  obtain ⟨s, ⟨eA⟩⟩ := finDim_module_equiv_pi_simple (K := K) (Δ := Δ) (M := A) (r := r)
  have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun hs0 => by
    subst hs0
    exact zero_ne_one (eA.injective (funext fun i => i.elim0))
  obtain ⟨eEndV⟩ := BrauerAndCentralSimple.matrixCol_end_algEquiv_mop (K := K) (D := Δ) hr
  obtain ⟨eEndRA_M⟩ := end_pi_simple_algEquiv_matrix eR
    (fun r₀ x => congrArg (· • x) (eR.symm_apply_apply r₀)) eA eEndV
  let eCM : C ≃ₐ[K] Matrix (Fin s) (Fin s) Δᵐᵒᵖ := eC.trans eEndRA_M
  have : FiniteDimensional K Δᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv K : Δ ≃ₗ[K] Δᵐᵒᵖ)
  have : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
  have hC_simp : IsSimpleRing C := IsSimpleRing.of_ringEquiv eCM.symm.toRingEquiv inferInstance
  -- Dimension accounting:
  -- `finrank K A = s * r * finrank K Δ`, `finrank K C = s^2 * finrank K Δ`,
  -- `finrank K B * finrank K A = finrank K R = r^2 * finrank K Δ`.
  have hdimA : Module.finrank K A = s * (r * Module.finrank K Δ) := by
    let eAK : A ≃ₗ[K] (Fin s → V) :=
      { toFun := eA
        invFun := eA.symm
        left_inv := eA.left_inv
        right_inv := eA.right_inv
        map_add' := map_add eA
        map_smul' := fun c x => by
          simp only [RingHom.id_apply]
          rw [← algebraMap_smul MΔ c x, map_smul]
          exact funext fun i => BrauerAndCentralSimple.matrixCol_algebraMap_smul c (eA x i) }
    rw [eAK.finrank_eq]
    simp only [V, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hdimC : Module.finrank K C = s * s * Module.finrank K Δ := by
    rw [eCM.toLinearEquiv.finrank_eq, BrauerAndCentralSimple.finrank_matrix_eq,
      (MulOpposite.opLinearEquiv K : Δ ≃ₗ[K] Δᵐᵒᵖ).finrank_eq.symm]
  have hdimR : Module.finrank K B * Module.finrank K A = r * r * Module.finrank K Δ := by
    rw [← (MulOpposite.opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ).finrank_eq.symm,
      ← Module.finrank_tensorProduct, eR.toLinearEquiv.finrank_eq,
      BrauerAndCentralSimple.finrank_matrix_eq]
  have hmul : (Module.finrank K B * Module.finrank K C) * Module.finrank K A =
      Module.finrank K A * Module.finrank K A := by
    calc (Module.finrank K B * Module.finrank K C) * Module.finrank K A
        = (Module.finrank K B * Module.finrank K A) * Module.finrank K C := by ring
      _ = (r * r * Module.finrank K Δ) * (s * s * Module.finrank K Δ) := by rw [hdimR, hdimC]
      _ = (s * (r * Module.finrank K Δ)) * (s * (r * Module.finrank K Δ)) := by ring
      _ = Module.finrank K A * Module.finrank K A := by rw [hdimA]
  exact ⟨hC_simp, Nat.eq_of_mul_eq_mul_right Module.finrank_pos hmul⟩

/-- **Noether–Brauer–Artin Double Centralizer Theorem (1927–1933):** for every simple
`K`-subalgebra `B` of a central simple `K`-algebra `A`, its centralizer `C_A(B)` is simple,
`finrank K B * finrank K C_A(B) = finrank K A`, and `C_A(C_A(B)) = B`. -/
theorem csa_double_centralizer {A : Type v} [Ring A] [Algebra K A]
    [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A]
    (B : Subalgebra K A) [IsSimpleRing B] :
    IsSimpleRing (Subalgebra.centralizer K (B : Set A)) ∧
      Module.finrank K B * Module.finrank K (Subalgebra.centralizer K (B : Set A)) =
        Module.finrank K A ∧
      Subalgebra.centralizer K ((Subalgebra.centralizer K (B : Set A) : Subalgebra K A) : Set A) =
        B := by
  set C := Subalgebra.centralizer K (B : Set A)
  set CC := Subalgebra.centralizer K (C : Set A)
  obtain ⟨hC_simp, hdim_BC⟩ := centralizer_isSimple_and_finrank_mul B
  obtain ⟨_, hdim_CC⟩ := centralizer_isSimple_and_finrank_mul C
  have hle : B ≤ CC := fun b hb => by
    rw [Subalgebra.mem_centralizer_iff]
    exact fun c hc => (hc b hb).symm
  have hfin_eq : Module.finrank K B = Module.finrank K CC :=
    Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := K) (M := C))
      (by rw [hdim_BC, mul_comm, hdim_CC])
  have hsub : B.toSubmodule = CC.toSubmodule := Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  exact ⟨hC_simp, hdim_BC, SetLike.ext fun x => (SetLike.ext_iff.mp hsub x).symm⟩

end DoubleCentralizer

/-! ### Degree, maximal subfields, and all-characteristic splitting -/

section MaximalSubfieldAndSplitting

variable {K : Type u} [Field K]

/-- Degree `√(dim_K A)` of a central simple `K`-algebra `A`. -/
@[expose] noncomputable def csaDegree (K : Type u) (A : Type v) [Field K] [Ring A]
    [Algebra K A] : ℕ :=
  Nat.sqrt (Module.finrank K A)

/-- Every finite-dimensional division `K`-algebra admits a maximal commutative `K`-subalgebra. -/
private theorem exists_max_comm_subalgebra {D : Type v} [DivisionRing D]
    [Algebra K D] [FiniteDimensional K D] :
    ∃ B : Subalgebra K D, (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) ∧
      (∀ M : Subalgebra K D, (∀ x ∈ M, ∀ y ∈ M, x * y = y * x) → B ≤ M → M = B) := by
  classical
  let dims : Finset ℕ :=
    Finset.filter (fun k => ∃ B : Subalgebra K D,
      (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) ∧ Module.finrank K B = k)
      (Finset.range (Module.finrank K D + 1))
  have hne_fin : dims.Nonempty := by
    refine ⟨Module.finrank K (⊥ : Subalgebra K D), Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Submodule.finrank_le (⊥ : Subalgebra K D).toSubmodule)), ⊥, ?_, rfl⟩⟩
    intro x hx y hy
    rcases Algebra.mem_bot.mp hx with ⟨a, rfl⟩
    rcases Algebra.mem_bot.mp hy with ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  obtain ⟨B, hBcomm, hBfin⟩ := (Finset.mem_filter.mp (Finset.max'_mem dims hne_fin)).right
  refine ⟨B, hBcomm, fun M hMcomm hBM => ?_⟩
  have hle : Module.finrank K M ≤ dims.max' hne_fin :=
    Finset.le_max' dims _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le M.toSubmodule)),
        M, hMcomm, rfl⟩)
  have hge : dims.max' hne_fin ≤ Module.finrank K M :=
    hBfin ▸ Submodule.finrank_mono (show B.toSubmodule ≤ M.toSubmodule from hBM)
  have hfin : Module.finrank K B = Module.finrank K M := by omega
  have hsub : B.toSubmodule = M.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq (show B.toSubmodule ≤ M.toSubmodule from hBM) hfin
  exact SetLike.ext fun x => (SetLike.ext_iff.mp hsub x).symm

/-- Every nonzero element of a `K`-subalgebra of a finite-dimensional division `K`-algebra has a
right inverse inside the subalgebra. -/
private theorem exists_right_inv_of_subalgebra_div {D : Type v}
    [DivisionRing D] [Algebra K D] [FiniteDimensional K D] (B : Subalgebra K D)
    {x : B} (hx : x ≠ 0) : ∃ y : B, x * y = 1 := by
  let mulX : B →ₗ[K] B :=
    { toFun := fun b => x * b
      map_add' := fun a b => mul_add x a b
      map_smul' := fun c a => by simp [Algebra.smul_def, mul_assoc, Algebra.commutes] }
  have hinj : Function.Injective mulX := fun a b h =>
    Subtype.ext (mul_left_cancel₀ (fun h0 => hx (Subtype.ext h0)) (congrArg Subtype.val h))
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj 1

/-- Every `K`-subalgebra of a finite-dimensional division `K`-algebra is a simple ring. -/
private theorem isSimpleRing_subalgebra_div {D : Type v}
    [DivisionRing D] [Algebra K D] [FiniteDimensional K D] (B : Subalgebra K D) :
    IsSimpleRing B := by
  have : Nontrivial B := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, fun I hI => ?_⟩
  by_cases h0 : ∀ x ∈ I, x = 0
  · exact Or.inl (eq_bot_iff.mpr h0)
  · right
    push Not at h0
    obtain ⟨x, hxI, hx0⟩ := h0
    obtain ⟨y, hy⟩ := exists_right_inv_of_subalgebra_div B hx0
    exact Ideal.eq_top_of_isUnit_mem I (hy ▸ hI.mul_mem_of_left y hxI) isUnit_one

/-- **Maximal subfield degree theorem:** in any finite-dimensional central division `K`-algebra
`D`, every maximal commutative `K`-subalgebra `B` satisfies `C_D(B) = B` and
`finrank K B = csaDegree K D`, and such a maximal subfield `L : Type u` of degree `csaDegree K D`
always embeds into `D`. -/
theorem csa_exists_maximal_subfield_eq_degree {D : Type v}
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] :
    (∀ B : Subalgebra K D, (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) →
      (∀ M : Subalgebra K D, (∀ x ∈ M, ∀ y ∈ M, x * y = y * x) → B ≤ M → M = B) →
      Subalgebra.centralizer K (B : Set D) = B ∧ Module.finrank K B = csaDegree K D) ∧
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
      Nonempty (L →ₐ[K] D) ∧ Module.finrank K L = csaDegree K D := by
  -- Every maximal commutative subalgebra is self-centralizing, hence of dimension `csaDegree K D`.
  have hmax_spec (B : Subalgebra K D) (hBcomm : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x)
      (hBmax : ∀ M : Subalgebra K D, (∀ x ∈ M, ∀ y ∈ M, x * y = y * x) → B ≤ M → M = B) :
      Subalgebra.centralizer K (B : Set D) = B ∧ Module.finrank K B = csaDegree K D := by
    have hCB : Subalgebra.centralizer K (B : Set D) = B := by
      refine le_antisymm (fun c hc => ?_) fun b hb => by
        rw [Subalgebra.mem_centralizer_iff]
        exact fun x hx => hBcomm x hx b hb
      let M : Subalgebra K D := Algebra.adjoin K ((B : Set D) ∪ {c})
      have hgen : ∀ s ∈ (B : Set D) ∪ {c}, ∀ t ∈ (B : Set D) ∪ {c}, s * t = t * s := by
        rintro s (hsB | rfl) t (htB | rfl)
        · exact hBcomm s hsB t htB
        · exact hc s hsB
        · exact (hc t htB).symm
        · rfl
      have hMcomm : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x := fun x hx =>
        Algebra.adjoin_induction (fun s hs y hy =>
          Algebra.adjoin_induction (fun t ht => hgen s hs t ht)
            (fun r => (Algebra.commutes r s).symm)
            (fun _ _ _ _ hu hv => by rw [mul_add, add_mul, hu, hv])
            (fun _ _ _ _ hu hv => by rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]) hy)
          (fun r y _ => Algebra.commutes r y)
          (fun _ _ _ _ hu hv y hy => by rw [add_mul, mul_add, hu y hy, hv y hy])
          (fun _ _ _ _ hu hv y hy => by rw [mul_assoc, hv y hy, ← mul_assoc, hu y hy, mul_assoc])
          hx
      exact hBmax M hMcomm (fun _ hb => Algebra.subset_adjoin (Or.inl hb)) ▸
        Algebra.subset_adjoin (Or.inr rfl)
    have : IsSimpleRing B := isSimpleRing_subalgebra_div B
    obtain ⟨_, hdim, _⟩ := csa_double_centralizer (K := K) (A := D) B
    rw [hCB] at hdim
    exact ⟨hCB, by rw [csaDegree, ← hdim, Nat.sqrt_eq]⟩
  -- Pick a maximal commutative subalgebra `B`, equip it with `Field`, and lower it into `Type u`.
  obtain ⟨B, hBcomm, hBmax⟩ := exists_max_comm_subalgebra (K := K) (D := D)
  have hBdeg : Module.finrank K B = csaDegree K D := (hmax_spec B hBcomm hBmax).right
  classical
  let invB (x : B) : B :=
    if h : x = 0 then 0 else Classical.choose (exists_right_inv_of_subalgebra_div B h)
  let instFieldB : Field B :=
    { (inferInstance : Ring B) with
      mul_comm := fun x y => Subtype.ext (hBcomm x.val x.property y.val y.property)
      inv := invB
      exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
      mul_inv_cancel := fun x hx => by
        dsimp only [Inv.inv, invB]
        simp only [hx, ↓reduceDIte]
        exact Classical.choose_spec (exists_right_inv_of_subalgebra_div B hx)
      inv_zero := by simp only [invB, ↓reduceDIte]
      nnqsmul := _
      qsmul := _ }
  obtain ⟨L, instDivL, instAlgL, ⟨eL⟩⟩ := BrauerAndCentralSimple.transportDivAlg (K := K) (D₀ := B)
  let : DivisionRing L := instDivL
  let : Algebra K L := instAlgL
  let instFieldL : Field L :=
    { instDivL with
      mul_comm := fun x y => eL.symm.injective (by simp only [map_mul, mul_comm]) }
  let : Field L := instFieldL
  exact ⟨hmax_spec, L, instFieldL, instAlgL, ⟨B.val.comp eL.symm.toAlgHom⟩,
    by rw [← eL.toLinearEquiv.finrank_eq, hBdeg]⟩

/-- **Square-dimension theorem:** every finite-dimensional central simple `K`-algebra has positive
exact-square dimension `finrank K A = (csaDegree K A) ^ 2` with `1 ≤ csaDegree K A`. -/
theorem csa_finrank_eq_sq {A : Type v} [Ring A] [Algebra K A]
    [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] :
    1 ≤ csaDegree K A ∧ Module.finrank K A = csaDegree K A ^ 2 := by
  obtain ⟨D, instD, instAlg, n, rest⟩ := wedderburn_csa_structure (K := K) (A := A)
  obtain ⟨hn, hDcent, hDfd, ⟨e⟩⟩ := rest
  let : DivisionRing D := instD
  let : Algebra K D := instAlg
  have hD_sq : Module.finrank K D = csaDegree K D ^ 2 := by
    obtain ⟨B, hBcomm, hBmax⟩ := exists_max_comm_subalgebra (K := K) (D := D)
    obtain ⟨hCB, hBdeg⟩ := (csa_exists_maximal_subfield_eq_degree (K := K) (D := D)).left
      B hBcomm hBmax
    have : IsSimpleRing B := isSimpleRing_subalgebra_div B
    obtain ⟨_, hdim, _⟩ := csa_double_centralizer (K := K) (A := D) B
    rw [hCB, hBdeg, ← sq] at hdim
    exact hdim.symm
  have hA_fin : Module.finrank K A = (n * csaDegree K D) ^ 2 := by
    rw [e.toLinearEquiv.finrank_eq, BrauerAndCentralSimple.finrank_matrix_eq, hD_sq]
    ring
  have hD_pos : 1 ≤ csaDegree K D := Nat.pos_of_ne_zero fun hz => by
    have hpos : 1 ≤ Module.finrank K D := Module.finrank_pos
    rw [hD_sq, hz] at hpos
    omega
  have hdegA : csaDegree K A = n * csaDegree K D := by
    rw [csaDegree, hA_fin, sq, Nat.sqrt_eq]
  rw [hdegA]
  exact ⟨Nat.mul_pos hn hD_pos, hA_fin⟩

/-- **Maximal subfield splitting theorem:** any field extension `L / K` of degree
`[L : K] = csaDegree K D` embedding into a finite-dimensional central division `K`-algebra `D`
splits `D` over `L`: `TensorProduct K L D ≃ₐ[L] Matrix (Fin d) (Fin d) L` (valid in every
characteristic). -/
theorem csa_divAlg_split_of_subfield {L : Type v} {D : Type w}
    [Field L] [Algebra K L] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] (ι : L →ₐ[K] D)
    (hdeg : Module.finrank K L = csaDegree K D) :
    Nonempty (TensorProduct K L D ≃ₐ[L] Matrix (Fin (csaDegree K D)) (Fin (csaDegree K D)) L) := by
  have : FiniteDimensional K L := Module.Finite.of_injective ι.toLinearMap ι.toRingHom.injective
  set d := csaDegree K D
  obtain ⟨hd_pos, hD_sq⟩ := csa_finrank_eq_sq (K := K) (A := D)
  -- View `D` as a right `L`-vector space of dimension `d`, acted on by `L ⊗_K D` via
  -- `(l ⊗ₜ y) ↦ (x ↦ y * x * ι l)`.
  let D_r := D
  let instModLD : Module L D_r :=
    { smul := fun l x => x * ι l
      one_smul := fun x => show x * ι 1 = x by rw [map_one, mul_one]
      mul_smul := fun l₁ l₂ x => show x * ι (l₁ * l₂) = (x * ι l₂) * ι l₁ by
        rw [mul_comm l₁ l₂, map_mul, mul_assoc]
      smul_zero := fun l => zero_mul (ι l)
      smul_add := fun l x y => add_mul x y (ι l)
      add_smul := fun l₁ l₂ x => show x * ι (l₁ + l₂) = x * ι l₁ + x * ι l₂ by
        rw [map_add, mul_add]
      zero_smul := fun x => show x * ι 0 = 0 by rw [map_zero, mul_zero] }
  have : IsScalarTower K L D_r :=
    ⟨fun c l x => show x * ι (c • l) = c • (x * ι l) by
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, ← mul_assoc, ← Algebra.commutes c x,
        mul_assoc, ← Algebra.smul_def]⟩
  have : FiniteDimensional L D_r := Module.Finite.of_restrictScalars_finite K L D_r
  have hfinLD : Module.finrank L D_r = d := by
    have hmul := Module.finrank_mul_finrank K L D_r
    rw [hdeg, hD_sq, sq] at hmul
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
  let Ψ : TensorProduct K L D →ₐ[L] Module.End L D_r :=
    Algebra.TensorProduct.lift (Algebra.ofId L (Module.End L D_r))
      { toFun := fun y =>
          { toFun := fun x => y * x
            map_add' := fun x₁ x₂ => mul_add y x₁ x₂
            map_smul' := fun l x => (mul_assoc y x (ι l)).symm }
        map_one' := LinearMap.ext fun x => one_mul x
        map_mul' := fun y₁ y₂ => LinearMap.ext fun x => mul_assoc y₁ y₂ x
        map_zero' := LinearMap.ext fun x => zero_mul x
        map_add' := fun y₁ y₂ => LinearMap.ext fun x => add_mul y₁ y₂ x
        commutes' := fun c => LinearMap.ext fun x => by
          rw [Module.algebraMap_end_apply]
          exact (Algebra.smul_def c x).symm }
      fun l y => LinearMap.ext fun x => mul_assoc y x (ι l)
  -- Simplicity of `L ⊗_K D` gives injectivity, and matching `K`-dimensions gives surjectivity.
  have : IsSimpleRing (TensorProduct K D L) := isSimpleRing_tensorProduct
  have : IsSimpleRing (TensorProduct K L D) :=
    IsSimpleRing.of_ringEquiv (Algebra.TensorProduct.comm K D L).toRingEquiv inferInstance
  have : Nontrivial (Module.End L D_r) :=
    ⟨⟨0, 1, fun h => zero_ne_one (α := D_r) (congrArg (· (1 : D_r)) h)⟩⟩
  have hΨ_inj : Function.Injective Ψ := Ψ.toRingHom.injective
  have hdim_eq : Module.finrank K (TensorProduct K L D) = Module.finrank K (Module.End L D_r) := by
    have h1 := Module.finrank_mul_finrank K L (Module.End L D_r)
    rw [Module.finrank_tensorProduct, hdeg, hD_sq, ← h1, hdeg, Module.finrank_linearMap, hfinLD]
    ring
  have hΨ_surj : Function.Surjective Ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (Ψ.restrictScalars K).toLinearMap) hdim_eq).mp hΨ_inj
  let bL : Module.Basis (Fin d) L D_r := (Module.finBasis L D_r).reindex (finCongr hfinLD)
  exact ⟨(AlgEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩).trans (LinearMap.toMatrixAlgEquiv bL)⟩

end MaximalSubfieldAndSplitting

end Cslib.Algebra.BrauerAndCentralSimple
