/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Card

import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtendBlock
import CslibFrontier.Tactic.SumRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matroid Contraction Atlas for Mason's Inequality

Finite-set matroid kernel and rational combinatorial-atlas proof of Mason's second conjecture
(`Cslib.Combinatorics.Matroid.FinMatroid.mason_ultra_log_concave`) following [ChanPak2022]
(Sections 3–4). The contraction-atlas machinery—contraction `M / u` on `{e : E // e ≠ u}`, the
symmetric `(E ⊕ Unit) × (E ⊕ Unit)` matrix `Q(M, k)`, the rational graph Laplacian surjectivity
lemma, the `k = 1` parallel-class base case, the `k ≥ 2` contraction pullback identities, and the
inductive hyperbolicity proof—is private to this module; callers consume the `FinMatroid` kernel,
`FinMatroid.indepCount`, and `FinMatroid.mason_ultra_log_concave`.

## Main definitions

* `Cslib.Combinatorics.Matroid.FinMatroid`: `Finset`-based finite matroid kernel on a `Fintype`.
* `Cslib.Combinatorics.Matroid.FinMatroid.indepCount`: number `I_k(M)` of `k`-element independent
  subsets of a `FinMatroid`.

## Main results

* `Cslib.Combinatorics.Matroid.FinMatroid.mason_ultra_log_concave`: Mason's second conjecture on
  `FinMatroid`, `(k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤ k * (M.indepCount k) ^ 2`
  for every `1 ≤ k`.

## References

* [S. H. Chan and I. Pak, *Introduction to the combinatorial atlas*, Expo. Math. 40 (2022),
  no. 4, 1014–1048][ChanPak2022] (arXiv:2203.01533, Sections 3–4).
-/

public section

namespace Cslib.Combinatorics.Matroid

open Matrix

/-! ### 1. Finite-Set Matroid Kernel, Contraction, and Counting Helpers -/

/-- `Finset`-based finite matroid representation used so contraction shrinks the finite index type
cleanly inside the inductive combinatorial-atlas proof. -/
structure FinMatroid (E : Type*) [Fintype E] [DecidableEq E] where
  /-- Set of independent finite subsets of `E`. -/
  Indep : Set (Finset E)
  /-- The empty set is independent. -/
  indep_empty : ∅ ∈ Indep
  /-- Any subset of an independent set is independent. -/
  indep_subset : ∀ ⦃I J : Finset E⦄, I ⊆ J → J ∈ Indep → I ∈ Indep
  /-- Independent-set augmentation axiom. -/
  indep_aug : ∀ ⦃I J : Finset E⦄, I ∈ Indep → J ∈ Indep → I.card < J.card →
    ∃ e ∈ J \ I, insert e I ∈ Indep

/-- Iterated augmentation: any independent set `I` with `I.card ≤ J.card` extends inside `I ∪ J`
to an independent set of size `J.card`. -/
private theorem FinMatroid.indep_extend {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E) :
    ∀ (d : ℕ) ⦃I J : Finset E⦄, I ∈ M.Indep → J ∈ M.Indep → I.card + d = J.card →
      ∃ T : Finset E, I ⊆ T ∧ T ⊆ I ∪ J ∧ T ∈ M.Indep ∧ T.card = J.card := by
  intro d
  induction d with
  | zero => exact fun _ _ hI _ hcard => ⟨_, le_rfl, Finset.subset_union_left, hI, by omega⟩
  | succ m ih =>
    intro I J hI hJ hcard
    obtain ⟨e, he, hIe⟩ := M.indep_aug hI hJ (by omega)
    obtain ⟨heJ, heI⟩ := Finset.mem_sdiff.mp he
    obtain ⟨T, hIT, hTsub, hTI, hTcard⟩ := ih hIe hJ (by
      have := Finset.card_insert_of_notMem heI
      omega)
    have hU : insert e I ∪ J = I ∪ J := by
      rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right I heJ)]
    exact ⟨T, (Finset.subset_insert e I).trans hIT, hU ▸ hTsub, hTI, hTcard⟩

/-- Number `I_k(M)` of `k`-element independent subsets of a `FinMatroid`. -/
@[expose] noncomputable def FinMatroid.indepCount {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) : ℕ :=
  {S : Finset E | S ∈ M.Indep ∧ S.card = k}.ncard

private lemma ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    {x : α | P x}.ncard = (Finset.univ.filter P).card := by
  simpa [Finset.coe_filter] using Set.ncard_coe_finset (Finset.univ.filter P)

private theorem FinMatroid.indepCount_zero {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) : M.indepCount 0 = 1 := by
  have hset : {S : Finset E | S ∈ M.Indep ∧ S.card = 0} = {∅} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.card_eq_zero]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ M.indep_empty, h⟩⟩
  rw [FinMatroid.indepCount, hset, Set.ncard_singleton]

private theorem FinMatroid.contract_indep_aug {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (u : E) (I J : Finset { e : E // e ≠ u })
    (hI : insert u (I.map ⟨Subtype.val, Subtype.val_injective⟩) ∈ M.Indep)
    (hJ : insert u (J.map ⟨Subtype.val, Subtype.val_injective⟩) ∈ M.Indep)
    (hlt : I.card < J.card) :
    ∃ e ∈ J \ I,
      insert u ((insert e I).map ⟨Subtype.val, Subtype.val_injective⟩) ∈ M.Indep := by
  have hu_not_mem (S : Finset { e : E // e ≠ u }) :
      u ∉ S.map ⟨Subtype.val, Subtype.val_injective⟩ :=
    fun h => (Finset.mem_map.mp h).elim fun x hx => x.property hx.2
  have hcard : (insert u (I.map ⟨Subtype.val, Subtype.val_injective⟩)).card <
      (insert u (J.map ⟨Subtype.val, Subtype.val_injective⟩)).card := by
    rw [Finset.card_insert_of_notMem (hu_not_mem I), Finset.card_insert_of_notMem (hu_not_mem J),
      Finset.card_map, Finset.card_map]
    omega
  obtain ⟨e, he, hIe⟩ := M.indep_aug hI hJ hcard
  obtain ⟨heJ, heI⟩ := Finset.mem_sdiff.mp he
  have heu : e ≠ u := fun h => heI (Finset.mem_insert.mpr (.inl h))
  obtain ⟨x, hxJ, rfl⟩ := Finset.mem_map.mp ((Finset.mem_insert.mp heJ).resolve_left heu)
  refine ⟨x, Finset.mem_sdiff.mpr ⟨hxJ, fun h =>
    heI (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, h, rfl⟩))⟩, ?_⟩
  rwa [Finset.map_insert, Function.Embedding.coeFn_mk, Finset.insert_comm]

/-- Contraction `M / u` of a private `FinMatroid` by a non-loop element `u`. -/
private def FinMatroid.contract {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E)
    (u : E) (hu : {u} ∈ M.Indep) : FinMatroid { e : E // e ≠ u } where
  Indep := { T | insert u (T.map ⟨Subtype.val, Subtype.val_injective⟩) ∈ M.Indep }
  indep_empty := by simpa using hu
  indep_subset _ _ hsub hJ :=
    M.indep_subset (Finset.insert_subset_insert u (Finset.map_subset_map.mpr hsub)) hJ
  indep_aug I J hI hJ hlt := M.contract_indep_aug u I J hI hJ hlt

/-- Restrict a finite sum to the subtype `{x // P x}` when all terms outside `P` vanish. -/
private lemma sum_subtype_of_zero {α β : Type*} [Fintype α] [AddCommMonoid β]
    (P : α → Prop) [DecidablePred P] (f : α → β) (hf : ∀ x, ¬ P x → f x = 0) :
    (∑ x : α, f x) = ∑ x : { x : α // P x }, f x.val := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P,
    Finset.sum_eq_zero (fun x hx => hf x (Finset.mem_filter.mp hx).2), add_zero]
  exact Finset.sum_subtype (Finset.univ.filter P) (fun x => by simp) f

/-- Double-counting incidence over a finite family `ℱ` of sets and a finite index type `ι`. -/
private lemma sum_card_filter_rel {ι E : Type*} [Fintype ι]
    (ℱ : Finset (Finset E)) (R : ι → Finset E → Prop) [∀ i S, Decidable (R i S)] (r : ℕ)
    (hcard : ∀ S ∈ ℱ, (Finset.univ.filter fun i : ι => R i S).card = r) :
    (∑ i : ι, (ℱ.filter fun S => R i S).card) = r * ℱ.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun S hS => by
    simpa only [Finset.card_filter] using hcard S hS, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Number of `r`-element independent subsets of `M` containing `A`. -/
private noncomputable def FinMatroid.supCount {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (r : ℕ) (A : Finset E) : ℕ :=
  {S : Finset E | S ∈ M.Indep ∧ S.card = r ∧ A ⊆ S}.ncard

/-- The only independent `|A|`-set containing `A` is `A` itself, if it is independent. -/
private theorem FinMatroid.supCount_card {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (A : Finset E) [Decidable (A ∈ M.Indep)] :
    M.supCount A.card A = if A ∈ M.Indep then 1 else 0 := by
  have hS : ∀ S : Finset E, (S.card = A.card ∧ A ⊆ S) ↔ S = A := fun S =>
    ⟨fun ⟨hc, hAS⟩ => (Finset.eq_of_subset_of_card_le hAS hc.le).symm, fun h => h ▸ ⟨rfl, le_rfl⟩⟩
  have hset : {S : Finset E | S ∈ M.Indep ∧ S = A} = if A ∈ M.Indep then {A} else ∅ := by
    ext S
    split_ifs with hA <;> simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and] <;> grind
  simp only [FinMatroid.supCount, hS, hset]
  split_ifs <;> simp

/-- Number of `r`-element independent subsets of `M` containing `A` and a further element
`u ∉ A` (zero when `u ∈ A`). -/
private noncomputable def FinMatroid.extCount {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (r : ℕ) (u : E) (A : Finset E) : ℚ :=
  if u ∈ A then 0 else (M.supCount r (insert u A) : ℚ)

/-- Double counting: every independent `r`-set `S ⊇ A` has `r - |A|` elements `u ∈ S \ A`. -/
private theorem FinMatroid.sum_extCount {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (r : ℕ) (A : Finset E) :
    (∑ u : E, M.extCount r u A) = ((r - A.card : ℕ) : ℚ) * M.supCount r A := by
  classical
  let ℱ := Finset.univ.filter fun S : Finset E => S ∈ M.Indep ∧ S.card = r ∧ A ⊆ S
  have hterm (u : E) : M.extCount r u A = ((ℱ.filter fun S => u ∈ S ∧ u ∉ A).card : ℚ) := by
    by_cases huA : u ∈ A
    · simp [FinMatroid.extCount, huA]
    · simp only [FinMatroid.extCount, huA, ite_false, FinMatroid.supCount,
        ncard_setOf_eq_card_filter, ℱ, Finset.filter_filter]
      exact congrArg (Nat.cast ∘ Finset.card) <| Finset.filter_congr fun S _ => by
        grind [Finset.insert_subset_iff]
  have hnat := sum_card_filter_rel ℱ (fun u S => u ∈ S ∧ u ∉ A) (r - A.card) fun S hS => by
    obtain ⟨-, hScard, hAS⟩ := (Finset.mem_filter.mp hS).2
    rw [show (Finset.univ.filter fun u => u ∈ S ∧ u ∉ A) = S \ A from Finset.ext fun _ => by simp,
      Finset.card_sdiff_of_subset hAS, hScard]
  simp only [hterm, FinMatroid.supCount, ncard_setOf_eq_card_filter]
  exact_mod_cast hnat

/-- `extCount` vanishes at loops `u`, since no independent set contains them. -/
private theorem FinMatroid.extCount_of_loop {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (r : ℕ) {u : E} (hu : {u} ∉ M.Indep) (A : Finset E) :
    M.extCount r u A = 0 := by
  have hempty : {S : Finset E | S ∈ M.Indep ∧ S.card = r ∧ insert u A ⊆ S} = ∅ :=
    Set.eq_empty_of_forall_notMem fun S ⟨hS, _, huS⟩ => hu <| M.indep_subset
      (Finset.singleton_subset_iff.mpr (Finset.insert_subset_iff.mp huS).1) hS
  simp [FinMatroid.extCount, FinMatroid.supCount, hempty]

/-- `sum_extCount` restricted to the non-loops of `M`. -/
private theorem FinMatroid.sum_nonloop_extCount {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) [DecidablePred fun u : E => {u} ∈ M.Indep] (r : ℕ) (A : Finset E) :
    (∑ u : { u : E // {u} ∈ M.Indep }, M.extCount r u.val A) =
      ((r - A.card : ℕ) : ℚ) * M.supCount r A := by
  rw [← M.sum_extCount]
  exact (sum_subtype_of_zero _ _ fun u hu => M.extCount_of_loop r hu A).symm

/-! ### 2. Symmetric Quadratic Form, Connected Rational Laplacian, and Contraction Matrix -/

/-- Hyperbolic signature criterion: if `h^T M h > 0` and `u^T M h = 0 → u^T M u ≤ 0`, then
`(v^T M v)(h^T M h) ≤ (v^T M h)^2` for all `v`. -/
private theorem hyp_of_orth_nonpos {ι : Type*} [Fintype ι] {M : Matrix ι ι ℚ}
    (hsym : M.IsSymm) (h : ι → ℚ) (hh : 0 < h ⬝ᵥ (M *ᵥ h))
    (horth : ∀ u : ι → ℚ, u ⬝ᵥ (M *ᵥ h) = 0 → u ⬝ᵥ (M *ᵥ u) ≤ 0) :
    ∀ v : ι → ℚ, (v ⬝ᵥ (M *ᵥ v)) * (h ⬝ᵥ (M *ᵥ h)) ≤ (v ⬝ᵥ (M *ᵥ h)) ^ 2 := by
  intro v
  set a := h ⬝ᵥ (M *ᵥ h)
  set b := v ⬝ᵥ (M *ᵥ h)
  have huu := horth (a • v - b • h) (by
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    ring)
  have hexp : (a • v - b • h) ⬝ᵥ (M *ᵥ (a • v - b • h)) = a * (a * (v ⬝ᵥ (M *ᵥ v)) - b ^ 2) := by
    simp only [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, smul_dotProduct,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      hsym.dotProduct_mulVec_comm (x := h) (y := v)]
    ring
  linarith [nonpos_of_mul_nonpos_right (hexp ▸ huu) hh]

/-- For a symmetric nonnegative matrix `A` on a nonempty finite type `U` whose positive-weight graph
has diameter `≤ 2`, the rational graph Laplacian is PSD and maps onto zero-sum vectors. -/
private theorem laplacian_surj {U : Type*} [Fintype U] [Nonempty U]
    (A : U → U → ℚ) (hsym : ∀ u v, A u v = A v u) (hnn : ∀ u v, 0 ≤ A u v)
    (hconn : ∀ u v : U, u ≠ v → 0 < A u v ∨ ∃ t : U, 0 < A u t ∧ 0 < A t v) :
    let d : U → ℚ := fun u => ∑ v : U, A u v
    let L : (U → ℚ) → (U → ℚ) := fun w u => d u * w u - ∑ v : U, A u v * w v
    (∀ w : U → ℚ, 0 ≤ ∑ u : U, w u * L w u) ∧
    (∀ r : U → ℚ, (∑ u : U, r u) = 0 → ∃ w : U → ℚ, L w = r) := by
  classical
  intro d L
  have hquad (w : U → ℚ) :
      2 * ∑ u : U, w u * L w u = ∑ u : U, ∑ v : U, A u v * (w u - w v) ^ 2 := by
    have h1 : ∑ u : U, w u * L w u = ∑ u : U, ∑ v : U, A u v * (w u ^ 2 - w u * w v) := by
      sum_ring [L, d]
    have h2 : ∑ u : U, w u * L w u = ∑ u : U, ∑ v : U, A u v * (w v ^ 2 - w v * w u) := by
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hsym v u]
    exact (two_mul _).trans ((congrArg₂ (· + ·) h1 h2).trans (by sum_ring))
  have hnn_term (w : U → ℚ) (u v : U) : 0 ≤ A u v * (w u - w v) ^ 2 :=
    mul_nonneg (hnn u v) (sq_nonneg _)
  refine ⟨fun w => by
    have hnn_sum : 0 ≤ ∑ u : U, ∑ v : U, A u v * (w u - w v) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hnn_term w u v
    linarith [hquad w], fun r hr => ?_⟩
  let Llin : (U → ℚ) →ₗ[ℚ] (U → ℚ) := (Matrix.diagonal d - Matrix.of A).mulVecLin
  let sumLin : (U → ℚ) →ₗ[ℚ] ℚ := ∑ u : U, LinearMap.proj (R := ℚ) u
  have hLlin (w : U → ℚ) : Llin w = L w :=
    funext fun u => by simp [Llin, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, L]
  have hrange_le : LinearMap.range Llin ≤ LinearMap.ker sumLin := by
    rintro _ ⟨w, rfl⟩
    simp only [LinearMap.mem_ker, hLlin, sumLin, LinearMap.sum_apply, LinearMap.proj_apply, L, d,
      Finset.sum_sub_distrib, Finset.sum_mul, sub_eq_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hsym v u]
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hker_le : LinearMap.ker Llin ≤ Submodule.span ℚ {fun _ : U => (1 : ℚ)} := fun w hw => by
    have hsum0 : ∑ u : U, ∑ v : U, A u v * (w u - w v) ^ 2 = 0 := by
      simpa [← congrFun (hLlin w), LinearMap.mem_ker.1 hw] using (hquad w).symm
    have hstep {a b : U} (hab : 0 < A a b) : w a = w b := by
      have ha := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
        Finset.sum_nonneg fun v _ => hnn_term w u v).mp hsum0 a (Finset.mem_univ a)
      have hab0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hnn_term w a v).mp ha b
        (Finset.mem_univ b)
      linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hab0).resolve_left hab.ne')]
    have hconst (u : U) : w u₀ = w u :=
      (eq_or_ne u₀ u).elim (· ▸ rfl) fun hu =>
        (hconn u₀ u hu).elim hstep fun ⟨_, h1, h2⟩ => (hstep h1).trans (hstep h2)
    exact Submodule.mem_span_singleton.mpr ⟨w u₀, funext fun u => by simpa using hconst u⟩
  have hfin_ker : Module.finrank ℚ (LinearMap.ker Llin) ≤ 1 :=
    (Submodule.finrank_mono hker_le).trans_eq <| finrank_span_singleton fun h => by
      simpa using congrFun h u₀
  have hrn_sum : Module.finrank ℚ (LinearMap.ker sumLin) + 1 = Module.finrank ℚ (U → ℚ) :=
    Module.Dual.finrank_ker_add_one_of_ne_zero fun h => by
      simpa [sumLin, Pi.single_apply] using LinearMap.congr_fun h (Pi.single u₀ 1)
  have hrange_eq : LinearMap.range Llin = LinearMap.ker sumLin :=
    Submodule.eq_of_le_of_finrank_eq hrange_le (by
      have := LinearMap.finrank_range_add_finrank_ker Llin
      have := Submodule.finrank_mono hrange_le
      omega)
  obtain ⟨w, hw⟩ : r ∈ LinearMap.range Llin := hrange_eq.symm ▸ by simpa [sumLin] using hr
  exact ⟨w, hLlin w ▸ hw⟩

/-- The symmetric `(E ⊕ Unit) × (E ⊕ Unit)` contraction-atlas matrix `Q(M, k)` (`k ≥ 1`). -/
private noncomputable def matroidMat {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) : Matrix (E ⊕ Unit) (E ⊕ Unit) ℚ
  | Sum.inl e, Sum.inl f =>
      if e = f then 0
      else ({S : Finset E | S ∈ M.Indep ∧ S.card = k + 1 ∧ e ∈ S ∧ f ∈ S}.ncard : ℚ)
  | Sum.inl e, Sum.inr () =>
      ({S : Finset E | S ∈ M.Indep ∧ S.card = k ∧ e ∈ S}.ncard : ℚ)
  | Sum.inr (), Sum.inl e =>
      ({S : Finset E | S ∈ M.Indep ∧ S.card = k ∧ e ∈ S}.ncard : ℚ)
  | Sum.inr (), Sum.inr () => (M.indepCount (k - 1) : ℚ)

private theorem matroidMat_symm {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) : (matroidMat M k).IsSymm := by
  ext i j
  rcases i with e | ⟨⟩ <;> rcases j with f | ⟨⟩ <;> simp only [transpose_apply, matroidMat]
  by_cases hef : e = f
  · simp [hef]
  · simp only [hef, Ne.symm hef, ↓reduceIte, Nat.cast_inj]
    congr 1
    ext S
    exact and_congr_right fun _ => and_congr_right fun _ => and_comm

private theorem matroidMat_nonneg {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) : ∀ i j : E ⊕ Unit, 0 ≤ matroidMat M k i j := by
  intro i j
  rcases i with e | ⟨⟩ <;> rcases j with f | ⟨⟩ <;> dsimp only [matroidMat] <;>
    first | (split_ifs <;> positivity) | positivity

/-- Element indicator vector `h = (1, ..., 1, 0)` on `E ⊕ Unit`. -/
private def mhVec (E : Type*) : E ⊕ Unit → ℚ
  | Sum.inl _ => 1
  | Sum.inr () => 0

/-- Apex basis vector `e₀ = (0, ..., 0, 1)` on `E ⊕ Unit`. -/
private def me0Vec (E : Type*) : E ⊕ Unit → ℚ
  | Sum.inl _ => 0
  | Sum.inr () => 1

/-- Restriction of `v : E ⊕ Unit → ℚ` to `{ e : E // e ≠ u } ⊕ Unit`. -/
private def restrictVec {E : Type*} (u : E) (v : E ⊕ Unit → ℚ) :
    { e : E // e ≠ u } ⊕ Unit → ℚ
  | Sum.inl e => v (Sum.inl e.val)
  | Sum.inr () => v (Sum.inr ())

/-- Hyperbolic property of `matroidMat M k` with respect to `mhVec E`. -/
private def MHypH {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E) (k : ℕ) : Prop :=
  ∀ v : E ⊕ Unit → ℚ,
    (v ⬝ᵥ (matroidMat M k *ᵥ v)) * (mhVec E ⬝ᵥ (matroidMat M k *ᵥ mhVec E)) ≤
      (v ⬝ᵥ (matroidMat M k *ᵥ mhVec E)) ^ 2

private theorem matroidMat_inl_inl {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) (e f : E) :
    matroidMat M k (Sum.inl e) (Sum.inl f) =
      if e = f then 0 else (M.supCount (k + 1) {e, f} : ℚ) := by
  simp only [matroidMat, FinMatroid.supCount, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]

private theorem matroidMat_inl_inr {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) (e : E) :
    matroidMat M k (Sum.inl e) (Sum.inr ()) = (M.supCount k {e} : ℚ) := by
  simp only [matroidMat, FinMatroid.supCount, Finset.singleton_subset_iff]

private theorem matroidMat_inr_inl {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) (e : E) :
    matroidMat M k (Sum.inr ()) (Sum.inl e) = (M.supCount k {e} : ℚ) :=
  matroidMat_inl_inr M k e

private theorem matroidMat_inr_inr {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) :
    matroidMat M k (Sum.inr ()) (Sum.inr ()) = (M.supCount (k - 1) ∅ : ℚ) := by
  simp [matroidMat, FinMatroid.supCount, FinMatroid.indepCount]

/-- Row `e` of `Q(M, k)` on `E` is `extCount (k + 1) · {e}`. -/
private theorem matroidMat_inl_inl_eq_extCount {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) (e f : E) :
    matroidMat M k (Sum.inl e) (Sum.inl f) = M.extCount (k + 1) f {e} := by
  rw [matroidMat_inl_inl, FinMatroid.extCount, Finset.pair_comm e f]
  simp only [Finset.mem_singleton, @eq_comm _ f e]

/-- Double counting: summing `Q(M, k) (inl e) (inl f)` over `f : E` equals
`k * |{S indep, |S| = k + 1, e ∈ S}|`. -/
private theorem sum_matroidMat_inl_inl {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) (e : E) :
    (∑ f : E, matroidMat M k (Sum.inl e) (Sum.inl f)) =
      (k : ℚ) * ({S : Finset E | S ∈ M.Indep ∧ S.card = k + 1 ∧ e ∈ S}.ncard : ℚ) := by
  simp only [matroidMat_inl_inl_eq_extCount, M.sum_extCount, Finset.card_singleton,
    Nat.add_sub_cancel, FinMatroid.supCount, Finset.singleton_subset_iff]

/-- Summing `supCount r {e}` over `e : E` counts each independent `r`-set `r` times. -/
private theorem FinMatroid.sum_supCount_singleton {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (r : ℕ) :
    (∑ e : E, (M.supCount r {e} : ℚ)) = (r : ℚ) * M.indepCount r := by
  simpa [FinMatroid.extCount, FinMatroid.supCount, FinMatroid.indepCount] using M.sum_extCount r ∅

private theorem dotProduct_matroidMat_mh_mh {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) :
    mhVec E ⬝ᵥ (matroidMat M k *ᵥ mhVec E) =
      ((k + 1 : ℕ) : ℚ) * (k : ℚ) * (M.indepCount (k + 1) : ℚ) := by
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, mhVec, one_mul, zero_mul, mul_one,
    mul_zero, Finset.sum_const_zero, add_zero, sum_matroidMat_inl_inl, ← Finset.mul_sum]
  have h := M.sum_supCount_singleton (k + 1)
  simp only [FinMatroid.supCount, Finset.singleton_subset_iff] at h
  rw [h]
  push_cast
  ring

private theorem dotProduct_matroidMat_mh_me0 {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) :
    mhVec E ⬝ᵥ (matroidMat M k *ᵥ me0Vec E) = (k : ℚ) * (M.indepCount k : ℚ) := by
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, mhVec, me0Vec, one_mul, zero_mul, mul_one,
    mul_zero, Finset.sum_const_zero, add_zero, zero_add, Fintype.sum_unique,
    show (default : Unit) = () from rfl, matroidMat_inl_inr, M.sum_supCount_singleton]

private theorem dotProduct_matroidMat_me0_me0 {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) :
    me0Vec E ⬝ᵥ (matroidMat M k *ᵥ me0Vec E) = (M.indepCount (k - 1) : ℚ) := by
  simp [dotProduct, mulVec, Fintype.sum_sum_type, me0Vec, matroidMat]

/-- Reduction of `MHypH M k` to checking nonpositivity on vectors orthogonal to `Q(M, k) h`,
handling the degenerate `I_{k+1}(M) = 0` case uniformly. -/
private theorem mHypH_of_orth_nonpos {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E)
    {k : ℕ} (hk : 1 ≤ k)
    (horth : M.indepCount (k + 1) ≠ 0 → 0 < mhVec E ⬝ᵥ (matroidMat M k *ᵥ mhVec E) →
      ∀ v : E ⊕ Unit → ℚ, v ⬝ᵥ (matroidMat M k *ᵥ mhVec E) = 0 →
        v ⬝ᵥ (matroidMat M k *ᵥ v) ≤ 0) : MHypH M k := by
  by_cases hI : M.indepCount (k + 1) = 0
  · exact fun v => by
      rw [dotProduct_matroidMat_mh_mh, hI, Nat.cast_zero, mul_zero, mul_zero]
      exact sq_nonneg _
  have hhh_pos : 0 < mhVec E ⬝ᵥ (matroidMat M k *ᵥ mhVec E) := by
    rw [dotProduct_matroidMat_mh_mh]
    have := Nat.pos_of_ne_zero hI
    positivity
  exact hyp_of_orth_nonpos (matroidMat_symm M k) (mhVec E) hhh_pos (horth hI hhh_pos)

/-! ### 3. Base Case `k = 1` via Parallel Equivalence Classes -/

/-- Base case `k = 1`: `MHypH M 1` holds for every finite matroid `M` by decomposing non-loops into
parallel equivalence classes. -/
private theorem mHypH_one {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E) :
    MHypH M 1 := by
  classical
  have hHypE0 : ∀ v : E ⊕ Unit → ℚ,
      v ⬝ᵥ (matroidMat M 1 *ᵥ v) ≤ (v ⬝ᵥ (matroidMat M 1 *ᵥ me0Vec E)) ^ 2 := by
    intro v
    let NL := { e : E // {e} ∈ M.Indep }
    let setoid : Setoid NL := ⟨fun a b => a = b ∨ ({a.val, b.val} : Finset E) ∉ M.Indep,
      ⟨fun _ => .inl rfl,
       fun {a b} h => h.elim (· ▸ .inl rfl) fun h => .inr (Finset.pair_comm a.val b.val ▸ h),
       fun {a b c} hab hbc => hab.elim (· ▸ hbc) fun hab => hbc.elim (· ▸ .inr hab) fun hbc =>
         (eq_or_ne a c).imp_right fun hac hind => by
           obtain ⟨x, hx, hxb⟩ := M.indep_aug b.property hind
             (by simp [Finset.card_pair (mt Subtype.ext hac)])
           rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hx).1 with rfl | hx_c
           · exact hab hxb
           · exact hbc (Finset.pair_comm b.val c.val ▸ Finset.mem_singleton.mp hx_c ▸ hxb)⟩⟩
    let Q := Quotient setoid
    have hQ_e0 (e : E) : matroidMat M 1 (Sum.inl e) (Sum.inr ()) =
        if {e} ∈ M.Indep then 1 else 0 := by
      simpa [matroidMat_inl_inr] using congrArg (Nat.cast : ℕ → ℚ) (M.supCount_card {e})
    have hQ_ef (e f : E) : matroidMat M 1 (Sum.inl e) (Sum.inl f) =
        if e ≠ f ∧ ({e, f} : Finset E) ∈ M.Indep then 1 else 0 := by
      by_cases hef : e = f
      · simp [matroidMat_inl_inl, hef]
      · simpa [matroidMat_inl_inl, hef, Finset.card_pair] using
          congrArg (Nat.cast : ℕ → ℚ) (M.supCount_card {e, f})
    let c (i : E ⊕ Unit) := matroidMat M 1 i (Sum.inr ())
    let B : Matrix (E ⊕ Unit) Q ℚ := Sum.elim (fun e =>
      if he : {e} ∈ M.Indep then Pi.single (⟦(⟨e, he⟩ : NL)⟧ : Q) 1 else 0) (fun _ => 0)
    have hmat : matroidMat M 1 = vecMulVec c c - B * Bᵀ := by
      ext i j
      change matroidMat M 1 i j = c i * c j - B i ⬝ᵥ B j
      rcases i with e | ⟨⟨⟩⟩ <;> rcases j with f | ⟨⟨⟩⟩
      · rw [hQ_ef]
        by_cases he : {e} ∈ M.Indep <;> by_cases hf : {f} ∈ M.Indep
        · have hpar : ((⟦(⟨e, he⟩ : NL)⟧ : Q) = ⟦(⟨f, hf⟩ : NL)⟧) ↔ e = f ∨ {e, f} ∉ M.Indep :=
            (Quotient.eq (r := setoid)).trans (or_congr Subtype.ext_iff Iff.rfl)
          simp only [c, hQ_e0, B, Sum.elim_inl, he, hf, ite_true, dite_eq_left, single_dotProduct,
            one_mul, Pi.single_apply, hpar]
          by_cases h : e = f <;> by_cases hi : {e, f} ∈ M.Indep <;> simp [h, hi]
        all_goals
          have hpair : ({e, f} : Finset E) ∉ M.Indep := fun h => by
            first | exact he (M.indep_subset (by simp) h) | exact hf (M.indep_subset (by simp) h)
          simp [c, hQ_e0, B, he, hf, hpair]
      all_goals simp [c, B, matroidMat, M.indepCount_zero]
    have hcol : matroidMat M 1 *ᵥ me0Vec E = c :=
      funext fun _ => by simp [mulVec, dotProduct, me0Vec, Fintype.sum_sum_type, c]
    rw [hcol, hmat]
    simp only [sub_mulVec, dotProduct_sub, dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct,
      smul_eq_mul, dotProduct_comm c v, ← mulVec_mulVec, mulVec_transpose]
    simpa only [sq] using sub_le_self _
      (show 0 ≤ (v ᵥ* B) ⬝ᵥ (v ᵥ* B) from Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  refine mHypH_of_orth_nonpos M le_rfl fun _ hhh_pos v hvh => ?_
  set a := mhVec E ⬝ᵥ (matroidMat M 1 *ᵥ me0Vec E)
  set b := v ⬝ᵥ (matroidMat M 1 *ᵥ me0Vec E)
  have hu := hHypE0 (a • v - b • mhVec E)
  simp only [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, smul_dotProduct,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    (matroidMat_symm M 1).dotProduct_mulVec_comm (x := mhVec E) (y := v), hvh] at hu
  refine nonpos_of_mul_nonpos_right ?_ (hhh_pos.trans_le (hHypE0 (mhVec E)))
  dsimp only [a, b] at hu ⊢
  nlinarith only [hu, mul_nonneg (sq_nonneg b) hhh_pos.le]

/-! ### 4. Contraction Pullback Identities (`k ≥ 2`) -/

/-- Helper expressing membership of `e : {x // x ≠ u}` in `T` as membership of `e.val` in the
lifted set `insert u (T.map Subtype.val)`. -/
private lemma mem_insert_map_val_iff {E : Type*} [DecidableEq E] {u : E}
    (T : Finset { x : E // x ≠ u }) (e : { x : E // x ≠ u }) :
    e.val ∈ insert u (T.map ⟨Subtype.val, Subtype.val_injective⟩) ↔ e ∈ T := by
  simp only [Finset.mem_insert, e.property, false_or, Finset.mem_map,
    Function.Embedding.coeFn_mk, Subtype.val_inj, exists_eq_right]

/-- Contraction bijection for independent sets containing `u`: independent `m`-sets of `M / u`
correspond 1:1 to independent `(m + 1)`-sets of `M` containing `u`. -/
private theorem card_contract_indep {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E)
    (u : E) (hu : {u} ∈ M.Indep) (m : ℕ) (P : Finset E → Prop) :
    {T : Finset { e : E // e ≠ u } |
      T ∈ (M.contract u hu).Indep ∧ T.card = m ∧
        P (insert u (T.map ⟨Subtype.val, Subtype.val_injective⟩))}.ncard =
    {S : Finset E | S ∈ M.Indep ∧ S.card = m + 1 ∧ u ∈ S ∧ P S}.ncard := by
  classical
  have huT (T : Finset { e : E // e ≠ u }) : u ∉ T.map ⟨Subtype.val, Subtype.val_injective⟩ :=
    fun h => (Finset.mem_map.mp h).elim fun x hx => x.property hx.2
  rw [ncard_setOf_eq_card_filter, ncard_setOf_eq_card_filter]
  refine Finset.card_bij (fun T _ => insert u (T.map ⟨Subtype.val, Subtype.val_injective⟩))
    (fun T hT => by
      obtain ⟨hTI, hTcard, hTP⟩ := (Finset.mem_filter.mp hT).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTI,
        by rw [Finset.card_insert_of_notMem (huT T), Finset.card_map, hTcard],
        Finset.mem_insert_self u _, hTP⟩)
    (fun T₁ _ T₂ _ heq => Finset.ext fun x => by
      rw [← mem_insert_map_val_iff T₁, heq, mem_insert_map_val_iff T₂])
    (fun S hS => by
      obtain ⟨hSI, hScard, huS, hSP⟩ := (Finset.mem_filter.mp hS).2
      let T : Finset { e : E // e ≠ u } := Finset.univ.filter fun x => x.val ∈ S
      have hTeq : insert u (T.map ⟨Subtype.val, Subtype.val_injective⟩) = S := by
        ext x
        simp only [T, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coeFn_mk]
        exact ⟨fun h => h.elim (· ▸ huS) fun ⟨_, hy, hxy⟩ => hxy ▸ hy,
          fun hx => if hxu : x = u then .inl hxu else .inr ⟨⟨x, hxu⟩, hx, rfl⟩⟩
      have hTcard : T.card = m := by
        simpa [Finset.card_insert_of_notMem (huT T), hScard] using congrArg Finset.card hTeq
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show _ ∈ M.Indep from hTeq.symm ▸ hSI,
        hTcard, hTeq.symm ▸ hSP⟩, hTeq⟩)

/-- Contracting `u` shifts counts: `(M / u).supCount m A = M.supCount (m + 1) (insert u A)`. -/
private theorem supCount_contract {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E)
    (u : E) (hu : {u} ∈ M.Indep) (m : ℕ) (A : Finset { e : E // e ≠ u }) :
    (M.contract u hu).supCount m A =
      M.supCount (m + 1) (insert u (A.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  rw [FinMatroid.supCount, FinMatroid.supCount]
  convert card_contract_indep M u hu m (A.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ ·) using 3
  · ext T
    simp only [Finset.subset_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mem_insert_map_val_iff]
  · ext S
    simp only [Finset.insert_subset_iff]

/-- `Q(M / u, k - 1)` transported to `E ⊕ Unit` and written through independent sets of `M`
containing `u`; the row and column of `u` vanish. -/
private noncomputable def pullMat {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) (u : E) : Matrix (E ⊕ Unit) (E ⊕ Unit) ℚ
  | Sum.inl e, Sum.inl f => if e = f then 0 else M.extCount (k + 1) u {e, f}
  | Sum.inl e, Sum.inr () => M.extCount k u {e}
  | Sum.inr (), Sum.inl e => M.extCount k u {e}
  | Sum.inr (), Sum.inr () => M.extCount (k - 1) u ∅

/-- Entrywise, `Q(M / u, k - 1)` is the restriction of `pullMat M k u`. -/
private theorem matroidMat_contract {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E)
    {k : ℕ} (hk : 2 ≤ k) (u : E) (hu : {u} ∈ M.Indep) (i j : { e : E // e ≠ u } ⊕ Unit) :
    matroidMat (M.contract u hu) (k - 1) i j =
      pullMat M k u (Sum.map Subtype.val id i) (Sum.map Subtype.val id j) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 + 1 := ⟨k - 2, by omega⟩
  have hne : ∀ x : { e : E // e ≠ u }, (u = x.val) = False := fun x => eq_false x.property.symm
  rcases i with e | ⟨⟨⟩⟩ <;> rcases j with f | ⟨⟨⟩⟩ <;>
    simp [matroidMat_inl_inl, matroidMat_inl_inr, matroidMat_inr_inl, matroidMat_inr_inr,
      supCount_contract, pullMat, FinMatroid.extCount, hne, Subtype.val_inj]

/-- Double counting over non-loops: `∑_u pullMat M k u = (k - 1) • Q(M, k)`. -/
private theorem sum_pullMat {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E)
    [DecidablePred fun u : E => {u} ∈ M.Indep] (k : ℕ) :
    (∑ u : { u : E // {u} ∈ M.Indep }, pullMat M k u.val) =
      ((k - 1 : ℕ) : ℚ) • matroidMat M k := by
  ext i j
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rcases i with e | ⟨⟨⟩⟩ <;> rcases j with f | ⟨⟨⟩⟩
  · by_cases hef : e = f
    · simp [pullMat, matroidMat, hef]
    · simp only [pullMat, hef, ite_false, M.sum_nonloop_extCount, matroidMat_inl_inl,
        Finset.card_pair hef, show k + 1 - 2 = k - 1 by omega]
  all_goals simp [pullMat, M.sum_nonloop_extCount, matroidMat_inl_inr, matroidMat_inr_inl,
    matroidMat_inr_inr]

/-- Restriction of the bilinear forms of `pullMat M k u` to `{e // e ≠ u} ⊕ Unit`. -/
private theorem dotProduct_matroidMat_contract {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) {k : ℕ} (hk : 2 ≤ k) (u : E) (hu : {u} ∈ M.Indep)
    (v w : E ⊕ Unit → ℚ) :
    restrictVec u v ⬝ᵥ (matroidMat (M.contract u hu) (k - 1) *ᵥ restrictVec u w) =
      v ⬝ᵥ (pullMat M k u *ᵥ w) := by
  let e : { e : E // e ≠ u } ⊕ Unit → E ⊕ Unit := Sum.map Subtype.val id
  have he : Function.Injective e :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩
  have hres (x : E ⊕ Unit → ℚ) : restrictVec u x = x ∘ e :=
    funext fun i => by rcases i with _ | ⟨⟩ <;> rfl
  have hrange : ∀ i ∉ Set.range e, i = Sum.inl u := by
    rintro (x | ⟨⟩) hi
    · exact by_contra fun hx => hi ⟨Sum.inl ⟨x, fun h => hx (h ▸ rfl)⟩, rfl⟩
    · exact absurd ⟨Sum.inr (), rfl⟩ hi
  rw [hres, hres]
  refine (dotProduct_mulVec_eq_of_submatrix he he
    (show (pullMat M k u).submatrix e e = matroidMat (M.contract u hu) (k - 1) from
      Matrix.ext fun i j => (matroidMat_contract M hk u hu i j).symm) ?_ v w).symm
  rintro i j (hi | hj)
  · rcases j with _ | ⟨⟩ <;> simp [hrange i hi, pullMat, FinMatroid.extCount]
  · rcases i with _ | ⟨⟩ <;> simp [hrange j hj, pullMat, FinMatroid.extCount]

/-- Row pullback identity for `2 ≤ k`: for every non-loop `u`,
`v_u^T Q(M / u, k - 1) h = (k - 1) * (Q(M, k) v)_u`. -/
private theorem matroid_pullback_row {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E)
    {k : ℕ} (hk : 2 ≤ k) (u : E) (hu : {u} ∈ M.Indep) (v : E ⊕ Unit → ℚ) :
    restrictVec u v ⬝ᵥ (matroidMat (M.contract u hu) (k - 1) *ᵥ mhVec { e : E // e ≠ u }) =
      ((k - 1 : ℕ) : ℚ) * (matroidMat M k *ᵥ v) (Sum.inl u) := by
  have hrow (i : E ⊕ Unit) :
      (pullMat M k u *ᵥ mhVec E) i = ((k - 1 : ℕ) : ℚ) * matroidMat M k i (Sum.inl u) := by
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, mhVec, mul_one, mul_zero,
      Finset.sum_const_zero, add_zero]
    rcases i with e | ⟨⟨⟩⟩
    · by_cases hue : e = u
      · simp [hue, pullMat, FinMatroid.extCount, matroidMat]
      · have hterm (f : E) :
            pullMat M k u (Sum.inl e) (Sum.inl f) = M.extCount (k + 1) f {e, u} := by
          have hset : (insert u {e, f} : Finset E) = insert f {e, u} :=
            Finset.ext fun _ => by simp [or_comm, or_left_comm]
          simp only [pullMat, FinMatroid.extCount, Finset.mem_insert, Finset.mem_singleton, hset]
          by_cases hfe : f = e <;> by_cases hfu : f = u <;> simp_all [eq_comm]
        simp only [hterm, M.sum_extCount, Finset.card_pair hue, matroidMat_inl_inl, hue, ite_false,
          show k + 1 - 2 = k - 1 by omega]
    · simpa [pullMat, FinMatroid.extCount, eq_comm, Finset.pair_comm, matroidMat_inr_inl] using
        M.sum_extCount k {u}
  rw [show mhVec { e : E // e ≠ u } = restrictVec u (mhVec E) from
      funext fun i => by rcases i with _ | ⟨⟩ <;> rfl,
    dotProduct_matroidMat_contract M hk u hu]
  simp only [dotProduct, hrow]
  sum_ring [mulVec, dotProduct, (matroidMat_symm M k).apply]

/-- Quadratic pullback identity for `2 ≤ k`: summing `v_u^T Q(M / u, k - 1) v_u` over all non-loops
`u` equals `(k - 1) * v^T Q(M, k) v`. -/
private theorem matroid_pullback_quad {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E)
    [DecidablePred fun u : E => {u} ∈ M.Indep]
    {k : ℕ} (hk : 2 ≤ k) (v : E ⊕ Unit → ℚ) :
    (∑ u : { u : E // {u} ∈ M.Indep },
      restrictVec u.val v ⬝ᵥ
        (matroidMat (M.contract u.val u.property) (k - 1) *ᵥ restrictVec u.val v)) =
      ((k - 1 : ℕ) : ℚ) * (v ⬝ᵥ (matroidMat M k *ᵥ v)) := by
  simp only [dotProduct_matroidMat_contract M hk, ← dotProduct_sum, ← sum_mulVec, sum_pullMat,
    smul_mulVec, dotProduct_smul, smul_eq_mul]

/-! ### 5. Inductive Combinatorial-Atlas Proof of Mason's Second Conjecture -/

/-- Master induction: `MHypH M k` holds for every finite matroid `M` and `1 ≤ k`. -/
private theorem mHypH_all : ∀ (k : ℕ), 1 ≤ k →
    ∀ {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E), MHypH M k := by
  classical
  intro k
  induction k with
  | zero => omega
  | succ m ih =>
    intro hk E _ _ M
    by_cases hm : m = 0
    · exact hm ▸ mHypH_one M
    have hk2 : 2 ≤ m + 1 := by omega
    have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr (by omega)
    refine mHypH_of_orth_nonpos M hk fun hI0 _ v hvh => ?_
    obtain ⟨S₀, hS₀I, hS₀card⟩ := Set.nonempty_of_ncard_ne_zero hI0
    have hsym := matroidMat_symm M (m + 1)
    have hnn := matroidMat_nonneg M (m + 1)
    let NL := { u : E // {u} ∈ M.Indep }
    let R (w : E ⊕ Unit → ℚ) (u : E) : ℚ := (matroidMat M (m + 1) *ᵥ w) (Sum.inl u)
    let d : E → ℚ := R (mhVec E)
    let A (a b : NL) : ℚ := matroidMat M (m + 1) (Sum.inl a.val) (Sum.inl b.val)
    have hnl {u : E} {S : Finset E} (hS : S ∈ M.Indep) (hu : u ∈ S) : {u} ∈ M.Indep :=
      M.indep_subset (Finset.singleton_subset_iff.mpr hu) hS
    have hrow0 (u : E) (hu : {u} ∉ M.Indep) : ∀ j, matroidMat M (m + 1) (Sum.inl u) j = 0
      | .inl _ => by rw [hsym.apply, matroidMat_inl_inl_eq_extCount, M.extCount_of_loop _ hu]
      | .inr () => by
          simpa [matroidMat_inl_inr, FinMatroid.extCount] using M.extCount_of_loop (m + 1) hu ∅
    have hR_nl (w : E ⊕ Unit → ℚ) (hw0 : w (Sum.inr ()) = 0) (u : NL) :
        R w u.val = ∑ u' : NL, A u u' * w (Sum.inl u'.val) := by
      simpa [R, A, mulVec, dotProduct, Fintype.sum_sum_type, hw0] using
        sum_subtype_of_zero _ _ fun x hx => by rw [hsym.apply, hrow0 x hx, zero_mul]
    have hdot (x w : E ⊕ Unit → ℚ) (hx : x (Sum.inr ()) = 0) :
        x ⬝ᵥ (matroidMat M (m + 1) *ᵥ w) = ∑ u : NL, x (Sum.inl u.val) * R w u.val := by
      simpa [dotProduct, R, Fintype.sum_sum_type, hx] using
        sum_subtype_of_zero _ _ fun u hu => by simp [mulVec, dotProduct, hrow0 u hu]
    have hext (u : NL) {J : Finset E} (hJI : J ∈ M.Indep) (hJc : J.card = m + 2) :
        ∃ T, T ⊆ insert u.val J ∧ T ∈ M.Indep ∧ T.card = m + 2 ∧ u.val ∈ T :=
      let ⟨T, huT, hTsub, hTI, hTc⟩ := M.indep_extend (m + 1) u.property hJI
        (Finset.card_singleton u.val ▸ (by omega : 1 + (m + 1) = J.card))
      ⟨T, Finset.singleton_union u.val J ▸ hTsub, hTI, by omega, huT (Finset.mem_singleton_self _)⟩
    have hpos_of {a b : E} {S : Finset E} (hab : a ≠ b) (hSI : S ∈ M.Indep) (hSc : S.card = m + 2)
        (haS : a ∈ S) (hbS : b ∈ S) : 0 < matroidMat M (m + 1) (Sum.inl a) (Sum.inl b) := by
      simp only [matroidMat, hab, ↓reduceIte, Nat.cast_pos]
      exact (Set.ncard_pos (hs := Set.toFinite _)).mpr ⟨S, hSI, hSc, haS, hbS⟩
    have hd_A (u : NL) : ∑ u', A u u' = d u.val := by
      simpa [d, mhVec] using (hR_nl (mhVec E) rfl u).symm
    have hd_pos (u : NL) : 0 < d u.val := by
      obtain ⟨S, -, hSI, hSc, huS⟩ := hext u hS₀I hS₀card
      obtain ⟨b, hbS, hbu⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) u.val
      exact hd_A u ▸ (hpos_of hbu.symm hSI hSc huS hbS).trans_le
        (Finset.single_le_sum (f := A u) (fun _ _ => hnn _ _) (Finset.mem_univ ⟨b, hnl hSI hbS⟩))
    have hA_conn (a b : NL) (hab : a ≠ b) : 0 < A a b ∨ ∃ t : NL, 0 < A a t ∧ 0 < A t b := by
      obtain ⟨S, -, hSI, hSc, haS⟩ := hext a hS₀I hS₀card
      obtain ⟨T, hTsub, hTI, hTc, hbT⟩ := hext b hSI hSc
      by_cases haT : a.val ∈ T
      · exact .inl (hpos_of (mt Subtype.ext hab) hTI hTc haT hbT)
      obtain ⟨x, hxT, hxb⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) b.val
      exact .inr ⟨⟨x, hnl hTI hxT⟩,
        hpos_of (fun h => haT (h ▸ hxT)) hSI hSc haS
          ((Finset.mem_insert.mp (hTsub hxT)).resolve_left hxb),
        hpos_of hxb hTI hTc hxT hbT⟩
    have : Nonempty NL :=
      (Finset.card_pos.mp (by omega : 0 < S₀.card)).elim fun e he => ⟨⟨e, hnl hS₀I he⟩⟩
    obtain ⟨hL_psd, hL_surj⟩ := laplacian_surj A (fun _ _ => hsym.apply _ _)
      (fun _ _ => hnn _ _) hA_conn
    obtain ⟨wU, hwU⟩ := hL_surj (fun u => R v u.val) (by
      simpa [mhVec, hvh] using
        (hdot (mhVec E) v rfl).symm.trans (hsym.dotProduct_mulVec_comm (x := mhVec E) (y := v)))
    have hL (u : NL) : d u.val * wU u - ∑ u', A u u' * wU u' = R v u.val := hd_A u ▸ congrFun hwU u
    let δ : E ⊕ Unit → ℚ := Sum.elim (fun e => if h : {e} ∈ M.Indep then wU ⟨e, h⟩ else 0) 0
    have hδ (u : NL) : δ (Sum.inl u.val) = wU u := by simp [δ, u.property]
    let v' := v + δ
    have hRv' (u : NL) : R v' u.val = d u.val * wU u := by
      have : R v' u.val = R v u.val + ∑ u', A u u' * wU u' := by
        simp [R, v', Matrix.mulVec_add, hR_nl δ rfl u, hδ]
      linarith [hL u]
    have hbd : v' ⬝ᵥ (matroidMat M (m + 1) *ᵥ v') ≤ ∑ u : NL, d u.val * wU u ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hm_pos
      rw [← show _ = (m : ℚ) * _ from matroid_pullback_quad M hk2 v', Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hvu : restrictVec u.val v' ⬝ᵥ (matroidMat (M.contract u.val u.property) m *ᵥ mhVec _) =
          (m : ℚ) * (d u.val * wU u) :=
        (matroid_pullback_row M hk2 u.val u.property v').trans (congrArg _ (hRv' u))
      have hdu : mhVec _ ⬝ᵥ (matroidMat (M.contract u.val u.property) m *ᵥ mhVec _) =
          (m : ℚ) * d u.val :=
        (show restrictVec u.val (mhVec E) = mhVec _ from
          funext fun i => by rcases i with _ | _ <;> rfl) ▸
            matroid_pullback_row M hk2 u.val u.property (mhVec E)
      have hih := ih (by omega) (M.contract u.val u.property) (restrictVec u.val v')
      rw [hvu, hdu] at hih
      exact le_of_mul_le_mul_right (hih.trans_eq (by ring)) (mul_pos hm_pos (hd_pos u))
    have hδv' : δ ⬝ᵥ (matroidMat M (m + 1) *ᵥ v') = ∑ u : NL, d u.val * wU u ^ 2 :=
      (hdot δ v' rfl).trans <| Finset.sum_congr rfl fun u _ => by rw [hδ, hRv', mul_left_comm, sq]
    have hδv : 0 ≤ δ ⬝ᵥ (matroidMat M (m + 1) *ᵥ v) :=
      (hL_psd wU).trans_eq <| (hdot δ v rfl).symm ▸ Finset.sum_congr rfl fun u _ => by
        rw [hδ, ← hL u, ← hd_A]
    have hexp : v' ⬝ᵥ (matroidMat M (m + 1) *ᵥ v') = v ⬝ᵥ (matroidMat M (m + 1) *ᵥ v) +
        δ ⬝ᵥ (matroidMat M (m + 1) *ᵥ v) + δ ⬝ᵥ (matroidMat M (m + 1) *ᵥ v') := by
      simp only [v', add_dotProduct, Matrix.mulVec_add, dotProduct_add,
        hsym.dotProduct_mulVec_comm (x := v) (y := δ)]
    linarith

/-- **Mason's second conjecture on `FinMatroid`** ([ChanPak2022], Theorem 4.1): for every finite-set
matroid `M` and `1 ≤ k`,
`(k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤ k * (M.indepCount k) ^ 2`. -/
theorem FinMatroid.mason_ultra_log_concave {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤ k * (M.indepCount k) ^ 2 := by
  have h := mHypH_all k hk M (me0Vec E)
  rw [dotProduct_matroidMat_me0_me0, dotProduct_matroidMat_mh_mh,
    (matroidMat_symm M k).dotProduct_mulVec_comm, dotProduct_matroidMat_mh_me0] at h
  refine (Nat.cast_le (α := ℚ)).mp ?_
  push_cast at h ⊢
  exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℚ) < k)

end Cslib.Combinatorics.Matroid
