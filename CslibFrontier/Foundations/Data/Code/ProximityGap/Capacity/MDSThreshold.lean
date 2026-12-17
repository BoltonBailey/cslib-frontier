/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.SubfieldAlgebra
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GridInjection
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Universal MDS Proximity-Gap Threshold and Polynomial-Field Breakdown

Unconditional matching upper and lower proximity-gap bounds for every `[n, k]_Q` linear MDS code
near capacity (`δ = 1 - (k + t)/n`), including the exact capacity field-size threshold
`Q = Θ(C(n, k + 1))` and polynomial-field breakdown (`Q ≥ n^3`) [ReedSolomon1960], [Singleton1964],
[PaleyZygmund1932], [BenSassonCarmonIshaiKoppartySaraf2020].

## Main definitions

* `Cslib.Code.Capacity.restrictMap`, `Cslib.Code.Capacity.restrictCode`: coordinate restriction of
  words and linear codes to a subset `S ⊆ ι`.
* `Cslib.Code.Capacity.IsMDSCode`: linear MDS code of dimension `k` (injective on every `≥ k`
  coordinate subset).
* `Cslib.Code.Capacity.mdsOverlapBound`: overlap-variance constant
  `B_{n, t, Q} = ∑_{s < t} C(k + t, s) C(n - k - t, s) / Q^s`.
* `Cslib.Code.Capacity.mdsAgreeCount`: number `N_a(w)` of `a`-subsets on which `w` agrees with `C`.

## Main results

* `Cslib.Code.Capacity.isMDSCode_of_minDist`, `Cslib.Code.Capacity.isMDSCode_reedSolomon`:
  minimum-distance characterization and Reed–Solomon MDS instantiation.
* `Cslib.Code.Capacity.linearCode_mvPoly_proximityGap_le`,
  `Cslib.Code.Capacity.linearCode_line_proximityGap_le`: universal multivariate polynomial-map and
  affine-line proximity-gap upper bounds `d_u * C(n, a) / Q` for arbitrary linear codes.
* `Cslib.Code.Capacity.mds_first_moment`, `Cslib.Code.Capacity.mds_second_moment_lt`,
  `Cslib.Code.Capacity.mds_close_fraction_gt`: exact first moment, overlap-variance bound, and
  Paley–Zygmund lower bound `μ / (μ + B_{n, t, Q}) < π`.
* `Cslib.Code.Capacity.mds_proximityGap_lower_bound`,
  `Cslib.Code.Capacity.mds_capacity_threshold_lower_bound`,
  `Cslib.Code.Capacity.mds_proximityGap_lower_bound_of_far`,
  `Cslib.Code.Capacity.mds_polyField_breakdown`: matching lower bounds at exact capacity
  (`a = k + 1`), general `t`, fixed far basepoint `u₀`, and polynomial-size fields `Q ≥ n^3`.

## References

* [I. S. Reed, G. Solomon, *Polynomial Codes over Certain Finite Fields*][ReedSolomon1960]
* [R. C. Singleton, *Maximum Distance q-nary Codes*][Singleton1964]
* [R. E. A. C. Paley, A. Zygmund,
  *A Note on Analytic Functions in the Unit Circle*][PaleyZygmund1932]
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
-/

@[expose] public section

namespace Cslib.Code.Capacity

open scoped BigOperators
open Finset Module Cslib.Code Cslib.Code.FoldedRSProximityGaps

/-! ### Core Definitions -/

/-- Linear coordinate restriction `(ι → F) →ₗ[F] (S → F)` onto a finite subset `S ⊆ ι`. -/
def restrictMap {F ι : Type*} [Field F] (S : Finset ι) : (ι → F) →ₗ[F] (S → F) where
  toFun w i := w i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restricted linear code `C|_S ⊆ F^S`. -/
def restrictCode {F ι : Type*} [Field F] (C : Submodule F (ι → F)) (S : Finset ι) :
    Submodule F (S → F) :=
  C.map (restrictMap S)

/-- An `[n, k]_F` linear MDS code over an arbitrary finite index type `ι`: a `k`-dimensional
subspace of `ι → F` whose restriction to every coordinate subset of size at least `k` is injective
(generalizing `Fin n`-indexed `Cslib.Code.MacWilliamsGleason.IsMDSCode`; see
`isMDSCode_of_minDist`). -/
structure IsMDSCode {F ι : Type*} [Field F] [Fintype ι] (C : Submodule F (ι → F)) (k : ℕ) :
    Prop where
  /-- Code dimension does not exceed blocklength. -/
  hk_le : k ≤ Fintype.card ι
  /-- Exact `F`-dimension of `C`. -/
  finrank_eq : finrank F C = k
  /-- Restriction of `C` to any subset of at least `k` coordinates is injective. -/
  inj_on_card_ge : ∀ S : Finset ι, k ≤ S.card → Function.Injective ((restrictMap S).comp C.subtype)

/-- Overlap-variance constant `B_{n, t, Q} = ∑_{s < t} C(k + t, s) C(n - k - t, s) / Q^s`. -/
noncomputable def mdsOverlapBound (n k t Q : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t,
    (((k + t).choose s * (n - (k + t)).choose s : ℕ) : ℝ) / (Q : ℝ) ^ s

/-- Number `N_a(w)` of `a`-element subsets `S ⊆ ι` on which `w|_S ∈ C|_S`. -/
noncomputable def mdsAgreeCount {F ι : Type*} [Field F] [Fintype ι]
    (C : Submodule F (ι → F)) (a : ℕ) (w : ι → F) : ℕ :=
  open scoped Classical in
  ((univ : Finset ι).powersetCard a |>.filter fun S => restrictMap S w ∈ restrictCode C S).card

/-! ### MDS Characterization and Reed–Solomon Instantiation -/

section MDSBasics

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Any `k`-dimensional linear code of minimum Hamming weight at least `n - k + 1` is MDS. -/
theorem isMDSCode_of_minDist [DecidableEq F] {C : Submodule F (ι → F)} {k : ℕ}
    (hk : k ≤ Fintype.card ι) (hdim : finrank F C = k)
    (hdist : ∀ c ∈ C, c ≠ 0 → Fintype.card ι - k + 1 ≤ hammingDist c 0) :
    IsMDSCode C k := by
  classical
  refine ⟨hk, hdim, fun S hS c₁ c₂ heq => ?_⟩
  by_contra hne
  have hsub_ne : c₁.val - c₂.val ≠ 0 := sub_ne_zero.2 fun h => hne (Subtype.ext h)
  have hsub_mem : c₁.val - c₂.val ∈ C := C.sub_mem c₁.property c₂.property
  have hzero : S ⊆ univ.filter fun i : ι => (c₁.val - c₂.val) i = (0 : ι → F) i := fun i hi =>
    mem_filter.2 ⟨mem_univ _, sub_eq_zero.2 (congrFun heq ⟨i, hi⟩)⟩
  have htot := card_filter_eq_add_hammingDist (c₁.val - c₂.val) (0 : ι → F)
  have hle : S.card ≤ #{i : ι | (c₁.val - c₂.val) i = (0 : ι → F) i} := Finset.card_le_card hzero
  have hd := hdist _ hsub_mem hsub_ne
  omega

/-- Every Reed–Solomon code `reedSolomon α k` on an injective evaluation domain (`k ≤ |ι|`) is
MDS. -/
theorem isMDSCode_reedSolomon {α : ι → F} (hα : Function.Injective α) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    IsMDSCode (reedSolomon α k) k := by
  classical
  let ev : Polynomial.degreeLT F k →ₗ[F] (ι → F) :=
    { toFun := fun f i => f.val.eval (α i)
      map_add' := fun f g => funext fun i => by simp
      map_smul' := fun c f => funext fun i => by simp }
  have hev_range : LinearMap.range ev = reedSolomon α k := by
    ext v; simp only [LinearMap.mem_range, mem_reedSolomon, ev, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨f, hf⟩ => ⟨f.val, Polynomial.mem_degreeLT.1 f.property, hf⟩,
      fun ⟨f, hdeg, hf⟩ => ⟨⟨f, Polynomial.mem_degreeLT.2 hdeg⟩, hf⟩⟩
  have hinj_S : ∀ S : Finset ι, k ≤ S.card →
      Function.Injective ((restrictMap S).comp ev) := fun S hS f₁ f₂ heq => by
    by_contra hne
    have hdiff_ne : f₁.val - f₂.val ≠ 0 := sub_ne_zero.2 fun h => hne (Subtype.ext h)
    have hdiff_deg : (f₁.val - f₂.val).natDegree < k :=
      (Polynomial.natDegree_lt_iff_degree_lt hdiff_ne).2
        (Polynomial.mem_degreeLT.1 ((Polynomial.degreeLT F k).sub_mem f₁.property f₂.property))
    have hsub : S.image α ⊆ (f₁.val - f₂.val).roots.toFinset := fun y hy => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hdiff_ne).2 ?_)
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
      exact congrFun heq ⟨i, hi⟩
    have hcard : S.card ≤ (f₁.val - f₂.val).natDegree :=
      calc S.card = (S.image α).card := (Finset.card_image_of_injective S hα).symm
        _ ≤ (f₁.val - f₂.val).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (f₁.val - f₂.val).roots.card := Multiset.toFinset_card_le _
        _ ≤ (f₁.val - f₂.val).natDegree := Polynomial.card_roots' _
    omega
  have hev_inj : Function.Injective ev := fun f₁ f₂ h =>
    hinj_S univ (by simpa using hk) (by ext i; exact congrFun h i.val)
  have hdim : finrank F (reedSolomon α k) = k := by
    rw [← hev_range, LinearMap.finrank_range_of_inj hev_inj,
      (Polynomial.degreeLTEquiv F k).finrank_eq, Module.finrank_fin_fun]
  refine ⟨hk, hdim, fun S hS c₁ c₂ heq => ?_⟩
  have hc₁ : c₁.val ∈ LinearMap.range ev := by rw [hev_range]; exact c₁.property
  have hc₂ : c₂.val ∈ LinearMap.range ev := by rw [hev_range]; exact c₂.property
  obtain ⟨f₁, hf₁⟩ := hc₁
  obtain ⟨f₂, hf₂⟩ := hc₂
  have hfeq : f₁ = f₂ := hinj_S S hS (funext fun i => by
    have := congrFun heq i
    simpa only [LinearMap.comp_apply, Submodule.coe_subtype, restrictMap, LinearMap.coe_mk,
      AddHom.coe_mk, ← hf₁, ← hf₂] using this)
  exact Subtype.ext (hf₁.symm.trans (hfeq ▸ hf₂))

/-- Helper: exact dimension of `U.comap (restrictMap S)` in `ι → F`. -/
private theorem finrank_comap_restrictMap (S : Finset ι) (U : Submodule F (S → F)) :
    finrank F (U.comap (restrictMap S)) = finrank F U + (Fintype.card ι - S.card) := by
  classical
  have hsurj : Function.Surjective (restrictMap (F := F) S) := fun v =>
    ⟨fun i => if hi : i ∈ S then v ⟨i, hi⟩ else 0,
      funext fun i => by simp [restrictMap, i.property]⟩
  have hker_dim : finrank F (LinearMap.ker (restrictMap (F := F) S)) = Fintype.card ι - S.card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (restrictMap (F := F) S)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_coe] at hrn
    have hSle : S.card ≤ Fintype.card ι := Finset.card_le_univ S
    omega
  let f : (U.comap (restrictMap S)) →ₗ[F] U :=
    (restrictMap S).restrict fun _ hx => hx
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ => by
    obtain ⟨x, rfl⟩ := hsurj y; exact ⟨⟨x, hy⟩, Subtype.ext rfl⟩
  have hf_ker : finrank F (LinearMap.ker f) =
      finrank F (LinearMap.ker (restrictMap (F := F) S)) := by
    have heq : (LinearMap.ker f).map (U.comap (restrictMap S)).subtype =
        LinearMap.ker (restrictMap (F := F) S) := by
      ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
      exact ⟨fun ⟨⟨y, _⟩, hy, hxy⟩ => hxy ▸ congrArg Subtype.val hy,
        fun hx => ⟨⟨x, by change restrictMap S x ∈ U; rw [hx]; exact U.zero_mem⟩,
          Subtype.ext hx, rfl⟩⟩
    rw [← heq, Submodule.finrank_map_subtype_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hf_surj, finrank_top, hf_ker, hker_dim] at hrn
  omega

/-- Helper: exact count of words in `ι → F` whose restriction to `S` lies in `U`. -/
private theorem card_filter_restrictMap_mem [Fintype F] [DecidableEq ι] (S : Finset ι)
    (U : Submodule F (S → F)) [DecidablePred fun w : ι → F => restrictMap S w ∈ U] :
    #{w : ι → F | restrictMap S w ∈ U} =
      Fintype.card F ^ (finrank F U + (Fintype.card ι - S.card)) := by
  classical
  have heq : (univ.filter fun w : ι → F => restrictMap S w ∈ U) =
      univ.filter (fun w : ι → F => w ∈ U.comap (restrictMap S)) := by
    ext w; simp [Submodule.mem_comap]
  rw [heq, ← Fintype.card_subtype, Module.card_eq_pow_finrank (K := F),
    finrank_comap_restrictMap]

/-- For an MDS code of dimension `k`, every restriction to a subset `S` of size `≥ k` has
dimension `k`. -/
theorem mds_finrank_restrict_of_ge {C : Submodule F (ι → F)} {k : ℕ} (hMDS : IsMDSCode C k)
    {S : Finset ι} (hS : k ≤ S.card) :
    finrank F (restrictCode C S) = k := by
  have hr : LinearMap.range ((restrictMap S).comp C.subtype) = restrictCode C S := by
    rw [LinearMap.range_comp, Submodule.range_subtype]; rfl
  rw [← hr, LinearMap.finrank_range_of_inj (hMDS.inj_on_card_ge S hS), hMDS.finrank_eq]

/-- For an MDS code of dimension `k`, every restriction to a subset `S` of size `≤ k` is
surjective (`C|_S = ⊤`). -/
theorem mds_restrict_eq_top_of_le {C : Submodule F (ι → F)} {k : ℕ} (hMDS : IsMDSCode C k)
    {S : Finset ι} (hS : S.card ≤ k) :
    restrictCode C S = ⊤ := by
  classical
  have hcomp : k - S.card ≤ ((univ : Finset ι) \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, card_univ]; have := hMDS.hk_le; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcomp
  let K : Finset ι := S ∪ T
  have hdisj : Disjoint S T := Finset.disjoint_left.2 fun x hxS hxT =>
    (mem_sdiff.1 (hTsub hxT)).2 hxS
  have hKcard : K.card = k := by rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
  have hK_surj : Function.Surjective ((restrictMap K).comp C.subtype) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [hMDS.finrank_eq, Module.finrank_pi, Fintype.card_coe, hKcard])).1
      (hMDS.inj_on_card_ge K hKcard.ge)
  rw [eq_top_iff]
  intro v _
  obtain ⟨c, hc⟩ := hK_surj fun i : K => if hi : i.val ∈ S then v ⟨i.val, hi⟩ else 0
  refine ⟨c.val, c.property, funext fun i => ?_⟩
  have hi := congrFun hc ⟨i.val, mem_union_left T i.property⟩
  simpa [restrictMap, i.property] using hi

end MDSBasics

/-! ### Universal Linear-Code Multivariate Polynomial-Map Proximity-Gap Upper Bound -/

section LinearUpperBound

/-- Helper: any vector outside a linear subspace admits a dual linear functional annihilating the
subspace and nonvanishing on the vector. -/
private theorem exists_functional_eq_zero_of_notMem {F α : Type*} [Field F]
    (W : Submodule F (α → F)) {x : α → F} (hx : x ∉ W) :
    ∃ φ : (α → F) →ₗ[F] F, (∀ w ∈ W, φ w = 0) ∧ φ x ≠ 0 := by
  let B := Module.Basis.ofVectorSpace F ((α → F) ⧸ W)
  have hqx : Submodule.mkQ W x ≠ 0 := fun h0 => hx ((Submodule.Quotient.mk_eq_zero W).1 h0)
  have hrepr : B.repr (Submodule.mkQ W x) ≠ 0 := fun h0 =>
    hqx (B.repr.injective (by simpa using h0))
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hrepr
  refine ⟨(B.coord j).comp (Submodule.mkQ W), fun w hw => ?_, hj⟩
  simp [(Submodule.Quotient.mk_eq_zero W).2 hw]

/-- Helper: Schwartz–Zippel bound on the bad assignments `z ∈ F^ℓ` for a single coordinate subset
`S` where some term `u e` lies outside `C|_S`. -/
private theorem linearCode_mvPoly_subset_bad_le {F ι : Type*} [Field F] [Fintype F]
    (C : Submodule F (ι → F)) {ℓ d_u : ℕ}
    (E : Finset (Fin ℓ →₀ ℕ)) (hEdeg : ∀ e ∈ E, e.sum (fun _ m => m) ≤ d_u)
    (u : (Fin ℓ →₀ ℕ) → ι → F) (S : Finset ι)
    [DecidablePred fun z : Fin ℓ → F =>
      restrictMap S (fun i =>
        ∑ e ∈ E, MvPolynomial.eval z (MvPolynomial.monomial e 1) * u e i) ∈ restrictCode C S]
    (he₀ : ∃ e ∈ E, restrictMap S (u e) ∉ restrictCode C S) :
    Fintype.card F *
      #{z : Fin ℓ → F | restrictMap S (fun i =>
          ∑ e ∈ E, MvPolynomial.eval z (MvPolynomial.monomial e 1) * u e i) ∈ restrictCode C S} ≤
      d_u * Fintype.card F ^ ℓ := by
  classical
  let uZ : (Fin ℓ → F) → ι → F :=
    fun z i => ∑ e ∈ E, MvPolynomial.eval z (MvPolynomial.monomial e 1) * u e i
  obtain ⟨e₀, he₀E, he₀not⟩ := he₀
  obtain ⟨φ, hφ0, hφne⟩ := exists_functional_eq_zero_of_notMem (restrictCode C S) he₀not
  let P : MvPolynomial (Fin ℓ) F :=
    ∑ e ∈ E, MvPolynomial.monomial e (φ (restrictMap S (u e)))
  have hP_ne : P ≠ 0 := fun h0 => by
    have hc := congrArg (MvPolynomial.coeffAddMonoidHom e₀) h0
    rw [map_zero, map_sum, Finset.sum_eq_single e₀
      (fun e _ hne => by simp [MvPolynomial.coeff_monomial, hne.symm])
      (fun h => absurd he₀E h)] at hc
    simp only [MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_monomial, ↓reduceIte] at hc
    exact hφne hc
  have hP_deg : P.totalDegree ≤ d_u :=
    MvPolynomial.totalDegree_finsetSum_le fun e he =>
      (MvPolynomial.totalDegree_monomial_le e _).trans (hEdeg e he)
  have hzero : (univ.filter fun z : Fin ℓ → F => restrictMap S (uZ z) ∈ restrictCode C S) ⊆
      (Fintype.piFinset fun _ : Fin ℓ => (univ : Finset F)).filter
        fun z => MvPolynomial.eval z P = 0 := fun z hz => by
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun _ => mem_univ _, ?_⟩
    have hlin : restrictMap S (uZ z) =
        ∑ e ∈ E, MvPolynomial.eval z (MvPolynomial.monomial e 1) • restrictMap S (u e) := by
      ext i; simp [uZ, restrictMap]
    have hval : MvPolynomial.eval z P = φ (restrictMap S (uZ z)) := by
      rw [hlin, map_sum]; simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun e _ => by
        rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul, mul_comm]
    rw [hval]; exact hφ0 _ (mem_filter.1 hz).2
  have hsz := mvPolynomial_schwartz_zippel P hP_ne hP_deg (fun _ => univ)
    (fun _ => by rw [card_univ])
  have hpi : (Fintype.piFinset fun _ : Fin ℓ => (univ : Finset F)).card = Fintype.card F ^ ℓ := by
    rw [Fintype.card_piFinset]; simp
  rw [hpi] at hsz
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card hzero)).trans hsz

/-- **Universal Linear-Code Multivariate Polynomial-Map Upper Bound:**
for any linear code `C ⊆ F^ι` over a finite field `F`, any threshold `a ≤ |ι|`, and any `ℓ`-variate
polynomial map `u_z = ∑_{e ∈ E} z^e u_e` of total degree `≤ d_u` whose simultaneous correlated
agreement with `C` is `< a`, at most `d_u * C(|ι|, a) * |F|^(ℓ - 1)` inputs `z ∈ F^ℓ` land within
Hamming distance `|ι| - a` of `C`. -/
theorem linearCode_mvPoly_proximityGap_le {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (C : Submodule F (ι → F)) {a ℓ d_u : ℕ} (ha : a ≤ Fintype.card ι)
    (E : Finset (Fin ℓ →₀ ℕ)) (hEdeg : ∀ e ∈ E, e.sum (fun _ m => m) ≤ d_u)
    (u : (Fin ℓ →₀ ℕ) → ι → F)
    (hCA : ∀ S ∈ (univ : Finset ι).powersetCard a,
      ∃ e ∈ E, restrictMap S (u e) ∉ restrictCode C S) :
    Fintype.card F *
      Nat.card {z : Fin ℓ → F // ∃ v ∈ C,
        hammingDist (fun i => ∑ e ∈ E, MvPolynomial.eval z (MvPolynomial.monomial e 1) * u e i) v ≤
          Fintype.card ι - a} ≤
      d_u * (Fintype.card ι).choose a * Fintype.card F ^ ℓ := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let uZ : (Fin ℓ → F) → ι → F :=
    fun z i => ∑ e ∈ E, MvPolynomial.eval z (MvPolynomial.monomial e 1) * u e i
  have hsub : univ.filter (fun z : Fin ℓ → F =>
        ∃ v ∈ C, hammingDist (uZ z) v ≤ Fintype.card ι - a) ⊆
      ((univ : Finset ι).powersetCard a).biUnion fun S =>
        univ.filter fun z : Fin ℓ → F => restrictMap S (uZ z) ∈ restrictCode C S := by
    intro z hz
    obtain ⟨v, hvC, hdist⟩ := (mem_filter.1 hz).2
    have htot := card_filter_eq_add_hammingDist (uZ z) v
    obtain ⟨S, hSsub, hScard⟩ :=
      Finset.exists_subset_card_eq (by omega : a ≤ #{i : ι | uZ z i = v i})
    refine mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ S, hScard⟩,
      mem_filter.2 ⟨mem_univ _, ⟨v, hvC, funext fun i => (mem_filter.1 (hSsub i.property)).2.symm⟩⟩⟩
  calc Fintype.card F * #{z : Fin ℓ → F | ∃ v ∈ C, hammingDist (uZ z) v ≤ Fintype.card ι - a}
      ≤ Fintype.card F * ∑ S ∈ (univ : Finset ι).powersetCard a,
          #{z : Fin ℓ → F | restrictMap S (uZ z) ∈ restrictCode C S} :=
        Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ S ∈ (univ : Finset ι).powersetCard a,
          Fintype.card F * #{z : Fin ℓ → F | restrictMap S (uZ z) ∈ restrictCode C S} :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _S ∈ (univ : Finset ι).powersetCard a, (d_u * Fintype.card F ^ ℓ) :=
        Finset.sum_le_sum fun S hS => linearCode_mvPoly_subset_bad_le C E hEdeg u S (hCA S hS)
    _ = d_u * (Fintype.card ι).choose a * Fintype.card F ^ ℓ := by
        rw [Finset.sum_const, Finset.card_powersetCard, card_univ, smul_eq_mul]; ring

/-- Affine-line specialization of `linearCode_mvPoly_proximityGap_le`: if `1 ≤ a ≤ |ι|` and
`CA_C(u₀, u₁) ≤ a - 1`, at most `C(|ι|, a)` scalars `z ∈ F` place `u₀ + z u₁` within Hamming
distance `|ι| - a` of `C`. -/
theorem linearCode_line_proximityGap_le {F ι : Type*} [Field F] [Finite F] [DecidableEq F]
    [Fintype ι] (C : Submodule F (ι → F)) {a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ Fintype.card ι)
    (u₀ u₁ : ι → F) (hCA : IsCorrelatedAgreeLe (C : Set (ι → F)) u₀ u₁ (a - 1)) :
    Nat.card {z : F // ∃ v ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) v ≤ Fintype.card ι - a} ≤
      (Fintype.card ι).choose a := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let e0 : Fin 1 →₀ ℕ := 0
  let e1 : Fin 1 →₀ ℕ := Finsupp.single 0 1
  have hene : e0 ≠ e1 := fun h => by
    have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h; simp [e0, e1] at this
  let E : Finset (Fin 1 →₀ ℕ) := {e0, e1}
  let u : (Fin 1 →₀ ℕ) → ι → F := fun e => if e = e0 then u₀ else u₁
  have hEdeg : ∀ e ∈ E, e.sum (fun _ m => m) ≤ 1 := fun e he => by
    simp only [E, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> simp [e0, e1]
  have hCA' : ∀ S ∈ (univ : Finset ι).powersetCard a,
      ∃ e ∈ E, restrictMap S (u e) ∉ restrictCode C S := fun S hS => by
    by_contra hall; push Not at hall
    obtain ⟨v₀, hv₀, h0⟩ := hall e0 (by simp [E])
    obtain ⟨v₁, hv₁, h1⟩ := hall e1 (by simp [E])
    have hle := hCA S v₀ v₁ hv₀ hv₁ fun i hi => by
      have hi0 := congrFun h0 ⟨i, hi⟩
      have hi1 := congrFun h1 ⟨i, hi⟩
      simp only [u, restrictMap, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
        ite_eq_right hene.symm] at hi0 hi1
      exact ⟨hi0.symm, hi1.symm⟩
    have hScard := (mem_powersetCard.1 hS).2
    omega
  have hmv := linearCode_mvPoly_proximityGap_le C han E hEdeg u hCA'
  have heval : ∀ z : Fin 1 → F,
      (fun i => ∑ e ∈ E, MvPolynomial.eval z (MvPolynomial.monomial e 1) * u e i) =
      (fun i => u₀ i + z 0 * u₁ i) := fun z =>
    funext fun i => by
      simp [E, Finset.sum_pair hene, u, e0, e1, hene.symm, MvPolynomial.eval_monomial]
  have hcard_eq :
      Nat.card {z : F // ∃ v ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) v ≤ Fintype.card ι - a} =
      Nat.card {z : Fin 1 → F // ∃ v ∈ C,
        hammingDist (fun i => ∑ e ∈ E, MvPolynomial.eval z (MvPolynomial.monomial e 1) * u e i) v ≤
          Fintype.card ι - a} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun z _ => fun _ : Fin 1 => z) ?_ (fun _ _ _ _ h => congrFun h 0) ?_
    · intro z hz; refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [heval]; exact (mem_filter.1 hz).2
    · intro z hz; refine ⟨z 0, mem_filter.2 ⟨mem_univ _, ?_⟩, funext fun i => by fin_cases i; rfl⟩
      rw [← heval]; exact (mem_filter.1 hz).2
  rw [← hcard_eq, one_mul, pow_one, mul_comm ((Fintype.card ι).choose a)] at hmv
  exact Nat.le_of_mul_le_mul_left hmv Fintype.card_pos

end LinearUpperBound

/-! ### Exact MDS Overlap Dimensions, Moments, Variance, and Paley–Zygmund Lower Bound -/

section MDSMoments

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Helper: gluing subspace on `S₁ ∪ S₂` of words agreeing with `C` on both `S₁` and `S₂`. -/
private def overlapSubspace [DecidableEq ι] (C : Submodule F (ι → F)) (S₁ S₂ : Finset ι) :
    Submodule F ((S₁ ∪ S₂ : Finset ι) → F) where
  carrier := {v | (fun i : S₁ => v ⟨i.val, mem_union_left S₂ i.property⟩) ∈ restrictCode C S₁ ∧
                  (fun i : S₂ => v ⟨i.val, mem_union_right S₁ i.property⟩) ∈ restrictCode C S₂}
  add_mem' ha hb := ⟨(restrictCode C S₁).add_mem ha.1 hb.1, (restrictCode C S₂).add_mem ha.2 hb.2⟩
  zero_mem' := ⟨(restrictCode C S₁).zero_mem, (restrictCode C S₂).zero_mem⟩
  smul_mem' c _ ha :=
    ⟨(restrictCode C S₁).smul_mem c ha.1, (restrictCode C S₂).smul_mem c ha.2⟩

/-- Exact dimension of `overlapSubspace C S₁ S₂` when `|S₁ ∩ S₂| ≥ k`: `finrank = k`. -/
private theorem mds_overlap_finrank_of_ge [DecidableEq ι] {C : Submodule F (ι → F)} {k : ℕ}
    (hMDS : IsMDSCode C k) {S₁ S₂ : Finset ι} (hS₁ : k ≤ S₁.card) (hinter : k ≤ (S₁ ∩ S₂).card) :
    finrank F (overlapSubspace C S₁ S₂) = k := by
  have heq : overlapSubspace C S₁ S₂ = restrictCode C (S₁ ∪ S₂) := by
    ext v; constructor
    · rintro ⟨⟨c₁, hc₁C, h1⟩, ⟨c₂, hc₂C, h2⟩⟩
      have hagree : (restrictMap (S₁ ∩ S₂)).comp C.subtype ⟨c₁, hc₁C⟩ =
          (restrictMap (S₁ ∩ S₂)).comp C.subtype ⟨c₂, hc₂C⟩ := funext fun i => by
        have hi := mem_inter.1 i.property
        exact (congrFun h1 ⟨i.val, hi.1⟩).trans (congrFun h2 ⟨i.val, hi.2⟩).symm
      have hc12 : c₁ = c₂ := congrArg Subtype.val (hMDS.inj_on_card_ge _ hinter hagree)
      refine ⟨c₁, hc₁C, funext fun i => ?_⟩
      rcases mem_union.1 i.property with h | h
      · exact congrFun h1 ⟨i.val, h⟩
      · rw [hc12]; exact congrFun h2 ⟨i.val, h⟩
    · rintro ⟨c, hcC, rfl⟩
      exact ⟨⟨c, hcC, rfl⟩, ⟨c, hcC, rfl⟩⟩
  rw [heq]
  exact mds_finrank_restrict_of_ge hMDS (hS₁.trans (Finset.card_le_card subset_union_left))

/-- Exact dimension of `overlapSubspace C S₁ S₂` when `|S₁ ∩ S₂| ≤ k`:
`finrank = 2k - |S₁ ∩ S₂|`. -/
private theorem mds_overlap_finrank_of_le [DecidableEq ι] {C : Submodule F (ι → F)} {k : ℕ}
    (hMDS : IsMDSCode C k) {S₁ S₂ : Finset ι} (hS₁ : k ≤ S₁.card) (hS₂ : k ≤ S₂.card)
    (hinter : (S₁ ∩ S₂).card ≤ k) :
    finrank F (overlapSubspace C S₁ S₂) = 2 * k - (S₁ ∩ S₂).card := by
  let diffMap : (C × C) →ₗ[F] ((S₁ ∩ S₂ : Finset ι) → F) :=
    { toFun := fun p i => p.1.val i.val - p.2.val i.val
      map_add' := fun _ _ => funext fun _ => add_sub_add_comm ..
      map_smul' := fun a _ => funext fun _ => (mul_sub a _ _).symm }
  have hsurj_diff : Function.Surjective diffMap := fun y => by
    obtain ⟨c, hcC, hc⟩ := (Submodule.eq_top_iff'.1 (mds_restrict_eq_top_of_le hMDS hinter)) y
    exact ⟨(⟨c, hcC⟩, 0), funext fun i => (sub_zero _).trans (congrFun hc i)⟩
  let glue : LinearMap.ker diffMap →ₗ[F] overlapSubspace C S₁ S₂ :=
    { toFun := fun p =>
        ⟨fun i => if i.val ∈ S₁ then p.val.1.val i.val else p.val.2.val i.val,
          ⟨⟨p.val.1.val, p.val.1.property, funext fun i => (ite_eq_left i.property).symm⟩,
           ⟨p.val.2.val, p.val.2.property, funext fun i => by
              change p.val.2.val i.val =
                if i.val ∈ S₁ then p.val.1.val i.val else p.val.2.val i.val
              by_cases h1 : i.val ∈ S₁
              · have hd := congrFun (LinearMap.mem_ker.1 p.property)
                  ⟨i.val, mem_inter.2 ⟨h1, i.property⟩⟩
                exact (sub_eq_zero.1 hd).symm.trans (ite_eq_left h1).symm
              · exact (ite_eq_right h1).symm⟩⟩⟩
      map_add' := fun p q => Subtype.ext <| funext fun i => by
        change (if i.val ∈ S₁ then p.val.1.val i.val + q.val.1.val i.val
          else p.val.2.val i.val + q.val.2.val i.val) =
          (if i.val ∈ S₁ then p.val.1.val i.val else p.val.2.val i.val) +
          (if i.val ∈ S₁ then q.val.1.val i.val else q.val.2.val i.val)
        split_ifs <;> rfl
      map_smul' := fun a p => Subtype.ext <| funext fun i => by
        change (if i.val ∈ S₁ then a * p.val.1.val i.val else a * p.val.2.val i.val) =
          a * (if i.val ∈ S₁ then p.val.1.val i.val else p.val.2.val i.val)
        split_ifs <;> rfl }
  have hglue_bij : Function.Bijective glue := by
    refine ⟨fun p q heq => Subtype.ext (Prod.ext ?_ ?_), fun v => ?_⟩
    · exact hMDS.inj_on_card_ge S₁ hS₁ (funext fun i => by
        have hv := congrFun (congrArg Subtype.val heq) ⟨i.val, mem_union_left S₂ i.property⟩
        change (if i.val ∈ S₁ then p.val.1.val i.val else p.val.2.val i.val) =
          if i.val ∈ S₁ then q.val.1.val i.val else q.val.2.val i.val at hv
        rwa [ite_eq_left i.property, ite_eq_left i.property] at hv)
    · exact hMDS.inj_on_card_ge S₂ hS₂ (funext fun i => by
        have hv := congrFun (congrArg Subtype.val heq) ⟨i.val, mem_union_right S₁ i.property⟩
        change (if i.val ∈ S₁ then p.val.1.val i.val else p.val.2.val i.val) =
          if i.val ∈ S₁ then q.val.1.val i.val else q.val.2.val i.val at hv
        by_cases h1 : i.val ∈ S₁
        · have hp := sub_eq_zero.1 (congrFun (LinearMap.mem_ker.1 p.property)
            ⟨i.val, mem_inter.2 ⟨h1, i.property⟩⟩)
          have hq := sub_eq_zero.1 (congrFun (LinearMap.mem_ker.1 q.property)
            ⟨i.val, mem_inter.2 ⟨h1, i.property⟩⟩)
          rw [ite_eq_left h1, ite_eq_left h1] at hv
          exact hp.symm.trans (hv.trans hq)
        · rwa [ite_eq_right h1, ite_eq_right h1] at hv)
    · obtain ⟨⟨c₁, hc₁, h1⟩, ⟨c₂, hc₂, h2⟩⟩ := v.property
      have hker : (⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩) ∈ LinearMap.ker diffMap :=
        LinearMap.mem_ker.2 (funext fun i => by
          have hi := mem_inter.1 i.property
          exact sub_eq_zero.2 ((congrFun h1 ⟨i.val, hi.1⟩).trans (congrFun h2 ⟨i.val, hi.2⟩).symm))
      refine ⟨⟨(⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩), hker⟩, Subtype.ext <| funext fun i => ?_⟩
      change (if i.val ∈ S₁ then c₁ i.val else c₂ i.val) = v.val i
      by_cases h1i : i.val ∈ S₁
      · exact (ite_eq_left h1i).trans (congrFun h1 ⟨i.val, h1i⟩)
      · exact (ite_eq_right h1i).trans
          (congrFun h2 ⟨i.val, (mem_union.1 i.property).resolve_left h1i⟩)
  have hrn := LinearMap.finrank_range_add_finrank_ker diffMap
  rw [LinearMap.range_eq_top.2 hsurj_diff, finrank_top, Module.finrank_pi, Fintype.card_coe,
    Module.finrank_prod, hMDS.finrank_eq] at hrn
  rw [← (LinearEquiv.ofBijective glue hglue_bij).finrank_eq]; omega

/-- Helper: exact count of `a`-subsets `S₂` having intersection size `r` with a fixed `a`-subset
`S₁`. -/
private theorem card_powersetCard_inter_eq [DecidableEq ι] (S₁ : Finset ι) {a r : ℕ}
    (hS₁ : S₁.card = a) :
    ((univ : Finset ι).powersetCard a |>.filter fun S₂ => (S₁ ∩ S₂).card = r).card =
      a.choose r * (Fintype.card ι - a).choose (a - r) := by
  classical
  have hbij : ((univ : Finset ι).powersetCard a |>.filter fun S₂ => (S₁ ∩ S₂).card = r).card =
      ((S₁.powersetCard r) ×ˢ ((univ \ S₁).powersetCard (a - r))).card := by
    refine Finset.card_bij (fun S₂ _ => (S₁ ∩ S₂, S₂ \ S₁)) ?_ ?_ ?_
    · intro S₂ hS₂
      obtain ⟨hS₂a, hinter⟩ := mem_filter.1 hS₂
      have hcard2 := (mem_powersetCard.1 hS₂a).2
      have hdisj : Disjoint (S₁ ∩ S₂) (S₂ \ S₁) := Finset.disjoint_left.2 fun x h1 h2 =>
        (mem_sdiff.1 h2).2 (mem_inter.1 h1).1
      have hunion : (S₁ ∩ S₂) ∪ (S₂ \ S₁) = S₂ := by ext x; simp [and_comm]; tauto
      have hsd : (S₂ \ S₁).card = a - r := by
        have := Finset.card_union_of_disjoint hdisj; rw [hunion, hcard2, hinter] at this; omega
      exact mem_product.2 ⟨mem_powersetCard.2 ⟨inter_subset_left, hinter⟩,
        mem_powersetCard.2 ⟨fun x hx => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hx).2⟩, hsd⟩⟩
    · intro A _ B _ h
      have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
      have hA : (S₁ ∩ A) ∪ (A \ S₁) = A := by ext x; simp [and_comm]; tauto
      have hB : (S₁ ∩ B) ∪ (B \ S₁) = B := by ext x; simp [and_comm]; tauto
      rw [← hA, ← hB, h1, h2]
    · rintro ⟨A, B⟩ hAB
      obtain ⟨hA, hB⟩ := mem_product.1 hAB
      obtain ⟨hAS₁, hAcard⟩ := mem_powersetCard.1 hA
      obtain ⟨hBS₁, hBcard⟩ := mem_powersetCard.1 hB
      have hdisj : Disjoint A B := Finset.disjoint_left.2 fun x hxA hxB =>
        (mem_sdiff.1 (hBS₁ hxB)).2 (hAS₁ hxA)
      have hle : r ≤ a := by rw [← hS₁, ← hAcard]; exact Finset.card_le_card hAS₁
      have hcard : (A ∪ B).card = a := by
        rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]; omega
      have hint : S₁ ∩ (A ∪ B) = A := by
        ext x; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨hx1, hx⟩ => hx.elim id (fun hxB => absurd hx1 (mem_sdiff.1 (hBS₁ hxB)).2),
          fun hxA => ⟨hAS₁ hxA, Or.inl hxA⟩⟩
      have hdiff : (A ∪ B) \ S₁ = B := by
        ext x; simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨hx, hnot⟩ => hx.elim (fun hxA => absurd (hAS₁ hxA) hnot) id,
          fun hxB => ⟨Or.inr hxB, (mem_sdiff.1 (hBS₁ hxB)).2⟩⟩
      exact ⟨A ∪ B, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hcard⟩, by rw [hint, hAcard]⟩,
        Prod.ext hint hdiff⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hS₁,
    Finset.card_sdiff, Finset.inter_univ, card_univ, hS₁]

/-- **Exact MDS First Moment:** `∑_{w ∈ F^ι} N_{k+t}(w) = C(n, k + t) * Q^(n - t)`. -/
theorem mds_first_moment [Fintype F] [DecidableEq ι] {C : Submodule F (ι → F)} {k t : ℕ}
    (hMDS : IsMDSCode C k) (ht : k + t ≤ Fintype.card ι) :
    ∑ w : ι → F, mdsAgreeCount C (k + t) w =
      (Fintype.card ι).choose (k + t) * Fintype.card F ^ (Fintype.card ι - t) := by
  classical
  have hsum : ∑ w : ι → F, mdsAgreeCount C (k + t) w =
      ∑ S ∈ (univ : Finset ι).powersetCard (k + t),
        #{w : ι → F | restrictMap S w ∈ restrictCode C S} := by
    simp only [mdsAgreeCount, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hsum]
  have hterm : ∀ S ∈ (univ : Finset ι).powersetCard (k + t),
      #{w : ι → F | restrictMap S w ∈ restrictCode C S} =
        Fintype.card F ^ (Fintype.card ι - t) := by
    intro S hS
    have hSc := (mem_powersetCard.1 hS).2
    rw [card_filter_restrictMap_mem, mds_finrank_restrict_of_ge hMDS (by omega), hSc]
    congr 1; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, card_univ,
    smul_eq_mul]

/-- Helper: exact pair agreement count `#{w | w|_{S₁} ∈ C|_{S₁} ∧ w|_{S₂} ∈ C|_{S₂}}` as a real
multiple of `Q ^ n`. -/
private theorem mds_pair_agree_prob [Fintype F] [DecidableEq ι] {C : Submodule F (ι → F)} {k t : ℕ}
    (hMDS : IsMDSCode C k) {S₁ S₂ : Finset ι}
    (hS₁ : S₁.card = k + t) (hS₂ : S₂.card = k + t)
    [DecidablePred fun w : ι → F =>
      restrictMap S₁ w ∈ restrictCode C S₁ ∧ restrictMap S₂ w ∈ restrictCode C S₂] :
    let Q : ℝ := Fintype.card F
    let n := Fintype.card ι
    (#{w : ι → F | restrictMap S₁ w ∈ restrictCode C S₁ ∧
        restrictMap S₂ w ∈ restrictCode C S₂} : ℝ) / Q ^ n =
      if k ≤ (S₁ ∩ S₂).card then Q⁻¹ ^ (2 * t - ((S₁ ∩ S₂).card - k)) else Q⁻¹ ^ (2 * t) := by
  classical
  intro Q n
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 Fintype.card_pos
  have heq : (univ.filter fun w : ι → F =>
        restrictMap S₁ w ∈ restrictCode C S₁ ∧ restrictMap S₂ w ∈ restrictCode C S₂) =
      univ.filter (fun w : ι → F => restrictMap (S₁ ∪ S₂) w ∈ overlapSubspace C S₁ S₂) := by
    ext w; simp only [mem_filter, mem_univ, true_and]; rfl
  rw [heq, card_filter_restrictMap_mem]
  have hunion_le : (S₁ ∪ S₂).card ≤ n := Finset.card_le_univ _
  have hunion_eq : (S₁ ∪ S₂).card + (S₁ ∩ S₂).card = 2 * k + 2 * t := by
    have := Finset.card_union_add_card_inter S₁ S₂; omega
  have hinter_le : (S₁ ∩ S₂).card ≤ k + t := hS₁ ▸ Finset.card_le_card inter_subset_left
  have hpow_div : ∀ d : ℕ, d ≤ n → (Q ^ (n - d) : ℝ) / Q ^ n = Q⁻¹ ^ d := fun d hd => by
    rw [inv_pow, div_eq_iff (by positivity), inv_mul_eq_div, eq_div_iff (by positivity),
      ← pow_add, Nat.sub_add_cancel hd]
  by_cases hinter : k ≤ (S₁ ∩ S₂).card
  · rw [ite_eq_left hinter, mds_overlap_finrank_of_ge hMDS (by omega) hinter, Nat.cast_pow]
    rw [show k + (n - (S₁ ∪ S₂).card) = n - (2 * t - ((S₁ ∩ S₂).card - k)) by omega]
    exact hpow_div _ (by omega)
  · rw [ite_eq_right hinter, mds_overlap_finrank_of_le hMDS (by omega) (by omega) (by omega),
      Nat.cast_pow]
    rw [show 2 * k - (S₁ ∩ S₂).card + (n - (S₁ ∪ S₂).card) = n - 2 * t by omega]
    exact hpow_div _ (by omega)

/-- Helper: second-moment expansion `E[N_{k+t}^2] - μ^2` as a double sum over overlapping pairs. -/
private theorem mds_second_moment_sub_sq [Fintype F] [DecidableEq ι] {C : Submodule F (ι → F)}
    {k t : ℕ} (hMDS : IsMDSCode C k) :
    let Q := Fintype.card F
    let n := Fintype.card ι
    let μ : ℝ := (n.choose (k + t) : ℝ) / (Q : ℝ) ^ t
    let A := (univ : Finset ι).powersetCard (k + t)
    (∑ w : ι → F, (mdsAgreeCount C (k + t) w : ℝ) ^ 2) / (Q : ℝ) ^ n - μ ^ 2 =
      ∑ S₁ ∈ A, ∑ S₂ ∈ A,
        if k + 1 ≤ (S₁ ∩ S₂).card then
          (Q : ℝ)⁻¹ ^ (2 * t - ((S₁ ∩ S₂).card - k)) - (Q : ℝ)⁻¹ ^ (2 * t)
        else 0 := by
  classical
  intro Q n μ A
  have h1 : ∀ w : ι → F, (mdsAgreeCount C (k + t) w : ℝ) ^ 2 =
      ∑ S₁ ∈ A, ∑ S₂ ∈ A,
        if restrictMap S₁ w ∈ restrictCode C S₁ ∧ restrictMap S₂ w ∈ restrictCode C S₂ then 1
        else 0 := fun w => by
    simp only [mdsAgreeCount, sq, Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => ?_
    split_ifs <;> simp_all
  have hsq : (∑ w : ι → F, (mdsAgreeCount C (k + t) w : ℝ) ^ 2) / (Q : ℝ) ^ n =
      ∑ S₁ ∈ A, ∑ S₂ ∈ A,
        if k ≤ (S₁ ∩ S₂).card then (Q : ℝ)⁻¹ ^ (2 * t - ((S₁ ∩ S₂).card - k))
        else (Q : ℝ)⁻¹ ^ (2 * t) := by
    simp_rw [h1, Finset.sum_div]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S₂ hS₂ => ?_
    rw [← Finset.sum_div, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact mds_pair_agree_prob hMDS (mem_powersetCard.1 hS₁).2 (mem_powersetCard.1 hS₂).2
  have hμ2 : ∑ _S₁ ∈ A, ∑ _S₂ ∈ A, ((Q : ℝ)⁻¹ ^ (2 * t)) = μ ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, A, Finset.card_powersetCard, card_univ, μ,
      pow_mul, sq]
    ring
  rw [hsq, ← hμ2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S₁ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S₂ _ => ?_
  by_cases h1 : k + 1 ≤ (S₁ ∩ S₂).card
  · rw [ite_eq_left (by omega : k ≤ (S₁ ∩ S₂).card), ite_eq_left h1]
  · by_cases h0 : k ≤ (S₁ ∩ S₂).card
    · rw [ite_eq_left h0, ite_eq_right h1, show (S₁ ∩ S₂).card = k by omega,
        Nat.sub_self, Nat.sub_zero, sub_self]
    · rw [ite_eq_right h0, ite_eq_right h1, sub_self]

/-- Helper: strict inner overlap sum bound for a fixed `(k + t)`-subset `S₁`. -/
private theorem mds_overlap_inner_sum_lt [Fintype F] [DecidableEq ι] {k t : ℕ} (ht1 : 1 ≤ t)
    {S₁ : Finset ι} (hS₁c : S₁.card = k + t) :
    let Q := Fintype.card F
    let n := Fintype.card ι
    let A := (univ : Finset ι).powersetCard (k + t)
    (∑ S₂ ∈ A, if k + 1 ≤ (S₁ ∩ S₂).card then
        (Q : ℝ)⁻¹ ^ (2 * t - ((S₁ ∩ S₂).card - k)) - (Q : ℝ)⁻¹ ^ (2 * t) else 0) <
      (Q : ℝ)⁻¹ ^ t * mdsOverlapBound n k t Q := by
  classical
  intro Q n A
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 Fintype.card_pos
  have hpart : (∑ S₂ ∈ A, if k + 1 ≤ (S₁ ∩ S₂).card then
        (Q : ℝ)⁻¹ ^ (2 * t - ((S₁ ∩ S₂).card - k)) - (Q : ℝ)⁻¹ ^ (2 * t) else 0) =
      ∑ s ∈ Finset.range t,
        (((k + t).choose s * (n - (k + t)).choose s : ℕ) : ℝ) *
          ((Q : ℝ)⁻¹ ^ (t + s) - (Q : ℝ)⁻¹ ^ (2 * t)) := by
    rw [← Finset.sum_filter]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := A.filter fun S₂ => k + 1 ≤ (S₁ ∩ S₂).card)
      (t := Finset.range t) (g := fun S₂ => k + t - (S₁ ∩ S₂).card)
      (f := fun S₂ => (Q : ℝ)⁻¹ ^ (2 * t - ((S₁ ∩ S₂).card - k)) - (Q : ℝ)⁻¹ ^ (2 * t))
      (fun S₂ hS₂ => mem_range.2 (by have := (mem_filter.1 hS₂).2; omega))
    rw [← hfib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hst : s < t := mem_range.1 hs
    have hfilt : (A.filter (fun S₂ => k + 1 ≤ (S₁ ∩ S₂).card)).filter
        (fun S₂ => k + t - (S₁ ∩ S₂).card = s) =
        A.filter (fun S₂ => (S₁ ∩ S₂).card = k + t - s) := by
      ext S₂; simp only [mem_filter]
      refine ⟨fun ⟨⟨hA, h1⟩, h2⟩ => ⟨hA, by
        have : (S₁ ∩ S₂).card ≤ k + t := hS₁c ▸ Finset.card_le_card inter_subset_left
        omega⟩, fun ⟨hA, h⟩ => ⟨⟨hA, by omega⟩, by omega⟩⟩
    rw [hfilt]
    have hval : ∀ S₂ ∈ A.filter (fun S₂ => (S₁ ∩ S₂).card = k + t - s),
        (Q : ℝ)⁻¹ ^ (2 * t - ((S₁ ∩ S₂).card - k)) - (Q : ℝ)⁻¹ ^ (2 * t) =
          (Q : ℝ)⁻¹ ^ (t + s) - (Q : ℝ)⁻¹ ^ (2 * t) := fun S₂ hS₂ => by
      rw [(mem_filter.1 hS₂).2, show 2 * t - (k + t - s - k) = t + s by omega]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul,
      card_powersetCard_inter_eq S₁ hS₁c, Nat.choose_symm (by omega : s ≤ k + t),
      show k + t - (k + t - s) = s by omega]
  rw [hpart, mdsOverlapBound, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨0, mem_range.2 ht1, ?_⟩
  · rw [mul_div_left_comm, div_eq_mul_inv, ← inv_pow, ← pow_add]
    exact mul_le_mul_of_nonneg_left
      (by linarith [show (0 : ℝ) < (Q : ℝ)⁻¹ ^ (2 * t) by positivity]) (Nat.cast_nonneg _)
  · simp only [Nat.choose_zero_right, mul_one, Nat.cast_one, one_mul, add_zero, pow_zero, div_one]
    linarith [show (0 : ℝ) < (Q : ℝ)⁻¹ ^ (2 * t) by positivity]

/-- **MDS Overlap-Variance Bound:**
`E[N_{k+t}^2] < μ^2 + μ * B_{n, t, Q}` strictly for every `[n, k]_Q` MDS code and
`1 ≤ t ≤ n - k`. -/
theorem mds_second_moment_lt [Fintype F] [DecidableEq ι] {C : Submodule F (ι → F)} {k t : ℕ}
    (hMDS : IsMDSCode C k) (ht1 : 1 ≤ t) (htn : k + t ≤ Fintype.card ι) :
    let Q := Fintype.card F
    let n := Fintype.card ι
    let μ : ℝ := (n.choose (k + t) : ℝ) / (Q : ℝ) ^ t
    (∑ w : ι → F, (mdsAgreeCount C (k + t) w : ℝ) ^ 2) / (Q : ℝ) ^ n <
      μ ^ 2 + μ * mdsOverlapBound n k t Q := by
  classical
  intro Q n μ
  set A := (univ : Finset ι).powersetCard (k + t)
  have hdiff := mds_second_moment_sub_sq (t := t) hMDS
  dsimp only at hdiff
  have hA_ne : A.Nonempty := by
    obtain ⟨S, -, hSc⟩ := Finset.exists_subset_card_eq (s := (univ : Finset ι)) (by simpa using htn)
    exact ⟨S, mem_powersetCard.2 ⟨subset_univ _, hSc⟩⟩
  have hsum_lt : ∑ S₁ ∈ A, ∑ S₂ ∈ A,
      (if k + 1 ≤ (S₁ ∩ S₂).card then
        (Q : ℝ)⁻¹ ^ (2 * t - ((S₁ ∩ S₂).card - k)) - (Q : ℝ)⁻¹ ^ (2 * t) else 0) <
      ∑ _S₁ ∈ A, (Q : ℝ)⁻¹ ^ t * mdsOverlapBound n k t Q :=
    Finset.sum_lt_sum_of_nonempty hA_ne fun S₁ hS₁ =>
      mds_overlap_inner_sum_lt (F := F) ht1 (mem_powersetCard.1 hS₁).2
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, card_univ] at hsum_lt
  have hrhs : (n.choose (k + t) : ℝ) * ((Q : ℝ)⁻¹ ^ t * mdsOverlapBound n k t Q) =
      μ * mdsOverlapBound n k t Q := by simp only [μ, inv_pow, div_eq_mul_inv]; ring
  linarith

/-- Overlap bound at exact capacity (`t = 1`): `B_{n, 1, Q} = 1`. -/
theorem mdsOverlapBound_one (n k Q : ℕ) : mdsOverlapBound n k 1 Q = 1 := by
  simp [mdsOverlapBound]

/-- Helper: `1 ≤ B_{n, t, Q}` whenever `1 ≤ t`. -/
private theorem one_le_mdsOverlapBound (n k t Q : ℕ) (ht : 1 ≤ t) :
    (1 : ℝ) ≤ mdsOverlapBound n k t Q := by
  unfold mdsOverlapBound
  have hle := Finset.single_le_sum
    (f := fun s => (((k + t).choose s * (n - (k + t)).choose s : ℕ) : ℝ) / (Q : ℝ) ^ s)
    (fun s _ => by positivity) (mem_range.2 ht)
  simpa only [Nat.choose_zero_right, mul_one, Nat.cast_one, pow_zero, div_one] using hle

/-- Helper: ratio bound `T_s ≤ (n^2 / (4 Q))^s` for the terms of `mdsOverlapBound`. -/
private theorem mdsOverlapBound_term_le (n k t Q s : ℕ) (hQ : 1 ≤ Q) (hkt : k + t ≤ n) :
    (((k + t).choose s * (n - (k + t)).choose s : ℕ) : ℝ) / (Q : ℝ) ^ s ≤
      ((n : ℝ) ^ 2 / (4 * (Q : ℝ))) ^ s := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  induction s with
  | zero => simp
  | succ s ih =>
    have hrec : ((s + 1) * (s + 1)) * ((k + t).choose (s + 1) * (n - (k + t)).choose (s + 1)) =
        ((k + t - s) * (n - (k + t) - s)) * ((k + t).choose s * (n - (k + t)).choose s) := by
      calc _ = ((k + t).choose (s + 1) * (s + 1)) * ((n - (k + t)).choose (s + 1) * (s + 1)) := by
            ring
        _ = ((k + t - s) * (k + t).choose s) * ((n - (k + t) - s) * (n - (k + t)).choose s) := by
            rw [Nat.choose_succ_right_eq, Nat.choose_succ_right_eq, mul_comm (k + t - s),
              mul_comm (n - (k + t) - s)]
        _ = _ := by ring
    have hamgm : (((k + t - s) * (n - (k + t) - s) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
      have hsum : ((k + t - s : ℕ) : ℝ) + ((n - (k + t) - s : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : (k + t - s) + (n - (k + t) - s) ≤ n)
      have h4 (x y : ℝ) (hxy : x + y ≤ n) (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y ≤ (n : ℝ) ^ 2 / 4 := by
        have hsq := pow_le_pow_left₀ (add_nonneg hx hy) hxy 2
        have hdiff : (x + y) ^ 2 - 4 * (x * y) = (x - y) ^ 2 := by ring
        linarith only [hsq, hdiff, sq_nonneg (x - y)]
      rw [Nat.cast_mul]
      exact h4 _ _ hsum (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hle1 : (((k + t).choose (s + 1) * (n - (k + t)).choose (s + 1) : ℕ) : ℝ) ≤
        (((k + t - s) * (n - (k + t) - s) : ℕ) : ℝ) *
          (((k + t).choose s * (n - (k + t)).choose s : ℕ) : ℝ) := by
      exact_mod_cast (hrec ▸ Nat.le_mul_of_pos_left _
        (Nat.mul_pos (Nat.succ_pos s) (Nat.succ_pos s)))
    have hle2 : (((k + t).choose (s + 1) * (n - (k + t)).choose (s + 1) : ℕ) : ℝ) ≤
        ((n : ℝ) ^ 2 / 4) * (((k + t).choose s * (n - (k + t)).choose s : ℕ) : ℝ) :=
      hle1.trans (mul_le_mul_of_nonneg_right hamgm (Nat.cast_nonneg _))
    have hstep : (((k + t).choose (s + 1) * (n - (k + t)).choose (s + 1) : ℕ) : ℝ) /
          (Q : ℝ) ^ (s + 1) ≤
        ((n : ℝ) ^ 2 / (4 * (Q : ℝ))) *
          ((((k + t).choose s * (n - (k + t)).choose s : ℕ) : ℝ) / (Q : ℝ) ^ s) := by
      rw [pow_succ, ← div_div, div_le_iff₀ hQpos]
      calc (((k + t).choose (s + 1) * (n - (k + t)).choose (s + 1) : ℕ) : ℝ) / (Q : ℝ) ^ s
          ≤ (((n : ℝ) ^ 2 / 4) * (((k + t).choose s * (n - (k + t)).choose s : ℕ) : ℝ)) /
              (Q : ℝ) ^ s := div_le_div_of_nonneg_right hle2 (by positivity)
        _ = ((n : ℝ) ^ 2 / (4 * (Q : ℝ))) *
              ((((k + t).choose s * (n - (k + t)).choose s : ℕ) : ℝ) / (Q : ℝ) ^ s) * (Q : ℝ) := by
              field_simp
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) ^ 2 / (4 * (Q : ℝ)) := by positivity
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih hnonneg).trans_eq (pow_succ' _ _).symm)

/-- Helper: finite geometric series bound `∑_{s < t} r^s ≤ (1 - r)⁻¹` for `0 ≤ r < 1`. -/
private theorem geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    ∑ s ∈ Finset.range t, r ^ s ≤ (1 - r)⁻¹ := by
  have hpos : (0 : ℝ) < 1 - r := sub_pos.2 hr1
  induction t with
  | zero => simp [inv_nonneg.2 hpos.le]
  | succ t ih =>
    rw [Finset.sum_range_succ']
    have hr_mul : ∑ k ∈ Finset.range t, r ^ (k + 1) = r * ∑ k ∈ Finset.range t, r ^ k := by
      simp_rw [pow_succ', ← Finset.mul_sum]
    rw [hr_mul, pow_zero]
    have hstep := mul_le_mul_of_nonneg_left ih hr0
    have hident : r * (1 - r)⁻¹ + 1 = (1 - r)⁻¹ := by field_simp [hpos.ne']; ring
    linarith

/-- Helper: geometric-series upper bound `B_{n, t, Q} ≤ (1 - r)⁻¹` whenever
`n^2 / (4 Q) ≤ r < 1`. -/
private theorem mdsOverlapBound_le_inv_one_sub {n k t Q : ℕ} {r : ℝ} (hQ : 1 ≤ Q) (hkt : k + t ≤ n)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hle : (n : ℝ) ^ 2 / (4 * (Q : ℝ)) ≤ r) :
    mdsOverlapBound n k t Q ≤ (1 - r)⁻¹ :=
  (Finset.sum_le_sum fun s _ =>
    (mdsOverlapBound_term_le n k t Q s hQ hkt).trans (pow_le_pow_left₀ (by positivity) hle s)).trans
    (geom_sum_le_inv_one_sub hr0 hr1 t)

/-- Whenever `Q ≥ n^2`, `B_{n, t, Q} ≤ 4 / 3`. -/
theorem mdsOverlapBound_le_four_thirds {n k t Q : ℕ} (hQ : 1 ≤ Q) (hQn : n ^ 2 ≤ Q)
    (hkt : k + t ≤ n) :
    mdsOverlapBound n k t Q ≤ 4 / 3 := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have hle : (n : ℝ) ^ 2 / (4 * (Q : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (n : ℝ) ^ 2 ≤ (Q : ℝ) := by exact_mod_cast hQn
    linarith
  exact (mdsOverlapBound_le_inv_one_sub hQ hkt (by norm_num) (by norm_num) hle).trans (by norm_num)

/-- Whenever `2 * Q ≥ n^2`, `B_{n, t, Q} ≤ 2`. -/
theorem mdsOverlapBound_le_two {n k t Q : ℕ} (hQ : 1 ≤ Q) (hQn : n ^ 2 ≤ 2 * Q)
    (hkt : k + t ≤ n) :
    mdsOverlapBound n k t Q ≤ 2 := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have hle : (n : ℝ) ^ 2 / (4 * (Q : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (n : ℝ) ^ 2 ≤ 2 * (Q : ℝ) := by exact_mod_cast hQn
    linarith
  exact (mdsOverlapBound_le_inv_one_sub hQ hkt (by norm_num) (by norm_num) hle).trans (by norm_num)

/-- Helper: positivity of `mdsAgreeCount C a w` is equivalent to Hamming distance `≤ |ι| - a`. -/
private theorem mdsAgreeCount_pos_iff [DecidableEq F] (C : Submodule F (ι → F)) {a : ℕ}
    (ha : a ≤ Fintype.card ι) (w : ι → F) :
    0 < mdsAgreeCount C a w ↔ ∃ v ∈ C, hammingDist w v ≤ Fintype.card ι - a := by
  classical
  simp only [mdsAgreeCount, Finset.card_pos]
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨hSa, ⟨v, hvC, hSv⟩⟩ := mem_filter.1 hS
    have hsub : S ⊆ univ.filter fun i : ι => w i = v i := fun i hi =>
      mem_filter.2 ⟨mem_univ _, (congrFun hSv ⟨i, hi⟩).symm⟩
    have htot := card_filter_eq_add_hammingDist w v
    have hle := Finset.card_le_card hsub
    rw [(mem_powersetCard.1 hSa).2] at hle
    exact ⟨v, hvC, by omega⟩
  · rintro ⟨v, hvC, hdist⟩
    have htot := card_filter_eq_add_hammingDist w v
    obtain ⟨S, hSsub, hScard⟩ :=
      Finset.exists_subset_card_eq (by omega : a ≤ #{i : ι | w i = v i})
    exact ⟨S, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hScard⟩,
      ⟨v, hvC, funext fun i => (mem_filter.1 (hSsub i.property)).2.symm⟩⟩⟩

/-- **Paley–Zygmund Uniform-Word Close-Fraction Lower Bound:**
for any `[n, k]_Q` MDS code and `1 ≤ t ≤ n - k`, the fraction `π` of words `w ∈ F^ι` within Hamming
distance `n - (k + t)` of `C` strictly exceeds `μ / (μ + B_{n, t, Q})` [PaleyZygmund1932]. -/
theorem mds_close_fraction_gt [Fintype F] [DecidableEq F] {C : Submodule F (ι → F)} {k t : ℕ}
    (hMDS : IsMDSCode C k) (ht1 : 1 ≤ t) (htn : k + t ≤ Fintype.card ι) :
    let Q := Fintype.card F
    let n := Fintype.card ι
    let μ : ℝ := (n.choose (k + t) : ℝ) / (Q : ℝ) ^ t
    μ / (μ + mdsOverlapBound n k t Q) <
      (Nat.card {w : ι → F // ∃ v ∈ C, hammingDist w v ≤ n - (k + t)} : ℝ) / (Q : ℝ) ^ n := by
  classical
  intro Q n μ
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 Fintype.card_pos
  have hμ_pos : 0 < μ := div_pos (Nat.cast_pos.2 (Nat.choose_pos htn)) (by positivity)
  have hB_pos : 0 < mdsOverlapBound n k t Q :=
    lt_of_lt_of_le zero_lt_one (one_le_mdsOverlapBound n k t Q ht1)
  let Close : Finset (ι → F) := univ.filter fun w => ∃ v ∈ C, hammingDist w v ≤ n - (k + t)
  have hsum1 : ∑ w ∈ Close, (mdsAgreeCount C (k + t) w : ℝ) = μ * (Q : ℝ) ^ n := by
    have hsplit : ∑ w : ι → F, (mdsAgreeCount C (k + t) w : ℝ) =
        ∑ w ∈ Close, (mdsAgreeCount C (k + t) w : ℝ) := by
      rw [← Finset.sum_subset (subset_univ Close)]
      intro w _ hnot
      have h0 : mdsAgreeCount C (k + t) w = 0 := Nat.eq_zero_of_not_pos fun hp =>
        hnot (mem_filter.2 ⟨mem_univ _, (mdsAgreeCount_pos_iff C htn w).1 hp⟩)
      simp [h0]
    rw [← hsplit, ← Nat.cast_sum, mds_first_moment hMDS htn, Nat.cast_mul, Nat.cast_pow]
    simp only [μ, div_mul_eq_mul_div, eq_div_iff (by positivity : (Q : ℝ) ^ t ≠ 0)]
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : t ≤ n)]
  have hsum2 : ∑ w ∈ Close, (mdsAgreeCount C (k + t) w : ℝ) ^ 2 ≤
      ∑ w : ι → F, (mdsAgreeCount C (k + t) w : ℝ) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun w => sq_nonneg _
  have hcs : (∑ w ∈ Close, (mdsAgreeCount C (k + t) w : ℝ)) ^ 2 ≤
      (Close.card : ℝ) * ∑ w ∈ Close, (mdsAgreeCount C (k + t) w : ℝ) ^ 2 := by
    by_cases hE : Close = ∅
    · simp [hE]
    · let f : (ι → F) → ℝ := fun w => mdsAgreeCount C (k + t) w
      have hnn : (0 : ℝ) ≤ ∑ x ∈ Close, ((Close.card : ℝ) * f x - ∑ y ∈ Close, f y) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ x ∈ Close, ((Close.card : ℝ) * f x - ∑ y ∈ Close, f y) ^ 2 =
          (Close.card : ℝ) *
            ((Close.card : ℝ) * ∑ x ∈ Close, f x ^ 2 - (∑ x ∈ Close, f x) ^ 2) := by
        simp only [sub_sq, mul_pow, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
        ring
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right (hexp ▸ hnn)
        (Nat.cast_pos.2 (Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hE))))
  rw [hsum1] at hcs
  have hsum2_lt : ∑ w ∈ Close, (mdsAgreeCount C (k + t) w : ℝ) ^ 2 <
      (μ ^ 2 + μ * mdsOverlapBound n k t Q) * (Q : ℝ) ^ n := by
    have hvar := mds_second_moment_lt hMDS ht1 htn
    dsimp only at hvar
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (Q : ℝ) ^ n)).1 hvar
    linarith
  have hClose_pos : (0 : ℝ) < Close.card := by
    by_contra h0; push Not at h0
    rw [le_antisymm h0 (Nat.cast_nonneg _), zero_mul] at hcs
    linarith [show 0 < (μ * (Q : ℝ) ^ n) ^ 2 by positivity]
  have hmul_lt := hcs.trans_lt (mul_lt_mul_of_pos_left hsum2_lt hClose_pos)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hfac : (μ * (Q : ℝ) ^ n) ^ 2 = μ * (Q : ℝ) ^ n * (μ * (Q : ℝ) ^ n) := by ring
  have hfac2 : (Close.card : ℝ) * ((μ ^ 2 + μ * mdsOverlapBound n k t Q) * (Q : ℝ) ^ n) =
      μ * (Q : ℝ) ^ n * ((Close.card : ℝ) * (μ + mdsOverlapBound n k t Q)) := by ring
  rw [hfac, hfac2] at hmul_lt
  linarith [lt_of_mul_lt_mul_left hmul_lt (by positivity : (0 : ℝ) ≤ μ * (Q : ℝ) ^ n)]

end MDSMoments

/-! ### Universal MDS Proximity-Gap Lower Bounds and Exact Capacity Threshold -/

section MDSBreakdown

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]

/-- Helper: exact average of close-scalar counts over all affine pairs `(u₀, u₁) ∈ (F^ι)^2`. -/
private theorem sum_line_close_eq [DecidableEq ι] (C : Submodule F (ι → F)) (d : ℕ) :
    ∑ p : (ι → F) × (ι → F),
      Nat.card {z : F // ∃ v ∈ C, hammingDist (fun i => p.1 i + z * p.2 i) v ≤ d} =
      Fintype.card F ^ (Fintype.card ι + 1) *
        Nat.card {w : ι → F // ∃ v ∈ C, hammingDist w v ≤ d} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hswap : ∑ p : (ι → F) × (ι → F),
      #{z : F | ∃ v ∈ C, hammingDist (fun i => p.1 i + z * p.2 i) v ≤ d} =
      ∑ z : F, ∑ p : (ι → F) × (ι → F),
        if ∃ v ∈ C, hammingDist (fun i => p.1 i + z * p.2 i) v ≤ d then 1 else 0 := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
  rw [hswap]
  have hfix : ∀ z : F,
      (∑ p : (ι → F) × (ι → F),
        if ∃ v ∈ C, hammingDist (fun i => p.1 i + z * p.2 i) v ≤ d then 1 else 0) =
      Fintype.card F ^ Fintype.card ι * #{w : ι → F | ∃ v ∈ C, hammingDist w v ≤ d} := fun z => by
    let e : (ι → F) × (ι → F) ≃ (ι → F) × (ι → F) :=
      { toFun := fun p => (fun i => p.1 i + z * p.2 i, p.2)
        invFun := fun q => (fun i => q.1 i - z * q.2 i, q.2)
        left_inv := fun ⟨u₀, u₁⟩ => Prod.ext (funext fun i => by ring) rfl
        right_inv := fun ⟨w, u₁⟩ => Prod.ext (funext fun i => by ring) rfl }
    rw [Fintype.sum_equiv e
      (fun p => if ∃ v ∈ C, hammingDist (fun i => p.1 i + z * p.2 i) v ≤ d then 1 else 0)
      (fun q => if ∃ v ∈ C, hammingDist q.1 v ≤ d then 1 else 0)
      (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_const, card_univ, Fintype.card_fun, smul_eq_mul, ← Finset.sum_filter,
      mul_one]
  rw [Finset.sum_congr rfl fun z _ => hfix z, Finset.sum_const, card_univ, smul_eq_mul,
    ← mul_assoc, pow_succ']

omit [DecidableEq F] in
/-- Helper: union bound on pairs `(u₀, u₁) ∈ (F^ι)^2` violating `CA_C(u₀, u₁) ≤ k + s - 1`. -/
private theorem card_pairs_ca_ge_le [DecidableEq ι] {C : Submodule F (ι → F)} {k s : ℕ}
    (hMDS : IsMDSCode C k) (hs : k + s ≤ Fintype.card ι)
    [DecidablePred fun p : (ι → F) × (ι → F) =>
      ¬IsCorrelatedAgreeLe (C : Set (ι → F)) p.1 p.2 (k + s - 1)] :
    #{p : (ι → F) × (ι → F) | ¬IsCorrelatedAgreeLe (C : Set (ι → F)) p.1 p.2 (k + s - 1)} ≤
      (Fintype.card ι).choose (k + s) * Fintype.card F ^ (2 * (Fintype.card ι - s)) := by
  classical
  have hsub : (univ.filter fun p : (ι → F) × (ι → F) =>
        ¬IsCorrelatedAgreeLe (C : Set (ι → F)) p.1 p.2 (k + s - 1)) ⊆
      ((univ : Finset ι).powersetCard (k + s)).biUnion fun S =>
        (univ.filter fun u₀ : ι → F => restrictMap S u₀ ∈ restrictCode C S) ×ˢ
        (univ.filter fun u₁ : ι → F => restrictMap S u₁ ∈ restrictCode C S) := by
    intro ⟨u₀, u₁⟩ hp
    have hnot := (mem_filter.1 hp).2
    unfold IsCorrelatedAgreeLe at hnot; push Not at hnot
    obtain ⟨T, v₀, v₁, hv₀, hv₁, hT, hcard⟩ := hnot
    obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq (by omega : k + s ≤ T.card)
    refine mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, hScard⟩, mem_product.2 ⟨
      mem_filter.2 ⟨mem_univ _, ⟨v₀, hv₀, funext fun i => (hT i.val (hST i.property)).1.symm⟩⟩,
      mem_filter.2 ⟨mem_univ _, ⟨v₁, hv₁, funext fun i => (hT i.val (hST i.property)).2.symm⟩⟩⟩⟩
  calc #{p : (ι → F) × (ι → F) | ¬IsCorrelatedAgreeLe (C : Set (ι → F)) p.1 p.2 (k + s - 1)}
      ≤ ∑ S ∈ (univ : Finset ι).powersetCard (k + s),
          ((univ.filter fun u₀ : ι → F => restrictMap S u₀ ∈ restrictCode C S) ×ˢ
           (univ.filter fun u₁ : ι → F => restrictMap S u₁ ∈ restrictCode C S)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ _S ∈ (univ : Finset ι).powersetCard (k + s),
          Fintype.card F ^ (2 * (Fintype.card ι - s)) :=
        Finset.sum_congr rfl fun S hS => by
          have hSc := (mem_powersetCard.1 hS).2
          rw [Finset.card_product, card_filter_restrictMap_mem,
            mds_finrank_restrict_of_ge hMDS (by omega), hSc,
            show k + (Fintype.card ι - (k + s)) = Fintype.card ι - s by omega, ← pow_add, two_mul]
    _ = (Fintype.card ι).choose (k + s) * Fintype.card F ^ (2 * (Fintype.card ι - s)) := by
        rw [Finset.sum_const, Finset.card_powersetCard, card_univ, smul_eq_mul]

/-- Helper: algebraic contradiction step for the MDS line-averaging lower bound. -/
private theorem mds_avg_contradiction {c n Q : ℕ} (hc : 1 ≤ c) (hQ : 0 < Q)
    {α β G B S_G S_B T : ℝ} (hβ_le : β ≤ 1)
    (hBad_le : (c : ℝ) * B ≤ (Q : ℝ) ^ (2 * n)) (hGood_eq : G + B = (Q : ℝ) ^ (2 * n))
    (hGood_sum : S_G ≤ (β * (Q : ℝ)) * G) (hBad_sum : S_B ≤ (Q : ℝ) * B)
    (htot : S_G + S_B = (Q : ℝ) ^ (n + 1) * T)
    (hpi : α < T / (Q : ℝ) ^ n) (hbal : (c : ℝ) * β + (1 - β) ≤ (c : ℝ) * α) : False := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have hpi_mul : α * (Q : ℝ) ^ (2 * n + 1) < (Q : ℝ) ^ (n + 1) * T := by
    have h1 := (lt_div_iff₀ (pow_pos hQpos n)).1 hpi
    calc α * (Q : ℝ) ^ (2 * n + 1)
        = (Q : ℝ) ^ (n + 1) * (α * (Q : ℝ) ^ n) := by
          rw [show 2 * n + 1 = (n + 1) + n by omega, pow_add]
          ring
      _ < (Q : ℝ) ^ (n + 1) * T := mul_lt_mul_of_pos_left h1 (pow_pos hQpos (n + 1))
  have hpow2 : (Q : ℝ) ^ (2 * n + 1) = (Q : ℝ) * (Q : ℝ) ^ (2 * n) := by rw [pow_succ']
  have hcomb : (β * Q) * G + (Q : ℝ) * B = β * (Q : ℝ) ^ (2 * n + 1) + (1 - β) * (Q : ℝ) * B := by
    rw [hpow2, ← hGood_eq]; ring
  have h1 : (c : ℝ) * ((1 - β) * (Q : ℝ) * B) ≤ (1 - β) * (Q : ℝ) ^ (2 * n + 1) := by
    rw [hpow2]
    calc (c : ℝ) * ((1 - β) * (Q : ℝ) * B) = (1 - β) * (Q : ℝ) * ((c : ℝ) * B) := by ring
      _ ≤ (1 - β) * (Q : ℝ) * (Q : ℝ) ^ (2 * n) :=
          mul_le_mul_of_nonneg_left hBad_le (mul_nonneg (sub_nonneg.2 hβ_le) hQpos.le)
      _ = (1 - β) * ((Q : ℝ) * (Q : ℝ) ^ (2 * n)) := by ring
  have h2 := mul_le_mul_of_nonneg_right hbal (show (0 : ℝ) ≤ (Q : ℝ) ^ (2 * n + 1) by positivity)
  have hstrict := mul_lt_mul_of_pos_left hpi_mul hcpos
  have hle := mul_le_mul_of_nonneg_left (by linarith : (Q : ℝ) ^ (n + 1) * T ≤ (β * Q) * G + Q * B)
    hcpos.le
  rw [hcomb, mul_add] at hle
  have h3 : (c : ℝ) * (α * (Q : ℝ) ^ (2 * n + 1)) = (c : ℝ) * α * (Q : ℝ) ^ (2 * n + 1) := by ring
  have h4 : (c : ℝ) * (β * (Q : ℝ) ^ (2 * n + 1)) + (1 - β) * (Q : ℝ) ^ (2 * n + 1) =
      ((c : ℝ) * β + (1 - β)) * (Q : ℝ) ^ (2 * n + 1) := by ring
  linarith

/-- Helper: shared averaging step extracting a low-correlated-agreement line `(u₀, u₁)` with strict
close-scalar fraction `> β` from a close-word fraction `> α` and `c * |Bad| ≤ Q^(2n)`. -/
private theorem mds_exists_good_line_of_avg {C : Submodule F (ι → F)} {k s t c : ℕ}
    (hMDS : IsMDSCode C k) (hsn : k + s ≤ Fintype.card ι) (hc : 1 ≤ c)
    (hBad : c * (Fintype.card ι).choose (k + s) ≤ Fintype.card F ^ (2 * s))
    {α β : ℝ} (hβ_le : β ≤ 1)
    (hpi : α < (Nat.card {w : ι → F // ∃ v ∈ C,
      hammingDist w v ≤ Fintype.card ι - (k + t)} : ℝ) / (Fintype.card F : ℝ) ^ Fintype.card ι)
    (hbal : (c : ℝ) * β + (1 - β) ≤ (c : ℝ) * α) :
    ∃ u₀ u₁ : ι → F,
      IsCorrelatedAgreeLe (C : Set (ι → F)) u₀ u₁ (k + s - 1) ∧
      β < (Nat.card {z : F // ∃ v ∈ C,
        hammingDist (fun i => u₀ i + z * u₁ i) v ≤ Fintype.card ι - (k + t)} : ℝ) /
        (Fintype.card F : ℝ) := by
  classical
  set n := Fintype.card ι; set Q := Fintype.card F
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 Fintype.card_pos
  let Bad : Finset ((ι → F) × (ι → F)) :=
    univ.filter fun p => ¬IsCorrelatedAgreeLe (C : Set (ι → F)) p.1 p.2 (k + s - 1)
  let Good : Finset ((ι → F) × (ι → F)) :=
    univ.filter fun p => IsCorrelatedAgreeLe (C : Set (ι → F)) p.1 p.2 (k + s - 1)
  have hBad_le : (c : ℝ) * (Bad.card : ℝ) ≤ (Q : ℝ) ^ (2 * n) := by
    have h1 : Bad.card ≤ n.choose (k + s) * Q ^ (2 * (n - s)) := card_pairs_ca_ge_le hMDS hsn
    have h2 : c * Bad.card ≤ Q ^ (2 * n) := calc c * Bad.card
        ≤ c * (n.choose (k + s) * Q ^ (2 * (n - s))) := Nat.mul_le_mul_left c h1
      _ = (c * n.choose (k + s)) * Q ^ (2 * (n - s)) := (mul_assoc _ _ _).symm
      _ ≤ Q ^ (2 * s) * Q ^ (2 * (n - s)) := Nat.mul_le_mul_right _ hBad
      _ = Q ^ (2 * n) := by rw [← pow_add, show 2 * s + 2 * (n - s) = 2 * n by omega]
    exact_mod_cast h2
  have hGood_eq : (Good.card : ℝ) + (Bad.card : ℝ) = (Q : ℝ) ^ (2 * n) := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset ((ι → F) × (ι → F))))
      (fun p => IsCorrelatedAgreeLe (C : Set (ι → F)) p.1 p.2 (k + s - 1))
    rw [card_univ, Fintype.card_prod, Fintype.card_fun, ← pow_add, ← two_mul] at h
    exact_mod_cast h
  by_contra hall; push Not at hall
  have hGood_sum : ∑ p ∈ Good,
      (Nat.card {z : F // ∃ v ∈ C, hammingDist (fun i => p.1 i + z * p.2 i) v ≤ n - (k + t)} : ℝ) ≤
      (β * Q) * Good.card := by
    calc ∑ p ∈ Good, _
        ≤ ∑ _p ∈ Good, (β * Q) := Finset.sum_le_sum fun p hp => by
            have hle := hall p.1 p.2 (mem_filter.1 hp).2; rwa [div_le_iff₀ hQpos] at hle
      _ = (β * Q) * Good.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hBad_sum : ∑ p ∈ Bad,
      (Nat.card {z : F // ∃ v ∈ C, hammingDist (fun i => p.1 i + z * p.2 i) v ≤ n - (k + t)} : ℝ) ≤
      (Q : ℝ) * Bad.card := by
    calc ∑ p ∈ Bad, _
        ≤ ∑ _p ∈ Bad, (Q : ℝ) := Finset.sum_le_sum fun _ _ => by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            exact_mod_cast (Finset.card_le_univ _)
      _ = (Q : ℝ) * Bad.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have htot : (∑ p ∈ Good,
      (Nat.card {z : F // ∃ v ∈ C, hammingDist (fun i => p.1 i + z * p.2 i) v ≤ n - (k + t)} : ℝ)) +
      (∑ p ∈ Bad,
      (Nat.card {z : F // ∃ v ∈ C, hammingDist (fun i => p.1 i + z * p.2 i) v ≤ n - (k + t)} : ℝ)) =
      (Q : ℝ) ^ (n + 1) *
        (Nat.card {w : ι → F // ∃ v ∈ C, hammingDist w v ≤ n - (k + t)} : ℝ) := by
    dsimp only [Good, Bad]
    rw [Finset.sum_filter_add_sum_filter_not, ← Nat.cast_sum, sum_line_close_eq, Nat.cast_mul,
      Nat.cast_pow]
  exact mds_avg_contradiction hc Fintype.card_pos hβ_le hBad_le hGood_eq hGood_sum hBad_sum htot
    hpi hbal

/-- **Universal MDS Proximity-Gap Lower Bound:**
whenever `2 √C(n, k + t) ≤ Q^t ≤ C(n, k + t) / (4 B_{n, t, Q})`, there exists an affine line
`(u₀, u₁)` with correlated agreement `≤ k + t - 1` whose close-scalar fraction strictly exceeds
`11 / 15`. -/
theorem mds_proximityGap_lower_bound {C : Submodule F (ι → F)} {k t : ℕ}
    (hMDS : IsMDSCode C k) (ht1 : 1 ≤ t) (htn : k + t ≤ Fintype.card ι)
    (hQlo : 4 * (Fintype.card ι).choose (k + t) ≤ Fintype.card F ^ (2 * t))
    (hQhi : 4 * mdsOverlapBound (Fintype.card ι) k t (Fintype.card F) *
      (Fintype.card F : ℝ) ^ t ≤ ((Fintype.card ι).choose (k + t) : ℝ)) :
    ∃ u₀ u₁ : ι → F,
      IsCorrelatedAgreeLe (C : Set (ι → F)) u₀ u₁ (k + t - 1) ∧
      (11 : ℝ) / 15 <
        (Nat.card {z : F // ∃ v ∈ C,
          hammingDist (fun i => u₀ i + z * u₁ i) v ≤ Fintype.card ι - (k + t)} : ℝ) /
          (Fintype.card F : ℝ) := by
  set n := Fintype.card ι; set Q := Fintype.card F
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 Fintype.card_pos
  have hpi : (4 : ℝ) / 5 <
      (Nat.card {w : ι → F // ∃ v ∈ C, hammingDist w v ≤ n - (k + t)} : ℝ) / (Q : ℝ) ^ n := by
    have hgt := mds_close_fraction_gt hMDS ht1 htn
    dsimp only at hgt
    set μ : ℝ := (n.choose (k + t) : ℝ) / (Q : ℝ) ^ t
    set B : ℝ := mdsOverlapBound n k t Q
    have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (one_le_mdsOverlapBound n k t Q ht1)
    have h4B : 4 * B ≤ μ := (le_div_iff₀ (by positivity)).2 hQhi
    have h45 : (4 : ℝ) / 5 ≤ μ / (μ + B) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    exact h45.trans_lt hgt
  exact mds_exists_good_line_of_avg (β := (11 : ℝ) / 15) hMDS htn (by norm_num) hQlo
    (by norm_num) hpi (by norm_num)

/-- **Exact Capacity MDS Field-Size Threshold (`a = k + 1`):**
whenever `3 * C(n, k + 1) ≤ Q^2` and `2 * Q ≤ C(n, k + 1)`, every `[n, k]_Q` MDS code admits an
affine line `(u₀, u₁)` with correlated agreement `≤ k` whose close-scalar fraction at capacity
`δ = 1 - (k + 1)/n` is at least `1 / 2`. -/
theorem mds_capacity_threshold_lower_bound {C : Submodule F (ι → F)} {k : ℕ}
    (hMDS : IsMDSCode C k) (hk1 : k + 1 ≤ Fintype.card ι)
    (hQlo : 3 * (Fintype.card ι).choose (k + 1) ≤ Fintype.card F ^ 2)
    (hQhi : 2 * Fintype.card F ≤ (Fintype.card ι).choose (k + 1)) :
    ∃ u₀ u₁ : ι → F,
      IsCorrelatedAgreeLe (C : Set (ι → F)) u₀ u₁ k ∧
      (1 : ℝ) / 2 ≤
        (Nat.card {z : F // ∃ v ∈ C,
          hammingDist (fun i => u₀ i + z * u₁ i) v ≤ Fintype.card ι - (k + 1)} : ℝ) /
          (Fintype.card F : ℝ) := by
  set n := Fintype.card ι; set Q := Fintype.card F
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 Fintype.card_pos
  have hpi : (2 : ℝ) / 3 <
      (Nat.card {w : ι → F // ∃ v ∈ C, hammingDist w v ≤ n - (k + 1)} : ℝ) / (Q : ℝ) ^ n := by
    have hgt := mds_close_fraction_gt hMDS le_rfl hk1
    dsimp only at hgt
    rw [mdsOverlapBound_one, pow_one] at hgt
    have hμ2 : (2 : ℝ) ≤ (n.choose (k + 1) : ℝ) / (Q : ℝ) :=
      (le_div_iff₀ hQpos).2 (by exact_mod_cast hQhi)
    have h23 : (2 : ℝ) / 3 ≤ ((n.choose (k + 1) : ℝ) / Q) / ((n.choose (k + 1) : ℝ) / Q + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    exact h23.trans_lt hgt
  obtain ⟨u₀, u₁, hca, hlt⟩ :=
    mds_exists_good_line_of_avg (s := 1) (t := 1) (β := (1 : ℝ) / 2) hMDS hk1 (by norm_num) hQlo
      (by norm_num) hpi (by norm_num)
  exact ⟨u₀, u₁, by simpa using hca, hlt.le⟩

/-- Helper: exact sum of close-scalar counts over directions `u₁ ∈ F^ι` for a fixed far `u₀`. -/
private theorem sum_fixed_base_close_eq [DecidableEq ι] (C : Submodule F (ι → F)) (d : ℕ)
    (u₀ : ι → F) (hfar : ∀ v ∈ C, d < hammingDist u₀ v) :
    ∑ u₁ : ι → F, Nat.card {z : F // ∃ v ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) v ≤ d} =
      (Fintype.card F - 1) * Nat.card {w : ι → F // ∃ v ∈ C, hammingDist w v ≤ d} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hswap : ∑ u₁ : ι → F, #{z : F | ∃ v ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) v ≤ d} =
      ∑ z ∈ (univ : Finset F).erase 0, ∑ u₁ : ι → F,
        if ∃ v ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) v ≤ d then 1 else 0 := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F))]
    have hzero : ∑ u₁ : ι → F,
        (if ∃ v ∈ C, hammingDist (fun i => u₀ i + 0 * u₁ i) v ≤ d then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u₁ _ => ite_eq_right fun ⟨v, hvC, hd⟩ =>
        absurd (by simpa using hd : hammingDist u₀ v ≤ d) (not_le.2 (hfar v hvC))
    rw [hzero, zero_add]
  rw [hswap]
  have hfix : ∀ z ∈ (univ : Finset F).erase 0,
      (∑ u₁ : ι → F,
        if ∃ v ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) v ≤ d then 1 else 0) =
      #{w : ι → F | ∃ v ∈ C, hammingDist w v ≤ d} := fun z hz => by
    have hz0 : z ≠ 0 := Finset.ne_of_mem_erase hz
    let e : (ι → F) ≃ (ι → F) :=
      { toFun := fun u₁ i => u₀ i + z * u₁ i
        invFun := fun w i => z⁻¹ * (w i - u₀ i)
        left_inv := fun u₁ => funext fun i => by field_simp [hz0]; ring
        right_inv := fun w => funext fun i => by field_simp [hz0]; ring }
    rw [Fintype.sum_equiv e
      (fun u₁ => if ∃ v ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) v ≤ d then 1 else 0)
      (fun w => if ∃ v ∈ C, hammingDist w v ≤ d then 1 else 0)
      (fun _ => rfl), ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hfix, Finset.sum_const, card_erase_of_mem (mem_univ _), card_univ,
    smul_eq_mul]

/-- **Fixed-Far-Basepoint MDS Lower Bound:**
given any `u₀ : ι → F` strictly farther than `n - (k + t)` from `C` (e.g. `X^k` for Reed–Solomon),
there exists `u₁` with `CA_C(u₀, u₁) ≤ k + t - 1` and
`(1 - 1 / Q) * μ / (μ + B_{n, t, Q}) < close_frac ≤ 1 - 1 / Q`. -/
theorem mds_proximityGap_lower_bound_of_far {C : Submodule F (ι → F)} {k t : ℕ}
    (hMDS : IsMDSCode C k) (ht1 : 1 ≤ t) (htn : k + t ≤ Fintype.card ι)
    (u₀ : ι → F) (hfar : ∀ v ∈ C, Fintype.card ι - (k + t) < hammingDist u₀ v) :
    let n := Fintype.card ι
    let Q := Fintype.card F
    let μ : ℝ := (n.choose (k + t) : ℝ) / (Q : ℝ) ^ t
    ∃ u₁ : ι → F,
      IsCorrelatedAgreeLe (C : Set (ι → F)) u₀ u₁ (k + t - 1) ∧
      (1 - 1 / (Q : ℝ)) * (μ / (μ + mdsOverlapBound n k t Q)) <
        (Nat.card {z : F // ∃ v ∈ C,
          hammingDist (fun i => u₀ i + z * u₁ i) v ≤ n - (k + t)} : ℝ) / (Q : ℝ) ∧
      (Nat.card {z : F // ∃ v ∈ C,
          hammingDist (fun i => u₀ i + z * u₁ i) v ≤ n - (k + t)} : ℝ) / (Q : ℝ) ≤
        1 - 1 / (Q : ℝ) := by
  classical
  intro n Q μ
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 Fintype.card_pos
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hca_all : ∀ u₁ : ι → F, IsCorrelatedAgreeLe (C : Set (ι → F)) u₀ u₁ (k + t - 1) := by
    intro u₁ T v₀ _ hv₀ _ hT
    have hsub : T ⊆ univ.filter fun i : ι => u₀ i = v₀ i := fun i hi =>
      mem_filter.2 ⟨mem_univ _, (hT i hi).1⟩
    have htot := card_filter_eq_add_hammingDist u₀ v₀
    have hle := Finset.card_le_card hsub
    have hd := hfar v₀ hv₀; omega
  have hle_all : ∀ u₁ : ι → F,
      (Nat.card {z : F // ∃ v ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) v ≤ n - (k + t)} : ℝ) /
        (Q : ℝ) ≤ 1 - 1 / (Q : ℝ) := fun u₁ => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h0 : (0 : F) ∉ univ.filter fun z : F =>
        ∃ v ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) v ≤ n - (k + t) := fun hm => by
      obtain ⟨v, hvC, hd⟩ := (mem_filter.1 hm).2
      exact absurd (by simpa using hd : hammingDist u₀ v ≤ n - (k + t)) (not_le.2 (hfar v hvC))
    have hcard : #{z : F | ∃ v ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) v ≤ n - (k + t)} ≤
        Q - 1 := (Finset.card_le_card (Finset.subset_erase.2 ⟨subset_univ _, h0⟩)).trans
      (by rw [card_erase_of_mem (mem_univ _), card_univ])
    rw [show (1 : ℝ) - 1 / (Q : ℝ) = ((Q - 1 : ℕ) : ℝ) / (Q : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one, sub_div, div_self hQpos.ne']]
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 hcard) hQpos.le
  by_contra hall; push Not at hall
  have hle_sum : (∑ u₁ : ι → F,
      (Nat.card {z : F // ∃ v ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) v ≤ n - (k + t)} : ℝ)) ≤
      (Q : ℝ) ^ n * ((Q : ℝ) * ((1 - 1 / (Q : ℝ)) * (μ / (μ + mdsOverlapBound n k t Q)))) := by
    calc ∑ u₁ : ι → F, _
        ≤ ∑ _u₁ : ι → F, ((Q : ℝ) * ((1 - 1 / (Q : ℝ)) * (μ / (μ + mdsOverlapBound n k t Q)))) :=
          Finset.sum_le_sum fun u₁ _ => by
            have hnot : ¬((1 - 1 / (Q : ℝ)) * (μ / (μ + mdsOverlapBound n k t Q)) <
                (Nat.card {z : F // ∃ v ∈ C,
                  hammingDist (fun i => u₀ i + z * u₁ i) v ≤ n - (k + t)} : ℝ) / (Q : ℝ)) :=
              fun hgt => absurd (hle_all u₁) (not_le.2 (hall u₁ (hca_all u₁) hgt))
            rw [not_lt, div_le_iff₀ hQpos] at hnot
            linarith
      _ = _ := by rw [Finset.sum_const, card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]
  have hgt := mds_close_fraction_gt hMDS ht1 htn
  dsimp only at hgt
  rw [← Nat.cast_sum, sum_fixed_base_close_eq C _ u₀ hfar, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one] at hle_sum
  have hQ1pos : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
    linarith
  have hsimp : (Q : ℝ) * (1 - 1 / (Q : ℝ)) = (Q : ℝ) - 1 := by
    rw [mul_sub, mul_one, mul_one_div_cancel hQpos.ne']
  have h1 := (lt_div_iff₀ (pow_pos hQpos n)).1 hgt
  have hmul := mul_lt_mul_of_pos_left h1 hQ1pos
  have hrhs : (Q : ℝ) ^ n * ((Q : ℝ) * ((1 - 1 / (Q : ℝ)) * (μ / (μ + mdsOverlapBound n k t Q)))) =
      ((Q : ℝ) - 1) * (μ / (μ + mdsOverlapBound n k t Q) * (Q : ℝ) ^ n) := by
    rw [← mul_assoc (Q : ℝ), hsimp]
    ring
  linarith

/-- Helper: downward binomial ratio `C(n, k + s₀) ≤ n ^ (t - s₀) * C(n, k + t)`. -/
private theorem choose_le_pow_mul_choose {n k s₀ t : ℕ} (hs : s₀ ≤ t) (htn : k + t ≤ n) :
    n.choose (k + s₀) ≤ n ^ (t - s₀) * n.choose (k + t) := by
  have hstep : ∀ d : ℕ, k + d + 1 ≤ n → n.choose (k + d) ≤ n * n.choose (k + d + 1) := by
    intro d hd
    have h2 : n.choose (k + d) * (n - (k + d)) = n.choose (k + d + 1) * (k + d + 1) := by
      simpa [mul_comm] using (Nat.choose_succ_right_eq n (k + d)).symm
    calc n.choose (k + d) ≤ n.choose (k + d) * (n - (k + d)) := Nat.le_mul_of_pos_right _ (by omega)
      _ = n.choose (k + d + 1) * (k + d + 1) := h2
      _ ≤ n.choose (k + d + 1) * n := Nat.mul_le_mul_left _ hd
      _ = n * n.choose (k + d + 1) := mul_comm _ _
  suffices ∀ r : ℕ, k + s₀ + r ≤ n → n.choose (k + s₀) ≤ n ^ r * n.choose (k + s₀ + r) by
    simpa [show k + s₀ + (t - s₀) = k + t by omega] using this (t - s₀) (by omega)
  intro r; induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    calc n.choose (k + s₀) ≤ n ^ r * n.choose (k + s₀ + r) := ih (by omega)
      _ ≤ n ^ r * (n * n.choose (k + s₀ + r + 1)) :=
          Nat.mul_le_mul_left _ (by simpa [Nat.add_assoc] using hstep (s₀ + r) (by omega))
      _ = n ^ (r + 1) * n.choose (k + s₀ + (r + 1)) := by rw [pow_succ, ← mul_assoc, Nat.add_assoc]

/-- **Polynomial-Field MDS Breakdown Near Capacity:**
for any `[n, k]_Q` MDS code with `3 ≤ n`, `Q ≥ n^3`, and maximal `t ≥ 7` satisfying
`2 * Q^t ≤ C(n, k + t)` and `C(n, k + t + 1) < 2 * Q^(t + 1)`, setting `s₀ := 2 * t / 3 + 2 < t`
yields an affine line `(u₀, u₁)` with correlated agreement `< k + s₀` and close-scalar fraction
at least `1 / 4` at distance `1 - (k + t)/n`. -/
theorem mds_polyField_breakdown {C : Submodule F (ι → F)} {k t : ℕ}
    (hMDS : IsMDSCode C k) (hn3 : 3 ≤ Fintype.card ι) (hQ3 : Fintype.card ι ^ 3 ≤ Fintype.card F)
    (ht7 : 7 ≤ t) (htn : k + t + 1 ≤ Fintype.card ι)
    (hμ_ge : 2 * Fintype.card F ^ t ≤ (Fintype.card ι).choose (k + t))
    (hμ_max : (Fintype.card ι).choose (k + t + 1) < 2 * Fintype.card F ^ (t + 1)) :
    let n := Fintype.card ι
    let s₀ := 2 * t / 3 + 2
    s₀ < t ∧
    ∃ u₀ u₁ : ι → F,
      IsCorrelatedAgreeLe (C : Set (ι → F)) u₀ u₁ (k + s₀ - 1) ∧
      (1 : ℝ) / 4 ≤
        (Nat.card {z : F // ∃ v ∈ C,
          hammingDist (fun i => u₀ i + z * u₁ i) v ≤ n - (k + t)} : ℝ) /
          (Fintype.card F : ℝ) := by
  intro n s₀
  set Q := Fintype.card F
  have hs₀_lt : s₀ < t := by dsimp only [s₀]; omega
  refine ⟨hs₀_lt, ?_⟩
  have hQn2 : n ^ 2 ≤ 2 * Q := by
    have h23 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by dsimp only [n]; omega) (by norm_num)
    exact h23.trans (hQ3.trans (Nat.le_mul_of_pos_left Q (by norm_num)))
  have hpi : (1 : ℝ) / 2 <
      (Nat.card {w : ι → F // ∃ v ∈ C, hammingDist w v ≤ n - (k + t)} : ℝ) / (Q : ℝ) ^ n := by
    have hgt := mds_close_fraction_gt (t := t) hMDS (by omega) (by omega)
    dsimp only at hgt
    have hB2 := mdsOverlapBound_le_two (k := k) (t := t) Fintype.card_pos hQn2
      (by dsimp only [n]; omega)
    have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 Fintype.card_pos
    have hμ2 : (2 : ℝ) ≤ (n.choose (k + t) : ℝ) / (Q : ℝ) ^ t :=
      (le_div_iff₀ (by positivity)).2 (by exact_mod_cast hμ_ge)
    have hBpos : 0 < mdsOverlapBound n k t Q :=
      lt_of_lt_of_le zero_lt_one (one_le_mdsOverlapBound n k t Q (by omega))
    have h12 : (1 : ℝ) / 2 ≤ ((n.choose (k + t) : ℝ) / (Q : ℝ) ^ t) /
        ((n.choose (k + t) : ℝ) / (Q : ℝ) ^ t + mdsOverlapBound n k t Q) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    exact h12.trans_lt hgt
  have hct_le : n.choose (k + t) ≤ 2 * n * Q ^ (t + 1) := by
    have h2 : n.choose (k + t) * (n - (k + t)) = n.choose (k + t + 1) * (k + t + 1) := by
      simpa [mul_comm] using (Nat.choose_succ_right_eq n (k + t)).symm
    calc n.choose (k + t) ≤ n.choose (k + t) * (n - (k + t)) :=
          Nat.le_mul_of_pos_right _ (by dsimp only [n]; omega)
      _ = n.choose (k + t + 1) * (k + t + 1) := h2
      _ ≤ (2 * Q ^ (t + 1)) * n := Nat.mul_le_mul hμ_max.le htn
      _ = 2 * n * Q ^ (t + 1) := by ring
  have hBad_bnd : 3 * n.choose (k + s₀) ≤ Q ^ (2 * s₀) := by
    have h1 : t + 1 ≤ 2 * s₀ := by dsimp only [s₀]; omega
    have h2 : t - s₀ + 1 + 3 ≤ 3 * (2 * s₀ - (t + 1)) := by dsimp only [s₀]; omega
    have h6 : 6 ≤ n ^ 3 := (by norm_num : 6 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left hn3 3)
    calc 3 * n.choose (k + s₀)
        ≤ 3 * (n ^ (t - s₀) * (2 * n * Q ^ (t + 1))) :=
          Nat.mul_le_mul_left 3
            ((choose_le_pow_mul_choose hs₀_lt.le (by dsimp only [n]; omega)).trans
              (Nat.mul_le_mul_left _ hct_le))
      _ = 6 * n ^ (t - s₀ + 1) * Q ^ (t + 1) := by rw [pow_succ]; ring
      _ ≤ n ^ 3 * n ^ (t - s₀ + 1) * Q ^ (t + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h6)
      _ = n ^ (t - s₀ + 1 + 3) * Q ^ (t + 1) := by rw [← pow_add, add_comm 3]
      _ ≤ n ^ (3 * (2 * s₀ - (t + 1))) * Q ^ (t + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by dsimp only [n]; omega) h2)
      _ = (n ^ 3) ^ (2 * s₀ - (t + 1)) * Q ^ (t + 1) := by rw [pow_mul]
      _ ≤ Q ^ (2 * s₀ - (t + 1)) * Q ^ (t + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ3 _)
      _ = Q ^ (2 * s₀) := by rw [← pow_add, Nat.sub_add_cancel h1]
  obtain ⟨u₀, u₁, hca, hlt⟩ :=
    mds_exists_good_line_of_avg (s := s₀) (t := t) (β := (1 : ℝ) / 4) hMDS
      (by dsimp only [s₀]; omega) (by norm_num) hBad_bnd (by norm_num) hpi (by norm_num)
  exact ⟨u₀, u₁, hca, hlt.le⟩

end MDSBreakdown

end Cslib.Code.Capacity
