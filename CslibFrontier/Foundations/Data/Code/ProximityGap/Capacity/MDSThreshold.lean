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
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dual.Lemmas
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

@[local simp]
private theorem restrictMap_apply {F ι : Type*} [Field F] (S : Finset ι) (w : ι → F) (i : S) :
    restrictMap S w i = w i.val := rfl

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

/-- Helper: Hamming distance `≤ |ι| - a` is equivalent to agreement on some `a`-subset. -/
private theorem hammingDist_le_sub_iff_exists_restrictMap_eq [DecidableEq F] {a : ℕ}
    (ha : a ≤ Fintype.card ι) (w v : ι → F) :
    hammingDist w v ≤ Fintype.card ι - a ↔
      ∃ S ∈ (univ : Finset ι).powersetCard a, restrictMap S w = restrictMap S v := by
  have htot := card_filter_eq_add_hammingDist w v
  constructor
  · intro hdist
    obtain ⟨S, hSsub, hScard⟩ :=
      Finset.exists_subset_card_eq (by omega : a ≤ #{i : ι | w i = v i})
    exact ⟨S, mem_powersetCard.2 ⟨subset_univ _, hScard⟩,
      funext fun i => (mem_filter.1 (hSsub i.property)).2⟩
  · rintro ⟨S, hSa, hSv⟩
    exact (mem_powersetCard.1 hSa).2 ▸
      Cslib.ForMathlib.hammingDist_le_card_sub_of_eqOn fun i hi => congrFun hSv ⟨i, hi⟩

/-- Any `k`-dimensional linear code of minimum Hamming weight at least `n - k + 1` is MDS. -/
theorem isMDSCode_of_minDist [DecidableEq F] {C : Submodule F (ι → F)} {k : ℕ}
    (hk : k ≤ Fintype.card ι) (hdim : finrank F C = k)
    (hdist : ∀ c ∈ C, c ≠ 0 → Fintype.card ι - k + 1 ≤ hammingDist c 0) :
    IsMDSCode C k := by
  classical
  refine ⟨hk, hdim, fun S hS c₁ c₂ heq => ?_⟩
  by_contra hne
  have hle := Cslib.ForMathlib.hammingDist_le_card_sub_of_eqOn
    (s := S) (x := c₁.val - c₂.val) (y := 0)
    fun i hi => sub_eq_zero.2 (congrFun heq ⟨i, hi⟩)
  have hd :=
    hdist _ (C.sub_mem c₁.property c₂.property) (sub_ne_zero.2 fun h => hne (Subtype.ext h))
  omega

/-- Every Reed–Solomon code `reedSolomon α k` on an injective evaluation domain (`k ≤ |ι|`) is
MDS. -/
theorem isMDSCode_reedSolomon {α : ι → F} (hα : Function.Injective α) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    IsMDSCode (reedSolomon α k) k :=
  ⟨hk, finrank_reedSolomon hα hk, fun _ hS c₁ c₂ heq =>
    Subtype.ext <| eq_of_eqOn_reedSolomon hα.injOn hS c₁.property c₂.property
      fun i hi => congrFun heq ⟨i, hi⟩⟩

/-- Helper: exact dimension of `U.comap (restrictMap S)` in `ι → F`. -/
private theorem finrank_comap_restrictMap (S : Finset ι) (U : Submodule F (S → F)) :
    finrank F (U.comap (restrictMap S)) = finrank F U + (Fintype.card ι - S.card) := by
  classical
  let e : U.comap (restrictMap S) ≃ₗ[F] U × ({i : ι // i ∉ S} → F) :=
    { toFun := fun w => (⟨restrictMap S w.val, w.property⟩, fun i => w.val i.val)
      invFun := fun p => ⟨fun i => if hi : i ∈ S then p.1.val ⟨i, hi⟩ else p.2 ⟨i, hi⟩, by
        change restrictMap S _ ∈ U
        convert p.1.property
        ext i
        simp [i.property]⟩
      left_inv := fun w => Subtype.ext <| funext fun i => by by_cases hi : i ∈ S <;> simp [hi]
      right_inv := fun p =>
        Prod.ext (Subtype.ext <| funext fun i => by simp [i.property])
          (funext fun i => by simp [i.property])
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi, Fintype.card_subtype_compl,
    Fintype.card_coe]

/-- Helper: exact count of words in `ι → F` whose restriction to `S` lies in `U`. -/
private theorem card_filter_restrictMap_mem [Fintype F] [DecidableEq ι] (S : Finset ι)
    (U : Submodule F (S → F)) [DecidablePred fun w : ι → F => restrictMap S w ∈ U] :
    #{w : ι → F | restrictMap S w ∈ U} =
      Fintype.card F ^ (finrank F U + (Fintype.card ι - S.card)) := by
  classical
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (Nat.card_eq_fintype_card (α := U.comap (restrictMap S))).trans
    ((Module.card_eq_pow_finrank (K := F)).trans (by rw [finrank_comap_restrictMap]))

/-- For an MDS code of dimension `k`, every restriction to a subset `S` of size `≥ k` has
dimension `k`. -/
theorem mds_finrank_restrict_of_ge {C : Submodule F (ι → F)} {k : ℕ} (hMDS : IsMDSCode C k)
    {S : Finset ι} (hS : k ≤ S.card) :
    finrank F (restrictCode C S) = k := by
  rw [restrictCode, ← Submodule.range_subtype C, ← LinearMap.range_comp,
    LinearMap.finrank_range_of_inj (hMDS.inj_on_card_ge S hS), hMDS.finrank_eq]

/-- Helper: exact count of words in `ι → F` matching an MDS code on a `(k + t)`-subset. -/
private theorem card_filter_restrictMap_mds [Fintype F] [DecidableEq ι] {C : Submodule F (ι → F)}
    {k t : ℕ} (hMDS : IsMDSCode C k) (ht : k + t ≤ Fintype.card ι) {S : Finset ι}
    (hS : S.card = k + t)
    [DecidablePred fun w : ι → F => restrictMap S w ∈ restrictCode C S] :
    #{w : ι → F | restrictMap S w ∈ restrictCode C S} =
      Fintype.card F ^ (Fintype.card ι - t) := by
  rw [card_filter_restrictMap_mem, mds_finrank_restrict_of_ge hMDS (by omega), hS,
    show k + (Fintype.card ι - (k + t)) = Fintype.card ι - t by omega]

/-- For an MDS code of dimension `k`, every restriction to a subset `S` of size `≤ k` is
surjective (`C|_S = ⊤`). -/
theorem mds_restrict_eq_top_of_le {C : Submodule F (ι → F)} {k : ℕ} (hMDS : IsMDSCode C k)
    {S : Finset ι} (hS : S.card ≤ k) :
    restrictCode C S = ⊤ := by
  classical
  obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_subset_card_eq (s := (univ : Finset ι) \ S) (n := k - S.card) <| by
      rw [Finset.card_sdiff, Finset.inter_univ, card_univ]
      exact Nat.sub_le_sub_right hMDS.hk_le S.card
  have hKcard : (S ∪ T).card = k := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun _ hxS hxT =>
      (mem_sdiff.1 (hTsub hxT)).2 hxS), hTcard]
    omega
  have hK_surj : Function.Surjective ((restrictMap (S ∪ T)).comp C.subtype) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [hMDS.finrank_eq, Module.finrank_pi, Fintype.card_coe, hKcard])).1
      (hMDS.inj_on_card_ge (S ∪ T) hKcard.ge)
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨c, hc⟩ :=
    hK_surj fun i : (S ∪ T : Finset ι) => if hi : i.val ∈ S then v ⟨i.val, hi⟩ else 0
  exact ⟨c.val, c.property, funext fun i => by
    simpa [i.property] using congrFun hc ⟨i.val, mem_union_left T i.property⟩⟩

end MDSBasics

/-! ### Universal Linear-Code Multivariate Polynomial-Map Proximity-Gap Upper Bound -/

section LinearUpperBound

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
  obtain ⟨φ, hφne, hφbot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem he₀not inferInstance
  let P : MvPolynomial (Fin ℓ) F :=
    ∑ e ∈ E, MvPolynomial.monomial e (φ (restrictMap S (u e)))
  have hP_ne : P ≠ 0 := fun h0 => hφne <| by
    simpa [P, MvPolynomial.coeff_monomial, he₀E] using
      congrArg (MvPolynomial.coeffAddMonoidHom e₀) h0
  have hP_deg : P.totalDegree ≤ d_u :=
    MvPolynomial.totalDegree_finsetSum_le fun e he =>
      (MvPolynomial.totalDegree_monomial_le e _).trans (hEdeg e he)
  have hzero : (univ.filter fun z : Fin ℓ → F => restrictMap S (uZ z) ∈ restrictCode C S) ⊆
      (Fintype.piFinset fun _ : Fin ℓ => (univ : Finset F)).filter
        fun z => MvPolynomial.eval z P = 0 := fun z hz => by
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun _ => mem_univ _, ?_⟩
    have hval : MvPolynomial.eval z P = φ (restrictMap S (uZ z)) := by
      rw [show restrictMap S (uZ z) =
          ∑ e ∈ E, MvPolynomial.eval z (MvPolynomial.monomial e 1) • restrictMap S (u e) by
            ext i; simp [uZ], map_sum]
      simp only [map_sum, map_smul, smul_eq_mul, MvPolynomial.eval_monomial, one_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    rw [hval]
    exact (Submodule.mem_bot F).1 <| hφbot ▸ Submodule.mem_map.2 ⟨_, (mem_filter.1 hz).2, rfl⟩
  have hsz := mvPolynomial_schwartz_zippel P hP_ne hP_deg (fun _ => univ) fun _ => by rw [card_univ]
  rw [Fintype.card_piFinset, Finset.prod_const, card_univ, card_univ, Fintype.card_fin] at hsz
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
        univ.filter fun z : Fin ℓ → F => restrictMap S (uZ z) ∈ restrictCode C S := fun z hz => by
    obtain ⟨v, hvC, hdist⟩ := (mem_filter.1 hz).2
    obtain ⟨S, hSa, hSv⟩ := (hammingDist_le_sub_iff_exists_restrictMap_eq ha (uZ z) v).1 hdist
    exact mem_biUnion.2 ⟨S, hSa, mem_filter.2 ⟨mem_univ _, ⟨v, hvC, hSv.symm⟩⟩⟩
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
        rw [Finset.sum_const, Finset.card_powersetCard, card_univ, smul_eq_mul]
        ring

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
  let e1 : Fin 1 →₀ ℕ := Finsupp.single 0 1
  have hene : (0 : Fin 1 →₀ ℕ) ≠ e1 := fun h =>
    Nat.zero_ne_one (by simpa [e1] using congrArg (fun f : Fin 1 →₀ ℕ => f 0) h)
  let E : Finset (Fin 1 →₀ ℕ) := {0, e1}
  let u : (Fin 1 →₀ ℕ) → ι → F := fun e => if e = 0 then u₀ else u₁
  have hEdeg : ∀ e ∈ E, e.sum (fun _ m => m) ≤ 1 := fun e he => by
    rcases mem_insert.1 he with rfl | h
    · simp
    · simp [mem_singleton.1 h, e1]
  have hCA' (S : Finset ι) (hS : S ∈ (univ : Finset ι).powersetCard a) :
      ∃ e ∈ E, restrictMap S (u e) ∉ restrictCode C S := by
    by_contra hall
    push Not at hall
    obtain ⟨v₀, hv₀, h0⟩ := hall 0 (by simp [E])
    obtain ⟨v₁, hv₁, h1⟩ := hall e1 (by simp [E])
    have hle := hCA S v₀ v₁ hv₀ hv₁ fun i hi =>
      ⟨Eq.symm (by simpa [u] using congrFun h0 ⟨i, hi⟩),
       Eq.symm (by simpa [u, hene.symm] using congrFun h1 ⟨i, hi⟩)⟩
    have := (mem_powersetCard.1 hS).2
    omega
  have hmv := linearCode_mvPoly_proximityGap_le C han E hEdeg u hCA'
  rw [Nat.card_congr <| (Equiv.funUnique (Fin 1) F).subtypeEquiv
      (q := fun z => ∃ v ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) v ≤ Fintype.card ι - a)
      fun z => by simp [E, Finset.sum_pair hene, u, e1, hene.symm, MvPolynomial.eval_monomial],
    one_mul, pow_one, mul_comm ((Fintype.card ι).choose a)] at hmv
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
    ext v
    refine ⟨?_, fun ⟨c, hcC, hc⟩ => ⟨⟨c, hcC, hc ▸ rfl⟩, ⟨c, hcC, hc ▸ rfl⟩⟩⟩
    rintro ⟨⟨c₁, hc₁C, h1⟩, ⟨c₂, hc₂C, h2⟩⟩
    have hc12 : c₁ = c₂ := congrArg Subtype.val <|
      hMDS.inj_on_card_ge _ hinter (a₁ := ⟨c₁, hc₁C⟩) (a₂ := ⟨c₂, hc₂C⟩) <| funext fun i =>
        (congrFun h1 ⟨i.val, (mem_inter.1 i.property).1⟩).trans
          (congrFun h2 ⟨i.val, (mem_inter.1 i.property).2⟩).symm
    exact ⟨c₁, hc₁C, funext fun i => (mem_union.1 i.property).elim
      (fun h => congrFun h1 ⟨i.val, h⟩) (fun h => hc12 ▸ congrFun h2 ⟨i.val, h⟩)⟩
  rw [heq]
  exact mds_finrank_restrict_of_ge hMDS (hS₁.trans (Finset.card_le_card subset_union_left))

/-- Exact dimension of `overlapSubspace C S₁ S₂` when `|S₁ ∩ S₂| ≤ k`:
`finrank = 2k - |S₁ ∩ S₂|`. -/
private theorem mds_overlap_finrank_of_le [DecidableEq ι] {C : Submodule F (ι → F)} {k : ℕ}
    (hMDS : IsMDSCode C k) {S₁ S₂ : Finset ι} (hS₁ : k ≤ S₁.card) (hS₂ : k ≤ S₂.card)
    (hinter : (S₁ ∩ S₂).card ≤ k) :
    finrank F (overlapSubspace C S₁ S₂) = 2 * k - (S₁ ∩ S₂).card := by
  let A : Submodule F (ι → F) := (restrictCode C S₁).comap (restrictMap S₁)
  let B : Submodule F (ι → F) := (restrictCode C S₂).comap (restrictMap S₂)
  have hsup : A ⊔ B = ⊤ := eq_top_iff.2 fun v _ => by
    obtain ⟨c, hcC, hc⟩ :=
      (Submodule.eq_top_iff'.1 (mds_restrict_eq_top_of_le hMDS hinter)) (restrictMap (S₁ ∩ S₂) v)
    let a : ι → F := fun i => if i ∈ S₁ then c i else v i
    have ha : a ∈ A := ⟨c, hcC, funext fun i => by simp [a, i.property]⟩
    have hb : v - a ∈ B := ⟨0, C.zero_mem, funext fun i => by
      simp only [restrictMap_apply, Pi.zero_apply, Pi.sub_apply, a]
      split_ifs with h1
      · exact (sub_eq_zero.2 (congrFun hc ⟨i.val, mem_inter.2 ⟨h1, i.property⟩⟩).symm).symm
      · exact (sub_self _).symm⟩
    exact (add_sub_cancel a v) ▸ Submodule.add_mem_sup ha hb
  have hinf : A ⊓ B = (overlapSubspace C S₁ S₂).comap (restrictMap (S₁ ∪ S₂)) := rfl
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hsup, hinf, finrank_top, Module.finrank_pi, finrank_comap_restrictMap,
    finrank_comap_restrictMap, finrank_comap_restrictMap,
    mds_finrank_restrict_of_ge hMDS hS₁, mds_finrank_restrict_of_ge hMDS hS₂] at hdim
  have := Finset.card_union_add_card_inter S₁ S₂
  have := Finset.card_le_univ (S₁ ∪ S₂)
  have := Finset.card_le_univ S₁
  have := Finset.card_le_univ S₂
  omega

/-- Helper: exact count of `a`-subsets `S₂` having intersection size `r` with a fixed `a`-subset
`S₁`. -/
private theorem card_powersetCard_inter_eq [DecidableEq ι] (S₁ : Finset ι) {a r : ℕ}
    (hS₁ : S₁.card = a) :
    ((univ : Finset ι).powersetCard a |>.filter fun S₂ => (S₁ ∩ S₂).card = r).card =
      a.choose r * (Fintype.card ι - a).choose (a - r) := by
  classical
  have hbij : ((univ : Finset ι).powersetCard a |>.filter fun S₂ => (S₁ ∩ S₂).card = r).card =
      ((S₁.powersetCard r) ×ˢ ((univ \ S₁).powersetCard (a - r))).card := by
    refine Finset.card_bij (fun S₂ _ => (S₁ ∩ S₂, S₂ \ S₁)) (fun S₂ hS₂ => ?_)
      (fun A _ B _ h => by
        rw [← Finset.sdiff_union_inter A S₁, ← Finset.sdiff_union_inter B S₁,
          inter_comm A, inter_comm B, (Prod.mk.inj h).1, (Prod.mk.inj h).2]) (fun ⟨A, B⟩ hAB => ?_)
    · obtain ⟨hS₂a, hinter⟩ := mem_filter.1 hS₂
      have hsd := Finset.card_sdiff_add_card_inter S₂ S₁
      rw [(mem_powersetCard.1 hS₂a).2, inter_comm, hinter] at hsd
      exact mem_product.2 ⟨mem_powersetCard.2 ⟨inter_subset_left, hinter⟩,
        mem_powersetCard.2 ⟨sdiff_subset_sdiff (subset_univ _) subset_rfl,
          by change (S₂ \ S₁).card = a - r; omega⟩⟩
    · obtain ⟨⟨hAS₁, hAcard⟩, ⟨hBS₁, hBcard⟩⟩ :=
        And.imp mem_powersetCard.1 mem_powersetCard.1 (mem_product.1 hAB)
      have hS₁B : Disjoint S₁ B :=
        Finset.disjoint_left.2 fun _ h1 hB => (mem_sdiff.1 (hBS₁ hB)).2 h1
      have hle : r ≤ a := by rw [← hS₁, ← hAcard]; exact Finset.card_le_card hAS₁
      have hint : S₁ ∩ (A ∪ B) = A := by
        rw [inter_union_distrib_left, inter_eq_right.2 hAS₁,
          Finset.disjoint_iff_inter_eq_empty.1 hS₁B, union_empty]
      have hdiff : (A ∪ B) \ S₁ = B := by
        rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 hAS₁, empty_union,
          Finset.sdiff_eq_self_of_disjoint hS₁B.symm]
      exact ⟨A ∪ B, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by
        rw [Finset.card_union_of_disjoint (hS₁B.mono_left hAS₁), hAcard, hBcard]; omega⟩,
        by rw [hint, hAcard]⟩, Prod.ext hint hdiff⟩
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
  rw [hsum,
    Finset.sum_congr rfl fun _ hS => card_filter_restrictMap_mds hMDS ht (mem_powersetCard.1 hS).2,
    Finset.sum_const, Finset.card_powersetCard, card_univ, smul_eq_mul]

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
    ext w
    simp only [mem_filter, mem_univ, true_and]
    rfl
  rw [heq, card_filter_restrictMap_mem, Nat.cast_pow]
  have := Finset.card_le_univ (S₁ ∪ S₂)
  have := Finset.card_union_add_card_inter S₁ S₂
  have := hS₁ ▸ Finset.card_le_card (inter_subset_left (s₁ := S₁) (s₂ := S₂))
  have hpow_div (d : ℕ) (hd : d ≤ n) : (Q ^ (n - d) : ℝ) / Q ^ n = Q⁻¹ ^ d := by
    rw [inv_pow, div_eq_iff (pow_ne_zero _ hQpos.ne'), inv_mul_eq_div,
      eq_div_iff (pow_ne_zero _ hQpos.ne'), ← pow_add, Nat.sub_add_cancel hd]
  split_ifs with hinter
  · rw [mds_overlap_finrank_of_ge hMDS (by omega) hinter,
      show k + (n - (S₁ ∪ S₂).card) = n - (2 * t - ((S₁ ∩ S₂).card - k)) by omega]
    exact hpow_div _ (by omega)
  · rw [mds_overlap_finrank_of_le hMDS (by omega) (by omega) (by omega),
      show 2 * k - (S₁ ∩ S₂).card + (n - (S₁ ∪ S₂).card) = n - 2 * t by omega]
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
  have h1 (w : ι → F) : (mdsAgreeCount C (k + t) w : ℝ) ^ 2 =
      ∑ S₁ ∈ A, ∑ S₂ ∈ A,
        if restrictMap S₁ w ∈ restrictCode C S₁ ∧ restrictMap S₂ w ∈ restrictCode C S₂ then 1
        else 0 := by
    simp only [mdsAgreeCount, sq, Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp_all
  have hsq : (∑ w : ι → F, (mdsAgreeCount C (k + t) w : ℝ) ^ 2) / (Q : ℝ) ^ n =
      ∑ S₁ ∈ A, ∑ S₂ ∈ A,
        if k ≤ (S₁ ∩ S₂).card then (Q : ℝ)⁻¹ ^ (2 * t - ((S₁ ∩ S₂).card - k))
        else (Q : ℝ)⁻¹ ^ (2 * t) := by
    simp_rw [h1, Finset.sum_div]
    rw [Finset.sum_comm]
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
  refine Finset.sum_congr rfl fun S₁ _ => (Finset.sum_sub_distrib _ _).symm.trans <|
    Finset.sum_congr rfl fun S₂ _ => ?_
  split_ifs with h0 h1
  · rfl
  · rw [show (S₁ ∩ S₂).card = k by omega, Nat.sub_self, Nat.sub_zero, sub_self]
  · omega
  · exact sub_self _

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
    rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
      (t := Finset.range t) (g := fun S₂ => k + t - (S₁ ∩ S₂).card)
      fun _ hS₂ => mem_range.2 (by have := (mem_filter.1 hS₂).2; omega)]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hst : s < t := mem_range.1 hs
    have hfilt : (A.filter (fun S₂ => k + 1 ≤ (S₁ ∩ S₂).card)).filter
        (fun S₂ => k + t - (S₁ ∩ S₂).card = s) =
        A.filter (fun S₂ => (S₁ ∩ S₂).card = k + t - s) := by
      ext S₂
      have hle : (S₁ ∩ S₂).card ≤ k + t := hS₁c ▸ Finset.card_le_card inter_subset_left
      simp only [mem_filter]
      exact ⟨fun ⟨⟨hA, _⟩, _⟩ => ⟨hA, by omega⟩, fun ⟨hA, _⟩ => ⟨⟨hA, by omega⟩, by omega⟩⟩
    rw [hfilt, Finset.sum_congr rfl fun S₂ hS₂ => by
        rw [(mem_filter.1 hS₂).2, show 2 * t - (k + t - s - k) = t + s by omega],
      Finset.sum_const, nsmul_eq_mul, card_powersetCard_inter_eq S₁ hS₁c,
      Nat.choose_symm (by omega : s ≤ k + t), show k + t - (k + t - s) = s by omega]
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
  have hA_ne : A.Nonempty :=
    let ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq (s := (univ : Finset ι)) (by simpa using htn)
    ⟨S, mem_powersetCard.2 ⟨subset_univ _, hSc⟩⟩
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hA_ne fun S₁ hS₁ =>
    mds_overlap_inner_sum_lt (F := F) ht1 (mem_powersetCard.1 hS₁).2
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, card_univ] at hsum_lt
  have hrhs : (n.choose (k + t) : ℝ) * ((Q : ℝ)⁻¹ ^ t * mdsOverlapBound n k t Q) =
      μ * mdsOverlapBound n k t Q := by
    simp only [μ, inv_pow, div_eq_mul_inv]
    ring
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
    have hrec : (k + t).choose (s + 1) * (n - (k + t)).choose (s + 1) ≤
        ((k + t - s) * (n - (k + t) - s)) * ((k + t).choose s * (n - (k + t)).choose s) := by
      have hmul := Nat.mul_le_mul
        (Nat.le_mul_of_pos_right ((k + t).choose (s + 1)) (Nat.succ_pos s))
        (Nat.le_mul_of_pos_right ((n - (k + t)).choose (s + 1)) (Nat.succ_pos s))
      rw [Nat.choose_succ_right_eq, Nat.choose_succ_right_eq] at hmul
      linarith
    have hamgm : (((k + t - s) * (n - (k + t) - s) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
      have hsum : ((k + t - s : ℕ) : ℝ) + ((n - (k + t) - s : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : (k + t - s) + (n - (k + t) - s) ≤ n)
      rw [Nat.cast_mul]
      nlinarith [sq_nonneg (((k + t - s : ℕ) : ℝ) - ((n - (k + t) - s : ℕ) : ℝ))]
    calc (((k + t).choose (s + 1) * (n - (k + t)).choose (s + 1) : ℕ) : ℝ) / (Q : ℝ) ^ (s + 1)
        ≤ (((n : ℝ) ^ 2 / 4) * (((k + t).choose s * (n - (k + t)).choose s : ℕ) : ℝ)) /
            ((Q : ℝ) * (Q : ℝ) ^ s) := by
          rw [pow_succ']
          exact div_le_div_of_nonneg_right ((Nat.cast_le.2 hrec).trans (by
            rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hamgm (Nat.cast_nonneg _)))
            (by positivity)
      _ = ((n : ℝ) ^ 2 / (4 * (Q : ℝ))) *
            ((((k + t).choose s * (n - (k + t)).choose s : ℕ) : ℝ) / (Q : ℝ) ^ s) := by ring
      _ ≤ ((n : ℝ) ^ 2 / (4 * (Q : ℝ))) ^ (s + 1) := by
          rw [pow_succ' ((n : ℝ) ^ 2 / (4 * (Q : ℝ)))]
          exact mul_le_mul_of_nonneg_left ih (by positivity)

/-- Helper: finite geometric series bound `∑_{s < t} r^s ≤ (1 - r)⁻¹` for `0 ≤ r < 1`. -/
private theorem geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    ∑ s ∈ Finset.range t, r ^ s ≤ (1 - r)⁻¹ := by
  have hpos : (0 : ℝ) < 1 - r := sub_pos.2 hr1
  rw [geom_sum_eq hr1.ne, div_le_iff_of_neg (by linarith : r - 1 < 0),
    show r - 1 = -(1 - r) by ring, mul_neg, inv_mul_cancel₀ hpos.ne']
  linarith [pow_nonneg hr0 t]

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
  have hQn' : (n : ℝ) ^ 2 ≤ (Q : ℝ) := by exact_mod_cast hQn
  exact (mdsOverlapBound_le_inv_one_sub (r := 1 / 4) hQ hkt (by norm_num) (by norm_num)
    ((div_le_div_iff₀ (by positivity) (by norm_num)).2 (by linarith))).trans (by norm_num)

/-- Whenever `2 * Q ≥ n^2`, `B_{n, t, Q} ≤ 2`. -/
theorem mdsOverlapBound_le_two {n k t Q : ℕ} (hQ : 1 ≤ Q) (hQn : n ^ 2 ≤ 2 * Q)
    (hkt : k + t ≤ n) :
    mdsOverlapBound n k t Q ≤ 2 := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have hQn' : (n : ℝ) ^ 2 ≤ 2 * (Q : ℝ) := by exact_mod_cast hQn
  exact (mdsOverlapBound_le_inv_one_sub (r := 1 / 2) hQ hkt (by norm_num) (by norm_num)
    ((div_le_div_iff₀ (by positivity) (by norm_num)).2 (by linarith))).trans (by norm_num)

/-- Helper: positivity of `mdsAgreeCount C a w` is equivalent to Hamming distance `≤ |ι| - a`. -/
private theorem mdsAgreeCount_pos_iff [DecidableEq F] (C : Submodule F (ι → F)) {a : ℕ}
    (ha : a ≤ Fintype.card ι) (w : ι → F) :
    0 < mdsAgreeCount C a w ↔ ∃ v ∈ C, hammingDist w v ≤ Fintype.card ι - a := by
  classical
  simp only [mdsAgreeCount, Finset.card_pos, Finset.Nonempty, mem_filter,
    hammingDist_le_sub_iff_exists_restrictMap_eq ha]
  exact ⟨fun ⟨S, hSa, v, hvC, hSv⟩ => ⟨v, hvC, S, hSa, hSv.symm⟩,
    fun ⟨v, hvC, S, hSa, hSv⟩ => ⟨S, hSa, v, hvC, hSv.symm⟩⟩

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
    rw [Finset.sum_subset (subset_univ Close) fun w _ hnot => by
        simp [Nat.eq_zero_of_not_pos fun hp =>
          hnot (mem_filter.2 ⟨mem_univ _, (mdsAgreeCount_pos_iff C htn w).1 hp⟩)],
      ← Nat.cast_sum, mds_first_moment hMDS htn, Nat.cast_mul, Nat.cast_pow]
    simp only [μ, div_mul_eq_mul_div, eq_div_iff (by positivity : (Q : ℝ) ^ t ≠ 0)]
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : t ≤ n)]
  have hcs : (μ * (Q : ℝ) ^ n) ^ 2 ≤
      (Close.card : ℝ) * ∑ w ∈ Close, (mdsAgreeCount C (k + t) w : ℝ) ^ 2 :=
    hsum1 ▸ sq_sum_le_card_mul_sum_sq
  have hvar := mds_second_moment_lt hMDS ht1 htn
  dsimp only at hvar
  have hsum2_lt : ∑ w ∈ Close, (mdsAgreeCount C (k + t) w : ℝ) ^ 2 <
      (μ ^ 2 + μ * mdsOverlapBound n k t Q) * (Q : ℝ) ^ n :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans_lt
      ((div_lt_iff₀ (by positivity : (0 : ℝ) < (Q : ℝ) ^ n)).1 hvar)
  have hClose_pos : (0 : ℝ) < Close.card := by
    by_contra h0
    have hC0 : (Close.card : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
    rw [hC0, zero_mul] at hcs
    linarith [show 0 < (μ * (Q : ℝ) ^ n) ^ 2 by positivity]
  have hmul_lt := hcs.trans_lt (mul_lt_mul_of_pos_left hsum2_lt hClose_pos)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) < μ * (Q : ℝ) ^ n by positivity]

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
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  rw [Finset.sum_comm]
  have hfix (z : F) :
      (∑ p : (ι → F) × (ι → F),
        if ∃ v ∈ C, hammingDist (fun i => p.1 i + z * p.2 i) v ≤ d then 1 else 0) =
      Fintype.card F ^ Fintype.card ι *
        ∑ w : ι → F, if ∃ v ∈ C, hammingDist w v ≤ d then 1 else 0 := by
    let e : (ι → F) × (ι → F) ≃ (ι → F) × (ι → F) :=
      { toFun := fun p => (fun i => p.1 i + z * p.2 i, p.2)
        invFun := fun q => (fun i => q.1 i - z * q.2 i, q.2)
        left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => add_sub_cancel_right ..) rfl
        right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => sub_add_cancel ..) rfl }
    rw [Fintype.sum_equiv e
      (fun p => if ∃ v ∈ C, hammingDist (fun i => p.1 i + z * p.2 i) v ≤ d then 1 else 0)
      (fun q => if ∃ v ∈ C, hammingDist q.1 v ≤ d then 1 else 0)
      (fun _ => rfl), Fintype.sum_prod_type_right]
    simp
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
    rintro ⟨u₀, u₁⟩ hp
    obtain ⟨T, v₀, hv₀, v₁, hv₁, hT, hcard⟩ := by
      simpa [IsCorrelatedAgreeLe] using (mem_filter.1 hp).2
    obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq (by omega : k + s ≤ T.card)
    exact mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, hScard⟩, mem_product.2 ⟨
      mem_filter.2 ⟨mem_univ _, ⟨v₀, hv₀, funext fun i => (hT i.val (hST i.property)).1.symm⟩⟩,
      mem_filter.2 ⟨mem_univ _, ⟨v₁, hv₁, funext fun i => (hT i.val (hST i.property)).2.symm⟩⟩⟩⟩
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans_eq ?_
  rw [Finset.sum_congr rfl fun _ hS => by
      rw [Finset.card_product, card_filter_restrictMap_mds hMDS hs (mem_powersetCard.1 hS).2,
        ← pow_add, ← two_mul],
    Finset.sum_const, Finset.card_powersetCard, card_univ, smul_eq_mul]

/-- Helper: algebraic contradiction step for the MDS line-averaging lower bound. -/
private theorem mds_avg_contradiction {c n Q : ℕ} (hc : 1 ≤ c) (hQ : 0 < Q)
    {α β G B S_G S_B T : ℝ} (hβ_le : β ≤ 1)
    (hBad_le : (c : ℝ) * B ≤ (Q : ℝ) ^ (2 * n)) (hGood_eq : G + B = (Q : ℝ) ^ (2 * n))
    (hGood_sum : S_G ≤ (β * (Q : ℝ)) * G) (hBad_sum : S_B ≤ (Q : ℝ) * B)
    (htot : S_G + S_B = (Q : ℝ) ^ (n + 1) * T)
    (hpi : α < T / (Q : ℝ) ^ n) (hbal : (c : ℝ) * β + (1 - β) ≤ (c : ℝ) * α) : False := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have hpow2 : (Q : ℝ) ^ (2 * n + 1) = (Q : ℝ) * (Q : ℝ) ^ (2 * n) := pow_succ' ..
  have hpi_mul : α * (Q : ℝ) ^ (2 * n + 1) < (Q : ℝ) ^ (n + 1) * T := by
    have h1 :=
      mul_lt_mul_of_pos_left ((lt_div_iff₀ (pow_pos hQpos n)).1 hpi) (pow_pos hQpos (n + 1))
    rw [show (Q : ℝ) ^ (2 * n + 1) = (Q : ℝ) ^ (n + 1) * (Q : ℝ) ^ n by
      rw [← pow_add]; congr 1; omega]
    linarith
  have h1 : (c : ℝ) * ((1 - β) * (Q : ℝ) * B) ≤ (1 - β) * (Q : ℝ) ^ (2 * n + 1) := by
    have := mul_le_mul_of_nonneg_left hBad_le (mul_nonneg (sub_nonneg.2 hβ_le) hQpos.le)
    nlinarith
  have h2 := mul_le_mul_of_nonneg_right hbal (pow_nonneg hQpos.le (2 * n + 1))
  have h3 := mul_lt_mul_of_pos_left hpi_mul hcpos
  have hcomb : β * (Q : ℝ) ^ (2 * n + 1) + (1 - β) * (Q : ℝ) * B = (β * Q) * G + (Q : ℝ) * B := by
    rw [hpow2, ← hGood_eq]
    ring
  have h4 := mul_le_mul_of_nonneg_left
    (by linarith : (Q : ℝ) ^ (n + 1) * T ≤ β * (Q : ℝ) ^ (2 * n + 1) + (1 - β) * (Q : ℝ) * B)
    hcpos.le
  nlinarith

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
  set n := Fintype.card ι
  set Q := Fintype.card F
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 Fintype.card_pos
  let f : (ι → F) × (ι → F) → ℕ :=
    fun p => Nat.card {z : F // ∃ v ∈ C, hammingDist (fun i => p.1 i + z * p.2 i) v ≤ n - (k + t)}
  let Bad := univ.filter fun p : (ι → F) × (ι → F) =>
    ¬IsCorrelatedAgreeLe (C : Set (ι → F)) p.1 p.2 (k + s - 1)
  let Good := univ.filter fun p : (ι → F) × (ι → F) =>
    IsCorrelatedAgreeLe (C : Set (ι → F)) p.1 p.2 (k + s - 1)
  have hBad_le : (c : ℝ) * (Bad.card : ℝ) ≤ (Q : ℝ) ^ (2 * n) := by
    exact_mod_cast ((Nat.mul_le_mul_left c (card_pairs_ca_ge_le hMDS hsn)).trans_eq
      (mul_assoc ..).symm).trans ((Nat.mul_le_mul_right _ hBad).trans_eq
        (by rw [← pow_add, show 2 * s + 2 * (n - s) = 2 * n by omega]))
  have hGood_eq : (Good.card : ℝ) + (Bad.card : ℝ) = (Q : ℝ) ^ (2 * n) := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset ((ι → F) × (ι → F))))
      (fun p => IsCorrelatedAgreeLe (C : Set (ι → F)) p.1 p.2 (k + s - 1))
    rw [card_univ, Fintype.card_prod, Fintype.card_fun, ← pow_add, ← two_mul] at h
    exact_mod_cast h
  by_contra hall
  push Not at hall
  have hGood_sum : ∑ p ∈ Good, (f p : ℝ) ≤ (β * Q) * Good.card :=
    (Finset.sum_le_sum fun p hp =>
      (div_le_iff₀ hQpos).1 (hall p.1 p.2 (mem_filter.1 hp).2)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  have hBad_sum : ∑ p ∈ Bad, (f p : ℝ) ≤ (Q : ℝ) * Bad.card :=
    (Finset.sum_le_sum (g := fun _ => (Q : ℝ)) fun _ _ => by
      dsimp only [f]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact_mod_cast Finset.card_le_univ _).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  have htot : (∑ p ∈ Good, (f p : ℝ)) + (∑ p ∈ Bad, (f p : ℝ)) =
      (Q : ℝ) ^ (n + 1) *
        (Nat.card {w : ι → F // ∃ v ∈ C, hammingDist w v ≤ n - (k + t)} : ℝ) := by
    dsimp only [Good, Bad]
    rw [Finset.sum_filter_add_sum_filter_not, ← Nat.cast_sum, sum_line_close_eq, Nat.cast_mul,
      Nat.cast_pow]
  exact mds_avg_contradiction hc Fintype.card_pos hβ_le hBad_le hGood_eq hGood_sum hBad_sum htot
    hpi hbal

/-- Helper: turning a lower bound `r * B_{n, t, Q} ≤ μ` into a strict close-word fraction lower
bound `r / (r + 1) < π`. -/
private theorem mds_close_fraction_gt_of_ratio {C : Submodule F (ι → F)} {k t : ℕ}
    (hMDS : IsMDSCode C k) (ht1 : 1 ≤ t) (htn : k + t ≤ Fintype.card ι) {r : ℝ} (hr : 0 < r)
    (hμ : r * mdsOverlapBound (Fintype.card ι) k t (Fintype.card F) * (Fintype.card F : ℝ) ^ t ≤
      ((Fintype.card ι).choose (k + t) : ℝ)) :
    r / (r + 1) <
      (Nat.card {w : ι → F // ∃ v ∈ C, hammingDist w v ≤ Fintype.card ι - (k + t)} : ℝ) /
        (Fintype.card F : ℝ) ^ Fintype.card ι := by
  have hQpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have hBpos : 0 < mdsOverlapBound (Fintype.card ι) k t (Fintype.card F) :=
    lt_of_lt_of_le zero_lt_one (one_le_mdsOverlapBound _ k t _ ht1)
  have hgt := mds_close_fraction_gt hMDS ht1 htn
  dsimp only at hgt
  refine lt_of_le_of_lt ?_ hgt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < (Fintype.card F : ℝ) ^ t)).2 hμ]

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
          (Fintype.card F : ℝ) :=
  mds_exists_good_line_of_avg (β := (11 : ℝ) / 15) hMDS htn (by norm_num) hQlo (by norm_num)
    (by simpa [show ((4 : ℝ) / (4 + 1)) = 4 / 5 by norm_num] using
      mds_close_fraction_gt_of_ratio hMDS ht1 htn (r := 4) (by norm_num) hQhi)
    (by norm_num)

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
  obtain ⟨u₀, u₁, hca, hlt⟩ :=
    mds_exists_good_line_of_avg (s := 1) (t := 1) (β := (1 : ℝ) / 2) hMDS hk1 (by norm_num) hQlo
      (by norm_num)
      (by
        simpa [show ((2 : ℝ) / (2 + 1)) = 2 / 3 by norm_num] using
          mds_close_fraction_gt_of_ratio hMDS le_rfl hk1 (r := 2) (by norm_num)
            (by rw [mdsOverlapBound_one, mul_one, pow_one]; exact_mod_cast hQhi))
      (by norm_num)
  exact ⟨u₀, u₁, by simpa using hca, hlt.le⟩

/-- Helper: exact sum of close-scalar counts over directions `u₁ ∈ F^ι` for a fixed far `u₀`. -/
private theorem sum_fixed_base_close_eq [DecidableEq ι] (C : Submodule F (ι → F)) (d : ℕ)
    (u₀ : ι → F) (hfar : ∀ v ∈ C, d < hammingDist u₀ v) :
    ∑ u₁ : ι → F, Nat.card {z : F // ∃ v ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) v ≤ d} =
      (Fintype.card F - 1) * Nat.card {w : ι → F // ∃ v ∈ C, hammingDist w v ≤ d} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (mem_univ (0 : F)),
    Finset.sum_eq_zero fun _ _ => ite_eq_right fun ⟨v, hvC, hd⟩ =>
      absurd (by simpa using hd : hammingDist u₀ v ≤ d) (not_le.2 (hfar v hvC)), zero_add]
  have hfix (z : F) (hz : z ∈ (univ : Finset F).erase 0) :
      (∑ u₁ : ι → F,
        if ∃ v ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) v ≤ d then 1 else 0) =
      ∑ w : ι → F, if ∃ v ∈ C, hammingDist w v ≤ d then 1 else 0 := by
    have hz0 : z ≠ 0 := Finset.ne_of_mem_erase hz
    let e : (ι → F) ≃ (ι → F) :=
      { toFun := fun u₁ i => u₀ i + z * u₁ i
        invFun := fun w i => z⁻¹ * (w i - u₀ i)
        left_inv := fun _ => funext fun _ => by simp [hz0]
        right_inv := fun _ => funext fun _ => by
          dsimp only
          rw [mul_inv_cancel_left₀ hz0, add_sub_cancel] }
    exact Fintype.sum_equiv e _
      (fun w => if ∃ v ∈ C, hammingDist w v ≤ d then 1 else 0) fun _ => rfl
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
  let f (u₁ : ι → F) : ℕ :=
    Nat.card {z : F // ∃ v ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) v ≤ n - (k + t)}
  have hca_all (u₁ : ι → F) : IsCorrelatedAgreeLe (C : Set (ι → F)) u₀ u₁ (k + t - 1) :=
    fun T v₀ _ hv₀ _ hT => by
      have hle := Finset.card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, (hT i hi).1⟩
      have htot := card_filter_eq_add_hammingDist u₀ v₀
      have := hfar v₀ hv₀
      omega
  have hle_all (u₁ : ι → F) : (f u₁ : ℝ) / (Q : ℝ) ≤ 1 - 1 / (Q : ℝ) := by
    rw [div_le_iff₀ hQpos, sub_mul, one_mul, div_mul_cancel₀ _ hQpos.ne']
    have hcard : f u₁ ≤ Q - 1 := by
      rw [show f u₁ = #{z : F | ∃ v ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) v ≤ n - (k + t)} by
        simp [f, Nat.card_eq_fintype_card, Fintype.card_subtype]]
      refine (Finset.card_le_card
        ((Finset.subset_erase (a := (0 : F))).2 ⟨subset_univ _, fun hm => ?_⟩)).trans
        (by rw [card_erase_of_mem (mem_univ _), card_univ])
      obtain ⟨v, hvC, hd⟩ := (mem_filter.1 hm).2
      exact absurd (by simpa using hd : hammingDist u₀ v ≤ n - (k + t)) (not_le.2 (hfar v hvC))
    have hsub : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]
    exact hsub ▸ Nat.cast_le.2 hcard
  by_contra hall
  push Not at hall
  have hle_sum : (∑ u₁ : ι → F, (f u₁ : ℝ)) ≤
      (Q : ℝ) ^ n * ((Q : ℝ) * ((1 - 1 / (Q : ℝ)) * (μ / (μ + mdsOverlapBound n k t Q)))) :=
    (Finset.sum_le_sum fun u₁ _ => (div_le_iff₀ hQpos).1 <| not_lt.1 fun hgt =>
      absurd (hle_all u₁) (not_le.2 (hall u₁ (hca_all u₁) hgt))).trans_eq
      (by rw [Finset.sum_const, card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]; ring)
  have hgt := mds_close_fraction_gt hMDS ht1 htn
  dsimp only at hgt
  rw [← Nat.cast_sum, sum_fixed_base_close_eq C _ u₀ hfar, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one] at hle_sum
  have hQ1pos : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
    linarith
  have hsimp : (Q : ℝ) * (1 - 1 / (Q : ℝ)) = (Q : ℝ) - 1 := by field_simp [hQpos.ne']
  have h1 : μ / (μ + mdsOverlapBound n k t Q) * (Q : ℝ) ^ n <
      (Nat.card {w : ι → F // ∃ v ∈ C, hammingDist w v ≤ n - (k + t)} : ℝ) :=
    (lt_div_iff₀ (pow_pos hQpos n)).1 hgt
  nlinarith [mul_lt_mul_of_pos_left h1 hQ1pos]

/-- Helper: downward binomial ratio `C(n, k + s₀) ≤ n ^ (t - s₀) * C(n, k + t)`. -/
private theorem choose_le_pow_mul_choose {n k s₀ t : ℕ} (hs : s₀ ≤ t) (htn : k + t ≤ n) :
    n.choose (k + s₀) ≤ n ^ (t - s₀) * n.choose (k + t) := by
  suffices ∀ r : ℕ, k + s₀ + r ≤ n → n.choose (k + s₀) ≤ n ^ r * n.choose (k + s₀ + r) by
    simpa [show k + s₀ + (t - s₀) = k + t by omega] using this (t - s₀) (by omega)
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hstep : n.choose (k + s₀ + r) ≤ n * n.choose (k + s₀ + r + 1) :=
      calc n.choose (k + s₀ + r) ≤ n.choose (k + s₀ + r) * (n - (k + s₀ + r)) :=
            Nat.le_mul_of_pos_right _ (by omega)
        _ = n.choose (k + s₀ + r + 1) * (k + s₀ + r + 1) := by
            simpa [mul_comm] using (Nat.choose_succ_right_eq n (k + s₀ + r)).symm
        _ ≤ n * n.choose (k + s₀ + r + 1) := by
            rw [mul_comm]
            exact Nat.mul_le_mul_right _ hr
    calc n.choose (k + s₀) ≤ n ^ r * n.choose (k + s₀ + r) := ih (by omega)
      _ ≤ n ^ r * (n * n.choose (k + s₀ + r + 1)) := Nat.mul_le_mul_left _ hstep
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
  have hQn2 : n ^ 2 ≤ 2 * Q :=
    (Nat.pow_le_pow_right (by dsimp only [n]; omega) (by norm_num : 2 ≤ 3)).trans
      (hQ3.trans (Nat.le_mul_of_pos_left Q (by norm_num)))
  have hpi : (1 : ℝ) / 2 <
      (Nat.card {w : ι → F // ∃ v ∈ C, hammingDist w v ≤ n - (k + t)} : ℝ) / (Q : ℝ) ^ n := by
    have hB2 :=
      mdsOverlapBound_le_two (k := k) (t := t) Fintype.card_pos hQn2 (by dsimp only [n]; omega)
    simpa [show ((1 : ℝ) / (1 + 1)) = 1 / 2 by norm_num] using
      mds_close_fraction_gt_of_ratio hMDS (by omega) (by omega) (r := 1) one_pos (by
        have hge : (2 : ℝ) * (Q : ℝ) ^ t ≤ (n.choose (k + t) : ℝ) := by exact_mod_cast hμ_ge
        nlinarith [show (0 : ℝ) ≤ (Q : ℝ) ^ t by positivity])
  have hBad_bnd : 3 * n.choose (k + s₀) ≤ Q ^ (2 * s₀) :=
    calc 3 * n.choose (k + s₀)
        ≤ 6 * n ^ (t + 1 - s₀) * Q ^ (t + 1) := by
          have := (choose_le_pow_mul_choose (s₀ := s₀) (t := t + 1) (by omega) htn).trans
            (Nat.mul_le_mul_left _ hμ_max.le)
          linarith
      _ ≤ n ^ (3 + (t + 1 - s₀)) * Q ^ (t + 1) := by
          rw [pow_add n 3]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            ((by norm_num : 6 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left hn3 3)))
      _ ≤ (n ^ 3) ^ (2 * s₀ - (t + 1)) * Q ^ (t + 1) := by
          rw [← pow_mul]
          exact Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by dsimp only [n]; omega) (by dsimp only [s₀]; omega))
      _ ≤ Q ^ (2 * s₀ - (t + 1)) * Q ^ (t + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ3 _)
      _ = Q ^ (2 * s₀) := by rw [← pow_add, Nat.sub_add_cancel (by dsimp only [s₀]; omega)]
  obtain ⟨u₀, u₁, hca, hlt⟩ :=
    mds_exists_good_line_of_avg (s := s₀) (t := t) (β := (1 : ℝ) / 4) hMDS
      (by dsimp only [s₀]; omega) (by norm_num) hBad_bnd (by norm_num) hpi (by norm_num)
  exact ⟨u₀, u₁, hca, hlt.le⟩

end MDSBreakdown

end Cslib.Code.Capacity
