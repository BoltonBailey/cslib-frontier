/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit imbalance, KKT active-set crossover, and Tardos rounding contraction

Pure linear-algebra and polyhedral linear-programming theory over arbitrary linearly ordered fields
`K` (with zero machine-model dependency), formalizing circuit imbalance, orthogonal-complement
duality, subdeterminant bounds, KKT variable-fixing certificates, and one round of Tardos's
ceiling-rounding contraction following [Tardos1986] and [Schrijver1986].

**Scope:** This module proves single-point KKT circuit and cocircuit variable-fixing certificates
and one round of Tardos ceiling-rounding contraction assuming an external LP solver supplies a
primal-dual optimal solution `(xTilde, yTilde, sTilde)` of the rounded integer objective. It does
not formalize layered least-squares (LLS) scaling ([VavasisYe1996], [DadushHuibertsNaturaVegh2024])
or an end-to-end strongly polynomial LP solver (see also [Megiddo1983], [GranotSkorinKapov1990]).
Paper-level citations are used; internal theorem and page locators were not locally verified.

## Main definitions

* `Cslib.LinearAlgebra.CircuitImbalance.IsSubspaceCircuit`,
  `Cslib.LinearAlgebra.CircuitImbalance.HasCircuitImbalanceLe`,
  `Cslib.LinearAlgebra.CircuitImbalance.dotOrthogonal`,
  `Cslib.LinearAlgebra.CircuitImbalance.HasMaxSubdetLe`: elementary subspace vectors (circuits),
  pairwise circuit-imbalance bounds, dot-product orthogonal complements, and integer
  square-subdeterminant bounds.
* `Cslib.LinearAlgebra.CircuitImbalance.tardosScale`,
  `Cslib.LinearAlgebra.CircuitImbalance.vecInfNorm`,
  `Cslib.LinearAlgebra.CircuitImbalance.tardosCeilObj`: Tardos objective-rounding scale
  `n ^ 2 * κBound + 2 * n`, computable `ℓ_∞` norm, and ceiling-rounded integer objective.

## Main results

* `Cslib.LinearAlgebra.CircuitImbalance.exists_conformal_circuit_sum`: over any linearly ordered
  field, every `z ∈ W` decomposes into at most `Fintype.card κ` sign-conformal circuits of `W`.
* `Cslib.LinearAlgebra.CircuitImbalance.hasCircuitImbalanceLe_dotOrthogonal_iff`,
  `Cslib.LinearAlgebra.CircuitImbalance.circuitImbalance_eq_dual`: circuit-imbalance bounds are
  invariant under `dotOrthogonal` (`κ(ker A) = κ(range Aᵀ)`).
* `Cslib.LinearAlgebra.CircuitImbalance.circuitImbalance_le_maxSubdet`: `κ(ker A) ≤ Δ(A)` for
  integer matrices via Cramer's rule.
* `Cslib.LinearAlgebra.CircuitImbalance.convexQP_kkt_cross_identity`,
  `Cslib.LinearAlgebra.CircuitImbalance.convexQP_kkt_coord_bounds`: exact KKT cross-product
  identity and coordinate/curvature bounds for positive semidefinite Hessians `Q` (including
  `Q = 0`).
* `Cslib.LinearAlgebra.CircuitImbalance.optimal_eq_zero_of_circuit_slack_gt`,
  `Cslib.LinearAlgebra.CircuitImbalance.optimal_slack_eq_zero_of_cocircuit_primal_gt`: primal
  (`xStar i = 0`) and dual (`sStar i = 0`) circuit-imbalance active-set certificates.
* `Cslib.LinearAlgebra.CircuitImbalance.tardosCeilObj_rem_bounds`,
  `Cslib.LinearAlgebra.CircuitImbalance.tardosCeilObj_abs_le`,
  `Cslib.LinearAlgebra.CircuitImbalance.exists_tardos_dual_slack_ge`: standalone Tardos rounding
  residual, objective coordinate magnitude, and dual-slack lower bound certificates.
* `Cslib.LinearAlgebra.CircuitImbalance.tardos_ceil_round_fixes_variable`: one-step Tardos
  ceiling-rounding contraction fixing at least one primal variable `xStar i = 0` across all optima
  of the unrounded LP.

## References

Formalized sources:
* [É. Tardos, *A strongly polynomial algorithm to solve combinatorial linear programs*][Tardos1986]
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986]

Background literature (context and unformalized extensions):
* [N. Megiddo, *Towards a genuinely polynomial algorithm for linear programming*][Megiddo1983]
* [F. Granot and J. Skorin-Kapov, *Towards a strongly polynomial algorithm for strictly convex
  quadratic programs: An extension of Tardos' algorithm*][GranotSkorinKapov1990]
* [S. A. Vavasis and Y. Ye, *A primal-dual interior point method whose running time depends only on
  the constraint matrix*][VavasisYe1996]
* [D. Dadush, S. Huiberts, B. Natura, and L. A. Végh, *A scaling-invariant algorithm for linear
  programming whose running time depends only on the constraint
  matrix*][DadushHuibertsNaturaVegh2024]
-/

public section

namespace Cslib.LinearAlgebra.CircuitImbalance

open Matrix Finset Submodule
open scoped Matrix BigOperators

/-! ## Section 1: Circuits, Conformal Decomposition, Duality, and Subdeterminant Bounds -/

/-- An elementary vector (*circuit*) of a submodule `W ≤ (κ → K)`: nonzero and minimal with respect
to coordinate support inclusion among nonzero vectors of `W`. -/
structure IsSubspaceCircuit {κ K : Type*} [Field K]
    (W : Submodule K (κ → K)) (g : κ → K) : Prop where
  /-- Membership in the subspace `W`. -/
  mem : g ∈ W
  /-- Nonzero vector condition. -/
  ne_zero : g ≠ 0
  /-- Support minimality: any nonzero `h ∈ W` supported inside `supp(g)` has equal support. -/
  minimal_supp : ∀ h ∈ W, h ≠ 0 →
    (∀ j, h j ≠ 0 → g j ≠ 0) → (∀ j, g j ≠ 0 → h j ≠ 0)

/-- Scaling a circuit by a nonzero scalar preserves `IsSubspaceCircuit`. -/
theorem IsSubspaceCircuit.smul {κ K : Type*} [Field K]
    {W : Submodule K (κ → K)} {g : κ → K} (hg : IsSubspaceCircuit W g)
    {c : K} (hc : c ≠ 0) : IsSubspaceCircuit W (c • g) where
  mem := W.smul_mem c hg.mem
  ne_zero := smul_ne_zero hc hg.ne_zero
  minimal_supp h hh_mem hh_ne hsub j hcg := by
    have hgj : g j ≠ 0 := fun h0 => hcg (by simp [h0])
    exact hg.minimal_supp h hh_mem hh_ne
      (fun k hhk => fun hgk0 => hsub k hhk (by simp [hgk0])) j hgj

/-- Upper bound `κBound` on pairwise nonzero coordinate ratios of all circuits of `W`. -/
@[expose] def HasCircuitImbalanceLe {κ K : Type*} [Field K] [LinearOrder K]
    (W : Submodule K (κ → K)) (κBound : K) : Prop :=
  1 ≤ κBound ∧ ∀ g, IsSubspaceCircuit W g →
    ∀ i j, g j ≠ 0 → |g i| ≤ κBound * |g j|

/-- Monotonicity of `HasCircuitImbalanceLe` in the circuit-imbalance upper bound. -/
theorem HasCircuitImbalanceLe.mono {κ K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {W : Submodule K (κ → K)} {κ₁ κ₂ : K}
    (h : HasCircuitImbalanceLe W κ₁) (hle : κ₁ ≤ κ₂) :
    HasCircuitImbalanceLe W κ₂ :=
  ⟨h.1.trans hle, fun g hg i j hgj =>
    (h.2 g hg i j hgj).trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))⟩

/-- Dot-product orthogonal complement `{u | ∀ w ∈ W, u ⬝ᵥ w = 0}` of `W ≤ (κ → K)`. -/
@[expose] def dotOrthogonal {κ K : Type*} [Fintype κ] [Field K]
    (W : Submodule K (κ → K)) : Submodule K (κ → K) where
  carrier := {u | ∀ w ∈ W, u ⬝ᵥ w = 0}
  add_mem' {u v} hu hv w hw := by rw [add_dotProduct, hu w hw, hv w hw, add_zero]
  zero_mem' w _ := zero_dotProduct w
  smul_mem' c {u} hu w hw := by rw [smul_dotProduct, hu w hw, smul_zero]

/-- Membership characterization for `dotOrthogonal W`: `u` is dot-orthogonal to every `w ∈ W`. -/
@[simp]
theorem mem_dotOrthogonal_iff {κ K : Type*} [Fintype κ] [Field K]
    {W : Submodule K (κ → K)} {u : κ → K} :
    u ∈ dotOrthogonal W ↔ ∀ w ∈ W, u ⬝ᵥ w = 0 :=
  Iff.rfl

private def suppCard {κ K : Type*} [Fintype κ] [Field K] [LinearOrder K] (z : κ → K) : ℕ :=
  #{j : κ | z j ≠ 0}

private theorem suppCard_lt_of_subset_of_zero {κ K : Type*} [Fintype κ] [Field K] [LinearOrder K]
    {u v : κ → K} (hsub : ∀ j, u j ≠ 0 → v j ≠ 0) {j₁ : κ} (hv : v j₁ ≠ 0) (hu : u j₁ = 0) :
    suppCard u < suppCard v :=
  Finset.card_lt_card <|
    (Finset.ssubset_iff_of_subset fun j hj => by simpa using hsub j (by simpa using hj)).mpr
      ⟨j₁, by simpa using hv, by simp [hu]⟩

private theorem dotProduct_transpose_mulVec_eq_zero {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [CommRing K] {A : Matrix ι κ K} {v : κ → K} (hv : A *ᵥ v = 0) (y : ι → K) :
    v ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
  rw [dotProduct_mulVec, vecMul_transpose, hv, zero_dotProduct]

private theorem list_sum_apply {κ K : Type*} [AddCommMonoid K] (pcs : List (κ → K)) (i : κ) :
    pcs.sum i = (pcs.map (· i)).sum := by
  induction pcs with
  | nil => rfl
  | cons hd tl ih => simp [ih]

/-- From any nonzero `z ∈ W` over a linearly ordered field, extract a single circuit `g` of `W`
that is strictly conformal with `z` on its support (`0 < g j * z j` whenever `g j ≠ 0`). -/
private theorem exists_conformal_circuit_of_ne_zero {κ K : Type*} [Finite κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) {z : κ → K} (hz_mem : z ∈ W) (hz_ne : z ≠ 0) :
    ∃ g : κ → K, IsSubspaceCircuit W g ∧ ∀ j, g j ≠ 0 → z j ≠ 0 ∧ 0 < g j * z j := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let Conformal (u : κ → K) : Prop :=
    u ∈ W ∧ u ≠ 0 ∧ ∀ j, u j ≠ 0 → z j ≠ 0 ∧ 0 < u j * z j
  have hex : ∃ s, ∃ u, Conformal u ∧ suppCard u = s :=
    ⟨suppCard z, z, ⟨hz_mem, hz_ne, fun j hj => ⟨hj, mul_self_pos.mpr hj⟩⟩, rfl⟩
  obtain ⟨g, ⟨hg_mem, hg_ne, hg_conf⟩, hg_card⟩ := Nat.find_spec hex
  have hg_min : ∀ v, Conformal v → suppCard g ≤ suppCard v := fun v hv =>
    hg_card ▸ Nat.find_min' hex ⟨v, hv, rfl⟩
  refine ⟨g, ⟨hg_mem, hg_ne, fun h hh_mem hh_ne hsub => ?_⟩, hg_conf⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, h j₀ ≠ 0 := Function.ne_iff.mp hh_ne
  have hgj₀ : g j₀ ≠ 0 := hsub j₀ hj₀
  wlog hh_pos : 0 < h j₀ / g j₀ generalizing h
  · have hneg : 0 < (-h) j₀ / g j₀ := by
      rw [Pi.neg_apply, neg_div]
      exact neg_pos.mpr ((lt_or_gt_of_ne (div_ne_zero hj₀ hgj₀)).resolve_right hh_pos)
    exact fun j hgj => neg_ne_zero.mp (this (-h) (W.neg_mem hh_mem) (neg_ne_zero.mpr hh_ne)
      (fun k hk => hsub k (neg_ne_zero.mp hk)) (neg_ne_zero.mpr hj₀) hneg j hgj)
  obtain ⟨j₁, hj₁S, hj₁_max⟩ := Finset.exists_max_image ({j | g j ≠ 0} : Finset κ)
    (fun j => h j / g j) ⟨j₀, by simp [hgj₀]⟩
  have hgj₁ : g j₁ ≠ 0 := by simpa using hj₁S
  have hmax_pos : 0 < h j₁ / g j₁ := hh_pos.trans_le (hj₁_max j₀ (by simp [hgj₀]))
  have hhj₁ : h j₁ ≠ 0 := fun h0 => by simp [h0] at hmax_pos
  let t : K := g j₁ / h j₁
  have ht_pos : 0 < t := by
    rw [show t = (h j₁ / g j₁)⁻¹ from (inv_div _ _).symm]
    exact inv_pos.mpr hmax_pos
  let g' : κ → K := g - t • h
  have hg'_eq_zero : g' = 0 := by
    by_contra hg'_ne
    have hg'_sub (j : κ) (hj : g' j ≠ 0) : g j ≠ 0 := fun hgj0 => hj <| by
      have hhj0 : h j = 0 := by_contra fun hnz => hsub j hnz hgj0
      simp [g', hgj0, hhj0]
    have hg'_conf : Conformal g' :=
      ⟨W.sub_mem hg_mem (W.smul_mem t hh_mem), hg'_ne, fun j hgj' => by
        have hgj := hg'_sub j hgj'
        obtain ⟨hzj, hgz_pos⟩ := hg_conf j hgj
        have hprod_le : t * (h j / g j) ≤ 1 :=
          (mul_le_mul_of_nonneg_left (hj₁_max j (by simp [hgj])) ht_pos.le).trans_eq
            (by rw [div_mul_div_cancel₀ hhj₁, div_self hgj₁])
        have hdecomp : g' j / g j = 1 - t * (h j / g j) := by
          simp only [g', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hgj]
        have hratio_pos : 0 < g' j / g j :=
          lt_of_le_of_ne (by linarith) (div_ne_zero hgj' hgj).symm
        have hsame : g' j * z j = (g' j / g j) * (g j * z j) := by field_simp [hgj]
        exact ⟨hzj, hsame ▸ mul_pos hratio_pos hgz_pos⟩⟩
    exact (hg_min g' hg'_conf).not_gt
      (suppCard_lt_of_subset_of_zero hg'_sub hgj₁ (by simp [g', t, div_mul_cancel₀ _ hhj₁]))
  exact fun j hgj hhj0 => hgj (by simpa [g', hhj0] using congrFun hg'_eq_zero j)

/-- **Conformal circuit decomposition:** over any linearly ordered field, every `z ∈ W` is a sum of
at most `Fintype.card κ` circuits of `W`, each supported inside `supp(z)` and strictly sign-aligned
with `z` on its own support. -/
theorem exists_conformal_circuit_sum {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) (z : κ → K) (hz : z ∈ W) :
    ∃ pcs : List (κ → K),
      pcs.length ≤ Fintype.card κ ∧
      pcs.sum = z ∧
      ∀ g ∈ pcs, IsSubspaceCircuit W g ∧
        ∀ j, g j ≠ 0 → z j ≠ 0 ∧ 0 < g j * z j := by
  suffices haux : ∀ s, ∀ z : κ → K, z ∈ W → suppCard z = s →
      ∃ pcs : List (κ → K), pcs.length ≤ s ∧ pcs.sum = z ∧
        ∀ g ∈ pcs, IsSubspaceCircuit W g ∧ ∀ j, g j ≠ 0 → z j ≠ 0 ∧ 0 < g j * z j by
    obtain ⟨pcs, hlen, hsum, hmem⟩ := haux (suppCard z) z hz rfl
    exact ⟨pcs, hlen.trans (Finset.card_filter_le _ _), hsum, hmem⟩
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro z hz hs
    by_cases hz0 : z = 0
    · exact ⟨[], Nat.zero_le _, hz0 ▸ List.sum_nil, fun _ h => nomatch h⟩
    · obtain ⟨g₀, hg₀_circ, hg₀_conf⟩ := exists_conformal_circuit_of_ne_zero W hz hz0
      obtain ⟨j₀, hj₀⟩ : ∃ j₀, g₀ j₀ ≠ 0 := Function.ne_iff.mp hg₀_circ.ne_zero
      obtain ⟨j₁, hj₁S, hj₁_min⟩ := Finset.exists_min_image ({j | g₀ j ≠ 0} : Finset κ)
        (fun j => z j / g₀ j) ⟨j₀, by simp [hj₀]⟩
      have hgj₁ : g₀ j₁ ≠ 0 := by simpa using hj₁S
      let α : K := z j₁ / g₀ j₁
      have hα_pos : 0 < α := by
        rw [show α = g₀ j₁ * z j₁ / (g₀ j₁ * g₀ j₁) from
          (mul_div_mul_left (z j₁) (g₀ j₁) hgj₁).symm]
        exact div_pos (hg₀_conf j₁ hgj₁).2 (mul_self_pos.mpr hgj₁)
      let g₁ : κ → K := α • g₀
      let z' : κ → K := z - g₁
      have hg₁_circ : IsSubspaceCircuit W g₁ := hg₀_circ.smul hα_pos.ne'
      have hg₁_conf (j : κ) (hgj₁' : g₁ j ≠ 0) : z j ≠ 0 ∧ 0 < g₁ j * z j := by
        obtain ⟨hzj, hpos⟩ := hg₀_conf j fun h0 => hgj₁' (by simp [g₁, h0])
        exact ⟨hzj,
          by simpa only [g₁, Pi.smul_apply, smul_eq_mul, mul_assoc] using mul_pos hα_pos hpos⟩
      have hz'_align (j : κ) (hzj' : z' j ≠ 0) : z j ≠ 0 ∧ 0 < z' j * z j := by
        by_cases hgj : g₀ j = 0
        · have heq : z' j = z j := by simp [z', g₁, hgj]
          exact ⟨heq ▸ hzj', heq ▸ mul_self_pos.mpr (heq ▸ hzj')⟩
        · obtain ⟨hzj, hgz_pos⟩ := hg₀_conf j hgj
          have hfac : z' j = (z j / g₀ j - α) * g₀ j := by
            simp only [z', g₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
              div_mul_cancel₀ _ hgj]
          have hdiff_pos : 0 < z j / g₀ j - α :=
            lt_of_le_of_ne (sub_nonneg.mpr (hj₁_min j (by simp [hgj])))
              fun h0 => hzj' (by rw [hfac, ← h0, zero_mul])
          exact ⟨hzj, by simpa only [hfac, mul_assoc] using mul_pos hdiff_pos hgz_pos⟩
      have hz'_lt : suppCard z' < s :=
        hs ▸ suppCard_lt_of_subset_of_zero (fun j hj => (hz'_align j hj).1)
          (hg₀_conf j₁ hgj₁).1 (by simp [z', g₁, α, div_mul_cancel₀ _ hgj₁])
      obtain ⟨pcs', hlen', hsum', hmem'⟩ :=
        ih (suppCard z') hz'_lt z' (W.sub_mem hz hg₁_circ.mem) rfl
      refine ⟨g₁ :: pcs', Nat.succ_le_of_lt (hlen'.trans_lt hz'_lt), by simp [z', hsum'],
        fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg_in
      · exact ⟨hg₁_circ, hg₁_conf⟩
      · obtain ⟨hg_c, hg_z'⟩ := hmem' g hg_in
        refine ⟨hg_c, fun j hgj => ?_⟩
        obtain ⟨hz'j, hpos'⟩ := hg_z' j hgj
        obtain ⟨hzj, halign⟩ := hz'_align j hz'j
        have hid : g j * z j = (g j * z' j) * (z' j * z j) / (z' j ^ 2) := by field_simp [hz'j]
        exact ⟨hzj, hid ▸ div_pos (mul_pos hpos' halign) (sq_pos_of_ne_zero hz'j)⟩

/-! ### Orthogonal Complement Duality over Linearly Ordered Fields -/

private theorem disjoint_dotOrthogonal {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) : Disjoint W (dotOrthogonal W) := by
  rw [Submodule.disjoint_def]
  intro x hx hx_orth
  exact dotProduct_self_eq_zero.mp (hx_orth x hx)

private theorem finrank_add_finrank_dotOrthogonal {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) :
    Module.finrank K W + Module.finrank K (dotOrthogonal W) = Fintype.card κ := by
  -- Map `u : κ → K` to `(w : W ↦ u ⬝ᵥ w.val)`; its kernel is `dotOrthogonal W`.
  let phi : (κ → K) →ₗ[K] Module.Dual K W :=
    { toFun := fun u =>
        { toFun := fun w => u ⬝ᵥ w.val
          map_add' := fun a b => dotProduct_add u a.val b.val
          map_smul' := fun c a => by simp [dotProduct_smul] }
      map_add' := fun u v => LinearMap.ext fun w => add_dotProduct u v w.val
      map_smul' := fun c u => LinearMap.ext fun w => by simp [smul_dotProduct] }
  have hker : LinearMap.ker phi = dotOrthogonal W := by
    ext u
    simp [phi, LinearMap.mem_ker, LinearMap.ext_iff]
  have hrn := phi.finrank_range_add_finrank_ker
  rw [hker, Module.finrank_fintype_fun_eq_card] at hrn
  have hle_dual : Module.finrank K (LinearMap.range phi) ≤ Module.finrank K W :=
    (Submodule.finrank_le (LinearMap.range phi)).trans_eq
      (Subspace.dual_finrank_eq (K := K) (V := W))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (dotOrthogonal W)
  rw [(disjoint_dotOrthogonal W).eq_bot, finrank_bot, add_zero] at hsup
  have hle_top : Module.finrank K (W ⊔ dotOrthogonal W : Submodule K (κ → K)) ≤ Fintype.card κ :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card K)
  omega

/-- Double orthogonal complement identity `dotOrthogonal (dotOrthogonal W) = W` over any linearly
ordered field. -/
theorem dotOrthogonal_dotOrthogonal {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) :
    dotOrthogonal (dotOrthogonal W) = W := by
  have hle : W ≤ dotOrthogonal (dotOrthogonal W) := fun w hw u hu => by
    rw [dotProduct_comm]
    exact hu w hw
  have hcard1 := finrank_add_finrank_dotOrthogonal W
  have hcard2 := finrank_add_finrank_dotOrthogonal (dotOrthogonal W)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Over any linearly ordered field, `W ⊔ dotOrthogonal W = ⊤`. -/
theorem sup_dotOrthogonal_eq_top {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) :
    W ⊔ dotOrthogonal W = ⊤ := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (dotOrthogonal W)
  rw [(disjoint_dotOrthogonal W).eq_bot, finrank_bot, add_zero,
    finrank_add_finrank_dotOrthogonal W] at hsup
  exact Submodule.eq_top_of_finrank_eq (hsup.trans (Module.finrank_fintype_fun_eq_card K).symm)

/-- The dot-product orthogonal complement of `range Aᵀ` is `ker A`. -/
theorem dotOrthogonal_range_transpose {ι κ K : Type*} [Fintype ι] [Fintype κ] [Field K]
    (A : Matrix ι κ K) :
    dotOrthogonal (LinearMap.range Aᵀ.mulVecLin) = LinearMap.ker A.mulVecLin := by
  classical
  ext u
  simp only [mem_dotOrthogonal_iff, LinearMap.mem_range, mulVecLin_apply,
    forall_exists_index, forall_apply_eq_imp_iff, LinearMap.mem_ker]
  constructor
  · intro h
    ext i
    have hi := h (Pi.single i 1)
    rw [dotProduct_mulVec, vecMul_transpose] at hi
    simpa [dotProduct, Pi.single_apply] using hi
  · intro hu y
    rw [dotProduct_mulVec, vecMul_transpose, hu, zero_dotProduct]

/-- Over a linearly ordered field, the dot-product orthogonal complement of `ker A` is
`range Aᵀ`. -/
theorem dotOrthogonal_ker_mulVecLin {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix ι κ K) :
    dotOrthogonal (LinearMap.ker A.mulVecLin) = LinearMap.range Aᵀ.mulVecLin := by
  rw [← dotOrthogonal_range_transpose A, dotOrthogonal_dotOrthogonal]

/-- From any `u ∈ W` with `u i ≠ 0`, conformal circuit decomposition yields a single circuit `g`
of `W` conformal with `u` and satisfying `g i ≠ 0`. -/
private theorem exists_conformal_circuit_ne_zero_at {κ K : Type*} [Finite κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) {u : κ → K} (hu : u ∈ W) {i : κ} (hui : u i ≠ 0) :
    ∃ g : κ → K, IsSubspaceCircuit W g ∧
      (∀ k, g k ≠ 0 → u k ≠ 0 ∧ 0 < g k * u k) ∧ g i ≠ 0 := by
  have := Fintype.ofFinite κ
  obtain ⟨pcs, -, hsum, hpcs⟩ := exists_conformal_circuit_sum W u hu
  obtain ⟨g, hg_in, hgi⟩ : ∃ g ∈ pcs, g i ≠ 0 := by
    by_contra! hall
    refine hui (hsum ▸ (list_sum_apply pcs i).trans (List.sum_eq_zero fun x hx => ?_))
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    exact hall g hg
  obtain ⟨hg_circ, hg_conf⟩ := hpcs g hg_in
  exact ⟨g, hg_circ, hg_conf, hgi⟩

/-- Given a circuit `g` of `W` and distinct `i ≠ j` in `supp(g)`, there exists `u ∈ dotOrthogonal W`
with `u i = 1` that vanishes on `supp(g) \ {i, j}`. -/
private theorem exists_dual_vector_isolating_pair {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {W : Submodule K (κ → K)} {g : κ → K} (hg : IsSubspaceCircuit W g)
    {i j : κ} (hij : i ≠ j) (hgi : g i ≠ 0) (hgj : g j ≠ 0) :
    ∃ u ∈ dotOrthogonal W, u i = 1 ∧ ∀ k, g k ≠ 0 → k ≠ i → k ≠ j → u k = 0 := by
  classical
  let R : Finset κ := ((univ.filter fun k : κ => g k ≠ 0).erase i).erase j
  let spanBasis : Submodule K (κ → K) :=
    Submodule.span K (Set.image (fun k : κ => Pi.single k (1 : K)) (R : Set κ))
  have hs_supp : ∀ x ∈ spanBasis, ∀ k, k ∉ R → x k = 0 := fun x hx k hk => by
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      exact Pi.single_eq_of_ne (fun (h : k = r) => hk (h ▸ hr)) _
    | zero => rfl
    | add _ _ _ _ hx hy => simp [hx, hy]
    | smul _ _ _ hx => simp [hx]
  have hnot_mem : Pi.single i (1 : K) ∉ W ⊔ spanBasis := fun hmem => by
    obtain ⟨w, hwW, s, hsR, hws⟩ := Submodule.mem_sup.mp hmem
    have hwi : w i = 1 := by simpa [hs_supp s hsR i (by simp [R])] using congrFun hws i
    have hwj : w j = 0 := by
      simpa [hs_supp s hsR j (Finset.notMem_erase j _), Pi.single_eq_of_ne hij.symm]
        using congrFun hws j
    have hw_sub (k : κ) (hwk : w k ≠ 0) : g k ≠ 0 := by
      by_cases hki : k = i
      · exact hki ▸ hgi
      by_cases hkR : k ∈ R
      · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hkR))).2
      · exact False.elim (hwk (by
          simpa [hs_supp s hsR k hkR, Pi.single_eq_of_ne hki] using congrFun hws k))
    exact hg.minimal_supp w hwW (fun h0 => by simp [h0] at hwi) hw_sub j hgj hwj
  obtain ⟨u₀, hu₀, hu₀i⟩ : ∃ u ∈ dotOrthogonal (W ⊔ spanBasis), u i ≠ 0 := by
    by_contra! hall0
    refine hnot_mem (dotOrthogonal_dotOrthogonal (W ⊔ spanBasis) ▸ fun u hu => ?_)
    simpa [dotProduct, Pi.single_apply] using hall0 u hu
  refine ⟨(u₀ i)⁻¹ • u₀, fun w hw => ?_, inv_mul_cancel₀ hu₀i, fun k hgk hki hkj => ?_⟩
  · rw [smul_dotProduct, hu₀ w (Submodule.mem_sup_left hw), smul_zero]
  · have hkR : k ∈ R := by simp [R, hgk, hki, hkj]
    have h0 := hu₀ (Pi.single k 1) (Submodule.mem_sup_right (Submodule.subset_span ⟨k, hkR, rfl⟩))
    simp [show u₀ k = 0 by simpa [dotProduct, Pi.single_apply] using h0]

/-- One-way circuit imbalance transfer from `dotOrthogonal W` to `W`. -/
private theorem hasCircuitImbalanceLe_of_dotOrthogonal {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {W : Submodule K (κ → K)} {κBound : K}
    (hOrth : HasCircuitImbalanceLe (dotOrthogonal W) κBound) :
    HasCircuitImbalanceLe W κBound := by
  classical
  obtain ⟨h1, hbound⟩ := hOrth
  refine ⟨h1, fun g hg i j hgj => ?_⟩
  by_cases hij : i = j
  · subst hij
    simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg (g i))
  by_cases hgi : g i = 0
  · simp only [hgi, abs_zero]
    exact mul_nonneg (zero_le_one.trans h1) (abs_nonneg _)
  obtain ⟨u, hu_mem, hui, huR⟩ := exists_dual_vector_isolating_pair hg hij hgi hgj
  obtain ⟨h, hh_circ, hh_conf, hhi⟩ :=
    exists_conformal_circuit_ne_zero_at (dotOrthogonal W) hu_mem (hui ▸ one_ne_zero)
  have hhR : ∀ k, g k ≠ 0 → k ≠ i → k ≠ j → h k = 0 := fun k hgk hki hkj => by
    by_contra hhk
    exact (hh_conf k hhk).left (huR k hgk hki hkj)
  have hdot : g ⬝ᵥ h = 0 := dotProduct_comm h g ▸ hh_circ.mem g hg.mem
  have htwo : g i * h i + g j * h j = 0 := by
    rw [dotProduct, ← Finset.add_sum_erase univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.sum_eq_zero fun k hk => ?_, add_zero] at hdot
    · exact hdot
    · by_cases hgk : g k = 0
      · rw [hgk, zero_mul]
      · rw [hhR k hgk (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
          (Finset.ne_of_mem_erase hk), mul_zero]
  have habs_eq : |g i| * |h i| = |g j| * |h j| := by
    rw [← abs_mul, eq_neg_of_add_eq_zero_left htwo, abs_neg, abs_mul]
  have hmul : |g i| * |h i| ≤ (κBound * |g j|) * |h i| :=
    calc |g i| * |h i| = |g j| * |h j| := habs_eq
      _ ≤ |g j| * (κBound * |h i|) :=
          mul_le_mul_of_nonneg_left (hbound h hh_circ j i hhi) (abs_nonneg _)
      _ = (κBound * |g j|) * |h i| := by ring
  exact le_of_mul_le_mul_right hmul (abs_pos.mpr hhi)

/-- **Orthogonal circuit-imbalance duality:** a subspace and its dot-product orthogonal complement
have identical circuit imbalance bounds over any linearly ordered field. -/
theorem hasCircuitImbalanceLe_dotOrthogonal_iff {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) (κBound : K) :
    HasCircuitImbalanceLe (dotOrthogonal W) κBound ↔ HasCircuitImbalanceLe W κBound :=
  ⟨hasCircuitImbalanceLe_of_dotOrthogonal,
   fun h => hasCircuitImbalanceLe_of_dotOrthogonal (by rwa [dotOrthogonal_dotOrthogonal])⟩

/-- **Primal–dual circuit imbalance equality (`κ(ker A) = κ(range Aᵀ)`):** the kernel of `A` and
the column space of `Aᵀ` satisfy identical circuit imbalance bounds. -/
theorem circuitImbalance_eq_dual {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix ι κ K) (κBound : K) :
    HasCircuitImbalanceLe (LinearMap.ker A.mulVecLin) κBound ↔
      HasCircuitImbalanceLe (LinearMap.range Aᵀ.mulVecLin) κBound := by
  rw [← dotOrthogonal_range_transpose A]
  exact hasCircuitImbalanceLe_dotOrthogonal_iff (LinearMap.range Aᵀ.mulVecLin) κBound

/-- Uniform bound `Δ` on the absolute value of every square subdeterminant of an integer matrix. -/
@[expose] def HasMaxSubdetLe {ι κ : Type*} (A : Matrix ι κ ℤ) (Δ : ℕ) : Prop :=
  ∀ (k : ℕ) (rSub : Fin k → ι) (cSub : Fin k → κ),
    Function.Injective rSub → Function.Injective cSub →
      |(A.submatrix rSub cSub).det| ≤ (Δ : ℤ)

/-- Every matrix satisfying `HasMaxSubdetLe A Δ` automatically satisfies `1 ≤ Δ`, obtained from the
`0 × 0` subdeterminant (`|(1 : ℤ)| = 1`). -/
theorem HasMaxSubdetLe.one_le {ι κ : Type*} {A : Matrix ι κ ℤ} {Δ : ℕ}
    (hΔ : HasMaxSubdetLe A Δ) : 1 ≤ Δ := by
  have h0 := hΔ 0 Fin.elim0 Fin.elim0
    (Function.injective_of_subsingleton Fin.elim0)
    (Function.injective_of_subsingleton Fin.elim0)
  simp only [Matrix.det_fin_zero, abs_one] at h0
  exact_mod_cast h0

/-- Columns of `AK` indexed by a proper subset `cSub` of `supp(g)` omitting `j ∈ supp(g)` are
linearly independent whenever `g` is a circuit of `ker(AK)`. -/
private theorem circuit_support_erase_linearIndependent {ι κ K : Type*} [Fintype κ]
    [Field K] (AK : Matrix ι κ K) {g : κ → K}
    (hg : IsSubspaceCircuit (LinearMap.ker AK.mulVecLin) g)
    {j : κ} (hgj : g j ≠ 0) {k : ℕ} {cSub : Fin k → κ} (hcSub_inj : Function.Injective cSub)
    (hcSub_supp : ∀ a, g (cSub a) ≠ 0) (hj_not_cSub : ∀ a, cSub a ≠ j) :
    LinearIndependent K (fun a : Fin k => fun r : ι => AK r (cSub a)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coeff hcomb
  by_contra! hne
  obtain ⟨a₀, ha₀⟩ := hne
  let w : κ → K := Function.extend cSub coeff (0 : κ → K)
  have hw_cSub : ∀ a : Fin k, w (cSub a) = coeff a := hcSub_inj.extend_apply coeff (0 : κ → K)
  have hw_out : ∀ c, (¬∃ a : Fin k, cSub a = c) → w c = 0 := fun c hc =>
    Function.extend_apply' coeff (0 : κ → K) c hc
  have hw_ne : w ≠ 0 := fun h0 => ha₀ (by simpa [hw_cSub a₀] using congrFun h0 (cSub a₀))
  have hwj : w j = 0 := hw_out j fun ⟨a, ha⟩ => hj_not_cSub a ha
  have hw_sub : ∀ c, w c ≠ 0 → g c ≠ 0 := fun c hwc => by
    by_cases hc : ∃ a : Fin k, cSub a = c
    · obtain ⟨a, rfl⟩ := hc
      exact hcSub_supp a
    · exact False.elim (hwc (hw_out c hc))
  have hw_ker : w ∈ LinearMap.ker AK.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    ext r
    simp only [mulVec, dotProduct, Pi.zero_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (univ.image cSub)) fun c _ hc => by
        simp [hw_out c (by simpa using hc)],
      Finset.sum_image fun _ _ _ _ hab => hcSub_inj hab]
    simpa [hw_cSub, mul_comm] using congrFun hcomb r
  exact hg.minimal_supp w hw_ker hw_ne hw_sub j hgj hwj

/-- Any `k` linearly independent columns of `AK` contain a nonsingular `k × k` row submatrix. -/
private theorem exists_nonsing_rowSub_of_col_li {ι κ K : Type*} [Finite ι]
    [Field K] (AK : Matrix ι κ K) {k : ℕ} {cSub : Fin k → κ}
    (hcol_li : LinearIndependent K (fun a : Fin k => fun r : ι => AK r (cSub a))) :
    ∃ rSub : Fin k → ι, Function.Injective rSub ∧ (AK.submatrix rSub cSub).det ≠ 0 := by
  have := Fintype.ofFinite ι
  let M : Matrix ι (Fin k) K := AK.submatrix id cSub
  have hrank_M : M.rank = k := by
    rw [← finrank_span_range_col, show M.col = fun a r => AK r (cSub a) from rfl,
      finrank_span_eq_card hcol_li, Fintype.card_fin]
  obtain ⟨rRaw, cRaw, hrRaw_inj, -, hdetRaw_ne⟩ := Matrix.exists_submatrix_det_ne_zero M
  let eRk : Fin k ≃ Fin M.rank := finCongr hrank_M.symm
  refine ⟨rRaw ∘ eRk, hrRaw_inj.comp eRk.injective, fun hdet0 => ?_⟩
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
  apply hdetRaw_ne (Matrix.exists_vecMul_eq_zero_iff.mp ⟨v ∘ eRk.symm, ?_, ?_⟩)
  · intro h0
    exact hv_ne (funext fun t => by simpa using congrFun h0 (eRk t))
  · ext b
    simp only [vecMul, dotProduct, submatrix_apply, Function.comp_apply, Pi.zero_apply]
    rw [← eRk.sum_comp]
    simpa [M, vecMul, dotProduct] using congrFun hv0 (cRaw b)

/-- **Cramer–subdeterminant upper bound (`κ(ker A) ≤ Δ(A)`):** for any integer matrix `A` whose
square subdeterminants have magnitude at most `Δ ≥ 1`, the circuit imbalance of `ker(A)` over any
linearly ordered field `K` is bounded by `Δ`. -/
theorem circuitImbalance_le_maxSubdet {ι κ K : Type*} [Finite ι] [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix ι κ ℤ) {Δ : ℕ} (hΔ : HasMaxSubdetLe A Δ) :
    HasCircuitImbalanceLe (LinearMap.ker (A.map (Int.cast : ℤ → K)).mulVecLin) (Δ : K) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hΔ1 : 1 ≤ Δ := hΔ.one_le
  set AK : Matrix ι κ K := A.map (Int.cast : ℤ → K)
  refine ⟨by exact_mod_cast hΔ1, fun g hg i j hgj => ?_⟩
  by_cases hij : i = j
  · subst hij
    simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hΔ1 : (1 : K) ≤ Δ) (abs_nonneg (g i))
  by_cases hgi : g i = 0
  · simp only [hgi, abs_zero]
    positivity
  let S' : Finset κ := (univ.filter fun c : κ => g c ≠ 0).erase j
  let k : ℕ := S'.card
  let e : Fin k ≃ S' := (Fintype.equivFinOfCardEq (Fintype.card_coe S')).symm
  let cSub : Fin k → κ := fun a => (e a).val
  have hcSub_inj : Function.Injective cSub := fun a b hab => e.injective (Subtype.ext hab)
  have hj_not_cSub : ∀ a : Fin k, cSub a ≠ j := fun a => (Finset.mem_erase.mp (e a).property).1
  have hcol_li := circuit_support_erase_linearIndependent AK hg hgj hcSub_inj
    (fun a => (Finset.mem_filter.mp (Finset.mem_of_mem_erase (e a).property)).2) hj_not_cSub
  obtain ⟨rSub, hrSub_inj, hBK_det_ne⟩ := exists_nonsing_rowSub_of_col_li AK hcol_li
  let BK : Matrix (Fin k) (Fin k) K := AK.submatrix rSub cSub
  have hdet_cast (f : Fin k → κ) :
      (AK.submatrix rSub f).det = (((A.submatrix rSub f).det : ℤ) : K) :=
    ((Int.castRingHom K).map_det (A.submatrix rSub f)).symm
  have hB_abs_ge : (1 : K) ≤ |BK.det| := by
    rw [hdet_cast cSub]
    exact_mod_cast Int.one_le_abs fun h0 => hBK_det_ne (by rw [hdet_cast cSub, h0, Int.cast_zero])
  let a₀ : Fin k := e.symm ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_filter.mpr ⟨mem_univ i, hgi⟩⟩⟩
  have hcSub_a₀ : cSub a₀ = i := by simp [cSub, a₀]
  let colJ : Fin k → K := fun t => -g j * AK (rSub t) j
  have hBg : BK *ᵥ (fun a : Fin k => g (cSub a)) = colJ := funext fun t => by
    have hrow : ∑ c : κ, AK (rSub t) c * g c = 0 :=
      congrFun (show AK *ᵥ g = 0 by simpa using hg.mem) (rSub t)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.sum_subset (Finset.erase_subset_erase j (Finset.subset_univ _))
        (fun c hc_er hc_not => by
          have hgc : g c = 0 := by_contra fun hnz =>
            hc_not (Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hc_er).1, Finset.mem_filter.mpr ⟨mem_univ c, hnz⟩⟩)
          simp [hgc]),
      ← Finset.sum_coe_sort S', ← Equiv.sum_comp e] at hrow
    simp only [BK, colJ, mulVec, dotProduct, submatrix_apply]
    linarith
  have hcramer : BK.det * g i = (BK.updateCol a₀ colJ).det := by
    rw [← hcSub_a₀, ← cramer_apply, ← hBg, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul,
      smul_mulVec, one_mulVec]
    rfl
  let cSub' : Fin k → κ := Function.update cSub a₀ j
  have hcSub'_inj : Function.Injective cSub' := fun u v huv => by
    by_cases hu : u = a₀ <;> by_cases hv : v = a₀
    · exact hu.trans hv.symm
    · exact (hj_not_cSub v (by simpa [cSub', hu, hv] using huv.symm)).elim
    · exact (hj_not_cSub u (by simpa [cSub', hu, hv] using huv)).elim
    · exact hcSub_inj (by simpa [cSub', hu, hv] using huv)
  have hupd_eq : (BK.updateCol a₀ colJ).det =
      (-g j) * (((A.submatrix rSub cSub').det : ℤ) : K) := by
    have hmat : BK.updateCol a₀ colJ =
        (AK.submatrix rSub cSub').updateCol a₀
          ((-g j) • fun t => (AK.submatrix rSub cSub') t a₀) :=
      Matrix.ext fun t b => by
        by_cases hb : b = a₀
        · subst hb
          simp [colJ, cSub']
        · simp [BK, cSub', hb]
    rw [hmat, det_updateCol_smul, updateCol_eq_self, hdet_cast cSub']
  calc |g i| = 1 * |g i| := (one_mul _).symm
    _ ≤ |BK.det| * |g i| := mul_le_mul_of_nonneg_right hB_abs_ge (abs_nonneg _)
    _ = |g j| * |(((A.submatrix rSub cSub').det : ℤ) : K)| := by
        rw [← abs_mul, hcramer, hupd_eq, abs_mul, abs_neg]
    _ ≤ (Δ : K) * |g j| := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast hΔ k rSub cSub' hrSub_inj hcSub'_inj) (abs_nonneg _)

/-! ## Section 2: Convex QP KKT Cross-Monotonicity & Circuit-Imbalance Active-Set Crossover -/

/-- **Convex QP KKT cross-monotonicity identity:** for any matrix `Q` (specializing at `Q = 0` to
linear programming), any primal-dual feasible point `(x, y, s)` and any primal-dual optimal point
`(xStar, yStar, sStar)` satisfying complementary slackness `xStar ⬝ᵥ sStar = 0`, we have
`xStar ⬝ᵥ s + sStar ⬝ᵥ x + (x - xStar) ⬝ᵥ (Q *ᵥ (x - xStar)) = x ⬝ᵥ s`. -/
theorem convexQP_kkt_cross_identity {ι κ K : Type*} [Fintype ι] [Fintype κ] [CommRing K]
    (Q : Matrix κ κ K) (A : Matrix ι κ K) (b : ι → K) (c : κ → K)
    (x xStar s sStar : κ → K) (y yStar : ι → K)
    (hAx : A *ᵥ x = b) (hAxStar : A *ᵥ xStar = b)
    (hDual : Q *ᵥ x - Aᵀ *ᵥ y - s = -c)
    (hDualStar : Q *ᵥ xStar - Aᵀ *ᵥ yStar - sStar = -c)
    (hComp : xStar ⬝ᵥ sStar = 0) :
    xStar ⬝ᵥ s + sStar ⬝ᵥ x + (x - xStar) ⬝ᵥ (Q *ᵥ (x - xStar)) = x ⬝ᵥ s := by
  have hQdiff : Q *ᵥ (x - xStar) = Aᵀ *ᵥ (y - yStar) + (s - sStar) := by
    have hsub := congrArg₂ (· - ·) hDual hDualStar
    simp only [sub_neg_eq_add, neg_add_cancel] at hsub
    rw [mulVec_sub, mulVec_sub]
    ext j
    have hj := congrFun hsub j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hj ⊢
    calc (Q *ᵥ x) j - (Q *ᵥ xStar) j
        = ((Q *ᵥ x) j - (Aᵀ *ᵥ y) j - s j - ((Q *ᵥ xStar) j - (Aᵀ *ᵥ yStar) j - sStar j)) +
            ((Aᵀ *ᵥ y) j - (Aᵀ *ᵥ yStar) j + (s j - sStar j)) := by ring
      _ = (Aᵀ *ᵥ y) j - (Aᵀ *ᵥ yStar) j + (s j - sStar j) := by rw [hj, zero_add]
  have horth : (x - xStar) ⬝ᵥ (Aᵀ *ᵥ (y - yStar)) = 0 := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_sub, hAx, hAxStar, sub_self, zero_dotProduct]
  rw [hQdiff, dotProduct_add, horth, zero_add, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hComp, sub_zero, dotProduct_comm x sStar]
  ring

private theorem single_le_dotProduct_of_nonneg {κ K : Type*} [Fintype κ]
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {u v : κ → K} (hu : 0 ≤ u) (hv : 0 ≤ v) (j : κ) :
    u j * v j ≤ u ⬝ᵥ v :=
  Finset.single_le_sum (fun k _ => mul_nonneg (hu k) (hv k)) (Finset.mem_univ j)

/-- **PSD convex QP coordinate and curvature bounds:** for any positive semidefinite `Q` (including
rank-deficient `Q` and `Q = 0`), any nonnegative KKT-feasible `(x, y, s)` bounds the curvature gap
`(x - xStar) ⬝ᵥ (Q *ᵥ (x - xStar)) ≤ x ⬝ᵥ s` and every coordinate of `xStar` and `sStar`. -/
theorem convexQP_kkt_coord_bounds {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {Q : Matrix κ κ K} {A : Matrix ι κ K} {b : ι → K} {c : κ → K}
    {x xStar s sStar : κ → K} {y yStar : ι → K}
    (hPSD : ∀ d : κ → K, 0 ≤ d ⬝ᵥ (Q *ᵥ d))
    (hx : 0 ≤ x) (hs : 0 ≤ s) (hxStar : 0 ≤ xStar) (hsStar : 0 ≤ sStar)
    (hAx : A *ᵥ x = b) (hAxStar : A *ᵥ xStar = b)
    (hDual : Q *ᵥ x - Aᵀ *ᵥ y - s = -c)
    (hDualStar : Q *ᵥ xStar - Aᵀ *ᵥ yStar - sStar = -c)
    (hComp : xStar ⬝ᵥ sStar = 0) :
    (x - xStar) ⬝ᵥ (Q *ᵥ (x - xStar)) ≤ x ⬝ᵥ s ∧
      (∀ j, 0 < s j → xStar j ≤ (x ⬝ᵥ s) / s j) ∧
      (∀ j, 0 < x j → sStar j ≤ (x ⬝ᵥ s) / x j) := by
  have hid := convexQP_kkt_cross_identity Q A b c x xStar s sStar y yStar
    hAx hAxStar hDual hDualStar hComp
  have hxs_nonneg : 0 ≤ xStar ⬝ᵥ s :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hxStar k) (hs k)
  have hsx_nonneg : 0 ≤ sStar ⬝ᵥ x :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hsStar k) (hx k)
  have hq_nonneg : 0 ≤ (x - xStar) ⬝ᵥ (Q *ᵥ (x - xStar)) := hPSD (x - xStar)
  refine ⟨by linarith, fun j hsj => ?_, fun j hxj => ?_⟩
  · rw [le_div_iff₀ hsj]
    have hterm := single_le_dotProduct_of_nonneg hxStar hs j
    linarith
  · rw [le_div_iff₀ hxj]
    have hterm := single_le_dotProduct_of_nonneg hsStar hx j
    linarith

private theorem eq_zero_of_dotProduct_eq_zero_of_pos {κ K : Type*} [Fintype κ]
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {u v : κ → K} (hu : 0 ≤ u) (hv : 0 ≤ v) (hdot : u ⬝ᵥ v = 0) {i : κ} (hvi : 0 < v i) :
    u i = 0 :=
  (mul_eq_zero.mp (le_antisymm (hdot ▸ single_le_dotProduct_of_nonneg hu hv i)
    (mul_nonneg (hu i) (hv i)))).resolve_right hvi.ne'

/-- Subspace-level active-set lemma shared by primal circuit and dual cocircuit crossover: given a
circuit `g` of `W` normalized with `g i = 1` that is orthogonal to `u - uStar`, cross-orthogonality
`(v - vStar) ⬝ᵥ (u - uStar) = 0`, and complementary slackness `uStar ⬝ᵥ vStar = 0`, a strict gap at
coordinate `i` forces `0 < uStar i`, hence `vStar i = 0`. -/
private theorem active_set_zero_of_subspace_circuit {κ K : Type*} [Fintype κ] [DecidableEq κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {W : Submodule K (κ → K)} {u uStar v vStar g : κ → K} {κBound : K} {i : κ}
    (hκ : HasCircuitImbalanceLe W κBound)
    (hg : IsSubspaceCircuit W g) (hgi : g i = 1)
    (hu_nonneg : 0 ≤ u) (hv_pos : ∀ j, 0 < v j)
    (huStar_nonneg : 0 ≤ uStar) (hvStar_nonneg : 0 ≤ vStar)
    (horth_vu : (v - vStar) ⬝ᵥ (u - uStar) = 0)
    (hg_orth : g ⬝ᵥ (u - uStar) = 0)
    (hComp : vStar ⬝ᵥ uStar = 0)
    (hCert : κBound * ∑ j ∈ univ.erase i, (u j + (v ⬝ᵥ u) / v j) < u i) :
    vStar i = 0 := by
  have hid_vu : vStar ⬝ᵥ u + uStar ⬝ᵥ v = v ⬝ᵥ u := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hComp, sub_zero,
      dotProduct_comm v uStar] at horth_vu
    linarith
  have hv_nonneg : 0 ≤ v := fun j => (hv_pos j).le
  have hvu_nonneg : 0 ≤ vStar ⬝ᵥ u :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hvStar_nonneg j) (hu_nonneg j)
  have huStar_le : ∀ j, uStar j ≤ (v ⬝ᵥ u) / v j := fun j => by
    rw [le_div_iff₀ (hv_pos j)]
    have hterm := single_le_dotProduct_of_nonneg huStar_nonneg hv_nonneg j
    linarith
  have hsplit : (u i - uStar i) + ∑ j ∈ univ.erase i, g j * (u j - uStar j) = 0 := by
    rw [dotProduct, ← Finset.add_sum_erase univ _ (Finset.mem_univ i), hgi, one_mul] at hg_orth
    exact hg_orth
  have hdiff_le : u i - uStar i ≤ κBound * ∑ j ∈ univ.erase i, (u j + (v ⬝ᵥ u) / v j) := by
    have heq : u i - uStar i = ∑ j ∈ univ.erase i, (-g j) * (u j - uStar j) := by
      sum_ring [eq_neg_of_add_eq_zero_left hsplit]
    rw [heq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hgj_le : |g j| ≤ κBound := by
      simpa [hgi] using hκ.right g hg j i (hgi ▸ one_ne_zero)
    have h_udiff : |u j - uStar j| ≤ u j + (v ⬝ᵥ u) / v j := by
      have htri := abs_sub (u j) (uStar j)
      rw [abs_of_nonneg (hu_nonneg j), abs_of_nonneg (huStar_nonneg j)] at htri
      linarith [huStar_le j]
    exact ((le_abs_self _).trans_eq (by rw [abs_mul, abs_neg])).trans
      (mul_le_mul hgj_le h_udiff (abs_nonneg _) (zero_le_one.trans hκ.left))
  exact eq_zero_of_dotProduct_eq_zero_of_pos hvStar_nonneg huStar_nonneg hComp (by linarith)

/-- **Exact circuit-imbalance primal active-set crossover:** if `g` is a circuit of `ker(A)`
normalized with `g i = 1` and `s i` exceeds `κBound * ∑_{j ≠ i} (s j + (x ⬝ᵥ s) / x j)` at an
interior primal-dual point `(x, s)`, then `xStar i = 0` in *every* optimal primal solution. -/
theorem optimal_eq_zero_of_circuit_slack_gt {ι κ K : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix ι κ K} {b : ι → K} {x xStar s sStar : κ → K}
    {g : κ → K} {κBound : K} {i : κ}
    (hκ : HasCircuitImbalanceLe (LinearMap.ker A.mulVecLin) κBound)
    (hg : IsSubspaceCircuit (LinearMap.ker A.mulVecLin) g) (hgi : g i = 1)
    (hx_pos : ∀ j, 0 < x j) (hs_nonneg : 0 ≤ s)
    (hxStar_nonneg : 0 ≤ xStar) (hsStar_nonneg : 0 ≤ sStar)
    (hAx : A *ᵥ x = b) (hAxStar : A *ᵥ xStar = b)
    (hDual : s - sStar ∈ LinearMap.range Aᵀ.mulVecLin)
    (hComp : xStar ⬝ᵥ sStar = 0)
    (hCert : κBound * ∑ j ∈ univ.erase i, (s j + (x ⬝ᵥ s) / x j) < s i) :
    xStar i = 0 := by
  obtain ⟨yDiff, hyDiff⟩ := hDual
  have horth_xs : (x - xStar) ⬝ᵥ (s - sStar) = 0 := by
    rw [← hyDiff, mulVecLin_apply]
    exact dotProduct_transpose_mulVec_eq_zero (by rw [mulVec_sub, hAx, hAxStar, sub_self]) yDiff
  have hg_orth : g ⬝ᵥ (s - sStar) = 0 := by
    rw [← hyDiff, mulVecLin_apply]
    exact dotProduct_transpose_mulVec_eq_zero (by simpa using hg.mem) yDiff
  exact active_set_zero_of_subspace_circuit hκ hg hgi hs_nonneg hx_pos hsStar_nonneg
    hxStar_nonneg horth_xs hg_orth hComp hCert

/-- **Dual cocircuit active-set crossover:** using `circuitImbalance_eq_dual`, if `h` is a circuit
of `range Aᵀ` normalized with `h i = 1` and `x i` exceeds
`κBound * ∑_{j ≠ i} (x j + (x ⬝ᵥ s) / s j)`, then `sStar i = 0` in *every* optimal dual slack. -/
theorem optimal_slack_eq_zero_of_cocircuit_primal_gt {ι κ K : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix ι κ K} {b : ι → K} {x xStar s sStar : κ → K}
    {h : κ → K} {κBound : K} {i : κ}
    (hκ : HasCircuitImbalanceLe (LinearMap.ker A.mulVecLin) κBound)
    (hh : IsSubspaceCircuit (LinearMap.range Aᵀ.mulVecLin) h) (hhi : h i = 1)
    (hx_nonneg : 0 ≤ x) (hs_pos : ∀ j, 0 < s j)
    (hxStar_nonneg : 0 ≤ xStar) (hsStar_nonneg : 0 ≤ sStar)
    (hAx : A *ᵥ x = b) (hAxStar : A *ᵥ xStar = b)
    (hDual : s - sStar ∈ LinearMap.range Aᵀ.mulVecLin)
    (hComp : xStar ⬝ᵥ sStar = 0)
    (hCert : κBound * ∑ j ∈ univ.erase i, (x j + (x ⬝ᵥ s) / s j) < x i) :
    sStar i = 0 := by
  obtain ⟨yDiff, hyDiff⟩ := hDual
  obtain ⟨yH, hyH⟩ := hh.mem
  have horth_sx : (s - sStar) ⬝ᵥ (x - xStar) = 0 := by
    rw [dotProduct_comm, ← hyDiff, mulVecLin_apply]
    exact dotProduct_transpose_mulVec_eq_zero (by rw [mulVec_sub, hAx, hAxStar, sub_self]) yDiff
  have hh_orth : h ⬝ᵥ (x - xStar) = 0 := by
    rw [← hyH, mulVecLin_apply, dotProduct_comm]
    exact dotProduct_transpose_mulVec_eq_zero (by rw [mulVec_sub, hAx, hAxStar, sub_self]) yH
  exact active_set_zero_of_subspace_circuit ((circuitImbalance_eq_dual A κBound).mp hκ) hh hhi
    hx_nonneg hs_pos hxStar_nonneg hsStar_nonneg horth_sx hh_orth
    (by rwa [dotProduct_comm]) (by simpa only [dotProduct_comm s x] using hCert)

/-! ## Section 3: Self-Contained Tardos Ceiling-Rounding Contraction -/

/-- Tardos objective-rounding scale `n ^ 2 * κBound + 2 * n`. -/
@[expose] def tardosScale {K : Type*} [Semiring K] (n : ℕ) (κBound : K) : K :=
  (n : K) ^ 2 * κBound + 2 * (n : K)

/-- Computable `ℓ_∞` norm `max_{j} |p j|` (returning `0` on empty index types). -/
@[expose] def vecInfNorm {κ K : Type*} [Fintype κ] [AddCommGroup K] [LinearOrder K]
    (p : κ → K) : K :=
  (insert (0 : K) (univ.image fun j => |p j|)).max' (insert_nonempty _ _)

/-- Every coordinate of `p` has absolute value at most `vecInfNorm p`. -/
theorem abs_le_vecInfNorm {κ K : Type*} [Fintype κ] [AddCommGroup K] [LinearOrder K]
    (p : κ → K) (j : κ) : |p j| ≤ vecInfNorm p :=
  Finset.le_max' _ |p j|
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun k : κ => |p k|) (Finset.mem_univ j)))

/-- The `ℓ_∞` norm `vecInfNorm p` is nonnegative. -/
theorem vecInfNorm_nonneg {κ K : Type*} [Fintype κ] [AddCommGroup K] [LinearOrder K]
    (p : κ → K) : 0 ≤ vecInfNorm p :=
  Finset.le_max' _ _ (Finset.mem_insert_self 0 _)

/-- Any nonzero vector `p` has positive `ℓ_∞` norm attained in absolute value at some coordinate. -/
theorem exists_abs_eq_vecInfNorm_of_ne_zero {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : κ → K} (hp : p ≠ 0) :
    0 < vecInfNorm p ∧ ∃ j₀ : κ, |p j₀| = vecInfNorm p := by
  obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hp
  have hpos : 0 < vecInfNorm p := (abs_pos.mpr hj₁).trans_le (abs_le_vecInfNorm p j₁)
  have hmem := Finset.max'_mem (insert (0 : K) (univ.image fun j => |p j|)) (insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with h0 | himg
  · exact absurd h0 hpos.ne'
  · obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.mp himg
    exact ⟨hpos, j₀, hj₀⟩

/-- Tardos ceiling-rounded integer objective `⌈tardosScale (card κ) κBound * p j / ‖p‖_∞⌉`. -/
@[expose] def tardosCeilObj {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [FloorRing K]
    (κBound : K) (p : κ → K) (j : κ) : ℤ :=
  ⌈tardosScale (Fintype.card κ) κBound * p j / vecInfNorm p⌉

/-- Rounding residual `⌈M · p j / ‖p‖_∞⌉ - (M / ‖p‖_∞) · p j` lies in `[0, 1)`. -/
theorem tardosCeilObj_rem_bounds {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    (κBound : K) (p : κ → K) (j : κ) :
    let r := (tardosCeilObj κBound p j : K) -
      (tardosScale (Fintype.card κ) κBound / vecInfNorm p) * p j
    0 ≤ r ∧ r < 1 := by
  intro r
  dsimp only [r, tardosCeilObj]
  rw [div_mul_eq_mul_div, sub_nonneg, sub_lt_iff_lt_add']
  exact ⟨Int.le_ceil _, Int.ceil_lt_add_one _⟩

/-- Coordinate magnitude bound for Tardos's ceiling-rounded objective:
`|(tardosCeilObj κBound p j : K)| ≤ tardosScale (Fintype.card κ) κBound + 1`. -/
theorem tardosCeilObj_abs_le {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {κBound : K} (hκ_nonneg : 0 ≤ κBound) {p : κ → K} (hp_ne : p ≠ 0) (j : κ) :
    |(tardosCeilObj κBound p j : K)| ≤ tardosScale (Fintype.card κ) κBound + 1 := by
  obtain ⟨hpMax_pos, j₀, -⟩ := exists_abs_eq_vecInfNorm_of_ne_zero hp_ne
  have hn_pos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨j₀⟩
  set M : K := tardosScale (Fintype.card κ) κBound
  have hM_pos : 0 < M := by
    dsimp only [M, tardosScale]
    positivity
  obtain ⟨hr_nonneg, hr_lt_one⟩ := tardosCeilObj_rem_bounds κBound p j
  set r : K := (tardosCeilObj κBound p j : K) - (M / vecInfNorm p) * p j
  have hscaled : |(M / vecInfNorm p) * p j| ≤ M := by
    rw [abs_mul, abs_of_pos (div_pos hM_pos hpMax_pos), div_mul_eq_mul_div, div_le_iff₀ hpMax_pos]
    exact mul_le_mul_of_nonneg_left (abs_le_vecInfNorm p j) hM_pos.le
  have habs_r : |r| ≤ 1 := by
    rw [abs_of_nonneg hr_nonneg]
    exact hr_lt_one.le
  have heq : (tardosCeilObj κBound p j : K) = (M / vecInfNorm p) * p j + r := by simp [r]
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add hscaled habs_r)

/-- Every dual feasible slack `sTilde ≥ 0` of the Tardos ceiling-rounded LP has at least one
coordinate satisfying `(Fintype.card κ : K) * κBound + 1 ≤ sTilde i`. -/
theorem exists_tardos_dual_slack_ge {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {A : Matrix ι κ K} {p sTilde : κ → K} {yTilde : ι → K} {κBound : K}
    (hp_ker : A *ᵥ p = 0) (hp_ne : p ≠ 0) (hsTilde_nonneg : 0 ≤ sTilde)
    (hDualTilde : Aᵀ *ᵥ yTilde + sTilde = fun j => (tardosCeilObj κBound p j : K)) :
    ∃ i : κ, (Fintype.card κ : K) * κBound + 1 ≤ sTilde i := by
  set n : ℕ := Fintype.card κ
  obtain ⟨hpMax_pos, j₀, hj₀_max⟩ := exists_abs_eq_vecInfNorm_of_ne_zero hp_ne
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨j₀⟩
  by_cases hle : (n : K) * κBound + 1 ≤ 0
  · exact ⟨j₀, hle.trans (hsTilde_nonneg j₀)⟩
  have hκ1_pos : 0 < (n : K) * κBound + 1 := lt_of_not_ge hle
  set M : K := tardosScale n κBound
  have hM_pos : 0 < M := by
    have hMeq : M = (n : K) * ((n : K) * κBound + 1) + (n : K) := by
      dsimp only [M, tardosScale]
      ring
    rw [hMeq]
    positivity
  set cT : κ → K := fun j => (tardosCeilObj κBound p j : K)
  let r : κ → K := fun j => cT j - (M / vecInfNorm p) * p j
  have hp_sTilde : p ⬝ᵥ sTilde = p ⬝ᵥ cT := by
    rw [← hDualTilde, dotProduct_add, dotProduct_transpose_mulVec_eq_zero hp_ker, zero_add]
  have hp_self_ge : vecInfNorm p ^ 2 ≤ p ⬝ᵥ p := by
    rw [← hj₀_max, sq_abs, sq]
    exact Finset.single_le_sum (fun k _ => mul_self_nonneg (p k)) (Finset.mem_univ j₀)
  have hp_r_ge : -((n : K) * vecInfNorm p) ≤ p ⬝ᵥ r := by
    have hsum : ∑ _k : κ, -vecInfNorm p ≤ ∑ k : κ, p k * r k := Finset.sum_le_sum fun k _ => by
      obtain ⟨hr0, hr1⟩ := tardosCeilObj_rem_bounds κBound p k
      have hpk : -vecInfNorm p ≤ p k := neg_le_of_abs_le (abs_le_vecInfNorm p k)
      rcases le_or_gt 0 (p k) with hp0 | hp0
      · exact (neg_nonpos.mpr (vecInfNorm_nonneg p)).trans (mul_nonneg hp0 hr0)
      · linarith [mul_le_mul_of_nonpos_left hr1.le hp0.le]
    simpa [dotProduct, n, Finset.sum_const, nsmul_eq_mul] using hsum
  have hp_cT_ge : ((n : K) * κBound + 1) * ((n : K) * vecInfNorm p) ≤ p ⬝ᵥ cT := by
    have hcT_split : p ⬝ᵥ cT = (M / vecInfNorm p) * (p ⬝ᵥ p) + p ⬝ᵥ r := by
      rw [show cT = (M / vecInfNorm p) • p + r from funext fun k => by simp [r],
        dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 : M * vecInfNorm p ≤ (M / vecInfNorm p) * (p ⬝ᵥ p) := by
      have hmul := mul_le_mul_of_nonneg_left hp_self_ge (div_pos hM_pos hpMax_pos).le
      have hsimp : (M / vecInfNorm p) * vecInfNorm p ^ 2 = M * vecInfNorm p := by
        field_simp [hpMax_pos.ne']
      linarith
    have hident : M * vecInfNorm p - (n : K) * vecInfNorm p =
        ((n : K) * κBound + 1) * ((n : K) * vecInfNorm p) := by
      dsimp only [M, tardosScale]
      ring
    linarith
  by_contra! hall_lt
  have hlt : p ⬝ᵥ sTilde < ((n : K) * κBound + 1) * ((n : K) * vecInfNorm p) :=
    calc p ⬝ᵥ sTilde
        ≤ ∑ k : κ, vecInfNorm p * sTilde k := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_le_vecInfNorm p k))
            (hsTilde_nonneg k)
      _ < ∑ _k : κ, vecInfNorm p * ((n : K) * κBound + 1) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨j₀⟩) fun k _ =>
            mul_lt_mul_of_pos_left (hall_lt k) hpMax_pos
      _ = ((n : K) * κBound + 1) * ((n : K) * vecInfNorm p) := by sum_ring [Finset.card_univ, n]
  linarith [hp_sTilde]

/-- **Tardos ceiling-rounding contraction theorem:** projecting `c` onto `0 ≠ p ∈ ker(A)`
(`c - p ∈ range Aᵀ`) and solving the rounded integer-objective LP with
`cTilde j = tardosCeilObj κBound p j` guarantees:
1. `|(cTilde j : K)| ≤ tardosScale n κBound + 1` (completely independent of `b` and `c`),
2. `∃ i, n * κBound + 1 ≤ sTilde i` at any rounded dual feasible `sTilde` (see
   `tardosCeilObj_abs_le` and `exists_tardos_dual_slack_ge` for the standalone bounds), and
3. for every optimal primal-dual pair `(xStar, yStar, sStar)` of the *unrounded* LP `(A, b, c)`,
   every coordinate `i` with `n * κBound < sTilde i` satisfies `xStar i = 0`. -/
theorem tardos_ceil_round_fixes_variable {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {A : Matrix ι κ K} {b : ι → K} {c p : κ → K} {κBound : K}
    {xTilde sTilde xStar sStar : κ → K} {yTilde yStar : ι → K}
    (hκ : HasCircuitImbalanceLe (LinearMap.ker A.mulVecLin) κBound)
    (hp_ker : A *ᵥ p = 0) (hp_ne : p ≠ 0)
    (hcp_range : c - p ∈ LinearMap.range Aᵀ.mulVecLin)
    (hxTilde_nonneg : 0 ≤ xTilde) (hsTilde_nonneg : 0 ≤ sTilde)
    (hAxTilde : A *ᵥ xTilde = b)
    (hDualTilde : Aᵀ *ᵥ yTilde + sTilde = fun j => (tardosCeilObj κBound p j : K))
    (hCompTilde : xTilde ⬝ᵥ sTilde = 0)
    (hxStar_nonneg : 0 ≤ xStar) (hsStar_nonneg : 0 ≤ sStar)
    (hAxStar : A *ᵥ xStar = b)
    (hDualStar : Aᵀ *ᵥ yStar + sStar = c)
    (hCompStar : xStar ⬝ᵥ sStar = 0) :
    let n : ℕ := Fintype.card κ
    (∀ j : κ, |(tardosCeilObj κBound p j : K)| ≤ tardosScale n κBound + 1) ∧
      (∃ i : κ, (n : K) * κBound + 1 ≤ sTilde i) ∧
      (∀ i : κ, (n : K) * κBound < sTilde i → xStar i = 0) := by
  intro n
  have hκ_pos : 0 < κBound := zero_lt_one.trans_le hκ.left
  refine ⟨tardosCeilObj_abs_le hκ_pos.le hp_ne,
    exists_tardos_dual_slack_ge hp_ker hp_ne hsTilde_nonneg hDualTilde, fun i hsi => ?_⟩
  obtain ⟨hpMax_pos, j₀, -⟩ := exists_abs_eq_vecInfNorm_of_ne_zero hp_ne
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨j₀⟩
  set M : K := tardosScale n κBound
  have hM_pos : 0 < M := by
    dsimp only [M, tardosScale]
    positivity
  set cT : κ → K := fun j => (tardosCeilObj κBound p j : K)
  let r : κ → K := fun j => cT j - (M / vecInfNorm p) * p j
  by_contra hxStar_ne
  have hxStar_i_pos : 0 < xStar i := lt_of_le_of_ne (hxStar_nonneg i) (Ne.symm hxStar_ne)
  have hxTilde_i_zero : xTilde i = 0 :=
    eq_zero_of_dotProduct_eq_zero_of_pos hxTilde_nonneg hsTilde_nonneg hCompTilde
      ((mul_pos (Nat.cast_pos.mpr hn_pos) hκ_pos).trans hsi)
  let z : κ → K := xStar - xTilde
  have hz_ker : z ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, hAxStar, hAxTilde, sub_self]
  have hzi_pos : 0 < z i := by simp [z, hxTilde_i_zero, hxStar_i_pos]
  obtain ⟨g, hg_circ, hg_conf, hgi_ne⟩ :=
    exists_conformal_circuit_ne_zero_at (LinearMap.ker A.mulVecLin) hz_ker hzi_pos.ne'
  have hAg : A *ᵥ g = 0 := by simpa using hg_circ.mem
  have hgi_pos : 0 < g i := pos_of_mul_pos_left (hg_conf i hgi_ne).2 hzi_pos.le
  have hAtg (y : ι → K) : (Aᵀ *ᵥ y) ⬝ᵥ g = 0 :=
    dotProduct_comm g _ ▸ dotProduct_transpose_mulVec_eq_zero hAg y
  have hcT_g_gt : (n : K) * κBound * g i < cT ⬝ᵥ g := by
    rw [← hDualTilde, add_dotProduct, hAtg yTilde, zero_add]
    have hle_sum : sTilde i * g i ≤ sTilde ⬝ᵥ g :=
      Finset.single_le_sum (f := fun k => sTilde k * g k) (fun k _ => by
        rcases lt_trichotomy (g k) 0 with hneg | hzero | hpos
        · have hxTk_pos : 0 < xTilde k :=
            lt_of_le_of_lt (hxStar_nonneg k)
              (sub_neg.mp (neg_of_mul_pos_right (hg_conf k hneg.ne).2 hneg.le))
          simp [eq_zero_of_dotProduct_eq_zero_of_pos hsTilde_nonneg hxTilde_nonneg
            (dotProduct_comm sTilde xTilde ▸ hCompTilde) hxTk_pos]
        · simp [hzero]
        · exact mul_nonneg (hsTilde_nonneg k) hpos.le) (Finset.mem_univ i)
    exact (mul_lt_mul_of_pos_right hsi hgi_pos).trans_le hle_sum
  have hp_g_nonpos : p ⬝ᵥ g ≤ 0 := by
    obtain ⟨y₀, hy₀⟩ := hcp_range
    have hp_eq : p = sStar + Aᵀ *ᵥ (yStar - y₀) := funext fun k => by
      have h1 := congrFun hy₀ k
      have h2 := congrFun hDualStar k
      rw [mulVec_sub]
      simp only [mulVecLin_apply, Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
      linarith
    rw [hp_eq, add_dotProduct, hAtg, add_zero]
    refine Finset.sum_nonpos fun k _ => ?_
    rcases lt_trichotomy (g k) 0 with hneg | hzero | hpos
    · exact mul_nonpos_of_nonneg_of_nonpos (hsStar_nonneg k) hneg.le
    · simp [hzero]
    · have hxSk_pos : 0 < xStar k :=
        lt_of_le_of_lt (hxTilde_nonneg k)
          (sub_pos.mp (pos_of_mul_pos_right (hg_conf k hpos.ne').2 hpos.le))
      simp [eq_zero_of_dotProduct_eq_zero_of_pos hsStar_nonneg hxStar_nonneg
        (dotProduct_comm sStar xStar ▸ hCompStar) hxSk_pos]
  have hr_g_le : r ⬝ᵥ g ≤ (n : K) * κBound * g i := by
    have hle : ∑ k : κ, r k * g k ≤ ∑ _k : κ, κBound * g i := Finset.sum_le_sum fun k _ => by
      have hgk_abs : |g k| ≤ κBound * g i := by
        simpa [abs_of_pos hgi_pos] using hκ.right g hg_circ k i hgi_ne
      obtain ⟨hr0, hr1⟩ := tardosCeilObj_rem_bounds κBound p k
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hr0).trans <|
        (mul_le_mul_of_nonneg_right hr1.le (abs_nonneg _)).trans (by simpa using hgk_abs)
    simpa [dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n, mul_assoc] using hle
  have hrel : cT ⬝ᵥ g = (M / vecInfNorm p) * (p ⬝ᵥ g) + r ⬝ᵥ g := by
    rw [show cT = (M / vecInfNorm p) • p + r from funext fun k => by simp [r],
      add_dotProduct, smul_dotProduct, smul_eq_mul]
  linarith [mul_nonpos_of_nonneg_of_nonpos (div_pos hM_pos hpMax_pos).le hp_g_nonpos]


end Cslib.LinearAlgebra.CircuitImbalance
