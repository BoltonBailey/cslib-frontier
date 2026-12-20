/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.ErrorCorrection.KnillLaflamme
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Tactic.SumRing

/-!
# Quantum Singleton and non-degenerate Quantum Hamming bounds

This module proves the two fundamental information-theoretic dimension bounds for finite-dimensional
quantum error-correcting codes `((n, K, d))_q` on `n` qudits of local dimension `q`:

1. **Entropy-free Quantum Singleton bound** (`quantum_singleton_bound`): for any code projector
   `P` on `n` qudits of local dimension `q` with distance `d ≥ 1`,
   `codeDim P ≤ q ^ (n - 2 * (d - 1))`.
   Instead of von Neumann entropy and strong subadditivity, the proof uses a purely algebraic
   bipartite rank-squaring argument (following Rains' / Knill-Laflamme's erasure decoupling):
   on the maximally entangled reference-code state `|Φ⟩` across a tripartition `A ⊔ B ⊔ C'` with
   `|A| < d`, `|B| < d`, and `|C'| = n - 2 * (d - 1)`, distance-`d` decoupling yields
   `ρ_{R A} = (K⁻¹ • I_R) ⊗ₖ σ_A` and `ρ_{R B} = (K⁻¹ • I_R) ⊗ₖ σ_B`, so pure-state Schmidt-rank
   equality and the PSD partial-trace rank bound give `K * rank(σ_A) ≤ rank(σ_B) * q^{|C'|}` and
   `K * rank(σ_B) ≤ rank(σ_A) * q^{|C'|}`; multiplying and canceling `rank(σ_A) * rank(σ_B) > 0`
   yields `K ≤ q^{|C'|}`. As immediate corollaries we obtain `quantum_singleton_bound_lt`
   (`n < 2 * (d - 1) → ¬ HasDistance P d`) and the no-cloning / erasure bipartition obstruction
   `not_hasDistance_of_bipartition_lt`.

2. **Non-degenerate Quantum Hamming bound** (`quantum_hamming_bound_nondegenerate`): introducing
   the unitary `q`-ary Weyl-Heisenberg error basis `weylHeisenberg` / `weylHeisenbergN` and the
   exact Hamming ball volume `card_errorWeight_le`, we prove the basis-free dimension packing bound
   `codeDim_mul_card_le_of_nondegenerate` and specialize it to non-degenerate distance-`d` codes to
   obtain `codeDim P * ∑ j ≤ ⌊(d - 1) / 2⌋, (q^2 - 1)^j * C(n, j) ≤ q^n`
   ([Nielsen and Chuang][NielsenChuang2010]).

## Main definitions

* `Cslib.Quantum.ErrorCorrection.erasureKraus`: normalized depolarizing/erasure Kraus operators
  supported on a subsystem `S ⊆ Fin n`.
* `Cslib.Quantum.ErrorCorrection.refCodeState`, `Cslib.Quantum.ErrorCorrection.refCodeReducedOn`:
  maximally entangled reference-code state `|Φ⟩` and its reduced state on `Fin K × (S → Fin q)`.
* `Cslib.Quantum.ErrorCorrection.weylHeisenberg`,
  `Cslib.Quantum.ErrorCorrection.weylHeisenbergN`: single-qudit and `n`-qudit Weyl-Heisenberg
  unitary error basis.
* `Cslib.Quantum.ErrorCorrection.errorSupport`, `Cslib.Quantum.ErrorCorrection.errorWeight`:
  support and Hamming weight of a multi-qudit Weyl-Heisenberg error label.
* `Cslib.Quantum.ErrorCorrection.IsNonDegenerate`: non-degenerate distance-`d` quantum code.

## Main results

* `Cslib.Quantum.ErrorCorrection.rank_partialTraceRight_pureState_eq_left`: Schmidt-rank equality
  for pure bipartite states.
* `Cslib.Quantum.ErrorCorrection.rank_le_rank_partialTraceRight_mul_card`,
  `Cslib.Quantum.ErrorCorrection.rank_le_rank_partialTraceLeft_mul_card`: rank bound for positive
  semidefinite bipartite matrices under partial trace.
* `Cslib.Quantum.ErrorCorrection.exists_erasure_recovery_of_hasDistance`: any subset of fewer
  than `d` qudits admits a CPTP erasure recovery channel via `knillLaflamme_iff_exists_recovery`.
* `Cslib.Quantum.ErrorCorrection.refCodeReducedOn_eq_kronecker`: subsystem decoupling of the
  reference-code state on any subsystem of size `< d`.
* `Cslib.Quantum.ErrorCorrection.quantum_singleton_bound`: the Quantum Singleton bound
  `codeDim P ≤ q ^ (n - 2 * (d - 1))`.
* `Cslib.Quantum.ErrorCorrection.not_hasDistance_of_bipartition_lt`: no-cloning / bipartition
  obstruction when `Fin n = A ⊔ B` with `|A| < d` and `|B| < d`.
* `Cslib.Quantum.ErrorCorrection.quantum_hamming_bound_nondegenerate`: the non-degenerate
  Quantum Hamming bound.

## References

* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010]
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
-/

public section

namespace Cslib.Quantum.ErrorCorrection

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Bipartite rank-squaring lemmas -/

section BipartiteRank

variable {α β : Type*}

/-- For any pure bipartite state `ψ` on `α × β`, the two reduced density matrices
`Tr_B |ψ⟩⟨ψ|` and `Tr_A |ψ⟩⟨ψ|` have the same rank. -/
theorem rank_partialTraceRight_pureState_eq_left [Fintype α] [Fintype β]
    (ψ : EuclideanSpace ℂ (α × β)) :
    (partialTraceRight (pureState ψ)).rank = (partialTraceLeft (pureState ψ)).rank := by
  let M : Matrix α β ℂ := fun i j => ψ.ofLp (i, j)
  have hR : partialTraceRight (pureState ψ) = M * Mᴴ := by
    ext i i'
    simp only [partialTraceRight_apply, Matrix.mul_apply, conjTranspose_apply, pureState_apply]
    rfl
  have hL : partialTraceLeft (pureState ψ) = (Mᴴ * M)ᵀ := by
    ext k k'
    simp only [partialTraceLeft_apply, transpose_apply, Matrix.mul_apply, conjTranspose_apply,
      pureState_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hR, hL, Matrix.rank_transpose, Matrix.rank_self_mul_conjTranspose,
    Matrix.rank_conjTranspose_mul_self]

/-- For a positive semidefinite bipartite matrix `ρ` on `α × β`, its rank is at most
`rank(Tr_B ρ) * |β|`. -/
theorem rank_le_rank_partialTraceRight_mul_card [Finite α] [Fintype β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) :
    ρ.rank ≤ (partialTraceRight ρ).rank * Fintype.card β := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let σ : Matrix α α ℂ := partialTraceRight ρ
  have hslice_ker (u : α → ℂ) (hu : σ *ᵥ u = 0) (k : β) :
      ρ *ᵥ (fun p : α × β => if p.2 = k then u p.1 else 0) = 0 := by
    let δ : β → (α × β) → ℂ := fun j p => if p.2 = j then u p.1 else 0
    have hdot_sum : ∑ j : β, star (δ j) ⬝ᵥ (ρ *ᵥ δ j) = 0 := by
      have h0 : star u ⬝ᵥ (σ *ᵥ u) = 0 := by rw [hu, dotProduct_zero]
      rw [← h0]
      simp only [dotProduct, mulVec, Pi.star_apply, δ, Fintype.sum_prod_type, apply_ite star,
        star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      sum_ring [σ, partialTraceRight_apply]
    exact hρ.dotProduct_mulVec_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        hρ.dotProduct_mulVec_nonneg (δ j)).mp hdot_sum k (Finset.mem_univ k)
  let f : (β → LinearMap.ker σ.mulVecLin) →ₗ[ℂ] LinearMap.ker ρ.mulVecLin :=
    { toFun := fun g =>
        ⟨fun p => (g p.2).val p.1, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          have hdecomp : (fun p : α × β => (g p.2).val p.1) =
              ∑ k : β, fun p : α × β => if p.2 = k then (g k).val p.1 else 0 := by
            ext ⟨i, j⟩
            simp
          rw [hdecomp, mulVec_sum]
          exact Finset.sum_eq_zero fun k _ =>
            hslice_ker (g k).val (LinearMap.mem_ker.mp (g k).property) k⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf_inj : Function.Injective f := fun g₁ g₂ h =>
    funext fun k => Subtype.ext <| funext fun i => congrFun (congrArg Subtype.val h) (i, k)
  have hker := LinearMap.finrank_le_finrank_of_injective hf_inj
  have hρ_rn := LinearMap.finrank_range_add_finrank_ker ρ.mulVecLin
  have hσ_rn := LinearMap.finrank_range_add_finrank_ker σ.mulVecLin
  simp only [Matrix.finrank_range_mulVecLin, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Module.finrank_self, mul_one, Fintype.card_prod]
    at hker hρ_rn hσ_rn
  change ρ.rank ≤ σ.rank * Fintype.card β
  nlinarith

/-- For a positive semidefinite bipartite matrix `ρ` on `α × β`, its rank is at most
`rank(Tr_A ρ) * |α|`. -/
theorem rank_le_rank_partialTraceLeft_mul_card [Fintype α] [Finite β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) :
    ρ.rank ≤ (partialTraceLeft ρ).rank * Fintype.card α := by
  have : Fintype β := Fintype.ofFinite β
  let ρ' := reindex (Equiv.prodComm α β) (Equiv.prodComm α β) ρ
  have hρ' : ρ'.PosSemidef := hρ.submatrix _
  have hle := rank_le_rank_partialTraceRight_mul_card hρ'
  rwa [Matrix.rank_reindex, partialTraceRight_reindex_prodComm] at hle

private theorem rank_smul_one_kronecker [Fintype α] [Finite β] [DecidableEq α]
    {c : ℂ} (hc : c ≠ 0) (A : Matrix β β ℂ) :
    ((c • (1 : Matrix α α ℂ)) ⊗ₖ A).rank = Fintype.card α * A.rank := by
  have : Fintype β := Fintype.ofFinite β
  let M : Matrix (α × β) (α × β) ℂ := (c • (1 : Matrix α α ℂ)) ⊗ₖ A
  have hmulVec (v : α × β → ℂ) (i : α) (j : β) :
      (M *ᵥ v) (i, j) = c * (A *ᵥ fun j' => v (i, j')) j := by
    simp only [M, mulVec, dotProduct, kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      one_mul, Finset.mul_sum, mul_assoc]
  let e : LinearMap.range M.mulVecLin ≃ₗ[ℂ] (α → LinearMap.range A.mulVecLin) :=
    { toFun := fun w i =>
        ⟨fun j => w.val (i, j), by
          obtain ⟨v, hv⟩ := w.property
          refine ⟨c • fun j' => v (i, j'), ?_⟩
          ext j
          simpa only [Matrix.mulVecLin_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, hmulVec]
            using congrFun hv (i, j)⟩
      invFun := fun g =>
        ⟨fun p => (g p.1).val p.2, by
          choose u hu using fun i => (g i).property
          refine ⟨fun p => c⁻¹ * u p.1 p.2, ?_⟩
          ext ⟨i, j⟩
          have hsc : A *ᵥ (fun j' => c⁻¹ * u i j') = c⁻¹ • (A *ᵥ u i) := mulVec_smul A c⁻¹ (u i)
          rw [Matrix.mulVecLin_apply, hmulVec, hsc, Pi.smul_apply, smul_eq_mul,
            mul_inv_cancel_left₀ hc]
          exact congrFun (hu i) j⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

end BipartiteRank

/-! ### Erasure recovery and subsystem decoupling -/

section ErasureAndDecoupling

variable {n q : ℕ}

/-- Normalized depolarizing/erasure Kraus operators on a subsystem `S ⊆ Fin n`:
`K_{u,v} = (√(q^|S|))⁻¹ • liftOp S (|u⟩⟨v|)`. -/
noncomputable def erasureKraus (S : Finset (Fin n))
    (p : (S → Fin q) × (S → Fin q)) : QuditOp n q :=
  (((Real.sqrt ((q ^ S.card : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • liftOp S (Matrix.single p.fst p.snd 1)

private theorem ofReal_inv_sqrt_mul_self {m : ℕ} (hm : 0 < m) :
    (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) = (m : ℂ)⁻¹ := by
  have hpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le, Complex.ofReal_inv,
    Complex.ofReal_natCast]

/-- The erasure/depolarizing Kraus channel on a subsystem `S ⊆ Fin n` is trace-preserving
whenever `1 ≤ q`. -/
theorem erasureKraus_isCPTP (hq : 1 ≤ q) (S : Finset (Fin n)) :
    IsCPTP (erasureKraus (n := n) (q := q) S) := by
  have hqpos : 0 < q ^ S.card := Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  rw [IsCPTP, Fintype.sum_prod_type]
  simp only [erasureKraus, conjTranspose_smul, liftOp_conjTranspose, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, liftOp_mul, Complex.star_def, Complex.conj_ofReal,
    ofReal_inv_sqrt_mul_self hqpos, conjTranspose_single, star_one, single_mul_single_same,
    mul_one, ← Finset.smul_sum]
  have hsum : ∑ v : S → Fin q, liftOp S (Matrix.single v v (1 : ℂ)) = 1 := by
    rw [← liftOp_one S, ← sum_single_one]
    ext x y
    simp only [Matrix.sum_apply, liftOp_apply]
    split_ifs <;> simp
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr hqpos.ne'), one_smul]

/-- Every subsystem `S` of size strictly smaller than the code distance `d` is correctable against
complete erasure/depolarization via a CPTP recovery channel. -/
theorem exists_erasure_recovery_of_hasDistance {d : ℕ} {P : QuditOp n q}
    (hq : 1 ≤ q) (hd : HasDistance P d)
    (S : Finset (Fin n)) (hS : S.card < d) :
    ExistsRecoveryChannel P (erasureKraus (n := n) (q := q) S) :=
  (knillLaflamme_iff_exists_recovery hd.projector (erasureKraus_isCPTP hq S)).mp <|
    hd.knillLaflamme_of_support_union_lt (fun _ => S) (erasureKraus S)
      (fun p => ⟨_, (liftOp_smul S _ _).symm⟩) (fun _ _ => by rwa [Finset.union_self])

/-- The maximally entangled reference-code state
`|Φ⟩ = K^{-1/2} ∑_{r : Fin K} |r⟩ ⊗ |v_r⟩` on `Fin K × QuditConfig n q`. -/
@[expose] noncomputable def refCodeState {K : ℕ}
    (v : Fin K → EuclideanSpace ℂ (QuditConfig n q)) :
    EuclideanSpace ℂ (Fin K × QuditConfig n q) :=
  WithLp.toLp 2 fun p => (((Real.sqrt (K : ℝ))⁻¹ : ℝ) : ℂ) * (v p.fst).ofLp p.snd

/-- The pure reference-code state reindexed to `(Fin K × (S → Fin q)) × (Sᶜ → Fin q)`. -/
private noncomputable def refCodeStateSplit {K : ℕ}
    (v : Fin K → EuclideanSpace ℂ (QuditConfig n q)) (S : Finset (Fin n)) :
    EuclideanSpace ℂ ((Fin K × (S → Fin q)) × ((Sᶜ : Finset (Fin n)) → Fin q)) :=
  WithLp.toLp 2 fun ⟨⟨r, u⟩, w⟩ =>
    (refCodeState v).ofLp (r, (configSplitEquiv S).symm (u, w))

/-- The reduced state `ρ_{R, S} = Tr_{Sᶜ} |Φ⟩⟨Φ|` on `Fin K × (S → Fin q)`. -/
noncomputable def refCodeReducedOn {K : ℕ}
    (v : Fin K → EuclideanSpace ℂ (QuditConfig n q)) (S : Finset (Fin n)) :
    Matrix (Fin K × (S → Fin q)) (Fin K × (S → Fin q)) ℂ :=
  partialTraceRight (pureState (refCodeStateSplit v S))

private theorem norm_refCodeStateSplit {K : ℕ} (hK : 0 < K)
    {v : Fin K → EuclideanSpace ℂ (QuditConfig n q)} (hv : Orthonormal ℂ v)
    (S : Finset (Fin n)) :
    ‖refCodeStateSplit v S‖ = 1 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsq : ‖refCodeStateSplit v S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let e := (Equiv.prodAssoc (Fin K) (S → Fin q) ((Sᶜ : Finset (Fin n)) → Fin q)).trans
      (Equiv.prodCongrRight fun _ => (configSplitEquiv S).symm)
    rw [Fintype.sum_equiv e (fun p => ‖(refCodeStateSplit v S).ofLp p‖ ^ 2)
      (fun p => ‖(refCodeState v).ofLp p‖ ^ 2) (fun _ => rfl), Fintype.sum_prod_type]
    have hterm (r : Fin K) : ∑ x : QuditConfig n q, ‖(refCodeState v).ofLp (r, x)‖ ^ 2 =
        (K : ℝ)⁻¹ := by
      simp only [refCodeState, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, inv_pow, Real.sq_sqrt hKpos.le, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq,
        hv.1 r, one_pow, mul_one]
    simp [hterm, mul_inv_cancel₀ hKpos.ne']
  nlinarith [norm_nonneg (refCodeStateSplit v S)]

/-- **Subsystem decoupling**: for a code projector `P` of distance `d` with orthonormal code basis
`v : Fin (codeDim P) → EuclideanSpace ℂ (QuditConfig n q)`, on any subsystem `S` with `S.card < d`
the reduced reference-code state `ρ_{R, S}` factors as `((codeDim P)⁻¹ • I) ⊗ₖ σ_S` with
`σ_S = partialTraceLeft ρ_{R, S}`, `σ_S.trace = 1`, and `1 ≤ σ_S.rank`. -/
theorem refCodeReducedOn_eq_kronecker {d : ℕ} {P : QuditOp n q}
    (hd : HasDistance P d)
    {v : Fin (codeDim P) → EuclideanSpace ℂ (QuditConfig n q)}
    (hv_orth : Orthonormal ℂ v) (hv_mem : ∀ r, P *ᵥ (v r).ofLp = (v r).ofLp)
    (S : Finset (Fin n)) (hS : S.card < d) :
    let σ := partialTraceLeft (refCodeReducedOn v S)
    refCodeReducedOn v S =
        (((codeDim P : ℂ)⁻¹ • (1 : Matrix (Fin (codeDim P)) (Fin (codeDim P)) ℂ)) ⊗ₖ σ) ∧
      σ.trace = 1 ∧ 1 ≤ σ.rank := by
  let hP := hd.projector
  have hK : 0 < codeDim P := Nat.lt_of_lt_of_le (by decide) hd.nontrivial
  have hK_ne : (codeDim P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hlift (A : Matrix (S → Fin q) (S → Fin q) ℂ) (u₁ u₂ : S → Fin q)
      (w₁ w₂ : (Sᶜ : Finset (Fin n)) → Fin q) :
      liftOp S A ((configSplitEquiv S).symm (u₁, w₁)) ((configSplitEquiv S).symm (u₂, w₂)) =
        if w₁ = w₂ then A u₁ u₂ else 0 := by
    have hproj (u₀ : S → Fin q) (w₀ : (Sᶜ : Finset (Fin n)) → Fin q) :
        (fun i : S => (configSplitEquiv S).symm (u₀, w₀) i.val) = u₀ :=
      congrArg Prod.fst ((configSplitEquiv S).apply_symm_apply (u₀, w₀))
    have hiff : (∀ i, i ∉ S → (configSplitEquiv S).symm (u₁, w₁) i =
        (configSplitEquiv S).symm (u₂, w₂) i) ↔ w₁ = w₂ := by
      simpa only [configSplitEquiv, Equiv.coe_fn_mk, funext_iff, Subtype.forall,
        Finset.mem_compl] using
          (show ((configSplitEquiv S ((configSplitEquiv S).symm (u₁, w₁))).2 =
            (configSplitEquiv S ((configSplitEquiv S).symm (u₂, w₂))).2) ↔ w₁ = w₂ by simp)
    rw [liftOp_apply, hproj, hproj, if_congr hiff rfl rfl]
  have hcoeff (u u' : S → Fin q) : ∃ c : ℂ, ∀ r r' : Fin (codeDim P),
      refCodeReducedOn v S (r, u) (r', u') =
        (codeDim P : ℂ)⁻¹ * (if r = r' then 1 else 0) * c := by
    obtain ⟨c, hc⟩ := hd.detects S hS (liftOp S (Matrix.single u' u 1)) ⟨Matrix.single u' u 1, rfl⟩
    refine ⟨c, fun r r' => ?_⟩
    have hinner_eq :
        star (v r').ofLp ⬝ᵥ (liftOp S (Matrix.single u' u 1) *ᵥ (v r).ofLp) =
          ∑ w : (Sᶜ : Finset (Fin n)) → Fin q,
            (v r).ofLp ((configSplitEquiv S).symm (u, w)) *
              star ((v r').ofLp ((configSplitEquiv S).symm (u', w))) := by
      simp only [dotProduct, mulVec, Pi.star_apply]
      rw [← Fintype.sum_equiv (configSplitEquiv S).symm _ _ fun _ => rfl, Fintype.sum_prod_type]
      simp_rw [← Fintype.sum_equiv (configSplitEquiv S).symm _ _ fun _ => rfl,
        Fintype.sum_prod_type, hlift, Matrix.single_apply]
      simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, mul_ite, mul_zero]
      exact Finset.sum_congr rfl fun w _ => mul_comm _ _
    have hkl_eval :
        star (v r').ofLp ⬝ᵥ (liftOp S (Matrix.single u' u 1) *ᵥ (v r).ofLp) =
          (if r = r' then 1 else 0) * c := by
      have h1 := congrArg (fun M : QuditOp n q => star (v r').ofLp ⬝ᵥ (M *ᵥ (v r).ofLp)) hc
      have hPstar : star (v r').ofLp ᵥ* P = star (v r').ofLp := by
        rw [← hP.conjTranspose_eq, ← star_mulVec, hv_mem r']
      rw [smul_mulVec, hv_mem r, dotProduct_smul, smul_eq_mul,
        orthonormal_star_dotProduct hv_orth r' r, ← mulVec_mulVec, hv_mem r, ← mulVec_mulVec,
        dotProduct_mulVec, hPstar] at h1
      simpa [eq_comm, mul_comm] using h1
    rw [mul_assoc, ← hkl_eval, hinner_eq]
    simp only [refCodeReducedOn, partialTraceRight_apply, pureState_apply,
      refCodeStateSplit, refCodeState, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← ofReal_inv_sqrt_mul_self hK]
    ring
  choose c hc using hcoeff
  let σ₀ : Matrix (S → Fin q) (S → Fin q) ℂ := c
  let σ := partialTraceLeft (refCodeReducedOn v S)
  have hfac : refCodeReducedOn v S =
      (((codeDim P : ℂ)⁻¹ • (1 : Matrix (Fin (codeDim P)) (Fin (codeDim P)) ℂ)) ⊗ₖ σ₀) := by
    ext ⟨r, u⟩ ⟨r', u'⟩
    rw [hc u u' r r', kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hσ_eq : σ = σ₀ := by
    rw [show σ = partialTraceLeft (refCodeReducedOn v S) from rfl, hfac, partialTraceLeft_kronecker,
      trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hK_ne, one_smul]
  have htr : σ.trace = 1 :=
    (isDensityMatrix_pureState
      (norm_refCodeStateSplit hK hv_orth S)).partialTraceRight.partialTraceLeft.trace_eq_one
  have hrank : 1 ≤ σ.rank := by
    by_contra hlt
    have hzero : σ = 0 :=
      Matrix.toLin'.map_eq_zero_iff.mp <| LinearMap.range_eq_bot.mp <|
        Submodule.finrank_eq_zero.mp <| by
          change Module.finrank ℂ (LinearMap.range σ.mulVecLin) = 0
          rw [Matrix.finrank_range_mulVecLin]
          omega
    rw [hzero, trace_zero] at htr
    exact zero_ne_one htr
  rw [← hσ_eq] at hfac
  exact ⟨hfac, htr, hrank⟩

end ErasureAndDecoupling

/-! ### Entropy-free Quantum Singleton Bound -/

section QuantumSingleton

variable {n q d : ℕ}

private def tripartitionEquiv (A B C' : Finset (Fin n))
    (hAB : Disjoint A B) (hAC : Disjoint A C') (hBC : Disjoint B C')
    (hcov : A ∪ B ∪ C' = Finset.univ) :
    ((Aᶜ : Finset (Fin n)) → Fin q) ≃ (B → Fin q) × (C' → Fin q) where
  toFun w :=
    (fun i => w ⟨i.val, Finset.mem_compl.mpr (Finset.disjoint_right.mp hAB i.property)⟩,
     fun i => w ⟨i.val, Finset.mem_compl.mpr (Finset.disjoint_right.mp hAC i.property)⟩)
  invFun p i :=
    if hB : i.val ∈ B then p.fst ⟨i.val, hB⟩
    else
      p.snd ⟨i.val, by
        have huniv : i.val ∈ A ∪ B ∪ C' := hcov.symm ▸ Finset.mem_univ i.val
        have hnotA : i.val ∉ A := Finset.mem_compl.mp i.property
        simp only [Finset.mem_union] at huniv
        rcases huniv with (hA | hB') | hC
        · exact absurd hA hnotA
        · exact absurd hB' hB
        · exact hC⟩
  left_inv w := by
    funext ⟨i, hi⟩
    by_cases hB : i ∈ B <;> simp [hB]
  right_inv p := by
    ext i
    · simp [i.property]
    · have hnotB : i.val ∉ B := Finset.disjoint_right.mp hBC i.property
      simp [hnotB]

/-- Rank-squaring half-step: for any disjoint tripartition `A ⊔ B ⊔ C' = Fin n` with `|A| < d`,
`K * rank(σ_A) ≤ rank(σ_B) * q^{|C'|}` where `σ_S` is the reduced code state on `S`. -/
private theorem codeDim_mul_rank_le_rank_mul_pow
    {P : QuditOp n q} (hd : HasDistance P d)
    {v : Fin (codeDim P) → EuclideanSpace ℂ (QuditConfig n q)}
    (hv_orth : Orthonormal ℂ v) (hv_mem : ∀ r, P *ᵥ (v r).ofLp = (v r).ofLp)
    (A B C' : Finset (Fin n))
    (hAB : Disjoint A B) (hAC : Disjoint A C') (hBC : Disjoint B C')
    (hcov : A ∪ B ∪ C' = Finset.univ) (hA : A.card < d) :
    codeDim P * (partialTraceLeft (refCodeReducedOn v A)).rank ≤
      (partialTraceLeft (refCodeReducedOn v B)).rank * q ^ C'.card := by
  have hK_ne : (codeDim P : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.lt_of_lt_of_le (by decide) hd.nontrivial).ne')
  obtain ⟨hfacA, _, _⟩ := refCodeReducedOn_eq_kronecker hd hv_orth hv_mem A hA
  have hrank_RA : (refCodeReducedOn v A).rank =
      codeDim P * (partialTraceLeft (refCodeReducedOn v A)).rank := by
    conv_lhs => rw [hfacA]
    rw [rank_smul_one_kronecker hK_ne, Fintype.card_fin]
  let e := tripartitionEquiv (q := q) A B C' hAB hAC hBC hcov
  let ρBC : Matrix ((B → Fin q) × (C' → Fin q)) ((B → Fin q) × (C' → Fin q)) ℂ :=
    reindex e e (partialTraceLeft (pureState (refCodeStateSplit v A)))
  have hρBC_trB : partialTraceRight ρBC = partialTraceLeft (refCodeReducedOn v B) := by
    let eB := tripartitionEquiv (q := q) B A C' hAB.symm hBC hAC
      (by rw [Finset.union_comm B A, hcov])
    ext u u'
    simp only [partialTraceRight_apply, ρBC, reindex_apply, submatrix_apply, partialTraceLeft_apply,
      refCodeReducedOn, pureState_apply, refCodeStateSplit, refCodeState]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Fintype.sum_equiv eB.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun wA _ => Finset.sum_congr rfl fun wC _ => ?_
    have hcfg (u₀ : B → Fin q) :
        (configSplitEquiv A).symm (wA, e.symm (u₀, wC)) =
          (configSplitEquiv B).symm (u₀, eB.symm (wA, wC)) := funext fun i => by
      by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B
      · exact (Finset.disjoint_left.mp hAB hiA hiB).elim
      · simp [configSplitEquiv, eB, tripartitionEquiv, hiA, hiB]
      · simp [configSplitEquiv, e, tripartitionEquiv, hiA, hiB]
      · simp [configSplitEquiv, e, eB, tripartitionEquiv, hiA, hiB]
    rw [hcfg u, hcfg u']
  have hρBC_psd : ρBC.PosSemidef :=
    (posSemidef_partialTraceLeft (posSemidef_pureState _)).submatrix _
  have hbound := rank_le_rank_partialTraceRight_mul_card hρBC_psd
  rw [Matrix.rank_reindex, ← rank_partialTraceRight_pureState_eq_left] at hbound
  change (refCodeReducedOn v A).rank ≤ _ at hbound
  rwa [hrank_RA, hρBC_trB, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hbound

private theorem codeDim_le_pow_of_tripartition_lt {P : QuditOp n q}
    (hd : HasDistance P d)
    (A B C' : Finset (Fin n))
    (hAB : Disjoint A B) (hAC : Disjoint A C') (hBC : Disjoint B C')
    (hcov : A ∪ B ∪ C' = Finset.univ)
    (hA : A.card < d) (hB : B.card < d) :
    codeDim P ≤ q ^ C'.card := by
  obtain ⟨v, hv_orth, hv_mem, _⟩ := hd.projector.exists_orthonormalBasis
  obtain ⟨_, _, hrA⟩ := refCodeReducedOn_eq_kronecker hd hv_orth hv_mem A hA
  obtain ⟨_, _, hrB⟩ := refCodeReducedOn_eq_kronecker hd hv_orth hv_mem B hB
  have h1 := codeDim_mul_rank_le_rank_mul_pow hd hv_orth hv_mem A B C' hAB hAC hBC hcov hA
  have h2 := codeDim_mul_rank_le_rank_mul_pow hd hv_orth hv_mem B A C' hAB.symm hBC hAC
    (by rw [Finset.union_comm B A, hcov]) hB
  have hsq : codeDim P * codeDim P ≤ q ^ C'.card * q ^ C'.card :=
    Nat.le_of_mul_le_mul_right
      (by nlinarith [Nat.mul_le_mul h1 h2]) (Nat.mul_pos hrA hrB)
  nlinarith

/-- **Quantum Singleton bound** ([Nielsen and Chuang][NielsenChuang2010]):
any `((n, K, d))_q` quantum error-correcting code with `1 ≤ d` satisfies
`K ≤ q ^ (n - 2 * (d - 1))`. -/
theorem quantum_singleton_bound {P : QuditOp n q}
    (hd : HasDistance P d) (hd1 : 1 ≤ d) :
    codeDim P ≤ q ^ (n - 2 * (d - 1)) := by
  let A : Finset (Fin n) := Finset.univ.filter fun i => i.val < d - 1
  let B : Finset (Fin n) := Finset.univ.filter fun i => d - 1 ≤ i.val ∧ i.val < 2 * (d - 1)
  let C' : Finset (Fin n) := Finset.univ.filter fun i => 2 * (d - 1) ≤ i.val
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun i hA hB => by
    simp only [A, B, Finset.mem_filter] at hA hB
    omega
  have hAC : Disjoint A C' := Finset.disjoint_left.mpr fun i hA hC => by
    simp only [A, C', Finset.mem_filter] at hA hC
    omega
  have hBC : Disjoint B C' := Finset.disjoint_left.mpr fun i hB hC => by
    simp only [B, C', Finset.mem_filter] at hB hC
    omega
  have hcov : A ∪ B ∪ C' = Finset.univ := by
    ext i
    simp only [A, B, C', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hA : A.card < d := by
    have hle : (A.map Fin.valEmbedding).card ≤ (Finset.range (d - 1)).card :=
      Finset.card_le_card fun k hk => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    rw [Finset.card_map, Finset.card_range] at hle
    omega
  have hB : B.card < d := by
    have hle : (B.map Fin.valEmbedding).card ≤ (Finset.Ico (d - 1) (2 * (d - 1))).card :=
      Finset.card_le_card fun k hk => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
        exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
    rw [Finset.card_map, Nat.card_Ico] at hle
    omega
  have hC : C'.card = n - 2 * (d - 1) := by
    have heq : C'.map Fin.valEmbedding = Finset.Ico (2 * (d - 1)) n := by
      ext k
      simp only [C', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Ico]
      exact ⟨fun ⟨i, hi, h⟩ => h ▸ ⟨hi, i.isLt⟩, fun ⟨h1, h2⟩ => ⟨⟨k, h2⟩, h1, rfl⟩⟩
    simpa only [Finset.card_map, Nat.card_Ico] using congrArg Finset.card heq
  simpa only [hC] using codeDim_le_pow_of_tripartition_lt hd A B C' hAB hAC hBC hcov hA hB

/-- When `1 ≤ d` and `n < 2 * (d - 1)`, no nontrivial (`K ≥ 2`) quantum code of distance `d`
exists: `¬ HasDistance P d`. -/
theorem quantum_singleton_bound_lt {P : QuditOp n q}
    (hd1 : 1 ≤ d) (hnd : n < 2 * (d - 1)) :
    ¬ HasDistance P d := fun hd => by
  have h := quantum_singleton_bound hd hd1
  rw [Nat.sub_eq_zero_of_le hnd.le, pow_zero] at h
  exact absurd (hd.nontrivial.trans h) (by decide)

/-- **No-cloning / bipartition erasure obstruction**: if `Fin n` admits a disjoint bipartition
`A ∪ B = Finset.univ` with `A.card < d` and `B.card < d`, then no nontrivial code projector `P`
can have distance `d`. -/
theorem not_hasDistance_of_bipartition_lt {P : QuditOp n q}
    (A B : Finset (Fin n)) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hA : A.card < d) (hB : B.card < d) :
    ¬ HasDistance P d := fun hd => by
  have h := codeDim_le_pow_of_tripartition_lt hd A B ∅ hdisj
    (Finset.disjoint_empty_right A) (Finset.disjoint_empty_right B)
    (by rwa [Finset.union_empty]) hA hB
  rw [Finset.card_empty, pow_zero] at h
  exact absurd (hd.nontrivial.trans h) (by decide)

end QuantumSingleton

/-! ### Weyl-Heisenberg basis and Non-degenerate Quantum Hamming Bound -/

section WeylHeisenbergAndHamming

private theorem exp_two_pi_I_div_eq_of_int_modEq {q : ℕ} (hq : q ≠ 0) {m₁ m₂ : ℤ}
    (hmod : m₁ ≡ m₂ [ZMOD (q : ℤ)]) :
    Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) / (q : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m₂ : ℂ) / (q : ℂ)) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp hmod.symm)
  refine ⟨k, ?_⟩
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hm₁ : (m₁ : ℂ) = (m₂ : ℂ) + (q : ℂ) * (k : ℂ) := by
    have hkC : (m₁ : ℂ) - (m₂ : ℂ) = (q : ℂ) * (k : ℂ) := by exact_mod_cast hk
    linear_combination hkC
  rw [hm₁]
  field_simp [hqC]

/-- Single-qudit **Weyl-Heisenberg (generalized Pauli) operator** `X^a * Z^b` on `ℂ^q`,
with `(X^a * Z^b)_{x, y} = δ_{x, (y + a) mod q} · ω^{b y}` where `ω = exp(2πi / q)`. -/
noncomputable def weylHeisenberg (q : ℕ) (a b : Fin q) : Matrix (Fin q) (Fin q) ℂ :=
  fun x y =>
    if x.val = (y.val + a.val) % q then
      Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℂ) * (y.val : ℂ)) / (q : ℂ))
    else 0

/-- Multi-qudit Weyl-Heisenberg error operator `⨂_{i : Fin n} X^{a_i} Z^{b_i}`. -/
@[expose] noncomputable def weylHeisenbergN (n q : ℕ) (σ : Fin n → Fin q × Fin q) : QuditOp n q :=
  transversalMatrix fun i => weylHeisenberg q (σ i).fst (σ i).snd

/-- Support of a Weyl-Heisenberg error label `σ`: sites where `σ i ≠ (0, 0)`. -/
@[expose] def errorSupport {n q : ℕ} [NeZero q] (σ : Fin n → Fin q × Fin q) : Finset (Fin n) :=
  Finset.univ.filter fun i => σ i ≠ (0, 0)

/-- Hamming weight of a Weyl-Heisenberg error label `σ`: number of nontrivial sites. -/
@[expose] def errorWeight {n q : ℕ} [NeZero q] (σ : Fin n → Fin q × Fin q) : ℕ :=
  (errorSupport σ).card

theorem weylHeisenberg_zero_zero (q : ℕ) [NeZero q] :
    weylHeisenberg q 0 0 = 1 := by
  ext x y
  simp [weylHeisenberg, Matrix.one_apply, Nat.mod_eq_of_lt y.isLt, Fin.ext_iff]

theorem weylHeisenberg_mem_unitaryGroup (q : ℕ) (a b : Fin q) :
    weylHeisenberg q a b ∈ unitaryGroup (Fin q) ℂ := by
  have : NeZero q := ⟨a.pos.ne'⟩
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, weylHeisenberg,
    ← Fin.val_add, Fin.val_inj, apply_ite star, star_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_left_inj]
  split_ifs with hxy
  · subst hxy
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    convert Complex.exp_zero
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  · exact mul_zero _

theorem weylHeisenbergN_mem_unitaryGroup (n q : ℕ) (σ : Fin n → Fin q × Fin q) :
    weylHeisenbergN n q σ ∈ unitaryGroup (QuditConfig n q) ℂ :=
  transversalMatrix_mem_unitaryGroup fun i => weylHeisenberg_mem_unitaryGroup q (σ i).fst (σ i).snd

theorem weylHeisenberg_mul {q : ℕ} [NeZero q] (a₁ b₁ a₂ b₂ : Fin q) :
    weylHeisenberg q a₁ b₁ * weylHeisenberg q a₂ b₂ =
      Complex.exp (2 * Real.pi * Complex.I * ((b₁.val : ℂ) * (a₂.val : ℂ)) / (q : ℂ)) •
        weylHeisenberg q (a₁ + a₂) (b₁ + b₂) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, weylHeisenberg,
    ← Fin.val_add, Fin.val_inj, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [add_assoc, add_comm a₂ a₁]
  split_ifs with hx
  · rw [← Complex.exp_add, ← Complex.exp_add]
    have harg (c₁ d₁ c₂ d₂ : ℕ) :
        2 * Real.pi * Complex.I * ((c₁ : ℂ) * (d₁ : ℂ)) / (q : ℂ) +
        2 * Real.pi * Complex.I * ((c₂ : ℂ) * (d₂ : ℂ)) / (q : ℂ) =
        2 * Real.pi * Complex.I * (((c₁ * d₁ + c₂ * d₂ : ℤ) : ℂ)) / (q : ℂ) := by
      push_cast
      ring
    have hmod (u v : Fin q) : ((u + v).val : ℤ) ≡ (u.val + v.val : ℤ) [ZMOD (q : ℤ)] := by
      rw [Fin.val_add, Int.ModEq]
      exact_mod_cast Nat.mod_mod (u.val + v.val) q
    rw [harg, harg]
    refine exp_two_pi_I_div_eq_of_int_modEq (NeZero.ne q) ?_
    calc (b₁.val : ℤ) * ((y + a₂).val : ℤ) + (b₂.val : ℤ) * (y.val : ℤ)
        ≡ (b₁.val : ℤ) * ((y.val : ℤ) + (a₂.val : ℤ)) + (b₂.val : ℤ) * (y.val : ℤ) [ZMOD (q : ℤ)] :=
          ((hmod y a₂).mul_left _).add_right _
      _ = (b₁.val : ℤ) * (a₂.val : ℤ) + ((b₁.val : ℤ) + (b₂.val : ℤ)) * (y.val : ℤ) := by ring
      _ ≡ (b₁.val : ℤ) * (a₂.val : ℤ) + ((b₁ + b₂).val : ℤ) * (y.val : ℤ) [ZMOD (q : ℤ)] :=
          ((hmod b₁ b₂).symm.mul_right _).add_left _
  · exact zero_mul _

theorem weylHeisenberg_conjTranspose {q : ℕ} [NeZero q] (a b : Fin q) :
    (weylHeisenberg q a b)ᴴ =
      Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℂ) * (a.val : ℂ)) / (q : ℂ)) •
        weylHeisenberg q (-a) (-b) := by
  have hprod :
      (Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℂ) * (a.val : ℂ)) / (q : ℂ)) •
          weylHeisenberg q (-a) (-b)) * weylHeisenberg q a b = 1 := by
    rw [Matrix.smul_mul, weylHeisenberg_mul, neg_add_cancel, neg_add_cancel,
      weylHeisenberg_zero_zero, smul_smul, ← Complex.exp_add]
    have harg :
        2 * Real.pi * Complex.I * ((b.val : ℂ) * (a.val : ℂ)) / (q : ℂ) +
        2 * Real.pi * Complex.I * (((-b).val : ℂ) * (a.val : ℂ)) / (q : ℂ) =
        2 * Real.pi * Complex.I * ((((b.val + (-b).val : ℕ) : ℤ) * (a.val : ℤ) : ℤ) : ℂ) /
          (q : ℂ) := by
      push_cast
      ring
    have hneg : ((b.val + (-b).val : ℕ) : ℤ) ≡ (0 : ℤ) [ZMOD (q : ℤ)] := by
      have h0 : (b.val + (-b).val) % q = 0 := by rw [← Fin.val_add, add_neg_cancel, Fin.val_zero]
      rw [Int.ModEq]
      exact_mod_cast h0
    rw [harg, exp_two_pi_I_div_eq_of_int_modEq (NeZero.ne q)
      (by simpa only [zero_mul] using hneg.mul_right (a.val : ℤ))]
    simp
  have hunit' : weylHeisenberg q a b * (weylHeisenberg q a b)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using
      mem_unitaryGroup_iff.mp (weylHeisenberg_mem_unitaryGroup q a b)
  simpa only [Matrix.one_mul, Matrix.mul_assoc, hunit', Matrix.mul_one] using
    congrArg (· * (weylHeisenberg q a b)ᴴ) hprod.symm

/-- Product of the adjoint of one multi-qudit Weyl-Heisenberg operator with another is a
unit-modulus scalar multiple of the difference Weyl-Heisenberg operator. -/
theorem weylHeisenbergN_conjTranspose_mul {n q : ℕ} [NeZero q]
    (σ τ : Fin n → Fin q × Fin q) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      (weylHeisenbergN n q σ)ᴴ * weylHeisenbergN n q τ =
        z • weylHeisenbergN n q (fun i => ((τ i).fst - (σ i).fst, (τ i).snd - (σ i).snd)) := by
  let ph (a b : Fin q) : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) * (b.val : ℂ)) / (q : ℂ))
  have hnorm (a b : Fin q) : ‖ph a b‖ = 1 := by
    dsimp only [ph]
    rw [show 2 * Real.pi * Complex.I * ((a.val : ℂ) * (b.val : ℂ)) / (q : ℂ) =
      (((2 * Real.pi * (a.val : ℝ) * (b.val : ℝ) / (q : ℝ) : ℝ) : ℂ)) * Complex.I by
        push_cast
        ring]
    exact Complex.norm_exp_ofReal_mul_I _
  refine ⟨∏ i : Fin n, ph (σ i).2 (σ i).1 * ph (-(σ i).2) (τ i).1,
    by simp [norm_prod, hnorm], ?_⟩
  simp only [weylHeisenbergN, transversalMatrix_conjTranspose, transversalMatrix_mul]
  ext x y
  simp only [transversalMatrix, Matrix.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [weylHeisenberg_conjTranspose, Matrix.smul_mul, weylHeisenberg_mul, smul_smul]
  simp only [Matrix.smul_apply, smul_eq_mul, neg_add_eq_sub, ph]

/-- Specialization of `weylHeisenberg` to qubits (`q = 2`): `X^1 Z^0 = X`. -/
theorem weylHeisenberg_q2_one_zero :
    weylHeisenberg 2 1 0 = !![(0 : ℂ), 1; 1, 0] := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [weylHeisenberg]

private theorem exp_two_pi_I_div_two :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 2) = -1 := by
  have hpi : 2 * (Real.pi : ℂ) * Complex.I / 2 = (Real.pi : ℂ) * Complex.I := by ring
  rw [hpi, Complex.exp_pi_mul_I]

/-- Specialization of `weylHeisenberg` to qubits (`q = 2`): `X^0 Z^1 = Z`. -/
theorem weylHeisenberg_q2_zero_one :
    weylHeisenberg 2 0 1 = !![(1 : ℂ), 0; 0, -1] := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [weylHeisenberg, exp_two_pi_I_div_two]

/-- Specialization of `weylHeisenberg` to qubits (`q = 2`): `X^1 Z^1 = X * Z = -i Y`. -/
theorem weylHeisenberg_q2_one_one :
    weylHeisenberg 2 1 1 = !![(0 : ℂ), -1; 1, 0] := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [weylHeisenberg, exp_two_pi_I_div_two]

/-- Every multi-qudit Weyl-Heisenberg operator `weylHeisenbergN n q σ` is supported on
`errorSupport σ`. -/
theorem weylHeisenbergN_isSupportedOn {n q : ℕ} [NeZero q] (σ : Fin n → Fin q × Fin q) :
    IsSupportedOn (errorSupport σ) (weylHeisenbergN n q σ) := by
  let A : Matrix (errorSupport σ → Fin q) (errorSupport σ → Fin q) ℂ := fun u v =>
    ∏ i : errorSupport σ, weylHeisenberg q (σ i.val).fst (σ i.val).snd (u i) (v i)
  refine ⟨A, ?_⟩
  ext x y
  rw [liftOp_apply, weylHeisenbergN, transversalMatrix,
    ← Finset.prod_mul_prod_compl (errorSupport σ)]
  have htriv : ∀ i ∈ (errorSupport σ)ᶜ,
      weylHeisenberg q (σ i).fst (σ i).snd (x i) (y i) = if x i = y i then 1 else 0 := by
    intro i hi
    have h0 : σ i = (0, 0) := by simpa [errorSupport] using hi
    rw [h0, weylHeisenberg_zero_zero, Matrix.one_apply]
  rw [Finset.prod_congr rfl htriv]
  split_ifs with hout
  · have h1 : ∏ i ∈ (errorSupport σ)ᶜ, (if x i = y i then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [hout i (Finset.mem_compl.mp hi)]
    rw [h1, mul_one, ← Finset.prod_attach (errorSupport σ)]
    rfl
  · push Not at hout
    obtain ⟨i, hi, hne⟩ := hout
    rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hi) (by simp [hne]), mul_zero]

/-- Exact volume of the `n`-qudit Weyl-Heisenberg Hamming ball of radius `t`:
`|{σ : Fin n → Fin q × Fin q | errorWeight σ ≤ t}| = ∑_{j=0}^t (q^2 - 1)^j * C(n, j)`. -/
theorem card_errorWeight_le (n q t : ℕ) [NeZero q] :
    ((Finset.univ : Finset (Fin n → Fin q × Fin q)).filter (fun σ => errorWeight σ ≤ t)).card =
      ∑ j ∈ Finset.range (t + 1), (q ^ 2 - 1) ^ j * n.choose j := by
  let nz := {p : Fin q × Fin q // p ≠ (0, 0)}
  have hfiber (S : Finset (Fin n)) :
      (Finset.univ.filter fun σ : Fin n → Fin q × Fin q => errorSupport σ = S).card =
        (q ^ 2 - 1) ^ S.card := by
    let e : {σ : Fin n → Fin q × Fin q // errorSupport σ = S} ≃ (S → nz) :=
      { toFun := fun σ i =>
          ⟨σ.val i.val, (Finset.mem_filter.mp
            (show i.val ∈ errorSupport σ.val by rw [σ.property]; exact i.property)).2⟩
        invFun := fun f => ⟨fun i => if h : i ∈ S then (f ⟨i, h⟩).val else (0, 0), by
          ext i
          by_cases h : i ∈ S <;> simp [errorSupport, h, fun h' => (f ⟨i, h'⟩).property]⟩
        left_inv := fun σ => Subtype.ext <| funext fun i => by
          by_cases h : i ∈ S
          · simp [h]
          · have hi : σ.val i = (0, 0) := by
              have hni : i ∉ errorSupport σ.val := by rwa [σ.property]
              simpa [errorSupport] using hni
            simp [h, hi]
        right_inv := fun f => funext fun ⟨i, hi⟩ => Subtype.ext (by simp [hi]) }
    have hcard_nz : Fintype.card nz = q ^ 2 - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, sq, Fintype.card_unique]
    simpa [Fintype.card_subtype, Fintype.card_fun, hcard_nz] using Fintype.card_congr e
  rw [Finset.card_eq_sum_card_fiberwise (f := errorWeight) (t := Finset.range (t + 1))
    fun σ hσ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hσ).2)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hmaps : ∀ σ ∈ ((Finset.univ : Finset (Fin n → Fin q × Fin q)).filter
      (fun σ => errorWeight σ ≤ t)).filter (fun σ => errorWeight σ = j),
      errorSupport σ ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)) := fun σ hσ =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hσ).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      ((((Finset.univ : Finset (Fin n → Fin q × Fin q)).filter (fun σ => errorWeight σ ≤ t)).filter
          (fun σ => errorWeight σ = j)).filter (fun σ => errorSupport σ = S)).card =
        (q ^ 2 - 1) ^ j := fun S hS => by
    have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
    rw [← hScard, ← hfiber S]
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h =>
      ⟨⟨by simpa only [errorWeight, h, hScard] using Nat.le_of_lt_succ (Finset.mem_range.mp hj),
        by rw [errorWeight, h, hScard]⟩, h⟩⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]

/-- **Basis-free non-degenerate quantum dimension packing bound**: if a code projector `P` on `ι`
satisfies the Knill-Laflamme condition `P * (E a)ᴴ * E b * P = c a b • P` for an error family
`E : α → Matrix ι ι ℂ` with injective Gram matrix `c`, then `codeDim P * |α| ≤ |ι|`. -/
theorem codeDim_mul_card_le_of_nondegenerate {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α]
    {P : Matrix ι ι ℂ} (hP : IsCodeProjector P)
    {E : α → Matrix ι ι ℂ} {c : Matrix α α ℂ}
    (hKL : ∀ a b, P * (E a)ᴴ * E b * P = c a b • P)
    (hinj : ∀ v : α → ℂ, c *ᵥ v = 0 → v = 0) :
    codeDim P * Fintype.card α ≤ Fintype.card ι := by
  obtain ⟨v, hv_orth, hv_mem, _⟩ := hP.exists_orthonormalBasis
  let Φ : (α × Fin (codeDim P) → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun f => ∑ a : α, ∑ r : Fin (codeDim P), f (a, r) • (E a *ᵥ (v r).ofLp)
      map_add' := fun f g => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hinner (a' a : α) (r' r : Fin (codeDim P)) :
        star (E a' *ᵥ (v r').ofLp) ⬝ᵥ (E a *ᵥ (v r).ofLp) =
          c a' a * (if r' = r then 1 else 0) := by
      have h1 := congrArg (fun M : Matrix ι ι ℂ => star (v r').ofLp ⬝ᵥ (M *ᵥ (v r).ofLp))
        (hKL a' a)
      have hPstar : star (v r').ofLp ᵥ* P = star (v r').ofLp := by
        rw [← hP.conjTranspose_eq, ← star_mulVec, hv_mem r']
      rw [smul_mulVec, hv_mem r, dotProduct_smul, smul_eq_mul,
        orthonormal_star_dotProduct hv_orth r' r, ← mulVec_mulVec, hv_mem r, ← mulVec_mulVec,
        ← mulVec_mulVec, dotProduct_mulVec, hPstar, dotProduct_mulVec, ← star_mulVec] at h1
      exact h1
    have hrow (r' : Fin (codeDim P)) : c *ᵥ (fun a => f (a, r')) = 0 := by
      ext a'
      have h0 : star (E a' *ᵥ (v r').ofLp) ⬝ᵥ (Φ f) = 0 := by rw [hf, dotProduct_zero]
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_sum, dotProduct_smul,
        smul_eq_mul, hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true] at h0
      simpa [mulVec, dotProduct, mul_comm] using h0
    funext ⟨a, r'⟩
    exact congrFun (hinj (fun a => f (a, r')) (hrow r')) a
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_self, mul_one, Fintype.card_prod, Fintype.card_fin] at hle
  rwa [Nat.mul_comm] at hle

/-- A quantum code `P` of distance at least `d` is **non-degenerate** if the Knill-Laflamme
Gram matrix for all Weyl-Heisenberg errors of weight at most `⌊(d - 1) / 2⌋` is injective. -/
structure IsNonDegenerate {n q : ℕ} [NeZero q] (P : QuditOp n q) (d : ℕ) : Prop where
  /-- The orthogonal projector encodes a nontrivial code of distance at least `d`. -/
  hasDistance : HasDistance P d
  /-- The Weyl-Heisenberg errors of weight at most `(d - 1) / 2` admit an injective
  Knill-Laflamme Gram matrix. -/
  exists_injective_gram :
    ∃ c : Matrix {σ : Fin n → Fin q × Fin q // errorWeight σ ≤ (d - 1) / 2}
        {σ : Fin n → Fin q × Fin q // errorWeight σ ≤ (d - 1) / 2} ℂ,
      (∀ σ τ,
        P * (weylHeisenbergN n q σ.val)ᴴ * weylHeisenbergN n q τ.val * P = c σ τ • P) ∧
      (∀ v, c *ᵥ v = 0 → v = 0)

/-- Sufficient condition for non-degeneracy: pairwise orthogonal Weyl-Heisenberg errors of weight
at most `⌊(d - 1) / 2⌋` yield the identity Knill-Laflamme matrix `c = 1`. -/
theorem isNonDegenerate_of_orthogonal {n q d : ℕ} [NeZero q] {P : QuditOp n q}
    (hd : HasDistance P d)
    (horth : ∀ σ τ : Fin n → Fin q × Fin q,
      errorWeight σ ≤ (d - 1) / 2 → errorWeight τ ≤ (d - 1) / 2 →
      P * (weylHeisenbergN n q σ)ᴴ * weylHeisenbergN n q τ * P =
        (if σ = τ then (1 : ℂ) else 0) • P) :
    IsNonDegenerate P d :=
  ⟨hd, 1, fun σ τ => by
      simpa only [Matrix.one_apply, Subtype.ext_iff] using
        horth σ.val τ.val σ.property τ.property,
    fun v hv => by rwa [Matrix.one_mulVec] at hv⟩

/-- **Non-degenerate Quantum Hamming bound** ([Nielsen and Chuang][NielsenChuang2010]):
any non-degenerate `((n, K, d))_q` quantum code satisfies
`K * ∑_{j=0}^{⌊(d-1)/2⌋} (q^2 - 1)^j * C(n, j) ≤ q^n`. -/
theorem quantum_hamming_bound_nondegenerate {n q d : ℕ} [NeZero q] {P : QuditOp n q}
    (hnd : IsNonDegenerate P d) :
    codeDim P * ∑ j ∈ Finset.range ((d - 1) / 2 + 1), (q ^ 2 - 1) ^ j * n.choose j ≤ q ^ n := by
  obtain ⟨c, hc, hinj⟩ := hnd.exists_injective_gram
  simpa only [Fintype.card_subtype, card_errorWeight_le, Fintype.card_fun, Fintype.card_fin] using
    codeDim_mul_card_le_of_nondegenerate hnd.hasDistance.projector hc hinj

end WeylHeisenbergAndHamming

end Cslib.Quantum.ErrorCorrection
