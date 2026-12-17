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
    rw [partialTraceRight_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pureState_apply, conjTranspose_apply]
  have hL : partialTraceLeft (pureState ψ) = (Mᴴ * M)ᵀ := by
    ext k k'
    rw [partialTraceLeft_apply, transpose_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pureState_apply, conjTranspose_apply]
    exact mul_comm _ _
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
  have hslice_ker : ∀ (u : α → ℂ), σ *ᵥ u = 0 → ∀ (k : β),
      ρ *ᵥ (fun p : α × β => if p.2 = k then u p.1 else 0) = 0 := by
    intro u hu k
    let δ : β → (α × β) → ℂ := fun j p => if p.2 = j then u p.1 else 0
    have hdot_sum : ∑ j : β, star (δ j) ⬝ᵥ (ρ *ᵥ δ j) = 0 := by
      have h0 : star u ⬝ᵥ (σ *ᵥ u) = 0 := by rw [hu, dotProduct_zero]
      rw [← h0]
      have hterm : ∀ j : β, star (δ j) ⬝ᵥ (ρ *ᵥ δ j) =
          ∑ i : α, ∑ i' : α, star (u i) * ρ (i, j) (i', j) * u i' := fun j => by
        simp only [dotProduct, mulVec, Pi.star_apply, δ, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun b _ hb => by simp [hb])]
        simp only [ite_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun b' _ hb' => by simp [hb'])]
        simp only [ite_true]
        ring
      simp_rw [hterm]
      sum_ring [dotProduct, mulVec, Pi.star_apply, σ, partialTraceRight_apply]
    have hdot_k : star (δ k) ⬝ᵥ (ρ *ᵥ δ k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        hρ.dotProduct_mulVec_nonneg (δ j)).mp hdot_sum k (Finset.mem_univ k)
    exact hρ.dotProduct_mulVec_zero_iff.mp hdot_k
  let f : (β → LinearMap.ker σ.mulVecLin) →ₗ[ℂ] LinearMap.ker ρ.mulVecLin :=
    { toFun := fun g =>
        ⟨fun p => (g p.2).val p.1, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          have hdecomp : (fun p : α × β => (g p.2).val p.1) =
              ∑ k : β, fun p : α × β => if p.2 = k then (g k).val p.1 else 0 := by
            ext ⟨i, j⟩
            simp only [Finset.sum_apply]
            rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
              (fun k _ hkj => by simp [Ne.symm hkj])]
            simp
          rw [hdecomp, mulVec_sum]
          exact Finset.sum_eq_zero fun k _ =>
            hslice_ker (g k).val (LinearMap.mem_ker.mp (g k).property) k⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf_inj : Function.Injective f := by
    intro g₁ g₂ h
    funext k
    ext i
    have hi := congrFun (congrArg Subtype.val h) (i, k)
    exact hi
  have hker_le : Fintype.card β * Module.finrank ℂ (LinearMap.ker σ.mulVecLin) ≤
      Module.finrank ℂ (LinearMap.ker ρ.mulVecLin) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hf_inj
    simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] using h1
  have hρ_rn : ρ.rank + Module.finrank ℂ (LinearMap.ker ρ.mulVecLin) =
      Fintype.card α * Fintype.card β := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self, mul_one, Fintype.card_prod]
  have hσ_rn : σ.rank + Module.finrank ℂ (LinearMap.ker σ.mulVecLin) = Fintype.card α := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self, mul_one]
  have hmul : σ.rank * Fintype.card β +
      Module.finrank ℂ (LinearMap.ker σ.mulVecLin) * Fintype.card β =
      Fintype.card α * Fintype.card β := by
    rw [← Nat.add_mul, hσ_rn]
  have hker_le' : Module.finrank ℂ (LinearMap.ker σ.mulVecLin) * Fintype.card β ≤
      Module.finrank ℂ (LinearMap.ker ρ.mulVecLin) := by
    simpa only [Nat.mul_comm] using hker_le
  change ρ.rank ≤ σ.rank * Fintype.card β
  omega

/-- For a positive semidefinite bipartite matrix `ρ` on `α × β`, its rank is at most
`rank(Tr_A ρ) * |α|`. -/
theorem rank_le_rank_partialTraceLeft_mul_card [Fintype α] [Finite β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) :
    ρ.rank ≤ (partialTraceLeft ρ).rank * Fintype.card α := by
  have : Fintype β := Fintype.ofFinite β
  let ρ' : Matrix (β × α) (β × α) ℂ :=
    reindex (Equiv.prodComm α β) (Equiv.prodComm α β) ρ
  have hρ' : ρ'.PosSemidef := hρ.submatrix _
  have hrank : ρ'.rank = ρ.rank := Matrix.rank_reindex _ _ ρ
  have htr : partialTraceRight ρ' = partialTraceLeft ρ := partialTraceRight_reindex_prodComm ρ
  have hle := rank_le_rank_partialTraceRight_mul_card hρ'
  rwa [hrank, htr] at hle

private theorem rank_smul_one_kronecker [Fintype α] [Finite β] [DecidableEq α]
    {c : ℂ} (hc : c ≠ 0) (A : Matrix β β ℂ) :
    ((c • (1 : Matrix α α ℂ)) ⊗ₖ A).rank = Fintype.card α * A.rank := by
  have : Fintype β := Fintype.ofFinite β
  let M : Matrix (α × β) (α × β) ℂ := (c • (1 : Matrix α α ℂ)) ⊗ₖ A
  have hmulVec : ∀ (v : α × β → ℂ) (i : α) (j : β),
      (M *ᵥ v) (i, j) = c * (A *ᵥ (fun j' => v (i, j'))) j := by
    intro v i j
    simp only [M, mulVec, dotProduct, kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun i' _ hi' => by simp [Ne.symm hi'])]
    sum_ring [ite_true]
  let e : LinearMap.range M.mulVecLin ≃ₗ[ℂ] (α → LinearMap.range A.mulVecLin) :=
    { toFun := fun w i =>
        ⟨fun j => w.val (i, j), by
          obtain ⟨v, hv⟩ := w.property
          refine ⟨fun j' => c * v (i, j'), ?_⟩
          ext j
          have hj := congrFun hv (i, j)
          rw [Matrix.mulVecLin_apply, hmulVec] at hj
          rw [Matrix.mulVecLin_apply, ← hj]
          sum_ring [mulVec, dotProduct]⟩
      invFun := fun g =>
        ⟨fun p => (g p.1).val p.2, by
          choose u hu using fun i => (g i).property
          refine ⟨fun p => c⁻¹ * u p.1 p.2, ?_⟩
          ext ⟨i, j⟩
          rw [Matrix.mulVecLin_apply, hmulVec]
          have hsc : A *ᵥ (fun j' => c⁻¹ * u i j') = c⁻¹ • (A *ᵥ u i) := by
            simpa only [Pi.smul_def, smul_eq_mul] using mulVec_smul A c⁻¹ (u i)
          rw [hsc, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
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

/-- The erasure/depolarizing Kraus channel on a subsystem `S ⊆ Fin n` is trace-preserving
whenever `1 ≤ q`. -/
theorem erasureKraus_isCPTP (hq : 1 ≤ q) (S : Finset (Fin n)) :
    IsCPTP (erasureKraus (n := n) (q := q) S) := by
  rw [IsCPTP]
  have hqpos : 0 < ((q ^ S.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hsq : (((Real.sqrt ((q ^ S.card : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((q ^ S.card : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) =
      (((q ^ S.card : ℕ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (le_of_lt hqpos),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have hterm : ∀ p : (S → Fin q) × (S → Fin q),
      (erasureKraus (n := n) (q := q) S p)ᴴ * erasureKraus (n := n) (q := q) S p =
        (((q ^ S.card : ℕ) : ℂ))⁻¹ • liftOp S (Matrix.single p.snd p.snd (1 : ℂ)) := by
    intro ⟨u, v⟩
    simp only [erasureKraus, conjTranspose_smul, liftOp_conjTranspose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, liftOp_mul]
    rw [Complex.star_def, Complex.conj_ofReal, hsq]
    congr 2
    rw [conjTranspose_single, star_one, single_mul_single_same, mul_one]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  have hinner :
      ∑ v : S → Fin q,
        (((q ^ S.card : ℕ) : ℂ))⁻¹ • liftOp S (Matrix.single v v (1 : ℂ)) =
        (((q ^ S.card : ℕ) : ℂ))⁻¹ • (1 : QuditOp n q) := by
    rw [← Finset.smul_sum]
    congr 1
    have hlift_sum : ∀ s : Finset (S → Fin q),
        ∑ v ∈ s, liftOp S (Matrix.single v v (1 : ℂ)) =
          liftOp S (∑ v ∈ s, Matrix.single v v (1 : ℂ)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        ext x y
        rw [liftOp_apply]
        split_ifs <;> rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ih, liftOp_add]
    rw [hlift_sum, sum_single_one, liftOp_one]
  rw [Finset.sum_congr rfl fun _ _ => hinner]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hcard : Fintype.card (S → Fin q) = q ^ S.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [hcard, mul_inv_cancel₀ (by exact_mod_cast ne_of_gt hqpos), one_smul]

/-- Every subsystem `S` of size strictly smaller than the code distance `d` is correctable against
complete erasure/depolarization via a CPTP recovery channel. -/
theorem exists_erasure_recovery_of_hasDistance {d : ℕ} {P : QuditOp n q}
    (hq : 1 ≤ q) (hd : HasDistance P d)
    (S : Finset (Fin n)) (hS : S.card < d) :
    ExistsRecoveryChannel P (erasureKraus (n := n) (q := q) S) := by
  have hCPTP : IsCPTP (erasureKraus (n := n) (q := q) S) := erasureKraus_isCPTP hq S
  have hKL : KnillLaflammeCondition P (erasureKraus (n := n) (q := q) S) := by
    refine hd.knillLaflamme_of_support_union_lt (fun _ => S) (erasureKraus S) ?_ ?_
    · intro p
      refine ⟨(((Real.sqrt ((q ^ S.card : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        Matrix.single p.fst p.snd (1 : ℂ), ?_⟩
      rw [erasureKraus, liftOp_smul]
    · intro _ _
      rwa [Finset.union_self]
  exact (knillLaflamme_iff_exists_recovery hd.projector hCPTP).mp hKL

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
  have hsq : ‖refCodeStateSplit v S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let eFull : ((Fin K × (S → Fin q)) × ((Sᶜ : Finset (Fin n)) → Fin q)) ≃
        (Fin K × QuditConfig n q) :=
      { toFun := fun p => (p.fst.fst, (configSplitEquiv S).symm (p.fst.snd, p.snd))
        invFun := fun p =>
          ((p.fst, (configSplitEquiv S p.snd).fst), (configSplitEquiv S p.snd).snd)
        left_inv := fun ⟨⟨r, u⟩, w⟩ => by
          simp only [Equiv.apply_symm_apply]
        right_inv := fun ⟨r, x⟩ => by
          simp only [Prod.mk.eta, Equiv.symm_apply_apply] }
    have hsplit :
        ∑ p : (Fin K × (S → Fin q)) × ((Sᶜ : Finset (Fin n)) → Fin q),
          ‖(refCodeStateSplit v S).ofLp p‖ ^ 2 =
        ∑ r : Fin K, ∑ x : QuditConfig n q, ‖(refCodeState v).ofLp (r, x)‖ ^ 2 := by
      have hprod := Fintype.sum_prod_type
        (fun p : Fin K × QuditConfig n q => ‖(refCodeState v).ofLp p‖ ^ 2)
      rw [← hprod]
      exact Fintype.sum_equiv eFull _ _ fun _ => rfl
    rw [hsplit]
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hterm : ∀ r : Fin K, ∑ x : QuditConfig n q, ‖(refCodeState v).ofLp (r, x)‖ ^ 2 =
        (K : ℝ)⁻¹ := by
      intro r
      have h1 : ∀ x : QuditConfig n q,
          ‖(refCodeState v).ofLp (r, x)‖ ^ 2 = (K : ℝ)⁻¹ * ‖(v r).ofLp x‖ ^ 2 := by
        intro x
        simp only [refCodeState, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, inv_pow, Real.sq_sqrt (le_of_lt hKpos)]
      simp_rw [h1]
      rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hv.1 r, one_pow, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (ne_of_gt hKpos)]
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
  have hKpos : (0 : ℝ) < (codeDim P : ℝ) := by exact_mod_cast hK
  have hK_ne : (codeDim P : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hK
  have hproj (u₁ : S → Fin q) (w : (Sᶜ : Finset (Fin n)) → Fin q) :
      (fun i : S => (configSplitEquiv S).symm (u₁, w) i.val) = u₁ :=
    funext fun ⟨i, hi⟩ => by simp [configSplitEquiv, hi]
  have hsplit_eq (u₁ u₂ : S → Fin q) (w₁ w₂ : (Sᶜ : Finset (Fin n)) → Fin q) :
      liftOp S (Matrix.single u₁ u₂ (1 : ℂ))
          ((configSplitEquiv S).symm (u₁, w₁)) ((configSplitEquiv S).symm (u₂, w₂)) =
        if w₁ = w₂ then 1 else 0 := by
    have hiff : (∀ i, i ∉ S → (configSplitEquiv S).symm (u₁, w₁) i =
        (configSplitEquiv S).symm (u₂, w₂) i) ↔ w₁ = w₂ :=
      ⟨fun h => funext fun ⟨i, hi⟩ => by
        simpa [configSplitEquiv, Finset.mem_compl.mp hi] using h i (Finset.mem_compl.mp hi),
        fun h i hi => by subst h; simp [configSplitEquiv, hi]⟩
    rw [liftOp_apply, hproj, hproj, Matrix.single_apply, if_congr hiff rfl rfl]
    simp
  have hcoeff : ∀ (u u' : S → Fin q), ∃ c : ℂ,
      ∀ (r r' : Fin (codeDim P)),
        refCodeReducedOn v S (r, u) (r', u') =
          (codeDim P : ℂ)⁻¹ * (if r = r' then 1 else 0) * c := by
    intro u u'
    obtain ⟨c, hc⟩ := hd.detects S hS (liftOp S (Matrix.single u' u 1)) ⟨Matrix.single u' u 1, rfl⟩
    refine ⟨c, fun r r' => ?_⟩
    have hinner_eq :
        star (v r').ofLp ⬝ᵥ (liftOp S (Matrix.single u' u 1) *ᵥ (v r).ofLp) =
          ∑ w : (Sᶜ : Finset (Fin n)) → Fin q,
            (v r).ofLp ((configSplitEquiv S).symm (u, w)) *
              star ((v r').ofLp ((configSplitEquiv S).symm (u', w))) := by
      simp only [dotProduct, mulVec, Pi.star_apply]
      rw [← Fintype.sum_equiv (configSplitEquiv S).symm _ _ fun _ => rfl, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single_of_mem u' (Finset.mem_univ u') (fun u₁ _ hu₁ =>
        Finset.sum_eq_zero fun w _ => mul_eq_zero_of_right _ <| Finset.sum_eq_zero fun y _ => by
          simp only [liftOp_apply, hproj, Matrix.single_apply]
          split_ifs with _ hpair <;> simp_all)]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Fintype.sum_equiv (configSplitEquiv S).symm _ _ fun _ => rfl, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u) (fun u₁ _ hu₁ =>
        Finset.sum_eq_zero fun w' _ => by
          simp only [liftOp_apply, hproj, Matrix.single_apply]
          split_ifs with _ hpair <;> simp_all)]
      simp_rw [hsplit_eq u' u w]
      simp [mul_comm]
    have hkl_eval :
        star (v r').ofLp ⬝ᵥ (liftOp S (Matrix.single u' u 1) *ᵥ (v r).ofLp) =
          (if r = r' then 1 else 0) * c := by
      have h1 := congrArg (fun M : QuditOp n q => star (v r').ofLp ⬝ᵥ (M *ᵥ (v r).ofLp)) hc
      have hPstar : star (v r').ofLp ᵥ* P = star (v r').ofLp := by
        rw [← hP.conjTranspose_eq, ← star_mulVec, hv_mem r']
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hv_mem r, dotProduct_mulVec,
        hPstar, smul_mulVec, hv_mem r, dotProduct_smul, smul_eq_mul, mul_comm] at h1
      simpa [eq_comm, orthonormal_star_dotProduct hv_orth r' r] using h1
    have hsq : (((Real.sqrt (codeDim P : ℝ))⁻¹ : ℝ) : ℂ) *
        star (((Real.sqrt (codeDim P : ℝ))⁻¹ : ℝ) : ℂ) = (codeDim P : ℂ)⁻¹ := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (le_of_lt hKpos), Complex.ofReal_inv, Complex.ofReal_natCast]
    calc refCodeReducedOn v S (r, u) (r', u')
        = (codeDim P : ℂ)⁻¹ *
            ∑ w : (Sᶜ : Finset (Fin n)) → Fin q,
              (v r).ofLp ((configSplitEquiv S).symm (u, w)) *
                star ((v r').ofLp ((configSplitEquiv S).symm (u', w))) := by
          simp only [refCodeReducedOn, partialTraceRight_apply, pureState_apply,
            refCodeStateSplit, refCodeState, Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by rw [star_mul', ← hsq]; ring
      _ = (codeDim P : ℂ)⁻¹ * (if r = r' then 1 else 0) * c := by
          rw [← hinner_eq, hkl_eval, mul_assoc]
  choose c hc using hcoeff
  let σ₀ : Matrix (S → Fin q) (S → Fin q) ℂ := fun u u' => c u u'
  have hfac : refCodeReducedOn v S =
      (((codeDim P : ℂ)⁻¹ • (1 : Matrix (Fin (codeDim P)) (Fin (codeDim P)) ℂ)) ⊗ₖ σ₀) := by
    ext ⟨r, u⟩ ⟨r', u'⟩
    rw [hc u u' r r', kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hσ_eq : partialTraceLeft (refCodeReducedOn v S) = σ₀ := by
    rw [hfac, partialTraceLeft_kronecker, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul, inv_mul_cancel₀ hK_ne, one_smul]
  have htr : (partialTraceLeft (refCodeReducedOn v S)).trace = 1 :=
    (isDensityMatrix_pureState
      (norm_refCodeStateSplit hK hv_orth S)).partialTraceRight.partialTraceLeft.trace_eq_one
  have hrank : 1 ≤ (partialTraceLeft (refCodeReducedOn v S)).rank := by
    by_contra hlt
    have hlin0 : (partialTraceLeft (refCodeReducedOn v S)).mulVecLin = 0 :=
      LinearMap.range_eq_bot.mp <| Submodule.finrank_eq_zero.mp <| by
        rw [Matrix.finrank_range_mulVecLin]
        omega
    have hzero : partialTraceLeft (refCodeReducedOn v S) = 0 := by
      ext u u'
      have hu := congrFun (congrArg (· (Pi.single u' 1)) hlin0) u
      simpa [Matrix.mulVecLin_apply, mulVec_single_one] using hu
    rw [hzero, trace_zero] at htr
    exact zero_ne_one htr
  exact ⟨hσ_eq.symm ▸ hfac, htr, hrank⟩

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
  have hK : 0 < codeDim P := Nat.lt_of_lt_of_le (by decide) hd.nontrivial
  have hK_ne : (codeDim P : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.ne_of_gt hK)
  obtain ⟨hfacA, _, _⟩ := refCodeReducedOn_eq_kronecker hd hv_orth hv_mem A hA
  have hrank_RA : (refCodeReducedOn v A).rank =
      codeDim P * (partialTraceLeft (refCodeReducedOn v A)).rank := by
    conv_lhs => rw [hfacA]
    rw [rank_smul_one_kronecker hK_ne, Fintype.card_fin]
  have hschmidt : (refCodeReducedOn v A).rank =
      (partialTraceLeft (pureState (refCodeStateSplit v A))).rank :=
    rank_partialTraceRight_pureState_eq_left (refCodeStateSplit v A)
  let e := tripartitionEquiv (q := q) A B C' hAB hAC hBC hcov
  let ρBC : Matrix ((B → Fin q) × (C' → Fin q)) ((B → Fin q) × (C' → Fin q)) ℂ :=
    reindex e e (partialTraceLeft (pureState (refCodeStateSplit v A)))
  have hρBC_psd : ρBC.PosSemidef :=
    (posSemidef_partialTraceLeft (posSemidef_pureState _)).submatrix _
  have hρBC_rank : ρBC.rank = (partialTraceLeft (pureState (refCodeStateSplit v A))).rank :=
    Matrix.rank_reindex e e _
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
    have hcfg : ∀ (u₀ : B → Fin q),
        (configSplitEquiv A).symm (wA, e.symm (u₀, wC)) =
          (configSplitEquiv B).symm (u₀, eB.symm (wA, wC)) := by
      intro u₀
      funext i
      by_cases hiA : i ∈ A
      · have hiB : i ∉ B := Finset.disjoint_left.mp hAB hiA
        simp [configSplitEquiv, eB, tripartitionEquiv, hiA, hiB]
      · by_cases hiB : i ∈ B
        · simp [configSplitEquiv, e, tripartitionEquiv, hiA, hiB]
        · simp [configSplitEquiv, e, eB, tripartitionEquiv, hiA, hiB]
    rw [hcfg u, hcfg u']
  have hbound := rank_le_rank_partialTraceRight_mul_card hρBC_psd
  rw [hρBC_rank, ← hschmidt, hrank_RA, hρBC_trB, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe] at hbound
  exact hbound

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
  have hcov' : B ∪ A ∪ C' = Finset.univ := by rw [Finset.union_comm B A, hcov]
  have h2 := codeDim_mul_rank_le_rank_mul_pow hd hv_orth hv_mem B A C' hAB.symm hBC hAC
    hcov' hB
  have hmul :
      (codeDim P * codeDim P) *
        ((partialTraceLeft (refCodeReducedOn v A)).rank *
          (partialTraceLeft (refCodeReducedOn v B)).rank) ≤
      (q ^ C'.card * q ^ C'.card) *
        ((partialTraceLeft (refCodeReducedOn v A)).rank *
          (partialTraceLeft (refCodeReducedOn v B)).rank) := by
    calc (codeDim P * codeDim P) *
            ((partialTraceLeft (refCodeReducedOn v A)).rank *
              (partialTraceLeft (refCodeReducedOn v B)).rank)
        = (codeDim P * (partialTraceLeft (refCodeReducedOn v A)).rank) *
            (codeDim P * (partialTraceLeft (refCodeReducedOn v B)).rank) := by ring
      _ ≤ ((partialTraceLeft (refCodeReducedOn v B)).rank * q ^ C'.card) *
            ((partialTraceLeft (refCodeReducedOn v A)).rank * q ^ C'.card) :=
          Nat.mul_le_mul h1 h2
      _ = (q ^ C'.card * q ^ C'.card) *
            ((partialTraceLeft (refCodeReducedOn v A)).rank *
              (partialTraceLeft (refCodeReducedOn v B)).rank) := by ring
  have hpos : 0 < (partialTraceLeft (refCodeReducedOn v A)).rank *
      (partialTraceLeft (refCodeReducedOn v B)).rank := Nat.mul_pos hrA hrB
  have hsq : codeDim P * codeDim P ≤ q ^ C'.card * q ^ C'.card :=
    Nat.le_of_mul_le_mul_right hmul hpos
  by_contra hlt
  have hgt : q ^ C'.card < codeDim P := Nat.lt_of_not_ge hlt
  have : q ^ C'.card * q ^ C'.card < codeDim P * codeDim P := Nat.mul_lt_mul'' hgt hgt
  omega

/-- **Quantum Singleton bound** ([Nielsen and Chuang][NielsenChuang2010]):
any `((n, K, d))_q` quantum error-correcting code with `1 ≤ d` satisfies
`K ≤ q ^ (n - 2 * (d - 1))`. -/
theorem quantum_singleton_bound {P : QuditOp n q}
    (hd : HasDistance P d) (hd1 : 1 ≤ d) :
    codeDim P ≤ q ^ (n - 2 * (d - 1)) := by
  let A : Finset (Fin n) := Finset.univ.filter fun i => i.val < d - 1
  let B : Finset (Fin n) := Finset.univ.filter fun i => d - 1 ≤ i.val ∧ i.val < 2 * (d - 1)
  let C' : Finset (Fin n) := Finset.univ.filter fun i => 2 * (d - 1) ≤ i.val
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
    omega
  have hAC : Disjoint A C' := by
    rw [Finset.disjoint_left]
    intro i hiA hiC
    simp only [A, C', Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiC
    omega
  have hBC : Disjoint B C' := by
    rw [Finset.disjoint_left]
    intro i hiB hiC
    simp only [B, C', Finset.mem_filter, Finset.mem_univ, true_and] at hiB hiC
    omega
  have hcov : A ∪ B ∪ C' = Finset.univ := by
    ext i
    simp only [A, B, C', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hA_card : A.card < d := by
    have hle : A.card ≤ d - 1 := by
      have hinj : Function.Injective (fun x : A => (⟨x.val.val, by
          have hx := x.property
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact hx⟩ : Fin (d - 1))) := by
        intro x y h
        have hval : x.val.val = y.val.val := congrArg (Fin.val (n := d - 1)) h
        exact Subtype.ext (Fin.ext hval)
      have := Fintype.card_le_of_injective _ hinj
      simpa only [Fintype.card_coe, Fintype.card_fin] using this
    omega
  have hB_card : B.card < d := by
    have hle : B.card ≤ d - 1 := by
      have hinj : Function.Injective (fun x : B => (⟨x.val.val - (d - 1), by
          have hx := x.property
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          omega⟩ : Fin (d - 1))) := by
        intro x y h
        have hx := x.property
        have hy := y.property
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have hval : x.val.val - (d - 1) = y.val.val - (d - 1) := congrArg Fin.val h
        exact Subtype.ext (Fin.ext (by omega))
      have := Fintype.card_le_of_injective _ hinj
      simpa only [Fintype.card_coe, Fintype.card_fin] using this
    omega
  have hC_card : C'.card = n - 2 * (d - 1) := by
    let e : C' ≃ Fin (n - 2 * (d - 1)) :=
      { toFun := fun x => ⟨x.val.val - 2 * (d - 1), by
          have hx := x.property
          simp only [C', Finset.mem_filter, Finset.mem_univ, true_and] at hx
          omega⟩
        invFun := fun k => ⟨⟨k.val + 2 * (d - 1), by omega⟩, by
          simp only [C', Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
        left_inv := fun x => by
          have hx := x.property
          simp only [C', Finset.mem_filter, Finset.mem_univ, true_and] at hx
          ext; dsimp; omega
        right_inv := fun k => by ext; dsimp; omega }
    have := Fintype.card_congr e
    simpa only [Fintype.card_coe, Fintype.card_fin] using this
  have hbound := codeDim_le_pow_of_tripartition_lt hd A B C' hAB hAC hBC hcov hA_card hB_card
  rwa [hC_card] at hbound

/-- When `1 ≤ d` and `n < 2 * (d - 1)`, no nontrivial (`K ≥ 2`) quantum code of distance `d`
exists: `¬ HasDistance P d`. -/
theorem quantum_singleton_bound_lt {P : QuditOp n q}
    (hd1 : 1 ≤ d) (hnd : n < 2 * (d - 1)) :
    ¬ HasDistance P d := by
  intro hd
  have h := quantum_singleton_bound hd hd1
  have hsub : n - 2 * (d - 1) = 0 := Nat.sub_eq_zero_of_le (le_of_lt hnd)
  rw [hsub, pow_zero] at h
  have hdim := hd.nontrivial
  omega

/-- **No-cloning / bipartition erasure obstruction**: if `Fin n` admits a disjoint bipartition
`A ∪ B = Finset.univ` with `A.card < d` and `B.card < d`, then no nontrivial code projector `P`
can have distance `d`. -/
theorem not_hasDistance_of_bipartition_lt {P : QuditOp n q}
    (A B : Finset (Fin n)) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hA : A.card < d) (hB : B.card < d) :
    ¬ HasDistance P d := by
  intro hd
  have h := codeDim_le_pow_of_tripartition_lt hd A B ∅ hdisj
    (Finset.disjoint_empty_right A) (Finset.disjoint_empty_right B)
    (by rwa [Finset.union_empty]) hA hB
  rw [Finset.card_empty, pow_zero] at h
  have hdim := hd.nontrivial
  omega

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
  simp only [weylHeisenberg, Matrix.one_apply, Fin.val_zero, add_zero, Nat.mod_eq_of_lt y.isLt,
    Nat.cast_zero, zero_mul, mul_zero, zero_div, Complex.exp_zero]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    simp [hxy, hne]

theorem weylHeisenberg_mem_unitaryGroup (q : ℕ) (a b : Fin q) :
    weylHeisenberg q a b ∈ unitaryGroup (Fin q) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, weylHeisenberg]
  have hq : 0 < q := a.pos
  let z₀ : Fin q := ⟨(x.val + a.val) % q, Nat.mod_lt _ hq⟩
  rw [Finset.sum_eq_single z₀]
  · simp only [z₀, ite_true]
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true]
      have harg : star (Complex.exp (2 * Real.pi * Complex.I *
          ((b.val : ℂ) * (x.val : ℂ)) / (q : ℂ))) =
          Complex.exp (-(2 * Real.pi * Complex.I *
            ((b.val : ℂ) * (x.val : ℂ)) / (q : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_natCast]
        ring
      rw [harg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    · have hmod_ne : (x.val + a.val) % q ≠ (y.val + a.val) % q := by
        intro hmod
        apply hxy
        apply Fin.ext
        have h1 : (x.val + a.val : ℤ) ≡ (y.val + a.val : ℤ) [ZMOD (q : ℤ)] := by
          rw [Int.ModEq]
          exact_mod_cast hmod
        have h2 : (x.val : ℤ) ≡ (y.val : ℤ) [ZMOD (q : ℤ)] :=
          Int.ModEq.add_right_cancel' (a.val : ℤ) h1
        have h3 : x.val % q = y.val % q := by
          have := h2
          rw [Int.ModEq] at this
          exact_mod_cast this
        rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h3
      simp [hxy, hmod_ne]
  · intro z _ hzz₀
    have hne : z.val ≠ (x.val + a.val) % q := fun h => hzz₀ (Fin.ext h)
    simp [hne]
  · intro hz; exact absurd (Finset.mem_univ z₀) hz

theorem weylHeisenbergN_mem_unitaryGroup (n q : ℕ) (σ : Fin n → Fin q × Fin q) :
    weylHeisenbergN n q σ ∈ unitaryGroup (QuditConfig n q) ℂ :=
  transversalMatrix_mem_unitaryGroup fun i => weylHeisenberg_mem_unitaryGroup q (σ i).fst (σ i).snd

theorem weylHeisenberg_mul {q : ℕ} [NeZero q] (a₁ b₁ a₂ b₂ : Fin q) :
    weylHeisenberg q a₁ b₁ * weylHeisenberg q a₂ b₂ =
      Complex.exp (2 * Real.pi * Complex.I * ((b₁.val : ℂ) * (a₂.val : ℂ)) / (q : ℂ)) •
        weylHeisenberg q (a₁ + a₂) (b₁ + b₂) := by
  have hq : q ≠ 0 := NeZero.ne q
  ext x y
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, weylHeisenberg]
  let z₀ : Fin q := y + a₂
  have hz₀_val : z₀.val = (y.val + a₂.val) % q := Fin.val_add y a₂
  rw [Finset.sum_eq_single z₀]
  · simp only [hz₀_val, ite_true]
    have hcond : ((y.val + a₂.val) % q + a₁.val) % q = (y.val + (a₁ + a₂).val) % q := by
      rw [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
      congr 1; omega
    rw [hcond]
    by_cases hx : x.val = (y.val + (a₁ + a₂).val) % q
    · simp only [hx, ite_true, ← Complex.exp_add]
      set m : ℕ := (y.val + a₂.val) % q
      have hsum_lhs :
          2 * Real.pi * Complex.I * ((b₁.val : ℂ) * (m : ℂ)) / (q : ℂ) +
          2 * Real.pi * Complex.I * ((b₂.val : ℂ) * (y.val : ℂ)) / (q : ℂ) =
          2 * Real.pi * Complex.I *
            ((((b₁.val : ℤ) * (m : ℤ) + (b₂.val : ℤ) * (y.val : ℤ) : ℤ) : ℂ)) / (q : ℂ) := by
        push_cast; ring
      have hsum_rhs :
          2 * Real.pi * Complex.I * ((b₁.val : ℂ) * (a₂.val : ℂ)) / (q : ℂ) +
          2 * Real.pi * Complex.I * (((b₁ + b₂).val : ℂ) * (y.val : ℂ)) / (q : ℂ) =
          2 * Real.pi * Complex.I *
            (((b₁.val * a₂.val + (b₁ + b₂).val * y.val : ℤ) : ℂ)) / (q : ℂ) := by
        push_cast; ring
      rw [hsum_lhs, hsum_rhs]
      refine exp_two_pi_I_div_eq_of_int_modEq hq ?_
      have hz_mod : (m : ℤ) ≡ (y.val + a₂.val : ℤ) [ZMOD (q : ℤ)] := by
        rw [Int.ModEq]
        exact_mod_cast Nat.mod_mod (y.val + a₂.val) q
      have hb_mod : ((b₁ + b₂).val : ℤ) ≡ (b₁.val + b₂.val : ℤ) [ZMOD (q : ℤ)] := by
        rw [Fin.val_add, Int.ModEq]
        exact_mod_cast Nat.mod_mod (b₁.val + b₂.val) q
      calc (b₁.val : ℤ) * (m : ℤ) + (b₂.val : ℤ) * (y.val : ℤ)
          ≡ (b₁.val : ℤ) * ((y.val : ℤ) + (a₂.val : ℤ)) +
              (b₂.val : ℤ) * (y.val : ℤ) [ZMOD (q : ℤ)] :=
            (hz_mod.mul_left _).add_right _
        _ = (b₁.val : ℤ) * (a₂.val : ℤ) +
              ((b₁.val : ℤ) + (b₂.val : ℤ)) * (y.val : ℤ) := by ring
        _ ≡ (b₁.val : ℤ) * (a₂.val : ℤ) +
              ((b₁ + b₂).val : ℤ) * (y.val : ℤ) [ZMOD (q : ℤ)] :=
            (hb_mod.symm.mul_right _).add_left _
    · simp [hx]
  · intro z _ hzz₀
    have hne : z.val ≠ (y.val + a₂.val) % q := fun h => hzz₀ (Fin.ext (h.trans hz₀_val.symm))
    simp [hne]
  · intro hz; exact absurd (Finset.mem_univ z₀) hz

theorem weylHeisenberg_conjTranspose {q : ℕ} [NeZero q] (a b : Fin q) :
    (weylHeisenberg q a b)ᴴ =
      Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℂ) * (a.val : ℂ)) / (q : ℂ)) •
        weylHeisenberg q (-a) (-b) := by
  have hunit := mem_unitaryGroup_iff'.mp (weylHeisenberg_mem_unitaryGroup q a b)
  rw [star_eq_conjTranspose] at hunit
  have hprod :
      (Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℂ) * (a.val : ℂ)) / (q : ℂ)) •
          weylHeisenberg q (-a) (-b)) * weylHeisenberg q a b = 1 := by
    rw [Matrix.smul_mul, weylHeisenberg_mul, neg_add_cancel, neg_add_cancel,
      weylHeisenberg_zero_zero, smul_smul, ← Complex.exp_add]
    have hsum :
        2 * Real.pi * Complex.I * ((b.val : ℂ) * (a.val : ℂ)) / (q : ℂ) +
        2 * Real.pi * Complex.I * (((-b).val : ℂ) * (a.val : ℂ)) / (q : ℂ) =
        2 * Real.pi * Complex.I * (((b.val * a.val + (-b).val * a.val : ℤ) : ℂ)) / (q : ℂ) := by
      push_cast; ring
    rw [hsum]
    have hmod : (b.val * a.val + (-b).val * a.val : ℤ) ≡ (0 : ℤ) [ZMOD (q : ℤ)] := by
      have hneg : ((b.val + (-b).val : ℕ) : ℤ) ≡ (0 : ℤ) [ZMOD (q : ℤ)] := by
        have h0 : (b + (-b)).val = 0 := by rw [add_neg_cancel, Fin.val_zero]
        rw [Fin.val_add] at h0
        rw [Int.ModEq]
        exact_mod_cast h0
      have heq : (b.val * a.val + (-b).val * a.val : ℤ) =
          ((b.val + (-b).val : ℕ) : ℤ) * (a.val : ℤ) := by push_cast; ring
      rw [heq]
      simpa only [zero_mul] using hneg.mul_right (a.val : ℤ)
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I *
          (((b.val * a.val + (-b).val * a.val : ℤ) : ℂ)) / (q : ℂ)) = 1 := by
      rw [exp_two_pi_I_div_eq_of_int_modEq (NeZero.ne q) hmod]
      simp
    rw [hexp, one_smul]
  have hunit' := mem_unitaryGroup_iff.mp (weylHeisenberg_mem_unitaryGroup q a b)
  rw [star_eq_conjTranspose] at hunit'
  calc (weylHeisenberg q a b)ᴴ
      = 1 * (weylHeisenberg q a b)ᴴ := (Matrix.one_mul _).symm
    _ = ((Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℂ) * (a.val : ℂ)) / (q : ℂ)) •
          weylHeisenberg q (-a) (-b)) * weylHeisenberg q a b) * (weylHeisenberg q a b)ᴴ := by
        rw [hprod]
    _ = Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℂ) * (a.val : ℂ)) / (q : ℂ)) •
          weylHeisenberg q (-a) (-b) := by
        rw [Matrix.mul_assoc, hunit', Matrix.mul_one]

/-- Product of the adjoint of one multi-qudit Weyl-Heisenberg operator with another is a
unit-modulus scalar multiple of the difference Weyl-Heisenberg operator. -/
theorem weylHeisenbergN_conjTranspose_mul {n q : ℕ} [NeZero q]
    (σ τ : Fin n → Fin q × Fin q) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      (weylHeisenbergN n q σ)ᴴ * weylHeisenbergN n q τ =
        z • weylHeisenbergN n q (fun i => ((τ i).fst - (σ i).fst, (τ i).snd - (σ i).snd)) := by
  let phase : Fin n → ℂ := fun i =>
    Complex.exp (2 * Real.pi * Complex.I *
      (((σ i).snd.val : ℂ) * ((σ i).fst.val : ℂ)) / (q : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I *
      (((-(σ i).snd).val : ℂ) * ((τ i).fst.val : ℂ)) / (q : ℂ))
  refine ⟨∏ i : Fin n, phase i, ?_, ?_⟩
  · rw [norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    have hnorm_exp : ∀ r : ℝ, ‖Complex.exp (r * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I *
        (((σ i).snd.val : ℂ) * ((σ i).fst.val : ℂ)) / (q : ℂ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I *
          (((σ i).snd.val : ℂ) * ((σ i).fst.val : ℂ)) / (q : ℂ) =
          (((2 * Real.pi * ((σ i).snd.val : ℝ) * ((σ i).fst.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
      rw [this, hnorm_exp]
    have h2 : ‖Complex.exp (2 * Real.pi * Complex.I *
        (((-(σ i).snd).val : ℂ) * ((τ i).fst.val : ℂ)) / (q : ℂ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I *
          (((-(σ i).snd).val : ℂ) * ((τ i).fst.val : ℂ)) / (q : ℂ) =
          (((2 * Real.pi * (((-(σ i).snd).val : ℝ)) * ((τ i).fst.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
      rw [this, hnorm_exp]
    simp only [phase, norm_mul, h1, h2, mul_one]
  · simp only [weylHeisenbergN, transversalMatrix_conjTranspose, transversalMatrix_mul]
    ext x y
    simp only [transversalMatrix, Matrix.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [weylHeisenberg_conjTranspose, Matrix.smul_mul, weylHeisenberg_mul, smul_smul]
    simp only [Matrix.smul_apply, smul_eq_mul, neg_add_eq_sub, phase]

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
  rw [liftOp_apply, weylHeisenbergN, transversalMatrix]
  have hsplit :
      ∏ i : Fin n, weylHeisenberg q (σ i).fst (σ i).snd (x i) (y i) =
      (∏ i ∈ errorSupport σ, weylHeisenberg q (σ i).fst (σ i).snd (x i) (y i)) *
      (∏ i ∈ (errorSupport σ)ᶜ, weylHeisenberg q (σ i).fst (σ i).snd (x i) (y i)) :=
    (Finset.prod_mul_prod_compl (errorSupport σ) _).symm
  rw [hsplit]
  have htriv : ∀ i ∈ (errorSupport σ)ᶜ,
      weylHeisenberg q (σ i).fst (σ i).snd (x i) (y i) = if x i = y i then 1 else 0 := by
    intro i hi
    have h0 : σ i = (0, 0) := by
      simp only [Finset.mem_compl, errorSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        not_not] at hi
      exact hi
    rw [h0, weylHeisenberg_zero_zero, Matrix.one_apply]
  rw [Finset.prod_congr rfl htriv]
  split_ifs with hout
  · have h1 : ∏ i ∈ (errorSupport σ)ᶜ, (if x i = y i then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [hout i (Finset.mem_compl.mp hi)]
    rw [h1, mul_one, ← Finset.prod_attach (errorSupport σ)]
    rfl
  · push Not at hout
    obtain ⟨i, hi, hne⟩ := hout
    have h0 : ∏ j ∈ (errorSupport σ)ᶜ, (if x j = y j then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_compl.mpr hi) (by simp [hne])
    rw [h0, mul_zero]

/-- Exact volume of the `n`-qudit Weyl-Heisenberg Hamming ball of radius `t`:
`|{σ : Fin n → Fin q × Fin q | errorWeight σ ≤ t}| = ∑_{j=0}^t (q^2 - 1)^j * C(n, j)`. -/
theorem card_errorWeight_le (n q t : ℕ) [NeZero q] :
    ((Finset.univ : Finset (Fin n → Fin q × Fin q)).filter (fun σ => errorWeight σ ≤ t)).card =
      ∑ j ∈ Finset.range (t + 1), (q ^ 2 - 1) ^ j * n.choose j := by
  let ball := (Finset.univ : Finset (Fin n → Fin q × Fin q)).filter (fun σ => errorWeight σ ≤ t)
  have hpart_j : ball.card =
      ∑ j ∈ Finset.range (t + 1),
        ((Finset.univ : Finset (Fin n → Fin q × Fin q)).filter
          (fun σ => errorWeight σ = j)).card := by
    have hmaps : ∀ σ ∈ ball, errorWeight σ ∈ Finset.range (t + 1) := by
      intro σ hσ
      simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hσ)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    ext σ
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨Nat.le_of_lt_succ (h ▸ Finset.mem_range.mp hj), h⟩
  rw [hpart_j]
  refine Finset.sum_congr rfl fun j _ => ?_
  let layer := (Finset.univ : Finset (Fin n → Fin q × Fin q)).filter (fun σ => errorWeight σ = j)
  have hmaps_S : ∀ σ ∈ layer,
      errorSupport σ ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
    intro σ hσ
    have hσ' : errorWeight σ = j := (Finset.mem_filter.mp hσ).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hσ'⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps_S]
  have hfiber : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (layer.filter (fun σ => errorSupport σ = S)).card = (q ^ 2 - 1) ^ j := by
    intro S hS
    have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
    let nz : Type := {p : Fin q × Fin q // p ≠ (0, 0)}
    let e : {σ : Fin n → Fin q × Fin q // σ ∈ layer.filter (fun σ => errorSupport σ = S)} ≃
        (S → nz) :=
      { toFun := fun σ i => ⟨σ.val i.val, by
          have hmem := σ.property
          simp only [Finset.mem_filter] at hmem
          have hi : i.val ∈ errorSupport σ.val := hmem.2.symm ▸ i.property
          simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi⟩
        invFun := fun f =>
          ⟨fun i => if h : i ∈ S then (f ⟨i, h⟩).val else (0, 0), by
            have hsupp :
                errorSupport (fun i => if h : i ∈ S then (f ⟨i, h⟩).val else (0, 0)) = S := by
              ext i
              simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases h : i ∈ S
              · simp [h, (f ⟨i, h⟩).property]
              · simp [h]
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hsupp⟩
            rw [errorWeight, hsupp, hScard]⟩
        left_inv := fun σ => by
          apply Subtype.ext
          funext i
          have hmem := σ.property
          simp only [Finset.mem_filter] at hmem
          by_cases h : i ∈ S
          · simp [h]
          · have hi : i ∉ errorSupport σ.val := hmem.2.symm ▸ h
            simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
            simp [h, hi]
        right_inv := fun f => by
          funext ⟨i, hi⟩
          apply Subtype.ext
          simp [hi] }
    have hcard_nz : Fintype.card nz = q ^ 2 - 1 := by
      have h1 : Fintype.card nz =
          ((Finset.univ : Finset (Fin q × Fin q)).erase (0, 0)).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext p
        simp [Finset.mem_erase]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, sq]
    have hcard_eq := Fintype.card_congr e
    rw [Fintype.card_coe, Fintype.card_fun, hcard_nz, Fintype.card_coe, hScard] at hcard_eq
    exact hcard_eq
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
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
      map_add' := fun f g => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hinner : ∀ (a' a : α) (r' r : Fin (codeDim P)),
        star (E a' *ᵥ (v r').ofLp) ⬝ᵥ (E a *ᵥ (v r).ofLp) =
          c a' a * (if r' = r then 1 else 0) := by
      intro a' a r' r
      have h1 : star (E a' *ᵥ (v r').ofLp) ⬝ᵥ (E a *ᵥ (v r).ofLp) =
          star (v r').ofLp ⬝ᵥ ((P * (E a')ᴴ * E a * P) *ᵥ (v r).ofLp) := by
        have hPstar : star (v r').ofLp ᵥ* P = star (v r').ofLp := by
          rw [← hP.conjTranspose_eq, ← star_mulVec, hv_mem r']
        calc star (E a' *ᵥ (v r').ofLp) ⬝ᵥ (E a *ᵥ (v r).ofLp)
            = (star (v r').ofLp ᵥ* (E a')ᴴ) ⬝ᵥ (E a *ᵥ (v r).ofLp) := by rw [star_mulVec]
          _ = star (v r').ofLp ⬝ᵥ ((E a')ᴴ *ᵥ (E a *ᵥ (v r).ofLp)) := by rw [← dotProduct_mulVec]
          _ = (star (v r').ofLp ᵥ* P) ⬝ᵥ ((E a')ᴴ *ᵥ (E a *ᵥ (P *ᵥ (v r).ofLp))) := by
              rw [hPstar, hv_mem r]
          _ = star (v r').ofLp ⬝ᵥ ((P * (E a')ᴴ * E a * P) *ᵥ (v r).ofLp) := by
              rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
                Matrix.mul_assoc, Matrix.mul_assoc]
      rw [h1, hKL a' a, smul_mulVec, hv_mem r, dotProduct_smul, smul_eq_mul]
      congr 1
      exact orthonormal_star_dotProduct hv_orth r' r
    have hrow : ∀ r' : Fin (codeDim P), c *ᵥ (fun a => f (a, r')) = 0 := by
      intro r'
      ext a'
      have h0 : star (E a' *ᵥ (v r').ofLp) ⬝ᵥ (Φ f) = 0 := by rw [hf, dotProduct_zero]
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_sum, dotProduct_smul,
        smul_eq_mul, hinner] at h0
      rw [Pi.zero_apply, ← h0, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single r']
      · simp [mul_comm]
      · intro r _ hrr'; simp [Ne.symm hrr']
      · intro hr'; exact absurd (Finset.mem_univ r') hr'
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
    IsNonDegenerate P d where
  hasDistance := hd
  exists_injective_gram := by
    refine ⟨1, ?_, fun v hv => by rwa [Matrix.one_mulVec] at hv⟩
    intro σ τ
    rw [horth σ.val τ.val σ.property τ.property]
    simp only [Matrix.one_apply, Subtype.ext_iff]

/-- **Non-degenerate Quantum Hamming bound** ([Nielsen and Chuang][NielsenChuang2010]):
any non-degenerate `((n, K, d))_q` quantum code satisfies
`K * ∑_{j=0}^{⌊(d-1)/2⌋} (q^2 - 1)^j * C(n, j) ≤ q^n`. -/
theorem quantum_hamming_bound_nondegenerate {n q d : ℕ} [NeZero q] {P : QuditOp n q}
    (hnd : IsNonDegenerate P d) :
    codeDim P * ∑ j ∈ Finset.range ((d - 1) / 2 + 1), (q ^ 2 - 1) ^ j * n.choose j ≤ q ^ n := by
  obtain ⟨c, hc, hinj⟩ := hnd.exists_injective_gram
  have hpack := codeDim_mul_card_le_of_nondegenerate hnd.hasDistance.projector hc hinj
  rw [Fintype.card_subtype, card_errorWeight_le n q ((d - 1) / 2),
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hpack
  exact hpack

end WeylHeisenbergAndHamming

end Cslib.Quantum.ErrorCorrection
