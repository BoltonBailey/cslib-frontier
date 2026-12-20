/-
Copyright (c) 2026 Karn Seth, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic
public import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization.Defs

/-!
# Internal Unitary, Reindexing, Measurement, and Prover Helpers for QIP Parallelization

Internal Layer-A quantum building blocks used across the Kitaev–Watrous round-halving and
small-round padding proofs: message-count arithmetic, permutation/controlled unitaries,
reindexing and slice-intertwining lemmas, measurement-probability preservation, the
Cauchy–Schwarz projection overlap bound, normalized subset projections, folded protocol
unitaries `protocolUnitary`, and initial-support prover realization.

This module is imported privately by sibling parallelization modules and is not re-exported by
`CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization`.
-/

public section

namespace Cslib.Quantum.Parallelization.Internal

open Finset Matrix
open Cslib.ForMathlib.Matrix (one_kronecker_mulVec_apply)
open scoped Kronecker InnerProductSpace

/-! ### Message-count arithmetic and predicates -/

/-- `halveMessages m` is always odd. -/
theorem halveMessages_mod_two (m : ℕ) : halveMessages m % 2 = 1 := by
  unfold halveMessages
  omega

/-- Half of `halveMessages m` equals `(m / 2 + 1) / 2`. -/
@[scoped grind =]
theorem halveMessages_div_two (m : ℕ) : halveMessages m / 2 = (m / 2 + 1) / 2 := by
  unfold halveMessages
  omega

/-- Predicate selecting valid initial `(v0, m0?)` configurations for an `m`-message verifier. -/
@[expose] def initSupportPred {m : ℕ} {VReg MReg PReg : Type*}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier m VReg MReg) : (VReg × MReg) × PReg → Prop :=
  fun ((v, mm), _) => v = V.v0 ∧ (m % 2 = 0 → mm = V.m0)

/-- Decidability of `initSupportPred`. -/
instance instDecidablePredInitSupportPred {m : ℕ} {VReg MReg PReg : Type*}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier m VReg MReg) :
    DecidablePred (initSupportPred (PReg := PReg) V) :=
  fun ⟨⟨_, _⟩, _⟩ => inferInstanceAs (Decidable (_ ∧ _))

/-! ### Unitary building blocks and matrix-entry lemmas -/

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]

/-- Permutation unitary associated with a bijection `σ : ι ≃ ι`, sending `|x⟩ ↦ |σ x⟩`. -/
noncomputable def permUnitary (σ : ι ≃ ι) : unitaryGroup ι ℂ :=
  ⟨Matrix.of fun i j => if i = σ j then 1 else 0, by
    rw [mem_unitaryGroup_iff']
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, star_eq_conjTranspose, conjTranspose_apply,
      apply_ite, σ.injective.eq_iff, eq_comm]⟩

/-- Matrix entry of `permUnitary σ`. -/
theorem permUnitary_apply (σ : ι ≃ ι) (y x : ι) :
    (permUnitary σ : Matrix ι ι ℂ) y x = if y = σ x then 1 else 0 := by rfl

/-- Action of `permUnitary σ` on a state vector. -/
theorem unitaryEquiv_permUnitary_apply (σ : ι ≃ ι) (ψ : EuclideanSpace ℂ ι) (i : ι) :
    (unitaryEquiv (permUnitary σ) ψ).ofLp i = ψ.ofLp (σ.symm i) := by
  simp only [unitaryEquiv_apply, permUnitary, Matrix.mulVec, dotProduct, Matrix.of_apply,
    ite_mul, one_mul, zero_mul]
  simpa only [eq_comm, σ.eq_symm_apply, mem_univ, ↓reduceIte] using
    Finset.sum_ite_eq univ (σ.symm i) (fun j => ψ.ofLp j)

/-- Matrix entry of `permUnitary σ * U`. -/
theorem permUnitary_mul_apply (σ : ι ≃ ι) (U : unitaryGroup ι ℂ) (y x : ι) :
    ((permUnitary σ * U : unitaryGroup ι ℂ) : Matrix ι ι ℂ) y x =
      (U : Matrix ι ι ℂ) (σ.symm y) x := by
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  simp only [permUnitary, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  simpa only [eq_comm, σ.eq_symm_apply, mem_univ, ↓reduceIte] using
    Finset.sum_ite_eq univ (σ.symm y) (fun k => (U : Matrix ι ι ℂ) k x)

/-- Matrix entry of `U * permUnitary σ`. -/
theorem mul_permUnitary_apply (U : unitaryGroup ι ℂ) (σ : ι ≃ ι) (y x : ι) :
    ((U * permUnitary σ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) y x =
      (U : Matrix ι ι ℂ) y (σ x) := by
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  simp [permUnitary]

/-- Matrix entry of a conditionally prepended permutation unitary
`if p then permUnitary σ * U else U`. -/
theorem permUnitary_ite_mul_apply (p : Prop) [Decidable p] (σ : ι ≃ ι)
    (U : unitaryGroup ι ℂ) (y x : ι) :
    ((if p then permUnitary σ * U else U : unitaryGroup ι ℂ) : Matrix ι ι ℂ) y x =
      (U : Matrix ι ι ℂ) (if p then σ.symm y else y) x := by
  split_ifs <;> simp [permUnitary_mul_apply]

/-- Block-diagonal unitary on `Bool × ι` controlled on the `Bool` register: applies `U0` on
`false` and `U1` on `true`. -/
noncomputable def boolCtrlUnitary (U0 U1 : unitaryGroup ι ℂ) :
    unitaryGroup (Bool × ι) ℂ :=
  ⟨Matrix.of fun p q =>
      if p.1 = q.1 then
        if p.1 then (U1 : Matrix ι ι ℂ) p.2 q.2 else (U0 : Matrix ι ι ℂ) p.2 q.2
      else 0, by
    rw [mem_unitaryGroup_iff']
    ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Prod.mk.injEq]
    have hU (U : unitaryGroup ι ℂ) :
        ∑ k : ι, (starRingEnd ℂ) ((U : Matrix ι ι ℂ) k i₁) * (U : Matrix ι ι ℂ) k i₂ =
          if i₁ = i₂ then 1 else 0 := by
      simpa only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
        Matrix.one_apply, Complex.star_def] using
        congrFun (congrFun (mem_unitaryGroup_iff'.mp U.property) i₁) i₂
    cases b₁ <;> cases b₂ <;> simp [hU]⟩

/-- Matrix entry of `boolCtrlUnitary U0 U1`. -/
theorem boolCtrlUnitary_apply (U0 U1 : unitaryGroup ι ℂ) (b b' : Bool) (i i' : ι) :
    (boolCtrlUnitary U0 U1 : Matrix (Bool × ι) (Bool × ι) ℂ) (b, i) (b', i') =
      if b = b' then
        ((if b then U1 else U0 : unitaryGroup ι ℂ) : Matrix ι ι ℂ) i i'
      else 0 := by
  cases b <;> rfl

/-- For any basis state `|p0⟩` and unit vector `ξ`, there exists a unitary mapping `|p0⟩` to `ξ`. -/
theorem exists_unitary_ket_eq (p0 : κ) {ξ : EuclideanSpace ℂ κ} (hξ : ‖ξ‖ = 1) :
    ∃ U : unitaryGroup κ ℂ, unitaryEquiv U (ket p0) = ξ := by
  obtain ⟨U, hU⟩ := exists_unitary_of_inner_eq (fun _ : Unit => ket p0) (fun _ : Unit => ξ)
    fun _ _ => by simp only [inner_self_eq_norm_sq_to_K, norm_ket, hξ]
  exact ⟨U, hU ()⟩

/-- Matrix entry of `unitaryLeft U`. -/
theorem unitaryLeft_apply (U : unitaryGroup (ι × κ) ℂ) (v₁ : ι) (m₁ : κ) (p₁ : τ)
    (v₂ : ι) (m₂ : κ) (p₂ : τ) :
    (unitaryLeft (τ := τ) U : Matrix _ _ ℂ) ((v₁, m₁), p₁) ((v₂, m₂), p₂) =
      if p₁ = p₂ then (U : Matrix _ _ ℂ) (v₁, m₁) (v₂, m₂) else 0 := by
  simp [unitaryLeft, kronUnitary_coe, kroneckerMap_apply, Matrix.one_apply]

/-- Matrix entry of `unitaryRight U`. -/
theorem unitaryRight_apply (U : unitaryGroup (κ × τ) ℂ) (v₁ : ι) (m₁ : κ) (p₁ : τ)
    (v₂ : ι) (m₂ : κ) (p₂ : τ) :
    (unitaryRight (ι := ι) U : Matrix _ _ ℂ) ((v₁, m₁), p₁) ((v₂, m₂), p₂) =
      if v₁ = v₂ then (U : Matrix _ _ ℂ) (m₁, p₁) (m₂, p₂) else 0 := by
  simp [unitaryRight, reindexUnitary_coe, kronUnitary_coe, kroneckerMap_apply, Matrix.one_apply]

/-- Action of `unitaryLeft (permUnitary σ)` on `(V × M) × P`. -/
theorem unitaryEquiv_unitaryLeft_permUnitary_apply (σ : (ι × κ) ≃ (ι × κ))
    (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) (vm : ι × κ) (p : τ) :
    (unitaryEquiv (unitaryLeft (τ := τ) (permUnitary σ)) ψ).ofLp (vm, p) =
      ψ.ofLp (σ.symm vm, p) := by
  have h := Matrix.kronecker_one_mulVec_apply (permUnitary σ : Matrix _ _ ℂ) ψ.ofLp (vm, p)
  have hperm := unitaryEquiv_permUnitary_apply σ (WithLp.toLp 2 fun x => ψ.ofLp (x, p)) vm
  simp only [unitaryEquiv_apply] at hperm
  simpa only [unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one, hperm] using h

private theorem unitaryRight_kronUnitary_one (W : unitaryGroup τ ℂ) :
    unitaryRight (ι := ι) (kronUnitary (1 : unitaryGroup κ ℂ) W) =
      kronUnitary (1 : unitaryGroup (ι × κ) ℂ) W := by
  apply Subtype.ext
  ext ⟨⟨v₁, m₁⟩, p₁⟩ ⟨⟨v₂, m₂⟩, p₂⟩
  simp only [unitaryRight_apply, kronUnitary_coe, OneMemClass.coe_one, kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hv : v₁ = v₂ <;> by_cases hm : m₁ = m₂ <;> simp [hv, hm]

/-- Action of `unitaryRight (1 ⊗ permUnitary σ)` on `(V × M) × P`. -/
theorem unitaryEquiv_unitaryRight_one_permUnitary_apply (σ : τ ≃ τ)
    (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) (vm : ι × κ) (p : τ) :
    (unitaryEquiv (unitaryRight (ι := ι) (kronUnitary (1 : unitaryGroup κ ℂ) (permUnitary σ)))
        ψ).ofLp (vm, p) = ψ.ofLp (vm, σ.symm p) := by
  have h := one_kronecker_mulVec_apply (permUnitary σ : Matrix _ _ ℂ) ψ.ofLp (vm, p)
  have hperm := unitaryEquiv_permUnitary_apply σ (WithLp.toLp 2 fun x => ψ.ofLp (vm, x)) p
  simp only [unitaryEquiv_apply] at hperm
  simpa only [unitaryEquiv_apply, unitaryRight_kronUnitary_one, kronUnitary_coe,
    OneMemClass.coe_one, hperm] using h

/-- `unitaryRight (kronUnitary 1 W)` acts on `|v, m, p⟩` by applying `W` to the private register. -/
theorem unitaryEquiv_unitaryRight_one_ket (v : ι) (m : κ) (p : τ) (W : unitaryGroup τ ℂ) :
    unitaryEquiv (unitaryRight (ι := ι) (kronUnitary (1 : unitaryGroup κ ℂ) W))
        (ket ((v, m), p)) =
      prodState (ket (v, m)) (unitaryEquiv W (ket p)) := by
  rw [unitaryRight_kronUnitary_one, ← prodState_ket, unitaryEquiv_kronUnitary_prodState,
    unitaryEquiv_one]

/-- Applying `star U` cancels a preceding `U`. -/
theorem unitaryEquiv_star_cancel (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    unitaryEquiv (star U) (unitaryEquiv U ψ) = ψ := by
  rw [unitaryEquiv_star_eq_symm, LinearIsometryEquiv.symm_apply_apply]

/-- Applying `U` cancels a preceding `star U`. -/
theorem unitaryEquiv_cancel_star (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    unitaryEquiv U (unitaryEquiv (star U) ψ) = ψ := by
  rw [unitaryEquiv_star_eq_symm, LinearIsometryEquiv.apply_symm_apply]

/-- Action of `unitaryRight (1 ⊗ W)` commutes with `unitaryLeft U`. -/
theorem unitaryEquiv_unitaryRight_one_comm_left (U : unitaryGroup (ι × κ) ℂ)
    (W : unitaryGroup τ ℂ) (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) :
    unitaryEquiv (unitaryRight (ι := ι) (kronUnitary (1 : unitaryGroup κ ℂ) W))
        (unitaryEquiv (unitaryLeft (τ := τ) U) ψ) =
      unitaryEquiv (unitaryLeft (τ := τ) U)
        (unitaryEquiv (unitaryRight (ι := ι) (kronUnitary (1 : unitaryGroup κ ℂ) W)) ψ) := by
  rw [← unitaryEquiv_mul, ← unitaryEquiv_mul, unitaryRight_kronUnitary_one, unitaryLeft,
    ← kronUnitary_mul, ← kronUnitary_mul, mul_one, one_mul, one_mul, mul_one]

/-! ### Conjugation, fiber-embedding, and slice-intertwining lemmas -/

/-- Two unitaries whose matrix entries match along `e : ι ≃ κ` intertwine `reindexVec e`. -/
theorem reindexVec_unitaryEquiv_eq (e : ι ≃ κ) (U : unitaryGroup ι ℂ) (V : unitaryGroup κ ℂ)
    (h : ∀ x y, (V : Matrix κ κ ℂ) (e x) (e y) = (U : Matrix ι ι ℂ) x y)
    (ψ : EuclideanSpace ℂ ι) :
    reindexVec e (unitaryEquiv U ψ) = unitaryEquiv V (reindexVec e ψ) := by
  have hUV : V = reindexUnitary e U := Subtype.ext <| by
    ext a b
    simpa only [reindexUnitary_coe, submatrix_apply, Equiv.apply_symm_apply] using
      h (e.symm a) (e.symm b)
  rw [hUV, unitaryEquiv_reindexUnitary, LinearIsometryEquiv.symm_apply_apply]

/-- If `U` leaves the `a`-fiber of `e : α × β ≃ γ` invariant and restricts to `V` on it, then
`U` sends `reindexVec e (|a⟩ ⊗ w)` to `reindexVec e (|a⟩ ⊗ V w)`. -/
theorem unitaryEquiv_reindexVec_prodState_ket {α β γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (e : α × β ≃ γ) (a : α) (U : unitaryGroup γ ℂ) (V : unitaryGroup β ℂ)
    (h : ∀ a' b' b, (U : Matrix γ γ ℂ) (e (a', b')) (e (a, b)) =
      if a' = a then (V : Matrix β β ℂ) b' b else 0)
    (w : EuclideanSpace ℂ β) :
    unitaryEquiv U (reindexVec e (prodState (ket a) w)) =
      reindexVec e (prodState (ket a) (unitaryEquiv V w)) := by
  ext c
  obtain ⟨⟨a', b'⟩, rfl⟩ := e.surjective c
  simp only [unitaryEquiv_apply, reindexVec_apply, Equiv.symm_apply_apply, prodState_apply,
    ket_apply, Matrix.mulVec, dotProduct]
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem a (mem_univ a)]
  · simp only [Equiv.symm_apply_apply, ↓reduceIte, one_mul, h]
    by_cases ha : a' = a <;> simp [ha]
  · exact fun x _ hx => sum_eq_zero fun y _ => by simp [Equiv.symm_apply_apply, hx]

/-- If `U` decouples the `b`-fiber of `e : γ ≃ α × β` and acts on it as `V`, then
`condState b (reindexVec e (unitaryEquiv U ψ)) = unitaryEquiv V (condState b (reindexVec e ψ))`. -/
theorem condState_reindexVec_unitaryEquiv {α β γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (e : γ ≃ α × β) (b : α) (U : unitaryGroup γ ℂ) (V : unitaryGroup β ℂ)
    (h : ∀ y b' y', (U : Matrix γ γ ℂ) (e.symm (b, y)) (e.symm (b', y')) =
      if b' = b then (V : Matrix β β ℂ) y y' else 0)
    (ψ : EuclideanSpace ℂ γ) :
    condState b (reindexVec e (unitaryEquiv U ψ)) =
      unitaryEquiv V (condState b (reindexVec e ψ)) := by
  ext y
  simp only [condState_apply, reindexVec_apply, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem b (mem_univ b)]
  · exact sum_congr rfl fun y' _ => by simp [h]
  · exact fun b' _ hb' => sum_eq_zero fun y' _ => by simp [h, hb']

/-! ### Reindexing and measurement probabilities -/

omit [DecidableEq ι] [DecidableEq κ] in
/-- Measuring a reindexed state against a predicate pulls the predicate back along the bijection. -/
theorem measureProb_reindexVec (e : ι ≃ κ) (ψ : EuclideanSpace ℂ ι)
    (P : κ → Prop) [DecidablePred P] :
    measureProb (reindexVec e ψ) (univ.filter P) =
      measureProb ψ (univ.filter fun i => P (e i)) := by
  unfold measureProb
  rw [Finset.sum_filter, Finset.sum_filter]
  exact (e.sum_comp fun k => if P k then ‖(reindexVec e ψ).ofLp k‖ ^ 2 else 0).symm.trans
    (sum_congr rfl fun i _ => by simp [reindexVec_apply])

omit [DecidableEq κ] in
/-- Measuring a product state `|a⟩ ⊗ w` restricts the predicate to the `a`-slice. -/
theorem measureProb_prodState_ket (a : ι) (w : EuclideanSpace ℂ κ)
    (P : ι × κ → Prop) [DecidablePred P] :
    measureProb (prodState (ket a) w) (univ.filter P) =
      measureProb w (univ.filter fun k => P (a, k)) := by
  unfold measureProb
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem a (mem_univ a)]
  · exact sum_congr rfl fun k _ => by simp [prodState_apply, ket_apply]
  · exact fun i _ hi => sum_eq_zero fun k _ => by simp [prodState_apply, ket_apply, hi]

/-- A unitary of the form `I ⊗ U` preserves measurement probabilities on the first register. -/
theorem measureProb_kronUnitary_one_left (U : unitaryGroup κ ℂ)
    (ψ : EuclideanSpace ℂ (ι × κ)) (S : Finset ι) :
    measureProb (unitaryEquiv (kronUnitary (1 : unitaryGroup ι ℂ) U) ψ)
        (univ.filter fun p => p.1 ∈ S) =
      measureProb ψ (univ.filter fun p => p.1 ∈ S) := by
  have hsum (φ : EuclideanSpace ℂ (ι × κ)) :
      measureProb φ (univ.filter fun p => p.1 ∈ S) = ∑ i ∈ S, ‖condState i φ‖ ^ 2 := by
    unfold measureProb
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ =>
      (show (if i ∈ S then ∑ k : κ, ‖φ.ofLp (i, k)‖ ^ 2 else 0) =
          ∑ k : κ, if i ∈ S then ‖φ.ofLp (i, k)‖ ^ 2 else 0 by split_ifs <;> simp).symm,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact sum_congr rfl fun i _ => by
      simpa only [condState_apply] using (EuclideanSpace.norm_sq_eq (condState i φ)).symm
  have hslice (i : ι) :
      condState i (unitaryEquiv (kronUnitary (1 : unitaryGroup ι ℂ) U) ψ) =
        unitaryEquiv U (condState i ψ) := by
    ext k
    have hfun : (condState i ψ).ofLp = fun k' => ψ.ofLp (i, k') := funext (condState_apply i ψ)
    simpa only [condState_apply, unitaryEquiv_apply, kronUnitary_coe, OneMemClass.coe_one,
      hfun] using one_kronecker_mulVec_apply (U : Matrix κ κ ℂ) ψ.ofLp (i, k)
  rw [hsum, hsum]
  exact sum_congr rfl fun i _ => by rw [hslice i, LinearIsometryEquiv.norm_map]

/-- Any prover unitary `unitaryRight U` acting on `M × P` preserves the verifier's acceptance
probability on `V`. -/
theorem acceptProbVec_unitaryRight (acc : Finset ι) (U : unitaryGroup (κ × τ) ℂ)
    (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) :
    acceptProbVec acc (unitaryEquiv (unitaryRight (ι := ι) U) ψ) = acceptProbVec acc ψ := by
  unfold acceptProbVec unitaryRight
  have hreindex (φ : EuclideanSpace ℂ (ι × (κ × τ))) :
      measureProb (reindexVec (Equiv.prodAssoc ι κ τ).symm φ)
          (univ.filter fun ⟨⟨v, _⟩, _⟩ => v ∈ acc) =
        measureProb φ (univ.filter fun p => p.1 ∈ acc) := by
    rw [measureProb_reindexVec]
    rfl
  rw [unitaryEquiv_reindexUnitary, hreindex, measureProb_kronUnitary_one_left, ← hreindex,
    LinearIsometryEquiv.apply_symm_apply]

/-! ### Cauchy–Schwarz overlap bound, subset projections, and protocol unitaries -/

/-- Elementary Cauchy–Schwarz bound for the Kitaev–Watrous soundness analysis:
for unit vectors `x, y ∈ ℂ^ι` and an accepting set `S` with `measureProb y S ≤ s`,
the average of `‖⟪y, x⟫_ℂ‖²` and `measureProb x S` is at most `(1 + √s) / 2`. -/
theorem half_add_measureProb_le_one_add_sqrt_div_two
    {α : Type*} [Fintype α]
    {x y : EuclideanSpace ℂ α} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (S : Finset α) {s : ℝ} (hS : measureProb y S ≤ s) :
    (‖⟪y, x⟫_ℂ‖ ^ 2 + measureProb x S) / 2 ≤ (1 + Real.sqrt s) / 2 := by
  classical
  set p := measureProb x S
  set q := measureProb y S
  have hp0 : 0 ≤ p := measureProb_nonneg x S
  have hq0 : 0 ≤ q := measureProb_nonneg y S
  have hp1 : p ≤ 1 := by simpa [measureProb_univ, hx] using measureProb_le_measureProb_univ x S
  have hq1 : q ≤ 1 := by simpa [measureProb_univ, hy] using measureProb_le_measureProb_univ y S
  have hblock (T : Finset α) :
      ‖∑ i ∈ T, ⟪y.ofLp i, x.ofLp i⟫_ℂ‖ ≤
        Real.sqrt (measureProb y T) * Real.sqrt (measureProb x T) := by
    have htri : ‖∑ i ∈ T, ⟪y.ofLp i, x.ofLp i⟫_ℂ‖ ≤ ∑ i ∈ T, ‖y.ofLp i‖ * ‖x.ofLp i‖ :=
      (norm_sum_le T _).trans (sum_le_sum fun i _ => by
        simp only [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm, le_refl])
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq T (fun i => ‖y.ofLp i‖) (fun i => ‖x.ofLp i‖)
    rw [show (∑ i ∈ T, ‖y.ofLp i‖ ^ 2) * (∑ i ∈ T, ‖x.ofLp i‖ ^ 2) =
        (Real.sqrt (measureProb y T) * Real.sqrt (measureProb x T)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (measureProb_nonneg y T), Real.sq_sqrt (measureProb_nonneg x T)]
      rfl] at hsq
    exact htri.trans (le_of_sq_le_sq hsq (by positivity))
  have hnorm_le : ‖⟪y, x⟫_ℂ‖ ≤
      Real.sqrt q * Real.sqrt p + Real.sqrt (1 - q) * Real.sqrt (1 - p) := by
    rw [PiLp.inner_apply, ← sum_add_sum_compl S]
    refine (norm_add_le _ _).trans ?_
    simpa only [measureProb_compl, hx, hy, one_pow] using add_le_add (hblock S) (hblock Sᶜ)
  have hsq_inner := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  set sq := Real.sqrt (q * (1 - q))
  set sp := Real.sqrt (p * (1 - p))
  set A := q * (2 * p - 1) + 2 * sq * sp
  have hexpand :
      (Real.sqrt q * Real.sqrt p + Real.sqrt (1 - q) * Real.sqrt (1 - p)) ^ 2 + p = 1 + A := by
    have hcross :
        Real.sqrt q * Real.sqrt p * (Real.sqrt (1 - q) * Real.sqrt (1 - p)) = sq * sp := by
      simp only [sq, sp, Real.sqrt_mul hq0, Real.sqrt_mul hp0]
      ring
    linear_combination
      (by rw [mul_pow, Real.sq_sqrt hq0, Real.sq_sqrt hp0] :
        (Real.sqrt q * Real.sqrt p) ^ 2 = q * p) +
      (by rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] :
        (Real.sqrt (1 - q) * Real.sqrt (1 - p)) ^ 2 = (1 - q) * (1 - p)) + 2 * hcross
  have hA_sq : A ^ 2 ≤ q := by
    have hdiff : q - A ^ 2 = (sq * (2 * p - 1) - 2 * q * sp) ^ 2 := by
      dsimp only [A]
      ring_nf
      rw [Real.sq_sqrt (mul_nonneg hq0 (by linarith)), Real.sq_sqrt (mul_nonneg hp0 (by linarith))]
      ring
    linarith [sq_nonneg (sq * (2 * p - 1) - 2 * q * sp)]
  have hA_le : A ≤ Real.sqrt q :=
    le_of_sq_le_sq (hA_sq.trans_eq (Real.sq_sqrt hq0).symm) (Real.sqrt_nonneg q)
  linarith [Real.sqrt_le_sqrt hS]

/-- Normalized coordinate projection of `ψ` onto a subset `S` of positive measurement weight. -/
theorem exists_normalized_projection {α : Type*} [Fintype α]
    (ψ : EuclideanSpace ℂ α) (S : Finset α) (hp_pos : 0 < measureProb ψ S) :
    ∃ φ : EuclideanSpace ℂ α,
      ‖φ‖ = 1 ∧ (∀ z ∉ S, φ.ofLp z = 0) ∧ ‖⟪φ, ψ⟫_ℂ‖ ^ 2 = measureProb ψ S := by
  classical
  set p := measureProb ψ S
  have hp0 : 0 ≤ p := hp_pos.le
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  let c : ℝ := (Real.sqrt p)⁻¹
  let φ : EuclideanSpace ℂ α :=
    WithLp.toLp 2 fun z => if z ∈ S then (c : ℂ) * ψ.ofLp z else 0
  have hc0 : 0 ≤ c := inv_nonneg.mpr hsqrt_pos.le
  have hS_eq : univ.filter (· ∈ S) = S := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hnorm : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ z : α, ‖φ.ofLp z‖ ^ 2 = c ^ 2 * p := by
        rw [show p = ∑ z ∈ S, ‖ψ.ofLp z‖ ^ 2 from rfl, Finset.mul_sum, ← hS_eq, Finset.sum_filter]
        exact sum_congr rfl fun z _ => by
          by_cases hz : z ∈ S <;>
            simp [φ, hz, Complex.norm_real, Real.norm_of_nonneg hc0, mul_pow]
      rw [h1, show c ^ 2 = p⁻¹ by simp [c, inv_pow, Real.sq_sqrt hp0], inv_mul_cancel₀ hp_pos.ne']
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by simpa using hsq)
  have hinner : ⟪φ, ψ⟫_ℂ = ((Real.sqrt p : ℝ) : ℂ) := by
    rw [PiLp.inner_apply]
    have h1 : ∑ z : α, ⟪φ.ofLp z, ψ.ofLp z⟫_ℂ = (c : ℂ) * (p : ℂ) := by
      rw [show p = ∑ z ∈ S, ‖ψ.ofLp z‖ ^ 2 from rfl, Complex.ofReal_sum, Finset.mul_sum, ← hS_eq,
        Finset.sum_filter]
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : z ∈ S
      · simp only [φ, hz, ↓reduceIte, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
        rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · simp [φ, hz]
    rw [h1, ← Complex.ofReal_mul]
    congr 1
    conv_lhs => rw [← Real.mul_self_sqrt hp0]
    rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  refine ⟨φ, hnorm, fun z hz => by simp [φ, hz], ?_⟩
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, Real.sq_sqrt hp0]

section ProtocolUnitary

variable {m : ℕ} {VReg MReg PReg : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
  [Fintype PReg] [DecidableEq PReg]

/-- Folded protocol unitary `V_t T_{t-1} ⋯ T_0 V_0` on `(VReg × MReg) × PReg`. -/
@[expose] noncomputable def protocolUnitary (V : QIPVerifier m VReg MReg)
    (turns : Fin (m / 2) → unitaryGroup (MReg × PReg) ℂ) :
    (t : ℕ) → t ≤ m / 2 → unitaryGroup ((VReg × MReg) × PReg) ℂ
  | 0, _ => unitaryLeft (V.step ⟨0, Nat.succ_pos _⟩)
  | t + 1, ht =>
      unitaryLeft (V.step ⟨t + 1, Nat.lt_succ_of_le ht⟩) *
        unitaryRight (turns ⟨t, ht⟩) *
        protocolUnitary V turns t (Nat.le_of_succ_le ht)

private theorem stateAfter_eq_protocolUnitary {V : QIPVerifier m VReg MReg}
    (P : UnitaryProver V PReg) :
    ∀ (t : ℕ) (ht : t ≤ m / 2),
      P.stateAfter t ht = unitaryEquiv (protocolUnitary V P.turn t ht) P.initVec
  | 0, _ => rfl
  | t + 1, ht => by
      rw [UnitaryProver.stateAfter, stateAfter_eq_protocolUnitary P t (Nat.le_of_succ_le ht),
        protocolUnitary, unitaryEquiv_mul, unitaryEquiv_mul]

/-- The initial state `P.initVec` has probability `1` on valid initial `(v0, m0?)`
configurations. -/
theorem measureProb_initVec_eq_one {V : QIPVerifier m VReg MReg}
    (P : UnitaryProver V PReg) :
    measureProb P.initVec (univ.filter (initSupportPred (PReg := PReg) V)) = 1 := by
  set S := univ.filter (initSupportPred (PReg := PReg) V)
  have hcompl : measureProb P.initVec Sᶜ = 0 := by
    refine sum_eq_zero fun ⟨⟨v, mm⟩, p⟩ hz => ?_
    simp only [S, initSupportPred, mem_compl, mem_filter, mem_univ, true_and] at hz
    have hzero : P.initVec.ofLp ((v, mm), p) = 0 := by
      unfold UnitaryProver.initVec
      split_ifs with hmod
      · have hv : v ≠ V.v0 := fun hv => hz ⟨hv, fun h0 => by omega⟩
        simp [reindexVec_apply, prodState_apply, ket_apply, hv]
      · have hne : ((v, mm), p) ≠ ((V.v0, V.m0), P.p0) := fun heq => by
          rcases Prod.mk.inj heq with ⟨hvm, _⟩
          exact hz ⟨(Prod.mk.inj hvm).1, fun _ => (Prod.mk.inj hvm).2⟩
        simp [ket_apply, hne]
    simp [hzero]
  have h := measureProb_compl P.initVec S
  rw [hcompl, P.norm_initVec, one_pow] at h
  linarith

/-- Any unit state supported on valid initial `(v0, m0?)` configurations is realizable as the
initial input to a unitary prover executing fixed turns `turns` against `V` (for `2 ≤ m`). -/
theorem exists_prover_finalState_eq_protocolUnitary {V : QIPVerifier m VReg MReg}
    (hm : 2 ≤ m) [Nonempty PReg] (turns : Fin (m / 2) → unitaryGroup (MReg × PReg) ℂ)
    {ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg)} (hnorm : ‖ψ‖ = 1)
    (hsupp : ∀ z : (VReg × MReg) × PReg, ¬ initSupportPred V z → ψ.ofLp z = 0) :
    ∃ P : UnitaryProver V PReg,
      P.finalState = unitaryEquiv (protocolUnitary V turns (m / 2) le_rfl) ψ := by
  obtain ⟨p0⟩ := ‹Nonempty PReg›
  by_cases hodd : m % 2 = 1
  · let initS : EuclideanSpace ℂ (MReg × PReg) :=
      WithLp.toLp 2 fun (mm, pb) => ψ.ofLp ((V.v0, mm), pb)
    have hinit_eq :
        reindexVec (Equiv.prodAssoc VReg MReg PReg).symm (prodState (ket V.v0) initS) = ψ := by
      ext ⟨⟨v, mm⟩, pb⟩
      by_cases hv : v = V.v0
      · subst hv
        simp [reindexVec_apply, prodState_apply, ket_apply, initS]
      · simpa [reindexVec_apply, prodState_apply, ket_apply, hv] using
          (hsupp ((v, mm), pb) fun h => hv h.1).symm
    have hnorm_initS : ‖initS‖ = 1 := by
      simpa only [LinearIsometryEquiv.norm_map, norm_prodState, norm_ket, one_mul, hnorm] using
        congrArg norm hinit_eq
    refine ⟨⟨p0, initS, hnorm_initS, turns⟩, ?_⟩
    rw [UnitaryProver.finalState, stateAfter_eq_protocolUnitary]
    simp only [UnitaryProver.initVec, hodd, ↓reduceIte, hinit_eq]
  · have heven : m % 2 = 0 := by omega
    let ξ : EuclideanSpace ℂ PReg := WithLp.toLp 2 fun pb => ψ.ofLp ((V.v0, V.m0), pb)
    have htensor_eq : prodState (ket (V.v0, V.m0)) ξ = ψ := by
      ext ⟨⟨v, mm⟩, pb⟩
      by_cases hvm : v = V.v0 ∧ mm = V.m0
      · rcases hvm with ⟨rfl, rfl⟩
        simp [prodState_apply, ket_apply, ξ]
      · simpa [prodState_apply, ket_apply, hvm] using
          (hsupp ((v, mm), pb) fun h => hvm ⟨h.1, h.2 heven⟩).symm
    obtain ⟨U_prep, hU_prep⟩ := exists_unitary_ket_eq p0 (by
      simpa only [norm_prodState, norm_ket, one_mul, hnorm] using congrArg norm htensor_eq)
    let P : UnitaryProver V PReg :=
      ⟨p0, ket (V.m0, p0), norm_ket _, fun t =>
        if t.val = 0 then turns t * kronUnitary 1 U_prep else turns t⟩
    have hstate : ∀ (t : ℕ), 1 ≤ t → ∀ (ht : t ≤ m / 2),
        P.stateAfter t ht = unitaryEquiv (protocolUnitary V turns t ht) ψ := by
      intro t
      induction t with
      | zero => exact fun h => absurd h (by decide)
      | succ k ih =>
          intro _ ht
          cases k with
          | zero =>
              have hinitV : P.initVec = ket ((V.v0, V.m0), p0) := by
                simp only [UnitaryProver.initVec, hodd, ↓reduceIte, P]
              rw [UnitaryProver.stateAfter, UnitaryProver.stateAfter, hinitV]
              simp only [P, ↓reduceIte, unitaryRight_mul, unitaryEquiv_mul,
                unitaryEquiv_unitaryRight_one_comm_left, unitaryEquiv_unitaryRight_one_ket,
                hU_prep, htensor_eq, protocolUnitary]
          | succ k' =>
              rw [UnitaryProver.stateAfter, ih (by omega) (Nat.le_of_succ_le ht)]
              simp only [P, Nat.succ_ne_zero, ↓reduceIte, protocolUnitary, unitaryEquiv_mul]
    exact ⟨P, hstate (m / 2) (by omega) le_rfl⟩

end ProtocolUnitary

end Cslib.Quantum.Parallelization.Internal
