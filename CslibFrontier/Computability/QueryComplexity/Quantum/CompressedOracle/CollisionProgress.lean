/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Collision
import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.DenseLayout

/-!
# Collision growth over a sequence of compressed queries

Start with an empty database. Before query number `j + 1`, at most `j` cells are occupied.
A contraction carries forward at most the norm of the old collision component. The
one-query transition bound controls what enters from the complementary subspace.
Iterating this estimate gives `norm_collisionProj_le_sum_of_steps`.

For coherent queries interleaved with contractions that preserve each database basis label,
`norm_collisionProj_le_of_interleaved` sums the square-root bounds explicitly. For equality
of values on an alphabet of size `N` and unit initial norm, squaring yields
`(32 / 9) * q ^ 3 / N`. [DonFehrMajenzSchaffner2022, Lemma D.1] bounds the same event
for general oracle algorithms with a different constant. Here the estimate follows from
summing the transition bounds for the stated sequence of contractions.

For the analogous estimate with a single additive alphabet see
`Cslib.Crypto.QROM.norm_projDB_compJointRun_le`.
-/

public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset

variable {X I T : Type*} [Fintype X] [Fintype I] [DecidableEq I] [DecidableEq X]
  {V : X → Type*} [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] [DecidableEq T]
  {db : I → Database V} {dig : (x : X) → V x → T}

/-- A contraction preserves at most the norm of the old collision component.
The transition from the complementary sparse subspace accounts for all new mass. -/
theorem SparseOn.norm_collisionProj_apply_le {k : ℕ} {ψ : EuclideanSpace ℂ I}
    (hs : SparseOn db k ψ) {U : Matrix I I ℂ} (hU : NormBound U 1) {b : ℝ}
    (ht : NormBound (collisionProj db dig * U * collisionFreeProj db dig k) b) :
    ‖(collisionProj db dig).toEuclideanLin (U.toEuclideanLin ψ)‖ ≤
      ‖(collisionProj db dig).toEuclideanLin ψ‖ + b * ‖ψ‖ := by
  let P := collisionProj db dig
  let F := collisionFreeProj db dig k
  have hsplit : P.toEuclideanLin ψ + F.toEuclideanLin ψ = ψ := by
    ext i
    simp only [P, F, collisionProj, collisionFreeProj, PiLp.add_apply, Matrix.toLpLin_apply,
      mulVec_diagonal]
    by_cases hc : HasCollision dig (db i)
    · simp [hc]
    by_cases hk : dbSize (db i) ≤ k
    · simp [hc, hk]
    · simp [hs i (not_le.mp hk)]
  have hP : NormBound P 1 := normBound_diagonal_ite _
  have h1 : NormBound (P * U) 1 := by simpa using hP.mul hU
  rw [← toEuclideanLin_mul_apply]
  calc
    _ = ‖(P * U).toEuclideanLin (P.toEuclideanLin ψ) +
        (P * U * F).toEuclideanLin ψ‖ := by
      rw [toEuclideanLin_mul_apply (P * U), ← map_add, hsplit]
    _ ≤ _ := (norm_add_le _ _).trans
      (add_le_add (by simpa using h1 (P.toEuclideanLin ψ)) (ht ψ))

/-- On an empty database the collision component vanishes. -/
theorem SparseOn.collisionProj_eq_zero {ψ : EuclideanSpace ℂ I}
    (hs : SparseOn db 0 ψ) (dig : (x : X) → V x → T) :
    (collisionProj db dig).toEuclideanLin ψ = 0 := by
  ext i
  simp only [collisionProj, Matrix.toLpLin_apply, mulVec_diagonal, PiLp.zero_apply]
  split
  · next hc =>
    obtain ⟨x, _, _, v, _, hx, _⟩ := hc
    have hp : 0 < dbSize (db i) := card_pos.mpr ⟨x, by simp [hx]⟩
    simp [hs i hp]
  · simp

/-- Sum the collision transition bounds along a sequence of contractions.
Step `j` can add one occupied cell, so we charge it only on inputs of size at most `j`. -/
theorem norm_collisionProj_le_sum_of_steps (U : ℕ → Matrix I I ℂ) (φ : ℕ → EuclideanSpace ℂ I)
    (ε : ℕ → ℝ) {q : ℕ} (h0 : SparseOn db 0 (φ 0))
    (hstep : ∀ j < q, φ (j + 1) = (U j).toEuclideanLin (φ j))
    (hU : ∀ j < q, NormBound (U j) 1)
    (hg : ∀ j < q, ∀ i l, U j i l ≠ 0 → dbSize (db i) ≤ dbSize (db l) + 1)
    (ht : ∀ j < q,
      NormBound (collisionProj db dig * U j * collisionFreeProj db dig j) (ε j)) :
    ‖(collisionProj db dig).toEuclideanLin (φ q)‖ ≤ (∑ j ∈ range q, ε j) * ‖φ 0‖ := by
  suffices ∀ n ≤ q, SparseOn db n (φ n) ∧ ‖φ n‖ ≤ ‖φ 0‖ ∧
      ‖(collisionProj db dig).toEuclideanLin (φ n)‖ ≤ (∑ j ∈ range n, ε j) * ‖φ 0‖ from
    (this q le_rfl).2.2
  intro n hn
  induction n with
  | zero => exact ⟨h0, le_rfl, by simp [h0.collisionProj_eq_zero dig]⟩
  | succ j ih =>
    obtain ⟨hs, hnorm, hcol⟩ := ih (Nat.le_of_succ_le hn)
    rw [hstep j hn, sum_range_succ, add_mul]
    refine ⟨hs.toEuclideanLin (hg j hn), ?_, ?_⟩
    · exact (hU j hn _).trans (by simpa using hnorm)
    · refine (hs.norm_collisionProj_apply_le (hU j hn) (ht j hn)).trans (add_le_add hcol ?_)
      rcases le_or_gt 0 (ε j) with he | he
      · exact mul_le_mul_of_nonneg_left hnorm he
      · have := (ht j hn).isEmpty_of_neg he
        rw [Subsingleton.elim (φ j) (φ 0)]

private theorem sum_range_sqrt_le (q : ℕ) :
    ∑ j ∈ range q, Real.sqrt j ≤ 2 / 3 * q * Real.sqrt q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]
    push_cast
    apply (add_le_add_left ih _).trans
    have hs := Real.sq_sqrt (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    have ht := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q + 1)
    rw [← sub_nonneg]
    have e : 2 / 3 * ((q : ℝ) + 1) * Real.sqrt ((q : ℝ) + 1) -
        (2 / 3 * q * Real.sqrt q + Real.sqrt q) =
        (Real.sqrt ((q : ℝ) + 1) - Real.sqrt q) ^ 2 *
          (2 * Real.sqrt ((q : ℝ) + 1) + Real.sqrt q) / 3 := by
      linear_combination (-(2 / 3) * Real.sqrt ((q : ℝ) + 1) + Real.sqrt q) * ht +
        (-(Real.sqrt q / 3)) * hs
    rw [e]
    positivity

variable {Dev Ctrl : Type*}
  [Fintype Dev] [DecidableEq Dev] [Fintype Ctrl] [DecidableEq Ctrl]

private theorem normBound_query [∀ x, Nonempty (V x)] (addr : Ctrl → Option X)
    {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ}
    (hC : ∀ c x o, C c x o ∈ unitaryGroup Dev ℂ) {C₀ : Ctrl → Matrix Dev Dev ℂ}
    (hC₀ : ∀ c, NormBound (C₀ c) 1) :
    NormBound (query addr C C₀) 1 := by
  unfold query
  refine normBound_controlled fun c => ?_
  split
  · next x _ =>
    apply normBound_of_mem_unitaryGroup
    unfold TableRegister.atRegister
    exact submatrix_equiv_mem_unitary.mpr
      (kronecker_mem_unitary (compressedQuery_mem_unitaryGroup (hC c x)) (one_mem _))
  · exact (hC₀ c).kronecker_one

/-- Starting from an empty database, apply the contraction `D j` before the
`(j + 1)`st call to a fixed compressed query. Each contraction may depend on the database
but must preserve its entries. The bound is evaluated immediately after the last query.
A final database-preserving contraction commutes with the collision projection and
therefore cannot increase this norm. -/
theorem norm_collisionProj_le_of_interleaved (dig : (x : X) → V x → T) {Γ κ : ℕ}
    (hΓ : ∀ x y, x ≠ y → ∀ w : V y, (univ.filter fun v : V x => dig x v = dig y w).card ≤ Γ)
    (hκ0 : 0 < κ) (hκ : ∀ x, κ ≤ Fintype.card (V x)) (addr : Ctrl → Option X)
    {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ}
    (hC : ∀ c x o, C c x o ∈ unitaryGroup Dev ℂ) {C₀ : Ctrl → Matrix Dev Dev ℂ}
    (hC₀ : ∀ c, NormBound (C₀ c) 1) {q : ℕ}
    (D : ℕ → Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ)
    (hD : ∀ j < q, ∀ i l, D j i l ≠ 0 → queryDatabase i = queryDatabase l)
    (hD1 : ∀ j < q, NormBound (D j) 1)
    (φ : ℕ → EuclideanSpace ℂ (Ctrl × (Dev × Database V))) (h0 : SparseOn queryDatabase 0 (φ 0))
    (hstep : ∀ j < q, φ (j + 1) = (query addr C C₀).toEuclideanLin ((D j).toEuclideanLin (φ j))) :
    ‖(collisionProj queryDatabase dig).toEuclideanLin (φ q)‖ ≤
      4 / 3 * Real.sqrt (2 * Γ / κ) * (q * Real.sqrt q) * ‖φ 0‖ := by
  let Q := query addr C C₀
  let ε := fun j : ℕ => 2 * Real.sqrt (2 * j * Γ / κ)
  refine (norm_collisionProj_le_sum_of_steps (fun j => Q * D j) φ ε h0
    (fun j hj => by rw [toEuclideanLin_mul_apply]; exact hstep j hj) ?_ ?_ ?_).trans ?_
  · intro j hj
    have : ∀ x, Nonempty (V x) := fun x => Fintype.card_pos_iff.mp (hκ0.trans_le (hκ x))
    simpa using (normBound_query addr hC hC₀).mul (hD1 j hj)
  · intro j hj i l h
    rw [Matrix.mul_apply] at h
    obtain ⟨m, _, hm⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hQ, hM⟩ := mul_ne_zero_iff.mp hm
    rw [← hD j hj m l hM]
    exact dbSize_le_of_query_apply_ne_zero hQ
  · intro j hj
    have hcomm : D j * collisionFreeProj queryDatabase dig j =
        collisionFreeProj queryDatabase dig j * D j := by
      apply mul_diagonal_eq_diagonal_mul_of_apply_ne_zero
      intro i l hil
      simp only [hD j hj i l hil]
    rw [mul_assoc, mul_assoc, hcomm, ← mul_assoc, ← mul_assoc]
    simpa only [mul_one, ε, Q] using
      (normBound_collisionProj_query_collisionFreeProj dig hΓ hκ0 hκ j addr hC C₀).mul (hD1 j hj)
  · have hsum : ∑ i ∈ range q, ε i =
        2 * Real.sqrt (2 * Γ / κ) * ∑ i ∈ range q, Real.sqrt i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      unfold ε
      rw [show (2 : ℝ) * i * Γ / κ = 2 * Γ / κ * i by ring,
        Real.sqrt_mul (by positivity) (i : ℝ)]
      ring
    rw [hsum]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left (sum_range_sqrt_le q) (by positivity)).trans (by
      apply le_of_eq
      ring)

end Cslib.Quantum.CompressedOracle
