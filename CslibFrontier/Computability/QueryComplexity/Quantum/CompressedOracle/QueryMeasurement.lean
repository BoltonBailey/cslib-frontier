/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Database
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.FirstHit

/-!
# Interchanging a compressed query and a first-hit measurement

For each address `x`, mark a set of values `Rx x`. We bound the difference between
querying and then measuring the first marked cell, and performing those operations
in the reverse order. The estimate depends on the largest marked fraction at any address.
We give a coherent measurement bound and a sum of squared norms over classical outcomes.

This is a finite, address-dependent version of the commutator argument of Don et al.
[DonFehrMajenzSchaffner2022, Section 3].
-/

public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset
open Cslib.Crypto.QROM (decompDiff decompDiff_eq localDecomp)
open scoped Kronecker InnerProductSpace ComplexConjugate

variable (V : Type*) [Fintype V] [DecidableEq V]

/-! ### The single-register reflection -/

/-- The amplitude `|V|^{-1/2}` of the uniform vector. -/
private noncomputable def amp : ℂ :=
  ((Real.sqrt (Fintype.card V))⁻¹ : ℝ)

variable {V}

omit [DecidableEq V] in
@[simp] private theorem star_amp : star (amp V) = amp V := by
  simp [amp]

omit [DecidableEq V] in
private theorem norm_amp_sq : ‖amp V‖ ^ 2 = (Fintype.card V : ℝ)⁻¹ := by
  rw [amp, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

@[simp] private theorem decompDiff_none : (decompDiff V).ofLp none = 1 := by
  simp [decompDiff_eq]

@[simp] private theorem decompDiff_some (v : V) : (decompDiff V).ofLp (some v) = -amp V := by
  simp [decompDiff_eq, amp]

private theorem F_apply (i j : Option V) :
    F V i j = (if i = j then 1 else 0) - (decompDiff V).ofLp i * (decompDiff V).ofLp j := by
  rw [F, Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply, Pi.star_apply]
  cases j <;> simp

/-! ### `F` almost commutes with a value projector -/

/-- The projector `Π = ∑ v ∈ Rx, |some v⟩⟨some v|` onto the values in `Rx`. -/
@[expose]
def valueProj (Rx : Finset V) : Matrix (Option V) (Option V) ℂ :=
  diagonal fun o => o.elim 0 fun v => if v ∈ Rx then 1 else 0

/-- `w = Π delta`. -/
private noncomputable def wVec (Rx : Finset V) : EuclideanSpace ℂ (Option V) :=
  WithLp.toLp 2 fun o => o.elim 0 fun v => if v ∈ Rx then -amp V else 0

/-- `r = (1 - Π) delta`. -/
private noncomputable def rVec (Rx : Finset V) : EuclideanSpace ℂ (Option V) :=
  WithLp.toLp 2 fun o => o.elim 1 fun v => if v ∈ Rx then 0 else -amp V

private theorem commutator_F_valueProj_eq (Rx : Finset V) :
    F V * valueProj Rx - valueProj Rx * F V =
      vecMulVec (wVec Rx).ofLp (star (rVec Rx).ofLp) -
        vecMulVec (rVec Rx).ofLp (star (wVec Rx).ofLp) := by
  ext i j
  simp only [Matrix.sub_apply, valueProj, mul_diagonal, diagonal_mul, F_apply, vecMulVec_apply,
    wVec, rVec, Pi.star_apply]
  rcases i with _ | u <;> rcases j with _ | v
  · simp
  · by_cases hv : v ∈ Rx <;> simp [hv]
  · by_cases hu : u ∈ Rx <;> simp [hu]
  · by_cases hu : u ∈ Rx <;> by_cases hv : v ∈ Rx <;> by_cases huv : u = v <;>
      simp [hu, hv, huv]

private theorem inner_wVec_rVec (Rx : Finset V) : ⟪wVec Rx, rVec Rx⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_option]
  simp only [wVec, rVec, Option.elim_none, Option.elim_some, Pi.star_apply, star_zero, mul_zero,
    zero_add]
  exact sum_eq_zero fun v _ => by split_ifs <;> simp

private theorem norm_wVec_sq (Rx : Finset V) :
    ‖wVec Rx‖ ^ 2 = Rx.card / (Fintype.card V : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  have h (v : V) : ‖(wVec Rx).ofLp (some v)‖ ^ 2 =
      if v ∈ Rx then (Fintype.card V : ℝ)⁻¹ else 0 := by
    simp only [wVec, Option.elim_some]
    split_ifs <;> simp [norm_amp_sq]
  simp_rw [h]
  simp [wVec, div_eq_mul_inv]

private theorem norm_rVec_sq_le (Rx : Finset V) : ‖rVec Rx‖ ^ 2 ≤ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  have hsum : ∑ v : V, ‖(rVec Rx).ofLp (some v)‖ ^ 2 ≤ 1 := by
    calc ∑ v : V, ‖(rVec Rx).ofLp (some v)‖ ^ 2
        ≤ ∑ _v : V, (Fintype.card V : ℝ)⁻¹ := sum_le_sum fun v _ => by
            simp only [rVec, Option.elim_some]
            split_ifs <;> simp [norm_amp_sq]
      _ = (Fintype.card V : ℝ) * (Fintype.card V : ℝ)⁻¹ := by simp
      _ ≤ 1 := mul_inv_le_one
  have h1 : ‖(rVec Rx).ofLp none‖ ^ 2 = 1 := by simp [rVec]
  linarith

/-- The reflection satisfies `‖[F, Π] φ‖ ≤ √(2 |Rx| / |V|) ‖φ‖`. -/
theorem normBound_commutator_F_valueProj (Rx : Finset V) :
    NormBound (F V * valueProj Rx - valueProj Rx * F V)
      (Real.sqrt (2 * Rx.card / Fintype.card V)) := by
  rw [commutator_F_valueProj_eq]
  refine (normBound_vecMulVec_sub_vecMulVec _ _ (inner_wVec_rVec Rx)).mono ?_
  rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg (wVec Rx)) (norm_nonneg (rVec Rx)))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, norm_wVec_sq, mul_comm (2 : ℝ), mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (norm_rVec_sq_le Rx) (by positivity)

/-! ### The query almost commutes with a value projector -/

variable {Dev : Type*} [Fintype Dev] [DecidableEq Dev]

theorem normBound_valueControlled {C : Option V → Matrix Dev Dev ℂ}
    (hC : ∀ o, C o ∈ unitaryGroup Dev ℂ) : NormBound (valueControlled V C) 1 := by
  rw [valueControlled_eq_submatrix]
  exact (normBound_controlled fun o => normBound_of_mem_unitaryGroup (hC o)).submatrix _

/-- The controlled operator commutes with a projector on its control register. -/
theorem valueControlled_mul_one_kronecker_valueProj (C : Option V → Matrix Dev Dev ℂ)
    (Rx : Finset V) :
    valueControlled V C * ((1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj Rx) =
      ((1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj Rx) * valueControlled V C := by
  rw [valueProj, ← diagonal_one, diagonal_kronecker_diagonal]
  ext ⟨d, o⟩ ⟨d', o'⟩
  simp only [mul_diagonal, diagonal_mul, valueControlled, blockDiagonal_apply, one_mul]
  split_ifs with h
  · rw [h, mul_comm]
  · simp

private theorem commutator_conj {R : Type*} [Ring R] (f c p : R) (hcp : c * p = p * c) :
    f * c * f * p - p * (f * c * f) = f * c * (f * p - p * f) + (f * p - p * f) * c * f := by
  have h : f * (c * (p * f)) = f * (p * (c * f)) := by rw [← mul_assoc c, hcp, mul_assoc]
  simp only [mul_sub, sub_mul, mul_assoc, h]
  abel

/-- The query `O = (1 ⊗ F) C (1 ⊗ F)` satisfies
`‖[O, 1 ⊗ Π] φ‖ ≤ 2 √(2 |Rx| / |V|) ‖φ‖`. -/
theorem normBound_commutator_compressedQuery_valueProj
    {C : Option V → Matrix Dev Dev ℂ} (hC : ∀ o, C o ∈ unitaryGroup Dev ℂ) (Rx : Finset V) :
    NormBound (compressedQuery V C * ((1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj Rx) -
        ((1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj Rx) * compressedQuery V C)
      (2 * Real.sqrt (2 * Rx.card / Fintype.card V)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h0 : F V = 0 := by
      ext (⟨⟩ | u) (⟨⟩ | v)
      · simp [F_apply]
      · exact isEmptyElim v
      · exact isEmptyElim u
      · exact isEmptyElim u
    simp [compressedQuery, h0, normBound_zero]
  have hK : ((1 : Matrix Dev Dev ℂ) ⊗ₖ F V) * ((1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj Rx) -
      ((1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj Rx) * ((1 : Matrix Dev Dev ℂ) ⊗ₖ F V) =
      (1 : Matrix Dev Dev ℂ) ⊗ₖ (F V * valueProj Rx - valueProj Rx * F V) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul]
    ext ⟨d₁, o₁⟩ ⟨d₂, o₂⟩
    simp [Matrix.kroneckerMap_apply, mul_sub]
  rw [compressedQuery,
    commutator_conj _ _ _ (valueControlled_mul_one_kronecker_valueProj C Rx), hK]
  have hF : NormBound ((1 : Matrix Dev Dev ℂ) ⊗ₖ F V) 1 :=
    (normBound_of_mem_unitaryGroup F_mem_unitaryGroup).one_kronecker
  have hk := (normBound_commutator_F_valueProj Rx).one_kronecker (κ := Dev)
  simpa [two_mul] using ((hF.mul (normBound_valueControlled hC)).mul hk).add
    ((hk.mul (normBound_valueControlled hC)).mul hF)

end Cslib.Quantum.CompressedOracle

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset TableRegister

open scoped Kronecker InnerProductSpace

/-! ### The database and the query -/

section Database

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, DecidableEq (V x)]
  {Dev : Type*}

/-- `atRegister` keeps a bound. -/
theorem normBound_atRegister [∀ x, Fintype (V x)] [Fintype Dev] [DecidableEq Dev] {x : X}
    {M : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ} {c : ℝ} (h : NormBound M c) :
    NormBound (atRegister (W := fun y => Option (V y)) x M) c :=
  h.kronecker_one.submatrix _

theorem atRegister_sub (x : X) (M N : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ) :
    atRegister (W := fun y => Option (V y)) x (M - N) = atRegister x M - atRegister x N := by
  ext i j
  simp only [atRegister_apply, Matrix.sub_apply]
  split_ifs <;> simp

/-- A diagonal operator on one register is diagonal on the database. -/
theorem atRegister_diagonal [DecidableEq Dev] (x : X) (f : Dev × Option (V x) → ℂ) :
    atRegister x (diagonal f) = diagonal fun i : Dev × Database V => f (i.1, i.2 x) := by
  rw [atRegister, ← diagonal_one, diagonal_kronecker_diagonal, submatrix_diagonal_equiv]
  congr 1
  funext i
  simp

/-- `atRegister x M` commutes with every diagonal matrix that depends only on the registers other
than `x`. -/
theorem atRegister_mul_diagonal [∀ x, Fintype (V x)] [Fintype Dev] [DecidableEq Dev] (x : X)
    (M : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ) {d : Dev × Database V → ℂ}
    (hd : ∀ i j : Dev × Database V, (∀ y, y ≠ x → i.2 y = j.2 y) → d i = d j) :
    atRegister x M * diagonal d = diagonal d * atRegister x M :=
  mul_diagonal_eq_diagonal_mul_of_apply_ne_zero fun i j h => hd i j (by
    by_contra hn
    rw [atRegister_apply, ite_eq_right hn] at h
    exact h rfl)

/-- The hit predicate of a relation `Rx` on `Dev × Database V`: register `x` holds a value in
`Rx x`. -/
@[expose]
def dbHit (Rx : (x : X) → Finset (V x)) (x : X) (b : Dev × Database V) : Prop :=
  ∃ v ∈ Rx x, b.2 x = some v

instance (Rx : (x : X) → Finset (V x)) (x : X) (b : Dev × Database V) :
    Decidable (dbHit Rx x b) :=
  inferInstanceAs (Decidable (∃ v ∈ Rx x, b.2 x = some v))

/-- The hit predicate of a relation `Rx` on `Ctrl × (Dev × Database V)`: register `x` holds a value
in `Rx x`. -/
@[expose]
def queryHit {Ctrl : Type*} (Rx : (x : X) → Finset (V x)) (x : X)
    (b : Ctrl × (Dev × Database V)) : Prop :=
  dbHit Rx x b.2

instance {Ctrl : Type*} (Rx : (x : X) → Finset (V x)) (x : X) (b : Ctrl × (Dev × Database V)) :
    Decidable (queryHit Rx x b) :=
  inferInstanceAs (Decidable (dbHit Rx x b.2))

omit [Fintype X] [DecidableEq X] [∀ x, DecidableEq (V x)] in
theorem dbHit_congr (Rx : (x : X) → Finset (V x)) {x : X} {i j : Dev × Database V}
    (h : i.2 x = j.2 x) : dbHit Rx x i ↔ dbHit Rx x j := by
  unfold dbHit
  rw [h]

/-- The hit projector of `x` is the value projector of register `x`. -/
theorem hitProj_dbHit [DecidableEq Dev] (Rx : (x : X) → Finset (V x)) (x : X) :
    hitProj (dbHit (Dev := Dev) Rx) x =
      atRegister x ((1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj (Rx x)) := by
  rw [valueProj, ← diagonal_one, diagonal_kronecker_diagonal, atRegister_diagonal, hitProj]
  congr 1
  funext i
  rcases hi : i.2 x with _ | v
  · simp [dbHit, hi]
  · simp [dbHit, hi]

end Database

section QueryBounds

variable {X : Type*} [Fintype X] [LinearOrder X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {Dev : Type*} [Fintype Dev] [DecidableEq Dev]
  {P : Type*} [Fintype P] [DecidableEq P]

/-- On the full database the query `O^x` on register `x` satisfies
`‖[O^x, Π x] φ‖ ≤ 2 √(2 |Rx x| / |V x|) ‖φ‖`. -/
theorem normBound_commutator_atRegister_hitProj (Rx : (x : X) → Finset (V x)) (x : X)
    {C : Option (V x) → Matrix Dev Dev ℂ} (hC : ∀ o, C o ∈ unitaryGroup Dev ℂ) :
    NormBound (atRegister (W := fun y => Option (V y)) x (compressedQuery (V x) C) *
        hitProj (dbHit Rx) x -
        hitProj (dbHit Rx) x * atRegister (W := fun y => Option (V y)) x (compressedQuery (V x) C))
      (2 * Real.sqrt (2 * (Rx x).card / Fintype.card (V x))) := by
  rw [hitProj_dbHit, ← atRegister_mul, ← atRegister_mul, ← atRegister_sub]
  exact normBound_atRegister (normBound_commutator_compressedQuery_valueProj hC (Rx x))

/-- An operator on register `x` commutes with the hit projector of every other address. -/
theorem atRegister_mul_hitProj (Rx : (x : X) → Finset (V x)) (x : X)
    (M : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ) (ξ : X) (hξ : ξ ≠ x) :
    atRegister (W := fun y => Option (V y)) x M * hitProj (dbHit Rx) ξ =
      hitProj (dbHit Rx) ξ * atRegister (W := fun y => Option (V y)) x M :=
  atRegister_mul_diagonal x M fun _ _ hij => if_congr (dbHit_congr Rx (hij ξ hξ)) rfl rfl

/-- An operator on register `x` commutes with the projector onto *no hit off `x`*. -/
theorem atRegister_mul_noHitOffProj (Rx : (x : X) → Finset (V x)) (x : X)
    (M : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ) :
    atRegister (W := fun y => Option (V y)) x M * noHitOffProj (dbHit Rx) x =
      noHitOffProj (dbHit Rx) x * atRegister (W := fun y => Option (V y)) x M :=
  atRegister_mul_diagonal x M fun _ _ hij =>
    if_congr (forall_congr' fun ξ => imp_congr_right fun hξ =>
      not_congr (dbHit_congr Rx (hij ξ hξ))) rfl rfl

/-- The query `O^x` on register `x` satisfies
`‖[O^x, Σ none] φ‖ ≤ 2 √(2 |Rx x| / |V x|) ‖φ‖`, for `Σ none` the projector onto *no hit*. -/
theorem normBound_commutator_atRegister_noHitProj (Rx : (x : X) → Finset (V x)) (x : X)
    {C : Option (V x) → Matrix Dev Dev ℂ} (hC : ∀ o, C o ∈ unitaryGroup Dev ℂ) :
    NormBound (atRegister (W := fun y => Option (V y)) x (compressedQuery (V x) C) *
        noHitProj (dbHit Rx) -
        noHitProj (dbHit Rx) * atRegister (W := fun y => Option (V y)) x (compressedQuery (V x) C))
      (2 * Real.sqrt (2 * (Rx x).card / Fintype.card (V x))) :=
  normBound_commutator_noHitProj _ _ x (atRegister_mul_noHitOffProj Rx x _)
    (normBound_commutator_atRegister_hitProj Rx x hC)

/-- At one address the query `O^x` on register `x` satisfies
`‖[O^x ⊗ 1, M] φ‖ ≤ 8 √(2 |Rx x| / |V x|) ‖φ‖`. -/
theorem normBound_commutator_atRegister_purifiedMeas (Rx : (x : X) → Finset (V x)) (x : X)
    {C : Option (V x) → Matrix Dev Dev ℂ} (hC : ∀ o, C o ∈ unitaryGroup Dev ℂ)
    (U : Option X → Matrix P P ℂ) (hU : ∀ ξ, U ξ ∈ unitaryGroup P ℂ) :
    NormBound ((atRegister (W := fun y => Option (V y)) x (compressedQuery (V x) C) ⊗ₖ
        (1 : Matrix P P ℂ)) *
        purifiedMeas (dbHit Rx) U -
        purifiedMeas (dbHit Rx) U *
        (atRegister (W := fun y => Option (V y)) x (compressedQuery (V x) C) ⊗ₖ
          (1 : Matrix P P ℂ)))
      (8 * Real.sqrt (2 * (Rx x).card / Fintype.card (V x))) :=
  (normBound_commutator_purifiedMeas _ x (atRegister_mul_hitProj Rx x _) U hU
    (normBound_commutator_atRegister_hitProj Rx x hC)
    (normBound_commutator_atRegister_noHitProj Rx x hC)).mono (le_of_eq (by ring))

/-- An operator on the output wires alone commutes with the purified measurement. -/
theorem commutator_kronecker_one_purifiedMeas_eq_zero (Rx : (x : X) → Finset (V x))
    (D : Matrix Dev Dev ℂ) (U : Option X → Matrix P P ℂ) :
    ((D ⊗ₖ (1 : Matrix (Database V) (Database V) ℂ)) ⊗ₖ (1 : Matrix P P ℂ)) *
        purifiedMeas (dbHit Rx) U -
      purifiedMeas (dbHit Rx) U *
        ((D ⊗ₖ (1 : Matrix (Database V) (Database V) ℂ)) ⊗ₖ (1 : Matrix P P ℂ)) = 0 := by
  rw [commutator_purifiedMeas_eq_sum]
  refine sum_eq_zero fun ξ _ => ?_
  have hc : (D ⊗ₖ (1 : Matrix (Database V) (Database V) ℂ)) * outcomeProj (dbHit Rx) ξ =
      outcomeProj (dbHit Rx) ξ * (D ⊗ₖ (1 : Matrix (Database V) (Database V) ℂ)) := by
    rw [outcomeProj_eq]
    refine mul_diagonal_eq_diagonal_mul_of_apply_ne_zero fun i j hij => ?_
    have h2 : i.2 = j.2 := by
      by_contra hne
      rw [kronecker_apply, Matrix.one_apply_ne hne, mul_zero] at hij
      exact hij rfl
    rw [firstHit_congr fun ξ => dbHit_congr Rx (congrFun h2 ξ)]
  rw [hc, sub_self, zero_kronecker]

variable {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl]

/-- If `√(2 |Rx x| / |V x|) ≤ ε` for every address `x`, the
compressed-oracle query almost commutes with the purified first-hit measurement of the relation:
`‖[O ⊗ 1, M] φ‖ ≤ 8 ε ‖φ‖`. -/
theorem normBound_commutator_query_purifiedMeas (addr : Ctrl → Option X)
    {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ}
    (hC : ∀ c x o, C c x o ∈ unitaryGroup Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ)
    (Rx : (x : X) → Finset (V x)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x, Real.sqrt (2 * (Rx x).card / Fintype.card (V x)) ≤ ε)
    (U : Option X → Matrix P P ℂ) (hU : ∀ ξ, U ξ ∈ unitaryGroup P ℂ) :
    NormBound ((query addr C C₀ ⊗ₖ (1 : Matrix P P ℂ)) * purifiedMeas (queryHit Rx) U -
      purifiedMeas (queryHit Rx) U * (query addr C C₀ ⊗ₖ (1 : Matrix P P ℂ))) (8 * ε) := by
  refine normBound_commutator_controlled_purifiedMeas (hit := dbHit Rx)
    (fun _ _ _ => Iff.rfl) _ U fun c => ?_
  split
  · next x _ =>
    refine (normBound_commutator_atRegister_purifiedMeas Rx x (hC c x) U hU).mono ?_
    linarith [hε x]
  · rw [commutator_kronecker_one_purifiedMeas_eq_zero]
    exact normBound_zero (by linarith)

/-- Summing over outcomes removes the auxiliary register. If
`√(2 |Rx x| / |V x|) ≤ ε` for every address `x`, then
`∑ ξ, ‖[O, Σ ξ] φ‖² ≤ (8 ε)² ‖φ‖²`, the sum over the outcomes of the first-hit measurement. -/
theorem sum_norm_sq_commutator_query_outcomeProj_le (addr : Ctrl → Option X)
    {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ}
    (hC : ∀ c x o, C c x o ∈ unitaryGroup Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ)
    (Rx : (x : X) → Finset (V x)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x, Real.sqrt (2 * (Rx x).card / Fintype.card (V x)) ≤ ε)
    (φ : EuclideanSpace ℂ (Ctrl × (Dev × Database V))) :
    ∑ ξ, ‖(query addr C C₀ * outcomeProj (queryHit Rx) ξ -
      outcomeProj (queryHit Rx) ξ * query addr C C₀).toEuclideanLin φ‖ ^ 2 ≤
      (8 * ε) ^ 2 * ‖φ‖ ^ 2 :=
  sum_norm_sq_commutator_outcomeProj_le_of_normBound _ swapNone none
    (by
      simp only [swapNone_toEuclideanLin_single]
      exact EuclideanSpace.orthonormal_single)
    (normBound_commutator_query_purifiedMeas addr hC C₀ Rx hε0 hε swapNone
      swapNone_mem_unitaryGroup) φ

end QueryBounds

end Cslib.Quantum.CompressedOracle
