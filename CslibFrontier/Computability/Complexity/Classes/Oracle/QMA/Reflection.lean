/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.UnitaryOracle
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Chebyshev

/-!
# Householder Reflections, Phase States, and the Unitary BBBV Hybrid Inequality

For a unit state `ψ : Qubits n`, the Householder reflection `R_ψ = I - 2 |ψ⟩⟨ψ|`
(`Cslib.Quantum.reflectGate`) is Hermitian, involutive, unitary, and distinct from the identity
(`R_ψ |ψ⟩ = -|ψ⟩` and `R_ψ |φ⟩ = |φ⟩` whenever `⟨ψ, φ⟩ = 0`).

Specializing to the `2 ^ (2 ^ n)` uniform Boolean phase states
`|ψ_f⟩ = 2^{-n/2} ∑_x (-1)^{f(x)} |x⟩` (`Cslib.Quantum.phaseState`) gives a doubly exponential
family of reflection oracles `plantReflection V n (phaseState f) (norm_phaseState f)` matching the
marked-state oracle problem of [Aaronson and Kuperberg][AaronsonKuperberg2007], Section 3.

Because `‖(Λ(U_r) - I) φ‖ ≤ ‖(U_r - I) φ‖` and `‖(U_r⁻¹ - I) φ‖ = ‖(U_r - I) φ‖`, replacing
`V r = 1` by an arbitrary unitary `U r` at arity `r` perturbs any well-formed unitary-oracle query
(uncontrolled or controlled, forward or inverse) on `m` qubits by at most `‖(U_r[A] - I) φ‖`.
Telescoping along the `V`-trajectory via the hybrid argument of
[Bennett, Bernstein, Brassard and Vazirani][BBBV1997], Theorem 3.3, and applying Cauchy–Schwarz
yields the intermediate single-arity unitary-circuit hybrid bound
`(p_U(S) - p_V(S))² ≤ T ∑_{t : Fin T} ‖(U_r[A_t] - I) φ_t‖²`
(`Cslib.Quantum.exists_querySteps_sq_measureProb_sub_le`). Pairing this with the
slice-reflection bound `‖(G - I) φ‖² ≤ 4 queryWeight A ψ φ`
(`Cslib.Quantum.norm_sq_sub_le_of_slice_reflect`, where off-block entries vanish by unitarity and
`queryWeight A ψ φ = ∑_r |⟨ψ, registerSlice A φ r⟩|²`) specializes to
`(p_{U} - p_{V})² ≤ 4 T ∑_{t : Fin T} queryWeight (A t) ψ (φ t)`
(`Cslib.Quantum.exists_querySteps_sq_acceptProb_plantReflection_sub_le`).

## Main definitions

* `Cslib.Quantum.reflectGate`: Householder reflection unitary `I - 2 |ψ⟩⟨ψ|`.
* `Cslib.Quantum.phaseState`: uniform Boolean phase state `2^{-n/2} ∑_x (-1)^{f(x)} |x⟩`.
* `Cslib.Quantum.plantReflection`: replace arity `n` of a unitary oracle by `reflectGate ψ hψ`.
* `Cslib.Quantum.IsReflectionOracle`: every arity is either `1` or a rank-1 Householder
  reflection.
* `Cslib.Quantum.unitaryMarkedLanguage`: unary language `{1^n | n ≥ 1 ∧ U n ≠ 1}`.
* `Cslib.Quantum.registerSlice`, `Cslib.Quantum.queryWeight`: workspace-slice decomposition and
  total squared overlap on a placed query register.
* `Cslib.Quantum.hadamardTestCodes`: 1-query Hadamard-test phase-kickback gadget
  `[H(ctrl), Λ_{ctrl}(U[wires]), H(ctrl)]`.

## Main results

* `Cslib.Quantum.unitaryEquiv_reflectGate`: `R_ψ φ = φ - (2 ⟨ψ, φ⟩) • ψ`.
* `Cslib.Quantum.reflectGate_inv`, `Cslib.Quantum.reflectGate_ne_one`: involution and
  nontriviality of `R_ψ`.
* `Cslib.Quantum.norm_phaseState`: every phase state is a unit vector.
* `Cslib.Quantum.sum_norm_sq_registerSlice`: `∑_r ‖registerSlice A φ r‖² = ‖φ‖²`.
* `Cslib.Quantum.norm_sq_sub_le_of_slice_reflect`: slicewise reflection perturbation bound
  `‖G φ - φ‖² ≤ 4 queryWeight A ψ φ`.
* `Cslib.Quantum.exists_querySteps_sq_measureProb_sub_le`: intermediate single-arity
  unitary-circuit hybrid bound for arbitrary unitary-oracle circuits (including controlled and
  inverse queries).
* `Cslib.Quantum.exists_querySteps_sq_acceptProb_plantReflection_sub_le`: unitary BBBV hybrid
  bound specialized to planted Householder reflections.
* `Cslib.Quantum.eval_hadamardTestCodes_embedState`: exact phase-kickback evaluation of
  `hadamardTestCodes` on an embedded state.

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007],
  Section 3
* [C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *Strengths and Weaknesses of Quantum
  Computing*][BBBV1997], Theorem 3.3
-/

public section

namespace Cslib.Quantum

open Finset Matrix

/-! ### Householder reflection gates -/

/-- Matrix entries of the Householder reflection `I - 2 |ψ⟩⟨ψ|` on `n` qubits. -/
private noncomputable def reflectMatrix {n : ℕ} (ψ : Qubits n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x => (if y = x then 1 else 0) - 2 * ψ.ofLp y * star (ψ.ofLp x)

private theorem reflectMatrix_conjTranspose {n : ℕ} (ψ : Qubits n) :
    (reflectMatrix ψ)ᴴ = reflectMatrix ψ := by
  ext y x
  simp only [conjTranspose_apply, reflectMatrix, star_sub, star_mul', star_ofNat, star_star]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, star_one]
    ring
  · simp only [hyx, Ne.symm hyx, ↓reduceIte, star_zero]
    ring

private theorem sum_mul_star_self_eq_one {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    ∑ z : Fin n → Bool, star (ψ.ofLp z) * ψ.ofLp z = 1 := by
  have hsq : ∑ z : Fin n → Bool, ‖ψ.ofLp z‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hterm (z : Fin n → Bool) :
      star (ψ.ofLp z) * ψ.ofLp z = ((‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm]
  exact_mod_cast hsq

private theorem reflectMatrix_mul_self {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    reflectMatrix ψ * reflectMatrix ψ = 1 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h1 : (∑ z : Fin n → Bool, reflectMatrix ψ y z * reflectMatrix ψ z x) =
      (if y = x then 1 else 0) - 4 * ψ.ofLp y * star (ψ.ofLp x) +
        4 * ψ.ofLp y * star (ψ.ofLp x) * ∑ z, star (ψ.ofLp z) * ψ.ofLp z := by
    sum_ring [reflectMatrix, mul_sub, sub_mul, mul_ite, ite_mul, mul_one, mul_zero, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, sum_mul_star_self_eq_one hψ]
  ring

/-- The **Householder reflection gate** `I - 2 |ψ⟩⟨ψ|` about a unit `n`-qubit state `ψ`. -/
noncomputable def reflectGate {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) : Gate n :=
  ⟨reflectMatrix ψ, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, reflectMatrix_conjTranspose,
      reflectMatrix_mul_self hψ]⟩

@[simp] theorem reflectGate_apply {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (y x : Fin n → Bool) :
    (reflectGate ψ hψ : Matrix _ _ ℂ) y x =
      (if y = x then 1 else 0) - 2 * ψ.ofLp y * star (ψ.ofLp x) := by
  unfold reflectGate reflectMatrix
  rfl

@[simp] theorem reflectGate_inv {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    (reflectGate ψ hψ)⁻¹ = reflectGate ψ hψ :=
  inv_eq_of_mul_eq_one_right (Subtype.ext (reflectMatrix_mul_self hψ))

/-- **Action of `reflectGate ψ hψ` on an arbitrary state `φ`**:
`R_ψ φ = φ - (2 ⟨ψ, φ⟩) • ψ`. -/
theorem unitaryEquiv_reflectGate {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (φ : Qubits n) :
    unitaryEquiv (reflectGate ψ hψ) φ = φ - (2 * inner ℂ ψ φ) • ψ := by
  ext y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, reflectGate_apply, WithLp.ofLp_sub,
    WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply']
  sum_ring [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    RCLike.star_def]

@[simp] theorem unitaryEquiv_reflectGate_self {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    unitaryEquiv (reflectGate ψ hψ) ψ = -ψ := by
  rw [unitaryEquiv_reflectGate, inner_self_eq_norm_sq_to_K, hψ]
  simp only [one_pow, RCLike.ofReal_one, mul_one, two_smul]
  abel

theorem unitaryEquiv_reflectGate_of_inner_eq_zero {n : ℕ} {ψ φ : Qubits n} (hψ : ‖ψ‖ = 1)
    (h : inner ℂ ψ φ = 0) :
    unitaryEquiv (reflectGate ψ hψ) φ = φ := by
  rw [unitaryEquiv_reflectGate, h, mul_zero, zero_smul, sub_zero]

theorem reflectGate_ne_one {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    reflectGate ψ hψ ≠ 1 := by
  intro heq
  have h1 : -ψ = ψ := by
    simpa only [unitaryEquiv_reflectGate_self, unitaryEquiv_one] using
      congrArg (fun G => unitaryEquiv G ψ) heq
  have hnorm : ‖(2 : ℂ) • ψ‖ = 0 := by
    rw [two_smul, show ψ + ψ = ψ + (-ψ) from congrArg (ψ + ·) h1.symm, add_neg_cancel, norm_zero]
  rw [norm_smul, hψ, mul_one] at hnorm
  norm_num at hnorm

/-! ### Boolean phase states and reflection oracles -/

/-- The uniform Boolean **phase state** `|ψ_f⟩ = 2^{-n/2} ∑_{x ∈ {0,1}^n} (-1)^{f(x)} |x⟩`
associated with `f : (Fin n → Bool) → Bool`. -/
@[expose] noncomputable def phaseState {n : ℕ} (f : (Fin n → Bool) → Bool) : Qubits n :=
  WithLp.toLp 2 fun x =>
    ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) * (if f x then (-1 : ℂ) else 1)

@[simp] theorem phaseState_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    (phaseState f).ofLp x =
      ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) * (if f x then (-1 : ℂ) else 1) :=
  rfl

/-- Every Boolean phase state is a unit vector. -/
theorem norm_phaseState {n : ℕ} (f : (Fin n → Bool) → Bool) : ‖phaseState f‖ = 1 := by
  have hsq : ‖phaseState f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (x : Fin n → Bool) : ‖(phaseState f).ofLp x‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
      rw [phaseState_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, inv_pow, Real.sq_sqrt (by positivity)]
      cases f x <;> simp
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (phaseState f)]

/-- Replace arity `n` of a unitary oracle `V` by the Householder reflection `reflectGate ψ hψ`. -/
@[expose] noncomputable def plantReflection (V : UnitaryOracle) (n : ℕ) (ψ : Qubits n)
    (hψ : ‖ψ‖ = 1) : UnitaryOracle :=
  fun k => if h : k = n then h ▸ reflectGate ψ hψ else V k

@[simp] theorem plantReflection_self (V : UnitaryOracle) (n : ℕ) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    plantReflection V n ψ hψ n = reflectGate ψ hψ := by
  simp [plantReflection]

theorem plantReflection_ne (V : UnitaryOracle) {n k : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (h : k ≠ n) : plantReflection V n ψ hψ k = V k := by
  simp [plantReflection, h]

/-- A unitary oracle is a **reflection oracle** when every arity is either the identity or a
Householder reflection about some unit state. -/
@[expose] def IsReflectionOracle (U : UnitaryOracle) : Prop :=
  ∀ n : ℕ, U n = 1 ∨ ∃ ψ : Qubits n, ∃ hψ : ‖ψ‖ = 1, U n = reflectGate ψ hψ

/-- The **marked-state unary language** of a unitary oracle: `1^n ∈ unitaryMarkedLanguage U`
iff `n ≥ 1` and `U n ≠ 1` [Aaronson and Kuperberg][AaronsonKuperberg2007], Section 3. -/
@[expose] def unitaryMarkedLanguage (U : UnitaryOracle) : Set (List Bool) :=
  {x | ∃ n : ℕ, 1 ≤ n ∧ x = List.replicate n true ∧ U n ≠ 1}

/-! ### Workspace-slice decomposition and query weight -/

/-- Slice of an `m`-qubit state `φ` on the `n` qubits selected by `A`, fixing the remaining qubits
to the basis string `r`. -/
@[expose] noncomputable def registerSlice {n m : ℕ} (A : Fin n ↪ Fin m) (φ : Qubits m)
    (r : {j // ¬∃ i, A i = j} → Bool) : Qubits n :=
  WithLp.toLp 2 fun x => φ.ofLp ((splitEquiv A).symm (x, r))

private theorem registerSlice_apply {n m : ℕ} (A : Fin n ↪ Fin m) (φ : Qubits m)
    (r : {j // ¬∃ i, A i = j} → Bool) (x : Fin n → Bool) :
    (registerSlice A φ r).ofLp x = φ.ofLp ((splitEquiv A).symm (x, r)) :=
  rfl

/-- Total squared norm of the workspace slices equals `‖φ‖²`. -/
theorem sum_norm_sq_registerSlice {n m : ℕ} (A : Fin n ↪ Fin m) (φ : Qubits m) :
    ∑ r : {j // ¬∃ i, A i = j} → Bool, ‖registerSlice A φ r‖ ^ 2 = ‖φ‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, registerSlice_apply]
  rw [← Fintype.sum_prod_type_right
    (f := fun p : (Fin n → Bool) × ({j // ¬∃ i, A i = j} → Bool) =>
      ‖φ.ofLp ((splitEquiv A).symm p)‖ ^ 2)]
  exact Fintype.sum_equiv (splitEquiv A).symm
    (fun p : (Fin n → Bool) × ({j // ¬∃ i, A i = j} → Bool) =>
      ‖φ.ofLp ((splitEquiv A).symm p)‖ ^ 2)
    (fun z : Fin m → Bool => ‖φ.ofLp z‖ ^ 2)
    (fun _ => rfl)

/-- Total squared overlap of a unit target state `ψ` with the `A`-register of `φ`, summed across
all orthogonal workspace slices `r`. -/
@[expose] noncomputable def queryWeight {n m : ℕ} (A : Fin n ↪ Fin m) (ψ : Qubits n)
    (φ : Qubits m) : ℝ :=
  ∑ r : {j // ¬∃ i, A i = j} → Bool, ‖inner ℂ ψ (registerSlice A φ r)‖ ^ 2

/-! ### Generic single-step unitary perturbation and BBBV hybrid bound -/

private theorem norm_place_controlledGate_sub_le {n m : ℕ}
    (A : Fin n ↪ Fin m) (c : Fin m)
    (A' : Fin (n + 1) ↪ Fin m) (h0 : A' 0 = c) (hsucc : ∀ i, A' i.succ = A i)
    (G : Gate n) (φ : Qubits m) :
    ‖unitaryEquiv (place A' (Gate.controlledGate G)) φ - φ‖ ≤
      ‖unitaryEquiv (place A G) φ - φ‖ := by
  have hsq :
      ‖unitaryEquiv (place A' (Gate.controlledGate G)) φ - φ‖ ^ 2 ≤
        ‖unitaryEquiv (place A G) φ - φ‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun z _ => ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply,
      eval_place_controlledGate_apply A c A' h0 hsucc G φ z]
    split_ifs
    · simp only [sub_self, norm_zero, zero_pow two_ne_zero]
      positivity
    · exact le_rfl
  nlinarith [norm_nonneg (unitaryEquiv (place A' (Gate.controlledGate G)) φ - φ),
    norm_nonneg (unitaryEquiv (place A G) φ - φ)]

/-- Single-step perturbation bound for any well-formed unitary-oracle query at arity `r`:
replacing `V r = 1` by an arbitrary unitary `U r` perturbs any state `φ` by at most
`‖(U_r[A] - I) φ‖`, whether the query is uncontrolled or controlled, forward or inverse. -/
private theorem norm_queryStep_sub_le_of_eq_one {m r : ℕ} {V U : UnitaryOracle}
    (hVr : V r = 1) (q : UnitaryOracleQueryCode) (hq : q.WellFormed m)
    (hlen : q.wires.length = r) (φ : Qubits m) :
    ‖(q.toPlacedGate U hq).eval φ - (q.toPlacedGate V hq).eval φ‖ ≤
      ‖unitaryEquiv
          (place ((Fin.castOrderIso hlen).symm.toEmbedding.trans (q.targetEmb hq)) (U r)) φ -
        φ‖ := by
  subst hlen
  have hcoreV : (bif q.inv then (V q.wires.length)⁻¹ else V q.wires.length) = 1 := by
    rw [hVr, inv_one, Bool.cond_self]
  rw [show (Fin.castOrderIso rfl).symm.toEmbedding.trans (q.targetEmb hq) = q.targetEmb hq by
    ext; rfl]
  have hdir (A : Fin q.wires.length ↪ Fin m) :
      ‖unitaryEquiv (place A (bif q.inv then (U q.wires.length)⁻¹ else U q.wires.length)) φ - φ‖ =
        ‖unitaryEquiv (place A (U q.wires.length)) φ - φ‖ := by
    cases q.inv
    · rfl
    · simp only [Bool.cond_true, map_inv]
      rw [← LinearIsometryEquiv.norm_map (unitaryEquiv (place A (U q.wires.length))), map_sub,
        ← unitaryEquiv_mul, mul_inv_cancel, unitaryEquiv_one, norm_sub_rev]
  rcases q with ⟨inv, _ | c, wires⟩
  · change ‖unitaryEquiv (place (UnitaryOracleQueryCode.targetEmb hq)
          (bif inv then (U wires.length)⁻¹ else U wires.length)) φ -
        unitaryEquiv (place (UnitaryOracleQueryCode.targetEmb hq)
          (bif inv then (V wires.length)⁻¹ else V wires.length)) φ‖ ≤ _
    rw [hcoreV, map_one, unitaryEquiv_one, hdir]
  · change ‖unitaryEquiv (place (UnitaryOracleQueryCode.controlledEmb hq rfl)
          (Gate.controlledGate (bif inv then (U wires.length)⁻¹ else U wires.length))) φ -
        unitaryEquiv (place (UnitaryOracleQueryCode.controlledEmb hq rfl)
          (Gate.controlledGate (bif inv then (V wires.length)⁻¹ else V wires.length))) φ‖ ≤ _
    rw [hcoreV, Gate.controlledGate_one, map_one, unitaryEquiv_one]
    exact (norm_place_controlledGate_sub_le (UnitaryOracleQueryCode.targetEmb hq)
      ⟨c, (hq.2.2 c rfl).1⟩ (UnitaryOracleQueryCode.controlledEmb hq rfl)
      (Fin.ext rfl) (fun _ => Fin.ext rfl) _ φ).trans_eq (hdir _)

private theorem exists_querySteps_cons_same {m r : ℕ} {V : UnitaryOracle}
    {g : UnitaryOracleGateCode} {gs : UnitaryOracleCircuit} {pg : PlacedGate m}
    (hcnt : UnitaryOracleCircuit.queryCountAt r (g :: gs) = UnitaryOracleCircuit.queryCountAt r gs)
    (hpgV : g.toPlacedGate? m V = some pg)
    (hpgU : ∀ U : UnitaryOracle, (∀ k, k ≠ r → U k = V k) → g.toPlacedGate? m U = some pg)
    {φ₀ : Qubits m}
    {A : Fin (UnitaryOracleCircuit.queryCountAt r gs) → (Fin r ↪ Fin m)}
    {φ : Fin (UnitaryOracleCircuit.queryCountAt r gs) → Qubits m}
    (hnorm : ∀ t, ‖φ t‖ = 1)
    (hbound : ∀ (U : UnitaryOracle), (∀ k, k ≠ r → U k = V k) →
      ‖(UnitaryOracleCircuit.toCircuit m U gs).eval (pg.eval φ₀) -
          (UnitaryOracleCircuit.toCircuit m V gs).eval (pg.eval φ₀)‖ ≤
        ∑ t : Fin (UnitaryOracleCircuit.queryCountAt r gs),
          ‖unitaryEquiv (place (A t) (U r)) (φ t) - φ t‖) :
    ∃ (A' : Fin (UnitaryOracleCircuit.queryCountAt r (g :: gs)) → (Fin r ↪ Fin m))
      (φ' : Fin (UnitaryOracleCircuit.queryCountAt r (g :: gs)) → Qubits m),
      (∀ t, ‖φ' t‖ = 1) ∧
      ∀ (U : UnitaryOracle), (∀ k, k ≠ r → U k = V k) →
        ‖(UnitaryOracleCircuit.toCircuit m U (g :: gs)).eval φ₀ -
            (UnitaryOracleCircuit.toCircuit m V (g :: gs)).eval φ₀‖ ≤
          ∑ t : Fin (UnitaryOracleCircuit.queryCountAt r (g :: gs)),
            ‖unitaryEquiv (place (A' t) (U r)) (φ' t) - φ' t‖ := by
  refine ⟨fun t => A (Fin.cast hcnt t), fun t => φ (Fin.cast hcnt t), fun t => hnorm _,
    fun U hUV => ?_⟩
  simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, hpgU U hUV, hpgV,
    Circuit.eval_cons]
  exact (hbound U hUV).trans_eq
    (Fintype.sum_equiv (Fin.castOrderIso hcnt).toEquiv _ _ fun _ => rfl).symm

/-- **Generic unitary BBBV hybrid telescope**: for any well-formed unitary-oracle circuit `codes`
on `m` qubits making `T = codes.queryCountAt r` queries at arity `r` against a base oracle `V`
with `V r = 1`, there exist `T` `U`-independent wire embeddings `A` and unit states `φ`
(constructed along the base `V`-trajectory in the proof) such that for every unitary oracle `U`
agreeing with `V` off arity `r`, `‖C^U φ₀ - C^V φ₀‖ ≤ ∑_t ‖(U_r[A_t] - I) φ_t‖`. -/
private theorem exists_querySteps_norm_eval_sub_le {m r : ℕ} {V : UnitaryOracle}
    (hVr : V r = 1) (codes : UnitaryOracleCircuit) (hcodes : ∀ g ∈ codes, g.WellFormed m)
    (φ₀ : Qubits m) (hφ₀ : ‖φ₀‖ = 1) :
    ∃ (A : Fin (UnitaryOracleCircuit.queryCountAt r codes) → (Fin r ↪ Fin m))
      (φ : Fin (UnitaryOracleCircuit.queryCountAt r codes) → Qubits m),
      (∀ t, ‖φ t‖ = 1) ∧
      ∀ (U : UnitaryOracle), (∀ k, k ≠ r → U k = V k) →
        ‖(UnitaryOracleCircuit.toCircuit m U codes).eval φ₀ -
            (UnitaryOracleCircuit.toCircuit m V codes).eval φ₀‖ ≤
          ∑ t : Fin (UnitaryOracleCircuit.queryCountAt r codes),
            ‖unitaryEquiv (place (A t) (U r)) (φ t) - φ t‖ := by
  induction codes generalizing φ₀ with
  | nil =>
    refine ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun _ _ => ?_⟩
    simp [UnitaryOracleCircuit.toCircuit, Finset.sum_nonneg]
  | cons g gs ih =>
    have hg : g.WellFormed m := hcodes g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.WellFormed m := fun g' hg' => hcodes g' (List.mem_cons_of_mem _ hg')
    cases g with
    | gate c =>
      have hcnt : UnitaryOracleCircuit.queryCountAt r (.gate c :: gs) =
          UnitaryOracleCircuit.queryCountAt r gs := by
        simp [UnitaryOracleCircuit.queryCountAt, UnitaryOracleGateCode.isQueryAt]
      obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp
        (PhaseGateCode.isSome_toPlacedGate?_iff.mpr hg)
      obtain ⟨A, φ, hnorm, hbound⟩ :=
        ih hgs (pg.eval φ₀) (by rw [LinearIsometryEquiv.norm_map, hφ₀])
      exact exists_querySteps_cons_same hcnt hpg (fun _ _ => hpg) hnorm hbound
    | query q =>
      have hq : q.WellFormed m := hg
      set pgV := q.toPlacedGate V hq
      obtain ⟨Arest, φrest, hnorm, hbound⟩ :=
        ih hgs (pgV.eval φ₀) (by rw [LinearIsometryEquiv.norm_map, hφ₀])
      by_cases hlen : q.wires.length = r
      · have hcnt : UnitaryOracleCircuit.queryCountAt r (.query q :: gs) =
            UnitaryOracleCircuit.queryCountAt r gs + 1 := by
          simp [UnitaryOracleCircuit.queryCountAt, UnitaryOracleGateCode.isQueryAt, hlen]
        let A₀ : Fin r ↪ Fin m :=
          (Fin.castOrderIso hlen).symm.toEmbedding.trans (q.targetEmb hq)
        let Aall : Fin (UnitaryOracleCircuit.queryCountAt r gs + 1) → _ := Fin.cases A₀ Arest
        let φall : Fin (UnitaryOracleCircuit.queryCountAt r gs + 1) → _ := Fin.cases φ₀ φrest
        refine ⟨fun t => Aall (Fin.cast hcnt t), fun t => φall (Fin.cast hcnt t),
          fun t => Fin.cases (motive := fun s => ‖φall s‖ = 1) hφ₀ hnorm (Fin.cast hcnt t),
          fun U hUV => ?_⟩
        have hcons (W : UnitaryOracle) :
            (UnitaryOracleCircuit.toCircuit m W (.query q :: gs)).eval φ₀ =
              (UnitaryOracleCircuit.toCircuit m W gs).eval ((q.toPlacedGate W hq).eval φ₀) := by
          simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
            UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hq, Circuit.eval_cons]
        dsimp only
        rw [hcons U, hcons V]
        have htri := norm_sub_le_norm_sub_add_norm_sub
          ((UnitaryOracleCircuit.toCircuit m U gs).eval ((q.toPlacedGate U hq).eval φ₀))
          ((UnitaryOracleCircuit.toCircuit m U gs).eval (pgV.eval φ₀))
          ((UnitaryOracleCircuit.toCircuit m V gs).eval (pgV.eval φ₀))
        rw [← map_sub, LinearIsometryEquiv.norm_map] at htri
        refine (htri.trans (add_le_add
          (norm_queryStep_sub_le_of_eq_one hVr q hq hlen φ₀) (hbound U hUV))).trans_eq ?_
        exact (Fin.sum_univ_succ
          (f := fun s => ‖unitaryEquiv (place (Aall s) (U r)) (φall s) - φall s‖)).symm.trans
          (Fintype.sum_equiv (Fin.castOrderIso hcnt).toEquiv _ _ fun _ => rfl).symm
      · have hcnt : UnitaryOracleCircuit.queryCountAt r (.query q :: gs) =
            UnitaryOracleCircuit.queryCountAt r gs := by
          simp [UnitaryOracleCircuit.queryCountAt, UnitaryOracleGateCode.isQueryAt, hlen]
        exact exists_querySteps_cons_same hcnt
          (by simp [UnitaryOracleGateCode.toPlacedGate?, hq, pgV])
          (fun U hUV => by
            simp only [UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hq, pgV,
              UnitaryOracleQueryCode.toPlacedGate, hUV _ hlen])
          hnorm hbound

/-- Intermediate unitary-circuit analogue adapting the hybrid argument of
[Bennett, Bernstein, Brassard and Vazirani][BBBV1997], Theorem 3.3: for any well-formed
unitary-oracle circuit `codes` on `m` qubits making `T = codes.queryCountAt r` queries at arity `r`
against a base oracle `V` with `V r = 1` and unit initial state `φ₀`, there exist `T` `U`- and
`S`-independent query wire embeddings `A` and unit states `φ` (constructed along the base
`V`-trajectory in the proof, without exposing the trajectory relation in the statement) such that
for every unitary oracle `U` agreeing with `V` off arity `r` and every measurement event `S`,
`(p_U(S) - p_V(S))² ≤ T ∑_{t : Fin T} ‖(U_r[A_t] - I) φ_t‖²`. -/
theorem exists_querySteps_sq_measureProb_sub_le {m r : ℕ} {V : UnitaryOracle}
    (hVr : V r = 1) (codes : UnitaryOracleCircuit) (hcodes : ∀ g ∈ codes, g.WellFormed m)
    (φ₀ : Qubits m) (hφ₀ : ‖φ₀‖ = 1) :
    ∃ (A : Fin (UnitaryOracleCircuit.queryCountAt r codes) → (Fin r ↪ Fin m))
      (φ : Fin (UnitaryOracleCircuit.queryCountAt r codes) → Qubits m),
      (∀ t, ‖φ t‖ = 1) ∧
      ∀ (U : UnitaryOracle), (∀ k, k ≠ r → U k = V k) →
        ∀ (S : Finset (Fin m → Bool)),
          (measureProb ((UnitaryOracleCircuit.toCircuit m U codes).eval φ₀) S -
              measureProb ((UnitaryOracleCircuit.toCircuit m V codes).eval φ₀) S) ^ 2 ≤
            (UnitaryOracleCircuit.queryCountAt r codes : ℝ) *
              ∑ t : Fin (UnitaryOracleCircuit.queryCountAt r codes),
                ‖unitaryEquiv (place (A t) (U r)) (φ t) - φ t‖ ^ 2 := by
  obtain ⟨A, φ, hnorm, hbound⟩ :=
    exists_querySteps_norm_eval_sub_le hVr codes hcodes φ₀ hφ₀
  refine ⟨A, φ, hnorm, fun U hUV S => ?_⟩
  have hle := (abs_measureProb_sub_le_norm_sub
    (by rw [LinearIsometryEquiv.norm_map, hφ₀])
    (by rw [LinearIsometryEquiv.norm_map, hφ₀]) S).trans (hbound U hUV)
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := (univ : Finset (Fin (UnitaryOracleCircuit.queryCountAt r codes))))
    (f := fun t => ‖unitaryEquiv (place (A t) (U r)) (φ t) - φ t‖)
  simp only [card_univ, Fintype.card_fin] at hcs
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans hcs

/-! ### Slice-reflection perturbation and planted-reflection specialization -/

/-- Any `W`-qubit unitary `G` whose diagonal `At`-slice blocks act as `reflectGate ψ hψ` when
`P r` holds and as the identity otherwise (forcing off-block entries to vanish by unitarity)
satisfies `‖G φ - φ‖² ≤ 4 * queryWeight At ψ φ`. -/
theorem norm_sq_sub_le_of_slice_reflect {n W : ℕ} (At : Fin n ↪ Fin W)
    (G : Gate W) (P : ({j // ¬∃ i, At i = j} → Bool) → Prop) [DecidablePred P]
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (φ : Qubits W)
    (hdiag : ∀ (z z' : Fin n → Bool) (r : {j // ¬∃ i, At i = j} → Bool),
      (G : Matrix _ _ ℂ) ((splitEquiv At).symm (z, r)) ((splitEquiv At).symm (z', r)) =
        if P r then (reflectGate ψ hψ : Matrix _ _ ℂ) z z' else if z = z' then 1 else 0) :
    ‖unitaryEquiv G φ - φ‖ ^ 2 ≤ 4 * queryWeight At ψ φ := by
  have hrow_sq {k : ℕ} (M : Gate k) (u : Fin k → Bool) :
      ∑ v : Fin k → Bool, ‖(M : Matrix _ _ ℂ) u v‖ ^ 2 = 1 := by
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp M.property) u) u
    simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq,
      RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    exact_mod_cast h1
  have hoff (z z' : Fin n → Bool) (r r' : {j // ¬∃ i, At i = j} → Bool) (hrr' : r ≠ r') :
      (G : Matrix _ _ ℂ) ((splitEquiv At).symm (z, r)) ((splitEquiv At).symm (z', r')) = 0 := by
    let f s := ∑ w : Fin n → Bool,
      ‖(G : Matrix _ _ ℂ) ((splitEquiv At).symm (z, r)) ((splitEquiv At).symm (w, s))‖ ^ 2
    have htot : ∑ s, f s = 1 := by
      dsimp only [f]
      rw [← Fintype.sum_prod_type_right
        (f := fun p : (Fin n → Bool) × ({j // ¬∃ i, At i = j} → Bool) =>
          ‖(G : Matrix _ _ ℂ) ((splitEquiv At).symm (z, r)) ((splitEquiv At).symm p)‖ ^ 2)]
      exact (Fintype.sum_equiv (splitEquiv At).symm _ _ fun _ => rfl).trans (hrow_sq G _)
    have hfr : f r = 1 := by
      simp only [f, hdiag]
      split_ifs
      · exact hrow_sq (reflectGate ψ hψ) z
      · simpa only [Submonoid.coe_one, Matrix.one_apply] using hrow_sq (1 : Gate n) z
    have hle1 : ‖(G : Matrix _ _ ℂ) ((splitEquiv At).symm (z, r))
        ((splitEquiv At).symm (z', r'))‖ ^ 2 ≤ f r' :=
      Finset.single_le_sum (f := fun w => ‖(G : Matrix _ _ ℂ)
        ((splitEquiv At).symm (z, r)) ((splitEquiv At).symm (w, r'))‖ ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ z')
    have hle2 : f r' ≤ ∑ s ∈ univ.erase r, f s :=
      Finset.single_le_sum (f := f) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_erase.mpr ⟨hrr'.symm, mem_univ r'⟩)
    have herase : f r + ∑ s ∈ univ.erase r, f s = 1 := by
      rw [Finset.add_sum_erase _ _ (mem_univ r), htot]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((G : Matrix _ _ ℂ)
      ((splitEquiv At).symm (z, r)) ((splitEquiv At).symm (z', r')))])
  have hpoint (z : Fin n → Bool) (r : {j // ¬∃ i, At i = j} → Bool) :
      ((unitaryEquiv G φ - φ).ofLp ((splitEquiv At).symm (z, r))) =
        if P r then -(2 * inner ℂ ψ (registerSlice At φ r)) * ψ.ofLp z else 0 := by
    rw [WithLp.ofLp_sub, Pi.sub_apply, unitaryEquiv_apply, mulVec, dotProduct,
      ← Fintype.sum_equiv (splitEquiv At).symm
        (fun p => (G : Matrix _ _ ℂ) ((splitEquiv At).symm (z, r)) ((splitEquiv At).symm p) *
          φ.ofLp ((splitEquiv At).symm p)) _ (fun _ => rfl),
      Fintype.sum_prod_type]
    have hsum :
        ∑ z' : Fin n → Bool, ∑ r' : {j // ¬∃ i, At i = j} → Bool,
            (G : Matrix _ _ ℂ) ((splitEquiv At).symm (z, r)) ((splitEquiv At).symm (z', r')) *
              φ.ofLp ((splitEquiv At).symm (z', r')) =
          ∑ z' : Fin n → Bool,
            (if P r then (reflectGate ψ hψ : Matrix _ _ ℂ) z z' else if z = z' then 1 else 0) *
              (registerSlice At φ r).ofLp z' :=
      Finset.sum_congr rfl fun z' _ => by
        rw [Finset.sum_eq_single r (fun r' _ hr' => by rw [hoff z z' r r' hr'.symm, zero_mul])
          (by simp), hdiag z z' r]
        rfl
    rw [hsum]
    split_ifs with hP
    · have hact := congrArg (fun v : Qubits n => v.ofLp z)
        (unitaryEquiv_reflectGate ψ hψ (registerSlice At φ r))
      simp only [unitaryEquiv_apply, mulVec, dotProduct, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hact
      rw [hact, registerSlice_apply]
      ring
    · rw [Finset.sum_eq_single z (fun z' _ hz' => by simp [Ne.symm hz']) (by simp)]
      simp [registerSlice_apply]
  rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_equiv (splitEquiv At).symm
    (fun p => ‖(unitaryEquiv G φ - φ).ofLp ((splitEquiv At).symm p)‖ ^ 2) _ (fun _ => rfl),
    Fintype.sum_prod_type_right, queryWeight, Finset.mul_sum]
  simp_rw [hpoint]
  refine Finset.sum_le_sum fun r _ => ?_
  split_ifs
  · have hsum_sq :
        ∑ z : Fin n → Bool, ‖-(2 * inner ℂ ψ (registerSlice At φ r)) * ψ.ofLp z‖ ^ 2 =
          (4 * ‖inner ℂ ψ (registerSlice At φ r)‖ ^ 2) * ∑ z : Fin n → Bool, ‖ψ.ofLp z‖ ^ 2 := by
      sum_ring [norm_mul, norm_neg, Complex.norm_ofNat, mul_pow]
    rw [hsum_sq, ← EuclideanSpace.norm_sq_eq, hψ, one_pow, mul_one]
  · simp

private theorem norm_place_reflectGate_sub_sq_le {n m : ℕ} (A : Fin n ↪ Fin m) (ψ : Qubits n)
    (hψ : ‖ψ‖ = 1) (φ : Qubits m) :
    ‖unitaryEquiv (place A (reflectGate ψ hψ)) φ - φ‖ ^ 2 ≤ 4 * queryWeight A ψ φ := by
  refine norm_sq_sub_le_of_slice_reflect A (place A (reflectGate ψ hψ)) (fun _ => True) ψ hψ φ
    fun z z' r => ?_
  have hagree : ∀ j, (¬∃ i, A i = j) →
      (splitEquiv A).symm (z, r) j = (splitEquiv A).symm (z', r) j := fun j hj => by
    rw [splitEquiv_symm_apply_of_not A z r j hj, splitEquiv_symm_apply_of_not A z' r j hj]
  have hcomp1 : (splitEquiv A).symm (z, r) ∘ A = z :=
    funext fun i => splitEquiv_symm_apply_wire A z r i
  have hcomp2 : (splitEquiv A).symm (z', r) ∘ A = z' :=
    funext fun i => splitEquiv_symm_apply_wire A z' r i
  rw [place_apply, ite_eq_left hagree, hcomp1, hcomp2, ite_true]

/-- **Squared acceptance-probability BBBV hybrid bound**: for any well-formed unitary-oracle
circuit on `m` qubits making `T = codes.queryCountAt n` queries at arity `n`, there exist `T`
`ψ`-independent wire embeddings `A` and unit states `φ` (constructed along the base
`V`-trajectory in the proof) such that for every unit `ψ : Qubits n`,
`(p_{U} - p_{V})² ≤ 4 T ∑_{t : Fin T} queryWeight (A t) ψ (φ t)`. -/
theorem exists_querySteps_sq_acceptProb_plantReflection_sub_le {m n : ℕ} {V : UnitaryOracle}
    (hVn : V n = 1) (codes : UnitaryOracleCircuit) (hcodes : ∀ g ∈ codes, g.WellFormed m)
    (φ₀ : Qubits m) (hφ₀ : ‖φ₀‖ = 1) :
    ∃ (A : Fin (UnitaryOracleCircuit.queryCountAt n codes) → (Fin n ↪ Fin m))
      (φ : Fin (UnitaryOracleCircuit.queryCountAt n codes) → Qubits m),
      (∀ t, ‖φ t‖ = 1) ∧
      ∀ (ψ : Qubits n) (hψ : ‖ψ‖ = 1),
        (measureProb
            ((UnitaryOracleCircuit.toCircuit m (plantReflection V n ψ hψ) codes).eval φ₀)
            (accepting m) -
          measureProb ((UnitaryOracleCircuit.toCircuit m V codes).eval φ₀) (accepting m)) ^ 2 ≤
          4 * (UnitaryOracleCircuit.queryCountAt n codes : ℝ) *
            ∑ t : Fin (UnitaryOracleCircuit.queryCountAt n codes),
              queryWeight (A t) ψ (φ t) := by
  obtain ⟨A, φ, hnorm, hbound⟩ :=
    exists_querySteps_sq_measureProb_sub_le hVn codes hcodes φ₀ hφ₀
  refine ⟨A, φ, hnorm, fun ψ hψ => ?_⟩
  refine (hbound (plantReflection V n ψ hψ) (fun _ hk => plantReflection_ne V ψ hψ hk)
    (accepting m)).trans ?_
  rw [mul_comm (4 : ℝ), mul_assoc]
  gcongr
  rw [Finset.mul_sum]
  gcongr with t
  rw [plantReflection_self]
  exact norm_place_reflectGate_sub_sq_le (A t) ψ hψ (φ t)

/-! ### 1-query Hadamard-test phase-kickback gadget -/

/-- The 1-query **Hadamard-test phase-kickback gadget** `[H(ctrl), Λ_{ctrl}(U[wires]), H(ctrl)]`:
applies Hadamard to ancilla `ctrl`, a forward controlled query to `U wires.length` on target
`wires` controlled by `ctrl`, and Hadamard to `ctrl`. -/
@[expose] def hadamardTestCodes (ctrl : ℕ) (wires : List ℕ) : UnitaryOracleCircuit :=
  [ .gate ⟨false, ⟨true, ctrl, []⟩⟩,
    .query ⟨false, some ctrl, wires⟩,
    .gate ⟨false, ⟨true, ctrl, []⟩⟩ ]

/-- Every instruction in `hadamardTestCodes ctrl wires` is well formed on `W` qubits whenever the
underlying controlled query is well formed on `W` qubits. -/
theorem wellFormed_hadamardTestCodes {W ctrl : ℕ} {wires : List ℕ}
    (hq : (UnitaryOracleQueryCode.mk false (some ctrl) wires).WellFormed W) :
    ∀ g ∈ hadamardTestCodes ctrl wires, g.WellFormed W := by
  intro g hg
  simp only [hadamardTestCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨(hq.2.2 ctrl rfl).1, rfl⟩
  · exact hq
  · exact ⟨(hq.2.2 ctrl rfl).1, rfl⟩

private theorem eval_hadamard_embedState_update {n W : ℕ} (e : Fin n ↪ Fin W) (k : Fin W)
    (hk : ∀ i, e i ≠ k) (s : Fin W → Bool) (ψ : Qubits n) :
    (Circuit.ofCodes W [⟨true, k.val, []⟩]).eval (embedState e s ψ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • embedState e (Function.update s k false) ψ +
      (if s k then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        embedState e (Function.update s k true) ψ := by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp
    ((GateCode.isSome_toPlacedGate?_iff (m := W) (g := ⟨true, k.val, []⟩)).mpr ⟨k.isLt, rfl⟩)
  have hC : Circuit.ofCodes W [⟨true, k.val, []⟩] = [g] := by simp [Circuit.ofCodes, hg]
  rw [hC, embedState_eq_sum, embedState_eq_sum, embedState_eq_sum, map_sum, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, Circuit.eval_cons, Circuit.eval_nil,
    GateCode.eval_toPlacedGate_hadamard_ket hg k.isLt, Fintype.sum_bool,
    glue_of_not _ _ _ hk, glue_update_of_not e _ _ hk, glue_update_of_not e _ _ hk, add_comm]
  cases s k <;> simp [smul_add, smul_comm (ψ.ofLp z)]

private theorem eval_place_controlledGate_embedState {n r W : ℕ} (e : Fin n ↪ Fin W)
    (A : Fin r ↪ Fin W) (k : Fin W) (hk : ∀ i, e i ≠ k) (hkA : ∀ i, A i ≠ k)
    (A' : Fin (r + 1) ↪ Fin W) (h0 : A' 0 = k) (hsucc : ∀ i, A' i.succ = A i)
    (G : Gate r) (s : Fin W → Bool) (ψ : Qubits n) :
    unitaryEquiv (place A' (Gate.controlledGate G)) (embedState e s ψ) =
      if s k = false then embedState e s ψ else unitaryEquiv (place A G) (embedState e s ψ) := by
  have hzero_emb (z : Fin W → Bool) (hne : z k ≠ s k) : (embedState e s ψ).ofLp z = 0 := by
    rw [embedState_apply, ite_eq_right]
    exact fun h => hne (h k hk)
  have hzero_place (z : Fin W → Bool) (hne : z k ≠ s k) :
      (unitaryEquiv (place A G) (embedState e s ψ)).ofLp z = 0 := by
    rw [unitaryEquiv_apply, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hwk : w k = s k
    · rw [place_apply, ite_eq_right, zero_mul]
      exact fun hall => hne ((hall k fun ⟨i, hi⟩ => hkA i hi).trans hwk)
    · rw [hzero_emb w hwk, mul_zero]
  ext z
  rw [eval_place_controlledGate_apply A k A' h0 hsucc G (embedState e s ψ) z]
  cases hsk : s k <;> cases hzk : z k <;> simp [hzero_emb, hzero_place, hsk, hzk]

/-- **1-Query Hadamard-test phase-kickback evaluation**: running
`hadamardTestCodes k.val wires` on an embedded state `embedState e s ψ` whose control qubit
`k` is disjoint from `e` and initialized to `false` routes `(ψ + ψ') / 2` to the `k = false`
branch and `(ψ - ψ') / 2` to the `k = true` branch whenever the uncontrolled oracle query
`U r` on wires `A` matching `wires` maps `embedState e s ψ` to `embedState e s ψ'`. -/
theorem eval_hadamardTestCodes_embedState {n r W : ℕ} (U : UnitaryOracle)
    (e : Fin n ↪ Fin W) (k : Fin W) (hk : ∀ i, e i ≠ k)
    (wires : List ℕ)
    (hq : (UnitaryOracleQueryCode.mk false (some k.val) wires).WellFormed W)
    (A : Fin r ↪ Fin W) (hlen : wires.length = r)
    (hA : ∀ i : Fin r, (A i : ℕ) = wires[i.val]'(i.isLt.trans_eq hlen.symm))
    (s : Fin W → Bool) (hsk : s k = false) (ψ ψ' : Qubits n)
    (hact : unitaryEquiv (place A (U r)) (embedState e s ψ) = embedState e s ψ') :
    (UnitaryOracleCircuit.toCircuit W U (hadamardTestCodes k.val wires)).eval
        (embedState e s ψ) =
      embedState e s (((2 : ℂ)⁻¹) • (ψ + ψ')) +
      embedState e (Function.update s k true) (((2 : ℂ)⁻¹) • (ψ - ψ')) := by
  subst hlen
  have hAeq : A = UnitaryOracleQueryCode.targetEmb hq :=
    Function.Embedding.ext fun i => Fin.ext (hA i)
  subst hAeq
  set A0 := UnitaryOracleQueryCode.targetEmb hq
  set A' := UnitaryOracleQueryCode.controlledEmb hq rfl
  have hkA : ∀ i, A0 i ≠ k := fun i hi =>
    (hq.2.2 k.val rfl).2 (congrArg Fin.val hi ▸ List.getElem_mem i.isLt)
  let pgX : PlacedGate W := ⟨1, Gate.not, ⟨![k], fun i j _ => Subsingleton.elim i j⟩⟩
  let pgU : PlacedGate W := ⟨wires.length, U wires.length, A0⟩
  have hpgX : GateCode.toPlacedGate? W ⟨false, k.val, []⟩ = some pgX := by
    simp only [GateCode.toPlacedGate?, dite_eq_left k.isLt, pgX]
  have hX (φ : Qubits n) :
      pgX.eval (embedState e s φ) = embedState e (Function.update s k true) φ := by
    rw [embedState_eq_sum, embedState_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, GateCode.eval_toPlacedGate_ket hpgX k.isLt, List.all_nil,
      glue_of_not _ _ _ hk, hsk, Bool.false_xor, glue_update_of_not e _ _ hk]
  have hact_t :
      unitaryEquiv (place A0 (U wires.length)) (embedState e (Function.update s k true) ψ) =
        embedState e (Function.update s k true) ψ' := by
    have hcomm : pgU.matrix * pgX.matrix = pgX.matrix * pgU.matrix :=
      PlacedGate.matrix_comm_of_disjoint fun i j => by rw [Subsingleton.elim j 0]; exact hkA i
    rw [← hX ψ, ← hX ψ']
    change pgU.eval (pgX.eval (embedState e s ψ)) = pgX.eval (embedState e s ψ')
    rw [PlacedGate.eval, PlacedGate.eval, ← unitaryEquiv_mul, hcomm, unitaryEquiv_mul]
    exact congrArg pgX.eval hact
  have hQ (v : Qubits W) :
      (UnitaryOracleCircuit.toCircuit W U [.query ⟨false, some k.val, wires⟩]).eval v =
        unitaryEquiv (place A' (Gate.controlledGate (U wires.length))) v := by
    simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hq, Circuit.eval_cons, Circuit.eval_nil]
    rfl
  have ha2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  have hsf : Function.update s k false = s := Function.update_eq_self_iff.mpr hsk.symm
  rw [show hadamardTestCodes k.val wires =
        ([⟨true, k.val, []⟩].map (fun g => UnitaryOracleGateCode.gate ⟨false, g⟩) ++
          [.query ⟨false, some k.val, wires⟩]) ++
          [⟨true, k.val, []⟩].map (fun g => UnitaryOracleGateCode.gate ⟨false, g⟩) from rfl,
    UnitaryOracleCircuit.toCircuit_append, UnitaryOracleCircuit.toCircuit_append,
    Circuit.eval_append, Circuit.eval_append,
    UnitaryOracleCircuit.toCircuit_map_gateCode W U [⟨true, k.val, []⟩], hQ,
    eval_hadamard_embedState_update e k hk s ψ, hsk, hsf, ite_eq_right (by decide),
    map_add, map_smul, map_smul,
    eval_place_controlledGate_embedState e A0 k hk hkA A' (Fin.ext rfl) (fun _ => Fin.ext rfl),
    eval_place_controlledGate_embedState e A0 k hk hkA A' (Fin.ext rfl) (fun _ => Fin.ext rfl),
    hsk, Function.update_self, ite_eq_left rfl, ite_eq_right (by decide), hact_t,
    map_add, map_smul, map_smul,
    eval_hadamard_embedState_update e k hk s ψ,
    eval_hadamard_embedState_update e k hk (Function.update s k true) ψ']
  simp only [hsk, Function.update_self, Function.update_idem, hsf, Bool.false_eq_true, ↓reduceIte,
    smul_add, neg_smul, smul_neg, smul_smul, ha2, map_smul, map_add, map_sub, smul_sub]
  abel

end Cslib.Quantum
