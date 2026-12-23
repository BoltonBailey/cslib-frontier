/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Compressed
public import CslibFrontier.Crypto.Quantum.QROM.CompressedOracleLocal

/-!
# Multi-Slot Purified Oracle Register, Recording Lemma, and Joint Oracle Operators

This module lifts the single-slot compression involution `localDecomp` to the multi-slot purified
database register `OracleDB ι Y = (ι → Option Y)`, defines the full decompression unitary
`decompAll`, proves Zhandry's multi-slot Recording Lemma (`norm_mismatch_decompAll_le`), and
defines the joint operators `liftAdv`, `stdJointOracle`, `compJointOracle`, `liftResp`, and
`compJointPhaseOracle` on `JointState ι Y W`.

## Main definitions

* `Cslib.Crypto.QROM.OracleDB`, `Cslib.Crypto.QROM.dbSupport`: purified database type `ι → Option Y`
  and its active (non-`none`) support.
* `Cslib.Crypto.QROM.JointState`: joint adversary and purified-oracle Hilbert space.
* `Cslib.Crypto.QROM.decompSlot`, `Cslib.Crypto.QROM.decompList`, `Cslib.Crypto.QROM.decompAll`,
  `Cslib.Crypto.QROM.decompRest`: slot-lifted and full-database decompression unitaries.
* `Cslib.Crypto.QROM.liftLeftIso`, `Cslib.Crypto.QROM.liftAdv`,
  `Cslib.Crypto.QROM.stdJointOracle`, `Cslib.Crypto.QROM.compJointOracle`,
  `Cslib.Crypto.QROM.liftResp`, `Cslib.Crypto.QROM.compJointPhaseOracle`: lifted adversary/response
  operators and the purified standard, compressed, and Fourier-basis phase oracles.

## Main results

* `Cslib.Crypto.QROM.card_dbSupport_update_le`, `Cslib.Crypto.QROM.card_dbSupport_update_gt`:
  updating one database slot changes `|dbSupport D|` by at most `1`.
* `Cslib.Crypto.QROM.projOutcomes_snd_liftLeftIso_comm`, `Cslib.Crypto.QROM.norm_fixedSndKet`:
  second-register projection commutation with `liftLeftIso` and fixed-register product ket norms.
* `Cslib.Crypto.QROM.decompAll_eq_FAllD`: canonical bridge identifying `decompAll` with
  `Cslib.Quantum.CompressedOracle.FAllD`.
* `Cslib.Crypto.QROM.decompAll_involutive`,
  `Cslib.Crypto.QROM.decompAll_eq_decompRest_comp_decompSlot`,
  `Cslib.Crypto.QROM.decompAll_comm_projAdv`: involutivity, single-slot factorization, and
  adversary-register projection commutation of `decompAll`.
* `Cslib.Crypto.QROM.decompList_comm_projOutcomes`: predicates invariant under updating slots in `l`
  commute with `decompList l`.
* `Cslib.Crypto.QROM.norm_projOutcomes_involutive_dual_le`,
  `Cslib.Crypto.QROM.norm_sq_projOutcomes_fst_eq`:
  involutive-unitary projection duality and single-fiber projection norm identity.
* `Cslib.Crypto.QROM.norm_proj_eq_some_decompSlot_le`:
  self-adjoint dual single-slot Recording Lemma for slot-independent targets.
* `Cslib.Crypto.QROM.norm_mismatch_decompAll_le`: Zhandry's multi-slot Recording Lemma
  `‖P_{D (slotOf a) ≠ some (valOf a)} (decompAll φ)‖ ≤ √(2 / |Y|) * ‖φ‖`.
* `Cslib.Crypto.QROM.liftAdv_decompAll_comm`, `Cslib.Crypto.QROM.liftResp_decompAll_comm`:
  adversary and response-register isometries commute with `decompAll`.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
* [K.-M. Chung, S. Fehr, Y.-H. Huang, T.-N. Liao, *On the Compressed-Oracle Technique, and
  Post-Quantum Security of Proofs of Sequential Work*][CFHL2021], EUROCRYPT 2021 (full version
  `arXiv:2010.11658v4`: Section 4.1 (`Comp = ⊗_x Comp_x`), PDF p. 9; Section 4.2, Lemma 4.1
  and Corollary 4.2, PDF p. 10; Section 4.3 (`cO = Comp ∘ O ∘ Comp†`), PDF p. 11).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum
open scoped BigOperators Kronecker

/-! ### Multi-Slot Purified Oracle Register (`JointState`, `decompAll`, `compJointOracle`) -/

section MultiSlotDB

variable {ι Y : Type*} [Fintype ι]

/-- Purified database type `ι → Option Y` (`none` = unqueried, `some y` = recorded value `y`),
definitionally equal to `Cslib.Quantum.CompressedOracle.Database (fun _ : ι => Y)`. -/
abbrev OracleDB (ι Y : Type*) := ι → Option Y

/-- Active support of a compressed database `D`: inputs `x : ι` with `D x ≠ none`. -/
@[expose] def dbSupport (D : OracleDB ι Y) : Finset ι :=
  univ.filter fun x => D x ≠ none

/-- The empty database has empty active support. -/
theorem dbSupport_empty : dbSupport (fun _ : ι => (none : Option Y)) = ∅ := by
  simp [dbSupport]

/-- Updating a single database slot increases `|dbSupport D|` by at most `1`. -/
theorem card_dbSupport_update_le [DecidableEq ι] (D : OracleDB ι Y) (x : ι) (d : Option Y) :
    (dbSupport (Function.update D x d)).card ≤ (dbSupport D).card + 1 :=
  Cslib.Quantum.CompressedOracle.dbSize_le_of_eq_off fun _ hy => Function.update_of_ne hy d D

/-- Updating a single database slot lowers `|dbSupport D|` by at most `1`. -/
theorem card_dbSupport_update_gt [DecidableEq ι] {D : OracleDB ι Y} {t : ℕ}
    (x : ι) (d : Option Y) (h : (dbSupport D).card > t + 1) :
    (dbSupport (Function.update D x d)).card > t := by
  have hle := card_dbSupport_update_le (Function.update D x d) x (D x)
  rw [Function.update_idem, Function.update_eq_self] at hle
  omega

end MultiSlotDB

private noncomputable def fiberLift {α : Type*} {β : α → Type*} {γ : Type*}
    [Fintype α] [∀ a, Fintype (β a)] [Fintype γ]
    (e : γ ≃ Σ a : α, β a)
    (F : ∀ a : α, EuclideanSpace ℂ (β a) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (β a)) :
    EuclideanSpace ℂ γ ≃ₗᵢ[ℂ] EuclideanSpace ℂ γ :=
  let reidx := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let curry := LinearIsometryEquiv.piLpCurry ℂ 2 (fun a => fun _ : β a => ℂ)
  reidx.trans (curry.trans ((LinearIsometryEquiv.piLpCongrRight 2 F).trans
    (curry.symm.trans reidx.symm)))

private theorem fiberLift_apply {α : Type*} {β : α → Type*} {γ : Type*}
    [Fintype α] [∀ a, Fintype (β a)] [Fintype γ]
    (e : γ ≃ Σ a : α, β a)
    (F : ∀ a : α, EuclideanSpace ℂ (β a) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (β a))
    (ψ : EuclideanSpace ℂ γ) (c : γ) :
    (fiberLift e F ψ).ofLp c =
      (F (e c).1 (WithLp.toLp 2 fun b => ψ.ofLp (e.symm ⟨(e c).1, b⟩))).ofLp (e c).2 := by
  simp only [fiberLift, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, LinearIsometryEquiv.piLpCurry_symm_apply,
    LinearIsometryEquiv.piLpCongrRight_apply, LinearIsometryEquiv.piLpCurry_apply]
  rfl

private theorem linearMap_ofLp_eq_sum {α β F : Type*} [Fintype α] [DecidableEq α]
    [FunLike F (EuclideanSpace ℂ α) (EuclideanSpace ℂ β)]
    [LinearMapClass F ℂ (EuclideanSpace ℂ α) (EuclideanSpace ℂ β)]
    (T : F) (f : α → ℂ) (b : β) :
    (T (WithLp.toLp 2 f)).ofLp b = ∑ a : α, f a * (T (ket a)).ofLp b := by
  conv_lhs => rw [← sum_smul_ket (WithLp.toLp 2 f), map_sum]
  simp [Finset.sum_apply]

private theorem piSplitAt_symm_self {ι Y : Type*} [DecidableEq ι] (x : ι)
    (d : Option Y) (Drest : {j : ι // j ≠ x} → Option Y) :
    (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, Drest) x = d := by
  simp only [Equiv.piSplitAt_symm_apply, ↓reduceDIte]

private theorem update_piSplitAt_symm {ι Y : Type*} [DecidableEq ι] (x : ι)
    (d d' : Option Y) (Drest : {j : ι // j ≠ x} → Option Y) :
    Function.update ((Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, Drest)) x d' =
      (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d', Drest) := by
  funext j
  by_cases h : j = x <;> simp [Equiv.piSplitAt_symm_apply, h]

private theorem piSplitAt_symm_of_eq {ι Y : Type*} [DecidableEq ι] (x : ι)
    (D : OracleDB ι Y) (d : Option Y) :
    (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, fun j : {j : ι // j ≠ x} => D j.val) =
      Function.update D x d := by
  funext j
  by_cases h : j = x <;> simp [Equiv.piSplitAt_symm_apply, h]

section MultiSlotLift

variable {ι Y W : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W]

/-- Joint adversary + purified-oracle state space. -/
abbrev JointState (ι Y W : Type*) := EuclideanSpace ℂ ((ι × Y × W) × OracleDB ι Y)

private def slotFiberEquiv (x : ι) :
    ((ι × Y × W) × OracleDB ι Y) ≃
      Σ _ : (ι × Y × W) × ({j : ι // j ≠ x} → Option Y), Option Y where
  toFun p := ⟨(p.1, fun j => p.2 j.val), p.2 x⟩
  invFun q := (q.1.1, (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (q.2, q.1.2))
  left_inv p := Prod.ext rfl (by
    dsimp only
    rw [piSplitAt_symm_of_eq, Function.update_eq_self])
  right_inv q := Sigma.ext
    (Prod.ext rfl (funext fun j => by
      simp only [Equiv.piSplitAt_symm_apply, j.property, ↓reduceDIte]))
    (heq_of_eq (piSplitAt_symm_self x q.2 q.1.2))

private noncomputable def liftSlot (x : ι)
    (U : EuclideanSpace ℂ (Option Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option Y)) :
    JointState ι Y W ≃ₗᵢ[ℂ] JointState ι Y W :=
  fiberLift (slotFiberEquiv x) (fun _ => U)

private theorem liftSlot_apply (x : ι)
    (U : EuclideanSpace ℂ (Option Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option Y))
    (ψ : JointState ι Y W) (a : ι × Y × W) (D : OracleDB ι Y) :
    (liftSlot x U ψ).ofLp (a, D) =
      (U (WithLp.toLp 2 fun d : Option Y => ψ.ofLp (a, Function.update D x d))).ofLp (D x) := by
  simp only [liftSlot, fiberLift_apply, slotFiberEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    piSplitAt_symm_of_eq]

private theorem liftSlot_comm {x₁ x₂ : ι} (hne : x₁ ≠ x₂)
    (U₁ U₂ : EuclideanSpace ℂ (Option Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option Y))
    (ψ : JointState ι Y W) :
    liftSlot x₁ U₁ (liftSlot x₂ U₂ ψ) = liftSlot x₂ U₂ (liftSlot x₁ U₁ ψ) := by
  classical
  ext ⟨a, D⟩
  simp only [liftSlot_apply, linearMap_ofLp_eq_sum, Function.update_of_ne hne,
    Function.update_of_ne hne.symm, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun d₂ _ => sum_congr rfl fun d₁ _ => by
    rw [Function.update_comm hne d₁ d₂ D, mul_comm ((U₂ (ket d₂)).ofLp _)]

end MultiSlotLift

/-- Involutive-unitary duality for projection norms: if `U` is a linear isometry equivalence with
`∀ ξ, U (U ξ) = ξ` and every vector supported on `P` maps under `U` to
`‖projOutcomes (fun p => ¬ P p) (U ξ)‖ ≤ c * ‖ξ‖` (`0 ≤ c`), then every vector `ψ` vanishing on
`P` satisfies `‖projOutcomes P (U ψ)‖ ≤ c * ‖ψ‖`. -/
theorem norm_projOutcomes_involutive_dual_le {κ : Type*} [Fintype κ]
    (U : EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ) (hinv : ∀ ξ, U (U ξ) = ξ)
    (P : κ → Prop) [DecidablePred P] {c : ℝ} (hc : 0 ≤ c)
    (hdual : ∀ ξ : EuclideanSpace ℂ κ, (∀ p, ¬ P p → ξ.ofLp p = 0) →
      ‖projOutcomes (fun p => ¬ P p) (U ξ)‖ ≤ c * ‖ξ‖)
    (ψ : EuclideanSpace ℂ κ) (hψ : ∀ p, P p → ψ.ofLp p = 0) :
    ‖projOutcomes P (U ψ)‖ ≤ c * ‖ψ‖ := by
  set ξ := projOutcomes P (U ψ)
  have hψ' : projOutcomes (fun p => ¬ P p) ψ = ψ :=
    PiLp.ext fun p => by by_cases hP : P p <;> simp [hP, hψ]
  have hinner : inner ℂ ξ ξ = inner ℂ (projOutcomes (fun p => ¬ P p) (U ξ)) ψ := by
    rw [show inner ℂ (projOutcomes (fun p => ¬ P p) (U ξ)) ψ = inner ℂ (U ξ) ψ by
        rw [← inner_projOutcomes_right, hψ'], ← U.inner_map_map (U ξ) ψ, hinv]
    dsimp only [ξ]
    rw [inner_projOutcomes_right, projOutcomes_idem]
  have hsq : ‖ξ‖ ^ 2 ≤ (c * ‖ξ‖) * ‖ψ‖ := by
    rw [show ‖ξ‖ ^ 2 = ‖inner ℂ (projOutcomes (fun p => ¬ P p) (U ξ)) ψ‖ by
      simpa [inner_self_eq_norm_sq_to_K] using congrArg norm hinner]
    exact (norm_inner_le_norm (𝕜 := ℂ) _ ψ).trans
      (mul_le_mul_of_nonneg_right (hdual ξ fun p hnot => by simp [ξ, hnot]) (norm_nonneg ψ))
  nlinarith [mul_nonneg hc (norm_nonneg ψ)]

/-- Squared norm of a product-space projection restricted to a single first-coordinate fiber
`p.1 = a` equals the fiber sum over the second coordinate. -/
theorem norm_sq_projOutcomes_fst_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (P : β → Prop) [DecidablePred P] (a : α) (φ : EuclideanSpace ℂ (α × β)) :
    ‖projOutcomes (fun p : α × β => p.1 = a ∧ P p.2) φ‖ ^ 2 =
      ∑ b : β, if P b then ‖φ.ofLp (a, b)‖ ^ 2 else 0 := by
  rw [norm_projOutcomes_sq, measureProb, sum_filter, Fintype.sum_prod_type,
    sum_eq_single a (fun _ _ ha' => by simp [ha']) (by simp)]
  simp

section MultiSlotDecomp

variable {ι Y W : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
  [Fintype W] [Nonempty Y]

/-- Single-slot decompression unitary on slot `x : ι` of `JointState`. -/
noncomputable def decompSlot (x : ι) : JointState ι Y W ≃ₗᵢ[ℂ] JointState ι Y W :=
  liftSlot x (localDecomp Y)

/-- Coordinate evaluation of `decompSlot x ψ`. -/
@[simp] theorem decompSlot_apply (x : ι) (ψ : JointState ι Y W) (a : ι × Y × W) (D : OracleDB ι Y) :
    (decompSlot x ψ).ofLp (a, D) =
      (localDecomp Y (WithLp.toLp 2 fun d : Option Y => ψ.ofLp (a, Function.update D x d))).ofLp
        (D x) :=
  liftSlot_apply x (localDecomp Y) ψ a D

private theorem decompSlot_eq_onRegister [DecidableEq W] (x : ι) (ψ : JointState ι Y W) :
    decompSlot x ψ =
      (Cslib.Quantum.TableRegister.onRegister (D := ι × Y × W) (W := fun _ : ι => Option Y)
        x (Cslib.Quantum.CompressedOracle.F Y)).toEuclideanLin ψ := by
  ext ⟨a, D⟩
  rw [decompSlot_apply, ← Cslib.Quantum.CompressedOracle.F_toEuclideanLin,
    Cslib.Quantum.TableRegister.onRegister, Matrix.ofLp_toLpLin, Matrix.ofLp_toLpLin,
    Cslib.ForMathlib.Matrix.one_kronecker_mulVec_apply, Cslib.Quantum.TableRegister.tableOp_mulVec]
  rfl

private theorem decompSlot_involutive (x : ι) (ψ : JointState ι Y W) :
    decompSlot x (decompSlot x ψ) = ψ := by
  ext ⟨a, D⟩
  simp only [decompSlot_apply, Function.update_self, Function.update_idem, WithLp.toLp_ofLp,
    localDecomp_involutive, Function.update_eq_self]

/-- `decompSlot`s on any two slots commute. -/
theorem decompSlot_comm (x₁ x₂ : ι) (ψ : JointState ι Y W) :
    decompSlot x₁ (decompSlot x₂ ψ) = decompSlot x₂ (decompSlot x₁ ψ) := by
  rcases eq_or_ne x₁ x₂ with rfl | h
  exacts [rfl, liftSlot_comm h (localDecomp Y) (localDecomp Y) ψ]

/-- Product of `decompSlot` over a list of indices `l : List ι`. -/
noncomputable def decompList : List ι → (JointState ι Y W ≃ₗᵢ[ℂ] JointState ι Y W)
  | [] => LinearIsometryEquiv.refl ℂ _
  | x :: xs => (decompSlot x).trans (decompList xs)

/-- Evaluation of `decompList` on the empty list. -/
@[simp] theorem decompList_nil (ψ : JointState ι Y W) :
    decompList ([] : List ι) ψ = ψ := by
  rfl

/-- Evaluation of `decompList` on a cons list. -/
theorem decompList_cons (x : ι) (xs : List ι) (ψ : JointState ι Y W) :
    decompList (x :: xs) ψ = decompList xs (decompSlot x ψ) := by
  rfl

/-- `decompList` commutes with `decompSlot`. -/
theorem decompList_decompSlot_comm (l : List ι) (x : ι) (ψ : JointState ι Y W) :
    decompList l (decompSlot x ψ) = decompSlot x (decompList l ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons z zs ih => simp only [decompList_cons, decompSlot_comm z x, ih]

/-- `decompList` is invariant under list permutations. -/
theorem decompList_perm {l₁ l₂ : List ι} (h : l₁.Perm l₂) :
    decompList (ι := ι) (Y := Y) (W := W) l₁ = decompList l₂ := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [decompList, ih]
  | swap _ _ _ =>
    exact LinearIsometryEquiv.ext fun ψ => by simp only [decompList_cons, decompSlot_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `decompList l` is involutive. -/
theorem decompList_involutive (l : List ι) (ψ : JointState ι Y W) :
    decompList l (decompList l ψ) = ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons x xs ih =>
    simp only [decompList_cons, decompList_decompSlot_comm xs x, ih, decompSlot_involutive]

/-- Full database decompression unitary `⨂_{x : ι} localDecomp_x` transforming the empty database
`|fun _ => none⟩` into the uniform superposition over all random oracles `H : ι → Y`. -/
noncomputable def decompAll : JointState ι Y W ≃ₗᵢ[ℂ] JointState ι Y W :=
  decompList (univ : Finset ι).toList

/-- Unfolding lemma expressing `decompAll` as `decompList (univ : Finset ι).toList`. -/
theorem decompAll_eq_decompList (ψ : JointState ι Y W) :
    decompAll ψ = decompList (univ : Finset ι).toList ψ := by
  rfl

private theorem decompList_eq_prodOp [DecidableEq W] (l : List ι) (hnd : l.Nodup)
    (ψ : JointState ι Y W) :
    decompList l ψ =
      ((1 : Matrix (ι × Y × W) (ι × Y × W) ℂ) ⊗ₖ
        Cslib.Quantum.PurifiedOracle.prodOp (V := fun _ : ι => Option Y) fun x =>
          if x ∈ l then Cslib.Quantum.CompressedOracle.F Y else 1).toEuclideanLin ψ := by
  induction l generalizing ψ with
  | nil =>
    simp [Cslib.Quantum.PurifiedOracle.prodOp_one]
  | cons x xs ih =>
    obtain ⟨hxs, hnd_xs⟩ := List.nodup_cons.mp hnd
    rw [decompList_cons, ih hnd_xs, decompSlot_eq_onRegister,
      Cslib.Quantum.TableRegister.onRegister, ← Cslib.Quantum.toEuclideanLin_mul_apply,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Cslib.Quantum.PurifiedOracle.tableOp_eq_prodOp,
      Cslib.Quantum.PurifiedOracle.prodOp_mul]
    congr 4
    funext y
    by_cases hy : y = x <;> simp [hy, hxs]

/-- `decompAll` agrees with the matrix operator `CompressedOracle.FAllD` from
`Cslib.Quantum.CompressedOracle`. -/
theorem decompAll_eq_FAllD [DecidableEq W] (ψ : JointState ι Y W) :
    decompAll ψ =
      (Cslib.Quantum.CompressedOracle.FAllD (ι × Y × W) (fun _ : ι => Y)).toEuclideanLin ψ := by
  rw [decompAll_eq_decompList, decompList_eq_prodOp _ (Finset.nodup_toList _)]
  simp only [Finset.mem_toList, Finset.mem_univ, ↓reduceIte]
  rfl

/-- `decompAll` is involutive. -/
@[simp] theorem decompAll_involutive (ψ : JointState ι Y W) :
    decompAll (decompAll ψ) = ψ :=
  decompList_involutive _ ψ

/-- Product of `decompSlot` on all slots other than `x`. -/
noncomputable def decompRest (x : ι) : JointState ι Y W ≃ₗᵢ[ℂ] JointState ι Y W :=
  decompList ((univ : Finset ι).erase x).toList

/-- Unfolding lemma expressing `decompRest x` as `decompList ((univ : Finset ι).erase x).toList`. -/
theorem decompRest_eq_decompList (x : ι) (ψ : JointState ι Y W) :
    decompRest x ψ = decompList ((univ : Finset ι).erase x).toList ψ := by
  rfl

/-- Factor `decompAll` as `decompSlot x` followed by `decompRest x`. -/
theorem decompAll_eq_decompRest_comp_decompSlot (x : ι) (ψ : JointState ι Y W) :
    decompAll ψ = decompRest x (decompSlot x ψ) := by
  have hperm : (univ : Finset ι).toList.Perm (x :: ((univ : Finset ι).erase x).toList) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr fun y => by
      by_cases hy : y = x <;> simp [hy]
    simp [Finset.nodup_toList]
  rw [decompAll, decompList_perm hperm, decompList_cons, decompRest]

/-- Factor `decompAll` as `decompRest x` followed by `decompSlot x`. -/
theorem decompAll_eq_decompSlot_comp_decompRest (x : ι) (ψ : JointState ι Y W) :
    decompAll ψ = decompSlot x (decompRest x ψ) := by
  rw [decompAll_eq_decompRest_comp_decompSlot x, decompRest, decompList_decompSlot_comm]

/-- `decompList` preserves pointwise agreement on a fixed adversary state `a`. -/
theorem decompList_eq_of_eq_on_adv (l : List ι) {ψ₁ ψ₂ : JointState ι Y W} {a : ι × Y × W}
    (heq : ∀ D, ψ₁.ofLp (a, D) = ψ₂.ofLp (a, D)) (D : OracleDB ι Y) :
    (decompList l ψ₁).ofLp (a, D) = (decompList l ψ₂).ofLp (a, D) := by
  induction l generalizing ψ₁ ψ₂ with
  | nil => exact heq D
  | cons z zs ih =>
    simp only [decompList_cons]
    exact ih fun D' => by simp only [decompSlot_apply, heq]

/-- `decompAll` preserves pointwise agreement on a fixed adversary state `a`. -/
theorem decompAll_eq_of_eq_on_adv {ψ₁ ψ₂ : JointState ι Y W} {a : ι × Y × W}
    (heq : ∀ D, ψ₁.ofLp (a, D) = ψ₂.ofLp (a, D)) (D : OracleDB ι Y) :
    (decompAll ψ₁).ofLp (a, D) = (decompAll ψ₂).ofLp (a, D) :=
  decompList_eq_of_eq_on_adv _ heq D

/-- `decompList l` commutes with `projOutcomes P` whenever `P` is invariant under updating slots
in `l`. -/
theorem decompList_comm_projOutcomes (l : List ι) (P : (ι × Y × W) × OracleDB ι Y → Prop)
    [DecidablePred P] (hinv : ∀ z ∈ l, ∀ a D d, P (a, Function.update D z d) ↔ P (a, D))
    (ψ : JointState ι Y W) :
    projOutcomes P (decompList l ψ) = decompList l (projOutcomes P ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons z zs ih =>
    simp only [decompList_cons]
    rw [ih fun w hw => hinv w (List.mem_cons_of_mem z hw)]
    congr 1
    ext ⟨a, D⟩
    have hz := hinv z (List.mem_cons_self ..) a D
    by_cases hP : P (a, D)
    · simp [hP, hz]
    · simp [hP, show ∀ d, ¬ P (a, Function.update D z d) from fun d h => hP ((hz d).mp h),
        show (WithLp.toLp 2 fun _ : Option Y => (0 : ℂ)) = 0 from rfl]

/-- `decompAll` commutes with projecting purely on the adversary register `a`. -/
theorem decompAll_comm_projAdv (P : ι × Y × W → Prop) [DecidablePred P] (ψ : JointState ι Y W) :
    projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => P p.1) (decompAll ψ) =
      decompAll (projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => P p.1) ψ) :=
  decompList_comm_projOutcomes _ _ (fun _ _ _ _ _ => Iff.rfl) ψ

private theorem norm_sq_mismatch_decompSlot_fiber_le
    (x : ι) (y : Y) (a : ι × Y × W) (φ : JointState ι Y W)
    (Drest : {j : ι // j ≠ x} → Option Y)
    (hmatch : ∀ d : Option Y, d ≠ some y →
      φ.ofLp (a, (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, Drest)) = 0) :
    (∑ d : Option Y,
        if (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, Drest) x ≠ some y then
          ‖(decompSlot x φ).ofLp
            (a, (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, Drest))‖ ^ 2
        else 0) ≤
      2 / (Fintype.card Y : ℝ) *
        ∑ d : Option Y,
          ‖φ.ofLp (a, (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, Drest))‖ ^ 2 := by
  let toD d := (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, Drest)
  have hslice d : (decompSlot x φ).ofLp (a, toD d) =
      φ.ofLp (a, toD (some y)) * (localDecomp Y (ket (some y))).ofLp d := by
    rw [decompSlot_apply,
      show (WithLp.toLp 2 fun d' => φ.ofLp (a, Function.update (toD d) x d')) =
          φ.ofLp (a, toD (some y)) • ket (some y) from
        PiLp.ext fun d' => by
          by_cases hd' : d' = some y <;> simp [toD, update_piSplitAt_symm, hd', hmatch],
      show toD d x = d from piSplitAt_symm_self x d Drest, map_smul]
    rfl
  have hsum_rhs : ∑ d, ‖φ.ofLp (a, toD d)‖ ^ 2 = ‖φ.ofLp (a, toD (some y))‖ ^ 2 :=
    sum_eq_single (some y) (fun d _ hdy => by simp [toD, hmatch d hdy]) (by simp)
  simpa only [norm_projOutcomes_sq, measureProb, sum_filter, sum_mul, ite_mul, zero_mul, hsum_rhs,
    toD, piSplitAt_symm_self, hslice, norm_mul, mul_pow,
    mul_comm (‖φ.ofLp (a, toD (some y))‖ ^ 2)] using
    mul_le_mul_of_nonneg_right (norm_sq_projOutcomes_ne_localDecomp_ket_some Y y)
      (sq_nonneg ‖φ.ofLp (a, toD (some y))‖)

/-- Single-slot Recording Lemma: if `tgt` is independent of slot `x` and `φ` is supported on
`∃ y, D x = some y ∧ tgt (a, D) = some y`, then `decompSlot x φ` puts norm at most
`√(2 / |Y|) * ‖φ‖` outside that event. -/
private theorem norm_mismatch_decompSlot_le (x : ι)
    (tgt : (ι × Y × W) × OracleDB ι Y → Option Y)
    (htgt : ∀ a D d, tgt (a, Function.update D x d) = tgt (a, D))
    (φ : JointState ι Y W)
    (hsupp : ∀ a D, (¬ ∃ y : Y, D x = some y ∧ tgt (a, D) = some y) → φ.ofLp (a, D) = 0) :
    ‖projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y =>
        ¬ ∃ y : Y, p.2 x = some y ∧ tgt p = some y) (decompSlot x φ)‖ ≤
      Real.sqrt (2 / (Fintype.card Y : ℝ)) * ‖φ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_projOutcomes_sq, measureProb, sum_filter,
    Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type (f := fun p : (ι × Y × W) × OracleDB ι Y => ‖φ.ofLp p‖ ^ 2), mul_sum]
  refine sum_le_sum fun a _ => ?_
  simp_rw [← (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm.sum_comp, Fintype.sum_prod_type_right]
  rw [mul_sum]
  refine sum_le_sum fun Drest _ => ?_
  let toD d : OracleDB ι Y := (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, Drest)
  have htgt_d d : tgt (a, toD d) = tgt (a, toD none) := by
    simpa only [toD, update_piSplitAt_symm] using htgt a (toD none) d
  cases hval : tgt (a, toD none) with
  | none =>
    have h0 d : (decompSlot x φ).ofLp (a, toD d) = 0 := by
      simp [toD, update_piSplitAt_symm,
        show ∀ d', φ.ofLp (a, toD d') = 0 from fun d' =>
          hsupp a (toD d') fun ⟨_, _, h⟩ => by simp [htgt_d, hval] at h,
        show (WithLp.toLp 2 fun _ : Option Y => (0 : ℂ)) = 0 from rfl]
    simp only [toD, h0, norm_zero, zero_pow two_ne_zero, ite_self, sum_const_zero]
    positivity
  | some y =>
    simp only [show ∀ d, tgt (a, (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, Drest)) =
        some y from fun d => (htgt_d d).trans hval, Option.some.injEq, eq_comm (a := y),
      exists_eq_right]
    exact norm_sq_mismatch_decompSlot_fiber_le x y a φ Drest fun d hd =>
      hsupp a (toD d) fun ⟨y', h1, h2⟩ => by
        rw [htgt_d, hval, Option.some.injEq] at h2
        exact hd (by simpa [toD, piSplitAt_symm_self, h2] using h1)

/-- **Dual Single-slot Recording Lemma**: if `tgt` is independent of slot `x` and `ψ` vanishes on
`∃ y, D x = some y ∧ tgt (a, D) = some y`, then `decompSlot x ψ` puts norm at most
`√(2 / |Y|) * ‖ψ‖` onto that event. -/
theorem norm_proj_eq_some_decompSlot_le (x : ι)
    (tgt : (ι × Y × W) × OracleDB ι Y → Option Y)
    (htgt : ∀ a D d, tgt (a, Function.update D x d) = tgt (a, D))
    (ψ : JointState ι Y W)
    (hvanish : ∀ a D y, D x = some y → tgt (a, D) = some y → ψ.ofLp (a, D) = 0) :
    ‖projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y =>
        ∃ y : Y, p.2 x = some y ∧ tgt p = some y) (decompSlot x ψ)‖ ≤
      Real.sqrt (2 / (Fintype.card Y : ℝ)) * ‖ψ‖ :=
  norm_projOutcomes_involutive_dual_le (decompSlot x) (decompSlot_involutive x)
    (fun p => ∃ y : Y, p.2 x = some y ∧ tgt p = some y) (Real.sqrt_nonneg _)
    (fun ξ hξ => norm_mismatch_decompSlot_le x tgt htgt ξ fun a D hnot => hξ (a, D) hnot)
    ψ fun ⟨a, D⟩ ⟨y, h1, h2⟩ => hvanish a D y h1 h2

private theorem norm_sq_mismatch_decompAll_at_le [DecidableEq W]
    (x : ι) (y : Y) (a : ι × Y × W) (φ : JointState ι Y W)
    (hmatch : ∀ D : OracleDB ι Y, D x ≠ some y → φ.ofLp (a, D) = 0) :
    ‖projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => p.1 = a ∧ p.2 x ≠ some y)
        (decompAll φ)‖ ^ 2 ≤
      (2 / (Fintype.card Y : ℝ)) * ∑ D : OracleDB ι Y, ‖φ.ofLp (a, D)‖ ^ 2 := by
  rw [decompAll_eq_decompRest_comp_decompSlot x, decompRest_eq_decompList,
    decompList_comm_projOutcomes _ _ (fun z hz _ _ _ => by
      simp [Function.update_of_ne (show x ≠ z from fun h => by simp [h] at hz)]),
    LinearIsometryEquiv.norm_map,
    norm_sq_projOutcomes_fst_eq (fun D : OracleDB ι Y => D x ≠ some y)]
  simp_rw [← (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm.sum_comp, Fintype.sum_prod_type_right]
  rw [mul_sum]
  exact sum_le_sum fun Drest _ =>
    norm_sq_mismatch_decompSlot_fiber_le x y a φ Drest fun d hd =>
      hmatch _ (by rwa [piSplitAt_symm_self])

/-- **Zhandry's Recording Lemma (`norm_mismatch_decompAll_le`)**:
If `φ : JointState ι Y W` is supported on basis states `(a, D)` where
`D (slotOf a) = some (valOf a)`, then applying `decompAll` produces a mismatch
`D (slotOf a) ≠ some (valOf a)` with norm at most `√(2 / |Y|) * ‖φ‖`. -/
theorem norm_mismatch_decompAll_le
    (slotOf : (ι × Y × W) → ι) (valOf : (ι × Y × W) → Y)
    (φ : JointState ι Y W)
    (hmatch : ∀ a D, D (slotOf a) ≠ some (valOf a) → φ.ofLp (a, D) = 0) :
    ‖projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => p.2 (slotOf p.1) ≠ some (valOf p.1))
        (decompAll φ)‖ ≤
      Real.sqrt (2 / (Fintype.card Y : ℝ)) * ‖φ‖ := by
  classical
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_projOutcomes_sq, measureProb, sum_filter,
    Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type (f := fun p : (ι × Y × W) × OracleDB ι Y => ‖φ.ofLp p‖ ^ 2), mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← norm_sq_projOutcomes_fst_eq (fun D : OracleDB ι Y => D (slotOf a) ≠ some (valOf a))]
  exact norm_sq_mismatch_decompAll_at_le (slotOf a) (valOf a) a φ (hmatch a)

end MultiSlotDecomp

/-! ### Purified standard oracle, compressed oracle, and lifted register operators -/

section ProductLift

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Lift a linear isometry `U` on the left register `α` to `EuclideanSpace ℂ (α × β)` (acting as
the identity on the right register `β`). -/
noncomputable def liftLeftIso (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (α × β) →ₗᵢ[ℂ] EuclideanSpace ℂ (α × β) where
  toFun ψ := WithLp.toLp 2 fun (a, b) =>
    (U (WithLp.toLp 2 fun a' => ψ.ofLp (a', b))).ofLp a
  map_add' ψ₁ ψ₂ := by
    ext ⟨a, b⟩
    have hadd : (WithLp.toLp 2 fun a' => (ψ₁ + ψ₂).ofLp (a', b)) =
        (WithLp.toLp 2 fun a' => ψ₁.ofLp (a', b)) + (WithLp.toLp 2 fun a' => ψ₂.ofLp (a', b)) :=
      rfl
    change (U _).ofLp a = _
    rw [hadd, map_add]
    rfl
  map_smul' c ψ := by
    ext ⟨a, b⟩
    have hsmul : (WithLp.toLp 2 fun a' => (c • ψ).ofLp (a', b)) =
        c • (WithLp.toLp 2 fun a' => ψ.ofLp (a', b)) :=
      rfl
    change (U _).ofLp a = _
    rw [hsmul, map_smul]
    rfl
  norm_map' ψ := by
    have hsq :
        ‖(WithLp.toLp 2 fun p : α × β =>
            (U (WithLp.toLp 2 fun a' => ψ.ofLp (a', p.2))).ofLp p.1 :
          EuclideanSpace ℂ (α × β))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type_right (f := fun p : α × β => _),
        Fintype.sum_prod_type_right (f := fun p : α × β => _)]
      refine sum_congr rfl fun b _ => ?_
      have h := congrArg (· ^ 2) (U.norm_map (WithLp.toLp 2 fun a' => ψ.ofLp (a', b)))
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
      exact h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate evaluation of `liftLeftIso U ψ`. -/
@[simp] theorem liftLeftIso_apply (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (ψ : EuclideanSpace ℂ (α × β)) (a : α) (b : β) :
    (liftLeftIso U ψ).ofLp (a, b) = (U (WithLp.toLp 2 fun a' => ψ.ofLp (a', b))).ofLp a := by
  rfl

/-- Projecting on the right register `β` commutes with lifting a left-register isometry. -/
theorem projOutcomes_snd_liftLeftIso_comm (P : β → Prop) [DecidablePred P]
    (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ (α × β)) :
    projOutcomes (fun p : α × β => P p.2) (liftLeftIso U ψ) =
      liftLeftIso U (projOutcomes (fun p : α × β => P p.2) ψ) := by
  ext ⟨a, b⟩
  by_cases hP : P b
  · simp [hP]
  · simp [hP, show (WithLp.toLp 2 fun _ : α => (0 : ℂ)) = 0 from rfl]

/-- Norm of a product state `|init⟩ ⊗ |b₀⟩` supported on a single right-register basis state `b₀`
equals `‖init‖`. -/
theorem norm_fixedSndKet [DecidableEq β] (init : EuclideanSpace ℂ α) (b₀ : β) :
    ‖(WithLp.toLp 2 fun p : α × β => if p.2 = b₀ then init.ofLp p.1 else 0 :
      EuclideanSpace ℂ (α × β))‖ = ‖init‖ := by
  rw [show (WithLp.toLp 2 fun p : α × β => if p.2 = b₀ then init.ofLp p.1 else 0 :
      EuclideanSpace ℂ (α × β)) = prodState init (ket b₀) from
    PiLp.ext fun ⟨a, b⟩ => by simp [prodState_apply, mul_ite], norm_prodState, norm_ket, mul_one]

end ProductLift

section MultiSlotLiftAdvResp

variable {ι Y W : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W]

/-- Lift an adversary isometry `U : ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W` to `JointState`
(acting as identity on the oracle database register `D`). -/
@[expose] noncomputable def liftAdv (U : ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W) :
    JointState ι Y W →ₗᵢ[ℂ] JointState ι Y W :=
  liftLeftIso U

/-- Coordinate evaluation of `liftAdv U ψ`. -/
@[simp] theorem liftAdv_apply (U : ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W)
    (ψ : JointState ι Y W) (a : ι × Y × W) (D : OracleDB ι Y) :
    (liftAdv U ψ).ofLp (a, D) = (U (WithLp.toLp 2 fun a' => ψ.ofLp (a', D))).ofLp a := by
  rfl

private def respFiberEquiv :
    ((ι × Y × W) × OracleDB ι Y) ≃ Σ _ : ι × W × OracleDB ι Y, Y where
  toFun p := ⟨(p.1.1, p.1.2.2, p.2), p.1.2.1⟩
  invFun q := ((q.1.1, q.2, q.1.2.1), q.1.2.2)
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl

/-- Lift a response-register unitary `F` on `ℂ^Y` to act on the `Y` register of `JointState`. -/
noncomputable def liftResp (F : EuclideanSpace ℂ Y ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y) :
    JointState ι Y W ≃ₗᵢ[ℂ] JointState ι Y W :=
  fiberLift respFiberEquiv (fun _ => F)

/-- Coordinate evaluation of `liftResp F ψ`. -/
@[simp] theorem liftResp_apply (F : EuclideanSpace ℂ Y ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y)
    (ψ : JointState ι Y W) (x : ι) (y : Y) (w : W) (D : OracleDB ι Y) :
    (liftResp F ψ).ofLp ((x, y, w), D) =
      (F (WithLp.toLp 2 fun y' : Y => ψ.ofLp ((x, y', w), D))).ofLp y := by
  exact fiberLift_apply respFiberEquiv (fun _ => F) ψ ((x, y, w), D)

private def valRespEquiv : (ι × Y × W) ≃ Σ _ : ι × W, Y where
  toFun p := ⟨(p.1, p.2.2), p.2.1⟩
  invFun q := (q.1.1, q.2, q.1.2)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

private noncomputable def liftValResp (F : EuclideanSpace ℂ Y ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y) :
    ValueState ι Y W ≃ₗᵢ[ℂ] ValueState ι Y W :=
  fiberLift valRespEquiv (fun _ => F)

/-- `liftResp F` acts as `liftAdv` of the response-register unitary on `ValueState`. -/
theorem liftResp_eq_liftAdv_exists (F : EuclideanSpace ℂ Y ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y) :
    ∃ U : ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W, ∀ ψ, liftResp F ψ = liftAdv U ψ := by
  refine ⟨(liftValResp F).toLinearIsometry, fun ψ => ?_⟩
  ext ⟨⟨x, y, w⟩, D⟩
  rw [liftResp_apply, liftAdv_apply]
  exact (fiberLift_apply valRespEquiv (fun _ => F)
    (WithLp.toLp 2 fun a' => ψ.ofLp (a', D)) (x, y, w)).symm

end MultiSlotLiftAdvResp

section MultiSlotOperators

variable {ι Y W : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W]

private theorem liftAdv_eq_onDevice [DecidableEq Y] [DecidableEq W]
    (U : ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W) (ψ : JointState ι Y W) :
    liftAdv U ψ =
      (Cslib.Quantum.TableRegister.onDevice (W := fun _ : ι => Option Y)
        (Matrix.toEuclideanLin.symm U.toLinearMap)).toEuclideanLin ψ := by
  ext ⟨a, D⟩
  simpa only [liftAdv_apply, Cslib.Quantum.TableRegister.slice,
    Cslib.Quantum.TableRegister.slice_apply, LinearEquiv.apply_symm_apply,
    LinearIsometry.coe_toLinearMap] using (congrArg (fun v => v.ofLp a)
    (Cslib.Quantum.TableRegister.slice_onDevice (W := fun _ : ι => Option Y)
      (Matrix.toEuclideanLin.symm U.toLinearMap) ψ D)).symm

private theorem liftAdv_decompSlot_comm [DecidableEq Y] [Nonempty Y]
    (U : ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W) (x : ι) (ψ : JointState ι Y W) :
    liftAdv U (decompSlot x ψ) = decompSlot x (liftAdv U ψ) := by
  classical
  rw [liftAdv_eq_onDevice, decompSlot_eq_onRegister, decompSlot_eq_onRegister,
    liftAdv_eq_onDevice, ← Cslib.Quantum.toEuclideanLin_mul_apply,
    ← Cslib.Quantum.toEuclideanLin_mul_apply]
  exact congrArg (fun M => M.toEuclideanLin ψ)
    (Cslib.Quantum.TableRegister.onRegister_commute_onDevice (W := fun _ : ι => Option Y)
      x (Cslib.Quantum.CompressedOracle.F Y) _).eq.symm

private theorem liftAdv_decompList_comm [DecidableEq Y] [Nonempty Y]
    (U : ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W) (l : List ι) (ψ : JointState ι Y W) :
    liftAdv U (decompList l ψ) = decompList l (liftAdv U ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons _ _ ih => simp only [decompList_cons, ih, liftAdv_decompSlot_comm]

/-- `liftAdv U` commutes with `decompAll`. -/
theorem liftAdv_decompAll_comm [DecidableEq Y] [Nonempty Y]
    (U : ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W) (ψ : JointState ι Y W) :
    liftAdv U (decompAll ψ) = decompAll (liftAdv U ψ) :=
  liftAdv_decompList_comm U _ ψ

/-- `liftResp F` commutes with `decompList l`. -/
theorem liftResp_decompList_comm [DecidableEq Y] [Nonempty Y]
    (F : EuclideanSpace ℂ Y ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y) (l : List ι) (ψ : JointState ι Y W) :
    liftResp F (decompList l ψ) = decompList l (liftResp F ψ) := by
  obtain ⟨U, hU⟩ := liftResp_eq_liftAdv_exists (ι := ι) (W := W) F
  rw [hU, hU, liftAdv_decompList_comm]

/-- `liftResp F` commutes with `decompAll`. -/
theorem liftResp_decompAll_comm [DecidableEq Y] [Nonempty Y]
    (F : EuclideanSpace ℂ Y ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y) (ψ : JointState ι Y W) :
    liftResp F (decompAll ψ) = decompAll (liftResp F ψ) :=
  liftResp_decompList_comm F _ ψ

/-- `liftResp F` commutes with `decompSlot z`. -/
theorem liftResp_decompSlot_comm [DecidableEq Y] [Nonempty Y]
    (F : EuclideanSpace ℂ Y ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y) (z : ι) (ψ : JointState ι Y W) :
    liftResp F (decompSlot z ψ) = decompSlot z (liftResp F ψ) := by
  obtain ⟨U, hU⟩ := liftResp_eq_liftAdv_exists (ι := ι) (W := W) F
  rw [hU, hU, liftAdv_decompSlot_comm]

private def stdJointEquiv [AddCommGroup Y] :
    ((ι × Y × W) × OracleDB ι Y) ≃ ((ι × Y × W) × OracleDB ι Y) where
  toFun p :=
    let ((x, y, w), D) := p
    match D x with
    | none => ((x, y, w), D)
    | some h => ((x, y + h, w), D)
  invFun p :=
    let ((x, y, w), D) := p
    match D x with
    | none => ((x, y, w), D)
    | some h => ((x, y - h, w), D)
  left_inv := fun ⟨⟨x, y, w⟩, D⟩ => by
    cases hD : D x with
    | none => simp only [hD]
    | some h => simp only [hD, add_sub_cancel_right]
  right_inv := fun ⟨⟨x, y, w⟩, D⟩ => by
    cases hD : D x with
    | none => simp only [hD]
    | some h => simp only [hD, sub_add_cancel]

/-- Purified standard additive oracle `stdJointOracle`:
`|x, y, w, D⟩ ↦ |x, y + h, w, D⟩` when `D x = some h`, and identity when `D x = none`. -/
noncomputable def stdJointOracle [AddCommGroup Y] : JointState ι Y W ≃ₗᵢ[ℂ] JointState ι Y W :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ stdJointEquiv

/-- Coordinate evaluation of `stdJointOracle` when `D x = none`. -/
@[simp] theorem stdJointOracle_apply_none [AddCommGroup Y] (ψ : JointState ι Y W)
    (x : ι) (y : Y) (w : W) (D : OracleDB ι Y) (hD : D x = none) :
    (stdJointOracle ψ).ofLp ((x, y, w), D) = ψ.ofLp ((x, y, w), D) := by
  simp [stdJointOracle, stdJointEquiv, hD]

/-- Coordinate evaluation of `stdJointOracle` when `D x = some h`. -/
@[simp] theorem stdJointOracle_apply_some [AddCommGroup Y] (ψ : JointState ι Y W)
    (x : ι) (y : Y) (w : W) (D : OracleDB ι Y) {h : Y} (hD : D x = some h) :
    (stdJointOracle ψ).ofLp ((x, y, w), D) = ψ.ofLp ((x, y - h, w), D) := by
  simp [stdJointOracle, stdJointEquiv, hD]

/-- **Zhandry's Compressed Standard Oracle**: `decompAll ∘ stdJointOracle ∘ decompAll`. -/
noncomputable def compJointOracle [DecidableEq Y] [AddCommGroup Y] :
    JointState ι Y W ≃ₗᵢ[ℂ] JointState ι Y W :=
  decompAll.trans (stdJointOracle.trans decompAll)

/-- Unfolding lemma for `compJointOracle`. -/
theorem compJointOracle_eq [DecidableEq Y] [AddCommGroup Y]
    (ψ : JointState ι Y W) :
    compJointOracle ψ = decompAll (stdJointOracle (decompAll ψ)) := by
  rfl

private def phaseFiberEquiv :
    ((ι × Y × W) × OracleDB ι Y) ≃
      Σ _ : Σ a : ι × Y × W, ({j : ι // j ≠ a.1} → Option Y), Option Y where
  toFun q := ⟨⟨q.1, fun j => q.2 j.val⟩, q.2 q.1.1⟩
  invFun s := (s.1.1, (Equiv.piSplitAt s.1.1.1 (fun _ : ι => Option Y)).symm (s.2, s.1.2))
  left_inv q := Prod.ext rfl (by
    dsimp only
    rw [piSplitAt_symm_of_eq, Function.update_eq_self])
  right_inv s := Sigma.ext
    (Sigma.ext rfl (heq_of_eq (funext fun j => by
      simp only [Equiv.piSplitAt_symm_apply, j.property, ↓reduceDIte])))
    (heq_of_eq (piSplitAt_symm_self s.1.1.1 s.2 s.1.2))

/-- `compJointOracle` in the Fourier response basis: acts **locally on slot `x` only** via
`compPhaseStep R u` on the `(x, u, w, D_{-x})` fiber. -/
noncomputable def compJointPhaseOracle [DecidableEq Y] [AddCommGroup Y]
    (R : QromRange Y) : JointState ι Y W ≃ₗᵢ[ℂ] JointState ι Y W :=
  fiberLift phaseFiberEquiv fun ⟨⟨_, u, _⟩, _⟩ => compPhaseStep R u

/-- Coordinate evaluation of `compJointPhaseOracle R ψ`. -/
@[simp] theorem compJointPhaseOracle_apply [DecidableEq Y] [AddCommGroup Y]
    (R : QromRange Y) (ψ : JointState ι Y W) (x : ι) (u : Y) (w : W) (D : OracleDB ι Y) :
    (compJointPhaseOracle R ψ).ofLp ((x, u, w), D) =
      (compPhaseStep R u
        (WithLp.toLp 2 fun d => ψ.ofLp ((x, u, w), Function.update D x d))).ofLp (D x) := by
  simp only [compJointPhaseOracle, fiberLift_apply, phaseFiberEquiv, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, piSplitAt_symm_of_eq]

end MultiSlotOperators

end Cslib.Crypto.QROM
