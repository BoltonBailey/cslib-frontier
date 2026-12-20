/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Database
public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The isometry from a purified table to a compressed database

`J` embeds a table in the full database and applies the compression operator at every
address. The controlled query identity `tableQuery_eq` gives the matrix form needed to
place a compressed query on the joint caller and database wires.
-/

public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Function

open Cslib.Crypto.QROM (uniformSome uniformSome_apply_some uniformSome_apply_none)

open TableRegister

open scoped Kronecker InnerProductSpace

private theorem single_self_eq_diagonal {ι : Type*} [DecidableEq ι] (w : ι) :
    Matrix.single w w (1 : ℂ) = diagonal fun w' => if w' = w then 1 else 0 := by
  ext i j
  rw [single_apply, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = w
    · subst hi
      simp
    · simp [hi, Ne.symm hi]
  · rw [ite_eq_right hij, ite_eq_right fun h => hij (h.1.symm.trans h.2)]

section Tables

variable {X : Type*} [Fintype X] [DecidableEq X] {W : X → Type*} [∀ x, Fintype (W x)]
  [∀ x, DecidableEq (W x)]

/-- Conjugating an operator on one register by `⊗ₓ A x`, with every `A x` an involution. -/
private theorem prodOp_mul_tableOp_mul_prodOp (A : (x : X) → Matrix (W x) (W x) ℂ)
    (hA : ∀ x, A x * A x = 1) (x : X) (M : Matrix (W x) (W x) ℂ) :
    PurifiedOracle.prodOp A * tableOp x M * PurifiedOracle.prodOp A =
      tableOp x (A x * M * A x) := by
  rw [PurifiedOracle.tableOp_eq_prodOp, PurifiedOracle.tableOp_eq_prodOp,
    PurifiedOracle.prodOp_mul, PurifiedOracle.prodOp_mul]
  congr 1
  funext y
  by_cases hy : y = x
  · subst hy
    simp only [update_self]
  · simp only [update_of_ne hy, Matrix.mul_one, hA]

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [∀ x, Fintype (W x)] [Fintype D] in
theorem onRegister_diagonal (x : X) (f : W x → ℂ) :
    onRegister (D := D) x (diagonal f) = ctrl fun T => f (T x) • (1 : Matrix D D ℂ) := by
  ext ⟨d, T⟩ ⟨d', T'⟩
  simp only [onRegister, kronecker_apply, tableOp_apply, ctrl_apply, diagonal_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hT : T = T'
  · subst hT
    rw [ite_eq_left (update_eq_self x T), ite_eq_left rfl, ite_eq_left rfl, mul_comm]
  · rw [ite_eq_right hT]
    by_cases h1 : update T x (T' x) = T'
    · have h2 : T x ≠ T' x := fun h2 => hT (by rw [← h1, ← h2, update_eq_self])
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, mul_zero]

private def valueProj (x : X) (v : W x) : Matrix (D × Table W) (D × Table W) ℂ :=
  ctrl fun T => if T x = v then 1 else 0

omit [∀ x, Fintype (W x)] [Fintype D] in
private theorem onRegister_single (x : X) (w : W x) :
    onRegister (D := D) x (Matrix.single w w 1) = valueProj x w := by
  rw [single_self_eq_diagonal, onRegister_diagonal, valueProj]
  congr 1
  funext T
  split_ifs <;> simp

/-- A device operator controlled by register `x` alone, as a sum over its values. -/
private theorem ctrl_eval_eq_sum (x : X) (K : W x → Matrix D D ℂ) :
    ctrl (fun T : Table W => K (T x)) =
      ∑ w, onDevice (W := W) (K w) * valueProj x w := by
  simp only [valueProj, onDevice_eq_ctrl, ctrl_mul]
  rw [← ctrl_sum]
  congr 1
  funext T
  simp only [mul_ite, Matrix.mul_one, Matrix.mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

end Tables

section FAll

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)]

omit [DecidableEq X] in
private theorem FAll_eq_prodOp : FAll V = PurifiedOracle.prodOp fun x => F (V x) :=
  rfl

omit [DecidableEq X] in
theorem conjTranspose_FAll : (FAll V)ᴴ = FAll V := by
  rw [FAll_eq_prodOp, PurifiedOracle.conjTranspose_prodOp]
  simp only [F_conjTranspose]

variable [∀ x, Nonempty (V x)]

/-- `F^{⊗X}` is an involution. -/
theorem FAll_mul_self : FAll V * FAll V = 1 := by
  rw [FAll_eq_prodOp, PurifiedOracle.prodOp_mul]
  simp only [F_mul_self]
  exact PurifiedOracle.prodOp_one

/-- Conjugating an operator on register `x` by `F^{⊗X}` conjugates it by `F`. -/
theorem FAll_mul_tableOp_mul_FAll (x : X) (M : Matrix (Option (V x)) (Option (V x)) ℂ) :
    FAll V * tableOp x M * FAll V = tableOp x (F (V x) * M * F (V x)) :=
  prodOp_mul_tableOp_mul_prodOp _ (fun _ => F_mul_self) x M

end FAll

section FAllD

variable {D : Type*} [Fintype D] [DecidableEq D] {X : Type*} [Fintype X] [DecidableEq X]
  {V : X → Type*} [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]

variable (D V) in
/-- `F^{⊗X}` on the database, next to a device `D`: `1 ⊗ F^{⊗X}`. -/
@[expose]
noncomputable def FAllD : Matrix (D × Database V) (D × Database V) ℂ :=
  (1 : Matrix D D ℂ) ⊗ₖ FAll V

theorem FAllD_commute_onDevice (G : Matrix D D ℂ) :
    Commute (FAllD D V) (onDevice (W := fun x => Option (V x)) G) := by
  rw [Commute, SemiconjBy, FAllD, onDevice, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

variable [∀ x, Nonempty (V x)]

theorem FAllD_mul_self : FAllD D V * FAllD D V = 1 := by
  rw [FAllD, ← mul_kronecker_mul, Matrix.one_mul, FAll_mul_self, one_kronecker_one]

/-- **Conjugation by `F^{⊗X}`**: an operator `M` on register `x` becomes `F M F`. -/
theorem FAllD_mul_onRegister_mul_FAllD (x : X) (M : Matrix (Option (V x)) (Option (V x)) ℂ) :
    FAllD D V * onRegister (D := D) (W := fun x => Option (V x)) x M * FAllD D V =
      onRegister x (F (V x) * M * F (V x)) := by
  rw [FAllD, onRegister, onRegister, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, FAll_mul_tableOp_mul_FAll]

/-- A device operator controlled by register `x`, conjugated by `F^{⊗X}` or by `F` on register
`x` alone, is the same: `F` on the other registers cancels. -/
private theorem FAllD_mul_ctrl_eval_mul_FAllD (x : X) (K : Option (V x) → Matrix D D ℂ) :
    FAllD D V * ctrl (fun b : Database V => K (b x)) * FAllD D V =
      onRegister (D := D) (W := fun x => Option (V x)) x (F (V x)) *
        ctrl (fun b : Database V => K (b x)) * onRegister x (F (V x)) := by
  rw [ctrl_eval_eq_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← onRegister_single]
  have h1 : FAllD D V * (onDevice (W := fun x => Option (V x)) (K o) *
      onRegister x (Matrix.single o o 1)) * FAllD D V =
      onDevice (W := fun x => Option (V x)) (K o) *
        (FAllD D V * onRegister (W := fun x => Option (V x)) x (Matrix.single o o 1) *
          FAllD D V) := by
    rw [← Matrix.mul_assoc, (FAllD_commute_onDevice (K o)).eq]
    simp only [Matrix.mul_assoc]
  have h2 : onRegister (D := D) (W := fun x => Option (V x)) x (F (V x)) *
      (onDevice (W := fun x => Option (V x)) (K o) * onRegister x (Matrix.single o o 1)) *
        onRegister x (F (V x)) =
      onDevice (W := fun x => Option (V x)) (K o) * (onRegister x (F (V x)) *
        onRegister x (Matrix.single o o 1) * onRegister x (F (V x))) := by
    rw [← Matrix.mul_assoc,
      (onRegister_commute_onDevice (W := fun x => Option (V x)) x (F (V x)) (K o)).eq]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, FAllD_mul_onRegister_mul_FAllD, onRegister_mul, onRegister_mul]

end FAllD

section Embedding

variable {D : Type*} [Fintype D] [DecidableEq D] {X : Type*} [Fintype X] [DecidableEq X]
  {V : X → Type*} [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]

variable (V) in
/-- The embedding `|T⟩ ↦ |some ∘ T⟩` of the tables into the databases. -/
@[expose]
def embedSome : Matrix (Database V) (Table V) ℂ :=
  Matrix.of fun b T => if b = (fun x => some (T x)) then 1 else 0

omit [DecidableEq X] [∀ x, Fintype (V x)] in
theorem embedSome_apply (b : Database V) (T : Table V) :
    embedSome V b T = if b = (fun x => some (T x)) then 1 else 0 :=
  rfl

/-- The embedding is an isometry. -/
theorem conjTranspose_embedSome_mul_embedSome : (embedSome V)ᴴ * embedSome V = 1 := by
  ext T T'
  simp only [Matrix.mul_apply, conjTranspose_apply, embedSome_apply, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.one_apply]
  have h : ((fun x => some (T x)) = fun x => some (T' x)) ↔ T = T' := by
    simp [funext_iff]
  exact if_congr h rfl rfl

/-- **A device operator controlled by the database, on the tables**: it reads `some ∘ T`. -/
theorem ctrl_mul_embedSome (K : Database V → Matrix D D ℂ) :
    ctrl K * ((1 : Matrix D D ℂ) ⊗ₖ embedSome V) =
      ((1 : Matrix D D ℂ) ⊗ₖ embedSome V) * ctrl fun T : Table V => K fun x => some (T x) := by
  ext ⟨d, b⟩ ⟨d', T⟩
  have hL : (ctrl K * ((1 : Matrix D D ℂ) ⊗ₖ embedSome V)) (d, b) (d', T) =
      K b d d' * if b = (fun x => some (T x)) then 1 else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single d']
    · rw [Finset.sum_eq_single b]
      · simp [ctrl_apply, embedSome_apply]
      · intro b'' _ hb''
        simp [ctrl_apply, Ne.symm hb'']
      · simp
    · intro d'' _ hd''
      simp [hd'']
    · simp
  have hR : (((1 : Matrix D D ℂ) ⊗ₖ embedSome V) *
      ctrl fun T : Table V => K fun x => some (T x)) (d, b) (d', T) =
      (if b = (fun x => some (T x)) then 1 else 0) * K (fun x => some (T x)) d d' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single T]
      · simp [ctrl_apply, embedSome_apply]
      · intro T'' _ hT''
        simp [ctrl_apply, hT'']
      · simp
    · intro d'' _ hd''
      simp [Ne.symm hd'']
    · simp
  rw [hL, hR]
  by_cases hb : b = fun x => some (T x)
  · subst hb
    simp
  · simp [hb]

variable (D V) in
/-- **The embedding `J`** of the purified oracle into the compressed one: a table `T` goes to the
database `some ∘ T`, followed by `F` on every register. -/
@[expose]
noncomputable def J : Matrix (D × Database V) (D × Table V) ℂ :=
  FAllD D V * ((1 : Matrix D D ℂ) ⊗ₖ embedSome V)

theorem J_eq_kronecker : J D V = (1 : Matrix D D ℂ) ⊗ₖ (FAll V * embedSome V) := by
  rw [J, FAllD, ← mul_kronecker_mul, Matrix.one_mul]

/-- `J` commutes with every operator on the device. -/
theorem onDevice_mul_J (G : Matrix D D ℂ) :
    onDevice (W := fun x => Option (V x)) G * J D V = J D V * onDevice G := by
  rw [J_eq_kronecker, onDevice, onDevice, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

variable [∀ x, Nonempty (V x)]

/-- **`J` is an isometry**: `Jᴴ J = 1`. -/
theorem conjTranspose_J_mul_J : (J D V)ᴴ * J D V = 1 := by
  rw [J_eq_kronecker, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, conjTranspose_mul, conjTranspose_FAll, Matrix.mul_assoc,
    ← Matrix.mul_assoc (FAll V), FAll_mul_self, Matrix.one_mul,
    conjTranspose_embedSome_mul_embedSome, one_kronecker_one]

theorem norm_J_apply (χ : EuclideanSpace ℂ (D × Table V)) :
    ‖(J D V).toEuclideanLin χ‖ = ‖χ‖ := by
  have hJ : (J D V)ᴴ.toEuclideanLin ((J D V).toEuclideanLin χ) = χ := by
    simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toLpLin_one,
      LinearMap.id_apply] using congrArg (fun A : Matrix _ _ ℂ => A.toEuclideanLin χ)
        (conjTranspose_J_mul_J (D := D) (V := V))
  have h : ⟪(J D V).toEuclideanLin χ, (J D V).toEuclideanLin χ⟫_ℂ = ⟪χ, χ⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hJ]
  have h2 : ‖(J D V).toEuclideanLin χ‖ ^ 2 = ‖χ‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), h]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

omit [∀ x, Nonempty (V x)] in
private theorem embedSome_mulVec_tablePlus :
    embedSome V *ᵥ (fun T : Table V => ∏ x, (PurifiedOracle.plus V x).ofLp (T x)) =
      (uniformTable V).ofLp := by
  funext b
  simp only [mulVec, dotProduct, embedSome_apply, ite_mul, one_mul, zero_mul, uniformTable,
    WithLp.ofLp_toLp]
  by_cases hb : ∃ T0 : Table V, b = fun x => some (T0 x)
  · obtain ⟨T0, rfl⟩ := hb
    rw [Finset.sum_eq_single T0 (fun T _ hT => ite_eq_right fun h => hT (funext fun x =>
      (Option.some_inj.mp (congrFun h x)).symm)) (by simp), ite_eq_left rfl]
    simp only [uniformSome_apply_some, PurifiedOracle.plus_apply]
  · rw [Finset.sum_eq_zero fun T _ => ite_eq_right fun h => hb ⟨T, h⟩]
    have hx : ∃ x, b x = none := by
      by_contra hne
      push Not at hne
      choose T hT using fun x => Option.ne_none_iff_exists'.mp (hne x)
      exact hb ⟨T, funext hT⟩
    obtain ⟨x, hx⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ x) (by rw [hx, uniformSome_apply_none])).symm

/-- **`J` maps the purified state to the empty database**: `J (ψ ⊗ |+⟩^X) = ψ ⊗ |⊥ … ⊥⟩`. -/
theorem J_allPlus (ψ : EuclideanSpace ℂ D) :
    (J D V).toEuclideanLin (PurifiedOracle.allPlus ψ) = prodState ψ (initDB V) := by
  have hF : FAll V *ᵥ (uniformTable V).ofLp = (initDB V).ofLp := by
    have h := congrArg WithLp.ofLp (FAll_uniformTable (V := V))
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp] using h
  ext ⟨d, b⟩
  rw [J_eq_kronecker, Matrix.ofLp_toLpLin, Cslib.ForMathlib.Matrix.one_kronecker_mulVec_apply,
    prodState_apply]
  change ((FAll V * embedSome V) *ᵥ (ψ.ofLp d • fun T : Table V =>
      ∏ x, (PurifiedOracle.plus V x).ofLp (T x))) b = ψ.ofLp d * (initDB V).ofLp b
  rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, embedSome_mulVec_tablePlus, hF]
  rfl

/-- `F^{⊗X} · ctrl K · F^{⊗X}` intertwines through `J` with `ctrl (K ∘ some)`. -/
theorem conj_ctrl_mul_J (K : Database V → Matrix D D ℂ) :
    FAllD D V * ctrl K * FAllD D V * J D V =
      J D V * ctrl fun T : Table V => K fun x => some (T x) := by
  rw [J]
  calc FAllD D V * ctrl K * FAllD D V * (FAllD D V * ((1 : Matrix D D ℂ) ⊗ₖ embedSome V)) =
        FAllD D V * ctrl K * (FAllD D V * FAllD D V) * ((1 : Matrix D D ℂ) ⊗ₖ embedSome V) := by
        simp only [Matrix.mul_assoc]
    _ = FAllD D V * (ctrl K * ((1 : Matrix D D ℂ) ⊗ₖ embedSome V)) := by
        rw [FAllD_mul_self, Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by
        rw [ctrl_mul_embedSome, Matrix.mul_assoc]

end Embedding

section Query

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {Ctrl Dev : Type*} [Fintype Ctrl] [DecidableEq Ctrl] [Fintype Dev]
  [DecidableEq Dev]

/-- **The query to a classical database** `b`: on a control `c` with the address `x` it applies
`C c x (b x)` to the output wires, and on a control with no address `C₀ c`. -/
@[expose]
def dbQuery (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ)
    (b : Database V) : Matrix (Ctrl × Dev) (Ctrl × Dev) ℂ :=
  controlled fun c => match addr c with
    | some x => C c x (b x)
    | none => C₀ c

/-- The compressed query `Cslib.Quantum.CompressedOracle.query` of `Database.lean`, on
`Ctrl × (Dev × Database V)`, reindexed to `(Ctrl × Dev) × Database V`: the layout of
`Cslib.Quantum.TableRegister` with the device `Ctrl × Dev`. -/
@[expose]
noncomputable def tableQuery (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ) :
    Matrix ((Ctrl × Dev) × Database V) ((Ctrl × Dev) × Database V) ℂ :=
  (query addr C C₀).submatrix (Equiv.prodAssoc Ctrl Dev (Database V))
    (Equiv.prodAssoc Ctrl Dev (Database V))

omit [∀ x, Fintype (V x)] [Fintype Dev] [DecidableEq Dev] in
private theorem atRegister_valueControlled (x : X) (K : Option (V x) → Matrix Dev Dev ℂ) :
    atRegister x (valueControlled (V x) K) = ctrl fun b : Database V => K (b x) := by
  ext ⟨d, b⟩ ⟨d', b'⟩
  simp only [atRegister_apply, ctrl_apply, valueControlled, blockDiagonal_apply]
  by_cases hb : b = b'
  · subst hb
    simp
  · rw [ite_eq_right hb]
    split_ifs with h1 h2
    · exact absurd (funext fun y => if hy : y = x then by subst hy; exact h2 else h1 y hy) hb
    · rfl
    · rfl

omit [DecidableEq X] [Fintype Ctrl] [Fintype Dev] in
private theorem FAllD_submatrix_prodAssoc :
    (FAllD (Ctrl × Dev) V).submatrix (Equiv.prodAssoc Ctrl Dev (Database V)).symm
        (Equiv.prodAssoc Ctrl Dev (Database V)).symm =
      controlled fun _ : Ctrl => FAllD Dev V := by
  ext ⟨c, d, b⟩ ⟨c', d', b'⟩
  simp only [submatrix_apply, Equiv.prodAssoc_symm_apply, FAllD, kronecker_apply,
    controlled_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c = c' <;> simp [hc]

omit [DecidableEq X] [∀ x, Fintype (V x)] [Fintype Ctrl] [Fintype Dev]
  [DecidableEq Dev] in
private theorem ctrl_controlled_submatrix_prodAssoc (A : Ctrl → Database V → Matrix Dev Dev ℂ) :
    (ctrl fun b : Database V => controlled fun c => A c b).submatrix
        (Equiv.prodAssoc Ctrl Dev (Database V)).symm (Equiv.prodAssoc Ctrl Dev (Database V)).symm =
      controlled fun c => ctrl (A c) := by
  ext ⟨c, d, b⟩ ⟨c', d', b'⟩
  simp only [submatrix_apply, Equiv.prodAssoc_symm_apply, ctrl_apply, controlled_apply]
  by_cases hc : c = c' <;> by_cases hb : b = b' <;> simp [hc, hb]

variable [∀ x, Nonempty (V x)]

/-- **The compressed query is the classical query, conjugated by `F^{⊗X}`**:
`O = F^{⊗X} · ∑ b, dbQuery b ⊗ |b⟩⟨b| · F^{⊗X}`. -/
theorem tableQuery_eq (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ) :
    tableQuery addr C C₀ =
      FAllD (Ctrl × Dev) V * ctrl (dbQuery addr C C₀) * FAllD (Ctrl × Dev) V := by
  have hq : query addr C C₀ =
      (FAllD (Ctrl × Dev) V * ctrl (dbQuery addr C C₀) * FAllD (Ctrl × Dev) V).submatrix
        (Equiv.prodAssoc Ctrl Dev (Database V)).symm
        (Equiv.prodAssoc Ctrl Dev (Database V)).symm := by
    rw [← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc Ctrl Dev (Database V)).symm,
      ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc Ctrl Dev (Database V)).symm,
      FAllD_submatrix_prodAssoc]
    rw [show ctrl (dbQuery addr C C₀) = ctrl fun b : Database V => controlled fun c =>
        (match addr c with
          | some x => C c x (b x)
          | none => C₀ c) from rfl, ctrl_controlled_submatrix_prodAssoc, controlled_mul_controlled,
      controlled_mul_controlled]
    unfold query
    congr 1
    funext c
    rcases h : addr c with _ | x
    · simp only
      rw [← onDevice_eq_ctrl, (FAllD_commute_onDevice (C₀ c)).eq, Matrix.mul_assoc,
        FAllD_mul_self, Matrix.mul_one]
      rfl
    · simp only
      rw [FAllD_mul_ctrl_eval_mul_FAllD x (C c x), compressedQuery, atRegister_mul, atRegister_mul,
        atRegister_one_kronecker, atRegister_valueControlled]
  rw [tableQuery, hq, submatrix_submatrix]
  simp

end Query

end Cslib.Quantum.CompressedOracle
