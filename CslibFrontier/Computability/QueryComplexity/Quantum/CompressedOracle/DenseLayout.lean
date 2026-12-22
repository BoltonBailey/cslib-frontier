/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Database

/-!
# Embedding a finite register into a fixed number of wires

We extend an operator by the identity outside the range of a basis embedding. The
database layout uses a flag and a fixed-width payload at every address.
-/

public section

namespace Cslib.Quantum.CompressedOracle

open TableRegister (atRegister)

open Matrix Finset

open scoped Kronecker InnerProductSpace

section Embed

variable {A W : Type*} [Fintype A] [DecidableEq W] (e : A ↪ W)

/-- The basis states of `W` outside the range of the embedding `e`. -/
abbrev EmbCompl : Type _ := {w : W // ¬∃ a, e a = w}

/-- `W` splits into the range of `e`, a copy of `A`, and its complement. -/
@[expose]
noncomputable def embedEquiv : A ⊕ EmbCompl e ≃ W :=
  ((Equiv.ofBijective (fun a => (⟨e a, a, rfl⟩ : {w // ∃ a, e a = w}))
    ⟨fun _ _ h => e.injective (congrArg Subtype.val h),
      fun w => ⟨w.property.choose, Subtype.ext w.property.choose_spec⟩⟩).sumCongr
    (Equiv.refl (EmbCompl e))).trans (Equiv.sumCompl fun w => ∃ a, e a = w)

/-- The operator `M` on the range of `e` and `N` on its complement, with no entries between the
two. -/
@[expose]
noncomputable def blockEmbed (M : Matrix A A ℂ) (N : Matrix (EmbCompl e) (EmbCompl e) ℂ) :
    Matrix W W ℂ :=
  (fromBlocks M 0 0 N).submatrix (embedEquiv e).symm (embedEquiv e).symm

/-- The operator `M` on the range of `e`, and the identity on its complement. -/
@[expose]
noncomputable def embedOp (M : Matrix A A ℂ) : Matrix W W ℂ :=
  blockEmbed e M 1

/-- The restriction of a vector on `W` to the range of `e`. -/
@[expose]
def restrictVec (φ : EuclideanSpace ℂ W) : EuclideanSpace ℂ A :=
  WithLp.toLp 2 fun a => φ.ofLp (e a)

/-- The restriction of a vector on `W` to the complement of the range of `e`. -/
@[expose]
def complVec (φ : EuclideanSpace ℂ W) : EuclideanSpace ℂ (EmbCompl e) :=
  WithLp.toLp 2 fun c => φ.ofLp c.val

/-- A vector on `A`, extended by zero off the range of `e`. -/
@[expose]
noncomputable def embedVec (ψ : EuclideanSpace ℂ A) : EuclideanSpace ℂ W :=
  WithLp.toLp 2 fun w => Sum.elim ψ.ofLp 0 ((embedEquiv e).symm w)

@[simp] theorem embedEquiv_inl (a : A) : embedEquiv e (Sum.inl a) = e a :=
  rfl

@[simp] theorem embedEquiv_inr (c : EmbCompl e) : embedEquiv e (Sum.inr c) = c.val :=
  rfl

@[simp] theorem embedEquiv_symm_embed (a : A) : (embedEquiv e).symm (e a) = Sum.inl a := by
  rw [Equiv.symm_apply_eq, embedEquiv_inl]

@[simp] theorem embedEquiv_symm_compl (c : EmbCompl e) :
    (embedEquiv e).symm c.val = Sum.inr c := by
  rw [Equiv.symm_apply_eq, embedEquiv_inr]

variable {e}

section Entries

variable (M : Matrix A A ℂ) (N : Matrix (EmbCompl e) (EmbCompl e) ℂ)

@[simp] theorem blockEmbed_apply_embed (a b : A) : blockEmbed e M N (e a) (e b) = M a b := by
  simp [blockEmbed]

@[simp] theorem blockEmbed_apply_embed_compl (a : A) (c : EmbCompl e) :
    blockEmbed e M N (e a) c.val = 0 := by
  simp [blockEmbed]

@[simp] theorem blockEmbed_apply_compl_embed (c : EmbCompl e) (b : A) :
    blockEmbed e M N c.val (e b) = 0 := by
  simp [blockEmbed]

@[simp] theorem blockEmbed_apply_compl (c c' : EmbCompl e) :
    blockEmbed e M N c.val c'.val = N c c' := by
  simp [blockEmbed]

end Entries

theorem conjTranspose_blockEmbed (M : Matrix A A ℂ) (N : Matrix (EmbCompl e) (EmbCompl e) ℂ) :
    (blockEmbed e M N)ᴴ = blockEmbed e Mᴴ Nᴴ := by
  rw [blockEmbed, conjTranspose_submatrix, fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_zero, blockEmbed]

/-- `embedOp` keeps adjoints. -/
theorem conjTranspose_embedOp (M : Matrix A A ℂ) : (embedOp e M)ᴴ = embedOp e Mᴴ := by
  rw [embedOp, embedOp, conjTranspose_blockEmbed, conjTranspose_one]

omit [Fintype A] [DecidableEq W] in
/-- A vector is determined by its restrictions to the range and to the complement. -/
theorem ext_restrictVec_complVec {φ φ' : EuclideanSpace ℂ W}
    (h1 : restrictVec e φ = restrictVec e φ') (h2 : complVec e φ = complVec e φ') : φ = φ' := by
  ext w
  by_cases hw : ∃ a, e a = w
  · obtain ⟨a, rfl⟩ := hw
    exact congrArg (fun v => v.ofLp a) h1
  · exact congrArg (fun v => v.ofLp (⟨w, hw⟩ : EmbCompl e)) h2

@[simp] theorem embedVec_apply_embed (ψ : EuclideanSpace ℂ A) (a : A) :
    (embedVec e ψ).ofLp (e a) = ψ.ofLp a := by
  simp [embedVec]

@[simp] theorem embedVec_apply_compl (ψ : EuclideanSpace ℂ A) (c : EmbCompl e) :
    (embedVec e ψ).ofLp c.val = 0 := by
  simp [embedVec]

theorem embedVec_apply_of_not (ψ : EuclideanSpace ℂ A) {w : W} (hw : ¬∃ a, e a = w) :
    (embedVec e ψ).ofLp w = 0 :=
  embedVec_apply_compl ψ ⟨w, hw⟩

@[simp] theorem restrictVec_embedVec (ψ : EuclideanSpace ℂ A) :
    restrictVec e (embedVec e ψ) = ψ := by
  ext a
  simp [restrictVec]

@[simp] theorem complVec_embedVec (ψ : EuclideanSpace ℂ A) : complVec e (embedVec e ψ) = 0 := by
  ext c
  simp [complVec]

section DecidableEq

variable [DecidableEq A]

@[simp] theorem blockEmbed_one : blockEmbed e (1 : Matrix A A ℂ) 1 = 1 := by
  rw [blockEmbed, fromBlocks_one, submatrix_one_equiv]

@[simp] theorem embedOp_one : embedOp e (1 : Matrix A A ℂ) = 1 :=
  blockEmbed_one

end DecidableEq

variable [Fintype W]

variable (e) in
/-- A sum over `W` is a sum over the range of `e` and one over its complement. -/
theorem sum_embed {M : Type*} [AddCommMonoid M] (f : W → M) :
    ∑ w, f w = ∑ a, f (e a) + ∑ c : EmbCompl e, f c.val := by
  rw [← (embedEquiv e).sum_comp, Fintype.sum_sum_type]
  simp only [embedEquiv_inl, embedEquiv_inr]

theorem blockEmbed_mul (M M' : Matrix A A ℂ) (N N' : Matrix (EmbCompl e) (EmbCompl e) ℂ) :
    blockEmbed e M N * blockEmbed e M' N' = blockEmbed e (M * M') (N * N') := by
  rw [blockEmbed, blockEmbed, blockEmbed, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- `embedOp` multiplies. -/
theorem embedOp_mul (M M' : Matrix A A ℂ) : embedOp e (M * M') = embedOp e M * embedOp e M' := by
  rw [embedOp, embedOp, embedOp, blockEmbed_mul, Matrix.mul_one]

theorem norm_sq_eq_restrictVec_add_complVec (φ : EuclideanSpace ℂ W) :
    ‖φ‖ ^ 2 = ‖restrictVec e φ‖ ^ 2 + ‖complVec e φ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, restrictVec, complVec]
  exact sum_embed e _

omit [DecidableEq W] in
/-- Restriction to the coordinates of an embedding cannot increase the norm. -/
theorem norm_restrictVec_le (e : A ↪ W) (φ : EuclideanSpace ℂ W) :
    ‖restrictVec e φ‖ ≤ ‖φ‖ := by
  classical
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq_eq_restrictVec_add_complVec (e := e) φ]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Extension by zero is an isometry. -/
theorem norm_embedVec (ψ : EuclideanSpace ℂ A) : ‖embedVec e ψ‖ = ‖ψ‖ := by
  have h := norm_sq_eq_restrictVec_add_complVec (e := e) (embedVec e ψ)
  simp only [restrictVec_embedVec, complVec_embedVec, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

variable [DecidableEq A]

/-- `embedOp` keeps unitaries. -/
theorem embedOp_mem_unitaryGroup {M : Matrix A A ℂ} (hM : M ∈ unitaryGroup A ℂ) :
    embedOp e M ∈ unitaryGroup W ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_embedOp, ← embedOp_mul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hM, embedOp_one]

/-- **An operator that keeps the range intertwines with the embedding.** If `B` agrees with `M`
on the range of `e` and has no entries from the range to the complement, then `B` maps the
extension by zero of `ψ` to that of `M ψ`. -/
theorem toEuclideanLin_embedVec_of_apply {B : Matrix W W ℂ} {M : Matrix A A ℂ}
    (h1 : ∀ a b, B (e a) (e b) = M a b) (h2 : ∀ (c : EmbCompl e) b, B c.val (e b) = 0)
    (ψ : EuclideanSpace ℂ A) :
    B.toEuclideanLin (embedVec e ψ) = embedVec e (M.toEuclideanLin ψ) := by
  refine ext_restrictVec_complVec (e := e) ?_ ?_
  · ext a
    simp only [restrictVec, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
    rw [sum_embed e]
    simp [h1, mulVec, dotProduct]
  · ext c
    simp only [complVec, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
    rw [sum_embed e]
    simp [h2]

end Embed

section Layout

variable (n : ℕ)

/-- The wires of a register: `⊥` is `|0…0⟩`, and `some v` is the flag `1` followed by `v`. -/
@[expose]
def regEnc (o : Option (Fin n → Bool)) : Fin (n + 1) → Bool :=
  o.elim (fun _ => false) fun v => (Fin.cons true v : Fin (n + 1) → Bool)

variable {n}

/-- **The decoding of a register**: flag `1` reads `some v`, flag `0` reads `⊥`. A flag `0` with a
nonzero value is junk, and junk is read as `⊥`. -/
@[expose]
def regDec (w : Fin (n + 1) → Bool) : Option (Fin n → Bool) :=
  if w 0 then some (Fin.tail w) else none

@[simp] theorem regDec_regEnc (o : Option (Fin n → Bool)) : regDec (regEnc n o) = o := by
  cases o with
  | none => simp [regDec, regEnc]
  | some v => simp [regDec, regEnc]

variable (n)

/-- **The register layout** `Option (Fin n → Bool) ↪ (Fin (n + 1) → Bool)`. -/
@[expose]
def regEmbed : Option (Fin n → Bool) ↪ (Fin (n + 1) → Bool) :=
  ⟨regEnc n, Function.LeftInverse.injective regDec_regEnc⟩

variable {n}

@[simp] theorem regDec_regEmbed (o : Option (Fin n → Bool)) : regDec (regEmbed n o) = o :=
  regDec_regEnc o

@[simp] theorem regEmbed_none : regEmbed n none = fun _ => false :=
  rfl

end Layout

section DB

variable (X : Type*) (n : ℕ)

/-- The abstract database with the values `Fin n → Bool` at every address. -/
abbrev DenseDB : Type _ := Database fun _ : X => Fin n → Bool

/-- The database wires: `n + 1` wires per address. -/
abbrev DenseWires : Type _ := X → Fin (n + 1) → Bool

/-- **The database layout**, one register layout per address. -/
@[expose]
def dbEmbed : DenseDB X n ↪ DenseWires X n :=
  Function.Embedding.piCongrRight fun _ => regEmbed n

variable {X n}

/-- The decoding of the database wires, register by register; junk is read as `⊥`. -/
@[expose]
def dbDec (w : DenseWires X n) : DenseDB X n :=
  fun x => regDec (w x)

@[simp] theorem dbEmbed_apply (b : DenseDB X n) (x : X) : dbEmbed X n b x = regEmbed n (b x) :=
  rfl

@[simp] theorem dbDec_dbEmbed (b : DenseDB X n) : dbDec (dbEmbed X n b) = b :=
  funext fun x => regDec_regEmbed (b x)

end DB

section Xor

variable {n : ℕ}

/-- XOR with a fixed value `v`, as a permutation of bit strings. -/
@[expose]
def xorValue (v : Fin n → Bool) : Equiv.Perm (Fin n → Bool) where
  toFun y i := Bool.xor (y i) (v i)
  invFun y i := Bool.xor (y i) (v i)
  left_inv y := funext fun i => by
    change Bool.xor (Bool.xor (y i) (v i)) (v i) = y i
    cases y i <;> cases v i <;> rfl
  right_inv y := funext fun i => by
    change Bool.xor (Bool.xor (y i) (v i)) (v i) = y i
    cases y i <;> cases v i <;> rfl

/-- The unitary `|y⟩ ↦ |y ⊕ v⟩`. -/
@[expose]
noncomputable def xorMat (v : Fin n → Bool) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (xorValue v).permMatrix ℂ

theorem xorMat_apply (v y y' : Fin n → Bool) :
    xorMat v y y' = if (fun i => Bool.xor (y i) (v i)) = y' then 1 else 0 := by
  simp [xorMat, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, xorValue]

theorem xorMat_mem_unitaryGroup (v : Fin n → Bool) : xorMat v ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, xorMat, conjTranspose_permMatrix,
    ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- `⟨h| X^v |0⟩ = [v = h]`. -/
theorem xorMat_apply_zero (v h : Fin n → Bool) :
    xorMat v h (fun _ => false) = if v = h then 1 else 0 := by
  rw [xorMat_apply]
  refine if_congr ?_ rfl rfl
  simp only [funext_iff]
  exact forall_congr' fun i => by cases h i <;> cases v i <;> decide

end Xor

section Unitary

private theorem conjTranspose_controlled {κ ι : Type*} [DecidableEq κ] (A : κ → Matrix ι ι ℂ) :
    (controlled A)ᴴ = controlled fun k => (A k)ᴴ := by
  ext ⟨k, i⟩ ⟨k', j⟩
  simp only [conjTranspose_apply, controlled_apply]
  by_cases h : k = k'
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem controlled_mem_unitaryGroup {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {A : κ → Matrix ι ι ℂ} (h : ∀ k, A k ∈ unitaryGroup ι ℂ) :
    controlled A ∈ unitaryGroup (κ × ι) ℂ := by
  have h1 : (fun k => A k * (A k)ᴴ) = fun _ => (1 : Matrix ι ι ℂ) :=
    funext fun k => by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp (h k)
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_controlled,
    controlled_mul_controlled, h1, ← one_kronecker_eq_controlled, one_kronecker_one]

theorem compressedQuery_mem_unitaryGroup {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {Dev : Type*} [Fintype Dev] [DecidableEq Dev] {C : Option V → Matrix Dev Dev ℂ}
    (hC : ∀ o, C o ∈ unitaryGroup Dev ℂ) :
    compressedQuery V C ∈ unitaryGroup (Dev × Option V) ℂ := by
  have hF : (1 : Matrix Dev Dev ℂ) ⊗ₖ F V ∈ unitaryGroup (Dev × Option V) ℂ :=
    kronecker_mem_unitary (one_mem _) F_mem_unitaryGroup
  have hV : valueControlled V C ∈ unitaryGroup (Dev × Option V) ℂ := by
    rw [valueControlled_eq_submatrix]
    exact submatrix_equiv_mem_unitary.mpr (controlled_mem_unitaryGroup hC)
  exact mul_mem (mul_mem hF hV) hF

theorem query_mem_unitaryGroup {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*}
    [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] [∀ x, Nonempty (V x)] {Dev : Type*}
    [Fintype Dev] [DecidableEq Dev] {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl]
    (addr : Ctrl → Option X) {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ}
    (hC : ∀ c x o, C c x o ∈ unitaryGroup Dev ℂ) {C₀ : Ctrl → Matrix Dev Dev ℂ}
    (hC₀ : ∀ c, C₀ c ∈ unitaryGroup Dev ℂ) :
    query (V := V) addr C C₀ ∈ unitaryGroup (Ctrl × (Dev × Database V)) ℂ := by
  unfold query
  refine controlled_mem_unitaryGroup fun c => ?_
  split
  · next x _ =>
    unfold atRegister
    exact submatrix_equiv_mem_unitary.mpr
      (kronecker_mem_unitary (compressedQuery_mem_unitaryGroup (hC c x)) (one_mem _))
  · exact kronecker_mem_unitary (hC₀ c) (one_mem _)

end Unitary

section ScratchBlock

variable {S B : Type*}

/-- The block `(⟨s| ⊗ 1) M (|s'⟩ ⊗ 1)` of an operator on `S × B`. For `s'` the start state of the
scratch register `S`, it is the Kraus operator on `B` of the outcome `s` of a measurement of the
scratch after `M`. -/
@[expose]
def scratchBlock (M : Matrix (S × B) (S × B) ℂ) (s s' : S) : Matrix B B ℂ :=
  Matrix.of fun b b' => M (s, b) (s', b')

@[simp] theorem scratchBlock_apply (M : Matrix (S × B) (S × B) ℂ) (s s' : S) (b b' : B) :
    scratchBlock M s s' b b' = M (s, b) (s', b') :=
  rfl

theorem scratchBlock_blockDiagonal [DecidableEq B] (C : B → Matrix S S ℂ) (s s' : S) :
    scratchBlock (blockDiagonal C) s s' = diagonal fun o => C o s s' := by
  ext o o'
  rw [scratchBlock_apply, blockDiagonal_apply, diagonal_apply]

variable [Fintype S] [DecidableEq S] [Fintype B]

theorem scratchBlock_one_kronecker_mul (G : Matrix B B ℂ) (M : Matrix (S × B) (S × B) ℂ)
    (s s' : S) : scratchBlock (((1 : Matrix S S ℂ) ⊗ₖ G) * M) s s' = G * scratchBlock M s s' := by
  ext b b'
  simp only [scratchBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq,
    mem_univ, ite_true]

theorem scratchBlock_mul_one_kronecker (M : Matrix (S × B) (S × B) ℂ) (G : Matrix B B ℂ)
    (s s' : S) : scratchBlock (M * ((1 : Matrix S S ℂ) ⊗ₖ G)) s s' = scratchBlock M s s' * G := by
  ext b b'
  simp only [scratchBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_irrel,
    sum_const_zero, sum_ite_eq', mem_univ, ite_true]

/-- The scratch block of the compressed query: `(⟨s| ⊗ 1) O (|s'⟩ ⊗ 1) = F D F`, for `D` the
diagonal of the entries `⟨s| C o |s'⟩`. -/
theorem scratchBlock_compressedQuery {V : Type*} [Fintype V] [DecidableEq V]
    (C : Option V → Matrix S S ℂ) (s s' : S) :
    scratchBlock (compressedQuery V C) s s' = F V * diagonal (fun o => C o s s') * F V := by
  rw [compressedQuery, scratchBlock_mul_one_kronecker, scratchBlock_one_kronecker_mul,
    valueControlled, scratchBlock_blockDiagonal]

end ScratchBlock

section Gates

variable (X : Type*) [Fintype X] [DecidableEq X] (a n : ℕ)

/-- The database wires as `|X| (n + 1)` qubits, register by register, with `X` enumerated by
`Fintype.equivFin`. -/
@[expose]
noncomputable def dbWiresEquiv : (Fin (Fintype.card X * (n + 1)) → Bool) ≃ DenseWires X n :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans <|
    (Equiv.curry (Fin (Fintype.card X)) (Fin (n + 1)) Bool).trans <|
      Equiv.arrowCongr (Fintype.equivFin X).symm (Equiv.refl _)

/-- The wires of the query gate: `a` address wires, then `n` output wires, then the database
wires. -/
@[expose]
noncomputable def queryWiresEquiv :
    (Fin (a + n + Fintype.card X * (n + 1)) → Bool) ≃
      (Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseWires X n) :=
  (Fin.appendEquiv (a + n) (Fintype.card X * (n + 1))).symm.trans <|
    ((Fin.appendEquiv a n).symm.prodCongr (dbWiresEquiv X n)).trans <|
      (Equiv.prodAssoc _ _ _).trans <|
        (Equiv.refl _).prodCongr ((Equiv.prodPUnit _).symm.prodCongr (Equiv.refl _))

/-- The wires of the read gate: `n` scratch wires, then the `n + 1` wires of one register. -/
@[expose]
noncomputable def readWiresEquiv :
    (Fin (n + (n + 1)) → Bool) ≃ (Fin n → Bool) × (Fin (n + 1) → Bool) :=
  (Fin.appendEquiv n (n + 1)).symm

end Gates

end Cslib.Quantum.CompressedOracle
