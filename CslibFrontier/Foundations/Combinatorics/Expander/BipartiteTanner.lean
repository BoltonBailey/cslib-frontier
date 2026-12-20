/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteRotation
public import CslibFrontier.Foundations.Data.Code.ParityCheck
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General regular bipartite Tanner codes: distance `δ (δ - λ)`, rate, and shortening

Given a `D`-regular bipartite multigraph `B : BipartiteRotationMap L R D` (retaining parallel
edges) and local codes `CL CR : Set (D → α)`, the **bipartite Tanner code**
`Cslib.BipartiteTanner.code B CL CR` consists of all edge-labelings `x : L × D → α` whose left and
right vertex neighborhoods belong to `CL` and `CR` respectively [SipserSpielman1996]. When `CL`
and `CR` are linear codes, `Cslib.BipartiteTanner.submodule B CL CR` is a linear subcode; when
defined by parity-check matrices `HL`, `HR`, `Cslib.BipartiteTanner.checkMatrix B HL HR` is its
explicit parity-check matrix with row weights at most `|D|`.

## Main definitions

* `Cslib.BipartiteTanner.leftWord`, `Cslib.BipartiteTanner.rightWord`: local edge views at left
  and right vertices.
* `Cslib.BipartiteTanner.code`, `Cslib.BipartiteTanner.submodule`: general and linear bipartite
  Tanner codes.
* `Cslib.BipartiteTanner.checkMatrix`: parity-check matrix of a bipartite Tanner code from local
  check matrices.

## Main results

* `Cslib.BipartiteTanner.parityCheckCode_checkMatrix`,
  `Cslib.BipartiteTanner.hammingNorm_checkMatrix_row_le`,
  `Cslib.BipartiteTanner.hammingNorm_submatrix_row_le`: parity-check equivalence and `|D|`-LDPC
  row-weight bounds (including under shortening).
* `Cslib.BipartiteTanner.rate_submodule_ge`,
  `Cslib.BipartiteTanner.one_sub_card_div_card_le_rate_parityCheck`: rate lower bounds
  `rate CL + rate CR - 1` and `1 - (|ιL| + |ιR|) / |D|`.
* `Cslib.BipartiteTanner.sqrt_mul_sub_card_le_of_hammingDist`,
  `Cslib.BipartiteTanner.mul_sub_card_le_of_hammingDist`,
  `Cslib.BipartiteTanner.relDist_mul_sub_le_hammingDist`,
  `Cslib.BipartiteTanner.le_minDist_of_relDist`: global distance `δ (δ - λ) (d N)` (and
  asymmetric `(kL, kR)` and integer-threshold generalizations) for arbitrary linear or nonlinear
  local codes.
* `Cslib.BipartiteTanner.relDist_mul_sub_le_hammingNorm_of_submatrix`: distance of shortened
  bipartite Tanner parity-check codes.

## References

* [M. Sipser, D. A. Spielman, *Expander codes*][SipserSpielman1996], IEEE Trans. Inf.
  Theory 42(6):1710–1722 (1996). Section VI Lemma 15 (pp. 1715–1716) provides the local-to-global
  distance formula. This formalization marks the two-code, asymmetric, arbitrary-alphabet, and
  finite-ring extensions as original adaptations.
* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their applications*]
  [HooryLinialWigderson2006], May 3, 2006 draft (`expanderbookr1.pdf`). Section 2.4 (Lemma 2.5)
  covers the singular-value adaptation (separating the GV coding background in §12.3.1), mapping
  the adjacency-eigenvalue normalization to the normalized biadjacency singular value (including
  bipartite trivial modes) with `d = |D|`, `N = |L| = |R|`, and edge count `d * N`.
-/


public section

namespace Cslib.BipartiteTanner

open Finset Matrix

section LocalWords

variable {L R D α : Type*}

/-- The local word at left vertex `u`: its `D` incident edge labels. -/
@[expose]
def leftWord (x : L × D → α) (u : L) : D → α :=
  fun i => x (u, i)

/-- The local word at right vertex `v`: the `D` incident edge labels pulled back along
`B.toRight.symm`. -/
@[expose]
def rightWord (B : BipartiteRotationMap L R D) (x : L × D → α) (v : R) : D → α :=
  fun j => x (B.toRight.symm (v, j))

/-- Evaluating `rightWord B x` at the right dart `B.toRight (u, i)` recovers `x (u, i)`. -/
@[simp]
theorem rightWord_toRight (B : BipartiteRotationMap L R D) (x : L × D → α) (u : L) (i : D) :
    rightWord B x (B.toRight (u, i)).1 (B.toRight (u, i)).2 = x (u, i) := by
  simp [rightWord]

/-- Linear left-word projection at vertex `u`. -/
@[expose]
def leftWordLinear (S M : Type*) [Semiring S] [AddCommMonoid M] [Module S M] (u : L) :
    (L × D → M) →ₗ[S] (D → M) where
  toFun x := leftWord x u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem leftWordLinear_apply (S M : Type*) [Semiring S] [AddCommMonoid M] [Module S M]
    (u : L) (x : L × D → M) : leftWordLinear S M u x = leftWord x u :=
  rfl

/-- Linear right-word projection at vertex `v`. -/
@[expose]
def rightWordLinear (S M : Type*) [Semiring S] [AddCommMonoid M] [Module S M]
    (B : BipartiteRotationMap L R D) (v : R) :
    (L × D → M) →ₗ[S] (D → M) where
  toFun x := rightWord B x v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem rightWordLinear_apply (S M : Type*) [Semiring S] [AddCommMonoid M] [Module S M]
    (B : BipartiteRotationMap L R D) (v : R) (x : L × D → M) :
    rightWordLinear S M B v x = rightWord B x v :=
  rfl

/-- The **bipartite Tanner code** of `B` with local codes `CL` on the left and `CR` on the right.
-/
@[expose]
def code (B : BipartiteRotationMap L R D) (CL CR : Set (D → α)) : Set (L × D → α) :=
  {x | (∀ u, leftWord x u ∈ CL) ∧ (∀ v, rightWord B x v ∈ CR)}

/-- A word lies in `code B CL CR` iff every left neighborhood is in `CL` and every right
neighborhood is in `CR`. -/
@[simp]
theorem mem_code {B : BipartiteRotationMap L R D} {CL CR : Set (D → α)} {x : L × D → α} :
    x ∈ code B CL CR ↔ (∀ u, leftWord x u ∈ CL) ∧ (∀ v, rightWord B x v ∈ CR) :=
  Iff.rfl

/-- The **linear bipartite Tanner code** when `CL` and `CR` are submodules of `D → M`. -/
@[expose]
def submodule {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    (B : BipartiteRotationMap L R D) (CL CR : Submodule S (D → M)) :
    Submodule S (L × D → M) where
  carrier := code B (CL : Set (D → M)) (CR : Set (D → M))
  zero_mem' := ⟨fun _ => CL.zero_mem, fun _ => CR.zero_mem⟩
  add_mem' hx hy :=
    ⟨fun u => CL.add_mem (hx.1 u) (hy.1 u), fun v => CR.add_mem (hx.2 v) (hy.2 v)⟩
  smul_mem' c _ hx :=
    ⟨fun u => CL.smul_mem c (hx.1 u), fun v => CR.smul_mem c (hx.2 v)⟩

/-- Coercing `submodule B CL CR` to a set yields `code B CL CR`. -/
@[simp]
theorem coe_submodule {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    (B : BipartiteRotationMap L R D) (CL CR : Submodule S (D → M)) :
    (submodule B CL CR : Set (L × D → M)) = code B (CL : Set (D → M)) (CR : Set (D → M)) :=
  rfl

/-- Membership in `submodule B CL CR`. -/
theorem mem_submodule {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    {B : BipartiteRotationMap L R D} {CL CR : Submodule S (D → M)} {x : L × D → M} :
    x ∈ submodule B CL CR ↔ (∀ u, leftWord x u ∈ CL) ∧ (∀ v, rightWord B x v ∈ CR) :=
  Iff.rfl

/-- Hamming distance decomposes by left vertices. -/
theorem hammingDist_eq_sum_left [Fintype L] [Fintype D] [DecidableEq α] (x y : L × D → α) :
    hammingDist x y = ∑ u : L, hammingDist (leftWord x u) (leftWord y u) := by
  simp_rw [hammingDist, Finset.card_filter, Fintype.sum_prod_type]
  rfl

/-- Hamming distance decomposes by right vertices. -/
theorem hammingDist_eq_sum_right [Fintype L] [Fintype R] [Fintype D] [DecidableEq α]
    (B : BipartiteRotationMap L R D) (x y : L × D → α) :
    hammingDist x y = ∑ v : R, hammingDist (rightWord B x v) (rightWord B y v) := by
  simp_rw [hammingDist, Finset.card_filter]
  exact (Fintype.sum_equiv B.toRight _
    (fun q => if x (B.toRight.symm q) ≠ y (B.toRight.symm q) then 1 else 0)
    fun _ => by simp only [Equiv.symm_apply_apply]).trans (Fintype.sum_prod_type _)

/-- Hamming weight decomposes by left vertices. -/
theorem hammingNorm_eq_sum_left [Fintype L] [Fintype D] [Zero α] [DecidableEq α]
    (x : L × D → α) :
    hammingNorm x = ∑ u : L, hammingNorm (leftWord x u) := by
  simp_rw [← hammingDist_zero_right]
  exact hammingDist_eq_sum_left x 0

/-- Hamming weight decomposes by right vertices. -/
theorem hammingNorm_eq_sum_right [Fintype L] [Fintype R] [Fintype D] [Zero α] [DecidableEq α]
    (B : BipartiteRotationMap L R D) (x : L × D → α) :
    hammingNorm x = ∑ v : R, hammingNorm (rightWord B x v) := by
  simp_rw [← hammingDist_zero_right]
  exact hammingDist_eq_sum_right B x 0

end LocalWords

section ParityCheck

variable {L R D ιL ιR α : Type*}

/-- Parity-check matrix of a bipartite Tanner code from left check matrix `HL` and right check
matrix `HR`: rows `(u, i)` on `L × ιL` check `leftWord x u`, and rows `(v, i)` on `R × ιR`
check `rightWord B x v`. -/
@[expose]
def checkMatrix [DecidableEq L] [DecidableEq R] [Zero α]
    (B : BipartiteRotationMap L R D) (HL : Matrix ιL D α) (HR : Matrix ιR D α) :
    Matrix (L × ιL ⊕ R × ιR) (L × D) α :=
  Matrix.of fun
    | .inl (u, i), p => if p.1 = u then HL i p.2 else 0
    | .inr (v, i), p => if (B.toRight p).1 = v then HR i (B.toRight p).2 else 0

/-- Left rows of `checkMatrix B HL HR` compute `HL *ᵥ leftWord x u`. -/
theorem checkMatrix_mulVec_inl [Fintype L] [Fintype D] [DecidableEq L] [DecidableEq R]
    [NonUnitalNonAssocSemiring α] (B : BipartiteRotationMap L R D)
    (HL : Matrix ιL D α) (HR : Matrix ιR D α) (x : L × D → α) (u : L) (i : ιL) :
    (checkMatrix B HL HR *ᵥ x) (.inl (u, i)) = (HL *ᵥ leftWord x u) i := by
  simp [Matrix.mulVec, dotProduct, checkMatrix, leftWord, Fintype.sum_prod_type,
    ite_mul, Finset.sum_ite_irrel]

/-- Right rows of `checkMatrix B HL HR` compute `HR *ᵥ rightWord B x v`. -/
theorem checkMatrix_mulVec_inr [Fintype L] [Finite R] [Fintype D] [DecidableEq L] [DecidableEq R]
    [NonUnitalNonAssocSemiring α] (B : BipartiteRotationMap L R D)
    (HL : Matrix ιL D α) (HR : Matrix ιR D α) (x : L × D → α) (v : R) (i : ιR) :
    (checkMatrix B HL HR *ᵥ x) (.inr (v, i)) = (HR *ᵥ rightWord B x v) i := by
  let := Fintype.ofFinite R
  simp only [Matrix.mulVec, dotProduct, checkMatrix, Matrix.of_apply, rightWord]
  rw [Fintype.sum_equiv B.toRight _
    (fun q => (if q.1 = v then HR i q.2 else 0) * x (B.toRight.symm q)) fun _ => by simp]
  simp [Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel]

/-- The parity-check code of `checkMatrix B HL HR` is `submodule B (parityCheckCode HL)
(parityCheckCode HR)`. -/
theorem parityCheckCode_checkMatrix [Fintype L] [Finite R] [Fintype D]
    [DecidableEq L] [DecidableEq R] [CommRing α] (B : BipartiteRotationMap L R D)
    (HL : Matrix ιL D α) (HR : Matrix ιR D α) :
    Code.parityCheckCode (checkMatrix B HL HR) =
      submodule B (Code.parityCheckCode HL) (Code.parityCheckCode HR) :=
  Submodule.ext fun _ => by
    simp [funext_iff, Sum.forall, Prod.forall, checkMatrix_mulVec_inl, checkMatrix_mulVec_inr,
      mem_submodule]

/-- Every row of `checkMatrix B HL HR` has Hamming weight at most `|D|`. -/
theorem hammingNorm_checkMatrix_row_le [Fintype L] [Fintype D]
    [DecidableEq L] [DecidableEq R] [Zero α] [DecidableEq α] (B : BipartiteRotationMap L R D)
    (HL : Matrix ιL D α) (HR : Matrix ιR D α) (r : L × ιL ⊕ R × ιR) :
    hammingNorm (checkMatrix B HL HR r) ≤ Fintype.card D := by
  rw [hammingNorm]
  refine (card_le_card_of_injOn (t := (univ : Finset D))
    (match r with | .inl _ => Prod.snd | .inr _ => fun p => (B.toRight p).2)
    (fun _ _ => mem_univ _) fun p hp p' hp' h => ?_).trans_eq card_univ
  rw [mem_coe, mem_filter] at hp hp'
  rcases r with ⟨u, i⟩ | ⟨v, i⟩ <;> simp only [checkMatrix, Matrix.of_apply] at hp hp'
  · exact Prod.ext (by split_ifs at hp hp' <;> simp_all) h
  · exact B.toRight.injective (Prod.ext (by split_ifs at hp hp' <;> simp_all) h)

/-- Restricting columns along an embedding `emb : ι' ↪ ι` cannot increase any row's Hamming weight.
-/
theorem hammingNorm_submatrix_row_le {κ ι ι' : Type*} [Fintype ι] [Fintype ι'] [Zero α]
    [DecidableEq α] (H : Matrix κ ι α) (emb : ι' ↪ ι) (r : κ) :
    hammingNorm ((H.submatrix id emb) r) ≤ hammingNorm (H r) := by
  rw [hammingNorm, hammingNorm]
  exact card_le_card_of_injOn emb
    (fun _ he => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 he)).2⟩))
    fun _ _ _ _ h => emb.injective h

/-- Rate lower bound `rate CL + rate CR - 1 ≤ rate (submodule B CL CR)` for arbitrary finite
local linear codes `CL` and `CR` over a finite nontrivial commutative ring. -/
theorem rate_submodule_ge [Fintype L] [Finite R] [Fintype D] [CommRing α] [Fintype α]
    [Nontrivial α] (B : BipartiteRotationMap L R D) (hL : 0 < Fintype.card L)
    (hD : 0 < Fintype.card D) (CL CR : Submodule α (D → α)) :
    Code.rate (CL : Set (D → α)) + Code.rate (CR : Set (D → α)) - 1 ≤
      Code.rate (submodule B CL CR : Set (L × D → α)) := by
  let := Fintype.ofFinite R
  have : Nonempty D := Fintype.card_pos_iff.1 hD
  let φ : (L × D → α) →ₗ[α] (L → (D → α) ⧸ CL) × (R → (D → α) ⧸ CR) :=
    LinearMap.prod (LinearMap.pi fun u => CL.mkQ.comp (leftWordLinear α α u))
      (LinearMap.pi fun v => CR.mkQ.comp (rightWordLinear α α B v))
  have hker : Nat.card φ.toAddMonoidHom.ker = Nat.card (submodule B CL CR) :=
    Nat.card_congr <| Equiv.subtypeEquivRight fun _ => by
      simp [φ, funext_iff, Submodule.Quotient.mk_eq_zero, mem_submodule]
  have : Finite ((D → α) ⧸ CL) := Finite.of_surjective _ CL.mkQ_surjective
  have : Finite ((D → α) ⧸ CR) := Finite.of_surjective _ CR.mkQ_surjective
  have hq (C : Submodule α (D → α)) :
      Nat.card C * Nat.card ((D → α) ⧸ C) = Fintype.card α ^ Fintype.card D := by
    simpa [Submodule.ker_mkQ, Nat.card_fun, Nat.card_eq_fintype_card] using
      AddSubgroup.card_ker_mul_card_of_surjective (f := C.mkQ.toAddMonoidHom) C.mkQ_surjective
  have hpow : (Nat.card CL * Nat.card CR) ^ Fintype.card L ≤
      Nat.card (submodule B CL CR) * Fintype.card α ^ (Fintype.card D * Fintype.card L) := by
    have hmul := Nat.mul_le_mul_left ((Nat.card CL * Nat.card CR) ^ Fintype.card L)
      ((AddSubgroup.card_ker_mul_card_range φ.toAddMonoidHom).symm.trans_le
        (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective)))
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_prod,
      ← B.card_left_eq_card_right, hker, mul_comm (Fintype.card L), pow_mul] at hmul ⊢
    refine Nat.le_of_mul_le_mul_right (hmul.trans_eq ?_) (pow_pos (pow_pos Fintype.card_pos _) _)
    rw [mul_left_comm, mul_pow, mul_mul_mul_comm, ← mul_pow, ← mul_pow, hq CL, hq CR, ← mul_assoc]
  have hlog := Real.logb_le_logb_add_of_le_mul_pow (mod_cast Fintype.one_lt_card)
    (pow_pos (mul_pos (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 Nat.card_pos)) _)
    (by exact_mod_cast hpow : ((Nat.card CL : ℝ) * Nat.card CR) ^ Fintype.card L ≤
      Nat.card (submodule B CL CR) * (Fintype.card α : ℝ) ^ (Fintype.card D * Fintype.card L))
  rw [Real.logb_pow, Real.logb_mul (Nat.cast_ne_zero.2 Nat.card_pos.ne')
    (Nat.cast_ne_zero.2 Nat.card_pos.ne')] at hlog
  simp only [Code.rate, SetLike.coe_sort_coe, Fintype.card_prod, Nat.cast_mul] at hlog ⊢
  field_simp
  linarith

/-- Parity-check rate lower bound for bipartite Tanner codes: if `HL` has `|ιL|` checks and `HR`
has `|ιR|` checks over a finite nontrivial commutative ring `α`, then the Tanner code has rate at
least `1 - (|ιL| + |ιR|) / |D|`. -/
theorem one_sub_card_div_card_le_rate_parityCheck [Fintype L] [Finite R] [Fintype D]
    [Fintype ιL] [Fintype ιR] [CommRing α] [Fintype α] [Nontrivial α]
    (B : BipartiteRotationMap L R D) (hL : 0 < Fintype.card L) (hD : 0 < Fintype.card D)
    (HL : Matrix ιL D α) (HR : Matrix ιR D α) :
    1 - ((Fintype.card ιL : ℝ) + Fintype.card ιR) / Fintype.card D ≤
      Code.rate (code B (Code.parityCheckCode HL : Set (D → α))
        (Code.parityCheckCode HR : Set (D → α))) := by
  linarith [Code.one_sub_card_div_card_le_rate_parityCheckCode hD HL,
    Code.one_sub_card_div_card_le_rate_parityCheckCode hD HR,
    coe_submodule B (Code.parityCheckCode HL) (Code.parityCheckCode HR) ▸
      rate_submodule_ge B hL hD (Code.parityCheckCode HL) (Code.parityCheckCode HR),
    add_div (Fintype.card ιL : ℝ) (Fintype.card ιR) (Fintype.card D)]

end ParityCheck

section Distance

variable {L R D α : Type*}

/-- **Asymmetric bipartite Tanner code distance bound**: if distinct words in `CL` are separated
by at least `kL ≥ 0` and distinct words in `CR` are separated by at least `kR ≥ 0`, and
`B.nontrivialSingularValue ≤ lam`, then any distinct `x, y ∈ code B CL CR` satisfy
`√(kL * kR) * (√(kL * kR) - lam * |D|) * |L| ≤ |D| * hammingDist x y`. -/
theorem sqrt_mul_sub_card_le_of_hammingDist [Fintype L] [Fintype R] [Fintype D]
    (B : BipartiteRotationMap L R D) [Nonempty D] [DecidableEq α]
    {CL CR : Set (D → α)} {kL kR lam : ℝ} (hkL : 0 ≤ kL) (hkR : 0 ≤ kR)
    (hCL : ∀ w₁ ∈ CL, ∀ w₂ ∈ CL, w₁ ≠ w₂ → kL ≤ hammingDist w₁ w₂)
    (hCR : ∀ w₁ ∈ CR, ∀ w₂ ∈ CR, w₁ ≠ w₂ → kR ≤ hammingDist w₁ w₂)
    (hlam : B.nontrivialSingularValue ≤ lam) {x y : L × D → α}
    (hx : x ∈ code B CL CR) (hy : y ∈ code B CL CR) (hxy : x ≠ y) :
    √(kL * kR) * (√(kL * kR) - lam * Fintype.card D) * Fintype.card L ≤
      Fintype.card D * hammingDist x y := by
  classical
  let U : Finset L := {u | leftWord x u ≠ leftWord y u}
  let W : Finset R := {v | rightWord B x v ≠ rightWord B y v}
  have : Nonempty L := ⟨(Function.ne_iff.1 hxy).choose.1⟩
  have hU : kL * #U ≤ hammingDist x y := by
    rw [hammingDist_eq_sum_left, Nat.cast_sum, mul_comm, ← nsmul_eq_mul]
    exact (card_nsmul_le_sum U _ kL fun u hu => hCL _ (hx.1 u) _ (hy.1 u) (mem_filter.1 hu).2).trans
      (sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _)
  have hW : kR * #W ≤ hammingDist x y := by
    rw [hammingDist_eq_sum_right B, Nat.cast_sum, mul_comm, ← nsmul_eq_mul]
    exact (card_nsmul_le_sum W _ kR fun v hv => hCR _ (hx.2 v) _ (hy.2 v) (mem_filter.1 hv).2).trans
      (sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _)
  have hdist : hammingDist x y ≤ #(B.interedges U W) := card_le_card fun ⟨u, i⟩ hp => by
    simp only [B.mem_interedges, U, W, mem_filter, mem_univ, true_and,
      BipartiteRotationMap.neighborRight] at hp ⊢
    exact ⟨fun h0 => hp (congrFun h0 i),
      fun h0 => hp (by simpa only [rightWord_toRight] using congrFun h0 (B.toRight (u, i)).2)⟩
  have hWpos : (0 : ℝ) < hammingDist x y := Nat.cast_pos.2 (hammingDist_pos.2 hxy)
  have hlam0 : 0 ≤ lam := B.nontrivialSingularValue_nonneg.trans hlam
  have hup := (Nat.cast_le.2 hdist).trans
    (B.card_interedges_le_of_nontrivialSingularValue_le hlam U W)
  field_simp at hup
  have hk2 : kL * kR * ((#U : ℝ) * #W) ≤ (hammingDist x y : ℝ) ^ 2 := by
    nlinarith [mul_le_mul hU hW (by positivity) hWpos.le]
  refine le_of_mul_le_mul_right ?_ hWpos
  nlinarith [mul_le_mul_of_nonneg_left hup (sq_nonneg √(kL * kR)),
    mul_le_mul_of_nonneg_left
      (Real.sqrt_mul (mul_nonneg hkL hkR) _ ▸ (Real.sqrt_le_left hWpos.le).2 hk2)
      (show 0 ≤ √(kL * kR) * lam * Fintype.card D * Fintype.card L by positivity),
    mul_le_mul_of_nonneg_left (Real.sq_sqrt (mul_nonneg hkL hkR) ▸ hk2)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card D))]

/-- **Bipartite Tanner code distance bound** (threshold form): if distinct local words in `CL` and
`CR` are separated by at least `k ≥ 0` and `B.nontrivialSingularValue ≤ lam`, then any distinct
`x, y ∈ code B CL CR` satisfy `k * (k - lam * |D|) * |L| ≤ |D| * hammingDist x y`. -/
theorem mul_sub_card_le_of_hammingDist [Fintype L] [Fintype R] [Fintype D]
    (B : BipartiteRotationMap L R D) [Nonempty D] [DecidableEq α]
    {CL CR : Set (D → α)} {k lam : ℝ} (hk : 0 ≤ k)
    (hCL : ∀ w₁ ∈ CL, ∀ w₂ ∈ CL, w₁ ≠ w₂ → k ≤ hammingDist w₁ w₂)
    (hCR : ∀ w₁ ∈ CR, ∀ w₂ ∈ CR, w₁ ≠ w₂ → k ≤ hammingDist w₁ w₂)
    (hlam : B.nontrivialSingularValue ≤ lam) {x y : L × D → α}
    (hx : x ∈ code B CL CR) (hy : y ∈ code B CL CR) (hxy : x ≠ y) :
    k * (k - lam * Fintype.card D) * Fintype.card L ≤ Fintype.card D * hammingDist x y :=
  Real.sqrt_mul_self hk ▸ sqrt_mul_sub_card_le_of_hammingDist B hk hk hCL hCR hlam hx hy hxy

/-- **Global relative distance `δ (δ - λ)` of general `d`-regular bipartite Tanner codes**: if
`CL` and `CR` have relative distance at least `δ ≥ 0` (`δ |D| ≤ hammingDist` on distinct local
codewords) and `B.nontrivialSingularValue ≤ lam`, then distinct global codewords satisfy
`δ * (δ - lam) * |L × D| ≤ hammingDist x y`. -/
theorem relDist_mul_sub_le_hammingDist [Fintype L] [Fintype R] [Fintype D]
    (B : BipartiteRotationMap L R D) [Nonempty D] [DecidableEq α]
    {CL CR : Set (D → α)} {δ lam : ℝ} (hδ : 0 ≤ δ)
    (hCL : ∀ w₁ ∈ CL, ∀ w₂ ∈ CL, w₁ ≠ w₂ → δ * Fintype.card D ≤ hammingDist w₁ w₂)
    (hCR : ∀ w₁ ∈ CR, ∀ w₂ ∈ CR, w₁ ≠ w₂ → δ * Fintype.card D ≤ hammingDist w₁ w₂)
    (hlam : B.nontrivialSingularValue ≤ lam) {x y : L × D → α}
    (hx : x ∈ code B CL CR) (hy : y ∈ code B CL CR) (hxy : x ≠ y) :
    δ * (δ - lam) * Fintype.card (L × D) ≤ hammingDist x y := by
  rw [Fintype.card_prod, Nat.cast_mul]
  have h := mul_sub_card_le_of_hammingDist B (by positivity) hCL hCR hlam hx hy hxy
  exact le_of_mul_le_mul_left ((by ring : _ = _).trans_le h) (by positivity)

/-- Minimum distance `minDist (code B CL CR)` is at least any integer `n ≤ δ * (δ - lam) * |L × D|`.
-/
theorem le_minDist_of_relDist [Fintype L] [Fintype R] [Fintype D]
    (B : BipartiteRotationMap L R D) [Nonempty D] [DecidableEq α]
    {CL CR : Set (D → α)} {δ lam : ℝ} (hδ : 0 ≤ δ)
    (hCL : ∀ w₁ ∈ CL, ∀ w₂ ∈ CL, w₁ ≠ w₂ → δ * Fintype.card D ≤ hammingDist w₁ w₂)
    (hCR : ∀ w₁ ∈ CR, ∀ w₂ ∈ CR, w₁ ≠ w₂ → δ * Fintype.card D ≤ hammingDist w₁ w₂)
    (hlam : B.nontrivialSingularValue ≤ lam) {n : ℕ}
    (hn : (n : ℝ) ≤ δ * (δ - lam) * Fintype.card (L × D)) :
    (n : ℕ∞) ≤ Code.minDist (code B CL CR) :=
  Code.le_minDist_iff.2 fun _ hx _ hy hxy => Nat.cast_le.2 <| Nat.cast_le.1 <|
    hn.trans (relDist_mul_sub_le_hammingDist B hδ hCL hCR hlam hx hy hxy)

/-- Minimum-weight bound `δ * (δ - lam) * |L × D| ≤ hammingNorm x` for nonzero words in a linear
bipartite Tanner code `submodule B CL CR`. -/
theorem relDist_mul_sub_le_hammingNorm_of_submodule [Fintype L] [Fintype R] [Fintype D]
    (B : BipartiteRotationMap L R D) [Nonempty D]
    {S : Type*} [Ring S] [AddCommGroup α] [Module S α] [DecidableEq α]
    {CL CR : Submodule S (D → α)} {δ lam : ℝ} (hδ : 0 ≤ δ)
    (hCL : ∀ w ∈ CL, w ≠ 0 → δ * Fintype.card D ≤ hammingNorm w)
    (hCR : ∀ w ∈ CR, w ≠ 0 → δ * Fintype.card D ≤ hammingNorm w)
    (hlam : B.nontrivialSingularValue ≤ lam) {x : L × D → α}
    (hx : x ∈ submodule B CL CR) (hx0 : x ≠ 0) :
    δ * (δ - lam) * Fintype.card (L × D) ≤ hammingNorm x := by
  have toDist {C : Submodule S (D → α)} (hC : ∀ w ∈ C, w ≠ 0 → δ * Fintype.card D ≤ hammingNorm w) :
      ∀ w₁ ∈ C, ∀ w₂ ∈ C, w₁ ≠ w₂ → δ * Fintype.card D ≤ hammingDist w₁ w₂ := fun u hu v hv h =>
    hammingDist_eq_hammingNorm u v ▸
      hC _ (C.add_mem (C.neg_mem hu) hv) fun h0 => h (neg_add_eq_zero.1 h0)
  exact hammingDist_zero_right x ▸ relDist_mul_sub_le_hammingDist B hδ (toDist hCL) (toDist hCR)
    hlam hx (submodule B CL CR).zero_mem hx0

/-- Distance of a **shortened** bipartite Tanner parity-check code: every nonzero word `z` in the
kernel of `(checkMatrix B HL HR).submatrix id emb` has weight at least
`δ * (δ - lam) * |L × D|`. -/
theorem relDist_mul_sub_le_hammingNorm_of_submatrix {ιL ιR ι' : Type*}
    [Fintype L] [Fintype R] [Fintype D] [Fintype ι'] [DecidableEq L] [DecidableEq R]
    (B : BipartiteRotationMap L R D) [Nonempty D]
    [CommRing α] [DecidableEq α] (HL : Matrix ιL D α) (HR : Matrix ιR D α)
    {δ lam : ℝ} (hδ : 0 ≤ δ)
    (hHL : ∀ w : D → α, w ≠ 0 → HL *ᵥ w = 0 → δ * Fintype.card D ≤ hammingNorm w)
    (hHR : ∀ w : D → α, w ≠ 0 → HR *ᵥ w = 0 → δ * Fintype.card D ≤ hammingNorm w)
    (hlam : B.nontrivialSingularValue ≤ lam) (emb : ι' ↪ L × D)
    {z : ι' → α} (hz : (checkMatrix B HL HR).submatrix id emb *ᵥ z = 0) (hz0 : z ≠ 0) :
    δ * (δ - lam) * Fintype.card (L × D) ≤ hammingNorm z :=
  Code.hammingNorm_extend emb z ▸ relDist_mul_sub_le_hammingNorm_of_submodule B hδ
    (fun w hw hw0 => hHL w hw0 (Code.mem_parityCheckCode.1 hw))
    (fun w hw hw0 => hHR w hw0 (Code.mem_parityCheckCode.1 hw)) hlam
    ((parityCheckCode_checkMatrix B HL HR).symm ▸
      Code.mem_parityCheckCode.2 ((Code.mulVec_extend _ emb z).trans hz))
    fun h0 => hz0 (funext fun e => (Code.extend_emb emb z e).symm.trans (congrFun h0 (emb e)))

/-- Minimum distance lower bound for the shortened parity-check code
`Code.shortenLinear (Code.parityCheckCode (checkMatrix B HL HR)) emb`. -/
theorem le_minDist_shortenLinear_checkMatrix {ιL ιR ι' : Type*}
    [Fintype L] [Fintype R] [Fintype D] [Fintype ι'] [DecidableEq L] [DecidableEq R]
    (B : BipartiteRotationMap L R D) [Nonempty D]
    [CommRing α] [DecidableEq α] (HL : Matrix ιL D α) (HR : Matrix ιR D α)
    {δ lam : ℝ} (hδ : 0 ≤ δ)
    (hHL : ∀ w : D → α, w ≠ 0 → HL *ᵥ w = 0 → δ * Fintype.card D ≤ hammingNorm w)
    (hHR : ∀ w : D → α, w ≠ 0 → HR *ᵥ w = 0 → δ * Fintype.card D ≤ hammingNorm w)
    (hlam : B.nontrivialSingularValue ≤ lam) (emb : ι' ↪ L × D) {n : ℕ}
    (hn : (n : ℝ) ≤ δ * (δ - lam) * Fintype.card (L × D)) :
    (n : ℕ∞) ≤ Code.minDist
      (Code.shortenLinear (Code.parityCheckCode (checkMatrix B HL HR)) emb : Set (ι' → α)) := by
  rw [Code.shortenLinear_parityCheckCode, Code.le_minDist_iff_hammingNorm]
  exact fun z hz hz0 => Nat.cast_le.2 (Nat.cast_le.1 (hn.trans
    (relDist_mul_sub_le_hammingNorm_of_submatrix B HL HR hδ hHL hHR hlam emb
      (Code.mem_parityCheckCode.1 hz) hz0)))

end Distance

end Cslib.BipartiteTanner
