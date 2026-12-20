/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.McEliece.FiniteOW
public import CslibFrontier.Crypto.Protocols.McEliece.Goppa.Distance
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# `McEliece.FiniteCode` Construction from Binary Goppa Codes

This module bridges binary Goppa codes (`CslibFrontier.Crypto.Protocols.McEliece.Goppa`) to the
exact dual-code package `Cslib.Crypto.Protocols.McEliece.FiniteCode`:

1. **Classic Goppa dimension lower bound (`le_goppaDim_add_mul`)**: expanding each coefficient of
   `goppaSyndrome P c` (degree `< t`) in a `ZMod 2`-basis of `F` of dimension `m` yields an explicit
   `(t * m) × n` binary parity-check matrix `goppaExpandedParityMatrix` whose kernel is exactly
   `goppaCode P`, proving `n ≤ goppaDim P + P.poly.natDegree * m` (`k ≥ n - m * t`).
2. **Full-rank dual matrices (`goppaGenMatrix`, `goppaParityMatrix`)**: a `ZMod 2`-basis of
   `goppaCode P` defines `G : Matrix (Fin k) (Fin n) (ZMod 2)`, and a `ZMod 2`-basis of the
   quotient `(Fin n → ZMod 2) ⧸ goppaCode P` defines `H : Matrix (Fin r) (Fin n) (ZMod 2)` with
   `k + r = n`, `parityCheckCode H = goppaCode P`, `H.rank = r`, and `G * Hᵀ = 0`.
3. **Unique bounded-distance syndrome and generator decoders (`goppaSynDecode`, `goppaDecode`)**:
   using binary Goppa distance doubling (`le_minDist_goppaCode_of_separable`) and
   `goppaSyndrome_injOn_ball`, every error of Hamming weight `≤ P.poly.natDegree` is uniquely
   determined by its syndrome, yielding `IsSyndromeDecoder H t (goppaSynDecode P)` and
   `IsBoundedDecoder G t (goppaDecode P)`.
4. **Genuine `McEliece.FiniteCode` instances (`goppaFiniteCode`, `goppaFiniteCodeOfSquarefree`,
   `goppaFiniteCodeOfIrreducible`)** plus the concrete `[3, 1, 3]` binary irreducible Goppa
   `FiniteCode` witness `irreducibleGoppa3FiniteCode` and its weight-`(t + 1)` decoding
   impossibility theorem `not_isSyndromeDecoder_irreducibleGoppa3_two`.

## Scope notes

The bounded-distance syndrome decoder `goppaSynDecode` uses classical existence selection over the
unique solution guaranteed by `d_min ≥ 2t + 1`, rather than a polynomial-time Patterson or
Euclidean algorithm. It is an exact algebraic `FiniteCode` construction and does not claim
polynomial-time decoding.

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.Goppa.goppaDim`, `.goppaCodim`: exact dimension `k` and
  co-dimension `r = n - k` of `goppaCode P`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.goppaExpandedParityMatrix`: `(t * m) × n` binary
  parity-check matrix induced by a `ZMod 2`-basis of `F`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.goppaGenMatrix`, `.goppaParityMatrix`: full-rank dual
  matrices `(G, H)` for `goppaCode P`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.goppaSynDecode`, `.goppaDecode`: unique bounded-distance
  decoders up to radius `t = P.poly.natDegree`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.goppaFiniteCode`, `.goppaFiniteCodeOfSquarefree`,
  `.goppaFiniteCodeOfIrreducible`: `McEliece.FiniteCode` constructors from binary Goppa codes.
* `Cslib.Crypto.Protocols.McEliece.Goppa.irreducibleGoppa3FiniteCode`: concrete binary
  irreducible Goppa `FiniteCode` witness over `BinaryField 2`.

## Main results

* `Cslib.Crypto.Protocols.McEliece.Goppa.le_goppaDim_add_mul`: Goppa dimension lower bound
  `n ≤ k + t * m`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.parityCheckCode_goppaParityMatrix`,
  `.rank_goppaParityMatrix`, `.goppaGenMatrix_mul_parityMatrix_transpose`: dual-code invariants.
* `Cslib.Crypto.Protocols.McEliece.Goppa.isSyndromeDecoder_goppaSynDecode`,
  `.isBoundedDecoder_goppaDecode`: exact bounded-distance decoding correctness up to `t`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.not_isSyndromeDecoder_irreducibleGoppa3_two`: defensive
  counterexample proving no syndrome decoder for `irreducibleGoppa3FiniteCode.H` can uniquely
  decode weight `t + 1 = 2`.

## References

* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977], Ch. 12, §3 (Goppa dimension bound and binary parity-check expansion;
  internal page locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.McEliece.Goppa

open _root_.Matrix Polynomial Finset Cslib.Code Cslib.Crypto.Protocols.McEliece

section GoppaMatrices

variable {F : Type*} [Field F] [CharP F 2] {n : ℕ}

/-- Exact `𝔽₂`-dimension `k = dim_{𝔽₂} Γ(L, g)` of a binary Goppa code. -/
@[expose] noncomputable def goppaDim (P : GoppaParams F n) : ℕ :=
  Module.finrank (ZMod 2) (goppaCode P)

/-- Exact co-dimension `r = n - k` of a binary Goppa code. -/
@[expose] noncomputable def goppaCodim (P : GoppaParams F n) : ℕ :=
  n - goppaDim P

/-- The dimension of `goppaCode P` is at most the block length `n`. -/
theorem goppaDim_le (P : GoppaParams F n) : goppaDim P ≤ n := by
  have h := Submodule.finrank_le (goppaCode P)
  simpa only [goppaDim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h

/-- Exact dimension/co-dimension identity `k + r = n`. -/
@[simp, scoped grind =]
theorem goppaDim_add_codim (P : GoppaParams F n) : goppaDim P + goppaCodim P = n :=
  Nat.add_sub_of_le (goppaDim_le P)

/-! ### Expanded `(t * m) × n` binary parity-check matrix and Goppa dimension bound -/

/-- Explicit `(t * m) × n` binary Goppa parity-check matrix obtained by expanding each degree-`< t`
coefficient of `invLinearMod P i` in a `ZMod 2`-basis `b : Module.Basis (Fin m) (ZMod 2) F`. -/
@[expose] noncomputable def goppaExpandedParityMatrix [Algebra (ZMod 2) F] {m : ℕ}
    (P : GoppaParams F n) (b : Module.Basis (Fin m) (ZMod 2) F) :
    Matrix (Fin P.poly.natDegree × Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun jl i => b.equivFun ((invLinearMod P i).coeff jl.fst.val) jl.snd

private theorem smul_eq_zmodTwoHom_mul [Algebra (ZMod 2) F] (a : ZMod 2) (x : F) :
    a • x = zmodTwoHom F a * x := by
  have ha : a = 0 ∨ a = 1 := by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases ha with rfl | rfl
  · simp only [zero_smul, zmodTwoHom_zero, zero_mul]
  · simp only [one_smul, zmodTwoHom_one, one_mul]

/-- The kernel of `goppaExpandedParityMatrix P b` is exactly `goppaCode P`. -/
theorem parityCheckCode_goppaExpandedParityMatrix [Algebra (ZMod 2) F] {m : ℕ}
    (P : GoppaParams F n) (b : Module.Basis (Fin m) (ZMod 2) F) :
    parityCheckCode (goppaExpandedParityMatrix P b) = goppaCode P := by
  ext c
  rw [mem_parityCheckCode_iff_forall_dotProduct, mem_goppaCode]
  have hcoeff : ∀ (j : Fin P.poly.natDegree) (l : Fin m),
      goppaExpandedParityMatrix P b (j, l) ⬝ᵥ c =
        b.equivFun ((goppaSyndrome P c).coeff j.val) l := by
    intro j l
    have hsum : (goppaSyndrome P c).coeff j.val =
        ∑ i : Fin n, c i • (invLinearMod P i).coeff j.val := by
      rw [goppaSyndrome, ← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, smul_eq_zmodTwoHom_mul]
    rw [hsum, map_sum, Finset.sum_apply]
    simp only [goppaExpandedParityMatrix, Matrix.of_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  constructor
  · intro hall
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < P.poly.natDegree
    · apply b.equivFun.injective
      rw [map_zero]
      ext l
      rw [Pi.zero_apply, ← hcoeff ⟨k, hk⟩ l]
      exact hall (⟨k, hk⟩, l)
    · have hlt := degree_goppaSyndrome_lt P c
      rcases eq_or_ne (goppaSyndrome P c) 0 with hzero | hne
      · rw [hzero, Polynomial.coeff_zero]
      · have hnat : (goppaSyndrome P c).natDegree < P.poly.natDegree := by
          rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree P.poly_ne_zero]
            at hlt
          exact WithBot.coe_lt_coe.mp hlt
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hnat (Nat.le_of_not_lt hk))
  · intro hzero jl
    rw [hcoeff jl.fst jl.snd, hzero, Polynomial.coeff_zero, map_zero, Pi.zero_apply]

/-- **Classic Goppa dimension lower bound (`k ≥ n - m * t`)**: over a degree-`m` extension `F` of
`𝔽₂`, `n ≤ goppaDim P + P.poly.natDegree * m`. -/
theorem le_goppaDim_add_mul [Algebra (ZMod 2) F] {m : ℕ}
    (P : GoppaParams F n) (b : Module.Basis (Fin m) (ZMod 2) F) :
    n ≤ goppaDim P + P.poly.natDegree * m := by
  have h := Cslib.Code.card_le_finrank_parityCheckCode_add (goppaExpandedParityMatrix P b)
  rw [parityCheckCode_goppaExpandedParityMatrix, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-! ### Full-rank generator and parity-check matrices for `goppaCode P` -/

/-- Canonical `𝔽₂`-basis of `goppaCode P`. -/
private noncomputable def goppaBasis (P : GoppaParams F n) :
    Module.Basis (Fin (goppaDim P)) (ZMod 2) (goppaCode P) :=
  Module.finBasis (ZMod 2) (goppaCode P)

/-- Full-row-rank `k × n` generator matrix whose rows form a `ZMod 2`-basis of `goppaCode P`. -/
noncomputable def goppaGenMatrix (P : GoppaParams F n) :
    Matrix (Fin (goppaDim P)) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => (goppaBasis P i).val j

private theorem finrank_quotient_goppaCode (P : GoppaParams F n) :
    Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ goppaCode P) = goppaCodim P := by
  have h := Submodule.finrank_quotient_add_finrank (goppaCode P)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  have hdim : goppaDim P = Module.finrank (ZMod 2) (goppaCode P) := rfl
  unfold goppaCodim
  omega

private noncomputable def goppaQuotMap (P : GoppaParams F n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (goppaCodim P) → ZMod 2) :=
  let bQ := Module.finBasisOfFinrankEq (ZMod 2) ((Fin n → ZMod 2) ⧸ goppaCode P)
    (finrank_quotient_goppaCode P)
  bQ.equivFun.toLinearMap.comp (goppaCode P).mkQ

/-- Full-row-rank `r × n` binary parity-check matrix representing the quotient projection
`(Fin n → ZMod 2) → (Fin n → ZMod 2) ⧸ goppaCode P`. -/
noncomputable def goppaParityMatrix (P : GoppaParams F n) :
    Matrix (Fin (goppaCodim P)) (Fin n) (ZMod 2) :=
  LinearMap.toMatrix' (goppaQuotMap P)

/-- Applying `goppaParityMatrix P` to `x` equals `goppaQuotMap P x`. -/
private theorem goppaParityMatrix_mulVec (P : GoppaParams F n) (x : Fin n → ZMod 2) :
    goppaParityMatrix P *ᵥ x = goppaQuotMap P x := by
  change (LinearMap.toMatrix' (goppaQuotMap P)).mulVecLin x = goppaQuotMap P x
  rw [LinearMap.mulVecLin_toMatrix']

/-- The kernel of `goppaParityMatrix P` is exactly `goppaCode P`. -/
theorem parityCheckCode_goppaParityMatrix (P : GoppaParams F n) :
    parityCheckCode (goppaParityMatrix P) = goppaCode P := by
  ext x
  rw [mem_parityCheckCode, goppaParityMatrix_mulVec]
  unfold goppaQuotMap
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    EmbeddingLike.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- `goppaParityMatrix P` has full row rank `r = goppaCodim P`. -/
theorem rank_goppaParityMatrix (P : GoppaParams F n) :
    (goppaParityMatrix P).rank = goppaCodim P := by
  have hfin := Cslib.Code.finrank_parityCheckCode_add_rank (goppaParityMatrix P)
  rw [parityCheckCode_goppaParityMatrix, Fintype.card_fin] at hfin
  have hdim : Module.finrank (ZMod 2) (goppaCode P) + goppaCodim P = n := goppaDim_add_codim P
  omega

/-- Code duality: `goppaGenMatrix P * (goppaParityMatrix P)ᵀ = 0`. -/
theorem goppaGenMatrix_mul_parityMatrix_transpose (P : GoppaParams F n) :
    goppaGenMatrix P * (goppaParityMatrix P).transpose = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  have hrow : (goppaGenMatrix P i) ∈ parityCheckCode (goppaParityMatrix P) := by
    rw [parityCheckCode_goppaParityMatrix]
    exact (goppaBasis P i).property
  have hdot := (mem_parityCheckCode_iff_forall_dotProduct.mp hrow) j
  simpa only [dotProduct, mul_comm] using hdot

private theorem vecMul_goppaGenMatrix_eq (P : GoppaParams F n) (m : Fin (goppaDim P) → ZMod 2) :
    m ᵥ* goppaGenMatrix P = ((goppaBasis P).equivFun.symm m).val := by
  ext j
  have hsum : (goppaBasis P).equivFun.symm m = ∑ i : Fin (goppaDim P), m i • goppaBasis P i := by
    rw [Module.Basis.equivFun_symm_apply]
  rw [hsum, Submodule.coe_sum, Finset.sum_apply, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [goppaGenMatrix, Matrix.of_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]

/-! ### Unique bounded-distance syndrome and generator decoders up to `t = deg(g)` -/

/-- Unique bounded-distance syndrome decoder for `goppaParityMatrix P` up to Hamming weight
`t = P.poly.natDegree`. -/
noncomputable def goppaSynDecode (P : GoppaParams F n)
    (s : Fin (goppaCodim P) → ZMod 2) : Option (Fin n → ZMod 2) :=
  open Classical in
  if h : ∃ e : Fin n → ZMod 2, hammingNorm e ≤ P.poly.natDegree ∧
      Cslib.Code.syndrome (goppaParityMatrix P) e = s then
    some h.choose
  else none

/-- Unique bounded-distance generator decoder for `goppaGenMatrix P` up to Hamming weight
`t = P.poly.natDegree`. -/
noncomputable def goppaDecode (P : GoppaParams F n)
    (v : Fin n → ZMod 2) : Option (Fin (goppaDim P) → ZMod 2) :=
  open Classical in
  (goppaSynDecode P (Cslib.Code.syndrome (goppaParityMatrix P) v)).bind fun e =>
    if h : v - e ∈ goppaCode P then some ((goppaBasis P).equivFun ⟨v - e, h⟩) else none

/-- **Unique bounded-distance syndrome decoding for binary Goppa codes**: whenever
`P.poly.Separable`, `goppaSynDecode P` recovers every error of Hamming weight
`≤ P.poly.natDegree` from its syndrome under `goppaParityMatrix P`. -/
theorem isSyndromeDecoder_goppaSynDecode (P : GoppaParams F n) (hsep : P.poly.Separable) :
    IsSyndromeDecoder (goppaParityMatrix P) P.poly.natDegree (goppaSynDecode P) := by
  intro e he
  classical
  have hex : ∃ e' : Fin n → ZMod 2, hammingNorm e' ≤ P.poly.natDegree ∧
      Cslib.Code.syndrome (goppaParityMatrix P) e' =
        Cslib.Code.syndrome (goppaParityMatrix P) e := ⟨e, he, rfl⟩
  unfold goppaSynDecode
  rw [dite_eq_left hex]
  congr 1
  obtain ⟨hwt, hsyn⟩ := hex.choose_spec
  have hmem : hex.choose - e ∈ goppaCode P := by
    rw [← parityCheckCode_goppaParityMatrix, mem_parityCheckCode, Matrix.mulVec_sub]
    have hmul : goppaParityMatrix P *ᵥ hex.choose = goppaParityMatrix P *ᵥ e :=
      (Cslib.Code.syndrome_eq _ _).symm.trans (hsyn.trans (Cslib.Code.syndrome_eq _ _))
    rw [hmul, sub_self]
  have hsyn_eq : goppaSyndrome P hex.choose = goppaSyndrome P e := by
    have hsub : hex.choose - e = hex.choose + e := by
      ext i
      exact CharTwo.sub_eq_add _ _
    rw [mem_goppaCode, hsub, goppaSyndrome_add] at hmem
    exact CharTwo.add_eq_zero.mp hmem
  exact goppaSyndrome_injOn_ball P hsep hwt he hsyn_eq

/-- **Unique bounded-distance generator decoding for binary Goppa codes**: whenever
`P.poly.Separable`, `goppaDecode P` recovers every message `m` from `m ᵥ* goppaGenMatrix P + e`
for every error `e` of Hamming weight `≤ P.poly.natDegree`. -/
theorem isBoundedDecoder_goppaDecode (P : GoppaParams F n) (hsep : P.poly.Separable) :
    IsBoundedDecoder (goppaGenMatrix P) P.poly.natDegree (goppaDecode P) := by
  intro m e he
  classical
  have hsyn : Cslib.Code.syndrome (goppaParityMatrix P) (m ᵥ* goppaGenMatrix P + e) =
      Cslib.Code.syndrome (goppaParityMatrix P) e :=
    syndrome_mcElieceEncrypt (goppaGenMatrix_mul_parityMatrix_transpose P) m e
  have hsub : m ᵥ* goppaGenMatrix P + e - e = m ᵥ* goppaGenMatrix P := add_sub_cancel_right _ _
  have hmem : m ᵥ* goppaGenMatrix P + e - e ∈ goppaCode P := by
    rw [hsub, ← parityCheckCode_goppaParityMatrix]
    exact vecMul_mem_parityCheckCode (goppaGenMatrix_mul_parityMatrix_transpose P) m
  unfold goppaDecode
  rw [hsyn, isSyndromeDecoder_goppaSynDecode P hsep e he, Option.bind_some, dite_eq_left hmem]
  congr 1
  have hval : (⟨m ᵥ* goppaGenMatrix P + e - e, hmem⟩ : goppaCode P) =
      (goppaBasis P).equivFun.symm m := by
    apply Subtype.ext
    dsimp only
    rw [hsub, vecMul_goppaGenMatrix_eq]
  rw [hval, LinearEquiv.apply_symm_apply]

/-! ### Genuine `McEliece.FiniteCode` instances from binary Goppa codes -/

/-- **Genuine `McEliece.FiniteCode` instance from any separable binary Goppa code `(L, g)`**
with decoding radius `t = P.poly.natDegree`. -/
@[expose] noncomputable def goppaFiniteCode (P : GoppaParams F n) (hsep : P.poly.Separable) :
    FiniteCode (goppaDim P) (goppaCodim P) n where
  G := goppaGenMatrix P
  H := goppaParityMatrix P
  t := P.poly.natDegree
  decode := goppaDecode P
  synDecode := goppaSynDecode P
  orth := goppaGenMatrix_mul_parityMatrix_transpose P
  rankH := rank_goppaParityMatrix P
  dim_add := goppaDim_add_codim P
  hdec := isBoundedDecoder_goppaDecode P hsep
  hsyn := isSyndromeDecoder_goppaSynDecode P hsep

/-- Genuine `McEliece.FiniteCode` instance from any square-free binary Goppa code over a perfect
characteristic-`2` field (including every finite field `𝔽_{2^m}`). -/
@[expose] noncomputable def goppaFiniteCodeOfSquarefree [PerfectField F]
    (P : GoppaParams F n) (hsq : Squarefree P.poly) :
    FiniteCode (goppaDim P) (goppaCodim P) n :=
  goppaFiniteCode P (PerfectField.separable_iff_squarefree.mpr hsq)

/-- Genuine `McEliece.FiniteCode` instance from any irreducible binary Goppa code over a perfect
characteristic-`2` field (including every finite field `𝔽_{2^m}`). -/
@[expose] noncomputable def goppaFiniteCodeOfIrreducible [PerfectField F]
    (P : GoppaParams F n) (hirr : Irreducible P.poly) :
    FiniteCode (goppaDim P) (goppaCodim P) n :=
  goppaFiniteCodeOfSquarefree P hirr.squarefree

@[simp, scoped grind =]
theorem goppaFiniteCode_t (P : GoppaParams F n) (hsep : P.poly.Separable) :
    (goppaFiniteCode P hsep).t = P.poly.natDegree := rfl

end GoppaMatrices

/-! ### Concrete binary irreducible Goppa `FiniteCode` and weight-`(t + 1)` failure witness -/

section ConcreteWitness

/-- Concrete `McEliece.FiniteCode` instance built from the binary irreducible Goppa code
`irreducibleGoppa3Params` (`L = ![1, α, α + 1]`, `g = X` over `GF4`, `t = 1`). -/
@[expose] noncomputable def irreducibleGoppa3FiniteCode :
    FiniteCode (goppaDim irreducibleGoppa3Params) (goppaCodim irreducibleGoppa3Params) 3 :=
  goppaFiniteCodeOfIrreducible irreducibleGoppa3Params irreducible_irreducibleGoppa3Params

/-- **Defensive counterexample (radius-`t + 1` syndrome decoding impossibility)**: for
`irreducibleGoppa3FiniteCode` (`t = 1`), no syndrome decoder for `H` can uniquely decode all errors
of weight `≤ t + 1 = 2`. -/
theorem not_isSyndromeDecoder_irreducibleGoppa3_two :
    ¬ ∃ dec : (Fin (goppaCodim irreducibleGoppa3Params) → ZMod 2) → Option (Fin 3 → ZMod 2),
      IsSyndromeDecoder irreducibleGoppa3FiniteCode.H
        (irreducibleGoppa3FiniteCode.t + 1) dec := by
  rintro ⟨dec, hdec⟩
  obtain ⟨hne, hw1, hw2, hsyn_eq⟩ := irreducibleGoppa3_weight_two_syndrome_collision
  set e₁ : Fin 3 → ZMod 2 := ![1, 0, 0]
  set e₂ : Fin 3 → ZMod 2 := ![0, 1, 1]
  have hmem : e₁ - e₂ ∈ parityCheckCode irreducibleGoppa3FiniteCode.H := by
    change e₁ - e₂ ∈ parityCheckCode (goppaParityMatrix irreducibleGoppa3Params)
    rw [parityCheckCode_goppaParityMatrix, mem_goppaCode]
    have hsub : e₁ - e₂ = e₁ + e₂ := by
      ext i
      exact CharTwo.sub_eq_add _ _
    rw [hsub, goppaSyndrome_add, hsyn_eq, CharTwo.add_self_eq_zero]
  have hH_eq : Cslib.Code.syndrome irreducibleGoppa3FiniteCode.H e₁ =
      Cslib.Code.syndrome irreducibleGoppa3FiniteCode.H e₂ := by
    rw [mem_parityCheckCode, Matrix.mulVec_sub, sub_eq_zero] at hmem
    rw [Cslib.Code.syndrome_eq, Cslib.Code.syndrome_eq]
    exact hmem
  have ht : irreducibleGoppa3FiniteCode.t = 1 := by
    rw [irreducibleGoppa3FiniteCode, goppaFiniteCodeOfIrreducible, goppaFiniteCodeOfSquarefree,
      goppaFiniteCode_t, irreducibleGoppa3Params_poly, Polynomial.natDegree_X]
  have h1 := hdec e₁ (by omega)
  have h2 := hdec e₂ (by omega)
  rw [hH_eq] at h1
  exact hne (Option.some.inj (h1.symm.trans h2))

end ConcreteWitness

end Cslib.Crypto.Protocols.McEliece.Goppa
