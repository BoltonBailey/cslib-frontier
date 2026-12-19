/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.HypergraphProduct.Basic
public import Mathlib.Analysis.Real.Sqrt

import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteTanner
import CslibFrontier.Foundations.Data.Code.BallVolume
import CslibFrontier.Foundations.Data.Code.HypergraphProduct.Internal
import CslibFrontier.Foundations.Data.Code.HypergraphProduct.KunnethDistance
import CslibFrontier.Foundations.Data.Code.Varshamov
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Tillich–Zémor `[[N, Θ(N), Θ(√N)]]` Quantum LDPC Family

Constructs a concrete `noncomputable` `O(1)`-LDPC `[[N, Θ(N), Θ(√N)]]` binary CSS family
(`Cslib.Code.tzHX`, `Cslib.Code.tzHZ`) as the self-hypergraph product of full-row-rank bipartite
Tanner codes [SipserSpielman1996] on powered `RotationMap.arithmeticExpander` graphs
[ReingoldVadhanWigderson2002] with a constant-size Gilbert–Varshamov local code
[Varshamov1957; MacWilliamsSloane1977]. While `RotationMap.arithmeticExpander` is executable on
`Fin m`, the `tz*` definitions use `Classical.choose` for the walk power, port numbering, GV local
check matrix, and per-`m` full-row-rank row extraction.

## Main definitions

* `Cslib.Code.tzDegree`, `Cslib.Code.tzBaseRank`, `Cslib.Code.tillichZemorBase`,
  `Cslib.Code.tzNumQubits`, `Cslib.Code.tzNumChecksX`, `Cslib.Code.tzNumChecksZ`,
  `Cslib.Code.tzHX`, `Cslib.Code.tzHZ`, `Cslib.Code.tzDistLB`: concrete `noncomputable`
  `[[N, Θ(N), Θ(√N)]]` `O(1)`-LDPC CSS parity-check family.

## Main results

* `Cslib.Code.tzDegree_ge`, `Cslib.Code.tillichZemorBase_coker_bot`,
  `Cslib.Code.tillichZemorBase_row_le`, `Cslib.Code.tillichZemorBase_col_le`,
  `Cslib.Code.tillichZemorBase_dist`: full-row-rank expander Tanner base code properties.
* `Cslib.Code.tzHX_mul_tzHZ_transpose`, `Cslib.Code.tzNumQubits_bounds`,
  `Cslib.Code.tzNumChecks_pos`, `Cslib.Code.tzDistLB_pos`,
  `Cslib.Code.hammingNorm_tzHX_row_le`, `Cslib.Code.hammingNorm_tzHZ_row_le`,
  `Cslib.Code.hammingNorm_tzHX_col_le`, `Cslib.Code.hammingNorm_tzHZ_col_le`: CSS orthogonality,
  parameter bounds, and `O(1)`-LDPC weights.
* `Cslib.Code.tz_rate_lb`, `Cslib.Code.tz_rank_lt_finrank`, `Cslib.Code.tz_distZ`,
  `Cslib.Code.tz_distX`, `Cslib.Code.tz_sqrt_le_distLB`, `Cslib.Code.tz_distZ_le_sqrt`,
  `Cslib.Code.tz_distX_le_sqrt`: linear logical rate `K ≥ N / 18` and matching `Θ(√N)` distance.

## References

* [J.-P. Tillich, G. Zémor, *Quantum LDPC codes with positive rate and minimum distance
  proportional to the square root of the blocklength*][TillichZemor2014]
* [M. Sipser, D. A. Spielman, *Expander codes*][SipserSpielman1996]
* [R. R. Varshamov, *Estimate of the number of signals in error correcting codes*][Varshamov1957]
* [O. Reingold, S. Vadhan, A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*][ReingoldVadhanWigderson2002]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
-/

public section

namespace Cslib.Code

open Matrix Finset HypergraphProduct.Internal

/-! ### Low-weight logical witnesses for distance upper bounds -/

section LogicalUpperBound

private theorem exists_logicalX_hammingNorm_eq {r₁ n₁ r₂ n₂ : ℕ}
    {H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    {x : Fin n₁ → ZMod 2} {u : Fin n₂ → ZMod 2}
    (hx : x ∈ parityCheckCode H₁) (hx0 : x ≠ 0) (hu : u ∈ parityCheckCode H₂) (hu0 : u ≠ 0) :
    ∃ v ∈ parityCheckCode (hgpHZ H₁ H₂), v ∉ LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin ∧
      hammingNorm v = hammingNorm u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu0
  rw [mem_parityCheckCode] at hx hu
  let A : Matrix (Fin n₁) (Fin n₂) (ZMod 2) := vecMulVec (Pi.single i 1) u
  refine ⟨(hgpVecEquiv r₁ n₁ r₂ n₂).symm (A, 0), ?_, ?_, ?_⟩
  · rw [mem_parityCheckCode_hgpHZ_iff, LinearEquiv.apply_symm_apply]
    simp only [A, vecMulVec_mul, vecMul_transpose, hu, vecMulVec_zero, Matrix.mul_zero, add_zero]
  · rw [mem_range_hgpHX_transpose_iff, LinearEquiv.apply_symm_apply]
    rintro ⟨C, hC⟩
    have h : x ᵥ* A = 0 := by
      rw [show A = H₁ᵀ * C from congrArg Prod.fst hC, ← vecMul_vecMul, vecMul_transpose, hx,
        zero_vecMul]
    have hij := congrFun h j
    simp only [A, vecMul_vecMulVec, dotProduct_single, mul_one, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, mul_eq_zero] at hij
    exact hij.elim hi hj
  · rw [hammingNorm_sum_type]
    simp only [hgpVecEquiv_symm_inl, hgpVecEquiv_symm_inr, Matrix.zero_apply, hammingNorm,
      Finset.card_filter, Fintype.sum_prod_type, A, vecMulVec_apply, Pi.single_apply, ne_eq,
      not_true_eq_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [h]) (by simp)]
    simp only [↓reduceIte, one_mul]

private theorem hgpFin_self_exists_logicalX {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {u : Fin n → ZMod 2} (hu : u ∈ parityCheckCode H) (hu0 : u ≠ 0) :
    ∃ v ∈ parityCheckCode (hgpHZFin H H), v ∉ LinearMap.range (hgpHXFin H H)ᵀ.mulVecLin ∧
      hammingNorm v = hammingNorm u := by
  obtain ⟨v, hv, hnt, hwt⟩ := exists_logicalX_hammingNorm_eq hu hu0 hu hu0
  refine ⟨v ∘ (hgpQubitEquiv r n r n).symm, ?_, ?_, (hammingNorm_comp_equiv _ v).trans hwt⟩
  · rw [hgpHZFin, mem_parityCheckCode_submatrix_equiv]
    simpa only [Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      using hv
  · rw [hgpHXFin, mem_range_transpose_submatrix_equiv]
    simpa only [Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      using hnt

private theorem hgpFin_self_exists_logicalZ {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {u : Fin n → ZMod 2} (hu : u ∈ parityCheckCode H) (hu0 : u ≠ 0) :
    ∃ v ∈ parityCheckCode (hgpHXFin H H), v ∉ LinearMap.range (hgpHZFin H H)ᵀ.mulVecLin ∧
      hammingNorm v = hammingNorm u := by
  obtain ⟨v, hv, hnt, hwt⟩ := exists_logicalX_hammingNorm_eq hu hu0 hu hu0
  refine ⟨(v ∘ hgpSwapEquiv r n r n) ∘ (hgpQubitEquiv r n r n).symm, ?_, ?_,
    (hammingNorm_comp_equiv _ _).trans ((hammingNorm_comp_equiv _ v).trans hwt)⟩
  · rw [hgpHXFin, mem_parityCheckCode_submatrix_equiv, hgpHX_eq_submatrix_hgpHZ,
      mem_parityCheckCode_submatrix_equiv]
    simpa only [Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self, Equiv.self_comp_symm,
      Function.comp_id] using hv
  · rw [hgpHZFin, mem_range_transpose_submatrix_equiv, hgpHZ_eq_submatrix_hgpHX,
      mem_range_transpose_submatrix_equiv]
    simpa only [Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self, Equiv.self_comp_symm,
      Function.comp_id] using hnt

end LogicalUpperBound

/-! ### Gilbert–Varshamov local code and full-row-rank extraction -/

section GilbertVarshamovAndFullRowRank

/-- Pure-`ℕ` generating-function bound via `Cslib.sum_range_choose_mul_pow_le`:
for `D ≥ 32`, `∑_{i ≤ ⌊D/32⌋} C(D, i) < 2 ^ ⌊D / 3⌋`. -/
private theorem sum_choose_lt_two_pow_div_three {D : ℕ} (hD : 32 ≤ D) :
    ∑ i ∈ Finset.range (D / 32 + 1), D.choose i < 2 ^ (D / 3) := by
  set q := D / 32
  set r := D % 32
  have h17 : 17 ^ 32 < 8 * 16 ^ 32 := by norm_num
  have hr : 17 ^ r < 8 * 16 ^ r :=
    Nat.lt_of_mul_lt_mul_right (a := 16 ^ (32 - r)) <|
      calc 17 ^ r * 16 ^ (32 - r)
          ≤ 17 ^ r * 17 ^ (32 - r) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = 17 ^ 32 := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        _ < 8 * 16 ^ 32 := h17
        _ = 8 * 16 ^ r * 16 ^ (32 - r) := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
  have hq : (16 * 17 ^ 32) ^ q < (2 ^ 7 * 16 ^ 32) ^ q :=
    Nat.pow_lt_pow_left (by linarith) (by omega)
  refine Nat.lt_of_mul_lt_mul_right (a := 16 ^ D) <|
    (Cslib.sum_range_choose_mul_pow_le 16 D q).trans_lt ?_
  calc 16 ^ q * (16 + 1) ^ D
      = (16 * 17 ^ 32) ^ q * 17 ^ r := by
        rw [show 16 + 1 = 17 by rfl, show D = 32 * q + r by omega, pow_add, pow_mul, mul_pow]
        ring
    _ < (2 ^ 7 * 16 ^ 32) ^ q * (8 * 16 ^ r) := Nat.mul_lt_mul_of_lt_of_lt hq hr
    _ = 2 ^ (7 * q + 3) * 16 ^ D := by
        rw [show D = 32 * q + r by omega, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]
        ring
    _ ≤ 2 ^ (D / 3) * 16 ^ D :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- **Gilbert–Varshamov parity-check matrix** [Varshamov1957] [MacWilliamsSloane1977]:
for every `D ≥ 32`, there exists a binary `⌊D / 3⌋ × D` parity-check matrix whose kernel has
minimum weight at least `D / 32`. -/
private theorem exists_gv_parityCheck_matrix {D : ℕ} (hD : 32 ≤ D) :
    ∃ H : Matrix (Fin (D / 3)) (Fin D) (ZMod 2),
      ∀ x : Fin D → ZMod 2, x ≠ 0 → H *ᵥ x = 0 → (1 / 32 : ℝ) * D ≤ hammingNorm x := by
  classical
  let S : Finset (Fin D → ZMod 2) :=
    Finset.univ.filter fun x => x ≠ 0 ∧ hammingNorm x < D / 32 + 1
  have hS_card : #S < 2 ^ (D / 3) := by
    rw [show #S = ∑ i ∈ Finset.Ico 1 (D / 32 + 1), D.choose i from
      card_filter_ne_zero_hammingNorm_lt D (D / 32 + 1)]
    exact (Finset.sum_le_sum_of_subset
      (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)).trans_lt
      (sum_choose_lt_two_pow_div_three hD)
  obtain ⟨H, hH⟩ := exists_mulVec_ne_zero_of_card_lt (B := S) (by simp [S]) hS_card
  refine ⟨H, fun x hx0 hHx => ?_⟩
  have hgt : D / 32 < hammingNorm x := by
    by_contra hle
    exact hH x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0, by omega⟩) hHx
  have hnat : D ≤ 32 * hammingNorm x := by omega
  cast_linarith

/-- **Full-row-rank submatrix extraction**: every binary matrix
`H : Matrix (Fin r) (Fin n) (ZMod 2)` contains `H.rank` rows forming a submatrix
`H' := H.submatrix rows id` with the same parity-check code, trivial cokernel
(`parityCheckCode H'ᵀ = ⊥`), and non-increasing column weights. -/
private theorem exists_fullRowRank_submatrix {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) :
    ∃ rows : Fin H.rank ↪ Fin r,
      parityCheckCode (H.submatrix rows id) = parityCheckCode H ∧
      parityCheckCode (H.submatrix rows id)ᵀ = ⊥ ∧
      (∀ j, hammingNorm (fun i => (H.submatrix rows id) i j) ≤
        hammingNorm (fun i => H i j)) := by
  classical
  obtain ⟨κ, f, hf_inj, hspan, hli⟩ := exists_linearIndependent' (ZMod 2) H.row
  have : Finite κ := Finite.of_injective f hf_inj
  let _ : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = H.rank := by
    rw [← Matrix.finrank_span_range_row, ← hspan, finrank_span_eq_card hli]
  let e : Fin H.rank ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let rows : Fin H.rank ↪ Fin r := ⟨f ∘ e, hf_inj.comp e.injective⟩
  let H' : Matrix (Fin H.rank) (Fin n) (ZMod 2) := H.submatrix rows id
  have hrange : LinearMap.range H'ᵀ.mulVecLin = LinearMap.range Hᵀ.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, Matrix.col_transpose, Matrix.col_transpose,
      ← hspan]
    exact congrArg _ (e.surjective.range_comp (H.row ∘ f))
  have hcode : parityCheckCode H' = parityCheckCode H := by
    rw [parityCheckCode, parityCheckCode, ← Cslib.BitString.orthogonal_range_transpose_mulVecLin H',
      ← Cslib.BitString.orthogonal_range_transpose_mulVecLin H, hrange]
  have hcoker : parityCheckCode H'ᵀ = ⊥ := by
    have hrank' : H'ᵀ.rank = H.rank := by
      rw [← Matrix.finrank_range_mulVecLin, hrange, Matrix.finrank_range_mulVecLin,
        Matrix.rank_transpose]
    have hdim := finrank_parityCheckCode_add_rank H'ᵀ
    rw [hrank', Fintype.card_fin] at hdim
    exact Submodule.finrank_eq_zero.mp (by omega)
  exact ⟨rows, hcode, hcoker, fun j => BipartiteTanner.hammingNorm_submatrix_row_le Hᵀ rows j⟩

end GilbertVarshamovAndFullRowRank

/-! ### Concrete Tillich–Zémor `[[N, Θ(N), Θ(√N)]]` `O(1)`-LDPC family -/

section TillichZemorFamily

private theorem exists_tz_power :
    ∃ t : ℕ, (1 - 3 / (10 * (257 : ℝ) ^ 8)) ^ t ≤ 1 / 64 ∧ 1 ≤ t := by
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 64)
    (by norm_num : (1 - 3 / (10 * (257 : ℝ) ^ 8)) < 1)
  refine ⟨t, ht.le, ?_⟩
  by_contra h0
  rw [show t = 0 by omega, pow_zero] at ht
  norm_num at ht

private noncomputable def tzPower : ℕ :=
  Classical.choose exists_tz_power

private theorem tzPower_spec :
    (1 - 3 / (10 * (257 : ℝ) ^ 8)) ^ tzPower ≤ 1 / 64 ∧ 1 ≤ tzPower :=
  Classical.choose_spec exists_tz_power

/-- Constant bipartite Tanner degree `D_TZ = (2 * 257 ^ 12) ^ t₀` of the concrete `noncomputable`
Tillich–Zémor family. -/
noncomputable def tzDegree : ℕ :=
  (2 * 257 ^ 12) ^ tzPower

private theorem tzDegree_ge_8192 : 8192 ≤ tzDegree :=
  (by norm_num : 8192 ≤ 2 * 257 ^ 12).trans
    (Nat.le_self_pow (Nat.ne_of_gt tzPower_spec.2) _)

/-- The constant degree `tzDegree` strictly exceeds `2048`. -/
theorem tzDegree_ge : 2048 < tzDegree :=
  lt_of_lt_of_le (by decide) tzDegree_ge_8192

private abbrev tzPortLabel : Type :=
  Fin tzPower → RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257

private theorem card_tzPortLabel : Fintype.card tzPortLabel = tzDegree := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  rw [Fintype.card_fun, Fintype.card_fin,
    RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm]
  rfl

private theorem nonempty_tzPortLabel : Nonempty tzPortLabel :=
  Fintype.card_pos_iff.mp (card_tzPortLabel.symm ▸ lt_trans (by decide) tzDegree_ge)

private noncomputable def tzPortEquiv : tzPortLabel ≃ Fin tzDegree :=
  Fintype.equivFinOfCardEq card_tzPortLabel

private noncomputable def tzBipartite (m : ℕ) : BipartiteRotationMap (Fin m) (Fin m) tzPortLabel :=
  ((RotationMap.arithmeticExpander m).pow tzPower).doubleCover

private theorem tzBipartite_singularValue_le (m : ℕ) :
    (tzBipartite m).nontrivialSingularValue ≤ 1 / 64 := by
  have : Nonempty tzPortLabel := nonempty_tzPortLabel
  rw [tzBipartite, BipartiteRotationMap.nontrivialSingularValue_doubleCover]
  calc ((RotationMap.arithmeticExpander m).pow tzPower).spectralExpansion
      ≤ (RotationMap.arithmeticExpander m).spectralExpansion ^ tzPower :=
        RotationMap.spectralExpansion_pow_le _ tzPower
    _ ≤ (1 - 3 / (10 * (257 : ℝ) ^ 8)) ^ tzPower :=
        pow_le_pow_left₀ (RotationMap.arithmeticExpander m).spectralExpansion_nonneg
          (RotationMap.spectralExpansion_arithmeticExpander_le m) tzPower
    _ ≤ 1 / 64 := tzPower_spec.1

private noncomputable def tzLocalCheck : Matrix (Fin (tzDegree / 3)) (Fin tzDegree) (ZMod 2) :=
  Classical.choose (exists_gv_parityCheck_matrix (le_trans (by decide) tzDegree_ge_8192))

private theorem tzLocalCheck_dist (x : Fin tzDegree → ZMod 2) (hx0 : x ≠ 0)
    (hHx : tzLocalCheck *ᵥ x = 0) : (1 / 32 : ℝ) * tzDegree ≤ hammingNorm x :=
  Classical.choose_spec (exists_gv_parityCheck_matrix (le_trans (by decide) tzDegree_ge_8192))
    x hx0 hHx

private noncomputable def tzLocalCheckPort : Matrix (Fin (tzDegree / 3)) tzPortLabel (ZMod 2) :=
  tzLocalCheck.submatrix id tzPortEquiv

private theorem tzLocalCheckPort_dist (w : tzPortLabel → ZMod 2) (hw0 : w ≠ 0)
    (hHw : tzLocalCheckPort *ᵥ w = 0) :
    (1 / 32 : ℝ) * Fintype.card tzPortLabel ≤ hammingNorm w := by
  have hmem : w ∘ tzPortEquiv.symm ∈ parityCheckCode tzLocalCheck :=
    (mem_parityCheckCode_submatrix_equiv tzLocalCheck (Equiv.refl _) tzPortEquiv w).mp
      (mem_parityCheckCode.mpr hHw)
  have hne : w ∘ tzPortEquiv.symm ≠ 0 := fun h0 => hw0 (by
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Pi.zero_comp] using
      congrArg (· ∘ tzPortEquiv) h0)
  have hd := tzLocalCheck_dist (w ∘ tzPortEquiv.symm) hne (mem_parityCheckCode.mp hmem)
  rwa [hammingNorm_comp_equiv, ← card_tzPortLabel] at hd

private noncomputable def tzRawCheck (m : ℕ) :
    Matrix (Fin m × Fin (tzDegree / 3) ⊕ Fin m × Fin (tzDegree / 3)) (Fin m × tzPortLabel)
      (ZMod 2) :=
  BipartiteTanner.checkMatrix (tzBipartite m) tzLocalCheckPort tzLocalCheckPort

private noncomputable def tzRawRowEquiv (m : ℕ) :
    (Fin m × Fin (tzDegree / 3) ⊕ Fin m × Fin (tzDegree / 3)) ≃
      Fin (m * (tzDegree / 3) + m * (tzDegree / 3)) :=
  (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

private noncomputable def tzRawColEquiv (m : ℕ) : Fin m × tzPortLabel ≃ Fin (m * tzDegree) :=
  ((Equiv.refl (Fin m)).prodCongr tzPortEquiv).trans finProdFinEquiv

private noncomputable def tzRawCheckFin (m : ℕ) :
    Matrix (Fin (m * (tzDegree / 3) + m * (tzDegree / 3))) (Fin (m * tzDegree)) (ZMod 2) :=
  (tzRawCheck m).submatrix (tzRawRowEquiv m).symm (tzRawColEquiv m).symm

/-- Rank of the `m`-th classical expander Tanner base parity-check matrix. -/
noncomputable def tzBaseRank (m : ℕ) : ℕ :=
  (tzRawCheckFin m).rank

private noncomputable def tzBaseRows (m : ℕ) :
    Fin (tzBaseRank m) ↪ Fin (m * (tzDegree / 3) + m * (tzDegree / 3)) :=
  Classical.choose (exists_fullRowRank_submatrix (tzRawCheckFin m))

/-- Full-row-rank `O(1)`-LDPC classical bipartite Tanner parity-check matrix of the Tillich–Zémor
family. -/
noncomputable def tillichZemorBase (m : ℕ) :
    Matrix (Fin (tzBaseRank m)) (Fin (m * tzDegree)) (ZMod 2) :=
  (tzRawCheckFin m).submatrix (tzBaseRows m) id

/-- Number of physical qubits `N(m) = n² + r²` of the `m`-th Tillich–Zémor code. -/
@[expose]
noncomputable def tzNumQubits (m : ℕ) : ℕ :=
  (m * tzDegree) * (m * tzDegree) + tzBaseRank m * tzBaseRank m

/-- Number of X-checks `r * n` of the `m`-th Tillich–Zémor code. -/
@[expose]
noncomputable def tzNumChecksX (m : ℕ) : ℕ :=
  tzBaseRank m * (m * tzDegree)

/-- Number of Z-checks `n * r` of the `m`-th Tillich–Zémor code. -/
@[expose]
noncomputable def tzNumChecksZ (m : ℕ) : ℕ :=
  (m * tzDegree) * tzBaseRank m

/-- X-check matrix of the concrete `noncomputable` `[[N, Θ(N), Θ(√N)]]` `O(1)`-LDPC Tillich–Zémor
family [TillichZemor2014] (built from `RotationMap.arithmeticExpander` using `Classical.choose` for
the constant-size GV local code and per-`m` full-row-rank extraction). -/
@[expose]
noncomputable def tzHX (m : ℕ) : Matrix (Fin (tzNumChecksX m)) (Fin (tzNumQubits m)) (ZMod 2) :=
  hgpHXFin (tillichZemorBase m) (tillichZemorBase m)

/-- Z-check matrix of the concrete `noncomputable` `[[N, Θ(N), Θ(√N)]]` `O(1)`-LDPC Tillich–Zémor
family [TillichZemor2014]. -/
@[expose]
noncomputable def tzHZ (m : ℕ) : Matrix (Fin (tzNumChecksZ m)) (Fin (tzNumQubits m)) (ZMod 2) :=
  hgpHZFin (tillichZemorBase m) (tillichZemorBase m)

/-- Closed-form minimum-distance lower bound `⌊m * tzDegree / 2048⌋` of the `m`-th Tillich–Zémor
code. -/
@[expose]
noncomputable def tzDistLB (m : ℕ) : ℕ :=
  m * tzDegree / 2048

private theorem tillichZemorBase_parityCheckCode (m : ℕ) :
    parityCheckCode (tillichZemorBase m) = parityCheckCode (tzRawCheckFin m) :=
  (Classical.choose_spec (exists_fullRowRank_submatrix (tzRawCheckFin m))).1

/-- The base parity-check matrix `tillichZemorBase m` has full row rank (`ker Hᵀ = ⊥`). -/
theorem tillichZemorBase_coker_bot (m : ℕ) :
    parityCheckCode (tillichZemorBase m)ᵀ = ⊥ :=
  (Classical.choose_spec (exists_fullRowRank_submatrix (tzRawCheckFin m))).2.1

/-- Every row of `tillichZemorBase m` has Hamming weight at most `tzDegree`. -/
theorem tillichZemorBase_row_le (m : ℕ) (i : Fin (tzBaseRank m)) :
    hammingNorm (tillichZemorBase m i) ≤ tzDegree := by
  have heq : tillichZemorBase m i =
      tzRawCheck m ((tzRawRowEquiv m).symm (tzBaseRows m i)) ∘ (tzRawColEquiv m).symm := rfl
  rw [heq, hammingNorm_comp_equiv]
  simpa only [tzRawCheck, card_tzPortLabel] using
    BipartiteTanner.hammingNorm_checkMatrix_row_le (tzBipartite m) tzLocalCheckPort
      tzLocalCheckPort _

private theorem hammingNorm_fst_ite_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (a₀ : α) (f : β → ZMod 2) :
    hammingNorm (fun r : α × β => if a₀ = r.1 then f r.2 else 0) ≤ Fintype.card β := by
  have heq : hammingNorm (fun r : α × β => if a₀ = r.1 then f r.2 else 0) = hammingNorm f := by
    simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a₀
      (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm h]) (by simp)]
    simp only [↓reduceIte]
  exact heq ▸ hammingNorm_le_card_fintype

private theorem hammingNorm_checkMatrix_col_le {L R D ιL ιR : Type*}
    [Fintype L] [Fintype R] [Fintype ιL] [Fintype ιR] [DecidableEq L] [DecidableEq R]
    (B : BipartiteRotationMap L R D) (HL : Matrix ιL D (ZMod 2)) (HR : Matrix ιR D (ZMod 2))
    (p : L × D) :
    hammingNorm (fun r => BipartiteTanner.checkMatrix B HL HR r p) ≤
      Fintype.card ιL + Fintype.card ιR := by
  rw [hammingNorm_sum_type]
  exact Nat.add_le_add (hammingNorm_fst_ite_le p.1 (fun i => HL i p.2))
    (hammingNorm_fst_ite_le (B.toRight p).1 (fun i => HR i (B.toRight p).2))

/-- Every column of `tillichZemorBase m` has Hamming weight at most `tzDegree`. -/
theorem tillichZemorBase_col_le (m : ℕ) (j : Fin (m * tzDegree)) :
    hammingNorm (fun i => tillichZemorBase m i j) ≤ tzDegree := by
  refine ((Classical.choose_spec (exists_fullRowRank_submatrix (tzRawCheckFin m))).2.2 j).trans ?_
  have heq : (fun i => tzRawCheckFin m i j) =
      (fun r => tzRawCheck m r ((tzRawColEquiv m).symm j)) ∘ (tzRawRowEquiv m).symm := rfl
  rw [heq, hammingNorm_comp_equiv]
  have hle := hammingNorm_checkMatrix_col_le (tzBipartite m) tzLocalCheckPort tzLocalCheckPort
    ((tzRawColEquiv m).symm j)
  rw [Fintype.card_fin] at hle
  change hammingNorm (fun r => BipartiteTanner.checkMatrix (tzBipartite m) tzLocalCheckPort
    tzLocalCheckPort r ((tzRawColEquiv m).symm j)) ≤ tzDegree
  omega

private theorem tzBaseRank_mul_three_le (m : ℕ) :
    3 * tzBaseRank m ≤ 2 * (m * tzDegree) := by
  have hle : tzBaseRank m ≤ m * (tzDegree / 3) + m * (tzDegree / 3) := by
    simpa only [tzBaseRank, Fintype.card_fin] using Matrix.rank_le_card_height (tzRawCheckFin m)
  have hm_div : 3 * (m * (tzDegree / 3)) ≤ m * tzDegree := by
    calc 3 * (m * (tzDegree / 3)) = m * (3 * (tzDegree / 3)) := by ring
      _ ≤ m * tzDegree := Nat.mul_le_mul_left m (Nat.mul_div_le tzDegree 3)
  omega

private theorem tzBaseRank_add_finrank (m : ℕ) :
    tzBaseRank m + Module.finrank (ZMod 2) (parityCheckCode (tillichZemorBase m)) =
      m * tzDegree := by
  have h1 := finrank_parityCheckCode_add_rank (tillichZemorBase m)
  have h2 := finrank_parityCheckCode_add_rank (tillichZemorBase m)ᵀ
  rw [tillichZemorBase_coker_bot, finrank_bot, add_zero, Matrix.rank_transpose,
    Fintype.card_fin] at h2
  rw [h2, Fintype.card_fin] at h1
  exact h1

/-- Every nonzero classical codeword of `parityCheckCode (tillichZemorBase m)` has Hamming weight
at least `tzDistLB m`. -/
theorem tillichZemorBase_dist (m : ℕ) :
    ∀ u ∈ parityCheckCode (tillichZemorBase m), u ≠ 0 → tzDistLB m ≤ hammingNorm u := by
  intro u hu hu0
  have : Nonempty tzPortLabel := nonempty_tzPortLabel
  rw [tillichZemorBase_parityCheckCode, tzRawCheckFin, mem_parityCheckCode_submatrix_equiv] at hu
  have hu'_mem : u ∘ (tzRawColEquiv m).symm.symm ∈
      BipartiteTanner.submodule (tzBipartite m) (parityCheckCode tzLocalCheckPort)
        (parityCheckCode tzLocalCheckPort) := by
    rwa [← BipartiteTanner.parityCheckCode_checkMatrix]
  have hu'_ne : u ∘ (tzRawColEquiv m).symm.symm ≠ 0 := fun h0 => hu0 (by
    simpa only [Equiv.symm_symm, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
      Pi.zero_comp] using congrArg (· ∘ (tzRawColEquiv m).symm) h0)
  have hdist := BipartiteTanner.relDist_mul_sub_le_hammingNorm_of_submodule (tzBipartite m)
    (δ := 1 / 32) (lam := 1 / 64) (by norm_num)
    (fun w hw hw0 => tzLocalCheckPort_dist w hw0 (mem_parityCheckCode.mp hw))
    (fun w hw hw0 => tzLocalCheckPort_dist w hw0 (mem_parityCheckCode.mp hw))
    (tzBipartite_singularValue_le m) hu'_mem hu'_ne
  rw [hammingNorm_comp_equiv, Fintype.card_prod, Fintype.card_fin, card_tzPortLabel] at hdist
  have hlb : (tzDistLB m : ℝ) ≤ (1 / 32 : ℝ) * (1 / 32 - 1 / 64) * ↑(m * tzDegree) := by
    have hmul : 2048 * tzDistLB m ≤ m * tzDegree := Nat.mul_div_le (m * tzDegree) 2048
    cast_linarith
  exact_mod_cast hlb.trans hdist

/-- **CSS orthogonality** of the Tillich–Zémor family: `tzHX m * (tzHZ m)ᵀ = 0`. -/
theorem tzHX_mul_tzHZ_transpose (m : ℕ) : tzHX m * (tzHZ m)ᵀ = 0 :=
  hgpHXFin_mul_hgpHZFin_transpose (tillichZemorBase m) (tillichZemorBase m)

/-- Physical qubit count bounds: `(m * tzDegree) ^ 2 ≤ tzNumQubits m ≤ 2 * (m * tzDegree) ^ 2`. -/
theorem tzNumQubits_bounds (m : ℕ) :
    (m * tzDegree) ^ 2 ≤ tzNumQubits m ∧ tzNumQubits m ≤ 2 * (m * tzDegree) ^ 2 := by
  have hr : tzBaseRank m ≤ m * tzDegree := by
    have h := tzBaseRank_mul_three_le m
    omega
  have hr2 := Nat.mul_le_mul hr hr
  simp only [tzNumQubits, sq]
  omega

/-- For every `m ≥ 1`, the `m`-th Tillich–Zémor code has strictly positive total check count. -/
theorem tzNumChecks_pos (m : ℕ) (hm : 1 ≤ m) : 0 < tzNumChecksX m + tzNumChecksZ m := by
  have hn_pos : 0 < m * tzDegree := Nat.mul_pos (by omega) (lt_trans (by decide) tzDegree_ge)
  have hr_pos : 0 < tzBaseRank m := by
    by_contra hr0
    have hker_top : parityCheckCode (tillichZemorBase m) = ⊤ := by
      have h := tzBaseRank_add_finrank m
      exact Submodule.eq_top_of_finrank_eq
        ((by omega : Module.finrank (ZMod 2) (parityCheckCode (tillichZemorBase m)) =
          m * tzDegree).trans (Module.finrank_fin_fun (ZMod 2)).symm)
    let e0 : Fin (m * tzDegree) → ZMod 2 := Function.update 0 ⟨0, hn_pos⟩ 1
    have he0_wt : hammingNorm e0 = 1 := by
      rw [← hammingDist_zero_left]
      exact hammingDist_update_of_ne (by decide : (0 : ZMod 2) ≠ 1)
    have hlb := tillichZemorBase_dist m e0 (hker_top.symm ▸ Submodule.mem_top)
      (hammingNorm_pos_iff.mp (by omega))
    have hmn : 8192 ≤ m * tzDegree :=
      (by simpa only [one_mul] using tzDegree_ge_8192 : 8192 ≤ 1 * tzDegree).trans
        (Nat.mul_le_mul_right tzDegree hm)
    simp only [tzDistLB] at hlb
    omega
  have h1 : 0 < tzBaseRank m * (m * tzDegree) := Nat.mul_pos hr_pos hn_pos
  simp only [tzNumChecksX, tzNumChecksZ]
  omega

/-- For every `m ≥ 1`, the distance lower bound `tzDistLB m` is at least `1`. -/
theorem tzDistLB_pos (m : ℕ) (hm : 1 ≤ m) : 1 ≤ tzDistLB m := by
  have hmn : 2048 < m * tzDegree :=
    (by simpa only [one_mul] using tzDegree_ge : 2048 < 1 * tzDegree).trans_le
      (Nat.mul_le_mul_right tzDegree hm)
  simp only [tzDistLB]
  omega

/-- Constant X-check row weight bound: every row of `tzHX m` has weight at most `2 * tzDegree`. -/
theorem hammingNorm_tzHX_row_le (m : ℕ) (i : Fin (tzNumChecksX m)) :
    hammingNorm (tzHX m i) ≤ 2 * tzDegree := by
  have h := hammingNorm_hgpHXFin_row_le (tillichZemorBase m) (tillichZemorBase m)
    (tillichZemorBase_row_le m) (tillichZemorBase_col_le m) i
  change hammingNorm (hgpHXFin (tillichZemorBase m) (tillichZemorBase m) i) ≤ 2 * tzDegree
  omega

/-- Constant Z-check row weight bound: every row of `tzHZ m` has weight at most `2 * tzDegree`. -/
theorem hammingNorm_tzHZ_row_le (m : ℕ) (j : Fin (tzNumChecksZ m)) :
    hammingNorm (tzHZ m j) ≤ 2 * tzDegree := by
  have h := hammingNorm_hgpHZFin_row_le (tillichZemorBase m) (tillichZemorBase m)
    (tillichZemorBase_row_le m) (tillichZemorBase_col_le m) j
  change hammingNorm (hgpHZFin (tillichZemorBase m) (tillichZemorBase m) j) ≤ 2 * tzDegree
  omega

/-- Constant X-check column weight bound: every column of `tzHX m` has weight at most `tzDegree`. -/
theorem hammingNorm_tzHX_col_le (m : ℕ) (q : Fin (tzNumQubits m)) :
    hammingNorm (fun i => tzHX m i q) ≤ tzDegree := by
  change hammingNorm (fun i => hgpHXFin (tillichZemorBase m) (tillichZemorBase m) i q) ≤ tzDegree
  simpa only [max_self] using hammingNorm_hgpHXFin_col_le (tillichZemorBase m)
    (tillichZemorBase m) (tillichZemorBase_col_le m) (tillichZemorBase_row_le m) q

/-- Constant Z-check column weight bound: every column of `tzHZ m` has weight at most `tzDegree`. -/
theorem hammingNorm_tzHZ_col_le (m : ℕ) (q : Fin (tzNumQubits m)) :
    hammingNorm (fun j => tzHZ m j q) ≤ tzDegree := by
  change hammingNorm (fun j => hgpHZFin (tillichZemorBase m) (tillichZemorBase m) j q) ≤ tzDegree
  simpa only [max_self] using hammingNorm_hgpHZFin_col_le (tillichZemorBase m)
    (tillichZemorBase m) (tillichZemorBase_col_le m) (tillichZemorBase_row_le m) q

/-- **Linear logical rate `K ≥ N / 18`**: `tzNumQubits m ≤ 18 * (dim ker tzHZ - rank tzHX)`. -/
theorem tz_rate_lb (m : ℕ) :
    tzNumQubits m ≤ 18 * (Module.finrank (ZMod 2) (parityCheckCode (tzHZ m)) - (tzHX m).rank) := by
  have hkunneth := hgpFin_kunneth_finrank (tillichZemorBase m) (tillichZemorBase m)
  rw [tillichZemorBase_coker_bot, finrank_bot, mul_zero, add_zero] at hkunneth
  change tzNumQubits m ≤
    18 * (Module.finrank (ZMod 2) (parityCheckCode (hgpHZFin _ _)) - (hgpHXFin _ _).rank)
  rw [hkunneth]
  set k := Module.finrank (ZMod 2) (parityCheckCode (tillichZemorBase m))
  have h1 := tzBaseRank_add_finrank m
  have h3r := tzBaseRank_mul_three_le m
  have hn2_le : (m * tzDegree) ^ 2 ≤ 9 * (k * k) := by
    calc (m * tzDegree) ^ 2 = (m * tzDegree) * (m * tzDegree) := sq _
      _ ≤ (3 * k) * (3 * k) := Nat.mul_le_mul (by omega) (by omega)
      _ = 9 * (k * k) := by ring
  have hN_le := (tzNumQubits_bounds m).2
  omega

/-- For every `m ≥ 1`, the `m`-th Tillich–Zémor code encodes at least one logical qubit:
`(tzHX m).rank < dim (parityCheckCode (tzHZ m))`. -/
theorem tz_rank_lt_finrank (m : ℕ) (hm : 1 ≤ m) :
    (tzHX m).rank < Module.finrank (ZMod 2) (parityCheckCode (tzHZ m)) := by
  have hrate := tz_rate_lb m
  have hlb := (tzNumQubits_bounds m).1
  have hn_pos : 0 < m * tzDegree := Nat.mul_pos (by omega) (lt_trans (by decide) tzDegree_ge)
  have hsq_pos : 0 < (m * tzDegree) ^ 2 := by positivity
  omega

/-- **Square-root `Z`-check (`X`-logical) distance**: every nontrivial `X`-type logical vector
`v ∈ ker (tzHZ m) \ im (tzHX m)ᵀ` of `(tzHX m, tzHZ m)` has Hamming weight at least `tzDistLB m`. -/
theorem tz_distZ (m : ℕ) {v : Fin (tzNumQubits m) → ZMod 2}
    (hv : v ∈ parityCheckCode (tzHZ m)) (hnt : v ∉ LinearMap.range (tzHX m)ᵀ.mulVecLin) :
    tzDistLB m ≤ hammingNorm v :=
  hgpFin_self_distZ (tillichZemorBase m) (tillichZemorBase_coker_bot m)
    (tillichZemorBase_dist m) hv hnt

/-- **Square-root `X`-check (`Z`-logical) distance**: every nontrivial `Z`-type logical vector
`v ∈ ker (tzHX m) \ im (tzHZ m)ᵀ` of `(tzHX m, tzHZ m)` has Hamming weight at least `tzDistLB m`. -/
theorem tz_distX (m : ℕ) {v : Fin (tzNumQubits m) → ZMod 2}
    (hv : v ∈ parityCheckCode (tzHX m)) (hnt : v ∉ LinearMap.range (tzHZ m)ᵀ.mulVecLin) :
    tzDistLB m ≤ hammingNorm v :=
  hgpFin_self_distX (tillichZemorBase m) (tillichZemorBase_coker_bot m)
    (tillichZemorBase_dist m) hv hnt

/-- Asymptotic `Ω(√N)` distance scaling: `√(tzNumQubits m) / 4096 ≤ tzDistLB m`. The matching
`O(√N)` upper bounds are `tz_distZ_le_sqrt` and `tz_distX_le_sqrt`. -/
theorem tz_sqrt_le_distLB (m : ℕ) :
    Real.sqrt (tzNumQubits m : ℝ) / 4096 ≤ (tzDistLB m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hr0 : tzBaseRank 0 = 0 := by
      have h := Matrix.rank_le_card_width (tzRawCheckFin 0)
      rw [Fintype.card_fin] at h
      simpa only [tzBaseRank, zero_mul, Nat.le_zero] using h
    simp only [tzNumQubits, hr0, zero_mul, add_zero, tzDistLB, Nat.zero_div, Nat.cast_zero,
      Real.sqrt_zero, zero_div, le_refl]
  · set n := m * tzDegree
    have hn_ge : 8192 ≤ n :=
      (by simpa only [one_mul] using tzDegree_ge_8192 : 8192 ≤ 1 * tzDegree).trans
        (Nat.mul_le_mul_right tzDegree hm)
    have hsqrt : Real.sqrt (tzNumQubits m : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) := by
      rw [Real.sqrt_le_iff]
      have hN : tzNumQubits m ≤ 2 * n ^ 2 := (tzNumQubits_bounds m).2
      exact ⟨by positivity, by cast_nlinarith⟩
    have hdiv_nat : 3 * n ≤ 8192 * tzDistLB m := by
      simp only [tzDistLB]
      omega
    cast_linarith

private theorem exists_mem_tillichZemorBase_le_sqrt (m : ℕ) (hm : 1 ≤ m) :
    ∃ u ∈ parityCheckCode (tillichZemorBase m), u ≠ 0 ∧
      (hammingNorm u : ℝ) ≤ Real.sqrt (tzNumQubits m : ℝ) := by
  have hne : parityCheckCode (tillichZemorBase m) ≠ ⊥ := by
    intro hbot
    have hn : 0 < m * tzDegree := Nat.mul_pos hm (lt_trans (by decide) tzDegree_ge)
    have h1 := tzBaseRank_add_finrank m
    have h3 := tzBaseRank_mul_three_le m
    rw [hbot, finrank_bot] at h1
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨u, hu, hu0, Real.le_sqrt_of_sq_le ?_⟩
  have hle : hammingNorm u ≤ m * tzDegree := by
    simpa only [Fintype.card_fin] using hammingNorm_le_card_fintype (x := u)
  exact_mod_cast (Nat.pow_le_pow_left hle 2).trans (tzNumQubits_bounds m).1

/-- **`O(√N)` upper bound on the `Z`-check (`X`-logical) distance**: for `m ≥ 1`, some nontrivial
`X`-type logical vector has Hamming weight at most `√(tzNumQubits m)`. With `tz_distZ` and
`tz_sqrt_le_distLB`, the minimum weight of such a vector is `Θ(√N)`. -/
theorem tz_distZ_le_sqrt (m : ℕ) (hm : 1 ≤ m) :
    ∃ v ∈ parityCheckCode (tzHZ m), v ∉ LinearMap.range (tzHX m)ᵀ.mulVecLin ∧
      (hammingNorm v : ℝ) ≤ Real.sqrt (tzNumQubits m : ℝ) := by
  obtain ⟨u, hu, hu0, hle⟩ := exists_mem_tillichZemorBase_le_sqrt m hm
  obtain ⟨v, hv, hnt, hwt⟩ := hgpFin_self_exists_logicalX hu hu0
  exact ⟨v, hv, hnt, hwt ▸ hle⟩

/-- **`O(√N)` upper bound on the `X`-check (`Z`-logical) distance**: for `m ≥ 1`, some nontrivial
`Z`-type logical vector has Hamming weight at most `√(tzNumQubits m)`. With `tz_distX` and
`tz_sqrt_le_distLB`, the minimum weight of such a vector is `Θ(√N)`. -/
theorem tz_distX_le_sqrt (m : ℕ) (hm : 1 ≤ m) :
    ∃ v ∈ parityCheckCode (tzHX m), v ∉ LinearMap.range (tzHZ m)ᵀ.mulVecLin ∧
      (hammingNorm v : ℝ) ≤ Real.sqrt (tzNumQubits m : ℝ) := by
  obtain ⟨u, hu, hu0, hle⟩ := exists_mem_tillichZemorBase_le_sqrt m hm
  obtain ⟨v, hv, hnt, hwt⟩ := hgpFin_self_exists_logicalZ hu hu0
  exact ⟨v, hv, hnt, hwt ▸ hle⟩

end TillichZemorFamily

end Cslib.Code
