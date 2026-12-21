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
import Mathlib.Tactic.NormNum.Prime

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

private theorem hammingNorm_fst_ite {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (a₀ : α) (f : β → ZMod 2) :
    hammingNorm (fun r : α × β => if a₀ = r.1 then f r.2 else 0) = hammingNorm f := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₀
    (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm h]) (by simp)]
  simp only [↓reduceIte]

private theorem hgpFin_self_exists_logicals {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {u : Fin n → ZMod 2} (hu : u ∈ parityCheckCode H) (hu0 : u ≠ 0) :
    (∃ v ∈ parityCheckCode (hgpHZFin H H), v ∉ LinearMap.range (hgpHXFin H H)ᵀ.mulVecLin ∧
        hammingNorm v = hammingNorm u) ∧
      (∃ v ∈ parityCheckCode (hgpHXFin H H), v ∉ LinearMap.range (hgpHZFin H H)ᵀ.mulVecLin ∧
        hammingNorm v = hammingNorm u) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu0
  rw [mem_parityCheckCode] at hu
  let A : Matrix (Fin n) (Fin n) (ZMod 2) := vecMulVec (Pi.single i 1) u
  let v := (hgpVecEquiv r n r n).symm (A, 0)
  have hv : v ∈ parityCheckCode (hgpHZ H H) :=
    (mem_parityCheckCode_hgpHZ_iff H H v).mpr <| by
      simp [v, A, vecMulVec_mul, vecMul_transpose, hu]
  have hnt : v ∉ LinearMap.range (hgpHX H H)ᵀ.mulVecLin := fun h => by
    obtain ⟨C, hC⟩ := (mem_range_hgpHX_transpose_iff H H v).mp h
    have h0 : u ᵥ* A = 0 := by
      rw [show A = Hᵀ * C from by simpa [v] using congrArg Prod.fst hC,
        ← vecMul_vecMul, vecMul_transpose, hu, zero_vecMul]
    exact hi (by simpa [A, vecMul_vecMulVec] using congrFun h0 i)
  have hwt : hammingNorm v = hammingNorm u := by
    rw [hammingNorm_sum_type, ← hammingNorm_fst_ite i u]
    have h1 : (fun p => v (.inl p)) = fun p => if i = p.1 then u p.2 else 0 := funext fun ⟨_, _⟩ =>
      by simp [v, hgpVecEquiv_symm_inl, A, vecMulVec_apply, Pi.single_apply, eq_comm (a := i)]
    have h2 : (fun p => v (.inr p)) = 0 := funext fun ⟨_, _⟩ => hgpVecEquiv_symm_inr A 0 _ _
    simp [h1, h2]
  refine ⟨⟨v ∘ (hgpQubitEquiv r n r n).symm, ?_, ?_, (hammingNorm_comp_equiv _ v).trans hwt⟩,
    ⟨(v ∘ hgpSwapEquiv r n r n) ∘ (hgpQubitEquiv r n r n).symm, ?_, ?_,
      (hammingNorm_comp_equiv _ _).trans ((hammingNorm_comp_equiv _ v).trans hwt)⟩⟩
  · exact (mem_parityCheckCode_submatrix_equiv _ _ _ _).2 (by simpa [Function.comp_assoc] using hv)
  · exact mt (mem_range_transpose_submatrix_equiv _ _ _ _).1
      (by simpa [Function.comp_assoc] using hnt)
  · rw [hgpHXFin, mem_parityCheckCode_submatrix_equiv, hgpHX_eq_submatrix_hgpHZ,
      mem_parityCheckCode_submatrix_equiv]
    simpa [Function.comp_assoc] using hv
  · rw [hgpHZFin, mem_range_transpose_submatrix_equiv, hgpHZ_eq_submatrix_hgpHX,
      mem_range_transpose_submatrix_equiv]
    simpa [Function.comp_assoc] using hnt

end LogicalUpperBound

/-! ### Gilbert–Varshamov local code and full-row-rank extraction -/

section GilbertVarshamovAndFullRowRank

/-- Pure-`ℕ` generating-function bound via `Cslib.sum_range_choose_mul_pow_le`:
for `D ≥ 32`, `∑_{i ≤ ⌊D/32⌋} C(D, i) < 2 ^ ⌊D / 3⌋`. -/
private theorem sum_choose_lt_two_pow_div_three {D : ℕ} (hD : 32 ≤ D) :
    ∑ i ∈ Finset.range (D / 32 + 1), D.choose i < 2 ^ (D / 3) := by
  refine Nat.lt_of_mul_lt_mul_right (a := 16 ^ D) <|
    (Cslib.sum_range_choose_mul_pow_le 16 D (D / 32)).trans_lt <|
      lt_of_pow_lt_pow_left₀ 32 (by positivity) ?_
  calc (16 ^ (D / 32) * (16 + 1) ^ D) ^ 32
      = 16 ^ (D / 32 * 32) * ((16 + 1) ^ 32) ^ D := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm D 32, pow_mul (16 + 1)]
    _ < 16 ^ D * (8 * 16 ^ 32) ^ D :=
        Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega))
          (Nat.pow_lt_pow_left (by norm_num) (by omega)) (by positivity)
    _ ≤ (2 ^ (D / 3) * 16 ^ D) ^ 32 := by
        rw [mul_pow, ← mul_assoc, ← mul_pow, show 16 * 8 = 2 ^ 7 by norm_num, ← pow_mul,
          mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 32 D]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- **Gilbert–Varshamov parity-check matrix** [Varshamov1957] [MacWilliamsSloane1977]:
for every `D ≥ 32`, there exists a binary `⌊D / 3⌋ × D` parity-check matrix whose kernel has
minimum weight at least `D / 32`. -/
private theorem exists_gv_parityCheck_matrix {D : ℕ} (hD : 32 ≤ D) :
    ∃ H : Matrix (Fin (D / 3)) (Fin D) (ZMod 2),
      ∀ x : Fin D → ZMod 2, x ≠ 0 → H *ᵥ x = 0 → (1 / 32 : ℝ) * D ≤ hammingNorm x := by
  classical
  let S := Finset.univ.filter fun x : Fin D → ZMod 2 => x ≠ 0 ∧ hammingNorm x < D / 32 + 1
  obtain ⟨H, hH⟩ := exists_mulVec_ne_zero_of_card_lt (B := S) (by simp [S]) <|
    (card_filter_ne_zero_hammingNorm_lt D _).trans_lt <|
      (Finset.sum_le_sum_of_subset fun _ hi =>
        Finset.mem_range.2 (Finset.mem_Ico.1 hi).2).trans_lt (sum_choose_lt_two_pow_div_three hD)
  refine ⟨H, fun x hx0 hHx => ?_⟩
  have : D ≤ 32 * hammingNorm x := not_lt.mp fun h =>
    hH x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0, by omega⟩) hHx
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
  let _ := Fintype.ofInjective f hf_inj
  let e : Fin H.rank ≃ κ := (Fintype.equivFinOfCardEq <| by
    rw [← Matrix.finrank_span_range_row, ← hspan, finrank_span_eq_card hli]).symm
  let rows : Fin H.rank ↪ Fin r := ⟨f ∘ e, hf_inj.comp e.injective⟩
  have hrange : LinearMap.range (H.submatrix rows id)ᵀ.mulVecLin =
      LinearMap.range Hᵀ.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, Matrix.col_transpose, Matrix.col_transpose,
      ← hspan]
    exact congrArg _ (e.surjective.range_comp (H.row ∘ f))
  refine ⟨rows,
    by simp only [parityCheckCode, ← Cslib.BitString.orthogonal_range_transpose_mulVecLin, hrange],
    Submodule.finrank_eq_zero.mp ?_, fun j => BipartiteTanner.hammingNorm_submatrix_row_le Hᵀ _ j⟩
  have hdim := finrank_parityCheckCode_add_rank (H.submatrix rows id)ᵀ
  rw [← Matrix.finrank_range_mulVecLin, hrange, Matrix.finrank_range_mulVecLin,
    Matrix.rank_transpose, Fintype.card_fin] at hdim; omega

end GilbertVarshamovAndFullRowRank

/-! ### Concrete Tillich–Zémor `[[N, Θ(N), Θ(√N)]]` `O(1)`-LDPC family -/

section TillichZemorFamily

private theorem exists_tz_power :
    ∃ t : ℕ, (1 - 3 / (10 * (257 : ℝ) ^ 8)) ^ t ≤ 1 / 64 ∧ 1 ≤ t := by
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 64)
    (by norm_num : (1 - 3 / (10 * (257 : ℝ) ^ 8)) < 1)
  exact ⟨t, ht.le, Nat.pos_of_ne_zero fun h => by norm_num [h] at ht⟩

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
  simp [tzDegree]

private theorem nonempty_tzPortLabel : Nonempty tzPortLabel :=
  Fintype.card_pos_iff.mp (card_tzPortLabel.symm ▸ lt_trans (by decide) tzDegree_ge)

private noncomputable def tzPortEquiv : tzPortLabel ≃ Fin tzDegree :=
  Fintype.equivFinOfCardEq card_tzPortLabel

private noncomputable def tzBipartite (m : ℕ) : BipartiteRotationMap (Fin m) (Fin m) tzPortLabel :=
  ((RotationMap.arithmeticExpander m).pow tzPower).doubleCover

private theorem tzBipartite_singularValue_le (m : ℕ) :
    (tzBipartite m).nontrivialSingularValue ≤ 1 / 64 := by
  have := nonempty_tzPortLabel
  rw [tzBipartite, BipartiteRotationMap.nontrivialSingularValue_doubleCover]
  exact (RotationMap.spectralExpansion_pow_le _ _).trans <|
    (pow_le_pow_left₀ (RotationMap.arithmeticExpander m).spectralExpansion_nonneg
      (RotationMap.spectralExpansion_arithmeticExpander_le m) _).trans tzPower_spec.1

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
  have h := tzLocalCheck_dist (w ∘ tzPortEquiv.symm)
    (fun h0 => hw0 <| by simpa [Function.comp_assoc] using congrArg (· ∘ tzPortEquiv) h0)
    (mem_parityCheckCode.mp <| (mem_parityCheckCode_submatrix_equiv _ (.refl _) _ _).mp <|
      mem_parityCheckCode.mpr hHw)
  rwa [hammingNorm_comp_equiv, ← card_tzPortLabel] at h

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
    hammingNorm (tillichZemorBase m i) ≤ tzDegree :=
  ((hammingNorm_comp_equiv (tzRawColEquiv m).symm _).trans_le
    (BipartiteTanner.hammingNorm_checkMatrix_row_le _ _ _ _)).trans_eq card_tzPortLabel

/-- Every column of `tillichZemorBase m` has Hamming weight at most `tzDegree`. -/
theorem tillichZemorBase_col_le (m : ℕ) (j : Fin (m * tzDegree)) :
    hammingNorm (fun i => tillichZemorBase m i j) ≤ tzDegree := by
  refine ((Classical.choose_spec (exists_fullRowRank_submatrix (tzRawCheckFin m))).2.2 j).trans ?_
  set p := (tzRawColEquiv m).symm j
  refine (hammingNorm_comp_equiv (tzRawRowEquiv m).symm (fun r => tzRawCheck m r p)).trans_le ?_
  rw [hammingNorm_sum_type]
  exact (Nat.add_le_add
    ((hammingNorm_fst_ite p.1 (fun i => tzLocalCheckPort i p.2)).trans_le
      hammingNorm_le_card_fintype)
    ((hammingNorm_fst_ite ((tzBipartite m).toRight p).1
      (fun i => tzLocalCheckPort i ((tzBipartite m).toRight p).2)).trans_le
      hammingNorm_le_card_fintype)).trans (by simp only [Fintype.card_fin]; omega)

private theorem tzBaseRank_mul_three_le (m : ℕ) :
    3 * tzBaseRank m ≤ 2 * (m * tzDegree) := by
  nlinarith [show tzBaseRank m ≤ m * (tzDegree / 3) + m * (tzDegree / 3) by
    simpa only [tzBaseRank, Fintype.card_fin] using Matrix.rank_le_card_height (tzRawCheckFin m),
    Nat.mul_div_le tzDegree 3]

private theorem tzBaseRank_add_finrank (m : ℕ) :
    tzBaseRank m + Module.finrank (ZMod 2) (parityCheckCode (tillichZemorBase m)) =
      m * tzDegree := by
  have h2 := finrank_parityCheckCode_add_rank (tillichZemorBase m)ᵀ
  rw [tillichZemorBase_coker_bot, finrank_bot, add_zero, Matrix.rank_transpose,
    Fintype.card_fin] at h2
  simpa only [h2, Fintype.card_fin] using finrank_parityCheckCode_add_rank (tillichZemorBase m)

/-- Every nonzero classical codeword of `parityCheckCode (tillichZemorBase m)` has Hamming weight
at least `tzDistLB m`. -/
theorem tillichZemorBase_dist (m : ℕ) :
    ∀ u ∈ parityCheckCode (tillichZemorBase m), u ≠ 0 → tzDistLB m ≤ hammingNorm u := by
  intro u hu hu0
  have := nonempty_tzPortLabel
  rw [tillichZemorBase_parityCheckCode, tzRawCheckFin, mem_parityCheckCode_submatrix_equiv,
    tzRawCheck, BipartiteTanner.parityCheckCode_checkMatrix] at hu
  let hloc := fun w hw hw0 => tzLocalCheckPort_dist w hw0 (mem_parityCheckCode.mp hw)
  have hdist := BipartiteTanner.relDist_mul_sub_le_hammingNorm_of_submodule (tzBipartite m)
    (δ := 1 / 32) (lam := 1 / 64) (by norm_num) hloc hloc (tzBipartite_singularValue_le m) hu
    (fun h0 => hu0 <| by simpa [Function.comp_assoc] using congrArg (· ∘ (tzRawColEquiv m).symm) h0)
  rw [hammingNorm_comp_equiv, Fintype.card_prod, Fintype.card_fin, card_tzPortLabel] at hdist
  cast_linarith [show 2048 * tzDistLB m ≤ m * tzDegree from Nat.mul_div_le _ 2048]

/-- **CSS orthogonality** of the Tillich–Zémor family: `tzHX m * (tzHZ m)ᵀ = 0`. -/
theorem tzHX_mul_tzHZ_transpose (m : ℕ) : tzHX m * (tzHZ m)ᵀ = 0 :=
  hgpHXFin_mul_hgpHZFin_transpose (tillichZemorBase m) (tillichZemorBase m)

/-- Physical qubit count bounds: `(m * tzDegree) ^ 2 ≤ tzNumQubits m ≤ 2 * (m * tzDegree) ^ 2`. -/
theorem tzNumQubits_bounds (m : ℕ) :
    (m * tzDegree) ^ 2 ≤ tzNumQubits m ∧ tzNumQubits m ≤ 2 * (m * tzDegree) ^ 2 := by
  have hr : tzBaseRank m ≤ m * tzDegree := by linarith [tzBaseRank_mul_three_le m]
  simpa only [tzNumQubits, sq] using ⟨Nat.le_add_right _ _, by linarith [Nat.mul_le_mul hr hr]⟩

/-- For every `m ≥ 1`, the `m`-th Tillich–Zémor code has strictly positive total check count. -/
theorem tzNumChecks_pos (m : ℕ) (hm : 1 ≤ m) : 0 < tzNumChecksX m + tzNumChecksZ m := by
  have hn : 8192 ≤ m * tzDegree := by nlinarith [tzDegree_ge_8192]
  have hr : 0 < tzBaseRank m := Nat.pos_of_ne_zero fun hr0 => by
    have hlb := tillichZemorBase_dist m (Pi.single ⟨0, by omega⟩ 1)
      (mem_parityCheckCode.mpr <| funext fun i => absurd i.isLt (by omega))
      (Function.ne_iff.mpr ⟨⟨0, by omega⟩, by simp⟩)
    simp [tzDistLB, hammingNorm, Pi.single_apply, Finset.filter_eq'] at hlb; omega
  simp only [tzNumChecksX, tzNumChecksZ]; nlinarith

/-- For every `m ≥ 1`, the distance lower bound `tzDistLB m` is at least `1`. -/
theorem tzDistLB_pos (m : ℕ) (hm : 1 ≤ m) : 1 ≤ tzDistLB m := by
  have : 2048 < m * tzDegree := by nlinarith [tzDegree_ge]
  simp only [tzDistLB]; omega

/-- Constant X-check row weight bound: every row of `tzHX m` has weight at most `2 * tzDegree`. -/
theorem hammingNorm_tzHX_row_le (m : ℕ) (i : Fin (tzNumChecksX m)) :
    hammingNorm (tzHX m i) ≤ 2 * tzDegree :=
  (hammingNorm_hgpHXFin_row_le (tillichZemorBase m) (tillichZemorBase m)
    (tillichZemorBase_row_le m) (tillichZemorBase_col_le m) i).trans_eq (two_mul _).symm

/-- Constant Z-check row weight bound: every row of `tzHZ m` has weight at most `2 * tzDegree`. -/
theorem hammingNorm_tzHZ_row_le (m : ℕ) (j : Fin (tzNumChecksZ m)) :
    hammingNorm (tzHZ m j) ≤ 2 * tzDegree :=
  (hammingNorm_hgpHZFin_row_le (tillichZemorBase m) (tillichZemorBase m)
    (tillichZemorBase_row_le m) (tillichZemorBase_col_le m) j).trans_eq (two_mul _).symm

/-- Constant X-check column weight bound: every column of `tzHX m` has weight at most `tzDegree`. -/
theorem hammingNorm_tzHX_col_le (m : ℕ) (q : Fin (tzNumQubits m)) :
    hammingNorm (fun i => tzHX m i q) ≤ tzDegree :=
  (hammingNorm_hgpHXFin_col_le (tillichZemorBase m) (tillichZemorBase m)
    (tillichZemorBase_col_le m) (tillichZemorBase_row_le m) q).trans_eq (max_self _)

/-- Constant Z-check column weight bound: every column of `tzHZ m` has weight at most `tzDegree`. -/
theorem hammingNorm_tzHZ_col_le (m : ℕ) (q : Fin (tzNumQubits m)) :
    hammingNorm (fun j => tzHZ m j q) ≤ tzDegree :=
  (hammingNorm_hgpHZFin_col_le (tillichZemorBase m) (tillichZemorBase m)
    (tillichZemorBase_col_le m) (tillichZemorBase_row_le m) q).trans_eq (max_self _)

/-- **Linear logical rate `K ≥ N / 18`**: `tzNumQubits m ≤ 18 * (dim ker tzHZ - rank tzHX)`. -/
theorem tz_rate_lb (m : ℕ) :
    tzNumQubits m ≤ 18 * (Module.finrank (ZMod 2) (parityCheckCode (tzHZ m)) - (tzHX m).rank) := by
  have hk : Module.finrank (ZMod 2) (parityCheckCode (tzHZ m)) - (tzHX m).rank =
      Module.finrank (ZMod 2) (parityCheckCode (tillichZemorBase m)) *
        Module.finrank (ZMod 2) (parityCheckCode (tillichZemorBase m)) := by
    have h := hgpFin_kunneth_finrank (tillichZemorBase m) (tillichZemorBase m)
    rwa [tillichZemorBase_coker_bot, finrank_bot, mul_zero, add_zero] at h
  have hle : m * tzDegree ≤ 3 * Module.finrank (ZMod 2) (parityCheckCode (tillichZemorBase m)) := by
    linarith [tzBaseRank_add_finrank m, tzBaseRank_mul_three_le m]
  rw [hk]
  nlinarith [Nat.mul_le_mul hle hle, (tzNumQubits_bounds m).2]

/-- For every `m ≥ 1`, the `m`-th Tillich–Zémor code encodes at least one logical qubit:
`(tzHX m).rank < dim (parityCheckCode (tzHZ m))`. -/
theorem tz_rank_lt_finrank (m : ℕ) (hm : 1 ≤ m) :
    (tzHX m).rank < Module.finrank (ZMod 2) (parityCheckCode (tzHZ m)) :=
  Nat.sub_pos_iff_lt.mp <| Nat.pos_of_mul_pos_left <|
    (sq_pos_of_pos (Nat.mul_pos hm (Nat.zero_lt_of_lt tzDegree_ge))).trans_le
      ((tzNumQubits_bounds m).1.trans (tz_rate_lb m))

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
  · have hr0 : tzBaseRank 0 = 0 := by linarith [tzBaseRank_mul_three_le 0]
    simp [tzNumQubits, hr0, tzDistLB]
  · have hsqrt : Real.sqrt (tzNumQubits m : ℝ) ≤ (3 / 2 : ℝ) * (m * tzDegree : ℕ) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by cast_nlinarith [(tzNumQubits_bounds m).2]⟩
    have : 8192 ≤ m * tzDegree := by nlinarith [tzDegree_ge_8192]
    have : 3 * (m * tzDegree) ≤ 8192 * tzDistLB m := by simp only [tzDistLB]; omega
    cast_linarith

private theorem tz_exists_logicals_le_sqrt (m : ℕ) (hm : 1 ≤ m) :
    (∃ v ∈ parityCheckCode (tzHZ m), v ∉ LinearMap.range (tzHX m)ᵀ.mulVecLin ∧
        (hammingNorm v : ℝ) ≤ Real.sqrt (tzNumQubits m : ℝ)) ∧
      (∃ v ∈ parityCheckCode (tzHX m), v ∉ LinearMap.range (tzHZ m)ᵀ.mulVecLin ∧
        (hammingNorm v : ℝ) ≤ Real.sqrt (tzNumQubits m : ℝ)) := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := parityCheckCode (tillichZemorBase m)) <| mt Submodule.finrank_eq_zero.mpr (by
      nlinarith [tzBaseRank_add_finrank m, tzBaseRank_mul_three_le m, tzDegree_ge])
  have hle : (hammingNorm u : ℝ) ≤ Real.sqrt (tzNumQubits m : ℝ) := Real.le_sqrt_of_sq_le <| by
    exact_mod_cast (Nat.pow_le_pow_left
      (by simpa using hammingNorm_le_card_fintype (x := u)) 2).trans (tzNumQubits_bounds m).1
  obtain ⟨⟨vZ, hvZ, hntZ, hwtZ⟩, ⟨vX, hvX, hntX, hwtX⟩⟩ := hgpFin_self_exists_logicals hu hu0
  exact ⟨⟨vZ, hvZ, hntZ, hwtZ ▸ hle⟩, ⟨vX, hvX, hntX, hwtX ▸ hle⟩⟩

/-- **`O(√N)` upper bound on the `Z`-check (`X`-logical) distance**: for `m ≥ 1`, some nontrivial
`X`-type logical vector has Hamming weight at most `√(tzNumQubits m)`. With `tz_distZ` and
`tz_sqrt_le_distLB`, the minimum weight of such a vector is `Θ(√N)`. -/
theorem tz_distZ_le_sqrt (m : ℕ) (hm : 1 ≤ m) :
    ∃ v ∈ parityCheckCode (tzHZ m), v ∉ LinearMap.range (tzHX m)ᵀ.mulVecLin ∧
      (hammingNorm v : ℝ) ≤ Real.sqrt (tzNumQubits m : ℝ) :=
  (tz_exists_logicals_le_sqrt m hm).1

/-- **`O(√N)` upper bound on the `X`-check (`Z`-logical) distance**: for `m ≥ 1`, some nontrivial
`Z`-type logical vector has Hamming weight at most `√(tzNumQubits m)`. With `tz_distX` and
`tz_sqrt_le_distLB`, the minimum weight of such a vector is `Θ(√N)`. -/
theorem tz_distX_le_sqrt (m : ℕ) (hm : 1 ≤ m) :
    ∃ v ∈ parityCheckCode (tzHX m), v ∉ LinearMap.range (tzHZ m)ᵀ.mulVecLin ∧
      (hammingNorm v : ℝ) ≤ Real.sqrt (tzNumQubits m : ℝ) :=
  (tz_exists_logicals_le_sqrt m hm).2

end TillichZemorFamily

end Cslib.Code
