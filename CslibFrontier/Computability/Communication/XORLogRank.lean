/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.ParityDecisionTree
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Computability.Communication.SubspaceSampling
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog

/-!
# Tsang–Wong–Xie–Zhang XOR Log-Rank and Parity Decision Tree Upper Bound

This module re-exports the parity decision tree, Fourier folding, and monochromatic affine
subspace submodules and proves the exact XOR matrix-rank identities and top-level
[TsangWongXieZhang2013] upper bounds relating Fourier sparsity, parity decision tree complexity,
real communication-matrix rank, and deterministic communication complexity of XOR-composed
Boolean functions `F(x, y) = f (x + y)` on `ι → Bool`:

* `CslibFrontier.Computability.Communication.ParityDecisionTree`: `ParityDecisionTree`,
  complexity `PDT(f)`, and the `2`-bit XOR protocol simulation `D^{cc}(f ∘ XOR) ≤ 2 · PDT(f)`.
* `CslibFrontier.Computability.Communication.FourierFolding`: `fourierSupport`,
  `fourierSparsity`, `fourierSparsitySign`, `spectralNorm`, affine coset Fourier restriction,
  and constant-coset folding collapse.
* `CslibFrontier.Computability.Communication.SubspaceSampling`: low-codimension monochromatic
  affine subspace existence (`exists_const_affineSubspace_of_fourierSparsity`).

## Main results

* `Cslib.Communication.rank_xorMatrix_eq`, `.rank_communicationMatrix_xor_eq`,
  `.rank_signMatrix_xor_eq`: exact real rank of `M_{f ∘ XOR}` equals Fourier sparsity.
* `Cslib.Communication.parityDecisionTree_complexity_real_le`,
  `.parityDecisionTree_complexity_le`: `PDT(f) ≤ 20 · ⌊√s⌋ · ⌈log₂(s + 1)⌉`.
* `Cslib.Communication.ecomplexityFun_xor_le_sqrt_rank_log`,
  `.ecomplexityFun_xor_le_sqrt_rank_clog`: `D^{cc}(f ∘ XOR) ≤ 60 · ⌊√r⌋ · (⌈log₂(r + 1)⌉ + 1)`
  and `≤ 180 · ⌊√r⌋ · ⌈log₂ r⌉` for `2 ≤ r = rank(M_{f ∘ XOR})`.

## References

* [H. Y. Tsang, C. H. Wong, N. Xie, S. Zhang, *Fourier Sparsity, Spectral Norm, and the
  Log-Rank Conjecture*][TsangWongXieZhang2013]
-/

public section

namespace Cslib.Communication

open Finset BitString
open scoped BigOperators Matrix

/-! ### Exact XOR matrix rank identities -/

section XORRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real XOR matrix `M_{x, y} = g (x + y)` has rank equal to `#(fourierSupport g)`. -/
theorem rank_xorMatrix_eq (g : (ι → Bool) → ℝ) :
    (Matrix.of fun x y : ι → Bool => g (x + y)).rank = #(fourierSupport g) := by
  classical
  let H : Matrix (ι → Bool) (Finset ι) ℝ := Matrix.of fun x S => BitString.chi ℝ S x
  let D : Matrix (Finset ι) (Finset ι) ℝ := Matrix.diagonal (BitString.fourierCoeff g)
  let c : ℝ := (2 : ℝ) ^ Fintype.card ι
  have hc : c ≠ 0 := by positivity
  let L : Matrix (Finset ι) (ι → Bool) ℝ := c⁻¹ • Hᵀ
  have hHTH : Hᵀ * H = c • (1 : Matrix (Finset ι) (Finset ι) ℝ) := by
    ext S T
    simp only [Matrix.mul_apply, Matrix.transpose_apply, H, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hexp : (𝔼 x : ι → Bool, BitString.chi ℝ S x * BitString.chi ℝ T x) =
        if S = T then 1 else 0 := BitString.expect_chi_mul_chi S T
    rw [Fintype.expect_eq_sum_div_card] at hexp
    have hcard : (Fintype.card (ι → Bool) : ℝ) = c := by simp [c]
    rw [hcard, div_eq_iff hc] at hexp
    rw [hexp]
    split_ifs <;> ring
  have hLH : L * H = 1 := by
    rw [show L = c⁻¹ • Hᵀ from rfl, Matrix.smul_mul, hHTH, smul_smul, inv_mul_cancel₀ hc,
      one_smul]
  have hHL : Hᵀ * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, hLH, Matrix.transpose_one]
  have hM : Matrix.of (fun x y : ι → Bool => g (x + y)) = H * D * Hᵀ := by
    ext x y
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, H, D,
      Matrix.diagonal_apply]
    have hsum := BitString.sum_fourierCoeff_mul_chi g (x + y)
    rw [← hsum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hmul : ∑ S' : Finset ι, BitString.chi ℝ S' x *
        (if S' = S then BitString.fourierCoeff g S' else 0) =
        BitString.chi ℝ S x * BitString.fourierCoeff g S := by
      rw [Finset.sum_eq_single S]
      · simp
      · intro S' _ hne
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ S) hmem
    rw [hmul, BitString.chi_add]
    ring
  have hD : L * Matrix.of (fun x y : ι → Bool => g (x + y)) * Lᵀ = D := by
    rw [hM, Matrix.mul_assoc L (H * D * Hᵀ) Lᵀ, Matrix.mul_assoc (H * D) Hᵀ Lᵀ, hHL,
      Matrix.mul_one, ← Matrix.mul_assoc L H D, hLH, Matrix.one_mul]
  have hle₁ : (Matrix.of fun x y : ι → Bool => g (x + y)).rank ≤ D.rank := by
    rw [hM]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hle₂ : D.rank ≤ (Matrix.of fun x y : ι → Bool => g (x + y)).rank := by
    rw [← hD]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hrD : D.rank = #(fourierSupport g) := by
    rw [Matrix.rank_diagonal, fourierSupport, Fintype.card_subtype]
  exact (le_antisymm hle₁ hle₂).trans hrD

/-- **Exact XOR communication-matrix rank identity** ([TsangWongXieZhang2013]): the real
communication-matrix rank of `fun x y => f (x + y)` equals the `0/1`-Fourier sparsity
`fourierSparsity f`. -/
theorem rank_communicationMatrix_xor_eq (f : (ι → Bool) → Bool) :
    (communicationMatrix ℝ fun x y : ι → Bool => f (x + y)).rank = fourierSparsity f := by
  have hmat : (communicationMatrix ℝ fun x y : ι → Bool => f (x + y)) =
      Matrix.of (fun x y : ι → Bool => BitString.bitVal ℝ (f (x + y))) := by
    ext x y
    simp [communicationMatrix_apply, BitString.bitVal]
  rw [hmat, rank_xorMatrix_eq (fun x : ι → Bool => BitString.bitVal ℝ (f x)), fourierSparsity]

/-- **Exact XOR sign-matrix rank identity** ([TsangWongXieZhang2013]): the real sign-matrix rank
of `fun x y => f (x + y)` equals the `±1`-Fourier sparsity `fourierSparsitySign f`. -/
theorem rank_signMatrix_xor_eq (f : (ι → Bool) → Bool) :
    (signMatrix ℝ fun x y : ι → Bool => f (x + y)).rank = fourierSparsitySign f := by
  have hmat : (signMatrix ℝ fun x y : ι → Bool => f (x + y)) =
      Matrix.of (fun x y : ι → Bool => BitString.signVal (f (x + y))) := by
    ext x y
    simp [signMatrix_apply, BitString.signVal]
  rw [hmat, rank_xorMatrix_eq (fun x : ι → Bool => BitString.signVal (f x)), fourierSparsitySign]

end XORRank

/-! ### Tsang–Wong–Xie–Zhang PDT and XOR Log-Rank Upper Bounds -/

section UpperBounds

/-- A Boolean function with `fourierSparsitySign f = 1` is either constant or a single parity
(or its negation), hence has `ParityDecisionTree.complexity f ≤ 1`. -/
private theorem complexity_le_one_of_fourierSparsitySign_eq_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → Bool) → Bool) (hs : fourierSparsitySign f = 1) :
    ParityDecisionTree.complexity f ≤ 1 := by
  let supp := fourierSupport fun x => BitString.signVal (f x)
  obtain ⟨S₀, hS₀⟩ := Finset.card_eq_one.mp hs
  have hsupp_eq : supp = {S₀} := hS₀
  have hzero : ∀ S ≠ S₀, BitString.fourierCoeff (fun x => BitString.signVal (f x)) S = 0 := by
    intro S hne
    have hmem : S ∉ supp := by
      rw [hsupp_eq]
      simp [hne]
    simp only [supp, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] at hmem
    exact hmem
  have hsq : BitString.fourierCoeff (fun x => BitString.signVal (f x)) S₀ ^ 2 = 1 := by
    have hsum := BitString.sum_fourierCoeff_sq_signVal f
    rw [Finset.sum_eq_single S₀ (fun S _ hne => by simp [hzero S hne])
      (fun hmem => absurd (Finset.mem_univ S₀) hmem)] at hsum
    exact hsum
  have hval : BitString.fourierCoeff (fun x => BitString.signVal (f x)) S₀ = 1 ∨
      BitString.fourierCoeff (fun x => BitString.signVal (f x)) S₀ = -1 := sq_eq_one_iff.mp hsq
  have hchi : ∀ x : ι → Bool, BitString.signVal (f x) =
      BitString.fourierCoeff (fun z => BitString.signVal (f z)) S₀ * BitString.chi ℝ S₀ x := by
    intro x
    have hex := BitString.sum_fourierCoeff_mul_chi (fun z => BitString.signVal (f z)) x
    rw [← hex, Finset.sum_eq_single S₀ (fun S _ hne => by simp [hzero S hne])
      (fun hmem => absurd (Finset.mem_univ S₀) hmem)]
  have hex : ∃ b : Bool, ∀ x : ι → Bool,
      BitString.signVal (f x) = BitString.signVal b * BitString.chi ℝ S₀ x := by
    rcases hval with h1 | hm1
    · exact ⟨false, fun x => by simpa [h1] using hchi x⟩
    · exact ⟨true, fun x => by simpa [hm1] using hchi x⟩
  obtain ⟨b, hb⟩ := hex
  refine (ParityDecisionTree.complexity_le_of_computes
    (t := .node S₀ (.leaf b) (.leaf (!b))) (fun x => ?_)).trans
      (by simp [ParityDecisionTree.depth])
  have hx := hb x
  rw [BitString.chi_eq_signVal_parityOn] at hx
  simp only [ParityDecisionTree.eval]
  cases b <;> cases hp : parityOn S₀ x <;> cases hfx : f x <;>
    simp [hp, hfx] at hx ⊢ <;> norm_num at hx

/-- Base case `s = 1` of the real-valued TWXZ13 PDT upper bound. -/
private theorem pdt_real_le_of_fourierSparsitySign_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (hs1 : fourierSparsitySign f = 1) :
    (ParityDecisionTree.complexity f : ℝ) ≤
      10 * √(fourierSparsitySign f : ℝ) * (Nat.clog 2 (fourierSparsitySign f + 1) : ℝ) := by
  have hr1 : (ParityDecisionTree.complexity f : ℝ) ≤ 1 := by
    exact_mod_cast complexity_le_one_of_fourierSparsitySign_eq_one f hs1
  have hclog : Nat.clog 2 2 = 1 := by decide
  rw [hs1, Nat.cast_one, Real.sqrt_one, show 1 + 1 = 2 from rfl, hclog, Nat.cast_one]
  linarith

private theorem sqrt_le_two_mul_natSqrt {n : ℕ} (hn : 1 ≤ n) :
    √(n : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
  have hle : √(n : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      exact_mod_cast (show n ≤ (Nat.sqrt n + 1) ^ 2 by simpa [sq] using (Nat.lt_succ_sqrt' n).le)⟩
  cast_linarith [Nat.sqrt_pos.mpr hn]

private theorem pdt_folding_arith_le {s len B : ℕ} (hs2 : 2 ≤ s)
    (hlen : len ≤ (Nat.sqrt s + 1) * Nat.clog 2 (s + 1))
    (hB : (B : ℝ) ≤ 10 * √(((s + 1) / 2 : ℕ) : ℝ) * (Nat.clog 2 ((s + 1) / 2 + 1) : ℝ)) :
    (len : ℝ) + (B : ℝ) ≤ 10 * √(s : ℝ) * (Nat.clog 2 (s + 1) : ℝ) := by
  by_cases hs4 : 4 ≤ s
  · have hsqrt_s : ((Nat.sqrt s + 1 : ℕ) : ℝ) ≤ 2 * √(s : ℝ) := by
      have hle1 : (Nat.sqrt s : ℝ) ≤ √(s : ℝ) := Real.le_sqrt_of_sq_le <| by
        rw [sq]
        exact_mod_cast Nat.sqrt_le s
      cast_linarith [Nat.sqrt_pos.mpr (by omega : 0 < s)]
    have hsqrt_half : √(((s + 1) / 2 : ℕ) : ℝ) ≤ (4 / 5 : ℝ) * √(s : ℝ) := by
      have hsq_le : (((s + 1) / 2 : ℕ) : ℝ) ≤ (16 / 25 : ℝ) * (s : ℝ) := by
        cast_linarith [Nat.mul_div_le (s + 1) 2, hs4]
      calc √(((s + 1) / 2 : ℕ) : ℝ) ≤ √((16 / 25 : ℝ) * (s : ℝ)) := Real.sqrt_le_sqrt hsq_le
        _ = √((4 / 5 : ℝ) ^ 2 * (s : ℝ)) := by ring_nf
        _ = (4 / 5 : ℝ) * √(s : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hclog_half : Nat.clog 2 ((s + 1) / 2 + 1) ≤ Nat.clog 2 (s + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have hlen_r : (len : ℝ) ≤ ((Nat.sqrt s + 1 : ℕ) : ℝ) * (Nat.clog 2 (s + 1) : ℝ) := by
      exact_mod_cast hlen
    have hterm1 : (len : ℝ) ≤ 2 * √(s : ℝ) * (Nat.clog 2 (s + 1) : ℝ) := by
      have : 0 ≤ (Nat.clog 2 (s + 1) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hterm2 : (B : ℝ) ≤ 8 * √(s : ℝ) * (Nat.clog 2 (s + 1) : ℝ) := by
      have : 0 ≤ √(((s + 1) / 2 : ℕ) : ℝ) := Real.sqrt_nonneg _
      have : 0 ≤ √(s : ℝ) := Real.sqrt_nonneg _
      cast_nlinarith [hclog_half]
    linarith
  · have hs23 : s = 2 ∨ s = 3 := by omega
    have hns : Nat.sqrt s = 1 := le_antisymm
      (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by rcases hs23 with rfl | rfl <;> decide)))
      (Nat.le_sqrt.mpr (by omega))
    have hclog : Nat.clog 2 (s + 1) = 2 := by rcases hs23 with rfl | rfl <;> decide
    have hlen4 : len ≤ 4 := by
      rw [hns, hclog] at hlen
      omega
    rcases hs23 with rfl | rfl
    · have hclog2 : Nat.clog 2 2 = 1 := by decide
      have hB10 : (B : ℝ) ≤ 10 := by simpa [hclog2] using hB
      have hsqrt_ge : (1 : ℝ) ≤ √(2 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
      rw [hclog]
      cast_linarith [hlen4]
    · have hclog3 : Nat.clog 2 3 = 2 := by decide
      have hB20 : (B : ℝ) ≤ 20 * √(2 : ℝ) := by
        have hhalf3 : (3 + 1) / 2 = 2 := rfl
        rw [hhalf3, hclog3] at hB
        cast_linarith [hB]
      have hsqrt_ge : (4 : ℝ) + 20 * √(2 : ℝ) ≤ 20 * √(3 : ℝ) := by
        have hsq2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hsqrt2_le : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sqrt_nonneg (3 : ℝ)]
      rw [hclog]
      cast_linarith [hlen4]

/-- Parameterize a `Bool`-linear subspace `V : Submodule Bool (ι → Bool)` over `ZMod 2` via
`BitString.linearMapZModEquiv`, returning `k`, `L : (Fin k → Bool) →ₗ[Bool] (ι → Bool)`, and
`π : (ι → Bool) →ₗ[Bool] (Fin k → Bool)` with `∀ v ∈ V, L (π v) = v` and `∀ u, L u ∈ V`. -/
private theorem exists_submodule_retract {ι : Type*} [Finite ι]
    (V : Submodule Bool (ι → Bool)) :
    ∃ (k : ℕ) (L : (Fin k → Bool) →ₗ[Bool] (ι → Bool))
      (π : (ι → Bool) →ₗ[Bool] (Fin k → Bool)),
      (∀ v ∈ V, L (π v) = v) ∧ ∀ u, L u ∈ V := by
  classical
  let W := BitString.submoduleZModIso ι V
  let k := Module.finrank (ZMod 2) W
  let eW : (Fin k → ZMod 2) ≃ₗ[ZMod 2] W :=
    LinearEquiv.ofFinrankEq (Fin k → ZMod 2) W (by simp [k])
  let LZ : (Fin k → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) := W.subtype.comp eW.toLinearMap
  obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
  let q := W.projectionOnto C hWC
  let πZ : (ι → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) := eW.symm.toLinearMap.comp q
  let L : (Fin k → Bool) →ₗ[Bool] (ι → Bool) := (BitString.linearMapZModEquiv (Fin k) ι).symm LZ
  let π : (ι → Bool) →ₗ[Bool] (Fin k → Bool) := (BitString.linearMapZModEquiv ι (Fin k)).symm πZ
  have hπ : ∀ x, BitString.toZModSpace (Fin k) (π x) = πZ (BitString.toZModSpace ι x) :=
    fun x => by
      dsimp [π]
      rw [BitString.linearMapZModEquiv_symm_apply]
      exact (BitString.toZModSpace (Fin k)).apply_symm_apply _
  have hL : ∀ y, BitString.toZModSpace ι (L y) = LZ (BitString.toZModSpace (Fin k) y) :=
    fun y => by
      dsimp [L]
      rw [BitString.linearMapZModEquiv_symm_apply]
      exact (BitString.toZModSpace ι).apply_symm_apply _
  refine ⟨k, L, π, fun v hv => ?_, fun u => ?_⟩
  · have hvW : BitString.toZModSpace ι v ∈ W :=
      BitString.toZModSpace_mem_submoduleZModIso.mpr hv
    apply (BitString.toZModSpace ι).injective
    rw [hL, hπ]
    dsimp [LZ, πZ, q]
    rw [eW.apply_symm_apply]
    exact Subtype.ext_iff.mp (Submodule.projectionOnto_apply_left hWC ⟨_, hvW⟩)
  · have hmem : BitString.toZModSpace ι (L u) ∈ W := by
      rw [hL]
      exact (eW (BitString.toZModSpace (Fin k) u)).property
    exact BitString.toZModSpace_mem_submoduleZModIso.mp hmem

/-- Folding reduction step reducing any `f : (ι → Bool) → Bool` with `2 ≤ fourierSparsitySign f`
to subproblems on `Fin k → Bool` of sparsity at most `(fourierSparsitySign f + 1) / 2` after
querying at most `(Nat.sqrt s + 1) * Nat.clog 2 (s + 1)` parities. -/
private theorem pdt_folding_step {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool)
    (hs2 : 2 ≤ fourierSparsitySign f)
    (hrec : ∀ (k : ℕ) (h : (Fin k → Bool) → Bool),
      fourierSparsitySign h ≤ (fourierSparsitySign f + 1) / 2 →
      (ParityDecisionTree.complexity h : ℝ) ≤
        10 * √(fourierSparsitySign h : ℝ) * (Nat.clog 2 (fourierSparsitySign h + 1) : ℝ)) :
    (ParityDecisionTree.complexity f : ℝ) ≤
      10 * √(fourierSparsitySign f : ℝ) * (Nat.clog 2 (fourierSparsitySign f + 1) : ℝ) := by
  set s := fourierSparsitySign f
  obtain ⟨Ss, a_mono, hlen, ha_mono⟩ := exists_const_affineSubspace_of_fourierSparsity f
  let V : Submodule Bool (ι → Bool) :=
    { carrier := {v | ∀ S ∈ Ss, parityOn S v = false}
      add_mem' := fun hu hv S hS => by simp [parityOn_add, hu S hS, hv S hS]
      zero_mem' := fun S _ => (parityOnAddMonoidHom S).map_zero
      smul_mem' := fun b v hv S hS => by
        cases b
        · simpa [show false = (0 : Bool) from rfl] using (parityOnAddMonoidHom S).map_zero
        · simpa [show true = (1 : Bool) from rfl] using hv S hS }
  obtain ⟨k, L, πB, hLπ, hLV⟩ := exists_submodule_retract V
  let normPt (a' : ι → Bool) : ι → Bool := a' + L (πB a')
  have hLw_eq (a' : ι → Bool) (w : Fin k → Bool) :
      ∀ S ∈ Ss, parityOn S (a' + L w) = parityOn S a' := fun S hS => by
    rw [parityOn_add, hLV w S hS, Bool.xor_false]
  have hmono_norm (u : Fin k → Bool) : f (normPt a_mono + L u) = f (normPt a_mono) := by
    rw [show normPt a_mono + L u = a_mono + L (πB a_mono + u) by simp [normPt, map_add, add_assoc],
      ha_mono _ (hLw_eq a_mono _), ← ha_mono _ (hLw_eq a_mono (πB a_mono))]
  choose subTree hsub_computes hsub_depth_le using fun a' : ι → Bool =>
    ParityDecisionTree.exists_computes_complexity (fun u : Fin k → Bool => f (normPt a' + L u))
  have hsub_bound (a' : ι → Bool) : ((subTree a').depth : ℝ) ≤
      10 * √(((s + 1) / 2 : ℕ) : ℝ) * (Nat.clog 2 ((s + 1) / 2 + 1) : ℝ) := by
    rcases folding_collapse_of_const_coset f (normPt a_mono) (normPt a') L hmono_norm with
      hconst | hsp
    · rw [Nat.eq_zero_of_le_zero <| (hsub_depth_le a').trans <| by
        simpa [ParityDecisionTree.depth] using
          ParityDecisionTree.complexity_le_of_computes (t := .leaf _) fun u => (hconst u).symm,
        Nat.cast_zero]
      positivity
    · refine (Nat.cast_le.mpr (hsub_depth_le a')).trans ((hrec k _ hsp).trans ?_)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hsp)) (by norm_num))
        (Nat.cast_le.mpr (Nat.clog_mono_right 2 (Nat.add_le_add_right hsp 1)))
        (Nat.cast_nonneg _) (by positivity)
  let B : ℕ := Nat.floor (10 * √(((s + 1) / 2 : ℕ) : ℝ) * (Nat.clog 2 ((s + 1) / 2 + 1) : ℝ))
  let leafTree (a' : ι → Bool) : ParityDecisionTree ι Bool :=
    (subTree a').mapQueries (linearAdj πB)
  have ht_computes : (ParityDecisionTree.queryList (f 0) leafTree Ss []).Computes f := fun x => by
    obtain ⟨a', -, ha'_Ss, heval⟩ :=
      ParityDecisionTree.eval_queryList (f 0) leafTree Ss [] x (by simp)
    rw [heval, ParityDecisionTree.eval_mapQueries (linearAdj πB) πB
      (fun T z => (parityOn_linearMap πB T z).symm), hsub_computes a' (πB x)]
    exact congrArg f <| by
      rw [show normPt a' + L (πB x) = a' + L (πB (a' + x)) by simp [normPt, map_add, add_assoc],
        hLπ (a' + x) fun S hS => by simp [parityOn_add, ha'_Ss S hS]]
      ext j
      simp only [Pi.add_apply]
      cases a' j <;> cases x j <;> rfl
  refine (Nat.cast_le.mpr <| (ParityDecisionTree.complexity_le_of_computes ht_computes).trans <|
    ParityDecisionTree.depth_queryList_le (f 0) leafTree B
      (fun a' => by simpa [leafTree] using Nat.le_floor (hsub_bound a')) Ss []).trans ?_
  simpa using pdt_folding_arith_le hs2 hlen (Nat.floor_le (by positivity))

/-- Strong-induction real-valued PDT upper bound for types in `Type`. -/
private theorem parityDecisionTree_complexity_real_le_type0 (N : ℕ) :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool),
      fourierSparsitySign f ≤ N →
      (ParityDecisionTree.complexity f : ℝ) ≤
        10 * √(fourierSparsitySign f : ℝ) * (Nat.clog 2 (fourierSparsitySign f + 1) : ℝ) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
      intro ι _ _ f hsN
      have hs1 : 1 ≤ fourierSparsitySign f := one_le_fourierSparsitySign f
      by_cases hs1_eq : fourierSparsitySign f = 1
      · exact pdt_real_le_of_fourierSparsitySign_eq_one f hs1_eq
      · have hs2 : 2 ≤ fourierSparsitySign f := by omega
        refine pdt_folding_step f hs2 fun k h hh => ih (fourierSparsitySign h) ?_ h le_rfl
        omega

/-- Real-valued TWXZ13 PDT upper bound in any universe:
`(ParityDecisionTree.complexity f : ℝ) ≤ 10 * √s * Nat.clog 2 (s + 1)`. -/
theorem parityDecisionTree_complexity_real_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    (ParityDecisionTree.complexity f : ℝ) ≤
      10 * √(fourierSparsitySign f : ℝ) * (Nat.clog 2 (fourierSparsitySign f + 1) : ℝ) := by
  have hs1 : 1 ≤ fourierSparsitySign f := one_le_fourierSparsitySign f
  by_cases hs1_eq : fourierSparsitySign f = 1
  · exact pdt_real_le_of_fourierSparsitySign_eq_one f hs1_eq
  · refine pdt_folding_step f (by omega) fun k h _ =>
      parityDecisionTree_complexity_real_le_type0 (fourierSparsitySign h) h le_rfl

/-- **Tsang–Wong–Xie–Zhang Parity Decision Tree upper bound** ([TsangWongXieZhang2013]):
every Boolean function `f : (ι → Bool) → Bool` of `±1`-Fourier sparsity `s = fourierSparsitySign f`
has deterministic parity decision tree complexity
`PDT(f) ≤ 20 * Nat.sqrt s * Nat.clog 2 (s + 1)`. -/
theorem parityDecisionTree_complexity_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    ParityDecisionTree.complexity f ≤
      20 * Nat.sqrt (fourierSparsitySign f) * Nat.clog 2 (fourierSparsitySign f + 1) := by
  set s := fourierSparsitySign f
  have hreal := parityDecisionTree_complexity_real_le f
  have hsqrt_le : √(s : ℝ) ≤ 2 * (Nat.sqrt s : ℝ) :=
    sqrt_le_two_mul_natSqrt (one_le_fourierSparsitySign f)
  have hnat_r : (ParityDecisionTree.complexity f : ℝ) ≤
      ((20 * Nat.sqrt s * Nat.clog 2 (s + 1) : ℕ) : ℝ) := by
    have : 0 ≤ (Nat.clog 2 (s + 1) : ℝ) := Nat.cast_nonneg _
    cast_nlinarith
  exact_mod_cast hnat_r

/-- **Tsang–Wong–Xie–Zhang XOR Log-Rank upper bound** ([TsangWongXieZhang2013]):
if `r = (communicationMatrix ℝ fun x y => f (x + y)).rank` is the real communication-matrix rank
of the XOR function `F(x, y) = f (x + y)`, then its deterministic communication complexity
satisfies `D^{cc}(f ∘ XOR) ≤ 60 * Nat.sqrt r * (Nat.clog 2 (r + 1) + 1)`. -/
theorem ecomplexityFun_xor_le_sqrt_rank_log {ι : Type*} [Finite ι]
    (f : (ι → Bool) → Bool) :
    let r := (communicationMatrix ℝ fun x y : ι → Bool => f (x + y)).rank
    Protocol.ecomplexityFun (fun x y : ι → Bool => f (x + y)) ≤
      ((60 * Nat.sqrt r * (Nat.clog 2 (r + 1) + 1) : ℕ) : ℕ∞) := by
  classical
  cases nonempty_fintype ι
  intro r
  have hr_eq : r = fourierSparsity f := rank_communicationMatrix_xor_eq f
  by_cases hr0 : r = 0
  · have hf0 : ∀ x : ι → Bool, f x = false := (fourierSparsity_eq_zero_iff f).mp (hr_eq ▸ hr0)
    have hpdt0 : ParityDecisionTree.complexity f = 0 :=
      Nat.eq_zero_of_le_zero <|
        (ParityDecisionTree.complexity_le_of_computes
          (t := .leaf false) (fun x => (hf0 x).symm)).trans
          (by simp [ParityDecisionTree.depth])
    have hcc := ParityDecisionTree.ecomplexityFun_xor_le_two_mul_pdt f
    rw [hpdt0, mul_zero] at hcc
    simpa [hr0] using hcc
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    set s := fourierSparsitySign f
    have hs_le : s ≤ r + 1 := hr_eq ▸ fourierSparsitySign_le_fourierSparsity_add_one f
    have hreal := parityDecisionTree_complexity_real_le f
    have hsqrt_s : √(s : ℝ) ≤ (3 / 2 : ℝ) * √(r : ℝ) := by
      have hs2r : (s : ℝ) ≤ (9 / 4 : ℝ) * (r : ℝ) := by
        cast_linarith [show s ≤ 2 * r by omega]
      calc √(s : ℝ) ≤ √((9 / 4 : ℝ) * (r : ℝ)) := Real.sqrt_le_sqrt hs2r
        _ = √((3 / 2 : ℝ) ^ 2 * (r : ℝ)) := by ring_nf
        _ = (3 / 2 : ℝ) * √(r : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hsqrt_r : √(r : ℝ) ≤ 2 * (Nat.sqrt r : ℝ) := sqrt_le_two_mul_natSqrt hr1
    have hclog_le : Nat.clog 2 (s + 1) ≤ Nat.clog 2 (r + 1) + 1 := by nat_log
    have hpdt_nat : ParityDecisionTree.complexity f ≤
        30 * Nat.sqrt r * (Nat.clog 2 (r + 1) + 1) := by
      rw [← Nat.cast_le (α := ℝ)]
      refine hreal.trans ((mul_le_mul
        (show 10 * √(s : ℝ) ≤ 30 * (Nat.sqrt r : ℝ) by linarith)
        (Nat.cast_le.mpr hclog_le) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
      push_cast
      ring
    exact (ParityDecisionTree.ecomplexityFun_xor_le_two_mul_pdt f).trans <|
      Nat.cast_le.mpr <| by linarith [Nat.mul_le_mul_left 2 hpdt_nat]

/-- `2 ≤ r` form of the TWXZ13 XOR Log-Rank upper bound in terms of `Nat.clog 2 r`:
`D^{cc}(f ∘ XOR) ≤ 180 * Nat.sqrt r * Nat.clog 2 r` whenever `2 ≤ rank(M_{f ∘ XOR})`. -/
theorem ecomplexityFun_xor_le_sqrt_rank_clog {ι : Type*} [Finite ι]
    (f : (ι → Bool) → Bool)
    (hr2 : 2 ≤ (communicationMatrix ℝ fun x y : ι → Bool => f (x + y)).rank) :
    let r := (communicationMatrix ℝ fun x y : ι → Bool => f (x + y)).rank
    Protocol.ecomplexityFun (fun x y : ι → Bool => f (x + y)) ≤
      ((180 * Nat.sqrt r * Nat.clog 2 r : ℕ) : ℕ∞) := by
  intro r
  have h1 := ecomplexityFun_xor_le_sqrt_rank_log f
  have hclog1 : 1 ≤ Nat.clog 2 r := Nat.clog_pos (by norm_num) (by omega)
  have hclog_le : Nat.clog 2 (r + 1) + 1 ≤ 3 * Nat.clog 2 r := by
    have : Nat.clog 2 (r + 1) ≤ Nat.clog 2 r + 1 := by nat_log
    omega
  have hnat : 60 * Nat.sqrt r * (Nat.clog 2 (r + 1) + 1) ≤ 180 * Nat.sqrt r * Nat.clog 2 r := by
    calc 60 * Nat.sqrt r * (Nat.clog 2 (r + 1) + 1)
        ≤ 60 * Nat.sqrt r * (3 * Nat.clog 2 r) := Nat.mul_le_mul_left _ hclog_le
      _ = 180 * Nat.sqrt r * Nat.clog 2 r := by ring
  change Protocol.ecomplexityFun (fun x y : ι → Bool => f (x + y)) ≤
      ((180 * Nat.sqrt r * Nat.clog 2 r : ℕ) : ℕ∞)
  exact h1.trans (Nat.cast_le.mpr hnat)

end UpperBounds

end Cslib.Communication
