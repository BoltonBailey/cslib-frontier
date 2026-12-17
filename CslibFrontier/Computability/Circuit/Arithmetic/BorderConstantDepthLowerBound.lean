/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.ConstantDepthAllFields
import CslibFrontier.Computability.Circuit.Arithmetic.FormulaOps
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Projection
import CslibFrontier.Computability.Circuit.Arithmetic.SeparatingModule
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.Power

/-!
# Unrestricted-pole-order all-field border constant-depth & growing-depth lower bounds

This module lifts the characteristic-free constant-depth and growing-depth arithmetic circuit
lower bounds of `SetMultilinearLowerBound`, `SqrtDepthLowerBound`, and `ConstantDepthAllFields` to
**unrestricted-pole-order border complexity** (`Cslib.Circuits.Arithmetic.Approximates` over the
Laurent-series field `K⸨X⸩`) over **every field `K`** (of characteristic `0` or any prime `p > 0`,
including `𝔽₂`), with the **exact same explicit constants and field-independent thresholds**.

## Key mechanism

1. **Lower-semicontinuity of relative rank (`relRank_le_of_approximates`):**
   Every entry `(r, c)` of `relMatrix blk A B f` is a single monomial coefficient
   `evalTest (X (blockMonomial blk A r + blockMonomial blk B c)) f`. Applying
   `rank_map_evalTest_le_of_approximates` (`SeparatingModule.lean`) immediately gives
   `(relMatrix blk A B P).rank ≤ (relMatrix blk A B Q).rank` and
   `relRank blk A B P ≤ relRank blk A B Q` whenever `Approximates Q P` — regardless of how deep
   the Laurent poles `X^{-N}` are inside the approximating formula or circuit.
2. **Exact set-multilinearization over `K⸨X⸩`:**
   Because `K⸨X⸩` is a field, Forbes's characteristic-free `SPFormula.smPart` runs identically on
   formulas over `K⸨X⸩` (even when intermediate constants have negative `X`-valuation or vanish at
   `X = 0`), and `Approximates.smProj` preserves approximation to `imm K n d`.
3. **Border projection pullback (`SPFormula.exists_approximates_of_isProjection`):**
   Any `K`-projection `IsProjection P P₀` pulls back along `HahnSeries.C` via
   `Approximates.aeval` without increasing `nodeCount` or `productDepth`.

## Consistency with Kumar (2020)

Kumar (`arXiv:2002.10474`) places every degree-`d` polynomial in border `ΣΠΣ` of top fan-in `2`,
not polynomial size (its bottom fan-in / `wireCount` for `IMM_{n, d}` is superpolynomial). The
sharp `√d` theorems here (`SPFormula.two_rpow_sqrt_le_of_approximates_imm`,
`SPCircuit.two_rpow_sqrt_le_of_approximates_imm_wireCount`) show that *every*
unrestricted-pole-order border `ΣΠΣ` approximation of `IMM_{n, d}` — even of top fan-in `2` — still
obeys `2 ^ (k * (√d / 24 - 1 / 2)) ≤ smCost d * (C.wireCount + C.size + N + 1) ^ 3`.

## Main results

* `Cslib.Circuits.Arithmetic.Approximates.smProj`: set-multilinear projection preserves
  `Approximates`.
* `Cslib.Circuits.Arithmetic.rank_relMatrix_le_of_approximates`,
  `Cslib.Circuits.Arithmetic.relRank_le_of_approximates`: border lower-semicontinuity of
  relative rank.
* `Cslib.Circuits.Arithmetic.SPFormula.exists_approximates_of_isProjection`: projection pullback
  for border formulas.
* `SPFormula.IsSetMultilinear.two_rpow_le_nodeCount_of_approximates_imm`,
  `SPFormula.IsSemSetMultilinear.two_rpow_le_nodeCount_of_approximates_imm`,
  `SPFormula.two_rpow_le_of_approximates_imm`,
  `SPFormula.two_rpow_sqrt_le_of_approximates_imm`: explicit all-field unrestricted-pole-order
  border formula lower bounds (including sharp `√d` at `Δ = 1`).
* `SPCircuit.two_rpow_le_of_approximates_imm`,
  `SPCircuit.two_rpow_le_of_approximates_imm_wireCount`,
  `SPCircuit.two_rpow_sqrt_le_of_approximates_imm`,
  `SPCircuit.two_rpow_sqrt_le_of_approximates_imm_wireCount`: simple and multigraph circuit forms.
* `SPFormula.rpow_le_nodeCount_of_approximates_imm_growing_depth`,
  `SPCircuit.rpow_le_of_approximates_imm_growing_depth`,
  `SPCircuit.rpow_le_wireCount_of_approximates_imm_growing_depth`,
  `SPFormula.rpow_sqrt_le_nodeCount_of_approximates_imm`,
  `SPCircuit.rpow_sqrt_le_of_approximates_imm`,
  `SPCircuit.rpow_sqrt_le_wireCount_of_approximates_imm`: quantitative `n ^ (·)` forms.
* `SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_imm_of_tendsto`,
  `SPCircuit.exists_forall_pow_lt_size_of_approximates_imm_of_tendsto`,
  `SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_imm_of_tendsto`,
  `SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_imm_loglog`: field-uniform
  superpolynomial border bounds for `IMM_{n, d(n)}` (`ω(1) ≤ d(n) ≤ poly(n)`).
* `SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_imm_square_growing_depth`,
  `SPCircuit.exists_forall_pow_lt_size_of_approximates_imm_square_growing_depth`,
  `SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_imm_square_growing_depth`,
  `SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_detFamily_growing_depth`,
  `SPCircuit.exists_forall_pow_lt_size_of_approximates_detFamily_growing_depth`,
  `SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_detFamily_growing_depth`,
  `SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_permFamily_growing_depth`,
  `SPCircuit.exists_forall_pow_lt_size_of_approximates_permFamily_growing_depth`,
  `SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_permFamily_growing_depth`
  (and fixed-`Δ` corollaries): field-uniform unbounded `growingDepth` and constant-depth border
  lower bounds separating `IMM_{n, n}`, `detFamily K` (`∈ VP K`), and `permFamily K` from
  unrestricted-pole-order border circuits over every field `K`.

## References

* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021], ECCC TR21-081 rev. 1
* [M. A. Forbes, *Low-depth algebraic circuit lower bounds over any field*][Forbes2024], Cor. 27
* [J. A. Grochow, *Unifying known lower bounds via geometric complexity theory*][Grochow2015]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Filter
open scoped LaurentSeries

universe u

/-! ### Border preservation of `smProj` and lower-semicontinuity of `relRank` -/

section Core

/-- Set-multilinear projection `smProj` preserves `Approximates` coefficient-by-coefficient. -/
theorem Approximates.smProj {K σ : Type*} [CommRing K] {d : ℕ} (blk : σ → Fin d)
    (S : Finset (Fin d)) {Q : MvPolynomial σ K⸨X⸩} {P : MvPolynomial σ K}
    (hQ : Approximates Q P) :
    Approximates (MvPolynomial.smProj blk S Q) (MvPolynomial.smProj blk S P) := by
  classical
  intro m i hi
  by_cases hm : m ∈ Set.range (blockMonomial blk S)
  · rw [coeff_smProj_of_mem hm, coeff_smProj_of_mem hm]
    exact hQ m i hi
  · rw [coeff_smProj_of_notMem hm, coeff_smProj_of_notMem hm, HahnSeries.coeff_zero, ite_self]

/-- **Lower-semicontinuity of `relMatrix` rank under `Approximates`**: any `K⸨X⸩`-approximant `Q`
of `P` (with arbitrary Laurent pole order) has `relMatrix` rank at least that of `P`. -/
theorem rank_relMatrix_le_of_approximates {K σ : Type*} [Field K] [Finite σ] {d : ℕ}
    (blk : σ → Fin d) (A B : Finset (Fin d)) {Q : MvPolynomial σ K⸨X⸩} {P : MvPolynomial σ K}
    (hQ : Approximates Q P) :
    (relMatrix blk A B P).rank ≤ (relMatrix blk A B Q).rank := by
  classical
  have := Fintype.ofFinite σ
  let M : Matrix (BlockChoice blk A) (BlockChoice blk B) (MvPolynomial (σ →₀ ℕ) K) :=
    Matrix.of fun r c => MvPolynomial.X (blockMonomial blk A r + blockMonomial blk B c)
  have hMP : M.map (fun T => evalTest T P) = relMatrix blk A B P := by
    ext r c
    simp only [Matrix.map_apply, M, Matrix.of_apply, evalTest, eval_X, relMatrix_apply]
  have hMQ : M.map (fun T => evalTestAlg T Q) = relMatrix blk A B Q := by
    ext r c
    simp only [Matrix.map_apply, M, Matrix.of_apply, evalTestAlg, aeval_X, relMatrix_apply]
  rw [← hMP]
  exact rank_map_evalTest_le_of_approximates M hQ (hMQ.symm ▸ le_rfl)

/-- **Lower-semicontinuity of `relRank` under `Approximates`** over every field `K`. -/
theorem relRank_le_of_approximates {K σ : Type*} [Field K] [Fintype σ] {d : ℕ}
    (blk : σ → Fin d) (A B : Finset (Fin d)) {Q : MvPolynomial σ K⸨X⸩} {P : MvPolynomial σ K}
    (hQ : Approximates Q P) :
    relRank blk A B P ≤ relRank blk A B Q :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (rank_relMatrix_le_of_approximates blk A B hQ))
    (Real.sqrt_nonneg _)

/-- **Border projection pullback for unbounded fan-in formulas**: if `P` is a `K`-projection of
`P₀` and `rename e F.polynomial` approximates `P₀` (for an arbitrary renaming `e : Fin N → σ` and
bijection `f : Fin M ≃ τ`), then some `G : SPFormula K⸨X⸩ M` approximates `P` under `f` with
`G.nodeCount ≤ F.nodeCount` and `G.productDepth ≤ F.productDepth`. -/
theorem SPFormula.exists_approximates_of_isProjection {K : Type*} [CommRing K] {σ τ : Type*}
    {N M : ℕ} (e : Fin N → σ) (f : Fin M ≃ τ) {F : SPFormula K⸨X⸩ N}
    {P₀ : MvPolynomial σ K} {P : MvPolynomial τ K}
    (happrox : Approximates (rename e F.polynomial) P₀) (hP : IsProjection P P₀) :
    ∃ G : SPFormula K⸨X⸩ M, Approximates (rename f G.polynomial) P ∧
      G.nodeCount ≤ F.nodeCount ∧ G.productDepth ≤ F.productDepth := by
  obtain ⟨ρ, hρ⟩ := hP
  let ρ' : Fin N → Fin M ⊕ K⸨X⸩ := fun v => (ρ (e v)).map f.symm HahnSeries.C
  let σK : σ → MvPolynomial τ K := fun s => Sum.elim X MvPolynomial.C (ρ s)
  refine ⟨SPFormula.substFormula (SPFormula.constInput ρ') F, ?_, ?_, ?_⟩
  · have haev := happrox.aeval fun s => approximates_map_C (σK s)
    have hP_eq : aeval σK P₀ = P := hρ
    have hQ_eq : aeval (fun s => MvPolynomial.map HahnSeries.C (σK s)) (rename e F.polynomial) =
        rename f (SPFormula.substFormula (SPFormula.constInput ρ') F).polynomial := by
      rw [SPFormula.polynomial_substFormula]
      change ((aeval fun s => MvPolynomial.map HahnSeries.C (σK s)).comp (rename e)) F.polynomial =
        ((rename f).comp (aeval fun v => (SPFormula.constInput ρ' v).polynomial)) F.polynomial
      congr 1
      refine algHom_ext fun v => ?_
      simp only [AlgHom.comp_apply, rename_X, aeval_X, SPFormula.polynomial_constInput, σK, ρ']
      cases h : ρ (e v) with
      | inl t => simp only [Sum.elim_inl, map_X, Sum.map_inl, rename_X, Equiv.apply_symm_apply]
      | inr a => simp only [Sum.elim_inr, map_C, Sum.map_inr, rename_C]
    rwa [hQ_eq, hP_eq] at haev
  · simpa only [mul_one] using SPFormula.nodeCount_substFormula_le (S := 1)
      (fun v => (SPFormula.nodeCount_constInput ρ' v).le) le_rfl F
  · simpa only [add_zero] using SPFormula.productDepth_substFormula_le (B := 0)
      (fun v => (SPFormula.productDepth_constInput ρ' v).le) F

/-- Pulling back a set-multilinear border formula approximating `IMM_{n, d}` along `wordSubst`
yields a set-multilinear border formula approximating `rename f (wordPoly K w 0)` with identical
`nodeCount` and no larger `productDepth`. -/
theorem SPFormula.IsSetMultilinear.exists_approximates_wordPoly_of_imm
    {K : Type*} [Field K] {n d N k : ℕ} [NeZero n] {w : Fin d → ℤ}
    (hw : IsUnbiased w k) (hn : 2 ^ k ≤ n) (e : Fin N → Fin d × Fin n × Fin n)
    {F : SPFormula K⸨X⸩ N} (hF : F.IsSetMultilinear (fun v => (e v).1) Finset.univ)
    (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    let f := Fintype.equivFin (WordVar w)
    let blk' : Fin (Fintype.card (WordVar w)) → Fin d := fun j => (f.symm j).1
    ∃ G : SPFormula K⸨X⸩ (Fintype.card (WordVar w)),
      G.IsSetMultilinear blk' Finset.univ ∧
      Approximates G.polynomial (rename f (wordPoly K w 0)) ∧
      G.nodeCount = F.nodeCount ∧
      G.productDepth ≤ F.productDepth ∧
      ∀ i, Fintype.card {x // blk' x = i} = 2 ^ (w i).natAbs := by
  classical
  let ρ : Fin N → Option (Fin (Fintype.card (WordVar w))) :=
    fun v => (wordSubst w 0 n K (e v)).elim
      (fun x => some (Fintype.equivFin (WordVar w) x)) fun _ => none
  let σK : Fin d × Fin n × Fin n → MvPolynomial (Fin (Fintype.card (WordVar w))) K :=
    fun s => (wordSubst w 0 n K s).elim
      (fun x => X (Fintype.equivFin (WordVar w) x)) fun _ => 0
  refine ⟨SPFormula.subst ρ F, hF.subst fun v j hv => ?_, ?_, nodeCount_subst ρ F,
    (productDepth_subst ρ F).le, fun i => ?_⟩
  · cases h : wordSubst w 0 n K (e v) with
    | inl x =>
      simp only [ρ, h, Sum.elim_inl, Option.some.injEq] at hv
      subst hv
      rw [Equiv.symm_apply_apply]
      exact wordSubst_eq_inl h
    | inr a => simp only [ρ, h, Sum.elim_inr, reduceCtorEq] at hv
  · have haev := hFP.aeval fun s => approximates_map_C (σK s)
    have hR : aeval σK (imm K n d) = rename (Fintype.equivFin (WordVar w)) (wordPoly K w 0) := by
      rw [← projection_wordSubst_imm hw hn (Nat.two_pow_pos _)]
      change (aeval σK) (imm K n d) =
        ((rename (Fintype.equivFin (WordVar w))).comp (projection (wordSubst w 0 n K))) (imm K n d)
      refine congrFun (congrArg DFunLike.coe (algHom_ext fun s => ?_)) (imm K n d)
      simp only [aeval_X, AlgHom.comp_apply, projection_X, σK]
      cases h : wordSubst w 0 n K s with
      | inl x => simp only [Sum.elim_inl, rename_X]
      | inr a => simp only [Sum.elim_inr, wordSubst_eq_inr h, map_zero]
    have hL : aeval (fun s => MvPolynomial.map HahnSeries.C (σK s)) (rename e F.polynomial) =
        (SPFormula.subst ρ F).polynomial := by
      rw [polynomial_subst, aeval_rename]
      refine congrFun (congrArg DFunLike.coe (congrArg aeval (funext fun v => ?_))) F.polynomial
      simp only [Function.comp_apply, σK, ρ]
      cases h : wordSubst w 0 n K (e v) with
      | inl x => simp only [Sum.elim_inl, map_X, Option.elim_some]
      | inr a => simp only [Sum.elim_inr, map_zero, Option.elim_none]
    rwa [hL, hR] at haev
  · rw [Fintype.card_congr (((Fintype.equivFin (WordVar w)).symm.subtypeEquiv
      fun _ => Iff.rfl).trans (Equiv.sigmaSubtype i)), Fintype.card_fin]

/-- Combine a relative-rank lower bound `2 ^ (-|s| / 2)` with an upper bound `B * 2 ^ (-(k * D))`
and `|s| ≤ k` to obtain `2 ^ (k * (D - 1 / 2)) ≤ B`. -/
theorem two_rpow_le_of_relRank_wordPoly {k : ℕ} {D B : ℝ} {s : ℤ}
    (hs : (s.natAbs : ℝ) ≤ (k : ℝ))
    (hup : (2 : ℝ) ^ (-(s.natAbs : ℝ) / 2) ≤ B * 2 ^ (-((k : ℝ) * D))) :
    (2 : ℝ) ^ ((k : ℝ) * (D - 1 / 2)) ≤ B := by
  have hsum : (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ 2 ^ (-(s.natAbs : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hsplit : (2 : ℝ) ^ ((k : ℝ) * (D - 1 / 2)) * 2 ^ (-((k : ℝ) * D)) =
      2 ^ (-(k : ℝ) / 2) := by
    rw [← Real.rpow_add two_pos]
    ring_nf
  exact le_of_mul_le_mul_right (hsplit.trans_le (hsum.trans hup))
    (Real.rpow_pos_of_pos two_pos _)

end Core

/-! ### Explicit all-field border lower bounds (set-multilinear, sharp `√d`, and general) -/

section Explicit

namespace SPFormula

variable {K : Type*} [Field K] {n d N : ℕ} [NeZero n]

/-- **Border LST Lemma 15 (syntactically set-multilinear formulas, unrestricted pole order, any
field `K`)**: for `10 * d ≤ k`, `2 ^ k ≤ n`, and `1 ≤ Δ`, any syntactically set-multilinear
formula `F : SPFormula K⸨X⸩ N` of product-depth at most `Δ` with
`Approximates (rename e F.polynomial) (imm K n d)` has at least
`2 ^ (k * (d ^ (1 / (2 ^ Δ - 1)) / 20 - 1 / 2))` nodes. -/
theorem IsSetMultilinear.two_rpow_le_nodeCount_of_approximates_imm
    (e : Fin N → Fin d × Fin n × Fin n) {k Δ : ℕ} (hk : 10 * d ≤ k) (hn : 2 ^ k ≤ n)
    (hΔ : 1 ≤ Δ) {F : SPFormula K⸨X⸩ N}
    (hF : F.IsSetMultilinear (fun v => (e v).1) Finset.univ) (hFΔ : F.productDepth ≤ Δ)
    (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (2 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤ F.nodeCount := by
  classical
  set w := sqrtTwoWord k d
  obtain ⟨G, hG, hGapprox, hGn, hGΔ, hblk⟩ :=
    hF.exists_approximates_wordPoly_of_imm (isUnbiased_sqrtTwoWord k d) hn e hFP
  have hup := hG.relRank_polynomial_le_univ hblk hk (sqrtTwoWord_eq_or k) hΔ (hGΔ.trans hFΔ)
  have hlow := relRank_le_of_approximates (fun j => ((Fintype.equivFin (WordVar w)).symm j).1)
    (wordPos w) (wordNeg w) hGapprox
  rw [relRank_rename (blk := Sigma.fst) _ (fun _ => by rw [Equiv.symm_apply_apply]),
    relRank_wordPoly (Nat.two_pow_pos _)] at hlow
  rw [hGn, mul_div_assoc] at hup
  exact two_rpow_le_of_relRank_wordPoly (by exact_mod_cast natAbs_sum_sqrtTwoWord_le k d)
    (hlow.trans hup)

/-- If a semantically set-multilinear border formula approximates `IMM_{n, d}` under `e`, then its
polynomial over `K⸨X⸩` is set-multilinear on all `d` matrix blocks. -/
theorem IsSemSetMultilinear.isSetMultilinear_univ_of_approximates_imm
    {e : Fin N → Fin d × Fin n × Fin n} {F : SPFormula K⸨X⸩ N}
    (hF : F.IsSemSetMultilinear (fun v => (e v).1))
    (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    MvPolynomial.IsSetMultilinear (fun v => (e v).1) Finset.univ F.polynomial := by
  classical
  obtain ⟨S, hS⟩ := hF.exists_isSetMultilinear_polynomial
  have hS_eq : S = Finset.univ := by
    by_contra hneS
    have h0 : smProj (fun v => (e v).1) Finset.univ F.polynomial = 0 :=
      hS.smProj_eq_zero (Ne.symm hneS)
    have happrox0 : Approximates (0 : MvPolynomial (Fin d × Fin n × Fin n) K⸨X⸩) (imm K n d) := by
      have h := hFP.smProj Prod.fst Finset.univ
      rwa [← rename_smProj (blk := fun v => (e v).1) (blk' := Prod.fst) e (fun _ => rfl), h0,
        map_zero, smProj_imm] at h
    have himm0 : imm K n d = 0 := by
      ext m
      have hm := happrox0 m 0 le_rfl
      simp only [AddMonoidAlgebra.coeff_zero, zero_apply, HahnSeries.coeff_zero,
        ↓reduceIte] at hm
      exact hm.symm
    have hev : eval (fun (_, a, b) => if a = b then (1 : K) else 0) (imm K n d) = 1 := by
      rw [imm]
      change ((eval fun (_, a, b) => if a = b then (1 : K) else 0).mapMatrix
        (List.ofFn (immMatrix K n d)).prod) 0 0 = 1
      rw [map_list_prod, List.map_ofFn]
      have hconst : ((eval fun (_, a, b) => if a = b then (1 : K) else 0).mapMatrix ∘
          immMatrix K n d) = fun _ => (1 : Matrix (Fin n) (Fin n) K) := by
        funext i; ext a b
        simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, immMatrix,
          Matrix.of_apply, eval_X, Matrix.one_apply]
      rw [hconst, List.ofFn_const, List.prod_replicate, one_pow, Matrix.one_apply_eq]
    rw [himm0, map_zero] at hev
    exact zero_ne_one hev
  exact hS_eq ▸ hS

/-- **Border LST Lemma 15 (semantically set-multilinear formulas, unrestricted pole order, any
field `K`)**. -/
theorem IsSemSetMultilinear.two_rpow_le_nodeCount_of_approximates_imm
    (e : Fin N → Fin d × Fin n × Fin n) {k Δ : ℕ} (hk : 10 * d ≤ k) (hn : 2 ^ k ≤ n)
    (hΔ : 1 ≤ Δ) {F : SPFormula K⸨X⸩ N} (hF : F.IsSemSetMultilinear (fun v => (e v).1))
    (hFΔ : F.productDepth ≤ Δ) (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (2 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤ F.nodeCount := by
  obtain ⟨G, hGsm, hGp, hGn, hGd⟩ :=
    hF.exists_isSetMultilinear (hF.isSetMultilinear_univ_of_approximates_imm hFP)
  exact (hGsm.two_rpow_le_nodeCount_of_approximates_imm e hk hn hΔ (hGd.trans hFΔ)
    (hGp.symm ▸ hFP)).trans (by exact_mod_cast hGn)

/-- **Border LST Lemma 13 (sharp `√d`, syntactically set-multilinear formulas of product-depth
`≤ 2`, unrestricted pole order, any field `K`)**. -/
theorem IsSetMultilinear.two_rpow_sqrt_le_nodeCount_of_approximates_imm
    (e : Fin N → Fin d × Fin n × Fin n) {k : ℕ} (hk : 4 * Nat.sqrt d ≤ k)
    (hn : 2 ^ k ≤ n) {F : SPFormula K⸨X⸩ N}
    (hF : F.IsSetMultilinear (fun v => (e v).1) Finset.univ) (hFΔ : F.productDepth ≤ 2)
    (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 24 - 1 / 2)) ≤ F.nodeCount := by
  classical
  set w := sqrtStepWord k d
  obtain ⟨G, hG, hGapprox, hGn, hGΔ, hblk⟩ :=
    hF.exists_approximates_wordPoly_of_imm (isUnbiased_sqrtStepWord k d) hn e hFP
  have hup := hG.relRank_polynomial_le_depthTwo hk hblk (hGΔ.trans hFΔ)
  have hlow := relRank_le_of_approximates (fun j => ((Fintype.equivFin (WordVar w)).symm j).1)
    (wordPos w) (wordNeg w) hGapprox
  rw [relRank_rename (blk := Sigma.fst) _ (fun _ => by rw [Equiv.symm_apply_apply]),
    relRank_wordPoly (Nat.two_pow_pos _)] at hlow
  rw [hGn, mul_div_assoc] at hup
  exact two_rpow_le_of_relRank_wordPoly
    (Nat.cast_le.2 (by simpa using isUnbiased_sqrtStepWord k d d le_rfl)) (hlow.trans hup)

/-- **Border LST Lemma 13 (sharp `√d`, semantically set-multilinear formulas of product-depth `≤ 2`,
unrestricted pole order, any field `K`)**. -/
theorem IsSemSetMultilinear.two_rpow_sqrt_le_nodeCount_of_approximates_imm
    (e : Fin N → Fin d × Fin n × Fin n) {k : ℕ} (hk : 4 * Nat.sqrt d ≤ k)
    (hn : 2 ^ k ≤ n) {F : SPFormula K⸨X⸩ N} (hF : F.IsSemSetMultilinear (fun v => (e v).1))
    (hFΔ : F.productDepth ≤ 2) (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 24 - 1 / 2)) ≤ F.nodeCount := by
  obtain ⟨G, hGsm, hGp, hGn, hGd⟩ :=
    hF.exists_isSetMultilinear (hF.isSetMultilinear_univ_of_approximates_imm hFP)
  exact (hGsm.two_rpow_sqrt_le_nodeCount_of_approximates_imm e hk hn (hGd.trans hFΔ)
    (hGp.symm ▸ hFP)).trans (by exact_mod_cast hGn)

/-- Set-multilinearization via `SPFormula.smPart` preserves border approximation to `IMM_{n, d}`. -/
theorem approximates_rename_smPart_imm [DecidableEq K⸨X⸩]
    (e : Fin N → Fin d × Fin n × Fin n)
    {F : SPFormula K⸨X⸩ N} (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    Approximates (rename e (smPart (fun v => (e v).1) Finset.univ F).polynomial) (imm K n d) := by
  rw [polynomial_smPart, rename_smProj (blk' := Prod.fst) e (fun _ => rfl)]
  simpa only [smProj_imm] using hFP.smProj Prod.fst Finset.univ

/-- **Border LST Corollary 4 (unrestricted non-homogeneous formulas, unrestricted pole order, any
field `K`)**: `2 ^ (k * (d ^ (1 / (4 ^ Δ - 1)) / 20 - 1 / 2)) ≤ smCost d ^ Δ * F.nodeCount`. -/
theorem two_rpow_le_of_approximates_imm (e : Fin N → Fin d × Fin n × Fin n) {k Δ : ℕ}
    (hk : 10 * d ≤ k) (hn : 2 ^ k ≤ n) (hΔ : 1 ≤ Δ) {F : SPFormula K⸨X⸩ N}
    (hFΔ : F.productDepth ≤ Δ) (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤
      smCost d ^ Δ * F.nodeCount := by
  classical
  have h := (isSetMultilinear_smPart (blk := fun v => (e v).1) Finset.univ
    F).two_rpow_le_nodeCount_of_approximates_imm e hk hn (by omega)
    ((productDepth_smPart_le _ F).trans (Nat.mul_le_mul_left 2 hFΔ))
    (approximates_rename_smPart_imm e hFP)
  have h4 : (2 : ℝ) ^ (2 * Δ) = 4 ^ Δ := by norm_num [pow_mul]
  refine (h4 ▸ h).trans ?_
  exact_mod_cast (nodeCount_smPart_le _ F).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (one_le_smCost d) hFΔ))

/-- **Sharp `√d` border lower bound for unrestricted non-homogeneous `ΣΠΣ` formulas (`Δ ≤ 1`,
unrestricted pole order, any field `K`)**:
`2 ^ (k * (√d / 24 - 1 / 2)) ≤ smCost d * F.nodeCount`. -/
theorem two_rpow_sqrt_le_of_approximates_imm (e : Fin N → Fin d × Fin n × Fin n) {k : ℕ}
    (hk : 4 * Nat.sqrt d ≤ k) (hn : 2 ^ k ≤ n) {F : SPFormula K⸨X⸩ N}
    (hFΔ : F.productDepth ≤ 1) (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 24 - 1 / 2)) ≤ smCost d * F.nodeCount := by
  classical
  have h := (isSetMultilinear_smPart (blk := fun v => (e v).1) Finset.univ
    F).two_rpow_sqrt_le_nodeCount_of_approximates_imm e hk hn
    ((productDepth_smPart_le _ F).trans (by omega))
    (approximates_rename_smPart_imm e hFP)
  refine h.trans ?_
  have hpow : smCost d ^ F.productDepth ≤ smCost d := by
    simpa only [pow_one] using Nat.pow_le_pow_right (one_le_smCost d) hFΔ
  exact_mod_cast (nodeCount_smPart_le _ F).trans (Nat.mul_le_mul_right _ hpow)

end SPFormula

namespace SPCircuit

variable {K : Type u} [Field K] {n d N : ℕ} [NeZero n]

/-- **Simple-circuit border explicit lower bound for `IMM_{n, d}` over any field `K`**. -/
theorem two_rpow_le_of_approximates_imm (e : Fin N → Fin d × Fin n × Fin n) {k Δ : ℕ}
    (hk : 10 * d ≤ k) (hn : 2 ^ k ≤ n) (hΔ : 1 ≤ Δ) {C : SPCircuit K⸨X⸩ N} (hC : C.IsSimple)
    (hCΔ : C.productDepth ≤ Δ) (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * (C.size + N + 1 : ℕ) ^ (2 * Δ + 1) := by
  refine (SPFormula.two_rpow_le_of_approximates_imm e hk hn hΔ
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula])).trans ?_
  exact_mod_cast Nat.mul_le_mul_left (SPFormula.smCost d ^ Δ)
    ((nodeCount_toSPFormula_le hC).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

/-- **Unrestricted multigraph border explicit lower bound for `IMM_{n, d}` over any field `K`**. -/
theorem two_rpow_le_of_approximates_imm_wireCount (e : Fin N → Fin d × Fin n × Fin n) {k Δ : ℕ}
    (hk : 10 * d ≤ k) (hn : 2 ^ k ≤ n) (hΔ : 1 ≤ Δ) {C : SPCircuit K⸨X⸩ N}
    (hCΔ : C.productDepth ≤ Δ) (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * (C.wireCount + C.size + N + 1 : ℕ) ^ (2 * Δ + 1) := by
  refine (SPFormula.two_rpow_le_of_approximates_imm e hk hn hΔ
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula])).trans ?_
  exact_mod_cast Nat.mul_le_mul_left (SPFormula.smCost d ^ Δ)
    ((nodeCount_toSPFormula_le_wireCount C).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

/-- **Simple-circuit sharp `√d` border lower bound at product-depth `1` (`ΣΠΣ`) over any field**. -/
theorem two_rpow_sqrt_le_of_approximates_imm (e : Fin N → Fin d × Fin n × Fin n) {k : ℕ}
    (hk : 4 * Nat.sqrt d ≤ k) (hn : 2 ^ k ≤ n) {C : SPCircuit K⸨X⸩ N}
    (hC : C.IsSimple) (hCΔ : C.productDepth ≤ 1)
    (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 24 - 1 / 2)) ≤
      SPFormula.smCost d * (C.size + N + 1 : ℕ) ^ 3 := by
  refine (SPFormula.two_rpow_sqrt_le_of_approximates_imm e hk hn
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula])).trans ?_
  exact_mod_cast Nat.mul_le_mul_left (SPFormula.smCost d)
    ((nodeCount_toSPFormula_le hC).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

/-- **Unrestricted multigraph sharp `√d` border lower bound at product-depth `1` (`ΣΠΣ`) over any
field** (no `SPCircuit.IsSimple` hypothesis). -/
theorem two_rpow_sqrt_le_of_approximates_imm_wireCount (e : Fin N → Fin d × Fin n × Fin n) {k : ℕ}
    (hk : 4 * Nat.sqrt d ≤ k) (hn : 2 ^ k ≤ n) {C : SPCircuit K⸨X⸩ N}
    (hCΔ : C.productDepth ≤ 1) (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 24 - 1 / 2)) ≤
      SPFormula.smCost d * (C.wireCount + C.size + N + 1 : ℕ) ^ 3 := by
  refine (SPFormula.two_rpow_sqrt_le_of_approximates_imm e hk hn
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula])).trans ?_
  exact_mod_cast Nat.mul_le_mul_left (SPFormula.smCost d)
    ((nodeCount_toSPFormula_le_wireCount C).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

/-- **Unrestricted multigraph border LST Lemma 15 for semantically set-multilinear circuits**. -/
theorem IsSemSetMultilinear.two_rpow_le_of_approximates_imm_wireCount
    (e : Fin N → Fin d × Fin n × Fin n) {k Δ : ℕ} (hk : 10 * d ≤ k) (hn : 2 ^ k ≤ n)
    (hΔ : 1 ≤ Δ) {C : SPCircuit K⸨X⸩ N} (hCsm : C.IsSemSetMultilinear (fun v => (e v).1))
    (hCΔ : C.productDepth ≤ Δ) (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (2 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤
      (C.wireCount + C.size + N + 1 : ℕ) ^ (2 * Δ + 1) := by
  refine (hCsm.toSPFormula.two_rpow_le_nodeCount_of_approximates_imm e hk hn hΔ
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula])).trans ?_
  exact_mod_cast (nodeCount_toSPFormula_le_wireCount C).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

/-- **Unrestricted multigraph border sharp `√d` LST Lemma 13 for semantically set-multilinear
circuits of product-depth `≤ 2`**. -/
theorem IsSemSetMultilinear.two_rpow_sqrt_le_of_approximates_imm_wireCount
    (e : Fin N → Fin d × Fin n × Fin n) {k : ℕ} (hk : 4 * Nat.sqrt d ≤ k)
    (hn : 2 ^ k ≤ n) {C : SPCircuit K⸨X⸩ N} (hCsm : C.IsSemSetMultilinear (fun v => (e v).1))
    (hCΔ : C.productDepth ≤ 2) (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 24 - 1 / 2)) ≤
      (C.wireCount + C.size + N + 1 : ℕ) ^ 5 := by
  refine (hCsm.toSPFormula.two_rpow_sqrt_le_nodeCount_of_approximates_imm e hk hn
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula])).trans ?_
  exact_mod_cast (nodeCount_toSPFormula_le_wireCount C).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

end SPCircuit

end Explicit

/-! ### Quantitative `n ^ (·)` border bounds -/

section Quantitative

private theorem border_rpow_of_two_rpow {n k : ℕ} {a b B : ℝ}
    (hk1 : 1 ≤ k) (hnk : n < 2 ^ (k + 1)) (ha : 0 ≤ a)
    (hB : (2 : ℝ) ^ ((k : ℝ) * (2 * a + b)) ≤ (2 : ℝ) ^ ((k : ℝ) * b) * B) :
    (n : ℝ) ^ a ≤ B := by
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (2 * k : ℝ) := by
    have hnat : n ≤ 2 ^ (2 * k) :=
      hnk.le.trans (Nat.pow_le_pow_right two_pos (by omega))
    have hcast : (n : ℝ) ≤ ((2 ^ (2 * k) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul,
      Nat.cast_ofNat] using hcast
  have h1 : (n : ℝ) ^ a ≤ (2 : ℝ) ^ ((k : ℝ) * (2 * a)) := by
    calc (n : ℝ) ^ a ≤ ((2 : ℝ) ^ (2 * (k : ℝ))) ^ a :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le ha
      _ = (2 : ℝ) ^ (2 * (k : ℝ) * a) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ ((k : ℝ) * (2 * a)) := by ring_nf
  have hsplit : (2 : ℝ) ^ ((k : ℝ) * b) * (2 : ℝ) ^ ((k : ℝ) * (2 * a)) =
      (2 : ℝ) ^ ((k : ℝ) * (2 * a + b)) := by
    rw [← Real.rpow_add two_pos]; ring_nf
  exact h1.trans (le_of_mul_le_mul_left (hsplit.trans_le hB) (Real.rpow_pos_of_pos two_pos _))

/-- Extract `(n : ℝ) ^ (a / e) ≤ B` from `(n : ℝ) ^ a ≤ B ^ e` for `e ≠ 0` and `0 ≤ B`. -/
theorem border_rpow_div_of_pow {n e : ℕ} {a B : ℝ}
    (he : e ≠ 0) (hB0 : 0 ≤ B) (h : (n : ℝ) ^ a ≤ B ^ e) :
    (n : ℝ) ^ (a / (e : ℝ)) ≤ B := by
  refine le_of_pow_le_pow_left₀ he hB0 ?_
  calc ((n : ℝ) ^ (a / (e : ℝ))) ^ e = ((n : ℝ) ^ (a / (e : ℝ))) ^ (e : ℝ) :=
        (Real.rpow_natCast _ e).symm
    _ = (n : ℝ) ^ (a / (e : ℝ) * (e : ℝ)) := (Real.rpow_mul (Nat.cast_nonneg n) _ _).symm
    _ = (n : ℝ) ^ a := by rw [div_mul_cancel₀ a (Nat.cast_ne_zero.mpr he)]
    _ ≤ B ^ e := h

/-- **Quantitative growing-depth border lower bound for formulas**
(`n ^ (d ^ (1 / (4^Δ - 1)) / 80)`) over every field `K`. -/
theorem SPFormula.rpow_le_nodeCount_of_approximates_imm_growing_depth {K : Type*} [Field K]
    {n d N k Δ : ℕ} [NeZero n] (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ) (hk1 : 1 ≤ k)
    (hk : 10 * d ≤ k) (h2k : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1))
    (hR40 : (40 : ℝ) ≤ (d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)))
    (hsm : (SPFormula.smCost d ^ Δ : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 80)))
    {F : SPFormula K⸨X⸩ N} (hFΔ : F.productDepth ≤ Δ)
    (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (n : ℝ) ^ ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 80) ≤ F.nodeCount := by
  set R : ℝ := (d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ))
  have h1 := SPFormula.two_rpow_le_of_approximates_imm e hk h2k hΔ hFΔ hFP
  have h2 : (2 : ℝ) ^ ((k : ℝ) * (2 * (R / 80) + R / 80)) ≤
      (2 : ℝ) ^ ((k : ℝ) * (R / 20 - 1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have h3 : (SPFormula.smCost d ^ Δ : ℝ) * (F.nodeCount : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * (R / 80)) * (F.nodeCount : ℝ) :=
    mul_le_mul_of_nonneg_right hsm (Nat.cast_nonneg _)
  exact border_rpow_of_two_rpow hk1 hnk (by linarith) (h2.trans (h1.trans h3))

/-- **Quantitative growing-depth border lower bound for simple circuits** over every field `K`. -/
theorem SPCircuit.rpow_le_of_approximates_imm_growing_depth {K : Type u} [Field K]
    {n d N k Δ : ℕ} [NeZero n] (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ) (hk1 : 1 ≤ k)
    (hk : 10 * d ≤ k) (h2k : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1))
    (hR40 : (40 : ℝ) ≤ (d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)))
    (hsm : (SPFormula.smCost d ^ Δ : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 80)))
    {C : SPCircuit K⸨X⸩ N} (hC : C.IsSimple) (hCΔ : C.productDepth ≤ Δ)
    (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (n : ℝ) ^ ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / (80 * (2 * Δ + 1 : ℕ))) ≤
      (C.size + N + 1 : ℕ) := by
  have hF := SPFormula.rpow_le_nodeCount_of_approximates_imm_growing_depth e hΔ hk1 hk h2k hnk
    hR40 hsm ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula])
  have hpow : (C.toSPFormula.nodeCount : ℝ) ≤ ((C.size + N + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := by
    exact_mod_cast (nodeCount_toSPFormula_le hC).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  simpa only [div_div] using border_rpow_div_of_pow (Nat.succ_ne_zero _) (Nat.cast_nonneg _)
    (hF.trans hpow)

/-- **Quantitative growing-depth border lower bound for unrestricted multigraph circuits** over
every field `K`. -/
theorem SPCircuit.rpow_le_wireCount_of_approximates_imm_growing_depth {K : Type u} [Field K]
    {n d N k Δ : ℕ} [NeZero n] (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ) (hk1 : 1 ≤ k)
    (hk : 10 * d ≤ k) (h2k : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1))
    (hR40 : (40 : ℝ) ≤ (d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)))
    (hsm : (SPFormula.smCost d ^ Δ : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 80)))
    {C : SPCircuit K⸨X⸩ N} (hCΔ : C.productDepth ≤ Δ)
    (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (n : ℝ) ^ ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / (80 * (2 * Δ + 1 : ℕ))) ≤
      (C.wireCount + C.size + N + 1 : ℕ) := by
  have hF := SPFormula.rpow_le_nodeCount_of_approximates_imm_growing_depth e hΔ hk1 hk h2k hnk
    hR40 hsm ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula])
  have hpow : (C.toSPFormula.nodeCount : ℝ) ≤
      ((C.wireCount + C.size + N + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := by
    exact_mod_cast (nodeCount_toSPFormula_le_wireCount C).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  simpa only [div_div] using border_rpow_div_of_pow (Nat.succ_ne_zero _) (Nat.cast_nonneg _)
    (hF.trans hpow)

/-- **Sharp `n ^ (√d / 96)` border lower bound for product-depth-one (`ΣΠΣ`) formulas** over every
field `K`. -/
theorem SPFormula.rpow_sqrt_le_nodeCount_of_approximates_imm {K : Type*} [Field K] {n d N k : ℕ}
    [NeZero n] (e : Fin N → Fin d × Fin n × Fin n) (hk1 : 1 ≤ k)
    (hk : 4 * Nat.sqrt d ≤ k) (h2k : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1))
    (hsq : (48 : ℝ) ≤ √(d : ℝ))
    (hsm : (SPFormula.smCost d : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 96)))
    {F : SPFormula K⸨X⸩ N} (hFΔ : F.productDepth ≤ 1)
    (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (n : ℝ) ^ (√(d : ℝ) / 96) ≤ F.nodeCount := by
  have h1 := SPFormula.two_rpow_sqrt_le_of_approximates_imm e hk h2k hFΔ hFP
  have h2 : (2 : ℝ) ^ ((k : ℝ) * (2 * (√(d : ℝ) / 96) + √(d : ℝ) / 96)) ≤
      (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 24 - 1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have h3 : (SPFormula.smCost d : ℝ) * (F.nodeCount : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 96)) * (F.nodeCount : ℝ) :=
    mul_le_mul_of_nonneg_right hsm (Nat.cast_nonneg _)
  exact border_rpow_of_two_rpow hk1 hnk (by linarith) (h2.trans (h1.trans h3))

/-- **Sharp `n ^ (√d / 288)` border lower bound for simple `ΣΠΣ` circuits** over every field. -/
theorem SPCircuit.rpow_sqrt_le_of_approximates_imm {K : Type u} [Field K] {n d N k : ℕ}
    [NeZero n] (e : Fin N → Fin d × Fin n × Fin n) (hk1 : 1 ≤ k)
    (hk : 4 * Nat.sqrt d ≤ k) (h2k : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1))
    (hsq : (48 : ℝ) ≤ √(d : ℝ))
    (hsm : (SPFormula.smCost d : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 96)))
    {C : SPCircuit K⸨X⸩ N} (hC : C.IsSimple) (hCΔ : C.productDepth ≤ 1)
    (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (n : ℝ) ^ (√(d : ℝ) / 288) ≤ (C.size + N + 1 : ℕ) := by
  have hF := SPFormula.rpow_sqrt_le_nodeCount_of_approximates_imm e hk1 hk h2k hnk hsq hsm
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula])
  have hpow : (C.toSPFormula.nodeCount : ℝ) ≤ ((C.size + N + 1 : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast (nodeCount_toSPFormula_le hC).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have hdiv := border_rpow_div_of_pow (by decide : (3 : ℕ) ≠ 0) (Nat.cast_nonneg _)
    (hF.trans hpow)
  rwa [show √(d : ℝ) / 96 / (3 : ℕ) = √(d : ℝ) / 288 by push_cast; ring] at hdiv

/-- **Sharp `√d` border lower bound for unrestricted multigraph `ΣΠΣ` circuits** (`Δ ≤ 1`,
unrestricted pole order, any field `K`). -/
theorem SPCircuit.rpow_sqrt_le_wireCount_of_approximates_imm {K : Type u} [Field K]
    {n d N k : ℕ} [NeZero n] (e : Fin N → Fin d × Fin n × Fin n) (hk1 : 1 ≤ k)
    (hk : 4 * Nat.sqrt d ≤ k) (h2k : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1))
    (hsq : (48 : ℝ) ≤ √(d : ℝ))
    (hsm : (SPFormula.smCost d : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 96)))
    {C : SPCircuit K⸨X⸩ N} (hCΔ : C.productDepth ≤ 1)
    (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (n : ℝ) ^ (√(d : ℝ) / 288) ≤ (C.wireCount + C.size + N + 1 : ℕ) := by
  have hF := SPFormula.rpow_sqrt_le_nodeCount_of_approximates_imm e hk1 hk h2k hnk hsq hsm
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula])
  have hpow : (C.toSPFormula.nodeCount : ℝ) ≤ ((C.wireCount + C.size + N + 1 : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast (nodeCount_toSPFormula_le_wireCount C).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have hdiv := border_rpow_div_of_pow (by decide : (3 : ℕ) ≠ 0) (Nat.cast_nonneg _)
    (hF.trans hpow)
  rwa [show √(d : ℝ) / 96 / (3 : ℕ) = √(d : ℝ) / 288 by push_cast; ring] at hdiv

end Quantitative

/-! ### Field-uniform superpolynomial constant-depth & unbounded `growingDepth` border bounds -/

section Uniform

private def borderTower4 (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ 2 ^ k

private theorem border_pow_lt_of_unfold {B N n c k δ Δ node : ℕ} (hn2 : 2 ≤ n) (hN : N ≤ n ^ k)
    (hδ : δ ≤ Δ) (hnode : node ≤ (B + N + 1) ^ (2 * δ + 1))
    (hlt : n ^ ((c + k + 2) * (2 * Δ + 1)) < node) : n ^ c < B := by
  by_contra hs
  have hB : B ≤ n ^ c := not_lt.mp hs
  have hbase : B + N + 1 ≤ n ^ (c + k + 2) := by
    have h1 : 1 ≤ n ^ (c + k) := Nat.one_le_pow _ _ (by omega)
    have hc_le : n ^ c ≤ n ^ (c + k) := Nat.pow_le_pow_right (by omega) (by omega)
    have hk_le : n ^ k ≤ n ^ (c + k) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 3 ≤ n ^ 2 := by nlinarith
    calc B + N + 1 ≤ 3 * n ^ (c + k) := by omega
      _ ≤ n ^ 2 * n ^ (c + k) := Nat.mul_le_mul_right _ h3
      _ = n ^ (c + k + 2) := by rw [← pow_add]; ring_nf
  have hmono : (B + N + 1) ^ (2 * δ + 1) ≤ n ^ ((c + k + 2) * (2 * Δ + 1)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hbase _).trans
      (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega))
  exact absurd (hnode.trans hmono) (not_le_of_gt hlt)

private theorem border_pow_lt_imm_core {K : Type*} [Field K] {n d N Δ c L : ℕ} [NeZero n]
    (hΔ : 1 ≤ Δ) (hL1 : 1 ≤ L) (h2L : 2 ^ L ≤ n) (hnL : n < 2 ^ (L + 1))
    (hdq : (80 * (c + 1)) ^ (4 ^ Δ - 1) ≤ d) (hdpow : (4 * Δ + 10) * (d + 1) ^ 2 ≤ L)
    (e : Fin N → Fin d × Fin n × Fin n) {F : SPFormula K⸨X⸩ N} (hFΔ : F.productDepth ≤ Δ)
    (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    n ^ c < F.nodeCount := by
  have hn2 : 2 ≤ n := (by norm_num : 2 ≤ 2 ^ 1).trans ((Nat.pow_le_pow_right two_pos hL1).trans h2L)
  have hdL : 10 * d ≤ L :=
    (Nat.mul_le_mul (by omega : 10 ≤ 4 * Δ + 10)
      ((Nat.le_succ d).trans (Nat.le_self_pow two_ne_zero _))).trans hdpow
  have hsm_nat : SPFormula.smCost d ^ Δ ≤ 2 ^ L := by
    refine (Nat.pow_le_pow_left (SPFormula.smCost_le_two_pow Nat.lt_two_pow_self) Δ).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right two_pos ?_
    have h4 : (2 * d + 1) * (d + 1) + 2 ≤ 4 * (d + 1) ^ 2 := by nlinarith
    exact (Nat.mul_le_mul_right Δ h4).trans ((by nlinarith : 4 * (d + 1) ^ 2 * Δ ≤ _).trans hdpow)
  set q := 4 ^ Δ - 1 with hqdef
  have hq : q ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) (by norm_num))
  have hqR : (4 ^ Δ - 1 : ℝ) = (q : ℝ) := by
    rw [hqdef, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]; push_cast; ring
  set R : ℝ := (d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ))
  have hR_ge : (80 * (c + 1 : ℕ) : ℝ) ≤ R := by
    change (80 * (c + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ))
    rw [hqR, one_div,
      ← Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ 80 * (c + 1 : ℕ)) hq]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdq) (by positivity)
  have hc1 : (1 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos c
  have hR80 : ((c + 1 : ℕ) : ℝ) ≤ R / 80 := by
    have : (80 : ℝ) * ((c + 1 : ℕ) : ℝ) ≤ R := by simpa only [Nat.cast_mul] using hR_ge
    linarith
  have hsmR : (SPFormula.smCost d ^ Δ : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) * (R / 80)) := by
    have h1 : (SPFormula.smCost d ^ Δ : ℝ) ≤ (2 : ℝ) ^ (L : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hsm_nat
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by nlinarith [Nat.cast_nonneg (α := ℝ) L]))
  have hbound := SPFormula.rpow_le_nodeCount_of_approximates_imm_growing_depth e hΔ hL1 hdL h2L hnL
    (by linarith) hsmR hFΔ hFP
  have hpow_le : ((n ^ (c + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (R / 80) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hR80
  exact Nat.cast_lt.mp ((Nat.cast_lt.mpr
    (Nat.pow_lt_pow_right (by omega : 1 < n) (Nat.lt_succ_self c))).trans_le
      (hpow_le.trans hbound))

private theorem border_tower_arith {K₀ m : ℕ} (hK₀ : 4 ≤ K₀) (hm : borderTower4 K₀ ≤ m) :
    let L := Nat.log 2 m
    let d := Nat.log 2 L
    let Δ := growingDepth m
    2 ≤ m ∧ 1 ≤ Δ ∧ 1 ≤ d ∧ 1 ≤ m / d ∧ (d - 1) * (m / d) + 1 ≤ m ∧
      2 ^ (L / 2) ≤ m / d ∧ m < (m / d) ^ 3 ∧
      2 * ((4 * Δ + 10) * (d + 1) ^ 2) ≤ L ∧
      ∀ A, A ≤ 2 ^ Nat.log 2 (Nat.log 2 d) → A ^ (4 ^ Δ - 1) ≤ d := by
  have hcube : ∀ d, 18 ≤ d → 28 * (d + 1) ^ 3 ≤ 2 ^ d := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ d hd ih =>
      have : 18 * d ≤ d ^ 2 := by nlinarith
      have : 18 * d ^ 2 ≤ d ^ 3 := by nlinarith
      calc 28 * (d + 2) ^ 3 ≤ 28 * (2 * (d + 1) ^ 3) :=
            Nat.mul_le_mul_left 28 (by nlinarith)
        _ = 2 * (28 * (d + 1) ^ 3) := by ring
        _ ≤ 2 * 2 ^ d := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (d + 1) := by ring
  have hlog2 : ∀ L, 4 ≤ L → Nat.log 2 L ≤ L / 2 := by
    intro L hL
    have hp : ∀ k, 2 ≤ k → 2 * k + 1 < 2 ^ (k + 1) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        calc 2 * (k + 1) + 1 ≤ 2 * (2 * k + 1) := by omega
          _ < 2 * 2 ^ (k + 1) := Nat.mul_lt_mul_of_pos_left ih two_pos
          _ = 2 ^ (k + 2) := by ring
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega)
      ((by omega : L ≤ 2 * (L / 2) + 1).trans_lt (hp _ (by omega))))
  have hm2 : 2 ≤ m :=
    ((by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos Nat.one_le_two_pow)).trans hm
  have hL : 2 ^ 2 ^ 2 ^ K₀ ≤ Nat.log 2 m := Nat.le_log_of_pow_le one_lt_two hm
  have hd : 2 ^ 2 ^ K₀ ≤ Nat.log 2 (Nat.log 2 m) := Nat.le_log_of_pow_le one_lt_two hL
  have hM : 2 ^ K₀ ≤ Nat.log 2 (Nat.log 2 (Nat.log 2 m)) := Nat.le_log_of_pow_le one_lt_two hd
  have hK : K₀ ≤ Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 m))) :=
    Nat.le_log_of_pow_le one_lt_two hM
  set L := Nat.log 2 m
  set d := Nat.log 2 L
  set M := Nat.log 2 d
  set Kv := Nat.log 2 M
  set Δ := growingDepth m
  have hK4 : 4 ≤ Kv := hK₀.trans hK
  have hΔ1 : 1 ≤ Δ := Nat.le_log_of_pow_le (by norm_num) (by simpa only [pow_one] using hK4)
  have hKv_ne : Kv ≠ 0 := by omega
  have h4Δ : 4 ^ Δ ≤ Kv := Nat.pow_log_le_self 4 hKv_ne
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.one_le_two_pow hM
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.one_le_two_pow hd
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.one_le_two_pow hL
  have h2K : 2 ^ Kv ≤ M := Nat.pow_log_le_self 2 hM_pos.ne'
  have h2M : 2 ^ M ≤ d := Nat.pow_log_le_self 2 hd_pos.ne'
  have h2d : 2 ^ d ≤ L := Nat.pow_log_le_self 2 hL_pos.ne'
  have hd18 : 18 ≤ d := by
    have h16 : 16 ≤ 2 ^ K₀ := (by norm_num : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos hK₀)
    have h65 : 2 ^ 16 ≤ 2 ^ 2 ^ K₀ := Nat.pow_le_pow_right two_pos h16
    omega
  have hL4 : 4 ≤ L := by
    have : 2 ^ 18 ≤ 2 ^ d := Nat.pow_le_pow_right two_pos hd18
    omega
  have hΔd : Δ ≤ d :=
    (Nat.log_le_self 4 _).trans ((Nat.log_le_self 2 _).trans (Nat.log_le_self 2 _))
  have hd_le_half : d ≤ 2 ^ (L / 2) := (hlog2 L hL4).trans Nat.lt_two_pow_self.le
  have h2half : 2 ^ (L / 2) ≤ m / d := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    calc 2 ^ (L / 2) * d ≤ 2 ^ (L / 2) * 2 ^ (L / 2) := Nat.mul_le_mul_left _ hd_le_half
      _ = 2 ^ (L / 2 + L / 2) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hn1 : 1 ≤ m / d := Nat.one_le_two_pow.trans h2half
  have hsz : (d - 1) * (m / d) + 1 ≤ m := by
    have hmul : d * (m / d) ≤ m := Nat.mul_div_le m d
    have hsub : (d - 1) * (m / d) + m / d = d * (m / d) := by
      have : (d - 1) + 1 = d := by omega
      calc (d - 1) * (m / d) + m / d = ((d - 1) + 1) * (m / d) := by ring
        _ = d * (m / d) := by rw [this]
    omega
  have hm_lt : m < (m / d) ^ 3 := by
    calc m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two m
      _ ≤ 2 ^ (3 * (L / 2)) := Nat.pow_le_pow_right two_pos (by omega)
      _ = (2 ^ (L / 2)) ^ 3 := by rw [pow_mul']
      _ ≤ (m / d) ^ 3 := Nat.pow_le_pow_left h2half 3
  have hquad : 2 * ((4 * Δ + 10) * (d + 1) ^ 2) ≤ L := by
    have h1 : 2 * (4 * Δ + 10) ≤ 28 * (d + 1) := by omega
    calc 2 * ((4 * Δ + 10) * (d + 1) ^ 2) = (2 * (4 * Δ + 10)) * (d + 1) ^ 2 := by ring
      _ ≤ (28 * (d + 1)) * (d + 1) ^ 2 := Nat.mul_le_mul_right _ h1
      _ = 28 * (d + 1) ^ 3 := by ring
      _ ≤ 2 ^ d := hcube d hd18
      _ ≤ L := h2d
  refine ⟨hm2, hΔ1, by omega, hn1, hsz, h2half, hm_lt, hquad, fun A hA => ?_⟩
  calc A ^ (4 ^ Δ - 1) ≤ (2 ^ Kv) ^ (4 ^ Δ - 1) := Nat.pow_le_pow_left hA _
    _ ≤ (2 ^ Kv) ^ Kv := Nat.pow_le_pow_right Nat.one_le_two_pow (by omega)
    _ = 2 ^ (Kv ^ 2) := by rw [← pow_mul, sq]
    _ ≤ 2 ^ (2 ^ Kv) := Nat.pow_le_pow_right two_pos (Nat.sq_le_two_pow hK4)
    _ ≤ 2 ^ M := Nat.pow_le_pow_right two_pos h2K
    _ ≤ d := h2M

/-- **Field-uniform superpolynomial constant-depth border lower bound for formulas approximating
`IMM_{n, d(n)}`** for any `d(n) → ∞` (unrestricted Laurent pole order, threshold `n₀` independent
of `K` and `char K`). -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_imm_of_tendsto {d : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N → Fin (d n) × Fin n × Fin n) (F : SPFormula K⸨X⸩ N),
      F.productDepth ≤ Δ → Approximates (rename e F.polynomial) (imm K n (d n)) →
      n ^ c < F.nodeCount := by
  set Δ' := max Δ 1
  obtain ⟨D, hD⟩ := eventually_atTop.mp
    ((eventually_ge_atTop ((80 * (c + 1)) ^ (4 ^ Δ' - 1))).and
      (eventually_mul_sq_le_two_pow (4 * Δ' + 10)))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (hd.eventually_ge_atTop D)
  refine ⟨max n₁ (2 ^ 2 ^ D), fun K _ n hn _ N e F hFΔ hFP => ?_⟩
  have hLD : 2 ^ D ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le one_lt_two ((le_max_right _ _).trans hn)
  have hL_ne : Nat.log 2 n ≠ 0 := by have := Nat.one_le_two_pow (n := D); omega
  set d' := min (d n) (Nat.log 2 (Nat.log 2 n))
  obtain ⟨hdq, hdpow_two⟩ := hD d' (le_min (hn₁ n ((le_max_left _ _).trans hn))
    (Nat.le_log_of_pow_le one_lt_two hLD))
  have h2d' : 2 ^ d' ≤ Nat.log 2 n :=
    (Nat.pow_le_pow_right two_pos (min_le_right _ _)).trans (Nat.pow_log_le_self 2 hL_ne)
  obtain ⟨G, hGP, hGnode, hGΔ⟩ :=
    SPFormula.exists_approximates_of_isProjection e (immVarEquiv n d') hFP
      (isProjection_imm_of_le (min_le_left _ _))
  exact (border_pow_lt_imm_core (le_max_right Δ 1) (by omega)
    (Nat.pow_log_le_self 2 (NeZero.ne n)) (Nat.lt_pow_succ_log_self one_lt_two n)
    hdq (hdpow_two.trans h2d') (immVarEquiv n d') (hGΔ.trans (hFΔ.trans (le_max_left Δ 1)))
    hGP).trans_le hGnode

/-- **Field-uniform constant-depth border lower bound for `IMM_{n, ⌊log₂ ⌊log₂ n⌋⌋}`** (direct
plug-in for Nisan–Wigderson border PIT). -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_imm_loglog (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N → Fin (Nat.log 2 (Nat.log 2 n)) × Fin n × Fin n) (F : SPFormula K⸨X⸩ N),
      F.productDepth ≤ Δ →
      Approximates (rename e F.polynomial) (imm K n (Nat.log 2 (Nat.log 2 n))) →
      n ^ c < F.nodeCount :=
  SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_imm_of_tendsto
    ((Nat.tendsto_log_atTop one_lt_two).comp (Nat.tendsto_log_atTop one_lt_two)) Δ c

private theorem border_card_imm_vars_le {n N a b : ℕ} {d : ℕ → ℕ} (hn2 : 2 ≤ n) (hna : a ≤ n)
    (hab : d n ≤ a * (n + 1) ^ b) (e : Fin N ≃ Fin (d n) × Fin n × Fin n) :
    N ≤ n ^ (2 * b + 3) := by
  have hcard : N = d n * (n * n) := by simpa using Fintype.card_congr e
  have hd_le : d n ≤ n ^ (2 * b + 1) := by
    calc d n ≤ a * (n + 1) ^ b := hab
      _ ≤ n * (n ^ 2) ^ b := Nat.mul_le_mul hna (Nat.pow_le_pow_left (by nlinarith) b)
      _ = n ^ (2 * b + 1) := by rw [← pow_mul, ← pow_succ']
  calc N = d n * (n * n) := hcard
    _ ≤ n ^ (2 * b + 1) * n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hd_le
    _ = n ^ (2 * b + 3) := by rw [← pow_add]

/-- **Field-uniform superpolynomial constant-depth border lower bound for simple circuits
approximating `IMM_{n, d(n)}`** (`ω(1) ≤ d(n) ≤ poly(n)`). -/
theorem SPCircuit.exists_forall_pow_lt_size_of_approximates_imm_of_tendsto {d : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (hd_poly : PolynomiallyBounded d) (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin (d n) × Fin n × Fin n) (C : SPCircuit K⸨X⸩ N),
      C.IsSimple → C.productDepth ≤ Δ →
      Approximates (rename e C.polynomial) (imm K n (d n)) → n ^ c < C.size := by
  obtain ⟨a, b, hab⟩ := Cslib.polynomiallyBounded_iff_le.mp hd_poly
  obtain ⟨n₁, hn₁⟩ := SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_imm_of_tendsto hd Δ
    ((c + (2 * b + 3) + 2) * (2 * Δ + 1))
  refine ⟨max n₁ (max 2 a), fun K _ n hn _ N e C hC hCΔ hCP => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 a).trans ((le_max_right n₁ _).trans hn)
  have hna : a ≤ n := (le_max_right 2 a).trans ((le_max_right n₁ _).trans hn)
  exact border_pow_lt_of_unfold hn2 (border_card_imm_vars_le hn2 hna (hab n) e) hCΔ
    (nodeCount_toSPFormula_le hC)
    (hn₁ K ((le_max_left n₁ _).trans hn) (fun v => e v) C.toSPFormula
      ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula]))

/-- **Field-uniform superpolynomial constant-depth border lower bound for unrestricted multigraph
circuits approximating `IMM_{n, d(n)}`** (`ω(1) ≤ d(n) ≤ poly(n)`). -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_imm_of_tendsto {d : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (hd_poly : PolynomiallyBounded d) (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin (d n) × Fin n × Fin n) (C : SPCircuit K⸨X⸩ N),
      C.productDepth ≤ Δ → Approximates (rename e C.polynomial) (imm K n (d n)) →
      n ^ c < C.wireCount + C.size := by
  obtain ⟨a, b, hab⟩ := Cslib.polynomiallyBounded_iff_le.mp hd_poly
  obtain ⟨n₁, hn₁⟩ := SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_imm_of_tendsto hd Δ
    ((c + (2 * b + 3) + 2) * (2 * Δ + 1))
  refine ⟨max n₁ (max 2 a), fun K _ n hn _ N e C hCΔ hCP => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 a).trans ((le_max_right n₁ _).trans hn)
  have hna : a ≤ n := (le_max_right 2 a).trans ((le_max_right n₁ _).trans hn)
  exact border_pow_lt_of_unfold hn2 (border_card_imm_vars_le hn2 hna (hab n) e) hCΔ
    (nodeCount_toSPFormula_le_wireCount C)
    (hn₁ K ((le_max_left n₁ _).trans hn) (fun v => e v) C.toSPFormula
      ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula]))

private theorem border_imm_square_growing_depth_core (c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N → Fin n × Fin n × Fin n) (F : SPFormula K⸨X⸩ N),
      F.productDepth ≤ growingDepth n → Approximates (rename e F.polynomial) (imm K n n) →
      n ^ ((c + 5) * (2 * growingDepth n + 1)) < F.nodeCount := by
  set K₀ := max 4 (160 * (c + 5) + 81)
  refine ⟨borderTower4 K₀, fun K _ n hn _ N e F hFΔ hFP => ?_⟩
  obtain ⟨hn2, hΔ1, _, _, _, _, _, hquad, hpow⟩ := border_tower_arith (le_max_left 4 _) hn
  set d' := Nat.log 2 (Nat.log 2 n)
  set Kv := Nat.log 2 (Nat.log 2 d')
  set Δ := growingDepth n
  have hK : K₀ ≤ Kv :=
    Nat.le_log_of_pow_le one_lt_two (Nat.le_log_of_pow_le one_lt_two
      (Nat.le_log_of_pow_le one_lt_two (Nat.le_log_of_pow_le one_lt_two hn)))
  have hK_ge : 160 * (c + 5) + 81 ≤ Kv := (le_max_right 4 _).trans hK
  have hΔle : 2 * Δ + 1 ≤ 2 * (Kv + 1) := by
    have : Δ ≤ Kv := Nat.log_le_self 4 Kv
    omega
  have hbase : 80 * ((c + 5) * (2 * Δ + 1) + 1) ≤ 2 ^ Kv := by
    have hlin : 80 * ((c + 5) * (2 * Δ + 1) + 1) ≤ (160 * (c + 5) + 80) * (Kv + 1) := by
      calc 80 * ((c + 5) * (2 * Δ + 1) + 1)
          ≤ 80 * ((c + 5) * (2 * (Kv + 1)) + (Kv + 1)) :=
            Nat.mul_le_mul_left 80 (Nat.add_le_add (Nat.mul_le_mul_left _ hΔle) (by omega))
        _ = (160 * (c + 5) + 80) * (Kv + 1) := by ring
    exact hlin.trans ((by nlinarith : _ ≤ Kv ^ 2).trans (Nat.sq_le_two_pow (by omega)))
  obtain ⟨G, hGP, hGnode, hGΔ⟩ :=
    SPFormula.exists_approximates_of_isProjection e (immVarEquiv n d') hFP
      (isProjection_imm_of_le ((Nat.log_le_self 2 _).trans (Nat.log_le_self 2 n)))
  have hL1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by simpa only [pow_one] using hn2)
  have hdpow : (4 * Δ + 10) * (d' + 1) ^ 2 ≤ Nat.log 2 n :=
    (Nat.le_mul_of_pos_left _ two_pos).trans hquad
  exact (border_pow_lt_imm_core hΔ1 hL1
    (Nat.pow_log_le_self 2 (NeZero.ne n)) (Nat.lt_pow_succ_log_self one_lt_two n)
    (hpow _ hbase) hdpow (immVarEquiv n d') (hGΔ.trans hFΔ) hGP).trans_le hGnode

/-- **Field-uniform unbounded `growingDepth` border lower bound for formulas approximating
canonical square `IMM_{n, n}`**. -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_imm_square_growing_depth
    (c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N → Fin n × Fin n × Fin n) (F : SPFormula K⸨X⸩ N),
      F.productDepth ≤ growingDepth n → Approximates (rename e F.polynomial) (imm K n n) →
      n ^ c < F.nodeCount := by
  obtain ⟨n₁, hn₁⟩ := border_imm_square_growing_depth_core.{u} c
  exact ⟨max n₁ 2, fun K _ n hn _ N e F hFΔ hFP =>
    (Nat.pow_le_pow_right (NeZero.pos n) (by nlinarith)).trans_lt
      (hn₁ K ((le_max_left n₁ 2).trans hn) e F hFΔ hFP)⟩

/-- **Field-uniform unbounded `growingDepth` border lower bound for simple circuits approximating
canonical square `IMM_{n, n}`**. -/
theorem SPCircuit.exists_forall_pow_lt_size_of_approximates_imm_square_growing_depth (c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin n × Fin n × Fin n) (C : SPCircuit K⸨X⸩ N),
      C.IsSimple → C.productDepth ≤ growingDepth n →
      Approximates (rename e C.polynomial) (imm K n n) → n ^ c < C.size := by
  obtain ⟨n₁, hn₁⟩ := border_imm_square_growing_depth_core.{u} c
  refine ⟨max n₁ 2, fun K _ n hn _ N e C hC hCΔ hCP => ?_⟩
  have hN : N ≤ n ^ 3 := by
    have hcard : N = n * (n * n) := by simpa using Fintype.card_congr e
    exact hcard.le.trans_eq (by ring)
  exact border_pow_lt_of_unfold ((le_max_right n₁ 2).trans hn) hN hCΔ (nodeCount_toSPFormula_le hC)
    (hn₁ K ((le_max_left n₁ 2).trans hn) (fun v => e v) C.toSPFormula
      ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula]))

/-- **Field-uniform unbounded `growingDepth` border lower bound for unrestricted multigraph circuits
approximating canonical square `IMM_{n, n}`**. -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_imm_square_growing_depth
    (c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin n × Fin n × Fin n) (C : SPCircuit K⸨X⸩ N),
      C.productDepth ≤ growingDepth n → Approximates (rename e C.polynomial) (imm K n n) →
      n ^ c < C.wireCount + C.size := by
  obtain ⟨n₁, hn₁⟩ := border_imm_square_growing_depth_core.{u} c
  refine ⟨max n₁ 2, fun K _ n hn _ N e C hCΔ hCP => ?_⟩
  have hN : N ≤ n ^ 3 := by
    have hcard : N = n * (n * n) := by simpa using Fintype.card_congr e
    exact hcard.le.trans_eq (by ring)
  exact border_pow_lt_of_unfold ((le_max_right n₁ 2).trans hn) hN hCΔ
    (nodeCount_toSPFormula_le_wireCount C)
    (hn₁ K ((le_max_left n₁ 2).trans hn) (fun v => e v) C.toSPFormula
      ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula]))

/-- **Field-uniform constant-depth border lower bound for formulas approximating `IMM_{n, n}`**. -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_imm_square (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N → Fin n × Fin n × Fin n) (F : SPFormula K⸨X⸩ N),
      F.productDepth ≤ Δ → Approximates (rename e F.polynomial) (imm K n n) →
      n ^ c < F.nodeCount :=
  SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_imm_of_tendsto tendsto_id Δ c

/-- **Field-uniform constant-depth border lower bound for simple circuits approximating
`IMM_{n, n}`**. -/
theorem SPCircuit.exists_forall_pow_lt_size_of_approximates_imm_square (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin n × Fin n × Fin n) (C : SPCircuit K⸨X⸩ N),
      C.IsSimple → C.productDepth ≤ Δ → Approximates (rename e C.polynomial) (imm K n n) →
      n ^ c < C.size :=
  SPCircuit.exists_forall_pow_lt_size_of_approximates_imm_of_tendsto tendsto_id
    PolynomiallyBounded.id Δ c

/-- **Field-uniform constant-depth border lower bound for unrestricted multigraph circuits
approximating `IMM_{n, n}`**. -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_imm_square (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin n × Fin n × Fin n) (C : SPCircuit K⸨X⸩ N),
      C.productDepth ≤ Δ → Approximates (rename e C.polynomial) (imm K n n) →
      n ^ c < C.wireCount + C.size :=
  SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_imm_of_tendsto tendsto_id
    PolynomiallyBounded.id Δ c

private theorem exists_forall_border_growing_depth_of_matrix_family
    (P : ∀ (K : Type u) [Field K] (m : ℕ), MvPolynomial (Fin (m * m)) K)
    (hP : ∀ (K : Type u) [Field K] {m d' n : ℕ} [NeZero n],
      1 ≤ d' → (d' - 1) * n + 1 ≤ m → IsProjection (imm K n d') (P K m)) (c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      (∀ F : SPFormula K⸨X⸩ (m * m), F.productDepth ≤ growingDepth m →
        Approximates F.polynomial (P K m) → m ^ c < F.nodeCount) ∧
      (∀ C : SPCircuit K⸨X⸩ (m * m), C.IsSimple → C.productDepth ≤ growingDepth m →
        Approximates C.polynomial (P K m) → m ^ c < C.size) ∧
      (∀ C : SPCircuit K⸨X⸩ (m * m), C.productDepth ≤ growingDepth m →
        Approximates C.polynomial (P K m) → m ^ c < C.wireCount + C.size) := by
  set K₀ := max 4 (480 * (c + 4) + 81)
  refine ⟨borderTower4 K₀, fun K _ m hm => ?_⟩
  obtain ⟨hm2, hΔ1, hd1, hn1, hsz, h2half, hm_lt, hquad, hpow⟩ :=
    border_tower_arith (le_max_left 4 _) hm
  set d' := Nat.log 2 (Nat.log 2 m)
  set n := m / d'
  set Kv := Nat.log 2 (Nat.log 2 d')
  set Δ := growingDepth m
  have : NeZero n := ⟨by omega⟩
  have hK : K₀ ≤ Kv :=
    Nat.le_log_of_pow_le one_lt_two (Nat.le_log_of_pow_le one_lt_two
      (Nat.le_log_of_pow_le one_lt_two (Nat.le_log_of_pow_le one_lt_two hm)))
  have hK_ge : 480 * (c + 4) + 81 ≤ Kv := (le_max_right 4 _).trans hK
  have hΔle : 2 * Δ + 1 ≤ 2 * (Kv + 1) := by
    have : Δ ≤ Kv := Nat.log_le_self 4 Kv
    omega
  set ceff := 3 * ((c + 4) * (2 * Δ + 1))
  have hbase : 80 * (ceff + 1) ≤ 2 ^ Kv := by
    have hlin : 80 * (ceff + 1) ≤ (480 * (c + 4) + 80) * (Kv + 1) := by
      calc 80 * (3 * ((c + 4) * (2 * Δ + 1)) + 1)
          ≤ 80 * (3 * ((c + 4) * (2 * (Kv + 1))) + (Kv + 1)) :=
            Nat.mul_le_mul_left 80 (Nat.add_le_add
              (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hΔle)) (by omega))
        _ = (480 * (c + 4) + 80) * (Kv + 1) := by ring
    exact hlin.trans ((by nlinarith : _ ≤ Kv ^ 2).trans (Nat.sq_le_two_pow (by omega)))
  have hLn_ge : Nat.log 2 m / 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two h2half
  have hdpow : (4 * Δ + 10) * (d' + 1) ^ 2 ≤ Nat.log 2 n := by omega
  have hLn1 : 1 ≤ Nat.log 2 n :=
    (Nat.mul_pos (by omega : 0 < 4 * Δ + 10) (Nat.pow_pos (Nat.succ_pos d'))).trans_le hdpow
  have hF_mul : ∀ F : SPFormula K⸨X⸩ (m * m), F.productDepth ≤ Δ →
      Approximates F.polynomial (P K m) → m ^ ((c + 4) * (2 * Δ + 1)) < F.nodeCount := by
    intro F hFΔ hFP
    have hFP_id : Approximates (rename (id : Fin (m * m) → Fin (m * m)) F.polynomial) (P K m) := by
      simpa only [rename_id, AlgHom.id_apply] using hFP
    obtain ⟨G, hGP, hGnode, hGΔ⟩ :=
      SPFormula.exists_approximates_of_isProjection id (immVarEquiv n d') hFP_id (hP K hd1 hsz)
    have hlt := border_pow_lt_imm_core hΔ1 hLn1
      (Nat.pow_log_le_self 2 (NeZero.ne n)) (Nat.lt_pow_succ_log_self one_lt_two n)
      (hpow _ hbase) hdpow (immVarEquiv n d') (hGΔ.trans hFΔ) hGP
    have hmpow : m ^ ((c + 4) * (2 * Δ + 1)) ≤ n ^ ceff :=
      (Nat.pow_le_pow_left hm_lt.le _).trans_eq (by rw [← pow_mul])
    exact (hmpow.trans_lt hlt).trans_le hGnode
  refine ⟨fun F hFΔ hFP =>
      (Nat.pow_le_pow_right (by omega) (by nlinarith)).trans_lt (hF_mul F hFΔ hFP),
    fun C hC hCΔ hCP =>
      border_pow_lt_of_unfold hm2 (le_of_eq (sq m).symm) hCΔ (SPCircuit.nodeCount_toSPFormula_le hC)
        (hF_mul C.toSPFormula ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
          (by rwa [SPCircuit.polynomial_toSPFormula])),
    fun C hCΔ hCP =>
      border_pow_lt_of_unfold hm2 (le_of_eq (sq m).symm) hCΔ
        (SPCircuit.nodeCount_toSPFormula_le_wireCount C)
        (hF_mul C.toSPFormula ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
          (by rwa [SPCircuit.polynomial_toSPFormula]))⟩

/-- **Field-uniform unbounded `growingDepth` border lower bound for formulas approximating
`detFamily K`** (`DET_m ∈ VP K`, all fields & characteristics `p ≥ 0`). -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_detFamily_growing_depth
    (c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ F : SPFormula K⸨X⸩ ((detFamily K).vars m),
        F.productDepth ≤ growingDepth m → Approximates F.polynomial ((detFamily K).poly m) →
        m ^ c < F.nodeCount := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_border_growing_depth_of_matrix_family.{u}
    (fun K _ m => (detFamily K).poly m)
    (fun K _ _ _ _ _ hd1 hsz => isProjection_det_mono hsz (isProjection_imm_det (K := K) hd1)) c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).1⟩

/-- **Field-uniform unbounded `growingDepth` border lower bound for simple circuits approximating
`detFamily K`** (`DET_m ∈ VP K`, unconditionally separating `VP K` from unrestricted-pole-order
border `growingDepth`-depth circuits over every field `K`). -/
theorem SPCircuit.exists_forall_pow_lt_size_of_approximates_detFamily_growing_depth (c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((detFamily K).vars m),
        C.IsSimple → C.productDepth ≤ growingDepth m →
        Approximates C.polynomial ((detFamily K).poly m) → m ^ c < C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_border_growing_depth_of_matrix_family.{u}
    (fun K _ m => (detFamily K).poly m)
    (fun K _ _ _ _ _ hd1 hsz => isProjection_det_mono hsz (isProjection_imm_det (K := K) hd1)) c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.1⟩

/-- **Field-uniform unbounded `growingDepth` border lower bound for unrestricted multigraph circuits
approximating `detFamily K`** (`DET_m ∈ VP K`). -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_detFamily_growing_depth
    (c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((detFamily K).vars m),
        C.productDepth ≤ growingDepth m → Approximates C.polynomial ((detFamily K).poly m) →
        m ^ c < C.wireCount + C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_border_growing_depth_of_matrix_family.{u}
    (fun K _ m => (detFamily K).poly m)
    (fun K _ _ _ _ _ hd1 hsz => isProjection_det_mono hsz (isProjection_imm_det (K := K) hd1)) c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.2⟩

/-- **Field-uniform unbounded `growingDepth` border lower bound for formulas approximating
`permFamily K`** (`PERM_m`, all fields & characteristics `p ≥ 0`, including `p = 2`). -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_permFamily_growing_depth
    (c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ F : SPFormula K⸨X⸩ ((permFamily K).vars m),
        F.productDepth ≤ growingDepth m → Approximates F.polynomial ((permFamily K).poly m) →
        m ^ c < F.nodeCount := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_border_growing_depth_of_matrix_family.{u}
    (fun K _ m => (permFamily K).poly m)
    (fun K _ _ _ _ _ hd1 hsz =>
      isProjection_permanent_mono hsz (isProjection_imm_permanent (K := K) hd1)) c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).1⟩

/-- **Field-uniform unbounded `growingDepth` border lower bound for simple circuits approximating
`permFamily K`** (all fields & characteristics `p ≥ 0`, including `p = 2`). -/
theorem SPCircuit.exists_forall_pow_lt_size_of_approximates_permFamily_growing_depth (c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((permFamily K).vars m),
        C.IsSimple → C.productDepth ≤ growingDepth m →
        Approximates C.polynomial ((permFamily K).poly m) → m ^ c < C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_border_growing_depth_of_matrix_family.{u}
    (fun K _ m => (permFamily K).poly m)
    (fun K _ _ _ _ _ hd1 hsz =>
      isProjection_permanent_mono hsz (isProjection_imm_permanent (K := K) hd1)) c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.1⟩

/-- **Field-uniform unbounded `growingDepth` border lower bound for unrestricted multigraph circuits
approximating `permFamily K`** (all fields & characteristics `p ≥ 0`, including `p = 2`). -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_permFamily_growing_depth
    (c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((permFamily K).vars m),
        C.productDepth ≤ growingDepth m → Approximates C.polynomial ((permFamily K).poly m) →
        m ^ c < C.wireCount + C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_border_growing_depth_of_matrix_family.{u}
    (fun K _ m => (permFamily K).poly m)
    (fun K _ _ _ _ _ hd1 hsz =>
      isProjection_permanent_mono hsz (isProjection_imm_permanent (K := K) hd1)) c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.2⟩

/-- **Field-uniform constant-depth border lower bound for formulas approximating `detFamily K`**. -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_detFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ F : SPFormula K⸨X⸩ ((detFamily K).vars m),
        F.productDepth ≤ Δ → Approximates F.polynomial ((detFamily K).poly m) →
        m ^ c < F.nodeCount := by
  obtain ⟨m₁, hm₁⟩ :=
    SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_detFamily_growing_depth.{u} c
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp (tendsto_growingDepth.eventually_ge_atTop Δ)
  exact ⟨max m₁ m₂, fun K _ m hm F hΔ =>
    hm₁ K ((le_max_left _ _).trans hm) F (hΔ.trans (hm₂ m ((le_max_right _ _).trans hm)))⟩

/-- **Field-uniform constant-depth border lower bound for simple circuits approximating
`detFamily K`** (separating unrestricted-pole-order border constant-depth circuits from `VP K` over
every field `K` via `detFamily_mem_VP`). -/
theorem SPCircuit.exists_forall_pow_lt_size_of_approximates_detFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((detFamily K).vars m),
        C.IsSimple → C.productDepth ≤ Δ → Approximates C.polynomial ((detFamily K).poly m) →
        m ^ c < C.size := by
  obtain ⟨m₁, hm₁⟩ :=
    SPCircuit.exists_forall_pow_lt_size_of_approximates_detFamily_growing_depth.{u} c
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp (tendsto_growingDepth.eventually_ge_atTop Δ)
  exact ⟨max m₁ m₂, fun K _ m hm C hC hΔ =>
    hm₁ K ((le_max_left _ _).trans hm) C hC (hΔ.trans (hm₂ m ((le_max_right _ _).trans hm)))⟩

/-- **Field-uniform constant-depth border lower bound for unrestricted multigraph circuits
approximating `detFamily K`**. -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_detFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((detFamily K).vars m),
        C.productDepth ≤ Δ → Approximates C.polynomial ((detFamily K).poly m) →
        m ^ c < C.wireCount + C.size := by
  obtain ⟨m₁, hm₁⟩ :=
    SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_detFamily_growing_depth.{u} c
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp (tendsto_growingDepth.eventually_ge_atTop Δ)
  exact ⟨max m₁ m₂, fun K _ m hm C hΔ =>
    hm₁ K ((le_max_left _ _).trans hm) C (hΔ.trans (hm₂ m ((le_max_right _ _).trans hm)))⟩

/-- **Field-uniform constant-depth border lower bound for formulas approximating
`permFamily K`**. -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_permFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ F : SPFormula K⸨X⸩ ((permFamily K).vars m),
        F.productDepth ≤ Δ → Approximates F.polynomial ((permFamily K).poly m) →
        m ^ c < F.nodeCount := by
  obtain ⟨m₁, hm₁⟩ :=
    SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_permFamily_growing_depth.{u} c
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp (tendsto_growingDepth.eventually_ge_atTop Δ)
  exact ⟨max m₁ m₂, fun K _ m hm F hΔ =>
    hm₁ K ((le_max_left _ _).trans hm) F (hΔ.trans (hm₂ m ((le_max_right _ _).trans hm)))⟩

/-- **Field-uniform constant-depth border lower bound for simple circuits approximating
`permFamily K`**. -/
theorem SPCircuit.exists_forall_pow_lt_size_of_approximates_permFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((permFamily K).vars m),
        C.IsSimple → C.productDepth ≤ Δ → Approximates C.polynomial ((permFamily K).poly m) →
        m ^ c < C.size := by
  obtain ⟨m₁, hm₁⟩ :=
    SPCircuit.exists_forall_pow_lt_size_of_approximates_permFamily_growing_depth.{u} c
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp (tendsto_growingDepth.eventually_ge_atTop Δ)
  exact ⟨max m₁ m₂, fun K _ m hm C hC hΔ =>
    hm₁ K ((le_max_left _ _).trans hm) C hC (hΔ.trans (hm₂ m ((le_max_right _ _).trans hm)))⟩

/-- **Field-uniform constant-depth border lower bound for unrestricted multigraph circuits
approximating `permFamily K`**. -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_permFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((permFamily K).vars m),
        C.productDepth ≤ Δ → Approximates C.polynomial ((permFamily K).poly m) →
        m ^ c < C.wireCount + C.size := by
  obtain ⟨m₁, hm₁⟩ :=
    SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_permFamily_growing_depth.{u} c
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp (tendsto_growingDepth.eventually_ge_atTop Δ)
  exact ⟨max m₁ m₂, fun K _ m hm C hΔ =>
    hm₁ K ((le_max_left _ _).trans hm) C (hΔ.trans (hm₂ m ((le_max_right _ _).trans hm)))⟩

end Uniform

end Cslib.Circuits.Arithmetic
