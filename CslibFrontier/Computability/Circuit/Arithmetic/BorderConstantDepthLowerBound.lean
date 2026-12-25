/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.ConstantDepthAllFields
import CslibFrontier.Computability.Circuit.Arithmetic.FormulaOps
import CslibFrontier.Computability.Circuit.Arithmetic.SeparatingModule
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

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

Kumar (*On the Power of Border of Depth-3 Arithmetic Circuits*, ACM TOCT 12(1), Article 5,
pp. 5:1-5:8, Feb 2020, `doi:10.1145/3371506`) places every degree-`d` polynomial in border `ΣΠΣ`
of top fan-in `2`, not polynomial size (its bottom fan-in / `wireCount` for `IMM_{n, d}` is
superpolynomial). The sharp `√d` theorems here (`SPFormula.two_rpow_sqrt_le_of_approximates_imm`,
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
  have hMP : M.map (evalTest · P) = relMatrix blk A B P := by
    ext r c
    simp only [Matrix.map_apply, M, Matrix.of_apply, evalTest, eval_X, relMatrix_apply]
  have hMQ : M.map (evalTestAlg · Q) = relMatrix blk A B Q := by
    ext r c
    simp only [Matrix.map_apply, M, Matrix.of_apply, evalTestAlg, aeval_X, relMatrix_apply]
  exact hMP ▸ rank_map_evalTest_le_of_approximates M hQ (hMQ.symm ▸ le_rfl)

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
    have hQ_eq : aeval (fun s => MvPolynomial.map HahnSeries.C (σK s)) (rename e F.polynomial) =
        rename f (SPFormula.substFormula (SPFormula.constInput ρ') F).polynomial := by
      rw [SPFormula.polynomial_substFormula]
      change ((aeval fun s => MvPolynomial.map HahnSeries.C (σK s)).comp (rename e)) F.polynomial =
        ((rename f).comp (aeval fun v => (SPFormula.constInput ρ' v).polynomial)) F.polynomial
      refine AlgHom.congr_fun (algHom_ext fun v => ?_) F.polynomial
      simp only [AlgHom.comp_apply, rename_X, aeval_X, SPFormula.polynomial_constInput, σK, ρ']
      cases ρ (e v) with
      | inl t => simp only [Sum.elim_inl, map_X, Sum.map_inl, rename_X, Equiv.apply_symm_apply]
      | inr a => simp only [Sum.elim_inr, map_C, Sum.map_inr, rename_C]
    rw [hQ_eq] at haev
    exact hρ ▸ haev
  · simpa only [mul_one] using SPFormula.nodeCount_substFormula_le (S := 1)
      (fun v => (SPFormula.nodeCount_constInput ρ' v).le) le_rfl F
  · simpa only [add_zero] using SPFormula.productDepth_substFormula_le (B := 0)
      (fun v => (SPFormula.productDepth_constInput ρ' v).le) F

/-- Pulling back a set-multilinear border formula approximating `IMM_{n, d}` along `wordSubst`
yields a set-multilinear border formula approximating `rename f (wordPoly K w 0)` with identical
`nodeCount` and no larger `productDepth`. -/
theorem SPFormula.IsSetMultilinear.exists_approximates_wordPoly_of_imm
    {K : Type*} [CommRing K] {n d N k : ℕ} [NeZero n] {w : Fin d → ℤ}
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
  let f := Fintype.equivFin (WordVar w)
  let ρ : Fin N → Option (Fin (Fintype.card (WordVar w))) :=
    fun v => (wordSubst w 0 n K (e v)).elim (fun x => some (f x)) fun _ => none
  let σK : Fin d × Fin n × Fin n → MvPolynomial (Fin (Fintype.card (WordVar w))) K :=
    fun s => (wordSubst w 0 n K s).elim (fun x => X (f x)) fun _ => 0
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
    have hR : aeval σK (imm K n d) = rename f (wordPoly K w 0) := by
      rw [← projection_wordSubst_imm hw hn (Nat.two_pow_pos _)]
      change (aeval σK) (imm K n d) =
        ((rename f).comp (projection (wordSubst w 0 n K))) (imm K n d)
      refine AlgHom.congr_fun (algHom_ext fun s => ?_) (imm K n d)
      simp only [aeval_X, AlgHom.comp_apply, projection_X, σK]
      cases h : wordSubst w 0 n K s with
      | inl x => simp only [Sum.elim_inl, rename_X]
      | inr a => simp only [Sum.elim_inr, wordSubst_eq_inr h, map_zero]
    have hL : aeval (fun s => MvPolynomial.map HahnSeries.C (σK s)) (rename e F.polynomial) =
        (SPFormula.subst ρ F).polynomial := by
      rw [polynomial_subst, aeval_rename]
      refine congrArg (aeval · F.polynomial) (funext fun v => ?_)
      simp only [Function.comp_apply, σK, ρ]
      cases wordSubst w 0 n K (e v) with
      | inl x => simp only [Sum.elim_inl, map_X, Option.elim_some]
      | inr a => simp only [Sum.elim_inr, map_zero, Option.elim_none]
    rwa [hL, hR] at haev
  · rw [Fintype.card_congr ((f.symm.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype i)),
      Fintype.card_fin]

/-- Combine a relative-rank lower bound `2 ^ (-|s| / 2)` with an upper bound `B * 2 ^ (-(k * D))`
and `|s| ≤ k` to obtain `2 ^ (k * (D - 1 / 2)) ≤ B`. -/
theorem two_rpow_le_of_relRank_wordPoly {k : ℕ} {D B : ℝ} {s : ℤ}
    (hs : (s.natAbs : ℝ) ≤ (k : ℝ))
    (hup : (2 : ℝ) ^ (-(s.natAbs : ℝ) / 2) ≤ B * 2 ^ (-((k : ℝ) * D))) :
    (2 : ℝ) ^ ((k : ℝ) * (D - 1 / 2)) ≤ B := by
  refine le_of_mul_le_mul_right (le_trans ?_ ((Real.rpow_le_rpow_of_exponent_le one_le_two
    (by linarith : -(k : ℝ) / 2 ≤ -(s.natAbs : ℝ) / 2)).trans hup)) (by positivity)
  rw [← Real.rpow_add two_pos]
  exact le_of_eq (congrArg ((2 : ℝ) ^ ·) (by ring))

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
    {K : Type*} [CommRing K] [Nontrivial K] {n d N : ℕ} [NeZero n]
    {e : Fin N → Fin d × Fin n × Fin n} {F : SPFormula K⸨X⸩ N}
    (hF : F.IsSemSetMultilinear (fun v => (e v).1))
    (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    MvPolynomial.IsSetMultilinear (fun v => (e v).1) Finset.univ F.polynomial := by
  classical
  obtain ⟨S, hS⟩ := hF.exists_isSetMultilinear_polynomial
  suffices hS_eq : S = Finset.univ from hS_eq ▸ hS
  by_contra hneS
  have happrox0 : Approximates (0 : MvPolynomial (Fin d × Fin n × Fin n) K⸨X⸩) (imm K n d) := by
    have h := hFP.smProj Prod.fst Finset.univ
    rwa [← rename_smProj (blk := fun v => (e v).1) (blk' := Prod.fst) e (fun _ => rfl),
      hS.smProj_eq_zero (Ne.symm hneS), map_zero, smProj_imm] at h
  have himm0 : imm K n d = 0 := by
    ext m
    simpa only [AddMonoidAlgebra.coeff_zero, zero_apply, HahnSeries.coeff_zero, ↓reduceIte] using
      (happrox0 m 0 le_rfl).symm
  let ev := eval fun p : Fin d × Fin n × Fin n => if p.2.1 = p.2.2 then (1 : K) else 0
  have hev : ev (imm K n d) = 1 := by
    change (ev.mapMatrix (List.ofFn (immMatrix K n d)).prod) 0 0 = 1
    rw [map_list_prod, List.map_ofFn]
    have hconst : (ev.mapMatrix ∘ immMatrix K n d) = fun _ => (1 : Matrix (Fin n) (Fin n) K) := by
      funext i
      ext a b
      simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, immMatrix,
        Matrix.of_apply, ev, eval_X, Matrix.one_apply]
    rw [hconst, List.ofFn_const, List.prod_replicate, one_pow, Matrix.one_apply_eq]
  rw [himm0, map_zero] at hev
  exact zero_ne_one hev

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

/-- **Quantitative growing-depth border lower bound for formulas**
(`n ^ (d ^ (1 / (4^Δ - 1)) / 80)`) over every field `K`. -/
theorem SPFormula.rpow_le_nodeCount_of_approximates_imm_growing_depth {K : Type*} [Field K]
    {n d N k Δ : ℕ} [NeZero n] (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ)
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
  exact rpow_le_of_two_rpow_mul hnk (by linarith)
    (h2.trans (h1.trans (mul_le_mul_of_nonneg_right hsm (by positivity))))

/-- **Quantitative growing-depth border lower bound for simple circuits** over every field `K`. -/
theorem SPCircuit.rpow_le_of_approximates_imm_growing_depth {K : Type u} [Field K]
    {n d N k Δ : ℕ} [NeZero n] (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ)
    (hk : 10 * d ≤ k) (h2k : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1))
    (hR40 : (40 : ℝ) ≤ (d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)))
    (hsm : (SPFormula.smCost d ^ Δ : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 80)))
    {C : SPCircuit K⸨X⸩ N} (hC : C.IsSimple) (hCΔ : C.productDepth ≤ Δ)
    (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (n : ℝ) ^ ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / (80 * (2 * Δ + 1 : ℕ))) ≤
      (C.size + N + 1 : ℕ) :=
  rpow_div_mul_le_of_unfold (c := 80)
    (SPFormula.rpow_le_nodeCount_of_approximates_imm_growing_depth e hΔ hk h2k hnk hR40 hsm
      ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula]))
    ((nodeCount_toSPFormula_le hC).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

/-- **Quantitative growing-depth border lower bound for unrestricted multigraph circuits** over
every field `K`. -/
theorem SPCircuit.rpow_le_wireCount_of_approximates_imm_growing_depth {K : Type u} [Field K]
    {n d N k Δ : ℕ} [NeZero n] (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ)
    (hk : 10 * d ≤ k) (h2k : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1))
    (hR40 : (40 : ℝ) ≤ (d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)))
    (hsm : (SPFormula.smCost d ^ Δ : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 80)))
    {C : SPCircuit K⸨X⸩ N} (hCΔ : C.productDepth ≤ Δ)
    (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (n : ℝ) ^ ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / (80 * (2 * Δ + 1 : ℕ))) ≤
      (C.wireCount + C.size + N + 1 : ℕ) :=
  rpow_div_mul_le_of_unfold (c := 80)
    (SPFormula.rpow_le_nodeCount_of_approximates_imm_growing_depth e hΔ hk h2k hnk hR40 hsm
      ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula]))
    ((nodeCount_toSPFormula_le_wireCount C).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

/-- **Sharp `n ^ (√d / 96)` border lower bound for product-depth-one (`ΣΠΣ`) formulas** over every
field `K`. -/
theorem SPFormula.rpow_sqrt_le_nodeCount_of_approximates_imm {K : Type*} [Field K] {n d N k : ℕ}
    [NeZero n] (e : Fin N → Fin d × Fin n × Fin n)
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
  exact rpow_le_of_two_rpow_mul hnk (by linarith)
    (h2.trans (h1.trans (mul_le_mul_of_nonneg_right hsm (by positivity))))

/-- **Sharp `n ^ (√d / 288)` border lower bound for simple `ΣΠΣ` circuits** over every field. -/
theorem SPCircuit.rpow_sqrt_le_of_approximates_imm {K : Type u} [Field K] {n d N k : ℕ}
    [NeZero n] (e : Fin N → Fin d × Fin n × Fin n)
    (hk : 4 * Nat.sqrt d ≤ k) (h2k : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1))
    (hsq : (48 : ℝ) ≤ √(d : ℝ))
    (hsm : (SPFormula.smCost d : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 96)))
    {C : SPCircuit K⸨X⸩ N} (hC : C.IsSimple) (hCΔ : C.productDepth ≤ 1)
    (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (n : ℝ) ^ (√(d : ℝ) / 288) ≤ (C.size + N + 1 : ℕ) := by
  have h := rpow_div_mul_le_of_unfold (c := 96) (Δ := 1)
    (SPFormula.rpow_sqrt_le_nodeCount_of_approximates_imm e hk h2k hnk hsq hsm
      ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula]))
    ((nodeCount_toSPFormula_le hC).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  convert h using 2
  norm_num

/-- **Sharp `√d` border lower bound for unrestricted multigraph `ΣΠΣ` circuits** (`Δ ≤ 1`,
unrestricted pole order, any field `K`). -/
theorem SPCircuit.rpow_sqrt_le_wireCount_of_approximates_imm {K : Type u} [Field K]
    {n d N k : ℕ} [NeZero n] (e : Fin N → Fin d × Fin n × Fin n)
    (hk : 4 * Nat.sqrt d ≤ k) (h2k : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1))
    (hsq : (48 : ℝ) ≤ √(d : ℝ))
    (hsm : (SPFormula.smCost d : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 96)))
    {C : SPCircuit K⸨X⸩ N} (hCΔ : C.productDepth ≤ 1)
    (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (n : ℝ) ^ (√(d : ℝ) / 288) ≤ (C.wireCount + C.size + N + 1 : ℕ) := by
  have h := rpow_div_mul_le_of_unfold (c := 96) (Δ := 1)
    (SPFormula.rpow_sqrt_le_nodeCount_of_approximates_imm e hk h2k hnk hsq hsm
      ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula]))
    ((nodeCount_toSPFormula_le_wireCount C).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  convert h using 2
  norm_num

end Quantitative

/-! ### Field-uniform superpolynomial constant-depth & unbounded `growingDepth` border bounds -/

section Uniform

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
  exact (pow_lt_of_rpow_imm_growing_depth (le_max_right Δ 1) (Nat.pow_log_le_self 2 (NeZero.ne n))
    hdq (hdpow_two.trans h2d') fun hk hR40 hsm =>
      SPFormula.rpow_le_nodeCount_of_approximates_imm_growing_depth (immVarEquiv n d')
        (le_max_right Δ 1) hk (Nat.pow_log_le_self 2 (NeZero.ne n))
        (Nat.lt_pow_succ_log_self one_lt_two n) hR40 hsm
        (hGΔ.trans (hFΔ.trans (le_max_left Δ 1))) hGP).trans_le hGnode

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

private theorem SPCircuit.exists_forall_of_approximates_imm_of_tendsto {d : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (hd_poly : PolynomiallyBounded d) (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin (d n) × Fin n × Fin n) (C : SPCircuit K⸨X⸩ N),
      C.productDepth ≤ Δ → Approximates (rename e C.polynomial) (imm K n (d n)) →
      (C.IsSimple → n ^ c < C.size) ∧ n ^ c < C.wireCount + C.size := by
  obtain ⟨a, b, hab⟩ := Cslib.polynomiallyBounded_iff_le.mp hd_poly
  obtain ⟨n₁, hn₁⟩ := SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_imm_of_tendsto hd Δ
    ((c + (2 * b + 3) + 2) * (2 * Δ + 1))
  refine ⟨max n₁ (max 2 a), fun K _ n hn _ N e C hCΔ hCP => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 a).trans ((le_max_right n₁ _).trans hn)
  have hN := card_imm_vars_le hn2 ((le_max_right 2 a).trans ((le_max_right n₁ _).trans hn))
    (hab n) e
  have hF := hn₁ K ((le_max_left n₁ _).trans hn) (fun v => e v) C.toSPFormula
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula])
  exact ⟨fun hC => pow_lt_of_unfold_le hn2 hN hCΔ (nodeCount_toSPFormula_le hC) hF,
    pow_lt_of_unfold_le hn2 hN hCΔ (nodeCount_toSPFormula_le_wireCount C) hF⟩

/-- **Field-uniform superpolynomial constant-depth border lower bound for simple circuits
approximating `IMM_{n, d(n)}`** (`ω(1) ≤ d(n) ≤ poly(n)`). -/
theorem SPCircuit.exists_forall_pow_lt_size_of_approximates_imm_of_tendsto {d : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (hd_poly : PolynomiallyBounded d) (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin (d n) × Fin n × Fin n) (C : SPCircuit K⸨X⸩ N),
      C.IsSimple → C.productDepth ≤ Δ →
      Approximates (rename e C.polynomial) (imm K n (d n)) → n ^ c < C.size := by
  obtain ⟨n₀, hn₀⟩ := SPCircuit.exists_forall_of_approximates_imm_of_tendsto.{u} hd hd_poly Δ c
  exact ⟨n₀, fun K _ _ hn _ _ e C hC hCΔ hCP => (hn₀ K hn e C hCΔ hCP).1 hC⟩

/-- **Field-uniform superpolynomial constant-depth border lower bound for unrestricted multigraph
circuits approximating `IMM_{n, d(n)}`** (`ω(1) ≤ d(n) ≤ poly(n)`). -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_imm_of_tendsto {d : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (hd_poly : PolynomiallyBounded d) (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin (d n) × Fin n × Fin n) (C : SPCircuit K⸨X⸩ N),
      C.productDepth ≤ Δ → Approximates (rename e C.polynomial) (imm K n (d n)) →
      n ^ c < C.wireCount + C.size := by
  obtain ⟨n₀, hn₀⟩ := SPCircuit.exists_forall_of_approximates_imm_of_tendsto.{u} hd hd_poly Δ c
  exact ⟨n₀, fun K _ _ hn _ _ e C hCΔ hCP => (hn₀ K hn e C hCΔ hCP).2⟩

private theorem border_imm_square_growing_depth_core (c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N → Fin n × Fin n × Fin n) (F : SPFormula K⸨X⸩ N),
      F.productDepth ≤ growingDepth n → Approximates (rename e F.polynomial) (imm K n n) →
      n ^ ((c + 5) * (2 * growingDepth n + 1)) < F.nodeCount := by
  obtain ⟨n₀, hn₀⟩ := exists_growingDepth_tower_bounds (c + 5)
  refine ⟨n₀, fun K _ n hn _ N e F hFΔ hFP => ?_⟩
  obtain ⟨_, hΔ1, _, _, _, _, _, hquad, hdq⟩ := hn₀ n hn
  set d' := Nat.log 2 (Nat.log 2 n)
  obtain ⟨G, hGP, hGnode, hGΔ⟩ :=
    SPFormula.exists_approximates_of_isProjection e (immVarEquiv n d') hFP
      (isProjection_imm_of_le ((Nat.log_le_self 2 _).trans (Nat.log_le_self 2 n)))
  exact (pow_lt_of_rpow_imm_growing_depth hΔ1 (Nat.pow_log_le_self 2 (NeZero.ne n))
    hdq ((Nat.le_mul_of_pos_left _ two_pos).trans hquad) fun hk hR40 hsm =>
      SPFormula.rpow_le_nodeCount_of_approximates_imm_growing_depth (immVarEquiv n d') hΔ1 hk
        (Nat.pow_log_le_self 2 (NeZero.ne n)) (Nat.lt_pow_succ_log_self one_lt_two n) hR40 hsm
        (hGΔ.trans hFΔ) hGP).trans_le hGnode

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

private theorem SPCircuit.exists_forall_of_approximates_imm_square_growing_depth (c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin n × Fin n × Fin n) (C : SPCircuit K⸨X⸩ N),
      C.productDepth ≤ growingDepth n → Approximates (rename e C.polynomial) (imm K n n) →
      (C.IsSimple → n ^ c < C.size) ∧ n ^ c < C.wireCount + C.size := by
  obtain ⟨n₁, hn₁⟩ := border_imm_square_growing_depth_core.{u} c
  refine ⟨max n₁ 2, fun K _ n hn _ N e C hCΔ hCP => ?_⟩
  have hN : N ≤ n ^ 3 :=
    (by simpa using Fintype.card_congr e : N = n * (n * n)).le.trans_eq (by ring)
  have hF := hn₁ K ((le_max_left n₁ 2).trans hn) (fun v => e v) C.toSPFormula
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rwa [polynomial_toSPFormula])
  have hn2 := (le_max_right n₁ 2).trans hn
  exact ⟨fun hC => pow_lt_of_unfold_le hn2 hN hCΔ (nodeCount_toSPFormula_le hC) hF,
    pow_lt_of_unfold_le hn2 hN hCΔ (nodeCount_toSPFormula_le_wireCount C) hF⟩

/-- **Field-uniform unbounded `growingDepth` border lower bound for simple circuits approximating
canonical square `IMM_{n, n}`**. -/
theorem SPCircuit.exists_forall_pow_lt_size_of_approximates_imm_square_growing_depth (c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin n × Fin n × Fin n) (C : SPCircuit K⸨X⸩ N),
      C.IsSimple → C.productDepth ≤ growingDepth n →
      Approximates (rename e C.polynomial) (imm K n n) → n ^ c < C.size := by
  obtain ⟨n₀, hn₀⟩ := SPCircuit.exists_forall_of_approximates_imm_square_growing_depth.{u} c
  exact ⟨n₀, fun K _ _ hn _ _ e C hC hCΔ hCP => (hn₀ K hn e C hCΔ hCP).1 hC⟩

/-- **Field-uniform unbounded `growingDepth` border lower bound for unrestricted multigraph circuits
approximating canonical square `IMM_{n, n}`**. -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_imm_square_growing_depth
    (c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin n × Fin n × Fin n) (C : SPCircuit K⸨X⸩ N),
      C.productDepth ≤ growingDepth n → Approximates (rename e C.polynomial) (imm K n n) →
      n ^ c < C.wireCount + C.size := by
  obtain ⟨n₀, hn₀⟩ := SPCircuit.exists_forall_of_approximates_imm_square_growing_depth.{u} c
  exact ⟨n₀, fun K _ _ hn _ _ e C hCΔ hCP => (hn₀ K hn e C hCΔ hCP).2⟩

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
  obtain ⟨m₀, hm₀⟩ := exists_growingDepth_tower_bounds (3 * (c + 4))
  refine ⟨m₀, fun K _ m hm => ?_⟩
  obtain ⟨hm2, hΔ1, hd1, hn1, hsz, h2half, hm_lt, hquad, hdq⟩ := hm₀ m hm
  set d' := Nat.log 2 (Nat.log 2 m)
  set n := m / d'
  set Δ := growingDepth m
  have : NeZero n := ⟨by omega⟩
  have hLn_ge : Nat.log 2 m / 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two h2half
  have hF_mul : ∀ F : SPFormula K⸨X⸩ (m * m), F.productDepth ≤ Δ →
      Approximates F.polynomial (P K m) → m ^ ((c + 4) * (2 * Δ + 1)) < F.nodeCount := by
    intro F hFΔ hFP
    have hFP_id : Approximates (rename (id : Fin (m * m) → Fin (m * m)) F.polynomial) (P K m) := by
      simpa only [rename_id, AlgHom.id_apply] using hFP
    obtain ⟨G, hGP, hGnode, hGΔ⟩ :=
      SPFormula.exists_approximates_of_isProjection id (immVarEquiv n d') hFP_id (hP K hd1 hsz)
    have hlt := pow_lt_of_rpow_imm_growing_depth hΔ1 (Nat.pow_log_le_self 2 (NeZero.ne n))
      hdq (by omega) fun hk hR40 hsm =>
        SPFormula.rpow_le_nodeCount_of_approximates_imm_growing_depth (immVarEquiv n d') hΔ1 hk
          (Nat.pow_log_le_self 2 (NeZero.ne n)) (Nat.lt_pow_succ_log_self one_lt_two n) hR40 hsm
          (hGΔ.trans hFΔ) hGP
    have hmpow : m ^ ((c + 4) * (2 * Δ + 1)) ≤ n ^ (3 * (c + 4) * (2 * Δ + 1)) :=
      (Nat.pow_le_pow_left hm_lt.le _).trans_eq (by rw [← pow_mul, ← mul_assoc])
    exact (hmpow.trans_lt hlt).trans_le hGnode
  refine ⟨fun F hFΔ hFP =>
      (Nat.pow_le_pow_right (by omega) (by nlinarith)).trans_lt (hF_mul F hFΔ hFP),
    fun C hC hCΔ hCP =>
      pow_lt_of_unfold_le hm2 (le_of_eq (sq m).symm) hCΔ (SPCircuit.nodeCount_toSPFormula_le hC)
        (hF_mul C.toSPFormula ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
          (by rwa [SPCircuit.polynomial_toSPFormula])),
    fun C hCΔ hCP =>
      pow_lt_of_unfold_le hm2 (le_of_eq (sq m).symm) hCΔ
        (SPCircuit.nodeCount_toSPFormula_le_wireCount C)
        (hF_mul C.toSPFormula ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
          (by rwa [SPCircuit.polynomial_toSPFormula]))⟩

private theorem exists_forall_border_const_depth_of_matrix_family
    (P : ∀ (K : Type u) [Field K] (m : ℕ), MvPolynomial (Fin (m * m)) K)
    (hP : ∀ (K : Type u) [Field K] {m d' n : ℕ} [NeZero n],
      1 ≤ d' → (d' - 1) * n + 1 ≤ m → IsProjection (imm K n d') (P K m)) (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      (∀ F : SPFormula K⸨X⸩ (m * m), F.productDepth ≤ Δ →
        Approximates F.polynomial (P K m) → m ^ c < F.nodeCount) ∧
      (∀ C : SPCircuit K⸨X⸩ (m * m), C.IsSimple → C.productDepth ≤ Δ →
        Approximates C.polynomial (P K m) → m ^ c < C.size) ∧
      (∀ C : SPCircuit K⸨X⸩ (m * m), C.productDepth ≤ Δ →
        Approximates C.polynomial (P K m) → m ^ c < C.wireCount + C.size) := by
  obtain ⟨m₁, hm₁⟩ := exists_forall_border_growing_depth_of_matrix_family.{u} P hP c
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp (tendsto_growingDepth.eventually_ge_atTop Δ)
  refine ⟨max m₁ m₂, fun K _ m hm => ?_⟩
  have h1 := hm₁ K ((le_max_left _ _).trans hm)
  have hΔ := hm₂ m ((le_max_right _ _).trans hm)
  exact ⟨fun F hFΔ => h1.1 F (hFΔ.trans hΔ),
    fun C hC hCΔ => h1.2.1 C hC (hCΔ.trans hΔ),
    fun C hCΔ => h1.2.2 C (hCΔ.trans hΔ)⟩

/-- **Field-uniform unbounded `growingDepth` border lower bound for formulas approximating
`detFamily K`** (`DET_m ∈ VP K`, all fields & characteristics `p ≥ 0`). -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_detFamily_growing_depth
    (c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ F : SPFormula K⸨X⸩ ((detFamily K).vars m),
        F.productDepth ≤ growingDepth m → Approximates F.polynomial ((detFamily K).poly m) →
        m ^ c < F.nodeCount := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_border_growing_depth_of_matrix_family.{u}
    (fun K _ m => (detFamily K).poly m) isProjection_imm_detFamily c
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
    (fun K _ m => (detFamily K).poly m) isProjection_imm_detFamily c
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
    (fun K _ m => (detFamily K).poly m) isProjection_imm_detFamily c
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
    (fun K _ m => (permFamily K).poly m) isProjection_imm_permFamily c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).1⟩

/-- **Field-uniform unbounded `growingDepth` border lower bound for simple circuits approximating
`permFamily K`** (all fields & characteristics `p ≥ 0`, including `p = 2`). -/
theorem SPCircuit.exists_forall_pow_lt_size_of_approximates_permFamily_growing_depth (c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((permFamily K).vars m),
        C.IsSimple → C.productDepth ≤ growingDepth m →
        Approximates C.polynomial ((permFamily K).poly m) → m ^ c < C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_border_growing_depth_of_matrix_family.{u}
    (fun K _ m => (permFamily K).poly m) isProjection_imm_permFamily c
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
    (fun K _ m => (permFamily K).poly m) isProjection_imm_permFamily c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.2⟩

/-- **Field-uniform constant-depth border lower bound for formulas approximating `detFamily K`**. -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_detFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ F : SPFormula K⸨X⸩ ((detFamily K).vars m),
        F.productDepth ≤ Δ → Approximates F.polynomial ((detFamily K).poly m) →
        m ^ c < F.nodeCount := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_border_const_depth_of_matrix_family.{u}
    (fun K _ m => (detFamily K).poly m) isProjection_imm_detFamily Δ c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).1⟩

/-- **Field-uniform constant-depth border lower bound for simple circuits approximating
`detFamily K`** (separating unrestricted-pole-order border constant-depth circuits from `VP K` over
every field `K` via `detFamily_mem_VP`). -/
theorem SPCircuit.exists_forall_pow_lt_size_of_approximates_detFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((detFamily K).vars m),
        C.IsSimple → C.productDepth ≤ Δ → Approximates C.polynomial ((detFamily K).poly m) →
        m ^ c < C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_border_const_depth_of_matrix_family.{u}
    (fun K _ m => (detFamily K).poly m) isProjection_imm_detFamily Δ c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.1⟩

/-- **Field-uniform constant-depth border lower bound for unrestricted multigraph circuits
approximating `detFamily K`**. -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_detFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((detFamily K).vars m),
        C.productDepth ≤ Δ → Approximates C.polynomial ((detFamily K).poly m) →
        m ^ c < C.wireCount + C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_border_const_depth_of_matrix_family.{u}
    (fun K _ m => (detFamily K).poly m) isProjection_imm_detFamily Δ c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.2⟩

/-- **Field-uniform constant-depth border lower bound for formulas approximating
`permFamily K`**. -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_permFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ F : SPFormula K⸨X⸩ ((permFamily K).vars m),
        F.productDepth ≤ Δ → Approximates F.polynomial ((permFamily K).poly m) →
        m ^ c < F.nodeCount := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_border_const_depth_of_matrix_family.{u}
    (fun K _ m => (permFamily K).poly m) isProjection_imm_permFamily Δ c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).1⟩

/-- **Field-uniform constant-depth border lower bound for simple circuits approximating
`permFamily K`**. -/
theorem SPCircuit.exists_forall_pow_lt_size_of_approximates_permFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((permFamily K).vars m),
        C.IsSimple → C.productDepth ≤ Δ → Approximates C.polynomial ((permFamily K).poly m) →
        m ^ c < C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_border_const_depth_of_matrix_family.{u}
    (fun K _ m => (permFamily K).poly m) isProjection_imm_permFamily Δ c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.1⟩

/-- **Field-uniform constant-depth border lower bound for unrestricted multigraph circuits
approximating `permFamily K`**. -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_permFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((permFamily K).vars m),
        C.productDepth ≤ Δ → Approximates C.polynomial ((permFamily K).poly m) →
        m ^ c < C.wireCount + C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_border_const_depth_of_matrix_family.{u}
    (fun K _ m => (permFamily K).poly m) isProjection_imm_permFamily Δ c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.2⟩

end Uniform

end Cslib.Circuits.Arithmetic
