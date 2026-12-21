/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.SmallBias.Powering
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Addition
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.SmallBias.Modular
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Viola (2009): The Sum of `d` Small-Bias Distributions Fools Degree-`d` Polynomials

Formalizes Emanuele Viola's theorem [Viola2009, §1.1, Theorem 2] (author manuscript dated April 15,
2009; journal version *Computational Complexity* 18(2), 209–217, 2009; preliminary version IEEE
CCC 2008): the coordinatewise XOR (`+` on `ι → Bool`) of `d` independent `ε`-biased distributions
(`0 ≤ ε`) fools the `{±1}` sign character `x ↦ signVal (bitEquiv (p x))` of every polynomial
`p ∈ lowDegree (ZMod 2) ι d` within `16 · ε ^ (1 / 2 ^ (d - 1))` (and its `{0, 1}` output
`x ↦ bitVal ℝ (bitEquiv (p x))` within `8 · ε ^ (1 / 2 ^ (d - 1))`).

The proof delegates the `d ≥ 1` Viola induction [Viola2009, §2, Lemmas 3–4] to the general-field
engine `Cslib.Probability.viola_modSumDist_foolsPhase` in
`CslibFrontier.Probability.SmallBias.Modular` via the canonical `Bool ↔ ZMod 2` isomorphism
`Cslib.BitString.toZModSpace`, supplying only the `d = 0` constant base case, the
`d = 1` affine character base case, and characteristic-two directional differentiation
(`Cslib.BitString.add_comp_add_mem_lowDegree`).

Instantiating each component with the Alon–Goldreich–Håstad–Peralta powering space
`Cslib.BitString.powering` [AlonGoldreichHastadPeralta1992, §5, Construction 3] gives the algebraic
generator `Cslib.BitString.violaGen` of seed length `O(d log n + d 2 ^ (d - 1) log(1 / δ))`
[Viola2009, §1.1].

## Main definitions

* `Cslib.BitString.xorDist`: coordinatewise XOR-convolution of `d` independent distributions on
  `ι → Bool` (with interface lemmas `xorDist_zero`, `xorDist_succ`, and
  `map_sum_uniformOfFintype_eq_xorDist`).
* `Cslib.BitString.violaSmallBiasExp`: powering half-seed parameter
  `O(log n + 2 ^ (d - 1) log(1 / δ))` giving total seed length `2 * d * violaSmallBiasExp n d δ`.
* `Cslib.BitString.violaGen`: algebraic powering-backed generator mapping `2 * d * m` seed bits
  to `n` output bits given an additive field encoding `bits : F ≃+ BitString m`.

## Main results

* `Cslib.BitString.viola_xor_fools_signVal`, `Cslib.BitString.viola_xor_fools_lowDegree`:
  [Viola2009, §1.1, Theorem 2] — XORing `d` independent `ε`-biased distributions (`0 ≤ ε`) fools
  every `p ∈ lowDegree (ZMod 2) ι d` within `16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))` (`signVal`) and
  `8 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))` (`bitVal`).
* `Cslib.BitString.violaGen_fools_signVal`, `Cslib.BitString.violaGen_fools_lowDegree`:
  fooling bounds for the concrete algebraic generator `violaGen` parametrized by
  `bits : F ≃+ BitString m`.
* `Cslib.BitString.exists_violaPRG_fools_lowDegree`: existential corollary witnessing a field of
  size `2 ^ violaSmallBiasExp n d δ` (matching `CslibFrontier.Probability.SmallBias.Powering`, this
  is a statement about distributions; efficient evaluation requires explicit arithmetic in `F`, not
  certified here).

## References

* [E. Viola, *The Sum of `d` Small-Bias Generators Fools Polynomials of Degree `d`*, Computational
  Complexity 18(2), 209–217, 2009][Viola2009]
* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
-/

public section

namespace Cslib.BitString

open Cslib.Probability
open Finset
open scoped BigOperators

/-! ### 1. XOR-convolution of distributions -/

section XorDist

variable {ι : Type*}

/-- The coordinatewise XOR (`+`) of `d` independent distributions on `ι → Bool`.
For `d = 0`, returns the point mass at `0`. -/
noncomputable def xorDist : ∀ {d : ℕ}, (Fin d → PMF (ι → Bool)) → PMF (ι → Bool)
  | 0, _ => PMF.pure 0
  | _ + 1, X => (X 0).bind fun x => (xorDist fun i => X i.succ).map (x + ·)

@[simp]
theorem xorDist_zero (X : Fin 0 → PMF (ι → Bool)) : xorDist X = PMF.pure 0 := by rfl

theorem xorDist_succ {d : ℕ} (X : Fin (d + 1) → PMF (ι → Bool)) :
    xorDist X = (X 0).bind fun x => (xorDist fun i => X i.succ).map (x + ·) := by rfl

/-- Pushing the uniform seed product `Fin d → Seed` through a sum of generators `∑ j, g j (s j)`
yields the XOR-convolution `xorDist` of the individual pushforward distributions. -/
theorem map_sum_uniformOfFintype_eq_xorDist {Seed : Type*} [Fintype Seed] [Nonempty Seed] :
    ∀ {d : ℕ} (g : Fin d → Seed → ι → Bool),
      (PMF.uniformOfFintype (Fin d → Seed)).map (fun s => ∑ j, g j (s j)) =
        xorDist fun j => (PMF.uniformOfFintype Seed).map (g j)
  | 0, _ => by
    ext x
    rw [PMF.map_apply, xorDist_zero, PMF.pure_apply, tsum_fintype]
    simp only [Finset.univ_unique, Fin.sum_univ_zero, PMF.uniformOfFintype_apply, Fintype.card_pi]
    split_ifs with hx <;> simp [hx]
  | d + 1, g => by
    have ih := map_sum_uniformOfFintype_eq_xorDist (d := d) (fun i => g i.succ)
    rw [Cslib.Probability.PMF.uniformOfFintype_fin_succ d, PMF.map_bind, xorDist_succ,
      PMF.bind_map]
    refine congrArg ((PMF.uniformOfFintype Seed).bind ·) ?_
    ext s₀ w
    dsimp only [Function.comp_apply]
    rw [← ih, PMF.map_comp, PMF.map_comp]
    have hfun : (fun s => ∑ j, g j (s j)) ∘ Fin.cons s₀ =
        (g 0 s₀ + ·) ∘ (fun s => ∑ j : Fin d, g j.succ (s j)) := by
      funext t
      dsimp only [Function.comp_apply]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hfun]

end XorDist

/-! ### 2. Viola's theorem via `SmallBias.Modular` -/

section ViolaProof

variable {ι : Type*}

private theorem xorDist_eq_modSumDist : ∀ {d : ℕ} (X : Fin d → PMF (ι → Bool)),
    xorDist X = modSumDist X
  | 0, _ => by rw [xorDist_zero, modSumDist_zero]
  | _ + 1, X => by rw [xorDist_succ, modSumDist_succ, modBindAdd, xorDist_eq_modSumDist]

private theorem zmod2_lowDegree_zero_const {p : (ι → Bool) → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) ι 0) : ∃ c : ZMod 2, ∀ x, p x = c := by
  refine Submodule.span_induction ?_ ⟨0, fun _ => rfl⟩ ?_ ?_ hp
  · rintro _ ⟨S, hS, rfl⟩
    obtain rfl : S = ∅ := card_eq_zero.1 (Nat.eq_zero_of_le_zero hS)
    exact ⟨1, fun x => by simp [monomial]⟩
  · rintro f g _ _ ⟨cf, hf⟩ ⟨cg, hg⟩
    exact ⟨cf + cg, fun x => by simp [hf x, hg x]⟩
  · rintro c f _ ⟨cf, hf⟩
    exact ⟨c * cf, fun x => by simp [hf x]⟩

private theorem signVal_zmod2_degOne_eq {p : (ι → Bool) → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) ι 1) :
    ∃ (c : ℝ) (S : Finset ι),
      (c = 1 ∨ c = -1) ∧ ∀ x, signVal (bitEquiv (p x)) = c * chi ℝ S x := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨S, hS, rfl⟩
    have hS' : #S ≤ 1 := hS
    rcases (by omega : #S = 0 ∨ #S = 1) with h0 | h1
    · obtain rfl : S = ∅ := card_eq_zero.1 h0
      exact ⟨-1, ∅, Or.inr rfl, fun x => by simp [monomial, bitEquiv]⟩
    · obtain ⟨i, rfl⟩ := card_eq_one.1 h1
      refine ⟨1, {i}, Or.inl rfl, fun x => ?_⟩
      rw [monomial_singleton, chi_singleton]
      cases hx : x i <;> simp [hx, bitEquiv]
  · exact ⟨1, ∅, Or.inl rfl, fun x => by simp [bitEquiv]⟩
  · rintro f g _ _ ⟨cf, Sf, hcf, hf⟩ ⟨cg, Sg, hcg, hg⟩
    refine ⟨cf * cg, symmDiff Sf Sg, ?_, fun x => ?_⟩
    · rcases hcf with rfl | rfl <;> rcases hcg with rfl | rfl <;> simp
    · rw [Pi.add_apply, signVal_bitEquiv_add, hf x, hg x, ← chi_mul_chi]; ring
  · rintro c f _ ⟨cf, Sf, hcf, hf⟩
    have hc : c = 0 ∨ c = 1 := by
      cases h : bitEquiv c
      · exact Or.inl (bitEquiv.injective h)
      · exact Or.inr (bitEquiv.injective h)
    rcases hc with rfl | rfl
    · exact ⟨1, ∅, Or.inl rfl, fun x => by simp [bitEquiv]⟩
    · exact ⟨cf, Sf, hcf, fun x => by simpa using hf x⟩

private theorem fools_degOne_of_isSmallBias [Fintype ι] [DecidableEq ι]
    {D : PMF (ι → Bool)} {ε : ℝ} (hε0 : 0 ≤ ε) (hD : IsSmallBias ε D)
    {q : (ι → Bool) → ZMod 2} (hq : q ∈ lowDegree (ZMod 2) ι 1) :
    Fools D (16 * ε) (fun x => signVal (bitEquiv (q x))) := by
  obtain ⟨c, S, hc, hsign⟩ := signVal_zmod2_degOne_eq hq
  have habs_c : |c| = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hbias : ∑ x : ι → Bool, (D x).toReal * signVal (bitEquiv (q x)) = c * bias D S := by
    rw [bias, Finset.mul_sum]
    exact sum_congr rfl fun x _ => by rw [hsign x]; ring
  have hexp : (𝔼 u : ι → Bool, signVal (bitEquiv (q u))) = c * 𝔼 u : ι → Bool, chi ℝ S u := by
    simp_rw [hsign, ← mul_expect]
  rw [Fools, hbias, hexp, ← mul_sub, abs_mul, habs_c, one_mul]
  have hdiff : |bias D S - 𝔼 u : ι → Bool, chi ℝ S u| ≤ ε := by
    by_cases hS : S = ∅
    · subst hS; simp [bias_empty, hε0]
    · rw [expect_chi, ite_eq_right hS, sub_zero]
      exact hD S (ne_empty_iff_nonempty.1 hS)
  linarith

/-- **Viola (2009, §1.1, Theorem 2)**: the coordinatewise XOR of `d` independent `ε`-biased
distributions (`0 ≤ ε`) fools the `{±1}` sign character `x ↦ signVal (bitEquiv (p x))` of every
polynomial `p ∈ lowDegree (ZMod 2) ι d` within `16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))` (exact Theorem 2
bound for all `d ≥ 1`; for `d = 0`, `0 - 1 = 0` and degree-`0` polynomials have error `0`). -/
theorem viola_xor_fools_signVal [Fintype ι] [DecidableEq ι] {d : ℕ}
    (X : Fin d → PMF (ι → Bool)) {ε : ℝ} (hε : 0 ≤ ε)
    (hX : ∀ j, IsSmallBias ε (X j)) {p : (ι → Bool) → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) ι d) :
    Fools (xorDist X) (16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))) (fun x => signVal (bitEquiv (p x))) := by
  cases d with
  | zero =>
    obtain ⟨c, hc⟩ := zmod2_lowDegree_zero_const hp
    rw [← foolsPhase_map_toZModSpace_iff]
    simp_rw [hc]
    exact FoolsPhase.const _ (by positivity) _
  | succ k =>
    let e := toZModSpace ι
    let ℱ : Fin (k + 1) → Set ((ι → ZMod 2) → ℂ) := fun t =>
      {F | ∃ q ∈ lowDegree (ZMod 2) ι (t.val + 1),
        ∀ y, F y = (signVal (bitEquiv (q (e.symm y))) : ℂ)}
    rw [Nat.add_sub_cancel, ← foolsPhase_map_toZModSpace_iff, xorDist_eq_modSumDist,
      map_modSumDist e]
    refine viola_modSumDist_foolsPhase k ℱ ?_ ?_ ?_ (fun j => (X j).map e) ?_ ?_
      ⟨p, hp, fun _ => rfl⟩
    · rintro _ _ ⟨q, _, hq⟩ y
      rw [hq y, Complex.norm_real, Real.norm_eq_abs, abs_signVal]
    · rintro t _ ⟨q, hq_mem, hq⟩ z
      refine ⟨fun x => q (x + e.symm z), comp_add_mem_lowDegree (e.symm z) hq_mem, fun y => ?_⟩
      dsimp only
      rw [hq (z + y), map_add, add_comm (e.symm z)]
    · rintro t _ ⟨q, hq_mem, hq⟩ z
      refine ⟨fun x => q x + q (x + e.symm z),
        Nat.add_sub_cancel (t.val + 1) 1 ▸ add_comp_add_mem_lowDegree (e.symm z) hq_mem,
        fun y => ?_⟩
      dsimp only
      rw [hq (y + z), hq y, map_add, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, mul_comm, ← signVal_bitEquiv_add]
    · rintro F ⟨q, hq_mem, hq⟩
      have hF : F = fun y => (signVal (bitEquiv (q (e.symm y))) : ℂ) := funext hq
      rw [hF]
      exact (foolsPhase_map_toZModSpace_iff _ _ (fun x => signVal (bitEquiv (q x)))).2
        (fools_degOne_of_isSmallBias hε (hX (Fin.last k)) hq_mem)
    · exact fun j => isModSmallBias_two_map_toZModSpace_iff.2 (hX j.castSucc)

/-- **Viola (2009) Boolean fooling**: the XOR of `d` independent `ε`-biased distributions
(`0 ≤ ε`) fools the `{0, 1}` output `x ↦ bitVal ℝ (bitEquiv (p x))` of every `ZMod 2`-polynomial
`p ∈ lowDegree (ZMod 2) ι d` within `8 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))`. -/
theorem viola_xor_fools_lowDegree [Fintype ι] [DecidableEq ι] {d : ℕ}
    (X : Fin d → PMF (ι → Bool)) {ε : ℝ} (hε : 0 ≤ ε)
    (hX : ∀ j, IsSmallBias ε (X j)) {p : (ι → Bool) → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) ι d) :
    Fools (xorDist X) (8 * ε ^ ((1 / 2 : ℝ) ^ (d - 1)))
      (fun x => bitVal ℝ (bitEquiv (p x))) := by
  have hsign := viola_xor_fools_signVal X hε hX hp
  rw [Fools] at hsign ⊢
  have hsum : ∑ x : ι → Bool, (xorDist X x).toReal * signVal (bitEquiv (p x)) =
      1 - 2 * ∑ x : ι → Bool, (xorDist X x).toReal * bitVal ℝ (bitEquiv (p x)) := by
    rw [← Probability.PMF.sum_toReal (xorDist X)]
    sum_ring [signVal_eq_one_sub_two_mul_bitVal]
  have hexp : (𝔼 u : ι → Bool, signVal (bitEquiv (p u))) =
      1 - 2 * 𝔼 u : ι → Bool, bitVal ℝ (bitEquiv (p u)) := by
    simp_rw [signVal_eq_one_sub_two_mul_bitVal, expect_sub_distrib, expect_const univ_nonempty,
      ← mul_expect]
  rw [hsum, hexp,
    show (1 - 2 * ∑ x : ι → Bool, (xorDist X x).toReal * bitVal ℝ (bitEquiv (p x))) -
        (1 - 2 * 𝔼 u : ι → Bool, bitVal ℝ (bitEquiv (p u))) =
      -(2 * ((∑ x : ι → Bool, (xorDist X x).toReal * bitVal ℝ (bitEquiv (p x))) -
        𝔼 u : ι → Bool, bitVal ℝ (bitEquiv (p u)))) by ring,
    abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsign
  linarith

end ViolaProof

/-! ### 3. Algebraic powering-backed generator (`O(d log n + d 2 ^ (d - 1) log(1 / δ))` seed) -/

section PoweringGenerator

/-- Powering half-seed parameter `m` giving `ε ≤ (δ / 16) ^ (2 ^ (d - 1))` for `n`-bit
`ε`-biased generators; total Viola generator seed length is `2 * d * violaSmallBiasExp n d δ`. -/
@[expose] noncomputable def violaSmallBiasExp (n d : ℕ) (δ : ℝ) : ℕ :=
  Nat.clog 2 (n + 1) + 2 ^ (d - 1) * Nat.clog 2 (Nat.ceil (16 / δ) + 1) + 1

private def violaSeedEquiv (d m : ℕ) :
    BitString (2 * d * m) ≃ (Fin d → BitString m × BitString m) :=
  (Equiv.arrowCongr
    ((finCongr (show 2 * d * m = d * (2 * m) by ring)).trans finProdFinEquiv.symm)
    (Equiv.refl Bool)).trans
    ((Equiv.curry (Fin d) (Fin (2 * m)) Bool).trans
      (Equiv.piCongrRight fun _ =>
        (Equiv.arrowCongr
          ((finCongr (two_mul m)).trans finSumFinEquiv.symm)
          (Equiv.refl Bool)).trans
          (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) Bool)))

/-- **Algebraic Viola (2009) generator backed by `Cslib.BitString.powering`**: given a finite field
`F` with additive bit-string encoding `bits : F ≃+ BitString m`, maps `d` independent `2 * m`-bit
powering seeds (packed into `BitString (2 * d * m)`) to the coordinatewise XOR of `d`
`powering bits n` outputs [Viola2009, §1.1], [AlonGoldreichHastadPeralta1992, §5, Construction 3].

Matching `Cslib.BitString.powering`, this is the algebraic sample-space construction parametrized
by a field encoding `bits`; efficient evaluation requires explicit arithmetic in `F`, which is not
certified here. -/
@[expose] def violaGen {F : Type*} [Field F] {m : ℕ} (bits : F ≃+ BitString m) (n d : ℕ)
    (s : BitString (2 * d * m)) : BitString n :=
  ∑ j : Fin d,
    powering bits n
      (bits.symm fun i : Fin m => s ⟨2 * j.val * m + i.val, by nlinarith [j.isLt, i.isLt]⟩,
       bits.symm fun i : Fin m => s ⟨(2 * j.val + 1) * m + i.val, by nlinarith [j.isLt, i.isLt]⟩)

private theorem violaSeedEquiv_apply (d m : ℕ) (s : BitString (2 * d * m)) (j : Fin d) :
    violaSeedEquiv d m s j =
      (fun i : Fin m => s ⟨2 * j.val * m + i.val, by nlinarith [j.isLt, i.isLt]⟩,
       fun i : Fin m => s ⟨(2 * j.val + 1) * m + i.val, by nlinarith [j.isLt, i.isLt]⟩) := by
  ext i
  · simp only [violaSeedEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
      Equiv.curry_apply]
    change s _ = s _
    congr 1
    apply Fin.ext
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm, finCongr_apply,
      Fin.val_cast, finSumFinEquiv_apply_left, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_castAdd]
    ring
  · simp only [violaSeedEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
      Equiv.curry_apply]
    change s _ = s _
    congr 1
    apply Fin.ext
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm, finCongr_apply,
      Fin.val_cast, finSumFinEquiv_apply_right, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_natAdd]
    ring

private theorem map_violaGen_eq_xorDist {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (bits : F ≃+ BitString m) (n d : ℕ) :
    (PMF.uniformOfFintype (BitString (2 * d * m))).map (violaGen bits n d) =
      xorDist fun _ : Fin d => (PMF.uniformOfFintype (F × F)).map (powering bits n) := by
  have : Nonempty F := ⟨0⟩
  rw [← map_sum_uniformOfFintype_eq_xorDist]
  relabel_uniform ((violaSeedEquiv d m).trans
    (Equiv.piCongrRight fun _ => Equiv.prodCongr bits.toEquiv.symm bits.toEquiv.symm)) with s
  simp only [Equiv.trans_apply, Equiv.piCongrRight_apply, violaGen]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.map_apply, violaSeedEquiv_apply]
  rfl

private theorem isSmallBias_powering_of_addEquiv {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (bits : F ≃+ BitString m) (n : ℕ) :
    IsSmallBias (((n - 1 : ℕ) : ℝ) / 2 ^ m)
      ((PMF.uniformOfFintype (F × F)).map (powering bits n)) := by
  have hcard : Fintype.card F = 2 ^ m := by
    rw [Fintype.card_congr bits.toEquiv, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simpa [hcard] using isSmallBias_powering bits (n := n)

/-- **Algebraic Viola (2009) sign fooling**: for any finite field `F` with additive encoding
`bits : F ≃+ BitString m`, `violaGen bits n d` fools `x ↦ signVal (bitEquiv (p x))` for every
`p ∈ lowDegree (ZMod 2) (Fin n) d` within `16 * ((n - 1) / 2 ^ m) ^ (2 ^ -(d - 1))`. -/
theorem violaGen_fools_signVal {F : Type*} [Field F] {m : ℕ}
    (bits : F ≃+ BitString m) (n d : ℕ) {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) :
    Fools ((PMF.uniformOfFintype _).map (violaGen bits n d))
      (16 * (((n - 1 : ℕ) : ℝ) / 2 ^ m) ^ ((1 / 2 : ℝ) ^ (d - 1)))
      (fun x => signVal (bitEquiv (p x))) := by
  let : Fintype F := Fintype.ofEquiv (BitString m) bits.toEquiv.symm
  rw [map_violaGen_eq_xorDist]
  exact viola_xor_fools_signVal _ (by positivity)
    (fun _ => isSmallBias_powering_of_addEquiv bits n) hp

/-- **Algebraic Viola (2009) Boolean fooling**: for any finite field `F` with additive encoding
`bits : F ≃+ BitString m`, `violaGen bits n d` fools `x ↦ bitVal ℝ (bitEquiv (p x))` for every
`p ∈ lowDegree (ZMod 2) (Fin n) d` within `8 * ((n - 1) / 2 ^ m) ^ (2 ^ -(d - 1))`. -/
theorem violaGen_fools_lowDegree {F : Type*} [Field F] {m : ℕ}
    (bits : F ≃+ BitString m) (n d : ℕ) {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) :
    Fools ((PMF.uniformOfFintype _).map (violaGen bits n d))
      (8 * (((n - 1 : ℕ) : ℝ) / 2 ^ m) ^ ((1 / 2 : ℝ) ^ (d - 1)))
      (fun x => bitVal ℝ (bitEquiv (p x))) := by
  let : Fintype F := Fintype.ofEquiv (BitString m) bits.toEquiv.symm
  rw [map_violaGen_eq_xorDist]
  exact viola_xor_fools_lowDegree _ (by positivity)
    (fun _ => isSmallBias_powering_of_addEquiv bits n) hp

private theorem pow_violaSmallBiasExp_ge (n d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (n : ℝ) * (16 / δ) ^ (2 ^ (d - 1)) ≤ (2 : ℝ) ^ violaSmallBiasExp n d δ := by
  have hclog_δ : 16 / δ ≤ (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (16 / δ) + 1) := by
    have h1 : 16 / δ ≤ (Nat.ceil (16 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (16 / δ) : ℝ) ≤ (Nat.ceil (16 / δ) + 1 : ℕ) := by
      exact_mod_cast Nat.le_succ _
    have h3 : ((Nat.ceil (16 / δ) + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (16 / δ) + 1) := by
      exact_mod_cast Nat.le_pow_clog (by decide) _
    linarith
  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 1) := by
    exact_mod_cast (Nat.le_succ n).trans (Nat.le_pow_clog (by decide) (n + 1))
  have h2 : (16 / δ) ^ (2 ^ (d - 1)) ≤
      (2 : ℝ) ^ (2 ^ (d - 1) * Nat.clog 2 (Nat.ceil (16 / δ) + 1)) := by
    calc (16 / δ) ^ (2 ^ (d - 1))
        ≤ ((2 : ℝ) ^ Nat.clog 2 (Nat.ceil (16 / δ) + 1)) ^ (2 ^ (d - 1)) :=
          pow_le_pow_left₀ (by positivity) hclog_δ _
      _ = (2 : ℝ) ^ (2 ^ (d - 1) * Nat.clog 2 (Nat.ceil (16 / δ) + 1)) := by
          rw [← pow_mul, mul_comm]
  have h3 : (2 : ℝ) ^ (Nat.clog 2 (n + 1) + 2 ^ (d - 1) * Nat.clog 2 (Nat.ceil (16 / δ) + 1)) ≤
      (2 : ℝ) ^ violaSmallBiasExp n d δ := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ _)
  calc (n : ℝ) * (16 / δ) ^ (2 ^ (d - 1))
      ≤ (2 : ℝ) ^ Nat.clog 2 (n + 1) *
          (2 : ℝ) ^ (2 ^ (d - 1) * Nat.clog 2 (Nat.ceil (16 / δ) + 1)) := by gcongr
    _ = (2 : ℝ) ^ (Nat.clog 2 (n + 1) + 2 ^ (d - 1) * Nat.clog 2 (Nat.ceil (16 / δ) + 1)) := by
        rw [← pow_add]
    _ ≤ (2 : ℝ) ^ violaSmallBiasExp n d δ := h3

private theorem violaSmallBias_bound (n d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    16 * (((n - 1 : ℕ) : ℝ) / 2 ^ violaSmallBiasExp n d δ) ^ ((1 / 2 : ℝ) ^ (d - 1)) ≤ δ := by
  let b := violaSmallBiasExp n d δ
  let ε : ℝ := ((n - 1 : ℕ) : ℝ) / 2 ^ b
  have hn_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hpow_b : (n : ℝ) * (16 / δ) ^ (2 ^ (d - 1)) ≤ (2 : ℝ) ^ b := pow_violaSmallBiasExp_ge n d hδ
  have hpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hε_ub : ε ≤ (δ / 16) ^ (2 ^ (d - 1)) := by
    calc ε ≤ (n : ℝ) / (2 : ℝ) ^ b := div_le_div_of_nonneg_right hn_le hpos.le
      _ ≤ (δ / 16) ^ (2 ^ (d - 1)) := by
        rw [div_le_iff₀ hpos]
        have hinv : (16 / δ) ^ (2 ^ (d - 1)) * (δ / 16) ^ (2 ^ (d - 1)) = 1 := by
          rw [← mul_pow]; field_simp; exact one_pow _
        calc (n : ℝ) = ((n : ℝ) * (16 / δ) ^ (2 ^ (d - 1))) * (δ / 16) ^ (2 ^ (d - 1)) := by
              linear_combination (n : ℝ) * hinv.symm
          _ ≤ (2 : ℝ) ^ b * (δ / 16) ^ (2 ^ (d - 1)) := by gcongr
          _ = (δ / 16) ^ (2 ^ (d - 1)) * (2 : ℝ) ^ b := by ring
  have hrpow_ub : ε ^ ((1 / 2 : ℝ) ^ (d - 1)) ≤ δ / 16 := by
    calc ε ^ ((1 / 2 : ℝ) ^ (d - 1)) ≤ ((δ / 16) ^ (2 ^ (d - 1))) ^ ((1 / 2 : ℝ) ^ (d - 1)) :=
          Real.rpow_le_rpow (by positivity) hε_ub (by positivity)
      _ = (δ / 16) ^ ((2 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) ^ (d - 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_cast
      _ = δ / 16 := by
          have : (2 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) ^ (d - 1) = 1 := by rw [← mul_pow]; norm_num
          rw [this, Real.rpow_one]
  linarith

/-- **Existential powering-backed Viola generator** [Viola2009, §1.1]: for every `n, d : ℕ` and
`δ > 0`, instantiating `violaGen` over a field of size `2 ^ violaSmallBiasExp n d δ` yields a map
`G : BitString (2 * d * violaSmallBiasExp n d δ) → BitString n` (seed length
`O(d log n + d 2 ^ (d - 1) log(1 / δ))`) fooling every `p ∈ lowDegree (ZMod 2) (Fin n) d` within
`δ` (`signVal`) and `δ / 2` (`bitVal`).

Matching `exists_isSmallBias_uniformOfFintype_map` in
`CslibFrontier.Probability.SmallBias.Powering`,
this is a statement about distributions: efficient evaluation requires explicit arithmetic in `F`,
which is not certified here. The substantive formal statements are the distribution-level
`viola_xor_fools_signVal` / `viola_xor_fools_lowDegree` and the concrete algebraic generator
`violaGen` (`violaGen_fools_signVal` / `violaGen_fools_lowDegree`). -/
theorem exists_violaPRG_fools_lowDegree (n d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : BitString (2 * d * violaSmallBiasExp n d δ) → BitString n,
      (∀ p ∈ lowDegree (ZMod 2) (Fin n) d,
        Fools ((PMF.uniformOfFintype _).map G) δ (fun x => signVal (bitEquiv (p x)))) ∧
      (∀ p ∈ lowDegree (ZMod 2) (Fin n) d,
        Fools ((PMF.uniformOfFintype _).map G) (δ / 2)
          (fun x => bitVal ℝ (bitEquiv (p x)))) := by
  have hb : violaSmallBiasExp n d δ ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨F, _, _, _, hF⟩ := exists_field_card_eq_two_pow hb
  classical
  obtain ⟨bits⟩ := nonempty_addEquiv_bitString hF
  have hbd := violaSmallBias_bound n d hδ
  refine ⟨violaGen bits n d, fun p hp => ?_, fun p hp => ?_⟩
  · exact (violaGen_fools_signVal bits n d hp).mono hbd
  · exact (violaGen_fools_lowDegree bits n d hp).mono (by linarith)

end PoweringGenerator

end Cslib.BitString
