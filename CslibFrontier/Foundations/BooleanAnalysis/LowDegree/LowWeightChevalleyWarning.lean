/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Addition
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Tactic.TotalDegree
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# Warning's Second Theorem, Shift-Matrix Rank, and Low-Weight Chevalley–Warning over `𝔽₂`

Given a finite family of multivariate polynomials `F : κ → MvPolynomial ι (ZMod 2)` with a known
common zero `x₀` and cumulative degree `D = ∑ k, (F k).totalDegree < |ι|`, Chevalley–Warning
guarantees a second common zero and Warning's second theorem
[Lidl and Niederreiter][LidlNiederreiter1997] guarantees at least `2 ^ (|ι| - D)`
common zeros. Combining Warning's cardinality bound with the Croot–Lev–Pach slice-rank bound on the
Boolean-cube shift matrix `(x, y) ↦ f (x + y)` yields a second common zero within prescribed
Hamming distance `w` of `x₀` controlled only by `D` and the *nonlinear* cumulative degree
`Δ = ∑_{deg(F k) > 1} deg(F k)`: affine constraints do not contribute to the Croot–Lev–Pach rank
factor because their homogeneous parts stay closed under pairwise sums.

Concretely, this module establishes four results over arbitrary finite variable types `ι`:

1. **Warning's second theorem over prime fields `ZMod p`**
   (`Cslib.ForMathlib.MvPolynomial.pow_sub_le_card_solutions_zmod`,
   `Cslib.BitString.two_pow_sub_le_card_commonSolutions`): proved for every prime `p` by
   double counting hyperplanes through a given common zero on top of Mathlib's
   `char_dvd_card_solutions_of_sum_lt` (the prime-field specialization of Warning's cardinality
   lower bound in [Lidl and Niederreiter][LidlNiederreiter1997]).
2. **Croot–Lev–Pach shift-matrix rank bound on the Boolean cube**
   (`Cslib.BitString.rank_addMatrix_le_add`, `Cslib.BitString.rank_addMatrix_le`,
   `Cslib.BitString.rank_evalCubeHom_addMatrix_le`): over any characteristic-`2` field `K`, every
   `f ∈ lowDegree K ι r` satisfies
   `Matrix.rank (fun x y => f (x + y)) ≤ #{S | #S ≤ r / 2} + #{S | #S ≤ (r - 1) / 2}
   ≤ 2 * #{S | #S ≤ r / 2}`, via `Cslib.BitString.hasSliceDecomposition_add` and
   `Cslib.BitString.finrank_lowDegree`.
3. **Sumset common-solution theorem** (`Cslib.BitString.exists_add_commonSolution_ne_zero`): if
   `F` vanishes at `0` and a set `A` of common Boolean zeros satisfies
   `2 * #{S | #S ≤ nonlinearDegree F / 2} < #A`, then `A + A` contains a nonzero common zero of
   `F`.
4. **Binomial low-weight Chevalley–Warning theorem over `𝔽₂`**
   (`Cslib.BitString.exists_commonSolution_hammingNorm_le`,
   `Cslib.BitString.exists_commonSolution_hammingDist_le`): if `F` has a common zero `x₀`,
   `D = cumulativeDegree F`, `Δ = nonlinearDegree F`, and
   `2 ^ (D + 1) * #{S | #S ≤ Δ / 2} < #{S | #S ≤ w / 2}`, then `F` admits a common zero `x ≠ x₀`
   with `hammingDist x x₀ ≤ w` (in particular, a nonzero common zero of `hammingNorm x ≤ w` when
   `x₀ = 0`).

The primary texts of [LidlNiederreiter1997] and [DvirEdelman2019] were not inspected locally;
internal locators are unverified.

## Main definitions

* `Cslib.BitString.IsCommonSolution`: predicate that `x : ι → Bool` annihilates every `F k` under
  `evalCubeHom ι (ZMod 2)`.
* `Cslib.BitString.cumulativeDegree`, `Cslib.BitString.nonlinearDegree`: total degree sum and
  nonlinear (`totalDegree > 1`) degree sum of a finite polynomial family.

## Main results

* `Cslib.ForMathlib.MvPolynomial.pow_sub_le_card_solutions_zmod`: Warning's second theorem over
  `ZMod p` for prime `p`.
* `Cslib.BitString.two_pow_sub_le_card_commonSolutions`: Warning's second theorem on `ι → Bool`.
* `Cslib.BitString.rank_addMatrix_le_add`, `Cslib.BitString.rank_addMatrix_le`,
  `Cslib.BitString.rank_evalCubeHom_addMatrix_le`: shift-matrix rank bounds in characteristic `2`.
* `Cslib.BitString.exists_add_commonSolution_ne_zero`: nonzero common zero in `A + A` for large
  solution sets `A`.
* `Cslib.BitString.exists_commonSolution_hammingNorm_le`,
  `Cslib.BitString.exists_commonSolution_hammingDist_le`: binomial low-weight Chevalley–Warning
  around `0` and around an arbitrary known solution `x₀`.

## References

* [Z. Dvir, B. L. Edelman, *Matrix Rigidity and the Croot–Lev–Pach Lemma*][DvirEdelman2019]
* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997] (locator not verified against
  primary text)
-/

public section

open Finset Matrix Module

/-! ### Warning's second theorem over prime fields `ZMod p` -/

section WarningPrime

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]

/-- For a nonzero vector `v : ι → ZMod p` with `p` prime, exactly `p ^ (|ι| - 1) - 1` nonzero
covectors `c : ι → ZMod p` satisfy `c ⬝ᵥ v = 0`. -/
private theorem card_nonzero_dotProduct_eq_zero {v : ι → ZMod p} (hv : v ≠ 0) :
    #{c : ι → ZMod p | c ≠ 0 ∧ c ⬝ᵥ v = 0} = p ^ (Fintype.card ι - 1) - 1 := by
  classical
  have ⟨i₀, hi₀⟩ : ∃ i₀ : ι, v i₀ ≠ 0 := Function.ne_iff.mp hv
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  let φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun c => c ⬝ᵥ v
      map_add' := fun a b => add_dotProduct a b v
      map_smul' := fun r a => smul_dotProduct r a v }
  have hsurj : Function.Surjective φ := fun r =>
    ⟨Pi.single i₀ (r * (v i₀)⁻¹), by simp [φ, mul_assoc, inv_mul_cancel₀ hi₀]⟩
  have hker_dim : finrank (ZMod p) (LinearMap.ker φ) = Fintype.card ι - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card] at hrn
    omega
  have hker_card : #{c : ι → ZMod p | c ⬝ᵥ v = 0} = p ^ (Fintype.card ι - 1) := by
    rw [← Fintype.card_subtype]
    simpa [LinearMap.mem_ker, φ, hker_dim, ZMod.card] using
      Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker φ)
  have hfilt : ({c : ι → ZMod p | c ≠ 0 ∧ c ⬝ᵥ v = 0} : Finset (ι → ZMod p)) =
      ({c : ι → ZMod p | c ⬝ᵥ v = 0} : Finset (ι → ZMod p)).erase 0 := by
    ext c; simp [and_comm]
  rw [hfilt, card_erase_of_mem (by simp), hker_card]

omit [DecidableEq ι] in
private theorem affine_linear_totalDegree_le_one (c x₀ : ι → ZMod p) :
    (∑ i : ι, MvPolynomial.C (c i) *
      (MvPolynomial.X i - MvPolynomial.C (x₀ i))).totalDegree ≤ 1 := by
  total_degree

omit [DecidableEq ι] in
/-- Hyperplane double-counting step for Warning's second theorem over `ZMod p`. -/
private theorem warning_hyperplane_double_count {m : ℕ} {x₀ : ι → ZMod p}
    {A : Finset (ι → ZMod p)} (hx₀ : x₀ ∈ A)
    (hslice : ∀ c : ι → ZMod p, c ≠ 0 → p ^ m ≤ #{v ∈ A | c ⬝ᵥ (v - x₀) = 0}) :
    (p ^ Fintype.card ι - 1) * (p ^ m - 1) ≤ (#A - 1) * (p ^ (Fintype.card ι - 1) - 1) := by
  classical
  let C : Finset (ι → ZMod p) := {c | c ≠ 0}
  let A' : Finset (ι → ZMod p) := A.erase x₀
  have hC : #C = p ^ Fintype.card ι - 1 := by
    rw [show C = univ.erase 0 by ext c; simp [C], card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fun, ZMod.card]
  have hleft : #C * (p ^ m - 1) ≤ ∑ c ∈ C, #{v ∈ A' | c ⬝ᵥ (v - x₀) = 0} := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun c hc => ?_
    have heq : ({v ∈ A | c ⬝ᵥ (v - x₀) = 0} : Finset (ι → ZMod p)) =
        insert x₀ {v ∈ A' | c ⬝ᵥ (v - x₀) = 0} := by
      ext v; by_cases hv : v = x₀ <;> simp [A', hv, hx₀]
    have hle := (hslice c (by simpa [C] using hc)).trans (heq ▸ card_insert_le _ _)
    omega
  have hswap : (∑ c ∈ C, #{v ∈ A' | c ⬝ᵥ (v - x₀) = 0}) =
      ∑ v ∈ A', #{c ∈ C | c ⬝ᵥ (v - x₀) = 0} := by
    simp_rw [card_filter]; exact sum_comm
  have hright : (∑ v ∈ A', #{c ∈ C | c ⬝ᵥ (v - x₀) = 0}) =
      #A' * (p ^ (Fintype.card ι - 1) - 1) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    have hv0 : v - x₀ ≠ 0 := sub_ne_zero.mpr (mem_erase.mp hv).1
    have hfilt : #{c ∈ C | c ⬝ᵥ (v - x₀) = 0} =
        #{c : ι → ZMod p | c ≠ 0 ∧ c ⬝ᵥ (v - x₀) = 0} :=
      congrArg Finset.card (ext fun c => by simp [C])
    rw [hfilt, card_nonzero_dotProduct_eq_zero hv0]
  rw [← hC, ← card_erase_of_mem hx₀, ← hright, ← hswap]
  exact hleft

private theorem warning_finset_zmod :
    ∀ (m : ℕ) (S : Finset (MvPolynomial ι (ZMod p))) {x₀ : ι → ZMod p},
      (∀ f ∈ S, MvPolynomial.eval x₀ f = 0) →
      m ≤ Fintype.card ι - ∑ f ∈ S, f.totalDegree →
      p ^ m ≤ #{v : ι → ZMod p | ∀ f ∈ S, MvPolynomial.eval v f = 0}
  | 0, _, x₀, hx₀, _ => card_pos.mpr ⟨x₀, mem_filter.mpr ⟨mem_univ _, hx₀⟩⟩
  | m + 1, S, x₀, hx₀, hm => by
    classical
    have hprime : p.Prime := Fact.out
    let A : Finset (ι → ZMod p) := {v | ∀ f ∈ S, MvPolynomial.eval v f = 0}
    have hx₀A : x₀ ∈ A := mem_filter.mpr ⟨mem_univ _, hx₀⟩
    have hdvd : p ∣ #A := by
      rw [← Fintype.card_subtype]
      have hlt : ∑ f ∈ S, f.totalDegree < Fintype.card ι := by omega
      exact char_dvd_card_solutions_of_sum_lt (K := ZMod p) (s := S) (f := id) p hlt
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · obtain ⟨k, hk⟩ := hdvd
      have hpos : 0 < #A := card_pos.mpr ⟨x₀, hx₀A⟩
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk; exact hpos.ne' hk
      change p ^ 1 ≤ #A
      rw [pow_one, hk]
      exact le_mul_of_one_le_right hprime.pos.le hk1
    · let lin (c : ι → ZMod p) : MvPolynomial ι (ZMod p) :=
        ∑ i : ι, MvPolynomial.C (c i) * (MvPolynomial.X i - MvPolynomial.C (x₀ i))
      have hslice (c : ι → ZMod p) (_ : c ≠ 0) : p ^ m ≤ #{v ∈ A | c ⬝ᵥ (v - x₀) = 0} := by
        have hx₀' : ∀ f ∈ insert (lin c) S, MvPolynomial.eval x₀ f = 0 := by
          intro f hf
          rcases mem_insert.mp hf with rfl | hfS
          · simp [lin]
          · exact hx₀ f hfS
        have hdeg : ∑ f ∈ insert (lin c) S, f.totalDegree ≤ (∑ f ∈ S, f.totalDegree) + 1 := by
          by_cases hmem : lin c ∈ S
          · rw [insert_eq_of_mem hmem]; omega
          · rw [sum_insert hmem, add_comm]
            exact Nat.add_le_add_left (affine_linear_totalDegree_le_one c x₀) _
        refine (warning_finset_zmod m (insert (lin c) S) hx₀' (by omega)).trans
          (card_le_card fun v hv => ?_)
        have hv' : MvPolynomial.eval v (lin c) = 0 ∧ ∀ f ∈ S, MvPolynomial.eval v f = 0 := by
          simpa using hv
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hv'.2⟩,
          by simpa [lin, dotProduct] using hv'.1⟩
      have hcount := warning_hyperplane_double_count hx₀A hslice
      set n := Fintype.card ι
      have hmn : m + 1 ≤ n := le_trans hm (Nat.sub_le _ _)
      by_contra hlt
      obtain ⟨k, hk⟩ := hdvd
      have hk_lt : k < p ^ m := by
        by_contra hge
        exact hlt (by rw [hk, pow_succ']; exact Nat.mul_le_mul_left p (not_lt.mp hge))
      have hpm : 2 ≤ p ^ m := hprime.two_le.trans (Nat.le_self_pow hm_pos.ne' p)
      have hpn1 : 2 ≤ p ^ (n - 1) := hprime.two_le.trans (Nat.le_self_pow (by omega) p)
      have hAle : #A ≤ p * (p ^ m - 1) := by rw [hk]; exact Nat.mul_le_mul_left p (by omega)
      have hAsub : #A - 1 < p * (p ^ m - 1) := by
        have : 1 ≤ #A := card_pos.mpr ⟨x₀, hx₀A⟩; omega
      have hp_pow : p * p ^ (n - 1) = p ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hstrict : (#A - 1) * (p ^ (n - 1) - 1) < (p ^ n - 1) * (p ^ m - 1) :=
        calc (#A - 1) * (p ^ (n - 1) - 1)
            < p * (p ^ m - 1) * (p ^ (n - 1) - 1) :=
              Nat.mul_lt_mul_of_pos_right hAsub (by omega)
          _ = (p ^ n - p) * (p ^ m - 1) := by
              rw [mul_right_comm, show p * (p ^ (n - 1) - 1) = p ^ n - p by
                rw [Nat.mul_sub_left_distrib, mul_one, hp_pow]]
          _ < (p ^ n - 1) * (p ^ m - 1) := by
              have hp2 := hprime.two_le
              have hpn : p < p ^ n := by
                rw [← hp_pow]; exact lt_mul_of_one_lt_right hprime.pos (by omega)
              exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      exact hstrict.not_ge hcount

/-- **Warning's second theorem over `ZMod p`** (prime-field case of Warning's cardinality lower
bound in [Lidl and Niederreiter][LidlNiederreiter1997]): if a finite family
`F : κ → MvPolynomial ι (ZMod p)` has a common zero `x₀`, then it has at least
`p ^ (|ι| - ∑ k, (F k).totalDegree)` common zeros in `ι → ZMod p`. -/
theorem Cslib.ForMathlib.MvPolynomial.pow_sub_le_card_solutions_zmod {κ : Type*} [Fintype κ]
    (F : κ → MvPolynomial ι (ZMod p)) {x₀ : ι → ZMod p}
    (hx₀ : ∀ k, MvPolynomial.eval x₀ (F k) = 0) :
    p ^ (Fintype.card ι - ∑ k, (F k).totalDegree) ≤
      #{v : ι → ZMod p | ∀ k, MvPolynomial.eval v (F k) = 0} := by
  classical
  let S : Finset (MvPolynomial ι (ZMod p)) := univ.image F
  have hx₀S : ∀ f ∈ S, MvPolynomial.eval x₀ f = 0 := fun f hf => by
    obtain ⟨k, -, rfl⟩ := mem_image.mp hf; exact hx₀ k
  have hsum : ∑ f ∈ S, f.totalDegree ≤ ∑ k, (F k).totalDegree :=
    sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
  exact (warning_finset_zmod _ S hx₀S (Nat.sub_le_sub_left hsum _)).trans
    (card_le_card fun v hv => by simpa [S] using hv)

end WarningPrime

namespace Cslib.BitString

/-! ### Boolean-cube polynomial systems and Warning's second theorem over `𝔽₂` -/

section BooleanSystem

variable {ι κ : Type*}

/-- Predicate that `x : ι → Bool` is a common zero of the polynomial family `F` over `ZMod 2`. -/
@[expose] def IsCommonSolution (F : κ → MvPolynomial ι (ZMod 2)) (x : ι → Bool) : Prop :=
  ∀ k, evalCubeHom ι (ZMod 2) (F k) x = 0

/-- Total cumulative degree `∑ k, (F k).totalDegree` of a finite family of `𝔽₂`-polynomials. -/
@[expose] noncomputable def cumulativeDegree [Fintype κ] (F : κ → MvPolynomial ι (ZMod 2)) : ℕ :=
  ∑ k, (F k).totalDegree

/-- Nonlinear cumulative degree `∑_{deg(F k) > 1} deg(F k)` of a finite family of `𝔽₂`-polynomials:
constant and affine equations do not contribute. -/
@[expose] noncomputable def nonlinearDegree [Fintype κ] (F : κ → MvPolynomial ι (ZMod 2)) : ℕ :=
  ∑ k with 1 < (F k).totalDegree, (F k).totalDegree

/-- Evaluating `f : MvPolynomial ι (ZMod 2)` with `f.totalDegree ≤ r` on `ι → Bool` yields a
function in `lowDegree (ZMod 2) ι r`. -/
private theorem evalCubeHom_mem_lowDegree {r : ℕ} {f : MvPolynomial ι (ZMod 2)}
    (hf : f.totalDegree ≤ r) :
    evalCubeHom ι (ZMod 2) f ∈ lowDegree (ZMod 2) ι r := by
  rw [lowDegree_eq_map_restrictTotalDegree]
  exact ⟨f, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf, rfl⟩

/-- **Warning's second theorem on the Boolean cube**: if `F : κ → MvPolynomial ι (ZMod 2)` admits a
common Boolean zero `x₀`, then it has at least `2 ^ (|ι| - cumulativeDegree F)` common Boolean
zeros. -/
theorem two_pow_sub_le_card_commonSolutions [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : κ → MvPolynomial ι (ZMod 2)) {x₀ : ι → Bool} [DecidablePred (IsCommonSolution F)]
    (hx₀ : IsCommonSolution F x₀) :
    2 ^ (Fintype.card ι - cumulativeDegree F) ≤ #{x : ι → Bool | IsCommonSolution F x} := by
  let e : (ι → Bool) ≃ (ι → ZMod 2) := Equiv.piCongrRight fun _ => bitEquiv.toEquiv.symm
  have he (x : ι → Bool) : e x = bitPoint x :=
    funext fun i => bitEquiv_symm_apply (x i)
  have hcard : #{x : ι → Bool | IsCommonSolution F x} =
      #{v : ι → ZMod 2 | ∀ k, MvPolynomial.eval v (F k) = 0} :=
    card_bij (fun x _ => e x)
      (fun x hx => mem_filter.mpr ⟨mem_univ _, fun k => by
        rw [he, ← evalCubeHom_apply]; exact (mem_filter.mp hx).2 k⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun v hv => ⟨e.symm v, mem_filter.mpr ⟨mem_univ _, fun k => by
        simpa only [evalCubeHom_apply, ← he, e.apply_symm_apply] using (mem_filter.mp hv).2 k⟩,
        e.apply_symm_apply v⟩)
  rw [hcard]
  exact Cslib.ForMathlib.MvPolynomial.pow_sub_le_card_solutions_zmod F (x₀ := e x₀) fun k => by
    rw [he, ← evalCubeHom_apply]; exact hx₀ k

end BooleanSystem

/-! ### Croot–Lev–Pach shift-matrix rank bound in characteristic `2` -/

section ShiftMatrixRank

variable {K ι : Type*} [Field K] [CharP K 2] [Fintype ι]

/-- **Two-parameter Croot–Lev–Pach shift-matrix rank bound**: for any characteristic-`2` field `K`
and `f ∈ lowDegree K ι (p + q + 1)`, the matrix `(x, y) ↦ f (x + y)` on `ι → Bool` has rank at
most `#{S : Finset ι | #S ≤ p} + #{S : Finset ι | #S ≤ q}`. -/
theorem rank_addMatrix_le_add {p q : ℕ} {f : (ι → Bool) → K}
    (hf : f ∈ lowDegree K ι (p + q + 1)) :
    Matrix.rank (Matrix.of fun x y : ι → Bool => f (x + y)) ≤
      #{S : Finset ι | #S ≤ p} + #{S : Finset ι | #S ≤ q} := by
  classical
  let M : Matrix (ι → Bool) (ι → Bool) K := Matrix.of fun x y => f (x + y)
  let U := lowDegree K ι p
  let W := lowDegree K ι q
  obtain ⟨l, l', hl, hl', heq⟩ := hasSliceDecomposition_add (K := K) (ι := ι) p q f hf
  let T : Module.Dual K W →ₗ[K] (ι → Bool) → K :=
    { toFun := fun φ x => φ ⟨l' x, hl' x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcols : Submodule.span K (Set.range M.col) ≤ U ⊔ LinearMap.range T := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    exact Submodule.mem_sup.mpr ⟨fun x => l x y, hl y, fun x => l' x y,
      ⟨(LinearMap.proj y).comp W.subtype, rfl⟩, funext fun x => (heq x y).symm⟩
  calc M.rank ≤ finrank K (U ⊔ LinearMap.range T : Submodule K ((ι → Bool) → K)) :=
        Submodule.finrank_mono hcols
    _ ≤ finrank K U + finrank K (LinearMap.range T) :=
        Nat.le.intro (Submodule.finrank_sup_add_finrank_inf_eq U _)
    _ ≤ finrank K U + finrank K W :=
        Nat.add_le_add_left ((LinearMap.finrank_range_le T).trans Subspace.dual_finrank_eq.le) _
    _ = #{S : Finset ι | #S ≤ p} + #{S : Finset ι | #S ≤ q} := by
        rw [finrank_lowDegree (K := K) p, finrank_lowDegree (K := K) q]

/-- **Croot–Lev–Pach shift-matrix rank bound** on the Boolean cube
[Dvir and Edelman][DvirEdelman2019]: in characteristic `2`, every `f ∈ lowDegree K ι r` satisfies
`Matrix.rank (fun x y => f (x + y)) ≤ 2 * #{S : Finset ι | #S ≤ r / 2}`. -/
theorem rank_addMatrix_le {r : ℕ} {f : (ι → Bool) → K} (hf : f ∈ lowDegree K ι r) :
    Matrix.rank (Matrix.of fun x y : ι → Bool => f (x + y)) ≤
      2 * #{S : Finset ι | #S ≤ r / 2} := by
  rw [two_mul]
  exact rank_addMatrix_le_add (lowDegree_mono (by omega) hf)

/-- `MvPolynomial` specialization of `rank_addMatrix_le` over `ZMod 2`. -/
theorem rank_evalCubeHom_addMatrix_le {r : ℕ} (f : MvPolynomial ι (ZMod 2))
    (hf : f.totalDegree ≤ r) :
    Matrix.rank (Matrix.of fun x y : ι → Bool => evalCubeHom ι (ZMod 2) f (x + y)) ≤
      2 * #{S : Finset ι | #S ≤ r / 2} :=
  rank_addMatrix_le (evalCubeHom_mem_lowDegree hf)

end ShiftMatrixRank

/-! ### Sumset common solutions and binomial low-weight Chevalley–Warning over `𝔽₂` -/

section LowWeightChevalleyWarning

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
/-- A polynomial `f : MvPolynomial ι (ZMod 2)` of total degree at most `1` vanishing at `0` is
additive on `ι → Bool`. -/
private theorem evalCubeHom_add_of_totalDegree_le_one {f : MvPolynomial ι (ZMod 2)}
    (hf : f.totalDegree ≤ 1) (hf0 : evalCubeHom ι (ZMod 2) f 0 = 0) (x y : ι → Bool) :
    evalCubeHom ι (ZMod 2) f (x + y) =
      evalCubeHom ι (ZMod 2) f x + evalCubeHom ι (ZMod 2) f y := by
  classical
  have h0 : f.coeff 0 = 0 := by
    have hzero : (bitPoint (R := ZMod 2) (0 : ι → Bool)) = 0 := funext fun _ => rfl
    simpa only [evalCubeHom_apply, hzero, MvPolynomial.eval_zero,
      MvPolynomial.constantCoeff_eq] using hf0
  have hsum (z : ι → Bool) : evalCubeHom ι (ZMod 2) f z =
      ∑ m ∈ f.support, f.coeff m * (m.prod fun i e => bitVal (ZMod 2) (z i) ^ e) := by
    rw [evalCubeHom_apply]
    conv_lhs => rw [MvPolynomial.as_sum f]
    rw [map_sum]
    exact sum_congr rfl fun _ _ => MvPolynomial.eval_monomial
  rw [hsum (x + y), hsum x, hsum y, ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  have hdeg : (m.sum fun _ e => e) ≤ 1 := (MvPolynomial.le_totalDegree hm).trans hf
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [h0]
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
    have hmi : m i = 1 := by
      have hpos : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle : m i ≤ m.sum fun _ e => e := single_le_sum (fun _ _ => Nat.zero_le _) hi
      omega
    have hmeq : m = Finsupp.single i 1 := Finsupp.ext fun j => by
      by_cases hji : j = i
      · subst hji; simp [hmi]
      · rw [Finsupp.single_eq_of_ne hji]
        by_contra hne
        have hj : j ∈ m.support := Finsupp.mem_support_iff.mpr hne
        have hsub : ({i, j} : Finset ι) ⊆ m.support :=
          insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr hj⟩
        have hpair : m i + m j ≤ m.sum fun _ e => e := by
          change m i + m j ≤ ∑ s ∈ m.support, m s
          simpa [sum_pair (Ne.symm hji)] using
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
        have : 1 ≤ m j := Nat.pos_of_ne_zero hne
        omega
    rw [hmeq]
    simp [Finsupp.prod_single_index, Bool.add_eq_xor, bitVal_xor_of_char_two, mul_add]

/-- **Sumset common-solution theorem over `𝔽₂`**: if `F : κ → MvPolynomial ι (ZMod 2)` vanishes at
`0` and `A` is a set of common Boolean zeros with `2 * #{S | #S ≤ Δ / 2} < #A`, where
`Δ = nonlinearDegree F`, then `A` contains two distinct points whose sum `x + y ≠ 0` is again a
common zero of `F`. -/
theorem exists_add_commonSolution_ne_zero (F : κ → MvPolynomial ι (ZMod 2))
    (h0 : IsCommonSolution F 0) (A : Finset (ι → Bool)) (hA : ∀ a ∈ A, IsCommonSolution F a)
    (hcard : 2 * #{S : Finset ι | #S ≤ nonlinearDegree F / 2} < #A) :
    ∃ x ∈ A, ∃ y ∈ A, x + y ≠ 0 ∧ IsCommonSolution F (x + y) := by
  classical
  by_contra! hnone
  let I : Finset κ := {k | 1 < (F k).totalDegree}
  let g : MvPolynomial ι (ZMod 2) := ∏ k ∈ I, (1 + F k)
  have hg_deg : g.totalDegree ≤ nonlinearDegree F := by total_degree
  have hg_eval (z : ι → Bool) :
      evalCubeHom ι (ZMod 2) g z =
        if ∀ k ∈ I, evalCubeHom ι (ZMod 2) (F k) z = 0 then 1 else 0 := by
    have hprod : evalCubeHom ι (ZMod 2) g z = ∏ k ∈ I, (1 + evalCubeHom ι (ZMod 2) (F k) z) := by
      simp [g]
    rw [hprod]
    split_ifs with hz
    · exact prod_eq_one fun k hk => by rw [hz k hk, add_zero]
    · push Not at hz
      obtain ⟨k, hk, hne⟩ := hz
      have hval : evalCubeHom ι (ZMod 2) (F k) z = 1 :=
        ((by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) _).resolve_left hne
      exact prod_eq_zero hk (by rw [hval]; decide)
  let M : Matrix (ι → Bool) (ι → Bool) (ZMod 2) :=
    Matrix.of fun x y => evalCubeHom ι (ZMod 2) g (x + y)
  have hself (u : ι → Bool) : u + u = 0 := funext fun i => by
    simp [Bool.add_eq_xor, show (0 : Bool) = false from rfl]
  have hsub : M.submatrix Subtype.val Subtype.val = (1 : Matrix A A (ZMod 2)) := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [M, submatrix_apply, of_apply, hg_eval]
    by_cases hxy : (⟨x, hx⟩ : A) = ⟨y, hy⟩
    · have hxy' : x = y := congrArg Subtype.val hxy
      have hone : (1 : Matrix A A (ZMod 2)) ⟨x, hx⟩ ⟨y, hy⟩ = 1 := by rw [hxy, one_apply_eq]
      have hall : ∀ k ∈ I, evalCubeHom ι (ZMod 2) (F k) 0 = 0 := fun k _ => h0 k
      rw [hone, hxy', hself]
      exact ite_eq_left_iff.mpr fun h => (h hall).elim
    · have hzero : (1 : Matrix A A (ZMod 2)) ⟨x, hx⟩ ⟨y, hy⟩ = 0 := one_apply_ne hxy
      have hne : x + y ≠ 0 := fun h =>
        hxy (Subtype.ext (by simpa [add_assoc, hself] using congrArg (· + y) h))
      have hnot : ¬∀ k ∈ I, evalCubeHom ι (ZMod 2) (F k) (x + y) = 0 := fun hnl =>
        hnone x hx y hy hne fun k => by
          by_cases hk : k ∈ I
          · exact hnl k hk
          · have hle : (F k).totalDegree ≤ 1 := not_lt.mp (by simpa [I] using hk)
            rw [evalCubeHom_add_of_totalDegree_le_one hle (h0 k), hA x hx k, hA y hy k, add_zero]
      rw [hzero]
      exact ite_eq_right_iff.mpr fun h => (hnot h).elim
  have hle : #A ≤ 2 * #{S : Finset ι | #S ≤ nonlinearDegree F / 2} :=
    calc #A = (1 : Matrix A A (ZMod 2)).rank := by rw [rank_one, Fintype.card_coe]
      _ = (M.submatrix Subtype.val Subtype.val).rank := by rw [hsub]
      _ ≤ M.rank := rank_submatrix_le_of_finite_width _ _ _
      _ ≤ 2 * #{S : Finset ι | #S ≤ nonlinearDegree F / 2} :=
          rank_evalCubeHom_addMatrix_le g hg_deg
  exact hcard.not_ge hle

/-- Cardinality of a Hamming ball of radius `k` around `v : ι → Bool`. -/
private theorem card_hammingBall [DecidableEq ι] (v : ι → Bool) (k : ℕ) :
    #{u : ι → Bool | hammingNorm (v + u) ≤ k} = #{S : Finset ι | #S ≤ k} := by
  have hb0 : (0 : Bool) = false := rfl
  refine card_bij (fun u _ => univ.filter fun i : ι => (v + u) i = true)
    (fun u hu => mem_filter.mpr ⟨mem_univ _, by
      have hu' : hammingNorm (v + u) ≤ k := (mem_filter.mp hu).2
      simpa [hammingNorm, hb0] using hu'⟩)
    (fun u₁ _ u₂ _ h => funext fun i => ?_)
    (fun S hS => ⟨fun i => v i ^^ decide (i ∈ S), ?_, ?_⟩)
  · have hi : (v + u₁) i = true ↔ (v + u₂) i = true := by
      simpa using Finset.ext_iff.mp h i
    exact add_left_cancel (a := v i) (Bool.eq_iff_iff.mpr hi)
  · have hset : ({i : ι | (v i ^^ (v i ^^ decide (i ∈ S))) = true} : Finset ι) = S := by
      ext i; cases v i <;> simp
    have hSk : #S ≤ k := (mem_filter.mp hS).2
    exact mem_filter.mpr ⟨mem_univ _, by
      simpa [hammingNorm, Pi.add_apply, Bool.add_eq_xor, hb0, hset] using hSk⟩
  · ext i; simp only [mem_filter, mem_univ, true_and, Pi.add_apply, Bool.add_eq_xor]
    cases v i <;> simp

/-- **Binomial low-weight Chevalley–Warning theorem over `𝔽₂`**: if
`F : κ → MvPolynomial ι (ZMod 2)` vanishes at `0`, has cumulative degree
`D = cumulativeDegree F` and nonlinear degree `Δ = nonlinearDegree F`, and
`2 ^ (D + 1) * #{S | #S ≤ Δ / 2} < #{S | #S ≤ w / 2}`, then `F` admits a nonzero common Boolean
zero `x` with `hammingNorm x ≤ w`. Note that
`#{S : Finset ι | #S ≤ k} = ∑ j ∈ range (k + 1), (Fintype.card ι).choose j` by
`Finset.card_filter_card_le_eq_sum_choose`. -/
theorem exists_commonSolution_hammingNorm_le (F : κ → MvPolynomial ι (ZMod 2))
    (h0 : IsCommonSolution F 0) {w : ℕ}
    (hw : 2 ^ (cumulativeDegree F + 1) * #{S : Finset ι | #S ≤ nonlinearDegree F / 2} <
      #{S : Finset ι | #S ≤ w / 2}) :
    ∃ x : ι → Bool, x ≠ 0 ∧ IsCommonSolution F x ∧ hammingNorm x ≤ w := by
  classical
  have hdeg : cumulativeDegree F < Fintype.card ι := by
    have h1 : 1 ≤ #{S : Finset ι | #S ≤ nonlinearDegree F / 2} :=
      Finset.card_pos.mpr ⟨∅, by simp⟩
    have h2 : #{S : Finset ι | #S ≤ w / 2} ≤ 2 ^ Fintype.card ι := by
      simpa only [card_univ, Fintype.card_finset] using
        card_le_univ ({S : Finset ι | #S ≤ w / 2} : Finset (Finset ι))
    have hpow : 2 ^ (cumulativeDegree F + 1) < 2 ^ Fintype.card ι :=
      calc 2 ^ (cumulativeDegree F + 1)
          = 2 ^ (cumulativeDegree F + 1) * 1 := (mul_one _).symm
        _ ≤ 2 ^ (cumulativeDegree F + 1) * #{S : Finset ι | #S ≤ nonlinearDegree F / 2} :=
            Nat.mul_le_mul_left _ h1
        _ < #{S : Finset ι | #S ≤ w / 2} := hw
        _ ≤ 2 ^ Fintype.card ι := h2
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega
  by_contra! hnone
  let A : Finset (ι → Bool) := {x | IsCommonSolution F x}
  let ball (v : ι → Bool) : Finset (ι → Bool) := {u | hammingNorm (v + u) ≤ w / 2}
  have hinter (v : ι → Bool) :
      #(ball v ∩ A) ≤ 2 * #{S : Finset ι | #S ≤ nonlinearDegree F / 2} := by
    by_contra! hgt
    obtain ⟨x, hx, y, hy, hne, hsol⟩ := exists_add_commonSolution_ne_zero F h0 (ball v ∩ A)
      (fun a ha => (mem_filter.mp (mem_inter.mp ha).2).2) hgt
    have hwx : hammingNorm (v + x) ≤ w / 2 := (mem_filter.mp (mem_inter.mp hx).1).2
    have hwy : hammingNorm (v + y) ≤ w / 2 := (mem_filter.mp (mem_inter.mp hy).1).2
    have hnorm_add (a b : ι → Bool) : hammingNorm (a + b) = hammingDist a b :=
      congrArg Finset.card (ext fun i => by
        simp [Bool.add_eq_xor, show (0 : Bool) = false from rfl])
    have hnorm : hammingNorm (x + y) ≤ w := by
      rw [hnorm_add x y]
      have htri := hammingDist_triangle x v y
      rw [hammingDist_comm x v, ← hnorm_add v x, ← hnorm_add v y] at htri
      omega
    exact (hnone (x + y) hne hsol).not_ge hnorm
  have hdouble : (∑ a ∈ A, #(ball a)) = ∑ v : ι → Bool, #(ball v ∩ A) := by
    have hr (v : ι → Bool) : ball v ∩ A = {a ∈ A | hammingNorm (v + a) ≤ w / 2} := by
      ext a; simp [ball, and_comm]
    simp_rw [hr, ball, card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun a _ => by rw [add_comm a v]
  set D := cumulativeDegree F
  set n := Fintype.card ι
  have hcomb : 2 ^ (n - D) * #{S : Finset ι | #S ≤ w / 2} ≤
      2 ^ (n - D) * (2 ^ (D + 1) * #{S : Finset ι | #S ≤ nonlinearDegree F / 2}) :=
    calc 2 ^ (n - D) * #{S : Finset ι | #S ≤ w / 2}
        ≤ #A * #{S : Finset ι | #S ≤ w / 2} :=
          Nat.mul_le_mul_right _ (two_pow_sub_le_card_commonSolutions F h0)
      _ = ∑ a ∈ A, #(ball a) := by
          rw [← smul_eq_mul, ← sum_const]
          exact sum_congr rfl fun a _ => (card_hammingBall a (w / 2)).symm
      _ = ∑ v : ι → Bool, #(ball v ∩ A) := hdouble
      _ ≤ ∑ _v : ι → Bool, 2 * #{S : Finset ι | #S ≤ nonlinearDegree F / 2} :=
          sum_le_sum fun v _ => hinter v
      _ = 2 ^ n * (2 * #{S : Finset ι | #S ≤ nonlinearDegree F / 2}) := by
          simp [Fintype.card_bool, n]
      _ = 2 ^ (n - D) * (2 ^ (D + 1) * #{S : Finset ι | #S ≤ nonlinearDegree F / 2}) := by
          rw [show 2 ^ n = 2 ^ (n - D) * 2 ^ D by rw [← pow_add, Nat.sub_add_cancel hdeg.le],
            pow_succ]
          ring
  exact hw.not_ge (Nat.le_of_mul_le_mul_left hcomb (Nat.two_pow_pos (n - D)))

/-- **Translated binomial low-weight Chevalley–Warning theorem over `𝔽₂`**: around *any* common
Boolean zero `x₀` of `F : κ → MvPolynomial ι (ZMod 2)`, if `D = cumulativeDegree F`,
`Δ = nonlinearDegree F`, and `2 ^ (D + 1) * #{S | #S ≤ Δ / 2} < #{S | #S ≤ w / 2}`, then `F` admits
a distinct common Boolean zero `x ≠ x₀` with `hammingDist x x₀ ≤ w`. -/
theorem exists_commonSolution_hammingDist_le (F : κ → MvPolynomial ι (ZMod 2)) {x₀ : ι → Bool}
    (hx₀ : IsCommonSolution F x₀) {w : ℕ}
    (hw : 2 ^ (cumulativeDegree F + 1) * #{S : Finset ι | #S ≤ nonlinearDegree F / 2} <
      #{S : Finset ι | #S ≤ w / 2}) :
    ∃ x : ι → Bool, x ≠ x₀ ∧ IsCommonSolution F x ∧ hammingDist x x₀ ≤ w := by
  let shift : ι → MvPolynomial ι (ZMod 2) :=
    fun i => MvPolynomial.X i + MvPolynomial.C (bitVal (ZMod 2) (x₀ i))
  let F' : κ → MvPolynomial ι (ZMod 2) := fun k => MvPolynomial.aeval shift (F k)
  have heval_poly (p : MvPolynomial ι (ZMod 2)) (z : ι → Bool) :
      evalCubeHom ι (ZMod 2) (MvPolynomial.aeval shift p) z =
      evalCubeHom ι (ZMod 2) p (z + x₀) := by
    induction p using MvPolynomial.induction_on with
    | C _ => simp
    | add _ _ hp hq => simp only [map_add, Pi.add_apply] at *; rw [hp, hq]
    | mul_X _ i hp =>
      simp only [map_mul, MvPolynomial.aeval_X, shift, map_add, evalCubeHom_apply,
        MvPolynomial.eval_X, MvPolynomial.eval_C, bitPoint, Pi.add_apply, Bool.add_eq_xor,
        bitVal_xor_of_char_two] at *
      rw [hp]
  have h0' : IsCommonSolution F' 0 := fun k => by rw [heval_poly, zero_add]; exact hx₀ k
  have hD : cumulativeDegree F' ≤ cumulativeDegree F :=
    sum_le_sum fun k _ => by total_degree
  have hΔ : nonlinearDegree F' ≤ nonlinearDegree F :=
    calc (∑ k with 1 < (F' k).totalDegree, (F' k).totalDegree)
        ≤ ∑ k with 1 < (F k).totalDegree, (F' k).totalDegree :=
          sum_le_sum_of_subset fun k hk => by
            have hle : (F' k).totalDegree ≤ (F k).totalDegree := by total_degree
            simp only [mem_filter, mem_univ, true_and] at hk ⊢; omega
      _ ≤ nonlinearDegree F :=
          sum_le_sum fun k _ => by total_degree
  have hball : #{S : Finset ι | #S ≤ nonlinearDegree F' / 2} ≤
      #{S : Finset ι | #S ≤ nonlinearDegree F / 2} :=
    card_le_card fun S hS => by
      simp only [mem_filter, mem_univ, true_and] at hS ⊢
      exact hS.trans (Nat.div_le_div_right hΔ)
  have hw' : 2 ^ (cumulativeDegree F' + 1) * #{S : Finset ι | #S ≤ nonlinearDegree F' / 2} <
      #{S : Finset ι | #S ≤ w / 2} :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hD)) hball).trans_lt hw
  obtain ⟨z, hz0, hzsol, hzw⟩ := exists_commonSolution_hammingNorm_le F' h0' hw'
  have hdist : hammingDist (z + x₀) x₀ = hammingNorm z := by
    simp [hammingDist, hammingNorm]
  exact ⟨z + x₀, fun h => hz0 (by simpa using congrArg (· + x₀) h),
    fun k => by rw [← heval_poly]; exact hzsol k, hdist ▸ hzw⟩

end LowWeightChevalleyWarning

end Cslib.BitString
