/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Approximation
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# The $\mathbb{F}_p$-Rank Property: Largeness and Finite Tradeoffs Against AC⁰[p]

This module defines the signed zero-sum matrix and $\mathbb{F}_p$-rank property over `ZMod p` for
**every prime $p$**, and proves its **largeness** (`≥ 1/2`), Smolensky rank–size usefulness
tradeoffs against constant-depth `MOD_p` circuits, and an explicit polylogarithmic-length
usefulness bound (`rankLengthMod`).

Packaging into `NaturalProof.IsLarge` and `NaturalProof.IsUseful (AC0Mod p)` is kept separate in
`CslibFrontier.Computability.Circuit.Boolean.Smolensky.RankProperty.Useful`, so clients of the
finite lower bounds alone (such as `Razborov.MiddleSlice` and `Smolensky.Majority`) do not import
`NaturalProof` or the polynomial-time Turing machine library.

At `p = 2`, `(-1 : ZMod 2) ^ weight x = 1`, so `zeroSumMatrixMod 2`, `rankTestMod 2`, and
`rankPropertyMod 2` specialize to the `GF(2)` rank property in
`CslibFrontier.Computability.Circuit.Boolean.Razborov.RankProperty` and
`CslibFrontier.Computability.Circuit.Boolean.Razborov.Useful`.

**Scope and open gap.** Together with
`CslibFrontier.Computability.Circuit.Boolean.Smolensky.RankProperty.Useful`, this establishes
**largeness** and **usefulness** against `AC0Mod p`; `P/poly`-constructivity
(`truthTableLanguage (rankPropertyMod p) ∈ P/poly`) and `P/poly`-naturalness (`IsNatural`) for
every prime `p` are proved in
`CslibFrontier.Computability.Circuit.Boolean.Smolensky.AllPrimeRankProperty` (specializing to
`CslibFrontier.Computability.Circuit.Boolean.Razborov.Natural` at `p = 2`). Odd-prime CIKK
learning and machine-level running-time certification remain open under
[#798](https://github.com/cslib-community/cslib-frontier/issues/798).

**Sources and variant.** [Razborov1987] and [Smolensky1987] establish the low-degree polynomial
approximation method for `AC⁰[p]` over characteristic `p`;
[Razborov and Rudich, §3.2, p. 27][RazborovRudich1997] extract the rank property abstractly;
[Carmosino et al., Theorem 5.3 (p. 10:19) and p. 10:20][CarmosinoImpagliazzoKabanetsKolokolova2016]
use an $\mathbb{F}_p$-rank property useful against `AC⁰[p]` for every prime `p`. This module
formalizes a single-level square-matrix variant using the signed zero-sum matrix
`∑_{x : x|_{I ∪ J} = 0} (-1)^{weight x} * h x` (preserving both rank-factorization through the
support of `h` and vanishing on low-degree functions for every prime `p`), threshold `C(n, a) / 2`,
and level `⌈n / 2⌉ - ⌊√(n + 1)⌋ / 10`.

## Main definitions

* `Cslib.Circuits.Boolean.Smolensky.zeroSumMatrixMod`: the `C(|ι|, a) × C(|ι|, a)` signed
  zero-sum matrix over `ZMod p` with `(I, J)` entry
  `∑_{x : x|_{I ∪ J} = 0} (-1)^{weight x} * h x`.
* `Cslib.Circuits.Boolean.Smolensky.rankTestMod`: the $\mathbb{F}_p$-rank test at level `a`,
  requiring `C(n, a) ≤ 2 * rank(zeroSumMatrixMod p a (bitVal (ZMod p) ∘ f))`.
* `Cslib.Circuits.Boolean.Smolensky.rankPropertyMod`: `rankTestMod` evaluated at the middle-slice
  level `⌈n / 2⌉ - ⌊√(n + 1)⌋ / 10`.
* `Cslib.Circuits.Boolean.Smolensky.rankLengthMod`: explicit polylogarithmic input length at which
  `rankPropertyMod p` rejects every depth-`d`, size-`2^x` circuit in the `AC⁰[p]` basis.

## Main results

* `Cslib.Circuits.Boolean.Smolensky.zeroSumMatrixMod_eq_sign_mul_subsetMobius`: relation to the
  subset Möbius transform.
* `Cslib.Circuits.Boolean.Smolensky.zeroSumMatrixMod_eq_zero_of_mem_lowDegree`: low-degree
  functions over `ZMod p` have zero matrix.
* `Cslib.Circuits.Boolean.Smolensky.rank_zeroSumMatrixMod_le_card`: rank at most the support size.
* `Cslib.Circuits.Boolean.Smolensky.zeroSumMatrixMod_decide_weight`: signed identity witness at
  weight `|ι| - a`.
* `Cslib.Circuits.Boolean.Smolensky.two_pow_two_pow_le_two_mul_ncard_rankTestMod`:
  largeness (`≥ 1/2`) of `rankTestMod p n a` for every prime `p`.
* `Cslib.Circuits.Boolean.Smolensky.rankMod_mul_two_pow_le_size`: Smolensky usefulness
  size–rank bound against constant-depth circuits with `MOD_p` gates.
* `Cslib.Circuits.Boolean.Smolensky.two_mul_two_pow_le_size_of_mem_rankTestMod`,
  `Cslib.Circuits.Boolean.Smolensky.two_mul_two_pow_le_size_of_mem_rankPropertyMod`:
  size–depth tradeoffs for functions passing the $\mathbb{F}_p$-rank test.
* `Cslib.Circuits.Boolean.Smolensky.notMem_rankPropertyMod_rankLengthMod_of_computes`,
  `Cslib.Circuits.Boolean.Smolensky.rankLengthMod_add_one_le`: explicit polylogarithmic-length
  usefulness against `AC⁰[p]`.

## References

* [A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*][Razborov1987]
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997]
* [M. L. Carmosino, R. Impagliazzo, V. Kabanets, A. Kolokolova, *Learning algorithms from natural
  proofs*][CarmosinoImpagliazzoKabanetsKolokolova2016]
-/

public section

namespace Cslib.Circuits.Boolean.Smolensky

open Finset Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators

/-! ### The signed zero-sum matrix over `ZMod p` -/

section MatrixMod

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **signed zero-sum matrix** of `h : (ι → Bool) → ZMod p` at level `a`: rows and columns
are the `a`-subsets of `ι`, and entry `(I, J)` is
`∑_{x : x|_{I ∪ J} = 0} (-1)^{weight x} * h x`. -/
def zeroSumMatrixMod (p : ℕ) (a : ℕ) (h : (ι → Bool) → ZMod p) :
    Matrix {I : Finset ι // #I = a} {I : Finset ι // #I = a} (ZMod p) :=
  Matrix.of fun I J =>
    ∑ x with ∀ i ∈ I.val ∪ J.val, x i = false, (-1 : ZMod p) ^ weight x * h x

/-- Entries of the signed zero-sum matrix as signed sums over subcubes. -/
theorem zeroSumMatrixMod_apply (p a : ℕ) (h : (ι → Bool) → ZMod p) (I J) :
    zeroSumMatrixMod p a h I J =
      ∑ x with ∀ i ∈ I.val ∪ J.val, x i = false, (-1 : ZMod p) ^ weight x * h x := by
  rfl

/-- Relation to the subset Möbius transform:
`zeroSumMatrixMod p a h I J = (-1)^{|(I ∪ J)ᶜ|} * subsetMobius h (I ∪ J)ᶜ`. -/
theorem zeroSumMatrixMod_eq_sign_mul_subsetMobius (p a : ℕ) (h : (ι → Bool) → ZMod p) (I J) :
    zeroSumMatrixMod p a h I J =
      (-1 : ZMod p) ^ #(I.val ∪ J.val)ᶜ *
        subsetMobius (fun T => h fun i => decide (i ∈ T)) (I.val ∪ J.val)ᶜ := by
  rw [zeroSumMatrixMod_apply, subsetMobius, mul_sum]
  refine sum_nbij' (fun x => univ.filter fun i => x i = true) (fun T i => decide (i ∈ T))
    (fun _ hx => mem_powerset.mpr fun _ hi => mem_compl.mpr fun hiIJ =>
      Bool.false_ne_true (((mem_filter.mp hx).2 _ hiIJ).symm.trans (mem_filter.mp hi).2))
    (fun _ hT => mem_filter.mpr ⟨mem_univ _, fun _ hiIJ =>
      decide_eq_false fun hiT => (mem_compl.mp (mem_powerset.mp hT hiT)) hiIJ⟩)
    (fun _ _ => funext fun _ => by simp) (fun _ _ => Finset.ext fun _ => by simp) fun x hx => ?_
  set S := (I.val ∪ J.val)ᶜ
  set T := univ.filter fun i => x i = true
  have hcard_le : #T ≤ #S := card_le_card fun _ hi => mem_compl.mpr fun hiIJ =>
    Bool.false_ne_true (((mem_filter.mp hx).2 _ hiIJ).symm.trans (mem_filter.mp hi).2)
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc, ← pow_add,
    show #S + (#S - #T) = 2 * (#S - #T) + #T by omega, pow_add, pow_mul, neg_one_sq, one_pow,
    one_mul, show (fun i => decide (i ∈ T)) = x from funext fun _ => by simp [T]]
  rfl

/-- The signed zero-sum matrix is additive. -/
theorem zeroSumMatrixMod_add (p a : ℕ) (g h : (ι → Bool) → ZMod p) :
    zeroSumMatrixMod p a (g + h) = zeroSumMatrixMod p a g + zeroSumMatrixMod p a h := by
  ext I J
  simp only [zeroSumMatrixMod_apply, Pi.add_apply, Matrix.add_apply, mul_add, sum_add_distrib]

/-- The signed zero-sum matrix commutes with subtraction. -/
theorem zeroSumMatrixMod_sub (p a : ℕ) (g h : (ι → Bool) → ZMod p) :
    zeroSumMatrixMod p a (g - h) = zeroSumMatrixMod p a g - zeroSumMatrixMod p a h := by
  ext I J
  simp only [zeroSumMatrixMod_apply, Pi.sub_apply, Matrix.sub_apply, mul_sub, sum_sub_distrib]

/-- Low-degree functions over `ZMod p` have zero matrix whenever `D + 2 * a < |ι|`. -/
theorem zeroSumMatrixMod_eq_zero_of_mem_lowDegree {p a D : ℕ} {h : (ι → Bool) → ZMod p}
    (hh : h ∈ lowDegree (ZMod p) ι D) (hD : D + 2 * a < Fintype.card ι) :
    zeroSumMatrixMod p a h = 0 := by
  ext I J
  rw [zeroSumMatrixMod_eq_sign_mul_subsetMobius, Matrix.zero_apply]
  have hIJ : #(I.val ∪ J.val) ≤ 2 * a :=
    (card_union_le _ _).trans (by rw [I.property, J.property, two_mul])
  rw [subsetMobius_eq_zero_of_mem_lowDegree hh (by rw [card_compl]; omega), mul_zero]

/-- Support rank bound: over any field `ZMod p`, if `h` vanishes off `E`, then
`(zeroSumMatrixMod p a h).rank ≤ #E`. -/
theorem rank_zeroSumMatrixMod_le_card {p a : ℕ} [Fact p.Prime] {h : (ι → Bool) → ZMod p}
    {E : Finset (ι → Bool)} (hE : ∀ x ∉ E, h x = 0) :
    (zeroSumMatrixMod p a h).rank ≤ #E := by
  let U : Matrix {I : Finset ι // #I = a} E (ZMod p) :=
    Matrix.of fun I x => if ∀ i ∈ I.val, x.val i = false then 1 else 0
  let V : Matrix E {I : Finset ι // #I = a} (ZMod p) :=
    Matrix.of fun x J =>
      if ∀ i ∈ J.val, x.val i = false then (-1 : ZMod p) ^ weight x.val * h x.val else 0
  have hUV : zeroSumMatrixMod p a h = U * V := by
    ext I J
    rw [zeroSumMatrixMod_apply, Matrix.mul_apply, sum_filter]
    refine (sum_subset (subset_univ E) fun x _ hx => by rw [hE x hx, mul_zero, ite_self]).symm.trans
      ((sum_coe_sort E _).symm.trans (Fintype.sum_congr _ _ fun x => ?_))
    simp only [U, V, Matrix.of_apply, forall_mem_union]
    split_ifs <;> simp_all
  exact hUV ▸ (Matrix.rank_mul_le_left U V).trans ((Matrix.rank_le_card_width U).trans_eq
    (Fintype.card_coe E))

/-- Points vanishing on `I ∪ J` of weight `|ι| - a` occur only when `I = J` and `x` is the
indicator of `Iᶜ`. -/
private theorem zeroSum_and_weight_eq_iff {a : ℕ} (I J : {I : Finset ι // #I = a}) (x : ι → Bool) :
    ((∀ i ∈ I.val ∪ J.val, x i = false) ∧ weight x = Fintype.card ι - a) ↔
      I = J ∧ x = fun i => decide (i ∉ I.val) := by
  refine ⟨fun ⟨hx, hw⟩ => ?_, fun ⟨hIJ, hx⟩ => ?_⟩
  · set S := univ.filter fun i => x i = false
    have hS : #S = a := by
      have : #S = Fintype.card ι - weight x := card_filter_eq_false_eq_card_sub_weight x
      have := weight_le x
      have : a ≤ Fintype.card ι := I.property ▸ card_le_univ I.val
      omega
    have hI : I.val = S := eq_of_subset_of_card_le
      (fun _ hi => mem_filter.mpr ⟨mem_univ _, hx _ (mem_union_left _ hi)⟩) (hS ▸ I.property.ge)
    have hJ : J.val = S := eq_of_subset_of_card_le
      (fun _ hi => mem_filter.mpr ⟨mem_univ _, hx _ (mem_union_right _ hi)⟩) (hS ▸ J.property.ge)
    refine ⟨Subtype.ext (hI.trans hJ.symm), funext fun i => ?_⟩
    rw [hI]
    cases hxi : x i <;> simp [S, hxi]
  · subst hIJ hx
    exact ⟨fun _ hi => by simpa using hi, by
      rw [show weight (fun i => decide (i ∉ I.val)) = #I.valᶜ from
        congrArg Finset.card (Finset.ext fun _ => by simp), card_compl, I.property]⟩

/-- Any function vanishing off weight `|ι| - a` has diagonal signed zero-sum matrix. -/
private theorem zeroSumMatrixMod_eq_diagonal_of_weight {p a : ℕ} {h : (ι → Bool) → ZMod p}
    (hh : ∀ x, weight x ≠ Fintype.card ι - a → h x = 0) :
    zeroSumMatrixMod p a h =
      Matrix.diagonal fun I =>
        (-1 : ZMod p) ^ (Fintype.card ι - a) * h (fun i => decide (i ∉ I.val)) := by
  ext I J
  rw [zeroSumMatrixMod_apply, Matrix.diagonal_apply]
  rcases eq_or_ne I J with rfl | hIJ
  · simp only [↓reduceIte]
    let xI : ι → Bool := fun i => decide (i ∉ I.val)
    have hxI := (zeroSum_and_weight_eq_iff I I xI).mpr ⟨rfl, rfl⟩
    rw [sum_eq_single_of_mem xI (mem_filter.mpr ⟨mem_univ _, hxI.1⟩) fun x hx hne => by
      rw [hh x fun hw => hne ((zeroSum_and_weight_eq_iff I I x).mp ⟨(mem_filter.mp hx).2, hw⟩).2,
        mul_zero], hxI.2]
  · simp only [hIJ, ↓reduceIte]
    exact sum_eq_zero fun x hx => by
      rw [hh x fun hw => hIJ ((zeroSum_and_weight_eq_iff I J x).mp ⟨(mem_filter.mp hx).2, hw⟩).1,
        mul_zero]

/-- **The signed identity witness**: the signed zero-sum matrix at level `a` of the indicator of
points of weight `|ι| - a` (exactly `a` zeros) is `(-1)^{|ι| - a} • 1`. -/
theorem zeroSumMatrixMod_decide_weight (p a : ℕ) :
    zeroSumMatrixMod (ι := ι) p a
        (fun x => bitVal (ZMod p) (decide (weight x = Fintype.card ι - a))) =
      (-1 : ZMod p) ^ (Fintype.card ι - a) • 1 := by
  rw [zeroSumMatrixMod_eq_diagonal_of_weight fun _ hx => by simp [hx], Matrix.smul_one_eq_diagonal]
  congr 1
  funext I
  rw [((zeroSum_and_weight_eq_iff I I _).mpr ⟨rfl, rfl⟩).2]
  simp

end MatrixMod

/-! ### The $\mathbb{F}_p$-rank test: largeness `≥ 1/2` and Smolensky usefulness -/

variable {n : ℕ}

/-- The $\mathbb{F}_p$-rank test at level `a`: `f : BooleanFunction n` passes when the rank
of `zeroSumMatrixMod p a (bitVal (ZMod p) ∘ f)` is at least `C(n, a) / 2`. -/
def rankTestMod (p : ℕ) [Fact p.Prime] (n a : ℕ) : Set (BooleanFunction n) :=
  {f | n.choose a ≤ 2 * (zeroSumMatrixMod p a fun x => bitVal (ZMod p) (f x)).rank}

/-- Membership in `rankTestMod`. -/
theorem mem_rankTestMod {p : ℕ} [Fact p.Prime] {a : ℕ} {f : BooleanFunction n} :
    f ∈ rankTestMod p n a ↔
      n.choose a ≤ 2 * (zeroSumMatrixMod p a fun x => bitVal (ZMod p) (f x)).rank := by
  exact Iff.rfl

private theorem rank_one_finsetLenMod (p : ℕ) [Fact p.Prime] (n a : ℕ) :
    (1 : Matrix {I : Finset (Fin n) // #I = a} {I : Finset (Fin n) // #I = a} (ZMod p)).rank =
      n.choose a := by
  rw [Matrix.rank_one, Fintype.card_finset_len, Fintype.card_fin]

/-- The indicator of points of weight `n - a` (exactly `a` zeros) passes `rankTestMod p n a` with
full rank `C(n, a)`. -/
theorem decide_weight_mem_rankTestMod (p : ℕ) [Fact p.Prime] (a : ℕ) :
    (fun x : BitString n => decide (weight x = n - a)) ∈ rankTestMod p n a := by
  set M := zeroSumMatrixMod p a fun x : BitString n => bitVal (ZMod p) (decide (weight x = n - a))
  have hsq : M * M = 1 := by
    rw [show M = (-1 : ZMod p) ^ (n - a) • 1 from by
      simpa using zeroSumMatrixMod_decide_weight (ι := Fin n) p a]
    simp [smul_smul, ← mul_pow]
  exact (rank_one_finsetLenMod p n a ▸ hsq ▸ Matrix.rank_mul_le_left M M).trans
    (Nat.le_mul_of_pos_left _ two_pos)

/-- Largeness of the $\mathbb{F}_p$-rank test for every prime `p`: at least half of all
`n`-bit Boolean functions pass `rankTestMod p n a`. -/
theorem two_pow_two_pow_le_two_mul_ncard_rankTestMod (p : ℕ) [Fact p.Prime] (n a : ℕ) :
    2 ^ 2 ^ n ≤ 2 * (rankTestMod p n a).ncard := by
  set g : BooleanFunction n := fun x => decide (weight x = n - a)
  set φ : BooleanFunction n → BooleanFunction n := fun f x => f x ^^ g x
  have hφ : Function.Involutive φ := fun _ => funext fun _ => by
    simp only [φ, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hcover (f : BooleanFunction n) : f ∈ rankTestMod p n a ∨ φ f ∈ rankTestMod p n a := by
    let D := zeroSumMatrixMod p a (fun x => bitVal (ZMod p) (f x)) -
      zeroSumMatrixMod p a (fun x => bitVal (ZMod p) (φ f x))
    have hD_sq : D * D = 1 := by
      rw [show D = zeroSumMatrixMod p a (fun x => bitVal (ZMod p) (f x) - bitVal (ZMod p) (φ f x))
          from (zeroSumMatrixMod_sub p a _ _).symm,
        zeroSumMatrixMod_eq_diagonal_of_weight fun x hx => by
          simp [φ, g, decide_eq_false (show weight x ≠ n - a by simpa using hx)],
        Fintype.card_fin, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext I
      have hgI : g (fun i => decide (i ∉ I.val)) = true :=
        decide_eq_true (by simpa using ((zeroSum_and_weight_eq_iff I I _).mpr ⟨rfl, rfl⟩).2)
      simp only [φ, hgI, Bool.xor_true]
      cases f (fun i => decide (i ∉ I.val)) <;> simp [← mul_pow]
    have := (rank_one_finsetLenMod p n a ▸ hD_sq ▸ Matrix.rank_mul_le_left D D).trans
      (Matrix.rank_sub_le (zeroSumMatrixMod p a fun x => bitVal (ZMod p) (f x))
        (zeroSumMatrixMod p a fun x => bitVal (ZMod p) (φ f x)))
    simp only [mem_rankTestMod]
    omega
  have hcard := (Set.ncard_le_ncard
    (show (Set.univ : Set (BooleanFunction n)) ⊆ rankTestMod p n a ∪ φ ⁻¹' rankTestMod p n a from
      fun f _ => hcover f) (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← hφ.image_eq_preimage_symm,
    Set.ncard_image_of_injective _ hφ.injective] at hcard
  omega

/-- Usefulness of `rankTestMod p` against constant-depth `MOD_p` circuits: via Smolensky
approximation over `ZMod p`, if a depth-`d` circuit computes `f` and
`((p - 1) * ℓ)^d + 2 * a < n`, then `rank(M(f)) * 2^ℓ ≤ C.size * 2^n`. -/
theorem rankMod_mul_two_pow_le_size {p : ℕ} [Fact p.Prime] {f : BooleanFunction n}
    {C : Circuit Unbounded.extSignature n 1}
    (hC : C.Computes (Unbounded.extInterpretation (modGate p)) (single f)) {ℓ a : ℕ} (hℓ : 1 ≤ ℓ)
    (hd : ((p - 1) * ℓ) ^ C.depth + 2 * a < n) :
    (zeroSumMatrixMod p a fun x => bitVal (ZMod p) (f x)).rank * 2 ^ ℓ ≤ C.size * 2 ^ n := by
  classical
  obtain ⟨Q, hQ, herr⟩ :=
    Cslib.Circuits.Boolean.Smolensky.exists_lowDegree_approx (R := ZMod p) (p := p) hℓ C
  simp only [show ∀ x, C.eval (Unbounded.extInterpretation (modGate p)) x 0 = f x from
    fun x => congrFun (hC x) 0] at herr
  have hsub := zeroSumMatrixMod_sub p a (fun x => bitVal (ZMod p) (f x)) Q
  rw [zeroSumMatrixMod_eq_zero_of_mem_lowDegree hQ (by rwa [Fintype.card_fin]), sub_zero] at hsub
  exact (Nat.mul_le_mul_right _ (hsub ▸ rank_zeroSumMatrixMod_le_card
    (E := univ.filter fun x => Q x ≠ bitVal (ZMod p) (f x)) fun x hx => by simp_all)).trans herr

/-- Arithmetic core of the Smolensky rank–size tradeoff at level `⌈n / 2⌉ - s`: from
`100 * s ^ 2 ≤ n + 1`, `C(n, ⌈n / 2⌉ - s) ≤ 2 * rk`, and `rk * 2 ^ ℓ ≤ M * 2 ^ n`, deduces
`2 * 2 ^ ℓ ≤ 5 * (n + 1) * M`. -/
theorem two_mul_two_pow_le_of_rank_bound {n s rk ℓ M : ℕ} (h : 100 * s ^ 2 ≤ n + 1)
    (hchoose : n.choose ((n + 1) / 2 - s) ≤ 2 * rk) (hrk : rk * 2 ^ ℓ ≤ M * 2 ^ n) :
    2 * 2 ^ ℓ ≤ 5 * (n + 1) * M := by
  have hb : 4 * 2 ^ n ≤ 5 * (n + 1) * n.choose ((n + 1) / 2 - s) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have hsum : 2 ^ n ≤ (n + 1) * n.choose (n / 2) :=
        Nat.sum_range_choose n ▸ (sum_le_sum fun k _ => Nat.choose_le_middle k n).trans_eq (by simp)
      rw [Nat.sub_zero, Nat.choose_symm_of_eq_add (show n = (n + 1) / 2 + n / 2 by omega),
        Nat.mul_assoc]
      omega
    · exact four_mul_two_pow_le_mul_choose_sub hs h
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * 2 ^ n)
  calc 2 * 2 ^ n * (2 * 2 ^ ℓ) = 4 * 2 ^ n * 2 ^ ℓ := by ring
    _ ≤ 5 * (n + 1) * (2 * rk) * 2 ^ ℓ :=
        Nat.mul_le_mul_right _ (hb.trans (Nat.mul_le_mul_left _ hchoose))
    _ = 2 * (5 * (n + 1)) * (rk * 2 ^ ℓ) := by ring
    _ ≤ 2 * (5 * (n + 1)) * (M * 2 ^ n) := Nat.mul_le_mul_left _ hrk
    _ = 2 * 2 ^ n * (5 * (n + 1) * M) := by ring

/-- Size–depth tradeoff for `rankTestMod p` at level `⌈n/2⌉ - s`. -/
theorem two_mul_two_pow_le_size_of_mem_rankTestMod {p : ℕ} [Fact p.Prime] {f : BooleanFunction n}
    {s : ℕ} (h : 100 * s ^ 2 ≤ n + 1) (hf : f ∈ rankTestMod p n ((n + 1) / 2 - s))
    {C : Circuit Unbounded.extSignature n 1}
    (hC : C.Computes (Unbounded.extInterpretation (modGate p)) (single f)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hd : ((p - 1) * ℓ) ^ C.depth + 2 ≤ 2 * s) : 2 * 2 ^ ℓ ≤ 5 * (n + 1) * C.size := by
  have hs2 : s ≤ s ^ 2 := Nat.le_self_pow two_ne_zero s
  exact two_mul_two_pow_le_of_rank_bound h (mem_rankTestMod.mp hf)
    (rankMod_mul_two_pow_le_size hC hℓ (by omega))

/-! ### The $\mathbb{F}_p$-rank property along the middle-slice level -/

/-- The $\mathbb{F}_p$-rank property along the middle-slice level `⌈n / 2⌉ - ⌊√(n + 1)⌋ / 10`. -/
def rankPropertyMod (p : ℕ) [Fact p.Prime] (n : ℕ) : Set (BooleanFunction n) :=
  rankTestMod p n ((n + 1) / 2 - Nat.sqrt (n + 1) / 10)

/-- On `n` inputs, `rankPropertyMod p` is `rankTestMod p` at level `⌈n / 2⌉ - ⌊√(n + 1)⌋ / 10`. -/
@[simp] theorem rankPropertyMod_apply (p : ℕ) [Fact p.Prime] (n : ℕ) :
    rankPropertyMod p n = rankTestMod p n ((n + 1) / 2 - Nat.sqrt (n + 1) / 10) := by
  rfl

/-- Middle-slice gap bounds for `g = ⌊√n⌋ / 10`: `100 * g ^ 2 ≤ n`, and `100 * k ^ 2 ≤ n`
implies `k ≤ g`. -/
theorem middleSliceGap_bounds {n k : ℕ} (h : 100 * k ^ 2 ≤ n) :
    100 * (Nat.sqrt n / 10) ^ 2 ≤ n ∧ k ≤ Nat.sqrt n / 10 := by
  refine ⟨?_, (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_⟩
  · calc 100 * (Nat.sqrt n / 10) ^ 2 = (10 * (Nat.sqrt n / 10)) ^ 2 := by ring
      _ ≤ Nat.sqrt n ^ 2 := Nat.pow_le_pow_left (Nat.mul_div_le _ 10) 2
      _ ≤ n := Nat.sqrt_le' n
  · rw [mul_comm]
    exact Nat.le_sqrt'.mpr (by linarith [show (10 * k) ^ 2 = 100 * k ^ 2 by ring])

/-- Size–depth tradeoff for `rankPropertyMod p` at level `⌈m / 2⌉ - ⌊√(m + 1)⌋ / 10`. -/
theorem two_mul_two_pow_le_size_of_mem_rankPropertyMod {p : ℕ} [Fact p.Prime] {m d ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 100 * (((p - 1) * ℓ) ^ d + 1) ^ 2 ≤ m + 1) {f : BooleanFunction m}
    (hf : f ∈ rankPropertyMod p m) {C : Circuit Unbounded.extSignature m 1}
    (hC : C.Computes (Unbounded.extInterpretation (modGate p)) (single f)) (hCd : C.depth ≤ d) :
    2 * 2 ^ ℓ ≤ 5 * (m + 1) * C.size := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨hsq, hgap⟩ := middleSliceGap_bounds hm
  have hdepth : ((p - 1) * ℓ) ^ C.depth ≤ ((p - 1) * ℓ) ^ d :=
    Nat.pow_le_pow_right (Nat.mul_pos (by omega) hℓ) hCd
  exact two_mul_two_pow_le_size_of_mem_rankTestMod hsq
    (rankPropertyMod_apply p m ▸ hf) hC hℓ (by omega)

/-- Exponent parameter for `rankLengthMod`. -/
private def rankExponentMod (p d x : ℕ) : ℕ :=
  Nat.log 2 x + 4 * d * (Nat.log 2 p + 2) + 8

/-- Explicit polylogarithmic input length `rankLengthMod p d x` at which `rankPropertyMod p`
rejects every constant-depth `MOD_p` circuit of depth `≤ d` and size `≤ 2^x`. -/
def rankLengthMod (p d x : ℕ) : ℕ :=
  100 * (((p - 1) * 2 ^ rankExponentMod p d x) ^ d + 1) ^ 2

private theorem rankLengthMod_beats_size {p : ℕ} [Fact p.Prime] (d x : ℕ) :
    5 * (rankLengthMod p d x + 1) * 2 ^ x < 2 * 2 ^ (2 ^ rankExponentMod p d x) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set e := rankExponentMod p d x
  set lp := Nat.log 2 p
  have h100 : rankLengthMod p d x + 1 ≤ 401 * 2 ^ (2 * d * (lp + 1 + e)) := by
    set w := ((p - 1) * 2 ^ e) ^ d
    have hw1 : 1 ≤ w := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (Nat.two_pow_pos e))
    have hp_le : p - 1 ≤ 2 ^ (lp + 1) :=
      (Nat.sub_le p 1).trans (Nat.lt_pow_succ_log_self (by norm_num) p).le
    have h2 : w ^ 2 ≤ 2 ^ (2 * d * (lp + 1 + e)) :=
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) d) 2).trans_eq
        (by rw [← pow_add, ← pow_mul, ← pow_mul,
          show (lp + 1 + e) * (d * 2) = 2 * d * (lp + 1 + e) by ring])
    change 100 * (w + 1) ^ 2 + 1 ≤ _
    nlinarith
  have hexp : 10 + 2 * d * (lp + 1 + e) + x ≤ 2 ^ e := by
    set g := Nat.log 2 x
    set a := 2 * d * (lp + 2)
    have he : e = g + 2 * a + 8 := by
      dsimp only [e, rankExponentMod, g, lp, a]
      ring
    have h2d : 2 * d + 1 ≤ 2 ^ a :=
      Nat.succ_le_of_lt ((Nat.le_mul_of_pos_right _ (by omega)).trans_lt Nat.lt_two_pow_self)
    have hlin : 10 + x + a + e ≤ 2 ^ (g + a + 8) := by
      have : x < 2 ^ (g + a + 1) := (Nat.lt_pow_succ_log_self (by norm_num) x).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      have : g + a + 1 < 2 ^ (g + a + 1) := Nat.lt_two_pow_self
      rw [show g + a + 8 = (g + a + 1) + 7 by omega, pow_add]
      omega
    have hdlp : 2 * d * (lp + 1) ≤ a := Nat.mul_le_mul_left (2 * d) (by omega)
    calc 10 + 2 * d * (lp + 1 + e) + x
        ≤ (2 * d + 1) * (10 + x + a + e) := by nlinarith
      _ ≤ 2 ^ a * 2 ^ (g + a + 8) := Nat.mul_le_mul h2d hlin
      _ = 2 ^ e := by rw [← pow_add, show a + (g + a + 8) = e by omega]
  calc 5 * (rankLengthMod p d x + 1) * 2 ^ x
      ≤ 5 * (401 * 2 ^ (2 * d * (lp + 1 + e))) * 2 ^ x := by gcongr
    _ < 2 ^ 11 * 2 ^ (2 * d * (lp + 1 + e)) * 2 ^ x := by
        rw [← mul_assoc, mul_assoc (5 * 401), mul_assoc (2 ^ 11)]
        exact Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ ≤ 2 * 2 ^ (2 ^ e) := by
        rw [← pow_add, ← pow_add, ← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Polylogarithmic length bound: for `x ≥ 1`, `rankLengthMod p d x + 1` is `O_{p, d}(x^{2d})`. -/
theorem rankLengthMod_add_one_le {p : ℕ} [Fact p.Prime] {d x : ℕ} (hx : 1 ≤ x) :
    rankLengthMod p d x + 1 ≤
      401 * ((p - 1) * 2 ^ (4 * d * (Nat.log 2 p + 2) + 8)) ^ (2 * d) * x ^ (2 * d) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  unfold rankLengthMod rankExponentMod
  set c := 4 * d * (Nat.log 2 p + 2) + 8
  set w := ((p - 1) * 2 ^ (Nat.log 2 x + c)) ^ d
  have hw : 1 ≤ w := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
  have hww : w * w ≤ (((p - 1) * 2 ^ c) * x) ^ (2 * d) := by
    rw [← sq, ← pow_mul, mul_comm d 2]
    refine Nat.pow_le_pow_left ?_ _
    rw [pow_add, show (p - 1) * (2 ^ Nat.log 2 x * 2 ^ c) = ((p - 1) * 2 ^ c) * 2 ^ Nat.log 2 x
      by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
  exact (show 100 * (w + 1) ^ 2 + 1 ≤ 401 * (w * w) by nlinarith).trans
    ((Nat.mul_le_mul_left _ hww).trans_eq (by rw [mul_pow, mul_assoc]))

/-- Explicit usefulness against constant-depth `MOD_p` circuits: at `rankLengthMod p d x`, no
circuit of depth `≤ d` and size `≤ 2^x` computes a function in `rankPropertyMod p`. -/
theorem notMem_rankPropertyMod_rankLengthMod_of_computes {p : ℕ} [Fact p.Prime] {d x : ℕ}
    {C : Circuit Unbounded.extSignature (rankLengthMod p d x) 1} (hCd : C.depth ≤ d)
    (hCs : C.size ≤ 2 ^ x) {f : BooleanFunction (rankLengthMod p d x)}
    (hC : C.Computes (Unbounded.extInterpretation (modGate p)) (single f)) :
    f ∉ rankPropertyMod p (rankLengthMod p d x) := by
  intro hf
  have := two_mul_two_pow_le_size_of_mem_rankPropertyMod Nat.one_le_two_pow
    (Nat.le_succ (rankLengthMod p d x)) hf hC hCd
  have := rankLengthMod_beats_size (p := p) d x
  have : 5 * (rankLengthMod p d x + 1) * C.size ≤ 5 * (rankLengthMod p d x + 1) * 2 ^ x := by gcongr
  omega

end Cslib.Circuits.Boolean.Smolensky
