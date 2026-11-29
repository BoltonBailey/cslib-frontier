/-
Copyright (c) 2026 Vincent Palma, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.Pigeonhole

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees

/-!
# Algebraic functional pigeonhole principle (`algFPHP`)

The algebraic functional pigeonhole system `algFPHP m n R` extends the common pigeonhole
constraints with pairwise functionality equations. This module characterizes its solutions and
Polynomial Calculus refutability for `m` pigeons and `n` holes, using the encoding of
[ImpagliazzoPudlakSgall1999].

## Main definitions

- `Cslib.Logic.PL.Algebraic.pigeonIndicator`: the Boolean indicator assignment of a map
  `Fin m → Fin n`.
- `Cslib.Logic.PL.Algebraic.boolSolutionEquivEmbedding`: equivalence between Boolean solutions of
  `algFPHP m n R` (over any nontrivial commutative ring) and embeddings `Fin m ↪ Fin n`.
- `Cslib.Logic.PL.Algebraic.commonZeroEquivEmbedding`: equivalence between arbitrary common zeros of
  `algFPHP m n R` (over any integral domain) and embeddings `Fin m ↪ Fin n`.

## Main results

- `Cslib.Logic.PL.Algebraic.exists_isBoolSolution_algFPHP_iff` and
  `Cslib.Logic.PL.Algebraic.exists_commonZero_algFPHP_iff`: satisfiability holds iff `m ≤ n`.
- `Cslib.Logic.PL.Algebraic.pc_refutableInDegree_algFPHP_zero`: when `n = 0 < m`, `1` is already
  a pigeon axiom, yielding an explicit degree-`0` Polynomial Calculus refutation.
- `Cslib.Logic.PL.Algebraic.exists_pc_refutableInDegree_algFPHP_iff`: over any field, `algFPHP m n`
  is refutable in Polynomial Calculus iff `n < m`.

## References

* [R. Impagliazzo, P. Pudlák, and J. Sgall, *Lower Bounds for the Polynomial Calculus and the
  Gröbner Basis Algorithm*][ImpagliazzoPudlakSgall1999]
-/

public section

namespace Cslib.Logic.PL.Algebraic

open MvPolynomial

/-- The Boolean assignment encoding `f : Fin m → Fin n`, mapping `(i, j)` to `true` iff
`j = f i`. -/
@[expose] def pigeonIndicator {m n : ℕ} (f : Fin m → Fin n) : Fin m × Fin n → Bool :=
  fun p => decide (p.2 = f p.1)

/-! ### Membership and structural properties -/

section Membership

variable {m n : ℕ} {R : Type*} [CommRing R]

/-- Every constraint of `algFPHPConstraints m n R` has total degree at most `2`. -/
theorem totalDegree_le_two_of_mem_algFPHPConstraints {p : MvPolynomial (Fin m × Fin n) R}
    (hp : p ∈ algFPHPConstraints m n R) : p.totalDegree ≤ 2 := by
  rcases mem_algFPHPConstraints.1 hp with ⟨i, rfl⟩ | ⟨i, j, j', _, rfl⟩ | ⟨i, i', j, _, rfl⟩
  · exact (totalDegree_algPHPPigeonPoly_le i).trans (by decide)
  · exact totalDegree_X_mul_X_le (i, j) (i, j')
  · exact totalDegree_X_mul_X_le (i, j) (i', j)

/-- Every axiom of `algFPHP m n R` has total degree at most `2`. -/
theorem totalDegree_le_two_of_mem_algFPHP {p : MvPolynomial (Fin m × Fin n) R}
    (hp : p ∈ algFPHP m n R) : p.totalDegree ≤ 2 := by
  rcases mem_algFPHP.1 hp with h | ⟨v, rfl⟩
  · exact totalDegree_le_two_of_mem_algFPHPConstraints h
  · exact totalDegree_boolAxiom_le v

/-- When `n = 0 < m`, `1` is directly an axiom of `algFPHP m 0 R`. -/
theorem one_mem_algFPHP_zero (hm : 0 < m) :
    (1 : MvPolynomial (Fin m × Fin 0) R) ∈ algFPHP m 0 R :=
  algPHP_sublist_algFPHP.subset <|
    algPHPPigeonPoly_zero (R := R) ⟨0, hm⟩ ▸ algPHPPigeonPoly_mem_algPHP ⟨0, hm⟩

end Membership

/-! ### Assignment semantics and common zeros -/

section Semantics

private theorem bitPoint_pigeonIndicator {m n : ℕ} (R : Type*) [CommRing R]
    (f : Fin m → Fin n) (i : Fin m) (j : Fin n) :
    Cslib.BitString.bitPoint (pigeonIndicator f) (i, j) = if j = f i then (1 : R) else 0 := by
  simp only [Cslib.BitString.bitPoint, pigeonIndicator, Cslib.BitString.bitVal]
  by_cases h : j = f i <;> simp [h]

private theorem bitPoint_pigeonIndicator_of_ne {m n : ℕ} (R : Type*) [CommRing R]
    {f : Fin m → Fin n} {i : Fin m} {j : Fin n} (h : j ≠ f i) :
    Cslib.BitString.bitPoint (pigeonIndicator f) (i, j) = (0 : R) := by
  simp only [bitPoint_pigeonIndicator, h, ↓reduceIte]

private theorem pigeonIndicator_eval_eq_zero {m n : ℕ} {R : Type*} [CommRing R]
    {f : Fin m → Fin n} (hf : Function.Injective f) {p : MvPolynomial (Fin m × Fin n) R}
    (hp : p ∈ algFPHP m n R) :
    eval (Cslib.BitString.bitPoint (pigeonIndicator f)) p = 0 := by
  rcases mem_algFPHP.1 hp with h | ⟨v, rfl⟩
  · rcases mem_algFPHPConstraints.1 h with ⟨i, rfl⟩ | ⟨i, j, j', hjj', rfl⟩ |
        ⟨i, i', j, hii', rfl⟩
    · simp [algPHPPigeonPoly, bitPoint_pigeonIndicator, Finset.sum_ite_eq']
    · simp only [map_mul, eval_X]
      by_cases hj : j = f i
      · rw [bitPoint_pigeonIndicator_of_ne R (fun e => hjj'.ne (hj.trans e.symm)), mul_zero]
      · rw [bitPoint_pigeonIndicator_of_ne R hj, zero_mul]
    · simp only [map_mul, eval_X]
      by_cases hi : j = f i
      · rw [bitPoint_pigeonIndicator_of_ne R (fun e => hii'.ne (hf (hi.symm.trans e))), mul_zero]
      · rw [bitPoint_pigeonIndicator_of_ne R hi, zero_mul]
  · exact eval_boolAxiom _ v

private theorem exists_injective_eq_bitPoint {m n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {a : Fin m × Fin n → R} (ha_bin : ∀ v, a v = 0 ∨ a v = 1)
    (ha : ∀ p ∈ algFPHP m n R, eval a p = 0) :
    ∃ f : Fin m → Fin n, Function.Injective f ∧
      a = Cslib.BitString.bitPoint (pigeonIndicator f) := by
  have hfunc (i : Fin m) {j j' : Fin n} (hne : j ≠ j') (h1 : a (i, j) = 1) : a (i, j') = 0 := by
    simpa [h1] using ha _ (algPHPFunctionalityAxiom_mem_algFPHP i hne)
  have hex (i : Fin m) : ∃ j : Fin n, a (i, j) = 1 := by
    by_contra! hnone
    have hp := ha _ (algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP i))
    simp [algPHPPigeonPoly, fun j => (ha_bin (i, j)).resolve_right (hnone j)] at hp
  choose f hf1 using hex
  refine ⟨f, fun i i' hii' => by_contra fun hne => ?_, funext fun ⟨i, j⟩ => ?_⟩
  · have hmul : a (i, f i) * a (i', f i) = 0 := by
      simpa using ha _ (algPHP_sublist_algFPHP.subset (algPHPHoleAxiom_mem_algPHP hne (f i)))
    rw [hf1 i, hii', hf1 i', one_mul] at hmul
    exact one_ne_zero hmul
  · rw [bitPoint_pigeonIndicator]
    split_ifs with h
    · exact h ▸ hf1 i
    · exact hfunc i (Ne.symm h) (hf1 i)

private theorem pigeonIndicator_eq_of_bitPoint_eq {m n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {f g : Fin m → Fin n}
    (h : Cslib.BitString.bitPoint (pigeonIndicator f) =
      (Cslib.BitString.bitPoint (pigeonIndicator g) : Fin m × Fin n → R)) :
    f = g := by
  funext i
  have hfi := congrFun h (i, f i)
  by_cases hfg : f i = g i
  · exact hfg
  · simp [Cslib.BitString.bitPoint, pigeonIndicator, hfg] at hfi

private theorem pigeonIndicator_injective {m n : ℕ} :
    Function.Injective (pigeonIndicator : (Fin m → Fin n) → Fin m × Fin n → Bool) := by
  intro f g h
  funext i
  have hfi := congrFun h (i, f i)
  simp only [pigeonIndicator, decide_true] at hfi
  exact of_decide_eq_true hfi.symm

/-- Over any commutative ring, an injective map `f : Fin m → Fin n` yields a Boolean solution of
`algFPHP m n R`. -/
theorem isBoolSolution_algFPHP_pigeonIndicator {m n : ℕ} {R : Type*} [CommRing R]
    {f : Fin m → Fin n} (hf : Function.Injective f) :
    IsBoolSolution (algFPHP m n R) (pigeonIndicator f) :=
  fun _ hp => pigeonIndicator_eval_eq_zero hf hp

/-- Over any nontrivial commutative ring, `pigeonIndicator f` is a Boolean solution of
`algFPHP m n R` iff `f` is injective. -/
theorem isBoolSolution_algFPHP_pigeonIndicator_iff {m n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (f : Fin m → Fin n) :
    IsBoolSolution (algFPHP m n R) (pigeonIndicator f) ↔ Function.Injective f := by
  refine ⟨fun h => ?_, isBoolSolution_algFPHP_pigeonIndicator⟩
  intro i i' hii'
  by_contra hne
  have hp := h _ (algPHP_sublist_algFPHP.subset (algPHPHoleAxiom_mem_algPHP hne (f i)))
  simp only [map_mul, eval_X, Cslib.BitString.bitPoint, pigeonIndicator, decide_true,
    Cslib.BitString.bitVal_true, hii', one_mul] at hp
  exact one_ne_zero hp

/-- Over any nontrivial commutative ring, a Boolean assignment satisfies `algFPHP m n R` iff it is
`pigeonIndicator f` for some injective `f : Fin m → Fin n`. -/
theorem isBoolSolution_algFPHP_iff {m n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (x : Fin m × Fin n → Bool) :
    IsBoolSolution (algFPHP m n R) x ↔
      ∃ f : Fin m → Fin n, Function.Injective f ∧ x = pigeonIndicator f := by
  refine ⟨fun hx => ?_, fun ⟨_, hf, hx⟩ => hx ▸ isBoolSolution_algFPHP_pigeonIndicator hf⟩
  rcases exists_injective_eq_bitPoint
      (fun v => by cases hxv : x v <;> simp [Cslib.BitString.bitPoint, hxv]) hx with ⟨f, hf, hpt⟩
  refine ⟨f, hf, funext fun v => ?_⟩
  have hv := congrFun hpt v
  cases hxv : x v <;> cases hfv : pigeonIndicator f v <;> simp_all [Cslib.BitString.bitPoint]

/-- Equivalence between Boolean solutions of `algFPHP m n R` and embeddings `Fin m ↪ Fin n`,
over any nontrivial commutative ring `R`. -/
noncomputable def boolSolutionEquivEmbedding (m n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    {x : Fin m × Fin n → Bool // IsBoolSolution (algFPHP m n R) x} ≃ (Fin m ↪ Fin n) where
  toFun s :=
    let hex := (isBoolSolution_algFPHP_iff s.val).1 s.property
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  invFun e := ⟨pigeonIndicator e, isBoolSolution_algFPHP_pigeonIndicator e.injective⟩
  left_inv := by
    rintro ⟨x, hx⟩
    ext v
    have hspec := (isBoolSolution_algFPHP_iff (R := R) x).1 hx
    exact congrFun (Classical.choose_spec hspec).2.symm v
  right_inv e := by
    refine DFunLike.ext _ _ fun i => ?_
    have hspec := Classical.choose_spec
      ((isBoolSolution_algFPHP_iff (R := R) (pigeonIndicator e)).1
        (isBoolSolution_algFPHP_pigeonIndicator e.injective))
    exact congrFun (pigeonIndicator_injective hspec.2.symm) i

/-- The embedding assigned by `boolSolutionEquivEmbedding` represents the Boolean solution. -/
theorem pigeonIndicator_boolSolutionEquivEmbedding {m n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (s : {x : Fin m × Fin n → Bool // IsBoolSolution (algFPHP m n R) x}) :
    pigeonIndicator (boolSolutionEquivEmbedding m n R s) = s.val :=
  (Classical.choose_spec ((isBoolSolution_algFPHP_iff (R := R) s.val).1 s.property)).2.symm

/-- `boolSolutionEquivEmbedding`'s inverse sends an embedding `e` to `pigeonIndicator e`. -/
theorem boolSolutionEquivEmbedding_symm_val {m n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (e : Fin m ↪ Fin n) :
    Subtype.val ((boolSolutionEquivEmbedding m n R).symm e) = pigeonIndicator e := by
  rfl

/-- `algFPHP m n R` has a Boolean solution iff `m ≤ n`, over any nontrivial commutative ring. -/
theorem exists_isBoolSolution_algFPHP_iff {m n : ℕ} {R : Type*} [CommRing R] [Nontrivial R] :
    (∃ x : Fin m × Fin n → Bool, IsBoolSolution (algFPHP m n R) x) ↔ m ≤ n := by
  refine ⟨fun ⟨x, hx⟩ => ?_, fun hmn =>
    ⟨pigeonIndicator (Fin.castLE hmn),
      isBoolSolution_algFPHP_pigeonIndicator (Fin.castLE_injective hmn)⟩⟩
  rcases (isBoolSolution_algFPHP_iff (R := R) x).1 hx with ⟨f, hf, _⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- Over any integral domain, an arbitrary assignment `a : Fin m × Fin n → R` is a common zero of
`algFPHP m n R` iff it equals `bitPoint (pigeonIndicator f)` for some injective `f : Fin m → Fin n`.
-/
theorem eval_algFPHP_eq_zero_iff {m n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (a : Fin m × Fin n → R) :
    (∀ p ∈ algFPHP m n R, eval a p = 0) ↔
      ∃ f : Fin m → Fin n, Function.Injective f ∧
        a = Cslib.BitString.bitPoint (pigeonIndicator f) := by
  refine ⟨fun ha => exists_injective_eq_bitPoint (fun v => ?_) ha,
    fun ⟨_, hf, ha⟩ _ hp => ha ▸ pigeonIndicator_eval_eq_zero hf hp⟩
  have hv := ha _ (algPHP_sublist_algFPHP.subset (boolAxiom_mem_algPHP v))
  simp only [boolAxiom, map_sub, map_pow, eval_X] at hv
  have hmul : a v * (a v - 1) = 0 :=
    calc a v * (a v - 1) = a v ^ 2 - a v := by ring
      _ = 0 := hv
  exact (mul_eq_zero.1 hmul).imp_right sub_eq_zero.1

/-- Equivalence between arbitrary common zeros of `algFPHP m n R` and embeddings `Fin m ↪ Fin n`,
over any integral domain `R`. -/
noncomputable def commonZeroEquivEmbedding (m n : ℕ) (R : Type*) [CommRing R] [IsDomain R] :
    {a : Fin m × Fin n → R // ∀ p ∈ algFPHP m n R, eval a p = 0} ≃ (Fin m ↪ Fin n) where
  toFun s :=
    let hex := (eval_algFPHP_eq_zero_iff s.val).1 s.property
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  invFun e :=
    ⟨Cslib.BitString.bitPoint (pigeonIndicator e),
      fun _ hp => pigeonIndicator_eval_eq_zero e.injective hp⟩
  left_inv := by
    rintro ⟨a, ha⟩
    ext v
    have hspec := (eval_algFPHP_eq_zero_iff a).1 ha
    exact congrFun (Classical.choose_spec hspec).2.symm v
  right_inv e := by
    refine DFunLike.ext _ _ fun i => ?_
    have hspec := Classical.choose_spec
      ((eval_algFPHP_eq_zero_iff (Cslib.BitString.bitPoint (pigeonIndicator e) :
        Fin m × Fin n → R)).1 (fun _ hp => pigeonIndicator_eval_eq_zero e.injective hp))
    exact congrFun (pigeonIndicator_eq_of_bitPoint_eq (R := R) hspec.2.symm) i

/-- The embedding assigned by `commonZeroEquivEmbedding` represents the common zero. -/
theorem bitPoint_commonZeroEquivEmbedding {m n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (s : {a : Fin m × Fin n → R // ∀ p ∈ algFPHP m n R, eval a p = 0}) :
    Cslib.BitString.bitPoint (pigeonIndicator (commonZeroEquivEmbedding m n R s)) = s.val :=
  (Classical.choose_spec ((eval_algFPHP_eq_zero_iff (R := R) s.val).1 s.property)).2.symm

/-- `commonZeroEquivEmbedding`'s inverse sends an embedding `e` to its `0`/`1` indicator. -/
theorem commonZeroEquivEmbedding_symm_val {m n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (e : Fin m ↪ Fin n) :
    Subtype.val ((commonZeroEquivEmbedding m n R).symm e) =
      Cslib.BitString.bitPoint (pigeonIndicator e) := by
  rfl

/-- `algFPHP m n R` has a common zero in an integral domain `R` iff `m ≤ n`. -/
theorem exists_commonZero_algFPHP_iff {m n : ℕ} {R : Type*} [CommRing R] [IsDomain R] :
    (∃ a : Fin m × Fin n → R, ∀ p ∈ algFPHP m n R, eval a p = 0) ↔ m ≤ n := by
  refine ⟨fun ⟨a, ha⟩ => ?_, fun hmn =>
    ⟨Cslib.BitString.bitPoint (pigeonIndicator (Fin.castLE hmn)),
      fun _ hp => pigeonIndicator_eval_eq_zero (Fin.castLE_injective hmn) hp⟩⟩
  rcases (eval_algFPHP_eq_zero_iff (R := R) a).1 ha with ⟨f, hf, _⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

end Semantics

/-! ### Polynomial Calculus refutability -/

section PC

/-- For `n = 0 < m`, `algFPHP m 0 R` has an explicit degree-`0` Polynomial Calculus refutation
because pigeon `0`'s axiom is `1`. -/
theorem pc_refutableInDegree_algFPHP_zero {m : ℕ} (hm : 0 < m) (R : Type*) [CommRing R] :
    PC.RefutableInDegree (algFPHP m 0 R) 0 :=
  ⟨[1], PC.IsProof.mem PC.IsProof.nil (one_mem_algFPHP_zero hm), by simp,
    by simp [PC.degree_cons, PC.degree_nil]⟩

/-- Soundness: when `m ≤ n`, `algFPHP m n R` has no Polynomial Calculus refutation of any degree
over any nontrivial commutative ring `R`. -/
theorem not_pc_refutableInDegree_algFPHP {m n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (h : m ≤ n) (d : ℕ) : ¬ PC.RefutableInDegree (algFPHP m n R) d := fun href => by
  rcases (exists_isBoolSolution_algFPHP_iff (R := R)).2 h with ⟨x, hx⟩
  rw [algFPHP_eq_append_boolAxioms] at href
  exact href.not_isBoolSolution x ((isBoolSolution_algFPHP_iff_constraints x).1 hx)

/-- Completeness over fields: when `n < m`, `algFPHP m n K` has a Polynomial Calculus refutation
of degree at most `m * n + 2`. -/
theorem pc_refutableInDegree_algFPHP_of_lt {m n : ℕ} {K : Type*} [Field K] (h : n < m) :
    PC.RefutableInDegree (algFPHP m n K) (m * n + 2) := by
  have hcard : m * n + 2 = Fintype.card (Fin m × Fin n) + 2 := by simp
  rw [algFPHP_eq_append_boolAxioms, hcard]
  exact (PC.refutableInDegree_iff (D := 2)
    fun _ hf => totalDegree_le_two_of_mem_algFPHPConstraints hf).2 fun x hx =>
      h.not_ge (exists_isBoolSolution_algFPHP_iff.1
        ⟨x, (isBoolSolution_algFPHP_iff_constraints x).2 hx⟩)

/-- Over any field, `algFPHP m n K` is refutable in Polynomial Calculus iff `n < m`. -/
theorem exists_pc_refutableInDegree_algFPHP_iff {m n : ℕ} {K : Type*} [Field K] :
    (∃ d, PC.RefutableInDegree (algFPHP m n K) d) ↔ n < m :=
  ⟨fun ⟨d, hd⟩ => lt_of_not_ge fun h => not_pc_refutableInDegree_algFPHP (R := K) h d hd,
   fun h => ⟨m * n + 2, pc_refutableInDegree_algFPHP_of_lt h⟩⟩

end PC

end Cslib.Logic.PL.Algebraic
