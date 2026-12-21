/-
Copyright (c) 2026 Vincent Palma, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.Pigeonhole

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
  rcases mem_algFPHPConstraints.1 hp with ⟨i, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact (totalDegree_algPHPPigeonPoly_le i).trans (by decide)
  all_goals exact totalDegree_X_mul_X_le _ _

/-- Every axiom of `algFPHP m n R` has total degree at most `2`. -/
theorem totalDegree_le_two_of_mem_algFPHP {p : MvPolynomial (Fin m × Fin n) R}
    (hp : p ∈ algFPHP m n R) : p.totalDegree ≤ 2 :=
  (mem_algFPHP.1 hp).elim totalDegree_le_two_of_mem_algFPHPConstraints fun ⟨v, h⟩ =>
    h ▸ totalDegree_boolAxiom_le v

/-- When `n = 0 < m`, `1` is directly an axiom of `algFPHP m 0 R`. -/
theorem one_mem_algFPHP_zero (hm : 0 < m) :
    (1 : MvPolynomial (Fin m × Fin 0) R) ∈ algFPHP m 0 R :=
  algPHP_sublist_algFPHP.subset <|
    algPHPPigeonPoly_zero (R := R) ⟨0, hm⟩ ▸ algPHPPigeonPoly_mem_algPHP ⟨0, hm⟩

end Membership

/-! ### Assignment semantics and common zeros -/

section Semantics

open Cslib.BitString

private theorem bitPoint_pigeonIndicator {m n : ℕ} (R : Type*) [CommRing R]
    (f : Fin m → Fin n) (i : Fin m) (j : Fin n) :
    bitPoint (pigeonIndicator f) (i, j) = if j = f i then (1 : R) else 0 := by
  simp [bitPoint, pigeonIndicator, bitVal]

private theorem bitPoint_injective {V R : Type*} [CommRing R] [Nontrivial R] :
    Function.Injective (bitPoint : (V → Bool) → V → R) := fun x y h => funext fun v => by
  have := congrFun h v
  cases hx : x v <;> cases hy : y v <;> simp_all [bitPoint]

private theorem injective_of_eval_algFPHP {m n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {a : Fin m × Fin n → R} (ha : ∀ p ∈ algFPHP m n R, eval a p = 0)
    {f : Fin m → Fin n} (hf1 : ∀ i, a (i, f i) = 1) : Function.Injective f :=
  fun i i' hii' => by_contra fun hne => one_ne_zero (α := R) <| by
    simpa [hf1 i, show a (i', f i) = 1 from hii' ▸ hf1 i'] using
      ha _ (algPHP_sublist_algFPHP.subset (algPHPHoleAxiom_mem_algPHP hne (f i)))

private theorem pigeonIndicator_eval_eq_zero {m n : ℕ} {R : Type*} [CommRing R]
    {f : Fin m → Fin n} (hf : Function.Injective f) {p : MvPolynomial (Fin m × Fin n) R}
    (hp : p ∈ algFPHP m n R) :
    eval (bitPoint (pigeonIndicator f)) p = 0 := by
  rcases mem_algFPHP.1 hp with h | ⟨v, rfl⟩
  · rcases mem_algFPHPConstraints.1 h with ⟨i, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
      simp only [algPHPPigeonPoly, eval_sumEqOnePoly, map_mul, eval_X, bitPoint_pigeonIndicator,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self] <;> grind [hf.eq_iff]
  · exact eval_boolAxiom _ v

private theorem exists_injective_eq_bitPoint {m n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {a : Fin m × Fin n → R} (ha_bin : ∀ v, a v = 0 ∨ a v = 1)
    (ha : ∀ p ∈ algFPHP m n R, eval a p = 0) :
    ∃ f : Fin m → Fin n, Function.Injective f ∧ a = bitPoint (pigeonIndicator f) := by
  choose f hf1 using fun i : Fin m => by_contra fun h : ¬ ∃ j : Fin n, a (i, j) = 1 => by
    simpa [algPHPPigeonPoly, fun j => (ha_bin (i, j)).resolve_right fun hj => h ⟨j, hj⟩] using
      ha _ (algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP i))
  exact ⟨f, injective_of_eval_algFPHP ha hf1, funext fun ⟨i, j⟩ => by
    by_cases h : j = f i
    · simp [bitPoint_pigeonIndicator, h, hf1 i]
    · simpa [bitPoint_pigeonIndicator, h, hf1 i] using
        ha _ (algPHPFunctionalityAxiom_mem_algFPHP i (Ne.symm h))⟩

private theorem pigeonIndicator_injective {m n : ℕ} :
    Function.Injective (pigeonIndicator : (Fin m → Fin n) → Fin m × Fin n → Bool) :=
  fun f g h => funext fun i => of_decide_eq_true
    (show decide (f i = g i) = true by simpa [pigeonIndicator] using (congrFun h (i, f i)).symm)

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
    IsBoolSolution (algFPHP m n R) (pigeonIndicator f) ↔ Function.Injective f :=
  ⟨fun h => injective_of_eval_algFPHP h fun i => by simp [bitPoint_pigeonIndicator],
   isBoolSolution_algFPHP_pigeonIndicator⟩

/-- Over any nontrivial commutative ring, a Boolean assignment satisfies `algFPHP m n R` iff it is
`pigeonIndicator f` for some injective `f : Fin m → Fin n`. -/
theorem isBoolSolution_algFPHP_iff {m n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (x : Fin m × Fin n → Bool) :
    IsBoolSolution (algFPHP m n R) x ↔
      ∃ f : Fin m → Fin n, Function.Injective f ∧ x = pigeonIndicator f :=
  ⟨fun h => (exists_injective_eq_bitPoint (fun v => by cases e : x v <;> simp [bitPoint, e]) h).imp
      fun _ ⟨hf, hpt⟩ => ⟨hf, bitPoint_injective hpt⟩,
   fun ⟨_, hf, hx⟩ => hx ▸ isBoolSolution_algFPHP_pigeonIndicator hf⟩

/-- Equivalence between Boolean solutions of `algFPHP m n R` and embeddings `Fin m ↪ Fin n`,
over any nontrivial commutative ring `R`. -/
noncomputable def boolSolutionEquivEmbedding (m n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    {x : Fin m × Fin n → Bool // IsBoolSolution (algFPHP m n R) x} ≃ (Fin m ↪ Fin n) where
  toFun s :=
    let hex := (isBoolSolution_algFPHP_iff s.val).1 s.property
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  invFun e := ⟨pigeonIndicator e, isBoolSolution_algFPHP_pigeonIndicator e.injective⟩
  left_inv s := Subtype.ext
    (Classical.choose_spec ((isBoolSolution_algFPHP_iff (R := R) s.val).1 s.property)).2.symm
  right_inv e := DFunLike.ext' <| pigeonIndicator_injective
    (Classical.choose_spec ((isBoolSolution_algFPHP_iff (R := R) (pigeonIndicator e)).1
      (isBoolSolution_algFPHP_pigeonIndicator e.injective))).2.symm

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

private theorem exists_iff_le_of_equiv_embedding {α : Type*} {P : α → Prop} {m n : ℕ}
    (e : {x : α // P x} ≃ (Fin m ↪ Fin n)) : (∃ x, P x) ↔ m ≤ n :=
  ⟨fun ⟨x, h⟩ => Fintype.card_fin m ▸ Fintype.card_fin n ▸ Fintype.card_le_of_embedding (e ⟨x, h⟩),
   fun hmn => ⟨_, (e.symm ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩).property⟩⟩

/-- `algFPHP m n R` has a Boolean solution iff `m ≤ n`, over any nontrivial commutative ring. -/
theorem exists_isBoolSolution_algFPHP_iff {m n : ℕ} {R : Type*} [CommRing R] [Nontrivial R] :
    (∃ x : Fin m × Fin n → Bool, IsBoolSolution (algFPHP m n R) x) ↔ m ≤ n :=
  exists_iff_le_of_equiv_embedding (boolSolutionEquivEmbedding m n R)

/-- Over any integral domain, an arbitrary assignment `a : Fin m × Fin n → R` is a common zero of
`algFPHP m n R` iff it equals `bitPoint (pigeonIndicator f)` for some injective `f : Fin m → Fin n`.
-/
theorem eval_algFPHP_eq_zero_iff {m n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (a : Fin m × Fin n → R) :
    (∀ p ∈ algFPHP m n R, eval a p = 0) ↔
      ∃ f : Fin m → Fin n, Function.Injective f ∧
        a = Cslib.BitString.bitPoint (pigeonIndicator f) :=
  ⟨fun ha => exists_injective_eq_bitPoint (fun v =>
    (mul_eq_zero.1 <| by
      simpa [boolAxiom, mul_sub, sq] using
        ha _ (algPHP_sublist_algFPHP.subset (boolAxiom_mem_algPHP v))).imp_right sub_eq_zero.1) ha,
   fun ⟨_, hf, ha⟩ _ hp => ha ▸ pigeonIndicator_eval_eq_zero hf hp⟩

/-- Equivalence between arbitrary common zeros of `algFPHP m n R` and embeddings `Fin m ↪ Fin n`,
over any integral domain `R`. -/
noncomputable def commonZeroEquivEmbedding (m n : ℕ) (R : Type*) [CommRing R] [IsDomain R] :
    {a : Fin m × Fin n → R // ∀ p ∈ algFPHP m n R, eval a p = 0} ≃ (Fin m ↪ Fin n) where
  toFun s :=
    let hex := (eval_algFPHP_eq_zero_iff s.val).1 s.property
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  invFun e :=
    ⟨bitPoint (pigeonIndicator e), fun _ hp => pigeonIndicator_eval_eq_zero e.injective hp⟩
  left_inv s := Subtype.ext
    (Classical.choose_spec ((eval_algFPHP_eq_zero_iff s.val).1 s.property)).2.symm
  right_inv e := DFunLike.ext' <| pigeonIndicator_injective <| bitPoint_injective (R := R)
    (Classical.choose_spec ((eval_algFPHP_eq_zero_iff
      (bitPoint (pigeonIndicator e) : Fin m × Fin n → R)).1
      (fun _ hp => pigeonIndicator_eval_eq_zero e.injective hp))).2.symm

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
    (∃ a : Fin m × Fin n → R, ∀ p ∈ algFPHP m n R, eval a p = 0) ↔ m ≤ n :=
  exists_iff_le_of_equiv_embedding (commonZeroEquivEmbedding m n R)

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
    (h : m ≤ n) (d : ℕ) : ¬ PC.RefutableInDegree (algFPHP m n R) d := fun href =>
  let ⟨x, hx⟩ := (exists_isBoolSolution_algFPHP_iff (R := R)).2 h
  (algFPHP_eq_append_boolAxioms (R := R) ▸ href).not_isBoolSolution x
    ((isBoolSolution_algFPHP_iff_constraints x).1 hx)

/-- Completeness over fields: when `n < m`, `algFPHP m n K` has a Polynomial Calculus refutation
of degree at most `m * n + 2`. -/
theorem pc_refutableInDegree_algFPHP_of_lt {m n : ℕ} {K : Type*} [Field K] (h : n < m) :
    PC.RefutableInDegree (algFPHP m n K) (m * n + 2) := by
  simpa only [algFPHP_eq_append_boolAxioms, Fintype.card_prod, Fintype.card_fin] using
    (PC.refutableInDegree_iff (D := 2) fun _ => totalDegree_le_two_of_mem_algFPHPConstraints).2
      fun x hx => h.not_ge ((exists_isBoolSolution_algFPHP_iff (R := K)).1
        ⟨x, (isBoolSolution_algFPHP_iff_constraints x).2 hx⟩)

/-- Over any field, `algFPHP m n K` is refutable in Polynomial Calculus iff `n < m`. -/
theorem exists_pc_refutableInDegree_algFPHP_iff {m n : ℕ} {K : Type*} [Field K] :
    (∃ d, PC.RefutableInDegree (algFPHP m n K) d) ↔ n < m :=
  ⟨fun ⟨d, hd⟩ => lt_of_not_ge fun h => not_pc_refutableInDegree_algFPHP (R := K) h d hd,
   fun h => ⟨m * n + 2, pc_refutableInDegree_algFPHP_of_lt h⟩⟩

end PC

end Cslib.Logic.PL.Algebraic
