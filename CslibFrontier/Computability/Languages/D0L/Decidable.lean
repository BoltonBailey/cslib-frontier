/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.LSystem.Basic
public import Mathlib.Computability.RE

import CslibFrontier.Computability.Languages.D0L.Algebraic
import CslibFrontier.Foundations.Computability.ComputablePred
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

/-!
# Decidability of the D0L sequence equivalence problem

This module proves that the **D0L sequence equivalence problem** — deciding whether two D0L
systems over a shared finite alphabet (with erasing rules permitted) generate the exact same
sequence of words at every iterate — is **decidable** [CulikFris1977];
[KariRozenbergSalomaa1997, Section 4.2].

Following Honkala's Hilbert-basis approach [Honkala2000],
`CslibFrontier.Computability.Languages.D0L.Algebraic` characterizes sequence equivalence of two
systems over `Fin k` by the existence of an iterate `N` such that the sequences agree up to `N`
and every entry of the symbolic `2 × 2` difference matrix `diffMat G₁ G₂ (N + 1)` belongs to the
ideal `diffIdeal G₁ G₂ N` in `MvPolynomial (Fin (8 * k)) ℤ`. Here we realize that
characterization concretely via finite integer-polynomial linear combination certificates:

1. **Primitive-recursive certificate and divergence checkers (`rawCheckCert`, `rawCheckDiverge`):**
   Polynomials are represented as finite lists of signed monomials `Bool × List ℕ` (sign bit and
   variable-index list), and `2 × 2` polynomial matrices as functions `Fin 2 → Fin 2 → RawPoly`.
   Semantic equality to zero in `MvPolynomial (Fin (8 * k)) ℤ` is checked by comparing positive
   and negative multiplicities of each normalized exponent vector.
2. **Formal computability (`ComputablePred`):**
   Both equivalence (existence of a valid certificate) and non-equivalence (existence of a
   divergent iterate `n`) are recursively enumerable (`REPred`), so Post's theorem
   (`ComputablePred.computable_iff_re_compl_re'`) yields `ComputablePred` uniformly across all
   finite alphabet sizes (`computablePred_d0lSeqEquiv`) and for every fixed finite alphabet
   `Fin k` (`computablePred_seqEquiv_fin`). Minimal public `Primrec`/`Computable` interfaces
   (`D0LSeqEquivProblem.primrec_iff`, `D0LSeqEquivProblem.computable_iff`,
   `D0LSystem.primrec_fin_iff`, `D0LSystem.computable_fin_iff`) allow downstream modules to prove
   computability of reductions into and out of `D0LSeqEquivProblem` and `D0LSystem (Fin k)` without
   exposing internal table encodings.
3. **Computable decision procedure and `Decidable` instance:**
   Dovetailing step-by-step divergence checks with certificate enumeration via `Nat.find` gives a
   computable Boolean decision procedure `D0LSeqEquivProblem.decide`, lifted via
   `Fintype.truncEquivFin` and `Trunc.lift` to any finite alphabet `[Fintype α] [DecidableEq α]`
   (`D0LSystem.decideSeqEquiv`, `D0LSystem.instDecidableSeqEquiv`).

Sequence equivalence (`D0LSystem.SeqEquiv`) is kept strictly separate from language equivalence
(`D0LSystem.LangEquiv`, cf. `D0LSystem.exists_langEquiv_not_seqEquiv`).

## Main definitions

* `Cslib.Language.D0LSeqEquivProblem`: a finite-alphabet instance `(alphabetSize, fst, snd)` of
  the D0L sequence equivalence problem, with a `Primcodable` instance.
* `Cslib.Language.D0LSeqEquivProblem.decide`: computable Boolean decision procedure on concrete
  finite-alphabet instances.
* `Cslib.Language.D0LSystem.decideSeqEquiv`: computable Boolean decision procedure for
  `G₁.SeqEquiv G₂` over any `[Fintype α] [DecidableEq α]`.
* `Cslib.Language.D0LSystem.instDecidableSeqEquiv`: computable `Decidable (G₁.SeqEquiv G₂)`
  instance.

## Main results

* `Cslib.Language.D0LSeqEquivProblem.primrec_iff`,
  `Cslib.Language.D0LSeqEquivProblem.computable_iff`,
  `Cslib.Language.D0LSystem.primrec_fin_iff`, `Cslib.Language.D0LSystem.computable_fin_iff`:
  characterizations of `Primrec` and `Computable` functions into and out of `D0LSeqEquivProblem`
  and `D0LSystem (Fin k)`.
* `Cslib.Language.computablePred_d0lSeqEquiv`: **Decidability of D0L sequence equivalence**
  uniformly across all finite alphabets (`ComputablePred`).
* `Cslib.Language.computablePred_seqEquiv_fin`: decidability of D0L sequence equivalence on every
  fixed finite alphabet `Fin k` (`ComputablePred`).
* `Cslib.Language.D0LSeqEquivProblem.decide_eq_true_iff`,
  `Cslib.Language.D0LSystem.decideSeqEquiv_eq_true_iff`: soundness and completeness of the
  computable Boolean decision procedures.

## References

* [K. Culik II and I. Friš, *The decidability of the equivalence problem for
  DOL-systems*][CulikFris1977]
* [L. Kari, G. Rozenberg, and A. Salomaa, *L Systems*, in *Handbook of Formal Languages,
  Volume 1: Word, Language, Grammar*][KariRozenbergSalomaa1997], Section 4.2
* [J. Honkala, *A short solution for the HDT0L sequence equivalence problem*][Honkala2000]
-/

public section

namespace Cslib.Language

open D0LSystem

/-! ### Concrete multivariate integer polynomials -/

private abbrev RawPoly := List (Bool × List ℕ)

private def rawPolyNeg (p : RawPoly) : RawPoly :=
  p.map fun t => (!t.1, t.2)

private def rawPolyMul (p q : RawPoly) : RawPoly :=
  p.flatMap fun t₁ => q.map fun t₂ => (!decide (t₁.1 = t₂.1), t₁.2 ++ t₂.2)

private def normPoly (M : ℕ) (p : RawPoly) : RawPoly :=
  p.map fun t => (t.1, (List.range M).map t.2.count)

private def rawPolyIsZero (M : ℕ) (p : RawPoly) : Bool :=
  let q := normPoly M p
  q.all fun t => decide (q.count (false, t.2) = q.count (true, t.2))

private noncomputable def expToFinsupp (M : ℕ) (e : List ℕ) : Fin M →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => e.count v.val

private def finsuppToExp {M : ℕ} (s : Fin M →₀ ℕ) : List ℕ :=
  (List.finRange M).flatMap fun v => List.replicate (s v) v.val

private noncomputable def rawPolyToMv (M : ℕ) (p : RawPoly) : MvPolynomial (Fin M) ℤ :=
  (p.map fun t => MvPolynomial.monomial (expToFinsupp M t.2) (if t.1 then -1 else 1)).sum

private theorem expToFinsupp_eq_iff (M : ℕ) (e₁ e₂ : List ℕ) :
    expToFinsupp M e₁ = expToFinsupp M e₂ ↔
      (List.range M).map e₁.count = (List.range M).map e₂.count := by
  rw [Finsupp.ext_iff, List.ext_getElem_iff]
  simp only [List.length_map, List.length_range, true_and, List.getElem_map, List.getElem_range]
  exact ⟨fun h i hi _ => h ⟨i, hi⟩, fun h v => h v.val v.isLt v.isLt⟩

private theorem expToFinsupp_append (M : ℕ) (e₁ e₂ : List ℕ) :
    expToFinsupp M (e₁ ++ e₂) = expToFinsupp M e₁ + expToFinsupp M e₂ := by
  ext v
  simp [expToFinsupp, List.count_append]

private theorem expToFinsupp_singleton {M v : ℕ} (hv : v < M) :
    expToFinsupp M [v] = Finsupp.single ⟨v, hv⟩ 1 := by
  ext w
  change [v].count w.val = Finsupp.single ⟨v, hv⟩ 1 w
  simp only [List.count_singleton, beq_iff_eq, Finsupp.single_apply]
  split_ifs <;> simp_all [Fin.ext_iff]

private theorem expToFinsupp_finsuppToExp {M : ℕ} (s : Fin M →₀ ℕ) :
    expToFinsupp M (finsuppToExp s) = s := by
  ext w
  change ((List.finRange M).flatMap fun v => List.replicate (s v) v.val).count w.val = s w
  rw [List.count_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  simp only [Function.comp_apply, List.count_replicate, beq_iff_eq, Fin.val_inj, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

@[local simp] private theorem rawPolyToMv_append (M : ℕ) (p q : RawPoly) :
    rawPolyToMv M (p ++ q) = rawPolyToMv M p + rawPolyToMv M q := by
  simp only [rawPolyToMv, List.map_append, List.sum_append]

private theorem rawPolyToMv_flatMap {α : Type*} (M : ℕ) (l : List α) (f : α → RawPoly) :
    rawPolyToMv M (l.flatMap f) = (l.map fun a => rawPolyToMv M (f a)).sum := by
  induction l <;> simp_all [rawPolyToMv]

@[local simp] private theorem rawPolyToMv_neg (M : ℕ) (p : RawPoly) :
    rawPolyToMv M (rawPolyNeg p) = -rawPolyToMv M p := by
  induction p with
  | nil => simp [rawPolyNeg, rawPolyToMv]
  | cons t p ih =>
    change MvPolynomial.monomial (expToFinsupp M t.2) (if !t.1 then -1 else 1) +
        rawPolyToMv M (rawPolyNeg p) =
      -(MvPolynomial.monomial (expToFinsupp M t.2) (if t.1 then -1 else 1) + rawPolyToMv M p)
    rw [ih, neg_add]
    cases t.1 <;> simp

@[local simp] private theorem rawPolyToMv_mul (M : ℕ) (p q : RawPoly) :
    rawPolyToMv M (rawPolyMul p q) = rawPolyToMv M p * rawPolyToMv M q := by
  rw [rawPolyMul, rawPolyToMv_flatMap, rawPolyToMv,
    ← AddMonoidHom.mulRight_apply, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun ⟨b₁, e₁⟩ _ => ?_)
  rw [Function.comp_apply, AddMonoidHom.mulRight_apply, rawPolyToMv, rawPolyToMv]
  change _ = AddMonoidHom.mulLeft _ _
  rw [map_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun ⟨b₂, e₂⟩ _ => ?_)
  change MvPolynomial.monomial (expToFinsupp M (e₁ ++ e₂)) _ =
    MvPolynomial.monomial (expToFinsupp M e₁) _ * MvPolynomial.monomial (expToFinsupp M e₂) _
  rw [MvPolynomial.monomial_mul_monomial, expToFinsupp_append]
  cases b₁ <;> cases b₂ <;> simp

private theorem coeff_rawPolyToMv (M : ℕ) (p : RawPoly) (m : List ℕ) :
    (rawPolyToMv M p).coeff (expToFinsupp M m) =
      ((normPoly M p).count (false, (List.range M).map m.count) : ℤ) -
      ((normPoly M p).count (true, (List.range M).map m.count) : ℤ) := by
  induction p with
  | nil => simp [rawPolyToMv, normPoly]
  | cons t p ih =>
    rcases t with ⟨b, e⟩
    rw [rawPolyToMv, List.map_cons, List.sum_cons, ← rawPolyToMv, normPoly, List.map_cons,
      ← normPoly]
    cases b <;>
    · simp only [AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_monomial,
        List.count_cons, beq_iff_eq, Prod.mk.injEq, ← expToFinsupp_eq_iff, ih,
        Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, ↓reduceIte]
      by_cases h : expToFinsupp M e = expToFinsupp M m
      · simp only [h, ↓reduceIte]
        omega
      · simp only [h, Ne.symm h, ↓reduceIte]
        omega

private theorem rawPolyIsZero_eq_true_iff (M : ℕ) (p : RawPoly) :
    rawPolyIsZero M p = true ↔ rawPolyToMv M p = 0 := by
  simp only [rawPolyIsZero, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun hall => MvPolynomial.ext _ _ fun s => ?_, fun hp t ht => ?_⟩
  · rw [AddMonoidAlgebra.coeff_zero, zero_apply, ← expToFinsupp_finsuppToExp s, coeff_rawPolyToMv]
    set e := (List.range M).map (finsuppToExp s).count
    by_cases hf : (false, e) ∈ normPoly M p
    · rw [hall _ hf, sub_self]
    · by_cases ht : (true, e) ∈ normPoly M p
      · rw [hall _ ht, sub_self]
      · rw [List.count_eq_zero_of_not_mem hf, List.count_eq_zero_of_not_mem ht, sub_self]
  · obtain ⟨⟨_, e⟩, _, rfl⟩ := List.mem_map.mp ht
    have h0 := coeff_rawPolyToMv M p e
    rw [hp, AddMonoidAlgebra.coeff_zero, zero_apply] at h0
    dsimp only
    omega

private theorem exists_rawPolyToMv_eq {M : ℕ} (P : MvPolynomial (Fin M) ℤ) :
    ∃ p : RawPoly, rawPolyToMv M p = P := by
  classical
  refine ⟨P.support.toList.flatMap fun s =>
      List.replicate (P.coeff s).toNat (false, finsuppToExp s) ++
      List.replicate (-(P.coeff s)).toNat (true, finsuppToExp s), ?_⟩
  conv_rhs => rw [P.as_sum]
  rw [rawPolyToMv_flatMap, Finset.sum_eq_multiset_sum, ← Finset.coe_toList,
    Multiset.map_coe, Multiset.sum_coe]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  rw [rawPolyToMv_append]
  simp only [rawPolyToMv, List.map_replicate, List.sum_replicate, expToFinsupp_finsuppToExp,
    Bool.false_eq_true, ↓reduceIte, ← map_nsmul, ← map_add]
  congr 1
  simp only [nsmul_eq_mul, mul_one, mul_neg]
  omega

/-! ### Primitive recursiveness of concrete polynomial operations -/

private theorem primrec_rawPolyNeg : Primrec rawPolyNeg :=
  Primrec.list_map Primrec.id
    ((Primrec.not.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))

private theorem primrec₂_rawPolyMul : Primrec₂ rawPolyMul :=
  Primrec.list_flatMap Primrec.fst <| Primrec.list_map (Primrec.snd.comp Primrec.fst) <|
    (Primrec.not.comp (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)).decide).pair
    (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd))

private theorem primrec₂_rawPolyIsZero : Primrec₂ rawPolyIsZero := by
  have hcnt {β : Type} [Primcodable β] [DecidableEq β] [BEq β] [LawfulBEq β] :
      Primrec₂ fun (l : List β) (x : β) => l.count x :=
    (Primrec.list_sum <| Primrec.list_map Primrec.fst <|
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
        (Primrec.const 1) (Primrec.const 0)).to₂).of_eq fun ⟨l, x⟩ => by
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, List.count_cons, ih, beq_iff_eq]
        split_ifs <;> omega
  have hnorm : Primrec fun p : ℕ × RawPoly => normPoly p.1 p.2 :=
    Primrec.list_map Primrec.snd <| (Primrec.fst.comp Primrec.snd).pair <|
      Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
        (hcnt.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  exact Primrec.list_all hnorm
    (Primrec.eq.comp
      (hcnt.comp (hnorm.comp Primrec.fst)
        ((Primrec.const false).pair (Primrec.snd.comp Primrec.snd)))
      (hcnt.comp (hnorm.comp Primrec.fst)
        ((Primrec.const true).pair (Primrec.snd.comp Primrec.snd)))).decide.to₂

/-! ### Concrete `2 × 2` polynomial matrices -/

private abbrev RawMat2 := Fin 2 → Fin 2 → RawPoly

private def rawMatOne : RawMat2 := fun i j => if i = j then [(false, [])] else []

private def rawMatMul (A B : RawMat2) : RawMat2 :=
  fun i j => rawPolyMul (A i 0) (B 0 j) ++ rawPolyMul (A i 1) (B 1 j)

private theorem rawMatMul_entry_toMv (M : ℕ) (A B : RawMat2) (i j : Fin 2) :
    rawPolyToMv M (rawMatMul A B i j) =
      ∑ r : Fin 2, rawPolyToMv M (A i r) * rawPolyToMv M (B r j) := by
  simp [rawMatMul, Fin.sum_univ_two]

private def rawLetterMat (k : ℕ) (side : Bool) (a : ℕ) : RawMat2 :=
  fun i j => [(false, [(if side then 4 * k else 0) + 4 * a + 2 * i.val + j.val])]

private def rawWordMat (k : ℕ) (side : Bool) (w : List ℕ) : RawMat2 :=
  w.foldr (fun a acc => rawMatMul (rawLetterMat k side a) acc) rawMatOne

private theorem rawWordMat_toMv {k : ℕ} (side : Bool) (w : List (Fin k)) (i j : Fin 2) :
    rawPolyToMv (8 * k) (rawWordMat k side (w.map Fin.val) i j) = symWordMat side w i j := by
  induction w generalizing i j with
  | nil =>
    have hnil : expToFinsupp (8 * k) [] = 0 := Finsupp.ext fun _ => rfl
    by_cases h : i = j <;>
      simp [rawWordMat, rawMatOne, rawPolyToMv, h, hnil, MvPolynomial.monomial_zero']
  | cons a w ih =>
    rw [rawWordMat, List.map_cons, List.foldr_cons, ← rawWordMat, rawMatMul_entry_toMv,
      symWordMat_cons, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => congrArg₂ (· * ·) ?_ (ih r j)
    change rawPolyToMv (8 * k) [(false, [(varIdx side a i r).val])] =
      MvPolynomial.X (varIdx side a i r)
    simp [rawPolyToMv, expToFinsupp_singleton (varIdx side a i r).isLt, MvPolynomial.X]

private theorem primrec_rawMat2 {α : Type*} [Primcodable α] {f : α → RawMat2}
    (hf : ∀ i j, Primrec (f · i j)) : Primrec f :=
  Primrec.fin_curry.mpr <| Primrec.to₂ <| (Primrec.fin_curry₁.mpr fun i =>
    Primrec.fin_curry.mpr <| Primrec.to₂ <| (Primrec.fin_curry₁.mpr (hf i)).comp
      Primrec.snd Primrec.fst).comp Primrec.snd Primrec.fst

private theorem primrec_rawMat2_entry {α : Type*} [Primcodable α] {f : α → RawMat2}
    (hf : Primrec f) (i j : Fin 2) : Primrec fun x => f x i j :=
  Primrec.fin_app.comp (Primrec.fin_app.comp hf (Primrec.const i)) (Primrec.const j)

private theorem primrec₂_rawMatMul : Primrec₂ rawMatMul :=
  primrec_rawMat2 fun i j => Primrec.list_append.comp
    (primrec₂_rawPolyMul.comp (primrec_rawMat2_entry Primrec.fst i 0)
      (primrec_rawMat2_entry Primrec.snd 0 j))
    (primrec₂_rawPolyMul.comp (primrec_rawMat2_entry Primrec.fst i 1)
      (primrec_rawMat2_entry Primrec.snd 1 j))

private theorem primrec₂_rawLetterMat (side : Bool) : Primrec₂ fun k a => rawLetterMat k side a :=
  primrec_rawMat2 fun i j => Primrec.list_cons.comp
    ((Primrec.const false).pair <| Primrec.list_cons.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (side.casesOn (motive := fun b => Primrec fun p : ℕ × ℕ => if b then 4 * p.1 else 0)
              (Primrec.const 0) (Primrec.nat_mul.comp (Primrec.const 4) Primrec.fst))
            (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd))
          (Primrec.const (2 * i.val)))
        (Primrec.const j.val))
      (Primrec.const []))
    (Primrec.const [])

private theorem primrec₂_rawWordMat (side : Bool) : Primrec₂ fun k w => rawWordMat k side w :=
  Primrec.list_foldr Primrec.snd (Primrec.const rawMatOne)
    (Primrec.to₂ <| primrec₂_rawMatMul.comp
      ((primrec₂_rawLetterMat side).comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

/-! ### Finite-alphabet D0L sequence equivalence problem and `Primcodable` instances -/

/-- A finite-alphabet instance of the D0L sequence equivalence problem
[KariRozenbergSalomaa1997, Section 4.2]: an alphabet cardinality `alphabetSize` together with two
D0L systems over `Fin alphabetSize` (erasing rules permitted). -/
@[ext]
structure D0LSeqEquivProblem where
  /-- Size of the shared finite alphabet `Fin alphabetSize`. -/
  alphabetSize : ℕ
  /-- First D0L system over `Fin alphabetSize`. -/
  fst : D0LSystem (Fin alphabetSize)
  /-- Second D0L system over `Fin alphabetSize`. -/
  snd : D0LSystem (Fin alphabetSize)

private abbrev tableAlphaSize (l : List (List ℕ)) : ℕ :=
  (l.length - 2) / 2

private theorem primrec_tableAlphaSize {α : Type*} [Primcodable α] {fl : α → List (List ℕ)}
    (hl : Primrec fl) : Primrec fun a => tableAlphaSize (fl a) :=
  Primrec.nat_div.comp (Primrec.nat_sub.comp (Primrec.list_length.comp hl) (Primrec.const 2))
    (Primrec.const 2)

private def isValidTable (l : List (List ℕ)) : Prop :=
  (decide (2 ≤ l.length) && decide (l.length % 2 = 0) &&
    l.all fun w => w.all fun a => decide (a < tableAlphaSize l)) = true

private instance : DecidablePred isValidTable :=
  fun _ => inferInstanceAs (Decidable (_ = true))

private theorem primrecPred_isValidTable : PrimrecPred isValidTable :=
  Primrec.eq.comp
    (Primrec.and.comp
      (Primrec.and.comp
        (Primrec.nat_le.comp (Primrec.const 2) Primrec.list_length).decide
        (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.list_length (Primrec.const 2))
          (Primrec.const 0)).decide)
      (Primrec.list_all Primrec.id
        (Primrec.list_all Primrec.snd
          (Primrec.nat_lt.comp Primrec.snd
            (primrec_tableAlphaSize (Primrec.fst.comp Primrec.fst))).decide)))
    (Primrec.const true)

private def problemToTable (p : D0LSeqEquivProblem) : List (List ℕ) :=
  p.fst.axiomWord.map Fin.val :: p.snd.axiomWord.map Fin.val ::
    ((List.ofFn fun a : Fin p.alphabetSize => (p.fst.morphism [a]).map Fin.val) ++
     (List.ofFn fun a : Fin p.alphabetSize => (p.snd.morphism [a]).map Fin.val))

private theorem problemToTable_length (p : D0LSeqEquivProblem) :
    (problemToTable p).length = 2 * p.alphabetSize + 2 := by
  simp only [problemToTable, List.length_cons, List.length_append, List.length_ofFn]
  omega

private theorem tableAlphaSize_problemToTable (p : D0LSeqEquivProblem) :
    tableAlphaSize (problemToTable p) = p.alphabetSize := by
  have hlen := problemToTable_length p
  dsimp only [tableAlphaSize]
  omega

private theorem isValidTable_problemToTable (p : D0LSeqEquivProblem) :
    isValidTable (problemToTable p) := by
  have hlen := problemToTable_length p
  simp only [isValidTable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    tableAlphaSize_problemToTable]
  refine ⟨⟨by omega, by omega⟩, fun w hw a ha => ?_⟩
  simp only [problemToTable, List.mem_cons, List.mem_append, List.mem_ofFn] at hw
  rcases hw with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact b.isLt

private def wordToFin {k : ℕ} (w : List ℕ) (hw : ∀ a ∈ w, a < k) : List (Fin k) :=
  w.attach.map fun ⟨a, ha⟩ => ⟨a, hw a ha⟩

private theorem map_val_wordToFin {k : ℕ} (w : List ℕ) (hw : ∀ a ∈ w, a < k) :
    (wordToFin w hw).map Fin.val = w := by
  simp [wordToFin, List.map_map]

private def problemSide (p : D0LSeqEquivProblem) (side : Bool) : D0LSystem (Fin p.alphabetSize) :=
  if side then p.snd else p.fst

private theorem table_getD_rule (p : D0LSeqEquivProblem) (side : Bool)
    (a : Fin p.alphabetSize) :
    (problemToTable p).getD ((if side then 2 + p.alphabetSize else 2) + a.val) [] =
      ((problemSide p side).morphism [a]).map Fin.val := by
  cases side with
  | false =>
    simp [problemToTable, problemSide, List.getD_eq_getElem?_getD,
      show 2 + a.val = a.val + 1 + 1 by omega, List.getElem?_append_left, a.isLt]
  | true =>
    simp [problemToTable, problemSide, List.getD_eq_getElem?_getD,
      show 2 + p.alphabetSize + a.val = (p.alphabetSize + a.val) + 1 + 1 by omega, a.isLt]

private theorem d0lSystem_fin_ext {k : ℕ} {G H : D0LSystem (Fin k)}
    (hax : G.axiomWord.map Fin.val = H.axiomWord.map Fin.val)
    (hr : ∀ a : Fin k, (G.morphism [a]).map Fin.val = (H.morphism [a]).map Fin.val) :
    G = H :=
  D0LSystem.ext
    ((_root_.Language.Hom.ext_iff' ..).mpr fun w => by
      rw [G.morphism.apply_eq_flatMap w, H.morphism.apply_eq_flatMap w]
      exact List.flatMap_congr fun a _ => List.map_injective_iff.mpr Fin.val_injective (hr a))
    (List.map_injective_iff.mpr Fin.val_injective hax)

private def problemOfTable (s : { l : List (List ℕ) // isValidTable l }) : D0LSeqEquivProblem :=
  let l := s.val
  let k := (l.length - 2) / 2
  have hv : 2 ≤ l.length ∧ l.length % 2 = 0 ∧ ∀ w ∈ l, ∀ a ∈ w, a < k := by
    simpa only [isValidTable, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, and_assoc] using s.property
  ⟨k,
    ⟨_root_.Language.Hom.lift fun a =>
        wordToFin (l[2 + a.val]'(by omega)) (hv.2.2 _ (List.getElem_mem _)),
      wordToFin (l[0]'(by omega)) (hv.2.2 _ (List.getElem_mem _))⟩,
    ⟨_root_.Language.Hom.lift fun a =>
        wordToFin (l[2 + k + a.val]'(by omega)) (hv.2.2 _ (List.getElem_mem _)),
      wordToFin (l[1]'(by omega)) (hv.2.2 _ (List.getElem_mem _))⟩⟩

private theorem problemToTable_problemOfTable (s : { l : List (List ℕ) // isValidTable l }) :
    (⟨problemToTable (problemOfTable s), isValidTable_problemToTable _⟩ :
      { l : List (List ℕ) // isValidTable l }) = s := by
  rcases s with ⟨l, hs⟩
  simp only [isValidTable, Bool.and_eq_true, decide_eq_true_eq] at hs
  apply Subtype.ext
  dsimp only [problemToTable, problemOfTable]
  refine List.ext_getElem ?_ fun i hi₁ hi₂ => ?_
  · simp only [List.length_cons, List.length_append, List.length_ofFn]
    omega
  · rcases i with _ | _ | i
    · exact map_val_wordToFin _ _
    · exact map_val_wordToFin _ _
    · simp only [List.getElem_cons_succ, List.getElem_append, List.length_ofFn]
      split_ifs <;>
      · simp only [List.getElem_ofFn, _root_.Language.Hom.lift_eq_flatMap, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, map_val_wordToFin]
        congr 1
        omega

private theorem problemOfTable_problemToTable (p : D0LSeqEquivProblem) :
    problemOfTable ⟨problemToTable p, isValidTable_problemToTable p⟩ = p := by
  have heq := congrArg Subtype.val
    (problemToTable_problemOfTable ⟨problemToTable p, isValidTable_problemToTable p⟩)
  generalize problemOfTable ⟨problemToTable p, isValidTable_problemToTable p⟩ = q at heq ⊢
  rcases q with ⟨k₁, G₁, G₂⟩
  rcases p with ⟨k₂, H₁, H₂⟩
  obtain rfl : k₁ = k₂ := by
    have := congrArg List.length heq
    simp only [problemToTable_length] at this
    omega
  simp only [problemToTable, List.cons.injEq] at heq
  obtain ⟨hax₁, hax₂, hrest⟩ := heq
  obtain ⟨hr₁, hr₂⟩ := List.append_inj hrest (by simp)
  exact congrArg₂ (D0LSeqEquivProblem.mk k₁)
    (d0lSystem_fin_ext hax₁ fun a => by simpa [a.isLt] using congrArg (·[a.val]?) hr₁)
    (d0lSystem_fin_ext hax₂ fun a => by simpa [a.isLt] using congrArg (·[a.val]?) hr₂)

private def problemTableEquiv :
    D0LSeqEquivProblem ≃ { l : List (List ℕ) // isValidTable l } where
  toFun p := ⟨problemToTable p, isValidTable_problemToTable p⟩
  invFun := problemOfTable
  left_inv := problemOfTable_problemToTable
  right_inv := problemToTable_problemOfTable

/-- Canonical `Primcodable` instance on finite-alphabet D0L sequence equivalence instances. -/
@[no_expose]
instance instPrimcodableD0LSeqEquivProblem : Primcodable D0LSeqEquivProblem :=
  letI : Primcodable { l : List (List ℕ) // isValidTable l } :=
    Primcodable.subtype primrecPred_isValidTable
  Primcodable.ofEquiv _ problemTableEquiv

private theorem primrec_problemToTable_iff {α : Type*} [Primcodable α]
    {f : α → D0LSeqEquivProblem} :
    Primrec f ↔ Primrec fun x => problemToTable (f x) := by
  let _ : Primcodable { l : List (List ℕ) // isValidTable l } :=
    Primcodable.subtype primrecPred_isValidTable
  exact (Primrec.of_equiv_iff problemTableEquiv).symm.trans Primrec.subtypeVal_iff.symm

private theorem primrec_problemToTable : Primrec problemToTable :=
  primrec_problemToTable_iff.mp Primrec.id

private theorem computable_problemToTable_iff {α : Type*} [Primcodable α]
    {f : α → D0LSeqEquivProblem} :
    Computable f ↔ Computable fun x => problemToTable (f x) :=
  (Computable.encode_iff (f := f)).symm.trans
    (Computable.encode_iff (f := fun x => problemToTable (f x)))

private def d0lSystemFinEquiv (k : ℕ) :
    D0LSystem (Fin k) ≃ { l : List (List (Fin k)) // l.length = k } × List (Fin k) where
  toFun G := (⟨List.ofFn fun a => G.morphism [a], by simp⟩, G.axiomWord)
  invFun p :=
    ⟨_root_.Language.Hom.lift fun a => p.1.val[a.val]'(p.1.property.symm ▸ a.isLt), p.2⟩
  left_inv G := by
    refine d0lSystem_fin_ext rfl fun a => ?_
    simp [_root_.Language.Hom.lift_eq_flatMap]
  right_inv p := by
    rcases p with ⟨⟨l, hl⟩, ax⟩
    apply Prod.ext
    · apply Subtype.ext
      apply List.ext_getElem (by simp [hl])
      intro i hi₁ hi₂
      simp [_root_.Language.Hom.lift_eq_flatMap]
    · rfl

/-- Canonical `Primcodable` instance on D0L systems over a fixed finite alphabet `Fin k`. -/
@[no_expose]
instance instPrimcodableD0LSystemFin (k : ℕ) : Primcodable (D0LSystem (Fin k)) :=
  letI : Primcodable { l : List (List (Fin k)) // l.length = k } :=
    Primcodable.subtype (Primrec.eq.comp Primrec.list_length (Primrec.const k))
  Primcodable.ofEquiv _ (d0lSystemFinEquiv k)

/-- The alphabet size projection `D0LSeqEquivProblem.alphabetSize` is primitive recursive. -/
theorem D0LSeqEquivProblem.primrec_alphabetSize : Primrec D0LSeqEquivProblem.alphabetSize :=
  (primrec_tableAlphaSize primrec_problemToTable).of_eq tableAlphaSize_problemToTable

/-- A function `f : α → D0LSeqEquivProblem` is primitive recursive if and only if its axiom words
and rule tables (encoded as lists of natural numbers) are primitive recursive. -/
theorem D0LSeqEquivProblem.primrec_iff {α : Type*} [Primcodable α]
    {f : α → D0LSeqEquivProblem} :
    Primrec f ↔
      Primrec (fun x => (f x).fst.axiomWord.map Fin.val) ∧
      Primrec (fun x => (f x).snd.axiomWord.map Fin.val) ∧
      Primrec (fun x => List.ofFn fun a => ((f x).fst.morphism [a]).map Fin.val) ∧
      Primrec (fun x => List.ofFn fun a => ((f x).snd.morphism [a]).map Fin.val) := by
  rw [primrec_problemToTable_iff]
  exact ⟨fun ht =>
      ⟨((Primrec.list_getD []).comp ht (Primrec.const 0)).of_eq fun _ => rfl,
       ((Primrec.list_getD []).comp ht (Primrec.const 1)).of_eq fun _ => rfl,
       (Primrec.list_take.comp (primrec_tableAlphaSize ht)
         (Primrec.list_drop.comp (Primrec.const 2) ht)).of_eq fun _ => by
           rw [tableAlphaSize_problemToTable]
           simp [problemToTable],
       (Primrec.list_drop.comp
         (Primrec.nat_add.comp (primrec_tableAlphaSize ht) (Primrec.const 2)) ht).of_eq fun _ => by
           rw [tableAlphaSize_problemToTable]
           simp [problemToTable]⟩,
    fun ⟨hax₁, hax₂, hr₁, hr₂⟩ =>
      Primrec.list_cons.comp hax₁ (Primrec.list_cons.comp hax₂ (Primrec.list_append.comp hr₁ hr₂))⟩

/-- A function `f : α → D0LSeqEquivProblem` is computable if and only if its axiom words and rule
tables (encoded as lists of natural numbers) are computable. -/
theorem D0LSeqEquivProblem.computable_iff {α : Type*} [Primcodable α]
    {f : α → D0LSeqEquivProblem} :
    Computable f ↔
      Computable (fun x => (f x).fst.axiomWord.map Fin.val) ∧
      Computable (fun x => (f x).snd.axiomWord.map Fin.val) ∧
      Computable (fun x => List.ofFn fun a => ((f x).fst.morphism [a]).map Fin.val) ∧
      Computable (fun x => List.ofFn fun a => ((f x).snd.morphism [a]).map Fin.val) := by
  refine ⟨fun hf => ?_, fun ⟨hax₁, hax₂, hr₁, hr₂⟩ => computable_problemToTable_iff.mpr <|
    Computable.list_cons.comp hax₁
      (Computable.list_cons.comp hax₂ (Computable.list_append.comp hr₁ hr₂))⟩
  obtain ⟨h1, h2, h3, h4⟩ := D0LSeqEquivProblem.primrec_iff.mp Primrec.id
  exact ⟨h1.to_comp.comp hf, h2.to_comp.comp hf, h3.to_comp.comp hf, h4.to_comp.comp hf⟩

/-- A function `f : α → D0LSystem (Fin k)` is primitive recursive if and only if its axiom word and
singleton morphism images are primitive recursive. -/
theorem D0LSystem.primrec_fin_iff {α : Type*} [Primcodable α] {k : ℕ}
    {f : α → D0LSystem (Fin k)} :
    Primrec f ↔
      Primrec (fun x => (f x).axiomWord) ∧
      Primrec₂ (fun x (a : Fin k) => (f x).morphism [a]) := by
  let _ : Primcodable { l : List (List (Fin k)) // l.length = k } :=
    Primcodable.subtype (Primrec.eq.comp Primrec.list_length (Primrec.const k))
  rw [← Primrec.of_equiv_iff (d0lSystemFinEquiv k)]
  refine ⟨fun hf => ⟨Primrec.snd.comp hf, ((Primrec.list_getD []).comp
      ((Primrec.subtypeVal.comp (Primrec.fst.comp hf)).comp Primrec.fst)
      (Primrec.fin_val.comp Primrec.snd)).of_eq fun ⟨_, a⟩ => by
        simp [d0lSystemFinEquiv, List.getD_eq_getElem?_getD, a.isLt]⟩,
    fun ⟨hax, hr⟩ => Primrec.pair
      (Primrec.subtype_mk (Primrec.list_ofFn fun a => hr.comp Primrec.id (Primrec.const a))) hax⟩

/-- A function `f : α → D0LSystem (Fin k)` is computable if and only if its axiom word and
singleton morphism images are computable. -/
theorem D0LSystem.computable_fin_iff {α : Type*} [Primcodable α] {k : ℕ}
    {f : α → D0LSystem (Fin k)} :
    Computable f ↔
      Computable (fun x => (f x).axiomWord) ∧
      Computable₂ (fun x (a : Fin k) => (f x).morphism [a]) := by
  refine ⟨fun hf => ?_, fun ⟨hax, hr⟩ => (Computable.encode_iff (f := f)).mp <|
    Computable.encode_iff.mpr <|
      (Computable.list_ofFn fun a => hr.comp Computable.id (Computable.const a)).pair hax⟩
  obtain ⟨hax, hr⟩ := D0LSystem.primrec_fin_iff.mp (Primrec.id (α := D0LSystem (Fin k)))
  exact ⟨hax.to_comp.comp hf, hr.to_comp.comp (hf.comp Computable.fst) Computable.snd⟩

/-- Packaging a pair of D0L systems over a fixed finite alphabet `Fin k` into a
`D0LSeqEquivProblem` is primitive recursive. -/
theorem D0LSeqEquivProblem.primrec_mk (k : ℕ) :
    Primrec (fun p : D0LSystem (Fin k) × D0LSystem (Fin k) => D0LSeqEquivProblem.mk k p.1 p.2) := by
  obtain ⟨hax, hr⟩ := D0LSystem.primrec_fin_iff.mp (Primrec.id (α := D0LSystem (Fin k)))
  have hval : Primrec (List.map (Fin.val : Fin k → ℕ)) :=
    Primrec.list_map Primrec.id (Primrec.fin_val.comp Primrec.snd)
  have hrVal : Primrec fun G : D0LSystem (Fin k) =>
      List.ofFn fun a : Fin k => (G.morphism [a]).map Fin.val :=
    Primrec.list_ofFn fun a => hval.comp (hr.comp Primrec.id (Primrec.const a))
  exact D0LSeqEquivProblem.primrec_iff.mpr
    ⟨(hval.comp hax).comp Primrec.fst, (hval.comp hax).comp Primrec.snd,
     hrVal.comp Primrec.fst, hrVal.comp Primrec.snd⟩

/-! ### Raw iteration, certificate checking, and divergence checking on flat tables -/

private def tableApplyHom (side : Bool) (l : List (List ℕ)) (w : List ℕ) : List ℕ :=
  let off := if side then 2 + tableAlphaSize l else 2
  w.flatMap fun a => l.getD (off + a) []

private def tableSeq (side : Bool) (l : List (List ℕ)) (n : ℕ) : List ℕ :=
  (tableApplyHom side l)^[n] (l.getD (if side then 1 else 0) [])

private theorem tableSeq_problemToTable (p : D0LSeqEquivProblem) (side : Bool) (n : ℕ) :
    tableSeq side (problemToTable p) n = ((problemSide p side).word n).map Fin.val := by
  induction n with
  | zero => cases side <;> rfl
  | succ n ih =>
    simp only [tableSeq, Function.iterate_succ_apply', word_succ] at ih ⊢
    rw [ih, tableApplyHom, _root_.Language.Hom.apply_eq_flatMap, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun a _ => ?_
    rw [tableAlphaSize_problemToTable, table_getD_rule]

private def rawDiffMat (l : List (List ℕ)) (n : ℕ) : RawMat2 :=
  fun i j => rawWordMat (tableAlphaSize l) false (tableSeq false l n) i j ++
    rawPolyNeg (rawWordMat (tableAlphaSize l) true (tableSeq true l n) i j)

private theorem rawDiffMat_toMv (p : D0LSeqEquivProblem) (n : ℕ) (i j : Fin 2) :
    rawPolyToMv (8 * p.alphabetSize) (rawDiffMat (problemToTable p) n i j) =
      diffMat p.fst p.snd n i j := by
  simp [rawDiffMat, tableAlphaSize_problemToTable, tableSeq_problemToTable, problemSide,
    rawWordMat_toMv, diffMat, sub_eq_add_neg]

private def rawCheckDiverge (l : List (List ℕ)) (n : ℕ) : Bool :=
  decide (tableSeq false l n ≠ tableSeq true l n)

private theorem rawCheckDiverge_eq_true_iff (p : D0LSeqEquivProblem) (n : ℕ) :
    rawCheckDiverge (problemToTable p) n = true ↔ p.fst.word n ≠ p.snd.word n := by
  simp only [rawCheckDiverge, tableSeq_problemToTable, problemSide, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true_eq, ne_eq, (List.map_injective_iff.mpr Fin.val_injective).eq_iff]

private abbrev RawCert := ℕ × (Fin 2 → Fin 2 → List RawMat2)

private def rawCertRhs (l : List (List ℕ)) (cert : RawCert) (i j : Fin 2) : RawPoly :=
  (List.range (cert.1 + 1)).flatMap fun n =>
    (List.finRange 2).flatMap fun k =>
      (List.finRange 2).flatMap fun r =>
        rawPolyMul ((cert.2 i j).getD n (fun _ _ => []) k r) (rawDiffMat l n k r)

private def rawCheckCert (l : List (List ℕ)) (cert : RawCert) : Bool :=
  ((List.range (cert.1 + 1)).all fun n => decide (tableSeq false l n = tableSeq true l n)) &&
  (List.finRange 2).all fun i => (List.finRange 2).all fun j =>
    rawPolyIsZero (8 * tableAlphaSize l)
      (rawDiffMat l (cert.1 + 1) i j ++ rawPolyNeg (rawCertRhs l cert i j))

private theorem rawCertRhs_toMv (p : D0LSeqEquivProblem) (cert : RawCert) (i j : Fin 2) :
    rawPolyToMv (8 * p.alphabetSize) (rawCertRhs (problemToTable p) cert i j) =
      ∑ n : Fin (cert.1 + 1), ∑ k : Fin 2, ∑ r : Fin 2,
        rawPolyToMv (8 * p.alphabetSize) ((cert.2 i j).getD n.val (fun _ _ => []) k r) *
          diffMat p.fst p.snd n.val k r := by
  simp only [rawCertRhs, rawPolyToMv_flatMap, List.sum_map_range, ← List.ofFn_eq_map,
    List.sum_ofFn, rawPolyToMv_mul, rawDiffMat_toMv]

private theorem seqEquiv_iff_exists_rawCheckCert (p : D0LSeqEquivProblem) :
    p.fst.SeqEquiv p.snd ↔ ∃ cert : RawCert, rawCheckCert (problemToTable p) cert = true := by
  have hcert (cert : RawCert) : rawCheckCert (problemToTable p) cert = true ↔
      (∀ n ≤ cert.1, p.fst.word n = p.snd.word n) ∧
      ∀ i j : Fin 2, diffMat p.fst p.snd (cert.1 + 1) i j =
        ∑ n : Fin (cert.1 + 1), ∑ k : Fin 2, ∑ r : Fin 2,
          rawPolyToMv (8 * p.alphabetSize) ((cert.2 i j).getD n.val (fun _ _ => []) k r) *
            diffMat p.fst p.snd n.val k r := by
    simp only [rawCheckCert, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      List.mem_finRange, true_implies, decide_eq_true_eq, tableAlphaSize_problemToTable,
      rawPolyIsZero_eq_true_iff, rawPolyToMv_append, rawPolyToMv_neg, add_neg_eq_zero,
      tableSeq_problemToTable, problemSide, Bool.false_eq_true, ↓reduceIte,
      (List.map_injective_iff.mpr Fin.val_injective).eq_iff, Nat.lt_succ_iff,
      rawDiffMat_toMv, rawCertRhs_toMv]
  rw [seqEquiv_iff_exists_diffIdeal_stabilizes]
  refine ⟨fun ⟨N, hinit, hstab⟩ => ?_, fun ⟨cert, hok⟩ =>
    let ⟨h1, h2⟩ := (hcert cert).mp hok
    ⟨cert.1, h1, fun i j => (mem_diffIdeal_iff_exists_sum ..).mpr ⟨_, h2 i j⟩⟩⟩
  choose C hC using fun i j => (mem_diffIdeal_iff_exists_sum p.fst p.snd N _).mp (hstab i j)
  choose c hc using fun i j n k r => exists_rawPolyToMv_eq (C i j n k r)
  refine ⟨⟨N, fun i j => List.ofFn (c i j)⟩, (hcert _).mpr ⟨hinit, fun i j => ?_⟩⟩
  simp only [hC i j, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, dite_eq_left,
    Option.getD_some, hc]

/-! ### Primitive recursiveness of `rawCheckDiverge` and `rawCheckCert` -/

private theorem primrec₂_tableApplyHom (side : Bool) : Primrec₂ (tableApplyHom side) :=
  Primrec.list_flatMap Primrec.snd
    ((Primrec.list_getD []).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.nat_add.comp
        (side.casesOn (motive := fun b =>
            Primrec fun p : (List (List ℕ) × List ℕ) × ℕ =>
              if b then 2 + tableAlphaSize p.1.1 else 2)
          (Primrec.const 2)
          (Primrec.nat_add.comp (Primrec.const 2)
            (primrec_tableAlphaSize (Primrec.fst.comp Primrec.fst))))
        Primrec.snd))

private theorem primrec₂_tableSeq (side : Bool) : Primrec₂ (tableSeq side) :=
  (Primrec.nat_rec' Primrec.snd
    ((Primrec.list_getD []).comp Primrec.fst (Primrec.const (if side then 1 else 0)))
    (Primrec.to₂ <| (primrec₂_tableApplyHom side).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd))).of_eq fun ⟨l, n⟩ => by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [tableSeq, Function.iterate_succ_apply'] at ih ⊢
      exact congrArg (tableApplyHom side l) ih

private theorem primrec₂_rawDiffMat : Primrec₂ rawDiffMat :=
  primrec_rawMat2 fun i j => Primrec.list_append.comp
    (primrec_rawMat2_entry ((primrec₂_rawWordMat false).comp
      (primrec_tableAlphaSize Primrec.fst) (primrec₂_tableSeq false)) i j)
    (primrec_rawPolyNeg.comp <| primrec_rawMat2_entry ((primrec₂_rawWordMat true).comp
      (primrec_tableAlphaSize Primrec.fst) (primrec₂_tableSeq true)) i j)

private theorem primrec₂_rawCheckDiverge : Primrec₂ rawCheckDiverge :=
  (Primrec.not.comp
    (Primrec.eq.comp (primrec₂_tableSeq false) (primrec₂_tableSeq true)).decide).of_eq fun ⟨_, _⟩ =>
    by simp [rawCheckDiverge]

private theorem primrec₂_rawCheckCert : Primrec₂ rawCheckCert := by
  have hfin {α σ : Type} [Primcodable α] [Primcodable σ] {f : α → Fin 2 → σ}
      (hf : ∀ i, Primrec (f · i)) : Primrec₂ f :=
    (Primrec.fin_curry₁.mpr hf).comp Primrec.snd Primrec.fst
  have hrhs (i j : Fin 2) : Primrec fun p : List (List ℕ) × RawCert => rawCertRhs p.1 p.2 i j :=
    Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))) <|
      Primrec.list_flatMap (Primrec.const (List.finRange 2)) <| hfin fun k =>
      Primrec.list_flatMap (Primrec.const (List.finRange 2)) <| hfin fun r =>
        primrec₂_rawPolyMul.comp
          (primrec_rawMat2_entry ((Primrec.list_getD (fun _ _ => [])).comp
            (Primrec.fin_app.comp (Primrec.fin_app.comp
              (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const i))
              (Primrec.const j))
            Primrec.snd) k r)
          (primrec_rawMat2_entry
            (primrec₂_rawDiffMat.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) k r)
  exact Primrec.and.comp
    (Primrec.list_all (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.eq.comp ((primrec₂_tableSeq false).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        ((primrec₂_tableSeq true).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).decide)
    (Primrec.list_all (Primrec.const (List.finRange 2)) <| hfin fun i =>
      Primrec.list_all (Primrec.const (List.finRange 2)) <| hfin fun j =>
        primrec₂_rawPolyIsZero.comp
          (Primrec.nat_mul.comp (Primrec.const 8) (primrec_tableAlphaSize Primrec.fst))
          (Primrec.list_append.comp
            (primrec_rawMat2_entry (primrec₂_rawDiffMat.comp Primrec.fst
              (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))) i j)
            (primrec_rawPolyNeg.comp (hrhs i j))))

/-! ### Formal computability (`ComputablePred`) -/

/-- **Decidability of D0L sequence equivalence (uniform finite-alphabet form)**
[CulikFris1977]; [KariRozenbergSalomaa1997, Section 4.2]; [Honkala2000]:
the set of sequence-equivalent finite-alphabet D0L system pairs (allowing erasing rules) is a
computable predicate (`ComputablePred`). -/
theorem computablePred_d0lSeqEquiv :
    ComputablePred (fun p : D0LSeqEquivProblem => p.fst.SeqEquiv p.snd) :=
  ComputablePred.computable_iff_re_compl_re'.mpr
    ⟨(Cslib.ForMathlib.ComputablePred.rePred_exists
        (p := fun (p : D0LSeqEquivProblem) (cert : RawCert) =>
          rawCheckCert (problemToTable p) cert = true) <|
        PrimrecPred.computablePred <| Primrec.eq.comp
          (primrec₂_rawCheckCert.comp (primrec_problemToTable.comp Primrec.fst) Primrec.snd)
          (Primrec.const true)).of_eq fun p => (seqEquiv_iff_exists_rawCheckCert p).symm,
      (Cslib.ForMathlib.ComputablePred.rePred_exists
        (p := fun (p : D0LSeqEquivProblem) (n : ℕ) =>
          rawCheckDiverge (problemToTable p) n = true) <|
        PrimrecPred.computablePred <| Primrec.eq.comp
          (primrec₂_rawCheckDiverge.comp (primrec_problemToTable.comp Primrec.fst) Primrec.snd)
          (Primrec.const true)).of_eq fun p => by
        simp only [rawCheckDiverge_eq_true_iff, D0LSystem.SeqEquiv, not_forall]⟩

/-- **Decidability of D0L sequence equivalence on every fixed finite alphabet `Fin k`**
[CulikFris1977]; [KariRozenbergSalomaa1997, Section 4.2]. -/
theorem computablePred_seqEquiv_fin (k : ℕ) :
    ComputablePred (fun p : D0LSystem (Fin k) × D0LSystem (Fin k) => p.1.SeqEquiv p.2) :=
  computablePred_d0lSeqEquiv.comp (D0LSeqEquivProblem.primrec_mk k).to_comp

/-! ### Computable Boolean decision procedures -/

private def stageCheck (l : List (List ℕ)) (t : ℕ) : Option Bool :=
  if rawCheckDiverge l t then some false
  else match Encodable.decode (α := RawCert) t with
    | some cert => if rawCheckCert l cert then some true else none
    | none => none

private theorem stageCheck_sound (p : D0LSeqEquivProblem) (t : ℕ) (b : Bool)
    (h : stageCheck (problemToTable p) t = some b) :
    b = true ↔ p.fst.SeqEquiv p.snd := by
  unfold stageCheck at h
  split_ifs at h with hdiv
  · cases h
    exact iff_of_false Bool.false_ne_true fun heq =>
      (rawCheckDiverge_eq_true_iff p t).mp hdiv (heq t)
  · cases hdec : Encodable.decode (α := RawCert) t with
    | none => simp [hdec] at h
    | some cert =>
      simp only [hdec] at h
      split_ifs at h with hok
      cases h
      exact iff_of_true rfl ((seqEquiv_iff_exists_rawCheckCert p).mpr ⟨cert, hok⟩)

private theorem exists_stageCheck_isSome (p : D0LSeqEquivProblem) :
    ∃ t : ℕ, (stageCheck (problemToTable p) t).isSome = true := by
  by_cases heq : p.fst.SeqEquiv p.snd
  · obtain ⟨cert, hcert⟩ := (seqEquiv_iff_exists_rawCheckCert p).mp heq
    have hdiv : rawCheckDiverge (problemToTable p) (Encodable.encode cert) = false :=
      Bool.eq_false_iff.mpr fun h => (rawCheckDiverge_eq_true_iff p _).mp h (heq _)
    exact ⟨Encodable.encode cert, by simp [stageCheck, hdiv, Encodable.encodek, hcert]⟩
  · obtain ⟨n, hn⟩ := not_forall.mp heq
    exact ⟨n, by simp [stageCheck, (rawCheckDiverge_eq_true_iff p n).mpr hn]⟩

/-- Computable Boolean decision procedure for D0L sequence equivalence on concrete finite-alphabet
instances: dovetails step-by-step divergence checks with Hilbert-basis ideal certificate
enumeration via `Nat.find` [KariRozenbergSalomaa1997, Section 4.2]; [Honkala2000]. -/
def D0LSeqEquivProblem.decide (p : D0LSeqEquivProblem) : Bool :=
  (stageCheck (problemToTable p) (Nat.find (exists_stageCheck_isSome p))).getD false

/-- Exact soundness and completeness of `D0LSeqEquivProblem.decide`. -/
theorem D0LSeqEquivProblem.decide_eq_true_iff (p : D0LSeqEquivProblem) :
    p.decide = true ↔ p.fst.SeqEquiv p.snd := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Nat.find_spec (exists_stageCheck_isSome p))
  rw [D0LSeqEquivProblem.decide, hb, Option.getD_some]
  exact stageCheck_sound p _ b hb

/-- Computable Boolean decision procedure for D0L sequence equivalence over any finite alphabet `α`
with decidable equality (erasing rules permitted) [CulikFris1977];
[KariRozenbergSalomaa1997, Section 4.2]; [Honkala2000]. -/
def D0LSystem.decideSeqEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (G₁ G₂ : D0LSystem α) : Bool :=
  Trunc.lift
    (fun e : α ≃ Fin (Fintype.card α) =>
      D0LSeqEquivProblem.decide ⟨Fintype.card α, G₁.mapEquiv e, G₂.mapEquiv e⟩)
    (fun e₁ e₂ => Bool.eq_iff_iff.mpr (by
      rw [D0LSeqEquivProblem.decide_eq_true_iff, D0LSeqEquivProblem.decide_eq_true_iff,
        D0LSystem.seqEquiv_mapEquiv_iff, D0LSystem.seqEquiv_mapEquiv_iff]))
    (Fintype.truncEquivFin α)

/-- Soundness and completeness of `D0LSystem.decideSeqEquiv` for any finite alphabet with decidable
equality [CulikFris1977]; [KariRozenbergSalomaa1997, Section 4.2]. -/
theorem D0LSystem.decideSeqEquiv_eq_true_iff {α : Type*} [Fintype α] [DecidableEq α]
    (G₁ G₂ : D0LSystem α) :
    G₁.decideSeqEquiv G₂ = true ↔ G₁.SeqEquiv G₂ := by
  unfold D0LSystem.decideSeqEquiv
  exact Trunc.induction_on (Fintype.truncEquivFin α) fun _ =>
    (D0LSeqEquivProblem.decide_eq_true_iff _).trans (D0LSystem.seqEquiv_mapEquiv_iff ..)

/-- Computable `Decidable` instance for D0L sequence equivalence over any finite alphabet with
decidable equality. -/
instance D0LSystem.instDecidableSeqEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (G₁ G₂ : D0LSystem α) : Decidable (G₁.SeqEquiv G₂) :=
  decidable_of_iff (G₁.decideSeqEquiv G₂ = true) (G₁.decideSeqEquiv_eq_true_iff G₂)

/-! ### Boundary and non-vacuity witnesses -/

-- Empty alphabet (`Fin 0`): every pair of D0L systems is sequence equivalent.
private example (G₁ G₂ : D0LSystem (Fin 0)) : G₁.decideSeqEquiv G₂ = true := by
  rw [D0LSystem.decideSeqEquiv_eq_true_iff]
  intro n
  cases G₁.word n <;> cases G₂.word n <;> first | rfl | exact Fin.elim0 ‹_›

-- Non-trivial growing shifted-boundary equivalence over `Fin 3` (`a=0, b=1, c=2`):
-- `G₁`: `0 ↦ [0,1], 1 ↦ [1], 2 ↦ [1,2]`; `G₂`: `0 ↦ [0,1,1], 1 ↦ [1], 2 ↦ [2]` on `[0,1,2]`.
private example :
    let r₁ : Fin 3 → List (Fin 3) := fun | 0 => [0, 1] | 1 => [1] | 2 => [1, 2]
    let r₂ : Fin 3 → List (Fin 3) := fun | 0 => [0, 1, 1] | 1 => [1] | 2 => [2]
    let G₁ : D0LSystem (Fin 3) := ⟨_root_.Language.Hom.lift r₁, [0, 1, 2]⟩
    let G₂ : D0LSystem (Fin 3) := ⟨_root_.Language.Hom.lift r₂, [0, 1, 2]⟩
    G₁.morphism ≠ G₂.morphism ∧ G₁.decideSeqEquiv G₂ = true := by
  intro r₁ r₂ G₁ G₂
  refine ⟨fun h => absurd (congrArg (fun f : _root_.Language.Hom (Fin 3) (Fin 3) => f [2]) h)
    (by decide), (G₁.decideSeqEquiv_eq_true_iff G₂).mpr fun n => ?_⟩
  have hform (k : ℕ) : G₁.word k = 0 :: List.replicate (2 * k + 1) 1 ++ [2] ∧
      G₂.word k = 0 :: List.replicate (2 * k + 1) 1 ++ [2] := by
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      rw [word_succ, word_succ, ih.1, ih.2]
      exact ⟨by simp [G₁, r₁, _root_.Language.Hom.lift_eq_flatMap, List.flatMap_replicate,
          show 2 * (k + 1) + 1 = 1 + (2 * k + 1) + 1 by omega, List.replicate_add],
        by simp [G₂, r₂, _root_.Language.Hom.lift_eq_flatMap, List.flatMap_replicate,
          show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, List.replicate_add]⟩
  exact (hform n).1.trans (hform n).2.symm

-- Erasing rules (`true ↦ []`): `G₁` erases `true` and regenerates `[false, true]` from `false`,
-- matching the identity D0L system `G₂` on axiom `[false, true]`.
private example :
    let G₁ : D0LSystem Bool := ⟨_root_.Language.Hom.lift fun b => if b then [] else [false, true],
      [false, true]⟩
    let G₂ : D0LSystem Bool := ⟨_root_.Language.Hom.lift fun b => [b], [false, true]⟩
    G₁.morphism [true] = [] ∧ G₁.decideSeqEquiv G₂ = true := by
  intro G₁ G₂
  refine ⟨rfl, (G₁.decideSeqEquiv_eq_true_iff G₂).mpr fun n => ?_⟩
  have hconst (k : ℕ) : G₁.word k = [false, true] ∧ G₂.word k = [false, true] := by
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      rw [word_succ, word_succ, ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  exact (hconst n).1.trans (hconst n).2.symm

-- Failing instance: distinct sequences over `Bool` (`decideSeqEquiv = false`).
private example :
    let G₁ : D0LSystem Bool := ⟨_root_.Language.Hom.lift fun _ => [false], [false]⟩
    let G₂ : D0LSystem Bool := ⟨_root_.Language.Hom.lift fun _ => [true], [false]⟩
    G₁.decideSeqEquiv G₂ = false := by
  intro G₁ G₂
  rw [Bool.eq_false_iff, ne_eq, D0LSystem.decideSeqEquiv_eq_true_iff]
  exact fun h => absurd (h 1) (by decide)

end Cslib.Language
