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
   Integer coefficients are represented as difference pairs `ℕ × ℕ`, polynomials as finite lists
   of `(exponentVector, pos, neg)` terms, and `2 × 2` polynomial matrices as explicit 4-tuples.
   Semantic equality of concrete polynomials in `MvPolynomial (Fin (8 * k)) ℤ` is checked by
   comparing accumulated coefficients across all appearing exponent vectors.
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

/-! ### Difference-pair arithmetic for `ℤ` -/

private structure ZPair where
  pos : ℕ
  neg : ℕ
deriving DecidableEq

private def zPairEquiv : ZPair ≃ ℕ × ℕ where
  toFun z := (z.pos, z.neg)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Primcodable ZPair :=
  Primcodable.ofEquiv _ zPairEquiv

private def ZPair.val (z : ZPair) : ℤ := (z.pos : ℤ) - (z.neg : ℤ)

private def ZPair.add (x y : ZPair) : ZPair := ⟨x.pos + y.pos, x.neg + y.neg⟩

private def ZPair.negate (x : ZPair) : ZPair := ⟨x.neg, x.pos⟩

private def ZPair.mul (x y : ZPair) : ZPair :=
  ⟨x.pos * y.pos + x.neg * y.neg, x.pos * y.neg + x.neg * y.pos⟩

private def ZPair.eqBool (x y : ZPair) : Bool := decide (x.pos + y.neg = y.pos + x.neg)

private theorem ZPair.val_add (x y : ZPair) : (x.add y).val = x.val + y.val := by
  simp only [ZPair.val, ZPair.add, Nat.cast_add]
  omega

private theorem ZPair.val_negate (x : ZPair) : x.negate.val = -x.val := by
  simp only [ZPair.val, ZPair.negate]
  omega

private theorem ZPair.val_mul (x y : ZPair) : (x.mul y).val = x.val * y.val := by
  simp only [ZPair.val, ZPair.mul, Nat.cast_add, Nat.cast_mul]
  grind

private theorem ZPair.eqBool_eq_true_iff (x y : ZPair) :
    x.eqBool y = true ↔ x.val = y.val := by
  simp only [ZPair.eqBool, ZPair.val, decide_eq_true_eq]
  omega

private theorem primrec_zPair_pos : Primrec ZPair.pos :=
  Primrec.fst.comp (Primrec.of_equiv (e := zPairEquiv))

private theorem primrec_zPair_neg : Primrec ZPair.neg :=
  Primrec.snd.comp (Primrec.of_equiv (e := zPairEquiv))

private theorem primrec_zPair_mk {α : Type*} [Primcodable α] {fp fn : α → ℕ}
    (hp : Primrec fp) (hn : Primrec fn) : Primrec fun a => ZPair.mk (fp a) (fn a) :=
  (Primrec.of_equiv_symm (e := zPairEquiv)).comp (Primrec.pair hp hn)

private theorem primrec_zPair_add {α : Type*} [Primcodable α] {fx fy : α → ZPair}
    (hx : Primrec fx) (hy : Primrec fy) : Primrec fun a => (fx a).add (fy a) :=
  primrec_zPair_mk
    (Primrec.nat_add.comp (primrec_zPair_pos.comp hx) (primrec_zPair_pos.comp hy))
    (Primrec.nat_add.comp (primrec_zPair_neg.comp hx) (primrec_zPair_neg.comp hy))

private theorem primrec_zPair_negate {α : Type*} [Primcodable α] {fx : α → ZPair}
    (hx : Primrec fx) : Primrec fun a => (fx a).negate :=
  primrec_zPair_mk (primrec_zPair_neg.comp hx) (primrec_zPair_pos.comp hx)

private theorem primrec_zPair_mul {α : Type*} [Primcodable α] {fx fy : α → ZPair}
    (hx : Primrec fx) (hy : Primrec fy) : Primrec fun a => (fx a).mul (fy a) :=
  primrec_zPair_mk
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (primrec_zPair_pos.comp hx) (primrec_zPair_pos.comp hy))
      (Primrec.nat_mul.comp (primrec_zPair_neg.comp hx) (primrec_zPair_neg.comp hy)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (primrec_zPair_pos.comp hx) (primrec_zPair_neg.comp hy))
      (Primrec.nat_mul.comp (primrec_zPair_neg.comp hx) (primrec_zPair_pos.comp hy)))

private theorem primrec_zPair_eqBool {α : Type*} [Primcodable α] {fx fy : α → ZPair}
    (hx : Primrec fx) (hy : Primrec fy) : Primrec fun a => (fx a).eqBool (fy a) :=
  (Primrec.eq.comp
    (Primrec.nat_add.comp (primrec_zPair_pos.comp hx) (primrec_zPair_neg.comp hy))
    (Primrec.nat_add.comp (primrec_zPair_pos.comp hy) (primrec_zPair_neg.comp hx))).decide

/-! ### Concrete multivariate integer polynomials -/

private structure RawTerm where
  exp : List ℕ
  coeff : ZPair
deriving DecidableEq

private def rawTermEquiv : RawTerm ≃ List ℕ × ZPair where
  toFun t := (t.exp, t.coeff)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Primcodable RawTerm :=
  Primcodable.ofEquiv _ rawTermEquiv

private theorem primrec_rawTerm_exp : Primrec RawTerm.exp :=
  Primrec.fst.comp (Primrec.of_equiv (e := rawTermEquiv))

private theorem primrec_rawTerm_coeff : Primrec RawTerm.coeff :=
  Primrec.snd.comp (Primrec.of_equiv (e := rawTermEquiv))

private theorem primrec_rawTerm_mk {α : Type*} [Primcodable α] {fe : α → List ℕ} {fc : α → ZPair}
    (he : Primrec fe) (hc : Primrec fc) : Primrec fun a => RawTerm.mk (fe a) (fc a) :=
  (Primrec.of_equiv_symm (e := rawTermEquiv)).comp (Primrec.pair he hc)

private abbrev RawPoly := List RawTerm

private def normExp (M : ℕ) (e : List ℕ) : List ℕ :=
  (List.range M).map fun v => e.getD v 0

private def addExp (M : ℕ) (e₁ e₂ : List ℕ) : List ℕ :=
  (List.range M).map fun v => e₁.getD v 0 + e₂.getD v 0

private def varExp (M v : ℕ) : List ℕ :=
  (List.range M).map fun i => if i = v then 1 else 0

private def rawPolyOne : RawPoly := [⟨[], ⟨1, 0⟩⟩]

private def rawPolyVar (M v : ℕ) : RawPoly := [⟨varExp M v, ⟨1, 0⟩⟩]

private def rawPolyNeg (p : RawPoly) : RawPoly :=
  p.map fun t => ⟨t.exp, t.coeff.negate⟩

private def rawPolyMul (M : ℕ) (p q : RawPoly) : RawPoly :=
  p.flatMap fun t₁ => q.map fun t₂ => ⟨addExp M t₁.exp t₂.exp, t₁.coeff.mul t₂.coeff⟩

private def rawPolyCoeff (M : ℕ) (p : RawPoly) (m : List ℕ) : ZPair :=
  p.foldr (fun t acc => if normExp M t.exp = normExp M m then t.coeff.add acc else acc) ⟨0, 0⟩

private def rawPolyEqBool (M : ℕ) (p q : RawPoly) : Bool :=
  (p.map RawTerm.exp ++ q.map RawTerm.exp).all fun m =>
    (rawPolyCoeff M p m).eqBool (rawPolyCoeff M q m)

private noncomputable def expToFinsupp (M : ℕ) (e : List ℕ) : Fin M →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => e.getD v.val 0

private theorem expToFinsupp_apply (M : ℕ) (e : List ℕ) (v : Fin M) :
    expToFinsupp M e v = e.getD v.val 0 :=
  rfl

private theorem expToFinsupp_eq_iff (M : ℕ) (e₁ e₂ : List ℕ) :
    expToFinsupp M e₁ = expToFinsupp M e₂ ↔ normExp M e₁ = normExp M e₂ := by
  rw [Finsupp.ext_iff, normExp, normExp, List.ext_getElem_iff]
  simp only [List.length_map, List.length_range, true_and, List.getElem_map, List.getElem_range]
  exact ⟨fun h i hi _ => h ⟨i, hi⟩, fun h v => h v.val v.isLt v.isLt⟩

private theorem expToFinsupp_nil (M : ℕ) : expToFinsupp M [] = 0 := by
  ext v
  simp [expToFinsupp_apply]

private theorem expToFinsupp_addExp (M : ℕ) (e₁ e₂ : List ℕ) :
    expToFinsupp M (addExp M e₁ e₂) = expToFinsupp M e₁ + expToFinsupp M e₂ := by
  ext v
  simp [expToFinsupp_apply, addExp, List.getD_eq_getElem?_getD, v.isLt]

private theorem expToFinsupp_varExp {M v : ℕ} (hv : v < M) :
    expToFinsupp M (varExp M v) = Finsupp.single ⟨v, hv⟩ 1 := by
  ext w
  simp only [expToFinsupp_apply, varExp, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range w.isLt, Option.map_some, Option.getD_some, Finsupp.single_apply]
  by_cases hw : w.val = v
  · have hEq : (⟨v, hv⟩ : Fin M) = w := Fin.ext hw.symm
    simp [hw, hEq]
  · have hNe : (⟨v, hv⟩ : Fin M) ≠ w := fun h => hw (congrArg Fin.val h).symm
    simp [hw, hNe.symm]

private noncomputable def rawPolyToMv (M : ℕ) (p : RawPoly) : MvPolynomial (Fin M) ℤ :=
  (p.map fun t => MvPolynomial.monomial (expToFinsupp M t.exp) t.coeff.val).sum

private theorem rawPolyToMv_nil (M : ℕ) : rawPolyToMv M [] = 0 := rfl

private theorem rawPolyToMv_cons (M : ℕ) (t : RawTerm) (p : RawPoly) :
    rawPolyToMv M (t :: p) =
      MvPolynomial.monomial (expToFinsupp M t.exp) t.coeff.val + rawPolyToMv M p :=
  rfl

private theorem rawPolyToMv_one (M : ℕ) : rawPolyToMv M rawPolyOne = 1 := by
  simp only [rawPolyOne, rawPolyToMv_cons, rawPolyToMv_nil, add_zero, expToFinsupp_nil, ZPair.val,
    Nat.cast_one, Nat.cast_zero, sub_zero, MvPolynomial.monomial_zero', map_one]

private theorem rawPolyToMv_var {M v : ℕ} (hv : v < M) :
    rawPolyToMv M (rawPolyVar M v) = MvPolynomial.X ⟨v, hv⟩ := by
  simp only [rawPolyVar, rawPolyToMv_cons, rawPolyToMv_nil, add_zero, expToFinsupp_varExp hv,
    ZPair.val, Nat.cast_one, Nat.cast_zero, sub_zero, MvPolynomial.X]

private theorem rawPolyToMv_append (M : ℕ) (p q : RawPoly) :
    rawPolyToMv M (p ++ q) = rawPolyToMv M p + rawPolyToMv M q := by
  simp only [rawPolyToMv, List.map_append, List.sum_append]

private theorem rawPolyToMv_neg (M : ℕ) (p : RawPoly) :
    rawPolyToMv M (rawPolyNeg p) = -rawPolyToMv M p := by
  induction p with
  | nil => simp [rawPolyNeg, rawPolyToMv_nil]
  | cons t p ih =>
    rw [rawPolyNeg, List.map_cons, rawPolyToMv_cons, ZPair.val_negate, map_neg, ← rawPolyNeg, ih,
      rawPolyToMv_cons, neg_add]

private theorem rawPolyToMv_mul (M : ℕ) (p q : RawPoly) :
    rawPolyToMv M (rawPolyMul M p q) = rawPolyToMv M p * rawPolyToMv M q := by
  induction p with
  | nil => simp [rawPolyMul, rawPolyToMv_nil]
  | cons t₁ p ih =>
    have hsingle : ∀ r : RawPoly,
        rawPolyToMv M (r.map fun t₂ => ⟨addExp M t₁.exp t₂.exp, t₁.coeff.mul t₂.coeff⟩) =
          MvPolynomial.monomial (expToFinsupp M t₁.exp) t₁.coeff.val * rawPolyToMv M r := by
      intro r
      induction r with
      | nil => simp [rawPolyToMv_nil]
      | cons t₂ r ihr =>
        simp only [List.map_cons, rawPolyToMv_cons, expToFinsupp_addExp, ZPair.val_mul, mul_add,
          MvPolynomial.monomial_mul_monomial, ihr]
    rw [rawPolyMul, List.flatMap_cons, rawPolyToMv_append, hsingle, ← rawPolyMul, ih,
      rawPolyToMv_cons, add_mul]

private theorem coeff_rawPolyToMv (M : ℕ) (p : RawPoly) (m : List ℕ) :
    (rawPolyToMv M p).coeff (expToFinsupp M m) = (rawPolyCoeff M p m).val := by
  induction p with
  | nil => simp [rawPolyToMv_nil, rawPolyCoeff, ZPair.val]
  | cons t p ih =>
    rw [rawPolyToMv_cons, AddMonoidAlgebra.coeff_add, add_apply,
      MvPolynomial.coeff_monomial, rawPolyCoeff, List.foldr_cons, ← rawPolyCoeff]
    by_cases h : expToFinsupp M t.exp = expToFinsupp M m
    · have hn : normExp M t.exp = normExp M m := (expToFinsupp_eq_iff M _ _).mp h
      simp only [h, hn, ↓reduceIte, ZPair.val_add, ih]
    · have hn : normExp M t.exp ≠ normExp M m := mt (expToFinsupp_eq_iff M _ _).mpr h
      simp only [Ne.symm h, hn, ↓reduceIte, zero_add, ih]

private theorem rawPolyCoeff_eq_zero_of_notMem (M : ℕ) (p : RawPoly) (m : List ℕ)
    (h : ∀ t ∈ p, normExp M t.exp ≠ normExp M m) :
    rawPolyCoeff M p m = ⟨0, 0⟩ := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [rawPolyCoeff, List.foldr_cons, h t List.mem_cons_self, ↓reduceIte]
    exact ih fun u hu => h u (List.mem_cons_of_mem _ hu)

private def finsuppToExp {M : ℕ} (s : Fin M →₀ ℕ) : List ℕ :=
  (List.range M).map fun i => if h : i < M then s ⟨i, h⟩ else 0

private theorem expToFinsupp_finsuppToExp {M : ℕ} (s : Fin M →₀ ℕ) :
    expToFinsupp M (finsuppToExp s) = s := by
  ext v
  simp [expToFinsupp_apply, finsuppToExp, List.getD_eq_getElem?_getD, v.isLt]

private theorem rawPolyEqBool_eq_true_iff (M : ℕ) (p q : RawPoly) :
    rawPolyEqBool M p q = true ↔ rawPolyToMv M p = rawPolyToMv M q := by
  simp only [rawPolyEqBool, List.all_eq_true, List.mem_append, List.mem_map,
    ZPair.eqBool_eq_true_iff]
  constructor
  · intro hall
    apply MvPolynomial.ext
    intro s
    set m := finsuppToExp s
    have hm : expToFinsupp M m = s := expToFinsupp_finsuppToExp s
    rw [← hm, coeff_rawPolyToMv, coeff_rawPolyToMv]
    by_cases h : ∃ t ∈ p ++ q, normExp M t.exp = normExp M m
    · obtain ⟨t, ht, hte⟩ := h
      have hmt : expToFinsupp M t.exp = expToFinsupp M m := (expToFinsupp_eq_iff M _ _).mpr hte
      rw [← coeff_rawPolyToMv, ← coeff_rawPolyToMv, ← hmt, coeff_rawPolyToMv, coeff_rawPolyToMv]
      rcases List.mem_append.mp ht with htp | htq
      · exact hall t.exp (Or.inl ⟨t, htp, rfl⟩)
      · exact hall t.exp (Or.inr ⟨t, htq, rfl⟩)
    · push Not at h
      rw [rawPolyCoeff_eq_zero_of_notMem M p m fun t ht => h t (List.mem_append_left q ht),
        rawPolyCoeff_eq_zero_of_notMem M q m fun t ht => h t (List.mem_append_right p ht)]
  · intro heq m _
    rw [← coeff_rawPolyToMv, ← coeff_rawPolyToMv, heq]

private theorem exists_rawPolyToMv_eq {M : ℕ} (P : MvPolynomial (Fin M) ℤ) :
    ∃ p : RawPoly, rawPolyToMv M p = P := by
  classical
  let toTerm : (Fin M →₀ ℕ) → RawTerm := fun s =>
    ⟨finsuppToExp s, ⟨(P.coeff s).toNat, (-(P.coeff s)).toNat⟩⟩
  refine ⟨P.support.toList.map toTerm, ?_⟩
  conv_rhs => rw [P.as_sum]
  rw [rawPolyToMv, List.map_map, Finset.sum_eq_multiset_sum, ← Finset.coe_toList,
    Multiset.map_coe, Multiset.sum_coe]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  dsimp only [Function.comp_apply, toTerm]
  rw [expToFinsupp_finsuppToExp]
  congr 1
  simp only [ZPair.val]
  omega

/-! ### Primitive recursiveness of concrete polynomial operations -/

private theorem primrec_normExp {α : Type*} [Primcodable α] {fM : α → ℕ} {fe : α → List ℕ}
    (hM : Primrec fM) (he : Primrec fe) : Primrec fun a => normExp (fM a) (fe a) :=
  Primrec.list_map (Primrec.list_range.comp hM)
    ((Primrec.list_getD 0).comp (he.comp Primrec.fst) Primrec.snd)

private theorem primrec_addExp {α : Type*} [Primcodable α] {fM : α → ℕ} {fe₁ fe₂ : α → List ℕ}
    (hM : Primrec fM) (he₁ : Primrec fe₁) (he₂ : Primrec fe₂) :
    Primrec fun a => addExp (fM a) (fe₁ a) (fe₂ a) :=
  Primrec.list_map (Primrec.list_range.comp hM)
    (Primrec.nat_add.comp
      ((Primrec.list_getD 0).comp (he₁.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp (he₂.comp Primrec.fst) Primrec.snd))

private theorem primrec_varExp {α : Type*} [Primcodable α] {fM fv : α → ℕ}
    (hM : Primrec fM) (hv : Primrec fv) : Primrec fun a => varExp (fM a) (fv a) :=
  Primrec.list_map (Primrec.list_range.comp hM)
    (Primrec.ite (Primrec.eq.comp Primrec.snd (hv.comp Primrec.fst))
      (Primrec.const 1) (Primrec.const 0))

private theorem primrec_rawPolyNeg {α : Type*} [Primcodable α] {fp : α → RawPoly}
    (hp : Primrec fp) : Primrec fun a => rawPolyNeg (fp a) :=
  Primrec.list_map hp
    (primrec_rawTerm_mk
      (primrec_rawTerm_exp.comp Primrec.snd)
      (primrec_zPair_negate (primrec_rawTerm_coeff.comp Primrec.snd)))

private theorem primrec_rawPolyMul {α : Type*} [Primcodable α] {fM : α → ℕ} {fp fq : α → RawPoly}
    (hM : Primrec fM) (hp : Primrec fp) (hq : Primrec fq) :
    Primrec fun a => rawPolyMul (fM a) (fp a) (fq a) :=
  Primrec.list_flatMap hp
    (Primrec.list_map (hq.comp Primrec.fst)
      (primrec_rawTerm_mk
        (primrec_addExp (hM.comp (Primrec.fst.comp Primrec.fst))
          (primrec_rawTerm_exp.comp (Primrec.snd.comp Primrec.fst))
          (primrec_rawTerm_exp.comp Primrec.snd))
        (primrec_zPair_mul
          (primrec_rawTerm_coeff.comp (Primrec.snd.comp Primrec.fst))
          (primrec_rawTerm_coeff.comp Primrec.snd))))

private theorem primrec_rawPolyCoeff {α : Type*} [Primcodable α] {fM : α → ℕ}
    {fp : α → RawPoly} {fm : α → List ℕ}
    (hM : Primrec fM) (hp : Primrec fp) (hm : Primrec fm) :
    Primrec fun a => rawPolyCoeff (fM a) (fp a) (fm a) :=
  Primrec.list_foldr hp (Primrec.const (ZPair.mk 0 0))
    (Primrec.to₂ <| Primrec.ite
      (Primrec.eq.comp
        (primrec_normExp (hM.comp Primrec.fst)
          (primrec_rawTerm_exp.comp (Primrec.fst.comp Primrec.snd)))
        (primrec_normExp (hM.comp Primrec.fst) (hm.comp Primrec.fst)))
      (primrec_zPair_add
        (primrec_rawTerm_coeff.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

private theorem primrec_rawPolyEqBool {α : Type*} [Primcodable α] {fM : α → ℕ}
    {fp fq : α → RawPoly} (hM : Primrec fM) (hp : Primrec fp) (hq : Primrec fq) :
    Primrec fun a => rawPolyEqBool (fM a) (fp a) (fq a) :=
  Primrec.list_all
    (Primrec.list_append.comp
      (Primrec.list_map hp (primrec_rawTerm_exp.comp Primrec.snd))
      (Primrec.list_map hq (primrec_rawTerm_exp.comp Primrec.snd)))
    (primrec_zPair_eqBool
      (primrec_rawPolyCoeff (hM.comp Primrec.fst) (hp.comp Primrec.fst) Primrec.snd)
      (primrec_rawPolyCoeff (hM.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd))

/-! ### Concrete `2 × 2` polynomial matrices -/

private structure RawMat2 where
  a00 : RawPoly
  a01 : RawPoly
  a10 : RawPoly
  a11 : RawPoly

private structure RawRow2 where
  c0 : RawPoly
  c1 : RawPoly

private def rawRow2Equiv : RawRow2 ≃ RawPoly × RawPoly where
  toFun r := (r.c0, r.c1)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Primcodable RawRow2 :=
  Primcodable.ofEquiv _ rawRow2Equiv

private def rawMat2Equiv : RawMat2 ≃ RawRow2 × RawRow2 where
  toFun A := (⟨A.a00, A.a01⟩, ⟨A.a10, A.a11⟩)
  invFun p := ⟨p.1.c0, p.1.c1, p.2.c0, p.2.c1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Primcodable RawMat2 :=
  Primcodable.ofEquiv _ rawMat2Equiv

private def RawMat2.entry (A : RawMat2) (i j : Fin 2) : RawPoly :=
  match i.val, j.val with
  | 0, 0 => A.a00
  | 0, _ => A.a01
  | _, 0 => A.a10
  | _, _ => A.a11

private def RawMat2.getIdx (A : RawMat2) (idx : ℕ) : RawPoly :=
  match idx with
  | 0 => A.a00
  | 1 => A.a01
  | 2 => A.a10
  | _ => A.a11

private theorem RawMat2.getIdx_eq_entry (A : RawMat2) (i j : Fin 2) :
    A.getIdx (2 * i.val + j.val) = A.entry i j := by
  fin_cases i <;> fin_cases j <;> rfl

private def RawMat2.one : RawMat2 :=
  ⟨rawPolyOne, [], [], rawPolyOne⟩

private def RawMat2.mul (M : ℕ) (A B : RawMat2) : RawMat2 :=
  ⟨rawPolyMul M A.a00 B.a00 ++ rawPolyMul M A.a01 B.a10,
   rawPolyMul M A.a00 B.a01 ++ rawPolyMul M A.a01 B.a11,
   rawPolyMul M A.a10 B.a00 ++ rawPolyMul M A.a11 B.a10,
   rawPolyMul M A.a10 B.a01 ++ rawPolyMul M A.a11 B.a11⟩

private def RawMat2.sub (A B : RawMat2) : RawMat2 :=
  ⟨A.a00 ++ rawPolyNeg B.a00, A.a01 ++ rawPolyNeg B.a01,
   A.a10 ++ rawPolyNeg B.a10, A.a11 ++ rawPolyNeg B.a11⟩

private theorem RawMat2.mul_entry_toMv (M : ℕ) (A B : RawMat2) (i j : Fin 2) :
    rawPolyToMv M ((A.mul M B).entry i j) =
      ∑ r : Fin 2, rawPolyToMv M (A.entry i r) * rawPolyToMv M (B.entry r j) := by
  fin_cases i <;> fin_cases j <;>
    simp [RawMat2.mul, RawMat2.entry, Fin.sum_univ_two, rawPolyToMv_append, rawPolyToMv_mul]

private def rawLetterMat (k : ℕ) (side : Bool) (a : ℕ) : RawMat2 :=
  let base := (if side then 4 * k else 0) + 4 * a
  let M := 8 * k
  ⟨rawPolyVar M base, rawPolyVar M (base + 1),
   rawPolyVar M (base + 2), rawPolyVar M (base + 3)⟩

private def rawWordMat (k : ℕ) (side : Bool) (w : List ℕ) : RawMat2 :=
  w.foldr (fun a acc => RawMat2.mul (8 * k) (rawLetterMat k side a) acc) RawMat2.one

private theorem rawWordMat_toMv {k : ℕ} (side : Bool) (w : List (Fin k)) :
    ∀ i j : Fin 2,
      rawPolyToMv (8 * k) ((rawWordMat k side (w.map Fin.val)).entry i j) =
        symWordMat side w i j := by
  induction w with
  | nil =>
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [rawWordMat, RawMat2.one, RawMat2.entry, rawPolyToMv_one, rawPolyToMv_nil]
  | cons a w ih =>
    intro i j
    have hlet (r c : Fin 2) :
        rawPolyToMv (8 * k) ((rawLetterMat k side a.val).entry r c) =
          symLetterMat side a r c := by
      have hEntry : (rawLetterMat k side a.val).entry r c =
          rawPolyVar (8 * k) (varIdx side a r c).val := by
        fin_cases r <;> fin_cases c <;> simp [rawLetterMat, RawMat2.entry, varIdx]
      rw [hEntry, rawPolyToMv_var (varIdx side a r c).isLt]
      rfl
    rw [rawWordMat, List.map_cons, List.foldr_cons, ← rawWordMat, RawMat2.mul_entry_toMv,
      symWordMat_cons, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ => by rw [hlet i r, ih r j]

private theorem primrec_rawRow2_c0 : Primrec RawRow2.c0 :=
  Primrec.fst.comp (Primrec.of_equiv (e := rawRow2Equiv))

private theorem primrec_rawRow2_c1 : Primrec RawRow2.c1 :=
  Primrec.snd.comp (Primrec.of_equiv (e := rawRow2Equiv))

private theorem primrec_rawRow2_mk {α : Type*} [Primcodable α] {f0 f1 : α → RawPoly}
    (h0 : Primrec f0) (h1 : Primrec f1) : Primrec fun a => RawRow2.mk (f0 a) (f1 a) :=
  (Primrec.of_equiv_symm (e := rawRow2Equiv)).comp (Primrec.pair h0 h1)

private theorem primrec_rawMat2_a00 : Primrec RawMat2.a00 :=
  primrec_rawRow2_c0.comp (Primrec.fst.comp (Primrec.of_equiv (e := rawMat2Equiv)))

private theorem primrec_rawMat2_a01 : Primrec RawMat2.a01 :=
  primrec_rawRow2_c1.comp (Primrec.fst.comp (Primrec.of_equiv (e := rawMat2Equiv)))

private theorem primrec_rawMat2_a10 : Primrec RawMat2.a10 :=
  primrec_rawRow2_c0.comp (Primrec.snd.comp (Primrec.of_equiv (e := rawMat2Equiv)))

private theorem primrec_rawMat2_a11 : Primrec RawMat2.a11 :=
  primrec_rawRow2_c1.comp (Primrec.snd.comp (Primrec.of_equiv (e := rawMat2Equiv)))

private theorem primrec_rawMat2_mk {α : Type*} [Primcodable α] {f00 f01 f10 f11 : α → RawPoly}
    (h00 : Primrec f00) (h01 : Primrec f01) (h10 : Primrec f10) (h11 : Primrec f11) :
    Primrec fun a => RawMat2.mk (f00 a) (f01 a) (f10 a) (f11 a) :=
  (Primrec.of_equiv_symm (e := rawMat2Equiv)).comp
    (Primrec.pair (primrec_rawRow2_mk h00 h01) (primrec_rawRow2_mk h10 h11))

private theorem primrec_rawMat2_getIdx {α : Type*} [Primcodable α] {fA : α → RawMat2}
    {fidx : α → ℕ} (hA : Primrec fA) (hidx : Primrec fidx) :
    Primrec fun a => (fA a).getIdx (fidx a) := by
  have h : Primrec fun a =>
      if fidx a = 0 then (fA a).a00 else if fidx a = 1 then (fA a).a01
      else if fidx a = 2 then (fA a).a10 else (fA a).a11 :=
    Primrec.ite (Primrec.eq.comp hidx (Primrec.const 0)) (primrec_rawMat2_a00.comp hA)
      (Primrec.ite (Primrec.eq.comp hidx (Primrec.const 1)) (primrec_rawMat2_a01.comp hA)
        (Primrec.ite (Primrec.eq.comp hidx (Primrec.const 2)) (primrec_rawMat2_a10.comp hA)
          (primrec_rawMat2_a11.comp hA)))
  exact h.of_eq fun a => by cases fidx a with | zero => rfl | succ n =>
    rcases n with _ | _ | _ <;> rfl

private theorem primrec_rawMat2_mul {α : Type*} [Primcodable α] {fM : α → ℕ}
    {fA fB : α → RawMat2} (hM : Primrec fM) (hA : Primrec fA) (hB : Primrec fB) :
    Primrec fun a => RawMat2.mul (fM a) (fA a) (fB a) := by
  have mulP : ∀ (pA pB : RawMat2 → RawPoly), Primrec pA → Primrec pB →
      Primrec fun a => rawPolyMul (fM a) (pA (fA a)) (pB (fB a)) :=
    fun pA pB hpA hpB => primrec_rawPolyMul hM (hpA.comp hA) (hpB.comp hB)
  exact primrec_rawMat2_mk
    (Primrec.list_append.comp (mulP _ _ primrec_rawMat2_a00 primrec_rawMat2_a00)
      (mulP _ _ primrec_rawMat2_a01 primrec_rawMat2_a10))
    (Primrec.list_append.comp (mulP _ _ primrec_rawMat2_a00 primrec_rawMat2_a01)
      (mulP _ _ primrec_rawMat2_a01 primrec_rawMat2_a11))
    (Primrec.list_append.comp (mulP _ _ primrec_rawMat2_a10 primrec_rawMat2_a00)
      (mulP _ _ primrec_rawMat2_a11 primrec_rawMat2_a10))
    (Primrec.list_append.comp (mulP _ _ primrec_rawMat2_a10 primrec_rawMat2_a01)
      (mulP _ _ primrec_rawMat2_a11 primrec_rawMat2_a11))

private theorem primrec_rawMat2_sub {α : Type*} [Primcodable α] {fA fB : α → RawMat2}
    (hA : Primrec fA) (hB : Primrec fB) : Primrec fun a => RawMat2.sub (fA a) (fB a) :=
  primrec_rawMat2_mk
    (Primrec.list_append.comp (primrec_rawMat2_a00.comp hA)
      (primrec_rawPolyNeg (primrec_rawMat2_a00.comp hB)))
    (Primrec.list_append.comp (primrec_rawMat2_a01.comp hA)
      (primrec_rawPolyNeg (primrec_rawMat2_a01.comp hB)))
    (Primrec.list_append.comp (primrec_rawMat2_a10.comp hA)
      (primrec_rawPolyNeg (primrec_rawMat2_a10.comp hB)))
    (Primrec.list_append.comp (primrec_rawMat2_a11.comp hA)
      (primrec_rawPolyNeg (primrec_rawMat2_a11.comp hB)))

private theorem primrec_rawLetterMat {α : Type*} [Primcodable α] (side : Bool)
    {fk fa : α → ℕ} (hk : Primrec fk) (ha : Primrec fa) :
    Primrec fun x => rawLetterMat (fk x) side (fa x) := by
  have hM : Primrec fun x => 8 * fk x := Primrec.nat_mul.comp (Primrec.const 8) hk
  have hbase : Primrec fun x => (if side then 4 * fk x else 0) + 4 * fa x :=
    Primrec.nat_add.comp
      (by cases side
          · exact Primrec.const 0
          · exact Primrec.nat_mul.comp (Primrec.const 4) hk)
      (Primrec.nat_mul.comp (Primrec.const 4) ha)
  have hvar : ∀ d : ℕ, Primrec fun x =>
      rawPolyVar (8 * fk x) (((if side then 4 * fk x else 0) + 4 * fa x) + d) := fun d =>
    Primrec.list_cons.comp
      (primrec_rawTerm_mk
        (primrec_varExp hM (Primrec.nat_add.comp hbase (Primrec.const d)))
        (Primrec.const (ZPair.mk 1 0)))
      (Primrec.const [])
  exact (primrec_rawMat2_mk (hvar 0) (hvar 1) (hvar 2) (hvar 3)).of_eq fun x => by
    simp [rawLetterMat]

private theorem primrec_rawWordMat {α : Type*} [Primcodable α] (side : Bool)
    {fk : α → ℕ} {fw : α → List ℕ} (hk : Primrec fk) (hw : Primrec fw) :
    Primrec fun x => rawWordMat (fk x) side (fw x) :=
  Primrec.list_foldr hw (Primrec.const RawMat2.one)
    (Primrec.to₂ <| primrec_rawMat2_mul
      (Primrec.nat_mul.comp (Primrec.const 8) (hk.comp Primrec.fst))
      (primrec_rawLetterMat side (hk.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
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

private def isValidTable (l : List (List ℕ)) : Prop :=
  (decide (2 ≤ l.length) && decide (l.length % 2 = 0) &&
    l.all fun w => w.all fun a => decide (a < (l.length - 2) / 2)) = true

private instance : DecidablePred isValidTable :=
  fun _ => inferInstanceAs (Decidable (_ = true))

private theorem primrecPred_isValidTable : PrimrecPred isValidTable := by
  have hk : Primrec fun l : List (List ℕ) => (l.length - 2) / 2 :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 2))
      (Primrec.const 2)
  have h1 : Primrec fun l : List (List ℕ) => decide (2 ≤ l.length) :=
    (Primrec.nat_le.comp (Primrec.const 2) Primrec.list_length).decide
  have h2 : Primrec fun l : List (List ℕ) => decide (l.length % 2 = 0) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.list_length (Primrec.const 2))
      (Primrec.const 0)).decide
  have h3 : Primrec fun l : List (List ℕ) =>
      l.all fun w => w.all fun a => decide (a < (l.length - 2) / 2) :=
    Primrec.list_all Primrec.id
      (Primrec.list_all Primrec.snd
        (Primrec.nat_lt.comp Primrec.snd (hk.comp (Primrec.fst.comp Primrec.fst))).decide)
  exact Primrec.eq.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) (Primrec.const true)

private def problemToTable (p : D0LSeqEquivProblem) : List (List ℕ) :=
  p.fst.axiomWord.map Fin.val :: p.snd.axiomWord.map Fin.val ::
    ((List.ofFn fun a : Fin p.alphabetSize => (p.fst.morphism [a]).map Fin.val) ++
     (List.ofFn fun a : Fin p.alphabetSize => (p.snd.morphism [a]).map Fin.val))

private theorem problemToTable_length (p : D0LSeqEquivProblem) :
    (problemToTable p).length = 2 * p.alphabetSize + 2 := by
  simp only [problemToTable, List.length_cons, List.length_append, List.length_ofFn]
  omega

private theorem isValidTable_problemToTable (p : D0LSeqEquivProblem) :
    isValidTable (problemToTable p) := by
  have hlen := problemToTable_length p
  have hk : ((problemToTable p).length - 2) / 2 = p.alphabetSize := by omega
  have hallWord (w : List (Fin p.alphabetSize)) :
      ((w.map Fin.val).all fun a => decide (a < p.alphabetSize)) = true := by
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact decide_eq_true b.isLt
  have hallRules (G : D0LSystem (Fin p.alphabetSize)) :
      ((List.ofFn fun a : Fin p.alphabetSize => (G.morphism [a]).map Fin.val).all
        fun w => w.all fun a => decide (a < p.alphabetSize)) = true := by
    rw [List.all_eq_true]
    intro w hw
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hw
    exact hallWord (G.morphism [a])
  rw [isValidTable, hk]
  have hge : 2 ≤ (problemToTable p).length := by omega
  have heven : (problemToTable p).length % 2 = 0 := by omega
  simp only [hge, heven, decide_true, Bool.and_true, Bool.true_and]
  rw [problemToTable, List.all_cons, List.all_cons, List.all_append,
    hallWord, hallWord, hallRules, hallRules]
  rfl

private def wordToFin {k : ℕ} (w : List ℕ) (hw : ∀ a ∈ w, a < k) : List (Fin k) :=
  w.attach.map fun ⟨a, ha⟩ => ⟨a, hw a ha⟩

private theorem map_val_wordToFin {k : ℕ} (w : List ℕ) (hw : ∀ a ∈ w, a < k) :
    (wordToFin w hw).map Fin.val = w := by
  simp [wordToFin, List.map_map]

private def problemSide (p : D0LSeqEquivProblem) (side : Bool) : D0LSystem (Fin p.alphabetSize) :=
  if side then p.snd else p.fst

private theorem table_getElem_rule (p : D0LSeqEquivProblem) (side : Bool)
    (a : Fin p.alphabetSize) :
    (problemToTable p)[(if side then 2 + p.alphabetSize else 2) + a.val]'(by
      rw [problemToTable_length]
      cases side <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)) =
      ((problemSide p side).morphism [a]).map Fin.val := by
  cases side with
  | false =>
    have h : 2 + a.val = a.val + 1 + 1 := by omega
    simp only [problemToTable, problemSide, Bool.false_eq_true, ↓reduceIte, h,
      List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp [a.isLt]), List.getElem_ofFn]
  | true =>
    have h : 2 + p.alphabetSize + a.val = (p.alphabetSize + a.val) + 1 + 1 := by omega
    simp only [problemToTable, problemSide, ↓reduceIte, h, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp), List.getElem_ofFn]
    simp only [List.length_ofFn, Nat.add_sub_cancel_left, Fin.eta]

private theorem d0lSystem_fin_ext {k : ℕ} {G H : D0LSystem (Fin k)}
    (hax : G.axiomWord.map Fin.val = H.axiomWord.map Fin.val)
    (hr : ∀ a : Fin k, (G.morphism [a]).map Fin.val = (H.morphism [a]).map Fin.val) :
    G = H := by
  apply D0LSystem.ext
  · rw [_root_.Language.Hom.ext_iff']
    intro w
    rw [G.morphism.apply_eq_flatMap w, H.morphism.apply_eq_flatMap w]
    exact List.flatMap_congr fun a _ => List.map_injective_iff.mpr Fin.val_injective (hr a)
  · exact List.map_injective_iff.mpr Fin.val_injective hax

private theorem d0lSeqEquivProblem_ext {k₁ k₂ : ℕ}
    {G₁ G₂ : D0LSystem (Fin k₁)} {H₁ H₂ : D0LSystem (Fin k₂)}
    (hk : k₁ = k₂)
    (hax₁ : G₁.axiomWord.map Fin.val = H₁.axiomWord.map Fin.val)
    (hax₂ : G₂.axiomWord.map Fin.val = H₂.axiomWord.map Fin.val)
    (hr₁ : ∀ (i : ℕ) (h1 : i < k₁) (h2 : i < k₂),
      (G₁.morphism [⟨i, h1⟩]).map Fin.val = (H₁.morphism [⟨i, h2⟩]).map Fin.val)
    (hr₂ : ∀ (i : ℕ) (h1 : i < k₁) (h2 : i < k₂),
      (G₂.morphism [⟨i, h1⟩]).map Fin.val = (H₂.morphism [⟨i, h2⟩]).map Fin.val) :
    D0LSeqEquivProblem.mk k₁ G₁ G₂ = D0LSeqEquivProblem.mk k₂ H₁ H₂ := by
  subst hk
  exact congrArg₂ (D0LSeqEquivProblem.mk k₁)
    (d0lSystem_fin_ext hax₁ fun a => hr₁ a.val a.isLt a.isLt)
    (d0lSystem_fin_ext hax₂ fun a => hr₂ a.val a.isLt a.isLt)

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

private theorem problemOfTable_problemToTable (p : D0LSeqEquivProblem) :
    problemOfTable ⟨problemToTable p, isValidTable_problemToTable p⟩ = p := by
  have hlen := problemToTable_length p
  have hk : ((problemToTable p).length - 2) / 2 = p.alphabetSize := by omega
  refine d0lSeqEquivProblem_ext hk (map_val_wordToFin _ _) (map_val_wordToFin _ _) ?_ ?_
  · intro i h1 h2
    rw [_root_.Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, map_val_wordToFin]
    exact table_getElem_rule p false ⟨i, h2⟩
  · intro i h1 h2
    rw [_root_.Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, map_val_wordToFin]
    simpa only [hk, problemSide, ↓reduceIte] using table_getElem_rule p true ⟨i, h2⟩

private theorem problemToTable_problemOfTable (s : { l : List (List ℕ) // isValidTable l }) :
    (⟨problemToTable (problemOfTable s), isValidTable_problemToTable _⟩ :
      { l : List (List ℕ) // isValidTable l }) = s := by
  rcases s with ⟨l, hs⟩
  have hv : 2 ≤ l.length ∧ l.length % 2 = 0 := by
    have h := hs
    simp only [isValidTable, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  apply Subtype.ext
  dsimp only [problemToTable, problemOfTable]
  apply List.ext_getElem
  · simp only [List.length_cons, List.length_append, List.length_ofFn]
    omega
  · intro i hi₁ hi₂
    rcases i with _ | _ | i
    · exact map_val_wordToFin _ _
    · exact map_val_wordToFin _ _
    · set k := (l.length - 2) / 2 with hk_def
      change ((List.ofFn _ ++ List.ofFn _)[i]'(by
          simp only [List.length_append, List.length_ofFn]
          omega)) = l[i + 2]
      by_cases hlt : i < k
      · rw [List.getElem_append_left (by rw [List.length_ofFn, ← hk_def]; exact hlt),
          List.getElem_ofFn, _root_.Language.Hom.lift_eq_flatMap, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, map_val_wordToFin]
        congr 1
        dsimp only
        omega
      · rw [List.getElem_append_right (by rw [List.length_ofFn, ← hk_def]; omega),
          List.getElem_ofFn, _root_.Language.Hom.lift_eq_flatMap, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, map_val_wordToFin]
        simp only [List.length_ofFn]
        congr 1
        omega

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

private def tableAlphaSize (l : List (List ℕ)) : ℕ :=
  (l.length - 2) / 2

private theorem tableAlphaSize_problemToTable (p : D0LSeqEquivProblem) :
    tableAlphaSize (problemToTable p) = p.alphabetSize := by
  have hlen := problemToTable_length p
  dsimp only [tableAlphaSize]
  omega

private theorem primrec_tableAlphaSize {α : Type*} [Primcodable α] {fl : α → List (List ℕ)}
    (hl : Primrec fl) : Primrec fun a => tableAlphaSize (fl a) :=
  Primrec.nat_div.comp (Primrec.nat_sub.comp (Primrec.list_length.comp hl) (Primrec.const 2))
    (Primrec.const 2)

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
  constructor
  · intro ht
    have hax : ∀ side : Bool, Primrec fun x => ((problemSide (f x) side).axiomWord).map Fin.val :=
      fun side => ((Primrec.list_getD []).comp ht (Primrec.const (if side then 1 else 0))).of_eq
        fun x => by cases side <;> rfl
    have hrules : ∀ side : Bool,
        Primrec fun x =>
          List.ofFn fun a => ((problemSide (f x) side).morphism [a]).map Fin.val := by
      intro side
      have hoff : Primrec fun p : α × ℕ =>
          if side then 2 + tableAlphaSize (problemToTable (f p.1)) else 2 := by
        cases side
        · exact Primrec.const 2
        · exact Primrec.nat_add.comp (Primrec.const 2)
            (primrec_tableAlphaSize (ht.comp Primrec.fst))
      refine (Primrec.list_map (Primrec.list_range.comp (primrec_tableAlphaSize ht))
        (Primrec.to₂ <| (Primrec.list_getD []).comp (ht.comp Primrec.fst)
          (Primrec.nat_add.comp hoff Primrec.snd))).of_eq fun x => ?_
      apply List.ext_getElem
      · simp [tableAlphaSize_problemToTable]
      · intro i hi₁ hi₂
        simp only [List.length_map, List.length_range, tableAlphaSize_problemToTable] at hi₁
        have hlt : (if side then 2 + (f x).alphabetSize else 2) + i <
            (problemToTable (f x)).length := by
          rw [problemToTable_length]
          cases side <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
          tableAlphaSize_problemToTable, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
          Option.getD_some]
        exact table_getElem_rule (f x) side ⟨i, hi₁⟩
    exact ⟨hax false, hax true, hrules false, hrules true⟩
  · rintro ⟨hax₁, hax₂, hr₁, hr₂⟩
    exact Primrec.list_cons.comp hax₁
      (Primrec.list_cons.comp hax₂ (Primrec.list_append.comp hr₁ hr₂))

/-- A function `f : α → D0LSeqEquivProblem` is computable if and only if its axiom words and rule
tables (encoded as lists of natural numbers) are computable. -/
theorem D0LSeqEquivProblem.computable_iff {α : Type*} [Primcodable α]
    {f : α → D0LSeqEquivProblem} :
    Computable f ↔
      Computable (fun x => (f x).fst.axiomWord.map Fin.val) ∧
      Computable (fun x => (f x).snd.axiomWord.map Fin.val) ∧
      Computable (fun x => List.ofFn fun a => ((f x).fst.morphism [a]).map Fin.val) ∧
      Computable (fun x => List.ofFn fun a => ((f x).snd.morphism [a]).map Fin.val) := by
  constructor
  · intro hf
    obtain ⟨h1, h2, h3, h4⟩ := D0LSeqEquivProblem.primrec_iff.mp Primrec.id
    exact ⟨h1.to_comp.comp hf, h2.to_comp.comp hf, h3.to_comp.comp hf, h4.to_comp.comp hf⟩
  · rintro ⟨hax₁, hax₂, hr₁, hr₂⟩
    exact computable_problemToTable_iff.mpr <|
      Computable.list_cons.comp hax₁
        (Computable.list_cons.comp hax₂ (Computable.list_append.comp hr₁ hr₂))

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
  constructor
  · intro hf
    refine ⟨Primrec.snd.comp hf, ?_⟩
    have hrules : Primrec fun x => List.ofFn fun a : Fin k => (f x).morphism [a] :=
      Primrec.subtypeVal.comp (Primrec.fst.comp hf)
    refine ((Primrec.list_getD []).comp (hrules.comp Primrec.fst)
      (Primrec.fin_val.comp Primrec.snd)).of_eq fun ⟨x, a⟩ => ?_
    simp [List.getD_eq_getElem?_getD, a.isLt]
  · rintro ⟨hax, hr⟩
    have hrules : Primrec fun x => List.ofFn fun a : Fin k => (f x).morphism [a] :=
      (Primrec.list_map (Primrec.const (List.finRange k)) hr).of_eq fun x =>
        (List.ofFn_eq_map (f := fun a : Fin k => (f x).morphism [a])).symm
    exact Primrec.pair (Primrec.subtype_mk hrules) hax

/-- A function `f : α → D0LSystem (Fin k)` is computable if and only if its axiom word and
singleton morphism images are computable. -/
theorem D0LSystem.computable_fin_iff {α : Type*} [Primcodable α] {k : ℕ}
    {f : α → D0LSystem (Fin k)} :
    Computable f ↔
      Computable (fun x => (f x).axiomWord) ∧
      Computable₂ (fun x (a : Fin k) => (f x).morphism [a]) := by
  constructor
  · intro hf
    obtain ⟨hax, hr⟩ := D0LSystem.primrec_fin_iff.mp (Primrec.id (α := D0LSystem (Fin k)))
    exact ⟨hax.to_comp.comp hf, hr.to_comp.comp (hf.comp Computable.fst) Computable.snd⟩
  · rintro ⟨hax, hr⟩
    have hrules : Computable fun x => List.ofFn fun a : Fin k => (f x).morphism [a] :=
      Computable.list_ofFn fun a => hr.comp Computable.id (Computable.const a)
    have hpair : Computable fun x =>
        (List.ofFn fun a : Fin k => (f x).morphism [a], (f x).axiomWord) :=
      Computable.pair hrules hax
    exact (Computable.encode_iff (f := f)).mp (Computable.encode_iff.mpr hpair)

/-- Packaging a pair of D0L systems over a fixed finite alphabet `Fin k` into a
`D0LSeqEquivProblem` is primitive recursive. -/
theorem D0LSeqEquivProblem.primrec_mk (k : ℕ) :
    Primrec (fun p : D0LSystem (Fin k) × D0LSystem (Fin k) => D0LSeqEquivProblem.mk k p.1 p.2) := by
  obtain ⟨hax, hr⟩ := D0LSystem.primrec_fin_iff.mp (Primrec.id (α := D0LSystem (Fin k)))
  have haxVal : Primrec fun G : D0LSystem (Fin k) => G.axiomWord.map Fin.val :=
    Primrec.list_map hax (Primrec.to₂ (Primrec.fin_val.comp Primrec.snd))
  have hrVal : Primrec fun G : D0LSystem (Fin k) =>
      List.ofFn fun a : Fin k => (G.morphism [a]).map Fin.val :=
    (Primrec.list_map (Primrec.const (List.finRange k))
      (Primrec.to₂ <| Primrec.list_map hr (Primrec.to₂ (Primrec.fin_val.comp Primrec.snd)))).of_eq
      fun G => (List.ofFn_eq_map (f := fun a : Fin k => (G.morphism [a]).map Fin.val)).symm
  exact D0LSeqEquivProblem.primrec_iff.mpr
    ⟨haxVal.comp Primrec.fst, haxVal.comp Primrec.snd,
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
    have hlt : (if side then 2 + p.alphabetSize else 2) + a.val < (problemToTable p).length := by
      rw [problemToTable_length]
      cases side <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    rw [tableAlphaSize_problemToTable, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some, table_getElem_rule]

private def rawDiffMat (l : List (List ℕ)) (n : ℕ) : RawMat2 :=
  RawMat2.sub
    (rawWordMat (tableAlphaSize l) false (tableSeq false l n))
    (rawWordMat (tableAlphaSize l) true (tableSeq true l n))

private theorem rawDiffMat_toMv (p : D0LSeqEquivProblem) (n : ℕ) (i j : Fin 2) :
    rawPolyToMv (8 * p.alphabetSize) ((rawDiffMat (problemToTable p) n).entry i j) =
      diffMat p.fst p.snd n i j := by
  simp only [rawDiffMat, tableAlphaSize_problemToTable, tableSeq_problemToTable, problemSide,
    Bool.false_eq_true, ↓reduceIte]
  fin_cases i <;> fin_cases j <;>
  · simp only [RawMat2.sub, RawMat2.entry, rawPolyToMv_append, rawPolyToMv_neg, diffMat,
      Matrix.sub_apply, sub_eq_add_neg]
    rw [← rawWordMat_toMv false (p.fst.word n), ← rawWordMat_toMv true (p.snd.word n)]
    rfl

private def rawCheckDiverge (l : List (List ℕ)) (n : ℕ) : Bool :=
  decide (tableSeq false l n ≠ tableSeq true l n)

private theorem rawCheckDiverge_eq_true_iff (p : D0LSeqEquivProblem) (n : ℕ) :
    rawCheckDiverge (problemToTable p) n = true ↔ p.fst.word n ≠ p.snd.word n := by
  simp only [rawCheckDiverge, tableSeq_problemToTable, problemSide, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true_eq, ne_eq, (List.map_injective_iff.mpr Fin.val_injective).eq_iff]

private structure RawCert where
  bound : ℕ
  coeffs : List RawPoly

private def rawCertEquiv : RawCert ≃ ℕ × List RawPoly where
  toFun c := (c.bound, c.coeffs)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Primcodable RawCert :=
  Primcodable.ofEquiv _ rawCertEquiv

private def rawCertRhs (l : List (List ℕ)) (cert : RawCert) (idx : ℕ) : RawPoly :=
  let M := 8 * tableAlphaSize l
  (List.range (cert.bound + 1)).flatMap fun n =>
    let Dn := rawDiffMat l n
    (List.range 4).flatMap fun jdx =>
      rawPolyMul M (cert.coeffs.getD (16 * n + 4 * idx + jdx) []) (Dn.getIdx jdx)

private def rawCheckCert (l : List (List ℕ)) (cert : RawCert) : Bool :=
  let initOk := (List.range (cert.bound + 1)).all fun n =>
    decide (tableSeq false l n = tableSeq true l n)
  let Dnext := rawDiffMat l (cert.bound + 1)
  let idealOk := (List.range 4).all fun idx =>
    rawPolyEqBool (8 * tableAlphaSize l) (Dnext.getIdx idx) (rawCertRhs l cert idx)
  initOk && idealOk

private theorem rawPolyToMv_flatMap {α : Type*} (M : ℕ) (l : List α) (f : α → RawPoly) :
    rawPolyToMv M (l.flatMap f) = (l.map fun a => rawPolyToMv M (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, rawPolyToMv_append, List.map_cons, List.sum_cons, ih]

private theorem sum_fin4_eq_sum_fin2 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ r : Fin 4, f r.val = ∑ k : Fin 2, ∑ l : Fin 2, f (2 * k.val + l.val) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, add_assoc]

private theorem rawCertRhs_toMv (p : D0LSeqEquivProblem) (cert : RawCert) (i j : Fin 2) :
    rawPolyToMv (8 * p.alphabetSize) (rawCertRhs (problemToTable p) cert (2 * i.val + j.val)) =
      ∑ n : Fin (cert.bound + 1), ∑ k : Fin 2, ∑ l : Fin 2,
        rawPolyToMv (8 * p.alphabetSize)
          (cert.coeffs.getD (16 * n.val + 4 * (2 * i.val + j.val) + (2 * k.val + l.val)) []) *
          diffMat p.fst p.snd n.val k l := by
  rw [rawCertRhs, rawPolyToMv_flatMap, List.sum_map_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [rawPolyToMv_flatMap, List.sum_map_range, tableAlphaSize_problemToTable]
  refine (sum_fin4_eq_sum_fin2 fun jdx =>
    rawPolyToMv (8 * p.alphabetSize)
      (rawPolyMul (8 * p.alphabetSize)
        (cert.coeffs.getD (16 * n.val + 4 * (2 * i.val + j.val) + jdx) [])
        ((rawDiffMat (problemToTable p) n.val).getIdx jdx))).trans ?_
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [rawPolyToMv_mul, RawMat2.getIdx_eq_entry, rawDiffMat_toMv]

private theorem seqEquiv_iff_exists_rawCheckCert (p : D0LSeqEquivProblem) :
    p.fst.SeqEquiv p.snd ↔ ∃ cert : RawCert, rawCheckCert (problemToTable p) cert = true := by
  rw [seqEquiv_iff_exists_diffIdeal_stabilizes]
  constructor
  · rintro ⟨N, hinit, hstab⟩
    have hcoeff : ∀ i j : Fin 2,
        ∃ c : Fin (N + 1) → Fin 2 → Fin 2 → RawPoly,
          diffMat p.fst p.snd (N + 1) i j =
            ∑ n : Fin (N + 1), ∑ k : Fin 2, ∑ l : Fin 2,
              rawPolyToMv (8 * p.alphabetSize) (c n k l) * diffMat p.fst p.snd n.val k l := by
      intro i j
      obtain ⟨C, hC⟩ := (mem_diffIdeal_iff_exists_sum p.fst p.snd N _).mp (hstab i j)
      choose c hc using fun (n : Fin (N + 1)) (k l : Fin 2) => exists_rawPolyToMv_eq (C n k l)
      exact ⟨c, hC.trans (Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by rw [hc n k l])⟩
    choose c hc using hcoeff
    let qs : List RawPoly := (List.range (16 * (N + 1))).map fun pos =>
      if h : pos / 16 < N + 1 then
        let r := pos % 16
        c ⟨(r / 4) / 2, by omega⟩ ⟨(r / 4) % 2, by omega⟩
          ⟨pos / 16, h⟩ ⟨(r % 4) / 2, by omega⟩ ⟨r % 2, by omega⟩
      else []
    refine ⟨⟨N, qs⟩, ?_⟩
    simp only [rawCheckCert, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, tableAlphaSize_problemToTable]
    constructor
    · intro n hn
      simp only [tableSeq_problemToTable, problemSide, Bool.false_eq_true, ↓reduceIte,
        hinit n (Nat.le_of_lt_succ hn)]
    · intro idx hidx
      rw [rawPolyEqBool_eq_true_iff]
      let i : Fin 2 := ⟨idx / 2, by omega⟩
      let j : Fin 2 := ⟨idx % 2, by omega⟩
      have hij : 2 * i.val + j.val = idx := by
        dsimp only [i, j]
        omega
      rw [← hij, RawMat2.getIdx_eq_entry, rawDiffMat_toMv, rawCertRhs_toMv, hc i j]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => ?_
      congr 2
      set pos := 16 * n.val + 4 * (2 * i.val + j.val) + (2 * k.val + l.val)
      have hpos : pos < 16 * (N + 1) := by omega
      have hlt : pos / 16 < N + 1 := by omega
      simp only [qs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hpos,
        Option.map_some, Option.getD_some, dite_eq_left hlt]
      congr 1
      all_goals
        apply Fin.ext
        dsimp only
        omega
  · rintro ⟨cert, hok⟩
    simp only [rawCheckCert, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, tableAlphaSize_problemToTable] at hok
    refine ⟨cert.bound, fun n hn => ?_, fun i j => ?_⟩
    · have hmap := hok.1 n (Nat.lt_succ_of_le hn)
      simp only [tableSeq_problemToTable, problemSide, Bool.false_eq_true, ↓reduceIte] at hmap
      exact List.map_injective_iff.mpr Fin.val_injective hmap
    · have hidx := (rawPolyEqBool_eq_true_iff _ _ _).mp (hok.2 (2 * i.val + j.val) (by omega))
      rw [RawMat2.getIdx_eq_entry, rawDiffMat_toMv, rawCertRhs_toMv] at hidx
      exact (mem_diffIdeal_iff_exists_sum p.fst p.snd cert.bound _).mpr ⟨_, hidx⟩

/-! ### Primitive recursiveness of `rawCheckDiverge` and `rawCheckCert` -/

private theorem primrec_tableApplyHom {α : Type*} [Primcodable α] (side : Bool)
    {fl : α → List (List ℕ)} {fw : α → List ℕ} (hl : Primrec fl) (hw : Primrec fw) :
    Primrec fun a => tableApplyHom side (fl a) (fw a) :=
  Primrec.list_flatMap hw
    ((Primrec.list_getD []).comp (hl.comp Primrec.fst)
      (Primrec.nat_add.comp
        (by cases side
            · exact Primrec.const 2
            · exact Primrec.nat_add.comp (Primrec.const 2)
                (primrec_tableAlphaSize (hl.comp Primrec.fst)))
        Primrec.snd))

private theorem primrec_tableSeq {α : Type*} [Primcodable α] (side : Bool)
    {fl : α → List (List ℕ)} {fn : α → ℕ} (hl : Primrec fl) (hn : Primrec fn) :
    Primrec fun a => tableSeq side (fl a) (fn a) := by
  have h := Primrec.nat_rec' hn
    ((Primrec.list_getD []).comp hl (Primrec.const (if side then 1 else 0)))
    (Primrec.to₂ <| primrec_tableApplyHom side (hl.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  exact h.of_eq fun a => by
    induction fn a with
    | zero => rfl
    | succ n ih =>
      simp only [tableSeq, Function.iterate_succ_apply'] at ih ⊢
      exact congrArg (tableApplyHom side (fl a)) ih

private theorem primrec_rawDiffMat {α : Type*} [Primcodable α]
    {fl : α → List (List ℕ)} {fn : α → ℕ} (hl : Primrec fl) (hn : Primrec fn) :
    Primrec fun a => rawDiffMat (fl a) (fn a) :=
  primrec_rawMat2_sub
    (primrec_rawWordMat false (primrec_tableAlphaSize hl) (primrec_tableSeq false hl hn))
    (primrec_rawWordMat true (primrec_tableAlphaSize hl) (primrec_tableSeq true hl hn))

private theorem primrec₂_rawCheckDiverge : Primrec₂ rawCheckDiverge :=
  (Primrec.not.comp
    (Primrec.eq.comp
      (primrec_tableSeq false Primrec.fst Primrec.snd)
      (primrec_tableSeq true Primrec.fst Primrec.snd)).decide).of_eq fun ⟨l, n⟩ => by
    simp [rawCheckDiverge]

private theorem primrec_rawCert_bound : Primrec RawCert.bound :=
  Primrec.fst.comp (Primrec.of_equiv (e := rawCertEquiv))

private theorem primrec_rawCert_coeffs : Primrec RawCert.coeffs :=
  Primrec.snd.comp (Primrec.of_equiv (e := rawCertEquiv))

private theorem primrec_rawCertRhs {α : Type*} [Primcodable α]
    {fl : α → List (List ℕ)} {fc : α → RawCert} {fidx : α → ℕ}
    (hl : Primrec fl) (hc : Primrec fc) (hidx : Primrec fidx) :
    Primrec fun a => rawCertRhs (fl a) (fc a) (fidx a) := by
  refine Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp (primrec_rawCert_bound.comp hc))) ?_
  refine Primrec.list_flatMap (Primrec.const (List.range 4)) ?_
  have hA : Primrec (Prod.fst ∘ Prod.fst : (α × ℕ) × ℕ → α) :=
    Primrec.fst.comp Primrec.fst
  have hl' := hl.comp hA
  have hc' := hc.comp hA
  have hidx' := hidx.comp hA
  have hn' : Primrec (Prod.snd ∘ Prod.fst : (α × ℕ) × ℕ → ℕ) :=
    Primrec.snd.comp Primrec.fst
  have hpos := Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 16) hn')
      (Primrec.nat_mul.comp (Primrec.const 4) hidx'))
    Primrec.snd
  exact primrec_rawPolyMul
    (Primrec.nat_mul.comp (Primrec.const 8) (primrec_tableAlphaSize hl'))
    ((Primrec.list_getD []).comp (primrec_rawCert_coeffs.comp hc') hpos)
    (primrec_rawMat2_getIdx (primrec_rawDiffMat hl' hn') Primrec.snd)

private theorem primrec₂_rawCheckCert : Primrec₂ rawCheckCert := by
  have hInit : Primrec fun p : List (List ℕ) × RawCert =>
      (List.range (p.2.bound + 1)).all fun n =>
        decide (tableSeq false p.1 n = tableSeq true p.1 n) :=
    Primrec.list_all
      (Primrec.list_range.comp (Primrec.succ.comp (primrec_rawCert_bound.comp Primrec.snd)))
      (Primrec.eq.comp
        (primrec_tableSeq false (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (primrec_tableSeq true (Primrec.fst.comp Primrec.fst) Primrec.snd)).decide
  have hIdeal : Primrec fun p : List (List ℕ) × RawCert =>
      (List.range 4).all fun idx =>
        rawPolyEqBool (8 * tableAlphaSize p.1)
          ((rawDiffMat p.1 (p.2.bound + 1)).getIdx idx)
          (rawCertRhs p.1 p.2 idx) :=
    Primrec.list_all (Primrec.const (List.range 4))
      (primrec_rawPolyEqBool
        (Primrec.nat_mul.comp (Primrec.const 8)
          (primrec_tableAlphaSize (Primrec.fst.comp Primrec.fst)))
        (primrec_rawMat2_getIdx
          (primrec_rawDiffMat (Primrec.fst.comp Primrec.fst)
            (Primrec.succ.comp (primrec_rawCert_bound.comp (Primrec.snd.comp Primrec.fst))))
          Primrec.snd)
        (primrec_rawCertRhs (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact Primrec.and.comp hInit hIdeal

/-! ### Formal computability (`ComputablePred`) -/

/-- **Decidability of D0L sequence equivalence (uniform finite-alphabet form)**
[CulikFris1977]; [KariRozenbergSalomaa1997, Section 4.2]; [Honkala2000]:
the set of sequence-equivalent finite-alphabet D0L system pairs (allowing erasing rules) is a
computable predicate (`ComputablePred`). -/
theorem computablePred_d0lSeqEquiv :
    ComputablePred (fun p : D0LSeqEquivProblem => p.fst.SeqEquiv p.snd) := by
  have hPos : REPred (fun p : D0LSeqEquivProblem => p.fst.SeqEquiv p.snd) := by
    have hcert : ComputablePred (Function.uncurry fun p : D0LSeqEquivProblem =>
        fun cert : RawCert => rawCheckCert (problemToTable p) cert = true) :=
      PrimrecPred.computablePred (Primrec.eq.comp
        (primrec₂_rawCheckCert.comp (primrec_problemToTable.comp Primrec.fst) Primrec.snd)
        (Primrec.const true))
    exact (Cslib.ForMathlib.ComputablePred.rePred_exists hcert).of_eq fun p =>
      (seqEquiv_iff_exists_rawCheckCert p).symm
  have hNeg : REPred (fun p : D0LSeqEquivProblem => ¬p.fst.SeqEquiv p.snd) := by
    have hdiv : ComputablePred (Function.uncurry fun p : D0LSeqEquivProblem =>
        fun n : ℕ => rawCheckDiverge (problemToTable p) n = true) :=
      PrimrecPred.computablePred (Primrec.eq.comp
        (primrec₂_rawCheckDiverge.comp (primrec_problemToTable.comp Primrec.fst) Primrec.snd)
        (Primrec.const true))
    refine (Cslib.ForMathlib.ComputablePred.rePred_exists hdiv).of_eq fun p => ?_
    simp only [rawCheckDiverge_eq_true_iff, D0LSystem.SeqEquiv, not_forall]
  exact ComputablePred.computable_iff_re_compl_re'.mpr ⟨hPos, hNeg⟩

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
    have hne := (rawCheckDiverge_eq_true_iff p t).mp hdiv
    simp only [Bool.false_eq_true, false_iff]
    exact fun heq => hne (heq t)
  · cases hdec : Encodable.decode (α := RawCert) t with
    | none => simp [hdec] at h
    | some cert =>
      simp only [hdec] at h
      split_ifs at h with hok
      · cases h
        exact iff_of_true rfl ((seqEquiv_iff_exists_rawCheckCert p).mpr ⟨cert, hok⟩)

private theorem exists_stageCheck_isSome (p : D0LSeqEquivProblem) :
    ∃ t : ℕ, (stageCheck (problemToTable p) t).isSome = true := by
  by_cases heq : p.fst.SeqEquiv p.snd
  · obtain ⟨cert, hcert⟩ := (seqEquiv_iff_exists_rawCheckCert p).mp heq
    refine ⟨Encodable.encode cert, ?_⟩
    have hdiv : rawCheckDiverge (problemToTable p) (Encodable.encode cert) = false := by
      cases h : rawCheckDiverge (problemToTable p) (Encodable.encode cert)
      · rfl
      · exact ((rawCheckDiverge_eq_true_iff p _).mp h (heq _)).elim
    simp [stageCheck, hdiv, Encodable.encodek, hcert]
  · simp only [D0LSystem.SeqEquiv, not_forall] at heq
    obtain ⟨n, hn⟩ := heq
    refine ⟨n, ?_⟩
    simp [stageCheck, (rawCheckDiverge_eq_true_iff p n).mpr hn]

/-- Computable Boolean decision procedure for D0L sequence equivalence on concrete finite-alphabet
instances: dovetails step-by-step divergence checks with Hilbert-basis ideal certificate
enumeration via `Nat.find` [KariRozenbergSalomaa1997, Section 4.2]; [Honkala2000]. -/
def D0LSeqEquivProblem.decide (p : D0LSeqEquivProblem) : Bool :=
  (stageCheck (problemToTable p) (Nat.find (exists_stageCheck_isSome p))).getD false

/-- Exact soundness and completeness of `D0LSeqEquivProblem.decide`. -/
theorem D0LSeqEquivProblem.decide_eq_true_iff (p : D0LSeqEquivProblem) :
    p.decide = true ↔ p.fst.SeqEquiv p.snd := by
  have hspec := Nat.find_spec (exists_stageCheck_isSome p)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hspec
  unfold D0LSeqEquivProblem.decide
  rw [hb, Option.getD_some]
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
  refine Trunc.induction_on (Fintype.truncEquivFin α) fun e => ?_
  change D0LSeqEquivProblem.decide ⟨Fintype.card α, G₁.mapEquiv e, G₂.mapEquiv e⟩ = true ↔ _
  rw [D0LSeqEquivProblem.decide_eq_true_iff, D0LSystem.seqEquiv_mapEquiv_iff]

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
  cases h1 : G₁.word n with
  | nil =>
    cases h2 : G₂.word n with
    | nil => rfl
    | cons a _ => exact Fin.elim0 a
  | cons a _ => exact Fin.elim0 a

-- Non-trivial growing shifted-boundary equivalence over `Fin 3` (`a=0, b=1, c=2`):
-- `G₁`: `0 ↦ [0,1], 1 ↦ [1], 2 ↦ [1,2]`; `G₂`: `0 ↦ [0,1,1], 1 ↦ [1], 2 ↦ [2]` on `[0,1,2]`.
private example :
    let r₁ : Fin 3 → List (Fin 3) := fun | 0 => [0, 1] | 1 => [1] | 2 => [1, 2]
    let r₂ : Fin 3 → List (Fin 3) := fun | 0 => [0, 1, 1] | 1 => [1] | 2 => [2]
    let G₁ : D0LSystem (Fin 3) := ⟨_root_.Language.Hom.lift r₁, [0, 1, 2]⟩
    let G₂ : D0LSystem (Fin 3) := ⟨_root_.Language.Hom.lift r₂, [0, 1, 2]⟩
    G₁.morphism ≠ G₂.morphism ∧ G₁.decideSeqEquiv G₂ = true := by
  intro r₁ r₂ G₁ G₂
  refine ⟨fun h => ?_, (G₁.decideSeqEquiv_eq_true_iff G₂).mpr fun n => ?_⟩
  · have := congrArg (fun f : _root_.Language.Hom (Fin 3) (Fin 3) => f [2]) h
    exact absurd this (by decide)
  · have hrep (r : Fin 3 → List (Fin 3)) (hr : r 1 = [1]) (m : ℕ) :
        (List.replicate m (1 : Fin 3)).flatMap r = List.replicate m 1 := by
      induction m with
      | zero => rfl
      | succ m ihm => simp [hr, List.replicate_succ, ihm]
    have hform : ∀ k : ℕ, G₁.word k = [0] ++ List.replicate (2 * k + 1) 1 ++ [2] ∧
        G₂.word k = [0] ++ List.replicate (2 * k + 1) 1 ++ [2] := by
      intro k
      induction k with
      | zero => exact ⟨rfl, rfl⟩
      | succ k ih =>
        constructor
        · rw [word_succ, ih.1]
          simp only [G₁, _root_.Language.Hom.lift_eq_flatMap, List.flatMap_append]
          rw [hrep r₁ rfl]
          simp [r₁, show 2 * (k + 1) + 1 = 1 + (2 * k + 1) + 1 by omega, List.replicate_add]
        · rw [word_succ, ih.2]
          simp only [G₂, _root_.Language.Hom.lift_eq_flatMap, List.flatMap_append]
          rw [hrep r₂ rfl]
          simp [r₂, show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, List.replicate_add]
    rw [(hform n).1, (hform n).2]

-- Erasing rules (`true ↦ []`): `G₁` erases `true` and regenerates `[false, true]` from `false`,
-- matching the identity D0L system `G₂` on axiom `[false, true]`.
private example :
    let G₁ : D0LSystem Bool := ⟨_root_.Language.Hom.lift fun b => if b then [] else [false, true],
      [false, true]⟩
    let G₂ : D0LSystem Bool := ⟨_root_.Language.Hom.lift fun b => [b], [false, true]⟩
    G₁.morphism [true] = [] ∧ G₁.decideSeqEquiv G₂ = true := by
  intro G₁ G₂
  refine ⟨rfl, (G₁.decideSeqEquiv_eq_true_iff G₂).mpr fun n => ?_⟩
  have hconst : ∀ k, G₁.word k = [false, true] ∧ G₂.word k = [false, true] := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      rw [D0LSystem.word_succ, D0LSystem.word_succ, ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  rw [(hconst n).1, (hconst n).2]

-- Failing instance: distinct sequences over `Bool` (`decideSeqEquiv = false`).
private example :
    let G₁ : D0LSystem Bool := ⟨_root_.Language.Hom.lift fun _ => [false], [false]⟩
    let G₂ : D0LSystem Bool := ⟨_root_.Language.Hom.lift fun _ => [true], [false]⟩
    G₁.decideSeqEquiv G₂ = false := by
  intro G₁ G₂
  rw [Bool.eq_false_iff, ne_eq, D0LSystem.decideSeqEquiv_eq_true_iff]
  intro h
  exact absurd (h 1) (by decide)

end Cslib.Language
