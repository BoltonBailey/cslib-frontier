/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.Young.SemistandardTableau
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Pairwise
public import Mathlib.Order.Defs.LinearOrder

import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.MvPolynomial.MonomialProd
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators

/-!
# Canonical Finite-Box Young Tableaux, Mathlib Bridges, and Schur Polynomials

Pure-Mathlib, strictly zero-`Real` and zero-`Complex` foundation unifying Young diagrams,
semistandard and standard Young tableaux, list-of-lists tableaux, and Schur polynomials across
RSK, Bender–Knuth / Pieri / Kostka / Schur basis, and Jacobi–Trudi developments.

## Main definitions

* **Shapes and bridges:** `IsPartitionList`, `youngDiagramsOfCard`, `instFintypeYoungDiagramOfCard`,
  and `ofAntitone` connecting weakly decreasing lists and antitone `Fin ℓ → ℕ` tuples directly to
  Mathlib's `YoungDiagram` and `YoungDiagram.transpose`.
* **Finite-box SSYTs and SYTs:** `YoungBox`, `IsFinSSYT`, `finSSYTFinset`, `FinSSYT`,
  `finSSYTCount`, `boundedSSYTFinset`, `finSSYTToTableau`, `tableauToFinSSYT`,
  `finSSYTEquivBounded`, `IsSYT`, `sytFinset`, and `SYT`.
* **List-of-lists tableau bridge:** `rowRel`, `colRel`, `ValidTab`, `rowsToYoungDiagram`,
  `ssytToRows`, `rowsToSSYT`, `conjSSYTToRows`, and `rowsToConjSSYT`.
* **Canonical Schur polynomial:** `schurPoly R n lam` over any `[CommRing R]` on Mathlib's
  `YoungDiagram`.

## Main results

* `mem_youngDiagramsOfCard_iff`, `ofAntitone_rowLen`, `colLen_ofAntitone_eq`: diagram enumeration
  and antitone-tuple characterizations.
* `mem_boundedSSYTFinset_iff`, `card_boundedSSYTFinset_eq_card_finSSYT`, `ssyt_row_le_entry`,
  `finSSYT_eq_canonical_of_weight`, `canonical_finSSYT_exists`: bridges to Mathlib's
  `SemistandardYoungTableau` and highest-weight tableau uniqueness.
* `rowsToSSYT_ssytToRows`, `ssytToRows_rowsToSSYT`, `rowsToSSYT_count`,
  `rowsToConjSSYT_conjSSYTToRows`, `conjSSYTToRows_rowsToConjSSYT`, `rowsToConjSSYT_count`:
  round-trip and letter-count theorems for list-of-lists tableaux.
* `schurPoly_eq_sum_finSSYT`, `schurPoly_eq_sum_monomial`, `schurPoly_eq_zero_iff`: monomial and
  variable-product expansions and exact vanishing criterion for `schurPoly`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.YoungTableaux

open scoped BigOperators

universe u

/-! ### 1. Partition lists and `YoungDiagram` bridges -/

/-- Weakly decreasing positive-part list predicate for Young shapes. -/
@[expose] def IsPartitionList (sh : List ℕ) : Prop :=
  sh.Pairwise (fun a b => b ≤ a) ∧ ∀ x ∈ sh, 1 ≤ x

/-- Auxiliary enumerator of weakly decreasing positive integer lists summing to `budget`
with all parts at most `bound`. -/
private def partitionShapesAux : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, bound =>
    (List.range (min (k + 1) bound)).flatMap fun d =>
      (partitionShapesAux (k - d) (d + 1)).map ((d + 1) :: ·)
termination_by budget _ => budget

/-- Finite set of all integer partitions of `N` represented as weakly decreasing positive lists. -/
private def partitionShapes (N : ℕ) : Finset (List ℕ) :=
  (partitionShapesAux N N).toFinset

private theorem mem_partitionShapesAux_iff (budget bound : ℕ) (lam : List ℕ) :
    lam ∈ partitionShapesAux budget bound ↔
      lam.Pairwise (fun a b => b ≤ a) ∧ (∀ x ∈ lam, 1 ≤ x ∧ x ≤ bound) ∧ lam.sum = budget := by
  induction budget using Nat.strong_induction_on generalizing bound lam with
  | ind budget ih =>
    cases budget with
    | zero =>
      simp only [partitionShapesAux, List.mem_singleton]
      refine ⟨fun h => by simp [h], ?_⟩
      rintro ⟨_, hpos, hsum⟩
      cases lam with
      | nil => rfl
      | cons a rest =>
        have ha := (hpos a List.mem_cons_self).left
        simp only [List.sum_cons] at hsum
        omega
    | succ k =>
      simp only [partitionShapesAux, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨d, hd, rest, hrest, rfl⟩
        obtain ⟨hpw, hbd, hsum⟩ := (ih (k - d) (by omega) (d + 1) rest).mp hrest
        refine ⟨List.pairwise_cons.mpr ⟨fun x hx => (hbd x hx).right, hpw⟩, fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have := hbd x hx'
            omega
        · simp only [List.sum_cons, hsum]
          omega
      · rintro ⟨hpw, hbd, hsum⟩
        cases lam with
        | nil => simp at hsum
        | cons a rest =>
          rw [List.pairwise_cons] at hpw
          have ha := hbd a List.mem_cons_self
          simp only [List.sum_cons] at hsum
          refine ⟨a - 1, by omega, rest, ?_, congrArg (· :: rest) (by omega)⟩
          refine (ih (k - (a - 1)) (by omega) (a - 1 + 1) rest).mpr ⟨hpw.right, fun x hx => ?_,
            by omega⟩
          have hxa := hpw.left x hx
          have hx1 := (hbd x (List.mem_cons_of_mem a hx)).left
          omega

private theorem mem_partitionShapes_iff {N : ℕ} {lam : List ℕ} :
    lam ∈ partitionShapes N ↔ IsPartitionList lam ∧ lam.sum = N := by
  rw [partitionShapes, List.mem_toFinset, mem_partitionShapesAux_iff]
  refine ⟨fun ⟨hpw, hbd, hsum⟩ => ⟨⟨hpw, fun x hx => (hbd x hx).left⟩, hsum⟩,
    fun ⟨⟨hpw, hpos⟩, hsum⟩ => ⟨hpw, fun x hx => ⟨hpos x hx, hsum ▸ List.le_sum_of_mem hx⟩, hsum⟩⟩

/-- Row length vanishes at or beyond `lam.colLen 0`. -/
theorem rowLen_eq_zero_of_colLen_le (lam : YoungDiagram) {i : ℕ} (hi : lam.colLen 0 ≤ i) :
    lam.rowLen i = 0 := by
  by_contra hne
  have hmem : (i, 0) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
  have hlt : i < lam.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp hmem
  omega

/-- Row lengths match `lam.rowLens.getD i 0`. -/
theorem rowLen_eq_getD_rowLens (lam : YoungDiagram) (i : ℕ) :
    lam.rowLen i = lam.rowLens.getD i 0 := by
  by_cases hi : i < lam.rowLens.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      YoungDiagram.get_rowLens]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi), Option.getD_none]
    exact rowLen_eq_zero_of_colLen_le lam (by simpa [YoungDiagram.length_rowLens] using hi)

/-- Extensionality of `YoungDiagram` in terms of `rowLen`. -/
theorem ext_rowLen {lam mu : YoungDiagram} (h : ∀ i : ℕ, lam.rowLen i = mu.rowLen i) :
    lam = mu := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, h i]

/-- Containment of `YoungDiagram`s in terms of `rowLen`. -/
theorem le_iff_forall_rowLen_le {lam mu : YoungDiagram} :
    lam ≤ mu ↔ ∀ i : ℕ, lam.rowLen i ≤ mu.rowLen i := by
  constructor
  · intro h i
    by_contra hlt
    have hmem : (i, mu.rowLen i) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (not_le.mp hlt)
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp (h hmem))
  · intro h c hc
    exact YoungDiagram.mem_iff_lt_rowLen.mpr
      (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hc) (h c.fst))

/-- Cardinality of a `YoungDiagram` as a prefix sum of `rowLen`. -/
theorem card_eq_sum_range_rowLen (lam : YoungDiagram) {k : ℕ} (hk : lam.colLen 0 ≤ k) :
    lam.card = ∑ i ∈ Finset.range k, lam.rowLen i := by
  have hlen : lam.card = ∑ i ∈ Finset.range (lam.colLen 0), lam.rowLen i := by
    rw [← YoungDiagram.sum_rowLens_eq_card, ← Fin.sum_univ_getElem]
    have h1 : (∑ i : Fin lam.rowLens.length, lam.rowLens[i.val]) =
        ∑ i : Fin lam.rowLens.length, lam.rowLen i.val :=
      Finset.sum_congr rfl fun i _ => YoungDiagram.get_rowLens
    rw [h1, Fin.sum_univ_eq_sum_range, YoungDiagram.length_rowLens]
  rw [hlen]
  exact Finset.sum_subset (f := lam.rowLen) (Finset.range_mono hk) fun i _ hi => by
    rw [Finset.mem_range] at hi
    exact rowLen_eq_zero_of_colLen_le lam (not_lt.mp hi)

/-- Two `YoungDiagram`s with `lam ≤ mu` and equal cardinality are equal. -/
theorem eq_of_rowLen_le_and_card_eq {lam mu : YoungDiagram}
    (hle : ∀ i, lam.rowLen i ≤ mu.rowLen i) (hcard : mu.card = lam.card) :
    mu = lam := by
  have hcells := Finset.eq_of_subset_of_card_le (le_iff_forall_rowLen_le.mpr hle) hcard.le
  ext c
  exact (Finset.ext_iff.mp hcells c).symm

/-- `lam.rowLens` always satisfies `IsPartitionList`. -/
theorem rowLens_isPartitionList (lam : YoungDiagram) : IsPartitionList lam.rowLens :=
  ⟨lam.rowLens_sorted.pairwise, fun x hx => lam.pos_of_mem_rowLens x hx⟩

private def partitionToDiagramEmb (N : ℕ) :
    { p : List ℕ // p ∈ partitionShapes N } ↪ YoungDiagram where
  toFun p := YoungDiagram.ofRowLens p.val (mem_partitionShapes_iff.mp p.prop).left.left.sortedGE
  inj' a b h := Subtype.ext <| by
    have ha := YoungDiagram.rowLens_ofRowLens_eq_self
      (hw := (mem_partitionShapes_iff.mp a.prop).left.left.sortedGE)
      (mem_partitionShapes_iff.mp a.prop).left.right
    have hb := YoungDiagram.rowLens_ofRowLens_eq_self
      (hw := (mem_partitionShapes_iff.mp b.prop).left.left.sortedGE)
      (mem_partitionShapes_iff.mp b.prop).left.right
    simpa only [ha, hb] using congrArg YoungDiagram.rowLens h

/-- Computable finset of all `YoungDiagram`s of cardinality `N`. -/
def youngDiagramsOfCard (N : ℕ) : Finset YoungDiagram :=
  (partitionShapes N).attach.map (partitionToDiagramEmb N)

/-- Exact membership specification for `youngDiagramsOfCard N`. -/
theorem mem_youngDiagramsOfCard_iff {N : ℕ} {lam : YoungDiagram} :
    lam ∈ youngDiagramsOfCard N ↔ lam.card = N := by
  simp only [youngDiagramsOfCard, Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨p, rfl⟩
    have hp := mem_partitionShapes_iff.mp p.prop
    change (YoungDiagram.ofRowLens p.val hp.left.left.sortedGE).card = N
    rw [← YoungDiagram.sum_rowLens_eq_card,
      YoungDiagram.rowLens_ofRowLens_eq_self hp.left.right, hp.right]
  · intro hcard
    have hmem : lam.rowLens ∈ partitionShapes N :=
      mem_partitionShapes_iff.mpr ⟨rowLens_isPartitionList lam, by
        rw [YoungDiagram.sum_rowLens_eq_card, hcard]⟩
    exact ⟨⟨lam.rowLens, hmem⟩, YoungDiagram.ofRowLens_to_rowLens_eq_self⟩

/-- Computable `Fintype` instance on `{ lam : YoungDiagram // lam.card = N }`. -/
instance instFintypeYoungDiagramOfCard (N : ℕ) :
    Fintype { lam : YoungDiagram // lam.card = N } where
  elems :=
    (youngDiagramsOfCard N).attach.map
      ({ toFun := fun x => ⟨x.val, mem_youngDiagramsOfCard_iff.mp x.prop⟩
         inj' := fun _ _ h =>
           Subtype.ext (congrArg (fun z : { lam : YoungDiagram // lam.card = N } => z.val) h) } :
        { x : YoungDiagram // x ∈ youngDiagramsOfCard N } ↪
          { lam : YoungDiagram // lam.card = N })
  complete lam := by
    simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨lam.val, mem_youngDiagramsOfCard_iff.mpr lam.prop, Subtype.ext rfl⟩

/-- Canonical `YoungDiagram` determined by an antitone tuple `lam : Fin ℓ → ℕ`. -/
@[expose] def ofAntitone {ℓ : ℕ} {lam : Fin ℓ → ℕ} (hlam : Antitone lam) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn lam)
    (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      exact hlam (Fin.mk_le_mk.mpr (le_of_lt hij))).sortedGE

/-- Cell membership in `ofAntitone hlam`. -/
theorem mem_ofAntitone_iff {ℓ : ℕ} {lam : Fin ℓ → ℕ} (hlam : Antitone lam) {c : ℕ × ℕ} :
    c ∈ ofAntitone hlam ↔ ∃ h : c.fst < ℓ, c.snd < lam ⟨c.fst, h⟩ := by
  simp only [ofAntitone, YoungDiagram.mem_ofRowLens, List.length_ofFn, List.getElem_ofFn]

/-- Row length of `ofAntitone hlam` at index `i : Fin ℓ`. -/
@[simp] theorem rowLen_ofAntitone {ℓ : ℕ} {lam : Fin ℓ → ℕ} (hlam : Antitone lam) (i : Fin ℓ) :
    (ofAntitone hlam).rowLen i.val = lam i := by
  have h := YoungDiagram.rowLen_ofRowLens
    (w := List.ofFn lam)
    (hw := (List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
      simp only [List.length_ofFn] at ha hb
      simp only [List.getElem_ofFn]
      exact hlam (Fin.mk_le_mk.mpr (le_of_lt hab))).sortedGE)
    ⟨i.val, by simp⟩
  simpa [ofAntitone] using h

/-- Row length of `ofAntitone hlam` vanishes at or beyond `ℓ`. -/
theorem rowLen_ofAntitone_of_ge {ℓ : ℕ} {lam : Fin ℓ → ℕ} (hlam : Antitone lam)
    {i : ℕ} (hi : ℓ ≤ i) : (ofAntitone hlam).rowLen i = 0 := by
  by_contra hne
  obtain ⟨hlt, _⟩ := (mem_ofAntitone_iff hlam).mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))
  omega

/-- Row count of `ofAntitone hlam` is at most `ℓ`. -/
theorem colLen_ofAntitone_le {ℓ : ℕ} {lam : Fin ℓ → ℕ} (hlam : Antitone lam) :
    (ofAntitone hlam).colLen 0 ≤ ℓ := by
  by_contra hgt
  obtain ⟨hlt, _⟩ := (mem_ofAntitone_iff hlam).mp
    (YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hgt))
  omega

/-- Column length of `ofAntitone hlam` equals `#{i : Fin ℓ | j < lam i}`. -/
theorem colLen_ofAntitone_eq {ℓ : ℕ} {lam : Fin ℓ → ℕ} (hlam : Antitone lam) (j : ℕ) :
    (ofAntitone hlam).colLen j = (Finset.univ.filter fun i : Fin ℓ => j < lam i).card := by
  rw [YoungDiagram.colLen_eq_card]
  refine Finset.card_bij
    (fun c hc => ⟨c.fst, ((mem_ofAntitone_iff hlam).mp (YoungDiagram.mem_col_iff.mp hc).left).fst⟩)
    ?_ ?_ ?_
  · intro c hc
    obtain ⟨hmem, hcol⟩ := YoungDiagram.mem_col_iff.mp hc
    obtain ⟨hi, hj⟩ := (mem_ofAntitone_iff hlam).mp hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [← hcol]
  · intro c₁ hc₁ c₂ hc₂ hEq
    have h1 := (YoungDiagram.mem_col_iff.mp hc₁).right
    have h2 := (YoungDiagram.mem_col_iff.mp hc₂).right
    exact Prod.ext (congrArg Fin.val hEq) (h1.trans h2.symm)
  · intro i hi
    have hj : j < lam i := (Finset.mem_filter.mp hi).right
    exact ⟨(i.val, j),
      YoungDiagram.mem_col_iff.mpr ⟨(mem_ofAntitone_iff hlam).mpr ⟨i.isLt, hj⟩, rfl⟩,
      Fin.ext rfl⟩

/-- Reconstructing a `YoungDiagram` from its first `ℓ` row lengths whenever `lam.colLen 0 ≤ ℓ`. -/
theorem ofAntitone_rowLen (lam : YoungDiagram) {ℓ : ℕ} (hℓ : lam.colLen 0 ≤ ℓ) :
    ofAntitone (lam := fun i : Fin ℓ => lam.rowLen i.val)
      (fun _ _ h => lam.rowLen_anti _ _ h) = lam := by
  apply ext_rowLen
  intro i
  by_cases hi : i < ℓ
  · exact rowLen_ofAntitone (fun _ _ h => lam.rowLen_anti _ _ h) ⟨i, hi⟩
  · rw [rowLen_ofAntitone_of_ge (fun _ _ h => lam.rowLen_anti _ _ h) (not_lt.mp hi),
      rowLen_eq_zero_of_colLen_le lam (le_trans hℓ (not_lt.mp hi))]

/-! ### 2. Single canonical finite-box SSYTs, Mathlib bridge, and SYTs -/

/-- Computable finite type of boxes `(row, col)` of a `YoungDiagram`. -/
abbrev YoungBox (lam : YoungDiagram) : Type :=
  { c : ℕ × ℕ // c ∈ lam.cells }

/-- Number of boxes in row `r` of `lam` equals `lam.rowLen r`. -/
theorem card_youngBox_row_eq (lam : YoungDiagram) (r : ℕ) :
    (Finset.univ.filter fun c : YoungBox lam => c.val.fst = r).card = lam.rowLen r := by
  have hbij : (Finset.univ.filter fun c : YoungBox lam => c.val.fst = r).card =
      (Finset.range (lam.rowLen r)).card := by
    refine Finset.card_bij (fun x _ => x.val.snd) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_range, ← hx]
      exact YoungDiagram.mem_iff_lt_rowLen.mp x.prop
    · intro x₁ hx₁ x₂ hx₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact Subtype.ext (Prod.ext (hx₁.trans hx₂.symm) hEq)
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨⟨(r, j), YoungDiagram.mem_iff_lt_rowLen.mpr hj⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and], rfl⟩
  rw [hbij, Finset.card_range]

/-- Semistandard Young tableau predicate on `YoungBox lam → Fin n`: weakly increasing rows and
strictly increasing columns. -/
@[expose] def IsFinSSYT {lam : YoungDiagram} {n : ℕ} (T : YoungBox lam → Fin n) : Prop :=
  (∀ a b : YoungBox lam, a.val.fst = b.val.fst → a.val.snd ≤ b.val.snd → T a ≤ T b) ∧
    (∀ a b : YoungBox lam, a.val.fst < b.val.fst → a.val.snd = b.val.snd → T a < T b)

instance instDecidablePredIsFinSSYT {lam : YoungDiagram} {n : ℕ} :
    DecidablePred (@IsFinSSYT lam n) := fun T =>
  inferInstanceAs (Decidable (
    (∀ a b : YoungBox lam, a.val.fst = b.val.fst → a.val.snd ≤ b.val.snd → T a ≤ T b) ∧
      (∀ a b : YoungBox lam, a.val.fst < b.val.fst → a.val.snd = b.val.snd → T a < T b)))

/-- Computable finset of semistandard Young tableaux of shape `lam` with entries in `Fin n`. -/
@[expose] def finSSYTFinset (lam : YoungDiagram) (n : ℕ) : Finset (YoungBox lam → Fin n) :=
  Finset.univ.filter IsFinSSYT

/-- Exact membership specification for `finSSYTFinset`. -/
theorem mem_finSSYTFinset_iff {lam : YoungDiagram} {n : ℕ} (T : YoungBox lam → Fin n) :
    T ∈ finSSYTFinset lam n ↔ IsFinSSYT T := by
  simp only [finSSYTFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Subtype of finite-box semistandard Young tableaux of shape `lam` with entries in `Fin n`. -/
abbrev FinSSYT (lam : YoungDiagram) (n : ℕ) : Type :=
  { T : YoungBox lam → Fin n // T ∈ finSSYTFinset lam n }

/-- Content multiplicity of letter `a : Fin n` in a finite-box filling `T`. -/
@[expose] def finSSYTCount {lam : YoungDiagram} {n : ℕ}
    (T : YoungBox lam → Fin n) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun c : YoungBox lam => T c = a).card

/-- Convert a `FinSSYT lam m` to a Mathlib `SemistandardYoungTableau lam`. -/
@[expose] def finSSYTToTableau {lam : YoungDiagram} {m : ℕ} (T : FinSSYT lam m) :
    SemistandardYoungTableau lam where
  entry i j := if h : (i, j) ∈ lam.cells then (T.val ⟨(i, j), h⟩).val else 0
  row_weak' := by
    intro i j₁ j₂ hj hcell2
    have hcell1 : (i, j₁) ∈ lam := lam.up_left_mem le_rfl (le_of_lt hj) hcell2
    simp only [YoungDiagram.mem_cells, hcell1, hcell2, ↓reduceDIte]
    exact ((mem_finSSYTFinset_iff _).mp T.prop).left
      ⟨(i, j₁), hcell1⟩ ⟨(i, j₂), hcell2⟩ rfl (le_of_lt hj)
  col_strict' := by
    intro i₁ i₂ j hi hcell2
    have hcell1 : (i₁, j) ∈ lam := lam.up_left_mem (le_of_lt hi) le_rfl hcell2
    simp only [YoungDiagram.mem_cells, hcell1, hcell2, ↓reduceDIte]
    exact ((mem_finSSYTFinset_iff _).mp T.prop).right
      ⟨(i₁, j), hcell1⟩ ⟨(i₂, j), hcell2⟩ hi rfl
  zeros' := by
    intro i j hnot
    simp only [YoungDiagram.mem_cells, hnot, ↓reduceDIte]

/-- Entry evaluation of `finSSYTToTableau` on a cell of `lam`. -/
theorem finSSYTToTableau_apply_mem {lam : YoungDiagram} {m : ℕ} (T : FinSSYT lam m)
    {i j : ℕ} (h : (i, j) ∈ lam.cells) :
    finSSYTToTableau T i j = (T.val ⟨(i, j), h⟩).val := by
  change (if h' : (i, j) ∈ lam.cells then (T.val ⟨(i, j), h'⟩).val else 0) = _
  simp only [h, ↓reduceDIte]

/-- `finSSYTToTableau` is injective. -/
theorem finSSYTToTableau_injective {lam : YoungDiagram} {m : ℕ} :
    Function.Injective (@finSSYTToTableau lam m) := by
  intro T₁ T₂ hEq
  apply Subtype.ext
  funext c
  have hval := congrArg (fun S : SemistandardYoungTableau lam => S c.val.fst c.val.snd) hEq
  rw [finSSYTToTableau_apply_mem T₁ c.prop, finSSYTToTableau_apply_mem T₂ c.prop] at hval
  exact Fin.ext hval

/-- Convert a bounded Mathlib `SemistandardYoungTableau lam` to a `FinSSYT lam m`. -/
@[expose] def tableauToFinSSYT {lam : YoungDiagram} {m : ℕ}
    (T : SemistandardYoungTableau lam) (hT : ∀ c ∈ lam, T c.fst c.snd < m) :
    FinSSYT lam m :=
  ⟨fun c => ⟨T c.val.fst c.val.snd, hT c.val c.prop⟩,
    (mem_finSSYTFinset_iff _).mpr
      ⟨fun a b hrow hcol => by
        change T a.val.fst a.val.snd ≤ T b.val.fst b.val.snd
        rw [hrow]
        exact T.row_weak_of_le hcol b.prop,
       fun a b hrow hcol => by
        change T a.val.fst a.val.snd < T b.val.fst b.val.snd
        rw [hcol]
        exact T.col_strict hrow b.prop⟩⟩

/-- Round-trip `finSSYTToTableau (tableauToFinSSYT T hT) = T`. -/
theorem finSSYTToTableau_tableauToFinSSYT {lam : YoungDiagram} {m : ℕ}
    (T : SemistandardYoungTableau lam) (hT : ∀ c ∈ lam, T c.fst c.snd < m) :
    finSSYTToTableau (tableauToFinSSYT T hT) = T := by
  ext i j
  by_cases h : (i, j) ∈ lam
  · rw [finSSYTToTableau_apply_mem _ h]
    rfl
  · rw [(finSSYTToTableau (tableauToFinSSYT T hT)).zeros h, T.zeros h]

/-- Round-trip `tableauToFinSSYT (finSSYTToTableau T) _ = T`. -/
theorem tableauToFinSSYT_finSSYTToTableau {lam : YoungDiagram} {m : ℕ}
    (T : FinSSYT lam m) (hT : ∀ c ∈ lam, finSSYTToTableau T c.fst c.snd < m) :
    tableauToFinSSYT (finSSYTToTableau T) hT = T :=
  finSSYTToTableau_injective (finSSYTToTableau_tableauToFinSSYT _ hT)

/-- Computable finset of Mathlib `SemistandardYoungTableau lam` with entries strictly below `m`. -/
@[expose] def boundedSSYTFinset (lam : YoungDiagram) (m : ℕ) :
    Finset (SemistandardYoungTableau lam) :=
  (finSSYTFinset lam m).attach.map
    ⟨fun T => finSSYTToTableau T, fun _ _ h => finSSYTToTableau_injective h⟩

/-- Exact membership specification for `boundedSSYTFinset`. -/
theorem mem_boundedSSYTFinset_iff (lam : YoungDiagram) (m : ℕ)
    (T : SemistandardYoungTableau lam) :
    T ∈ boundedSSYTFinset lam m ↔ ∀ c ∈ lam, T c.fst c.snd < m := by
  simp only [boundedSSYTFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨U, hU, rfl⟩ c hc
    change finSSYTToTableau ⟨U, hU⟩ c.fst c.snd < m
    rw [finSSYTToTableau_apply_mem ⟨U, hU⟩ hc]
    exact (U ⟨(c.fst, c.snd), hc⟩).isLt
  · intro hlt
    exact ⟨(tableauToFinSSYT T hlt).val, (tableauToFinSSYT T hlt).prop,
      finSSYTToTableau_tableauToFinSSYT T hlt⟩

/-- Equivalence between `FinSSYT lam m` and bounded Mathlib `SemistandardYoungTableau lam`. -/
@[expose] def finSSYTEquivBounded (lam : YoungDiagram) (m : ℕ) :
    FinSSYT lam m ≃ { T : SemistandardYoungTableau lam // T ∈ boundedSSYTFinset lam m } where
  toFun T :=
    ⟨finSSYTToTableau T, (mem_boundedSSYTFinset_iff lam m (finSSYTToTableau T)).mpr fun c hc => by
      rw [finSSYTToTableau_apply_mem T hc]
      exact (T.val ⟨c, hc⟩).isLt⟩
  invFun U := tableauToFinSSYT U.val ((mem_boundedSSYTFinset_iff lam m U.val).mp U.prop)
  left_inv T := tableauToFinSSYT_finSSYTToTableau T _
  right_inv U := Subtype.ext (finSSYTToTableau_tableauToFinSSYT U.val _)

/-- Cardinality of `boundedSSYTFinset lam m` equals that of `finSSYTFinset lam m`. -/
theorem card_boundedSSYTFinset_eq_card_finSSYT (lam : YoungDiagram) (m : ℕ) :
    (boundedSSYTFinset lam m).card = (finSSYTFinset lam m).card := by
  simp [boundedSSYTFinset]

/-- Letter-count agreement between `finSSYTToTableau U` and `finSSYTCount U.val`. -/
theorem card_cells_finSSYTToTableau_eq {lam : YoungDiagram} {M : ℕ}
    (U : FinSSYT lam M) (x : ℕ) (hx : x < M) :
    (lam.cells.filter fun c => finSSYTToTableau U c.fst c.snd = x).card =
      finSSYTCount U.val ⟨x, hx⟩ := by
  refine Finset.card_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).left⟩)
    ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
  · intro c hc
    obtain ⟨hcm, hval⟩ := Finset.mem_filter.mp hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [finSSYTToTableau_apply_mem U hcm] at hval
    exact Fin.ext hval
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨c.val, Finset.mem_filter.mpr ⟨c.prop, ?_⟩, Subtype.ext rfl⟩
    rw [finSSYTToTableau_apply_mem U c.prop]
    exact congrArg Fin.val hc

/-- In any semistandard Young tableau, every entry in row `i` is at least `i`. -/
theorem ssyt_row_le_entry {lam : YoungDiagram} (T : SemistandardYoungTableau lam)
    {i j : ℕ} (hc : (i, j) ∈ lam) : i ≤ T i j := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hprev : (k, j) ∈ lam := lam.up_left_mem (Nat.le_succ k) le_rfl hc
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hprev) (T.col_strict (Nat.lt_succ_self k) hc))

/-- In any finite-box SSYT, every entry in row `c.val.fst` is at least `c.val.fst`. -/
theorem finSSYT_row_le_val {lam : YoungDiagram} {m : ℕ} {T : YoungBox lam → Fin m}
    (hT : IsFinSSYT T) (c : YoungBox lam) : c.val.fst ≤ (T c).val := by
  have h := ssyt_row_le_entry (finSSYTToTableau ⟨T, (mem_finSSYTFinset_iff T).mpr hT⟩) c.prop
  rwa [finSSYTToTableau_apply_mem ⟨T, (mem_finSSYTFinset_iff T).mpr hT⟩ c.prop] at h

/-- Uniqueness of the canonical (highest-weight) SSYT with weight equal to the shape `lam`. -/
theorem finSSYT_eq_canonical_of_weight {lam : YoungDiagram} {m : ℕ}
    {T : YoungBox lam → Fin m} (hT : IsFinSSYT T)
    (hwt : ∀ a : Fin m, finSSYTCount T a = lam.rowLen a.val) :
    ∀ c : YoungBox lam, (T c).val = c.val.fst := by
  have haux : ∀ k, ∀ c : YoungBox lam, c.val.fst < k → (T c).val = c.val.fst := by
    intro k
    induction k with
    | zero => intro _ hc; omega
    | succ r ih =>
      intro c hcr
      by_cases hlt : c.val.fst < r
      · exact ih c hlt
      · have hEqr : c.val.fst = r := by omega
        have hrm : r < m := hEqr ▸ lt_of_le_of_lt (finSSYT_row_le_val hT c) (T c).isLt
        let S_val := Finset.univ.filter fun x : YoungBox lam => T x = ⟨r, hrm⟩
        let S_row := Finset.univ.filter fun x : YoungBox lam => x.val.fst = r
        have hsub : S_val ⊆ S_row := by
          intro x hx
          simp only [S_val, S_row, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have hge := finSSYT_row_le_val hT x
          rw [hx] at hge
          dsimp only at hge
          by_contra hne
          have hlt' : x.val.fst < r := by omega
          have hprev := ih x hlt'
          rw [hx] at hprev
          dsimp only at hprev
          omega
        have hEq_set : S_val = S_row :=
          Finset.eq_of_subset_of_card_le hsub
            (by rw [card_youngBox_row_eq]; exact (hwt ⟨r, hrm⟩).ge)
        have hc_mem : c ∈ S_val := by
          rw [hEq_set]
          simp only [S_row, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hEqr
        simp only [S_val, Finset.mem_filter, Finset.mem_univ, true_and] at hc_mem
        rw [hc_mem, hEqr]
  intro c
  exact haux (c.val.fst + 1) c (Nat.lt_succ_self _)

/-- Existence of the canonical (highest-weight) `FinSSYT` whenever `lam.colLen 0 ≤ m`. -/
theorem canonical_finSSYT_exists {lam : YoungDiagram} {m : ℕ} (hlen : lam.colLen 0 ≤ m) :
    ∃ T₀ : FinSSYT lam m,
      (∀ c : YoungBox lam, (T₀.val c).val = c.val.fst) ∧
      ∀ a : Fin m, finSSYTCount T₀.val a = lam.rowLen a.val := by
  have hcan_mem : ∀ c : YoungBox lam, c.val.fst < m := fun c =>
    lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
      (lam.up_left_mem le_rfl (Nat.zero_le _) c.prop)) hlen
  let T₀_fn : YoungBox lam → Fin m := fun c => ⟨c.val.fst, hcan_mem c⟩
  have hT₀ : IsFinSSYT T₀_fn :=
    ⟨fun _ _ hrow _ => le_of_eq (Fin.ext hrow), fun _ _ hrow _ => hrow⟩
  refine ⟨⟨T₀_fn, (mem_finSSYTFinset_iff _).mpr hT₀⟩, fun _ => rfl, fun a => ?_⟩
  have hEq_filt : (Finset.univ.filter fun c : YoungBox lam => T₀_fn c = a) =
      Finset.univ.filter fun c : YoungBox lam => c.val.fst = a.val := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, T₀_fn, Fin.ext_iff]
  rw [finSSYTCount, hEq_filt, card_youngBox_row_eq]

/-- Standard Young tableau predicate on `YoungBox lam → Fin lam.card`: bijective filling with
strictly increasing rows and columns. -/
@[expose] def IsSYT {lam : YoungDiagram} (T : YoungBox lam → Fin lam.card) : Prop :=
  Function.Bijective T ∧
  (∀ a b : YoungBox lam, a.val.fst = b.val.fst → a.val.snd < b.val.snd → T a < T b) ∧
  (∀ a b : YoungBox lam, a.val.fst < b.val.fst → a.val.snd = b.val.snd → T a < T b)

instance instDecidablePredIsSYT {lam : YoungDiagram} : DecidablePred (@IsSYT lam) := fun T =>
  decidable_of_iff
    ((∀ c₁ c₂ : YoungBox lam, T c₁ = T c₂ → c₁ = c₂) ∧
      (∀ k : Fin lam.card, ∃ c : YoungBox lam, T c = k) ∧
      (∀ a b : YoungBox lam, a.val.fst = b.val.fst → a.val.snd < b.val.snd → T a < T b) ∧
      (∀ a b : YoungBox lam, a.val.fst < b.val.fst → a.val.snd = b.val.snd → T a < T b))
    (by
      unfold IsSYT Function.Bijective Function.Injective Function.Surjective
      tauto)

/-- Computable finset of all standard Young tableaux of shape `lam`. -/
@[expose] def sytFinset (lam : YoungDiagram) : Finset (YoungBox lam → Fin lam.card) :=
  Finset.univ.filter IsSYT

/-- Subtype of standard Young tableaux of shape `lam`. -/
abbrev SYT (lam : YoungDiagram) : Type :=
  { T : YoungBox lam → Fin lam.card // T ∈ sytFinset lam }

/-! ### 3. List-of-lists tableaux and `ssytToRows` / `rowsToSSYT` bridges -/

/-- Row comparison relation (`≤` for standard RSK/Pieri, `<` for dual RSK). -/
@[expose] def rowRel {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) : Prop :=
  if strict then a ≤ b else a < b

/-- Column comparison relation (`<` for standard RSK/Pieri, `≤` for dual RSK). -/
@[expose] def colRel {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) : Prop :=
  if strict then a < b else a ≤ b

instance instDecidableRowRel {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) :
    Decidable (rowRel strict a b) :=
  match strict with
  | true => inferInstanceAs (Decidable (a ≤ b))
  | false => inferInstanceAs (Decidable (a < b))

instance instDecidableColRel {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) :
    Decidable (colRel strict a b) :=
  match strict with
  | true => inferInstanceAs (Decidable (a < b))
  | false => inferInstanceAs (Decidable (a ≤ b))

/-- Row- and column-monotone list-of-lists Young tableau invariant. -/
@[expose] def ValidTab {α : Type*} [LinearOrder α] (strict : Bool) (P : List (List α)) : Prop :=
  IsPartitionList (P.map List.length) ∧
  (∀ r ∈ P, r.Pairwise (rowRel strict)) ∧
  ∀ (i : ℕ) (hi1 : i < P.length) (hi2 : i + 1 < P.length) (c : ℕ)
    (hc1 : c < P[i].length) (hc2 : c < P[i + 1].length),
    colRel strict P[i][c] P[i + 1][c]

/-- The empty list is a valid tableau. -/
theorem validTab_nil {α : Type*} [LinearOrder α] (strict : Bool) :
    ValidTab strict ([] : List (List α)) :=
  ⟨⟨by simp, fun _ h => by simp at h⟩, fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- The tail of a valid tableau is valid. -/
theorem validTab_tail {α : Type*} [LinearOrder α] {strict : Bool} {rP : List α}
    {restP : List (List α)} (h : ValidTab strict (rP :: restP)) : ValidTab strict restP := by
  obtain ⟨⟨hpw, hpos⟩, hrows, hcols⟩ := h
  refine ⟨⟨(List.pairwise_cons.mp hpw).right, fun x hx => hpos x (List.mem_cons_of_mem _ hx)⟩,
    fun r hr => hrows r (List.mem_cons_of_mem _ hr), fun i hi1 hi2 c hc1 hc2 => ?_⟩
  exact hcols (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2) c hc1 hc2

/-- Prepending a valid top row to a valid tableau preserves `ValidTab`. -/
theorem validTab_cons {α : Type*} [LinearOrder α] {strict : Bool}
    {r0 : List α} {rest : List (List α)}
    (hrest : ValidTab strict rest) (hpos : 1 ≤ r0.length) (hr0 : r0.Pairwise (rowRel strict))
    (hlen : ∀ h : 0 < rest.length, (rest[0]'h).length ≤ r0.length)
    (hcol : ∀ (h : 0 < rest.length) (c : ℕ) (hc1 : c < r0.length) (hc2 : c < (rest[0]'h).length),
      colRel strict (r0[c]'hc1) ((rest[0]'h)[c]'hc2)) :
    ValidTab strict (r0 :: rest) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun l hl => ?_, hrest.left.left⟩
    cases rest with
    | nil => simp at hl
    | cons r1 rest1 =>
      have h0 := hlen (by simp)
      simp only [List.getElem_cons_zero] at h0
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact h0
      · exact ((List.pairwise_cons.mp hrest.left.left).left l hl').trans h0
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hpos
    · exact hrest.left.right x hx'
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hr0
    · exact hrest.right.left r hr'
  · intro i hi1 hi2 c hc1 hc2
    cases i with
    | zero => exact hcol (Nat.lt_of_succ_lt_succ hi2) c hc1 hc2
    | succ i' =>
      exact hrest.right.right i' (Nat.lt_of_succ_lt_succ hi1)
        (Nat.lt_of_succ_lt_succ hi2) c hc1 hc2

/-- Row lengths of a valid tableau are weakly decreasing. -/
theorem validTab_row_len_ge {α : Type*} [LinearOrder α] {strict : Bool}
    {P : List (List α)} (h : ValidTab strict P) {i j : ℕ} (hij : i ≤ j) (hj : j < P.length) :
    P[j].length ≤ P[i].length := by
  have hle : (P.map List.length)[j]'(by simpa only [List.length_map] using hj) ≤
      (P.map List.length)[i]'(by simpa only [List.length_map] using lt_of_le_of_lt hij hj) :=
    h.left.left.sortedGE.getElem_ge_getElem_of_le hij
  simpa only [List.getElem_map] using hle

/-- If row `0` of a valid tableau has length at most `1` and strictly exceeds row `1` when present,
the tail is empty. -/
theorem validTab_tail_eq_nil_of_corner {α : Type*} [LinearOrder α] {strict : Bool}
    {r0 : List α} {rest : List (List α)} (hP : ValidTab strict (r0 :: rest))
    (hlen : r0.length ≤ 1)
    (hcorn : ∀ h : 0 + 1 < (r0 :: rest).length, (r0 :: rest)[1].length < r0.length) :
    rest = [] := by
  cases rest with
  | nil => rfl
  | cons r1 rest1 =>
    have hlt := hcorn (by simp)
    have hr1_pos : 1 ≤ r1.length := hP.left.right r1.length (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
    omega

private theorem validTab_col_lt_of_lt {α : Type*} [LinearOrder α] {strict : Bool}
    {P : List (List α)} (hP : ValidTab strict P) {i₁ i₂ : ℕ} (hi1 : i₁ < P.length)
    (hi2 : i₂ < P.length) (hlt : i₁ < i₂) {c : ℕ} (hc1 : c < P[i₁].length)
    (hc2 : c < P[i₂].length) :
    colRel strict (P[i₁]'hi1)[c] (P[i₂]'hi2)[c] := by
  have htrans : ∀ {a b c : α}, colRel strict a b → colRel strict b c → colRel strict a c := by
    intro a b c h1 h2
    cases strict <;> simp only [colRel, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    · exact le_trans h1 h2
    · exact lt_trans h1 h2
  obtain ⟨d, hd⟩ : ∃ d, i₂ = i₁ + 1 + d := ⟨i₂ - i₁ - 1, by omega⟩
  induction d generalizing i₂ with
  | zero =>
    subst hd
    exact hP.right.right i₁ hi1 hi2 c hc1 hc2
  | succ d ih =>
    have hmid : i₁ + 1 + d < P.length := by omega
    have hcmid : c < P[i₁ + 1 + d].length :=
      lt_of_lt_of_le hc2 (validTab_row_len_ge hP (by omega) hi2)
    have h1 := ih hmid (by omega) hcmid rfl
    have h2 : colRel strict (P[i₁ + 1 + d]'hmid)[c] (P[i₂]'hi2)[c] := by
      subst hd
      exact hP.right.right (i₁ + 1 + d) hmid hi2 c hcmid hc2
    exact htrans h1 h2

/-- Young diagram shape of a valid list-of-lists tableau. -/
@[expose] def rowsToYoungDiagram {α : Type*} [LinearOrder α] {strict : Bool}
    (rows : List (List α)) (h : ValidTab strict rows) : YoungDiagram :=
  YoungDiagram.ofRowLens (rows.map List.length) h.left.left.sortedGE

@[simp] theorem rowsToYoungDiagram_rowLens {α : Type*} [LinearOrder α] {strict : Bool}
    (rows : List (List α)) (h : ValidTab strict rows) :
    (rowsToYoungDiagram rows h).rowLens = rows.map List.length :=
  YoungDiagram.rowLens_ofRowLens_eq_self fun x hx => h.left.right x hx

@[simp] theorem rowsToYoungDiagram_card {α : Type*} [LinearOrder α] {strict : Bool}
    (rows : List (List α)) (h : ValidTab strict rows) :
    (rowsToYoungDiagram rows h).card = (rows.map List.length).sum := by
  rw [← YoungDiagram.sum_rowLens_eq_card, rowsToYoungDiagram_rowLens]

@[simp] theorem rowsToYoungDiagram_colLen_zero {α : Type*} [LinearOrder α] {strict : Bool}
    (rows : List (List α)) (h : ValidTab strict rows) :
    (rowsToYoungDiagram rows h).colLen 0 = rows.length := by
  rw [← YoungDiagram.length_rowLens, rowsToYoungDiagram_rowLens, List.length_map]

/-- Row lengths of `rowsToYoungDiagram rows h` equal `(rows.getD i []).length`. -/
theorem rowsToYoungDiagram_rowLen {α : Type*} [LinearOrder α] {strict : Bool}
    (rows : List (List α)) (h : ValidTab strict rows) (i : ℕ) :
    (rowsToYoungDiagram rows h).rowLen i = (rows.getD i []).length := by
  rw [rowLen_eq_getD_rowLens, rowsToYoungDiagram_rowLens, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < rows.length
  · simp only [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  · simp only [List.getElem?_eq_none (not_lt.mp hi), Option.map_none, Option.getD_none,
      List.length_nil]

/-- Convert a `FinSSYT lam m` to its row-by-row list-of-lists representation. -/
@[expose] def ssytToRows {lam : YoungDiagram} {m : ℕ} (T : FinSSYT lam m) :
    List (List (Fin m)) :=
  (List.finRange (lam.colLen 0)).map fun i =>
    (List.finRange (lam.rowLen i.val)).map fun j =>
      T.val ⟨(i.val, j.val), YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt⟩

/-- Row lengths of `ssytToRows T` equal `lam.rowLens`. -/
theorem ssytToRows_map_length {lam : YoungDiagram} {m : ℕ} (T : FinSSYT lam m) :
    (ssytToRows T).map List.length = lam.rowLens := by
  refine List.ext_getElem (by simp only [ssytToRows, List.length_map, List.length_finRange,
    YoungDiagram.length_rowLens]) fun i h1 h2 => ?_
  simp only [ssytToRows, List.getElem_map, List.getElem_finRange, Fin.val_cast, List.length_map,
    List.length_finRange, YoungDiagram.get_rowLens]

/-- Indexing into `ssytToRows T`. -/
theorem ssytToRows_getElem {lam : YoungDiagram} {m : ℕ} (T : FinSSYT lam m)
    (i j : ℕ) (hi : i < (ssytToRows T).length) (hj : j < (ssytToRows T)[i].length) :
    (ssytToRows T)[i][j] =
      T.val ⟨(i, j), YoungDiagram.mem_iff_lt_rowLen.mpr (by
        have hlen := congrArg (fun l : List ℕ => l.getD i 0) (ssytToRows_map_length T)
        rw [rowLen_eq_getD_rowLens, ← hlen, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
        exact hj)⟩ := by
  simp only [ssytToRows, List.getElem_map, List.getElem_finRange, Fin.val_cast]

/-- `ssytToRows T` satisfies `ValidTab true`. -/
theorem ssytToRows_valid {lam : YoungDiagram} {m : ℕ} (T : FinSSYT lam m) :
    ValidTab true (ssytToRows T) := by
  have hT := (mem_finSSYTFinset_iff _).mp T.prop
  refine ⟨ssytToRows_map_length T ▸ rowLens_isPartitionList lam, ?_, ?_⟩
  · intro r hr
    simp only [ssytToRows, List.mem_map, List.mem_finRange, true_and] at hr
    obtain ⟨i, rfl⟩ := hr
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_map, List.getElem_finRange]
    exact hT.left _ _ rfl (le_of_lt hab)
  · intro i hi1 hi2 c hc1 hc2
    rw [ssytToRows_getElem T i c hi1 hc1, ssytToRows_getElem T (i + 1) c hi2 hc2]
    exact hT.right _ _ (by dsimp only; omega) rfl

/-- The shape of `ssytToRows T` recovers `lam`. -/
theorem rowsToYoungDiagram_ssytToRows {lam : YoungDiagram} {m : ℕ} (T : FinSSYT lam m) :
    rowsToYoungDiagram (ssytToRows T) (ssytToRows_valid T) = lam := by
  apply ext_rowLen
  intro i
  rw [rowLen_eq_getD_rowLens, rowLen_eq_getD_rowLens, rowsToYoungDiagram_rowLens,
    ssytToRows_map_length]

/-- Row length of `lam` matches `rows[i].length` when `rows.map List.length = lam.rowLens`. -/
theorem rowLen_eq_row_length {m : ℕ} {lam : YoungDiagram} {rows : List (List (Fin m))}
    (hshape : rows.map List.length = lam.rowLens) {i : ℕ} (hi : i < rows.length) :
    lam.rowLen i = rows[i].length := by
  rw [rowLen_eq_getD_rowLens, ← hshape, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

/-- Row coordinate of any `YoungBox lam` is bounded by `rows.length`. -/
theorem youngBox_fst_lt_rows_length {m : ℕ} {lam : YoungDiagram}
    {rows : List (List (Fin m))} (hshape : rows.map List.length = lam.rowLens)
    (c : YoungBox lam) : c.val.fst < rows.length := by
  have hlen : rows.length = lam.colLen 0 := by
    have := congrArg List.length hshape
    simpa only [List.length_map, YoungDiagram.length_rowLens] using this
  rw [hlen]
  exact YoungDiagram.mem_iff_lt_colLen.mp (lam.up_left_mem le_rfl (Nat.zero_le _) c.prop)

/-- Convert a valid `strict = true` list-of-lists tableau of shape `lam.rowLens` into a
`FinSSYT lam m`. -/
@[expose] def rowsToSSYT {lam : YoungDiagram} {m : ℕ} (rows : List (List (Fin m)))
    (hvalid : ValidTab true rows) (hshape : rows.map List.length = lam.rowLens) :
    FinSSYT lam m :=
  ⟨fun c =>
      have hi : c.val.fst < rows.length := youngBox_fst_lt_rows_length hshape c
      have hj : c.val.snd < rows[c.val.fst].length :=
        rowLen_eq_row_length hshape hi ▸ YoungDiagram.mem_iff_lt_rowLen.mp c.prop
      rows[c.val.fst][c.val.snd],
    (mem_finSSYTFinset_iff _).mpr ⟨fun a b hrow hcol => by
      rcases eq_or_lt_of_le hcol with hcolEq | hcolLt
      · have hab : a = b := Subtype.ext (Prod.ext hrow hcolEq)
        subst hab
        exact le_rfl
      · have hia : a.val.fst < rows.length := youngBox_fst_lt_rows_length hshape a
        have hib : b.val.fst < rows.length := youngBox_fst_lt_rows_length hshape b
        have hpw := hvalid.right.left _ (List.getElem_mem hia)
        have hja : a.val.snd < rows[a.val.fst].length :=
          rowLen_eq_row_length hshape hia ▸ YoungDiagram.mem_iff_lt_rowLen.mp a.prop
        have hjb : b.val.snd < rows[a.val.fst].length := by
          simp only [hrow]
          exact rowLen_eq_row_length hshape hib ▸ YoungDiagram.mem_iff_lt_rowLen.mp b.prop
        have h1 := List.pairwise_iff_getElem.mp hpw a.val.snd b.val.snd hja hjb hcolLt
        simp only [rowRel, ↓reduceIte] at h1
        convert h1 using 1
        simp only [hrow],
    fun a b hrow hcol => by
      have hia : a.val.fst < rows.length := youngBox_fst_lt_rows_length hshape a
      have hib : b.val.fst < rows.length := youngBox_fst_lt_rows_length hshape b
      have hja : a.val.snd < rows[a.val.fst].length :=
        rowLen_eq_row_length hshape hia ▸ YoungDiagram.mem_iff_lt_rowLen.mp a.prop
      have hjb : a.val.snd < rows[b.val.fst].length := by
        rw [hcol]
        exact rowLen_eq_row_length hshape hib ▸ YoungDiagram.mem_iff_lt_rowLen.mp b.prop
      have h1 := validTab_col_lt_of_lt hvalid hia hib hrow hja hjb
      simp only [colRel, ↓reduceIte] at h1
      convert h1 using 1
      simp only [hcol]⟩⟩

/-- Round-trip `rowsToSSYT (ssytToRows T) = T`. -/
theorem rowsToSSYT_ssytToRows {lam : YoungDiagram} {m : ℕ} (T : FinSSYT lam m) :
    rowsToSSYT (ssytToRows T) (ssytToRows_valid T) (ssytToRows_map_length T) = T := by
  apply Subtype.ext
  funext c
  dsimp only [rowsToSSYT]
  rw [ssytToRows_getElem]

/-- Round-trip `ssytToRows (rowsToSSYT rows) = rows`. -/
theorem ssytToRows_rowsToSSYT {lam : YoungDiagram} {m : ℕ} (rows : List (List (Fin m)))
    (hvalid : ValidTab true rows) (hshape : rows.map List.length = lam.rowLens) :
    ssytToRows (rowsToSSYT rows hvalid hshape) = rows := by
  have hlen : (ssytToRows (rowsToSSYT rows hvalid hshape)).length = rows.length := by
    have := congrArg List.length hshape
    simp only [ssytToRows, List.length_map, List.length_finRange, ← YoungDiagram.length_rowLens,
      ← this]
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have hrlen : (ssytToRows (rowsToSSYT rows hvalid hshape))[i].length = rows[i].length := by
    rw [← rowLen_eq_row_length (ssytToRows_map_length _) h1, rowLen_eq_row_length hshape h2]
  refine List.ext_getElem hrlen fun j hj1 hj2 => ?_
  rw [ssytToRows_getElem]
  rfl

private theorem card_youngBox_rows_eq_sum_count {lam : YoungDiagram} {m : ℕ}
    (rows : List (List (Fin m))) (hshape : rows.map List.length = lam.rowLens) (a : Fin m) :
    (Finset.univ.filter fun c : YoungBox lam =>
      (rows[c.val.fst]'(youngBox_fst_lt_rows_length hshape c))[c.val.snd]'(
        rowLen_eq_row_length hshape _ ▸ YoungDiagram.mem_iff_lt_rowLen.mp c.prop) = a).card =
      (rows.map (·.count a)).sum := by
  rw [← Fin.sum_univ_getElem]
  have hpart : (Finset.univ.filter fun c : YoungBox lam =>
        (rows[c.val.fst]'(youngBox_fst_lt_rows_length hshape c))[c.val.snd]'(
          rowLen_eq_row_length hshape _ ▸ YoungDiagram.mem_iff_lt_rowLen.mp c.prop) = a) =
      (Finset.univ : Finset (Fin rows.length)).biUnion fun i =>
        Finset.univ.filter fun c : YoungBox lam =>
          c.val.fst = i.val ∧
            (rows[c.val.fst]'(youngBox_fst_lt_rows_length hshape c))[c.val.snd]'(
              rowLen_eq_row_length hshape _ ▸ YoungDiagram.mem_iff_lt_rowLen.mp c.prop) = a := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h => ⟨⟨c.val.fst, youngBox_fst_lt_rows_length hshape c⟩, rfl, h⟩,
      fun ⟨_, _, h⟩ => h⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_bij (fun i _ => ⟨i.val, by rw [List.length_map]; exact i.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by rw [← List.length_map (f := List.count a)]; exact j.isLt⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      fun i _ => ?_
    simp only [Fin.getElem_fin, List.getElem_map, List.count_eq_countP,
      List.countP_eq_card_filter_getElem]
    refine Finset.card_bij
      (fun c hc => ⟨c.val.snd, by
        have hrow := (Finset.mem_filter.mp hc).right.left
        rw [← rowLen_eq_row_length hshape i.isLt, ← hrow]
        exact YoungDiagram.mem_iff_lt_rowLen.mp c.prop⟩)
      ?_ ?_ ?_
    · intro c hc
      obtain ⟨hrow, hval⟩ := (Finset.mem_filter.mp hc).right
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
      simpa [hrow] using hval
    · intro c₁ hc₁ c₂ hc₂ hEq
      have h1 := (Finset.mem_filter.mp hc₁).right.left
      have h2 := (Finset.mem_filter.mp hc₂).right.left
      exact Subtype.ext (Prod.ext (h1.trans h2.symm) (congrArg Fin.val hEq))
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hj
      have hj_lt : j.val < lam.rowLen i.val := (rowLen_eq_row_length hshape i.isLt).symm ▸ j.isLt
      exact ⟨⟨(i.val, j.val), YoungDiagram.mem_iff_lt_rowLen.mpr hj_lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hj⟩, Fin.ext rfl⟩
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
    exact hne (Fin.ext (hc1.left.symm.trans hc2.left))

/-- Letter counts of `rowsToSSYT` equal `(rows.map (·.count a)).sum`. -/
theorem rowsToSSYT_count {lam : YoungDiagram} {m : ℕ} (rows : List (List (Fin m)))
    (hvalid : ValidTab true rows) (hshape : rows.map List.length = lam.rowLens) (a : Fin m) :
    finSSYTCount (rowsToSSYT rows hvalid hshape).val a = (rows.map (·.count a)).sum :=
  card_youngBox_rows_eq_sum_count rows hshape a

/-- Letter counts of a `FinSSYT` match row-list flattening counts. -/
theorem finSSYTCount_eq_flatten_count {lam : YoungDiagram} {m : ℕ}
    (T : FinSSYT lam m) (a : Fin m) :
    finSSYTCount T.val a = (ssytToRows T).flatten.count a := by
  rw [← rowsToSSYT_ssytToRows T, rowsToSSYT_count, ssytToRows_rowsToSSYT, List.count_flatten]

/-- Transpose-dual conversion: a `ValidTab false` list-of-lists tableau of shape `lam.rowLens`
defines a `FinSSYT lam.transpose m`. -/
@[expose] def rowsToConjSSYT {lam : YoungDiagram} {m : ℕ} (rows : List (List (Fin m)))
    (hvalid : ValidTab false rows) (hshape : rows.map List.length = lam.rowLens) :
    FinSSYT lam.transpose m :=
  ⟨fun c =>
      let c' : YoungBox lam := ⟨c.val.swap, YoungDiagram.mem_transpose.mp c.prop⟩
      have hi : c'.val.fst < rows.length := youngBox_fst_lt_rows_length hshape c'
      have hj : c'.val.snd < rows[c'.val.fst].length :=
        rowLen_eq_row_length hshape hi ▸ YoungDiagram.mem_iff_lt_rowLen.mp c'.prop
      rows[c'.val.fst][c'.val.snd],
    (mem_finSSYTFinset_iff _).mpr ⟨fun a b hrow hcol => by
      rcases a with ⟨⟨ai, aj⟩, ha⟩
      rcases b with ⟨⟨bi, bj⟩, hb⟩
      dsimp only at hrow hcol ⊢
      subst hrow
      rcases eq_or_lt_of_le hcol with rfl | hcolLt
      · exact le_rfl
      · have hia : aj < rows.length :=
          youngBox_fst_lt_rows_length hshape ⟨(aj, ai), YoungDiagram.mem_transpose.mp ha⟩
        have hib : bj < rows.length :=
          youngBox_fst_lt_rows_length hshape ⟨(bj, ai), YoungDiagram.mem_transpose.mp hb⟩
        have hja : ai < rows[aj].length :=
          rowLen_eq_row_length hshape hia ▸
            YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_transpose.mp ha)
        have hjb : ai < rows[bj].length :=
          rowLen_eq_row_length hshape hib ▸
            YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_transpose.mp hb)
        simpa only [colRel, Bool.false_eq_true, ↓reduceIte, Prod.fst_swap, Prod.snd_swap] using
          validTab_col_lt_of_lt hvalid hia hib hcolLt hja hjb,
    fun a b hrow hcol => by
      rcases a with ⟨⟨ai, aj⟩, ha⟩
      rcases b with ⟨⟨bi, bj⟩, hb⟩
      dsimp only at hrow hcol ⊢
      subst hcol
      have hia : aj < rows.length :=
        youngBox_fst_lt_rows_length hshape ⟨(aj, ai), YoungDiagram.mem_transpose.mp ha⟩
      have hpw := hvalid.right.left _ (List.getElem_mem hia)
      have hja : ai < rows[aj].length :=
        rowLen_eq_row_length hshape hia ▸
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_transpose.mp ha)
      have hjb : bi < rows[aj].length :=
        rowLen_eq_row_length hshape hia ▸
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_transpose.mp hb)
      simpa only [rowRel, Bool.false_eq_true, ↓reduceIte, Prod.fst_swap, Prod.snd_swap] using
        List.pairwise_iff_getElem.mp hpw ai bi hja hjb hrow⟩⟩

/-- Convert a `FinSSYT lam.transpose m` to its transpose-dual `ValidTab false` row list of shape
`lam.rowLens`. -/
@[expose] def conjSSYTToRows {lam : YoungDiagram} {m : ℕ} (T : FinSSYT lam.transpose m) :
    List (List (Fin m)) :=
  (List.finRange (lam.colLen 0)).map fun i =>
    (List.finRange (lam.rowLen i.val)).map fun j =>
      T.val ⟨(j.val, i.val),
        YoungDiagram.mem_transpose.mpr (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)⟩

/-- Row lengths of `conjSSYTToRows T` equal `lam.rowLens`. -/
theorem conjSSYTToRows_map_length {lam : YoungDiagram} {m : ℕ} (T : FinSSYT lam.transpose m) :
    (conjSSYTToRows T).map List.length = lam.rowLens := by
  refine List.ext_getElem (by simp only [conjSSYTToRows, List.length_map, List.length_finRange,
    YoungDiagram.length_rowLens]) fun i h1 h2 => ?_
  simp only [conjSSYTToRows, List.getElem_map, List.getElem_finRange, Fin.val_cast, List.length_map,
    List.length_finRange, YoungDiagram.get_rowLens]

/-- `conjSSYTToRows T` satisfies `ValidTab false`. -/
theorem conjSSYTToRows_valid {lam : YoungDiagram} {m : ℕ} (T : FinSSYT lam.transpose m) :
    ValidTab false (conjSSYTToRows T) := by
  have hT := (mem_finSSYTFinset_iff _).mp T.prop
  refine ⟨conjSSYTToRows_map_length T ▸ rowLens_isPartitionList lam, ?_, ?_⟩
  · intro r hr
    simp only [conjSSYTToRows, List.mem_map, List.mem_finRange, true_and] at hr
    obtain ⟨i, rfl⟩ := hr
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_map, List.getElem_finRange, rowRel, Bool.false_eq_true, ↓reduceIte]
    exact hT.right _ _ hab rfl
  · intro i hi1 hi2 c hc1 hc2
    simp only [conjSSYTToRows, List.getElem_map, List.getElem_finRange, colRel,
      Bool.false_eq_true, ↓reduceIte]
    exact hT.left _ _ rfl (Nat.le_succ i)

/-- Round-trip `conjSSYTToRows (rowsToConjSSYT rows) = rows`. -/
theorem conjSSYTToRows_rowsToConjSSYT {lam : YoungDiagram} {m : ℕ}
    (rows : List (List (Fin m))) (hvalid : ValidTab false rows)
    (hshape : rows.map List.length = lam.rowLens) :
    conjSSYTToRows (rowsToConjSSYT rows hvalid hshape) = rows := by
  have hlen : (conjSSYTToRows (rowsToConjSSYT rows hvalid hshape)).length = rows.length := by
    have := congrArg List.length hshape
    simp only [conjSSYTToRows, List.length_map, List.length_finRange, ← YoungDiagram.length_rowLens,
      ← this]
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have hrlen : (conjSSYTToRows (rowsToConjSSYT rows hvalid hshape))[i].length = rows[i].length := by
    rw [← rowLen_eq_row_length (conjSSYTToRows_map_length _) h1, rowLen_eq_row_length hshape h2]
  refine List.ext_getElem hrlen fun j hj1 hj2 => ?_
  simp only [conjSSYTToRows, rowsToConjSSYT, List.getElem_map, List.getElem_finRange,
    Fin.val_cast, Prod.fst_swap, Prod.snd_swap]

/-- Round-trip `rowsToConjSSYT (conjSSYTToRows T) = T`. -/
theorem rowsToConjSSYT_conjSSYTToRows {lam : YoungDiagram} {m : ℕ}
    (T : FinSSYT lam.transpose m) :
    rowsToConjSSYT (conjSSYTToRows T) (conjSSYTToRows_valid T)
      (conjSSYTToRows_map_length T) = T := by
  apply Subtype.ext
  funext c
  simp only [rowsToConjSSYT, conjSSYTToRows, List.getElem_map, List.getElem_finRange,
    Fin.val_cast, Prod.fst_swap, Prod.snd_swap]

/-- Letter counts of `rowsToConjSSYT` equal `(rows.map (·.count a)).sum`. -/
theorem rowsToConjSSYT_count {lam : YoungDiagram} {m : ℕ} (rows : List (List (Fin m)))
    (hvalid : ValidTab false rows) (hshape : rows.map List.length = lam.rowLens) (a : Fin m) :
    finSSYTCount (rowsToConjSSYT rows hvalid hshape).val a = (rows.map (·.count a)).sum := by
  rw [← card_youngBox_rows_eq_sum_count rows hshape a]
  refine Finset.card_bij
    (fun c _ => ⟨c.val.swap, YoungDiagram.mem_transpose.mp c.prop⟩)
    (fun c hc => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hc)
    (fun c₁ _ c₂ _ h => Subtype.ext (Prod.swap_injective (congrArg Subtype.val h)))
    (fun c hc => ⟨⟨c.val.swap, YoungDiagram.mem_transpose.mpr (by simp)⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      simpa [rowsToConjSSYT] using hc,
      Subtype.ext (Prod.swap_swap c.val)⟩)

/-! ### 4. Single canonical Schur polynomial `schurPoly` and vanishing criterion -/

/-- Canonical combinatorial Schur polynomial `s_λ(X_0, …, X_{n-1})` over any commutative ring `R`
indexed by Mathlib's `YoungDiagram`. -/
@[expose] noncomputable def schurPoly (R : Type u) [CommRing R] (n : ℕ) (lam : YoungDiagram) :
    MvPolynomial (Fin n) R :=
  ∑ T ∈ (boundedSSYTFinset lam n).attach,
    ∏ c ∈ lam.cells.attach,
      MvPolynomial.X ⟨T.val c.val.fst c.val.snd,
        (mem_boundedSSYTFinset_iff lam n T.val).mp T.prop c.val c.prop⟩

/-- `schurPoly` expressed as a sum over `FinSSYT lam n` of variable products. -/
theorem schurPoly_eq_sum_finSSYT (R : Type u) [CommRing R] (n : ℕ) (lam : YoungDiagram) :
    schurPoly R n lam =
      ∑ T : FinSSYT lam n,
        ∏ c : YoungBox lam, (MvPolynomial.X (T.val c) : MvPolynomial (Fin n) R) := by
  unfold schurPoly
  symm
  refine Finset.sum_equiv (finSSYTEquivBounded lam n)
    (fun _ => by simp only [Finset.mem_univ, Finset.mem_attach]) fun T _ => ?_
  refine Finset.prod_equiv (Equiv.refl (YoungBox lam))
    (fun _ => by simp only [Finset.mem_univ, Finset.mem_attach]) fun c _ => ?_
  congr 1
  apply Fin.ext
  exact (finSSYTToTableau_apply_mem T c.prop).symm

/-- `schurPoly` expressed as a sum of unit-coefficient monomials indexed by `FinSSYT lam n`. -/
theorem schurPoly_eq_sum_monomial (R : Type u) [CommRing R] (n : ℕ) (lam : YoungDiagram) :
    schurPoly R n lam =
      ∑ T : FinSSYT lam n,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (finSSYTCount T.val)) (1 : R) := by
  rw [schurPoly_eq_sum_finSSYT]
  refine Finset.sum_congr rfl fun T _ => ?_
  exact MvPolynomial.prod_X_eq_monomial_count Finset.univ T.val

/-- Exact vanishing criterion `s_λ(X_0, …, X_{n-1}) = 0 ↔ n < ℓ(λ)` over any nontrivial commutative
ring `R`. -/
theorem schurPoly_eq_zero_iff (R : Type u) [CommRing R] [Nontrivial R] (n : ℕ)
    (lam : YoungDiagram) :
    schurPoly R n lam = 0 ↔ n < lam.colLen 0 := by
  constructor
  · intro hzero
    by_contra hle
    have hlen : lam.colLen 0 ≤ n := not_lt.mp hle
    let w : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a : Fin n => lam.rowLen a.val
    have hcoeff : (schurPoly R n lam).coeff w = (1 : R) := by
      rw [schurPoly_eq_sum_monomial, MvPolynomial.coeff_sum]
      obtain ⟨T₀, hT₀_val, hT₀_wt_fn⟩ := canonical_finSSYT_exists hlen
      have hT₀_wt : Finsupp.equivFunOnFinite.symm (finSSYTCount T₀.val) = w := by
        ext a
        exact hT₀_wt_fn a
      rw [Finset.sum_eq_single T₀]
      · rw [hT₀_wt, MvPolynomial.coeff_monomial]
        simp only [↓reduceIte]
      · intro T _ hne
        rw [MvPolynomial.coeff_monomial]
        split_ifs with hEq
        · exfalso
          apply hne
          apply Subtype.ext
          funext c
          have hwt : ∀ a : Fin n, finSSYTCount T.val a = lam.rowLen a.val := fun a =>
            congrArg (fun d : Fin n →₀ ℕ => d a) hEq.symm
          exact Fin.ext ((finSSYT_eq_canonical_of_weight
            ((mem_finSSYTFinset_iff _).mp T.prop) hwt c).trans (hT₀_val c).symm)
        · rfl
      · intro hnot
        exact absurd (Finset.mem_univ T₀) hnot
    rw [hzero, AddMonoidAlgebra.coeff_zero, zero_apply] at hcoeff
    exact zero_ne_one hcoeff
  · intro hlt
    rw [schurPoly_eq_sum_finSSYT]
    refine Finset.sum_eq_zero fun T _ => ?_
    exfalso
    have hcell : (n, 0) ∈ lam.cells := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    have hle := finSSYT_row_le_val ((mem_finSSYTFinset_iff _).mp T.prop) ⟨(n, 0), hcell⟩
    have hlt' := (T.val ⟨(n, 0), hcell⟩).isLt
    dsimp only at hle
    omega

end Cslib.Combinatorics.YoungTableaux
