/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeCuts
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ColumnOrder
import CslibFrontier.Tactic.FinIndex

/-!
# Exterior forms of a matrix and the parity of their signs

For a `k × n` matrix `C` and `h ≥ 1`, the *exterior form* `Ω_h(C)`
[Anonymous, Section 4.4][Anonymous2026MonotoneCNF] [OpenAI2026HamiltonianPermanent, Section 8]
has one input for each column `c_l`, from the exterior algebra of `c_l ⊗ K^h`: it wedges the
inputs in the order of the columns, takes the component of top degree, and applies a volume form
on `K^k ⊗ K^h`. In the basis of wedge monomials `⋀_{e : x_{le} = 1} (c_l ⊗ e_e)`, indexed by words
`x_{l ·} ∈ {0, 1}^h`, it is the determinant of the vectors `c_l ⊗ e_e` over the occupied positions
`(l, e)`, listed in the order of the columns and, within a column, of the copies, and `0` unless
there are `h k` of them. `Cslib.ForMathlib.Matrix.exteriorForm` is this coordinate formula, with
the determinant in the basis of `K^k ⊗ K^h` listed copy by copy as the volume form; any other
volume form is a nonzero multiple of it. It is not built from Mathlib's `ExteriorAlgebra`. For
`h = 1` it is the minor table (`Matrix.minorTable`).

**Regrouping by copies.** Listing the occupied positions copy by copy makes the matrix block
diagonal, with the minors of `C` on the columns of each copy as blocks. Listing them back in column
order costs `-1` for each pair of positions listed the other way round: a position of an earlier
column and a later copy before one of a later column and an earlier copy
(`Cslib.ForMathlib.Matrix.exteriorForm_eq_neg_one_pow_mul_prod`). So the exterior form is a sign
times the product of the `h` minor tables of the copies.

**The sign, site by site.** When the `d * a` columns are `d` sites of `a` slots each, the slot
`j` of the site `i` being the column `finProdFinEquiv (i, j) = j + a i`, the pairs listed the other
way round are those within a site, and those across two sites, which count
`n_{ie} n_{i'e'}` for the numbers `n_{ie}` of occupied slots of the site `i` in the copy `e`
(`Cslib.Circuits.card_copyInversions_eq`). Modulo two only their parities matter, so the sign is a
sign for each site, from its own word, times a sign of the parities of the blocks: `-1` for each
inversion of the `d × h` table of parities, the same `Cslib.Circuits.copyInversions` applied to
`Cslib.Circuits.siteParity x` (`Cslib.Circuits.neg_one_pow_copyInversions`,
`Cslib.ForMathlib.Matrix.exteriorForm_eq_sites`).

This is the algebraic identity in the proof of the parity correction
[Anonymous, Lemma 15][Anonymous2026MonotoneCNF]. The price inequality of Lemma 15 is not
formalized here; it remains open in #8623.

## Main definitions

* `Cslib.ForMathlib.Matrix.exteriorForm`: the exterior form `Ω_h(C)` on the wedge monomials.
* `Cslib.Circuits.copyInversions`: the pairs of occupied positions listed in opposite orders by
  the columns and by the copies.
* `Cslib.Circuits.siteWord`, `Cslib.Circuits.blockCount`, `Cslib.Circuits.siteParity`: the word,
  the numbers of occupied slots and their parities, of a site.

## Main results

* `Cslib.ForMathlib.Matrix.exteriorForm_eq_neg_one_pow_mul_prod`: the exterior form is `±` the
  product of the minor tables of the copies.
* `Cslib.Circuits.card_copyInversions_eq`: the inversions, within sites and across sites.
* `Cslib.Circuits.neg_one_pow_copyInversions`, `Cslib.ForMathlib.Matrix.exteriorForm_eq_sites`:
  the sign is a sign for each site times a sign of the parities.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 4.4 and Lemma 15][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

/-- `finProdFinEquiv` is the lexicographic order: `(a, b) ↦ b + q a`. -/
private theorem finProdFinEquiv_lt_iff {p q : ℕ} (a b : Fin p × Fin q) :
    finProdFinEquiv a < finProdFinEquiv b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := by
  obtain ⟨⟨l, hl⟩, ⟨e, he⟩⟩ := a
  obtain ⟨⟨l', hl'⟩, ⟨e', he'⟩⟩ := b
  simp only [Fin.lt_def, finProdFinEquiv_apply_val, Fin.mk.injEq]
  rcases lt_trichotomy l l' with hll | rfl | hll
  · simp only [hll, true_or, iff_true]
    nlinarith
  · simp
  · simp only [hll.not_gt, hll.ne', false_or, false_and, iff_false, not_lt]
    nlinarith

namespace Cslib.Circuits

/-- The pairs of occupied positions `(l, e)` (column `l` in copy `e`) listed in opposite orders by
the columns and by the copies: a position of a later column and an earlier copy, and one of an
earlier column and a later copy. -/
@[expose] def copyInversions {n h : ℕ} (x : Fin n → Fin h → Bool) :
    Finset ((Fin n × Fin h) × (Fin n × Fin h)) :=
  univ.filter fun ⟨P, Q⟩ => x P.1 P.2 ∧ x Q.1 Q.2 ∧ P.2 < Q.2 ∧ Q.1 < P.1

end Cslib.Circuits

namespace Cslib.ForMathlib.Matrix

open Cslib.Circuits Cslib.ForMathlib.Finset _root_.Matrix

variable {K : Type*} [Field K] {k n h : ℕ}

/-! ### The exterior form -/

/-- The occupied positions `(l, e)` of a word: column `l` in copy `e`. -/
private def occupied (x : Fin n → Fin h → Bool) : Finset (Fin n × Fin h) :=
  univ.filter fun p => x p.1 p.2

/-- The order of the columns, and within a column of the copies: `(l, e) ↦ e + h l`. -/
private def slotKey : Fin n × Fin h ↪ Fin (n * h) :=
  finProdFinEquiv.toEmbedding

/-- The order of the copies, and within a copy of the columns: `(l, e) ↦ l + n e`. -/
private def copyKey : Fin n × Fin h ↪ Fin (h * n) :=
  ((Equiv.prodComm _ _).trans finProdFinEquiv).toEmbedding

/-- The coordinate `(f, r)` of the vector `c_l ⊗ e_e` of `K^k ⊗ K^h` at the position `p = (l, e)`:
`C r l` if `f = e`, and `0` otherwise. The coordinates are listed copy by copy. -/
private def tensorCol (C : Matrix (Fin k) (Fin n) K) (p : Fin n × Fin h) (i : Fin (h * k)) : K :=
  if p.2 = (finProdFinEquiv.symm i).1 then C (finProdFinEquiv.symm i).2 p.1 else 0

/-- The *exterior form* `Ω_h(C)` [Anonymous, Section 4.4][Anonymous2026MonotoneCNF] at the word
`x`, in the basis of wedge monomials: the determinant of the vectors `c_l ⊗ e_e` of `K^k ⊗ K^h`
over the positions `(l, e)` with `x l e`, listed in the order of the columns and within a column of
the copies, with the coordinates listed copy by copy, and `0` unless there are `h k` positions. -/
noncomputable def exteriorForm (C : Matrix (Fin k) (Fin n) K) (h : ℕ)
    (x : Fin n → Fin h → Bool) : K :=
  if hx : (occupied x).card = h * k then
    (of fun i j =>
      tensorCol C (Cslib.ForMathlib.Finset.enumBy slotKey (occupied x) hx j : Fin n × Fin h) i).det
  else 0

private theorem card_occupied_by_column (x : Fin n → Fin h → Bool) :
    (occupied x).card = ∑ i, (univ.filter fun e => x i e).card := by
  simp only [occupied, card_filter, Fintype.sum_prod_type]

/-- Outside top degree the exterior form vanishes. -/
theorem exteriorForm_eq_zero_of_degree (C : Matrix (Fin k) (Fin n) K)
    (x : Fin n → Fin h → Bool) (hd : ∑ i, (univ.filter fun e => x i e).card ≠ h * k) :
    exteriorForm C h x = 0 := by
  rw [exteriorForm, dite_eq_right (by rwa [card_occupied_by_column])]

/-- In top degree, any column-major, strictly increasing enumeration of the occupied positions
gives the determinant defining the exterior form. -/
theorem exteriorForm_eq_det_of_strictMono (C : Matrix (Fin k) (Fin n) K)
    (x : Fin n → Fin h → Bool) (hd : ∑ i, (univ.filter fun e => x i e).card = h * k)
    (f : Fin (h * k) → Fin n × Fin h) (hf : ∀ i, x (f i).1 (f i).2 = true)
    (hmono : ∀ i j, i < j → (f i).1 < (f j).1 ∨ (f i).1 = (f j).1 ∧ (f i).2 < (f j).2) :
    exteriorForm C h x = (of fun r j =>
      if (f j).2 = (finProdFinEquiv.symm r).1 then C (finProdFinEquiv.symm r).2 (f j).1
      else 0).det := by
  have hc := (card_occupied_by_column x).trans hd
  rw [exteriorForm, dite_eq_left hc]
  congr 1
  ext r j
  have he := Cslib.ForMathlib.Finset.enumBy_eq_of_strictMono slotKey (occupied x) hc f
    (fun i => mem_filter.mpr ⟨mem_univ _, hf i⟩)
    (fun i j hij => (finProdFinEquiv_lt_iff _ _).2 (hmono i j hij)) j
  simp only [of_apply, he, tensorCol]

/-! ### Regrouping by copies -/

/-- A pair is listed in opposite orders by the copies and the columns exactly when the first
position has the earlier copy and the later column. -/
private theorem copyKey_lt_and_slotKey_lt_iff (a b : Fin n × Fin h) :
    (copyKey a < copyKey b ∧ slotKey b < slotKey a) ↔ (a.2 < b.2 ∧ b.1 < a.1) := by
  simp only [copyKey, slotKey, Function.Embedding.coeFn_mk, Equiv.trans_apply,
    Equiv.prodComm_apply, finProdFinEquiv_lt_iff]
  fin_index [Prod.fst_swap, Prod.snd_swap]

/-- The occupied positions are counted copy by copy. -/
private theorem card_occupied (x : Fin n → Fin h → Bool) :
    (occupied x).card = ∑ e, (univ.filter fun l => x l e).card := by
  rw [occupied, card_filter, Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun e _ => (card_filter _ _).symm

/-- **The inversions** between the order of the copies and the order of the columns. -/
private theorem card_inversionsBetween (x : Fin n → Fin h → Bool) {m : ℕ}
    (hx : (occupied x).card = m) :
    (inversionsBetween (enumBy copyKey (occupied x) hx) (enumBy slotKey (occupied x) hx)).card =
      (copyInversions x).card := by
  refine card_bij (fun p _ => ((p.2 : Fin n × Fin h), (p.1 : Fin n × Fin h))) ?_ ?_ ?_
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hp
    simp only [inversionsBetween, mem_filter, mem_univ, true_and, enumBy_symm_lt_iff] at hp
    simp only [occupied, mem_filter, mem_univ, true_and] at ha hb
    simpa [copyInversions, ha, hb] using (copyKey_lt_and_slotKey_lt_iff b a).mp hp.symm
  · rintro ⟨⟨a, _⟩, ⟨b, _⟩⟩ _ ⟨⟨a', _⟩, ⟨b', _⟩⟩ _ hab
    simp_all
  · rintro ⟨a, b⟩ hq
    simp only [copyInversions, mem_filter, mem_univ, true_and] at hq
    refine ⟨(⟨b, by simp [occupied, hq.2.1]⟩, ⟨a, by simp [occupied, hq.1]⟩), ?_, rfl⟩
    simpa [inversionsBetween, enumBy_symm_lt_iff, and_comm] using
      (copyKey_lt_and_slotKey_lt_iff a b).mpr hq.2.2

/-- The columns of the copy `e`, listed in increasing order, when there are `k` of them. -/
private noncomputable def copyCols (x : Fin n → Fin h → Bool) (e : Fin h)
    (hI : (univ.filter fun l => x l e).card = k) : Fin k ↪o Fin n :=
  (univ.filter fun l => x l e).orderEmbOfFin hI

/-- The listed columns of the copy `e` are occupied in it. -/
private theorem copyCols_mem (x : Fin n → Fin h → Bool) (e : Fin h)
    (hI : (univ.filter fun l => x l e).card = k) (s : Fin k) : x (copyCols x e hI s) e = true :=
  (mem_filter.mp (orderEmbOfFin_mem _ hI s)).2

/-- **Block diagonal.** When every copy has `k` occupied columns, the determinant in the order of
the copies is the product of the minor tables of the copies. -/
private theorem det_copy_eq_prod (C : Matrix (Fin k) (Fin n) K) (x : Fin n → Fin h → Bool)
    (hx : (occupied x).card = h * k) (hI : ∀ e, (univ.filter fun l => x l e).card = k) :
    (of fun i j => tensorCol C (enumBy copyKey (occupied x) hx j : Fin n × Fin h) i).det =
      ∏ e, C.minorTable fun l => x l e := by
  -- The enumeration in the order of the copies, by copy `e` and rank `s` within the copy.
  set F : Fin h × Fin k → Fin n × Fin h := fun es => (copyCols x es.1 (hI es.1) es.2, es.1)
  have hmono (i j : Fin (h * k)) (hij : i < j) :
      copyKey (F (finProdFinEquiv.symm i)) < copyKey (F (finProdFinEquiv.symm j)) := by
    obtain ⟨⟨e, s⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨e', s'⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [copyKey, F, Equiv.symm_apply_apply, Function.Embedding.coeFn_mk,
      Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, finProdFinEquiv_lt_iff] at hij ⊢
    rcases hij with he | ⟨rfl, hs⟩
    · exact Or.inl he
    · exact Or.inr ⟨rfl, (copyCols x e (hI e)).strictMono hs⟩
  have henum (j) :
      (enumBy copyKey (occupied x) hx j : Fin n × Fin h) = F (finProdFinEquiv.symm j) :=
    enumBy_eq_of_strictMono copyKey (occupied x) hx _
      (fun j => by simp [occupied, F, copyCols_mem]) hmono j
  -- The block diagonal matrix of the minors.
  set M : Fin h → Matrix (Fin k) (Fin k) K := fun e => C.submatrix id (copyCols x e (hI e))
  set E : Fin (h * k) ≃ Fin k × Fin h := finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
  have hmat : (of fun i j => tensorCol C (F (finProdFinEquiv.symm j)) i) =
      (blockDiagonal M).submatrix E E := by
    ext i j
    obtain ⟨⟨f, r⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨e, s⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [of_apply, tensorCol, F, Equiv.symm_apply_apply, submatrix_apply, E,
      Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, blockDiagonal_apply, M]
    rcases eq_or_ne e f with rfl | hef
    · simp
    · simp [hef, hef.symm]
  simp only [henum]
  rw [hmat, det_submatrix_equiv_self, det_blockDiagonal]
  exact prod_congr rfl fun e _ =>
    (C.minorTable_eq_det (copyCols x e (hI e)) (copyCols_mem x e (hI e)) (hI e)).symm

/-- **More than `k` columns in a copy.** The vectors `c_l ⊗ e_e` of one copy `e` lie in a space of
dimension `k`, so more than `k` of them make every determinant of the occupied positions vanish. -/
private theorem det_eq_zero_of_lt_card (C : Matrix (Fin k) (Fin n) K) (x : Fin n → Fin h → Bool)
    (enum : Fin (h * k) ≃ occupied x) {e : Fin h} (he : k < (univ.filter fun l => x l e).card) :
    (of fun i j => tensorCol C (enum j : Fin n × Fin h) i).det = 0 := by
  by_contra hdet
  -- The columns of the copy `e` are the vectors `c_l` placed in its block by a linear map `ψ`.
  let J := {j : Fin (h * k) // (enum j : Fin n × Fin h).2 = e}
  let ψ : (Fin k → K) →ₗ[K] (Fin (h * k) → K) := LinearMap.pi fun i =>
    if (finProdFinEquiv.symm i).1 = e then LinearMap.proj (finProdFinEquiv.symm i).2 else 0
  have hJ : LinearIndependent K (ψ ∘ fun j : J => fun r => C r (enum j.val : Fin n × Fin h).1) := by
    convert (linearIndependent_cols_of_det_ne_zero hdet).comp _ Subtype.val_injective using 1
    funext j i
    simp only [Function.comp_apply, ψ, LinearMap.pi_apply, col_apply, of_apply, tensorCol,
      j.property]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  have hcard := hJ.of_comp.fintype_card_le_finrank
  rw [Module.finrank_fin_fun] at hcard
  -- Each column `l` with `x l e` gives a column of the copy `e`.
  have hle : (univ.filter fun l => x l e).card ≤ Fintype.card J := by
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective (fun l => ⟨enum.symm ⟨(l.val, e), by
      simpa [occupied] using (mem_filter.mp l.property).2⟩, by simp⟩) fun l l' hl => ?_
    have hll := congrArg (fun j : J => (enum j.val : Fin n × Fin h).1) hl
    simp only [Equiv.apply_symm_apply] at hll
    exact Subtype.ext hll
  omega

/-- **The exterior form regrouped by copies** [Anonymous, Lemma 15][Anonymous2026MonotoneCNF]: it is
the product of the minor tables of the `h` copies, times `-1` for each pair of occupied positions
with the earlier copy in the later column (`Cslib.Circuits.copyInversions`). -/
theorem exteriorForm_eq_neg_one_pow_mul_prod (C : Matrix (Fin k) (Fin n) K)
    (x : Fin n → Fin h → Bool) :
    exteriorForm C h x = (-1) ^ (copyInversions x).card * ∏ e, C.minorTable fun l => x l e := by
  unfold exteriorForm
  split_ifs with hx
  · rw [det_of_cols_reorder (fun (p : occupied x) i => tensorCol C (p : Fin n × Fin h) i)
      (enumBy copyKey (occupied x) hx), card_inversionsBetween]
    congr 1
    by_cases hI : ∀ e, (univ.filter fun l => x l e).card = k
    · exact det_copy_eq_prod C x hx hI
    -- Otherwise some copy has more than `k` columns, since there are `h k` in all.
    obtain ⟨e, he⟩ : ∃ e, k < (univ.filter fun l => x l e).card := by
      by_contra! hall
      refine hI fun e => (sum_eq_sum_iff_of_le fun e _ => hall e).mp ?_ e (mem_univ e)
      rw [← card_occupied, hx, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [det_eq_zero_of_lt_card C x _ he,
      prod_eq_zero (mem_univ e) (minorTable_of_card_ne _ he.ne')]
  · obtain ⟨e, he⟩ : ∃ e, (univ.filter fun l => x l e).card ≠ k := by
      by_contra! hall
      exact hx (by simp [card_occupied, hall, mul_comm])
    rw [prod_eq_zero (mem_univ e) (minorTable_of_card_ne _ he), mul_zero]

end Cslib.ForMathlib.Matrix

/-! ### The sign, site by site -/

namespace Cslib.Circuits

variable {d a h : ℕ}

/-- The word of the site `i`: its slots `j`, the columns `finProdFinEquiv (i, j) = j + a i`, in
every copy. -/
@[expose] def siteWord (x : Fin (d * a) → Fin h → Bool) (i : Fin d) : Fin a → Fin h → Bool :=
  fun j e => x (finProdFinEquiv (i, j)) e

/-- The number of occupied slots of the site `i` in the copy `e`. -/
@[expose] def blockCount (x : Fin (d * a) → Fin h → Bool) (i : Fin d) (e : Fin h) : ℕ :=
  (univ.filter fun j => x (finProdFinEquiv (i, j)) e).card

/-- Whether the site `i` has an odd number of occupied slots in the copy `e`. The inversions
`copyInversions (siteParity x)` of this table are the pairs of odd blocks with the earlier copy at
the later site. -/
@[expose] def siteParity (x : Fin (d * a) → Fin h → Bool) (i : Fin d) (e : Fin h) : Bool :=
  decide (Odd (blockCount x i e))

/-- The inversions of a word, summed over the pairs of copies and then over the pairs of
columns. -/
private theorem card_copyInversions_eq_sum {n : ℕ} (y : Fin n → Fin h → Bool) :
    (copyInversions y).card = ∑ e, ∑ e', ∑ l, ∑ l',
      if y l e ∧ y l' e' ∧ e < e' ∧ l' < l then 1 else 0 := by
  let σ : Fin h × Fin h × Fin n × Fin n ≃ (Fin n × Fin h) × (Fin n × Fin h) :=
    ⟨fun t => ((t.2.2.1, t.1), (t.2.2.2, t.2.1)), fun p => (p.1.2, p.2.2, p.1.1, p.2.1),
      fun _ => rfl, fun _ => rfl⟩
  rw [copyInversions, card_filter, ← σ.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

/-- **The inversions, site by site**: those within each site, and for each pair of blocks with the
earlier copy at the later site, all pairs of their occupied slots. -/
theorem card_copyInversions_eq (x : Fin (d * a) → Fin h → Bool) :
    (copyInversions x).card = ∑ i, (copyInversions (siteWord x i)).card +
      ∑ e, ∑ e', ∑ i, ∑ i',
        if i' < i ∧ e < e' then blockCount x i e * blockCount x i' e' else 0 := by
  -- The columns `l` are the slots `(i, j)`.
  have hcol (F : Fin (d * a) → ℕ) : ∑ l, F l = ∑ i, ∑ j, F (finProdFinEquiv (i, j)) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [card_copyInversions_eq_sum, hcol, siteWord, blockCount, card_filter, sum_mul_sum]
  conv_rhs => arg 1; rw [sum_comm]; enter [2, e]; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e' _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [sum_comm]
  -- Split each pair by its two sites: the same site, or the earlier copy at the later site.
  have hsplit (i' : Fin d) (j j' : Fin a) :
      (if x (finProdFinEquiv (i, j)) e ∧ x (finProdFinEquiv (i', j')) e' ∧ e < e' ∧
        finProdFinEquiv (i', j') < finProdFinEquiv (i, j) then 1 else 0) =
      (if i' = i then (if x (finProdFinEquiv (i, j)) e ∧ x (finProdFinEquiv (i, j')) e' ∧
        e < e' ∧ j' < j then 1 else 0) else 0) +
      (if i' < i ∧ e < e' then (if x (finProdFinEquiv (i, j)) e then 1 else 0) *
        (if x (finProdFinEquiv (i', j')) e' then 1 else 0) else 0) := by
    simp only [finProdFinEquiv_lt_iff]
    rcases lt_trichotomy i' i with hlt | rfl | hgt
    · by_cases h1 : x (finProdFinEquiv (i, j)) e <;>
        by_cases h2 : x (finProdFinEquiv (i', j')) e' <;>
        by_cases h3 : e < e' <;> simp [hlt, hlt.ne, h1, h2, h3]
    · simp
    · simp [hgt.ne', hgt.not_gt]
  simp only [hsplit, sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ,
    ↓reduceIte]
  rfl

/-- A natural number in `ZMod 2` is its parity. -/
private theorem natCast_zmod_two (m : ℕ) : (m : ZMod 2) = if Odd m then 1 else 0 := by
  rcases Nat.even_or_odd m with hm | hm
  · simp [hm.natCast_zmod_two, Nat.not_odd_iff_even.mpr hm]
  · simp [hm.natCast_zmod_two, hm]

/-- **The sign, site by site.** The sign `(-1) ^ #(inversions)` of the exterior form is the product
of a sign for each site, from its own word, and a sign of the parities of the numbers of
occupied slots of the sites in the copies: `-1` for each pair of odd blocks with the earlier copy at
the later site. -/
theorem neg_one_pow_copyInversions (x : Fin (d * a) → Fin h → Bool) :
    (-1 : ℤ) ^ (copyInversions x).card =
      (∏ i, (-1 : ℤ) ^ (copyInversions (siteWord x i)).card) *
        (-1) ^ (copyInversions (siteParity x)).card := by
  rw [card_copyInversions_eq, pow_add, prod_pow_eq_pow_sum]
  congr 1
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (copyInversions _).card)]
  congr 1
  -- Both counts modulo two.
  rw [← ZMod.natCast_eq_natCast_iff', card_copyInversions_eq_sum]
  push_cast
  refine sum_congr rfl fun e _ => sum_congr rfl fun e' _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun i' _ => ?_
  by_cases hc : i' < i ∧ e < e'
  · simp only [hc, and_self, ↓reduceIte, natCast_zmod_two, siteParity, decide_eq_true_eq,
      and_true]
    split_ifs <;> simp_all
  · have : ¬(siteParity x i e = true ∧ siteParity x i' e' = true ∧ e < e' ∧ i' < i) := by tauto
    simp only [hc, this, ↓reduceIte]

end Cslib.Circuits

namespace Cslib.ForMathlib.Matrix

open Cslib.Circuits _root_.Matrix

variable {K : Type*} [Field K] {k d a h : ℕ}

/-- **Lemma 15, the algebra** [Anonymous, Lemma 15][Anonymous2026MonotoneCNF]. On a word of the
sites, the exterior form is a sign for each site, from its own word, times a sign of the parities of
the blocks, times the product of the minor tables of the copies. This is the identity in the proof
of Lemma 15, not its price inequality. -/
theorem exteriorForm_eq_sites (C : Matrix (Fin k) (Fin (d * a)) K)
    (x : Fin (d * a) → Fin h → Bool) :
    exteriorForm C h x =
      ((∏ i, (-1 : K) ^ (copyInversions (siteWord x i)).card) *
        (-1) ^ (copyInversions (siteParity x)).card) *
        ∏ e, C.minorTable fun l => x l e := by
  rw [exteriorForm_eq_neg_one_pow_mul_prod]
  congr 1
  exact_mod_cast congrArg (Int.cast : ℤ → K) (neg_one_pow_copyInversions x)

end Cslib.ForMathlib.Matrix
