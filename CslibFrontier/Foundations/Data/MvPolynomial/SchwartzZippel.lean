/-
Copyright (c) 2026 Samuel Schlesinger, lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, lean-canny contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.NNRat.Defs
import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Tactic.Ring

/-!
# Schwartz–Zippel lemma

Mathlib's `MvPolynomial.schwartz_zippel_sup_sum` and `MvPolynomial.schwartz_zippel_totalDegree`
bound the proportion of points in a finite product grid over `Fin n` at which a nonzero polynomial
vanishes. `MvPolynomial.schwartz_zippel_totalDegree_fintype` transports this bound to variables
indexed by any finite type `σ`, via `Fintype.equivFin σ`. In division-free counting form over any
heterogeneous product grid `Fintype.piFinset A` with `∀ i, qA ≤ #(A i)`, a nonzero polynomial of
total degree at most `D` satisfies `qA * #zeros ≤ D * #(piFinset A)`
(`Cslib.ForMathlib.MvPolynomial.mul_card_filter_eval_eq_zero_piFinset_le`), with a subset
nonvanishing lower bound
(`Cslib.ForMathlib.MvPolynomial.mul_card_le_mul_card_filter_eval_ne_zero_add`), uniform-grid and
finite-domain corollaries (`MvPolynomial.card_filter_eval_eq_zero_piFinset_mul_card_le`,
`MvPolynomial.card_filter_eval_eq_zero_mul_card_le`), and the half-density nonvanishing bound
(`MvPolynomial.card_le_two_mul_card_filter_eval_ne_zero`). A nonzero polynomial of total degree
below `|S|` does not vanish on all of `S ^ σ`
(`Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card`), a consequence of
Mathlib's `MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`.

## Main results

* `Cslib.ForMathlib.MvPolynomial.mul_card_filter_eval_eq_zero_piFinset_le`,
  `Cslib.ForMathlib.MvPolynomial.mul_card_le_mul_card_filter_eval_ne_zero_add`: division-free
  counting form over an arbitrary heterogeneous product grid `Fintype.piFinset A` and its subset
  nonvanishing lower bound for any `H ⊆ Fintype.piFinset A`.
* `MvPolynomial.schwartz_zippel_totalDegree_fintype`: the Schwartz–Zippel lemma for variables
  indexed by a finite type.
* `MvPolynomial.card_filter_eval_eq_zero_piFinset_mul_card_le`,
  `MvPolynomial.card_filter_eval_eq_zero_mul_card_le`: uniform-grid and finite-domain division-free
  counting specializations.
* `MvPolynomial.card_le_two_mul_card_filter_eval_ne_zero`: when `2 * P.totalDegree ≤ Fintype.card ι`
  for a finite sample domain `ι` injected into an integral domain, at least half of `Fin n → ι`
  avoids the zero locus of a nonzero polynomial `P`.
* `Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card`: a nonzero polynomial
  of total degree below `|S|` has a nonzero value at a point of `S ^ σ`.
* `Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero`: a nonzero polynomial over an infinite
  integral domain does not vanish identically.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Finset Fintype

/-- The **Schwartz–Zippel lemma** for variables indexed by a finite type `σ` over a heterogeneous
product grid `Fintype.piFinset A`: a nonzero polynomial over an integral domain vanishes on at most
`p.support.sup (fun s => ∑ i, s i / #(A i))` of the points of `Fintype.piFinset A`. -/
private theorem schwartz_zippel_sup_sum_fintype {R σ : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] [Fintype σ] [DecidableEq σ] {p : MvPolynomial σ R} (hp : p ≠ 0)
    (A : σ → Finset R) :
    #{f ∈ piFinset A | eval f p = 0} / ∏ i, (#(A i) : ℚ≥0) ≤
      p.support.sup fun s => ∑ i, (s i / #(A i) : ℚ≥0) := by
  set e := equivFin σ
  have hp' : rename e p ≠ 0 := fun h => hp (rename_injective _ e.injective (by rw [h, map_zero]))
  have hsz := schwartz_zippel_sup_sum hp' (A ∘ e.symm)
  have hcard : #{f ∈ piFinset A | eval f p = 0} =
      #{g ∈ piFinset (A ∘ e.symm) | eval g (rename e p) = 0} := by
    refine card_equiv (Equiv.arrowCongr e (Equiv.refl R)) fun f => ?_
    change f ∈ (_ : Finset _) ↔ f ∘ e.symm ∈ (_ : Finset _)
    simp only [mem_filter, mem_piFinset, eval_rename, Function.comp_assoc, e.symm_comp_self,
      Function.comp_id, Function.comp_apply]
    exact and_congr ⟨fun h i => h _, fun h i => by simpa only [e.symm_apply_apply] using h (e i)⟩
      Iff.rfl
  have hprod : ∏ i : σ, (#(A i) : ℚ≥0) = ∏ j : Fin (card σ), (#(A (e.symm j)) : ℚ≥0) :=
    Fintype.prod_equiv e _ _ fun i => by simp
  rw [hcard, hprod]
  refine hsz.trans (Finset.sup_le fun t ht => ?_)
  rw [support_rename_of_injective e.injective] at ht
  rcases mem_image.mp ht with ⟨s, hs, rfl⟩
  refine le_sup_of_le hs (le_of_eq ?_)
  exact Fintype.sum_equiv e.symm _ _ fun j => by
    simp only [Function.comp_apply, Finsupp.mapDomain_equiv_apply]

/-- Division-free **Schwartz–Zippel lemma** on a heterogeneous finite product grid
`Fintype.piFinset A`: if `p` is nonzero of total degree at most `D` and every coordinate set
`A i` has cardinality at least `qA`, then
`qA * #{z ∈ piFinset A | eval z p = 0} ≤ D * #(piFinset A)`. -/
theorem mul_card_filter_eval_eq_zero_piFinset_le {R σ : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] [Fintype σ] [DecidableEq σ] {D qA : ℕ} {p : MvPolynomial σ R}
    (hp : p ≠ 0) (hd : p.totalDegree ≤ D) (A : σ → Finset R) (hq : ∀ i, qA ≤ #(A i)) :
    qA * #{z ∈ piFinset A | eval z p = 0} ≤ D * #(piFinset A) := by
  rcases Nat.eq_zero_or_pos qA with rfl | hqA
  · simp
  · have hqpos : (0 : ℚ≥0) < qA := by exact_mod_cast hqA
    have hAne : ∀ i, (A i).Nonempty := fun i => Finset.card_pos.mp (hqA.trans_le (hq i))
    have hPne : (piFinset A).Nonempty :=
      ⟨fun i => (hAne i).choose, mem_piFinset.mpr fun i => (hAne i).choose_spec⟩
    have hPpos : (0 : ℚ≥0) < ∏ i, (#(A i) : ℚ≥0) := by
      rw [← Nat.cast_prod, ← Fintype.card_piFinset]
      exact_mod_cast hPne.card_pos
    have hsup : (p.support.sup fun s => ∑ i, (s i / #(A i) : ℚ≥0)) ≤ (D : ℚ≥0) / qA := by
      refine Finset.sup_le fun s hs => ?_
      calc ∑ i, (s i / #(A i) : ℚ≥0)
          ≤ ∑ i, (s i / qA : ℚ≥0) := Finset.sum_le_sum fun i _ =>
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hqpos (by exact_mod_cast hq i)
        _ = (∑ i, (s i : ℚ≥0)) / qA := by simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        _ ≤ (D : ℚ≥0) / qA := by
            rw [← Nat.cast_sum]
            gcongr
            exact ((Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm.le.trans
              (le_totalDegree hs)).trans hd
    have hsz := (schwartz_zippel_sup_sum_fintype hp A).trans hsup
    rw [div_le_div_iff₀ hPpos hqpos, ← Nat.cast_prod, ← Fintype.card_piFinset] at hsz
    rw [mul_comm]
    exact_mod_cast hsz

/-- Division-free **Schwartz–Zippel nonvanishing lower bound** on any subset `H` of a heterogeneous
product grid `Fintype.piFinset A`: if `p` is nonzero of total degree at most `D` and every
coordinate set `A i` has cardinality at least `qA`, then
`qA * #H ≤ qA * #{z ∈ H | eval z p ≠ 0} + D * #(piFinset A)`. -/
theorem mul_card_le_mul_card_filter_eval_ne_zero_add {R σ : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] [Fintype σ] [DecidableEq σ] {D qA : ℕ} {p : MvPolynomial σ R}
    (hp : p ≠ 0) (hd : p.totalDegree ≤ D) (A : σ → Finset R) (hq : ∀ i, qA ≤ #(A i))
    {H : Finset (σ → R)} (hH : H ⊆ piFinset A) :
    qA * #H ≤ qA * #{z ∈ H | eval z p ≠ 0} + D * #(piFinset A) := by
  have hpart : #{z ∈ H | eval z p = 0} + #{z ∈ H | eval z p ≠ 0} = #H :=
    Finset.card_filter_add_card_filter_not _
  have hzero : qA * #{z ∈ H | eval z p = 0} ≤ D * #(piFinset A) :=
    (Nat.mul_le_mul_left qA (Finset.card_le_card (Finset.filter_subset_filter _ hH))).trans
      (mul_card_filter_eval_eq_zero_piFinset_le hp hd A hq)
  rw [← hpart, mul_add, add_comm]
  exact Nat.add_le_add_left hzero _

/-- A nonzero polynomial over an integral domain whose total degree is below `|S|` has a nonzero
value at some point of `S ^ σ`. -/
theorem exists_eval_ne_zero_of_totalDegree_lt_card {R σ : Type*} [CommRing R] [IsDomain R]
    [Finite σ] {p : MvPolynomial σ R} (hp : p ≠ 0) {S : Finset R} (hS : p.totalDegree < #S) :
    ∃ x : σ → R, (∀ i, x i ∈ S) ∧ eval x p ≠ 0 := by
  by_contra! h
  exact hp (eq_zero_of_eval_zero_at_prod_finset p (fun _ => S)
    (fun i => (degreeOf_le_totalDegree p i).trans_lt hS) h)

/-- A nonzero multivariate polynomial over an infinite integral domain does not vanish
identically. -/
theorem exists_eval_ne_zero {R σ : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {p : MvPolynomial σ R} (hp : p ≠ 0) : ∃ x : σ → R, eval x p ≠ 0 := by
  by_contra! h
  exact hp (funext fun x => (h x).trans (map_zero _).symm)

end Cslib.ForMathlib.MvPolynomial

namespace MvPolynomial

open Finset Fintype

/-- The **Schwartz–Zippel lemma** for variables indexed by a finite type `σ`: a nonzero polynomial
over an integral domain vanishes on at most a `totalDegree / |S|` proportion of the points of
`S ^ σ`. -/
theorem schwartz_zippel_totalDegree_fintype {R σ : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] [Fintype σ] [DecidableEq σ] {p : MvPolynomial σ R} (hp : p ≠ 0)
    (S : Finset R) :
    #{f ∈ piFinset fun _ : σ => S | eval f p = 0} / (#S ^ card σ : ℚ≥0) ≤
      p.totalDegree / #S := by
  calc #{f ∈ piFinset fun _ : σ => S | eval f p = 0} / (#S ^ card σ : ℚ≥0)
      = #{f ∈ piFinset fun _ : σ => S | eval f p = 0} / ∏ _i : σ, (#S : ℚ≥0) := by
        simp [prod_const]
    _ ≤ p.support.sup fun s => ∑ i : σ, (s i / #S : ℚ≥0) :=
        Cslib.ForMathlib.MvPolynomial.schwartz_zippel_sup_sum_fintype hp _
    _ ≤ p.totalDegree / #S := by
        refine Finset.sup_le fun s hs => ?_
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
        gcongr
        exact (Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm.le.trans
          (le_totalDegree hs)

/-- The **Schwartz–Zippel lemma** over an arbitrary finite subset `S` of an integral domain, in
division-free counting form: a nonzero polynomial in `n` variables of total degree at most `d`
vanishes on at most `d * |S| ^ n / |S|` points of `S ^ n`, stated as
`#zeros * |S| ≤ d * |S| ^ n`. -/
theorem card_filter_eval_eq_zero_piFinset_mul_card_le {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {n d : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (hd : p.totalDegree ≤ d)
    (S : Finset R) :
    #{x ∈ piFinset fun _ : Fin n => S | eval x p = 0} * #S ≤ d * #S ^ n := by
  simpa only [mul_comm #S, card_piFinset, prod_const, Finset.card_univ, Fintype.card_fin] using
    Cslib.ForMathlib.MvPolynomial.mul_card_filter_eval_eq_zero_piFinset_le hp hd
      (fun _ : Fin n => S) fun _ => le_rfl

/-- Division-free **Schwartz–Zippel lemma** over a finite integral domain `R`: a nonzero polynomial
in `n` variables of total degree at most `d` satisfies `#zeros * |R| ≤ d * |R| ^ n`. -/
theorem card_filter_eval_eq_zero_mul_card_le {R : Type*} [CommRing R] [IsDomain R] [Fintype R]
    [DecidableEq R] {n d : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (hd : p.totalDegree ≤ d) :
    #{x | eval x p = 0} * card R ≤ d * card R ^ n := by
  simpa only [piFinset_univ, card_univ] using
    card_filter_eval_eq_zero_piFinset_mul_card_le hp hd univ

/-- Two distinct polynomials of individual degree at most `d` in `n` variables
can agree on at most a fraction `n * d / |R|` of the evaluation points. -/
theorem card_filter_eval_eq_mul_card_le {R : Type*} [CommRing R] [IsDomain R] [Fintype R]
    [DecidableEq R] {n d : ℕ} {p q : MvPolynomial (Fin n) R} (hne : p ≠ q)
    (hp : ∀ i, p.degreeOf i ≤ d) (hq : ∀ i, q.degreeOf i ≤ d) :
    #{x | eval x p = eval x q} * card R ≤ (n * d) * card R ^ n := by
  have hdeg : (p - q).totalDegree ≤ n * d :=
    (totalDegree_le_card_mul_of_degreeOf_le fun i =>
      (degreeOf_sub_le i _ _).trans (max_le (hp i) (hq i))).trans_eq (by rw [Fintype.card_fin])
  simpa only [map_sub, sub_eq_zero] using
    card_filter_eval_eq_zero_mul_card_le (sub_ne_zero.mpr hne) hdeg

/-- Division-free Schwartz–Zippel nonzero lower bound over a heterogeneous finite product grid
`Fintype.piFinset A`: when every coordinate set `A i` satisfies `2 * P.totalDegree ≤ #(A i)`, at
least half of the points of `Fintype.piFinset A` satisfy `eval x P ≠ 0`. -/
private theorem card_piFinset_le_two_mul_card_filter_eval_ne_zero
    {R σ : Type*} [CommRing R] [IsDomain R] [DecidableEq R] [Fintype σ] [DecidableEq σ]
    {P : MvPolynomial σ R} (hP : P ≠ 0) (A : σ → Finset R)
    (hdeg : ∀ i, 2 * P.totalDegree ≤ #(A i)) :
    #(piFinset A) ≤ 2 * #{x ∈ piFinset A | eval x P ≠ 0} := by
  rcases Nat.eq_zero_or_pos P.totalDegree with hd | hd
  · have hC : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hd
    have hc : P.coeff 0 ≠ 0 := fun h0 => hP (by rw [hC, h0, map_zero])
    have hfilt : (piFinset A).filter (fun x => eval x P ≠ 0) = piFinset A :=
      Finset.filter_true_of_mem fun x _ => by rwa [hC, eval_C]
    rw [hfilt]
    omega
  · have hsub := Cslib.ForMathlib.MvPolynomial.mul_card_le_mul_card_filter_eval_ne_zero_add
      hP le_rfl A hdeg Subset.rfl
    have hmul : P.totalDegree * #(piFinset A) ≤
        P.totalDegree * (2 * #{x ∈ piFinset A | eval x P ≠ 0}) := by
      have h1 : 2 * P.totalDegree * #(piFinset A) =
          P.totalDegree * #(piFinset A) + P.totalDegree * #(piFinset A) := by ring
      have h2 : 2 * P.totalDegree * #{x ∈ piFinset A | eval x P ≠ 0} =
          P.totalDegree * (2 * #{x ∈ piFinset A | eval x P ≠ 0}) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul hd

/-- Division-free Schwartz–Zippel nonzero lower bound over a finite sample domain `ι` injected into
an integral domain `R`: if `2 * P.totalDegree ≤ Fintype.card ι`, at least half of `Fin n → ι`
avoids the zero locus of `P`. -/
theorem card_le_two_mul_card_filter_eval_ne_zero
    {n : ℕ} {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R] [DecidableEq R]
    {P : MvPolynomial (Fin n) R} (hP : P ≠ 0) {g : ι → R} (hg : Function.Injective g)
    (hdeg : 2 * P.totalDegree ≤ Fintype.card ι) :
    (Fintype.card ι) ^ n ≤
      2 * #{v : Fin n → ι | MvPolynomial.eval (fun i => g (v i)) P ≠ 0} := by
  classical
  let S : Finset R := univ.image g
  have hS_card : #S = card ι := (card_image_of_injective _ hg).trans Finset.card_univ
  have hbase := card_piFinset_le_two_mul_card_filter_eval_ne_zero hP (fun _ : Fin n => S)
    (fun _ => hS_card ▸ hdeg)
  let emb : (Fin n → ι) → (Fin n → R) := fun v i => g (v i)
  have hemb : Function.Injective emb := fun _ _ h => _root_.funext fun i => hg (congrFun h i)
  have himage : (univ.filter fun v : Fin n → ι => eval (emb v) P ≠ 0).image emb =
      (piFinset fun _ : Fin n => S).filter fun x => eval x P ≠ 0 := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_piFinset, S]
    refine ⟨fun ⟨v, hv, h⟩ => h ▸ ⟨fun i => ⟨v i, rfl⟩, hv⟩, fun ⟨hx, hne⟩ => ?_⟩
    choose v hv using hx
    have hev : emb v = x := _root_.funext hv
    exact ⟨v, hev.symm ▸ hne, hev⟩
  rw [← himage, card_image_of_injective _ hemb, card_piFinset, prod_const, Finset.card_univ,
    Fintype.card_fin, hS_card] at hbase
  exact hbase

end MvPolynomial
