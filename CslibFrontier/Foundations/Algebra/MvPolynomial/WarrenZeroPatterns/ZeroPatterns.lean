/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-!
# Diagonal-Monic Common Zeros and Rónyai–Babai–Ganapathy Zero-Pattern Bounds

Purely algebraic upper bounds on common zeros and zero-patterns of multivariate polynomials over
arbitrary fields and integral domains.

## Main results

* `Cslib.ForMathlib.MvPolynomial.card_commonZeros_diagMonic_le`: tight `D ^ n` common-zero bound
  for diagonal-monic systems `X j ^ D - r j` with `totalDegree (r j) < D` over any field `K`.
* `Cslib.ForMathlib.MvPolynomial.card_zeroPatterns_mvPoly_le`: all-domain polynomial zero-pattern
  bound `#𝒮 ≤ (n + m * d).choose n` after Rónyai–Babai–Ganapathy (*J. Amer. Math. Soc.* 2001).

## Implementation notes

Both proofs use finite-dimensional polynomial span arguments without Gröbner-basis or algebraic-
closure machinery:

* `card_commonZeros_diagMonic_le` reduces arbitrary polynomials modulo the ideal
  `⟨X j ^ D - r j⟩` into the `D ^ n`-dimensional span of monomials of coordinatewise degree `< D`
  (`diagMonic_decomp`), then maps Lagrange interpolants for the common zeros into this span to
  obtain linear independence.
* `card_zeroPatterns_mvPoly_le` embeds any integral domain `K` into `FractionRing K`, sorts the
  realized zero-patterns in non-increasing order of cardinality, and constructs a triangular family
  of products `∏ i ∉ S, P i` inside the `≤ (n + m * d).choose n`-dimensional space of polynomials
  of total degree at most `m * d`.

## Scope

**REFEREE WATCH:** AI-agent assisted formalization, NOT human peer review; human mathematician
referee review REQUIRED before external citation; internal literature locators not verified
offline.
-/

public section

open MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

open Finset
open scoped BigOperators

/-! ### Diagonal-monic common-zero bound -/

section DiagMonic

variable {K : Type*} [Field K] {n D : ℕ}

/-- Every polynomial of total degree at most `M` decomposes as `q + h` with `q ∈ I` and `h ∈ W`,
whenever `I` contains a diagonal-monic system `X j ^ D - r j` with `(r j).totalDegree < D` and
`W` contains all monomials of coordinatewise degree `< D`. -/
private lemma diagMonic_decomp
    (r : Fin n → MvPolynomial (Fin n) K) (hr : ∀ j, (r j).totalDegree < D)
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : ∀ j : Fin n, X j ^ D - r j ∈ I)
    (W : Submodule K (MvPolynomial (Fin n) K))
    (hW : ∀ α : Fin n →₀ ℕ, (∀ j : Fin n, α j < D) → monomial α (1 : K) ∈ W) :
    ∀ M : ℕ, ∀ f : MvPolynomial (Fin n) K, f.totalDegree ≤ M →
      ∃ q ∈ I, ∃ h ∈ W, f = q + h := by
  classical
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro f hf
    -- First decompose every monomial of degree at most `M` modulo `I` into `W`.
    have hmon : ∀ α : Fin n →₀ ℕ, (α.sum fun _ k => k) ≤ M →
        monomial α (1 : K) ∈ I.restrictScalars K ⊔ W := by
      intro α hα
      by_cases hlt : ∀ j : Fin n, α j < D
      · exact Submodule.mem_sup_right (hW α hlt)
      · push Not at hlt
        obtain ⟨j, hj⟩ := hlt
        set β : Fin n →₀ ℕ := α - Finsupp.single j D
        have hβα : β + Finsupp.single j D = α := by
          ext i
          simp only [β, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hij : j = i
          · subst hij
            simp only [ite_true]
            omega
          · simp [Ne.symm hij]
        have hsum_add : (β.sum fun _ k => k) + D = α.sum fun _ k => k := by
          have h1 : (β + Finsupp.single j D).sum (fun _ k => k) =
              (β.sum fun _ k => k) + (Finsupp.single j D).sum (fun _ k => k) :=
            Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
          rw [hβα, Finsupp.sum_single_index rfl] at h1
          exact h1.symm
        have hX : monomial α (1 : K) = monomial β (1 : K) * X j ^ D := by
          rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, hβα]
        have hdeg : (monomial β (1 : K) * r j).totalDegree < M := by
          calc (monomial β (1 : K) * r j).totalDegree
              ≤ (monomial β (1 : K)).totalDegree + (r j).totalDegree := totalDegree_mul _ _
            _ ≤ (β.sum fun _ k => k) + (r j).totalDegree :=
                Nat.add_le_add_right (totalDegree_monomial_le β (1 : K)) _
            _ < (β.sum fun _ k => k) + D := Nat.add_lt_add_left (hr j) _
            _ = α.sum fun _ k => k := hsum_add
            _ ≤ M := hα
        obtain ⟨q', hq', h', hh', hdecomp⟩ :=
          ih _ hdeg (monomial β (1 : K) * r j) le_rfl
        have hmem_rem : monomial β (1 : K) * r j ∈ I.restrictScalars K ⊔ W := by
          rw [hdecomp]
          exact Submodule.add_mem_sup hq' hh'
        have hmem_lead : monomial β (1 : K) * (X j ^ D - r j) ∈ I.restrictScalars K ⊔ W :=
          Submodule.mem_sup_left (I.mul_mem_left _ (hI j))
        have hsplit : monomial α (1 : K) =
            monomial β (1 : K) * (X j ^ D - r j) + monomial β (1 : K) * r j := by
          rw [hX]
          ring
        rw [hsplit]
        exact (I.restrictScalars K ⊔ W).add_mem hmem_lead hmem_rem
    -- Extend from monomials to `f` by `K`-linearity of `I ⊔ W`.
    have hf_mem : f ∈ I.restrictScalars K ⊔ W := by
      rw [f.as_sum]
      refine Submodule.sum_mem (I.restrictScalars K ⊔ W) fun α hα => ?_
      have ha_smul : monomial α (f.coeff α) = f.coeff α • monomial α (1 : K) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [ha_smul]
      exact (I.restrictScalars K ⊔ W).smul_mem _ (hmon α ((le_totalDegree hα).trans hf))
    obtain ⟨q, hq, h, hh, hqh⟩ := Submodule.mem_sup.mp hf_mem
    exact ⟨q, hq, h, hh, hqh.symm⟩

/-- Lagrange interpolant polynomial on a finite set `Z ⊆ K^n`, equal to `1` at `z ∈ Z` and `0` on
`Z \ {z}`. -/
private lemma exists_lagrange_poly [DecidableEq (Fin n → K)]
    (Z : Finset (Fin n → K)) (z : Fin n → K) :
    ∃ p : MvPolynomial (Fin n) K, ∀ u ∈ Z, eval u p = if u = z then 1 else 0 := by
  classical
  let p : MvPolynomial (Fin n) K :=
    ∏ w ∈ Z.erase z,
      if hne : z ≠ w then
        let j := (Function.ne_iff.mp hne).choose
        C ((z j - w j)⁻¹) * (X j - C (w j))
      else 1
  refine ⟨p, fun u hu => ?_⟩
  by_cases huz : u = z
  · subst huz
    rw [ite_eq_left rfl, map_prod]
    refine Finset.prod_eq_one fun w hw => ?_
    have hne : u ≠ w := (Finset.ne_of_mem_erase hw).symm
    rw [dite_eq_left hne, map_mul, eval_C, map_sub, eval_X, eval_C]
    have hdiff : u (Function.ne_iff.mp hne).choose - w (Function.ne_iff.mp hne).choose ≠ 0 :=
      sub_ne_zero.mpr (Function.ne_iff.mp hne).choose_spec
    exact inv_mul_cancel₀ hdiff
  · rw [ite_eq_right huz, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨huz, hu⟩) ?_
    have hne : z ≠ u := Ne.symm huz
    rw [dite_eq_left hne, map_mul, eval_C, map_sub, eval_X, eval_C, sub_self, mul_zero]

/-- **1. Tight all-field diagonal-monic common-zero bound** (holds over every field `K`,
finite or infinite, without algebraic-closure or Bézout machinery). -/
theorem card_commonZeros_diagMonic_le (hD : 1 ≤ D)
    (r : Fin n → MvPolynomial (Fin n) K) (hr : ∀ j, (r j).totalDegree < D)
    (Z : Finset (Fin n → K))
    (hZ : ∀ z ∈ Z, ∀ j : Fin n, eval z (X j ^ D - r j) = 0) :
    #Z ≤ D ^ n := by
  classical
  by_cases hZ0 : Z = ∅
  · subst hZ0
    exact (Nat.zero_le 1).trans (Nat.one_le_pow n D hD)
  -- Define the ideal generated by `X j ^ D - r j` and the `D ^ n`-dimensional low-degree span `W`.
  let I : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span (Set.range fun j : Fin n => X j ^ D - r j)
  let bFun : (Fin n → Fin D) → MvPolynomial (Fin n) K :=
    fun f => monomial (Finsupp.equivFunOnFinite.symm fun j => (f j).val) (1 : K)
  let W : Submodule K (MvPolynomial (Fin n) K) := Submodule.span K (Set.range bFun)
  have hI_mem : ∀ j : Fin n, X j ^ D - r j ∈ I := fun j => Ideal.subset_span ⟨j, rfl⟩
  have hW_mem : ∀ α : Fin n →₀ ℕ, (∀ j : Fin n, α j < D) → monomial α (1 : K) ∈ W := by
    intro α hα
    refine Submodule.subset_span ⟨fun j => ⟨α j, hα j⟩, ?_⟩
    simp only [bFun]
    congr 1
    ext j
    simp
  have hI_vanish : ∀ q ∈ I, ∀ z ∈ Z, eval z q = 0 := by
    intro q hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨j, rfl⟩ z hz
      exact hZ z hz j
    · intro z _
      simp
    · intro x y _ _ hx hy z hz
      rw [map_add, hx z hz, hy z hz, add_zero]
    · intro a x _ hx z hz
      rw [smul_eq_mul, map_mul, hx z hz, mul_zero]
  -- Reduce Lagrange interpolants for `Z` modulo `I` into `W`.
  have hlagrange : ∀ z ∈ Z, ∃ h ∈ W, ∀ u ∈ Z, eval u h = if u = z then 1 else 0 := by
    intro z _
    obtain ⟨p, hp_eval⟩ := exists_lagrange_poly Z z
    obtain ⟨q, hq, h, hh, hp⟩ :=
      diagMonic_decomp r hr I hI_mem W hW_mem p.totalDegree p le_rfl
    refine ⟨h, hh, fun u hu => ?_⟩
    have heval : eval u h = eval u p := by
      have harg := congrArg (eval u) hp
      rw [map_add, hI_vanish q hq u hu, zero_add] at harg
      exact harg.symm
    rw [heval, hp_eval u hu]
  let hfun : {z // z ∈ Z} → W := fun z =>
    ⟨(hlagrange z.val z.property).choose, (hlagrange z.val z.property).choose_spec.1⟩
  have hfun_eval : ∀ z : {z // z ∈ Z}, ∀ u ∈ Z,
      eval u (hfun z).val = if u = z.val then 1 else 0 :=
    fun z => (hlagrange z.val z.property).choose_spec.2
  -- Linear independence of reduced Lagrange interpolants bounds `#Z ≤ finrank W ≤ D ^ n`.
  have hli : LinearIndependent K hfun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    have hval : (∑ z : {z // z ∈ Z}, c z • (hfun z).val) = 0 := by
      have harg := congrArg Subtype.val hc
      simpa [Submodule.coe_sum, Submodule.coe_smul] using harg
    have hev := congrArg (eval u.val) hval
    rw [map_sum, map_zero] at hev
    have hterm : ∀ z : {z // z ∈ Z},
        eval u.val (c z • (hfun z).val) = if z = u then c z else 0 := by
      intro z
      rw [smul_eq_C_mul, map_mul, eval_C, hfun_eval z u.val u.property]
      by_cases hzu : z = u
      · subst hzu
        simp
      · have hne : u.val ≠ z.val := fun h => hzu (Subtype.ext h.symm)
        simp [hzu, hne]
    simp_rw [hterm] at hev
    simpa using hev
  have : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range bFun)
  have hfinrank : Module.finrank K W ≤ Fintype.card (Fin n → Fin D) := by
    refine (finrank_span_le_card (Set.range bFun)).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le
  calc #Z = Fintype.card {z // z ∈ Z} := (Fintype.card_coe Z).symm
    _ ≤ Module.finrank K W := hli.fintype_card_le_finrank
    _ ≤ Fintype.card (Fin n → Fin D) := hfinrank
    _ = D ^ n := by simp

end DiagMonic

/-! ### Rónyai–Babai–Ganapathy all-domain zero-pattern bound -/

section ZeroPatterns

/-- Stars-and-bars upper bound: at most `(n + M).choose n` exponent tuples in `ℕ^n` have sum
at most `M`. -/
private lemma card_boundedSum_le (n M : ℕ) :
    Fintype.card {α : Fin n → Fin (M + 1) // ∑ j : Fin n, (α j).val ≤ M} ≤ (n + M).choose n := by
  classical
  let Φ : {α : Fin n → Fin (M + 1) // ∑ j : Fin n, (α j).val ≤ M} → Sym (Option (Fin n)) M :=
    fun α =>
      ⟨(∑ j : Fin n, Multiset.replicate (α.val j).val (some j)) +
          Multiset.replicate (M - ∑ j : Fin n, (α.val j).val) none, by
        simp only [Multiset.card_add, Multiset.card_sum, Multiset.card_replicate]
        exact Nat.add_sub_of_le α.property⟩
  have hΦ_inj : Function.Injective Φ := by
    intro α β hEq
    have hval : (Φ α : Multiset (Option (Fin n))) = (Φ β : Multiset (Option (Fin n))) :=
      congrArg Subtype.val hEq
    refine Subtype.ext (funext fun j => Fin.ext ?_)
    have hcnt := congrArg (Multiset.count (some j)) hval
    simpa [Φ, Multiset.count_add, Multiset.count_sum', Multiset.count_replicate] using hcnt
  calc Fintype.card {α : Fin n → Fin (M + 1) // ∑ j : Fin n, (α j).val ≤ M}
      ≤ Fintype.card (Sym (Option (Fin n)) M) := Fintype.card_le_of_injective Φ hΦ_inj
    _ = (Fintype.card (Option (Fin n)) + M - 1).choose M := Sym.card_sym_eq_choose M
    _ = (n + M).choose n := by
        simp only [Fintype.card_option, Fintype.card_fin, add_right_comm, Nat.add_sub_cancel]
        exact Nat.choose_symm_add.symm

/-- The `F`-subspace of `n`-variate polynomials of total degree at most `M` is finite-dimensional
with `finrank` at most `(n + M).choose n`. -/
private lemma exists_boundedDegree_submodule (F : Type*) [Field F] (n M : ℕ) :
    ∃ V : Submodule F (MvPolynomial (Fin n) F),
      Module.Finite F V ∧
      Module.finrank F V ≤ (n + M).choose n ∧
      ∀ g : MvPolynomial (Fin n) F, g.totalDegree ≤ M → g ∈ V := by
  classical
  let bFun : {α : Fin n → Fin (M + 1) // ∑ j : Fin n, (α j).val ≤ M} → MvPolynomial (Fin n) F :=
    fun α => monomial (Finsupp.equivFunOnFinite.symm fun j => (α.val j).val) (1 : F)
  let V : Submodule F (MvPolynomial (Fin n) F) := Submodule.span F (Set.range bFun)
  have hfin : Module.Finite F V := Module.Finite.span_of_finite F (Set.finite_range bFun)
  have hfinrank : Module.finrank F V ≤ (n + M).choose n := by
    have hcard : Module.finrank F V ≤
        Fintype.card {α : Fin n → Fin (M + 1) // ∑ j : Fin n, (α j).val ≤ M} := by
      refine (finrank_span_le_card (Set.range bFun)).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le
    exact hcard.trans (card_boundedSum_le n M)
  refine ⟨V, hfin, hfinrank, fun g hg => ?_⟩
  rw [g.as_sum]
  refine Submodule.sum_mem V fun α hα => ?_
  have hsum : (∑ j : Fin n, α j) ≤ M := by
    have h1 : (α.sum fun _ k => k) ≤ M := (le_totalDegree hα).trans hg
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  rw [← mul_one (g.coeff α), ← smul_eq_mul, ← smul_monomial]
  refine V.smul_mem _ (Submodule.subset_span ?_)
  have hlt : ∀ j : Fin n, α j < M + 1 := fun j =>
    Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum)
  refine ⟨⟨fun j => ⟨α j, hlt j⟩, hsum⟩, ?_⟩
  dsimp only [bFun]
  congr 1
  ext j
  simp

/-- Field case of the Rónyai–Babai–Ganapathy zero-pattern bound via a triangular evaluation matrix
on degree-bounded products `∏ i ∉ S, P i`. -/
private lemma card_zeroPatterns_mvPoly_field_le {F : Type*} [Field F] {n m d : ℕ}
    (P : Fin m → MvPolynomial (Fin n) F) (hd : ∀ i, (P i).totalDegree ≤ d)
    (𝒮 : Finset (Finset (Fin m)))
    (h𝒮 : ∀ S ∈ 𝒮, ∃ x : Fin n → F, ∀ i : Fin m, i ∈ S ↔ eval x (P i) = 0) :
    #𝒮 ≤ (n + m * d).choose n := by
  classical
  obtain ⟨V, hV_fin, hV_finrank, hmem_V⟩ := exists_boundedDegree_submodule F n (m * d)
  -- Order the realized zero-patterns by non-increasing cardinality.
  let L : List (Finset (Fin m)) := 𝒮.toList.mergeSort (fun A B => decide (#B ≤ #A))
  have hperm : L.Perm 𝒮.toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList 𝒮)
  have hlen : L.length = #𝒮 := by
    rw [hperm.length_eq, Finset.length_toList]
  have hpair : L.Pairwise (fun A B => #B ≤ #A) := by
    have hpw := List.pairwise_mergeSort
      (le := fun A B : Finset (Fin m) => decide (#B ≤ #A))
      (l := 𝒮.toList)
      (by
        intro a b c hab hbc
        simp only [decide_eq_true_eq] at hab hbc ⊢
        omega)
      (by
        intro a b
        by_cases h : #b ≤ #a
        · simp [h]
        · simp [h]
          omega)
    exact hpw.imp fun h => by simpa only [decide_eq_true_eq] using h
  have hmem_𝒮 : ∀ t : Fin L.length, L[t] ∈ 𝒮 := fun t =>
    Finset.mem_toList.mp (hperm.subset (List.getElem_mem t.isLt))
  -- Build witness points `a t` and complementary product polynomials `g t ∈ V`.
  let a : Fin L.length → (Fin n → F) := fun t => (h𝒮 L[t] (hmem_𝒮 t)).choose
  have ha : ∀ t : Fin L.length, ∀ i : Fin m, i ∈ L[t] ↔ eval (a t) (P i) = 0 :=
    fun t => (h𝒮 L[t] (hmem_𝒮 t)).choose_spec
  let g : Fin L.length → MvPolynomial (Fin n) F := fun t => ∏ i ∈ Finset.univ \ L[t], P i
  have hg_mem : ∀ t : Fin L.length, g t ∈ V := by
    intro t
    refine hmem_V (g t) ?_
    exact (totalDegree_finsetProd_le_card_mul fun i _ => hd i).trans <|
      (Nat.mul_le_mul_right d (Finset.card_le_card (Finset.subset_univ _))).trans (by simp)
  -- The evaluation matrix `eval (a s) (g t)` is strictly lower-triangular with nonzero diagonal.
  have hdiag : ∀ t : Fin L.length, eval (a t) (g t) ≠ 0 := by
    intro t
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [Finset.mem_sdiff] at hi
    exact mt (ha t i).mpr hi.2
  have hupper : ∀ s t : Fin L.length, s < t → eval (a s) (g t) = 0 := by
    intro s t hst
    have hcard_le : #L[t] ≤ #L[s] :=
      (List.pairwise_iff_getElem.mp hpair) s.val t.val s.isLt t.isLt hst
    have hne : L[s] ≠ L[t] := by
      intro heq
      have hidx := (List.nodup_iff_injective_getElem.mp hnodup) heq
      exact absurd (congrArg Fin.val hidx) (Nat.ne_of_lt hst)
    have hnsub : ¬ (L[s] ⊆ L[t]) := fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub hcard_le)
    obtain ⟨i₀, hi₀s, hi₀t⟩ := Finset.not_subset.mp hnsub
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀t⟩) ?_
    exact (ha s i₀).mp hi₀s
  let gV : Fin L.length → V := fun t => ⟨g t, hg_mem t⟩
  -- Triangularity implies linear independence of `gV`, hence `#𝒮 ≤ finrank V`.
  have hli : LinearIndependent F gV := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hsupp : (Finset.univ.filter fun t : Fin L.length => c t ≠ 0).Nonempty := by
      push Not at hne
      obtain ⟨t, ht⟩ := hne
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
    let s : Fin L.length := (Finset.univ.filter fun t : Fin L.length => c t ≠ 0).min' hsupp
    have hs_ne : c s ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hsupp)).2
    have hval : (∑ t : Fin L.length, c t • g t) = 0 := by
      have harg := congrArg Subtype.val hc
      simpa [Submodule.coe_sum, Submodule.coe_smul] using harg
    have hev := congrArg (eval (a s)) hval
    rw [map_sum, map_zero] at hev
    have hterm : ∀ t : Fin L.length,
        eval (a s) (c t • g t) = if t = s then c s * eval (a s) (g s) else 0 := by
      intro t
      rw [smul_eq_C_mul, map_mul, eval_C]
      rcases lt_trichotomy t s with hlt | rfl | hgt
      · have hct : c t = 0 := by
          by_contra hct
          have ht : t ∈ Finset.univ.filter (fun t : Fin L.length => c t ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ t, hct⟩
          exact absurd (Finset.min'_le _ t ht) (not_le.mpr hlt)
        simp [ne_of_lt hlt, hct]
      · simp
      · simp [ne_of_gt hgt, hupper s t hgt]
    simp_rw [hterm] at hev
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ s)] at hev
    exact mul_ne_zero hs_ne (hdiag s) hev
  calc #𝒮 = L.length := hlen.symm
    _ = Fintype.card (Fin L.length) := (Fintype.card_fin _).symm
    _ ≤ Module.finrank F V := hli.fintype_card_le_finrank
    _ ≤ (n + m * d).choose n := hV_finrank

/-- **2. Rónyai–Babai–Ganapathy all-domain polynomial zero-pattern bound**
(*J. Amer. Math. Soc.* 2001): over any integral domain `K`, `m` polynomials in `n` variables of
total degree at most `d` realize at most `(n + m * d).choose n` zero-patterns. -/
theorem card_zeroPatterns_mvPoly_le {K : Type*} [CommRing K] [IsDomain K] {n m d : ℕ}
    (P : Fin m → MvPolynomial (Fin n) K) (hd : ∀ i, (P i).totalDegree ≤ d)
    (𝒮 : Finset (Finset (Fin m)))
    (h𝒮 : ∀ S ∈ 𝒮, ∃ x : Fin n → K, ∀ i : Fin m, i ∈ S ↔ eval x (P i) = 0) :
    #𝒮 ≤ (n + m * d).choose n := by
  let F := FractionRing K
  let ι : K →+* F := algebraMap K F
  have hinj : Function.Injective ι := IsFractionRing.injective K F
  refine card_zeroPatterns_mvPoly_field_le (fun i => MvPolynomial.map ι (P i))
    (fun i => (totalDegree_map_le ι (P i)).trans (hd i)) 𝒮 ?_
  intro S hS
  obtain ⟨x, hx⟩ := h𝒮 S hS
  refine ⟨ι ∘ x, fun i => ?_⟩
  have hcomp : eval (ι ∘ x) (MvPolynomial.map ι (P i)) = ι (eval x (P i)) := by
    rw [eval_map]
    exact (hom_eval₂ (P i) (RingHom.id K) ι x).symm
  rw [hcomp, hx i]
  exact ⟨fun h => by rw [h, map_zero], fun h => hinj (by rw [h, map_zero])⟩

end ZeroPatterns

end Cslib.ForMathlib.MvPolynomial

end
