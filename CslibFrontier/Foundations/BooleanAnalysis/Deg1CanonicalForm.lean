/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Degree-1 Fourier-lexicographic canonical permutation and invariance

Pure mathematical specification layer for O'Donnell's canonical-form characterization under
distinct degree-1 Fourier coefficients [O'Donnell, Exercise 1.30(d)][ODonnell2014].

When `f : BitString n → Bool` has pairwise distinct degree-1 Fourier coefficients
`f̂({0}), …, f̂({n - 1})` (`Cslib.BitString.DistinctDeg1 f`), for positive arity `n > 0` step 1 of
O'Donnell's iterative lexicographic canonicalization already leaves a unique surviving coordinate
permutation `π ∈ Equiv.Perm (Fin n)` — the unique permutation maximizing
`((f^π)^({0}), …, (f^π)^({n - 1}))` lexicographically, equivalently placing the degree-1 Fourier
coefficients of `f^π(x) = f(x ∘ π)` in strictly decreasing order — so `P_1 = {π} = P_n` and
`can(f) = f^π` (at `n = 0`, `Equiv.Perm (Fin 0)` is already `{1}` and `can(f) = f`).

Keeping this specification self-contained in `Foundations/BooleanAnalysis/` allows mathematical
clients to import the canonical permutation, lexicographic maximality, and permutation-invariance
API directly without downstream algorithmic dependencies.

## Main definitions

* `Cslib.BitString.DistinctDeg1`: pairwise distinctness of degree-1 Fourier coefficients `f̂({i})`.
* `Cslib.BitString.deg1CanonicalPerm`: coordinate permutation sorting degree-1 Fourier coefficients
  in descending order.
* `Cslib.BitString.deg1CanonicalFun`: canonical Boolean function `x ↦ f (x ∘ deg1CanonicalPerm f)`.

## Main results

* `Cslib.BitString.fourierCoeff_signVal_lt_iff`: `f̂(S) < f̂(T)` iff
  `hammingDist f (parityOn T) < hammingDist f (parityOn S)`.
* `Cslib.BitString.deg1CanonicalPerm_max_lex`: `deg1CanonicalPerm f` maximizes the degree-1
  Fourier profile lexicographically (even when degree-1 coefficients tie).
* `Cslib.BitString.existsUnique_max_deg1_perm`: under `DistinctDeg1 f`, `deg1CanonicalPerm f` is
  the unique lexicographic maximizer of the degree-1 Fourier profile.
* `Cslib.BitString.deg1CanonicalFun_eq_of_perm`: permutation-isomorphic functions with distinct
  degree-1 Fourier coefficients share the exact same canonical function.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 1.30(d)
-/

namespace Cslib.BitString

open Finset

private theorem fourierCoeff_signVal_perm_singleton {n : ℕ} (f : BitString n → Bool)
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    fourierCoeff (fun x => signVal (f (x ∘ π))) {j} =
      fourierCoeff (fun x => signVal (f x)) {π.symm j} := by
  simpa [Function.comp_def] using
    fourierCoeff_comp_arrowCongr π.symm (fun x : BitString n => signVal (f x)) {j}

public section

/-- Pairwise distinctness of the degree-1 Fourier coefficients `f̂({i})`. -/
@[expose] def DistinctDeg1 {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    Prop :=
  Function.Injective fun i : ι => fourierCoeff (fun x => signVal (f x)) {i}

/-- Ordering Fourier coefficients of a `±1`-valued Boolean function is equivalent to
reverse-ordering Hamming distances to the corresponding parity functions `parityOn S`. -/
theorem fourierCoeff_signVal_lt_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (S T : Finset ι) :
    fourierCoeff (fun x => signVal (f x)) S < fourierCoeff (fun x => signVal (f x)) T ↔
      hammingDist f (parityOn T) < hammingDist f (parityOn S) := by
  rw [fourierCoeff_signVal f S, fourierCoeff_signVal f T]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  constructor <;> intro h
  · have hdiv : (2 : ℝ) * hammingDist f (parityOn T) / 2 ^ Fintype.card ι <
        2 * hammingDist f (parityOn S) / 2 ^ Fintype.card ι := by linarith
    rw [div_lt_div_iff_of_pos_right hpos] at hdiv
    exact_mod_cast (by linarith :
      (hammingDist f (parityOn T) : ℝ) < hammingDist f (parityOn S))
  · have hcast : (hammingDist f (parityOn T) : ℝ) < hammingDist f (parityOn S) := by
      exact_mod_cast h
    have hdiv : (2 : ℝ) * hammingDist f (parityOn T) / 2 ^ Fintype.card ι <
        2 * hammingDist f (parityOn S) / 2 ^ Fintype.card ι :=
      (div_lt_div_iff_of_pos_right hpos).mpr (by linarith)
    linarith

/-- Coordinate permutation sorting the degree-1 Fourier coefficients of `f` in descending order.
Under `DistinctDeg1 f`, this is the unique lexicographic maximizer (`P_1 = {π} = P_n` for `n > 0`,
and the identity at `n = 0`). -/
noncomputable def deg1CanonicalPerm {n : ℕ} (f : BitString n → Bool) : Equiv.Perm (Fin n) :=
  (Tuple.sortDesc fun i : Fin n => fourierCoeff (fun x => signVal (f x)) {i}).symm

/-- Under `DistinctDeg1 f`, the degree-1 Fourier coefficients of `f (· ∘ deg1CanonicalPerm f)` are
strictly decreasing. -/
theorem deg1CanonicalPerm_strictAnti {n : ℕ} (f : BitString n → Bool) (hdist : DistinctDeg1 f) :
    StrictAnti fun j : Fin n =>
      fourierCoeff (fun x => signVal (f (x ∘ deg1CanonicalPerm f))) {j} := by
  let v : Fin n → ℝ := fun i => fourierCoeff (fun x => signVal (f x)) {i}
  have hs : StrictAnti (v ∘ Tuple.sortDesc v) :=
    (Tuple.antitone_sortDesc v).strictAnti_of_injective (hdist.comp (Tuple.sortDesc v).injective)
  intro a b hab
  dsimp only
  rw [fourierCoeff_signVal_perm_singleton, fourierCoeff_signVal_perm_singleton]
  exact hs hab

/-- `deg1CanonicalPerm f` maximizes the degree-1 Fourier profile lexicographically over all
coordinate permutations `σ` (even when degree-1 coefficients tie). -/
theorem deg1CanonicalPerm_max_lex {n : ℕ} (f : BitString n → Bool) (σ : Equiv.Perm (Fin n)) :
    List.ofFn (fun j : Fin n => fourierCoeff (fun x => signVal (f (x ∘ σ))) {j}) ≤
      List.ofFn (fun j : Fin n =>
        fourierCoeff (fun x => signVal (f (x ∘ deg1CanonicalPerm f))) {j}) := by
  by_contra hnot
  have hlt := lt_of_not_ge hnot
  rcases List.lt_iff_exists.mp hlt with ⟨_, hlen⟩ | ⟨k, hk, _, hpre, hlt_k⟩
  · simp at hlen
  · simp only [List.length_ofFn] at hk
    let j₀ : Fin n := ⟨k, hk⟩
    let v : Fin n → ℝ := fun i => fourierCoeff (fun x => signVal (f x)) {i}
    have hanti : Antitone (v ∘ (deg1CanonicalPerm f).symm) := Tuple.antitone_sortDesc v
    have hlt_v : v ((deg1CanonicalPerm f).symm j₀) < v (σ.symm j₀) := by
      simpa only [List.getElem_ofFn, fourierCoeff_signVal_perm_singleton, v, j₀] using hlt_k
    let x : ℝ := v (σ.symm j₀)
    have hsub : (univ.filter fun j : Fin n => x ≤ v ((deg1CanonicalPerm f).symm j)) ⊂
        (univ.filter fun j : Fin n => x ≤ v (σ.symm j)) := by
      rw [ssubset_iff_of_subset]
      · refine ⟨j₀, mem_filter.mpr ⟨mem_univ _, le_rfl⟩, ?_⟩
        simp only [mem_filter, mem_univ, true_and, not_le]
        exact hlt_v
      · intro j hj
        have hxj : x ≤ v ((deg1CanonicalPerm f).symm j) := (mem_filter.mp hj).2
        have hjlt : j < j₀ := by
          by_contra hge
          exact not_lt_of_ge (hxj.trans (hanti (not_lt.mp hge))) hlt_v
        have heq := hpre j.val hjlt
        simp only [List.getElem_ofFn, fourierCoeff_signVal_perm_singleton] at heq
        exact mem_filter.mpr ⟨mem_univ _, by simpa only [v, heq] using hxj⟩
    have hcard_lt := card_lt_card hsub
    have hcard_eq : #{j : Fin n | x ≤ v ((deg1CanonicalPerm f).symm j)} =
        #{j : Fin n | x ≤ v (σ.symm j)} := by
      refine card_bij (fun j _ => σ ((deg1CanonicalPerm f).symm j)) (fun j hj => ?_)
        (fun a _ b _ h => (deg1CanonicalPerm f).symm.injective (σ.injective h)) (fun j hj => ?_)
      · simpa using (mem_filter.mp hj).2
      · exact ⟨deg1CanonicalPerm f (σ.symm j), by simpa using (mem_filter.mp hj).2, by simp⟩
    omega

/-- Under `DistinctDeg1 f`, any coordinate permutation maximizing the degree-1 Fourier profile
equals `deg1CanonicalPerm f`. -/
theorem eq_deg1CanonicalPerm_of_max_lex {n : ℕ} (f : BitString n → Bool) (hdist : DistinctDeg1 f)
    {π : Equiv.Perm (Fin n)}
    (hmax : ∀ σ : Equiv.Perm (Fin n),
      List.ofFn (fun j : Fin n => fourierCoeff (fun x => signVal (f (x ∘ σ))) {j}) ≤
        List.ofFn (fun j : Fin n => fourierCoeff (fun x => signVal (f (x ∘ π))) {j})) :
    π = deg1CanonicalPerm f := by
  have hlist :
      List.ofFn (fun j : Fin n => fourierCoeff (fun x => signVal (f (x ∘ π))) {j}) =
        List.ofFn (fun j : Fin n =>
          fourierCoeff (fun x => signVal (f (x ∘ deg1CanonicalPerm f))) {j}) :=
    le_antisymm (deg1CanonicalPerm_max_lex f π) (hmax (deg1CanonicalPerm f))
  have hfun := List.ofFn_injective hlist
  refine Equiv.symm_bijective.injective (Equiv.ext fun j => hdist ?_)
  have hj := congrFun hfun j
  simpa only [fourierCoeff_signVal_perm_singleton] using hj

/-- Any coordinate permutation placing the degree-1 Fourier coefficients of `f^π` in strictly
decreasing order equals `deg1CanonicalPerm f` (strict antitonicity implies `DistinctDeg1 f`). -/
theorem eq_deg1CanonicalPerm_of_strictAnti {n : ℕ} (f : BitString n → Bool)
    {π : Equiv.Perm (Fin n)}
    (hanti : StrictAnti fun j : Fin n => fourierCoeff (fun x => signVal (f (x ∘ π))) {j}) :
    π = deg1CanonicalPerm f := by
  let v : Fin n → ℝ := fun i => fourierCoeff (fun x => signVal (f x)) {i}
  have hdist : Function.Injective v := fun a b hab => by
    have h : fourierCoeff (fun x => signVal (f (x ∘ π))) {π a} =
        fourierCoeff (fun x => signVal (f (x ∘ π))) {π b} := by
      simpa [fourierCoeff_signVal_perm_singleton, v] using hab
    exact π.injective (hanti.injective h)
  have hpi : Antitone (v ∘ π.symm) := fun a b hab => by
    simpa only [Function.comp_apply, v, ← fourierCoeff_signVal_perm_singleton] using
      hanti.antitone hab
  have heq : v ∘ π.symm = v ∘ (deg1CanonicalPerm f).symm :=
    Tuple.unique_antitone hpi (Tuple.antitone_sortDesc v)
  exact Equiv.symm_bijective.injective (Equiv.ext fun j => hdist (congrFun heq j))

/-- **First-refinement uniqueness lemma used for Exercise 1.30(d)**
[O'Donnell, Exercise 1.30(d)][ODonnell2014]: when `f : BitString n → Bool` has pairwise distinct
degree-1 Fourier coefficients, there is a unique coordinate permutation `π` maximizing the
degree-1 Fourier vector `((f^π)^({0}), …, (f^π)^({n - 1}))` lexicographically (for `n > 0`, step 1
of O'Donnell's iterative canonicalization already leaves a singleton `P_1 = {π} = P_n`; for `n = 0`,
`π` is the unique identity permutation). -/
theorem existsUnique_max_deg1_perm {n : ℕ} (f : BitString n → Bool)
    (hinj : DistinctDeg1 f) :
    ∃! π : Equiv.Perm (Fin n),
      ∀ σ : Equiv.Perm (Fin n),
        List.ofFn (fun j : Fin n => fourierCoeff (fun x => signVal (f (x ∘ σ))) {j}) ≤
          List.ofFn (fun j : Fin n => fourierCoeff (fun x => signVal (f (x ∘ π))) {j}) :=
  ⟨deg1CanonicalPerm f, deg1CanonicalPerm_max_lex f,
    fun _ hmax => eq_deg1CanonicalPerm_of_max_lex f hinj hmax⟩

/-- The canonical Boolean function `can(f)(x) = f(x ∘ deg1CanonicalPerm f)`. -/
noncomputable def deg1CanonicalFun {n : ℕ} (f : BitString n → Bool) : BitString n → Bool :=
  fun x => f (x ∘ deg1CanonicalPerm f)

/-- Defining equation for `deg1CanonicalFun`. -/
@[simp] theorem deg1CanonicalFun_apply {n : ℕ} (f : BitString n → Bool) (x : BitString n) :
    deg1CanonicalFun f x = f (x ∘ deg1CanonicalPerm f) := by
  rfl

/-- **Isomorphism invariance of `deg1CanonicalFun`**: any permutation-isomorphic function
`g(x) = f(x ∘ τ)` of a Boolean function with distinct degree-1 Fourier coefficients yields the
exact same canonical function. -/
theorem deg1CanonicalFun_eq_of_perm {n : ℕ} (f : BitString n → Bool) (hdist : DistinctDeg1 f)
    (τ : Equiv.Perm (Fin n)) :
    deg1CanonicalFun (fun x => f (x ∘ τ)) = deg1CanonicalFun f := by
  let g : BitString n → Bool := fun x => f (x ∘ τ)
  have hcomp_pt : ∀ x : BitString n,
      g (x ∘ ⇑(deg1CanonicalPerm f * τ.symm)) = f (x ∘ ⇑(deg1CanonicalPerm f)) := by
    intro x
    change f ((x ∘ ⇑(deg1CanonicalPerm f * τ.symm)) ∘ ⇑τ) = f (x ∘ ⇑(deg1CanonicalPerm f))
    congr 1
    funext i
    simp [Function.comp_def]
  have hperm : deg1CanonicalPerm g = deg1CanonicalPerm f * τ.symm := by
    symm
    refine eq_deg1CanonicalPerm_of_strictAnti g ?_
    have hcomp : (fun x : BitString n => signVal (g (x ∘ ⇑(deg1CanonicalPerm f * τ.symm)))) =
        fun x => signVal (f (x ∘ ⇑(deg1CanonicalPerm f))) :=
      funext fun x => congrArg signVal (hcomp_pt x)
    intro a b hab
    dsimp only
    rw [hcomp]
    exact deg1CanonicalPerm_strictAnti f hdist hab
  funext x
  rw [deg1CanonicalFun_apply, deg1CanonicalFun_apply, hperm]
  exact hcomp_pt x

end

/-! ## Non-vacuity witness -/

private example :
    let f : BitString 2 → Bool := fun x => x 1
    DistinctDeg1 f ∧ deg1CanonicalFun f = fun x => x 0 := by
  intro f
  have hdist : DistinctDeg1 f := by
    intro a b hab
    have hf : (fun x : BitString 2 => signVal (f x)) = chi ℝ ({1} : Finset (Fin 2)) :=
      funext fun x => (chi_singleton (1 : Fin 2) x).symm
    dsimp only at hab
    rw [hf, fourierCoeff_chi, fourierCoeff_chi] at hab
    fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨hdist, ?_⟩
  have hswap : Equiv.swap (0 : Fin 2) 1 = deg1CanonicalPerm f := by
    refine eq_deg1CanonicalPerm_of_strictAnti f ?_
    have hcomp : (fun x : BitString 2 => signVal (f (x ∘ Equiv.swap (0 : Fin 2) 1))) =
        chi ℝ ({0} : Finset (Fin 2)) :=
      funext fun x => by
        change signVal (x (Equiv.swap (0 : Fin 2) 1 1)) = chi ℝ ({0} : Finset (Fin 2)) x
        simp [chi_singleton]
    intro a b hab
    dsimp only
    rw [hcomp, fourierCoeff_chi, fourierCoeff_chi]
    fin_cases a <;> fin_cases b <;> simp_all
  funext x
  rw [deg1CanonicalFun_apply, ← hswap]
  change x (Equiv.swap (0 : Fin 2) 1 1) = x 0
  simp

end Cslib.BitString
