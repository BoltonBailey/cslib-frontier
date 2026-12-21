/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/Calculus/CauchyInterpolation.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Cauchy Remainder Theorem for Lagrange Interpolation

This module formalizes two classical real-analysis theorems directly on top of Mathlib's Rolle's
theorem (`exists_deriv_eq_zero`) and Lagrange interpolation (`Lagrange.interpolate`):

* **Iterated Rolle's theorem** (`Cslib.ForMathlib.exists_iteratedDeriv_eq_zero_of_zeros`): if
  `g : ℝ → ℝ` is `C^(n + 1)` on `[a, b]` and vanishes at `n + 2` or more distinct points in
  `[a, b]`, then `iteratedDeriv (n + 1) g` vanishes at some point in the open interval `(a, b)`.
* **Cauchy remainder theorem for Lagrange interpolation**
  (`Cslib.ForMathlib.exists_sub_interpolate_eq_iteratedDeriv`): if `f : ℝ → ℝ` is `C^(s.card)` on
  `[a, b]`, `v : ι → ℝ` is injective on `s : Finset ι` with all nodes `v i ∈ [a, b]`, and
  `x ∈ [a, b]`, then there exists `ξ ∈ [a, b]` such that
  `f x - (Lagrange.interpolate s v (f ∘ v)).eval x =`
  `iteratedDeriv s.card f ξ / (s.card)! * ∏ i ∈ s, (x - v i)`.

Both results are stated for `ContDiffOn` on a closed interval `[a, b]` and unsorted finite node
families, matching Mathlib's `Lagrange.interpolate` and `Lagrange.nodal` API.

## Main results

* `Cslib.ForMathlib.exists_iteratedDeriv_eq_zero_of_zeros`: iterated Rolle's theorem on `[a, b]`.
* `Cslib.ForMathlib.exists_sub_interpolate_eq_iteratedDeriv`: Cauchy remainder formula for Lagrange
  interpolation.
-/

public section

open Polynomial Finset
open scoped Nat Polynomial

namespace Cslib.ForMathlib

/-- Helper for `exists_iteratedDeriv_eq_zero_of_zeros` on strictly increasing nodes. -/
private theorem exists_iteratedDeriv_eq_zero_of_strictMono :
    ∀ {n : ℕ} {g : ℝ → ℝ} {t : Fin (n + 2) → ℝ},
      ContDiffOn ℝ (n + 1) g (Set.Icc (t 0) (t (Fin.last (n + 1)))) →
      StrictMono t →
      (∀ i, g (t i) = 0) →
      ∃ ξ ∈ Set.Ioo (t 0) (t (Fin.last (n + 1))), iteratedDeriv (n + 1) g ξ = 0
  | 0, g, t, hg, ht, hz => by
      obtain ⟨ξ, hξ, hzero⟩ := exists_deriv_eq_zero
        (ht (by decide : (0 : Fin 2) < Fin.last 1))
        hg.continuousOn ((hz 0).trans (hz (Fin.last 1)).symm)
      exact ⟨ξ, hξ, by simpa [iteratedDeriv_one] using hzero⟩
  | n + 1, g, t, hg, ht, hz => by
      have hstep : ∀ i : Fin (n + 2),
          ∃ s ∈ Set.Ioo (t i.castSucc) (t i.succ), deriv g s = 0 := fun i =>
        exists_deriv_eq_zero (ht Fin.castSucc_lt_succ)
          (hg.continuousOn.mono <| Set.Icc_subset_Icc
            (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _)))
          ((hz i.castSucc).trans (hz i.succ).symm)
      choose s hs hds using hstep
      have hs_mono : StrictMono s := fun i j hij => by
        have h1 : s i < t i.succ := (hs i).2
        have h2 : t i.succ ≤ t j.castSucc :=
          ht.monotone (show (i : ℕ) + 1 ≤ (j : ℕ) from hij)
        have h3 : t j.castSucc < s j := (hs j).1
        linarith
      have hs0 : t 0 < s 0 := by simpa only [Fin.castSucc_zero] using (hs 0).1
      have hsN : s (Fin.last (n + 1)) < t (Fin.last (n + 2)) := by
        simpa only [Fin.succ_last] using (hs (Fin.last (n + 1))).2
      have hdg_open : ContDiffOn ℝ (n + 1) (deriv g) (Set.Ioo (t 0) (t (Fin.last (n + 2)))) := by
        have hopen : ContDiffOn ℝ (n + 1) (derivWithin g (Set.Ioo (t 0) (t (Fin.last (n + 2)))))
            (Set.Ioo (t 0) (t (Fin.last (n + 2)))) :=
          (hg.mono Set.Ioo_subset_Icc_self).derivWithin isOpen_Ioo.uniqueDiffOn
            (by exact_mod_cast le_rfl)
        exact hopen.congr fun x hx => (derivWithin_of_isOpen isOpen_Ioo hx).symm
      have hdg : ContDiffOn ℝ (n + 1) (deriv g) (Set.Icc (s 0) (s (Fin.last (n + 1)))) :=
        hdg_open.mono (Set.Icc_subset_Ioo hs0 hsN)
      obtain ⟨ξ, hξ, hzero⟩ := exists_iteratedDeriv_eq_zero_of_strictMono hdg hs_mono hds
      exact ⟨ξ, ⟨hs0.trans hξ.1, hξ.2.trans hsN⟩, by rwa [iteratedDeriv_succ']⟩

/-- **Iterated Rolle's theorem**: if `g : ℝ → ℝ` is `C^(n + 1)` on `[a, b]` and vanishes at `n + 2`
or more distinct points in `[a, b]`, then `iteratedDeriv (n + 1) g` has a zero in the open
interval `(a, b)`. -/
theorem exists_iteratedDeriv_eq_zero_of_zeros {g : ℝ → ℝ} {s : Finset ℝ} {a b : ℝ} {n : ℕ}
    (hg : ContDiffOn ℝ (n + 1) g (Set.Icc a b)) (hs : n + 2 ≤ s.card)
    (hsub : ∀ x ∈ s, x ∈ Set.Icc a b) (hz : ∀ x ∈ s, g x = 0) :
    ∃ ξ ∈ Set.Ioo a b, iteratedDeriv (n + 1) g ξ = 0 := by
  let e := s.orderEmbOfFin rfl
  let t : Fin (n + 2) → ℝ := fun i => e (Fin.castLE hs i)
  have ht_mem : ∀ i, t i ∈ s := fun i => Finset.orderEmbOfFin_mem s rfl _
  have ht_mono : StrictMono t := e.strictMono.comp fun _ _ h => h
  have ha : a ≤ t 0 := (hsub _ (ht_mem 0)).1
  have hb : t (Fin.last (n + 1)) ≤ b := (hsub _ (ht_mem (Fin.last (n + 1)))).2
  obtain ⟨ξ, hξ, hzero⟩ := exists_iteratedDeriv_eq_zero_of_strictMono
    (hg.mono (Set.Icc_subset_Icc ha hb)) ht_mono fun i => hz _ (ht_mem i)
  exact ⟨ξ, Set.Ioo_subset_Ioo ha hb hξ, hzero⟩

/-- Analytic `iteratedDeriv` of `p.eval` agrees with evaluation of the formal iterated polynomial
derivative `Polynomial.derivative^[n] p`. -/
private theorem iteratedDeriv_eval (n : ℕ) (p : ℝ[X]) (x : ℝ) :
    iteratedDeriv n (fun t => p.eval t) x = (Polynomial.derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hderiv : deriv (fun t => p.eval t) = fun t => p.derivative.eval t :=
      funext fun t => p.deriv
    rw [hderiv, ih]

/-- Helper: every real polynomial is `C^n` as a function `ℝ → ℝ`. -/
private theorem contDiff_eval_poly (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t : ℝ => p.eval t) := by
  simpa [Polynomial.aeval_def] using Polynomial.contDiff_aeval (𝕜 := ℝ) p n

/-- **Cauchy remainder theorem for Lagrange interpolation**: if `f : ℝ → ℝ` is `C^(s.card)` on
`[a, b]`, `v : ι → ℝ` is injective on `s : Finset ι` with all nodes `v i ∈ [a, b]`, and
`x ∈ [a, b]`, then there exists `ξ ∈ [a, b]` such that
`f x - (Lagrange.interpolate s v (f ∘ v)).eval x =`
`iteratedDeriv s.card f ξ / (s.card)! * ∏ i ∈ s, (x - v i)`. -/
theorem exists_sub_interpolate_eq_iteratedDeriv {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v : ι → ℝ} {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ContDiffOn ℝ s.card f (Set.Icc a b))
    (hv : Set.InjOn v s)
    (hvs : ∀ i ∈ s, v i ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Icc a b,
      f x - (Lagrange.interpolate s v (f ∘ v)).eval x =
        iteratedDeriv s.card f ξ / (s.card ! : ℝ) * ∏ i ∈ s, (x - v i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · exact ⟨x, hx, by simp⟩
  by_cases hx_node : ∃ i ∈ s, x = v i
  · obtain ⟨i, hi, rfl⟩ := hx_node
    refine ⟨v i, hx, ?_⟩
    rw [Lagrange.eval_interpolate_at_node (f ∘ v) hv hi, Function.comp_apply, sub_self,
      Finset.prod_eq_zero hi (sub_self _), mul_zero]
  · push Not at hx_node
    classical
    obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := Nat.exists_eq_succ_of_ne_zero hs_ne.card_ne_zero
    let p : ℝ[X] := Lagrange.interpolate s v (f ∘ v)
    let w : ℝ[X] := Lagrange.nodal s v
    have hwx_ne : w.eval x ≠ 0 := Lagrange.eval_nodal_not_at_node hx_node
    let c : ℝ := (f x - p.eval x) / w.eval x
    let g : ℝ → ℝ := fun t => f t - p.eval t - c * w.eval t
    have hp_cd : ContDiff ℝ s.card (fun t => p.eval t) := contDiff_eval_poly p _
    have hw_cd : ContDiff ℝ s.card (fun t => w.eval t) := contDiff_eval_poly w _
    have hg : ContDiffOn ℝ (n + 1) g (Set.Icc a b) := by
      have hcast : ((n : WithTop ℕ∞) + 1) = (s.card : WithTop ℕ∞) := by
        rw [hn]; push_cast; rfl
      rw [hcast]
      exact (hf.sub hp_cd.contDiffOn).sub (contDiffOn_const.mul hw_cd.contDiffOn)
    let pts : Finset ℝ := insert x (s.image v)
    have hx_not_mem : x ∉ s.image v := by
      simpa only [Finset.mem_image, not_exists, not_and] using fun i hi h => hx_node i hi h.symm
    have hpts_card : n + 2 ≤ pts.card := by
      rw [Finset.card_insert_of_notMem hx_not_mem, Finset.card_image_of_injOn hv, hn]
    have hpts_sub : ∀ y ∈ pts, y ∈ Set.Icc a b := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hx
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy'
        exact hvs i hi
    have hg_zero : ∀ y ∈ pts, g y = 0 := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · simp only [g, c, div_mul_cancel₀ _ hwx_ne, sub_self]
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy'
        simp only [g, p, w, Lagrange.eval_interpolate_at_node (f ∘ v) hv hi, Function.comp_apply,
          Lagrange.eval_nodal_at_node hi, sub_self, mul_zero]
    obtain ⟨ξ, hξ, hzero⟩ := exists_iteratedDeriv_eq_zero_of_zeros hg hpts_card hpts_sub hg_zero
    rw [← hn] at hzero
    have hf_at : ContDiffAt ℝ s.card f ξ := hf.contDiffAt (Icc_mem_nhds hξ.1 hξ.2)
    have hp_deg : p.natDegree < s.card := by
      have hdeg := Lagrange.degree_interpolate_le (f ∘ v) hv
      have hle : p.natDegree ≤ s.card - 1 := Polynomial.natDegree_le_of_degree_le hdeg
      omega
    have hp_deriv : iteratedDeriv s.card (fun t => p.eval t) ξ = 0 := by
      rw [iteratedDeriv_eval, Polynomial.iterate_derivative_eq_zero hp_deg, Polynomial.eval_zero]
    have hw_deg : w.natDegree = s.card := Lagrange.natDegree_nodal
    have hw_deriv : iteratedDeriv s.card (fun t => w.eval t) ξ = (s.card ! : ℝ) := by
      rw [iteratedDeriv_eval]
      have hdeg0 : (Polynomial.derivative^[s.card] w).natDegree = 0 :=
        Nat.eq_zero_of_le_zero <| (natDegree_iterate_derivative w s.card).trans (by omega)
      have hcoeff : w.coeff s.card = 1 := hw_deg ▸ Lagrange.nodal_monic.leadingCoeff
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.eval_C,
        Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, hcoeff,
        nsmul_eq_mul, mul_one]
    have hdg_eq : iteratedDeriv s.card g ξ =
        iteratedDeriv s.card f ξ - c * (s.card ! : ℝ) := by
      have h1 : iteratedDeriv s.card g ξ =
          iteratedDeriv s.card (fun t => f t - p.eval t) ξ -
            iteratedDeriv s.card (fun t => c * w.eval t) ξ :=
        iteratedDeriv_sub (hf_at.sub hp_cd.contDiffAt) (contDiffAt_const.mul hw_cd.contDiffAt)
      have h2 : iteratedDeriv s.card (fun t => f t - p.eval t) ξ =
          iteratedDeriv s.card f ξ - iteratedDeriv s.card (fun t => p.eval t) ξ :=
        iteratedDeriv_sub hf_at hp_cd.contDiffAt
      rw [h1, h2, hp_deriv, sub_zero, iteratedDeriv_const_mul_field, hw_deriv]
    rw [hdg_eq] at hzero
    have hfac_ne : (s.card ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hc_eq : c = iteratedDeriv s.card f ξ / (s.card ! : ℝ) := by
      rw [eq_div_iff hfac_ne]
      linarith
    refine ⟨ξ, Set.Ioo_subset_Icc_self hξ, ?_⟩
    have hfx : f x - p.eval x = c * w.eval x := (div_mul_cancel₀ _ hwx_ne).symm
    rw [hfx, hc_eq, Lagrange.eval_nodal]

end Cslib.ForMathlib
