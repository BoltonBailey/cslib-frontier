/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.HomogeneousComponent
import Mathlib.Tactic.Ring

/-!
# Homogeneous-Component Bilinear Recurrence for Arithmetic Programs

Algebraic bilinear recurrence for the homogeneous components of wires in a straight-line
arithmetic program over any commutative ring `K`. For every wire `w` and degree `d ≥ 2`, the
degree-`d` homogeneous component `progHomog p w d` expands as a bilinear combination of wire
homogeneous components of strictly smaller positive degrees weighted by `progBeta p w d a u v`
(`Cslib.Circuits.Arithmetic.progHomog_eq_bilinear`).

This module provides the algebraic bilinear recurrence identity on wire homogeneous components;
Strassen's circuit-size homogenization bound is in
`CslibFrontier/Computability/Circuit/Arithmetic/Homogenization.lean`.

## Main definitions

* `Cslib.Circuits.Arithmetic.progHomog`: degree-`d` homogeneous component at wire `w` of a program.
* `Cslib.Circuits.Arithmetic.progC0`, `Cslib.Circuits.Arithmetic.progAlpha`: constant term and
  linear coefficients at wire `w` of a program.
* `Cslib.Circuits.Arithmetic.progBeta`: bilinear recurrence coefficients expanding degree-`d`
  (`d ≥ 2`) wire homogeneous components in terms of strictly smaller degrees.

## Main results

* `Cslib.Circuits.Arithmetic.progHomog_eq_bilinear`: algebraic bilinear recurrence expressing the
  degree-`d` (`d ≥ 2`) homogeneous component of every wire in terms of strictly smaller degrees.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits MvPolynomial Finset

variable {K : Type*} [CommRing K]

/-- Degree-1 homogeneous component equals `∑ j, C (coeff (single j 1) p) * X j`. -/
private theorem homogeneousComponent_one_eq_sum {N : ℕ} (p : MvPolynomial (Fin N) K) :
    homogeneousComponent 1 p = ∑ j : Fin N, C (p.coeff (Finsupp.single j 1)) * X j := by
  classical
  ext m
  rw [coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  simp_rw [coeff_C_mul, coeff_X]
  by_cases hm : m.degree = 1
  · rw [ite_eq_left_iff.2 fun h => absurd hm h]
    have hsum1 : m.sum (fun _ k => k) = 1 := hm
    have hne0 : m ≠ 0 := fun h => by subst h; simp at hsum1
    obtain ⟨j₀, hj₀⟩ := Finsupp.support_nonempty_iff.2 hne0
    have hmj₀_pos : 1 ≤ m j₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hj₀)
    have hmj₀_le : m j₀ ≤ 1 := by
      rw [← hsum1, Finsupp.sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀
    have hmj₀ : m j₀ = 1 := by omega
    have hrest : ∀ i : Fin N, i ≠ j₀ → m i = 0 := by
      intro i hi
      by_contra hnz
      have hi_mem : i ∈ m.support := Finsupp.mem_support_iff.2 hnz
      have hge2 : m j₀ + m i ≤ m.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        have hsub : ({j₀, i} : Finset (Fin N)) ⊆ m.support := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => m x) hsub
          (fun _ _ _ => Nat.zero_le _)
        rwa [Finset.sum_pair hi.symm] at this
      have : 1 ≤ m i := Nat.pos_of_ne_zero hnz
      omega
    have hm_eq : m = Finsupp.single j₀ 1 := by
      ext i
      by_cases hi : i = j₀
      · subst hi; simp [hmj₀]
      · rw [hrest i hi, Finsupp.single_eq_of_ne hi]
    rw [Finset.sum_eq_single j₀]
    · simp [hm_eq]
    · intro j _ hne
      have hne_s : Finsupp.single j 1 ≠ m := by
        intro h
        have := congrArg (fun f : Fin N →₀ ℕ => f j) h
        simp [hm_eq, Finsupp.single_eq_of_ne hne] at this
      simp [hne_s]
    · intro h; exact absurd (mem_univ j₀) h
  · rw [ite_eq_right_iff.2 fun h => absurd h hm]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : Finsupp.single j 1 ≠ m := by
      intro h
      apply hm
      rw [← h]
      simp [Finsupp.degree_single]
    simp [hne]

/-- Polynomial evaluated at wire `w` of an arithmetic program `p`. -/
private noncomputable def progWirePoly {N s : ℕ} (p : Program (arithSignature K) N s)
    (w : Wire N s) : MvPolynomial (Fin N) K :=
  p.trace (arithInterpretationWith K C) X w

/-- Degree-`d` homogeneous component at wire `w` of `p`. -/
noncomputable def progHomog {N s : ℕ} (p : Program (arithSignature K) N s)
    (w : Wire N s) (d : ℕ) : MvPolynomial (Fin N) K :=
  homogeneousComponent d (progWirePoly p w)

/-- Unfolding equation for `progHomog` in terms of `Program.trace`. -/
theorem progHomog_eq {N s : ℕ} (p : Program (arithSignature K) N s) (w : Wire N s) (d : ℕ) :
    progHomog p w d = homogeneousComponent d (p.trace (arithInterpretationWith K C) X w) := by rfl

/-- Constant term `c₀(w)` at wire `w` of `p`. -/
noncomputable def progC0 {N s : ℕ} (p : Program (arithSignature K) N s)
    (w : Wire N s) : K :=
  (progWirePoly p w).coeff 0

/-- Linear coefficients `α(w, j)` at wire `w` of `p`. -/
noncomputable def progAlpha {N s : ℕ} (p : Program (arithSignature K) N s)
    (w : Wire N s) (j : Fin N) : K :=
  (progWirePoly p w).coeff (Finsupp.single j 1)

/-- The degree-0 homogeneous component at wire `w` is the constant polynomial `C (progC0 p w)`. -/
theorem progHomog_zero {N s : ℕ} (p : Program (arithSignature K) N s) (w : Wire N s) :
    progHomog p w 0 = C (progC0 p w) :=
  homogeneousComponent_zero _

/-- The degree-1 homogeneous component at wire `w` is `∑ j, C (progAlpha p w j) * X j`. -/
theorem progHomog_one {N s : ℕ} (p : Program (arithSignature K) N s) (w : Wire N s) :
    progHomog p w 1 = ∑ j : Fin N, C (progAlpha p w j) * X j :=
  homogeneousComponent_one_eq_sum _

/-- Lift a bilinear table `β` from `Wire N s` to `Wire N (s + 1)` by extending with `0` on the
last gate. -/
private def liftBeta {N s : ℕ} (β : Wire N s → ℕ → ℕ → Wire N s → Wire N s → K)
    (w : Wire N s) (d a : ℕ) (u v : Wire N (s + 1)) : K :=
  match u, v with
  | .input i, .input j => β w d a (.input i) (.input j)
  | .input i, .gate g =>
    if h : g.val < s then β w d a (.input i) (.gate ⟨g.val, h⟩) else 0
  | .gate g, .input j =>
    if h : g.val < s then β w d a (.gate ⟨g.val, h⟩) (.input j) else 0
  | .gate g₁, .gate g₂ =>
    if h₁ : g₁.val < s then
      if h₂ : g₂.val < s then β w d a (.gate ⟨g₁.val, h₁⟩) (.gate ⟨g₂.val, h₂⟩) else 0
    else 0

private theorem liftBeta_castSucc {N s : ℕ}
    (β : Wire N s → ℕ → ℕ → Wire N s → Wire N s → K)
    (w : Wire N s) (d a : ℕ) (u v : Wire N s) :
    liftBeta β w d a u.castSucc v.castSucc = β w d a u v := by
  cases u <;> cases v <;> simp [liftBeta]

private theorem liftBeta_last_left {N s : ℕ}
    (β : Wire N s → ℕ → ℕ → Wire N s → Wire N s → K)
    (w : Wire N s) (d a : ℕ) (v : Wire N (s + 1)) :
    liftBeta β w d a (.gate (Fin.last s)) v = 0 := by
  cases v <;> simp [liftBeta]

private theorem liftBeta_last_right {N s : ℕ}
    (β : Wire N s → ℕ → ℕ → Wire N s → Wire N s → K)
    (w : Wire N s) (d a : ℕ) (u : Wire N (s + 1)) :
    liftBeta β w d a u (.gate (Fin.last s)) = 0 := by
  cases u <;> simp [liftBeta]

/-- Recursive bilinear recurrence coefficients `β p w d a u v : K` expanding degree-`d` (`d ≥ 2`)
wire homogeneous components as bilinear combinations of strictly smaller positive degrees. -/
noncomputable def progBeta {N : ℕ} :
    ∀ {s : ℕ} (_ : Program (arithSignature K) N s),
      Wire N s → ℕ → ℕ → Wire N s → Wire N s → K
  | 0, .empty => fun _ _ _ _ _ => 0
  | s + 1, .gate q line =>
    let prev := progBeta q
    fun w d a u v =>
      match w with
      | .input i => liftBeta prev (.input i) d a u v
      | .gate g =>
        if h : g.val < s then liftBeta prev (.gate ⟨g.val, h⟩) d a u v
        else
          match line with
          | ⟨.const _, _⟩ => 0
          | ⟨.add, wires⟩ =>
            liftBeta prev (wires 0) d a u v + liftBeta prev (wires 1) d a u v
          | ⟨.mul, wires⟩ =>
            progC0 q (wires 0) * liftBeta prev (wires 1) d a u v +
            progC0 q (wires 1) * liftBeta prev (wires 0) d a u v +
            if u = (wires 0).castSucc ∧ v = (wires 1).castSucc then 1 else 0

private theorem sum_liftBeta {N s : ℕ} (q : Program (arithSignature K) N s)
    (line : Line (arithSignature K) N s)
    (β : Wire N s → ℕ → ℕ → Wire N s → Wire N s → K) (w : Wire N s) (d a : ℕ) :
    (∑ u : Wire N (s + 1), ∑ v : Wire N (s + 1),
      C (liftBeta β w d a u v) * progHomog (q.gate line) u a *
        progHomog (q.gate line) v (d - a)) =
      ∑ u : Wire N s, ∑ v : Wire N s,
        C (β w d a u v) * progHomog q u a * progHomog q v (d - a) := by
  rw [Wire.sum_succ]
  have hlast_u : (∑ v : Wire N (s + 1),
      C (liftBeta β w d a (.gate (Fin.last s)) v) *
        progHomog (q.gate line) (.gate (Fin.last s)) a *
        progHomog (q.gate line) v (d - a)) = 0 := by
    refine Finset.sum_eq_zero fun v _ => by simp [liftBeta_last_left]
  rw [hlast_u, add_zero]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Wire.sum_succ]
  simp only [liftBeta_last_right, map_zero, zero_mul, add_zero, liftBeta_castSucc]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [progHomog, progWirePoly, Program.trace_gate_castSucc]

/-- Algebraic bilinear recurrence for wire homogeneous components: for every arithmetic program `p`,
every wire `w`, and every degree `d ≥ 2`,
`H(w, d) = ∑_{1 ≤ a < d} ∑_{u, v} β(w, d, a, u, v) * H(u, a) * H(v, d - a)`.

This is the algebraic recurrence for wire homogeneous components (not Strassen's circuit-size
homogenization theorem, which is `Cslib.Circuits.Circuit.exists_homogeneousComponent` in
`CslibFrontier/Computability/Circuit/Arithmetic/Homogenization.lean`). -/
theorem progHomog_eq_bilinear {N : ℕ} :
    ∀ {s : ℕ} (p : Program (arithSignature K) N s) (w : Wire N s) {d : ℕ} (_ : 2 ≤ d),
      progHomog p w d =
        ∑ a ∈ Finset.Ico 1 d, ∑ u : Wire N s, ∑ v : Wire N s,
          C (progBeta p w d a u v) * progHomog p u a * progHomog p v (d - a) := by
  intro s p
  induction p with
  | empty =>
    intro w d hd
    cases w with
    | input i =>
      have hdeg : (X i : MvPolynomial (Fin N) K).totalDegree < d :=
        (MvPolynomial.totalDegree_X_le i).trans_lt (by omega)
      simp only [progHomog, progWirePoly, Program.trace_input,
        homogeneousComponent_eq_zero d _ hdeg, progBeta, map_zero, zero_mul, Finset.sum_const_zero]
    | gate g => exact g.elim0
  | @gate s q line ih =>
    intro w d hd
    cases w with
    | input i =>
      have hprev := ih (.input i) hd
      simp only [progBeta, sum_liftBeta]
      rw [← hprev]
      simp [progHomog, progWirePoly, Program.trace_input]
    | gate g =>
      by_cases hg : g.val < s
      · let g' : Fin s := ⟨g.val, hg⟩
        have hcast : (Wire.gate g : Wire N (s + 1)) = (Wire.gate g').castSucc := rfl
        have hprev := ih (.gate g') hd
        have hbeta (a : ℕ) (u v : Wire N (s + 1)) :
            progBeta (q.gate line) (.gate g) d a u v =
              liftBeta (progBeta q) (.gate g') d a u v := by
          simp [progBeta, hg, g']
        simp_rw [hbeta, sum_liftBeta]
        rw [← hprev, hcast]
        simp [progHomog, progWirePoly]
      · have hglast : g = Fin.last s := Fin.ext (by have := g.isLt; simp [Fin.last]; omega)
        subst hglast
        rcases line with ⟨op, wires⟩
        have htrace : progWirePoly (q.gate ⟨op, wires⟩) (.gate (Fin.last s)) =
            arithInterpretationWith K C op (fun j => progWirePoly q (wires j)) := by
          simp [progWirePoly, Program.trace, Line.eval, Function.comp_def]
        cases op with
        | const c =>
          have hdeg : (C c : MvPolynomial (Fin N) K).totalDegree < d := by
            rw [totalDegree_C]; omega
          simp only [progHomog, htrace, arithInterpretationWith_const,
            homogeneousComponent_eq_zero d _ hdeg]
          symm
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u _ =>
            Finset.sum_eq_zero fun v _ => ?_
          simp [progBeta]
        | add =>
          have hstep : progHomog (q.gate ⟨.add, wires⟩) (.gate (Fin.last s)) d =
              progHomog q (wires 0) d + progHomog q (wires 1) d := by
            simp only [progHomog, htrace, arithInterpretationWith_add, map_add]
          rw [hstep, ih (wires 0) hd, ih (wires 1) hd]
          simp_rw [← sum_liftBeta q ⟨.add, wires⟩ (progBeta q) (wires 0),
            ← sum_liftBeta q ⟨.add, wires⟩ (progBeta q) (wires 1)]
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
            Finset.sum_congr rfl fun v _ => ?_
          have hbeta : progBeta (q.gate ⟨.add, wires⟩) (.gate (Fin.last s)) d a u v =
              liftBeta (progBeta q) (wires 0) d a u v +
              liftBeta (progBeta q) (wires 1) d a u v := by
            simp [progBeta]
          rw [hbeta, map_add]
          ring
        | mul =>
          have hstep : progHomog (q.gate ⟨.mul, wires⟩) (.gate (Fin.last s)) d =
              C (progC0 q (wires 0)) * progHomog q (wires 1) d +
              C (progC0 q (wires 1)) * progHomog q (wires 0) d +
              ∑ a ∈ Finset.Ico 1 d,
                progHomog q (wires 0) a * progHomog q (wires 1) (d - a) := by
            simp only [progHomog, htrace, arithInterpretationWith_mul]
            rw [homogeneousComponent_mul_eq_sum,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun a b => homogeneousComponent a (progWirePoly q (wires 0)) *
                  homogeneousComponent b (progWirePoly q (wires 1))),
              Finset.sum_range_succ, Nat.sub_self]
            have hrange : Finset.range d = insert 0 (Finset.Ico 1 d) := by
              ext a; simp only [mem_range, mem_insert, mem_Ico]; omega
            have hnot0 : (0 : ℕ) ∉ Finset.Ico 1 d := by simp
            rw [hrange, Finset.sum_insert hnot0, Nat.sub_zero,
              show homogeneousComponent 0 (progWirePoly q (wires 0)) =
                C (progC0 q (wires 0)) from homogeneousComponent_zero _,
              show homogeneousComponent 0 (progWirePoly q (wires 1)) =
                C (progC0 q (wires 1)) from homogeneousComponent_zero _]
            ring
          rw [hstep, ih (wires 1) hd, ih (wires 0) hd]
          have hterm (c : K) (w₀ : Wire N s) :
              C c *
                (∑ a ∈ Finset.Ico 1 d, ∑ u : Wire N s, ∑ v : Wire N s,
                  C (progBeta q w₀ d a u v) * progHomog q u a * progHomog q v (d - a)) =
                ∑ a ∈ Finset.Ico 1 d, ∑ u : Wire N (s + 1), ∑ v : Wire N (s + 1),
                  C (c * liftBeta (progBeta q) w₀ d a u v) *
                    progHomog (q.gate ⟨.mul, wires⟩) u a *
                    progHomog (q.gate ⟨.mul, wires⟩) v (d - a) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← sum_liftBeta q ⟨.mul, wires⟩ (progBeta q) w₀ d a, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by rw [map_mul]; ring
          have hterm1 := hterm (progC0 q (wires 0)) (wires 1)
          have hterm2 := hterm (progC0 q (wires 1)) (wires 0)
          have hterm3 : (∑ a ∈ Finset.Ico 1 d,
              progHomog q (wires 0) a * progHomog q (wires 1) (d - a)) =
              ∑ a ∈ Finset.Ico 1 d, ∑ u : Wire N (s + 1), ∑ v : Wire N (s + 1),
                C (if u = (wires 0).castSucc ∧ v = (wires 1).castSucc then (1 : K) else 0) *
                  progHomog (q.gate ⟨.mul, wires⟩) u a *
                  progHomog (q.gate ⟨.mul, wires⟩) v (d - a) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single (wires 0).castSucc]
            · rw [Finset.sum_eq_single (wires 1).castSucc]
              · simp [progHomog, progWirePoly, Program.trace_gate_castSucc]
              · intro v _ hne; simp [hne]
              · intro h; exact absurd (mem_univ _) h
            · intro u _ hne
              refine Finset.sum_eq_zero fun v _ => by simp [hne]
            · intro h; exact absurd (mem_univ _) h
          rw [hterm1, hterm2, hterm3]
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
            Finset.sum_congr rfl fun v _ => ?_
          have hbeta : progBeta (q.gate ⟨.mul, wires⟩) (.gate (Fin.last s)) d a u v =
              progC0 q (wires 0) * liftBeta (progBeta q) (wires 1) d a u v +
              progC0 q (wires 1) * liftBeta (progBeta q) (wires 0) d a u v +
              if u = (wires 0).castSucc ∧ v = (wires 1).castSucc then 1 else 0 := by
            simp [progBeta]
          rw [hbeta, map_add, map_add]
          ring

end Cslib.Circuits.Arithmetic
