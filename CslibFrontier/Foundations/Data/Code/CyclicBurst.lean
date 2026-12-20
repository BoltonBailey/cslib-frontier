/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes
import Mathlib.Algebra.Ring.GeomSum

/-!
# Sharp burst detection and erasure recovery for cyclic codes

A burst of length at most `t` changes symbols within one nonwrapping interval of width
at most `t`. Positions inside the interval may stay unchanged. For a burst erasure,
the interval is known and all symbols outside it remain available. We compare widths
up to the block length, including the empty block. Without this cap the zero code
has no largest threshold, since it detects every nonzero error and has a unique
completion for every erasure pattern.

## Main results

* `not_dvd_of_burst` rules out a short nonzero burst polynomial being a multiple of a
  generator coprime to `X`. This also applies to polynomial checks without cyclicity.
* `IsCyclicSubmodule.detects_bursts_iff` and `IsCyclicSubmodule.recovers_burst_erasures_iff`
  give the same sharp limit for both tasks, namely the redundancy.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, Problem 8.4, p. 257][Roth2006]
-/

public section

namespace Cslib.Code

open Polynomial

/-- A generator coprime to `X` cannot divide a nonzero burst of width at most its degree.
Over a field, coprimality here means that the constant coefficient is nonzero. -/
theorem not_dvd_of_burst {R : Type*} [CommRing R] [IsDomain R] {g e : R[X]} {s t : ℕ}
    (hg : IsCoprime g X) (he : e ≠ 0)
    (hb : ∀ i, i ∉ Set.Ico s (s + t) → e.coeff i = 0) (ht : t ≤ g.natDegree) :
    ¬ g ∣ e := by
  intro hd
  have hlow : X ^ s ∣ e := X_pow_dvd_iff.mpr fun i hi => hb i fun h => hi.not_ge h.1
  have hhigh := (natDegree_lt_iff_degree_lt he).mpr
    ((degree_lt_iff_coeff_zero e (s + t)).mpr fun i hi => hb i fun h => hi.not_gt h.2)
  have hprod := hg.pow_right.mul_dvd hd hlow
  have hdeg := natDegree_le_of_dvd hprod he
  rw [natDegree_mul_X_pow s (ne_zero_of_dvd_ne_zero he hd)] at hdeg
  omega

end Cslib.Code

namespace Cslib.Code.BerlekampMasseyBCHForney

open Polynomial

variable {F : Type*} [Field F] {n t : ℕ} {C : Submodule F (Fin n → F)}

/-- Roth [Roth2006], Problem 8.4(1), p. 257. Every nonzero error confined to an
interval of length at most `t` takes every transmitted codeword outside the code
exactly when `t ≤ n - k`. Restricting `t` to the block length gives the sharp value
`n` even for the zero code. The field need not be finite. -/
theorem IsCyclicSubmodule.detects_bursts_iff (hc : IsCyclicSubmodule C) (ht : t ≤ n) :
    (∀ s l : ℕ, l ≤ t → s + l ≤ n → ∀ x ∈ C, ∀ e : Fin n → F, e ≠ 0 →
      (∀ i : Fin n, i.val ∉ Set.Ico s (s + l) → e i = 0) → x + e ∉ C) ↔
        t ≤ n - Module.finrank F C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact iff_of_true (fun _ _ _ _ _ _ e he => (he (Subsingleton.elim e 0)).elim) (by omega)
  obtain ⟨g, ⟨hm, hd, rfl⟩, _⟩ := (isCyclicSubmodule_iff_existsUnique_monic_gen hn C).mp hc
  rw [finrank_cyclicCodeOfGen n g hm.ne_zero]
  constructor
  · intro detect
    by_contra! h
    have hgn : g.natDegree < n := by omega
    have hw : wordToPolyF (polyToWordF n g) = g :=
      wordToPolyF_polyToWordF_eq_self (Or.inr hgn)
    have hne : polyToWordF n g ≠ 0 := by
      intro hz
      rw [hz] at hw
      exact hm.ne_zero (by simpa [wordToPolyF] using hw.symm)
    apply detect 0 (g.natDegree + 1) (by omega) (by omega) 0 (Submodule.zero_mem _) _ hne
    · intro i hi
      have hlt : g.natDegree < i.val := by
        simp only [Set.mem_Ico] at hi
        omega
      have hw' := wordToPolyF_coeff (polyToWordF n g) i.val
      rw [hw, dite_eq_left i.isLt] at hw'
      exact hw'.symm.trans (coeff_eq_zero_of_natDegree_lt hlt)
    · rw [zero_add, mem_cyclicCodeOfGen_iff, hw]
  · intro h s l hlt _ x hx e he hb hxe
    have hcop : IsCoprime g X :=
      (IsCoprime.sub_one_left_of_dvd (dvd_pow_self X hn.ne')).of_isCoprime_of_dvd_left hd
    have he' : wordToPolyF e ≠ 0 := by
      simpa [wordToPolyF] using wordToPolyF_injective.ne he
    have heC : e ∈ cyclicCodeOfGen n g := by
      simpa using (cyclicCodeOfGen n g).sub_mem hxe hx
    refine not_dvd_of_burst (s := s) (t := l) hcop he' ?_ (by omega)
      ((mem_cyclicCodeOfGen_iff _ _).mp heC)
    intro j hj
    rw [wordToPolyF_coeff]
    split
    · exact hb _ hj
    · rfl

/-- Roth [Roth2006], Problem 8.4(2), p. 257. The symbols surviving a known contiguous
erasure uniquely determine the transmitted codeword for every erasure length up to
`t ≤ n` exactly when `t` is at most the redundancy. This is unique recovery over
any field with no algorithmic cost claim. -/
theorem IsCyclicSubmodule.recovers_burst_erasures_iff (hc : IsCyclicSubmodule C) (ht : t ≤ n) :
    (∀ s l : ℕ, l ≤ t → s + l ≤ n → ∀ x ∈ C,
      ∃! y, y ∈ C ∧ ∀ i : Fin n, i.val ∉ Set.Ico s (s + l) → y i = x i) ↔
        t ≤ n - Module.finrank F C := by
  rw [← hc.detects_bursts_iff ht]
  constructor
  · intro recover s l hl hn x hx e he hb hxe
    obtain ⟨y, _, hy⟩ := recover s l hl hn x hx
    have heq : x + e = x :=
      (hy _ ⟨hxe, fun i hi => by simp [hb i hi]⟩).trans (hy _ ⟨hx, fun _ _ => rfl⟩).symm
    exact he (add_eq_left.mp heq)
  · intro detect s l hl hn x hx
    refine ⟨x, ⟨hx, fun _ _ => rfl⟩, ?_⟩
    rintro y ⟨hy, heq⟩
    by_contra hne
    apply detect s l hl hn x hx (y - x) (sub_ne_zero.mpr hne)
      (fun i hi => sub_eq_zero.mpr (heq i hi))
    rwa [add_sub_cancel]

-- One parity check detects each single error. Two adjacent erasures need not
-- have a unique completion, even when the erased interval is known.
private example {F : Type*} [Field F] :
    let C := cyclicCodeOfGen 7 (X - Polynomial.C (1 : F))
    (∀ s l : ℕ, l ≤ 1 → s + l ≤ 7 → ∀ x ∈ C, ∀ e : Fin 7 → F, e ≠ 0 →
      (∀ i : Fin 7, i.val ∉ Set.Ico s (s + l) → e i = 0) → x + e ∉ C) ∧
    ¬ (∀ s l : ℕ, l ≤ 2 → s + l ≤ 7 → ∀ x ∈ C,
      ∃! y, y ∈ C ∧ ∀ i : Fin 7, i.val ∉ Set.Ico s (s + l) → y i = x i) := by
  dsimp only
  have hd : X - Polynomial.C (1 : F) ∣ X ^ 7 - 1 := by
    simpa using sub_one_dvd_pow_sub_one (X : F[X]) 7
  have hc := isCyclicSubmodule_cyclicCodeOfGen hd
  rw [hc.detects_bursts_iff (by decide), hc.recovers_burst_erasures_iff (by decide),
    finrank_cyclicCodeOfGen 7 _ (X_sub_C_ne_zero _), natDegree_X_sub_C]
  decide

end Cslib.Code.BerlekampMasseyBCHForney
