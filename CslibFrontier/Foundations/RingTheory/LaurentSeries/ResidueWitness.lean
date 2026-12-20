/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.BoundaryMatrix

/-!
# Compressing a residue witness to the finite test box

One witness, polynomial in the ordinary variables and Laurent in the distinguished parameter,
suffices to detect a nonzero coordinate of the finite test vector. A sufficiently high
Frobenius power puts the extracted support in the box while preserving the traced residue
under branch adjunction. The box can have any positive radius at least the coordinate
bound on the support of the equation product.

## Main results

* `exists_extract_support_inBox` fits the extracted support into a prescribed box.
* `residueVector_ne_zero_of_witness` proves nonvanishing assuming the witness and
  adjunction identities.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 18,
  nonvanishing of the test vector, cartier.tex, lines 191–211][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.CartierRow

open AddMonoidAlgebra Cslib.ForMathlib.LaurentSeries
open scoped LaurentSeries Pointwise

variable {k κ ι β : Type*} [Field k] [Field κ] [Fintype ι] [DecidableEq ι]
  {p : ℕ} [Fact p.Prime] [ExpChar k p] [PerfectRing k p]

/-- A single high Frobenius power compresses an arbitrary Laurent polynomial's support
into the test box. Only the distinguished variable may have negative input exponents. -/
theorem exists_extract_support_inBox (P G : AddMonoidAlgebra k (Option ι → ℤ))
    (S H : ℕ) (hS : S ≤ H) (hH : 0 < H) (hP : Ordinary P)
    (hG : ∀ m ∈ G.coeff.support, ∀ i, 0 ≤ m i ∧ m i ≤ S) :
    ∃ u : ℕ, (extract p u (P * G ^ (p ^ u - 1))).coeff.support ⊆ testBox H := by
  classical
  let size (m : Option ι → ℤ) := Finset.univ.sup fun i => (m i).natAbs
  let u := (Nat.log p (P.coeff.support.sup size)).succ
  have hu : P.coeff.support.sup size < p ^ u :=
    Nat.lt_pow_succ_log_self (Fact.out (p := p.Prime)).one_lt _
  refine ⟨u, fun n hn => mem_testBox.mpr ?_⟩
  have hr : readExponent (p ^ u) n ∈ (P * G ^ (p ^ u - 1)).coeff.support := by
    have h := Finsupp.mem_support_iff.mp hn
    rw [coeff_extract] at h
    exact Finsupp.mem_support_iff.mpr fun hc => h (by rw [hc, map_zero])
  obtain ⟨m, hm, d, hd, heq⟩ := Finset.mem_add.mp (support_coeff_mul_subset _ _ hr)
  have hq : 0 < p ^ u := pow_pos (expChar_pos k p) _
  let q : ℤ := p ^ u
  have hq' : 0 < q := by dsimp [q]; exact_mod_cast hq
  have hm' (i) : -q < m i ∧ m i < q := by
    have h₁ : (m i).natAbs ≤ size m :=
      Finset.le_sup (f := fun i => (m i).natAbs) (Finset.mem_univ i)
    have h₂ : size m ≤ P.coeff.support.sup size := Finset.le_sup hm
    have h₃ : (m i).natAbs < p ^ u := h₁.trans_lt (h₂.trans_lt hu)
    dsimp [q]; rw [← Nat.cast_pow]; omega
  have hd' (i) : 0 ≤ d i ∧ d i ≤ (q - 1) * S := by
    have := support_pow_bounds G S (p ^ u - 1) hG d hd i
    simpa only [Nat.cast_sub (by omega : 1 ≤ p ^ u), Nat.cast_one, Nat.cast_pow, q] using this
  have he (i) : m i + d i = q * (n i + 1) - 1 := congrFun heq i
  have hOrd : Ordinary G := fun m hm i => (hG m hm (some i)).1
  refine ⟨(hP.mul (hOrd.pow (p ^ u - 1))).extract (p := p) u n hn, ?_, fun i => ?_⟩
  · suffices -1 ≤ n none by omega
    by_contra! hh
    have := mul_le_mul_of_nonneg_left (show n none + 1 ≤ -1 by omega) (le_of_lt hq')
    have := (hd' none).1
    have := (hm' none).1
    have := he none
    nlinarith
  · suffices n i ≤ (S : ℤ) by omega
    by_contra! hh
    have := mul_le_mul_of_nonneg_left (show (S : ℤ) + 2 ≤ n i + 1 by omega) (le_of_lt hq')
    have := (hd' i).2
    have := (hm' i).2
    have := he i
    nlinarith

variable [Finite β] [Algebra (ZMod p) k] [Algebra (ZMod p) κ] [ExpChar κ p] [PerfectRing κ p]

/-- Given branch adjunction for all powers and one polynomial witness of nonzero traced
residue, a coordinate of the explicit finite test vector is nonzero. -/
theorem residueVector_ne_zero_of_witness (B : Module.Basis β (ZMod p) k)
    (P G : AddMonoidAlgebra k (Option ι → ℤ)) (S H : ℕ) (hS : S ≤ H) (hH : 0 < H)
    (ev : AddMonoidAlgebra k (Option ι → ℤ) →+ κ⸨X⸩) (η₀ : κ⸨X⸩)
    (hP : Ordinary P)
    (hG : ∀ m ∈ G.coeff.support, ∀ i, 0 ≤ m i ∧ m i ≤ S)
    (hadj : ∀ u, ev (extract p u (P * G ^ (p ^ u - 1))) * η₀ =
      cartier p u (ev P * η₀))
    (hwitness : tracedResidue p (ev P * η₀) ≠ 0) :
    residueVector (H := H) B ev η₀ ≠ 0 := by
  classical
  let _ := Fintype.ofFinite β
  obtain ⟨u, hV⟩ := exists_extract_support_inBox (p := p) P G S H hS hH hP hG
  let V := extract p u (P * G ^ (p ^ u - 1))
  intro hzero
  have hz (j : Index ι β H) :
      tracedResidue p (ev (testMonomial B j) * η₀) = 0 := congrFun hzero j
  have htr : tracedResidue p (ev V * η₀) = 0 := by
    rw [← sum_coordinates_testMonomial B V hV, map_sum, Finset.sum_mul, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (B.repr (V.coeff j.1.val) j.2)
    rw [← hn, Int.cast_smul_eq_zsmul, map_zsmul, smul_mul_assoc, map_zsmul, hz, smul_zero]
  exact hwitness <| by
    rw [← tracedResidue_cartier p u, ← hadj]
    exact htr

end Cslib.CartierRow
