/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ForneyDecoding
public import CslibFrontier.Foundations.Data.Code.ErrorsAndErasures
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import CslibFrontier.Foundations.Data.Code.SystematicCyclic
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Foundations.Data.Code.ErasureDistance
import CslibFrontier.Foundations.Data.Code.ShortenedReedSolomon

/-!
# Systematic Reed–Solomon encoding in transmission order

The encoder uses the monic polynomial with the first `r` positive powers of `α` as roots.
For a primitive root of order `N`, the evaluation points in transmission order run from
`α ^ (N - 1)` down to `1`. Shortening leaves a known zero prefix before the message.
The last `r` symbols are parity checks.

These are original corollaries of the library's systematic register and evaluation code results.
`encode_eq_iff` characterizes the word by evaluation code membership, prefix and message.
`syndromes_encode` supplies the power checks. The two decoding results give uniqueness for a
mixed error and erasure budget and recovery of the message by the Forney decoder.
-/

public section

namespace Cslib.Code.SystematicReedSolomon

open Polynomial SystematicCyclic BerlekampMasseyBCHForney

variable {F : Type*} [Field F] {N k r : ℕ}

/-- The narrow-sense generator with roots indexed by the first `r` positive powers of `α`.
The product counts factors with multiplicity even when the powers repeat. -/
@[expose] noncomputable def generator (α : F) (r : ℕ) : F[X] :=
  Lagrange.nodal (Finset.range r) fun j => α ^ (1 + j)

theorem degree_generator (α : F) (r : ℕ) : (generator α r).degree = r := by
  rw [generator, Lagrange.degree_nodal, Finset.card_range]

theorem eval_generator (α : F) {j : ℕ} (hj : j < r) :
    eval (α ^ (1 + j)) (generator α r) = 0 :=
  Lagrange.eval_nodal_at_node (v := fun i => α ^ (1 + i)) (Finset.mem_range.mpr hj)

variable {α : F}

/-- Encode in transmission order with `r` parity symbols. When `k + r ≤ N`, the first
`N - (k + r)` positions are known zeros and the last `r` positions hold parity. -/
@[expose] noncomputable def encode (N : ℕ) (α : F) (r : ℕ) (m : Fin k → F) : Fin N → F :=
  encodeTransmission N (fun i : Fin r => (generator α r).coeff i) m

/-- The encoder gives the unique evaluation codeword with the prescribed prefix and message.
For positive length the evaluation points run through a full period in descending order.
An empty word imposes no condition on `α`. -/
theorem encode_eq_iff (hα : N = 0 ∨ orderOf α = N) (m : Fin k → F)
    (fits : k + r ≤ N) (c : Fin N → F) :
    encode N α r m = c ↔
      c ∈ reedSolomon (fun i : Fin N => α ^ i.rev.val) (N - r) ∧
      (∀ i : Fin N, i.val < N - (k + r) → c i = 0) ∧
      ∀ i : Fin k, c ⟨N - (k + r) + i.val, by omega⟩ = m i := by
  rcases hα with rfl | hN
  · have hz : c = 0 := Subsingleton.elim _ _
    refine iff_of_true (Subsingleton.elim _ _) ⟨hz.symm ▸ Submodule.zero_mem _, ?_, ?_⟩
    · exact fun i => Fin.elim0 i
    · intro i
      have := i.isLt
      omega
  exact encodeTransmission_eq_iff hN
    (show (generator α r).Monic from Lagrange.nodal_monic) (degree_generator _ _)
    (fun _ => eval_generator α) m fits c

/-- Every indicated syndrome vanishes, even when powers repeat or `α` is zero. -/
theorem syndromes_encode (α : F) (m : Fin k → F) (fits : k + r ≤ N) :
    ∀ j < r, ∑ i : Fin N, encode N α r m i * (α ^ i.rev.val) ^ (1 + j) = 0 := by
  intro j hj
  exact syndrome_eq_zero_of_mem_cyclicCodeOfGen (RingHom.id F) Fin.revPerm
    (α := α) (r := 1 + j) (by rw [eval₂_id]; exact eval_generator α hj)
    (encode_mem_cyclicCodeOfGen (show (generator α r).Monic from Lagrange.nodal_monic)
      (degree_generator _ _) (m ∘ Fin.rev) fits)

variable [DecidableEq F]

/-- The erasure count plus the two candidates' error counts outside those erasures
cannot fit within `r` for distinct messages. The known zero prefix can extend beyond
the period of `α`. -/
theorem eq_of_errors_and_erasures (hn : k + r ≤ orderOf α) (fits : k + r ≤ N)
    {a b : Fin k → F} {w : Fin N → F} {E : Finset (Fin N)}
    (budget : E.card + ((disagreementsOutside E w (encode N α r a)).card +
      (disagreementsOutside E w (encode N α r b)).card) ≤ r) : a = b := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Subsingleton.elim _ _
  let taps := fun i : Fin r => (generator α r).coeff i
  let reg := SystematicCyclic.encode (k := k) N taps
  have dist := minDist_range_encode (show (generator α r).Monic from Lagrange.nodal_monic)
    (degree_generator _ _) (b := 1) (fun _ => eval_generator α) hk fits hn
  have rev : hammingDist (encode N α r a) (encode N α r b) =
      hammingDist (reg (a ∘ Fin.rev)) (reg (b ∘ Fin.rev)) := by
    apply Finset.card_equiv Fin.revPerm
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  apply encodeTransmission_injective taps fits
  by_contra ne
  have diff : reg (a ∘ Fin.rev) ≠ reg (b ∘ Fin.rev) :=
    fun h => ne (congrArg (· ∘ Fin.rev) h)
  have bound := minDist_le_hammingDist (Set.mem_range_self (f := reg) (a ∘ Fin.rev))
    (Set.mem_range_self (f := reg) (b ∘ Fin.rev)) diff
  change minDist (Set.range reg) = _ at dist
  rw [dist, Nat.cast_le, ← rev] at bound
  exact (Nat.not_succ_le_self r)
    (bound.trans ((hammingDist_le_card_erasures_add E w _ _).trans budget))

/-- Forney correction followed by extraction of the systematic coordinates recovers
the message from at most `t` errors among the prefix, data and parity symbols. -/
theorem bmForneyDecode_message {t : ℕ} (hn : N ≤ orderOf α) (m : Fin k → F)
    (ht : 2 * t ≤ r) (fits : k + r ≤ N) {w : Fin N → F}
    (h : hammingDist w (encode N α r m) ≤ t) :
    bmForneyDecode (fun i : Fin N => α ^ i.rev.val) 1 t w ∘
      (fun i : Fin k => (⟨N - (k + r) + i.val, by omega⟩ : Fin N)) = m :=
  SystematicCyclic.bmForneyDecode_message
    (show (generator α r).Monic from Lagrange.nodal_monic) (degree_generator _ _)
    (b := 1) (fun _ => eval_generator α) ht m fits hn h

end Cslib.Code.SystematicReedSolomon
