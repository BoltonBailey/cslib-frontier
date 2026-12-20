/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import Mathlib.Computability.NFA
public import CslibFrontier.Computability.Automata.Weighted.PowerSeries
public import CslibFrontier.Computability.Automata.Weighted.Rep

/-!
# Matrix representation of NFA

Yu [Yu1997, §2.2, Theorem 2.5] represents an NFA with a set `S` of start states (an NNFA;
Mathlib's `NFA`) by the Boolean transition matrices `h(a)` with entry `(i, j)` equal to `1` iff
`j ∈ δ(i, a)`, extended to words by `h(λ) = I` and `h(w a) = h(w) h(a)`, the start vector `π`
and the final vector `ξ`. Then `w ∈ L(A)` iff `π h(w) ξ = 1` over the Boolean semiring.

We package `(π, h, ξ)` as a linear representation `Cslib.Automata.Weighted.Rep` over the
Boolean semiring `Cslib.Automata.Weighted.BoolSemiring`, so the realized series is
`Rep.series`.

## Main definitions

* `Cslib.ForMathlib.NFA.toRep M`: the linear representation `(π, h, ξ)` of `M` over the Boolean
  semiring.

## Main results

* `Cslib.ForMathlib.NFA.toRep_tail_eq_one_iff`: the weight `(h(w) ξ)_i` is `1` iff some accepting
  state is reachable from `i` on `w`.
* `Cslib.ForMathlib.NFA.mem_accepts_iff_series`: `w ∈ L(A)` iff the series of `toRep M` is `1` at
  `w`.
* `Cslib.ForMathlib.NFA.mem_accepts_iff_matrix` [Yu1997, §2.2, Theorem 2.5]: `w ∈ L(A)` iff
  `π h(w) ξ = 1`.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §2.2][Yu1997]
-/

public section

open Matrix Cslib.Automata.Weighted

namespace Cslib.ForMathlib.NFA

variable {α : Type*} {σ : Type*} (M : NFA α σ)

open Classical in
/-- The linear representation `(π, h, ξ)` of `M` over the Boolean semiring [Yu1997, §2.2]:
`π_i = 1` iff `i` is a start state, `h(a)_{ij} = 1` iff `j ∈ δ(i, a)`, and `ξ_i = 1` iff `i` is
final. -/
@[expose] noncomputable def toRep : Rep BoolSemiring α σ where
  lam i := if i ∈ M.start then 1 else 0
  mu a i j := if j ∈ M.step i a then 1 else 0
  gam i := if i ∈ M.accept then 1 else 0

private theorem ite_eq_one_iff {p : Prop} [Decidable p] :
    (if p then (1 : BoolSemiring) else 0) = 1 ↔ p := by
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e BoolSemiring.zero_ne_one, fun e => absurd e h⟩

private theorem lam_eq_one {i : σ} : (toRep M).lam i = 1 ↔ i ∈ M.start := by
  classical exact ite_eq_one_iff

private theorem mu_eq_one {a : α} {i j : σ} : (toRep M).mu a i j = 1 ↔ j ∈ M.step i a := by
  classical exact ite_eq_one_iff

private theorem gam_eq_one {i : σ} : (toRep M).gam i = 1 ↔ i ∈ M.accept := by
  classical exact ite_eq_one_iff

variable [Fintype σ]

/-- The weight `(h(w) ξ)_i` is `1` iff some accepting state is reachable from `i` on `w`. -/
theorem toRep_tail_eq_one_iff (w : List α) (i : σ) :
    (toRep M).tail w i = 1 ↔ ∃ j ∈ M.evalFrom {i} w, j ∈ M.accept := by
  induction w generalizing i with
  | nil => simp [Rep.tail, gam_eq_one]
  | cons a w ih =>
    rw [Rep.tail, mulVec, dotProduct, BoolSemiring.sum_eq_one_iff, NFA.evalFrom_cons,
      NFA.evalFrom_eq_biUnion_singleton]
    simp only [Finset.mem_univ, true_and, BoolSemiring.mul_eq_one_iff, ih, mu_eq_one,
      NFA.stepSet, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
    aesop

/-- `w ∈ L(A)` iff the series realized by `toRep M` is `1` at `w`. -/
theorem mem_accepts_iff_series (w : List α) : w ∈ M.accepts ↔ (toRep M).series w = 1 := by
  rw [Rep.series, dotProduct, BoolSemiring.sum_eq_one_iff, NFA.mem_accepts,
    NFA.evalFrom_eq_biUnion_singleton]
  simp only [Finset.mem_univ, true_and, BoolSemiring.mul_eq_one_iff, toRep_tail_eq_one_iff,
    lam_eq_one, Set.mem_iUnion, exists_prop]
  aesop

/-- **Matrix representation** [Yu1997, §2.2, Theorem 2.5]: over the Boolean semiring,
`w ∈ L(A)` iff `π h(w) ξ = 1`, where `h(w) = h(a₁) ⋯ h(aₙ)`. -/
theorem mem_accepts_iff_matrix [DecidableEq σ] (w : List α) :
    w ∈ M.accepts ↔ (toRep M).lam ⬝ᵥ ((w.map (toRep M).mu).prod *ᵥ (toRep M).gam) = 1 := by
  rw [mem_accepts_iff_series, Rep.series, ← List.append_nil w, Rep.tail_append, List.append_nil]
  rfl

end Cslib.ForMathlib.NFA

end
