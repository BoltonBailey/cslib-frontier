/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.CycleCover
public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Selector
public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle
public import CslibFrontier.Foundations.GroupTheory.Perm.InvariantSign
public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Vandermonde

/-!
# The Hamiltonian cycle polynomial as a spin sum

This file builds the spin sum of the manuscript of #8623 [Anonymous, Proposition 9]
[Anonymous2026MonotoneCNF] whose value is a nonzero multiple of the Hamiltonian cycle polynomial
`HC_n`, for the complete directed graph on `Fin n`.

The vertices are the bits of `Cslib.Circuits.IncidenceCNF.CycleCover` and selectors for each of
its equations. The omitted bit of arc `e` has unmarked weight `X_e`, so a chosen arc contributes
its variable. The blue bit has marked weight `-1`, and the edge between the blue bits of two arcs
with tails `u < v` has weight `-1` when their heads are in the opposite order. The selectors
restrict the sum to the solutions of the equations (`Cslib.Circuits.IncidenceCNF.prod_selector`),
which are the encodings of a permutation `σ` without fixed points and a `σ`-invariant set `B`
avoiding the root (`Cslib.Circuits.IncidenceCNF.CycleCover.isSolution_iff`). The weight of such an
encoding is `∏ i, X_{i, σ i}` times `(-1) ^ |B|` times the sign of `σ` on `B`, by the inversions
of the blue arcs (`Cslib.ForMathlib.Equiv.Perm.sign_eq_prod_inversions`). Summing over `B` keeps
exactly the permutations that are one cycle (`Cslib.ForMathlib.Equiv.Perm.sum_invariantWeight`),
which gives `HC_n`
(`Cslib.Circuits.IncidenceCNF.HC.hcSpinSum_eq`).

## Main definitions

* `Cslib.Circuits.IncidenceCNF.HC.bitIn`, `bitOut`, `pairEdge`, `pairWeight`, `crossWeight`:
  the weights of the spin sum.

## Main results

* `Cslib.Circuits.IncidenceCNF.HC.hcSpinSum_eq`: the spin sum is a multiple of `HC_n`.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Proposition 9][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.Circuits.IncidenceCNF

open MvPolynomial Finset CycleCover
open Cslib.ForMathlib.Equiv.Perm (sign_eq_prod_inversions invariantWeight sign_restrictTo
  sum_invariantWeight)

namespace HC

variable {n : ℕ} (K : Type*) [Field K]

/-- The variable of arc `e` in the generic matrix. -/
abbrev arcVar (e : Arc n) : Fin (n * n) := finProdFinEquiv e.val

/-- The marked weights of the bits: `-1` for blue, `1` otherwise. -/
@[expose] noncomputable def bitIn (a : Bit n) : MvPolynomial (Fin (n * n)) K :=
  if a.2 = 2 then -1 else 1

/-- The unmarked weights of the bits: `X_e` for the omitted bit of `e`, `1` otherwise. -/
@[expose] noncomputable def bitOut (a : Bit n) : MvPolynomial (Fin (n * n)) K :=
  if a.2 = 0 then X (arcVar a.1) else 1

/-- The pairs of arcs whose tails are increasing. -/
abbrev Pair (n : ℕ) := {p : Arc n × Arc n // p.1.val.1 < p.2.val.1}

/-- The edge between the blue bits of a pair of arcs. -/
@[expose] def pairEdge (p : Pair n) : Edge (Bit n) :=
  ⟨s((p.val.1, 2), (p.val.2, 2)), by
    simpa using fun h : p.val.1 = p.val.2 => (ne_of_lt p.property) (by rw [h])⟩

theorem pairEdge_injective : Function.Injective (pairEdge (n := n)) := by
  intro p q h
  have h' := congrArg Subtype.val h
  simp only [pairEdge, Sym2.eq_iff, Prod.mk.injEq, and_true] at h'
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext h1 h2)
  · exact absurd (h1 ▸ h2 ▸ q.property) (lt_asymm p.property)

/-- The weight of a pair of arcs: `-1` when the heads are in the opposite order. -/
@[expose] def pairWeight (p : Pair n) : K := if p.val.2.val.2 < p.val.1.val.2 then -1 else 1

/-- The largest range of an equation. -/
abbrev selRange (n : ℕ) : ℕ := 6 * n

/-- The selectors: one for each equation `q` and each value in `[-eqnRange n q, eqnRange n q]`, so
`7` for each arc and `12 n + 1` for each vertex equation. -/
abbrev Sel (n : ℕ) := Σ q : Eqn n, Fin (2 * eqnRange n q + 1)

/-- The marked weight of a selector. -/
@[expose] noncomputable def selIn (γ : K) (b : Sel n) : MvPolynomial (Fin (n * n)) K :=
  C (selectorIn (eqnRange n b.1) (target b.1) γ b.2)

/-- The unmarked weight of a selector. -/
@[expose] noncomputable def selOut (γ ρ : K) (b : Sel n) : MvPolynomial (Fin (n * n)) K :=
  C (selectorOut (eqnRange n b.1) (target b.1) γ ρ b.2)

/-- The weight `ρ ^ a` of the edge between a bit of coefficient `a` and a selector. -/
@[expose] noncomputable def crossWeight (r : Fin n) (ρ : K) (a : Bit n) (b : Sel n) :
    MvPolynomial (Fin (n * n)) K :=
  C (ρ ^ coef r b.1 a)

/-- The constant of the spin sum: the product of the constants of the selectors. -/
@[expose] noncomputable def hcConst (n : ℕ) (γ ρ : K) : K :=
  ∏ q : Eqn n, selectorConst (eqnRange n q) (target q) γ ρ

variable {K}

private theorem zpow_sum_eq_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) {ρ : K} (hρ : ρ ≠ 0) :
    ρ ^ (∑ i ∈ s, f i) = ∏ i ∈ s, ρ ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, zpow_add₀ hρ, ih]

/-- The cross weights to a selector multiply to `ρ` to the power of its form. -/
theorem prod_crossWeight (r : Fin n) {ρ : K} (hρ : ρ ≠ 0) (x : Bit n → Bool) (b : Sel n) :
    (∏ a, if x a then crossWeight K r ρ a b else 1) = C (ρ ^ form r b.1 x) := by
  rw [form, zpow_sum_eq_prod _ _ hρ, map_prod]
  refine prod_congr rfl fun a _ => ?_
  by_cases hx : x a <;> simp [crossWeight, hx]

/-- **The selectors keep the solutions.** The product over the selectors is `hcConst` at a
solution of the equations and zero elsewhere. -/
theorem prod_sel (r : Fin n) {γ ρ : K} (hρ : ρ ≠ 0) (x : Bit n → Bool) :
    (∏ b : Sel n, (selOut K γ ρ b + selIn K γ b * ∏ a, if x a then crossWeight K r ρ a b else 1)) =
      C (if IsSolution r x then hcConst K n γ ρ else 0) := by
  classical
  simp_rw [prod_crossWeight r hρ x, selOut, selIn, ← map_mul, ← map_add, ← map_prod]
  congr 1
  rw [Fintype.prod_sigma]
  simp_rw [prod_selector _ γ ρ (abs_form_le r _ x)]
  by_cases h : IsSolution r x
  · rw [ite_eq_left h, hcConst]
    exact prod_congr rfl fun q _ => ite_eq_left (h q)
  · rw [ite_eq_right h]
    obtain ⟨q, hq⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ q) (ite_eq_right hq)

/-- The arc `(i, σ i)` of a permutation without fixed points. -/
abbrev permArc (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i) (i : Fin n) : Arc n :=
  ⟨(i, σ i), (hσ i).symm⟩

/-- **The bit weights at an encoding**: the variables of the chosen arcs, and `-1` for each blue
one. -/
theorem prod_bit_enc (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i) (B : Finset (Fin n)) :
    (∏ a, if enc σ B a then bitIn K a else bitOut K a) =
      (∏ i, X (finProdFinEquiv (i, σ i))) * (-1) ^ B.card := by
  classical
  set g : Arc n → MvPolynomial (Fin (n * n)) K := fun e =>
    if σ e.val.1 = e.val.2 then X (arcVar e) * (if e.val.1 ∈ B then -1 else 1) else 1
  have hg (e : Arc n) : ((if enc σ B (e, 0) then bitIn K (e, 0) else bitOut K (e, 0)) *
      (if enc σ B (e, 1) then bitIn K (e, 1) else bitOut K (e, 1))) *
        (if enc σ B (e, 2) then bitIn K (e, 2) else bitOut K (e, 2)) = g e := by
    by_cases h : σ e.val.1 = e.val.2 <;> by_cases hB : e.val.1 ∈ B <;>
      simp [enc, bitIn, bitOut, h, hB, g]
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three]
  simp_rw [hg]
  rw [← Fintype.prod_of_injective (permArc σ hσ) (fun i j h => congrArg (·.val.1) h)
    (fun i => X (finProdFinEquiv (i, σ i)) * (if i ∈ B then -1 else 1)) g
    (fun e he => ?_) fun i => by simp [g, permArc]]
  · rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
  · have : ¬σ e.val.1 = e.val.2 := fun h =>
      he ⟨e.val.1, Subtype.ext (Prod.ext rfl h)⟩
    simp [g, this]

/-- **The pair weights at an encoding** are the sign of `σ` on `B`, by its inversions. -/
theorem prod_pair_enc (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i) (B : Finset (Fin n))
    (hB : ∀ a, σ a ∈ B ↔ a ∈ B) :
    (∏ p, if Inside (enc σ B) (pairEdge p) then
        (C (pairWeight K p) : MvPolynomial (Fin (n * n)) K) else 1) =
      C ((Equiv.Perm.sign (σ.subtypePerm hB) : ℤ) : K) := by
  classical
  have hin (p : Pair n) : Inside (enc σ B) (pairEdge p) ↔
      (σ p.val.1.val.1 = p.val.1.val.2 ∧ p.val.1.val.1 ∈ B) ∧
        (σ p.val.2.val.1 = p.val.2.val.2 ∧ p.val.2.val.1 ∈ B) := by
    simp only [pairEdge, Inside, Sym2.mem_iff]
    constructor
    · intro h
      exact ⟨by simpa [enc] using h _ (.inl rfl), by simpa [enc] using h _ (.inr rfl)⟩
    · rintro ⟨h1, h2⟩ c (rfl | rfl) <;> simp [enc, h1, h2]
  rw [sign_eq_prod_inversions, Int.cast_prod, map_prod]
  rw [show (∏ p, if Inside (enc σ B) (pairEdge p) then
      (C (pairWeight K p) : MvPolynomial (Fin (n * n)) K) else 1) =
      ∏ p : Pair n, if (σ p.val.1.val.1 = p.val.1.val.2 ∧ p.val.1.val.1 ∈ B) ∧
        (σ p.val.2.val.1 = p.val.2.val.2 ∧ p.val.2.val.1 ∈ B) then C (pairWeight K p) else 1 from
    prod_congr rfl fun p _ => by congr 1; exact propext (hin p)]
  rw [prod_ite, prod_const_one, mul_one]
  refine prod_bij' (fun p hp => (⟨p.val.1.val.1, ((mem_filter.mp hp).2).1.2⟩,
      ⟨p.val.2.val.1, ((mem_filter.mp hp).2).2.2⟩))
    (fun q hq => ⟨(permArc σ hσ q.1, permArc σ hσ q.2), (mem_filter.mp hq).2⟩)
    (fun p hp => ?_) (fun q hq => ?_) (fun p hp => ?_) (fun q hq => ?_) (fun p hp => ?_)
  · simp only [mem_filter, mem_univ, true_and]
    exact p.property
  · simp [permArc, q.1.property, q.2.property]
  · have h := (mem_filter.mp hp).2
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl h.1.1))
      (Subtype.ext (Prod.ext rfl h.2.1)))
  · rfl
  · have h := (mem_filter.mp hp).2
    simp only [pairWeight, Equiv.Perm.subtypePerm_apply, Subtype.mk_lt_mk, h.1.1, h.2.1]
    split_ifs <;> simp

/-- **The Hamiltonian cycle polynomial as a spin sum.** For `n ≥ 2`, a root `r` and `ρ ≠ 0`, the
spin sum on the bits and selectors is `hcConst` times `HC_n`. -/
theorem hcSpinSum_eq (hn : 2 ≤ n) (r : Fin n) (γ : K) {ρ : K} (hρ : ρ ≠ 0) :
    spinSum (Sum.elim (bitIn K) (selIn K γ)) (Sum.elim (bitOut K) (selOut K γ ρ))
        (splitEdge pairEdge)
        (Sum.elim (fun p => C (pairWeight K p)) fun q => crossWeight K r ρ q.1 q.2) =
      C (hcConst K n γ ρ) * (Arithmetic.genericMatrix K n).hamiltonianCycleSum := by
  refine (spinSum_sum _ _ _ _ pairEdge _ (crossWeight K r ρ)).trans ?_
  classical
  simp_rw [prod_sel r hρ]
  set G : (Bit n → Bool) → MvPolynomial (Fin (n * n)) K := fun x =>
    (∏ a, if x a then bitIn K a else bitOut K a) *
      ∏ p, if Inside x (pairEdge p) then C (pairWeight K p) else 1
  have hsum : ∀ x : Bit n → Bool, G x * C (if IsSolution r x then hcConst K n γ ρ else 0) =
      if IsSolution r x then C (hcConst K n γ ρ) * G x else 0 := fun x => by
    split_ifs <;> simp [mul_comm]
  rw [Fintype.sum_congr _ _ hsum, ← sum_filter, ← mul_sum]
  congr 1
  -- Reindex the solutions by the colored cycle covers.
  set adm : Finset (Equiv.Perm (Fin n) × Finset (Fin n)) := univ.filter fun p =>
    (∀ i, p.1 i ≠ i) ∧ (∀ a, p.1 a ∈ p.2 ↔ a ∈ p.2) ∧ r ∉ p.2
  rw [← sum_bij (s := adm) (fun p _ => enc p.1 p.2)
    (fun p hp => mem_filter.mpr ⟨mem_univ _, (isSolution_iff r _).mpr
      ⟨p.1, p.2, (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2.1, (mem_filter.mp hp).2.2.2, rfl⟩⟩)
    (fun p hp p' _ h => by
      obtain ⟨h1, h2⟩ := enc_injective (mem_filter.mp hp).2.1 h
      exact Prod.ext h1 h2)
    (fun x hx => by
      obtain ⟨σ, B, h1, h2, h3, rfl⟩ := (isSolution_iff r x).mp (mem_filter.mp hx).2
      exact ⟨(σ, B), mem_filter.mpr ⟨mem_univ _, h1, h2, h3⟩, rfl⟩)
    (fun p _ => rfl)]
  -- The weight of a colored cycle cover.
  have hG : ∀ p ∈ adm, G (enc p.1 p.2) =
      (∏ i, X (finProdFinEquiv (i, p.1 i))) * C ((invariantWeight p.1 p.2 : ℤ) : K) := by
    rintro ⟨σ, B⟩ hp
    obtain ⟨-, hσ, hB, -⟩ := mem_filter.mp hp
    simp only [G, prod_bit_enc σ hσ B, prod_pair_enc σ hσ B hB, invariantWeight,
      dite_eq_left hB, sign_restrictTo]
    push_cast
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  rw [sum_congr rfl hG, sum_filter, Fintype.sum_prod_type]
  -- Sum over the invariant sets.
  have hB (σ : Equiv.Perm (Fin n)) : (∑ B : Finset (Fin n), if (∀ i, σ i ≠ i) ∧
      (∀ a, σ a ∈ B ↔ a ∈ B) ∧ r ∉ B then (∏ i, X (finProdFinEquiv (i, σ i))) *
        C ((invariantWeight σ B : ℤ) : K) else 0) =
      if σ.IsCycleOn Set.univ then ∏ i, X (finProdFinEquiv (i, σ i)) else 0 := by
    by_cases hσ : ∀ i, σ i ≠ i
    · have hw : ∀ B : Finset (Fin n), (if (∀ i, σ i ≠ i) ∧ (∀ a, σ a ∈ B ↔ a ∈ B) ∧ r ∉ B then
          (∏ i, X (finProdFinEquiv (i, σ i))) * C ((invariantWeight σ B : ℤ) : K)
          else 0) = (∏ i, X (finProdFinEquiv (i, σ i))) *
            C (((if r ∉ B then invariantWeight σ B else 0 : ℤ)) : K) := fun B => by
        by_cases hinv : ∀ a, σ a ∈ B ↔ a ∈ B <;> by_cases hr : r ∉ B <;>
          simp [hσ, hinv, hr, invariantWeight]
      simp_rw [hw, ← mul_sum, ← map_sum, ← Int.cast_sum, ← sum_filter,
        sum_invariantWeight σ hσ r]
      split_ifs <;> simp
    · have hcyc : ¬σ.IsCycleOn Set.univ := fun h => hσ fun i =>
        h.apply_ne (Set.nontrivial_univ_iff.mpr (Fin.nontrivial_iff_two_le.mpr hn)) (Set.mem_univ i)
      simp [hσ, hcyc]
  simp_rw [hB, Matrix.hamiltonianCycleSum, Arithmetic.genericMatrix, Matrix.of_apply]
  rw [sum_filter]

/-! ### Realization by the incidence-graph 2-CNF -/

/-- The vertices realizing `HC_n`: a pin, the bits and the selectors. -/
abbrev HCV (n : ℕ) := Option (Bit n ⊕ Sel n)

variable (K) in
/-- The marked weight of a vertex, in `K`. -/
@[expose] noncomputable def inVal (γ : K) : Bit n ⊕ Sel n → K :=
  Sum.elim (fun a => if a.2 = 2 then -1 else 1) fun b =>
    selectorIn (eqnRange n b.1) (target b.1) γ b.2

variable (K) in
/-- The weight of an edge of the realization, in `K`. -/
@[expose] noncomputable def edgeVal (r : Fin n) (ρ : K) : Pair n ⊕ (Bit n × Sel n) → K :=
  Sum.elim (pairWeight K) fun ⟨a, b⟩ => ρ ^ coef r b.1 a

variable [DecidableEq K]

/-- The rescaling of a vertex: `γ / α` for a marked weight `α ≠ 0`, and `1` otherwise. -/
@[expose] noncomputable def scale (γ : K) (v : Bit n ⊕ Sel n) : K :=
  if inVal K γ v = 0 then 1 else γ / inVal K γ v

/-- The unmarked weights of the vertices. -/
@[expose] noncomputable def outW (γ ρ : K) : Bit n ⊕ Sel n → MvPolynomial (Fin (n * n)) K :=
  Sum.elim (bitOut K) (selOut K γ ρ)

/-- The point of `P` realizing the spin sum of `HC_n`. -/
@[expose] noncomputable def hcPoint (r : Fin n) (γ ρ : K) :
    Var (HCV n) → MvPolynomial (Fin (n * n)) K :=
  spinPoint (fun v => if inVal K γ v = 0 then 0 else C γ)
    (fun v => if inVal K γ v = 0 then outW γ ρ v else outW γ ρ v * C (γ / ((1 - γ) * inVal K γ v)))
    (splitEdge pairEdge) fun p => C (edgeVal K r ρ p)⁻¹

/-- The constant of the realization. -/
@[expose] noncomputable def hcRealConst (r : Fin n) (γ ρ : K) : K :=
  (∏ p, (edgeVal K r ρ p)⁻¹) * (∏ v : Bit n ⊕ Sel n, scale γ v) * hcConst K n γ ρ

omit [DecidableEq K] in
/-- Every edge weight of the realization is nonzero. -/
theorem edgeVal_ne_zero (r : Fin n) {ρ : K} (hρ : ρ ≠ 0) (p : Pair n ⊕ (Bit n × Sel n)) :
    edgeVal K r ρ p ≠ 0 := by
  rcases p with p | ⟨a, b⟩
  · simp only [edgeVal, Sum.elim_inl, pairWeight]; split_ifs <;> norm_num
  · exact zpow_ne_zero _ hρ

/-- **`HC_n` from the incidence-graph 2-CNF.** At `hcPoint`, `P` on `HCV n` is `hcRealConst` times
the Hamiltonian cycle polynomial, for `n ≥ 2`, `γ ∉ {0, 1}` and `ρ ≠ 0`. -/
theorem eval_P_hcPoint (hn : 2 ≤ n) (r : Fin n) {γ ρ : K} (hγ1 : γ ≠ 1) (hρ : ρ ≠ 0) :
    eval (hcPoint r γ ρ) (P (HCV n) (MvPolynomial (Fin (n * n)) K)) =
      C (hcRealConst r γ ρ) * (Arithmetic.genericMatrix K n).hamiltonianCycleSum := by
  have hw : ∀ p, C (edgeVal K r ρ p)⁻¹ *
      Sum.elim (fun p => C (pairWeight K p)) (fun q => crossWeight K r ρ q.1 q.2) p = 1 := by
    intro p
    rw [show Sum.elim (fun p => C (pairWeight K p)) (fun q => crossWeight K r ρ q.1 q.2) p =
      C (edgeVal K r ρ p) by rcases p with p | ⟨a, b⟩ <;> rfl, ← map_mul,
      inv_mul_cancel₀ (edgeVal_ne_zero r hρ p), map_one]
  rw [hcPoint, eval_P_spinPoint _ _ (splitEdge_injective pairEdge_injective) _ _ hw]
  have hin : (fun v => if inVal K γ v = 0 then (0 : MvPolynomial (Fin (n * n)) K) else C γ) =
      fun v => C (scale γ v) * Sum.elim (bitIn K) (selIn K γ) v := by
    funext v
    have hα : Sum.elim (bitIn K) (selIn K γ) v = C (inVal K γ v) := by
      rcases v with ⟨e, i⟩ | b
      · simp only [Sum.elim_inl, bitIn, inVal]; split_ifs <;> simp
      · rfl
    rw [hα, ← map_mul, scale]
    split_ifs with h
    · simp [h]
    · rw [div_mul_cancel₀ _ h]
  have hout : (fun v => (1 - (if inVal K γ v = 0 then (0 : MvPolynomial (Fin (n * n)) K)
      else C γ)) *
      (if inVal K γ v = 0 then outW γ ρ v else outW γ ρ v * C (γ / ((1 - γ) * inVal K γ v)))) =
      fun v => C (scale γ v) * Sum.elim (bitOut K) (selOut K γ ρ) v := by
    funext v
    simp only [scale, outW]
    split_ifs with h
    · simp
    · have h1 : (1 : K) - γ ≠ 0 := sub_ne_zero.mpr hγ1.symm
      rw [← C_1, ← map_sub, mul_comm (Sum.elim _ _ v), ← mul_assoc, ← map_mul]
      congr 2
      field_simp
  rw [hin, hout, spinSum_smul, hcSpinSum_eq hn r γ hρ, hcRealConst, map_mul, map_mul, map_prod,
    map_prod]
  ring

/-- Every value of the realizing point is affine. -/
theorem isAffine_hcPoint (r : Fin n) (γ ρ : K) (y : Var (HCV n)) :
    Arithmetic.IsAffine (hcPoint r γ ρ y) := by
  have hout (v : Bit n ⊕ Sel n) (k : K) : Arithmetic.IsAffine (outW γ ρ v * C k) := by
    rcases v with ⟨e, i⟩ | b
    · simp only [outW, Sum.elim_inl, bitOut]
      split_ifs
      · exact .inr ⟨arcVar e, k, 0, by simp [mul_comm]⟩
      · exact .inl ⟨k, by simp⟩
    · exact .inl ⟨selectorOut (eqnRange n b.1) (target b.1) γ ρ b.2 * k, by
        simp only [outW, Sum.elim_inr, selOut, map_mul]⟩
  rcases y with (_ | v) | f
  · exact .inl ⟨1, by simp [hcPoint, spinPoint]⟩
  · simp only [hcPoint, spinPoint]
    split_ifs
    · exact .inl ⟨0, by simp⟩
    · exact .inl ⟨γ, rfl⟩
  · simp only [hcPoint, spinPoint]
    by_cases h : ∃ q, spinEdge (splitEdge pairEdge) q = f
    · obtain ⟨q, rfl⟩ := h
      rw [(spinEdge_injective (splitEdge_injective pairEdge_injective)).extend_apply]
      rcases q with p | v
      · exact .inl ⟨_, rfl⟩
      · simp only [Sum.elim_inr]
        split_ifs
        · simpa using hout v 1
        · exact hout v _
    · rw [Function.extend_apply' _ _ _ h]
      exact .inl ⟨1, by simp⟩

/-- The constant of the realization is nonzero. -/
theorem hcRealConst_ne_zero (r : Fin n) {γ ρ : K} (hγ : γ ≠ 0) (hρ : ρ ≠ 0)
    (hpow : ∀ i j : ℤ, |i| ≤ selRange n → |j| ≤ selRange n → ρ ^ i = ρ ^ j → i = j)
    (hn : 1 ≤ n) : hcRealConst r γ ρ ≠ 0 := by
  have hle (q : Eqn n) : (eqnRange n q : ℤ) ≤ selRange n := by
    have : eqnRange n q ≤ selRange n := by
      rcases q with e | q <;> simp only [eqnRange, selRange] <;> omega
    exact_mod_cast this
  refine mul_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr fun p _ =>
    inv_ne_zero (edgeVal_ne_zero r hρ p)) (prod_ne_zero_iff.mpr fun v _ => ?_))
    (prod_ne_zero_iff.mpr fun q _ => selectorConst_ne_zero _ hγ (fun i j hi hj =>
      hpow i j (hi.trans (hle q)) (hj.trans (hle q))) ?_)
  · simp only [scale]
    split_ifs with h
    · exact one_ne_zero
    · exact div_ne_zero hγ h
  · have h1 : 1 ≤ eqnRange n q := by rcases q with e | q <;> simp only [eqnRange] <;> omega
    have hR : (1 : ℤ) ≤ eqnRange n q := by exact_mod_cast h1
    rcases q with e | v | v | v | - <;> simp only [target, abs_one, abs_zero] <;>
      first | exact hR | exact Int.natCast_nonneg _

/-- **`HC_n` is an affine projection of the incidence-graph 2-CNF** on `HCV n`, up to a nonzero
constant. -/
theorem isAffineProjection_hc (hn : 2 ≤ n) (r : Fin n) {γ ρ : K} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1)
    (hρ : ρ ≠ 0)
    (hpow : ∀ i j : ℤ, |i| ≤ selRange n → |j| ≤ selRange n → ρ ^ i = ρ ^ j → i = j) :
    hcRealConst r γ ρ ≠ 0 ∧ Arithmetic.IsAffineProjection
      (C (hcRealConst r γ ρ) * (Arithmetic.genericMatrix K n).hamiltonianCycleSum)
        (P (HCV n) K) := by
  refine ⟨hcRealConst_ne_zero r hγ0 hρ hpow (by omega), hcPoint r γ ρ, isAffine_hcPoint r γ ρ, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map, map_P, eval_P_hcPoint hn r hγ1 hρ]

end HC

/-- An infinite field has scalars for the selectors of every range `R`: `γ ∉ {0, 1}` and `ρ` with
distinct powers `ρ ^ i`, `-R ≤ i ≤ R`. -/
theorem exists_selector_scalars_int (K : Type*) [Field K] [Infinite K] (R : ℕ) :
    ∃ γ ρ : K, γ ≠ 0 ∧ γ ≠ 1 ∧ ρ ≠ 0 ∧
      ∀ i j : ℤ, |i| ≤ R → |j| ≤ R → ρ ^ i = ρ ^ j → i = j := by
  obtain ⟨γ, ρ, hγ0, hγ1, hρ0, hρ⟩ := exists_selector_scalars K (2 * R)
  refine ⟨γ, ρ, hγ0, hγ1, hρ0, fun i j hi hj h => ?_⟩
  rw [abs_le] at hi hj
  have h' : ρ ^ (i + R).toNat = ρ ^ (j + R).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega), zpow_add₀ hρ0, zpow_add₀ hρ0, h]
  have := hρ _ _ (by omega) (by omega) h'
  omega

/-- **A circuit for the incidence-graph 2-CNF gives one for `HC_n`.** Over an infinite field, a
circuit with `s` nodes for `P` on a vertex set containing `HCV n` gives one with at most `25 s + 2`
nodes for the Hamiltonian cycle polynomial, for `n ≥ 2`. -/
theorem computedWithin_hc_of_P {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 2 ≤ n)
    {W : Type*} [Fintype W] [DecidableEq W] (g : HC.HCV n ↪ W) {s : ℕ}
    (h : Arithmetic.ComputedWithin (P W K) s) :
    Arithmetic.ComputedWithin ((Arithmetic.hcFamily K).poly n) (25 * s + 2) := by
  classical
  obtain ⟨γ, ρ, hγ0, hγ1, hρ0, hpow⟩ := exists_selector_scalars_int K (HC.selRange n)
  set r : Fin n := ⟨0, by omega⟩
  obtain ⟨hc, hproj⟩ := HC.isAffineProjection_hc hn r hγ0 hγ1 hρ0 hpow
  have h1 := ((computedWithin_P_of_embedding g h).of_isAffineProjection hproj)
  have h2 := (Arithmetic.computedWithin_C (σ := Fin (n * n)) (HC.hcRealConst r γ ρ)⁻¹).mul h1
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h2
  exact h2.mono (by omega)

end Cslib.Circuits.IncidenceCNF
