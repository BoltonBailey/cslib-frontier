/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Positivstellensatz refutations with inequalities

A **Positivstellensatz refutation** of the inequality constraints `f ≥ 0`, `f ∈ I`, and the
equations `g = 0`, `g ∈ E`, over an ordered commutative ring `R` is an identity

`∑ⱼ hⱼ gⱼ + ∑ₖ cₖ sₖ ² ∏_{f ∈ Sₖ} f = -1`

with `gⱼ ∈ E`, finite sets `Sₖ ⊆ I` and weights `cₖ ≥ 0`. No common solution of the constraints
can exist, since the left-hand side is nonnegative there
(`Psatz.RefutableInDegree.not_exists_eval`). Degree is counted per summand: a refutation has
**degree at most `d`** (`Psatz.Refutation I E d`) when every `hⱼ gⱼ` has total degree at most `d`
and every summand has formal degree `2 deg sₖ + ∑_{f ∈ Sₖ} deg f` at most `d`
(`Psatz.Summand.degree`). The formal degree bounds the total degree
(`Psatz.Summand.totalDegree_toPoly_le`), and over a domain it is the total degree of every nonzero
summand (`Psatz.Summand.totalDegree_toPoly`).

This is the degree-`d` sum-of-squares refutation of [Barak and Steurer, lecture "The sos
algorithm over general domains", Definition 1 and the remark after Theorem 2][BarakSteurer2016],
with each sum of squares `p_S` written as a sum of weighted squares, and with equations added. That
definition has inequalities only. Writing `g = 0` there as the pair `g ≥ 0`, `-g ≥ 0`, every
summand that contains one of the two is a multiple `h g` of degree at most `d`, an equation term
here. Equation terms allow a multiplier `h` of any sign, as in `SOS.Refutation`, and a
sum-of-squares refutation of equations is the case without inequality factors
(`SOS.RefutableInDegree.psatz`, `Psatz.refutableInDegree_empty_iff`). The degree bound of Barak
and Steurer is on the total degree of `p_S ∏_{f ∈ S} f`. The formal degree here is at least that,
and the two agree on nonzero summands over a domain.

The dual objects are **pseudo-expectations** (`Psatz.PseudoExpectation I E d`): linear maps `Ẽ`
with `Ẽ 1 = 1`, `Ẽ (s ^ 2 ∏_{f ∈ S} f) ≥ 0` for finite `S ⊆ I` of formal degree at most `d`,
and `Ẽ (q g) = 0` for `g ∈ E` whenever `deg (q g) ≤ d`. This is the formal expectation of a
degree-`d` pseudo-distribution that satisfies the constraints [Barak and Steurer, lecture "The sos
algorithm over general domains", Definitions 5 and 7 with `ℓ = 0`][BarakSteurer2016], given
directly as a linear functional. Applying `Ẽ` to a refutation gives `0 + (nonnegative) = -1`, so
**a degree-`d` pseudo-expectation rules out degree-`d` refutations**
(`Psatz.PseudoExpectation.not_refutableInDegree`). This is the easy direction of the duality
[Barak and Steurer, lecture "The sos algorithm over general domains", Theorem 8, case
`f = -1`][BarakSteurer2016]. Evaluation at a point that satisfies the inequalities and makes the
equations vanish is a pseudo-expectation (`Psatz.PseudoExpectation.ofEval`). The converse direction
over `ℝ` (general-domain closure duality in finitely many variables, and order-unit / Archimedean
duality over arbitrary variable sets) is formalized in
`CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Duality`, built around the degree-`d`
Positivstellensatz cone (`Psatz.cone`).

## Main definitions

* `Cslib.Logic.PL.SOS.Psatz.Summand`: a summand `c · s ^ 2 · ∏_{f ∈ S} f`.
* `Cslib.Logic.PL.SOS.Psatz.eqIdeal`: additive subgroup of degree-`≤ d` equation-ideal
  combinations from `E`.
* `Cslib.Logic.PL.SOS.Psatz.Refutation`: Positivstellensatz refutations of degree at most `d`.
* `Cslib.Logic.PL.SOS.Psatz.RefutableInDegree`: a refutation of degree at most `d` exists.
* `Cslib.Logic.PL.SOS.Psatz.cone`: the degree-`≤ d` Positivstellensatz cone.
* `Cslib.Logic.PL.SOS.Psatz.PseudoExpectation`: pseudo-expectations of degree `d`.
* `Cslib.Logic.PL.SOS.Psatz.booleanAxioms`, `Cslib.Logic.PL.SOS.Psatz.boxIneqs`: the Boolean
  axioms `xᵥ ² - xᵥ = 0` and `0/1` box inequalities `xᵥ ≥ 0`, `1 - xᵥ ≥ 0`.

## Main results

* `Cslib.Logic.PL.SOS.Psatz.PseudoExpectation.nonneg_of_mem_cone`,
  `Cslib.Logic.PL.SOS.Psatz.PseudoExpectation.not_refutableInDegree`: a degree-`d`
  pseudo-expectation is nonnegative on `cone I E d` and rules out refutations of degree at most `d`.
* `Cslib.Logic.PL.SOS.Psatz.RefutableInDegree.not_exists_eval`: soundness.
* `Cslib.Logic.PL.SOS.Psatz.RefutableInDegree.of_sum`: building refutations from finite
  families.
* `Cslib.Logic.PL.SOS.RefutableInDegree.psatz`,
  `Cslib.Logic.PL.SOS.Psatz.refutableInDegree_empty_iff`: sum-of-squares refutations of equations
  are the refutations without inequality factors.
* `Cslib.Logic.PL.SOS.Psatz.eq_zero_of_totalDegree_mul_le_one`: every multiple of a Boolean axiom
  of total degree at most `1` is zero.

## References

* [B. Barak, D. Steurer, *Proofs, beliefs, and algorithms through the lens of sum-of-squares*,
  lecture notes][BarakSteurer2016]
-/

public section

namespace Cslib.Logic.PL.SOS.Psatz

open MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- One **summand** `c · s ^ 2 · ∏_{f ∈ S} f` of a Positivstellensatz refutation: a finite set `S`
of inequality constraints, a weight `c` and a polynomial `s`. -/
structure Summand (σ R : Type*) [CommRing R] where
  /-- The set `S` of inequality constraints multiplied together. -/
  factors : Finset (MvPolynomial σ R)
  /-- The weight `c`, nonnegative in a refutation. -/
  weight : R
  /-- The polynomial `s` that is squared. -/
  base : MvPolynomial σ R

namespace Summand

/-- The polynomial `c · s ^ 2 · ∏_{f ∈ S} f` of a summand. -/
noncomputable def toPoly (t : Summand σ R) : MvPolynomial σ R :=
  C t.weight * t.base ^ 2 * ∏ f ∈ t.factors, f

theorem toPoly_def (t : Summand σ R) :
    t.toPoly = C t.weight * t.base ^ 2 * ∏ f ∈ t.factors, f := by
  rw [toPoly]

/-- The formal degree `2 deg s + ∑_{f ∈ S} deg f` of a summand. -/
def degree (t : Summand σ R) : ℕ :=
  2 * t.base.totalDegree + ∑ f ∈ t.factors, f.totalDegree

theorem degree_def (t : Summand σ R) :
    t.degree = 2 * t.base.totalDegree + ∑ f ∈ t.factors, f.totalDegree := by
  rw [degree]

/-- The formal degree of a summand bounds the total degree of its polynomial. -/
theorem totalDegree_toPoly_le (t : Summand σ R) : t.toPoly.totalDegree ≤ t.degree := by
  total_degree [toPoly, degree]

/-- Over a domain, the formal degree of a summand with nonzero weight, base and factors is the total
degree of its polynomial. -/
theorem totalDegree_toPoly [IsDomain R] (t : Summand σ R) (hc : t.weight ≠ 0) (hs : t.base ≠ 0)
    (hS : (0 : MvPolynomial σ R) ∉ t.factors) : t.toPoly.totalDegree = t.degree := by
  classical
  rcases t with ⟨S, c, s⟩
  induction S using Finset.induction_on with
  | empty => simp [toPoly, degree, sq, two_mul, totalDegree_mul_of_isDomain, C_ne_zero.2 hc, hs]
  | insert a S ha ih =>
    rw [Finset.mem_insert, not_or] at hS
    simp only [toPoly, degree, Finset.prod_insert ha, Finset.sum_insert ha] at ih ⊢
    rw [mul_left_comm, totalDegree_mul_of_isDomain (Ne.symm hS.1)
      (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hc) (pow_ne_zero 2 hs))
        (Finset.prod_ne_zero_iff.2 fun _ hf h => hS.2 (h ▸ hf))), ih hc hs hS.2, add_left_comm]

end Summand

/-! ### Bounded-degree equation ideal -/

section EqIdeal

variable {V R : Type*} [CommRing R]

/-- The additive subgroup of degree-`≤ d` equation-ideal combinations generated by
`{h * g | g ∈ E ∧ (h * g).totalDegree ≤ d}`. -/
noncomputable def eqIdeal (E : Set (MvPolynomial V R)) (d : ℕ) : AddSubgroup (MvPolynomial V R) :=
  AddSubgroup.closure {p | ∃ g ∈ E, ∃ h : MvPolynomial V R, (h * g).totalDegree ≤ d ∧ h * g = p}

/-- Every degree-`≤ d` multiple `h * g` of an equation `g ∈ E` lies in `eqIdeal E d`. -/
theorem mul_mem_eqIdeal_of_mem {E : Set (MvPolynomial V R)} {d : ℕ} {h g : MvPolynomial V R}
    (hg : g ∈ E) (hdeg : (h * g).totalDegree ≤ d) : h * g ∈ eqIdeal E d :=
  AddSubgroup.subset_closure ⟨g, hg, h, hdeg, rfl⟩

/-- `eqIdeal` is monotone in both the equation set `E` and the degree bound `d`. -/
theorem eqIdeal_mono {E E' : Set (MvPolynomial V R)} {d d' : ℕ} (hE : E ⊆ E') (hd : d ≤ d') :
    eqIdeal E d ≤ eqIdeal E' d' :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, h, hdeg, hp⟩ => ⟨g, hE hg, h, hdeg.trans hd, hp⟩

/-- Structural induction principle for `eqIdeal E d`: a predicate closed under `0` and `+` that
holds on every degree-`≤ d` multiple `h * g` (`g ∈ E`) holds on all of `eqIdeal E d`. -/
theorem eqIdeal_induction {E : Set (MvPolynomial V R)} {d : ℕ} {P : MvPolynomial V R → Prop}
    (h0 : P 0) (hadd : ∀ {p q}, P p → P q → P (p + q))
    (hmul : ∀ {h g}, g ∈ E → (h * g).totalDegree ≤ d → P (h * g))
    {p : MvPolynomial V R} (hp : p ∈ eqIdeal E d) : P p :=
  (show P p ∧ P (-p) from AddSubgroup.closure_induction
    (fun _ ⟨g, hg, h, hdeg, hp⟩ =>
      hp ▸ ⟨hmul hg hdeg, neg_mul h g ▸ hmul hg (by simpa [neg_mul] using hdeg)⟩)
    ⟨h0, by simpa using h0⟩
    (fun _ _ _ _ h₁ h₂ => ⟨hadd h₁.1 h₂.1, by simpa [neg_add] using hadd h₂.2 h₁.2⟩)
    (fun _ _ ih => ⟨ih.2, by simpa using ih.1⟩) hp).1

/-- Multiplying a degree-`≤ d₀` equation-ideal combination by `a` raises the degree bound by at
most `a.totalDegree`. -/
theorem mul_mem_eqIdeal {E : Set (MvPolynomial V R)} {d₀ : ℕ} (a : MvPolynomial V R)
    {p : MvPolynomial V R} (hp : p ∈ eqIdeal E d₀) :
    a * p ∈ eqIdeal E (a.totalDegree + d₀) :=
  eqIdeal_induction (P := fun q => a * q ∈ eqIdeal E (a.totalDegree + d₀))
    (by simp) (fun h1 h2 => mul_add a _ _ ▸ add_mem h1 h2)
    (fun hg hdeg => mul_assoc a _ _ ▸ mul_mem_eqIdeal_of_mem hg
      ((mul_assoc a _ _).symm ▸ (totalDegree_mul _ _).trans (Nat.add_le_add_left hdeg _))) hp

end EqIdeal

variable [LinearOrder R]

/-- A **Positivstellensatz refutation of degree at most `d`** of the constraints `f ≥ 0`, `f ∈ I`,
and `g = 0`, `g ∈ E`: equation terms, pairs `(h, g)` with `g ∈ E` standing for `h * g`, and
summands `c · s ^ 2 · ∏_{f ∈ S} f` with `S ⊆ I` and `c ≥ 0`, such that
`∑ h * g + ∑ c · s ^ 2 · ∏_{f ∈ S} f = -1`, with every `h * g` of total degree at most `d` and every
summand of formal degree `2 deg s + ∑_{f ∈ S} deg f` at most `d`. -/
structure Refutation (I E : Set (MvPolynomial σ R)) (d : ℕ) where
  /-- The equation terms: a pair `(h, g)` stands for `h * g`. -/
  eqTerms : List (MvPolynomial σ R × MvPolynomial σ R)
  /-- The summands `c · s ^ 2 · ∏_{f ∈ S} f`. -/
  summands : List (Summand σ R)
  /-- The refutation identity. -/
  eq : (eqTerms.map fun p => p.1 * p.2).sum + (summands.map Summand.toPoly).sum = -1
  /-- Every equation term multiplies a member of `E`. -/
  eqTerm_mem : ∀ p ∈ eqTerms, p.2 ∈ E
  /-- Every equation term has total degree at most `d`. -/
  totalDegree_eqTerm_le : ∀ p ∈ eqTerms, (p.1 * p.2).totalDegree ≤ d
  /-- Every summand multiplies members of `I`. -/
  factors_subset : ∀ t ∈ summands, ↑t.factors ⊆ I
  /-- Every weight is nonnegative. -/
  weight_nonneg : ∀ t ∈ summands, 0 ≤ t.weight
  /-- Every summand has formal degree at most `d`. -/
  degree_le : ∀ t ∈ summands, t.degree ≤ d

/-- The constraints have a Positivstellensatz refutation of degree at most `d`. -/
def RefutableInDegree (I E : Set (MvPolynomial σ R)) (d : ℕ) : Prop :=
  Nonempty (Refutation I E d)

/-- `RefutableInDegree I E d` holds exactly when a refutation of degree at most `d` exists. -/
theorem refutableInDegree_iff {I E : Set (MvPolynomial σ R)} {d : ℕ} :
    RefutableInDegree I E d ↔ Nonempty (Refutation I E d) :=
  Iff.rfl

/-- A refutation of degree at most `d` witnesses `RefutableInDegree I E d`. -/
theorem Refutation.refutableInDegree {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (r : Refutation I E d) : RefutableInDegree I E d :=
  ⟨r⟩

/-- Refutability is monotone in the constraints and in the degree. -/
theorem RefutableInDegree.mono {I I' E E' : Set (MvPolynomial σ R)} {d d' : ℕ}
    (h : RefutableInDegree I E d) (hI : I ⊆ I') (hE : E ⊆ E') (hd : d ≤ d') :
    RefutableInDegree I' E' d' :=
  let ⟨r⟩ := h
  ⟨⟨r.eqTerms, r.summands, r.eq, fun _ hp => hE (r.eqTerm_mem _ hp),
    fun _ hp => (r.totalDegree_eqTerm_le _ hp).trans hd,
    fun _ ht => (r.factors_subset _ ht).trans hI, r.weight_nonneg,
    fun _ ht => (r.degree_le _ ht).trans hd⟩⟩

/-- **Building a refutation from finite families**: equation terms `h i * g i` and summands
`t k`. -/
theorem RefutableInDegree.of_sum {I E : Set (MvPolynomial σ R)} {d : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] (h g : ι → MvPolynomial σ R) (t : κ → Summand σ R)
    (hg : ∀ i, g i ∈ E) (hgd : ∀ i, (h i * g i).totalDegree ≤ d)
    (ht : ∀ k, ↑(t k).factors ⊆ I) (hw : ∀ k, 0 ≤ (t k).weight) (hd : ∀ k, (t k).degree ≤ d)
    (heq : ∑ i, h i * g i + ∑ k, (t k).toPoly = -1) : RefutableInDegree I E d :=
  ⟨⟨Finset.univ.toList.map fun i => (h i, g i), Finset.univ.toList.map t,
    by simp [← heq, Function.comp_def, Finset.sum_map_toList],
    by simp [hg], by simp [hgd], by simp [ht], by simp [hw], by simp [hd]⟩⟩

/-! ### The Positivstellensatz cone of degree at most `d` -/

/-- The **Positivstellensatz cone** of degree at most `d`: polynomials representable as a finite sum
of degree-`≤ d` multiples of equations `g ∈ E` and nonnegative weighted summands
`c · s ^ 2 · ∏_{f ∈ S} f` with `S ⊆ I`, `c ≥ 0`, and formal degree `≤ d`. -/
@[expose] def cone (I E : Set (MvPolynomial σ R)) (d : ℕ) : Set (MvPolynomial σ R) :=
  {p | ∃ (eqTerms : List (MvPolynomial σ R × MvPolynomial σ R))
      (summands : List (Summand σ R)),
    (eqTerms.map fun q => q.1 * q.2).sum + (summands.map Summand.toPoly).sum = p ∧
    (∀ q ∈ eqTerms, q.2 ∈ E) ∧
    (∀ q ∈ eqTerms, (q.1 * q.2).totalDegree ≤ d) ∧
    (∀ t ∈ summands, ↑t.factors ⊆ I) ∧
    (∀ t ∈ summands, 0 ≤ t.weight) ∧
    (∀ t ∈ summands, t.degree ≤ d)}

section Cone

variable {I E : Set (MvPolynomial σ R)} {d : ℕ}

/-- A polynomial `-1` lies in `cone I E d` exactly when `(I, E)` has a Positivstellensatz
refutation of degree at most `d`. -/
theorem neg_one_mem_cone_iff :
    (-1 : MvPolynomial σ R) ∈ cone I E d ↔ RefutableInDegree I E d :=
  ⟨fun ⟨e, s, h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨⟨e, s, h₁, h₂, h₃, h₄, h₅, h₆⟩⟩,
    fun ⟨r⟩ => ⟨r.eqTerms, r.summands, r.eq, r.eqTerm_mem, r.totalDegree_eqTerm_le,
      r.factors_subset, r.weight_nonneg, r.degree_le⟩⟩

/-- Zero lies in `cone I E d`. -/
theorem zero_mem_cone : (0 : MvPolynomial σ R) ∈ cone I E d :=
  ⟨[], [], by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- `cone I E d` is closed under addition. -/
theorem add_mem_cone {p q : MvPolynomial σ R} (hp : p ∈ cone I E d) (hq : q ∈ cone I E d) :
    p + q ∈ cone I E d :=
  let ⟨e₁, s₁, h₁, _, _, _, _, _⟩ := hp
  let ⟨e₂, s₂, h₂, _, _, _, _, _⟩ := hq
  ⟨e₁ ++ e₂, s₁ ++ s₂, by simp [← h₁, ← h₂, add_add_add_comm],
    by grind, by grind, by grind, by grind, by grind⟩

/-- Every finite sum of members of `cone I E d` lies in `cone I E d`. -/
theorem sum_mem_cone {α : Type*} (s : Finset α) {f : α → MvPolynomial σ R}
    (hf : ∀ i ∈ s, f i ∈ cone I E d) : ∑ i ∈ s, f i ∈ cone I E d :=
  Finset.sum_induction f (· ∈ cone I E d) (fun _ _ => add_mem_cone) zero_mem_cone hf

/-- Every list sum of members of `cone I E d` lies in `cone I E d`. -/
theorem list_sum_mem_cone {L : List (MvPolynomial σ R)}
    (hL : ∀ p ∈ L, p ∈ cone I E d) : L.sum ∈ cone I E d :=
  L.rec (fun _ => zero_mem_cone) (fun p _ ih hL => add_mem_cone (hL p List.mem_cons_self)
    (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))) hL

/-- Every single valid summand lies in `cone I E d`. -/
theorem summand_toPoly_mem_cone {t : Summand σ R} (hfac : ↑t.factors ⊆ I)
    (hw : 0 ≤ t.weight) (hdeg : t.degree ≤ d) : t.toPoly ∈ cone I E d :=
  ⟨[], [t], by simp, by simp, by simp, by simpa using hfac, by simpa using hw, by simpa using hdeg⟩

/-- Every degree-`≤ d` multiple `h * g` of an equation `g ∈ E` lies in `cone I E d`. -/
theorem mul_mem_cone_of_mem_E {h g : MvPolynomial σ R} (hg : g ∈ E)
    (hdeg : (h * g).totalDegree ≤ d) : h * g ∈ cone I E d :=
  ⟨[(h, g)], [], by simp, by simpa using hg, by simpa using hdeg, by simp, by simp, by simp⟩

/-- Structural induction principle for `cone I E d`: a predicate closed under `+` that holds on
every valid equation term `h * g` and every valid summand `t.toPoly` holds on all of
`cone I E d`. -/
theorem cone_induction {P : MvPolynomial σ R → Prop}
    (hadd : ∀ {p q}, P p → P q → P (p + q))
    (heq : ∀ {h g}, g ∈ E → (h * g).totalDegree ≤ d → P (h * g))
    (hsummand : ∀ t : Summand σ R, ↑t.factors ⊆ I → 0 ≤ t.weight → t.degree ≤ d → P t.toPoly)
    {p : MvPolynomial σ R} (hp : p ∈ cone I E d) : P p :=
  let ⟨_, _, hp, heM, heD, hsF, hsW, hsD⟩ := hp
  have hsum (L : List (MvPolynomial σ R)) : (∀ x ∈ L, P x) → P L.sum := L.rec
    (fun _ => by
      simpa [Summand.toPoly_def] using
        hsummand ⟨∅, 0, 0⟩ (by simp) le_rfl (by simp [Summand.degree_def]))
    fun x _ ih hL => hadd (hL x (.head _)) (ih fun y hy => hL y (.tail _ hy))
  hp ▸ hadd (hsum _ (List.forall_mem_map.2 fun q hq => heq (heM q hq) (heD q hq)))
    (hsum _ (List.forall_mem_map.2 fun t ht => hsummand t (hsF t ht) (hsW t ht) (hsD t ht)))

/-- Every degree-`≤ d` equation-ideal combination lies in `SOS.Psatz.cone I E d`. -/
theorem eqIdeal_le_cone {p : MvPolynomial σ R} (hp : p ∈ eqIdeal E d) : p ∈ cone I E d :=
  eqIdeal_induction zero_mem_cone add_mem_cone (fun hg hdeg => mul_mem_cone_of_mem_E hg hdeg) hp

private theorem mul_left_mem_cone {d₀ d₁ : ℕ} {a p : MvPolynomial σ R}
    (ha : a.totalDegree ≤ d₁)
    (hsummand : ∀ t : Summand σ R, ↑t.factors ⊆ I → 0 ≤ t.weight → t.degree ≤ d₀ →
      a * t.toPoly ∈ cone I E (d₁ + d₀))
    (hp : p ∈ cone I E d₀) : a * p ∈ cone I E (d₁ + d₀) :=
  cone_induction (P := fun q => a * q ∈ cone I E (d₁ + d₀))
    (fun h1 h2 => mul_add a _ _ ▸ add_mem_cone h1 h2)
    (fun hg hdeg => mul_assoc a _ _ ▸ mul_mem_cone_of_mem_E hg
      ((mul_assoc a _ _).symm ▸ (totalDegree_mul _ _).trans (Nat.add_le_add ha hdeg))) hsummand hp

/-- `cone I E d` is closed under multiplication by nonnegative scalars. -/
theorem smul_mem_cone [IsOrderedRing R] {c : R} (hc : 0 ≤ c) {p : MvPolynomial σ R}
    (hp : p ∈ cone I E d) : c • p ∈ cone I E d :=
  smul_eq_C_mul p c ▸ zero_add d ▸ mul_left_mem_cone (totalDegree_C c).le (fun t hf hw hd => by
    simpa [Summand.toPoly_def, map_mul, mul_assoc] using
      summand_toPoly_mem_cone (E := E) (d := 0 + d) (t := ⟨t.factors, c * t.weight, t.base⟩)
        hf (mul_nonneg hc hw) (by simpa [Summand.degree_def] using hd)) hp

/-- `cone` is monotone in `I`, `E`, and `d`. -/
theorem cone_mono {I I' E E' : Set (MvPolynomial σ R)} {d d' : ℕ}
    (hI : I ⊆ I') (hE : E ⊆ E') (hd : d ≤ d') : cone I E d ⊆ cone I' E' d' :=
  fun _ => cone_induction add_mem_cone (fun hg h => mul_mem_cone_of_mem_E (hE hg) (h.trans hd))
    (fun _ hf hw hdeg => summand_toPoly_mem_cone (hf.trans hI) hw (hdeg.trans hd))

/-- Every weighted square `C c * s ^ 2` with `c ≥ 0` and `2 * s.totalDegree ≤ d` lies in
`cone I E d`. -/
theorem nonneg_mul_sq_mem_cone {c : R} (hc : 0 ≤ c) {s : MvPolynomial σ R}
    (hs : 2 * s.totalDegree ≤ d) : C c * s ^ 2 ∈ cone I E d := by
  simpa [Summand.toPoly_def] using summand_toPoly_mem_cone (I := I) (E := E) (t := ⟨∅, c, s⟩)
    (by simp) hc (by simpa [Summand.degree_def] using hs)

/-- Every square `s ^ 2` with `2 * s.totalDegree ≤ d` lies in `cone I E d`. -/
theorem sq_mem_cone [IsOrderedRing R] {s : MvPolynomial σ R} (hs : 2 * s.totalDegree ≤ d) :
    s ^ 2 ∈ cone I E d := by
  simpa using nonneg_mul_sq_mem_cone (I := I) (E := E) zero_le_one hs

/-- Every nonnegative constant `C c` (`0 ≤ c`) lies in `cone I E d`. -/
theorem C_nonneg_mem_cone {c : R} (hc : 0 ≤ c) : C c ∈ cone I E d := by
  simpa using nonneg_mul_sq_mem_cone (I := I) (E := E) (d := d) (s := 1) hc (by simp)

/-- Raising the upper constant `M ≤ M'` preserves `C M - p ∈ cone I E d`. -/
theorem C_sub_mem_cone_of_le [IsOrderedAddMonoid R] {M M' : R} {p : MvPolynomial σ R}
    (hMM' : M ≤ M') (h : C M - p ∈ cone I E d) : C M' - p ∈ cone I E d :=
  (by rw [map_sub, sub_add_sub_cancel] : C (M' - M) + (C M - p) = C M' - p) ▸
    add_mem_cone (C_nonneg_mem_cone (sub_nonneg.2 hMM')) h

/-- `1` lies in `cone I E d`. -/
theorem one_mem_cone [IsOrderedRing R] : (1 : MvPolynomial σ R) ∈ cone I E d := by
  simpa using C_nonneg_mem_cone (σ := σ) (I := I) (E := E) (d := d) (c := 1) zero_le_one

/-- Every member of `I` of total degree at most `d` lies in `cone I E d`. -/
theorem mem_cone_of_mem_I [IsOrderedRing R] {f : MvPolynomial σ R}
    (hf : f ∈ I) (hdeg : f.totalDegree ≤ d) : f ∈ cone I E d := by
  simpa [Summand.toPoly_def] using summand_toPoly_mem_cone (I := I) (E := E) (t := ⟨{f}, 1, 1⟩)
    (by simp [hf]) zero_le_one (by simpa [Summand.degree_def] using hdeg)

/-- Multiplying any element of `cone I E d₀` by `s ^ 2` produces an element of
`cone I E (2 * s.totalDegree + d₀)`. -/
theorem sq_mul_mem_cone {d₀ : ℕ} {s p : MvPolynomial σ R} (hp : p ∈ cone I E d₀) :
    s ^ 2 * p ∈ cone I E (2 * s.totalDegree + d₀) :=
  mul_left_mem_cone (by total_degree) (fun t hf hw hd => by
    simpa [Summand.toPoly_def, mul_pow, mul_left_comm, mul_assoc] using
      summand_toPoly_mem_cone (E := E) (t := ⟨t.factors, t.weight, s * t.base⟩) hf hw (by
        simp only [Summand.degree_def] at hd ⊢
        linarith [totalDegree_mul s t.base])) hp

/-- Multiplying any element of `cone I E d₀` by an inequality constraint `f ∈ I` produces an
element of `cone I E (f.totalDegree + d₀)`: summands already containing `f` absorb `f ^ 2` into
`t.base`, while summands missing `f` insert `f` into `t.factors`. -/
theorem mul_mem_cone_of_mem_I {d₀ : ℕ} {f p : MvPolynomial σ R}
    (hf : f ∈ I) (hp : p ∈ cone I E d₀) : f * p ∈ cone I E (f.totalDegree + d₀) := by
  classical
  exact mul_left_mem_cone le_rfl (fun t hfac hw htd => if hft : f ∈ t.factors then
    (show f * t.toPoly = (⟨t.factors.erase f, t.weight, f * t.base⟩ : Summand σ R).toPoly by
      rw [t.toPoly_def, Summand.toPoly_def, mul_pow, ← Finset.mul_prod_erase t.factors _ hft]
      ring) ▸
      summand_toPoly_mem_cone (E := E) (t := ⟨t.factors.erase f, t.weight, f * t.base⟩)
        ((Finset.coe_subset.2 (Finset.erase_subset f t.factors)).trans hfac) hw
        (by linarith [totalDegree_mul f t.base, Finset.sum_erase_add t.factors totalDegree hft,
          Summand.degree_def t, Summand.degree_def ⟨t.factors.erase f, t.weight, f * t.base⟩])
    else by
      simpa [Summand.toPoly_def, Finset.prod_insert hft, mul_left_comm, mul_comm, mul_assoc] using
        summand_toPoly_mem_cone (E := E) (t := ⟨insert f t.factors, t.weight, t.base⟩)
          (Finset.coe_insert f t.factors ▸ Set.insert_subset_iff.2 ⟨hf, hfac⟩) hw
          (by simpa [Summand.degree_def, Finset.sum_insert hft, add_left_comm] using
            Nat.add_le_add_left htd f.totalDegree)) hp

private theorem prod_mul_mem_cone {α : Type*} {d₀ : ℕ} {S : Finset α}
    {g : α → MvPolynomial σ R} {p : MvPolynomial σ R}
    (hg : ∀ a ∈ S, g a ∈ I) (hp : p ∈ cone I E d₀) :
    (∏ a ∈ S, g a) * p ∈ cone I E ((∑ a ∈ S, (g a).totalDegree) + d₀) := by
  classical
  exact Finset.induction_on S (fun _ => by simpa using hp) (fun a S ha ih hg => by
    simpa only [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc, add_assoc] using
      mul_mem_cone_of_mem_I (hg a (Finset.mem_insert_self a S))
        (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))) hg

/-- Every polynomial in `cone I E d` has total degree at most `d`. -/
theorem totalDegree_le_of_mem_cone {p : MvPolynomial σ R} (hp : p ∈ cone I E d) :
    p.totalDegree ≤ d :=
  cone_induction (P := fun q => q.totalDegree ≤ d) totalDegree_add_le
    (fun _ hdeg => hdeg) (fun t _ _ hdeg => t.totalDegree_toPoly_le.trans hdeg) hp

/-- Pushing `cone I E d` forward along a degree-nonincreasing `R`-algebra homomorphism `φ` that
maps `I` into `I'` and sends every degree-`≤ d` equation multiple into `cone I' E' d`. -/
theorem map_mem_cone {τ : Type*} (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (hdeg : ∀ r, (φ r).totalDegree ≤ r.totalDegree)
    {I' E' : Set (MvPolynomial τ R)}
    (hI : ∀ f ∈ I, φ f ∈ I')
    (hE : ∀ {h g}, g ∈ E → (h * g).totalDegree ≤ d → φ (h * g) ∈ cone I' E' d)
    {p : MvPolynomial σ R} (hp : p ∈ cone I E d) : φ p ∈ cone I' E' d :=
  cone_induction (P := fun q => φ q ∈ cone I' E' d)
    (fun h1 h2 => map_add φ _ _ ▸ add_mem_cone h1 h2) hE (fun t hf hw htd => cone_mono le_rfl le_rfl
      ((Nat.add_le_add (Finset.sum_le_sum fun f _ => hdeg f)
          (Nat.mul_le_mul_left 2 (hdeg t.base))).trans
        (Nat.add_comm _ _ ▸ t.degree_def ▸ htd))
      (by simpa [Summand.toPoly_def, ← algebraMap_eq, mul_comm (∏ x ∈ t.factors, φ x)] using
            prod_mul_mem_cone (fun f hft => hI f (hf hft))
              (nonneg_mul_sq_mem_cone (I := I') (E := E') (s := φ t.base) hw le_rfl))) hp

/-- `cone` is closed under multiplication: multiplying elements of `cone I E d₁` and
`cone I E d₂` produces an element of `cone I E (d₁ + d₂)`. -/
theorem mul_mem_cone [IsOrderedRing R] {d₁ d₂ : ℕ} {p q : MvPolynomial σ R}
    (hp : p ∈ cone I E d₁) (hq : q ∈ cone I E d₂) : p * q ∈ cone I E (d₁ + d₂) :=
  cone_induction (P := fun r => r * q ∈ cone I E (d₁ + d₂))
    (fun h1 h2 => add_mul _ _ q ▸ add_mem_cone h1 h2)
    (fun hg hdeg => mul_right_comm _ _ q ▸ mul_mem_cone_of_mem_E hg
      (mul_right_comm _ _ q ▸ totalDegree_mul_le hdeg (totalDegree_le_of_mem_cone hq)))
    (fun t hf hw hd => cone_mono le_rfl le_rfl
      (Nat.add_assoc (2 * t.base.totalDegree) _ d₂ ▸ t.degree_def ▸ Nat.add_le_add_right hd d₂)
      (by simpa [Summand.toPoly_def, smul_eq_C_mul, mul_assoc] using
            smul_mem_cone hw (sq_mul_mem_cone (s := t.base) (prod_mul_mem_cone hf hq)))) hp

/-- Every finite product of members of `cone I E (d i)` lies in `cone I E (∑ i ∈ s, d i)`. -/
theorem prod_mem_cone [IsOrderedRing R] {α : Type*} (s : Finset α) (d : α → ℕ)
    {f : α → MvPolynomial σ R} (hf : ∀ i ∈ s, f i ∈ cone I E (d i)) :
    ∏ i ∈ s, f i ∈ cone I E (∑ i ∈ s, d i) := by
  classical
  exact Finset.induction_on s (fun _ => by simpa using one_mem_cone) (fun a s ha ih hf => by
    simpa only [Finset.prod_insert ha, Finset.sum_insert ha] using
      mul_mem_cone (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))) hf

/-- If every monomial `m` in `p.support` admits a two-sided cone bound
`C M₀ ± monomial m 1 ∈ cone I E d`, then `p` is bounded above in `cone I E d` by some nonnegative
constant `C M`. -/
theorem exists_nonneg_const_sub_mem_cone_of_monomial_two_sided [IsOrderedRing R]
    {p : MvPolynomial σ R}
    (hmon : ∀ m ∈ p.support,
      ∃ M₀ : R, C M₀ + monomial m 1 ∈ cone I E d ∧ C M₀ - monomial m 1 ∈ cone I E d) :
    ∃ M : R, 0 ≤ M ∧ C M - p ∈ cone I E d := by
  choose M hM using fun m hm => show ∃ M : R, C M - monomial m (p.coeff m) ∈ cone I E d from
    let ⟨M₁, hpos, hneg⟩ := hmon m hm
    (le_total 0 (p.coeff m)).elim
      (fun hc => ⟨p.coeff m * M₁, by
        simpa only [smul_sub, smul_eq_C_mul, ← map_mul, C_mul_monomial, mul_one] using
          smul_mem_cone hc hneg⟩)
      (fun hc => ⟨-p.coeff m * M₁, by
        simpa only [smul_add, smul_eq_C_mul, ← map_mul, C_mul_monomial, mul_one,
          sub_eq_add_neg, ← map_neg (monomial m)] using smul_mem_cone (neg_nonneg.2 hc) hpos⟩)
  exact ⟨max (∑ m ∈ p.support.attach, M m.val m.property) 0, le_max_right _ 0,
    C_sub_mem_cone_of_le (le_max_left _ 0) <| by
      simpa [map_sum, Finset.sum_sub_distrib,
        Finset.sum_attach p.support fun x => monomial x (p.coeff x), ← p.as_sum] using
        sum_mem_cone p.support.attach fun m _ => hM m.val m.property⟩

/-- If every variable appearing in `p` satisfies the `0/1` box inequalities `X v ∈ I` and
`1 - X v ∈ I`, then `p` is bounded above in `cone I E p.totalDegree` by some nonnegative
constant `C M`. -/
theorem exists_nonneg_const_sub_mem_cone_of_box [IsOrderedRing R] {p : MvPolynomial σ R}
    (hbox : ∀ m ∈ p.support, ∀ v ∈ m.support, X v ∈ I ∧ 1 - X v ∈ I) :
    ∃ M : R, 0 ≤ M ∧ C M - p ∈ cone I E p.totalDegree := by
  classical
  refine exists_nonneg_const_sub_mem_cone_of_monomial_two_sided fun m hm => ?_
  have hmem : ∀ t : Multiset σ, (∀ v ∈ t, X v ∈ I ∧ 1 - X v ∈ I) →
      monomial t.toFinsupp (1 : R) ∈ cone I E t.card ∧
        1 - monomial t.toFinsupp (1 : R) ∈ cone I E t.card :=
    fun t => Multiset.induction_on t
      (fun _ => ⟨by simpa using one_mem_cone, by simpa using zero_mem_cone⟩)
      fun v t ih hbt => by
        obtain ⟨h1, h2⟩ := ih fun u hu => hbt u (Multiset.mem_cons_of_mem hu)
        have hX : (X v : MvPolynomial σ R) ∈ cone I E 1 :=
          mem_cone_of_mem_I (hbt v (Multiset.mem_cons_self v t)).1 (totalDegree_X_le v)
        rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton, ← one_mul (1 : R),
          ← monomial_mul_monomial, ← X, Multiset.card_add, Multiset.card_singleton]
        exact ⟨mul_mem_cone hX h1,
          (show (1 : MvPolynomial σ R) - X v * monomial t.toFinsupp 1 =
              (1 - X v) + X v * (1 - monomial t.toFinsupp 1) by ring) ▸
            add_mem_cone (mem_cone_of_mem_I (hbt v (Multiset.mem_cons_self v t)).2
              ((totalDegree_one_sub_X_le v).trans (Nat.le_add_right 1 _))) (mul_mem_cone hX h2)⟩
  obtain ⟨h1, h2⟩ := hmem m.toMultiset fun v hv => hbox m hm v ((Finsupp.mem_toMultiset m v).1 hv)
  have hd : m.toMultiset.card ≤ p.totalDegree :=
    (Finsupp.card_toMultiset m).trans_le (le_totalDegree hm)
  exact ⟨1, by simpa using add_mem_cone one_mem_cone (cone_mono le_rfl le_rfl hd h1),
    by simpa using cone_mono le_rfl le_rfl hd h2⟩

end Cone

/-- A **pseudo-expectation of degree `d`** for the constraints `f ≥ 0`, `f ∈ I`, and `g = 0`,
`g ∈ E`: a linear map `Ẽ` from polynomials to `R` with `Ẽ 1 = 1`, `Ẽ (s ^ 2 ∏_{f ∈ S} f) ≥ 0`
for finite `S ⊆ I` with `2 deg s + ∑_{f ∈ S} deg f ≤ d`, and `Ẽ (q g) = 0` for `g ∈ E` whenever
`deg (q g) ≤ d`. -/
structure PseudoExpectation (I E : Set (MvPolynomial σ R)) (d : ℕ) where
  /-- The pseudo-expectation, as a linear map. -/
  toLinearMap : MvPolynomial σ R →ₗ[R] R
  /-- `Ẽ 1 = 1`. -/
  map_one : toLinearMap 1 = 1
  /-- `Ẽ (s ^ 2 ∏_{f ∈ S} f) ≥ 0` for `S ⊆ I` when the formal degree is at most `d`. -/
  map_sq_mul_prod_nonneg : ∀ (S : Finset (MvPolynomial σ R)) (s : MvPolynomial σ R), ↑S ⊆ I →
    2 * s.totalDegree + ∑ f ∈ S, f.totalDegree ≤ d → 0 ≤ toLinearMap (s ^ 2 * ∏ f ∈ S, f)
  /-- `Ẽ (q g) = 0` for `g ∈ E` when `q g` has total degree at most `d`. -/
  map_mul_eq_zero : ∀ g ∈ E, ∀ q : MvPolynomial σ R, (q * g).totalDegree ≤ d →
    toLinearMap (q * g) = 0

namespace PseudoExpectation

variable {I E : Set (MvPolynomial σ R)} {d : ℕ}

/-- Evaluation at a point that satisfies the inequalities, and at which the multiples of the
equations of total degree at most `d` vanish, is a pseudo-expectation of degree `d`. -/
noncomputable def ofEval [IsOrderedRing R] (x : σ → R) (hI : ∀ f ∈ I, 0 ≤ eval x f)
    (hE : ∀ g ∈ E, ∀ q : MvPolynomial σ R, (q * g).totalDegree ≤ d → eval x (q * g) = 0) :
    PseudoExpectation I E d where
  toLinearMap := (aeval x).toLinearMap
  map_one := by simp
  map_sq_mul_prod_nonneg S s hS _ := by
    simp only [AlgHom.toLinearMap_apply, map_mul, map_pow, map_prod]
    exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun f hf => hI f (hS hf))
  map_mul_eq_zero g hg q hq := hE g hg q hq

/-- The pseudo-expectation `ofEval x hI hE` is evaluation at `x`. -/
@[simp] theorem ofEval_apply [IsOrderedRing R] (x : σ → R) (hI : ∀ f ∈ I, 0 ≤ eval x f)
    (hE : ∀ g ∈ E, ∀ q : MvPolynomial σ R, (q * g).totalDegree ≤ d → eval x (q * g) = 0)
    (p : MvPolynomial σ R) : (ofEval x hI hE).toLinearMap p = eval x p := by
  simp [ofEval]

/-- Every pseudo-expectation maps a constant polynomial `C c` to `c`. -/
@[simp] theorem map_C (P : PseudoExpectation I E d) (c : R) : P.toLinearMap (C c) = c := by
  rw [C_eq_smul_one, map_smul, P.map_one, smul_eq_mul, mul_one]

/-- Every degree-`d` pseudo-expectation vanishes on `eqIdeal E d`. -/
theorem map_eq_zero_of_mem_eqIdeal (P : PseudoExpectation I E d) {p : MvPolynomial σ R}
    (hp : p ∈ eqIdeal E d) : P.toLinearMap p = 0 :=
  eqIdeal_induction (P := fun q => P.toLinearMap q = 0) (map_zero _)
    (fun h1 h2 => by simp [h1, h2]) (fun hg hdeg => P.map_mul_eq_zero _ hg _ hdeg) hp

/-- Every degree-`d` pseudo-expectation is nonnegative on `cone I E d`. -/
theorem nonneg_of_mem_cone [IsOrderedRing R] (P : PseudoExpectation I E d)
    {p : MvPolynomial σ R} (hp : p ∈ cone I E d) : 0 ≤ P.toLinearMap p :=
  cone_induction (P := fun q => 0 ≤ P.toLinearMap q)
    (fun h1 h2 => map_add P.toLinearMap _ _ ▸ add_nonneg h1 h2)
    (fun hg hdeg => (P.map_mul_eq_zero _ hg _ hdeg).ge) (fun t hf hw hd => by
      simpa [Summand.toPoly_def, mul_assoc, C_mul'] using
        mul_nonneg hw (P.map_sq_mul_prod_nonneg t.factors t.base hf hd)) hp

/-- **Pseudo-expectations rule out refutations**: over a strictly ordered ring, if a
pseudo-expectation of degree `d` exists, there is no Positivstellensatz refutation of degree at
most `d`. -/
theorem not_refutableInDegree [IsStrictOrderedRing R] (P : PseudoExpectation I E d) :
    ¬ RefutableInDegree I E d := fun h => by
  linarith [P.nonneg_of_mem_cone (neg_one_mem_cone_iff.2 h),
    map_neg P.toLinearMap 1, P.map_one, zero_lt_one (α := R)]

end PseudoExpectation

/-- **Soundness of Positivstellensatz refutations**: over a strictly ordered ring, refutable
constraints have no common solution. -/
theorem RefutableInDegree.not_exists_eval [IsStrictOrderedRing R] {I E : Set (MvPolynomial σ R)}
    {d : ℕ} (h : RefutableInDegree I E d) :
    ¬ ∃ x : σ → R, (∀ f ∈ I, 0 ≤ eval x f) ∧ ∀ g ∈ E, eval x g = 0 := fun ⟨x, hI, hE⟩ =>
  (PseudoExpectation.ofEval (d := d) x hI fun g hg _ _ => by simp [hE g hg]).not_refutableInDegree h

/-! ### Equations only -/

/-- A **sum-of-squares refutation of equations is a Positivstellensatz refutation** without
inequality factors, for any set `I` of inequality constraints. -/
theorem _root_.Cslib.Logic.PL.SOS.RefutableInDegree.psatz {F : List (MvPolynomial σ R)} {d : ℕ}
    (I : Set (MvPolynomial σ R)) (h : SOS.RefutableInDegree F d) :
    RefutableInDegree I {g | g ∈ F} d :=
  let ⟨r⟩ := SOS.refutableInDegree_iff.1 h
  ⟨⟨(List.finRange F.length).map fun i => (r.mult i, F.get i), r.squares.map fun p => ⟨∅, p.1, p.2⟩,
    by simp [← r.eq, Fin.sum_univ_def, Function.comp_def, Summand.toPoly], by simp,
    List.forall_mem_map.2 fun i _ => r.totalDegree_mul_le i, by simp,
    List.forall_mem_map.2 fun p hp => r.weight_nonneg p hp,
    List.forall_mem_map.2 fun _ h => by simpa [Summand.degree] using r.two_mul_totalDegree_le _ h⟩⟩

/-- Without inequality constraints, Positivstellensatz refutations of the equations `F` are
sum-of-squares refutations. -/
theorem refutableInDegree_empty_iff {F : List (MvPolynomial σ R)} {d : ℕ} :
    RefutableInDegree ∅ {g | g ∈ F} d ↔ SOS.RefutableInDegree F d :=
  ⟨fun ⟨r⟩ =>
    have hfac (t) (ht : t ∈ r.summands) : t.factors = ∅ := by simpa using r.factors_subset t ht
    SOS.RefutableInDegree.of_list r.eqTerms
      (fun p hp => ⟨r.eqTerm_mem p hp, r.totalDegree_eqTerm_le p hp⟩)
      (r.summands.map fun t => (t.weight, t.base)) (List.forall_mem_map.2 r.weight_nonneg)
      (List.forall_mem_map.2 fun t h => by simpa [Summand.degree, hfac t h] using r.degree_le t h)
      (by simpa [← r.eq, List.map_map, Function.comp_def, Summand.toPoly] using
            congrArg (fun l => (r.eqTerms.map fun p => p.1 * p.2).sum + l.sum)
              (List.map_congr_left fun t ht => by simp [Summand.toPoly, hfac t ht])),
    SOS.RefutableInDegree.psatz ∅⟩

/-- A pseudo-expectation for the equations `F` is a pseudo-expectation for the same equations and
no inequality constraints. -/
def _root_.Cslib.Logic.PL.SOS.PseudoExpectation.psatz {F : List (MvPolynomial σ R)} {d : ℕ}
    (P : SOS.PseudoExpectation F d) : PseudoExpectation ∅ {g | g ∈ F} d where
  toLinearMap := P.toLinearMap
  map_one := P.map_one
  map_sq_mul_prod_nonneg S s hS hd := by
    obtain rfl := Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hS)
    rw [Finset.prod_empty, mul_one]
    exact P.map_sq_nonneg s (by simpa using hd)
  map_mul_eq_zero g hg q hq := P.map_mul_eq_zero g hg q hq

/-- The underlying linear map of `P.psatz` is `P.toLinearMap`. -/
@[simp] theorem _root_.Cslib.Logic.PL.SOS.PseudoExpectation.psatz_toLinearMap
    {F : List (MvPolynomial σ R)} {d : ℕ} (P : SOS.PseudoExpectation F d) :
    P.psatz.toLinearMap = P.toLinearMap := by
  rfl

/-- A degree-`d` Positivstellensatz pseudo-expectation for equations `F` and empty inequalities
yields an equation-system `SOS.PseudoExpectation F d`. -/
def PseudoExpectation.sos {F : List (MvPolynomial σ R)} {d : ℕ}
    (P : PseudoExpectation ∅ {g | g ∈ F} d) : SOS.PseudoExpectation F d where
  toLinearMap := P.toLinearMap
  map_one := P.map_one
  map_sq_nonneg s hs := by
    simpa using P.map_sq_mul_prod_nonneg ∅ s (by simp) (by simpa using hs)
  map_mul_eq_zero f hf q hq := P.map_mul_eq_zero f hf q hq

/-- The underlying linear map of `P.sos` is `P.toLinearMap`. -/
@[simp] theorem PseudoExpectation.sos_toLinearMap {F : List (MvPolynomial σ R)} {d : ℕ}
    (P : PseudoExpectation ∅ {g | g ∈ F} d) :
    P.sos.toLinearMap = P.toLinearMap := by
  rfl

/-! ### Boolean axioms and `0/1` box inequalities -/

/-- The **Boolean axioms** `Xᵥ ² - Xᵥ = 0`. -/
noncomputable def booleanAxioms (V R : Type*) [CommRing R] : Set (MvPolynomial V R) :=
  Set.range fun v => X v ^ 2 - X v

/-- The `0/1` **box inequalities** `Xᵥ ≥ 0` and `1 - Xᵥ ≥ 0`. -/
noncomputable def boxIneqs (V R : Type*) [CommRing R] : Set (MvPolynomial V R) :=
  Set.range X ∪ Set.range fun v => 1 - X v

theorem mem_booleanAxioms {V R : Type*} [CommRing R] {g : MvPolynomial V R} :
    g ∈ booleanAxioms V R ↔ ∃ v, X v ^ 2 - X v = g :=
  Iff.rfl

theorem X_sq_sub_X_mem_booleanAxioms {V R : Type*} [CommRing R] (v : V) :
    (X v ^ 2 - X v : MvPolynomial V R) ∈ booleanAxioms V R :=
  ⟨v, rfl⟩

/-- Every Boolean axiom `X v ^ 2 - X v` has total degree at most `2`. -/
theorem totalDegree_X_sq_sub_X_le {V R : Type*} [CommRing R] (v : V) :
    (X v ^ 2 - X v : MvPolynomial V R).totalDegree ≤ 2 := by
  total_degree

theorem mem_boxIneqs {V R : Type*} [CommRing R] {f : MvPolynomial V R} :
    f ∈ boxIneqs V R ↔ (∃ v, X v = f) ∨ ∃ v, 1 - X v = f :=
  Iff.rfl

theorem X_mem_boxIneqs {V R : Type*} [CommRing R] (v : V) :
    (X v : MvPolynomial V R) ∈ boxIneqs V R :=
  Or.inl ⟨v, rfl⟩

theorem one_sub_X_mem_boxIneqs {V R : Type*} [CommRing R] (v : V) :
    (1 - X v : MvPolynomial V R) ∈ boxIneqs V R :=
  Or.inr ⟨v, rfl⟩

/-- A polynomial with a nonzero linear coefficient `p.coeff (Finsupp.single v 1) ≠ 0` has total
degree at least `1`. -/
theorem one_le_totalDegree_of_coeff_single_ne_zero {V R : Type*} [CommSemiring R]
    {p : MvPolynomial V R} {v : V} (h : p.coeff (Finsupp.single v 1) ≠ 0) :
    1 ≤ p.totalDegree := by
  simpa using MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h)

/-- Over a nontrivial ring, every Boolean axiom `X v ^ 2 - X v` has total degree `2`. -/
theorem totalDegree_X_sq_sub_X {V R : Type*} [CommRing R] [Nontrivial R] (v : V) :
    (X v ^ 2 - X v : MvPolynomial V R).totalDegree = 2 := by
  rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt] <;>
    simp [totalDegree_X_pow, totalDegree_neg, totalDegree_X]

/-- In degree at most `1` the Boolean axioms impose nothing: every multiple of `Xᵥ ² - Xᵥ` of
total degree at most `1` is zero over a domain. -/
theorem eq_zero_of_totalDegree_mul_le_one {V R : Type*} [CommRing R] [IsDomain R]
    {g q : MvPolynomial V R} (hg : g ∈ booleanAxioms V R) (hq : (q * g).totalDegree ≤ 1) :
    q * g = 0 := by_contra fun hne => by
  obtain ⟨v, rfl⟩ := hg
  linarith [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    totalDegree_X_sq_sub_X (R := R) v]

end Cslib.Logic.PL.SOS.Psatz
