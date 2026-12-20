/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Semantic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The `n`-division background of polynomial calculus

Split the variables `ι × κ` into the `n = |ι|` parts `{i} × κ` of size `h = |κ|`. The
**`n`-division axioms** of [ImpagliazzoPudlakSgall1999] are the products of two distinct variables
of one part (`Cslib.Logic.PL.PC.nDivisionAxioms`). Section 4.2 of the ECCC preprint TR26-316
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026] computes modulo the ideal they generate
(`Cslib.Logic.PL.PC.nDivisionIdeal`), in the algebra `B_{F₀}` of functions on the points with at
most one true variable in each part (`Cslib.Logic.PL.PC.nDivisionPoints`).

Here a class of `B_{F₀}` is handled through its representatives. A function lies in the ideal
exactly when it vanishes on those points (`Cslib.Logic.PL.PC.mem_nDivisionIdeal_iff`), so
multiplying by their indicator `χ` (`Cslib.Logic.PL.PC.nDivisionIndicator`) is the quotient map:
`χ f = 0` exactly when `f` is in the ideal
(`Cslib.Logic.PL.PC.nDivisionIndicator_mul_eq_zero_iff`). The space `a B^{≤j}_{F₀}` of the report
is the image of the functions of degree at most `j` under multiplication by `χ a`.

* **The Hilbert function.** On these points, the monomials of the *partial transversals*, the sets
  of variables meeting every part at most once (`Cslib.Logic.PL.PC.IsPartialTransversal`), are
  linearly independent, and the other monomials vanish. So `B^{≤j}_{F₀}` has dimension
  `H(j) = ∑_{i ≤ j} C(n, i) h^i` (`Cslib.Logic.PL.PC.finrank_map_mulLeft_nDivisionIndicator`).
* **Lemma 4.11**, normalised rank monotonicity: for every `a`, the ratio
  `dim (a B^{≤j}_{F₀}) / H(j)` does not increase with `j`
  (`Cslib.Logic.PL.PC.finrank_map_mulLeft_mul_nDivisionHilbert_le`).

## Implementation notes

The report proves Lemma 4.11 with the standard monomials of the ideal of the functions vanishing
where `a = 1`, for a degree-compatible monomial order. Here they are the *greedy* basis: order the
partial transversals by the key `S ↦ ∑_{v ∈ S} (2^N + 2^{e v})`, for an enumeration `e` of the
variables, which is graded and additive on disjoint sets, and keep a transversal `S` when `a` times
its monomial is not in the span of the smaller ones. These span `a B^{≤j}_{F₀}` independently, so
the kept transversals of size at most `j` number `dim (a B^{≤j}_{F₀})`, and they are closed under
subsets because multiplying by a monomial preserves the order. The double count of the report then
gives `i c_i ≤ (n - i + 1) h c_{i-1}` for the numbers `c_i` of kept transversals of size `i`, with
equality for all partial transversals, whose number of size `i` is `C(n, i) h^i`.

## Main definitions

* `Cslib.Logic.PL.PC.nDivisionAxioms`, `Cslib.Logic.PL.PC.nDivisionIdeal`: the background.
* `Cslib.Logic.PL.PC.nDivisionPoints`, `Cslib.Logic.PL.PC.nDivisionIndicator`: its common zeros.
* `Cslib.Logic.PL.PC.IsPartialTransversal`: sets of variables meeting every part at most once.
* `Cslib.Logic.PL.PC.nDivisionHilbert`: `H(j) = ∑_{i ≤ j} C(n, i) h^i`.

## Main results

* `Cslib.Logic.PL.PC.mem_nDivisionIdeal_iff`,
  `Cslib.Logic.PL.PC.nDivisionIndicator_mul_eq_zero_iff`: the ideal is the functions vanishing on
  the points of the division.
* `Cslib.Logic.PL.PC.exists_mem_lowDegree_card_indicator`: every point of the division has an
  indicator of degree at most `n` on the points of the division.
* `Cslib.Logic.PL.PC.linearIndependent_nDivisionIndicator_mul_monomial`: the monomials of partial
  transversals are linearly independent on the points of the division.
* `Cslib.Logic.PL.PC.finrank_map_mulLeft_nDivisionIndicator`: the Hilbert function.
* `Cslib.Logic.PL.PC.finrank_map_mulLeft_mul_nDivisionHilbert_le`: Lemma 4.11.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Section 4.2.
* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*][ImpagliazzoPudlakSgall1999]
-/

public section

namespace Cslib.Logic.PL.PC

open Finset Module Submodule Cslib.BitString

variable {ι κ : Type*}

/-! ### The background -/

section Background

variable [DecidableEq ι] [DecidableEq κ]

variable (ι κ) in
/-- The **`n`-division axioms** on the variables `ι × κ`, split into the parts `{i} × κ`: the
products of two distinct variables of one part. -/
@[expose] def nDivisionAxioms : Set ((ι × κ → Bool) → ZMod 2) :=
  {g | ∃ i t t', t ≠ t' ∧ g = monomial (ZMod 2) {(i, t), (i, t')}}

variable (ι κ) in
/-- The ideal generated by the `n`-division axioms, the background of Theorem 4.5 of
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026]. -/
@[expose] def nDivisionIdeal : Ideal ((ι × κ → Bool) → ZMod 2) :=
  Ideal.span (nDivisionAxioms ι κ)

end Background

variable (ι κ) in
/-- The **points of the `n`-division**: the assignments with at most one true variable in each
part. -/
@[expose] def nDivisionPoints : Set (ι × κ → Bool) :=
  {x | ∀ i t t', x (i, t) = true → x (i, t') = true → t = t'}

variable (ι κ) in
/-- The indicator of the points of the `n`-division. Multiplying by it is the quotient map by the
`n`-division ideal (`Cslib.Logic.PL.PC.nDivisionIndicator_mul_eq_zero_iff`). -/
noncomputable def nDivisionIndicator : (ι × κ → Bool) → ZMod 2 :=
  (nDivisionPoints ι κ).indicator 1

/-- A set of variables is a **partial transversal** of the parts if it meets every part at most
once. -/
@[expose] def IsPartialTransversal (S : Finset (ι × κ)) : Prop :=
  ∀ v ∈ S, ∀ v' ∈ S, v.1 = v'.1 → v = v'

instance [DecidableEq ι] [DecidableEq κ] : DecidablePred (IsPartialTransversal (ι := ι) (κ := κ)) :=
  fun S => by unfold IsPartialTransversal; infer_instance

/-- The **Hilbert function** of the `n`-division with parts of size `h`:
`H(k) = ∑_{i ≤ k} C(n, i) h^i`, the dimension of the functions of degree at most `k` on the points
of the division. -/
@[expose] def nDivisionHilbert (n h k : ℕ) : ℕ :=
  ∑ i ∈ range (k + 1), n.choose i * h ^ i

theorem nDivisionIndicator_of_mem {x : ι × κ → Bool} (hx : x ∈ nDivisionPoints ι κ) :
    nDivisionIndicator ι κ x = 1 :=
  Set.indicator_of_mem hx _

theorem nDivisionIndicator_of_notMem {x : ι × κ → Bool} (hx : x ∉ nDivisionPoints ι κ) :
    nDivisionIndicator ι κ x = 0 :=
  Set.indicator_of_notMem hx _

/-- The indicator of the points of the `n`-division is idempotent. -/
@[simp] theorem nDivisionIndicator_mul_self :
    nDivisionIndicator ι κ * nDivisionIndicator ι κ = nDivisionIndicator ι κ := by
  funext x
  by_cases hx : x ∈ nDivisionPoints ι κ
  · simp [nDivisionIndicator_of_mem hx]
  · simp [nDivisionIndicator_of_notMem hx]

section Ideal

variable [DecidableEq ι] [DecidableEq κ]

/-- A product of two distinct variables of one part vanishes on the points of the division. -/
private theorem monomial_pair_eq_zero {x : ι × κ → Bool} (hx : x ∈ nDivisionPoints ι κ) {i : ι}
    {t t' : κ} (h : t ≠ t') : monomial (ZMod 2) {(i, t), (i, t')} x = 0 := by
  rw [monomial_apply, ite_eq_right_iff]
  intro hall
  exfalso
  exact h (hx i t t' (hall _ (by simp)) (hall _ (by simp)))

/-- The common zeros of the `n`-division ideal are the points of the division. -/
theorem forall_mem_nDivisionIdeal_eq_zero_iff {x : ι × κ → Bool} :
    (∀ e ∈ nDivisionIdeal ι κ, e x = 0) ↔ x ∈ nDivisionPoints ι κ := by
  constructor
  · intro h i t t' ht ht'
    by_contra hne
    have hzero := h _ (Ideal.subset_span ⟨i, t, t', hne, rfl⟩)
    rw [monomial_apply, ite_eq_left_iff.2 fun h => (h (by simp [ht, ht'])).elim] at hzero
    exact one_ne_zero hzero
  · intro hx e he
    have hle : nDivisionIdeal ι κ ≤
        RingHom.ker (Pi.evalRingHom (fun _ : ι × κ → Bool => ZMod 2) x) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, t, t', hne, rfl⟩
      exact RingHom.mem_ker.2 (monomial_pair_eq_zero hx hne)
    exact RingHom.mem_ker.1 (hle he)

/-- **The `n`-division ideal is the functions vanishing on the points of the division.** -/
theorem mem_nDivisionIdeal_iff [Finite ι] [Finite κ] {f : (ι × κ → Bool) → ZMod 2} :
    f ∈ nDivisionIdeal ι κ ↔ ∀ x ∈ nDivisionPoints ι κ, f x = 0 :=
  ⟨fun hf _ hx => forall_mem_nDivisionIdeal_eq_zero_iff.2 hx f hf,
    fun hf => SemanticPC.mem_ideal_of_forall_eq_zero fun x hx =>
    hf x (forall_mem_nDivisionIdeal_eq_zero_iff.1 hx)⟩

/-- **Multiplication by the indicator of the points is the quotient map**: its kernel is the
`n`-division ideal. -/
theorem nDivisionIndicator_mul_eq_zero_iff [Finite ι] [Finite κ]
    {f : (ι × κ → Bool) → ZMod 2} : nDivisionIndicator ι κ * f = 0 ↔ f ∈ nDivisionIdeal ι κ := by
  rw [mem_nDivisionIdeal_iff, funext_iff]
  refine forall_congr' fun x => ?_
  by_cases hx : x ∈ nDivisionPoints ι κ
  · simp [nDivisionIndicator_of_mem hx, hx]
  · simp [nDivisionIndicator_of_notMem hx, hx]

end Ideal

/-! ### Point indicators -/

/-- **Point indicators of degree `n`.** A point `x` of the division has an indicator of degree at
most `n = |ι|` on the points of the division: the product over the parts `i` of
`∑ t, x(i, t) y(i, t) + (1 + ∑ t, x(i, t)) (1 + ∑ t, y(i, t))`, a function of `y` of degree at
most `1` that is `1` exactly when `y` agrees with `x` on the part. -/
theorem exists_mem_lowDegree_card_indicator [Fintype ι] [Finite κ] {x : ι × κ → Bool}
    (hx : x ∈ nDivisionPoints ι κ) :
    ∃ χ ∈ lowDegree (ZMod 2) (ι × κ) (Fintype.card ι),
      χ x = 1 ∧ ∀ y ∈ nDivisionPoints ι κ, y ≠ x → χ y = 0 := by
  classical
  have := Fintype.ofFinite κ
  let Y (v : ι × κ) : (ι × κ → Bool) → ZMod 2 := fun y => bitVal (ZMod 2) (y v)
  let ψ (i : ι) : (ι × κ → Bool) → ZMod 2 :=
    ∑ t, bitVal (ZMod 2) (x (i, t)) • Y (i, t) +
      (1 + ∑ t, bitVal (ZMod 2) (x (i, t))) • (1 + ∑ t, Y (i, t))
  have hψ (i : ι) : ψ i ∈ lowDegree (ZMod 2) (ι × κ) 1 :=
    add_mem (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (bitVal_mem_lowDegree _))
      (Submodule.smul_mem _ _ (add_mem (one_mem_lowDegree 1)
        (Submodule.sum_mem _ fun t _ => bitVal_mem_lowDegree _)))
  have hval (y : ι × κ → Bool) (i : ι) : ψ i y =
      ∑ t, bitVal (ZMod 2) (x (i, t)) * bitVal (ZMod 2) (y (i, t)) +
        (1 + ∑ t, bitVal (ZMod 2) (x (i, t))) * (1 + ∑ t, bitVal (ZMod 2) (y (i, t))) := by
    simp only [ψ, Y, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.one_apply, smul_eq_mul]
  refine ⟨∏ i, ψ i, by simpa using prod_mem_lowDegree univ fun i _ => hψ i, ?_, fun y hy hyx => ?_⟩
  · rw [Finset.prod_apply]
    refine prod_eq_one fun i _ => ?_
    rw [hval]
    simp only [show ∀ b, bitVal (ZMod 2) b * bitVal (ZMod 2) b = bitVal (ZMod 2) b by decide]
    generalize ∑ t, bitVal (ZMod 2) (x (i, t)) = a
    revert a
    decide
  obtain ⟨⟨i, t⟩, hv⟩ : ∃ v, y v ≠ x v := by
    by_contra! h
    exact hyx (funext h)
  have h0 (a b : κ → Bool) (ha : ∀ s s', a s = true → a s' = true → s = s') (hat : a t = true)
      (hbt : b t = false) :
      ∑ s, bitVal (ZMod 2) (a s) * bitVal (ZMod 2) (b s) +
        (1 + ∑ s, bitVal (ZMod 2) (a s)) * (1 + ∑ s, bitVal (ZMod 2) (b s)) = 0 := by
    have h1 : ∑ s, bitVal (ZMod 2) (a s) * bitVal (ZMod 2) (b s) = 0 :=
      sum_eq_zero fun s _ => by
        cases has : a s
        · simp
        · rw [ha s t has hat, hbt, bitVal_false, mul_zero]
    have h2 : ∑ s, bitVal (ZMod 2) (a s) = 1 := by
      rw [sum_eq_single t (fun s _ hs => by
        cases has : a s
        · exact bitVal_false
        · exact (hs (ha s t has hat)).elim) (by simp), hat, bitVal_true]
    rw [h1, h2, show (1 + 1 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
  rw [Finset.prod_apply]
  refine prod_eq_zero (mem_univ i) ?_
  rw [hval]
  cases hxt : x (i, t) <;> cases hyt : y (i, t)
  · exact (hv (hyt.trans hxt.symm)).elim
  · simpa only [mul_comm] using h0 (fun s => y (i, s)) (fun s => x (i, s)) (hy i) hyt hxt
  · exact h0 (fun s => x (i, s)) (fun s => y (i, s)) (hx i) hxt hyt
  · exact (hv (hyt.trans hxt.symm)).elim

/-! ### Partial transversals -/

section Transversal

/-- The monomial of a set meeting some part twice vanishes on the points of the division. -/
theorem monomial_eq_zero_of_not_isPartialTransversal {S : Finset (ι × κ)}
    (hS : ¬IsPartialTransversal S) {x : ι × κ → Bool} (hx : x ∈ nDivisionPoints ι κ) :
    monomial (ZMod 2) S x = 0 := by
  rw [monomial_apply, ite_eq_right_iff]
  intro hall
  exact (hS fun ⟨i, t⟩ hv ⟨i', t'⟩ hv' hvv' => by
    obtain rfl : i = i' := hvv'
    rw [hx i t t' (hall _ hv) (hall _ hv')]).elim

/-- A function vanishing off the points of the division annihilates the monomial of every set
meeting some part twice. -/
private theorem mul_monomial_eq_zero_of_not_isPartialTransversal {a : (ι × κ → Bool) → ZMod 2}
    (ha : ∀ x ∉ nDivisionPoints ι κ, a x = 0) {S : Finset (ι × κ)}
    (hS : ¬IsPartialTransversal S) : a * monomial (ZMod 2) S = 0 := by
  funext x
  by_cases hx : x ∈ nDivisionPoints ι κ
  · rw [Pi.mul_apply, monomial_eq_zero_of_not_isPartialTransversal hS hx, mul_zero, Pi.zero_apply]
  · rw [Pi.mul_apply, ha x hx, zero_mul, Pi.zero_apply]

private theorem IsPartialTransversal.mono {S T : Finset (ι × κ)} (hS : IsPartialTransversal S)
    (hTS : T ⊆ S) : IsPartialTransversal T :=
  fun v hv v' hv' => hS v (hTS hv) v' (hTS hv')

/-- The assignment whose true variables are those of `S`. -/
private def pointOf [DecidableEq ι] [DecidableEq κ] (S : Finset (ι × κ)) : ι × κ → Bool :=
  fun v => decide (v ∈ S)

private theorem pointOf_mem [DecidableEq ι] [DecidableEq κ] {S : Finset (ι × κ)}
    (hS : IsPartialTransversal S) : pointOf S ∈ nDivisionPoints ι κ := fun i t t' ht ht' => by
  simp only [pointOf, decide_eq_true_eq] at ht ht'
  exact congrArg Prod.snd (hS _ ht _ ht' rfl)

private theorem monomial_pointOf [DecidableEq ι] [DecidableEq κ] (S T : Finset (ι × κ)) :
    monomial (ZMod 2) T (pointOf S) = if T ⊆ S then 1 else 0 := by
  rw [monomial_apply]
  simp only [pointOf, decide_eq_true_eq]
  rfl

/-- **The monomials of partial transversals are linearly independent on the points of the
division**: evaluate a vanishing combination at the point of a transversal of least size with a
nonzero coefficient. -/
theorem linearIndependent_nDivisionIndicator_mul_monomial :
    LinearIndependent (ZMod 2) fun S : {S : Finset (ι × κ) // IsPartialTransversal S} =>
      nDivisionIndicator ι κ * monomial (ZMod 2) S.val := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  obtain ⟨S₀, hS₀, hmin⟩ := (s.filter (g · ≠ 0)).exists_min_image (fun S => #S.val)
    ⟨i, mem_filter.2 ⟨hi, hgi⟩⟩
  rw [mem_filter] at hS₀
  have hx := congrFun hsum (pointOf S₀.val)
  rw [Finset.sum_apply, Pi.zero_apply, sum_eq_single S₀] at hx
  · rw [Pi.smul_apply, Pi.mul_apply, nDivisionIndicator_of_mem (pointOf_mem S₀.property),
      monomial_pointOf, ite_eq_left_iff.2 fun h => (h subset_rfl).elim, mul_one, smul_eq_mul,
      mul_one] at hx
    exact hS₀.2 hx
  · intro b hb hne
    by_cases hgb : g b = 0
    · rw [hgb, zero_smul, Pi.zero_apply]
    have hcard := hmin b (mem_filter.2 ⟨hb, hgb⟩)
    have hns : ¬b.val ⊆ S₀.val := fun hsub =>
      hne (Subtype.ext (eq_of_subset_of_card_le hsub hcard))
    rw [Pi.smul_apply, Pi.mul_apply, monomial_pointOf,
      ite_eq_right_iff.2 fun h => (hns h).elim, mul_zero, smul_zero]
  · exact fun h => absurd hS₀.1 h

/-- Adding a variable of a part that a partial transversal does not meet gives a partial
transversal. -/
private theorem isPartialTransversal_insert [DecidableEq ι] [DecidableEq κ]
    {T : Finset (ι × κ)} (hT : IsPartialTransversal T) {v : ι × κ}
    (hv : v.1 ∉ T.image Prod.fst) : IsPartialTransversal (insert v T) := by
  have hv' : ∀ w ∈ T, w.1 ≠ v.1 := fun w hw h => hv (mem_image.2 ⟨w, hw, h⟩)
  intro a ha b hb hab
  rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
  · rfl
  · exact absurd hab.symm (hv' b hb')
  · exact absurd hab (hv' a ha')
  · exact hT a ha' b hb' hab

/-- A partial transversal one larger than a subset `T` adds a variable of a part `T` does not
meet. -/
private theorem exists_eq_insert [DecidableEq ι] [DecidableEq κ] {S T : Finset (ι × κ)}
    (hS : IsPartialTransversal S) (hTS : T ⊆ S) (hcard : #T + 1 = #S) :
    ∃ v, v ∉ T ∧ v.1 ∉ T.image Prod.fst ∧ insert v T = S := by
  obtain ⟨v, hvT, rfl⟩ := exists_eq_insert_iff.2 ⟨hTS, hcard⟩
  refine ⟨v, hvT, fun h => ?_, rfl⟩
  obtain ⟨w, hw, hwv⟩ := mem_image.1 h
  exact hvT (hS w (mem_insert_of_mem hw) v (mem_insert_self v T) hwv ▸ hw)

variable [Fintype ι] [Fintype κ]

/-- The partial transversals. -/
private def transversals [DecidableEq ι] [DecidableEq κ] : Finset (Finset (ι × κ)) :=
  univ.filter IsPartialTransversal

private theorem mem_transversals [DecidableEq ι] [DecidableEq κ] {S : Finset (ι × κ)} :
    S ∈ transversals ↔ IsPartialTransversal S := by
  simp [transversals]

/-- The variables in parts that a partial transversal does not meet. -/
private theorem card_free [DecidableEq ι] {T : Finset (ι × κ)} (hT : IsPartialTransversal T) :
    #{v : ι × κ | v.1 ∉ T.image Prod.fst} = (Fintype.card ι - #T) * Fintype.card κ := by
  have heq : ({v : ι × κ | v.1 ∉ T.image Prod.fst} : Finset (ι × κ)) =
      (univ \ T.image Prod.fst) ×ˢ univ := by
    ext v
    simp
  rw [heq, card_product, card_univ_sdiff, card_univ,
    card_image_of_injOn fun v hv v' hv' h => hT v hv v' hv' h]

/-- **The double count of Lemma 4.11** for a family `𝒞` of partial transversals closed under
subsets: a member of size `i + 1` has `i + 1` subsets of size `i`, and a member of size `i` has at
most `(n - i) h` supersets of size `i + 1`. -/
private theorem card_filter_succ_mul_le {𝒞 : Finset (Finset (ι × κ))}
    (h𝒞 : ∀ S ∈ 𝒞, IsPartialTransversal S) (hdown : ∀ S ∈ 𝒞, ∀ T ⊆ S, T ∈ 𝒞) (i : ℕ) :
    #{S ∈ 𝒞 | #S = i + 1} * (i + 1) ≤
      #{S ∈ 𝒞 | #S = i} * ((Fintype.card ι - i) * Fintype.card κ) := by
  classical
  refine card_mul_le_card_mul (fun S T => T ⊆ S) (fun S hS => ?_) (fun T hT => ?_)
  · rw [mem_filter] at hS
    calc i + 1 = #(S.image S.erase) := by rw [card_image_of_injOn (erase_injOn S), hS.2]
      _ ≤ _ := card_le_card fun T hT => by
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hT
        rw [mem_bipartiteAbove, mem_filter]
        exact ⟨⟨hdown S hS.1 _ (erase_subset v S), by rw [card_erase_of_mem hv, hS.2]; rfl⟩,
          erase_subset v S⟩
  · rw [mem_filter] at hT
    calc _ ≤ #(({v : ι × κ | v.1 ∉ T.image Prod.fst} : Finset (ι × κ)).image (insert · T)) :=
          card_le_card fun S hS => by
            rw [mem_bipartiteBelow, mem_filter] at hS
            obtain ⟨v, -, hv, rfl⟩ := exists_eq_insert (h𝒞 S hS.1.1) hS.2 (by omega)
            exact mem_image.2 ⟨v, by simpa using hv, rfl⟩
      _ ≤ _ := card_image_le.trans (by rw [card_free (h𝒞 T hT.1), hT.2])

/-- The reverse double count for all partial transversals: a transversal of size `i` has exactly
`(n - i) h` supersets of size `i + 1`, and a transversal of size `i + 1` at most `i + 1` subsets
of size `i`. -/
private theorem card_transversals_mul_le [DecidableEq ι] [DecidableEq κ] (i : ℕ) :
    #{S ∈ transversals (ι := ι) (κ := κ) | #S = i} * ((Fintype.card ι - i) * Fintype.card κ) ≤
      #{S ∈ transversals (ι := ι) (κ := κ) | #S = i + 1} * (i + 1) := by
  refine card_mul_le_card_mul (fun T S => T ⊆ S) (fun T hT => ?_) (fun S hS => ?_)
  · rw [mem_filter, mem_transversals] at hT
    have hinj : Set.InjOn (insert · T)
        (({v : ι × κ | v.1 ∉ T.image Prod.fst} : Finset (ι × κ)) : Set (ι × κ)) := by
      intro v hv v' hv' h
      have hvT : v ∉ T := fun h' => (by simpa using hv : v.1 ∉ T.image Prod.fst)
        (mem_image_of_mem _ h')
      exact (insert_inj hvT).1 h
    calc _ = #(({v : ι × κ | v.1 ∉ T.image Prod.fst} : Finset (ι × κ)).image (insert · T)) := by
          rw [card_image_of_injOn hinj, card_free hT.1, hT.2]
      _ ≤ _ := card_le_card fun S hS => by
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hS
        have hv' : v.1 ∉ T.image Prod.fst := by simpa using hv
        have hvT : v ∉ T := fun h' => hv' (mem_image_of_mem _ h')
        rw [mem_bipartiteAbove, mem_filter, mem_transversals, card_insert_of_notMem hvT, hT.2]
        exact ⟨⟨isPartialTransversal_insert hT.1 hv', rfl⟩, subset_insert v T⟩
  · rw [mem_filter, mem_transversals] at hS
    calc _ ≤ #(S.image S.erase) := card_le_card fun T hT => by
          rw [mem_bipartiteBelow, mem_filter] at hT
          obtain ⟨v, hvT, -, rfl⟩ := exists_eq_insert hS.1 hT.2 (by omega)
          exact mem_image.2 ⟨v, mem_insert_self v T, erase_insert hvT⟩
      _ ≤ i + 1 := card_image_le.trans hS.2.le

/-- Exact double count for all partial transversals of size `i` and `i + 1`. -/
private theorem card_transversals_succ_mul [DecidableEq ι] [DecidableEq κ] (i : ℕ) :
    #{S ∈ transversals (ι := ι) (κ := κ) | #S = i + 1} * (i + 1) =
      #{S ∈ transversals (ι := ι) (κ := κ) | #S = i} * ((Fintype.card ι - i) * Fintype.card κ) :=
  le_antisymm
    (card_filter_succ_mul_le (fun _ => mem_transversals.1)
      (fun _ hS _ hT => mem_transversals.2 ((mem_transversals.1 hS).mono hT)) i)
    (card_transversals_mul_le i)

/-- **The partial transversals of size `i` number `C(n, i) h^i`.** -/
private theorem card_transversals_eq [DecidableEq ι] [DecidableEq κ] (i : ℕ) :
    #{S ∈ transversals (ι := ι) (κ := κ) | #S = i} =
      (Fintype.card ι).choose i * Fintype.card κ ^ i := by
  induction i with
  | zero =>
    have : ({S ∈ transversals (ι := ι) (κ := κ) | #S = 0} : Finset _) = {∅} := by
      ext S
      simp only [mem_filter, mem_transversals, card_eq_zero, mem_singleton]
      exact ⟨(·.2), fun h => ⟨h ▸ fun _ hv => absurd hv (notMem_empty _), h⟩⟩
    rw [this]
    simp
  | succ i ih =>
    have hch := Nat.choose_succ_right_eq (Fintype.card ι) i
    refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos i) ?_
    rw [card_transversals_succ_mul, ih]
    calc (Fintype.card ι).choose i * Fintype.card κ ^ i *
          ((Fintype.card ι - i) * Fintype.card κ)
        = (Fintype.card ι).choose i * (Fintype.card ι - i) * Fintype.card κ ^ (i + 1) := by ring
      _ = (Fintype.card ι).choose (i + 1) * Fintype.card κ ^ (i + 1) * (i + 1) := by
          rw [← hch]
          ring

/-- Counting a family of sets by size. -/
private theorem card_filter_card_le_eq_sum {α : Type*} (𝒞 : Finset (Finset α)) (j : ℕ) :
    #{S ∈ 𝒞 | #S ≤ j} = ∑ i ∈ range (j + 1), #{S ∈ 𝒞 | #S = i} := by
  classical
  rw [card_eq_sum_card_fiberwise (f := card) (t := range (j + 1))
    fun S hS => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hS).2)]
  refine sum_congr rfl fun i hi => congrArg card ?_
  ext S
  simp only [mem_filter, mem_range] at hi ⊢
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩

/-- Multiplying the functions of degree at most `j` by a function vanishing off the points of the
division spans the same space as multiplying the monomials of partial transversals of size at most
`j`. -/
private theorem map_mulLeft_lowDegree_eq_span [DecidableEq ι] [DecidableEq κ]
    {a : (ι × κ → Bool) → ZMod 2} (ha : ∀ x ∉ nDivisionPoints ι κ, a x = 0) (j : ℕ) :
    (lowDegree (ZMod 2) (ι × κ) j).map (LinearMap.mulLeft (ZMod 2) a) =
      span (ZMod 2) ((fun S => a * monomial (ZMod 2) S) ''
        ↑({S ∈ transversals | #S ≤ j} : Finset (Finset (ι × κ)))) := by
  rw [lowDegree, Submodule.map_span, Set.image_image]
  simp only [LinearMap.mulLeft_apply]
  refine le_antisymm (span_le.2 ?_) (span_mono ?_)
  · rintro _ ⟨S, hS, rfl⟩
    by_cases hT : IsPartialTransversal S
    · exact subset_span ⟨S, by simpa [mem_transversals, hT] using hS, rfl⟩
    · change a * monomial (ZMod 2) S ∈ _
      rw [mul_monomial_eq_zero_of_not_isPartialTransversal ha hT]
      exact zero_mem _
  · rintro _ ⟨S, hS, rfl⟩
    exact ⟨S, by simpa using (mem_filter.1 hS).2, rfl⟩

/-- **The Hilbert function of the `n`-division**: the functions of degree at most `j` on the points
of the division form a space of dimension `H(j) = ∑_{i ≤ j} C(n, i) h^i`. -/
theorem finrank_map_mulLeft_nDivisionIndicator (j : ℕ) :
    finrank (ZMod 2) ((lowDegree (ZMod 2) (ι × κ) j).map
        (LinearMap.mulLeft (ZMod 2) (nDivisionIndicator ι κ))) =
      nDivisionHilbert (Fintype.card ι) (Fintype.card κ) j := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [map_mulLeft_lowDegree_eq_span (fun x hx => nDivisionIndicator_of_notMem hx)]
  set 𝒯 : Finset (Finset (ι × κ)) := {S ∈ transversals | #S ≤ j} with h𝒯
  have hli : LinearIndependent (ZMod 2) fun S : 𝒯 =>
      nDivisionIndicator ι κ * monomial (ZMod 2) S.val :=
    linearIndependent_nDivisionIndicator_mul_monomial.comp
      (fun S : 𝒯 => ⟨S.val, mem_transversals.1 (mem_filter.1 S.property).1⟩)
      fun S T h => Subtype.ext
        (congrArg (fun x : {S : Finset (ι × κ) // IsPartialTransversal S} => x.val) h)
  have hrange : (fun S => nDivisionIndicator ι κ * monomial (ZMod 2) S) '' ↑𝒯 =
      Set.range fun S : 𝒯 => nDivisionIndicator ι κ * monomial (ZMod 2) S.val :=
    Set.image_eq_range _ _
  rw [hrange, finrank_span_eq_card hli, Fintype.card_coe, h𝒯, card_filter_card_le_eq_sum,
    nDivisionHilbert]
  exact sum_congr rfl fun i _ => card_transversals_eq i

end Transversal

/-! ### Greedy bases -/

section Greedy

variable {K M α : Type*} [Field K] [AddCommGroup M] [Module K M]

variable (K) in
open scoped Classical in
/-- The greedy choice among vectors `u a`, `a ∈ s`, in increasing order of `key`: the indices whose
vector is not in the span of the vectors of smaller key. -/
private noncomputable def greedy (s : Finset α) (key : α → ℕ) (u : α → M) : Finset α :=
  s.filter fun a => u a ∉ span K (u '' {b | b ∈ s ∧ key b < key a})

private theorem mem_greedy {s : Finset α} {key : α → ℕ} {u : α → M} {a : α} :
    a ∈ greedy K s key u ↔ a ∈ s ∧ u a ∉ span K (u '' {b | b ∈ s ∧ key b < key a}) := by
  classical
  rw [greedy, mem_filter]

private theorem greedy_subset {s : Finset α} {key : α → ℕ} {u : α → M} :
    greedy K s key u ⊆ s :=
  fun _ ha => (mem_greedy.1 ha).1

/-- The greedy vectors are linearly independent. -/
private theorem linearIndepOn_greedy {s : Finset α} {key : α → ℕ}
    (hkey : Set.InjOn key s) (u : α → M) :
    LinearIndepOn K u (greedy K s key u : Set α) := by
  classical
  suffices h : ∀ t : Finset α, t ⊆ greedy K s key u → LinearIndepOn K u (t : Set α) from
    h _ subset_rfl
  intro t
  refine Finset.induction_on_max_value (motive := fun t => t ⊆ greedy K s key u →
    LinearIndepOn K u (t : Set α)) key t ?_ ?_
  · intro _
    rw [coe_empty]
    exact linearIndepOn_empty K u
  · intro a t hat hmax ih hsub
    have ha := mem_greedy.1 (hsub (mem_insert_self a t))
    rw [coe_insert, linearIndepOn_insert (by simpa using hat)]
    refine ⟨ih ((subset_insert a t).trans hsub), fun hspan => ha.2 (span_mono ?_ hspan)⟩
    rintro _ ⟨b, hb, rfl⟩
    have hbs : b ∈ s := greedy_subset (hsub (mem_insert_of_mem hb))
    refine ⟨b, ⟨hbs, lt_of_le_of_ne (hmax b hb) fun h => hat ?_⟩, rfl⟩
    rwa [← hkey hbs ha.1 h]

/-- Every vector is spanned by the greedy vectors of key at most its own. -/
private theorem mem_span_greedy {s : Finset α} {key : α → ℕ} {u : α → M} {a : α} (ha : a ∈ s) :
    u a ∈ span K (u '' {b | b ∈ greedy K s key u ∧ key b ≤ key a}) := by
  induction hk : key a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases hg : a ∈ greedy K s key u
    · exact subset_span ⟨a, ⟨hg, hk.le⟩, rfl⟩
    have hspan : u a ∈ span K (u '' {b | b ∈ s ∧ key b < key a}) := by
      by_contra hn
      exact hg (mem_greedy.2 ⟨ha, hn⟩)
    refine span_le.2 ?_ hspan
    rintro _ ⟨b, ⟨hbs, hb⟩, rfl⟩
    refine span_mono ?_ (ih (key b) (hk ▸ hb) hbs rfl)
    rintro _ ⟨c, ⟨hc, hcb⟩, rfl⟩
    exact ⟨c, ⟨hc, by omega⟩, rfl⟩

/-- **The greedy basis.** For a set `P` of indices closed downwards under `key`, the vectors of `P`
span a space whose dimension is the number of greedy indices in `P`. -/
private theorem finrank_span_eq_card_greedy [DecidableEq α] {s P : Finset α} {key : α → ℕ}
    (hkey : Set.InjOn key s) (u : α → M) (hPs : P ⊆ s)
    (hP : ∀ a ∈ P, ∀ b ∈ s, key b < key a → b ∈ P) :
    finrank K (span K (u '' P)) = #{a ∈ greedy K s key u | a ∈ P} := by
  classical
  have hspan : span K (u '' P) = span K (u '' ↑({a ∈ greedy K s key u | a ∈ P} : Finset α)) := by
    refine le_antisymm (span_le.2 ?_) (span_mono (Set.image_mono fun a ha => ?_))
    · rintro _ ⟨a, ha, rfl⟩
      refine span_mono ?_ (mem_span_greedy (s := s) (key := key) (u := u) (hPs ha))
      rintro _ ⟨b, ⟨hb, hba⟩, rfl⟩
      refine ⟨b, ?_, rfl⟩
      rw [coe_filter, Set.mem_ofPred_eq]
      refine ⟨hb, ?_⟩
      rcases hba.lt_or_eq with hlt | heq
      · exact hP a ha b (greedy_subset hb) hlt
      · rwa [hkey (greedy_subset hb) (hPs ha) heq]
    · exact (mem_filter.1 ha).2
  have hli : LinearIndepOn K u (↑({a ∈ greedy K s key u | a ∈ P} : Finset α) : Set α) :=
    (linearIndepOn_greedy hkey u).mono (coe_subset.2 (filter_subset _ _))
  rw [hspan, Set.image_eq_range]
  exact (finrank_span_eq_card hli).trans (Fintype.card_coe _)

end Greedy

/-! ### Normalised rank monotonicity -/

section Monotone

variable [Fintype ι] [Fintype κ]

/-- The weight of a set of variables: graded by size, and additive on disjoint sets. -/
private noncomputable def key (S : Finset (ι × κ)) : ℕ :=
  ∑ v ∈ S, (2 ^ Fintype.card (ι × κ) + 2 ^ (Fintype.equivFin (ι × κ) v : ℕ))

/-- The enumeration of the variables used by `key`. -/
private noncomputable def enum : ι × κ ↪ ℕ :=
  (Fintype.equivFin (ι × κ)).toEmbedding.trans Fin.valEmbedding

private theorem key_eq (S : Finset (ι × κ)) :
    key S = #S * 2 ^ Fintype.card (ι × κ) + ∑ i ∈ S.map enum, 2 ^ i := by
  rw [key, sum_add_distrib, sum_const, smul_eq_mul, sum_map]
  rfl

private theorem geomSum_map_enum_lt (S : Finset (ι × κ)) :
    ∑ i ∈ S.map enum, 2 ^ i < 2 ^ Fintype.card (ι × κ) :=
  Nat.geomSum_lt le_rfl fun i hi => by
    obtain ⟨v, -, rfl⟩ := mem_map.1 hi
    exact (Fintype.equivFin (ι × κ) v).isLt

private theorem key_lt_of_card_lt {S T : Finset (ι × κ)} (h : #S < #T) : key S < key T := by
  have h₁ := geomSum_map_enum_lt S
  have h₂ : (#S + 1) * 2 ^ Fintype.card (ι × κ) ≤ #T * 2 ^ Fintype.card (ι × κ) :=
    Nat.mul_le_mul_right _ h
  rw [add_mul, one_mul] at h₂
  rw [key_eq, key_eq]
  omega

private theorem card_le_of_key_lt {S T : Finset (ι × κ)} (h : key T < key S) : #T ≤ #S :=
  not_lt.1 fun h' => (key_lt_of_card_lt h').not_gt h

private theorem key_injective : Function.Injective (key (ι := ι) (κ := κ)) := by
  intro S T h
  have hcard : #S = #T := by
    rcases lt_trichotomy #S #T with hlt | heq | hgt
    · exact absurd h (key_lt_of_card_lt hlt).ne
    · exact heq
    · exact absurd h (key_lt_of_card_lt hgt).ne'
  rw [key_eq, key_eq, hcard] at h
  have hsum : ∑ i ∈ S.map enum, 2 ^ i = ∑ i ∈ T.map enum, 2 ^ i := by omega
  exact map_injective enum (geomSum_injective le_rfl hsum)

private theorem key_union_le [DecidableEq ι] [DecidableEq κ] (S T : Finset (ι × κ)) :
    key (S ∪ T) ≤ key S + key T := by
  unfold key
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

private theorem key_sdiff_add [DecidableEq ι] [DecidableEq κ] {S T : Finset (ι × κ)}
    (h : T ⊆ S) : key (S \ T) + key T = key S :=
  sum_sdiff h

/-- The standard monomials of `a`: the partial transversals kept by the greedy choice in the order
of `key`. -/
private noncomputable def standard [DecidableEq ι] [DecidableEq κ]
    (a : (ι × κ → Bool) → ZMod 2) : Finset (Finset (ι × κ)) :=
  greedy (ZMod 2) transversals key fun S => a * monomial (ZMod 2) S

/-- **The standard monomials are closed under subsets**: a linear relation for a subset, multiplied
by the monomial of the remaining variables, gives one for the set. -/
private theorem standard_down [DecidableEq ι] [DecidableEq κ] {a : (ι × κ → Bool) → ZMod 2}
    (ha : ∀ x ∉ nDivisionPoints ι κ, a x = 0) {S : Finset (ι × κ)} (hS : S ∈ standard a)
    {T : Finset (ι × κ)} (hTS : T ⊆ S) : T ∈ standard a := by
  obtain ⟨hS𝒯, hSn⟩ := mem_greedy.1 hS
  have hT𝒯 : T ∈ transversals := mem_transversals.2 ((mem_transversals.1 hS𝒯).mono hTS)
  refine mem_greedy.2 ⟨hT𝒯, fun hT => hSn ?_⟩
  have hmul : a * monomial (ZMod 2) S = monomial (ZMod 2) (S \ T) * (a * monomial (ZMod 2) T) := by
    rw [mul_left_comm (monomial (ZMod 2) (S \ T)) a, monomial_mul, sdiff_union_of_subset hTS]
  rw [hmul]
  have hle : span (ZMod 2) ((fun S => a * monomial (ZMod 2) S) ''
      {b | b ∈ transversals ∧ key b < key T}) ≤
      (span (ZMod 2) ((fun S => a * monomial (ZMod 2) S) ''
        {b | b ∈ transversals ∧ key b < key S})).comap
        (LinearMap.mulLeft (ZMod 2) (monomial (ZMod 2) (S \ T))) := by
    refine span_le.2 ?_
    rintro _ ⟨R, ⟨-, hRT⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply,
      mul_left_comm (monomial (ZMod 2) (S \ T)) a, monomial_mul]
    by_cases hU : IsPartialTransversal (S \ T ∪ R)
    · refine subset_span ⟨S \ T ∪ R, ⟨mem_transversals.2 hU, ?_⟩, rfl⟩
      calc key (S \ T ∪ R) ≤ key (S \ T) + key R := key_union_le _ _
        _ < key (S \ T) + key T := by omega
        _ = key S := key_sdiff_add hTS
    · rw [mul_monomial_eq_zero_of_not_isPartialTransversal ha hU]
      exact zero_mem _
  exact hle hT

/-- The dimension of `a B^{≤j}_{F₀}` is the number of standard monomials of size at most `j`. -/
private theorem finrank_map_mulLeft_eq_card_standard [DecidableEq ι] [DecidableEq κ]
    {a : (ι × κ → Bool) → ZMod 2} (ha : ∀ x ∉ nDivisionPoints ι κ, a x = 0) (j : ℕ) :
    finrank (ZMod 2) ((lowDegree (ZMod 2) (ι × κ) j).map (LinearMap.mulLeft (ZMod 2) a)) =
      #{S ∈ standard a | #S ≤ j} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [map_mulLeft_lowDegree_eq_span ha, standard,
    finrank_span_eq_card_greedy key_injective.injOn _ (filter_subset _ _)
      fun S hS T hT hlt => mem_filter.2 ⟨hT, (card_le_of_key_lt hlt).trans (mem_filter.1 hS).2⟩]
  congr 1
  ext S
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, greedy_subset h.1, h.2⟩⟩

/-- From the local inequalities `c (i + 1) (i + 1) ≤ c i m i` and `A (i + 1) (i + 1) = A i m i`,
the ratio `c i / A i` does not increase. -/
private theorem mul_le_mul_of_succ {c A m : ℕ → ℕ} (hc : ∀ i, c (i + 1) * (i + 1) ≤ c i * m i)
    (hA : ∀ i, A (i + 1) * (i + 1) = A i * m i) {l i : ℕ} (hli : l ≤ i) :
    c i * A l ≤ c l * A i := by
  induction i, hli using Nat.le_induction with
  | base => exact le_rfl
  | succ i hli ih =>
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos i)
    calc c (i + 1) * A l * (i + 1) = c (i + 1) * (i + 1) * A l := by ring
      _ ≤ c i * m i * A l := Nat.mul_le_mul_right _ (hc i)
      _ = c i * A l * m i := by ring
      _ ≤ c l * A i * m i := Nat.mul_le_mul_right _ ih
      _ = c l * (A (i + 1) * (i + 1)) := by rw [hA i]; ring
      _ = c l * A (i + 1) * (i + 1) := by ring

/-- **Mediants**: if the ratio `c i / A i` does not increase, neither do the ratios of the partial
sums. -/
private theorem sum_mul_sum_le {c A : ℕ → ℕ} (h : ∀ l i, l ≤ i → c i * A l ≤ c l * A i)
    {j j' : ℕ} (hj : j ≤ j') :
    (∑ i ∈ range (j' + 1), c i) * ∑ i ∈ range (j + 1), A i ≤
      (∑ i ∈ range (j + 1), c i) * ∑ i ∈ range (j' + 1), A i := by
  rw [← sum_range_add_sum_Ico c (by omega : j + 1 ≤ j' + 1),
    ← sum_range_add_sum_Ico A (by omega : j + 1 ≤ j' + 1), add_mul, mul_add]
  refine Nat.add_le_add_left ?_ _
  rw [sum_mul_sum, sum_mul_sum, sum_comm]
  exact sum_le_sum fun l hl => sum_le_sum fun i hi =>
    h l i (by simp only [mem_range, mem_Ico] at hl hi; omega)

/-- **Lemma 4.11** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026], normalised rank
monotonicity. For every function `a`, the ratio of `dim (a B^{≤j}_{F₀})` to `H(j)` does not
increase with `j`: here `a B^{≤j}_{F₀}` is the image of the functions of degree at most `j` under
multiplication by `χ a`, for the indicator `χ` of the points of the `n`-division. -/
theorem finrank_map_mulLeft_mul_nDivisionHilbert_le (a : (ι × κ → Bool) → ZMod 2) {j j' : ℕ}
    (hjj' : j ≤ j') :
    finrank (ZMod 2) ((lowDegree (ZMod 2) (ι × κ) j').map
        (LinearMap.mulLeft (ZMod 2) (nDivisionIndicator ι κ * a))) *
        nDivisionHilbert (Fintype.card ι) (Fintype.card κ) j ≤
      finrank (ZMod 2) ((lowDegree (ZMod 2) (ι × κ) j).map
        (LinearMap.mulLeft (ZMod 2) (nDivisionIndicator ι κ * a))) *
        nDivisionHilbert (Fintype.card ι) (Fintype.card κ) j' := by
  classical
  have ha (x : ι × κ → Bool) (hx : x ∉ nDivisionPoints ι κ) :
      (nDivisionIndicator ι κ * a) x = 0 := by
    rw [Pi.mul_apply, nDivisionIndicator_of_notMem hx, zero_mul]
  have hc (i : ℕ) := card_filter_succ_mul_le
    (fun S hS => mem_transversals.1 (greedy_subset hS)) (fun S hS T hT => standard_down ha hS hT) i
  have hA (i : ℕ) : (Fintype.card ι).choose (i + 1) * Fintype.card κ ^ (i + 1) * (i + 1) =
      (Fintype.card ι).choose i * Fintype.card κ ^ i *
        ((Fintype.card ι - i) * Fintype.card κ) := by
    simpa only [card_transversals_eq] using card_transversals_succ_mul (ι := ι) (κ := κ) i
  rw [finrank_map_mulLeft_eq_card_standard ha, finrank_map_mulLeft_eq_card_standard ha,
    card_filter_card_le_eq_sum, card_filter_card_le_eq_sum, nDivisionHilbert, nDivisionHilbert]
  exact sum_mul_sum_le (fun l i hli => mul_le_mul_of_succ hc hA hli) hjj'

end Monotone

end Cslib.Logic.PL.PC
