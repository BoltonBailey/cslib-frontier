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
    nDivisionIndicator ι κ * nDivisionIndicator ι κ = nDivisionIndicator ι κ :=
  funext fun x => by
    by_cases hx : x ∈ nDivisionPoints ι κ <;> simp [nDivisionIndicator, hx]

section Ideal

variable [DecidableEq ι] [DecidableEq κ]

/-- The common zeros of the `n`-division ideal are the points of the division. -/
theorem forall_mem_nDivisionIdeal_eq_zero_iff {x : ι × κ → Bool} :
    (∀ e ∈ nDivisionIdeal ι κ, e x = 0) ↔ x ∈ nDivisionPoints ι κ :=
  ⟨fun h i t t' ht ht' => by_contra fun hne => one_ne_zero (α := ZMod 2) <| by
    simpa [monomial_apply, ht, ht'] using h _ (Ideal.subset_span ⟨i, t, t', hne, rfl⟩),
   fun hx _ he => ((Ideal.span_le (s := nDivisionAxioms ι κ)
      (I := RingHom.ker (Pi.evalRingHom (fun _ => ZMod 2) x))).2
    fun f ⟨i, t, t', hne, hf⟩ => show f x = 0 by
      rw [hf, monomial_apply, ite_eq_right]
      exact fun hall => hne (hx i t t' (hall _ (by simp)) (hall _ (by simp)))) he⟩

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
  exact forall_congr' fun x => by
    by_cases hx : x ∈ nDivisionPoints ι κ <;> simp [nDivisionIndicator, hx]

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
  have hψ (i : ι) : ∃ f ∈ lowDegree (ZMod 2) (ι × κ) 1, f x = 1 ∧
      ∀ y ∈ nDivisionPoints ι κ, (∃ t, y (i, t) ≠ x (i, t)) → f y = 0 := by
    rcases em (∃ t, x (i, t) = true) with ⟨t, ht⟩ | h
    · exact ⟨fun y => bitVal (ZMod 2) (y (i, t)), bitVal_mem_lowDegree _, by simp [ht],
        fun y hy ⟨s, hs⟩ => by
          simpa using congrArg (bitVal (ZMod 2)) (Bool.eq_false_iff.2 fun hyt => hs <|
            Bool.eq_iff_iff.2 ⟨fun hys => hy i s t hys hyt ▸ ht, fun hxs => hx i s t hxs ht ▸ hyt⟩)⟩
    · have hxf (t : κ) : x (i, t) = false := Bool.eq_false_iff.2 fun ht => h ⟨t, ht⟩
      refine ⟨1 + ∑ t, fun y => bitVal (ZMod 2) (y (i, t)),
        add_mem (one_mem_lowDegree 1) (Submodule.sum_mem _ fun _ _ => bitVal_mem_lowDegree _),
        by simp [hxf], fun y hy ⟨t, ht⟩ => ?_⟩
      have hyt : y (i, t) = true :=
        Bool.eq_true_of_not_eq_false fun hyf => ht (hyf.trans (hxf t).symm)
      simp only [Pi.add_apply, Pi.one_apply, Finset.sum_apply]
      rw [sum_eq_single t
        (fun s _ hs => by simp [Bool.eq_false_iff.2 fun hys => hs (hy i s t hys hyt)])
        (by simp), hyt, bitVal_true]
      rfl
  exact ⟨∏ i, (hψ i).choose, by simpa using prod_mem_lowDegree univ fun i _ => (hψ i).choose_spec.1,
    (Finset.prod_apply ..).trans (prod_eq_one fun i _ => (hψ i).choose_spec.2.1),
    fun y hy hyx => let ⟨⟨i, t⟩, hv⟩ := Function.ne_iff.mp hyx
      (Finset.prod_apply ..).trans
        (prod_eq_zero (mem_univ i) ((hψ i).choose_spec.2.2 y hy ⟨t, hv⟩))⟩

/-! ### Partial transversals -/

section Transversal

/-- The monomial of a set meeting some part twice vanishes on the points of the division. -/
theorem monomial_eq_zero_of_not_isPartialTransversal {S : Finset (ι × κ)}
    (hS : ¬IsPartialTransversal S) {x : ι × κ → Bool} (hx : x ∈ nDivisionPoints ι κ) :
    monomial (ZMod 2) S x = 0 :=
  (monomial_apply _ _).trans <| ite_eq_right fun hall => hS fun a ha b hb h =>
    Prod.ext h (hx a.1 a.2 b.2 (hall _ ha) (show x (a.1, b.2) = true from h ▸ hall _ hb))

/-- A function vanishing off the points of the division annihilates the monomial of every set
meeting some part twice. -/
private theorem mul_monomial_eq_zero_of_not_isPartialTransversal {a : (ι × κ → Bool) → ZMod 2}
    (ha : ∀ x ∉ nDivisionPoints ι κ, a x = 0) {S : Finset (ι × κ)}
    (hS : ¬IsPartialTransversal S) : a * monomial (ZMod 2) S = 0 :=
  funext fun x => by
    by_cases hx : x ∈ nDivisionPoints ι κ <;>
      simp [hx, ha, monomial_eq_zero_of_not_isPartialTransversal hS]

private theorem IsPartialTransversal.mono {S T : Finset (ι × κ)} (hS : IsPartialTransversal S)
    (hTS : T ⊆ S) : IsPartialTransversal T :=
  fun v hv v' hv' => hS v (hTS hv) v' (hTS hv')

/-- The assignment whose true variables are those of `S`. -/
private def pointOf [DecidableEq ι] [DecidableEq κ] (S : Finset (ι × κ)) : ι × κ → Bool :=
  fun v => decide (v ∈ S)

private theorem pointOf_mem [DecidableEq ι] [DecidableEq κ] {S : Finset (ι × κ)}
    (hS : IsPartialTransversal S) : pointOf S ∈ nDivisionPoints ι κ := fun _ _ _ ht ht' =>
  congrArg Prod.snd (hS _ (of_decide_eq_true ht) _ (of_decide_eq_true ht') rfl)

private theorem monomial_pointOf [DecidableEq ι] [DecidableEq κ] (S T : Finset (ι × κ)) :
    monomial (ZMod 2) T (pointOf S) = if T ⊆ S then 1 else 0 := by
  simp only [monomial_apply, pointOf, decide_eq_true_eq]
  rfl

/-- **The monomials of partial transversals are linearly independent on the points of the
division**: evaluate a vanishing combination at the point of a transversal of least size with a
nonzero coefficient. -/
theorem linearIndependent_nDivisionIndicator_mul_monomial :
    LinearIndependent (ZMod 2) fun S : {S : Finset (ι × κ) // IsPartialTransversal S} =>
      nDivisionIndicator ι κ * monomial (ZMod 2) S.val := by
  classical
  refine linearIndependent_iff'.2 fun s g hsum i hi => by_contra fun hgi => ?_
  obtain ⟨S₀, hS₀, hmin⟩ := (s.filter (g · ≠ 0)).exists_min_image (fun S => #S.val)
    ⟨i, mem_filter.2 ⟨hi, hgi⟩⟩
  obtain ⟨hS₀s, hS₀g⟩ := mem_filter.1 hS₀
  have hx : (∑ x ∈ s, if x ≤ S₀ then g x else 0) = 0 := by
    simpa [nDivisionIndicator_of_mem (pointOf_mem S₀.property), monomial_pointOf] using
      congrFun hsum (pointOf S₀.val)
  exact hS₀g <| (ite_eq_left le_rfl).symm.trans <| (sum_eq_single S₀ (fun b hb hne =>
    (eq_or_ne (g b) 0).elim (fun h => by simp [h]) fun hgb => ite_eq_right fun hsub =>
      hne (Subtype.ext (eq_of_subset_of_card_le hsub (hmin b (mem_filter.2 ⟨hb, hgb⟩)))))
    (fun h => absurd hS₀s h)).symm.trans hx

/-- Adding a variable of a part that a partial transversal does not meet gives a partial
transversal. -/
private theorem isPartialTransversal_insert [DecidableEq ι] [DecidableEq κ]
    {T : Finset (ι × κ)} (hT : IsPartialTransversal T) {v : ι × κ}
    (hv : v.1 ∉ T.image Prod.fst) : IsPartialTransversal (insert v T) := fun a ha b hb hab => by
  rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb' <;>
    first | rfl | exact hT a ha' b hb' hab | exact absurd (mem_image.2 ⟨_, ‹_›, by grind⟩) hv

variable [Fintype ι] [Fintype κ]

/-- The partial transversals. -/
private def transversals [DecidableEq ι] [DecidableEq κ] : Finset (Finset (ι × κ)) :=
  univ.filter IsPartialTransversal

private theorem mem_transversals [DecidableEq ι] [DecidableEq κ] {S : Finset (ι × κ)} :
    S ∈ transversals ↔ IsPartialTransversal S := by
  simp [transversals]

omit [Fintype ι] [Fintype κ] in
private theorem card_bipartiteAbove_eq [DecidableEq ι] [DecidableEq κ]
    {𝒞 : Finset (Finset (ι × κ))} (hdown : ∀ S ∈ 𝒞, ∀ T ⊆ S, T ∈ 𝒞) {i : ℕ}
    {S : Finset (ι × κ)} (hS : S ∈ 𝒞) (hcard : #S = i + 1) :
    #({T ∈ 𝒞 | #T = i}.bipartiteAbove (fun S T => T ⊆ S) S) = i + 1 := by
  rw [show {T ∈ 𝒞 | #T = i}.bipartiteAbove (fun S T => T ⊆ S) S = S.image S.erase from
    Finset.ext fun T => by
      simp only [mem_bipartiteAbove, mem_filter, mem_image]
      exact ⟨fun ⟨⟨_, hT⟩, hTS⟩ => let ⟨v, hvT, hv⟩ := exists_eq_insert_iff.2 ⟨hTS, by omega⟩
          ⟨v, hv ▸ mem_insert_self v T, hv ▸ erase_insert hvT⟩,
        fun ⟨v, hv, h⟩ => h ▸ ⟨⟨hdown S hS _ (erase_subset v S),
          by rw [card_erase_of_mem hv, hcard, Nat.add_sub_cancel]⟩, erase_subset v S⟩⟩,
    card_image_of_injOn (erase_injOn S), hcard]

private theorem card_bipartiteBelow_transversals [DecidableEq ι] [DecidableEq κ] {i : ℕ}
    {T : Finset (ι × κ)} (hT : IsPartialTransversal T) (hcard : #T = i) :
    #({S ∈ transversals (ι := ι) (κ := κ) | #S = i + 1}.bipartiteBelow (fun S T => T ⊆ S) T) =
      (Fintype.card ι - i) * Fintype.card κ := by
  let F : Finset (ι × κ) := (univ \ T.image Prod.fst) ×ˢ univ
  rw [show {S ∈ transversals (ι := ι) (κ := κ) | #S = i + 1}.bipartiteBelow
      (fun S T => T ⊆ S) T = F.image (insert · T) from Finset.ext fun S => by
    rw [mem_image]
    simp only [mem_bipartiteBelow, mem_filter, mem_transversals, F, mem_product,
      mem_sdiff, mem_univ, true_and, and_true]
    exact ⟨fun ⟨⟨hS, hSc⟩, hTS⟩ => let ⟨v, hvT, hv⟩ := exists_eq_insert_iff.2 ⟨hTS, by omega⟩
      ⟨v, fun h => let ⟨w, hw, hwv⟩ := mem_image.1 h
        hvT (hS w (hv ▸ mem_insert_of_mem hw) v (hv ▸ mem_insert_self v T) hwv ▸ hw), hv⟩,
      fun ⟨v, hv, h⟩ => h ▸ ⟨⟨isPartialTransversal_insert hT hv,
        by rw [card_insert_of_notMem (fun h => hv (mem_image_of_mem _ h)), hcard]⟩,
        subset_insert v T⟩⟩,
    card_image_of_injOn fun v hv _ _ h =>
      (insert_inj fun hm => (by simpa [F] using hv : ∀ k, (v.1, k) ∉ T) v.2 hm).1 h,
    card_product, card_univ_sdiff, card_univ,
    card_image_of_injOn fun v hv v' hv' h => hT v hv v' hv' h, hcard]

/-- **The double count of Lemma 4.11** for a family `𝒞` of partial transversals closed under
subsets: a member of size `i + 1` has `i + 1` subsets of size `i`, and a member of size `i` has at
most `(n - i) h` supersets of size `i + 1`. -/
private theorem card_filter_succ_mul_le {𝒞 : Finset (Finset (ι × κ))}
    (h𝒞 : ∀ S ∈ 𝒞, IsPartialTransversal S) (hdown : ∀ S ∈ 𝒞, ∀ T ⊆ S, T ∈ 𝒞) (i : ℕ) :
    #{S ∈ 𝒞 | #S = i + 1} * (i + 1) ≤
      #{S ∈ 𝒞 | #S = i} * ((Fintype.card ι - i) * Fintype.card κ) := by
  classical
  exact card_mul_le_card_mul (fun S T => T ⊆ S)
    (fun _ hS => (card_bipartiteAbove_eq hdown (mem_filter.1 hS).1 (mem_filter.1 hS).2).ge)
    fun T hT => (card_le_card fun S hS => by
      simp only [mem_bipartiteBelow, mem_filter, mem_transversals] at hS ⊢
      exact ⟨⟨h𝒞 S hS.1.1, hS.1.2⟩, hS.2⟩).trans
      (card_bipartiteBelow_transversals (h𝒞 T (mem_filter.1 hT).1) (mem_filter.1 hT).2).le

/-- Exact double count for all partial transversals of size `i` and `i + 1`. -/
private theorem card_transversals_succ_mul [DecidableEq ι] [DecidableEq κ] (i : ℕ) :
    #{S ∈ transversals (ι := ι) (κ := κ) | #S = i + 1} * (i + 1) =
      #{S ∈ transversals (ι := ι) (κ := κ) | #S = i} * ((Fintype.card ι - i) * Fintype.card κ) :=
  card_mul_eq_card_mul (fun S T => T ⊆ S)
    (fun _ hS => card_bipartiteAbove_eq
      (fun _ hS _ hT => mem_transversals.2 ((mem_transversals.1 hS).mono hT))
      (mem_filter.1 hS).1 (mem_filter.1 hS).2)
    fun _ hT => card_bipartiteBelow_transversals (mem_transversals.1 (mem_filter.1 hT).1)
      (mem_filter.1 hT).2

/-- **The partial transversals of size `i` number `C(n, i) h^i`.** -/
private theorem card_transversals_eq [DecidableEq ι] [DecidableEq κ] (i : ℕ) :
    #{S ∈ transversals (ι := ι) (κ := κ) | #S = i} =
      (Fintype.card ι).choose i * Fintype.card κ ^ i := by
  induction i with
  | zero => simp [filter_eq', mem_transversals, IsPartialTransversal]
  | succ i ih =>
    refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos i) ?_
    rw [card_transversals_succ_mul, ih, mul_mul_mul_comm, ← Nat.choose_succ_right_eq,
      Nat.succ_eq_add_one, ← pow_succ]
    ring

/-- Counting a family of sets by size. -/
private theorem card_filter_card_le_eq_sum {α : Type*} (𝒞 : Finset (Finset α)) (j : ℕ) :
    #{S ∈ 𝒞 | #S ≤ j} = ∑ i ∈ range (j + 1), #{S ∈ 𝒞 | #S = i} :=
  open Classical in
  (card_eq_sum_card_fiberwise (f := card) (t := range (j + 1))
    fun _ hS => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hS).2)).trans <|
    sum_congr rfl fun _ _ => congrArg card (Finset.ext fun _ => by grind)

/-- Multiplying the functions of degree at most `j` by a function vanishing off the points of the
division spans the same space as multiplying the monomials of partial transversals of size at most
`j`. -/
private theorem map_mulLeft_lowDegree_eq_span [DecidableEq ι] [DecidableEq κ]
    {a : (ι × κ → Bool) → ZMod 2} (ha : ∀ x ∉ nDivisionPoints ι κ, a x = 0) (j : ℕ) :
    (lowDegree (ZMod 2) (ι × κ) j).map (LinearMap.mulLeft (ZMod 2) a) =
      span (ZMod 2) ((fun S => a * monomial (ZMod 2) S) ''
        ↑({S ∈ transversals | #S ≤ j} : Finset (Finset (ι × κ)))) := by
  rw [lowDegree, Submodule.map_span, Set.image_image]
  exact le_antisymm (span_le.2 fun _ ⟨S, hS, h⟩ => h ▸ (em (IsPartialTransversal S)).elim
    (fun hT => subset_span ⟨S, by simpa [mem_transversals, hT] using hS, rfl⟩)
    fun hT => show a * monomial (ZMod 2) S ∈ _ from
      mul_monomial_eq_zero_of_not_isPartialTransversal ha hT ▸ zero_mem _)
    (span_mono fun _ ⟨S, hS, h⟩ => ⟨S, by simpa using (mem_filter.1 hS).2, h⟩)

/-- **The Hilbert function of the `n`-division**: the functions of degree at most `j` on the points
of the division form a space of dimension `H(j) = ∑_{i ≤ j} C(n, i) h^i`. -/
theorem finrank_map_mulLeft_nDivisionIndicator (j : ℕ) :
    finrank (ZMod 2) ((lowDegree (ZMod 2) (ι × κ) j).map
        (LinearMap.mulLeft (ZMod 2) (nDivisionIndicator ι κ))) =
      nDivisionHilbert (Fintype.card ι) (Fintype.card κ) j := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set 𝒯 : Finset (Finset (ι × κ)) := {S ∈ transversals | #S ≤ j} with h𝒯
  rw [map_mulLeft_lowDegree_eq_span fun _ => nDivisionIndicator_of_notMem, ← h𝒯,
    show (fun S => nDivisionIndicator ι κ * monomial (ZMod 2) S) '' ↑𝒯 =
      Set.range fun S : 𝒯 => nDivisionIndicator ι κ * monomial (ZMod 2) S.val from
        Set.image_eq_range _ _,
    finrank_span_eq_card (show LinearIndependent (ZMod 2) fun S : 𝒯 =>
        nDivisionIndicator ι κ * monomial (ZMod 2) S.val from
      linearIndependent_nDivisionIndicator_mul_monomial.comp
        (fun S : 𝒯 => ⟨S.val, mem_transversals.1 (mem_filter.1 S.property).1⟩)
        fun _ _ h => Subtype.ext (congrArg (Subtype.val (p := IsPartialTransversal)) h)),
    Fintype.card_coe, h𝒯, card_filter_card_le_eq_sum, nDivisionHilbert]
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
  refine Finset.induction_on_max_value (motive := fun t => t ⊆ greedy K s key u →
    LinearIndepOn K u (t : Set α)) key (greedy K s key u) (fun _ => by simp)
    (fun a t hat hmax ih hsub => ?_) subset_rfl
  have ha := mem_greedy.1 (hsub (mem_insert_self a t))
  rw [coe_insert, linearIndepOn_insert (by simpa using hat)]
  exact ⟨ih ((subset_insert a t).trans hsub), fun hspan => ha.2 <| span_mono
    (Set.image_mono (t := {b | b ∈ s ∧ key b < key a}) fun b hb =>
      let hbs := greedy_subset (hsub (mem_insert_of_mem hb))
      ⟨hbs, lt_of_le_of_ne (hmax b hb) fun he => hat (hkey hbs ha.1 he ▸ hb)⟩) hspan⟩

/-- Every vector is spanned by the greedy vectors of key at most its own. -/
private theorem mem_span_greedy {s : Finset α} {key : α → ℕ} {u : α → M} {a : α} (ha : a ∈ s) :
    u a ∈ span K (u '' {b | b ∈ greedy K s key u ∧ key b ≤ key a}) := by
  induction hk : key a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases hg : a ∈ greedy K s key u
    · exact subset_span ⟨a, ⟨hg, hk.le⟩, rfl⟩
    refine span_le.2 ?_ (by_contra fun hn => hg (mem_greedy.2 ⟨ha, hn⟩))
    rintro _ ⟨b, ⟨hbs, hb⟩, rfl⟩
    exact span_mono (Set.image_mono (t := {b | b ∈ greedy K s key u ∧ key b ≤ n})
      fun _ (hc : _ ∈ {b | _}) => ⟨hc.1, hc.2.trans (hk ▸ hb).le⟩)
      (ih (key b) (hk ▸ hb) hbs rfl)

/-- **The greedy basis.** For a set `P` of indices closed downwards under `key`, the vectors of `P`
span a space whose dimension is the number of greedy indices in `P`. -/
private theorem finrank_span_eq_card_greedy [DecidableEq α] {s P : Finset α} {key : α → ℕ}
    (hkey : Set.InjOn key s) (u : α → M) (hPs : P ⊆ s)
    (hP : ∀ a ∈ P, ∀ b ∈ s, key b < key a → b ∈ P) :
    finrank K (span K (u '' P)) = #{a ∈ greedy K s key u | a ∈ P} := by
  classical
  rw [show span K (u '' P) = span K (u '' ↑({a ∈ greedy K s key u | a ∈ P} : Finset α)) from
    le_antisymm (span_le.2 fun _ ⟨a, ha, h⟩ => h ▸ span_mono
      (Set.image_mono fun _ (hc : _ ∈ {b | _}) =>
        mem_filter.2 ⟨hc.1, hc.2.lt_or_eq.elim (hP a ha _ (greedy_subset hc.1))
          fun heq => hkey (greedy_subset hc.1) (hPs ha) heq ▸ ha⟩)
      (mem_span_greedy (s := s) (key := key) (u := u) (hPs ha)))
      (span_mono (Set.image_mono fun _ ha => (mem_filter.1 ha).2)),
    Set.image_eq_range]
  exact (finrank_span_eq_card ((linearIndepOn_greedy hkey u).mono
    (coe_subset.2 (filter_subset _ _)))).trans (Fintype.card_coe _)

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
  Nat.geomSum_lt le_rfl fun _ hi => (mem_map.1 hi).choose_spec.2 ▸ (Fintype.equivFin (ι × κ) _).isLt

private theorem key_lt_of_card_lt {S T : Finset (ι × κ)} (h : #S < #T) : key S < key T := by
  rw [key_eq, key_eq]
  exact ((Nat.add_lt_add_left (geomSum_map_enum_lt S) _).trans_eq
    (by rw [← Nat.succ_mul])).trans_le ((Nat.mul_le_mul_right _ h).trans le_self_add)

private theorem card_le_of_key_lt {S T : Finset (ι × κ)} (h : key T < key S) : #T ≤ #S :=
  not_lt.1 fun h' => (key_lt_of_card_lt h').not_gt h

private theorem key_injective : Function.Injective (key (ι := ι) (κ := κ)) := fun S T h =>
  map_injective enum <| geomSum_injective le_rfl <|
    Nat.add_left_cancel (n := #S * 2 ^ Fintype.card (ι × κ)) <| by
      rw [← key_eq, h, key_eq, ← le_antisymm (not_lt.1 fun h' => (key_lt_of_card_lt h').ne' h)
        (not_lt.1 fun h' => (key_lt_of_card_lt h').ne h)]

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
  refine mem_greedy.2 ⟨mem_transversals.2 ((mem_transversals.1 hS𝒯).mono hTS), fun hT => hSn <|
    (show a * monomial (ZMod 2) S = monomial (ZMod 2) (S \ T) * (a * monomial (ZMod 2) T) by
      rw [mul_left_comm (monomial (ZMod 2) (S \ T)) a, monomial_mul, sdiff_union_of_subset hTS]) ▸
    Submodule.mem_comap.1 ((span_le (p := Submodule.comap
      (LinearMap.mulLeft (ZMod 2) (monomial (ZMod 2) (S \ T))) _)).2 ?_ hT)⟩
  rintro _ ⟨R, ⟨-, hRT⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply,
    mul_left_comm (monomial (ZMod 2) (S \ T)) a, monomial_mul]
  exact (em (IsPartialTransversal (S \ T ∪ R))).elim
    (fun hU => subset_span ⟨S \ T ∪ R, ⟨mem_transversals.2 hU,
      ((le_self_add.trans_eq sum_union_inter).trans_lt (Nat.add_lt_add_left hRT _)).trans_eq
        (sum_sdiff hTS)⟩, rfl⟩)
    fun hU => mul_monomial_eq_zero_of_not_isPartialTransversal ha hU ▸ zero_mem _

/-- The dimension of `a B^{≤j}_{F₀}` is the number of standard monomials of size at most `j`. -/
private theorem finrank_map_mulLeft_eq_card_standard [DecidableEq ι] [DecidableEq κ]
    {a : (ι × κ → Bool) → ZMod 2} (ha : ∀ x ∉ nDivisionPoints ι κ, a x = 0) (j : ℕ) :
    finrank (ZMod 2) ((lowDegree (ZMod 2) (ι × κ) j).map (LinearMap.mulLeft (ZMod 2) a)) =
      #{S ∈ standard a | #S ≤ j} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [map_mulLeft_lowDegree_eq_span ha, standard,
    finrank_span_eq_card_greedy key_injective.injOn _ (filter_subset _ _)
      fun _ hS _ hT hlt => mem_filter.2 ⟨hT, (card_le_of_key_lt hlt).trans (mem_filter.1 hS).2⟩]
  exact congrArg card (Finset.ext fun _ => by grind [greedy_subset])

/-- From the local inequalities `c (i + 1) (i + 1) ≤ c i m i` and `A (i + 1) (i + 1) = A i m i`,
the ratio `c i / A i` does not increase. -/
private theorem mul_le_mul_of_succ {c A m : ℕ → ℕ} (hc : ∀ i, c (i + 1) * (i + 1) ≤ c i * m i)
    (hA : ∀ i, A (i + 1) * (i + 1) = A i * m i) {l i : ℕ} (hli : l ≤ i) :
    c i * A l ≤ c l * A i :=
  Nat.le_induction le_rfl (fun i _ ih =>
    Nat.le_of_mul_le_mul_right (by nlinarith [hc i, hA i]) (Nat.succ_pos i)) i hli

/-- **Mediants**: if the ratio `c i / A i` does not increase, neither do the ratios of the partial
sums. -/
private theorem sum_mul_sum_le {c A : ℕ → ℕ} (h : ∀ l i, l ≤ i → c i * A l ≤ c l * A i)
    {j j' : ℕ} (hj : j ≤ j') :
    (∑ i ∈ range (j' + 1), c i) * ∑ i ∈ range (j + 1), A i ≤
      (∑ i ∈ range (j + 1), c i) * ∑ i ∈ range (j' + 1), A i := by
  rw [← sum_range_add_sum_Ico c (Nat.succ_le_succ hj),
    ← sum_range_add_sum_Ico A (Nat.succ_le_succ hj), add_mul, mul_add]
  refine Nat.add_le_add_left ?_ _
  rw [sum_mul_sum, sum_mul_sum, sum_comm]
  exact sum_le_sum fun l hl => sum_le_sum fun i hi =>
    h l i (le_of_lt ((mem_range.1 hl).trans_le (mem_Ico.1 hi).1))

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
      (nDivisionIndicator ι κ * a) x = 0 := by simp [nDivisionIndicator_of_notMem hx]
  rw [finrank_map_mulLeft_eq_card_standard ha, finrank_map_mulLeft_eq_card_standard ha,
    card_filter_card_le_eq_sum, card_filter_card_le_eq_sum, nDivisionHilbert, nDivisionHilbert]
  exact sum_mul_sum_le (fun _ _ => mul_le_mul_of_succ
    (card_filter_succ_mul_le (fun _ hS => mem_transversals.1 (greedy_subset hS))
      fun _ hS _ hT => standard_down ha hS hT)
    fun i => by
      simpa only [card_transversals_eq] using card_transversals_succ_mul (ι := ι) (κ := κ) i) hjj'

end Monotone

end Cslib.Logic.PL.PC
