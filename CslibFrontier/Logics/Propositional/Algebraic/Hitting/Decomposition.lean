/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/
module
-- upstream: candidate
public import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Succinct

/-!
# Polynomials vanishing on the valid assignments are multiples of the complementarity axioms

A multilinear polynomial in the dual variables `x_v` and `x̄_v` with no monomial containing both,
which vanishes at every valid assignment `x̄_v = 1 - x_v` over `{0, 1}`, is an explicit combination
`∑_v Q_v · (x_v + x̄_v - 1)` of the complementarity axioms with polynomials `Q_v` free of `x_v`
and `x̄_v`. This is Lemma 3.1 of [Braulov, Filmus, Smal][BraulovFilmusSmal2026]. The construction
splits the polynomial along one variable into the three parts `P_*`, `P_0`, `P_1` (monomials free
of the variable, with `x̄_v`, with `x_v`), multiplies the sparsest part by the axiom, and recurses
on the two remaining parts with the variable removed.

The lemma states, besides the identity, the three quantitative bounds that the source proves:
the total sparsity of the multipliers is polynomial in the sparsity of the polynomial
(here `σ ^ 2 - σ`; the proof of the source reaches `σ ^ (log_{3/2} 2) - σ`, a smaller exponent, and
with the sparsest part as the pivot the exponent 2 needs only `a² ≤ 2 b c`), the degree of every
multiplier is at most `3 / 2` times the degree of the polynomial, and every coefficient of every
multiplier is, in every seminorm, at most the sum of the norms of the coefficients of the
polynomial. The multipliers do not depend on the seminorm, so the one statement covers the absolute
value over `ℤ` and `ℚ` and, with the zero seminorm, any coefficient ring such as `ZMod p`.

## Main results

* `Cslib.Logic.PL.Hitting.exists_dual_decomposition`: Lemma 3.1 as an identity in
  `MvPolynomial (Literal V) R`.

The proof is by strong induction on the set of variables, on tables of coefficients: the private
`IsDecomp` collects the structural conclusions (the identity, the supports, the sparsity and the
coefficient bound), `IsDecomp.assemble` combines the decompositions of two parts with a pivot, and
`exists_isDecomp` is the induction.

## References

* [G. Braulov, Y. Filmus, A. V. Smal, *Hitting is Nullstellensatz in disguise*, arXiv:2612.37676,
  Lemma 3.1][BraulovFilmusSmal2026]
-/

public section

namespace Cslib.Logic.PL.Hitting

open MvPolynomial Function Cslib.BitString

section Plain

variable {V : Type*} {R : Type*} [CommRing R]

private theorem free_add {k : V} {P Q : PartialAssignment V → R} (hP : Free k P) (hQ : Free k Q) :
    Free k (P + Q) := by
  intro c hc
  by_contra h
  rcases ne_or_eq (P c) 0 with h1 | h1
  · exact h (hP c h1)
  · rcases ne_or_eq (Q c) 0 with h2 | h2
    · exact h (hQ c h2)
    · exact hc (by simp [h1, h2])

private theorem supp_add {S : Finset V} {P Q : PartialAssignment V → R} (hP : Supp S P)
    (hQ : Supp S Q) :
    Supp S (P + Q) := by
  intro c hc v hv
  rcases ne_or_eq (P c) 0 with h1 | h1
  · exact hP c h1 v hv
  · rcases ne_or_eq (Q c) 0 with h2 | h2
    · exact hQ c h2 v hv
    · exact absurd (by simp [h1, h2]) hc

private theorem supp_mono {S T : Finset V} (h : S ⊆ T) {P : PartialAssignment V → R}
    (hP : Supp S P) :
    Supp T P :=
  fun c hc v hv => hP c hc v fun hvS => hv (h hvS)

private theorem supp_neg {S : Finset V} {P : PartialAssignment V → R} (hP : Supp S P) : Supp S (-P)
    :=
  fun c hc v hv => hP c (by simpa using hc) v hv

private theorem supp_zero (S : Finset V) : Supp S (0 : PartialAssignment V → R)
    := fun _ hc => absurd rfl hc

end Plain

section Decidable

variable {V : Type*} [DecidableEq V] {R : Type*} [CommRing R]

/-- Multiplication of a table by the complementarity polynomial `x_k + x̄_k - 1`. -/
private def mulU (k : V) (Q : PartialAssignment V → R) : PartialAssignment V → R
    := ext k true Q + ext k false Q - Q

/-- Multiplication by the variable `X (k, o)` for `o = some b`, and the identity for `o = none`. -/
private def extO (k : V) : Option Bool → (PartialAssignment V → R) → PartialAssignment V → R
  | none, Q => Q
  | some b, Q => ext k b Q

private theorem mulU_add (k : V) (P Q : PartialAssignment V → R) : mulU k
    (P + Q) = mulU k P + mulU k Q := by
  simp only [mulU, ext_add]
  abel

private theorem mulU_zero (k : V) : mulU k (0 : PartialAssignment V → R) = 0 := by
  simp [mulU, ext_zero]

private theorem ext_ext_comm {k l : V} (h : k ≠ l) (b b' : Bool) (Q : PartialAssignment V → R) :
    ext k b (ext l b' Q) = ext l b' (ext k b Q) := by
  funext c
  simp only [ext, update_of_ne h, update_of_ne h.symm]
  by_cases hk : c k = some b <;> by_cases hl : c l = some b' <;>
    simp [hk, hl, update_comm h.symm]

private theorem ext_mulU_comm {k l : V} (h : k ≠ l) (b : Bool) (Q : PartialAssignment V → R) :
    ext k b (mulU l Q) = mulU l (ext k b Q) := by
  unfold mulU
  rw [ext_sub, ext_add, ext_ext_comm h, ext_ext_comm h]

private theorem extO_mulU_comm {k l : V} (h : k ≠ l) (o : Option Bool)
    (Q : PartialAssignment V → R) :
    extO k o (mulU l Q) = mulU l (extO k o Q) := by
  cases o with
  | none => rfl
  | some b => exact ext_mulU_comm h b Q

private theorem extO_sum {ι : Type*} (s : Finset ι) (k : V) (o : Option Bool)
    (Q : ι → PartialAssignment V → R) :
    extO k o (∑ i ∈ s, Q i) = ∑ i ∈ s, extO k o (Q i) := by
  cases o with
  | none => rfl
  | some b => exact ext_sum s k b Q

private theorem free_ext_of_ne {k l : V} (h : k ≠ l) (b : Bool) {Q : PartialAssignment V → R}
    (hQ : Free l Q) :
    Free l (ext k b Q) := by
  intro c hc
  have hc' : Q (update c k none) ≠ 0 := by
    by_contra h'; exact hc (by simp [ext, h'])
  have := hQ _ hc'
  rwa [update_of_ne h.symm] at this

private theorem free_extO_of_ne {k l : V} (h : k ≠ l) (o : Option Bool)
    {Q : PartialAssignment V → R}
    (hQ : Free l Q) : Free l (extO k o Q) := by
  cases o with
  | none => exact hQ
  | some b => exact free_ext_of_ne h b hQ

private theorem supp_ext {S : Finset V} {k : V} (hk : k ∈ S) (b : Bool)
    {Q : PartialAssignment V → R}
    (hQ : Supp S Q) : Supp S (ext k b Q) := by
  intro c hc v hv
  have hc' : Q (update c k none) ≠ 0 := by
    by_contra h'; exact hc (by simp [ext, h'])
  have hvk : v ≠ k := fun h => hv (h ▸ hk)
  have := hQ _ hc' v hv
  rwa [update_of_ne hvk] at this

private theorem supp_extO {S : Finset V} {k : V} (hk : k ∈ S) (o : Option Bool)
    {Q : PartialAssignment V → R}
    (hQ : Supp S Q) : Supp S (extO k o Q) := by
  cases o with
  | none => exact hQ
  | some b => exact supp_ext hk b hQ

private theorem supp_part {S : Finset V} {P : PartialAssignment V → R} (hP : Supp S P) (k : V)
    (o : Option Bool) :
    Supp (S.erase k) (part P k o) := by
  intro c hc v hv
  have hck : c k = none := by by_contra h; exact hc (by simp [part, h])
  have hc' : P (update c k o) ≠ 0 := by
    by_contra h; exact hc (by simp [part, h])
  by_cases hvk : v = k
  · rw [hvk]; exact hck
  · have := hP _ hc' v fun hvS => hv (Finset.mem_erase.2 ⟨hvk, hvS⟩)
    rwa [update_of_ne hvk] at this

/-- A cube on which an extension is nonzero fixes `k` as the extension says. -/
private theorem extO_ne_zero {S : Finset V} {k : V} {A : PartialAssignment V → R}
    (hA : Supp (S.erase k) A) (o : Option Bool) {c : PartialAssignment V} (hc : extO k o A c ≠ 0) :
    c k = o := by
  cases o with
  | none =>
    exact hA c hc k (by simp)
  | some b =>
    by_contra h
    exact hc (by simp [extO, ext, h])

private theorem extO_apply_cases (k : V) (o : Option Bool) (A : PartialAssignment V → R)
    (c : PartialAssignment V) :
    extO k o A c = 0 ∨ ∃ c', extO k o A c = A c' := by
  cases o with
  | none => exact Or.inr ⟨c, rfl⟩
  | some b =>
    by_cases h : c k = some b
    · exact Or.inr ⟨update c k none, by simp [extO, ext, h]⟩
    · exact Or.inl (by simp [extO, ext, h])

/-- A coefficient of an extension of a table whose coefficients are bounded by `B` is bounded by
`B`. -/
private theorem seminorm_extO_le (ν : AddGroupSeminorm R) {B : ℝ} (hB : 0 ≤ B) (k : V)
    (o : Option Bool) {A : PartialAssignment V → R} (hA : ∀ c, ν (A c) ≤ B)
    (c : PartialAssignment V) : ν (extO k o A c) ≤ B := by
  rcases extO_apply_cases k o A c with h0 | ⟨c'', h0⟩
  · rw [h0, map_zero]
    exact hB
  · rw [h0]
    exact hA c''

end Decidable


section Arithmetic

private theorem sq_mono {T s m : ℕ} (hsm : s ≤ m) (h : T + s ≤ s ^ 2) : T + m ≤ m ^ 2 := by
  rcases hsm.eq_or_lt with rfl | hlt
  · exact h
  · nlinarith

private theorem sparsity_arith {a b c s₁ s₂ T₁ T₂ p : ℕ} (hab : a ≤ b) (hac : a ≤ c)
    (h₁ : T₁ + s₁ ≤ s₁ ^ 2) (h₂ : T₂ + s₂ ≤ s₂ ^ 2) (hs₁ : s₁ ≤ a + b) (hs₂ : s₂ ≤ a + c)
    (hp : a + b + c ≤ p) : a + T₁ + T₂ + p ≤ p ^ 2 := by
  have t₁ := sq_mono hs₁ h₁
  have t₂ := sq_mono hs₂ h₂
  have key : a + T₁ + T₂ + (a + b + c) ≤ (a + b + c) ^ 2 := by
    nlinarith [Nat.mul_le_mul hab hac, Nat.zero_le (b * c)]
  exact sq_mono hp key

private theorem ne_or_ne_of_add_ne_zero {M : Type*} [AddZeroClass M] {x y : M} (h : x + y ≠ 0) :
    x ≠ 0 ∨ y ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  exact h (by rw [hcon.1, hcon.2, add_zero])

private theorem ne_or_ne_of_sub_ne_zero {M : Type*} [SubtractionMonoid M] {x y : M}
    (h : x - y ≠ 0) :
    x ≠ 0 ∨ y ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  exact h (by rw [hcon.1, hcon.2, sub_zero])

end Arithmetic

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

private theorem toPoly_mulU {k : V} {Q : PartialAssignment V → R} (hQ : Free k Q) :
    toPoly (mulU k Q) = toPoly Q * (X (k, true) + X (k, false) - 1) := by
  unfold mulU
  rw [toPoly_sub, toPoly_add, toPoly_ext hQ, toPoly_ext hQ]
  ring

open scoped Classical in
private theorem sparsity_extO_le (k : V) (o : Option Bool) (Q : PartialAssignment V → R) :
    sparsity (extO k o Q) ≤ sparsity Q := by
  cases o with
  | none => exact le_rfl
  | some b => exact sparsity_ext_le k b Q

omit [DecidableEq V] in
private theorem card_le_of_supp {S : Finset V} {P : PartialAssignment V → R} (hP : Supp S P)
    {c : PartialAssignment V} (hc : P c ≠ 0) : c.support.card ≤ S.card := by
  refine Finset.card_le_card fun v hv => ?_
  by_contra h
  simp [hP c hc v h] at hv

private theorem card_support_update_some {c : PartialAssignment V} {k : V} (h : c k = none)
    (b : Bool) : (PartialAssignment.support (update c k (some b))).card = c.support.card + 1 := by
  have : PartialAssignment.support (update c k (some b)) = insert k c.support := by
    ext v
    by_cases hv : v = k <;> simp [hv, h]
  rw [this, Finset.card_insert_of_notMem (by simp [h])]

private theorem card_support_update_none {c : PartialAssignment V} {k : V} {b : Bool}
    (h : c k = some b) :
    (PartialAssignment.support (update c k none)).card + 1 = c.support.card := by
  have h1 : update (update c k none) k (some b) = c := by
    rw [update_idem, ← h, update_eq_self]
  have := card_support_update_some (c := update c k none) (k := k) (by simp) b
  rw [h1] at this
  omega

private theorem card_part_none_le {P : PartialAssignment V → R} {k : V} {d : ℕ}
    (hd : ∀ c, P c ≠ 0 → c.support.card ≤ d) {c : PartialAssignment V}
    (hc : part P k none c ≠ 0) : c.support.card ≤ d := by
  have hck : c k = none := by by_contra h; exact hc (by simp [part, h])
  exact hd c (by rwa [part_none P k c hck] at hc)

private theorem card_part_some_le {P : PartialAssignment V → R} {k : V} {b : Bool} {d : ℕ}
    (hd : ∀ c, P c ≠ 0 → c.support.card ≤ d) {c : PartialAssignment V}
    (hc : part P k (some b) c ≠ 0) : c.support.card + 1 ≤ d := by
  have hck : c k = none := by by_contra h; exact hc (by simp [part, h])
  have hc' : P (update c k (some b)) ≠ 0 := by
    by_contra h; exact hc (by simp [part, hck, h])
  have := hd _ hc'
  rwa [card_support_update_some hck b] at this

private theorem l1_part_le (ν : AddGroupSeminorm R) (P : PartialAssignment V → R) (k : V)
    (o : Option Bool) : l1 ν (part P k o) ≤ l1 ν P := by
  have := l1_part_sum ν P k
  have h0 := l1_nonneg ν (part P k none)
  have h1 := l1_nonneg ν (part P k (some false))
  have h2 := l1_nonneg ν (part P k (some true))
  rcases o with _ | b
  · linarith
  · cases b <;> linarith

private theorem l1_part_add_le (ν : AddGroupSeminorm R) (P : PartialAssignment V → R) (k : V)
    (b : Bool) : l1 ν (part P k none + part P k (some b)) ≤ l1 ν P := by
  refine (l1_add_le ν _ _).trans ?_
  have := l1_part_sum ν P k
  have h1 := l1_nonneg ν (part P k (some false))
  have h2 := l1_nonneg ν (part P k (some true))
  cases b <;> linarith

private theorem l1_part_some_some (ν : AddGroupSeminorm R) (P : PartialAssignment V → R) (k : V)
    (b : Bool) : l1 ν (part P k (some !b)) + l1 ν (part P k (some b)) ≤ l1 ν P := by
  have := l1_part_sum ν P k
  have h0 := l1_nonneg ν (part P k none)
  cases b <;> simp only [Bool.not_false, Bool.not_true] <;> linarith

open scoped Classical in
private theorem two_mul_card_le {S : Finset V} {P : PartialAssignment V → R} {d : ℕ}
    (hS : Supp S P) (hP : P ≠ 0) (hd : ∀ c, P c ≠ 0 → c.support.card ≤ d)
    (h : ∀ k ∈ S, sparsity (part P k none) ≤ sparsity (part P k (some false)) ∧
      sparsity (part P k none) ≤ sparsity (part P k (some true))) :
    2 * S.card ≤ 3 * d := by
  set T : Finset (PartialAssignment V) := Finset.univ.filter fun c => P c ≠ 0 with hT
  have hσ : sparsity P = T.card := rfl
  have hTpos : 0 < T.card := by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hP
    exact Finset.card_pos.2 ⟨c, by simpa [hT] using hc⟩
  have hk : ∀ k ∈ S, 2 * T.card ≤ 3 * (T.filter fun c => c k ≠ none).card := by
    intro k hkS
    have e1 := sparsity_part_sum P k
    have e2 : sparsity (part P k none) = (T.filter fun c => c k = none).card := by
      rw [sparsity_part_none, hT, Finset.filter_filter]
    have e3 := Finset.card_filter_add_card_filter_not (s := T) (fun c => c k = none)
    have := h k hkS
    simp only [ne_eq] at e3 ⊢
    omega
  have hsum : ∑ k ∈ S, (T.filter fun c => c k ≠ none).card = ∑ c ∈ T, c.support.card :=
    sum_card_filter_ne_none fun c hc => hS c (Finset.mem_filter.1 hc).2
  have h1 : S.card * (2 * T.card) ≤ 3 * ∑ c ∈ T, c.support.card := by
    calc S.card * (2 * T.card) = ∑ _k ∈ S, 2 * T.card := by simp
      _ ≤ ∑ k ∈ S, 3 * (T.filter fun c => c k ≠ none).card := Finset.sum_le_sum hk
      _ = 3 * ∑ c ∈ T, c.support.card := by rw [← Finset.mul_sum, hsum]
  have h2 : ∑ c ∈ T, c.support.card ≤ T.card * d := by
    calc _ ≤ ∑ _c ∈ T, d := Finset.sum_le_sum fun c hc => hd c (Finset.mem_filter.1 hc).2
      _ = T.card * d := by simp
  have h3 : T.card * (2 * S.card) ≤ T.card * (3 * d) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h3 hTpos

private theorem vanishes_part_add {P : PartialAssignment V → R} (hv : Vanishes P) (k : V)
    (b : Bool) : Vanishes (part P k none + part P k (some b)) := fun σ => by
  rw [val_add, ← val_update P σ k b]
  exact hv _

private theorem vanishes_part_sub {P : PartialAssignment V → R} (hv : Vanishes P) (k : V)
    (b b' : Bool) : Vanishes (part P k (some b') - part P k (some b)) := fun σ => by
  have h := vanishes_part_add hv k b σ
  have h' := vanishes_part_add hv k b' σ
  rw [val_add] at h h'
  rw [val_sub, sub_eq_zero]
  exact add_left_cancel (h'.trans h.symm)

omit [Fintype V] in
private theorem pivot_b (P : PartialAssignment V → R) (k : V) (b : Bool) :
    P = mulU k (part P k (some b)) + extO k none (part P k none + part P k (some b)) +
      extO k (some !b) (part P k (some !b) - part P k (some b)) := by
  refine (eq_part_add_ext P k).trans ?_
  cases b <;> simp only [mulU, extO, ext_sub, Bool.not_false, Bool.not_true] <;> abel

omit [Fintype V] in
private theorem pivot_star (P : PartialAssignment V → R) (k : V) :
    P = mulU k (-part P k none) + extO k (some false) (part P k none + part P k (some false)) +
      extO k (some true) (part P k none + part P k (some true)) := by
  refine (eq_part_add_ext P k).trans ?_
  simp only [mulU, extO, ext_add, ext_neg]
  abel

/-- The hypotheses of Lemma 3.1 for a table `P` over the variables `S`: it is supported on `S`,
vanishes at every valid assignment, and its cubes fix at most `d` variables. -/
private def Good (S : Finset V) (d : ℕ) (P : PartialAssignment V → R) : Prop :=
  Supp S P ∧ Vanishes P ∧ ∀ c, P c ≠ 0 → c.support.card ≤ d

/-- Splitting along `k`: the sum of the parts free of `k` and fixing `k` to `b` is good over the
other variables, with the same degree bound. -/
private theorem Good.part_add {S : Finset V} {d : ℕ} {P : PartialAssignment V → R}
    (h : Good S d P) (k : V) (b : Bool) :
    Good (S.erase k) d (part P k none + part P k (some b)) := by
  refine ⟨supp_add (supp_part h.1 k _) (supp_part h.1 k _), vanishes_part_add h.2.1 k b,
    fun c hc => ?_⟩
  rcases ne_or_ne_of_add_ne_zero hc with h' | h'
  · exact card_part_none_le h.2.2 h'
  · exact (Nat.le_succ _).trans (card_part_some_le h.2.2 h')

/-- Splitting along `k`: the difference of the two parts fixing `k` is good over the other
variables, with the degree bound lowered by one. -/
private theorem Good.part_sub {S : Finset V} {d : ℕ} {P : PartialAssignment V → R}
    (h : Good S d P) (k : V) (b : Bool) :
    Good (S.erase k) (d - 1) (part P k (some !b) - part P k (some b)) := by
  refine ⟨?_, vanishes_part_sub h.2.1 k b !b, fun c hc => ?_⟩
  · rw [sub_eq_add_neg]
    exact supp_add (supp_part h.1 k _) (supp_neg (supp_part h.1 k _))
  · rcases ne_or_ne_of_sub_ne_zero hc with h' | h'
    · have := card_part_some_le h.2.2 h'
      omega
    · have := card_part_some_le h.2.2 h'
      omega

/-- The structural conclusions of Lemma 3.1 for a table `P` over the variables `S`: the
identity `P = ∑ k, Q k · (x_k + x̄_k - 1)`, the multipliers free of their variable and supported on
`S`, the bound on the total sparsity, and the bound on the coefficients in every seminorm. -/
private def IsDecomp (S : Finset V) (P : PartialAssignment V → R)
    (Q : V → PartialAssignment V → R) : Prop :=
  P = ∑ k ∈ S, mulU k (Q k) ∧ (∀ k ∈ S, Free k (Q k) ∧ Supp S (Q k)) ∧
    ∑ k ∈ S, sparsity (Q k) + sparsity P ≤ sparsity P ^ 2 ∧
    ∀ ν : AddGroupSeminorm R, ∀ k ∈ S, ∀ c, ν (Q k c) ≤ l1 ν P

private theorem isDecomp_zero (S : Finset V) :
    IsDecomp S (0 : PartialAssignment V → R) (fun _ => 0) := by
  refine ⟨?_, fun k _ => ⟨fun c hc => absurd rfl hc, supp_zero S⟩, ?_, fun ν k _ c => ?_⟩
  · simp [mulU_zero]
  · simp [sparsity]
  · simp [l1]

private theorem IsDecomp.assemble {S : Finset V} {k : V} (hk : k ∈ S)
    {P Z R₁ R₂ : PartialAssignment V → R} {Q₁ Q₂ : V → PartialAssignment V → R}
    {o₁ o₂ : Option Bool} (ho : o₁ ≠ o₂) (hP : P = mulU k Z + extO k o₁ R₁ + extO k o₂ R₂)
    (hZ : Free k Z) (hZS : Supp (S.erase k) Z) (h₁ : IsDecomp (S.erase k) R₁ Q₁)
    (h₂ : IsDecomp (S.erase k) R₂ Q₂) {a b c : ℕ} (hab : a ≤ b) (hac : a ≤ c)
    (hsum : a + b + c ≤ sparsity P) (hZa : sparsity Z ≤ a) (hR₁ : sparsity R₁ ≤ a + b)
    (hR₂ : sparsity R₂ ≤ a + c) (hνZ : ∀ (ν : AddGroupSeminorm R) c, ν (Z c) ≤ l1 ν P)
    (hν₁ : ∀ ν : AddGroupSeminorm R, l1 ν R₁ ≤ l1 ν P)
    (hν₂ : ∀ ν : AddGroupSeminorm R, l1 ν R₂ ≤ l1 ν P) :
    IsDecomp S P (fun l => if l = k then Z else extO k o₁ (Q₁ l) + extO k o₂ (Q₂ l)) := by
  obtain ⟨hid₁, hfs₁, hsp₁, hnu₁⟩ := h₁
  obtain ⟨hid₂, hfs₂, hsp₂, hnu₂⟩ := h₂
  set Q : V → PartialAssignment V → R :=
    fun l => if l = k then Z else extO k o₁ (Q₁ l) + extO k o₂ (Q₂ l) with hQ
  have hQk : Q k = Z := by simp [hQ]
  have hQl : ∀ l, l ≠ k → Q l = extO k o₁ (Q₁ l) + extO k o₂ (Q₂ l) := fun l hl => by
    simp [hQ, hl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hrest : ∑ l ∈ S.erase k, mulU l (Q l) = extO k o₁ R₁ + extO k o₂ R₂ := by
      rw [hid₁, hid₂, extO_sum, extO_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlk : l ≠ k := Finset.ne_of_mem_erase hl
      rw [hQl l hlk, mulU_add, extO_mulU_comm hlk.symm, extO_mulU_comm hlk.symm]
    rw [← Finset.add_sum_erase S _ hk, hQk, hrest, hP, add_assoc]
  · intro l hl
    by_cases hlk : l = k
    · rw [hlk, hQk]
      exact ⟨hZ, supp_mono (Finset.erase_subset k S) hZS⟩
    · rw [hQl l hlk]
      have hl' : l ∈ S.erase k := Finset.mem_erase.2 ⟨hlk, hl⟩
      obtain ⟨hf₁, hs₁⟩ := hfs₁ l hl'
      obtain ⟨hf₂, hs₂⟩ := hfs₂ l hl'
      exact ⟨free_add (free_extO_of_ne (Ne.symm hlk) o₁ hf₁)
        (free_extO_of_ne (Ne.symm hlk) o₂ hf₂),
        supp_add (supp_extO hk o₁ (supp_mono (Finset.erase_subset k S) hs₁))
          (supp_extO hk o₂ (supp_mono (Finset.erase_subset k S) hs₂))⟩
  · have hsplit : ∑ l ∈ S, sparsity (Q l) = sparsity Z + ∑ l ∈ S.erase k, sparsity (Q l) := by
      rw [← Finset.add_sum_erase S _ hk, hQk]
    have hbound : ∑ l ∈ S.erase k, sparsity (Q l) ≤
        ∑ l ∈ S.erase k, sparsity (Q₁ l) + ∑ l ∈ S.erase k, sparsity (Q₂ l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l hl => ?_
      rw [hQl l (Finset.ne_of_mem_erase hl)]
      exact (sparsity_add_le _ _).trans
        (Nat.add_le_add (sparsity_extO_le _ _ _) (sparsity_extO_le _ _ _))
    have := sparsity_arith hab hac hsp₁ hsp₂ hR₁ hR₂ hsum
    omega
  · intro ν l hl c'
    by_cases hlk : l = k
    · rw [hlk, hQk]
      exact hνZ ν c'
    · rw [hQl l hlk]
      have hl' : l ∈ S.erase k := Finset.mem_erase.2 ⟨hlk, hl⟩
      have hB : 0 ≤ l1 ν P := l1_nonneg ν P
      have hone : extO k o₁ (Q₁ l) c' = 0 ∨ extO k o₂ (Q₂ l) c' = 0 := by
        by_contra hcon
        rw [not_or] at hcon
        exact ho ((extO_ne_zero (hfs₁ l hl').2 o₁ hcon.1).symm.trans
          (extO_ne_zero (hfs₂ l hl').2 o₂ hcon.2))
      rcases hone with h0 | h0
      · simp only [Pi.add_apply, h0, zero_add]
        exact seminorm_extO_le ν hB k o₂ (fun c'' => (hnu₂ ν l hl' c'').trans (hν₂ ν)) c'
      · simp only [Pi.add_apply, h0, add_zero]
        exact seminorm_extO_le ν hB k o₁ (fun c'' => (hnu₁ ν l hl' c'').trans (hν₁ ν)) c'

/-- **Lemma 3.1** of [Braulov, Filmus, Smal][BraulovFilmusSmal2026], on tables of coefficients.
A succinct polynomial `P` in the dual variables of `S` which vanishes at every valid assignment
(`Vanishes`) is `∑_{k ∈ S} Q_k · (x_k + x̄_k - 1)` for succinct polynomials `Q_k` free of the
variable `k` and supported on `S`, with the total sparsity of the `Q_k` at most `σ ^ 2 - σ` where
`σ` is the sparsity of `P`, the cubes of the `Q_k` of degree at most `3 / 2` times a bound `d` on
the degree of `P`, and every coefficient of every `Q_k` at most the sum of the coefficients of `P`
in every seminorm `ν` (the absolute value over `ℤ` and `ℚ`). -/
private theorem exists_isDecomp (S : Finset V) :
    ∀ (P : PartialAssignment V → R) (d : ℕ), Good S d P →
      ∃ Q : V → PartialAssignment V → R, IsDecomp S P Q ∧
        ∀ k ∈ S, ∀ c, Q k c ≠ 0 → 2 * c.support.card ≤ 3 * d := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro P d hg
    by_cases hP0 : P = 0
    · subst hP0
      exact ⟨fun _ => 0, isDecomp_zero S, fun k _ c hc => absurd rfl hc⟩
    obtain ⟨c₀, hc₀, hc₀pos⟩ := exists_card_pos hg.2.1 hP0
    have hd1 : 1 ≤ d := hc₀pos.trans_le (hg.2.2 c₀ hc₀)
    obtain ⟨k₀, hk₀⟩ := Finset.card_pos.1 (hc₀pos.trans_le (card_le_of_supp hg.1 hc₀))
    by_cases hcase : ∃ k ∈ S, ∃ b : Bool, sparsity (part P k (some b)) ≤
        sparsity (part P k (some !b)) ∧ sparsity (part P k (some b)) < sparsity (part P k none)
    · obtain ⟨k, hk, b, hb₁, hb₂⟩ := hcase
      obtain ⟨Q₁, hQ₁, hdeg₁⟩ := ih _ (Finset.erase_ssubset hk) _ _ (hg.part_add k b)
      obtain ⟨Q₂, hQ₂, hdeg₂⟩ := ih _ (Finset.erase_ssubset hk) _ _ (hg.part_sub k b)
      have hres := IsDecomp.assemble hk (o₁ := none) (o₂ := some !b) (by simp) (pivot_b P k b)
        (free_part P k _) (supp_part hg.1 k _) hQ₁ hQ₂ hb₂.le hb₁ (by
          have := sparsity_part_sum P k
          cases b <;> simp only [Bool.not_false, Bool.not_true] <;> omega) le_rfl
        ((sparsity_add_le _ _).trans (by omega)) ((sparsity_sub_le _ _).trans (by omega))
        (fun ν c => (le_l1 ν _ c).trans (l1_part_le ν P k _)) (fun ν => l1_part_add_le ν P k b)
        (fun ν => (l1_sub_le ν _ _).trans (l1_part_some_some ν P k b))
      refine ⟨_, hres, fun l hl c hc => ?_⟩
      by_cases hlk : l = k
      · simp only [hlk, ↓reduceIte] at hc
        have := card_part_some_le hg.2.2 hc
        omega
      · simp only [hlk, ↓reduceIte, Pi.add_apply] at hc
        have hl' : l ∈ S.erase k := Finset.mem_erase.2 ⟨hlk, hl⟩
        rcases ne_or_ne_of_add_ne_zero hc with h | h
        · exact hdeg₁ l hl' c h
        · have hck : c k = some !b := extO_ne_zero (hQ₂.2.1 l hl').2 (some !b) h
          have e := hdeg₂ l hl' _ (by simpa [extO, ext, hck] using h)
          have e2 := card_support_update_none hck
          omega
    · push Not at hcase
      have hstar : ∀ k ∈ S, sparsity (part P k none) ≤ sparsity (part P k (some false)) ∧
          sparsity (part P k none) ≤ sparsity (part P k (some true)) := by
        intro k hk
        have h0 := hcase k hk false
        have h1 := hcase k hk true
        simp only [Bool.not_false, Bool.not_true] at h0 h1
        omega
      obtain ⟨Q₁, hQ₁, -⟩ := ih _ (Finset.erase_ssubset hk₀) _ _ (hg.part_add k₀ false)
      obtain ⟨Q₂, hQ₂, -⟩ := ih _ (Finset.erase_ssubset hk₀) _ _ (hg.part_add k₀ true)
      have hres := IsDecomp.assemble hk₀ (o₁ := some false) (o₂ := some true) (by simp)
        (pivot_star P k₀) (fun c hc => free_part P k₀ none c (by simpa using hc))
        (supp_neg (supp_part hg.1 k₀ _)) hQ₁ hQ₂ (hstar k₀ hk₀).1 (hstar k₀ hk₀).2
        (sparsity_part_sum P k₀).le (sparsity_neg _).le (sparsity_add_le _ _)
        (sparsity_add_le _ _)
        (fun ν c => by
          rw [Pi.neg_apply, map_neg_eq_map]
          exact (le_l1 ν _ c).trans (l1_part_le ν P k₀ _))
        (fun ν => l1_part_add_le ν P k₀ false) (fun ν => l1_part_add_le ν P k₀ true)
      refine ⟨_, hres, fun l hl c hc => ?_⟩
      have h1 := card_le_of_supp (hres.2.1 l hl).2 hc
      have h2 := two_mul_card_le hg.1 hP0 hg.2.2 hstar
      omega

/-- **Lemma 3.1** of [Braulov, Filmus, Smal][BraulovFilmusSmal2026], with the identity read in
`MvPolynomial (Literal V) R`. A succinct polynomial `P` in the twin variables, over a finite set of
variables `S`, which is `0` at every valid assignment (`x̄_k = 1 - x_k` with `x_k ∈ {0, 1}`) is
`∑_{k ∈ S} Q_k · (x_k + x̄_k - 1)` where `x_k = X (k, true)` and `x̄_k = X (k, false)`, with `Q_k`
succinct and free of `x_k` and `x̄_k`. The multipliers satisfy the bounds on sparsity, degree and
coefficients in every seminorm that the source states, with explicit constants. -/
theorem exists_dual_decomposition {S : Finset V} {P : PartialAssignment V → R} {d : ℕ}
    (hS : Supp S P) (hv : Vanishes P) (hd : ∀ c, P c ≠ 0 → c.support.card ≤ d) :
    ∃ Q : V → PartialAssignment V → R,
      toPoly P = ∑ k ∈ S, toPoly (Q k) * (X (k, true) + X (k, false) - 1) ∧
      (∀ k ∈ S, Free k (Q k) ∧ Supp S (Q k)) ∧
      ∑ k ∈ S, sparsity (Q k) + sparsity P ≤ sparsity P ^ 2 ∧
      (∀ k ∈ S, ∀ c, Q k c ≠ 0 → 2 * c.support.card ≤ 3 * d) ∧
      ∀ ν : AddGroupSeminorm R, ∀ k ∈ S, ∀ c, ν (Q k c) ≤ l1 ν P := by
  obtain ⟨Q, ⟨hid, hfs, hsp, hnu⟩, hdeg⟩ := exists_isDecomp S P d ⟨hS, hv, hd⟩
  refine ⟨Q, ?_, hfs, hsp, hdeg, hnu⟩
  conv_lhs => rw [hid]
  rw [toPoly_sum]
  exact Finset.sum_congr rfl fun k hk => toPoly_mulU (hfs k hk).1

end Finite

end Cslib.Logic.PL.Hitting
