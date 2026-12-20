/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Weighted.PowerSeries
public import Cslib.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.Automata.Weighted.Transducer

/-!
# Kleene–Schützenberger equivalence for weighted formal power series

Equivalence between rational formal power series (built from scalars, letters, addition, Cauchy
product, and proper star), well-formed weighted rational expressions, and series recognizable by
finite linear representations (`Cslib.Automata.Weighted.Rep`), over an arbitrary semiring `F`
(neither commutativity nor negation is required).

This formalizes the rational-series core of Kuich's chapter *Semirings and Formal Power Series*
in the *Handbook of Formal Languages* [Kuich1997] (Volume 1, Chapter 9, pp. 609–677) and
Schützenberger's characterization of recognizable series [Schutzenberger1961].

## Main definitions

* `Cslib.Automata.Weighted.Series.IsRecognizable`: series realized by a finite linear
  representation (`∃ n, RatLe n f`).
* `Cslib.Automata.Weighted.Series.IsRational`: inductive rational closure of scalars and letters
  under addition, Cauchy product, and proper star.
* `Cslib.Automata.Weighted.RatExpr`, `RatExpr.eval`, `RatExpr.IsWellFormed`: syntactic weighted
  rational expressions with properness enforced at every star node.
* `Cslib.Automata.Weighted.Rep.IsNormalized`: Kuich's normalized finite linear representation
  (distinct single initial and final states, no incoming transitions to the initial state, no
  outgoing transitions from the final state).
* `Cslib.Automata.Weighted.RatExpr.ofRegularExpression`,
  `Cslib.Automata.Weighted.RatExpr.toRegularExpression`: translations between Mathlib
  `RegularExpression` and Boolean-valued `RatExpr`.

## Main results

* `Series.isRational_iff_exists_ratExpr`: inductive rational series coincide with well-formed
  rational expressions.
* `Series.IsRational.isRecognizable`: every rational series over any alphabet is recognizable.
* `Rep.isRational_series_of_finite_support`: every finite linear representation whose transition
  matrices vanish outside a finite set of letters realizes a rational series.
* `Series.isRational_iff_isRecognizable`, `Series.isRecognizable_iff_exists_ratExpr`:
  **Kleene–Schützenberger equivalence** over any semiring `F` and finite alphabet `Ω`.
* `Series.isRecognizable_proper_iff_normalized`: a series is both proper and recognizable if and
  only if it is realized by a Kuich normalized representation.
* `Series.isRegular_iff_isRecognizable_ofLanguage`: over `BoolSemiring` and any alphabet `Ω`,
  recognizability coincides with `Language.IsRegular`.

**Scope.** Over an infinite alphabet, `Series.IsRational.isRecognizable` and
`Series.isRegular_iff_isRecognizable_ofLanguage` still hold, whereas the converse
`Series.IsRecognizable → Series.IsRational` requires finite alphabet support (as witnessed by the
inline counterexample over `Ω = ℕ`). Algebraic formal power series and context-free/pushdown
systems from later sections of [Kuich1997] are deliberately scoped separately.

## References

* [W. Kuich, *Semirings and Formal Power Series: Their Relevance to Formal Languages and Automata
  Theory*][Kuich1997], Volume 1, Chapter 9, pp. 609–677.
* [M.-P. Schützenberger, *On the definition of a family of automata*][Schutzenberger1961].
-/

public section

namespace Cslib.Automata.Weighted

open Finset Matrix
open scoped Computability

section Definitions

variable {F : Type*} [Semiring F] {Ω : Type*}

/-- A formal power series is *recognizable* if it is realized by some finite linear representation.
-/
@[expose] def Series.IsRecognizable (f : Series F Ω) : Prop :=
  ∃ n, RatLe n f

theorem Series.isRecognizable_iff_exists_rep {f : Series F Ω} :
    Series.IsRecognizable f ↔ ∃ (Q : Type) (_ : Fintype Q) (r : Rep F Ω Q), r.series = f := by
  constructor
  · rintro ⟨_, Q, hQ, r, _, rfl⟩
    exact ⟨Q, hQ, r, rfl⟩
  · rintro ⟨Q, hQ, r, rfl⟩
    exact ⟨Fintype.card Q, Q, hQ, r, le_rfl, rfl⟩

theorem Series.isRecognizable_iff_exists_fin_rep {f : Series F Ω} :
    Series.IsRecognizable f ↔ ∃ (n : ℕ) (r : Rep F Ω (Fin n)), r.series = f := by
  rw [Series.isRecognizable_iff_exists_rep]
  constructor
  · rintro ⟨Q, _, r, rfl⟩
    exact ⟨Fintype.card Q, r.reindex (Fintype.equivFin Q), r.reindex_series _⟩
  · rintro ⟨n, r, rfl⟩
    exact ⟨Fin n, inferInstance, r, rfl⟩

/-- The inductive family of *rational* formal power series: the smallest class containing scalar
multiples of `1` and single-letter indicators and closed under addition, Cauchy product, and proper
star. -/
inductive Series.IsRational [DecidableEq Ω] : Series F Ω → Prop
  /-- A scalar multiple of the unit series `1`. -/
  | const (c : F) : Series.IsRational (c • Series.one)
  /-- The indicator series of a single letter. -/
  | letter (a : Ω) : Series.IsRational (Series.letter a)
  /-- Closure under addition. -/
  | add {f g : Series F Ω} : Series.IsRational f → Series.IsRational g → Series.IsRational (f + g)
  /-- Closure under Cauchy product. -/
  | mul {f g : Series F Ω} :
      Series.IsRational f → Series.IsRational g → Series.IsRational (Series.mul f g)
  /-- Closure under proper Kleene star. -/
  | kstar {f : Series F Ω} :
      Series.IsRational f → Series.IsProper f → Series.IsRational (Series.kstar f)

namespace Series.IsRational

variable [DecidableEq Ω]

theorem zero : Series.IsRational (0 : Series F Ω) := by
  simpa using const (F := F) (Ω := Ω) 0

theorem one : Series.IsRational (Series.one : Series F Ω) := by
  simpa using const (F := F) (Ω := Ω) 1

theorem smul (c : F) {f : Series F Ω} (hf : Series.IsRational f) :
    Series.IsRational (c • f) := by
  have heq : Series.mul (c • Series.one) f = c • f := by
    rw [Series.smul_mul, Series.one_mul]
  exact heq ▸ mul (const c) hf

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Series F Ω}
    (hf : ∀ i ∈ s, Series.IsRational (f i)) : Series.IsRational (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Series.IsRational

/-- Syntactic weighted rational expressions over semiring `F` and alphabet `Ω`. -/
inductive RatExpr (F Ω : Type*)
  /-- The zero series. -/
  | zero : RatExpr F Ω
  /-- A scalar multiple `c • 1` supported at the empty word. -/
  | const (c : F) : RatExpr F Ω
  /-- A single-letter indicator series. -/
  | letter (a : Ω) : RatExpr F Ω
  /-- Sum of two expressions. -/
  | add (e₁ e₂ : RatExpr F Ω) : RatExpr F Ω
  /-- Cauchy product of two expressions. -/
  | mul (e₁ e₂ : RatExpr F Ω) : RatExpr F Ω
  /-- Kleene star (restricted to proper operands under `IsWellFormed`). -/
  | star (e : RatExpr F Ω) : RatExpr F Ω

namespace RatExpr

/-- Evaluate a weighted rational expression as a formal power series. -/
@[expose] def eval [DecidableEq Ω] : RatExpr F Ω → Series F Ω
  | zero => 0
  | const c => c • Series.one
  | letter a => Series.letter a
  | add e₁ e₂ => e₁.eval + e₂.eval
  | mul e₁ e₂ => Series.mul e₁.eval e₂.eval
  | star e => Series.kstar e.eval

/-- Properness condition for weighted rational expressions: every `star e` subexpression evaluates
to a proper (quasiregular) series (`e.eval [] = 0`). -/
@[expose] def IsWellFormed [DecidableEq Ω] : RatExpr F Ω → Prop
  | zero => True
  | const _ => True
  | letter _ => True
  | add e₁ e₂ => e₁.IsWellFormed ∧ e₂.IsWellFormed
  | mul e₁ e₂ => e₁.IsWellFormed ∧ e₂.IsWellFormed
  | star e => e.IsWellFormed ∧ Series.IsProper e.eval

/-- Construct a rational expression for the proper part `Series.ne e.eval` of `e`. -/
@[expose] def properPart [DecidableEq Ω] : RatExpr F Ω → RatExpr F Ω
  | zero => zero
  | const _ => zero
  | letter a => letter a
  | add e₁ e₂ => add e₁.properPart e₂.properPart
  | mul e₁ e₂ => add (mul (const (e₁.eval [])) e₂.properPart) (mul e₁.properPart e₂)
  | star e => mul e.properPart (star e.properPart)

private theorem ne_mul_eq (f g : Series F Ω) :
    Series.ne (Series.mul f g) =
      Series.mul (f [] • Series.one) (Series.ne g) + Series.mul (Series.ne f) g := by
  have hf : f = f [] • Series.one + Series.ne f := by
    funext w
    cases w <;> simp [Series.one, Series.ne]
  have h1 : Series.mul f g = f [] • g + Series.mul (Series.ne f) g := by
    conv_lhs => rw [hf]
    rw [Series.add_mul, Series.smul_mul, Series.one_mul]
  funext w
  rw [h1, Series.smul_mul, Series.one_mul]
  cases w with
  | nil => simp [Series.ne, Series.mul_nil]
  | cons a w => simp [Series.ne]

theorem eval_properPart [DecidableEq Ω] (e : RatExpr F Ω) :
    e.properPart.eval = Series.ne e.eval := by
  induction e with
  | zero => funext w; cases w <;> simp [properPart, eval, Series.ne]
  | const c => funext w; cases w <;> simp [properPart, eval, Series.one, Series.ne]
  | letter a => funext w; cases w <;> simp [properPart, eval, Series.letter, Series.ne]
  | add e₁ e₂ ih₁ ih₂ =>
    funext w
    cases w <;> simp [properPart, eval, ih₁, ih₂, Series.ne]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [properPart, eval, ih₁, ih₂, ne_mul_eq]
  | star e ih =>
    simp only [properPart, eval, ih, Series.kstar_ne]
    funext w
    cases w with
    | nil => simp [Series.ne, Series.mul_nil]
    | cons a w =>
      have h := congrFun (Series.kstar_eq e.eval) (a :: w)
      simp only [Pi.add_apply, Series.one, List.cons_ne_nil, ↓reduceIte, zero_add] at h
      simp [Series.ne, h]

theorem IsWellFormed.properPart [DecidableEq Ω] {e : RatExpr F Ω} (h : e.IsWellFormed) :
    e.properPart.IsWellFormed := by
  induction e with
  | zero | const _ | letter _ => trivial
  | add e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mul e₁ e₂ ih₁ ih₂ => exact ⟨⟨trivial, ih₂ h.2⟩, ih₁ h.1, h.2⟩
  | star e ih =>
    exact ⟨ih h.1, ih h.1, by rw [eval_properPart]; exact Series.isProper_ne _⟩

end RatExpr

theorem Series.isRational_iff_exists_ratExpr [DecidableEq Ω] {f : Series F Ω} :
    Series.IsRational f ↔ ∃ e : RatExpr F Ω, e.IsWellFormed ∧ e.eval = f := by
  constructor
  · intro h
    induction h with
    | const c => exact ⟨.const c, trivial, rfl⟩
    | letter a => exact ⟨.letter a, trivial, rfl⟩
    | add _ _ ih₁ ih₂ =>
      obtain ⟨e₁, h1, rfl⟩ := ih₁
      obtain ⟨e₂, h2, rfl⟩ := ih₂
      exact ⟨.add e₁ e₂, ⟨h1, h2⟩, rfl⟩
    | mul _ _ ih₁ ih₂ =>
      obtain ⟨e₁, h1, rfl⟩ := ih₁
      obtain ⟨e₂, h2, rfl⟩ := ih₂
      exact ⟨.mul e₁ e₂, ⟨h1, h2⟩, rfl⟩
    | kstar _ hp ih =>
      obtain ⟨e, he, rfl⟩ := ih
      exact ⟨.star e, ⟨he, hp⟩, rfl⟩
  · rintro ⟨e, hwf, rfl⟩
    induction e with
    | zero => exact Series.IsRational.zero
    | const c => exact Series.IsRational.const c
    | letter a => exact Series.IsRational.letter a
    | add e₁ e₂ ih₁ ih₂ => exact (ih₁ hwf.1).add (ih₂ hwf.2)
    | mul e₁ e₂ ih₁ ih₂ => exact (ih₁ hwf.1).mul (ih₂ hwf.2)
    | star e ih => exact (ih hwf.1).kstar hwf.2

end Definitions

section KleeneSchutzenberger

variable {F : Type*} [Semiring F] {Ω : Type*}

/-- Every rational formal power series over any alphabet and semiring is recognizable by a finite
linear representation. -/
theorem Series.IsRational.isRecognizable [DecidableEq Ω] {f : Series F Ω}
    (h : Series.IsRational f) : Series.IsRecognizable f := by
  induction h with
  | const c => exact ⟨1, RatLe.one.smul c⟩
  | letter a => exact ⟨2, RatLe.letter a⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨n, hn⟩ := ih₁
    obtain ⟨m, hm⟩ := ih₂
    exact ⟨n + m, hn.add hm⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨n, hn⟩ := ih₁
    obtain ⟨m, hm⟩ := ih₂
    exact ⟨n + m, hn.mul hm⟩
  | kstar _ _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, hn.kstar⟩

/-- Sum of weights of non-empty paths from `p` to `q` whose strictly intermediate states are all
below `k`. -/
private def bddPathPos {n : ℕ} (r : Rep F Ω (Fin n)) (k : ℕ) (p q : Fin n) : Series F Ω
  | [] => 0
  | [a] => r.mu a p q
  | a :: b :: w =>
    ∑ j : Fin n, if j.val < k then r.mu a p j * bddPathPos r k j q (b :: w) else 0

private theorem bddPathPos_isProper {n : ℕ} (r : Rep F Ω (Fin n)) (k : ℕ) (p q : Fin n) :
    Series.IsProper (bddPathPos r k p q) := rfl

private theorem bddPathPos_zero [DecidableEq Ω] {n : ℕ} (r : Rep F Ω (Fin n))
    (s : Finset Ω) (hs : ∀ a ∉ s, r.mu a = 0) (p q : Fin n) :
    bddPathPos r 0 p q = ∑ a ∈ s, r.mu a p q • Series.letter a := by
  funext w
  match w with
  | [] => simp [bddPathPos, Series.letter]
  | [b] =>
    simp only [bddPathPos, Finset.sum_apply, Pi.smul_apply, Series.letter, smul_eq_mul,
      List.cons.injEq, and_true, mul_ite, mul_one, mul_zero]
    by_cases hb : b ∈ s
    · rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab; simp [Ne.symm hab]
      · intro h; exact absurd hb h
    · rw [Finset.sum_eq_zero fun a ha => ite_eq_right (fun h : b = a => hb (h ▸ ha)), hs b hb]
      rfl
  | a :: b :: w => simp [bddPathPos, Series.letter]

private theorem bddPathPos_top {n : ℕ} (r : Rep F Ω (Fin n)) (p q : Fin n) :
    ∀ {w : List Ω}, w ≠ [] → bddPathPos r n p q w = (w.map r.mu).prod p q
  | [], h => absurd rfl h
  | [a], _ => by simp [bddPathPos]
  | a :: b :: w, _ => by
    rw [bddPathPos, List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.isLt, ↓reduceIte]
    rw [bddPathPos_top r j q (List.cons_ne_nil b w)]

private theorem bddPathPos_mul_cons {n : ℕ} (r : Rep F Ω (Fin n)) (k : ℕ) (p m : Fin n)
    (g : Series F Ω) (a b : Ω) (w : List Ω) :
    Series.mul (bddPathPos r k p m) g (a :: b :: w) =
      r.mu a p m * g (b :: w) +
        ∑ j : Fin n, if j.val < k then
          r.mu a p j * Series.mul (bddPathPos r k j m) g (b :: w) else 0 := by
  rw [Series.mul, List.length_cons, Finset.sum_range_succ']
  simp only [List.take_zero, List.drop_zero, bddPathPos, MulZeroClass.zero_mul, add_zero]
  rw [List.length_cons, Finset.sum_range_succ']
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, bddPathPos]
  rw [add_comm]
  congr 1
  simp_rw [Finset.sum_mul, ite_mul, MulZeroClass.zero_mul, _root_.mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [← Finset.mul_sum]
    congr 1
    symm
    rw [Series.mul, List.length_cons, Finset.sum_range_succ']
    simp [bddPathPos]
  · simp

/-- Splitting a path through states `< k + 1` at its first visit to state `m = ⟨k, hk⟩`. -/
private theorem bddPathPos_succ_eq_add_mul {n k : ℕ} (hk : k < n) (r : Rep F Ω (Fin n))
    (p q : Fin n) :
    bddPathPos r (k + 1) p q =
      bddPathPos r k p q +
        Series.mul (bddPathPos r k p ⟨k, hk⟩) (bddPathPos r (k + 1) ⟨k, hk⟩ q) := by
  funext w
  induction w generalizing p with
  | nil => simp [bddPathPos, Series.mul_nil]
  | cons a rest ih =>
    cases rest with
    | nil =>
      rw [Pi.add_apply, Series.mul]
      simp [bddPathPos, Finset.sum_range_succ]
    | cons b w =>
      rw [Pi.add_apply, bddPathPos_mul_cons r k p ⟨k, hk⟩]
      have hsplit (f : Fin n → F) :
          (∑ j : Fin n, if j.val < k + 1 then f j else 0) =
            (∑ j : Fin n, if j.val < k then f j else 0) + f ⟨k, hk⟩ := by
        rw [← Fintype.sum_ite_eq' ⟨k, hk⟩ f, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy j.val k with hlt | heq | hgt
        · simp [hlt, Nat.lt_succ_of_lt hlt, Fin.ext_iff, Nat.ne_of_lt hlt]
        · simp [Fin.ext_iff, heq]
        · simp [Nat.not_lt.2 hgt.le, Nat.not_lt.2 (Nat.succ_le_of_lt hgt),
            Fin.ext_iff, Nat.ne_of_gt hgt]
      rw [bddPathPos, hsplit]
      have hsub :
          (∑ j : Fin n, if j.val < k then r.mu a p j * bddPathPos r (k + 1) j q (b :: w) else 0) =
            (∑ j : Fin n, if j.val < k then r.mu a p j * bddPathPos r k j q (b :: w) else 0) +
              ∑ j : Fin n, if j.val < k then
                r.mu a p j * Series.mul (bddPathPos r k j ⟨k, hk⟩)
                  (bddPathPos r (k + 1) ⟨k, hk⟩ q) (b :: w) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rw [ih j, Pi.add_apply, _root_.mul_add]
        · rw [add_zero]
      rw [hsub, bddPathPos, add_assoc, add_comm (r.mu a p ⟨k, hk⟩ * _)]

/-- Weighted Kleene elimination step: adding state `m = ⟨k, hk⟩` as an allowed intermediate state
inserts `(P^(k)_{m,m})*` between `P^(k)_{p,m}` and `P^(k)_{m,q}`. -/
private theorem bddPathPos_succ {n k : ℕ} (hk : k < n) (r : Rep F Ω (Fin n)) (p q : Fin n) :
    bddPathPos r (k + 1) p q =
      bddPathPos r k p q +
        Series.mul (bddPathPos r k p ⟨k, hk⟩)
          (Series.mul (Series.kstar (bddPathPos r k ⟨k, hk⟩ ⟨k, hk⟩))
            (bddPathPos r k ⟨k, hk⟩ q)) := by
  have hdiag :
      bddPathPos r (k + 1) ⟨k, hk⟩ q =
        Series.mul (Series.kstar (bddPathPos r k ⟨k, hk⟩ ⟨k, hk⟩))
          (bddPathPos r k ⟨k, hk⟩ q) := by
    refine (Series.eq_mul_add_iff (bddPathPos_isProper r k ⟨k, hk⟩ ⟨k, hk⟩)).1 ?_
    exact (bddPathPos_succ_eq_add_mul hk r ⟨k, hk⟩ q).trans (add_comm _ _)
  rw [bddPathPos_succ_eq_add_mul hk r p q, hdiag]

private theorem isRational_bddPathPos [DecidableEq Ω] {n : ℕ} (r : Rep F Ω (Fin n))
    (s : Finset Ω) (hs : ∀ a ∉ s, r.mu a = 0) :
    ∀ k ≤ n, ∀ p q : Fin n, Series.IsRational (bddPathPos r k p q)
  | 0, _, p, q => by
    rw [bddPathPos_zero r s hs p q]
    exact Series.IsRational.sum s fun a _ => (Series.IsRational.letter a).smul (r.mu a p q)
  | k + 1, hk, p, q => by
    have hk' : k < n := Nat.lt_of_succ_le hk
    have ih := isRational_bddPathPos r s hs k (Nat.le_of_lt hk')
    rw [bddPathPos_succ hk' r p q]
    exact (ih p q).add ((ih p ⟨k, hk'⟩).mul
      (((ih ⟨k, hk'⟩ ⟨k, hk'⟩).kstar (bddPathPos_isProper _ _ _ _)).mul (ih ⟨k, hk'⟩ q)))

/-- Every finite linear representation whose transitions vanish outside a finite set of letters
realizes a rational formal power series (over an arbitrary semiring `F`). -/
theorem Rep.isRational_series_of_finite_support [DecidableEq Ω] {Q : Type*} [Fintype Q]
    (r : Rep F Ω Q) (s : Finset Ω) (hs : ∀ a ∉ s, r.mu a = 0) :
    Series.IsRational r.series := by
  let e := Fintype.equivFin Q
  let r' : Rep F Ω (Fin (Fintype.card Q)) := r.reindex e
  have hs' : ∀ a ∉ s, r'.mu a = 0 := fun a ha => by
    ext p q
    simp [r', Rep.reindex, hs a ha]
  have hser : r'.series =
      (r'.lam ⬝ᵥ r'.gam) • Series.one +
        ∑ p : Fin (Fintype.card Q), ∑ q : Fin (Fintype.card Q),
          Series.mul (r'.lam p • bddPathPos r' (Fintype.card Q) p q)
            (r'.gam q • Series.one) := by
    funext w
    cases w with
    | nil =>
      simp [Rep.series, Rep.tail, Series.one, Series.mul_nil, bddPathPos]
    | cons a w =>
      have htail : r'.tail (a :: w) = ((a :: w).map r'.mu).prod *ᵥ r'.gam := by
        simpa [Rep.tail] using r'.tail_append (a :: w) []
      have hconst : ((r'.lam ⬝ᵥ r'.gam) • Series.one : Series F Ω) (a :: w) = 0 := by
        simp [Series.one]
      rw [Pi.add_apply, hconst, zero_add]
      simp only [Finset.sum_apply, Series.mul_const_one, Pi.smul_apply, smul_eq_mul, Rep.series,
        htail, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [bddPathPos_top r' p q (List.cons_ne_nil a w), _root_.mul_assoc]
  rw [← r.reindex_series e, hser]
  refine (Series.IsRational.const _).add (Series.IsRational.sum _ fun p _ =>
    Series.IsRational.sum _ fun q _ => ?_)
  exact ((isRational_bddPathPos r' s hs' (Fintype.card Q) le_rfl p q).smul _).mul
    (Series.IsRational.const _)

/-- **Kleene–Schützenberger Theorem** ([Kuich1997], Volume 1, Chapter 9; [Schutzenberger1961]):
over any semiring `F` and finite alphabet `Ω`, a formal power series is rational if and only if
it is recognizable by a finite linear representation. -/
theorem Series.isRational_iff_isRecognizable [Finite Ω] [DecidableEq Ω] {f : Series F Ω} :
    Series.IsRational f ↔ Series.IsRecognizable f := by
  have := Fintype.ofFinite Ω
  constructor
  · exact Series.IsRational.isRecognizable
  · rw [Series.isRecognizable_iff_exists_rep]
    rintro ⟨Q, _, r, rfl⟩
    exact r.isRational_series_of_finite_support Finset.univ
      fun a ha => absurd (Finset.mem_univ a) ha

/-- **Kleene–Schützenberger Theorem (syntactic expressions)**: over any semiring `F` and finite
alphabet `Ω`, a formal power series is recognizable by a finite linear representation if and only
if it is denoted by a well-formed weighted rational expression. -/
theorem Series.isRecognizable_iff_exists_ratExpr [Finite Ω] [DecidableEq Ω] {f : Series F Ω} :
    Series.IsRecognizable f ↔ ∃ e : RatExpr F Ω, e.IsWellFormed ∧ e.eval = f :=
  Series.isRational_iff_isRecognizable.symm.trans Series.isRational_iff_exists_ratExpr

end KleeneSchutzenberger

section NormalizedAutomaton

variable {F : Type*} [Semiring F] {Ω : Type*}

/-- Kuich's normalized finite linear representation (single initial state `i` with weight `1` and no
incoming transitions; distinct single final state `e` with weight `1` and no outgoing transitions).
-/
structure Rep.IsNormalized {Q : Type*} [DecidableEq Q] (r : Rep F Ω Q) (i e : Q) : Prop where
  /-- The initial and final states are distinct, so the represented series is proper. -/
  init_ne_final : i ≠ e
  /-- Only `i` has nonzero initial weight, equal to `1`. -/
  lam_eq : r.lam = Pi.single i 1
  /-- Only `e` has nonzero final weight, equal to `1`. -/
  gam_eq : r.gam = Pi.single e 1
  /-- No transition enters the initial state `i`. -/
  no_incoming : ∀ a q, r.mu a q i = 0
  /-- No transition leaves the final state `e`. -/
  no_outgoing : ∀ a q, r.mu a e q = 0

theorem Rep.normalize_isNormalized {Q : Type*} [Fintype Q] [DecidableEq Q] (r : Rep F Ω Q) :
    r.normalize.IsNormalized none (some none) where
  init_ne_final := by simp
  lam_eq := by
    ext q
    rcases q with _ | _ | q <;> simp [Rep.normalize]
  gam_eq := by
    ext q
    rcases q with _ | _ | q <;> simp [Rep.normalize]
  no_incoming := r.normalize_mu_init
  no_outgoing := r.normalize_mu_final

theorem Rep.IsNormalized.isProper {Q : Type*} [Fintype Q] [DecidableEq Q] {r : Rep F Ω Q}
    {i e : Q} (h : r.IsNormalized i e) : Series.IsProper r.series := by
  rw [Series.IsProper, Rep.series, Rep.tail, h.lam_eq, h.gam_eq, dotProduct]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : q = i
  · subst hq
    simp [Pi.single_eq_of_ne h.init_ne_final]
  · simp [Pi.single_eq_of_ne hq]

/-- A formal power series is both proper and recognizable if and only if it is realized by a Kuich
normalized finite linear representation. -/
theorem Series.isRecognizable_proper_iff_normalized {f : Series F Ω} :
    (Series.IsProper f ∧ Series.IsRecognizable f) ↔
      ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (r : Rep F Ω Q) (i e : Q),
        r.IsNormalized i e ∧ r.series = f := by
  constructor
  · rintro ⟨hf, hrec⟩
    obtain ⟨Q, _, r, rfl⟩ := Series.isRecognizable_iff_exists_rep.1 hrec
    classical
    refine ⟨Option (Option Q), inferInstance, inferInstance, r.normalize, none, some none,
      r.normalize_isNormalized, ?_⟩
    funext w
    rw [r.normalize_series, Series.ne_eq_self hf]
  · rintro ⟨Q, hQ, _, r, _, _, hnorm, rfl⟩
    exact ⟨hnorm.isProper, Series.isRecognizable_iff_exists_rep.2 ⟨Q, hQ, r, rfl⟩⟩

end NormalizedAutomaton

section BooleanSpecialization

variable {Ω : Type*}

/-- Translate a Mathlib `RegularExpression Ω` into a well-formed Boolean-valued weighted rational
expression, enforcing properness under every `star` via `RatExpr.properPart`. -/
@[expose] def RatExpr.ofRegularExpression [DecidableEq Ω] :
    RegularExpression Ω → RatExpr BoolSemiring Ω
  | .zero => .zero
  | .epsilon => .const 1
  | .char a => .letter a
  | .plus P Q => .add (ofRegularExpression P) (ofRegularExpression Q)
  | .comp P Q => .mul (ofRegularExpression P) (ofRegularExpression Q)
  | .star P => .star (ofRegularExpression P).properPart

theorem RatExpr.ofRegularExpression_isWellFormed [DecidableEq Ω] (r : RegularExpression Ω) :
    (RatExpr.ofRegularExpression r).IsWellFormed := by
  induction r with
  | zero | epsilon | char _ => trivial
  | plus _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | comp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | star P ih =>
    exact ⟨ih.properPart, by rw [RatExpr.eval_properPart]; exact Series.isProper_ne _⟩

theorem RatExpr.supportLang_ofRegularExpression [DecidableEq Ω] (r : RegularExpression Ω) :
    Series.supportLang (RatExpr.ofRegularExpression r).eval = r.matches' := by
  induction r with
  | zero => exact Series.supportLang_zero
  | epsilon => simp [ofRegularExpression, RatExpr.eval]
  | char a => exact Series.supportLang_letter a
  | plus P Q ih₁ ih₂ =>
    rw [ofRegularExpression, eval, Series.supportLang_add, ih₁, ih₂]
    rfl
  | comp P Q ih₁ ih₂ =>
    rw [ofRegularExpression, eval, Series.supportLang_mul, ih₁, ih₂]
    rfl
  | star P ih =>
    rw [ofRegularExpression, eval, eval_properPart, Series.kstar_ne, Series.supportLang_kstar, ih]
    rfl

/-- Translate a Boolean-valued weighted rational expression into a Mathlib `RegularExpression Ω`. -/
@[expose] def RatExpr.toRegularExpression : RatExpr BoolSemiring Ω → RegularExpression Ω
  | .zero => 0
  | .const c => if c = 1 then 1 else 0
  | .letter a => .char a
  | .add e₁ e₂ => e₁.toRegularExpression + e₂.toRegularExpression
  | .mul e₁ e₂ => e₁.toRegularExpression * e₂.toRegularExpression
  | .star e => .star e.toRegularExpression

theorem RatExpr.matches'_toRegularExpression [DecidableEq Ω] (e : RatExpr BoolSemiring Ω) :
    e.toRegularExpression.matches' = Series.supportLang e.eval := by
  induction e with
  | zero => simp [toRegularExpression, eval]
  | const c =>
    rcases BoolSemiring.eq_zero_or_eq_one c with rfl | rfl
    · simp [toRegularExpression, eval, BoolSemiring.zero_ne_one]
    · simp [toRegularExpression, eval]
  | letter a => simp [toRegularExpression, eval]
  | add e₁ e₂ ih₁ ih₂ =>
    rw [toRegularExpression, RegularExpression.matches'_add, ih₁, ih₂, eval, Series.supportLang_add]
  | mul e₁ e₂ ih₁ ih₂ =>
    rw [toRegularExpression, RegularExpression.matches'_mul, ih₁, ih₂, eval, Series.supportLang_mul]
  | star e ih =>
    rw [toRegularExpression, eval, Series.supportLang_kstar, ← ih]
    rfl

/-- Over any alphabet, a language is regular (in the sense of Mathlib/CSLib) if and only if its
Boolean indicator series is recognizable by a finite `BoolSemiring`-linear representation. -/
theorem Series.isRegular_iff_isRecognizable_ofLanguage {L : Language Ω} :
    L.IsRegular ↔ Series.IsRecognizable (Series.ofLanguage L) := by
  classical
  constructor
  · intro hL
    obtain ⟨Q, _, M, rfl⟩ := Cslib.Language.IsRegular.iff_dfa.1 hL
    have := Fintype.ofFinite Q
    refine Series.isRecognizable_iff_exists_rep.2 ⟨Q, inferInstance, Rep.ofDA M, ?_⟩
    funext w
    rw [Rep.ofDA_series]
    by_cases hw : Acceptor.Accepts M w <;> simp [Series.ofLanguage, hw]
  · intro hrec
    obtain ⟨Q, _, r, hr⟩ := Series.isRecognizable_iff_exists_rep.1 hrec
    let nfa : NA.FinAcc Q Ω :=
      { Tr := fun q a q' => r.mu a q q' = 1
        start := {q | r.lam q = 1}
        accept := {q | r.gam q = 1} }
    have htail : ∀ (w : List Ω) (q : Q),
        r.tail w q = 1 ↔ ∃ q' ∈ nfa.accept, nfa.MTr q w q' := by
      intro w
      induction w with
      | nil =>
        intro q
        simp [Rep.tail, nfa]
      | cons a w ih =>
        intro q
        rw [Rep.tail, Matrix.mulVec, dotProduct, BoolSemiring.sum_eq_one_iff]
        simp only [Finset.mem_univ, true_and, BoolSemiring.mul_eq_one_iff, ih, LTS.MTr.cons_iff]
        exact ⟨fun ⟨q₁, htr, q', hacc, hmtr⟩ => ⟨q', hacc, q₁, htr, hmtr⟩,
          fun ⟨q', hacc, q₁, htr, hmtr⟩ => ⟨q₁, htr, q', hacc, hmtr⟩⟩
    refine Cslib.Language.IsRegular.iff_nfa.2 ⟨Q, inferInstance, nfa, ?_⟩
    ext w
    rw [Acceptor.mem_language, ← Series.supportLang_ofLanguage L, ← hr, Series.mem_supportLang,
      Rep.series, dotProduct, BoolSemiring.sum_eq_one_iff]
    simp only [Finset.mem_univ, true_and, BoolSemiring.mul_eq_one_iff, htail]
    rfl

end BooleanSpecialization

section Witnesses

/-- Finite-support witness for `IsRational`: every rational series vanishes on all words containing
a letter outside some finite set. -/
private theorem exists_finset_support_of_isRational {F Ω : Type*} [Semiring F] [DecidableEq Ω]
    {f : Series F Ω} (hf : Series.IsRational f) :
    ∃ s : Finset Ω, ∀ w : List Ω, (∃ a ∈ w, a ∉ s) → f w = 0 := by
  induction hf with
  | const c =>
    refine ⟨∅, fun w hw => ?_⟩
    obtain ⟨a, ha, _⟩ := hw
    have hne : w ≠ [] := List.ne_nil_of_mem ha
    simp [Series.one, hne]
  | letter b =>
    refine ⟨{b}, fun w hw => ?_⟩
    obtain ⟨a, ha, hne⟩ := hw
    have hwne : w ≠ [b] := fun h => hne (by simpa [h] using ha)
    simp [Series.letter, hwne]
  | add _ _ ih₁ ih₂ =>
    classical
    obtain ⟨s₁, hs₁⟩ := ih₁
    obtain ⟨s₂, hs₂⟩ := ih₂
    refine ⟨s₁ ∪ s₂, fun w ⟨a, ha, hnot⟩ => ?_⟩
    simp only [Finset.mem_union, not_or] at hnot
    simp [hs₁ w ⟨a, ha, hnot.1⟩, hs₂ w ⟨a, ha, hnot.2⟩]
  | mul _ _ ih₁ ih₂ =>
    classical
    obtain ⟨s₁, hs₁⟩ := ih₁
    obtain ⟨s₂, hs₂⟩ := ih₂
    refine ⟨s₁ ∪ s₂, fun w ⟨a, ha, hnot⟩ => ?_⟩
    simp only [Finset.mem_union, not_or] at hnot
    rw [Series.mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hsplit : a ∈ w.take k ∨ a ∈ w.drop k := by
      rwa [← List.mem_append, List.take_append_drop]
    rcases hsplit with h1 | h2
    · rw [hs₁ _ ⟨a, h1, hnot.1⟩, MulZeroClass.zero_mul]
    · rw [hs₂ _ ⟨a, h2, hnot.2⟩, MulZeroClass.mul_zero]
  | @kstar f _ _ ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s, fun w => ?_⟩
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | ind n ihw =>
      intro ⟨a, ha, hnot⟩
      cases w with
      | nil => simp at ha
      | cons b o =>
        rw [Series.kstar_cons]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [mem_range] at hk
        have hsplit : a ∈ b :: o.take k ∨ a ∈ o.drop k := by
          have : (b :: o.take k) ++ o.drop k = b :: o := by
            rw [List.cons_append, List.take_append_drop]
          rwa [← List.mem_append, this]
        rcases hsplit with h1 | h2
        · rw [hs _ ⟨a, h1, hnot⟩, MulZeroClass.zero_mul]
        · have hlen : (o.drop k).length < n := by
            rw [← hn, List.length_cons, List.length_drop]
            omega
          rw [ihw _ hlen (o.drop k) rfl ⟨a, h2, hnot⟩, MulZeroClass.mul_zero]

/-- Counterexample showing finiteness of the alphabet (or finite transition support) cannot be
dropped from `Series.isRational_iff_isRecognizable`: over `Ω = ℕ`, the constant-1 series on all
words is recognizable by a 1-state representation over `ℕ`, yet not rational. -/
private example : ∃ f : Series ℕ ℕ, Series.IsRecognizable f ∧ ¬ Series.IsRational f := by
  let r : Rep ℕ ℕ Unit := ⟨1, fun _ => 1, 1⟩
  refine ⟨r.series, Series.isRecognizable_iff_exists_rep.2 ⟨Unit, inferInstance, r, rfl⟩, ?_⟩
  intro hrat
  obtain ⟨s, hs⟩ := exists_finset_support_of_isRational hrat
  let m := s.sup id + 1
  have hm : m ∉ s := fun h => by
    have : m ≤ s.sup id := Finset.le_sup (f := id) h
    omega
  have h0 : r.series [m] = 0 := hs [m] ⟨m, List.mem_singleton_self m, hm⟩
  have h1 : r.series [m] = 1 := by simp [r, Rep.series, Rep.tail, dotProduct, Matrix.mulVec]
  omega

/-- Over an infinite alphabet `Ω = ℕ`, `Series.isRegular_iff_isRecognizable_ofLanguage` still
holds without any finiteness hypothesis on `Ω`. -/
private example : Series.IsRecognizable (Series.ofLanguage (⊤ : Language ℕ)) :=
  Series.isRegular_iff_isRecognizable_ofLanguage.1 Cslib.Language.IsRegular.top

/-- Non-commutative semiring witness (`Matrix (Fin 2) (Fin 2) ℕ`) and ring witness (`ℤ`) exercising
`Series.isRational_iff_isRecognizable` without commutativity or positivity assumptions. -/
private example (r : Rep (Matrix (Fin 2) (Fin 2) ℕ) Bool (Fin 2)) :
    Series.IsRational r.series :=
  Series.isRational_iff_isRecognizable.2
    (Series.isRecognizable_iff_exists_rep.2 ⟨Fin 2, inferInstance, r, rfl⟩)

private example (e : RatExpr ℤ Bool) (h : e.IsWellFormed) :
    Series.IsRecognizable e.eval :=
  Series.isRecognizable_iff_exists_ratExpr.2 ⟨e, h, rfl⟩

end Witnesses

end Cslib.Automata.Weighted
