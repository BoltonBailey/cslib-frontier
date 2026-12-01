/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Colored cycle covers as solutions of linear equations

The projection of the manuscript of #8623 from the incidence-graph 2-CNF to the Hamiltonian cycle
polynomial [Anonymous, Proposition 9][Anonymous2026MonotoneCNF] gives each arc `e = (i, j)`,
`i ≠ j`, of the complete directed graph on `Fin n` three bits: *omitted*, *red* and *blue*. It
imposes
integer linear equations on the bits:

* each arc has exactly one of its three bits;
* each vertex has exactly one red or blue arc in and one out;
* each vertex has as many blue arcs in as out;
* no blue arc leaves a fixed vertex `r`.

The solutions are exactly the encodings `enc σ B` of a permutation `σ` without fixed points and a
`σ`-invariant set `B` of vertices avoiding `r`: arc `(i, j)` is chosen when `σ i = j`, and blue when
moreover `i ∈ B` (`Cslib.Circuits.IncidenceCNF.CycleCover.isSolution_iff`). The chosen arcs form the
cycle cover of `σ`, and the blue ones are the cycles in `B`.

## Main definitions

* `Cslib.Circuits.IncidenceCNF.CycleCover.Arc`, `Bit`, `Eqn`: arcs, bits and equations.
* `Cslib.Circuits.IncidenceCNF.CycleCover.form`, `target`: the left and right sides.
* `Cslib.Circuits.IncidenceCNF.CycleCover.enc`: the encoding of a colored cycle cover.

## Main results

* `Cslib.Circuits.IncidenceCNF.CycleCover.isSolution_iff`: the solutions are the encodings.
* `Cslib.Circuits.IncidenceCNF.CycleCover.abs_form_le`: every form lies within the range of its
  equation, `3` for an arc and `6 n` for a vertex.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Proposition 9][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.Circuits.IncidenceCNF.CycleCover

open Finset

variable {n : ℕ}

/-- The arcs `(i, j)`, `i ≠ j`, of the complete directed graph on `Fin n`. -/
abbrev Arc (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- The bits: for each arc, `0` omitted, `1` red and `2` blue. -/
abbrev Bit (n : ℕ) := Arc n × Fin 3

/-- The equations: one per arc, the in-degree, out-degree and blue balance of each vertex, and the
root. -/
abbrev Eqn (n : ℕ) := Arc n ⊕ Fin n ⊕ Fin n ⊕ Fin n ⊕ Unit

instance : DecidableEq (Eqn n) := fun a b => by unfold Eqn at a b; exact decEq a b

instance : Fintype (Eqn n) := by unfold Eqn; infer_instance

/-- The coefficients of the equations, with root `r`. -/
@[expose] def coef (r : Fin n) : Eqn n → Bit n → ℤ
  | .inl e, a => if a.1 = e then 1 else 0
  | .inr (.inl v), a => if a.1.val.2 = v ∧ a.2 ≠ 0 then 1 else 0
  | .inr (.inr (.inl v)), a => if a.1.val.1 = v ∧ a.2 ≠ 0 then 1 else 0
  | .inr (.inr (.inr (.inl v))), a =>
    (if a.1.val.2 = v ∧ a.2 = 2 then 1 else 0) - if a.1.val.1 = v ∧ a.2 = 2 then 1 else 0
  | .inr (.inr (.inr (.inr _))), a => if a.1.val.1 = r ∧ a.2 = 2 then 1 else 0

/-- The right sides: `1` for the arcs and degrees, `0` for the blue balances and the root. -/
@[expose] def target : Eqn n → ℤ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 0

/-- The left side of an equation at the bits `x`. -/
@[expose] def form (r : Fin n) (q : Eqn n) (x : Bit n → Bool) : ℤ :=
  ∑ a, coef r q a * if x a then 1 else 0

/-- The bits `x` solve every equation. -/
@[expose] def IsSolution (r : Fin n) (x : Bit n → Bool) : Prop := ∀ q, form r q x = target q

instance (r : Fin n) : DecidablePred (IsSolution r) := fun x => by
  unfold IsSolution; infer_instance

/-- Every coefficient is at most one in absolute value. -/
theorem abs_coef_le (r : Fin n) (q : Eqn n) (a : Bit n) : |coef r q a| ≤ 1 := by
  rcases q with e | v | v | v | -
  all_goals simp only [coef]; split_ifs <;> norm_num

/-- The range of an equation: `3` for an arc, whose form counts the three bits of the arc, and
`6 n` for a vertex or the root, whose form involves only the bits of the arcs at one vertex. -/
@[expose] def eqnRange (n : ℕ) : Eqn n → ℕ
  | .inl _ => 3
  | .inr _ => 6 * n

/-- At most `n` arcs end at a vertex. -/
private theorem card_filter_snd_le (v : Fin n) :
    (univ.filter fun e : Arc n => e.val.2 = v).card ≤ n := by
  calc _ ≤ (univ : Finset (Fin n)).card :=
        card_le_card_of_injOn (fun e => e.val.1) (fun _ _ => mem_univ _) fun e he e' he' h => by
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he he'
          exact Subtype.ext (Prod.ext h (he.trans he'.symm))
    _ = n := by simp

/-- At most `n` arcs start at a vertex. -/
private theorem card_filter_fst_le (v : Fin n) :
    (univ.filter fun e : Arc n => e.val.1 = v).card ≤ n := by
  calc _ ≤ (univ : Finset (Fin n)).card :=
        card_le_card_of_injOn (fun e => e.val.2) (fun _ _ => mem_univ _) fun e he e' he' h => by
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he he'
          exact Subtype.ext (Prod.ext (he.trans he'.symm) h)
    _ = n := by simp

/-- The coefficients of a vertex equation vanish off the arcs at one vertex. -/
private theorem exists_abs_coef_le (r : Fin n) (q : Fin n ⊕ Fin n ⊕ Fin n ⊕ Unit) :
    ∃ v : Fin n, ∀ a : Bit n, |coef r (.inr q) a| ≤
      (if a.1.val.2 = v then 1 else 0) + if a.1.val.1 = v then 1 else 0 := by
  rcases q with v | v | v | -
  · exact ⟨v, fun a => by simp only [coef]; split_ifs <;> simp_all⟩
  · exact ⟨v, fun a => by simp only [coef]; split_ifs <;> simp_all⟩
  · exact ⟨v, fun a => by simp only [coef]; split_ifs <;> simp_all⟩
  · exact ⟨r, fun a => by simp only [coef]; split_ifs <;> simp_all⟩

/-- Every form lies within the range of its equation. -/
theorem abs_form_le (r : Fin n) (q : Eqn n) (x : Bit n → Bool) : |form r q x| ≤ eqnRange n q := by
  have h1 : |form r q x| ≤ ∑ a : Bit n, |coef r q a| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => by
      rw [abs_mul]; split_ifs <;> simp)
  refine h1.trans ?_
  rw [Fintype.sum_prod_type]
  rcases q with e | q
  · refine le_of_eq ?_
    calc ∑ e', ∑ c : Fin 3, |coef r (.inl e) (e', c)| = ∑ e' : Arc n, if e' = e then 3 else 0 :=
          sum_congr rfl fun e' _ => by by_cases h : e' = e <;> simp [coef, h]
      _ = eqnRange n (.inl e) := by simp [eqnRange]
  · obtain ⟨v, hv⟩ := exists_abs_coef_le r q
    calc ∑ e', ∑ c : Fin 3, |coef r (.inr q) (e', c)|
        ≤ ∑ e' : Arc n, ∑ _c : Fin 3,
            ((if e'.val.2 = v then 1 else 0) + if e'.val.1 = v then 1 else 0) :=
          sum_le_sum fun e' _ => sum_le_sum fun c _ => hv (e', c)
      _ = 3 * ((univ.filter fun e : Arc n => e.val.2 = v).card +
            (univ.filter fun e : Arc n => e.val.1 = v).card) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
            sum_add_distrib, ← mul_sum, sum_boole]
      _ ≤ eqnRange n (.inr q) := by
          have h2 := card_filter_snd_le v
          have h3 := card_filter_fst_le v
          simp only [eqnRange]; push_cast; omega

/-! ### The encoding of a colored cycle cover -/

/-- The encoding of a permutation `σ` and a set `B`: arc `(i, j)` is chosen when `σ i = j`, red
when moreover `i ∉ B` and blue when `i ∈ B`. -/
@[expose] def enc (σ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) (a : Bit n) : Bool :=
  if a.2 = 0 then decide (σ a.1.val.1 ≠ a.1.val.2)
  else if a.2 = 1 then decide (σ a.1.val.1 = a.1.val.2 ∧ a.1.val.1 ∉ B)
  else decide (σ a.1.val.1 = a.1.val.2 ∧ a.1.val.1 ∈ B)

/-! ### The forms as sums over the arcs -/

/-- A bit read as `0` or `1` in `ℤ`. -/
abbrev ind (b : Bool) : ℤ := if b then 1 else 0

@[simp] theorem ind_true : ind true = 1 := rfl

@[simp] theorem ind_false : ind false = 0 := rfl

theorem ind_decide (P : Prop) [Decidable P] : ind (decide P) = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

private theorem sum_bit (g : Bit n → ℤ) :
    ∑ a, g a = ∑ e : Arc n, (g (e, 0) + g (e, 1) + g (e, 2)) := by
  rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_three]

theorem form_arc (r : Fin n) (e : Arc n) (x : Bit n → Bool) :
    form r (.inl e) x = ind (x (e, 0)) + ind (x (e, 1)) + ind (x (e, 2)) := by
  rw [form, sum_bit, sum_eq_single e (fun e' _ he' => by simp [coef, he']) (by simp)]
  simp [coef]

theorem form_inDeg (r : Fin n) (v : Fin n) (x : Bit n → Bool) :
    form r (.inr (.inl v)) x =
      ∑ e : Arc n, if e.val.2 = v then ind (x (e, 1)) + ind (x (e, 2)) else 0 := by
  rw [form, sum_bit]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e.val.2 = v <;> simp [coef, h]

theorem form_outDeg (r : Fin n) (v : Fin n) (x : Bit n → Bool) :
    form r (.inr (.inr (.inl v))) x =
      ∑ e : Arc n, if e.val.1 = v then ind (x (e, 1)) + ind (x (e, 2)) else 0 := by
  rw [form, sum_bit]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e.val.1 = v <;> simp [coef, h]

theorem form_blue (r : Fin n) (v : Fin n) (x : Bit n → Bool) :
    form r (.inr (.inr (.inr (.inl v)))) x =
      (∑ e : Arc n, if e.val.2 = v then ind (x (e, 2)) else 0) -
        ∑ e : Arc n, if e.val.1 = v then ind (x (e, 2)) else 0 := by
  rw [form, sum_bit, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : e.val.2 = v <;> by_cases h2 : e.val.1 = v <;> cases x (e, 2) <;> simp [coef, h1, h2]

theorem form_root (r : Fin n) (x : Bit n → Bool) :
    form r (.inr (.inr (.inr (.inr ())))) x =
      ∑ e : Arc n, if e.val.1 = r then ind (x (e, 2)) else 0 := by
  rw [form, sum_bit]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e.val.1 = r <;> simp [coef, h]

/-! ### The forms at an encoding -/

variable (σ : Equiv.Perm (Fin n)) (B : Finset (Fin n))

theorem ind_enc_chosen (e : Arc n) :
    ind (enc σ B (e, 1)) + ind (enc σ B (e, 2)) = if σ e.val.1 = e.val.2 then 1 else 0 := by
  by_cases h : σ e.val.1 = e.val.2 <;> by_cases hB : e.val.1 ∈ B <;> simp [enc, h, hB]

theorem ind_enc_blue (e : Arc n) :
    ind (enc σ B (e, 2)) = if σ e.val.1 = e.val.2 ∧ e.val.1 ∈ B then 1 else 0 := by
  by_cases h : σ e.val.1 = e.val.2 <;> by_cases hB : e.val.1 ∈ B <;> simp [enc, h, hB]

/-- The sum over the arcs into `v` of a condition on the tail that forces the tail to be
`σ⁻¹ v`. -/
private theorem sum_arcs_in (v : Fin n) (P : Fin n → Prop) [DecidablePred P] :
    (∑ e : Arc n, if e.val.2 = v then (if σ e.val.1 = e.val.2 ∧ P e.val.1 then (1 : ℤ) else 0)
      else 0) = if σ.symm v ≠ v ∧ P (σ.symm v) then 1 else 0 := by
  by_cases hv : σ.symm v ≠ v
  · rw [sum_eq_single ⟨(σ.symm v, v), hv⟩ (fun e _ he => ?_) (by simp)]
    · simp [hv]
    · by_cases h1 : e.val.2 = v
      · by_cases h2 : σ e.val.1 = e.val.2 ∧ P e.val.1
        · exact absurd (Subtype.ext (Prod.ext ((Equiv.eq_symm_apply σ).mpr (h2.1.trans h1)) h1))
            he
        · rw [ite_eq_left h1, ite_eq_right h2]
      · simp [h1]
  · push Not at hv
    rw [ite_eq_right (fun h => h.1 hv)]
    refine sum_eq_zero fun e _ => ?_
    by_cases h1 : e.val.2 = v
    · by_cases h2 : σ e.val.1 = e.val.2 ∧ P e.val.1
      · exact absurd (((Equiv.eq_symm_apply σ).mpr (h2.1.trans h1)).trans (hv.trans h1.symm))
          e.property
      · rw [ite_eq_left h1, ite_eq_right h2]
    · simp [h1]

/-- The sum over the arcs out of `v` of a condition forcing the head to be `σ v`. -/
private theorem sum_arcs_out (v : Fin n) (P : Prop) [Decidable P] :
    (∑ e : Arc n, if e.val.1 = v then (if σ e.val.1 = e.val.2 ∧ P then (1 : ℤ) else 0) else 0) =
      if σ v ≠ v ∧ P then 1 else 0 := by
  by_cases hv : σ v ≠ v
  · rw [sum_eq_single ⟨(v, σ v), hv.symm⟩ (fun e _ he => ?_) (by simp)]
    · simp [hv]
    · by_cases h1 : e.val.1 = v
      · by_cases h2 : σ e.val.1 = e.val.2 ∧ P
        · refine absurd (Subtype.ext (Prod.ext h1 ?_)) he
          change e.val.2 = σ v
          rw [← h2.1, h1]
        · rw [ite_eq_left h1, ite_eq_right h2]
      · simp [h1]
  · push Not at hv
    rw [ite_eq_right (fun h => h.1 hv)]
    refine sum_eq_zero fun e _ => ?_
    by_cases h1 : e.val.1 = v
    · by_cases h2 : σ e.val.1 = e.val.2 ∧ P
      · exfalso
        apply e.property
        have h3 := h2.1
        rw [h1, hv] at h3
        rw [h1, h3]
      · rw [ite_eq_left h1, ite_eq_right h2]
    · simp [h1]

theorem form_enc (r : Fin n) (q : Eqn n) :
    form r q (enc σ B) = match q with
      | .inl _ => 1
      | .inr (.inl v) => if σ.symm v ≠ v then 1 else 0
      | .inr (.inr (.inl v)) => if σ v ≠ v then 1 else 0
      | .inr (.inr (.inr (.inl v))) =>
        (if σ.symm v ≠ v ∧ σ.symm v ∈ B then 1 else 0) - if σ v ≠ v ∧ v ∈ B then 1 else 0
      | .inr (.inr (.inr (.inr _))) => if σ r ≠ r ∧ r ∈ B then 1 else 0 := by
  rcases q with e | v | v | v | -
  · rw [form_arc]
    by_cases h : σ e.val.1 = e.val.2 <;> by_cases hB : e.val.1 ∈ B <;> simp [enc, h, hB]
  · rw [form_inDeg]
    simp_rw [ind_enc_chosen]
    have := sum_arcs_in σ v (fun _ => True)
    simpa using this
  · rw [form_outDeg]
    simp_rw [ind_enc_chosen]
    have := sum_arcs_out σ v True
    simpa using this
  · rw [form_blue]
    simp_rw [ind_enc_blue]
    rw [sum_arcs_in σ v (· ∈ B)]
    have := sum_arcs_out σ v (v ∈ B)
    congr 1
    rw [← this]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : e.val.1 = v <;> simp [h]
  · rw [form_root]
    simp_rw [ind_enc_blue]
    have := sum_arcs_out σ r (r ∈ B)
    rw [← this]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : e.val.1 = r <;> simp [h]

/-! ### The solutions -/

/-- A sum of bits equal to one has exactly one bit set. -/
private theorem existsUnique_of_sum (p : Arc n → Prop) [DecidablePred p] (c : Arc n → Bool)
    (h : (∑ e : Arc n, if p e then ind (c e) else 0) = 1) : ∃! e, p e ∧ c e = true := by
  classical
  have hc : (∑ e : Arc n, if p e then ind (c e) else 0) =
      ((univ.filter fun e => p e ∧ c e = true).card : ℤ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases hp : p e <;> cases c e <;> simp [hp]
  rw [hc] at h
  obtain ⟨a, ha⟩ := card_eq_one.mp (by exact_mod_cast h)
  refine ⟨a, ?_, fun b hb => ?_⟩
  · have := mem_singleton_self a
    rw [← ha] at this
    simpa using this
  · have : b ∈ univ.filter fun e => p e ∧ c e = true := by simpa using hb
    rw [ha] at this
    simpa using this

/-- **The solutions are the colored cycle covers.** The bits solve every equation exactly when
they encode a permutation without fixed points and an invariant set avoiding the root. -/
theorem isSolution_iff (r : Fin n) (x : Bit n → Bool) :
    IsSolution r x ↔ ∃ (σ : Equiv.Perm (Fin n)) (B : Finset (Fin n)),
      (∀ i, σ i ≠ i) ∧ (∀ a, σ a ∈ B ↔ a ∈ B) ∧ r ∉ B ∧ enc σ B = x := by
  classical
  constructor
  · intro hx
    -- One bit per arc.
    have h1 (e : Arc n) := hx (.inl e)
    simp only [form_arc, target] at h1
    set c : Arc n → Bool := fun e => x (e, 1) || x (e, 2)
    have hbits (e : Arc n) : (x (e, 0) = true ∧ x (e, 1) = false ∧ x (e, 2) = false) ∨
        (x (e, 0) = false ∧ x (e, 1) = true ∧ x (e, 2) = false) ∨
        (x (e, 0) = false ∧ x (e, 1) = false ∧ x (e, 2) = true) := by
      have := h1 e
      generalize x (e, 0) = a at this ⊢
      generalize x (e, 1) = b at this ⊢
      generalize x (e, 2) = d at this ⊢
      cases a <;> cases b <;> cases d <;> simp at this ⊢
    have hc (e : Arc n) : ind (x (e, 1)) + ind (x (e, 2)) = ind (c e) := by
      rcases hbits e with ⟨-, h, h'⟩ | ⟨-, h, h'⟩ | ⟨-, h, h'⟩ <;> simp [c, h, h']
    have h0 (e : Arc n) : x (e, 0) = !c e := by
      rcases hbits e with ⟨h0, h, h'⟩ | ⟨h0, h, h'⟩ | ⟨h0, h, h'⟩ <;> simp [c, h0, h, h']
    have hblue (e : Arc n) (h : x (e, 2) = true) : c e = true := by simp [c, h]
    -- One chosen arc out of and into each vertex.
    have hout (v : Fin n) : ∃! e : Arc n, e.val.1 = v ∧ c e = true := by
      refine existsUnique_of_sum _ c ?_
      have := hx (.inr (.inr (.inl v)))
      rw [form_outDeg] at this
      simpa only [hc, target] using this
    have hin (v : Fin n) : ∃! e : Arc n, e.val.2 = v ∧ c e = true := by
      refine existsUnique_of_sum _ c ?_
      have := hx (.inr (.inl v))
      rw [form_inDeg] at this
      simpa only [hc, target] using this
    choose out hout₁ hout₂ using hout
    simp only at hout₁ hout₂
    set f : Fin n → Fin n := fun v => (out v).val.2
    have hf : Function.Injective f := fun u w h => by
      have := (hin (f u)).unique ⟨rfl, (hout₁ u).2⟩ ⟨h.symm, (hout₁ w).2⟩
      rw [← (hout₁ u).1, ← (hout₁ w).1, this]
    set σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    have hσ (v : Fin n) : σ v = (out v).val.2 := rfl
    -- An arc is chosen exactly when it is `(i, σ i)`.
    have hchosen (e : Arc n) : c e = true ↔ σ e.val.1 = e.val.2 := by
      constructor
      · intro h
        have h' := hout₂ _ e ⟨rfl, h⟩
        rw [hσ, ← h']
      · intro h
        have : out e.val.1 = e := Subtype.ext (Prod.ext (hout₁ _).1 (by rw [← hσ, h]))
        rw [← this]
        exact (hout₁ _).2
    set B : Finset (Fin n) := univ.filter fun v => x (out v, 2) = true
    have hB (e : Arc n) (he : σ e.val.1 = e.val.2) : e.val.1 ∈ B ↔ x (e, 2) = true := by
      have : out e.val.1 = e := Subtype.ext (Prod.ext (hout₁ _).1 (by rw [← hσ, he]))
      simp [B, this]
    have hcf (e : Arc n) (he : ¬σ e.val.1 = e.val.2) : c e = false :=
      Bool.eq_false_iff.mpr fun h => he ((hchosen e).mp h)
    have henc : enc σ B = x := by
      funext ⟨e, i⟩
      fin_cases i
      · by_cases he : σ e.val.1 = e.val.2
        · simp [enc, he, h0, (hchosen e).mpr he]
        · simp [enc, he, h0, hcf e he]
      · have hx1 : x (e, 1) = (c e && !x (e, 2)) := by
          rcases hbits e with ⟨h0, h, h'⟩ | ⟨h0, h, h'⟩ | ⟨h0, h, h'⟩ <;> simp [c, h, h']
        by_cases he : σ e.val.1 = e.val.2
        · simp [enc, he, hB e he, hx1, (hchosen e).mpr he]
        · simp [enc, he, hx1, hcf e he]
      · by_cases he : σ e.val.1 = e.val.2
        · simp [enc, he, hB e he]
        · have : x (e, 2) = false := by
            by_contra h
            exact he ((hchosen e).mp (hblue e (by simpa using h)))
          simp [enc, he, this]
    have hder (v : Fin n) : σ v ≠ v := fun h => (out v).property (by rw [(hout₁ v).1, ← hσ, h])
    refine ⟨σ, B, hder, fun a => ?_, ?_, henc⟩
    · have h := hx (.inr (.inr (.inr (.inl (σ a)))))
      rw [← henc, form_enc] at h
      simp only [target, Equiv.symm_apply_apply] at h
      have ha1 : a ≠ σ a := (hder a).symm
      have ha2 : σ (σ a) ≠ σ a := hder (σ a)
      by_cases ha : a ∈ B <;> by_cases hσa : σ a ∈ B <;> simp [ha1, ha2, ha, hσa] at h ⊢
    · have := hx (.inr (.inr (.inr (.inr ()))))
      rw [← henc, form_enc] at this
      simp only [target, ne_eq, hder, not_false_eq_true, true_and] at this
      intro hr
      simp [hr] at this
  · rintro ⟨σ, B, hder, hinv, hr, rfl⟩ q
    rw [form_enc]
    rcases q with e | v | v | v | -
    · rfl
    · have h1 : σ.symm v ≠ v := fun h => hder v ((Equiv.symm_apply_eq σ).mp h).symm
      simp [target, h1]
    · simp [target, hder v]
    · simp only [target]
      have h1 : σ.symm v ≠ v := fun h => hder v ((Equiv.symm_apply_eq σ).mp h).symm
      have h2 : σ.symm v ∈ B ↔ v ∈ B := by
        have := hinv (σ.symm v); rwa [Equiv.apply_symm_apply, Iff.comm] at this
      by_cases hv : v ∈ B <;> simp [h1, hder v, hv, h2]
    · simp [target, hr]

/-- The encoding determines a permutation without fixed points and the set. -/
theorem enc_injective {σ σ' : Equiv.Perm (Fin n)} {B B' : Finset (Fin n)} (hσ : ∀ i, σ i ≠ i)
    (h : enc σ B = enc σ' B') : σ = σ' ∧ B = B' := by
  have hσσ' : σ = σ' := Equiv.ext fun i => by
    have h0 := congrFun h (⟨(i, σ i), (hσ i).symm⟩, 0)
    simp only [enc, ↓reduceIte, ne_eq, not_true_eq_false, decide_false] at h0
    have := of_decide_eq_false h0.symm
    exact (not_not.mp this).symm
  subst hσσ'
  refine ⟨rfl, Finset.ext fun i => ?_⟩
  have h2 := congrFun h (⟨(i, σ i), (hσ i).symm⟩, 2)
  simpa [enc] using h2

end Cslib.Circuits.IncidenceCNF.CycleCover
