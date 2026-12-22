/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.Generation
public import CslibFrontier.Computability.Communication.RealProtocol
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Formula.Split
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Balanced search in formulas with monotone real gates

When the evaluation of a formula on Alice's vector exceeds its evaluation on Bob's, one
of its input leaves must have the same property. For arbitrary monotone gates of fan-in at
most two, finding such an input takes logarithmically many real comparisons. Apply a
balanced split and compare the two values of the selected subformula. If its value is greater
on Alice's side, search within it. Otherwise search in the context with those values as the
new input. The comparison rules out this new input as an answer.

We use the ordinary `Formula` over any signature, with a real interpretation whose operations
are monotone. The argument counts occurrences of input variables. Nullary real constants are
free and there are no precision restrictions. This proof uses the formula splitting API to
implement the monotone search in the author's original work on generation.

## Main results

* `Cslib.Circuits.Formula.exists_realProtocol_of_monotone` extracts the protocol.
* `Cslib.Circuits.Monotone.exists_realProtocol_of_computes_generationFn` solves lifted
  pebbling clause search from a monotone real formula for generation.
-/

public section

namespace Cslib.Circuits

open Cslib.Logic.PL.StabbingPlanes Finset

namespace Formula

variable {σ : Signature} {I : Interpretation σ ℝ} {n : ℕ}

/-- Only the variables with at least one input leaf can witness a discrepancy. -/
private theorem exists_input_of_eval_lt (hI : ∀ op, Monotone (I op))
    (F : Formula σ n) (x y : Fin n → ℝ) (h : F.eval I y < F.eval I x) :
    ∃ i, 0 < F.leafSizeIn {i} ∧ y i < x i := by
  induction F with
  | input i => exact ⟨i, by simp, h⟩
  | gate op args ih =>
    obtain ⟨j, hj⟩ : ∃ j, (args j).eval I y < (args j).eval I x := by
      by_contra! hcontra
      exact h.not_ge (hI op hcontra)
    obtain ⟨i, hi, hlt⟩ := ih j hj
    refine ⟨i, hi.trans_le ?_, hlt⟩
    rw [leafSizeIn_gate]
    exact single_le_sum (f := fun j => (args j).leafSizeIn {i}) (fun _ _ => Nat.zero_le _)
      (mem_univ j)

/-- Inspect all but the last candidate. -/
private theorem exists_realProtocol_scan [NeZero n] (S : Finset (Fin n)) :
    ∃ p : RealProtocol (Fin n → ℝ) (Fin n → ℝ) (Fin n),
      (∀ x y : Fin n → ℝ, (∃ i ∈ S, y i < x i) → y (p.run x y) < x (p.run x y)) ∧
      p.depth ≤ S.card - 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.output 0, by simp, Nat.zero_le _⟩
  | insert i S hi ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · subst S
      exact ⟨.output i, by simp [RealProtocol.run], Nat.zero_le _⟩
    obtain ⟨p, hp, hd⟩ := ih
    refine ⟨.query (fun x => -x i) (fun y => -y i) (.output i) p, ?_, ?_⟩
    · intro x y hx
      simp only [RealProtocol.run, neg_lt_neg_iff]
      split
      · assumption
      · apply hp
        simpa [*] using hx
    · have := card_pos.mpr h
      rw [RealProtocol.depth, RealProtocol.depth, card_insert_of_notMem hi]
      omega

private theorem exists_realProtocol_small [NeZero n] (hI : ∀ op, Monotone (I op))
    (F : Formula σ n) (hF : F.leafSize ≤ 2) :
    ∃ p : RealProtocol (Fin n → ℝ) (Fin n → ℝ) (Fin n),
      (∀ x y, F.eval I y < F.eval I x → y (p.run x y) < x (p.run x y)) ∧ p.depth ≤ 1 := by
  let S := univ.filter fun i => 0 < F.leafSizeIn {i}
  obtain ⟨p, hp, hd⟩ := exists_realProtocol_scan S
  refine ⟨p, fun x y h => hp x y ?_, hd.trans ?_⟩
  · obtain ⟨i, hi, hlt⟩ := exists_input_of_eval_lt hI F x y h
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, hlt⟩
  · have hcard : S.card ≤ F.leafSize := by
      calc
        S.card = ∑ _i ∈ S, 1 := by simp
        _ ≤ ∑ i ∈ S, F.leafSizeIn {i} := sum_le_sum fun _ h => (mem_filter.mp h).2
        _ ≤ _ := (sum_leafSizeIn_singleton S F).le.trans (leafSizeIn_le_leafSize S F)
    omega

/-- The hole is an extra input of the context. Renaming it leaves the input count unchanged. -/
private theorem leafSize_substLast_input (C : Formula σ (n + 1)) (i : Fin n) :
    (C.substLast (input i)).leafSize = C.leafSize := by
  let f := Fin.snoc (α := fun _ => Fin n) id i
  have he : C.substLast (input i) = C.rename f := by
    unfold substLast rename
    congr 1
    funext j
    induction j using Fin.lastCases <;> simp [f]
  rw [he, leafSize_rename]

private theorem search_context [NeZero n] (C : Formula σ (n + 1)) (G : Formula σ n)
    {k : ℕ} {p : RealProtocol (Fin n → ℝ) (Fin n → ℝ) (Fin n)}
    {q : RealProtocol (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) (Fin (n + 1))}
    (hp : ∀ x y, G.eval I y < G.eval I x → y (p.run x y) < x (p.run x y))
    (hq : ∀ x y, C.eval I y < C.eval I x → y (q.run x y) < x (q.run x y))
    (hpd : p.depth ≤ k) (hqd : q.depth ≤ k) :
    ∃ r : RealProtocol (Fin n → ℝ) (Fin n → ℝ) (Fin n),
      (∀ x y, (C.substLast G).eval I y < (C.substLast G).eval I x →
        y (r.run x y) < x (r.run x y)) ∧ r.depth ≤ k + 1 := by
  let extend (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.snoc x (G.eval I x)
  let read : Fin (n + 1) → Fin n := Fin.snoc id 0
  let score := fun x => -G.eval I x
  refine ⟨.query score score p ((q.comap extend extend).map read), ?_, ?_⟩
  · intro x y h
    simp only [RealProtocol.run, score, neg_lt_neg_iff]
    split
    · exact hp x y ‹_›
    · rename_i hle
      simp only [eval_substLast] at h
      have hlt := hq (extend x) (extend y) h
      simp only [RealProtocol.run_map, RealProtocol.run_comap]
      generalize q.run (extend x) (extend y) = i at hlt ⊢
      induction i using Fin.lastCases with
      | last => exact (hle (by simpa [extend] using hlt)).elim
      | cast j => simpa [read, extend] using hlt
  · rw [RealProtocol.depth, RealProtocol.depth_map, RealProtocol.depth_comap]
    omega

/-- A split shrinks both counts of input leaves *minus one* by a factor of at least `4/3`.
The subtraction allows us to count the hole of the context as an ordinary input. -/
private theorem search_levels (hσ : ∀ op, σ.Arity op ≤ 2) (hI : ∀ op, Monotone (I op))
    (k : ℕ) [NeZero n] (F : Formula σ n) (hF : 3 ^ k * (F.leafSize - 1) ≤ 4 ^ k) :
    ∃ p : RealProtocol (Fin n → ℝ) (Fin n → ℝ) (Fin n),
      (∀ x y, F.eval I y < F.eval I x → y (p.run x y) < x (p.run x y)) ∧ p.depth ≤ k + 1 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, one_mul] at hF
    exact exists_realProtocol_small hI F (by omega)
  | succ k ih =>
    by_cases hsmall : F.leafSize ≤ 2
    · obtain ⟨p, hp, hd⟩ := exists_realProtocol_small hI F hsmall
      exact ⟨p, hp, by omega⟩
    obtain ⟨G, C, he, h₁, h₂, hsize⟩ :=
      exists_split hσ (L := F.leafSize) (by omega) F (by omega)
    have h₃ := hsize (input 0)
    rw [leafSize_substLast_input, leafSize_input] at h₃
    have shrink (m : ℕ) (hm : 4 * (m - 1) ≤ 3 * (F.leafSize - 1)) :
        3 ^ k * (m - 1) ≤ 4 ^ k := by
      apply Nat.le_of_mul_le_mul_left (c := 4) _ (by decide)
      rw [Nat.mul_left_comm]
      refine (Nat.mul_le_mul_left _ hm).trans ?_
      rwa [← Nat.mul_assoc, ← pow_succ, ← pow_succ']
    obtain ⟨p, hp, hpd⟩ := ih G (shrink G.leafSize (by omega))
    obtain ⟨q, hq, hqd⟩ := ih C (shrink C.leafSize (by omega))
    rw [← he]
    exact search_context C G hp hq hpd hqd

/-- For any formula of fan-in at most two over monotone real operations, one can find an
input with a strict increase whenever the output strictly increases. The number of real
comparisons is logarithmic in the input leaf count. -/
theorem exists_realProtocol_of_monotone [NeZero n]
    (hσ : ∀ op, σ.Arity op ≤ 2) (hI : ∀ op, Monotone (I op)) (F : Formula σ n) :
    ∃ p : RealProtocol (Fin n → ℝ) (Fin n → ℝ) (Fin n),
      (∀ x y, F.eval I y < F.eval I x → y (p.run x y) < x (p.run x y)) ∧
      p.depth ≤ 3 * Nat.clog 2 F.leafSize + 1 := by
  apply search_levels hσ hI
  let j := Nat.clog 2 F.leafSize
  have h : F.leafSize - 1 ≤ 2 ^ j := (Nat.sub_le _ _).trans (Nat.le_pow_clog (by decide) _)
  calc
    _ ≤ 3 ^ (3 * j) * 2 ^ j := Nat.mul_le_mul_left _ h
    _ = (3 ^ 3 * 2) ^ j := by rw [pow_mul, mul_pow]
    _ ≤ (4 ^ 3) ^ j := Nat.pow_le_pow_left (by decide) _
    _ = 4 ^ (3 * j) := (pow_mul _ _ _).symm

end Formula

namespace Monotone

open Cslib.Pebbling

/-- A formula computing generation on Boolean inputs, with arbitrary monotone real gates,
gives a real comparison protocol for lifted pebbling clause search. -/
theorem exists_realProtocol_of_computes_generationFn {V A B : Type} [Fintype V] [Fintype A]
    [Nonempty A] {G : Digraph V} {t : V} (hwf : WellFounded G.Adj) (g : A → B → Bool)
    {σ : Signature} {I : Interpretation σ ℝ}
    (hσ : ∀ op, σ.Arity op ≤ 2) (hI : ∀ op, Monotone (I op))
    {F : Formula σ (generationInputSize G A)}
    (hF : ∀ x : BitString (generationInputSize G A),
      F.eval I (fun i => if x i then 1 else 0) = if generationFn G t A x then 1 else 0) :
    ∃ p : RealProtocol (V → A) (V → B) (Option V),
      (∀ x y, PebblingClause G t (fun v => g (x v) (y v)) (p.run x y)) ∧
      p.depth ≤ 3 * Nat.clog 2 F.leafSize + 1 := by
  let : NeZero (generationInputSize G A) :=
    ⟨(Nat.add_pos_right _ (Fintype.card_pos (α := A))).ne'⟩
  obtain ⟨p, hp, hpd⟩ := F.exists_realProtocol_of_monotone hσ hI
  obtain ⟨left, right, label, hl, hr, h⟩ := exists_generation_reduction (t := t) hwf g
  let bits (x : BitString (generationInputSize G A)) : Fin (generationInputSize G A) → ℝ :=
    fun i => if x i then 1 else 0
  refine ⟨(p.comap (bits ∘ left) (bits ∘ right)).map label, ?_, ?_⟩
  · intro x y
    simp only [RealProtocol.run_map, RealProtocol.run_comap, Function.comp_apply]
    have he := hp (bits (left x)) (bits (right y)) (by simp [bits, hF, hl, hr])
    generalize p.run (bits (left x)) (bits (right y)) = i at he ⊢
    have hbits : left x i = true ∧ right y i = false := by
      revert he
      simp only [bits]
      cases left x i <;> cases right y i <;> simp
    exact h x y i hbits.1 hbits.2
  · rwa [RealProtocol.depth_map, RealProtocol.depth_comap]

end Monotone

end Cslib.Circuits
