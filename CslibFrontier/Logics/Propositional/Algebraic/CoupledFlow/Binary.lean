/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Closure
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Binary arithmetic forced by exact-one triples

Each bit is a predicate on the view of one vertex. A real relaxation assigns
a value to each predicate. Exact-one rows encode half adders so that the
decoded word still satisfies the sum identity at fractional solutions.

## Main definitions

* `Force` bounds the number of local triples needed for a linear identity.
* `read` decodes a word from the values of its bit predicates.

## Main results

* `read_balance` lifts an arbitrary local flow equation to an identity
  over the reals with an integer linear form for the quotient.
  The number of rows is linear in the word width times the number of summands.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {B : Type} {legal : (Fin 3 → B) → Prop} {zeros : (B → ℝ) → Prop}
    {n m : ℕ} {P Q : (B → ℝ) → Prop}

/-- A budget of legal ternary equations entailing a fact about real
assignments with the specified zero indicators. -/
@[expose] public def Forces (legal : (Fin 3 → B) → Prop) (zeros : (B → ℝ) → Prop)
    (n : ℕ) (P : (B → ℝ) → Prop) :=
  ∃ F : Finset (Fin 3 → B), #F ≤ n ∧ (∀ t ∈ F, legal t) ∧
    ∀ a : B → ℝ, zeros a → (∀ t ∈ F, a (t 0) + a (t 1) + a (t 2) = 1) → P a

public theorem Forces.imp (h : Forces legal zeros n P) (le : n ≤ m)
    (imp : ∀ a, zeros a → P a → Q a) : Forces legal zeros m Q :=
  let ⟨F, hF, hv, hp⟩ := h
  ⟨F, hF.trans le, hv, fun a hz ha => imp a hz (hp a hz ha)⟩

open scoped Classical in
public theorem Forces.pair (h : Forces legal zeros n P) (k : Forces legal zeros m Q) :
    Forces legal zeros (n + m) (fun a => P a ∧ Q a) :=
  let ⟨F, hF, hv, hp⟩ := h
  let ⟨G, hG, hw, hq⟩ := k
  ⟨F ∪ G, (card_union_le _ _).trans (Nat.add_le_add hF hG),
    fun s hs => (mem_union.mp hs).elim (hv s) (hw s), fun a hz ha =>
    ⟨hp a hz fun s hs => ha s (mem_union_left _ hs),
      hq a hz fun s hs => ha s (mem_union_right _ hs)⟩⟩

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow.Binary

open Finset

variable {Ω : Type}

/-- Real values of local indicator columns. -/
public abbrev Val (Ω : Type) := (Ω → Prop) → ℝ

open scoped Classical in
/-- At most n triples of predicates, each one-hot on the admissible views,
force P for any real assignment satisfying the row equations with false fixed to zero. -/
public abbrev Force (S : Set Ω) :=
  Forces (fun t : Fin 3 → Ω → Prop => ∀ w ∈ S, (decide (t 0 w)).toNat +
    (decide (t 1 w)).toNat + (decide (t 2 w)).toNat = 1)
    (fun a => a (fun _ => False) = 0)

/-- Weighted value of the low n bits of a natural-valued local observation. -/
@[expose] public noncomputable def read (n : ℕ) (x : Ω → ℕ) (a : Val Ω) : ℝ :=
  match n with
  | 0 => 0
  | k + 1 => a (fun w => x w % 2 = 1) + 2 * read k (fun w => x w / 2) a

variable {S : Set Ω}

open scoped Classical in
private noncomputable def bit (p : Prop) := (decide p).toNat

open scoped Classical in
private theorem bit_ite (p : Prop) : bit p = if p then 1 else 0 := by
  by_cases hp : p <;> simp [bit, hp]

private theorem bit_false : bit False = 0 := by simp [bit]

private theorem clause (p q r : Ω → Prop)
    (h : ∀ w ∈ S, bit (p w) + bit (q w) + bit (r w) = 1) :
    Force S 1 (fun a => a p + a q + a r = 1) :=
  ⟨{fun i => if i = 0 then p else if i = 1 then q else r}, by simp,
    fun _ ht => mem_singleton.mp ht ▸ h, fun _ _ ha => ha _ (mem_singleton_self _)⟩

private theorem split_sum (p q r : Ω → Prop)
    (h : ∀ w ∈ S, bit (p w) + bit (q w) = bit (r w)) :
    Force S 2 (fun a => a p + a q = a r) := by
  have inv (w : Ω) : bit (r w) + bit (¬ r w) = 1 := by by_cases hw : r w <;> simp [bit, hw]
  exact ((clause p q (¬ r ·) (S := S) fun w hw => by rw [h w hw, inv]).pair
    (clause r (fun _ => False) (¬ r ·) (S := S) fun w _ => by rw [bit_false, add_zero, inv])).imp
    le_rfl fun _ hz ⟨h₁, h₂⟩ => by linarith

private theorem agree (p q : Ω → Prop) (h : ∀ w ∈ S, bit (p w) = bit (q w)) :
    Force S 2 (fun a => a p = a q) :=
  (split_sum p (fun _ => False) q (S := S) fun w hw => by rw [bit_false, add_zero, h w hw]).imp
    le_rfl fun _ hz he => by rwa [hz, add_zero] at he

private def parity (x y : Ω → Prop) (w : Ω) : Prop := ¬ (x w ↔ y w)

/-- Split the inputs into left-only, right-only and common parts.
The parity is the disjoint sum of the first two parts. -/
private theorem half (S : Set Ω) (x y : Ω → Prop) :
    Force S 6 (fun a => a x + a y = a (parity x y) + 2 * a (fun w => x w ∧ y w)) := by
  have h₁ := split_sum (fun w => x w ∧ ¬ y w) (fun w => x w ∧ y w) x (S := S)
    fun w _ => by by_cases hx : x w <;> by_cases hy : y w <;> simp [bit, hx, hy]
  have h₂ := split_sum (fun w => ¬ x w ∧ y w) (fun w => x w ∧ y w) y (S := S)
    fun w _ => by by_cases hx : x w <;> by_cases hy : y w <;> simp [bit, hx, hy]
  have h₃ := split_sum (fun w => x w ∧ ¬ y w) (fun w => ¬ x w ∧ y w) (parity x y) (S := S)
    fun w _ => by by_cases hx : x w <;> by_cases hy : y w <;> simp [bit, parity, hx, hy]
  exact ((h₁.pair h₂).pair h₃).imp le_rfl fun _ _ ⟨⟨ha, hb⟩, hc⟩ => by linarith

private theorem parity_val (x y : Ω → Prop) (w : Ω) :
    bit (parity x y w) + 2 * bit (x w ∧ y w) = bit (x w) + bit (y w) := by
  by_cases hx : x w <;> by_cases hy : y w <;> simp [bit, parity, hx, hy]

/-- Cascade two half adders. Their carry predicates are disjoint. -/
private theorem full (x y c z t : Ω → Prop)
    (h : ∀ w ∈ S, bit (x w) + bit (y w) + bit (c w) = bit (z w) + 2 * bit (t w)) :
    Force S 16 (fun a => a x + a y + a c = a z + 2 * a t) := by
  have spec w (hw : w ∈ S) : bit (parity (parity x y) c w) = bit (z w) ∧
      bit (x w ∧ y w) + bit (parity x y w ∧ c w) = bit (t w) := by
    grind [parity_val, bit_ite, h w hw]
  exact (((half S x y).pair (half S (parity x y) c)).pair
    ((agree _ z (S := S) fun w hw => (spec w hw).1).pair
      (split_sum _ _ t (S := S) fun w hw => (spec w hw).2))).imp le_rfl
    fun _ _ ⟨⟨_, _⟩, _, _⟩ => by linarith

private theorem low_bit (n : ℕ) : bit (n % 2 = 1) = n % 2 := by grind [bit_ite]

/-- Process the low bit and pass one carry predicate to the high bits. -/
private theorem read_carry (n : ℕ) (x y z : Ω → ℕ) (c : Ω → Prop)
    (hz : ∀ w ∈ S, z w < 2 ^ n) (h : ∀ w ∈ S, x w + y w + bit (c w) = z w) :
    Force S (16 * n + 2) (fun a => read n x a + read n y a + a c = read n z a) := by
  induction n generalizing x y z c with
  | zero =>
    exact (agree c (fun _ => False) (S := S) fun w hw => by grind [bit_false, hz w hw, h w hw]).imp
      (by decide) fun a ha he => by simp only [read, he, ha, add_zero]
  | succ n ih =>
    let t w := 2 ≤ x w % 2 + y w % 2 + bit (c w)
    have first := full (fun w => x w % 2 = 1) (fun w => y w % 2 = 1) c
      (fun w => z w % 2 = 1) t (S := S) fun w hw => by grind [low_bit, bit_ite, h w hw]
    have next := ih (fun w => x w / 2) (fun w => y w / 2) (fun w => z w / 2) t
      (fun w hw => by grind [pow_succ, hz w hw])
      (fun w hw => by grind [bit_ite, h w hw])
    exact (first.pair next).imp (by omega) fun a _ ⟨ha, hb⟩ => by simp only [read]; linarith

open scoped Classical in
private theorem read_scaled (S : Set Ω) (n : ℕ) (x : Ω → ℕ) (p : Ω → Prop) (c : ℕ)
    (hc : c < 2 ^ n) (h : ∀ w ∈ S, x w = if p w then c else 0) :
    Force S (2 * n) (fun a => read n x a = (c : ℝ) * a p) := by
  induction n generalizing x c with
  | zero =>
    exact ⟨∅, by simp, by simp, fun _ _ _ => by simp [read, show c = 0 by omega]⟩
  | succ n ih =>
    let q := if c % 2 = 1 then p else (fun _ => False)
    have first := agree (fun w => x w % 2 = 1) q (S := S) fun w hw => by
      by_cases hp : p w <;> by_cases ht : c % 2 = 1 <;> simp [q, h w hw, hp, ht]
    have next := ih (fun w => x w / 2) (c / 2) (by grind [pow_succ])
      fun w hw => by simp only [h w hw, apply_ite (· / 2), Nat.zero_div]
    refine (first.pair next).imp (by omega) fun a hz ⟨ha, hb⟩ => ?_
    rw [read, ha, hb,
      show (c : ℝ) = (c % 2 : ℕ) + 2 * ((c / 2 : ℕ) : ℝ) by
        exact_mod_cast (Nat.mod_add_div c 2).symm]
    rcases Nat.mod_two_eq_zero_or_one c with ht | ht <;> simp [q, ht, hz, add_mul, mul_assoc]

/-- Force a constant word from the value on the admissible views. -/
private theorem read_const (S : Set Ω) (n : ℕ) (x : Ω → ℕ) (c : ℕ) (hc : c < 2 ^ n)
    (h : ∀ w ∈ S, x w = c) : Force S (64 * (n + 1)) (fun a => read n x a = (c : ℝ)) :=
  ((clause (fun _ => True) (fun _ => False) (fun _ => False) (S := S) (by simp [bit])).pair
    (read_scaled S n x (fun _ => True) c hc (by simpa using h))).imp (by omega)
    fun _ hz ⟨ha, hb⟩ => by simp_all

/-- An integer lift of modular addition. The quotient is represented by a single bit,
and the cost grows linearly with the number of bits in the word. -/
private theorem read_add (S : Set Ω) {r : ℕ} [NeZero r] (n : ℕ) (hr : 2 * r < 2 ^ n)
    (x y : Ω → ZMod r) :
    Force S (64 * (n + 1)) (fun a =>
      read n (fun w => (x w).val) a + read n (fun w => (y w).val) a =
        read n (fun w => (x w + y w).val) a +
          (r : ℝ) * a (fun w => r ≤ (x w).val + (y w).val)) := by
  let z w := (x w).val + (y w).val
  let u w := if r ≤ z w then r else 0
  have hz w (_ : w ∈ S) : z w < 2 ^ n := by grind [ZMod.val_lt]
  have left := read_carry n (fun w => (x w).val) (fun w => (y w).val) z
    (fun _ => False) hz (by simp [bit_false, z])
  have right := read_carry n (fun w => (x w + y w).val) u z (fun _ => False) hz fun w _ => by
    simp only [bit_false, add_zero, u, z]
    split_ifs with h
    · exact (ZMod.val_add_val_of_le h).symm
    · rw [ZMod.val_add_of_lt (by omega), add_zero]
  have multiple := read_scaled S n u (r ≤ z ·) r (by omega) fun w _ => by
    by_cases hp : r ≤ z w <;> simp [u, hp]
  exact ((left.pair right).pair multiple).imp (by omega)
    fun _ hz' ⟨⟨hl, hr'⟩, hm⟩ => by linarith

private theorem read_eq (S : Set Ω) (n : ℕ) (x y : Ω → ℕ) (h : ∀ w ∈ S, x w = y w) :
    Force S (2 * n) (fun a => read n x a = read n y a) := by
  induction n generalizing x y with
  | zero => exact ⟨∅, by simp, by simp, fun _ _ _ => rfl⟩
  | succ n ih =>
    exact ((agree (fun w => x w % 2 = 1) (fun w => y w % 2 = 1) (S := S)
        fun w hw => congrArg (fun k => bit (k % 2 = 1)) (h w hw)).pair
      (ih (fun w => x w / 2) (fun w => y w / 2)
        fun w hw => congrArg (· / 2) (h w hw))).imp (by omega)
      fun _ _ ⟨ha, hb⟩ => by simp only [read, ha, hb]

variable {r : ℕ} [NeZero r] {ι : Type}

/-- Quotient predicate for one modular addition. -/
private abbrev overflow (x y : Ω → ZMod r) (w : Ω) : Prop := r ≤ (x w).val + (y w).val

private theorem read_sum (S : Set Ω) (n : ℕ) (hr : 2 * r < 2 ^ n) (s : Finset ι)
    (x : ι → Ω → ZMod r) :
    ∃ f : Val Ω → ℝ, LinearZ f ∧ Force S ((#s + 1) * (64 * (n + 1))) (fun a =>
      ∑ i ∈ s, read n (fun w => (x i w).val) a =
        read n (fun w => (∑ i ∈ s, x i w).val) a + (r : ℝ) * f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_, .zero, (read_const S n (fun _ => 0) 0 (by omega) (by simp)).imp (by simp)
      fun _ _ ha => by simp [ha]⟩
  | @insert i s hi ih =>
    obtain ⟨f, hf, hs⟩ := ih
    let y w := ∑ j ∈ s, x j w
    exact ⟨_, hf.add (.coord (overflow (x i) y)),
      (hs.pair (read_add S n hr (x i) y)).imp
        (by rw [card_insert_of_notMem hi, add_mul (#s + 1) 1, one_mul])
        fun a _ ⟨h₁, h₂⟩ => by simp only [sum_insert hi, h₁, y] at h₂ ⊢; linarith⟩

omit [NeZero r] in
open scoped Classical in
/-- Enforce the integer lift of a local flow equation. The extra switch and
the single unit of sink charge cost a bounded number of word additions.
The real-valued quotient is an integer linear form in predicate columns. -/
public theorem read_balance (S : Set Ω) (hr1 : 1 < r) (n : ℕ) (hr : 2 * r < 2 ^ n)
    (s t : Finset ι) (x y : ι → Ω → ZMod r) (p : Ω → Prop) (b : ℕ) (hb : b ≤ 1)
    (h : ∀ w ∈ S, (∑ i ∈ s, x i w) = (∑ i ∈ t, y i w) +
      (if p w then 1 else 0) + (b : ZMod r)) :
    ∃ f : Val Ω → ℝ, LinearZ f ∧ Force S ((#s + #t + 10) * (128 * (n + 1))) (fun a =>
      (∑ i ∈ s, read n (fun w => (x i w).val) a) -
      (∑ i ∈ t, read n (fun w => (y i w).val) a) - a p - b = (r : ℝ) * f a) := by
  have : NeZero r := ⟨by omega⟩
  have : Fact (1 < r) := ⟨hr1⟩
  obtain ⟨f, hf, hs⟩ := read_sum S n hr s x
  obtain ⟨g, hg, ht⟩ := read_sum S n hr t y
  let z w := ∑ i ∈ t, y i w
  let c (w : Ω) : ZMod r := if p w then 1 else 0
  let d w := z w + c w
  let e (_ : Ω) : ZMod r := b
  have hc := read_scaled S n (fun w => (c w).val) p 1 (by omega) fun w _ => by
    by_cases hw : p w <;> simp [c, hw, ZMod.val_one]
  have he := read_const S n (fun w => (e w).val) b (by omega) fun _ _ =>
    (ZMod.val_natCast r b).trans (Nat.mod_eq_of_lt (by omega))
  have heq := read_eq S n (fun w => (∑ i ∈ s, x i w).val) (fun w => (d w + e w).val)
    fun w hw => congrArg ZMod.val (h w hw)
  exact ⟨_, ((hf.sub hg).sub (.coord (overflow z c))).sub (.coord (overflow d e)),
    (((hs.pair ht).pair (hc.pair he)).pair
      (((read_add S n hr z c).pair (read_add S n hr d e)).pair heq)).imp
      (by nlinarith) fun _ _ ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, ⟨h₅, h₆⟩, h₇⟩ => by
        simp only [Nat.cast_one, one_mul] at h₃
        linarith⟩

end Cslib.Logic.PL.CoupledFlow.Binary
