/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.EvalThm
public import CslibFrontier.Foundations.Data.BitString.Counter
public import Mathlib.Algebra.Algebra.Defs
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.FilterMap
import CslibFrontier.Foundations.Data.List.Forall2
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

/-!
# Postponing the named constants

`Interpreter.WF` at `(p, (d, t))` runs the interpreter on the program `p` at `d` with the budgets
`t` and accepts only if the budgets are used up exactly. Its runs are plain: they name no
constants. Their weights are those of the runs of `p` whose bill uses each name exactly as often
as `t` allows (`Interpreter.ok`). Constants are tries `Interpreter.KT R` of values in a ring `R`
over `A`. Summed over all budgets `KT.budg J K` with `J` digits, weighted by the products of the
powers of the constants, these plain sums give back the value of the program with the named
constants evaluated in `K` (`Interpreter.val_eq_sum_budg`).

From *VP ≠ VNP over every field* [AnthropicVPVNP2026], module `NS1.Postpone`.

## Main definitions

* `Interpreter.KT`, `Interpreter.KT.lookup`, `Interpreter.KT.budg`.
* `Interpreter.ok`, `Interpreter.wt`, `Interpreter.val`, `Interpreter.pval`, `Interpreter.WF`.

## Main results

* `Interpreter.sum_budg`: summing over the budgets picks out the bill of one run.
* `Interpreter.WF_ev`: the runs of `WF` and their costs.
* `Interpreter.val_eq_sum_budg`.
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Interpreter

open Cslib.BitString (lsbValue)

open Cslib.Circuits.Arithmetic.Separation.Interpreter.Tree
open Cslib.ForMathlib.List (flatMap_ite)

variable {A : Type} [CommRing A] {θ : List Bool → A} {R : Type} [CommRing R]

/-- A trie with constants of `R` at its leaves. -/
inductive KT (R : Type) where
  /-- no constant -/
  | none
  /-- one constant -/
  | leaf (c : R)
  /-- constants whose names begin with 0, constants whose names begin with 1 -/
  | node (l r : KT R)

namespace KT

/-- The number of nodes. -/
@[expose] def nds : KT R → ℕ
  | none => 1
  | leaf _ => 1
  | node l r => l.nds + r.nds + 1

/-- The height: a bound for the length of names. -/
@[expose] def ht : KT R → ℕ
  | none => 0
  | leaf _ => 0
  | node l r => max l.ht r.ht + 1

/-- The constant with a given name (0 if there is none). -/
@[expose] def lookup : KT R → List Bool → R
  | none, _ => 0
  | leaf c, [] => c
  | leaf _, _ :: _ => 0
  | node _ _, [] => 0
  | node _ r, true :: p => r.lookup p
  | node l _, false :: p => l.lookup p

/-- Numbers with `J` digits. -/
@[expose] def words : ℕ → List (List Bool)
  | 0 => [[]]
  | J + 1 => [false, true].flatMap fun b => (words J).map (b :: ·)

/-- All budgets with `J` digits for the names of a trie, with the products of the powers of its
constants. -/
@[expose] def budg (J : ℕ) : KT R → List (Bt × R)
  | none => [(.none, 1)]
  | leaf c => (words J).map fun w => (.leaf w, c ^ lsbValue w)
  | node l r => (l.budg J).flatMap fun p => (r.budg J).map fun q => (.node p.1 q.1, p.2 * q.2)

end KT

/-- The bill uses up the budgets. -/
@[expose] def ok (t : Bt) (b : List (List Bool)) : Bool := ((Bt.decAll b t).map Bt.zero).getD false

theorem ok_nil (t : Bt) : ok t [] = t.zero := by rfl

theorem ok_cons (t : Bt) (p : List Bool) (b : List (List Bool)) :
    ok t (p :: b) = ((Bt.dec p t).map fun t' => ok t' b).getD false := by
  unfold ok
  simp only [Bt.decAll]
  cases Bt.dec p t <;> rfl

theorem all_not_iff (w : List Bool) : (w.all (! ·)) = true ↔ lsbValue w = 0 := by
  induction w with
  | nil => simp [lsbValue]
  | cons b w ih => cases b <;> simp [lsbValue, ← ih]

theorem decw_val (w : List Bool) : (decw w = none ∧ lsbValue w = 0) ∨ ∃ w',
    decw w = some w' ∧ lsbValue w = lsbValue w' + 1 := by
  induction w with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons b w ih =>
    cases b with
    | true => exact Or.inr ⟨false :: w, rfl, by simp [lsbValue]; omega⟩
    | false =>
      rcases ih with ⟨h1, h2⟩ | ⟨w', h1, h2⟩
      · exact Or.inl ⟨by simp [decw, h1], by simp [lsbValue, h2]⟩
      · exact Or.inr ⟨true :: w', by simp [decw, h1], by simp [lsbValue, h2]; omega⟩

theorem ok_leaf (w : List Bool) (b : List (List Bool)) :
    ok (.leaf w) b = true ↔ (∀ p ∈ b, p = []) ∧ lsbValue w = b.length := by
  induction b generalizing w with
  | nil => simpa [ok_nil, Bt.zero] using all_not_iff w
  | cons p b ih =>
    rw [ok_cons]
    rcases p with _ | ⟨a, p⟩
    · rcases decw_val w with ⟨h1, h2⟩ | ⟨w', h1, h2⟩
      · simp only [Bt.dec, h1, Option.map_none, Option.getD_none, Bool.false_eq_true,
          List.length_cons, false_iff]
        rintro ⟨-, h⟩
        omega
      · simp only [Bt.dec, h1, Option.map_some, Option.getD_some, ih, List.mem_cons,
          forall_eq_or_imp, true_and, List.length_cons]
        exact and_congr_right fun _ => by omega
    · simp [Bt.dec]

/-- The names that begin with a given bit. -/
@[expose] def part (a : Bool) (b : List (List Bool)) : List (List Bool) :=
    b.filterMap fun p => match p with
  | [] => none
  | c :: p => if c = a then some p else none

theorem part_cons (a c : Bool) (p : List Bool) (b : List (List Bool)) :
    part a ((c :: p) :: b) = if c = a then p :: part a b else part a b := by
  unfold part
  by_cases h : c = a <;> simp [h]

private theorem length_part_le (a : Bool) (b : List (List Bool)) : (part a b).length ≤ b.length :=
  List.length_filterMap_le _ _

theorem ok_node (l r : Bt) (b : List (List Bool)) :
    ok (.node l r) b = true ↔ [] ∉ b ∧ ok l (part false b) = true ∧ ok r (part true b) = true := by
  induction b generalizing l r with
  | nil => simp [ok_nil, part, Bt.zero]
  | cons p b ih =>
    rw [ok_cons]
    rcases p with _ | ⟨a, p⟩
    · simp [Bt.dec]
    · cases a <;>
        simp only [part_cons, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
          ok_cons, Bt.dec]
      · cases h : Bt.dec p l <;> simp [ih]
      · cases h : Bt.dec p r <;> simp [ih]

theorem ok_none (b : List (List Bool)) : ok .none b = true ↔ b = [] := by
  cases b <;> simp [ok_nil, ok_cons, Bt.zero, Bt.dec]

theorem sum_words (J n : ℕ) (c : R) :
    ((KT.words J).map fun w => if lsbValue w = n then c else 0).sum =
      if n < 2 ^ J then c else 0 := by
  induction J generalizing n with
  | zero => by_cases h : n = 0 <;> simp [KT.words, lsbValue, h, eq_comm]
  | succ J ih =>
    have e (b : Bool) : ((KT.words J).map fun w => if lsbValue (b :: w) = n then c else 0).sum =
        if n % 2 = b.toNat ∧ n < 2 ^ (J + 1) then c else 0 := by
      by_cases h : n % 2 = b.toNat
      · have hw (w) : (lsbValue (b :: w) = n) ↔ (lsbValue w = n / 2) := by
          cases b <;> simp only [lsbValue, Bool.toNat_false, Bool.toNat_true] at h ⊢ <;> omega
        simp only [hw, ih, h, true_and, pow_succ]
        exact if_congr (by omega) rfl rfl
      · have hw (w) : lsbValue (b :: w) ≠ n := by
          cases b <;> simp only [lsbValue, Bool.toNat_false, Bool.toNat_true] at h ⊢ <;> omega
        simp [hw, h]
    simp only [KT.words, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      List.map_map, List.sum_append, Function.comp_def, e]
    by_cases hn : n < 2 ^ (J + 1)
    · rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, hn]
    · simp [hn]

theorem prod_lookup_node (l r : KT R) (b : List (List Bool)) : (b.map (KT.node l r).lookup).prod =
    if [] ∈ b then 0 else ((part false b).map l.lookup).prod * ((part true b).map r.lookup).prod :=
        by
  induction b with
  | nil => simp [part]
  | cons p b ih =>
    rcases p with _ | ⟨a, p⟩
    · simp [KT.lookup]
    · rw [List.map_cons, List.prod_cons, ih, part_cons, part_cons]
      cases a <;> by_cases h : [] ∈ b <;> simp [h, KT.lookup] <;> ring

/-- **All budgets together.** -/
theorem sum_budg (J : ℕ) (K : KT R) (b : List (List Bool)) (hb : b.length < 2 ^ J) :
    ((K.budg J).map fun q => if ok q.1 b = true then q.2 else 0).sum = (b.map K.lookup).prod := by
  induction K generalizing b with
  | none => cases b <;> simp [KT.budg, ok_none, KT.lookup]
  | leaf c =>
    simp only [KT.budg, List.map_map, Function.comp_def, ok_leaf]
    by_cases h : ∀ p ∈ b, p = []
    · have e1 : ∀ w, (if (∀ p ∈ b, p = []) ∧ lsbValue w = b.length then c ^ lsbValue w else 0) =
          if lsbValue w = b.length then c ^ b.length else 0 := fun w => by
        by_cases h2 : lsbValue w = b.length <;> simp [h2, ite_eq_left h]
      simp only [e1, sum_words, ite_eq_left hb]
      rw [List.map_congr_left (g := fun _ => c) fun p hp => by simp [h p hp, KT.lookup],
        List.map_const', List.prod_replicate]
    · simp only [h, false_and, ite_false, List.map_const', List.sum_replicate, smul_zero]
      push Not at h
      obtain ⟨p, hp, hne⟩ := h
      exact (List.prod_eq_zero (List.mem_map.2 ⟨p, hp, by
        rcases p with _ | ⟨_, _⟩
        · exact absurd rfl hne
        · rfl⟩)).symm
  | node l r ihl ihr =>
    rw [prod_lookup_node, ← ihl (part false b) (lt_of_le_of_lt (length_part_le _ _) hb),
      ← ihr (part true b) (lt_of_le_of_lt (length_part_le _ _) hb)]
    simp only [KT.budg, List.sum_map_flatMap, List.map_map, Function.comp_def, ok_node]
    by_cases h : [] ∈ b
    · simp [h]
    · simp only [h, not_false_eq_true, true_and, ite_false, ← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      rw [← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
      by_cases h3 : ok p.1 (part false b) = true <;>
        by_cases h4 : ok q.1 (part true b) = true <;> simp [h3, h4]

section Weights

variable [Algebra A R]

/-- The weight of a run, if the named constants are `κ`. -/
@[expose] def wt (κ : List Bool → R) (r : Run A) : R := algebraMap A R r.th * (r.bill.map κ).prod

/-- The value of a list of runs. -/
@[expose] def val (κ : List Bool → R) (l : List (Run A)) : R := (l.map (wt κ)).sum

/-- The value of a list of runs without named constants. -/
@[expose] def pval (l : List (Run A)) : A := (l.map Run.th).sum

end Weights

/-- Apply a program; then check that the budgets are used up. The argument is (program, (argument,
budgets)). -/
@[expose] def WF : Fm :=
    lett (.cons (.quote AZ.code) (.tl (lett (.cons (.quote IF.code) .id) IF))) AZ

omit [CommRing A] in
private theorem map_simS (t : Bt) (l : List (Run A)) :
    ((simS t l).flatMap fun q => if q.left.zero then [q] else []).map (fun q => q.run.th) =
      (l.filter fun r => ok t r.bill).map Run.th := by
  rw [flatMap_ite]
  simp only [← List.map_eq_flatMap, simS, List.filter_filterMap, List.map_filterMap]
  rw [← List.filterMap_eq_filter, List.map_filterMap]
  refine List.filterMap_congr rfl fun r _ => ?_
  cases hd : Bt.decAll r.bill t with
  | none => simp [ok, hd, Option.guard]
  | some t' => cases hz : t'.zero <;> simp [ok, hd, hz, Option.guard, Option.filter]

theorem sum_filter_th (t : Bt) (l : List (Run A)) :
    ((l.filter fun r => ok t r.bill).map Run.th).sum =
        (l.map fun r => if ok t r.bill = true then r.th else 0).sum := by
  induction l with
  | nil => rfl
  | cons r l ih => cases hr : ok t r.bill <;> simp [hr, ih]

/-- **Lemma 1, one bill**: `WF` is plain; it has the runs whose bill is the budget. -/
theorem WF_ev {H T : ℕ} {p d : Tree} {l : List (Run A)} (h : Ev θ (Fm.ofTree p) d l)
    (hT : ∀ r ∈ l, r.cost ≤ T)
    {t : Bt} (ht : t.ht ≤ H) : ∃ l', Ev θ WF (.cons p (.cons d t.enc)) l' ∧
      (∀ r ∈ l', r.bill = [] ∧ r.cost ≤ MM H * T + 40 * t.nds + 40) ∧
      l'.map Run.th = (l.filter fun r => ok t r.bill).map Run.th := by
  obtain ⟨l1, e1, r1⟩ := interp h p rfl t ht
  have e2 := Ev.run_det (Dt.quote IF.code (.cons p (.cons d t.enc)))
    (Dt.cons (.quote IF.code _) (.id _)) (by rwa [Fm.ofTree_code])
  have e3 := Ev.cons (Dt.quote (θ := θ) AZ.code (.cons p (.cons d t.enc))) (Ev.tl e2)
  obtain ⟨l4, e4, r4⟩ := lett_rel (body := AZ) e3 (Q := simS t l)
    (R := fun r q => r.th = q.run.th ∧ r.bill = [] ∧ r.out = .cons AZ.code q.left.enc ∧ r.cost ≤
        MM H * q.run.cost + 10) (by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.forall₂_map_left_iff]
      exact r1.imp fun r q ⟨h1, h2, h3, h4⟩ =>
        ⟨by simp [Run.seq, Run.tick, Run.det, Run.delay, h1],
         by simp [Run.seq, Run.tick, Run.det, Run.delay, h2],
         by simp [Run.seq, Run.tick, Run.det, Run.delay, h3],
         by simp only [Run.seq, Run.tick, Run.det, Run.delay]; omega⟩)
    (Q2 := fun q => if q.left.zero then [q] else [])
    (R2 := fun r q => r.th = q.run.th ∧ r.bill = [] ∧ r.cost ≤ MM H * q.run.cost + 40 * t.nds + 40)
    (by
      rintro s - q hq ⟨h1, h2, h3, h4⟩
      obtain ⟨k, hk, o, h5⟩ := AZ_ev (θ := θ) q.left
      rw [← h3] at h5
      refine ⟨_, h5, ?_⟩
      have hn : q.left.nds = t.nds := Bt.nds_decAll (mem_simS hq).2
      by_cases hz : q.left.zero
      · simp only [hz, ite_true]
        exact .cons ⟨by simp [Run.det, h1], by simp [Run.det, h2], by simp only [Run.det]; omega⟩
          .nil
      · simp [hz])
  refine ⟨l4, e4, ?_, ?_⟩
  · intro r hr
    obtain ⟨q, hq, h1, h2, h3⟩ := r4.exists_mem_of_mem hr
    obtain ⟨q', hq', hq⟩ := List.mem_flatMap.1 hq
    obtain rfl : q = q' := by split_ifs at hq <;> simp_all
    have := Nat.mul_le_mul_left (MM H) (hT _ (mem_simS hq').1)
    exact ⟨h2, by omega⟩
  · rw [← map_simS, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact r4.imp fun _ _ h => h.1

variable [Algebra A R]

/-- **Lemma 1 (postponing).** The value of a list of runs is the sum, over all budgets, of the
powers of the constants
times the sums of the weights of the runs that use up the budgets. -/
theorem val_eq_sum_budg {J : ℕ} {K : KT R} {κ : List Bool → R} {l : List (Run A)}
    (hJ : ∀ r ∈ l, r.bill.length < 2 ^ J) (hκ : ∀ r ∈ l, ∀ p ∈ r.bill, κ p = K.lookup p) :
    val κ l = ((K.budg J).map fun q =>
      q.2 * algebraMap A R (l.map fun r => if ok q.1 r.bill = true then r.th else 0).sum).sum := by
  induction l with
  | nil => simp [val]
  | cons r l ih =>
    have h3 : (r.bill.map κ).prod = (r.bill.map K.lookup).prod :=
      congrArg List.prod (List.map_congr_left fun p hp => hκ r List.mem_cons_self p hp)
    rw [show val κ (r :: l) = wt κ r + val κ l by simp [val],
      ih (fun r hr => hJ r (List.mem_cons_of_mem _ hr))
        (fun r hr => hκ r (List.mem_cons_of_mem _ hr)),
      wt, h3, ← sum_budg J K r.bill (hJ r List.mem_cons_self),
      ← List.sum_map_mul_left, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    simp only [List.map_cons, List.sum_cons, map_add, mul_add]
    split_ifs
    · ring
    · simp

end Cslib.Circuits.Arithmetic.Separation.Interpreter
