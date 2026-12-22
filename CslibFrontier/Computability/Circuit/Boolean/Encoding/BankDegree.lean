/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Algebra.Ring.BooleanRing
import CslibFrontier.Computability.Circuit.Boolean.Encoding.AlignedBank
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.AffineParity

/-!
# Reading the value of a constant circuit from its serialized description

Evaluation on the promise of constant-output circuits already requires
large binary polynomial degree. A nonzero address tuple changes the output
of a fixed-length circuit. Low-degree functions cannot distinguish the
all-zero tuple from every other tuple after an affine change of coordinates.

A certificate for a description fixes the answers to a finite set of
binary polynomial queries. Its cost is the sum of their individual degree
bounds. For an adaptive reader the distinct labels visited on its path
give such a certificate. One fixed false description works for all readers.

## Main results

* `Cslib.Circuits.Boolean.exists_false_sum_degree_ge` bounds the cost of
  excluding all constant-true descriptions of the same width and gate count.
* `Cslib.Circuits.Boolean.exists_false_sum_queries_degree_ge` applies this
  bound to queries made by an adaptive decision tree.

## References

* The degree convention is that of
  `CslibFrontier.Foundations.BooleanAnalysis.LowDegree`.
  The lower bound is an original argument for `Boolean.encCircuit`.
-/

namespace Cslib.Circuits.Boolean

open Cslib.BitString

/-- A single constant-false circuit is hard for every polynomial certificate.
Any family of binary queries whose answers on this description exclude all
constant-true circuits of the same size and width must pay at least
`⌊s/2⌋ · ⌊log₂(s/4)⌋` in total degree. -/
public theorem exists_false_sum_degree_ge (n s : ℕ) (hs : 8 ≤ s) :
    ∃ w, ∃ z : BitString w,
      (∃ c : Circuit signature n 1, c.size = s ∧ encCircuit 1 ⟨n, c⟩ = List.ofFn z ∧
        ∀ x, c.eval interpretation x 0 = false) ∧
      ∀ {ι : Type*} (I : Finset ι) (p : ι → BitString w → Bool) (d : ι → ℕ),
        (∀ i ∈ I, p i ∈ lowDegree Bool (Fin w) (d i)) →
        (∀ c : Circuit signature n 1, c.size = s → (∀ x, c.eval interpretation x 0 = true) →
          ∀ y : BitString w, encCircuit 1 ⟨n, c⟩ = List.ofFn y → ¬∀ i ∈ I, p i y = p i z) →
        s / 2 * Nat.log 2 (s / 4) ≤ ∑ i ∈ I, d i := by
  let h := Nat.log 2 (s / 4)
  let k := n / 2 ^ h + 1
  have small : 2 ^ h ≤ s / 4 := Nat.pow_log_le_self _ (by omega)
  have pos : 0 < 2 ^ h := Nat.two_pow_pos _
  have upper : 2 ^ h * k ≤ n + 2 ^ h := by
    simpa only [k, Nat.mul_add, Nat.mul_one] using
      Nat.add_le_add_right (Nat.mul_div_le n (2 ^ h)) (2 ^ h)
  have lower : n ≤ 2 ^ h * k := by
    rw [show k = n / 2 ^ h + 1 from rfl, Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div n (2 ^ h)
    have := Nat.mod_lt n pos
    omega
  let r := s - (2 ^ h * k - n + 2 ^ h)
  have size : 2 ^ h * k - n + 2 ^ h + r = s := by unfold r; omega
  have room : s / 2 ≤ r := by unfold r; omega
  obtain ⟨c, sz, sem, w, a, ha, code⟩ :=
    exists_affine_bank_or n h k r (Nat.succ_ne_zero _) lower
  refine ⟨w, a 0, ⟨c 0, (sz 0).trans size, code 0, fun x => (sem 0 x).mpr rfl⟩, ?_⟩
  intro ι I p d hp exclude
  apply (Nat.mul_le_mul_right h room).trans
  by_contra! hd
  have card : 2 ^ (∑ i ∈ I, d i) < Fintype.card (Fin r → BitString h) := by
    rw [Fintype.card_fun, BitString.card, Fintype.card_fin, ← pow_mul, Nat.mul_comm h]
    exact Nat.pow_lt_pow_right (by decide) hd
  have parity := sum_comp_affine_eq_zero (fun z => funext fun i => BitString.add_self (z i))
    ha (agreement_mem_lowDegree I p d (fun i => p i (a 0)) hp) card
  have bit (t : Fin r → BitString h) :
      (∀ i ∈ I, p i (a t) = p i (a 0)) ↔ t = 0 := by
    constructor
    · intro agree
      by_contra ht
      have yes (x : BitString n) : (c t).eval interpretation x 0 = true :=
        Bool.eq_true_of_not_eq_false (mt (sem t x).mp ht)
      exact exclude (c t) ((sz t).trans size) yes (a t) (code t) agree
    · rintro rfl i _
      rfl
  simp only [bit, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at parity
  exact one_ne_zero parity

/-- A fixed description of a constant-false circuit forces large total query
degree on its actual computation path in every correct binary decision tree.
Only distinct query labels visited on this path are charged. The tree may
behave arbitrarily on invalid descriptions and nonconstant circuits. -/
public theorem exists_false_sum_queries_degree_ge (n s : ℕ) (hs : 8 ≤ s) :
    ∃ w, ∃ z : BitString w,
      (∃ c : Circuit signature n 1, c.size = s ∧ encCircuit 1 ⟨n, c⟩ = List.ofFn z ∧
        ∀ x, c.eval interpretation x 0 = false) ∧
      ∀ {ι : Type*} [DecidableEq ι] (t : DecisionTree ι Bool)
        (p : ι → BitString w → Bool) (d : ι → ℕ),
        (∀ i ∈ t.queries (fun j => p j z), p i ∈ lowDegree Bool (Fin w) (d i)) →
        (∀ c : Circuit signature n 1, c.size = s →
          ∀ b : Bool, (∀ x, c.eval interpretation x 0 = b) →
            ∀ y : BitString w, encCircuit 1 ⟨n, c⟩ = List.ofFn y →
              t.eval (fun j => p j y) = b) →
        s / 2 * Nat.log 2 (s / 4) ≤ ∑ i ∈ t.queries (fun j => p j z), d i := by
  obtain ⟨w, z, hz, cost⟩ := exists_false_sum_degree_ge n s hs
  refine ⟨w, z, hz, ?_⟩
  intro ι _ t p d hp read
  refine cost _ p d hp ?_
  intro c hc hc' y hy agree
  obtain ⟨c₀, hc₀, e₀, val₀⟩ := hz
  have eq := t.eval_eq_of_forall_mem_queries
    (x := fun j => p j z) (y := fun j => p j y) agree
  rw [read c hc true hc' y hy, read c₀ hc₀ false val₀ z e₀] at eq
  contradiction

end Cslib.Circuits.Boolean
