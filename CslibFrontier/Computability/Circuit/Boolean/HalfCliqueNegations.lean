/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Clique
public import CslibFrontier.Computability.Circuit.Boolean.MonotoneTest
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Computability.Circuit.Boolean.CliqueMatchings
import CslibFrontier.Computability.Circuit.Boolean.CliquePacking
import CslibFrontier.Computability.Circuit.Boolean.PackedSize
import CslibFrontier.Foundations.Data.Nat.Choose.Lower

/-!
# HALF-CLIQUE from a hard family with local certificates

For `m` vertices the input has `N = m.choose 2` bits, one per unordered pair of
distinct vertices. The same packing fits when half the vertex count is rounded
up or down. The proof combines the induced matchings of `CliqueMatchings.parameters`
with `packs_clique` and the finite sampling argument behind `asymptotic_of_packed`.

## Main results

* `halfClique_of_seed` transfers exponential monotone hardness with bounded-alphabet
  certificates to a conditional negation lower bound for randomized HALF-CLIQUE.
-/

namespace Cslib.Circuits.Boolean.Signed

open Cslib.BitString.Graph Convexity Filter CliqueMatchings

-- One flag and one certificate part fit exactly at both vertex bounds.
-- The resulting projection distinguishes the two values of the input bit.
private example : Packs (clique 13 6) 1 (fun x : BitString 1 => x 0) := by
  let endpoint (_ : Unit) (_ : Fin 1) := ()
  simpa only [Fintype.card_unit, Nat.mul_one] using packs_clique
    (m := 13) (k := 6) (a := 1) (g := fun x : BitString 1 => x 0)
    (by decide) endpoint endpoint
    (Function.injective_of_subsingleton _)
    (fun _ _ _ h => (h (Subsingleton.elim _ _)).elim)
    (fun (_ _ _ _ : Unit) => True) (fun _ _ _ => True) (by
      intro x
      simp [Fin.forall_fin_succ]) (by simp) (by simp)

/-- Conditional HALF-CLIQUE transfer from a seed family. A native seed is tracked in
[issue #19505](https://github.com/cslib-community/cslib-frontier/issues/19505).
Assume a family requiring exponential monotone circuit size with certificates on
at most `(l + 1)³` parts over a bounded alphabet.
A certificate checks pairs of symbols and requires certain input bits to be true.
For every polynomial size budget, randomized circuits with pointwise success
probability at least two thirds eventually need at least
`⌊log₂ N⌋ - ⌊log₂ ⌊log₂ N⌋⌋ - D` negations in their worst coin fixing.
Size counts constant gates. Both budgets apply to every coin outcome, including
outcomes of probability zero. -/
public theorem halfClique_of_seed (k : ℕ → ℕ) (hk : ∀ m, k m = m / 2 ∨ k m = (m + 1) / 2)
    (g : ∀ l, BooleanFunction l) {c : ℕ} (hc : 0 < c) (C : ℕ)
    (hard : ∀ᶠ l in atTop, ¬ IsTest (2 ^ (l / c)) (g l))
    (cert : ∀ᶠ l in atTop, ∃ (P B : Type) (instP : Fintype P) (instB : Fintype B),
      @Fintype.card P instP ≤ (l + 1) ^ 3 ∧ @Fintype.card B instB ≤ C ∧
      ∃ (pair : P → B → P → B → Prop) (need : P → B → Fin l → Prop),
        ∀ x, g l x = true ↔ ∃ w : P → B,
          (∀ i j, pair i (w i) j (w j)) ∧ ∀ i u, need i (w i) u → x u = true)
    (A : ℕ) :
    ∃ D : ℕ, ∀ᶠ m in atTop, ∀ {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι)
      (cir : ι → Circuit signature (edgeCount m) 1) (q : ℕ),
      (∀ i, (cir i).size ≤ (edgeCount m) ^ A) →
      (∀ i, (cir i).program.cost notCost ≤ q) →
      (∀ x, (2 : ℝ) / 3 ≤ ∑ j, p.weights j *
        ((decide ((cir j).eval interpretation x 0 = clique m (k m) x)).toNat : ℝ)) →
      Nat.log 2 (edgeCount m) ≤ q + Nat.log 2 (Nat.log 2 (edgeCount m)) + D := by
  have grows : Tendsto edgeCount atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_gt_atTop 2] with m hm
    rw [edgeCount_eq_choose]
    exact ForMathlib.Nat.le_choose_of_pos_of_lt Nat.two_pos hm
  have hard_zero : ∀ᶠ l in atTop, g l 0 = false ∧ ¬ IsTest (2 ^ (l / c)) (g l) := by
    filter_upwards [hard, cert] with l hl hcert
    refine ⟨?_, hl⟩
    by_contra h
    have hz : g l 0 = true := Bool.eq_true_of_not_eq_false h
    obtain ⟨P, B, _, _, _, _, pair, need, ok⟩ := hcert
    obtain ⟨w, hw, reads⟩ := (ok 0).mp hz
    have hall (x : BitString l) : g l x = true :=
      (ok x).mpr ⟨w, hw, fun i u req => False.elim (Bool.false_ne_true (reads i u req))⟩
    exact hl (show IsTest (2 ^ (l / c)) (g l) from by
      rw [funext hall]
      exact (IsTest.const true).mono (Nat.two_pow_pos _))
  refine asymptotic_of_packed (fun m => clique m (k m)) g hc hard_zero ?_ A
  intro d hd
  obtain ⟨K, hK⟩ := parameters d (C + 1) hd
  obtain ⟨L, hL⟩ := eventually_atTop.mp cert
  refine ⟨K, ?_⟩
  filter_upwards [hK, grows.eventually_ge_atTop (2 ^ L)] with m h hm
  rw [← edgeCount_eq_choose] at h
  obtain ⟨a, hl, _, target, space, count⟩ := h
  let l := d * (Nat.log 2 (edgeCount m) + 1)
  have large : L ≤ l :=
    (Nat.le_log_of_pow_le Nat.one_lt_two hm).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hd))
  obtain ⟨P, B, instP, instB, parts, alphabet, pair, need, ok⟩ := hL l large
  have half := hk m
  refine ⟨_, count, packs_clique (Nat.zero_lt_of_lt hl) left right
    edge_injective crossed pair need ok ?_ ?_⟩
  · have size := parts.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos C))
    exact le_trans (by gcongr) (target.trans (by omega))
  · apply Nat.add_le_of_le_sub (by omega)
    exact le_trans (by gcongr; omega) (space.trans (by omega))

end Cslib.Circuits.Boolean.Signed
