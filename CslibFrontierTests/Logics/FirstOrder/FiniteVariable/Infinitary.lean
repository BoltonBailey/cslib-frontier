/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.FirstOrder.FiniteVariable.Infinitary
import CslibFrontier.Logics.FirstOrder.ZeroOneLaw.Infinitary
import Mathlib.ModelTheory.Order
import Mathlib.Tactic.FinCases

/-! # Tests for infinitary finite-variable logics and the 0-1 law -/

set_option linter.privateModule false

/-! ## Logics/FirstOrder/FiniteVariable/Infinitary.lean -/

section
open FirstOrder Language Structure Cslib.Logic.FO Cslib.Logic.FO.FiniteVariable

namespace CslibFrontierTests.Logics.FirstOrder.FiniteVariable.Infinitary

/-! ### 1. Infinite graph reachability and connectivity in `L^3_{∞ω}` -/

/-- The infinite ray `0 - 1 - 2 - ⋯` on `ℕ`. -/
def natRay : SimpleGraph ℕ where
  Adj u v := u + 1 = v ∨ v + 1 = u
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by omega⟩

/-- Two disjoint infinite rays on `ℕ ⊕ ℕ`. -/
def twoRays : SimpleGraph (ℕ ⊕ ℕ) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => natRay.Adj u v
    | .inr u, .inr v => natRay.Adj u v
    | .inl _, .inr _ => False
    | .inr _, .inl _ => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact h.symm
    · exact False.elim h
    · exact False.elim h
    · exact h.symm⟩
  loopless := ⟨fun x => by cases x <;> exact natRay.loopless.irrefl _⟩

theorem natRay_reachable_zero : ∀ m : ℕ, natRay.Reachable 0 m
  | 0 => SimpleGraph.Reachable.refl 0
  | m + 1 => (natRay_reachable_zero m).trans (SimpleGraph.Adj.reachable (Or.inl rfl))

theorem natRay_connected : natRay.Connected :=
  ⟨fun u v => (natRay_reachable_zero u).symm.trans (natRay_reachable_zero v)⟩

theorem twoRays_not_reachable_inl_inr (u v : ℕ) : ¬twoRays.Reachable (.inl u) (.inr v) := by
  rintro ⟨w⟩
  have hleft : ∀ {x y : ℕ ⊕ ℕ}, twoRays.Walk x y → ∀ u', x = .inl u' → ∃ v', y = .inl v' := by
    intro x y p
    induction p with
    | nil => exact fun u' hx => ⟨u', hx⟩
    | @cons a b c hab rest ih =>
      intro u' ha
      subst ha
      cases b with
      | inl b' => exact ih b' rfl
      | inr _ => exact False.elim hab
  obtain ⟨_, hv'⟩ := hleft w u rfl
  cases hv'

theorem twoRays_not_connected : ¬twoRays.Connected := fun h =>
  twoRays_not_reachable_inl_inr 0 0 (h.preconnected (.inl 0) (.inr 0))

/-- Positive check: `connectedInfinitary` (`L^3_{∞ω}`) holds on the infinite ray `natRay`. -/
example :
    (letI := natRay.structure;
      (connectedInfinitary : InfinitaryFormula.{0, 0, 0} Language.graph 3).Realize
        (fun _ => (0 : ℕ))) :=
  (realize_connectedInfinitary_iff_connected natRay (fun _ => 0)).2 natRay_connected

/-- Negative control: `connectedInfinitary` fails on the disconnected infinite graph `twoRays`. -/
example :
    ¬(letI := twoRays.structure;
      (connectedInfinitary : InfinitaryFormula.{0, 0, 0} Language.graph 3).Realize
        (fun _ => (Sum.inl 0 : ℕ ⊕ ℕ))) :=
  mt (realize_connectedInfinitary_iff_connected twoRays (fun _ => Sum.inl 0)).1
    twoRays_not_connected

/-- Positive/negative reachability checks on `twoRays`: `.inl 0` reaches `.inl 4` (via a walk of
length `≤ 4`) and does not reach `.inr 0`. -/
example :
    (letI := twoRays.structure;
      (reachableInfinitary : InfinitaryFormula.{0, 0, 0} Language.graph 3).Realize
        (![Sum.inl 0, Sum.inl 4, Sum.inl 0] : Fin 3 → ℕ ⊕ ℕ)) := by
  rw [realize_reachableInfinitary]
  have hstep : ∀ m : ℕ, twoRays.Adj (Sum.inl m) (Sum.inl (m + 1)) := fun _ => Or.inl rfl
  exact (hstep 0).reachable.trans <| (hstep 1).reachable.trans <|
    (hstep 2).reachable.trans (hstep 3).reachable

example :
    ¬(letI := twoRays.structure;
      (reachableInfinitary : InfinitaryFormula.{0, 0, 0} Language.graph 3).Realize
        (![Sum.inl 0, Sum.inr 0, Sum.inl 0] : Fin 3 → ℕ ⊕ ℕ)) := by
  rw [realize_reachableInfinitary]
  exact twoRays_not_reachable_inl_inr 0 0

/-- Duplicator does not win the infinite `3`-pebble game between the infinite structures `natRay`
and `twoRays` from `∅`, directly exercising `pebbleWinsForever_iff_forall_infinitaryFormula` without
any `[Finite]` assumption. -/
example :
    ¬(letI := natRay.structure; letI := twoRays.structure;
      PebbleWinsForever Language.graph ∅ (fun _ : Fin 3 => (0 : ℕ))
        (fun _ : Fin 3 => (Sum.inl 0 : ℕ ⊕ ℕ))) := by
  let _ := natRay.structure
  let _ := twoRays.structure
  rw [pebbleWinsForever_iff_forall_infinitaryFormula]
  intro hall
  have hiff := hall connectedInfinitary (by rw [freeVars_connectedInfinitary])
  have htrue : (connectedInfinitary : InfinitaryFormula.{0, 0, 0} Language.graph 3).Realize
      (fun _ => (0 : ℕ)) :=
    (realize_connectedInfinitary_iff_connected natRay (fun _ => 0)).2 natRay_connected
  have hfalse : ¬(connectedInfinitary : InfinitaryFormula.{0, 0, 0} Language.graph 3).Realize
      (fun _ => (Sum.inl 0 : ℕ ⊕ ℕ)) :=
    mt (realize_connectedInfinitary_iff_connected twoRays (fun _ => Sum.inl 0)).1
      twoRays_not_connected
  exact hfalse (hiff.1 htrue)

/-- Empty-graph control: `(⊥ : SimpleGraph Empty)` is vacuously `Preconnected` (matching
`realize_connectedInfinitary_iff_preconnected`), whereas `SimpleGraph.Connected` additionally
requires `Nonempty`. -/
example : (⊥ : SimpleGraph Empty).Preconnected ∧ ¬(⊥ : SimpleGraph Empty).Connected :=
  ⟨fun u => u.elim, fun h => h.nonempty.elim fun u => u.elim⟩

/-! ### 2. Unbounded-rank `L^2_{∞ω}` sentence separating `(ℕ, ≤)` from all `(Fin n, ≤)` -/

/-- Strict order `v_i < v_j` in `L^2_{∞ω}` over `Language.order`. -/
def ltAtom (i j : Fin 2) : InfinitaryFormula.{0, 0, 0} Language.order 2 :=
  (.rel leSymb ![i, j] : InfinitaryFormula.{0, 0, 0} Language.order 2) ⊓
    (.equal i j : InfinitaryFormula.{0, 0, 0} Language.order 2).not

/-- Two-pebble alternating formula asserting a strictly increasing chain of `d` steps starting
from pebble `i`, alternating between `i` and `1 - i`. -/
def ascFrom (i : Fin 2) : ℕ → InfinitaryFormula.{0, 0, 0} Language.order 2
  | 0 => ⊤
  | d + 1 => .ex (1 - i) (ltAtom i (1 - i) ⊓ ascFrom (1 - i) d)

/-- Closed `L^2_{∞ω}` sentence asserting an element with arbitrarily long finite ascending chains
above it, of **unbounded** quantifier depth (`¬QuantifierRankLE n` for all `n`). -/
def infiniteAscChain : InfinitaryFormula.{0, 0, 0} Language.order 2 :=
  .ex 0 (.iInf fun d : ℕ => ascFrom 0 d)

theorem freeVars_ascFrom (d : ℕ) (i : Fin 2) : (ascFrom i d).freeVars ⊆ ({i} : Set (Fin 2)) := by
  induction d generalizing i with
  | zero => simp only [ascFrom, InfinitaryGenFormula.freeVars_top, Set.empty_subset]
  | succ d _ =>
    simp only [ascFrom, InfinitaryGenFormula.freeVars_ex, InfinitaryGenFormula.freeVars_min,
      ltAtom, InfinitaryGenFormula.freeVars_not, InfinitaryGenFormula.freeVars_equal,
      InfinitaryGenFormula.freeVars_rel, Set.sdiff_subset_iff]
    intro x _
    fin_cases i <;> fin_cases x <;> simp

theorem freeVars_infiniteAscChain : infiniteAscChain.freeVars = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  simp only [infiniteAscChain, InfinitaryGenFormula.freeVars_ex,
    InfinitaryGenFormula.freeVars_iInf, Set.mem_sdiff, Set.mem_iUnion, Set.mem_singleton_iff] at hx
  obtain ⟨⟨d, hd⟩, hx0⟩ := hx
  exact hx0 (Set.mem_singleton_iff.1 (freeVars_ascFrom d 0 hd))

theorem not_quantifierRankLE_ascFrom (n : ℕ) (i : Fin 2) :
    ¬(ascFrom i (n + 1)).QuantifierRankLE n := by
  induction n generalizing i with
  | zero =>
    simp only [ascFrom, InfinitaryGenFormula.quantifierRankLE_ex_zero, not_false_eq_true]
  | succ n ih =>
    simp only [ascFrom, InfinitaryGenFormula.quantifierRankLE_ex_succ,
      InfinitaryGenFormula.quantifierRankLE_min]
    exact fun ⟨_, h⟩ => ih (1 - i) h

/-- `infiniteAscChain` genuinely has unbounded quantifier depth: no `n : ℕ` bounds its rank. -/
theorem not_quantifierRankLE_infiniteAscChain (n : ℕ) : ¬infiniteAscChain.QuantifierRankLE n := by
  cases n with
  | zero =>
    simp only [infiniteAscChain, InfinitaryGenFormula.quantifierRankLE_ex_zero, not_false_eq_true]
  | succ m =>
    simp only [infiniteAscChain, InfinitaryGenFormula.quantifierRankLE_ex_succ,
      InfinitaryGenFormula.quantifierRankLE_iInf]
    exact fun hall => not_quantifierRankLE_ascFrom m 0 (hall (m + 1))

theorem realize_ltAtom {M : Type*} [LinearOrder M] [Language.order.Structure M]
    [Language.order.OrderedStructure M] (i j : Fin 2) (a : Fin 2 → M) :
    (ltAtom i j).Realize a ↔ a i < a j := by
  simp only [ltAtom, InfinitaryGenFormula.realize_min, InfinitaryGenFormula.realize_rel,
    InfinitaryGenFormula.realize_not, InfinitaryGenFormula.realize_equal]
  have hle : RelMap (leSymb : Language.order.Relations 2) (a ∘ ![i, j]) ↔ a i ≤ a j :=
    (relMap_leSymb (L := Language.order) _).trans ⟨fun h => h, fun h => h⟩
  rw [hle, lt_iff_le_and_ne]

theorem realize_ascFrom_nat (d : ℕ) (i : Fin 2) (a : Fin 2 → ℕ) :
    letI : Language.order.Structure ℕ := orderStructure ℕ
    (ascFrom i d).Realize a := by
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  have _ : Language.order.OrderedStructure ℕ := ⟨fun _ => Iff.rfl⟩
  induction d generalizing i a with
  | zero => simp only [ascFrom, InfinitaryGenFormula.realize_top]
  | succ d ih =>
    simp only [ascFrom, InfinitaryGenFormula.realize_ex, InfinitaryGenFormula.realize_min]
    refine ⟨a i + 1, ?_, ih (1 - i) _⟩
    rw [realize_ltAtom]
    have hne : i ≠ 1 - i := by fin_cases i <;> decide
    simp only [Function.update_self, Function.update_of_ne hne]
    omega

theorem bound_of_realize_ascFrom {n : ℕ} (d : ℕ) (i : Fin 2) (a : Fin 2 → Fin n) :
    (letI : Language.order.Structure (Fin n) := orderStructure (Fin n);
      (ascFrom i d).Realize a) → (a i).val + d < n := by
  let _ : Language.order.Structure (Fin n) := orderStructure (Fin n)
  have _ : Language.order.OrderedStructure (Fin n) := ⟨fun _ => Iff.rfl⟩
  induction d generalizing i a with
  | zero => exact fun _ => (a i).isLt
  | succ d ih =>
    simp only [ascFrom, InfinitaryGenFormula.realize_ex, InfinitaryGenFormula.realize_min]
    rintro ⟨c, hlt, hd⟩
    rw [realize_ltAtom] at hlt
    have hne : i ≠ 1 - i := by fin_cases i <;> decide
    simp only [Function.update_self, Function.update_of_ne hne] at hlt
    have hrec := ih (1 - i) (Function.update a (1 - i) c) hd
    simp only [Function.update_self] at hrec
    have hlt_val : (a i).val < c.val := hlt
    omega

/-- `infiniteAscChain` holds on `(ℕ, ≤)`. -/
example :
    (letI : Language.order.Structure ℕ := orderStructure ℕ;
      infiniteAscChain.Realize (fun _ => (0 : ℕ))) := by
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  simp only [infiniteAscChain, InfinitaryGenFormula.realize_ex, InfinitaryGenFormula.realize_iInf]
  exact ⟨0, fun d => realize_ascFrom_nat d 0 _⟩

/-- `infiniteAscChain` fails on every finite linear order `(Fin n, ≤)`. -/
example (n : ℕ) (a : Fin 2 → Fin n) :
    ¬(letI : Language.order.Structure (Fin n) := orderStructure (Fin n);
      infiniteAscChain.Realize a) := by
  let _ : Language.order.Structure (Fin n) := orderStructure (Fin n)
  simp only [infiniteAscChain, InfinitaryGenFormula.realize_ex, InfinitaryGenFormula.realize_iInf]
  rintro ⟨c, hall⟩
  have h := bound_of_realize_ascFrom n 0 (Function.update a 0 c) (hall n)
  omega

/-! ### 3. `EVEN` cardinality in `C^1_{∞ω}` vs non-definability in `L^k_{∞ω}` -/

example :
    (letI : Language.empty.Structure (Fin 2) := Language.emptyStructure;
      (evenCardInfinitary Language.empty : InfinitaryCountingFormula.{0, 0, 0} Language.empty 1)
        |>.Realize (fun _ => (0 : Fin 2))) := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  rw [realize_evenCardInfinitary, Nat.card_fin]
  exact ⟨1, rfl⟩

example :
    (letI : Language.empty.Structure (Fin 4) := Language.emptyStructure;
      (evenCardInfinitary Language.empty : InfinitaryCountingFormula.{0, 0, 0} Language.empty 1)
        |>.Realize (fun _ => (0 : Fin 4))) := by
  let _ : Language.empty.Structure (Fin 4) := Language.emptyStructure
  rw [realize_evenCardInfinitary, Nat.card_fin]
  exact ⟨2, rfl⟩

example :
    ¬(letI : Language.empty.Structure (Fin 3) := Language.emptyStructure;
      (evenCardInfinitary Language.empty : InfinitaryCountingFormula.{0, 0, 0} Language.empty 1)
        |>.Realize (fun _ => (0 : Fin 3))) := by
  let _ : Language.empty.Structure (Fin 3) := Language.emptyStructure
  rw [realize_evenCardInfinitary, Nat.card_fin]
  decide

example :
    ¬(letI : Language.empty.Structure (Fin 1) := Language.emptyStructure;
      (evenCardInfinitary Language.empty : InfinitaryCountingFormula.{0, 0, 0} Language.empty 1)
        |>.Realize (fun _ => (0 : Fin 1))) := by
  let _ : Language.empty.Structure (Fin 1) := Language.emptyStructure
  rw [realize_evenCardInfinitary, Nat.card_fin]
  decide

/-- Non-definability of `EVEN` in `L^k_{∞ω}` at `k = 0` and `k = 3`, and `PebbleWinsForever`
between `Fin 4` and `Fin 5` for `3` pebbles. -/
example :
    ¬∃ φ : InfinitaryFormula.{0, 0, 0} Language.empty 0, φ.freeVars = ∅ ∧
      ∀ (n : ℕ) (a : Fin 0 → Fin (n + 1)),
        (letI : Language.empty.Structure (Fin (n + 1)) := Language.emptyStructure;
          φ.Realize a) ↔ Even (n + 1) :=
  not_exists_infinitaryFormula_even_card 0

example :
    ¬∃ φ : InfinitaryFormula.{0, 0, 0} Language.empty 3, φ.freeVars = ∅ ∧
      ∀ (n : ℕ) (a : Fin 3 → Fin (n + 1)),
        (letI : Language.empty.Structure (Fin (n + 1)) := Language.emptyStructure;
          φ.Realize a) ↔ Even (n + 1) :=
  not_exists_infinitaryFormula_even_card 3

example :
    (letI : Language.empty.Structure (Fin 4) := Language.emptyStructure;
      letI : Language.empty.Structure (Fin 5) := Language.emptyStructure;
      PebbleWinsForever Language.empty ∅ (fun _ : Fin 3 => (0 : Fin 4))
        (fun _ : Fin 3 => (0 : Fin 5))) :=
  pebbleWinsForever_fin_succ 3 _ _

/-! ### 4. Embeddings, `k = 0` edge cases, and finite-model collapse -/

/-- At `k = 0`, every `InfinitaryFormula` has empty `freeVars`. -/
example (φ : InfinitaryFormula.{0, 0, 0} Language.graph 0) : φ.freeVars = ∅ :=
  Set.eq_empty_of_isEmpty _

/-- Embedding `GenFormula.toInfinitary` composes with `InfinitaryFormula.toCounting` and preserves
realization and quantifier rank (and likewise for `CountingFormula`). -/
example (G : SimpleGraph (Fin 4)) (φ : FiniteVariable.Formula Language.graph 2)
    (ψ : FiniteVariable.CountingFormula Language.graph 2) (a : Fin 2 → Fin 4) :
    (letI := G.structure;
      ((show InfinitaryFormula.{0, 0, 0} Language.graph 2 from φ.toInfinitary).toCounting.Realize
          a ↔ φ.Realize a)) ∧
      ((show InfinitaryFormula.{0, 0, 0} Language.graph 2 from
          φ.toInfinitary).toCounting.QuantifierRankLE φ.quantifierRank) ∧
      (letI := G.structure;
        ((ψ.toInfinitary : InfinitaryCountingFormula.{0, 0, 0} Language.graph 2).Realize a ↔
          ψ.Realize a)) := by
  let _ := G.structure
  refine ⟨by rw [InfinitaryFormula.realize_toCounting, GenFormula.realize_toInfinitary], ?_,
    GenFormula.realize_toInfinitary ψ a⟩
  rw [InfinitaryFormula.quantifierRankLE_toCounting]
  exact (GenFormula.quantifierRankLE_toInfinitary φ φ.quantifierRank).2 le_rfl

/-- Finite-model collapse (`L^k_{∞ω} ≡ FO^k` and `C^k_{∞ω} ≡ C^k`) instantiated on finite graphs:
two finite graphs agree on all `C^2_{∞ω}` sentences iff they agree on finitary `C^2`. -/
example (G H : SimpleGraph (Fin 6)) (a b : Fin 2 → Fin 6) :
    (letI := G.structure; letI := H.structure;
      (∀ φ : InfinitaryCountingFormula.{0, 0, 0} Language.graph 2, φ.freeVars ⊆ ∅ →
        (φ.Realize a ↔ φ.Realize b)) ↔
      (∀ φ : CountingFormula Language.graph 2, ↑φ.freeVars ⊆ (∅ : Set (Fin 2)) →
        (φ.Realize a ↔ φ.Realize b))) := by
  let _ := G.structure
  let _ := H.structure
  exact forall_realize_infinitaryCountingFormula_iff_forall_realize

end CslibFrontierTests.Logics.FirstOrder.FiniteVariable.Infinitary
end

/-! ## Logics/FirstOrder/ZeroOneLaw/Infinitary.lean -/

section
open FirstOrder Language Structure Cslib.Logic.FO Cslib.Logic.FO.FiniteVariable
open Cslib.Logic.FO.graph MeasureTheory unitInterval Filter
open scoped SimpleGraph
open Cslib.ForMathlib.SimpleGraph (radoGraph)

namespace CslibFrontierTests.Logics.FirstOrder.ZeroOneLaw.Infinitary

/-! ### 1. `G(Fin n, 1/3)` and `G(n, 1/2)` on unbounded-rank `L^3_{∞ω}` sentences -/

/-- Constant probability `1/3 ∈ [0, 1]`. -/
noncomputable def third : I := ⟨1 / 3, by norm_num, by norm_num⟩

theorem third_pos : 0 < (third : ℝ) := by
  change (0 : ℝ) < 1 / 3
  norm_num

theorem third_lt_one : (third : ℝ) < 1 := by
  change (1 / 3 : ℝ) < 1
  norm_num

/-- `connectedInfinitary` (`L^3_{∞ω}`, unbounded quantifier depth) holds in `G(Fin n, 1/3)` with
probability tending to `1`. -/
example :
    Tendsto (fun n => G(Fin n, third).real
      {G | SatisfiesInfinitary G
        (connectedInfinitary : InfinitaryFormula.{0, 0, 0} Language.graph 3)})
      atTop (nhds 1) := by
  rw [tendsto_binomialRandom_real_infinitary_one_iff_radoGraph third_pos third_lt_one
    freeVars_connectedInfinitary,
    satisfiesInfinitary_iff_realize radoGraph freeVars_connectedInfinitary (fun _ => 0)]
  exact (realize_connectedInfinitary_iff_connected radoGraph (fun _ => 0)).2 radoGraph_connected

/-- `connectedInfinitary.not` ("disconnected") holds in `G(Fin n, 1/3)` with probability tending
to `0`. -/
example :
    Tendsto (fun n => G(Fin n, third).real
      {G | SatisfiesInfinitary G
        (connectedInfinitary : InfinitaryFormula.{0, 0, 0} Language.graph 3).not})
      atTop (nhds 0) := by
  have hfv : (connectedInfinitary : InfinitaryFormula.{0, 0, 0} Language.graph 3).not.freeVars =
      ∅ := by
    simp only [InfinitaryGenFormula.freeVars_not, freeVars_connectedInfinitary]
  rw [tendsto_binomialRandom_real_infinitary_zero_iff_radoGraph third_pos third_lt_one hfv,
    satisfiesInfinitary_not radoGraph freeVars_connectedInfinitary, not_not,
    satisfiesInfinitary_iff_realize radoGraph freeVars_connectedInfinitary (fun _ => 0)]
  exact (realize_connectedInfinitary_iff_connected radoGraph (fun _ => 0)).2 radoGraph_connected

/-- Direct graph-property form: `G(Fin n, 1/3)` is connected with probability tending to `1`. -/
example : Tendsto (fun n => G(Fin n, third).real {G | G.Connected}) atTop (nhds 1) :=
  tendsto_binomialRandom_real_connected third_pos third_lt_one

/-- `G(n, 1/2)` satisfies `connectedInfinitary` with probability tending to `1`. -/
example :
    Tendsto (fun n => randomGraphProb n fun G =>
      SatisfiesInfinitary G (connectedInfinitary : InfinitaryFormula.{0, 0, 0} Language.graph 3))
      atTop (nhds 1) := by
  rw [← tendsto_binomialRandom_real_infinitary_one_iff_tendsto_randomGraphProb
      third_pos third_lt_one freeVars_connectedInfinitary,
    tendsto_binomialRandom_real_infinitary_one_iff_radoGraph
      third_pos third_lt_one freeVars_connectedInfinitary,
    satisfiesInfinitary_iff_realize radoGraph freeVars_connectedInfinitary (fun _ => 0)]
  exact (realize_connectedInfinitary_iff_connected radoGraph (fun _ => 0)).2 radoGraph_connected

/-- Parity of `n` is not definable in `L^k_{∞ω}` on graphs for any `k` (even on all large `n`). -/
example (k : ℕ) :
    ¬∃ φ : InfinitaryFormula.{0, 0, 0} Language.graph k, φ.freeVars = ∅ ∧
      ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), SatisfiesInfinitary G φ ↔ Even n := by
  have hval : ∀ n, G(Fin n, third).real {G : SimpleGraph (Fin n) | Even n} =
      if Even n then 1 else 0 := fun n => by
    by_cases hn : Even n
    · simp only [hn, Set.ofPred_true, probReal_univ, ↓reduceIte]
    · simp only [hn, Set.ofPred_false, measureReal_empty, ↓reduceIte]
  have hnot : ∀ c : ℝ, ¬Tendsto (fun n => G(Fin n, third).real {G | Even n}) atTop (nhds c) := by
    intro c hc
    have hev : Tendsto (fun m : ℕ => 2 * m) atTop atTop := tendsto_id.const_mul_atTop' two_pos
    have hodd : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
      tendsto_atTop_mono (fun m => Nat.le_succ (2 * m)) hev
    have h1 := hc.comp hev
    have h0 := hc.comp hodd
    simp only [Function.comp_def, hval, even_two_mul, Nat.not_even_two_mul_add_one,
      ↓reduceIte] at h1 h0
    exact one_ne_zero ((tendsto_const_nhds_iff.1 h1).trans (tendsto_const_nhds_iff.1 h0).symm)
  exact not_exists_infinitaryFormula_of_not_tendsto_binomialRandom third_pos third_lt_one k
    (fun n _ => Even n) (hnot 0) (hnot 1)

/-! ### 2. Negative controls at `p = 0` and `p = 1` -/

/-- At `p = 0`, `G(Fin n, 0)` is the edgeless graph `⊥`, which is disconnected for every `n ≥ 2`;
hence `connectedInfinitary` has probability `0` for all `n ≥ 2` even though it holds in `radoGraph`.
The hypothesis `0 < p` in `tendsto_binomialRandom_real_infinitary_one_iff_radoGraph` is needed. -/
theorem binomialRandom_zero_not_connected {n : ℕ} (hn : 2 ≤ n) :
    G(Fin n, 0).real
      {G | SatisfiesInfinitary G
        (connectedInfinitary : InfinitaryFormula.{0, 0, 0} Language.graph 3)} = 0 := by
  rw [SimpleGraph.binomialRandom_zero, Measure.dirac_real_apply, Set.indicator_of_notMem]
  rw [Set.mem_ofPred_eq, satisfiesInfinitary_iff_realize _ freeVars_connectedInfinitary
    (fun _ => ⟨0, by omega⟩), realize_connectedInfinitary_iff_connected]
  intro hconn
  have hreach := hconn.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [SimpleGraph.reachable_bot] at hreach
  exact Fin.ne_of_val_ne Nat.zero_ne_one hreach

example :
    ¬(Tendsto (fun n => G(Fin n, 0).real
        {G | SatisfiesInfinitary G
          (connectedInfinitary : InfinitaryFormula.{0, 0, 0} Language.graph 3)}) atTop (nhds 1) ↔
      SatisfiesInfinitary radoGraph
        (connectedInfinitary : InfinitaryFormula.{0, 0, 0} Language.graph 3)) := by
  intro hiff
  have hrado : SatisfiesInfinitary radoGraph
      (connectedInfinitary : InfinitaryFormula.{0, 0, 0} Language.graph 3) := by
    rw [satisfiesInfinitary_iff_realize radoGraph freeVars_connectedInfinitary (fun _ => 0)]
    exact (realize_connectedInfinitary_iff_connected radoGraph (fun _ => 0)).2 radoGraph_connected
  have h0 : Tendsto (fun n => G(Fin n, 0).real
      {G | SatisfiesInfinitary G
        (connectedInfinitary : InfinitaryFormula.{0, 0, 0} Language.graph 3)}) atTop (nhds 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 2] with n hn
      exact (binomialRandom_zero_not_connected hn).symm)
  exact zero_ne_one (tendsto_nhds_unique h0 (hiff.2 hrado))

/-- Closed `L^2_{∞ω}` sentence asserting two distinct non-adjacent vertices: `∃ x₀ ∃ x₁ (x₀ ≠ x₁ ∧
¬Adj x₀ x₁)`. -/
def existsNonAdj : InfinitaryFormula.{0, 0, 0} Language.graph 2 :=
  .ex 0 (.ex 1
    ((.equal 0 1 : InfinitaryFormula.{0, 0, 0} Language.graph 2).not ⊓
      (.rel adj ![0, 1] : InfinitaryFormula.{0, 0, 0} Language.graph 2).not))

theorem freeVars_existsNonAdj : existsNonAdj.freeVars = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro i hi
  simp only [existsNonAdj, InfinitaryGenFormula.freeVars_ex, InfinitaryGenFormula.freeVars_min,
    InfinitaryGenFormula.freeVars_not, InfinitaryGenFormula.freeVars_equal,
    InfinitaryGenFormula.freeVars_rel, Set.mem_sdiff, Set.mem_singleton_iff] at hi
  fin_cases i <;> simp at hi

/-- At `p = 1`, `G(Fin n, 1)` is the complete graph `⊤`, so `existsNonAdj` has probability `0` for
every `n ≥ 1`, even though it holds in `radoGraph` (e.g. vertices `0` and `2`). -/
example :
    ¬(Tendsto (fun n => G(Fin n, 1).real {G | SatisfiesInfinitary G existsNonAdj}) atTop (nhds 1) ↔
      SatisfiesInfinitary radoGraph existsNonAdj) := by
  intro hiff
  have hrado : SatisfiesInfinitary radoGraph existsNonAdj := by
    rw [satisfiesInfinitary_iff_realize radoGraph freeVars_existsNonAdj (fun _ => 0)]
    let _ := radoGraph.structure
    simp only [existsNonAdj, InfinitaryGenFormula.realize_ex, InfinitaryGenFormula.realize_min,
      InfinitaryGenFormula.realize_not, InfinitaryGenFormula.realize_equal,
      InfinitaryGenFormula.realize_rel]
    refine ⟨0, 2, ?_, ?_⟩
    · simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      decide
    · change ¬radoGraph.Adj 0 2
      decide
  have h0 : Tendsto (fun n => G(Fin n, 1).real {G | SatisfiesInfinitary G existsNonAdj})
      atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    symm
    rw [SimpleGraph.binomialRandom_one, Measure.dirac_real_apply, Set.indicator_of_notMem]
    rw [Set.mem_ofPred_eq, satisfiesInfinitary_iff_realize _ freeVars_existsNonAdj
        (fun _ => ⟨0, hn⟩)]
    let _ := (⊤ : SimpleGraph (Fin n)).structure
    simp only [existsNonAdj, InfinitaryGenFormula.realize_ex, InfinitaryGenFormula.realize_min,
      InfinitaryGenFormula.realize_not, InfinitaryGenFormula.realize_equal,
      InfinitaryGenFormula.realize_rel]
    rintro ⟨u, v, huv, hnotadj⟩
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at huv
    exact hnotadj ((SimpleGraph.top_adj u v).2 huv)
  exact zero_ne_one (tendsto_nhds_unique h0 (hiff.2 hrado))

/-! ### 3. Multi-arity finite relational vocabularies and nullary counterexample -/

/-- Relation symbols of `HyperColorLang`: one unary predicate and one ternary relation. -/
inductive HyperColorRel : ℕ → Type
  | color : HyperColorRel 1
  | hyper : HyperColorRel 3
  deriving DecidableEq

/-- A finite relational language with unary and ternary relations and no nullary relations. -/
abbrev HyperColorLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := HyperColorRel

instance : HyperColorLang.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

instance : IsEmpty (HyperColorLang.Relations 0) := ⟨fun r => nomatch r⟩

instance : Finite (Σ l, HyperColorLang.Relations l) :=
  Finite.of_surjective
    (fun b : Bool => if b then ⟨1, HyperColorRel.color⟩ else ⟨3, HyperColorRel.hyper⟩)
    (fun ⟨_, r⟩ => by
      cases r with
      | color => exact ⟨true, rfl⟩
      | hyper => exact ⟨false, rfl⟩)

/-- Distinct per-symbol probabilities `1/4` (unary) and `3/5` (ternary) for `HyperColorLang`. -/
noncomputable def symbolProbs : (Σ l, HyperColorLang.Relations l) → I
  | ⟨1, .color⟩ => ⟨1 / 4, by norm_num, by norm_num⟩
  | ⟨3, .hyper⟩ => ⟨3 / 5, by norm_num, by norm_num⟩

theorem symbolProbs_mem (R : Σ l, HyperColorLang.Relations l) :
    0 < (symbolProbs R : ℝ) ∧ (symbolProbs R : ℝ) < 1 := by
  rcases R with ⟨_, r⟩
  cases r <;> (simp only [symbolProbs]; norm_num)

/-- Kolaitis–Vardi `0-1` law for `HyperColorLang` under `bernoulliStructure` with distinct
per-symbol probabilities `1/4` and `3/5`, plus independence from `p` and non-definability of
`Even n`. -/
example (k : ℕ) (φ : InfinitaryFormula.{0, 0, 0} HyperColorLang k) (hφ : φ.freeVars = ∅) :
    (Tendsto (fun n => infinitaryProb (bernoulliStructure symbolProbs n) φ) atTop (nhds 0) ∨
      Tendsto (fun n => infinitaryProb (bernoulliStructure symbolProbs n) φ) atTop (nhds 1)) ∧
    (Tendsto (fun n => infinitaryProb (bernoulliStructure symbolProbs n) φ) atTop (nhds 1) ↔
      Tendsto (fun n => infinitaryProb (uniformStructure n) φ) atTop (nhds 1)) ∧
    (Tendsto (fun n => infinitaryProb (bernoulliStructure symbolProbs n) φ) atTop (nhds 0) ↔
      Tendsto (fun n => infinitaryProb (uniformStructure n) φ) atTop (nhds 0)) := by
  obtain ⟨M₀⟩ := Relational.isSatisfiable_extensionTheory (L := HyperColorLang)
  exact ⟨Relational.bernoulliStructure_infinitary_zero_one_law symbolProbs_mem hφ,
    Relational.tendsto_infinitaryProb_bernoulliStructure_one_iff_uniformStructure
      symbolProbs_mem hφ,
    (Relational.tendsto_infinitaryProb_bernoulliStructure_zero_iff_model (M₀ := M₀)
      symbolProbs_mem hφ).trans
      (Relational.almostSurePebbleEquiv_uniformStructure.tendsto_zero_iff hφ).symm⟩

example (k : ℕ) :
    ¬∃ φ : InfinitaryFormula.{0, 0, 0} HyperColorLang k, φ.freeVars = ∅ ∧
      ∀ᶠ n in atTop,
        ∀ S : HyperColorLang.Structure (Fin n),
          @RealizeInfinitary HyperColorLang (Fin n) S k φ ↔ Even n :=
  Relational.not_exists_infinitaryFormula_even_card k

/-- Negative control: with a nullary relation symbol `flag`, even at `k = 0` the closed atomic
`L^0_{∞ω}` formula `.rel flag Fin.elim0` has constant probability `1/3` under
`bernoulliStructure (fun _ => third) n`, so the `0-1` law fails without
`[IsEmpty (L.Relations 0)]`. -/
inductive NullaryRel : ℕ → Type
  | flag : NullaryRel 0
  deriving DecidableEq

/-- Relational language whose single relation symbol is nullary. -/
abbrev NullaryLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := NullaryRel

instance : NullaryLang.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

instance : Finite (Σ l, NullaryLang.Relations l) :=
  Finite.of_surjective (fun _ : Unit => ⟨0, NullaryRel.flag⟩)
    (fun ⟨_, r⟩ => by cases r; exact ⟨(), rfl⟩)

/-- Closed `L^0_{∞ω}` sentence asserting the nullary relation `flag`. -/
def flagInfinitary : InfinitaryFormula.{0, 0, 0} NullaryLang 0 :=
  .rel NullaryRel.flag Fin.elim0

theorem infinitaryProb_flagInfinitary (n : ℕ) :
    infinitaryProb (bernoulliStructure (L := NullaryLang) (fun _ => third) n) flagInfinitary =
      1 / 3 := by
  have heq : (fun S : NullaryLang.Structure (Fin n) =>
      @RealizeInfinitary NullaryLang (Fin n) S 0 flagInfinitary) =
      fun S => @RelMap NullaryLang (Fin n) S 0 NullaryRel.flag Fin.elim0 := by
    funext S
    let _ := S
    rw [propext (realizeInfinitary_iff_realize (Set.eq_empty_of_isEmpty _) Fin.elim0)]
    simp only [flagInfinitary, InfinitaryGenFormula.realize_rel]
    have hcomp : (Fin.elim0 : Fin 0 → Fin n) ∘ Fin.elim0 = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [hcomp]
  rw [infinitaryProb_def, heq]
  exact structProb_bernoulliStructure_relMap (L := NullaryLang) (fun _ => third)
    NullaryRel.flag Fin.elim0

example :
    ¬(Tendsto (fun n => infinitaryProb (bernoulliStructure (L := NullaryLang) (fun _ => third) n)
        flagInfinitary) atTop (nhds 0) ∨
      Tendsto (fun n => infinitaryProb (bernoulliStructure (L := NullaryLang) (fun _ => third) n)
        flagInfinitary) atTop (nhds 1)) := by
  simp only [infinitaryProb_flagInfinitary, tendsto_const_nhds_iff]
  norm_num

/-- Consequently, `bernoulliStructure` on `NullaryLang` at `p = 1/3` is not almost surely
pebble-equivalent to any `NullaryLang`-structure. -/
example (M₀ : Type) [NullaryLang.Structure M₀] :
    ¬AlmostSurePebbleEquiv (bernoulliStructure (L := NullaryLang) (fun _ => third)) M₀ := by
  intro h
  have hzo := h.zero_one_law (φ := flagInfinitary) (Set.eq_empty_of_isEmpty _)
  simp only [infinitaryProb_flagInfinitary, tendsto_const_nhds_iff] at hzo
  norm_num at hzo

end CslibFrontierTests.Logics.FirstOrder.ZeroOneLaw.Infinitary
end
