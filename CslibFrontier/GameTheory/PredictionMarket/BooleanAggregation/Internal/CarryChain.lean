/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.PredictionMarket.BooleanAggregation.Defs
import CslibFrontier.GameTheory.PredictionMarket.BooleanAggregation.Internal.Equilibrium
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Internal carry-chain weight construction and round-by-round analysis

Defines the unnormalized inductive weights `carryWeight`, proves its mass and coordinate-balance
invariants, establishes `liftAlt` prefix-extension invariance, and proves `carryWeight_rounds_core`
backing [PennockSami2007, Theorem 26.15, p. 669]. Imported privately by `BooleanAggregation`.
-/

public section

open Finset

namespace Cslib.GameTheory.PredictionMarket.Internal

/-! ### Pair-vector operations -/

/-- Split a sum over `Fin (2 * (m + 1))` into its first two entries plus the `2m`-tail. -/
theorem sum_fin_two_mul_succ {m : ℕ} (g : Fin (2 * (m + 1)) → ℝ) :
    ∑ i : Fin (2 * (m + 1)), g i =
      g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + ∑ j : Fin (2 * m), g ⟨j.val + 2, by omega⟩ := by
  let e : Fin (2 * (m + 1)) ≃ Fin ((2 * m + 1) + 1) := finCongr (by omega)
  rw [Fintype.sum_equiv e g (fun i => g ⟨i.val, by omega⟩) (fun _ => rfl),
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [Fin.val_succ, add_assoc]

/-- Canonical empty `2 * 0`-bit state. -/
def emptyState : Fin (2 * 0) → Bool := fun i => i.elim0

private def tailPair {n : ℕ} (x : Fin (2 * (n + 1)) → Bool) : Fin (2 * n) → Bool :=
  fun i => x ⟨i.val + 2, by omega⟩

/-- Prepend a pair `(a, b)` in front of a `2n`-bit vector. -/
@[expose] def consPair {n : ℕ} (a b : Bool) (y : Fin (2 * n) → Bool) : Fin (2 * (n + 1)) → Bool :=
  fun i =>
    if h0 : i.val = 0 then a
    else if h1 : i.val = 1 then b
    else y ⟨i.val - 2, by omega⟩

@[local simp]
private theorem consPair_mk_zero {n : ℕ} (a b : Bool) (y : Fin (2 * n) → Bool) :
    consPair a b y ⟨0, by omega⟩ = a := rfl

@[local simp]
private theorem consPair_mk_one {n : ℕ} (a b : Bool) (y : Fin (2 * n) → Bool) :
    consPair a b y ⟨1, by omega⟩ = b := rfl

@[local simp]
private theorem consPair_add_two {n : ℕ} (a b : Bool) (y : Fin (2 * n) → Bool)
    (i : Fin (2 * n)) : consPair a b y ⟨i.val + 2, by omega⟩ = y i := by
  simp only [consPair, show ¬ i.val + 2 = 0 by omega, show ¬ i.val + 2 = 1 by omega, ↓reduceDIte]
  exact congrArg y (Fin.ext (Nat.add_sub_cancel i.val 2))

@[local simp]
private theorem tailPair_consPair {n : ℕ} (a b : Bool) (y : Fin (2 * n) → Bool) :
    tailPair (consPair a b y) = y :=
  funext fun i => consPair_add_two a b y i

private theorem consPair_tailPair {n : ℕ} (x : Fin (2 * (n + 1)) → Bool) :
    consPair (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (tailPair x) = x := by
  funext ⟨i, hi⟩
  rcases i with _ | _ | k
  · rfl
  · rfl
  · simp [consPair, tailPair]

private theorem ite_consPair_alt_add {n : ℕ} {i : Fin (2 * (n + 1))} (hi : i.val < 2)
    (y : Fin (2 * n) → Bool) (b : Bool) (r : ℝ) :
    (if consPair false true y i = b then r else 0) +
      (if consPair true false y i = b then r else 0) = r := by
  rcases i with ⟨_ | _ | k, hk⟩
  · cases b <;> simp [consPair]
  · cases b <;> simp [consPair]
  · exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 2 k))

private def splitPairEquiv (n : ℕ) :
    (Fin (2 * (n + 1)) → Bool) ≃ (Bool × Bool) × (Fin (2 * n) → Bool) where
  toFun x := ((x ⟨0, by omega⟩, x ⟨1, by omega⟩), tailPair x)
  invFun := fun ((a, b), y) => consPair a b y
  left_inv := consPair_tailPair
  right_inv := fun ((a, b), y) => by
    ext
    · rfl
    · rfl
    · exact congrFun (tailPair_consPair a b y) _

private theorem sum_splitPair {n : ℕ} (g : (Fin (2 * (n + 1)) → Bool) → ℝ) :
    ∑ x : Fin (2 * (n + 1)) → Bool, g x =
      ∑ a : Bool, ∑ b : Bool, ∑ y : Fin (2 * n) → Bool, g (consPair a b y) := by
  rw [← Equiv.sum_comp (splitPairEquiv n).symm]
  simp only [splitPairEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]

/-- Four-term expansion of a sum over `Fin (2 * 1) → Bool`. -/
theorem sum_fin_two_bool (g : (Fin (2 * 1) → Bool) → ℝ) :
    ∑ x : Fin (2 * 1) → Bool, g x =
      g (consPair false false emptyState) + g (consPair false true emptyState) +
      g (consPair true false emptyState) + g (consPair true true emptyState) := by
  have heq : ∀ y : Fin (2 * 0) → Bool, y = emptyState := fun y => funext fun i => i.elim0
  let _ : Unique (Fin (2 * 0) → Bool) := ⟨⟨emptyState⟩, heq⟩
  simp only [sum_splitPair, Fintype.sum_bool, Fintype.sum_unique, heq]
  ring

@[local simp]
private theorem carryChain_zero (x : Fin (2 * 0) → Bool) : carryChain 0 x = false := rfl

@[local simp]
private theorem carryChain_consPair {n : ℕ} (a b : Bool) (y : Fin (2 * n) → Bool) :
    carryChain (n + 1) (consPair a b y) = ((a && b) || ((a || b) && carryChain n y)) := by
  simp only [carryChain, consPair_mk_zero, consPair_mk_one]
  rfl

private theorem carryChain_consPair_alt {n : ℕ} {a b : Bool} (hab : a ≠ b)
    (y : Fin (2 * n) → Bool) :
    carryChain (n + 1) (consPair a b y) = carryChain n y := by
  cases a <;> cases b <;> simp_all

/-! ### Inductive weights and mass invariants -/

private def compState (m : ℕ) (a b : Bool) : Fin (2 * (m + 2)) → Bool :=
  consPair a a (consPair (!a) (!a) (fun _ => b))

@[local simp]
private theorem carryChain_compState (m : ℕ) (a b : Bool) :
    carryChain (m + 2) (compState m a b) = a := by
  rw [compState, carryChain_consPair]
  cases a <;> rfl

private theorem compState_apply_lt_two {m : ℕ} (a b : Bool)
    {i : Fin (2 * (m + 2))} (hi : i.val < 2) : compState m a b i = a := by
  rcases i with ⟨_ | _ | k, hk⟩
  · rfl
  · rfl
  · exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 2 k))

private theorem compState_apply_add_two {m : ℕ} (a b : Bool) (j : Fin (2 * (m + 1))) :
    compState m a b ⟨j.val + 2, by omega⟩ = if j.val < 2 then !a else b := by
  rw [compState, consPair_add_two]
  rcases j with ⟨_ | _ | k, hk⟩
  · rfl
  · rfl
  · simp [consPair]

/-- Unnormalized inductive weights backing `carryPrior`. -/
noncomputable def carryWeight : ∀ (n : ℕ), (Fin (2 * n) → Bool) → ℝ
  | 0, _ => 1
  | 1, x => (if x ⟨0, by omega⟩ then 1 else 0) + (if x ⟨1, by omega⟩ then 1 else 0)
  | m + 2, x =>
    (if x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ then
      (1 / 2 : ℝ) * carryWeight (m + 1) (tailPair x)
    else 0) +
    ∑ a : Bool, ∑ b : Bool, if x = compState m a b then (1 / 2 : ℝ) else 0

@[local simp]
private theorem carryWeight_one_consPair (a b : Bool) (y : Fin (2 * 0) → Bool) :
    carryWeight 1 (consPair a b y) = (if a then 1 else 0) + (if b then 1 else 0) := rfl

/-- Every weight `carryWeight n x` is nonnegative. -/
theorem carryWeight_nonneg : ∀ (n : ℕ) (x : Fin (2 * n) → Bool), 0 ≤ carryWeight n x
  | 0, _ => by norm_num [carryWeight]
  | 1, x => by
    simp only [carryWeight]
    positivity
  | m + 2, x => by
    simp only [carryWeight]
    refine add_nonneg ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    split_ifs
    · linarith [carryWeight_nonneg (m + 1) (tailPair x)]
    · exact le_rfl

private theorem carryWeight_consPair_alt {m : ℕ} {a b : Bool} (hab : a ≠ b)
    (y : Fin (2 * (m + 1)) → Bool) :
    carryWeight (m + 2) (consPair a b y) = (1 / 2 : ℝ) * carryWeight (m + 1) y := by
  have hne (c d : Bool) : consPair a b y ≠ compState m c d := fun h =>
    hab ((show a = c from congrFun h ⟨0, by omega⟩).trans
      (show b = c from congrFun h ⟨1, by omega⟩).symm)
  simp only [carryWeight, consPair_mk_zero, consPair_mk_one, tailPair_consPair, hab, ne_eq,
    not_false_eq_true, ↓reduceIte, hne, sum_const_zero, add_zero]

private noncomputable def cwClass (m : ℕ) (c : Bool) : ℝ :=
  ∑ x : Fin (2 * (m + 1)) → Bool,
    if carryChain (m + 1) x = c then carryWeight (m + 1) x else 0

private noncomputable def cwQuad (m : ℕ) (i : Fin (2 * (m + 1))) (b c : Bool) : ℝ :=
  ∑ x : Fin (2 * (m + 1)) → Bool,
    if x i = b ∧ carryChain (m + 1) x = c then carryWeight (m + 1) x else 0

private theorem sum_carryWeight_split {m : ℕ} (g : (Fin (2 * (m + 2)) → Bool) → ℝ) :
    ∑ x : Fin (2 * (m + 2)) → Bool, carryWeight (m + 2) x * g x =
      (1 / 2 : ℝ) * (∑ y : Fin (2 * (m + 1)) → Bool, carryWeight (m + 1) y *
        (g (consPair false true y) + g (consPair true false y))) +
      (1 / 2 : ℝ) * ∑ a : Bool, ∑ b : Bool, g (compState m a b) := by
  simp only [carryWeight, add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul]
  congr 1
  · rw [sum_splitPair]
    sum_ring [Fintype.sum_bool, consPair_mk_zero, consPair_mk_one, tailPair_consPair, ne_eq,
      not_true_eq_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true, Bool.true_eq_false]
  · rw [sum_comm]
    trans ∑ a : Bool, ∑ b : Bool, ∑ x : Fin (2 * (m + 2)) → Bool,
        if x = compState m a b then (1 / 2 : ℝ) * g x else 0
    · exact sum_congr rfl fun _ _ => sum_comm
    · simp only [sum_ite_eq', mem_univ, ↓reduceIte, ← mul_sum]

private theorem cwQuad_head_eq {m : ℕ} (hcls : ∀ c : Bool, cwClass m c = (m : ℝ) + 2)
    {i : Fin (2 * (m + 2))} (hi : i.val < 2) (b c : Bool) :
    cwQuad (m + 1) i b c = ((m : ℝ) + 2) / 2 + (if b = c then 1 else 0) := by
  let g (x : Fin (2 * (m + 2)) → Bool) : ℝ :=
    if x i = b ∧ carryChain (m + 2) x = c then 1 else 0
  rw [show cwQuad (m + 1) i b c = ∑ x, carryWeight (m + 2) x * g x from
      sum_congr rfl fun _ _ => by
        simp only [g]
        split_ifs <;> ring,
    sum_carryWeight_split]
  have hrec : ∑ y, carryWeight (m + 1) y * (g (consPair false true y) + g (consPair true false y)) =
      (m : ℝ) + 2 := by
    rw [← hcls c, cwClass]
    refine sum_congr rfl fun y _ => ?_
    simp only [g, carryChain_consPair_alt (by decide : false ≠ true),
      carryChain_consPair_alt (by decide : true ≠ false)]
    by_cases hcy : carryChain (m + 1) y = c
    · simp only [hcy, and_true, ↓reduceIte, ite_consPair_alt_add hi y b (1 : ℝ), mul_one]
    · simp only [hcy, and_false, ↓reduceIte, add_zero, mul_zero]
  rw [hrec]
  simp only [g, Fintype.sum_bool, carryChain_compState, compState_apply_lt_two _ _ hi]
  cases b <;> cases c <;> simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
    false_and, ↓reduceIte] <;> ring

private theorem carryWeight_invariants :
    ∀ m : ℕ,
      (∀ c : Bool, cwClass m c = (m : ℝ) + 2) ∧
      (∀ (i : Fin (2 * (m + 1))) (b : Bool),
        cwQuad m i b true - cwQuad m i b false =
          if i.val < 2 then (if b then 1 else -1) else 0)
  | 0 => by
    have hW (a b : Bool) : carryWeight (0 + 1) (consPair a b emptyState) =
        (if a then 1 else 0) + (if b then 1 else 0) := rfl
    refine ⟨fun c => ?_, fun i b => ?_⟩
    · rw [cwClass, sum_fin_two_bool]
      cases c <;> norm_num [carryChain_consPair, carryChain_zero, hW]
    · fin_cases i <;> cases b <;>
        (rw [cwQuad, cwQuad, sum_fin_two_bool, sum_fin_two_bool]
         simp only [carryChain_consPair, carryChain_zero, hW, consPair]
         norm_num)
  | m + 1 => by
    obtain ⟨ihCls, ihBal⟩ := carryWeight_invariants m
    have hcls (c : Bool) : cwClass (m + 1) c = ((m + 1 : ℕ) : ℝ) + 2 := by
      rw [show cwClass (m + 1) c =
            cwQuad (m + 1) ⟨0, by omega⟩ true c + cwQuad (m + 1) ⟨0, by omega⟩ false c by
          rw [cwClass, cwQuad, cwQuad, ← sum_add_distrib]
          exact sum_congr rfl fun x _ => by
            cases x ⟨0, by omega⟩ <;> cases carryChain (m + 2) x <;> cases c <;> simp,
        cwQuad_head_eq ihCls (show (0 : ℕ) < 2 by decide),
        cwQuad_head_eq ihCls (show (0 : ℕ) < 2 by decide)]
      cases c <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
        push_cast <;> ring
    refine ⟨hcls, fun i b => ?_⟩
    by_cases hi : i.val < 2
    · rw [cwQuad_head_eq ihCls hi b true, cwQuad_head_eq ihCls hi b false]
      cases b <;> norm_num [hi]
    · simp only [hi, ↓reduceIte]
      let j : Fin (2 * (m + 1)) := ⟨i.val - 2, by omega⟩
      have hij : i = ⟨j.val + 2, by omega⟩ :=
        Fin.ext (Nat.sub_add_cancel (by omega : 2 ≤ i.val)).symm
      let sgn (k : ℕ) (idx : Fin (2 * (k + 1))) (x : Fin (2 * (k + 1)) → Bool) : ℝ :=
        if x idx = b then (if carryChain (k + 1) x then 1 else -1) else 0
      have hbal_eq (k : ℕ) (idx : Fin (2 * (k + 1))) :
          cwQuad k idx b true - cwQuad k idx b false =
            ∑ x, carryWeight (k + 1) x * sgn k idx x := by
        rw [cwQuad, cwQuad, ← sum_sub_distrib]
        exact sum_congr rfl fun x _ => by
          simp only [sgn]
          cases x idx <;> cases b <;> cases carryChain (k + 1) x <;> simp
      rw [hbal_eq (m + 1) i, sum_carryWeight_split,
        show (∑ y, carryWeight (m + 1) y *
            (sgn (m + 1) i (consPair false true y) + sgn (m + 1) i (consPair true false y))) =
            2 * (cwQuad m j b true - cwQuad m j b false) by
          rw [hbal_eq m j, mul_sum]
          refine sum_congr rfl fun y _ => ?_
          simp only [sgn, hij, consPair_add_two,
            carryChain_consPair_alt (by decide : false ≠ true),
            carryChain_consPair_alt (by decide : true ≠ false)]
          ring,
        ihBal j b, hij]
      simp only [sgn, Fintype.sum_bool, carryChain_compState, compState_apply_add_two]
      by_cases hj : j.val < 2 <;> cases b <;>
        simp only [hj, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte] <;> ring

/-- Total weight of `carryWeight (m + 1)` is `2 * (m + 1) + 2`. -/
theorem sum_carryWeight_total (m : ℕ) :
    ∑ x : Fin (2 * (m + 1)) → Bool, carryWeight (m + 1) x = 2 * ((m + 1 : ℕ) : ℝ) + 2 := by
  have hcls := (carryWeight_invariants m).1
  have hsplit : ∑ x : Fin (2 * (m + 1)) → Bool, carryWeight (m + 1) x =
      cwClass m true + cwClass m false := by
    rw [cwClass, cwClass, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by cases carryChain (m + 1) x <;> simp
  rw [hsplit, hcls true, hcls false]
  push_cast
  ring

private theorem sum_priorSupport_carryWeight_filter {n : ℕ}
    (p : (Fin (2 * n) → Bool) → Prop) [DecidablePred p] :
    (∑ z ∈ (priorSupport (carryWeight n)).filter p, carryWeight n z) =
      ∑ z : Fin (2 * n) → Bool, if p z then carryWeight n z else 0 := by
  rw [sum_filter]
  refine (sum_subset (subset_univ _) fun z _ hz => ?_).trans (sum_congr rfl fun _ _ => rfl)
  simp [le_antisymm (le_of_not_gt (mt mem_priorSupport.mpr hz)) (carryWeight_nonneg n z)]

private theorem sum_priorSupport_carryWeight_filter_f {n : ℕ}
    (p : (Fin (2 * n) → Bool) → Prop) [DecidablePred p] :
    (∑ z ∈ (priorSupport (carryWeight n)).filter p,
        if carryChain n z then carryWeight n z else 0) =
      ∑ z : Fin (2 * n) → Bool,
        if p z ∧ carryChain n z = true then carryWeight n z else 0 := by
  rw [← sum_filter, filter_filter]
  exact sum_priorSupport_carryWeight_filter _

private theorem carryWeight_condExpect_priorSupport (m : ℕ) :
    condExpect (carryChain (m + 1)) (carryWeight (m + 1))
      (priorSupport (carryWeight (m + 1))) = 1 / 2 := by
  rw [condExpect_apply]
  have hnum := sum_priorSupport_carryWeight_filter_f (n := m + 1) (fun _ => True)
  have hden := sum_priorSupport_carryWeight_filter (n := m + 1) (fun _ => True)
  simp only [filter_true, true_and, ↓reduceIte] at hnum hden
  rw [hnum, hden, ← cwClass, (carryWeight_invariants m).1 true, sum_carryWeight_total m]
  have hne : ((m : ℝ) + 2) ≠ 0 := by positivity
  push_cast
  field_simp [hne]
  ring

/-! ### Prefix-extension invariance (`liftAlt`) and round-by-round profile -/

private def liftAlt {n : ℕ} (T : Finset (Fin (2 * n) → Bool)) :
    Finset (Fin (2 * (n + 1)) → Bool) :=
  Finset.univ.filter fun x => x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ ∧ tailPair x ∈ T

private theorem mem_liftAlt {n : ℕ} {T : Finset (Fin (2 * n) → Bool)}
    {x : Fin (2 * (n + 1)) → Bool} :
    x ∈ liftAlt T ↔ x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ ∧ tailPair x ∈ T := by
  simp only [liftAlt, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem sum_liftAlt {n : ℕ} (T : Finset (Fin (2 * n) → Bool))
    (g : (Fin (2 * (n + 1)) → Bool) → ℝ) :
    ∑ x ∈ liftAlt T, g x =
      (∑ y ∈ T, g (consPair false true y)) + ∑ y ∈ T, g (consPair true false y) := by
  rw [liftAlt, sum_filter, sum_splitPair]
  simp only [Fintype.sum_bool, consPair_mk_zero, consPair_mk_one, tailPair_consPair, ne_eq,
    not_true_eq_false, false_and, Bool.true_eq_false, not_false_eq_true, true_and,
    Bool.false_eq_true, ← sum_filter, filter_false, sum_empty, filter_mem_eq_inter, univ_inter,
    zero_add, add_zero]
  exact add_comm _ _

private theorem liftAlt_filter_tail {m : ℕ} (T : Finset (Fin (2 * (m + 1)) → Bool))
    (p : (Fin (2 * (m + 1)) → Bool) → Prop) [DecidablePred p] :
    (liftAlt T).filter (fun x => p (tailPair x)) = liftAlt (T.filter p) := by
  ext x
  simp only [mem_filter, mem_liftAlt, and_assoc]

private theorem carryChain_eq_tail_of_mem_liftAlt {m : ℕ} {T : Finset (Fin (2 * (m + 1)) → Bool)}
    {x : Fin (2 * (m + 2)) → Bool} (hx : x ∈ liftAlt T) :
    carryChain (m + 2) x = carryChain (m + 1) (tailPair x) := by
  conv_lhs => rw [← consPair_tailPair x]
  exact carryChain_consPair_alt (mem_liftAlt.mp hx).1 _

private theorem sum_liftAlt_carryWeight_ite {m : ℕ} (T : Finset (Fin (2 * (m + 1)) → Bool))
    (p : (Fin (2 * (m + 1)) → Bool) → Prop) [DecidablePred p] :
    (∑ x ∈ liftAlt T, if p (tailPair x) then carryWeight (m + 2) x else 0) =
      ∑ y ∈ T, if p y then carryWeight (m + 1) y else 0 := by
  rw [sum_liftAlt, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [carryWeight_consPair_alt (by decide), carryWeight_consPair_alt (by decide),
    tailPair_consPair, tailPair_consPair]
  split_ifs <;> ring

private theorem sum_liftAlt_carryWeight_head_ite {m : ℕ} (T : Finset (Fin (2 * (m + 1)) → Bool))
    {i : Fin (2 * (m + 2))} (hi : i.val < 2) (b : Bool)
    (p : (Fin (2 * (m + 1)) → Bool) → Prop) [DecidablePred p] :
    (∑ x ∈ liftAlt T, if x i = b ∧ p (tailPair x) then carryWeight (m + 2) x else 0) =
      (1 / 2 : ℝ) * ∑ y ∈ T, if p y then carryWeight (m + 1) y else 0 := by
  rw [sum_liftAlt, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [carryWeight_consPair_alt (by decide), carryWeight_consPair_alt (by decide),
    tailPair_consPair, tailPair_consPair]
  by_cases hp : p y
  · simpa only [hp, and_true, ↓reduceIte] using
      ite_consPair_alt_add hi y b ((1 / 2 : ℝ) * carryWeight (m + 1) y)
  · simp [hp]

private theorem liftAlt_condExpect {m : ℕ} (T : Finset (Fin (2 * (m + 1)) → Bool)) :
    condExpect (carryChain (m + 2)) (carryWeight (m + 2)) (liftAlt T) =
      condExpect (carryChain (m + 1)) (carryWeight (m + 1)) T := by
  rw [condExpect_apply, condExpect_apply,
    sum_congr rfl fun x hx => by rw [carryChain_eq_tail_of_mem_liftAlt hx],
    sum_liftAlt_carryWeight_ite T (fun y => carryChain (m + 1) y = true)]
  have hden := sum_liftAlt_carryWeight_ite T (fun _ => True)
  simp only [↓reduceIte] at hden
  rw [hden]

private theorem liftAlt_roundPrice {m : ℕ} (T : Finset (Fin (2 * (m + 1)) → Bool))
    (x : Fin (2 * (m + 2)) → Bool) :
    roundPrice (carryChain (m + 2)) (carryWeight (m + 2)) (liftAlt T) x =
      (2 * condExpect (carryChain (m + 1)) (carryWeight (m + 1)) T +
        (2 * (m + 1) : ℝ) *
          roundPrice (carryChain (m + 1)) (carryWeight (m + 1)) T (tailPair x)) /
        (2 * (m + 2) : ℝ) := by
  have hhead {i : Fin (2 * (m + 2))} (hi : i.val < 2) :
      agentBid (carryChain (m + 2)) (carryWeight (m + 2)) (liftAlt T) i x =
        condExpect (carryChain (m + 1)) (carryWeight (m + 1)) T := by
    rw [agentBid_apply, condExpect_apply, condExpect_apply, agentKnowledge, sum_filter, sum_filter,
      sum_congr rfl fun z hz => by rw [carryChain_eq_tail_of_mem_liftAlt hz, ← ite_and],
      sum_liftAlt_carryWeight_head_ite T hi (x i) (fun y => carryChain (m + 1) y = true)]
    have hden := sum_liftAlt_carryWeight_head_ite T hi (x i) (fun _ => True)
    simp only [and_true, ↓reduceIte] at hden
    rw [hden, mul_div_mul_left _ _ (by norm_num)]
  have htail (j : Fin (2 * (m + 1))) :
      agentBid (carryChain (m + 2)) (carryWeight (m + 2)) (liftAlt T) ⟨j.val + 2, by omega⟩ x =
        agentBid (carryChain (m + 1)) (carryWeight (m + 1)) T j (tailPair x) := by
    rw [agentBid_apply, agentBid_apply,
      show agentKnowledge (liftAlt T) ⟨j.val + 2, by omega⟩ x =
        liftAlt (agentKnowledge T j (tailPair x)) from
          liftAlt_filter_tail T (fun y => y j = tailPair x j),
      liftAlt_condExpect]
  rw [roundPrice_apply, sum_fin_two_mul_succ, hhead (show (0 : ℕ) < 2 by decide),
    hhead (show (1 : ℕ) < 2 by decide), sum_congr rfl fun j _ => htail j, roundPrice_apply]
  have hne : ((2 * (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hne ⊢
  field_simp [hne]
  ring

private theorem sum_carryWeight_coord_split {m : ℕ} (i : Fin (2 * (m + 2))) (b : Bool) :
    (∑ z : Fin (2 * (m + 2)) → Bool, if z i = b then carryWeight (m + 2) z else 0) =
      cwQuad (m + 1) i b true + cwQuad (m + 1) i b false := by
  rw [cwQuad, cwQuad, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by cases carryChain (m + 2) z <;> split_ifs <;> simp_all

private theorem carryWeight_round1_price_eq_half_iff {m : ℕ} {y : Fin (2 * (m + 2)) → Bool}
    (hy : y ∈ priorSupport (carryWeight (m + 2))) :
    roundPrice (carryChain (m + 2)) (carryWeight (m + 2))
        (priorSupport (carryWeight (m + 2))) y = 1 / 2 ↔
      y ⟨0, by omega⟩ ≠ y ⟨1, by omega⟩ := by
  have hhead {i : Fin (2 * (m + 2))} (hi : i.val < 2) :
      agentBid (carryChain (m + 2)) (carryWeight (m + 2))
        (priorSupport (carryWeight (m + 2))) i y =
        1 / 2 + (if y i then (1 : ℝ) else -1) / (2 * (m : ℝ) + 6) := by
    have hcls := (carryWeight_invariants m).1
    rw [agentBid_apply, condExpect_apply, agentKnowledge, sum_priorSupport_carryWeight_filter_f,
      sum_priorSupport_carryWeight_filter, sum_carryWeight_coord_split, ← cwQuad,
      cwQuad_head_eq hcls hi (y i) true, cwQuad_head_eq hcls hi (y i) false]
    have hne : (2 * (m : ℝ) + 6) ≠ 0 := by positivity
    cases y i <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
      field_simp [hne] <;> ring
  have hdeep {i : Fin (2 * (m + 2))} (hi : 2 ≤ i.val) :
      agentBid (carryChain (m + 2)) (carryWeight (m + 2))
        (priorSupport (carryWeight (m + 2))) i y = 1 / 2 := by
    have hbal := (carryWeight_invariants (m + 1)).2 i (y i)
    simp only [show ¬ i.val < 2 by omega, ↓reduceIte] at hbal
    have hKpos : 0 < cwQuad (m + 1) i (y i) true + cwQuad (m + 1) i (y i) false := by
      have hpos : 0 < ∑ z ∈ agentKnowledge (priorSupport (carryWeight (m + 2))) i y,
          carryWeight (m + 2) z :=
        sum_pos_of_subset_priorSupport (filter_subset _ _) ⟨y, mem_agentKnowledge.mpr ⟨hy, rfl⟩⟩
      rwa [agentKnowledge, sum_priorSupport_carryWeight_filter,
        sum_carryWeight_coord_split] at hpos
    rw [agentBid_apply, condExpect_apply, agentKnowledge, sum_priorSupport_carryWeight_filter_f,
      sum_priorSupport_carryWeight_filter, sum_carryWeight_coord_split, ← cwQuad,
      show cwQuad (m + 1) i (y i) false = cwQuad (m + 1) i (y i) true by linarith, ← mul_two,
      ← div_div, div_self (by linarith)]
  rw [roundPrice_apply, sum_fin_two_mul_succ, hhead (show (0 : ℕ) < 2 by decide),
    hhead (show (1 : ℕ) < 2 by decide),
    sum_congr rfl fun j _ => hdeep (show 2 ≤ j.val + 2 by omega),
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne1 : (2 * (m : ℝ) + 6) ≠ 0 := by positivity
  have hne2 : (2 * ((m : ℝ) + 2)) ≠ 0 := by positivity
  push_cast
  rw [show (1 / 2 + (if y ⟨0, by omega⟩ then (1 : ℝ) else -1) / (2 * (m : ℝ) + 6) +
        (1 / 2 + (if y ⟨1, by omega⟩ then (1 : ℝ) else -1) / (2 * (m : ℝ) + 6)) +
        2 * ((m : ℝ) + 1) * (1 / 2)) / (2 * ((m : ℝ) + 2)) =
      1 / 2 + ((if y ⟨0, by omega⟩ then (1 : ℝ) else -1) +
        (if y ⟨1, by omega⟩ then (1 : ℝ) else -1)) / ((2 * (m : ℝ) + 6) * (2 * ((m : ℝ) + 2))) by
      field_simp [hne1, hne2]
      ring,
    add_eq_left, div_eq_zero_iff]
  simp only [mul_ne_zero hne1 hne2, or_false]
  cases y ⟨0, by omega⟩ <;> cases y ⟨1, by omega⟩ <;> norm_num

private theorem carryWeight_round1_alt {m : ℕ} {x : Fin (2 * (m + 2)) → Bool}
    (hx01 : x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩) (hxpos : 0 < carryWeight (m + 2) x) :
    roundPrice (carryChain (m + 2)) (carryWeight (m + 2)) (priorSupport (carryWeight (m + 2))) x =
        1 / 2 ∧
      commonKnowledge (carryChain (m + 2)) (carryWeight (m + 2)) x 1 =
        liftAlt (priorSupport (carryWeight (m + 1))) := by
  have hpx := (carryWeight_round1_price_eq_half_iff (mem_priorSupport.mpr hxpos)).mpr hx01
  refine ⟨hpx, ?_⟩
  ext y
  rw [mem_commonKnowledge_succ, commonKnowledge_zero, mem_liftAlt]
  constructor
  · rintro ⟨hy, hpy⟩
    have hy01 := (carryWeight_round1_price_eq_half_iff hy).mp (hpy.trans hpx)
    have hyw := mem_priorSupport.mp hy
    rw [← consPair_tailPair y, carryWeight_consPair_alt hy01] at hyw
    exact ⟨hy01, mem_priorSupport.mpr (by linarith)⟩
  · rintro ⟨hy01, hytail⟩
    have hypos : 0 < carryWeight (m + 2) y := by
      rw [← consPair_tailPair y, carryWeight_consPair_alt hy01]
      linarith [mem_priorSupport.mp hytail]
    exact ⟨mem_priorSupport.mpr hypos,
      ((carryWeight_round1_price_eq_half_iff (mem_priorSupport.mpr hypos)).mpr hy01).trans
        hpx.symm⟩

private theorem carryInputFalse_consPair (n : ℕ) :
    carryInputFalse (n + 1) = consPair true false (carryInputFalse n) := by
  funext ⟨v, hv⟩
  rcases v with _ | _ | k
  · rfl
  · rfl
  · simp only [carryInputFalse, consPair, Nat.succ_ne_zero, ↓reduceDIte,
      show ¬ k + 2 = 1 by omega, decide_eq_decide]
    omega

private theorem carryInputTrue_one :
    carryInputTrue 1 = consPair true true emptyState := by
  funext ⟨v, hv⟩
  rcases v with _ | _ | k
  · rfl
  · rfl
  · omega

private theorem carryInputTrue_consPair (m : ℕ) :
    carryInputTrue (m + 2) = consPair true false (carryInputTrue (m + 1)) := by
  funext ⟨v, hv⟩
  rcases v with _ | _ | k
  · rfl
  · change carryInputTrue (m + 2) ⟨1, hv⟩ = false
    simp only [carryInputTrue, decide_eq_false_iff_not]
    omega
  · simp only [carryInputTrue, consPair, Nat.succ_ne_zero, ↓reduceDIte,
      show ¬ k + 2 = 1 by omega, decide_eq_decide]
    omega

/-- `carryChain n` evaluates to `false` on `carryInputFalse n`. -/
theorem carryChain_carryInputFalse : ∀ n, carryChain n (carryInputFalse n) = false
  | 0 => rfl
  | n + 1 => by
    rw [carryInputFalse_consPair, carryChain_consPair_alt (by decide)]
    exact carryChain_carryInputFalse n

/-- `carryChain (m + 1)` evaluates to `true` on `carryInputTrue (m + 1)`. -/
theorem carryChain_carryInputTrue : ∀ m, carryChain (m + 1) (carryInputTrue (m + 1)) = true
  | 0 => by
    rw [carryInputTrue_one, carryChain_consPair]
    rfl
  | m + 1 => by
    rw [carryInputTrue_consPair, carryChain_consPair_alt (by decide)]
    exact carryChain_carryInputTrue m

/-- `carryInputFalse (m + 1)` has strictly positive weight under `carryWeight (m + 1)`. -/
theorem carryWeight_carryInputFalse_pos :
    ∀ m, 0 < carryWeight (m + 1) (carryInputFalse (m + 1))
  | 0 => by
    rw [carryInputFalse_consPair, carryWeight_one_consPair]
    norm_num
  | m + 1 => by
    rw [carryInputFalse_consPair, carryWeight_consPair_alt (by decide)]
    linarith [carryWeight_carryInputFalse_pos m]

/-- `carryInputTrue (m + 1)` has strictly positive weight under `carryWeight (m + 1)`. -/
theorem carryWeight_carryInputTrue_pos :
    ∀ m, 0 < carryWeight (m + 1) (carryInputTrue (m + 1))
  | 0 => by
    rw [carryInputTrue_one, carryWeight_one_consPair]
    norm_num
  | m + 1 => by
    rw [carryInputTrue_consPair, carryWeight_consPair_alt (by decide)]
    linarith [carryWeight_carryInputTrue_pos m]

private theorem commonKnowledge_carryWeight_succ_eq_liftAlt {m : ℕ}
    {x : Fin (2 * (m + 2)) → Bool} (hx01 : x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩)
    (hxpos : 0 < carryWeight (m + 2) x) :
    ∀ r, commonKnowledge (carryChain (m + 2)) (carryWeight (m + 2)) x (r + 1) =
      liftAlt (commonKnowledge (carryChain (m + 1)) (carryWeight (m + 1)) (tailPair x) r)
  | 0 => by simpa only [commonKnowledge_zero] using (carryWeight_round1_alt hx01 hxpos).2
  | r + 1 => by
    have ih := commonKnowledge_carryWeight_succ_eq_liftAlt hx01 hxpos r
    set T := commonKnowledge (carryChain (m + 1)) (carryWeight (m + 1)) (tailPair x) r
    ext y
    rw [mem_commonKnowledge_succ, ih, mem_liftAlt, mem_liftAlt, mem_commonKnowledge_succ]
    constructor
    · rintro ⟨⟨hy01, hyT⟩, hpy⟩
      rw [liftAlt_roundPrice T y, liftAlt_roundPrice T x] at hpy
      have h1 := (div_left_inj₀ (by positivity : (2 * ((m : ℝ) + 2)) ≠ 0)).mp hpy
      exact ⟨hy01, hyT, mul_left_cancel₀ (by positivity : (2 * ((m : ℝ) + 1)) ≠ 0) (by linarith)⟩
    · rintro ⟨hy01, hyT, htail_eq⟩
      refine ⟨⟨hy01, hyT⟩, ?_⟩
      rw [liftAlt_roundPrice T y, liftAlt_roundPrice T x, htail_eq]

private theorem carryWeight_one_round0_price (y : Fin (2 * 1) → Bool) :
    roundPrice (carryChain 1) (carryWeight 1) (priorSupport (carryWeight 1)) y =
      ((if y ⟨0, by omega⟩ then (1 : ℝ) else 0) + (if y ⟨1, by omega⟩ then 1 else 0)) / 3 := by
  have hbid (i : Fin (2 * 1)) :
      agentBid (carryChain 1) (carryWeight 1) (priorSupport (carryWeight 1)) i y =
        if y i then 2 / 3 else 0 := by
    rw [agentBid_apply, condExpect_apply, agentKnowledge, sum_priorSupport_carryWeight_filter_f,
      sum_priorSupport_carryWeight_filter, sum_fin_two_bool, sum_fin_two_bool]
    fin_cases i <;> cases y _ <;>
      (simp only [carryChain_consPair, carryChain_zero, carryWeight_one_consPair, consPair]
       norm_num)
  rw [roundPrice_apply, Fin.sum_univ_two, hbid, hbid]
  change ((if y ⟨0, by omega⟩ then (2 / 3 : ℝ) else 0) +
    (if y ⟨1, by omega⟩ then 2 / 3 else 0)) / 2 = _
  cases y ⟨0, by omega⟩ <;> cases y ⟨1, by omega⟩ <;> norm_num

private theorem carryWeight_step_price_eq (m r : ℕ) (s : ℝ) :
    (2 * (1 / 2) + 2 * ((m : ℝ) + 1) *
      (if r + 1 < m + 1 then (1 : ℝ) / 2
        else (3 * ((m + 1 : ℕ) : ℝ) + s) / (6 * ((m + 1 : ℕ) : ℝ)))) /
      (2 * ((m : ℝ) + 2)) =
    if r + 1 + 1 < m + 2 then 1 / 2
    else (3 * ((m + 2 : ℕ) : ℝ) + s) / (6 * ((m + 2 : ℕ) : ℝ)) := by
  have hne1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hne2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  push_cast
  by_cases hlt' : r + 1 < m + 1
  · simp only [hlt', show r + 1 + 1 < m + 2 by omega, ↓reduceIte]
    field_simp [hne2]
    ring
  · simp only [hlt', show ¬ r + 1 + 1 < m + 2 by omega, ↓reduceIte]
    field_simp [hne1, hne2]
    ring

/-- Inductive round-by-round profile of `(carryChain (m + 1), carryWeight (m + 1))` backing
Theorem 26.15. -/
theorem carryWeight_rounds_core :
    ∀ m : ℕ,
      let f := carryChain (m + 1)
      let W := carryWeight (m + 1)
      let x₀ := carryInputFalse (m + 1)
      let x₁ := carryInputTrue (m + 1)
      (∀ r < m + 1,
        commonKnowledge f W x₀ r = commonKnowledge f W x₁ r ∧
        condExpect f W (commonKnowledge f W x₀ r) = 1 / 2 ∧
        roundPrice f W (commonKnowledge f W x₀ r) x₀ =
          (if r + 1 < m + 1 then 1 / 2
            else (3 * ((m + 1 : ℕ) : ℝ) - 1) / (6 * ((m + 1 : ℕ) : ℝ))) ∧
        roundPrice f W (commonKnowledge f W x₁ r) x₁ =
          (if r + 1 < m + 1 then 1 / 2
            else (3 * ((m + 1 : ℕ) : ℝ) + 1) / (6 * ((m + 1 : ℕ) : ℝ)))) ∧
      (∀ y ∈ commonKnowledge f W x₀ (m + 1), f y = false) ∧
      (∀ y ∈ commonKnowledge f W x₁ (m + 1), f y = true)
  | 0 => by
    have h1_iff (z : Fin (2 * 1) → Bool) :
        carryChain 1 z = true ↔
          roundPrice (carryChain 1) (carryWeight 1) (priorSupport (carryWeight 1)) z = 2 / 3 := by
      rw [carryWeight_one_round0_price]
      unfold carryChain
      cases z ⟨0, by omega⟩ <;> cases z ⟨1, by omega⟩ <;> norm_num
    have h0_const (x y : Fin (2 * 1) → Bool)
        (hy : y ∈ commonKnowledge (carryChain 1) (carryWeight 1) x 1) :
        carryChain 1 y = carryChain 1 x :=
      Bool.eq_iff_iff.mpr <| by
        rw [h1_iff, h1_iff, ← commonKnowledge_zero, (mem_commonKnowledge_succ.mp hy).2]
    refine ⟨fun r hr => ?_,
      fun y hy => (h0_const _ _ hy).trans (carryChain_carryInputFalse 1),
      fun y hy => (h0_const _ _ hy).trans (carryChain_carryInputTrue 0)⟩
    obtain rfl : r = 0 := by omega
    simp only [commonKnowledge_zero, true_and]
    refine ⟨carryWeight_condExpect_priorSupport 0, ?_, ?_⟩
    · rw [carryWeight_one_round0_price]
      norm_num [carryInputFalse]
    · rw [carryWeight_one_round0_price]
      norm_num [carryInputTrue]
  | m + 1 => by
    obtain ⟨ih_lt, ih_f, ih_t⟩ := carryWeight_rounds_core m
    let f := carryChain (m + 2)
    let W := carryWeight (m + 2)
    let f' := carryChain (m + 1)
    let W' := carryWeight (m + 1)
    have halt {x : Fin (2 * (m + 2)) → Bool} {y : Fin (2 * (m + 1)) → Bool}
        (hxy : x = consPair true false y) (hypos : 0 < W' y) :
        tailPair x = y ∧ roundPrice f W (priorSupport W) x = 1 / 2 ∧
        ∀ r, commonKnowledge f W x (r + 1) = liftAlt (commonKnowledge f' W' y r) := by
      subst hxy
      have h01 : consPair true false y ⟨0, by omega⟩ ≠ consPair true false y ⟨1, by omega⟩ :=
        Bool.false_ne_true.symm
      have hpos : 0 < carryWeight (m + 2) (consPair true false y) :=
        (carryWeight_consPair_alt Bool.false_ne_true.symm y).symm ▸ mul_pos (by norm_num) hypos
      exact ⟨tailPair_consPair true false y, (carryWeight_round1_alt h01 hpos).1, fun r =>
        tailPair_consPair true false y ▸ commonKnowledge_carryWeight_succ_eq_liftAlt h01 hpos r⟩
    obtain ⟨hftail, hf0, hS_f⟩ :=
      halt (carryInputFalse_consPair (m + 1)) (carryWeight_carryInputFalse_pos m)
    obtain ⟨httail, ht0, hS_t⟩ :=
      halt (carryInputTrue_consPair m) (carryWeight_carryInputTrue_pos m)
    have hlift_val {T c x} (hT : ∀ z ∈ T, f' z = c)
        (hx : commonKnowledge f W x (m + 2) = liftAlt T) :
        ∀ y ∈ commonKnowledge f W x (m + 2), f y = c := fun y hy =>
      (carryChain_eq_tail_of_mem_liftAlt (hx ▸ hy)).trans (hT _ (mem_liftAlt.mp (hx ▸ hy)).2)
    refine ⟨fun r hr => ?_, hlift_val ih_f (hS_f (m + 1)), hlift_val ih_t (hS_t (m + 1))⟩
    cases r with
    | zero =>
      simp only [commonKnowledge_zero, true_and, ite_eq_left (by omega : 0 + 1 < m + 2)]
      exact ⟨carryWeight_condExpect_priorSupport (m + 1), hf0, ht0⟩
    | succ r =>
      obtain ⟨hSeq, hce_r, hpf_r, hpt_r⟩ := ih_lt r (by omega)
      refine ⟨by rw [hS_f r, hS_t r, hSeq], by rw [hS_f r, liftAlt_condExpect, hce_r], ?_, ?_⟩
      · rw [hS_f r, liftAlt_roundPrice, hce_r, hftail, hpf_r]
        simpa only [sub_eq_add_neg] using carryWeight_step_price_eq m r (-1)
      · rw [hS_t r, liftAlt_roundPrice, show condExpect f' W' _ = 1 / 2 from hSeq ▸ hce_r,
          httail, hpt_r]
        exact carryWeight_step_price_eq m r 1

end Cslib.GameTheory.PredictionMarket.Internal
