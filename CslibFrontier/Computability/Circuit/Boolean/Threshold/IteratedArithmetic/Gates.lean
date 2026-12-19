/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.BitString.Prefix

/-!
# Elementary `TC⁰` threshold combinators, budgets, word packing, and symmetric gates

Shared Layer-A building blocks over `Threshold.signature`: constant gates (`constGate`), Boolean
combinators (`bitWire`, `notGate`, `andGate`, `orGate`, `and2Gate`), simultaneous depth/size/wire
budgets (`HasBudget`), `finProdFinEquiv` multi-word packing (`packWords`), and weighted symmetric
circuits (`weightedSymCircuit`).
-/

public section

namespace Cslib.Circuits.Boolean.Threshold

open Finset BitString

/-- A constant Boolean gate over `Threshold.signature` (one nullary threshold gate, zero wires). -/
def constGate (n : ℕ) : Bool → Circuit signature n 1
  | true => Circuit.oneGate (σ := signature) (.threshold 0 0) Fin.elim0
  | false => Circuit.oneGate (σ := signature) (.threshold 0 1) Fin.elim0

/-- `constGate n b` always evaluates to `b`. -/
theorem eval_constGate (n : ℕ) (b : Bool) (x : BitString n) (o : Fin 1) :
    (constGate n b).eval interpretation x o = b := by
  cases b
  · change Cslib.threshold 0 1 (x ∘ Fin.elim0) = false
    exact threshold_eq_false_of_lt (by decide) _
  · change Cslib.threshold 0 0 (x ∘ Fin.elim0) = true
    exact threshold_zero_right _

/-- `constGate n b` has size `1`. -/
theorem size_constGate (n : ℕ) (b : Bool) : (constGate n b).size = 1 := by
  cases b <;> rfl

/-- `constGate n b` has depth `1`. -/
theorem depth_constGate (n : ℕ) (b : Bool) : (constGate n b).depth = 1 := by
  cases b <;> exact Circuit.depth_oneGate _ _

/-- `constGate n b` has zero incoming wires. -/
theorem totalFanIn_constGate (n : ℕ) (b : Bool) : (constGate n b).totalFanIn = 0 := by
  cases b <;> exact Circuit.totalFanIn_oneGate _ _

namespace IteratedArithmetic

attribute [scoped simp] eval_constGate

/-! ### Finite-sum and arithmetic helpers -/

/-- Split a sum over `Fin (a + b)` along `finSumFinEquiv`. -/
theorem sum_finSum {a b : ℕ} (f : Fin (a + b) → ℕ) :
    ∑ i : Fin (a + b), f i =
      (∑ i : Fin a, f (finSumFinEquiv (.inl i))) + ∑ j : Fin b, f (finSumFinEquiv (.inr j)) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]

/-- Reindex a sum over `Fin (a * b)` along `finProdFinEquiv`. -/
theorem sum_finProd {a b : ℕ} (f : Fin (a * b) → ℕ) :
    ∑ p : Fin (a * b), f p = ∑ i : Fin a, ∑ j : Fin b, f (finProdFinEquiv (i, j)) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]

/-- Collapse a sum over `Fin (a * b)` supported on a single first coordinate `i₀ : Fin a`. -/
theorem sum_finProd_ite_fst {a b : ℕ} (i₀ : Fin a) (g : Fin (a * b) → ℕ) :
    (∑ p : Fin (a * b), if (finProdFinEquiv.symm p).1 = i₀ then g p else 0) =
      ∑ j : Fin b, g (finProdFinEquiv (i₀, j)) := by
  rw [sum_finProd]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro _ _ hne
    simp [hne]
  · intro h
    exact absurd (mem_univ i₀) h

/-- Monomial power scaling: for `2 ≤ U` and `a ≤ b`, `2 ^ (b - a) * U ^ a ≤ U ^ b`. -/
theorem two_pow_mul_pow_le {U a b : ℕ} (hU : 2 ≤ U) (hab : a ≤ b) :
    2 ^ (b - a) * U ^ a ≤ U ^ b := by
  calc 2 ^ (b - a) * U ^ a ≤ U ^ (b - a) * U ^ a :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hU _)
    _ = U ^ b := by rw [← pow_add, Nat.sub_add_cancel hab]

/-- Recover `(BitString.equivFin w x : ℕ) = N` from `N < 2 ^ w` and bit-wise equality. -/
theorem val_equivFin_eq_of_testBit {w N : ℕ} {x : BitString w} (hN : N < 2 ^ w)
    (h : ∀ k : Fin w, x k = N.testBit k.val) : (BitString.equivFin w x : ℕ) = N := by
  rw [BitString.val_equivFin_eq_div_mod_of_testBit (s := 0) (N := N), pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt hN]
  simpa only [Nat.zero_add] using h

/-! ### Simultaneous depth, gate-count, and wire-count budgets -/

/-- Simultaneous depth, gate-count, and incoming-wire-count bound for a threshold circuit. -/
structure HasBudget {n m : ℕ} (C : Circuit signature n m) (d s w : ℕ) : Prop where
  /-- Depth upper bound. -/
  depth_le : C.depth ≤ d
  /-- Gate-count upper bound. -/
  size_le : C.size ≤ s
  /-- Incoming wire-count upper bound. -/
  totalFanIn_le : C.totalFanIn ≤ w

local grind_pattern HasBudget.depth_le => HasBudget C d s w
local grind_pattern HasBudget.size_le => HasBudget C d s w
local grind_pattern HasBudget.totalFanIn_le => HasBudget C d s w

/-- Simultaneous gate-count and wire-count bounds extracted from `HasBudget`. -/
theorem HasBudget.size_and_totalFanIn {n m d s w : ℕ} {C : Circuit signature n m}
    (h : HasBudget C d s w) : C.size ≤ s ∧ C.totalFanIn ≤ w :=
  ⟨h.size_le, h.totalFanIn_le⟩

/-- Monotonicity of `HasBudget` in all three resource bounds. -/
theorem HasBudget.mono {n m d s w d' s' w' : ℕ} {C : Circuit signature n m}
    (h : HasBudget C d s w) (hd : d ≤ d') (hs : s ≤ s') (hw : w ≤ w') :
    HasBudget C d' s' w' :=
  ⟨by grind, by grind, by grind⟩

/-- Sequential composition adds depths, gate counts, and wire counts. -/
theorem HasBudget.comp {n m p d₁ s₁ w₁ d₂ s₂ w₂ : ℕ}
    {D : Circuit signature m p} {C : Circuit signature n m}
    (hD : HasBudget D d₂ s₂ w₂) (hC : HasBudget C d₁ s₁ w₁) :
    HasBudget (D.comp C) (d₁ + d₂) (s₁ + s₂) (w₁ + w₂) :=
  ⟨by grind [Circuit.depth_comp_le], by grind [Circuit.size_comp],
   by grind [Circuit.totalFanIn_comp]⟩

/-- Parallel composition takes the maximum depth and adds gate and wire counts. -/
theorem HasBudget.append {n m p d₁ s₁ w₁ d₂ s₂ w₂ : ℕ}
    {A : Circuit signature n m} {B : Circuit signature n p}
    (hA : HasBudget A d₁ s₁ w₁) (hB : HasBudget B d₂ s₂ w₂) :
    HasBudget (A.append B) (max d₁ d₂) (s₁ + s₂) (w₁ + w₂) :=
  ⟨by grind [Circuit.depth_append_le], by grind [Circuit.size_append],
   by grind [Circuit.totalFanIn_append]⟩

/-- Uniform budget for `Circuit.pi`. -/
theorem HasBudget.pi {n m d s w : ℕ} {cs : Fin m → Circuit signature n 1}
    (h : ∀ i, HasBudget (cs i) d s w) :
    HasBudget (Circuit.pi cs) d (m * s) (m * w) := by
  refine ⟨Circuit.depth_pi_le cs fun i => (h i).depth_le, ?_, ?_⟩
  · rw [Circuit.size_pi]
    simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
      Finset.sum_le_card_nsmul univ (fun i => (cs i).size) s fun i _ => (h i).size_le
  · rw [Circuit.totalFanIn_pi]
    simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
      Finset.sum_le_card_nsmul univ (fun i => (cs i).totalFanIn) w fun i _ => (h i).totalFanIn_le

/-- Pure wiring has budget `(0, 0, 0)`. -/
theorem HasBudget.wiring {n m : ℕ} (f : Fin m → Fin n) :
    HasBudget (Circuit.wiring signature f) 0 0 0 :=
  ⟨by simp, by simp, by simp⟩

/-- The identity circuit has budget `(0, 0, 0)`. -/
theorem HasBudget.id (n : ℕ) : HasBudget (Circuit.id signature n) 0 0 0 :=
  HasBudget.wiring _

/-- `constGate n b` has budget `(1, 1, 0)`. -/
theorem HasBudget.constGate (n : ℕ) (b : Bool) :
    HasBudget (Threshold.constGate n b) 1 1 0 :=
  ⟨by simp [depth_constGate], by simp [size_constGate], by simp [totalFanIn_constGate]⟩

private theorem HasBudget.oneGate {n : ℕ} (op : Op) (f : Fin op.arity → Fin n) :
    HasBudget (Circuit.oneGate (σ := signature) op f) 1 1 op.arity :=
  ⟨by simp, by simp, by simp [signature, Op.arity]⟩

/-! ### Elementary `Threshold` combinators -/

/-- Single-bit wire projection from `BitString n` to `BitString 1`. -/
def bitWire {n : ℕ} (i : Fin n) : Circuit signature n 1 :=
  Circuit.wiring signature fun _ => i

/-- `bitWire i` reads input coordinate `i`. -/
@[simp] theorem eval_bitWire {n : ℕ} (i : Fin n) (x : BitString n) (o : Fin 1) :
    (bitWire i).eval interpretation x o = x i := by
  simp [bitWire]

/-- `bitWire i` has budget `(0, 0, 0)`. -/
theorem HasBudget.bitWire {n : ℕ} (i : Fin n) :
    HasBudget (IteratedArithmetic.bitWire i) 0 0 0 :=
  HasBudget.wiring _

/-- Single-output negation combinator. -/
def notGate {n : ℕ} (C : Circuit signature n 1) : Circuit signature n 1 :=
  (Circuit.oneGate (σ := signature) .not fun _ => (0 : Fin 1)).comp C

/-- `notGate C` negates the output bit of `C`. -/
@[simp, local grind =] theorem eval_notGate {n : ℕ} (C : Circuit signature n 1)
    (x : BitString n) (o : Fin 1) :
    (notGate C).eval interpretation x o = !C.eval interpretation x 0 := by
  simp only [notGate, circuit_simps, interpretation_not]

/-- `notGate C` adds `(1, 1, 1)` to the budget of `C`. -/
theorem HasBudget.notGate {n d s w : ℕ} {C : Circuit signature n 1} (h : HasBudget C d s w) :
    HasBudget (IteratedArithmetic.notGate C) (d + 1) (s + 1) (w + 1) :=
  (HasBudget.oneGate .not _).comp h

/-- Unbounded-fan-in conjunction of `m` single-output circuits. -/
def andGate {n m : ℕ} (cs : Fin m → Circuit signature n 1) : Circuit signature n 1 :=
  (Circuit.oneGate (σ := signature) (.threshold m m) id).comp (Circuit.pi cs)

/-- `andGate cs` evaluates to `true` iff every subcircuit evaluates to `true`. -/
theorem eval_andGate {n m : ℕ} (cs : Fin m → Circuit signature n 1)
    (x : BitString n) (o : Fin 1) :
    (andGate cs).eval interpretation x o =
      decide (∀ j, (cs j).eval interpretation x 0 = true) := by
  simp only [andGate, circuit_simps, interpretation_threshold, id_eq, threshold_self]

/-- Budget of `andGate cs` from a uniform subcircuit budget. -/
theorem HasBudget.andGate {n m d s w : ℕ} {cs : Fin m → Circuit signature n 1}
    (h : ∀ i, HasBudget (cs i) d s w) :
    HasBudget (IteratedArithmetic.andGate cs) (d + 1) (m * s + 1) (m * w + m) :=
  (HasBudget.oneGate (.threshold m m) _root_.id).comp (HasBudget.pi h)

/-- Unbounded-fan-in disjunction of `m` single-output circuits. -/
def orGate {n m : ℕ} (cs : Fin m → Circuit signature n 1) : Circuit signature n 1 :=
  (Circuit.oneGate (σ := signature) (.threshold m 1) id).comp (Circuit.pi cs)

/-- `orGate cs` evaluates to `true` iff some subcircuit evaluates to `true`. -/
theorem eval_orGate {n m : ℕ} (cs : Fin m → Circuit signature n 1)
    (x : BitString n) (o : Fin 1) :
    (orGate cs).eval interpretation x o =
      decide (∃ j, (cs j).eval interpretation x 0 = true) := by
  simp only [orGate, circuit_simps, interpretation_threshold, id_eq, threshold_one_right]

/-- Budget of `orGate cs` from a uniform subcircuit budget. -/
theorem HasBudget.orGate {n m d s w : ℕ} {cs : Fin m → Circuit signature n 1}
    (h : ∀ i, HasBudget (cs i) d s w) :
    HasBudget (IteratedArithmetic.orGate cs) (d + 1) (m * s + 1) (m * w + m) :=
  (HasBudget.oneGate (.threshold m 1) _root_.id).comp (HasBudget.pi h)

/-- Binary conjunction of two single-output circuits. -/
def and2Gate {n : ℕ} (A B : Circuit signature n 1) : Circuit signature n 1 :=
  (Circuit.oneGate (σ := signature) (.threshold 2 2) id).comp (A.append B)

/-- `and2Gate A B` evaluates to the conjunction of `A` and `B`. -/
@[local grind =] theorem eval_and2Gate {n : ℕ} (A B : Circuit signature n 1)
    (x : BitString n) (o : Fin 1) :
    (and2Gate A B).eval interpretation x o =
      (A.eval interpretation x 0 && B.eval interpretation x 0) := by
  simp only [and2Gate, circuit_simps, interpretation_threshold, id_eq, threshold_self]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Fin.forall_fin_two, Bool.and_eq_true,
    show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl,
    show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl,
    Fin.append_left, Fin.append_right]

/-- Budget of `and2Gate A B`. -/
theorem HasBudget.and2Gate {n d₁ s₁ w₁ d₂ s₂ w₂ : ℕ} {A B : Circuit signature n 1}
    (hA : HasBudget A d₁ s₁ w₁) (hB : HasBudget B d₂ s₂ w₂) :
    HasBudget (IteratedArithmetic.and2Gate A B) (max d₁ d₂ + 1) (s₁ + s₂ + 1) (w₁ + w₂ + 2) :=
  (HasBudget.oneGate (.threshold 2 2) _root_.id).comp (hA.append hB)

/-! ### `finProdFinEquiv` multi-word packing -/

/-- Pack `m` word-producing subcircuits of width `W` into an `m * W`-output circuit indexed via
`finProdFinEquiv`, so `BitString.block` recovers each word directly. -/
def packWords {inW m W : ℕ} (word : Fin m → Fin W → Circuit signature inW 1) :
    Circuit signature inW (m * W) :=
  Circuit.pi fun idx : Fin (m * W) =>
    let p := finProdFinEquiv.symm idx
    word p.1 p.2

/-- Evaluating `packWords word` at `finProdFinEquiv (i, j)` evaluates `word i j`. -/
theorem eval_packWords {inW m W : ℕ} (word : Fin m → Fin W → Circuit signature inW 1)
    (x : BitString inW) (i : Fin m) (j : Fin W) :
    (packWords word).eval interpretation x (finProdFinEquiv (i, j)) =
      (word i j).eval interpretation x 0 := by
  simp only [packWords, circuit_simps, Equiv.symm_apply_apply]

/-- Block `i` of `(packWords word).eval interpretation x` is `fun j => (word i j).eval ... 0`. -/
@[simp] theorem block_eval_packWords {inW m W : ℕ} (word : Fin m → Fin W → Circuit signature inW 1)
    (x : BitString inW) (i : Fin m) :
    BitString.block ((packWords word).eval interpretation x) i =
      fun j => (word i j).eval interpretation x 0 :=
  funext fun j => eval_packWords word x i j

/-- Uniform budget for `packWords word`. -/
theorem HasBudget.packWords {inW m W d s w : ℕ}
    {word : Fin m → Fin W → Circuit signature inW 1}
    (h : ∀ i j, HasBudget (word i j) d s w) :
    HasBudget (IteratedArithmetic.packWords word) d (m * W * s) (m * W * w) :=
  HasBudget.pi fun idx => h (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-! ### Weighted threshold and symmetric-function circuits -/

/-- Unweighted threshold gate implementing `t ≤ ∑ i, w i * (x i).toNat` via wire duplication. -/
def weightedGeGate {n : ℕ} (w : Fin n → ℕ) (t : ℕ) : Circuit signature n 1 :=
  Circuit.oneGate (σ := signature) (.threshold (∑ i, w i) t) (Unbounded.expandIndex w)

/-- `weightedGeGate w t` decides `t ≤ ∑ i, w i * (x i).toNat`. -/
@[local grind =] theorem eval_weightedGeGate {n : ℕ} (w : Fin n → ℕ) (t : ℕ)
    (x : BitString n) (o : Fin 1) :
    (weightedGeGate w t).eval interpretation x o =
      decide (t ≤ ∑ i : Fin n, w i * (x i).toNat) := by
  change Cslib.threshold (∑ i, w i) t (x ∘ Unbounded.expandIndex w) = _
  rw [threshold_apply, Unbounded.weight_comp_expandIndex]
  rfl

/-- `weightedGeGate w t` has budget `(1, 1, B)` whenever `∑ i, w i ≤ B`. -/
theorem HasBudget.weightedGeGate {n B : ℕ} (w : Fin n → ℕ) (t : ℕ) (h : ∑ i, w i ≤ B) :
    HasBudget (IteratedArithmetic.weightedGeGate w t) 1 1 B :=
  (HasBudget.oneGate (.threshold (∑ i, w i) t) (Unbounded.expandIndex w)).mono le_rfl le_rfl h

/-- Depth-3 circuit deciding `(∑ i, w i * (x i).toNat) = v`. -/
def weightedEqCircuit {n : ℕ} (w : Fin n → ℕ) (v : ℕ) : Circuit signature n 1 :=
  and2Gate (weightedGeGate w v) (notGate (weightedGeGate w (v + 1)))

/-- `weightedEqCircuit w v` decides `(∑ i, w i * (x i).toNat) = v`. -/
@[simp] theorem eval_weightedEqCircuit {n : ℕ} (w : Fin n → ℕ) (v : ℕ)
    (x : BitString n) (o : Fin 1) :
    (weightedEqCircuit w v).eval interpretation x o =
      decide ((∑ i : Fin n, w i * (x i).toNat) = v) := by
  grind [weightedEqCircuit]

/-- `weightedEqCircuit w v` has budget `(3, 4, 2 * B + 3)` whenever `∑ i, w i ≤ B`. -/
theorem HasBudget.weightedEqCircuit {n B : ℕ} (w : Fin n → ℕ) (v : ℕ) (h : ∑ i, w i ≤ B) :
    HasBudget (IteratedArithmetic.weightedEqCircuit w v) 3 4 (2 * B + 3) :=
  ((HasBudget.weightedGeGate w v h).and2Gate (HasBudget.weightedGeGate w (v + 1) h).notGate).mono
    (by omega) (by omega) (by omega)

/-- Depth-4 circuit computing `f (∑ i, w i * (x i).toNat)` for any `f : ℕ → Bool`. -/
def weightedSymCircuit {n : ℕ} (w : Fin n → ℕ) (f : ℕ → Bool) :
    Circuit signature n 1 :=
  orGate fun v : Fin ((∑ i, w i) + 1) =>
    if f v.val then weightedEqCircuit w v.val else constGate n false

/-- Any weighted bit sum is bounded above by the total weight `∑ i, w i`. -/
theorem weightedSum_le {n : ℕ} (w : Fin n → ℕ) (x : BitString n) :
    ∑ i : Fin n, w i * (x i).toNat ≤ ∑ i : Fin n, w i :=
  sum_le_sum fun i _ => by cases x i <;> simp

/-- `weightedSymCircuit w f` computes `f (∑ i, w i * (x i).toNat)`. -/
theorem eval_weightedSymCircuit {n : ℕ} (w : Fin n → ℕ) (f : ℕ → Bool)
    (x : BitString n) (o : Fin 1) :
    (weightedSymCircuit w f).eval interpretation x o =
      f (∑ i : Fin n, w i * (x i).toNat) := by
  rw [weightedSymCircuit, eval_orGate, Bool.eq_iff_iff, decide_eq_true_iff]
  set S := ∑ i : Fin n, w i * (x i).toNat with hS
  refine ⟨fun ⟨v, hv⟩ => ?_, fun h => ⟨⟨S, Nat.lt_succ_of_le (weightedSum_le w x)⟩, by simp [h, S]⟩⟩
  split_ifs at hv with hfv
  · rw [eval_weightedEqCircuit, decide_eq_true_eq, ← hS] at hv
    exact hv ▸ hfv
  · simp at hv

/-- `weightedSymCircuit w f` has budget `(4, 4 * B + 5, 2 * (B + 1) * (B + 2))` when
`∑ i, w i ≤ B`. -/
theorem HasBudget.weightedSymCircuit {n B : ℕ} (w : Fin n → ℕ) (f : ℕ → Bool)
    (h : ∑ i, w i ≤ B) :
    HasBudget (IteratedArithmetic.weightedSymCircuit w f) 4 (4 * B + 5)
      (2 * (B + 1) * (B + 2)) := by
  refine (HasBudget.orGate (d := 3) (s := 4) (w := 2 * B + 3) fun v => ?_).mono
    le_rfl (by nlinarith) (by nlinarith)
  split_ifs
  · exact HasBudget.weightedEqCircuit w v.val h
  · exact (HasBudget.constGate n false).mono (by omega) (by omega) (by omega)

end IteratedArithmetic

end Cslib.Circuits.Boolean.Threshold
