/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Order.KnasterTarskiMacNeilleCantorNormalFormAndGoodstein.CNF

import CslibFrontier.Foundations.Order.KnasterTarskiMacNeilleCantorNormalFormAndGoodstein.CantorNormalForm
import CslibFrontier.Foundations.Order.KnasterTarskiMacNeilleCantorNormalFormAndGoodstein.Internal.CNFOrder
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Nat.Find

/-!
# R. L. Goodstein's (1944) Unconditional Hereditary Base-Bump Termination Theorem

Unique canonical hereditary base-`b` representation (`HBaseTree`, `toHereditaryBase`), base-bump
ordinal invariance and strict `CNFOrdLt` descent under base-bump-minus-one, unconditional
termination with unique stopping time `∃! K` for every starting value `m : ℕ`, and quadratic growth
on `m = 4`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Order.KnasterTarskiAndGoodstein

open Internal

/-- Syntactic hereditary base tree: `hzero` represents `0` and `hadd e c r` represents
`c * b ^ (evalHBase b e) + evalHBase b r`. -/
inductive HBaseTree : Type
  | hzero : HBaseTree
  | hadd : HBaseTree → ℕ → HBaseTree → HBaseTree
  deriving Repr

/-- Computable exposed structural decidable equality on `HBaseTree`. -/
@[expose] def hBaseDecEq : (a b : HBaseTree) → Decidable (a = b)
  | .hzero, .hzero => isTrue rfl
  | .hzero, .hadd _ _ _ => isFalse (by intro h; cases h)
  | .hadd _ _ _, .hzero => isFalse (by intro h; cases h)
  | .hadd e₁ c₁ r₁, .hadd e₂ c₂ r₂ =>
    match hBaseDecEq e₁ e₂, decEq c₁ c₂, hBaseDecEq r₁ r₂ with
    | isTrue he, isTrue hc, isTrue hr => isTrue (by subst he; subst hc; subst hr; rfl)
    | isFalse he, _, _ => isFalse (by intro h; cases h; exact he rfl)
    | _, isFalse hc, _ => isFalse (by intro h; cases h; exact hc rfl)
    | _, _, isFalse hr => isFalse (by intro h; cases h; exact hr rfl)

instance instDecidableEqHBaseTree : DecidableEq HBaseTree :=
  hBaseDecEq

/-- Computable base-`b` evaluation of a hereditary base tree. -/
@[expose] def evalHBase (b : ℕ) : HBaseTree → ℕ
  | .hzero => 0
  | .hadd e c r => c * b ^ evalHBase b e + evalHBase b r

/-- Canonical Boolean hereditary base-`b` validity predicate (`2 ≤ b`, `1 ≤ c < b`, strictly
descending evaluated exponents, and recursively valid exponent subtrees). -/
@[expose] def isHereditaryBaseBool (b : ℕ) : HBaseTree → Bool
  | .hzero => decide (2 ≤ b)
  | .hadd e c .hzero => decide (2 ≤ b ∧ 1 ≤ c ∧ c < b) && isHereditaryBaseBool b e
  | .hadd e₁ c₁ (.hadd e₂ c₂ r) =>
    decide (2 ≤ b ∧ 1 ≤ c₁ ∧ c₁ < b ∧ evalHBase b e₂ < evalHBase b e₁) &&
      isHereditaryBaseBool b e₁ && isHereditaryBaseBool b (.hadd e₂ c₂ r)

/-- Canonical hereditary base-`b` normal-form predicate. -/
@[expose] def IsHereditaryBase (b : ℕ) (t : HBaseTree) : Prop :=
  isHereditaryBaseBool b t = true

private instance instDecidableIsHereditaryBase (b : ℕ) (t : HBaseTree) :
    Decidable (IsHereditaryBase b t) :=
  inferInstanceAs (Decidable (isHereditaryBaseBool b t = true))

/-- Computable expansion of `n : ℕ` into its unique canonical hereditary base-`b` tree (`2 ≤ b`). -/
@[expose] def toHereditaryBase (b n : ℕ) : HBaseTree :=
  if b < 2 then .hzero else go b n n
where
  /-- Fuel-bounded floor base-`b` logarithm helper for `toHereditaryBase`. -/
  logAux (b : ℕ) : ℕ → ℕ → ℕ
    | 0, _ => 0
    | k + 1, m => if m < b then 0 else 1 + logAux b k (m / b)
  /-- Fuel-bounded recursive hereditary base-`b` tree builder for `toHereditaryBase`. -/
  go (b : ℕ) : ℕ → ℕ → HBaseTree
    | 0, _ => .hzero
    | _ + 1, 0 => .hzero
    | k + 1, m + 1 =>
      let e := logAux b (m + 1) (m + 1)
      let p := b ^ e
      .hadd (go b k e) ((m + 1) / p) (go b k ((m + 1) % p))

private theorem natBaseLogAux_spec {b : ℕ} (hb : 2 ≤ b) :
    ∀ (k n : ℕ), 1 ≤ n → n ≤ k →
      b ^ toHereditaryBase.logAux b k n ≤ n ∧ n < b ^ (toHereditaryBase.logAux b k n + 1)
  | 0, _, hn, hnk => by omega
  | k + 1, n, hn, hnk => by
    dsimp only [toHereditaryBase.logAux]
    split_ifs with hlt
    · simp only [Nat.pow_zero, Nat.zero_add, Nat.pow_one]
      exact ⟨hn, hlt⟩
    · have hdiv_pos : 1 ≤ n / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hdiv_lt : n / b < n := Nat.div_lt_self (by omega) hb
      rcases natBaseLogAux_spec hb k (n / b) hdiv_pos (by omega) with ⟨hlo, hhi⟩
      set e' := toHereditaryBase.logAux b k (n / b)
      have hmod := Nat.div_add_mod n b
      have hrem := Nat.mod_lt n (by omega : 0 < b)
      refine ⟨?_, ?_⟩
      · have h1 : b * b ^ e' ≤ b * (n / b) := Nat.mul_le_mul_left b hlo
        rw [Nat.add_comm 1 e', Nat.pow_succ, Nat.mul_comm]
        omega
      · have h2 : b * (n / b + 1) ≤ b * b ^ (e' + 1) := Nat.mul_le_mul_left b hhi
        rw [Nat.mul_add, Nat.mul_one] at h2
        rw [Nat.add_comm 1 e', Nat.add_assoc, Nat.pow_succ b (e' + 1), Nat.mul_comm]
        omega

private theorem isHereditaryBase_hadd_iff (b : ℕ) (e : HBaseTree) (c : ℕ) (r : HBaseTree) :
    IsHereditaryBase b (.hadd e c r) ↔
      2 ≤ b ∧ 1 ≤ c ∧ c < b ∧ IsHereditaryBase b e ∧ IsHereditaryBase b r ∧
        ∀ e₂ c₂ r₂, r = .hadd e₂ c₂ r₂ → evalHBase b e₂ < evalHBase b e := by
  cases r with
  | hzero =>
    simp only [IsHereditaryBase, isHereditaryBaseBool, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨⟨hb, hc1, hcb⟩, he⟩ => ⟨hb, hc1, hcb, he, hb, fun _ _ _ h => by cases h⟩,
      fun ⟨hb, hc1, hcb, he, _, _⟩ => ⟨⟨hb, hc1, hcb⟩, he⟩⟩
  | hadd e₂ c₂ r₂ =>
    simp only [IsHereditaryBase, isHereditaryBaseBool, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨⟨⟨hb, hc1, hcb, hlt⟩, he⟩, hr⟩ =>
      ⟨hb, hc1, hcb, he, hr, fun _ _ _ h => by cases h; exact hlt⟩,
      fun ⟨hb, hc1, hcb, he, hr, hlt⟩ => ⟨⟨⟨hb, hc1, hcb, hlt e₂ c₂ r₂ rfl⟩, he⟩, hr⟩⟩

private theorem evalHBase_hadd_bounds {b : ℕ} (hb : 2 ≤ b) :
    ∀ {e : HBaseTree} {c : ℕ} {r : HBaseTree},
      IsHereditaryBase b (.hadd e c r) →
      evalHBase b r < b ^ evalHBase b e ∧
        b ^ evalHBase b e ≤ evalHBase b (.hadd e c r) ∧
        evalHBase b (.hadd e c r) < b ^ (evalHBase b e + 1)
  | e, c, r, ht => by
    rcases (isHereditaryBase_hadd_iff b e c r).mp ht with ⟨_, hc1, hcb, _, hr, hlt_fn⟩
    have hr_lt : evalHBase b r < b ^ evalHBase b e := by
      cases r with
      | hzero => exact Nat.pow_pos (by omega)
      | hadd e₂ c₂ r₂ =>
        exact lt_of_lt_of_le (evalHBase_hadd_bounds hb hr).right.right
          (Nat.pow_le_pow_right (by omega) (hlt_fn e₂ c₂ r₂ rfl))
    have hlo : b ^ evalHBase b e ≤ c * b ^ evalHBase b e := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (b ^ evalHBase b e) hc1
    have hhi : (c + 1) * b ^ evalHBase b e ≤ b ^ (evalHBase b e + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (b ^ evalHBase b e) b]
      exact Nat.mul_le_mul_right _ hcb
    rw [Nat.add_mul, Nat.one_mul] at hhi
    simp only [evalHBase]
    exact ⟨hr_lt, by omega, by omega⟩

private theorem evalHBase_hadd_pos {b : ℕ} (hb : 2 ≤ b) {e r : HBaseTree} {c : ℕ}
    (ht : IsHereditaryBase b (.hadd e c r)) : 0 < evalHBase b (.hadd e c r) :=
  lt_of_lt_of_le (Nat.pow_pos (by omega)) (evalHBase_hadd_bounds hb ht).right.left

private theorem evalHBase_hadd_lt_of_exp_lt {b : ℕ} (hb : 2 ≤ b)
    {e₁ r₁ e₂ r₂ : HBaseTree} {c₁ c₂ : ℕ}
    (ht₁ : IsHereditaryBase b (.hadd e₁ c₁ r₁)) (ht₂ : IsHereditaryBase b (.hadd e₂ c₂ r₂))
    (hlt : evalHBase b e₁ < evalHBase b e₂) :
    evalHBase b (.hadd e₁ c₁ r₁) < evalHBase b (.hadd e₂ c₂ r₂) :=
  lt_of_lt_of_le (evalHBase_hadd_bounds hb ht₁).right.right
    ((Nat.pow_le_pow_right (by omega) hlt).trans (evalHBase_hadd_bounds hb ht₂).right.left)

private theorem evalHBase_hadd_lt_of_coeff_lt {b : ℕ} (hb : 2 ≤ b)
    {e r₁ r₂ : HBaseTree} {c₁ c₂ : ℕ}
    (ht₁ : IsHereditaryBase b (.hadd e c₁ r₁)) (hlt : c₁ < c₂) :
    evalHBase b (.hadd e c₁ r₁) < evalHBase b (.hadd e c₂ r₂) := by
  have hr₁_lt := (evalHBase_hadd_bounds hb ht₁).left
  have hle : (c₁ + 1) * b ^ evalHBase b e ≤ c₂ * b ^ evalHBase b e :=
    Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at hle
  simp only [evalHBase]
  omega

private theorem toHereditaryBaseAux_spec {b : ℕ} (hb : 2 ≤ b) :
    ∀ (k n : ℕ), n ≤ k →
      IsHereditaryBase b (toHereditaryBase.go b k n) ∧
        evalHBase b (toHereditaryBase.go b k n) = n
  | 0, n, hnk => by
    have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨decide_eq_true hb, rfl⟩
  | _ + 1, 0, _ => ⟨decide_eq_true hb, rfl⟩
  | k + 1, n + 1, hnk => by
    rcases natBaseLogAux_spec hb (n + 1) (n + 1) (Nat.succ_pos n) le_rfl with ⟨hlo, hhi⟩
    set e := toHereditaryBase.logAux b (n + 1) (n + 1)
    set p := b ^ e
    have he_lt : e < n + 1 := lt_of_lt_of_le (Nat.lt_pow_self (by omega)) hlo
    have hp_pos : 0 < p := Nat.pow_pos (by omega)
    have hrem_lt : (n + 1) % p < p := Nat.mod_lt (n + 1) hp_pos
    rcases toHereditaryBaseAux_spec hb k e (by omega) with ⟨he_valid, he_eval⟩
    rcases toHereditaryBaseAux_spec hb k ((n + 1) % p) (by omega) with ⟨hr_valid, hr_eval⟩
    have hq_lo : 1 ≤ (n + 1) / p :=
      (Nat.le_div_iff_mul_le hp_pos).mpr (by simpa only [Nat.one_mul] using hlo)
    have hq_hi : (n + 1) / p < b :=
      (Nat.div_lt_iff_lt_mul hp_pos).mpr (by simpa only [Nat.pow_succ, Nat.mul_comm] using hhi)
    refine ⟨?_, ?_⟩
    · dsimp only [toHereditaryBase.go]
      refine (isHereditaryBase_hadd_iff b _ ((n + 1) / p) _).mpr
        ⟨hb, hq_lo, hq_hi, he_valid, hr_valid, fun e₂ c₂ r₂ hrem_eq => ?_⟩
      rw [he_eval]
      have hr_lo : b ^ evalHBase b e₂ ≤ (n + 1) % p := by
        rw [← hr_eval, hrem_eq]
        exact (evalHBase_hadd_bounds hb (hrem_eq ▸ hr_valid)).right.left
      by_contra hge
      have hpow_ge : b ^ e ≤ b ^ evalHBase b e₂ := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · dsimp only [toHereditaryBase.go, evalHBase]
      rw [he_eval, hr_eval, Nat.mul_comm ((n + 1) / p) p]
      exact Nat.div_add_mod (n + 1) p

private theorem hereditaryBase_unique {b : ℕ} (hb : 2 ≤ b) :
    ∀ (t₁ t₂ : HBaseTree),
      IsHereditaryBase b t₁ → IsHereditaryBase b t₂ →
      evalHBase b t₁ = evalHBase b t₂ → t₁ = t₂
  | .hzero, .hzero, _, _, _ => rfl
  | .hzero, .hadd _ _ _, _, ht₂, heq => by
    have := evalHBase_hadd_pos hb ht₂
    have hz : evalHBase b .hzero = 0 := rfl
    omega
  | .hadd _ _ _, .hzero, ht₁, _, heq => by
    have := evalHBase_hadd_pos hb ht₁
    have hz : evalHBase b .hzero = 0 := rfl
    omega
  | .hadd e₁ c₁ r₁, .hadd e₂ c₂ r₂, ht₁, ht₂, heq => by
    rcases (isHereditaryBase_hadd_iff b e₁ c₁ r₁).mp ht₁ with ⟨_, _, _, he₁, hr₁, _⟩
    rcases (isHereditaryBase_hadd_iff b e₂ c₂ r₂).mp ht₂ with ⟨_, _, _, he₂, hr₂, _⟩
    have hexp_eq : evalHBase b e₁ = evalHBase b e₂ := le_antisymm
      (not_lt.mp fun h => Nat.ne_of_lt (evalHBase_hadd_lt_of_exp_lt hb ht₂ ht₁ h) heq.symm)
      (not_lt.mp fun h => Nat.ne_of_lt (evalHBase_hadd_lt_of_exp_lt hb ht₁ ht₂ h) heq)
    have he_eq := hereditaryBase_unique hb e₁ e₂ he₁ he₂ hexp_eq
    subst he_eq
    have hc_eq : c₁ = c₂ := le_antisymm
      (not_lt.mp fun h => Nat.ne_of_lt (evalHBase_hadd_lt_of_coeff_lt hb ht₂ h) heq.symm)
      (not_lt.mp fun h => Nat.ne_of_lt (evalHBase_hadd_lt_of_coeff_lt hb ht₁ h) heq)
    subst hc_eq
    simp only [evalHBase] at heq
    rw [hereditaryBase_unique hb r₁ r₂ hr₁ hr₂ (by omega)]

/-- Correctness of `toHereditaryBase b n` (`2 ≤ b`): valid hereditary base-`b` tree evaluating to
`n`. -/
theorem toHereditaryBase_spec {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    IsHereditaryBase b (toHereditaryBase b n) ∧ evalHBase b (toHereditaryBase b n) = n := by
  have hnot_lt : ¬ (b < 2) := by omega
  simpa only [toHereditaryBase, hnot_lt, ↓reduceIte] using toHereditaryBaseAux_spec hb n n le_rfl

/-- Existence and uniqueness (`∃!`) of the canonical hereditary base-`b` representation
(`2 ≤ b`). -/
theorem existsUnique_hereditaryBase {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    ∃! t : HBaseTree, IsHereditaryBase b t ∧ evalHBase b t = n := by
  rcases toHereditaryBase_spec hb n with ⟨hvalid, heval⟩
  exact ⟨toHereditaryBase b n, ⟨hvalid, heval⟩, fun t ⟨ht_v, ht_e⟩ =>
    hereditaryBase_unique hb t (toHereditaryBase b n) ht_v hvalid (ht_e.trans heval.symm)⟩

/-- Computable hereditary base-change operator replacing base `b` by `c` throughout the
hereditary representation of `n`. -/
@[expose] def hereditaryBump (b c n : ℕ) : ℕ :=
  evalHBase c (toHereditaryBase b n)

/-- Computable ordinal tree translation mapping each hereditary base node `(e, c, r)` to
`ω ^ (hTreeToCNF e) · c + hTreeToCNF r`. -/
@[expose] def hTreeToCNF : HBaseTree → CNFOrd
  | .hzero => .zero
  | .hadd e c r => cnfAdd (cnfMul (omegaPow (hTreeToCNF e)) (cnfOfNat c)) (hTreeToCNF r)

/-- Computable ordinal valuation of `n : ℕ` in hereditary base `b` (`< ε_0`). -/
@[expose] def hereditaryToCNF (b n : ℕ) : CNFOrd :=
  hTreeToCNF (toHereditaryBase b n)

/-- Computable Goodstein sequence starting at `m` in base `2` (`k = 0`), bumping `k + 2 → k + 3`
and subtracting `1` while positive, and absorbing at `0`. -/
@[expose] def goodsteinSeq (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 =>
    match goodsteinSeq m k with
    | 0 => 0
    | v + 1 => hereditaryBump (k + 2) (k + 3) (v + 1) - 1

private theorem isCantorNormal_hTreeToCNF : ∀ t : HBaseTree, IsCantorNormal (hTreeToCNF t)
  | .hzero => rfl
  | .hadd e c r =>
    isCantorNormal_cnfAdd
      (isCantorNormal_cnfMul (a := omegaPow (hTreeToCNF e)) (isCantorNormal_hTreeToCNF e)
        (isCantorNormal_cnfOfNat c))
      (isCantorNormal_hTreeToCNF r)

private def prependPow : ℕ → CNFOrd → CNFOrd → CNFOrd
  | 0, _, acc => acc
  | k + 1, x, acc => .oadd x (prependPow k x acc)

private def cnfHeadLt (e : CNFOrd) : CNFOrd → Prop
  | .zero => True
  | .oadd d _ => cnfLt d e = true

private theorem cnfHeadLt_to_cnfHeadGe {e x : CNFOrd} (h : cnfHeadLt e x) : cnfHeadGe e x := by
  cases x with
  | zero => trivial
  | oadd _ _ => exact cnfLt_asymm h

private theorem cnfHeadLt_cnfAdd {e a b : CNFOrd} (ha : cnfHeadLt e a) (hb : cnfHeadLt e b) :
    cnfHeadLt e (cnfAdd a b) := by
  cases a <;> cases b <;> try exact ha
  · exact hb
  · simp only [cnfAdd]
    split_ifs <;> assumption

private theorem cnfHeadGe_prependPow {x acc : CNFOrd} (hacc : cnfHeadGe x acc) :
    ∀ k : ℕ, cnfHeadGe x (prependPow k x acc)
  | 0 => hacc
  | _ + 1 => cnfLt_irrefl x

private theorem cnfAdd_mul_cnfOfNat_eq_prependPow {x acc : CNFOrd} (hacc : cnfHeadGe x acc) :
    ∀ c : ℕ, cnfAdd (cnfMul (omegaPow x) (cnfOfNat c)) acc = prependPow c x acc
  | 0 => rfl
  | k + 1 => by
    rw [show cnfMul (omegaPow x) (cnfOfNat (k + 1)) =
        cnfAdd (.oadd x .zero) (cnfMul (omegaPow x) (cnfOfNat k)) by
          simp only [cnfOfNat, omegaPow, cnfMul, ↓reduceIte],
      cnfAdd_assoc, cnfAdd_mul_cnfOfNat_eq_prependPow hacc k,
      cnfAdd_oadd_of_headGe (cnfHeadGe_prependPow hacc k)]
    rfl

private theorem cnfHeadLt_mul_cnfOfNat {e d : CNFOrd} (hd : cnfLt d e = true) (c : ℕ) :
    cnfHeadLt e (cnfMul (omegaPow d) (cnfOfNat c)) := by
  have h := cnfAdd_mul_cnfOfNat_eq_prependPow (x := d) (acc := .zero) trivial c
  rw [cnfAdd_zero_right] at h
  rw [h]
  cases c with
  | zero => trivial
  | succ _ => exact hd

private theorem cnfLt_prependPow_of_lt (x R₁ R₂ : CNFOrd) (hR₁ : cnfHeadLt x R₁) :
    ∀ {c₁ c₂ : ℕ}, c₁ < c₂ → cnfLt (prependPow c₁ x R₁) (prependPow c₂ x R₂) = true
  | 0, _ + 1, _ => by
    cases R₁ with
    | zero => rfl
    | oadd _ _ => exact cnfLt_oadd_iff.mpr (Or.inl hR₁)
  | k₁ + 1, k₂ + 1, hlt =>
    cnfLt_oadd_iff.mpr
      (Or.inr ⟨rfl, cnfLt_prependPow_of_lt x R₁ R₂ hR₁ (Nat.lt_of_succ_lt_succ hlt)⟩)

private theorem cnfLt_prependPow_same (x R₁ R₂ : CNFOrd) (h : cnfLt R₁ R₂ = true) :
    ∀ c : ℕ, cnfLt (prependPow c x R₁) (prependPow c x R₂) = true
  | 0 => h
  | k + 1 => cnfLt_oadd_iff.mpr (Or.inr ⟨rfl, cnfLt_prependPow_same x R₁ R₂ h k⟩)

private def hTreeSize : HBaseTree → ℕ
  | .hzero => 0
  | .hadd e _ r => 1 + hTreeSize e + hTreeSize r

/-- Given strict monotonicity below size bound `B`, any valid node `.hadd e c r` with
`hTreeSize e + hTreeSize r < B` translates directly to `prependPow c (hTreeToCNF e) (hTreeToCNF r)`
with tail head strictly below `hTreeToCNF e`. -/
private theorem hTreeToCNF_prependPow_of_ih {b B : ℕ}
    (hih : ∀ u v : HBaseTree, IsHereditaryBase b u → IsHereditaryBase b v →
      hTreeSize u + hTreeSize v < B → evalHBase b u < evalHBase b v →
      cnfLt (hTreeToCNF u) (hTreeToCNF v) = true)
    {e r : HBaseTree} {c : ℕ} (ht : IsHereditaryBase b (.hadd e c r))
    (hsz : hTreeSize e + hTreeSize r < B) :
    cnfHeadLt (hTreeToCNF e) (hTreeToCNF r) ∧
      hTreeToCNF (.hadd e c r) = prependPow c (hTreeToCNF e) (hTreeToCNF r) := by
  rcases (isHereditaryBase_hadd_iff b e c r).mp ht with ⟨_, _, _, he, hr, hlt_r⟩
  have hhead : ∀ t : HBaseTree, IsHereditaryBase b t →
      (∀ d k s, t = .hadd d k s → evalHBase b d < evalHBase b e) →
      hTreeSize e + hTreeSize t < B → cnfHeadLt (hTreeToCNF e) (hTreeToCNF t) := by
    intro t ht_v ht_exp htsz
    induction t with
    | hzero => trivial
    | hadd et ct rt _ ihr =>
      rcases (isHereditaryBase_hadd_iff b et ct rt).mp ht_v with ⟨_, _, _, het, hrt, hrt_exp⟩
      have het_lt := ht_exp et ct rt rfl
      have het_cnf := hih et e het he (by simp only [hTreeSize] at htsz ⊢; omega) het_lt
      exact cnfHeadLt_cnfAdd (cnfHeadLt_mul_cnfOfNat het_cnf ct)
        (ihr hrt (fun d k s hd => lt_trans (hrt_exp d k s hd) het_lt)
          (by simp only [hTreeSize] at htsz ⊢; omega))
  have hlt := hhead r hr hlt_r hsz
  exact ⟨hlt, cnfAdd_mul_cnfOfNat_eq_prependPow (cnfHeadLt_to_cnfHeadGe hlt) c⟩

private theorem cnfLt_hTreeToCNF_of_eval_lt {b : ℕ} (hb : 2 ≤ b) :
    ∀ (t₁ t₂ : HBaseTree),
      IsHereditaryBase b t₁ → IsHereditaryBase b t₂ →
      evalHBase b t₁ < evalHBase b t₂ → cnfLt (hTreeToCNF t₁) (hTreeToCNF t₂) = true
  | .hzero, .hzero, _, _, hlt => absurd hlt (Nat.lt_irrefl 0)
  | .hadd _ _ _, .hzero, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | .hzero, .hadd e₂ c₂ r₂, _, ht₂, _ => by
    have hc₂ := ((isHereditaryBase_hadd_iff b e₂ c₂ r₂).mp ht₂).right.left
    have hrep₂ := (hTreeToCNF_prependPow_of_ih (b := b)
      (B := hTreeSize .hzero + hTreeSize (.hadd e₂ c₂ r₂))
      (fun u v hu hv _ huv => cnfLt_hTreeToCNF_of_eval_lt hb u v hu hv huv)
      ht₂ (by simp only [hTreeSize]; omega)).right
    obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le hc₂
    rw [Nat.add_comm 1 k₂] at hrep₂ ⊢
    rw [hrep₂]
    rfl
  | .hadd e₁ c₁ r₁, .hadd e₂ c₂ r₂, ht₁, ht₂, hlt => by
    rcases (isHereditaryBase_hadd_iff b e₁ c₁ r₁).mp ht₁ with ⟨_, hc₁, _, he₁, hr₁, _⟩
    rcases (isHereditaryBase_hadd_iff b e₂ c₂ r₂).mp ht₂ with ⟨_, hc₂, _, he₂, hr₂, _⟩
    have hih : ∀ u v : HBaseTree, IsHereditaryBase b u → IsHereditaryBase b v →
        hTreeSize u + hTreeSize v < hTreeSize (.hadd e₁ c₁ r₁) + hTreeSize (.hadd e₂ c₂ r₂) →
        evalHBase b u < evalHBase b v → cnfLt (hTreeToCNF u) (hTreeToCNF v) = true :=
      fun u v hu hv _ huv => cnfLt_hTreeToCNF_of_eval_lt hb u v hu hv huv
    rcases hTreeToCNF_prependPow_of_ih hih ht₁ (by simp only [hTreeSize]; omega) with ⟨hlt₁, hrep₁⟩
    rcases hTreeToCNF_prependPow_of_ih hih ht₂ (by simp only [hTreeSize]; omega) with ⟨_, hrep₂⟩
    rw [hrep₁, hrep₂]
    rcases Nat.lt_trichotomy (evalHBase b e₁) (evalHBase b e₂) with he_lt | he_eq | he_gt
    · have hce := cnfLt_hTreeToCNF_of_eval_lt hb e₁ e₂ he₁ he₂ he_lt
      obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hc₁
      obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le hc₂
      rw [Nat.add_comm 1 k₁, Nat.add_comm 1 k₂]
      exact cnfLt_oadd_iff.mpr (Or.inl hce)
    · have he_same := hereditaryBase_unique hb e₁ e₂ he₁ he₂ he_eq
      subst he_same
      rcases Nat.lt_trichotomy c₁ c₂ with hc_lt | rfl | hc_gt
      · exact cnfLt_prependPow_of_lt _ _ _ hlt₁ hc_lt
      · simp only [evalHBase] at hlt
        exact cnfLt_prependPow_same _ _ _
          (cnfLt_hTreeToCNF_of_eval_lt hb r₁ r₂ hr₁ hr₂ (by omega)) c₁
      · exact absurd hlt
          (Nat.not_lt.mpr (Nat.le_of_lt (evalHBase_hadd_lt_of_coeff_lt hb ht₂ hc_gt)))
    · exact absurd hlt
        (Nat.not_lt.mpr (Nat.le_of_lt (evalHBase_hadd_lt_of_exp_lt hb ht₂ ht₁ he_gt)))
termination_by t₁ t₂ => hTreeSize t₁ + hTreeSize t₂
decreasing_by
  all_goals
    simp only [hTreeSize] at *
    omega

private theorem cnfLt_hTreeToCNF_iff_eval_lt {b : ℕ} (hb : 2 ≤ b) (t₁ t₂ : HBaseTree)
    (ht₁ : IsHereditaryBase b t₁) (ht₂ : IsHereditaryBase b t₂) :
    cnfLt (hTreeToCNF t₁) (hTreeToCNF t₂) = true ↔ evalHBase b t₁ < evalHBase b t₂ := by
  refine ⟨fun h => ?_, cnfLt_hTreeToCNF_of_eval_lt hb t₁ t₂ ht₁ ht₂⟩
  rcases Nat.lt_trichotomy (evalHBase b t₁) (evalHBase b t₂) with hlt | heq | hgt
  · exact hlt
  · rw [hereditaryBase_unique hb t₁ t₂ ht₁ ht₂ heq, cnfLt_irrefl] at h
    cases h
  · rw [cnfLt_asymm (cnfLt_hTreeToCNF_of_eval_lt hb t₂ t₁ ht₂ ht₁ hgt)] at h
    cases h

private theorem evalHBase_mono_base {b c : ℕ} (hb : 2 ≤ b) (hbc : b ≤ c) :
    ∀ t : HBaseTree, evalHBase b t ≤ evalHBase c t
  | .hzero => le_rfl
  | .hadd e k r => by
    simp only [evalHBase]
    have hpow : b ^ evalHBase b e ≤ c ^ evalHBase c e :=
      (Nat.pow_le_pow_left hbc _).trans
        (Nat.pow_le_pow_right (by omega) (evalHBase_mono_base hb hbc e))
    exact Nat.add_le_add (Nat.mul_le_mul_left k hpow) (evalHBase_mono_base hb hbc r)

private theorem isHereditaryBase_mono_base {b c : ℕ} (hb : 2 ≤ b) (hbc : b ≤ c) :
    ∀ t : HBaseTree, IsHereditaryBase b t → IsHereditaryBase c t
  | .hzero, _ => decide_eq_true (hb.trans hbc)
  | .hadd e k r, ht => by
    rcases (isHereditaryBase_hadd_iff b e k r).mp ht with ⟨_, hk1, hkb, he, hr, hlt_r⟩
    have he_c := isHereditaryBase_mono_base hb hbc e he
    have hr_c := isHereditaryBase_mono_base hb hbc r hr
    refine (isHereditaryBase_hadd_iff c e k r).mpr
      ⟨hb.trans hbc, hk1, lt_of_lt_of_le hkb hbc, he_c, hr_c, fun e₂ c₂ r₂ hr_eq => ?_⟩
    have he₂_b := ((isHereditaryBase_hadd_iff b e₂ c₂ r₂).mp (hr_eq ▸ hr)).right.right.right.left
    have he₂_c := ((isHereditaryBase_hadd_iff c e₂ c₂ r₂).mp (hr_eq ▸ hr_c)).right.right.right.left
    exact (cnfLt_hTreeToCNF_iff_eval_lt (hb.trans hbc) e₂ e he₂_c he_c).mp
      (cnfLt_hTreeToCNF_of_eval_lt hb e₂ e he₂_b he (hlt_r e₂ c₂ r₂ hr_eq))

private theorem toHereditaryBase_eq_of_valid {b n : ℕ} (hb : 2 ≤ b) (t : HBaseTree)
    (ht : IsHereditaryBase b t) (heval : evalHBase b t = n) :
    toHereditaryBase b n = t := by
  rcases toHereditaryBase_spec hb n with ⟨hv, he⟩
  exact hereditaryBase_unique hb _ t hv ht (he.trans heval.symm)

/-- Every hereditary base-`b` ordinal valuation is in Cantor normal form. -/
theorem isCantorNormal_hereditaryToCNF (b n : ℕ) : IsCantorNormal (hereditaryToCNF b n) :=
  isCantorNormal_hTreeToCNF (toHereditaryBase b n)

/-- Strict monotonicity of the hereditary base-`b` ordinal valuation (`2 ≤ b`). -/
theorem hereditaryToCNF_strictMono {b : ℕ} (hb : 2 ≤ b) {m n : ℕ} (hmn : m < n) :
    cnfLt (hereditaryToCNF b m) (hereditaryToCNF b n) = true := by
  rcases toHereditaryBase_spec hb m with ⟨hvm, hem⟩
  rcases toHereditaryBase_spec hb n with ⟨hvn, hen⟩
  exact cnfLt_hTreeToCNF_of_eval_lt hb _ _ hvm hvn (hem.symm ▸ hen.symm ▸ hmn)

/-- Base bumping `b → c` (`2 ≤ b ≤ c`) does not decrease `n`. -/
theorem hereditaryBump_ge {b c : ℕ} (hb : 2 ≤ b) (hbc : b ≤ c) (n : ℕ) :
    n ≤ hereditaryBump b c n := by
  rcases toHereditaryBase_spec hb n with ⟨_, he_b⟩
  conv_lhs => rw [← he_b]
  exact evalHBase_mono_base hb hbc (toHereditaryBase b n)

/-- Base bumping `b → c` (`2 ≤ b ≤ c`) leaves the Cantor-normal-form ordinal valuation invariant. -/
theorem hereditaryToCNF_hereditaryBump {b c : ℕ} (hb : 2 ≤ b) (hbc : b ≤ c) (n : ℕ) :
    hereditaryToCNF c (hereditaryBump b c n) = hereditaryToCNF b n := by
  rcases toHereditaryBase_spec hb n with ⟨hv_b, _⟩
  exact congrArg hTreeToCNF (toHereditaryBase_eq_of_valid (hb.trans hbc) _
    (isHereditaryBase_mono_base hb hbc _ hv_b) rfl)

/-- Strict `CNFOrdLt` descent under one Goodstein base-bump-minus-one step (`2 ≤ b`, `1 ≤ n`). -/
theorem hereditaryToCNF_goodstein_step_lt {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    CNFOrdLt (hereditaryToCNF (b + 1) (hereditaryBump b (b + 1) n - 1))
      (hereditaryToCNF b n) := by
  have hle_bump := hereditaryBump_ge hb (by omega : b ≤ b + 1) n
  have hlt_cnf := hereditaryToCNF_strictMono (b := b + 1) (by omega)
    (show hereditaryBump b (b + 1) n - 1 < hereditaryBump b (b + 1) n by omega)
  rw [hereditaryToCNF_hereditaryBump hb (by omega) n] at hlt_cnf
  exact ⟨isCantorNormal_hereditaryToCNF (b + 1) _, isCantorNormal_hereditaryToCNF b n, hlt_cnf⟩

private theorem goodstein_reaches_zero_aux (m : ℕ) :
    ∀ (o : CNFOrd), Acc CNFOrdLt o →
      ∀ k : ℕ, hereditaryToCNF (k + 2) (goodsteinSeq m k) = o →
        ∃ j : ℕ, k ≤ j ∧ goodsteinSeq m j = 0 := by
  intro o hacc
  induction hacc with
  | intro o _ ih =>
    intro k hko
    cases hgk : goodsteinSeq m k with
    | zero => exact ⟨k, le_rfl, hgk⟩
    | succ v =>
      have hdesc : CNFOrdLt (hereditaryToCNF (k + 3) (goodsteinSeq m (k + 1))) o := by
        simp only [goodsteinSeq, hgk]
        rw [← hko, hgk]
        exact hereditaryToCNF_goodstein_step_lt (b := k + 2) (by omega) (Nat.succ_pos v)
      rcases ih _ hdesc (k + 1) rfl with ⟨j, hkj, hj0⟩
      exact ⟨j, by omega, hj0⟩

private theorem goodsteinSeq_zero_of_le {m K : ℕ} (hK : goodsteinSeq m K = 0) :
    ∀ {j : ℕ}, K ≤ j → goodsteinSeq m j = 0 := by
  intro j hKj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKj
  clear hKj
  induction d with
  | zero => exact hK
  | succ d ih =>
    rw [Nat.add_succ]
    dsimp only [goodsteinSeq]
    rw [ih]

/-- R. L. Goodstein's unconditional termination theorem with unique stopping time (1944, `∃!`). -/
theorem goodstein_terminates (m : ℕ) :
    ∃! K : ℕ, goodsteinSeq m K = 0 ∧ (∀ j : ℕ, j < K → 1 ≤ goodsteinSeq m j) ∧
      ∀ j : ℕ, K ≤ j → goodsteinSeq m j = 0 := by
  have hex : ∃ k : ℕ, goodsteinSeq m k = 0 := by
    rcases goodstein_reaches_zero_aux m (hereditaryToCNF 2 (goodsteinSeq m 0))
      (wellFounded_cnfOrdLt.apply _) 0 rfl with ⟨j, _, hj0⟩
    exact ⟨j, hj0⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun j hj => ?_,
    fun _ hj => goodsteinSeq_zero_of_le (Nat.find_spec hex) hj⟩, ?_⟩
  · have hne : goodsteinSeq m j ≠ 0 := Nat.find_min hex hj
    omega
  · rintro K' ⟨hK'0, hK'min, _⟩
    rcases Nat.lt_trichotomy K' (Nat.find hex) with hlt | heq | hgt
    · exact absurd hK'0 (Nat.find_min hex hlt)
    · exact heq
    · have hpos := hK'min (Nat.find hex) hgt
      have hz := Nat.find_spec hex
      omega

private theorem goodsteinSeq_succ_of_pos {m k n : ℕ} (h : goodsteinSeq m k = n) (hn : 1 ≤ n) :
    goodsteinSeq m (k + 1) = hereditaryBump (k + 2) (k + 3) n - 1 := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 v] at h ⊢
  simp only [goodsteinSeq, h]

private def hConst (c : ℕ) : HBaseTree :=
  .hadd .hzero c .hzero

/-- Canonical hereditary tree representing `2 * b ^ 2 + c₁ * b + r` (`0 ≤ c₁, r < b`, `3 ≤ b`). -/
private def hQuad (c₁ r : ℕ) : HBaseTree :=
  .hadd (hConst 2) 2
    (match c₁, r with
    | 0, 0 => .hzero
    | 0, r + 1 => hConst (r + 1)
    | c₁ + 1, 0 => .hadd (hConst 1) (c₁ + 1) .hzero
    | c₁ + 1, r + 1 => .hadd (hConst 1) (c₁ + 1) (hConst (r + 1)))

private theorem evalHBase_hQuad (b c₁ r : ℕ) :
    evalHBase b (hQuad c₁ r) = 2 * b ^ 2 + c₁ * b + r := by
  cases c₁ <;> cases r <;>
    simp only [hQuad, hConst, evalHBase, Nat.pow_zero, Nat.mul_one, Nat.pow_one,
      Nat.add_zero, Nat.zero_mul]
  omega

private theorem isHereditaryBase_hQuad {b c₁ r : ℕ} (hb : 3 ≤ b) (hc₁ : c₁ < b) (hr : r < b) :
    IsHereditaryBase b (hQuad c₁ r) := by
  cases c₁ <;> cases r <;>
    simp only [hQuad, hConst, IsHereditaryBase, isHereditaryBaseBool, evalHBase,
      Nat.pow_zero, Nat.mul_one, Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq] <;> omega

private theorem goodstein_four_quad_step {k c₁ r : ℕ} (hk : 1 ≤ k) (hc₁ : c₁ < k + 2)
    (hr : r < k + 2) (h : goodsteinSeq 4 k = 2 * (k + 2) ^ 2 + c₁ * (k + 2) + r) :
    goodsteinSeq 4 (k + 1) = 2 * (k + 3) ^ 2 + c₁ * (k + 3) + r - 1 := by
  have hpos : 1 ≤ 2 * (k + 2) ^ 2 + c₁ * (k + 2) + r := by
    have : 1 ≤ (k + 2) ^ 2 := Nat.one_le_pow 2 (k + 2) (by omega)
    omega
  rw [goodsteinSeq_succ_of_pos h hpos, hereditaryBump,
    toHereditaryBase_eq_of_valid (by omega) (hQuad c₁ r)
      (isHereditaryBase_hQuad (by omega) hc₁ hr) (evalHBase_hQuad (k + 2) c₁ r),
    evalHBase_hQuad (k + 3) c₁ r]

private theorem goodstein_four_quad_countdown {k₀ c₁ N : ℕ} (hk₀ : 1 ≤ k₀) (hc₁ : c₁ < k₀ + 2)
    (hN : N < k₀ + 2) (h0 : goodsteinSeq 4 k₀ = 2 * (k₀ + 2) ^ 2 + c₁ * (k₀ + 2) + N) :
    ∀ j ≤ N, goodsteinSeq 4 (k₀ + j) = 2 * (k₀ + j + 2) ^ 2 + c₁ * (k₀ + j + 2) + (N - j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa only [Nat.add_zero, Nat.sub_zero] using h0
  | succ i ih =>
    intro hi
    have hstep := goodstein_four_quad_step (k := k₀ + i) (c₁ := c₁) (r := N - i)
      (by omega) (by omega) (by omega) (ih (by omega))
    rw [show k₀ + (i + 1) = (k₀ + i) + 1 by omega, hstep,
      show k₀ + i + 3 = k₀ + (i + 1) + 2 by omega]
    omega

private theorem goodstein_four_phase1 :
    goodsteinSeq 4 1 = 26 ∧ goodsteinSeq 4 2 = 41 ∧ goodsteinSeq 4 3 = 60 := by
  have h1 : goodsteinSeq 4 1 = 26 := by decide
  have h2 : goodsteinSeq 4 2 = 41 := by
    rw [goodsteinSeq_succ_of_pos h1 (by decide)]
    decide
  have h3 : goodsteinSeq 4 3 = 60 := by
    rw [goodsteinSeq_succ_of_pos h2 (by decide)]
    decide
  exact ⟨h1, h2, h3⟩

private theorem goodstein_four_phase2 :
    ∀ j ≤ 5, goodsteinSeq 4 (4 + j) = 2 * (4 + j + 2) ^ 2 + 1 * (4 + j + 2) + (5 - j) :=
  goodstein_four_quad_countdown (k₀ := 4) (c₁ := 1) (N := 5) (by omega) (by omega) (by omega) <| by
    change goodsteinSeq 4 4 = 83
    rw [goodsteinSeq_succ_of_pos goodstein_four_phase1.right.right (by decide)]
    decide

private theorem goodstein_four_phase3 :
    ∀ j ≤ 11, goodsteinSeq 4 (10 + j) = 2 * (10 + j + 2) ^ 2 + 0 * (10 + j + 2) + (11 - j) :=
  goodstein_four_quad_countdown (k₀ := 10) (c₁ := 0) (N := 11) (by omega) (by omega) (by omega) <|
    goodstein_four_quad_step (k := 9) (c₁ := 1) (r := 0) (by omega) (by omega) (by omega)
      (goodstein_four_phase2 5 le_rfl)

/-- Quadratic growth lower bound `2 * (k + 2) ^ 2 ≤ goodsteinSeq 4 k` for `1 ≤ k ≤ 21`. -/
theorem goodsteinSeq_four_quad_lower (k : ℕ) (hk1 : 1 ≤ k) (hk21 : k ≤ 21) :
    2 * (k + 2) ^ 2 ≤ goodsteinSeq 4 k := by
  rcases goodstein_four_phase1 with ⟨hg4_1, hg4_2, hg4_3⟩
  by_cases hk3 : k ≤ 3
  · rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · rw [hg4_1]
      decide
    · rw [hg4_2]
      decide
    · rw [hg4_3]
      decide
  · by_cases hk9 : k ≤ 9
    · have hval := goodstein_four_phase2 (k - 4) (by omega)
      rw [show 4 + (k - 4) = k by omega] at hval
      rw [hval]
      omega
    · have hval := goodstein_four_phase3 (k - 10) (by omega)
      rw [show 10 + (k - 10) = k by omega] at hval
      rw [hval]
      omega

/-- Exact values `goodsteinSeq 4 21 = 1058` and `goodsteinSeq 4 22 = 1151`. -/
theorem goodsteinSeq_four_21_22 :
    goodsteinSeq 4 21 = 1058 ∧ goodsteinSeq 4 22 = 1151 := by
  have hg4_21 : goodsteinSeq 4 21 = 1058 := by
    have hraw := goodstein_four_phase3 11 le_rfl
    omega
  have hg4_22 : goodsteinSeq 4 22 = 1151 := by
    have hstep := goodstein_four_quad_step (k := 21) (c₁ := 0) (r := 0)
      (by omega) (by omega) (by omega) (goodstein_four_phase3 11 le_rfl)
    omega
  exact ⟨hg4_21, hg4_22⟩

end Cslib.Order.KnasterTarskiAndGoodstein
