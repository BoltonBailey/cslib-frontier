/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Foundations.Algebra.AperiodicMonoid
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Solvable
import Mathlib.Basic.Finite.Sum

/-!
# Solvable monoids and reset-wreath monoid families

Algebraic foundations for the Barrington–Thérien characterization of `AC⁰` and forward
solvable-monoid `ACC⁰` inclusion [BarringtonTherien1988]: local submonoids and solvable monoids
(maximal subgroups `H_e = Units (LocalMonoid e he)` at idempotents), non-vacuity separation
witnesses, and inductive reset-wreath extensions preserving finiteness, aperiodicity, and monoid
solvability.

## Main definitions

* `Cslib.BranchingPrograms.LocalMonoid`, `Cslib.BranchingPrograms.IsSolvableMonoid`: local
  submonoids at idempotents and solvable monoids.
* `Cslib.BranchingPrograms.FiniteAperiodicMonoid`, `Cslib.BranchingPrograms.FiniteSolvableMonoid`:
  bundled finite aperiodic and finite solvable monoids.
* `Cslib.BranchingPrograms.BoolAnd`, `Cslib.BranchingPrograms.ShiftReset`,
  `Cslib.BranchingPrograms.ResetWreath`, `Cslib.BranchingPrograms.AperiodicResetMonoid`,
  `Cslib.BranchingPrograms.SolvableResetMonoid`: inductive finite monoid constructions.

## Main results

* `Cslib.BranchingPrograms.isSolvable_of_injective_mulHom`,
  `Cslib.BranchingPrograms.isSolvableMonoid_of_isAperiodic`,
  `Cslib.BranchingPrograms.isSolvableMonoid_iff_isSolvable`,
  `Cslib.BranchingPrograms.isSolvableMonoid_prod`: closure and characterization of solvable
  monoids.
* `Cslib.BranchingPrograms.not_isAperiodic_zmod_two`,
  `Cslib.BranchingPrograms.not_isSolvableMonoid_perm_five`: non-vacuity separation witnesses.
* `Cslib.BranchingPrograms.ResetWreath.isAperiodic`,
  `Cslib.BranchingPrograms.ResetWreath.isSolvable`,
  `Cslib.BranchingPrograms.ResetWreath.eval_prod_embed_readReset`: preservation of aperiodicity
  and solvability under reset-wreath products and sequential evaluation of embedded-reset blocks.
* `Cslib.BranchingPrograms.isAperiodic_aperiodicResetMonoid`,
  `Cslib.BranchingPrograms.isSolvable_solvableResetMonoid`: aperiodicity and solvability of the
  iterated reset-wreath monoid families.

## References

* [D. A. Mix Barrington, D. Thérien, *Finite monoids and the fine structure of NC¹*,
  JACM 35(4):941–952, 1988][BarringtonTherien1988]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Function

/-! ### 1. Aperiodic and solvable monoids -/

/-- The local submonoid `e M e = {x : M | e * x = x ∧ x * e = x}` at an idempotent `e` of `M`,
which is a monoid with identity `e`. Its unit group `Units (LocalMonoid e he)` is the maximal
subgroup `H_e` of `M` containing `e`. -/
@[expose] def LocalMonoid {M : Type*} [Monoid M] (e : M) (_he : e * e = e) : Type _ :=
  {x : M // e * x = x ∧ x * e = x}

namespace LocalMonoid

variable {M : Type*} [Monoid M] {e : M} {he : e * e = e}

@[ext] theorem ext {x y : LocalMonoid e he} (h : x.val = y.val) : x = y :=
  Subtype.ext h

instance : Monoid (LocalMonoid e he) where
  one := ⟨e, he, he⟩
  mul x y := ⟨x.val * y.val, by rw [← mul_assoc, x.property.1],
    by rw [mul_assoc, y.property.2]⟩
  mul_assoc x y z := ext (mul_assoc x.val y.val z.val)
  one_mul x := ext x.property.1
  mul_one x := ext x.property.2

instance [Finite M] : Finite (LocalMonoid e he) :=
  Subtype.finite

@[simp] theorem val_one : (1 : LocalMonoid e he).val = e := rfl

@[simp] theorem val_mul (x y : LocalMonoid e he) : (x * y).val = x.val * y.val := rfl

theorem val_pow (x : LocalMonoid e he) (k : ℕ) : (x ^ k).val = e * x.val ^ k := by
  induction k with
  | zero => simp only [pow_zero, val_one, mul_one]
  | succ k ih => rw [pow_succ, val_mul, ih, pow_succ, mul_assoc]

/-- Push a `LocalMonoid` forward along a semigroup homomorphism `f : M →ₙ* N`. -/
private def map {N : Type*} [Monoid N] (f : M →ₙ* N) :
    LocalMonoid e he →* LocalMonoid (f e) (by rw [← map_mul, he]) where
  toFun x := ⟨f x.val, by rw [← map_mul, x.property.1], by rw [← map_mul, x.property.2]⟩
  map_one' := ext rfl
  map_mul' x y := ext (map_mul f x.val y.val)

end LocalMonoid

/-- A monoid `M` is *solvable* if every maximal subgroup `H_e = Units (LocalMonoid e he)` at every
idempotent `e : M` (`e * e = e`) is a solvable group (`Group.IsSolvable`)
[BarringtonTherien1988].
Equivalently, every group embedding into `M` as a subsemigroup is solvable. -/
@[expose] def IsSolvableMonoid (M : Type*) [Monoid M] : Prop :=
  ∀ (e : M) (he : e * e = e), Group.IsSolvable (Units (LocalMonoid e he))

/-- A bundled finite aperiodic monoid (in `Type 0`), used to index the Barrington–Thérien union
characterizing `AC⁰`. -/
structure FiniteAperiodicMonoid where
  /-- The underlying carrier type. -/
  Carrier : Type
  /-- The monoid structure on `Carrier`. -/
  [monoid : Monoid Carrier]
  /-- Finiteness of `Carrier`. -/
  [finite : Finite Carrier]
  /-- Aperiodicity of `Carrier`. -/
  aperiodic : IsAperiodicMonoid Carrier

attribute [instance] FiniteAperiodicMonoid.monoid FiniteAperiodicMonoid.finite

/-- A bundled finite solvable monoid (in `Type 0`), used to index the Barrington–Thérien union
containing `ACC⁰`. -/
structure FiniteSolvableMonoid where
  /-- The underlying carrier type. -/
  Carrier : Type
  /-- The monoid structure on `Carrier`. -/
  [monoid : Monoid Carrier]
  /-- Finiteness of `Carrier`. -/
  [finite : Finite Carrier]
  /-- Solvability of `Carrier`. -/
  solvable : IsSolvableMonoid Carrier

attribute [instance] FiniteSolvableMonoid.monoid FiniteSolvableMonoid.finite

/-- Every group embedding as a subsemigroup (`MulHom`) into a solvable monoid is solvable. -/
theorem isSolvable_of_injective_mulHom {G M : Type*} [Group G] [Monoid M]
    (hM : IsSolvableMonoid M) {φ : G →ₙ* M} (hφ : Injective φ) : Group.IsSolvable G := by
  have he : φ 1 * φ 1 = φ 1 := by rw [← map_mul, mul_one]
  have _ : Group.IsSolvable (Units (LocalMonoid (φ 1) he)) := hM (φ 1) he
  let toLoc : G →* LocalMonoid (φ 1) he :=
    { toFun := fun g => ⟨φ g, by rw [← map_mul, one_mul], by rw [← map_mul, mul_one]⟩
      map_one' := LocalMonoid.ext rfl
      map_mul' := fun a b => LocalMonoid.ext (map_mul φ a b) }
  exact Group.isSolvable_of_isSolvable_injective (f := toLoc.toHomUnits) fun a b hab =>
    hφ (congrArg (fun u : Units (LocalMonoid (φ 1) he) => u.val.val) hab)

/-- Every aperiodic monoid is solvable: all of its maximal subgroups are trivial. -/
theorem isSolvableMonoid_of_isAperiodic {M : Type*} [Monoid M]
    (hM : IsAperiodicMonoid M) : IsSolvableMonoid M := by
  intro e he
  have h1 : ∀ w : Units (LocalMonoid e he), w = 1 := fun w => by
    obtain ⟨t, ht⟩ := hM w.val.val
    have hpow : w ^ (t + 1) = w ^ t := Units.ext <| LocalMonoid.ext <| by
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        LocalMonoid.val_pow, LocalMonoid.val_pow, ht]
    rw [pow_succ] at hpow
    exact mul_left_cancel (hpow.trans (mul_one (w ^ t)).symm)
  have : Subsingleton (Units (LocalMonoid e he)) := ⟨fun u v => (h1 u).trans (h1 v).symm⟩
  infer_instance

/-- A group is a solvable monoid if and only if it is a solvable group. -/
theorem isSolvableMonoid_iff_isSolvable {G : Type*} [Group G] :
    IsSolvableMonoid G ↔ Group.IsSolvable G := by
  refine ⟨fun hG => isSolvable_of_injective_mulHom hG (φ := MulHom.id G) injective_id,
    fun hG e he => ?_⟩
  have he1 : e = 1 := mul_left_cancel (he.trans (mul_one e).symm)
  subst he1
  let toG : Units (LocalMonoid (1 : G) he) →* G :=
    { toFun := fun u => u.val.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact Group.isSolvable_of_isSolvable_injective (f := toG) fun u v huv =>
    Units.ext (LocalMonoid.ext huv)

/-- A direct product of two solvable monoids is solvable. -/
theorem isSolvableMonoid_prod {M N : Type*} [Monoid M] [Monoid N]
    (hM : IsSolvableMonoid M) (hN : IsSolvableMonoid N) : IsSolvableMonoid (M × N) := by
  intro e he
  have _ := hM e.1 (congrArg Prod.fst he)
  have _ := hN e.2 (congrArg Prod.snd he)
  let proj := (Units.map (LocalMonoid.map (he := he) ⟨Prod.fst, fun _ _ => rfl⟩)).prod
    (Units.map (LocalMonoid.map (he := he) ⟨Prod.snd, fun _ _ => rfl⟩))
  exact Group.isSolvable_of_isSolvable_injective (f := proj) fun u v huv =>
    Units.ext <| LocalMonoid.ext <| Prod.ext
      (congrArg (fun p => p.1.val.val) huv)
      (congrArg (fun p => p.2.val.val) huv)

/-- Non-vacuity separation witness: `Multiplicative (ZMod 2)` is solvable (it is abelian) but not
aperiodic (`1` has order `2`). -/
theorem not_isAperiodic_zmod_two : ¬ IsAperiodicMonoid (Multiplicative (ZMod 2)) := by
  intro h
  obtain ⟨t, ht⟩ := h (Multiplicative.ofAdd (1 : ZMod 2))
  have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) = 1 :=
    mul_left_cancel ((pow_succ _ t).symm.trans (ht.trans (mul_one _).symm))
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-- Non-vacuity separation witness: `Equiv.Perm (Fin 5)` is not a solvable monoid. -/
theorem not_isSolvableMonoid_perm_five : ¬ IsSolvableMonoid (Equiv.Perm (Fin 5)) :=
  fun h => Equiv.Perm.not_isSolvable_fin_5 (isSolvableMonoid_iff_isSolvable.1 h)

/-! ### 2. Reset-wreath extensions and inductive aperiodic / solvable monoids -/

/-- The 2-element aperiodic conjunction monoid `({true, false}, &&)` with identity `true`. -/
structure BoolAnd where
  /-- The underlying Boolean value (`true` is the identity, `false` is absorbing). -/
  val : Bool
  deriving DecidableEq

namespace BoolAnd

@[ext] theorem ext {a b : BoolAnd} (h : a.val = b.val) : a = b :=
  match a, b, h with | ⟨_⟩, ⟨_⟩, rfl => rfl

instance : Monoid BoolAnd where
  one := ⟨true⟩
  mul a b := ⟨a.val && b.val⟩
  mul_assoc a b c := ext (Bool.and_assoc a.val b.val c.val)
  one_mul a := ext (Bool.true_and a.val)
  mul_one a := ext (Bool.and_true a.val)

instance : Finite BoolAnd :=
  Finite.of_injective BoolAnd.val fun _ _ h => ext h

@[simp] theorem one_val : (1 : BoolAnd).val = true := rfl

@[simp] theorem mul_val (a b : BoolAnd) : (a * b).val = (a.val && b.val) := rfl

/-- `BoolAnd` is aperiodic (`m ^ 2 = m` for every `m`). -/
theorem isAperiodic : IsAperiodicMonoid BoolAnd := fun ⟨b⟩ => by
  refine ⟨1, ?_⟩
  rw [pow_succ, pow_one]
  cases b <;> rfl

/-- `BoolAnd` is a solvable monoid. -/
theorem isSolvable : IsSolvableMonoid BoolAnd :=
  isSolvableMonoid_of_isAperiodic isAperiodic

/-- A list product in `BoolAnd` has value `true` iff every element has value `true`. -/
theorem list_prod_val_eq_true (l : List BoolAnd) :
    l.prod.val = true ↔ ∀ a ∈ l, a.val = true := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [Bool.and_eq_true, ih]

end BoolAnd

/-- The monoid of shift-and-reset right-actions on a monoid `M`:
`shift m` maps `cur ↦ cur * m`, and `reset m` maps `cur ↦ m`. -/
inductive ShiftReset (M : Type*) where
  /-- Right-multiply the state by `m`. -/
  | shift (m : M)
  /-- Reset the state to the constant `m`. -/
  | reset (m : M)
  deriving DecidableEq

namespace ShiftReset

variable {M : Type*} [Monoid M]

/-- The right-action of `ShiftReset M` on `M`. -/
@[expose] def apply : ShiftReset M → M → M
  | .shift m, cur => cur * m
  | .reset m, _ => m

instance : Monoid (ShiftReset M) where
  one := .shift 1
  mul
    | .shift a, .shift b => .shift (a * b)
    | .shift _, .reset b => .reset b
    | .reset a, .shift b => .reset (a * b)
    | .reset _, .reset b => .reset b
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact congrArg ShiftReset.shift (mul_assoc _ _ _)
            | exact congrArg ShiftReset.reset (mul_assoc _ _ _)
  one_mul
    | .shift _ => congrArg shift (one_mul _)
    | .reset _ => rfl
  mul_one
    | .shift _ => congrArg shift (mul_one _)
    | .reset _ => congrArg reset (mul_one _)

instance [Finite M] : Finite (ShiftReset M) := by
  refine Finite.of_injective (f := fun s : ShiftReset M =>
      match s with | .shift m => Sum.inl m | .reset m => Sum.inr m) fun a b h => ?_
  cases a <;> cases b <;> cases h <;> rfl

@[simp] theorem apply_one (cur : M) : (1 : ShiftReset M).apply cur = cur :=
  mul_one cur

@[simp] theorem apply_mul (a b : ShiftReset M) (cur : M) :
    (a * b).apply cur = b.apply (a.apply cur) := by
  cases a <;> cases b <;> first | exact (mul_assoc _ _ _).symm | rfl

@[simp] theorem shift_pow (m : M) (k : ℕ) :
    (ShiftReset.shift m) ^ k = ShiftReset.shift (m ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    rfl
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    rfl

@[simp] theorem reset_pow_succ (m : M) (k : ℕ) :
    (ShiftReset.reset m) ^ (k + 1) = ShiftReset.reset m := by
  induction k with
  | zero => rw [pow_one]
  | succ k ih =>
    rw [pow_succ, ih]
    rfl

/-- `ShiftReset M` is solvable whenever `M` is solvable. -/
theorem isSolvable (hM : IsSolvableMonoid M) : IsSolvableMonoid (ShiftReset M) := by
  intro e he
  cases e with
  | reset m₀ =>
    have hval (x : LocalMonoid (ShiftReset.reset m₀) he) : x.val = .reset m₀ := by
      cases hxv : x.val <;> exact (hxv ▸ x.property.2).symm
    have : Subsingleton (Units (LocalMonoid (ShiftReset.reset m₀) he)) :=
      ⟨fun u v => Units.ext (LocalMonoid.ext ((hval u.val).trans (hval v.val).symm))⟩
    infer_instance
  | shift m₀ =>
    have hm₀ : m₀ * m₀ = m₀ := ShiftReset.shift.inj he
    have _ : Group.IsSolvable (Units (LocalMonoid m₀ hm₀)) := hM m₀ hm₀
    let toM : ShiftReset M → M
      | .shift m => m
      | .reset m => m
    have hshift (u : Units (LocalMonoid (ShiftReset.shift m₀) he)) :
        u.val.val = .shift (toM u.val.val) := by
      cases hu : u.val.val with
      | shift m => rfl
      | reset r =>
        have hmul : ShiftReset.reset r * u.inv.val = .shift m₀ :=
          hu ▸ congrArg Subtype.val u.val_inv
        cases hv : u.inv.val <;> rw [hv] at hmul <;> cases hmul
    let toLoc : Units (LocalMonoid (ShiftReset.shift m₀) he) →* LocalMonoid m₀ hm₀ :=
      { toFun := fun u =>
          ⟨toM u.val.val,
            ShiftReset.shift.inj (by
              have h := u.val.property.1
              rwa [hshift u] at h),
            ShiftReset.shift.inj (by
              have h := u.val.property.2
              rwa [hshift u] at h)⟩
        map_one' := LocalMonoid.ext rfl
        map_mul' := fun u v => LocalMonoid.ext <| congrArg toM <|
          show u.val.val * v.val.val = .shift (toM u.val.val * toM v.val.val) by
            rw [hshift u, hshift v]
            rfl }
    exact Group.isSolvable_of_isSolvable_injective (f := toLoc.toHomUnits) fun u v huv =>
      Units.ext <| LocalMonoid.ext <| by
        rw [hshift u, hshift v]
        exact congrArg ShiftReset.shift (congrArg (fun w => w.val.val) huv)

end ShiftReset

/-- The reset-wreath product `ResetWreath N M := (M → N) × ShiftReset M`, acting left-to-right on
`N × M` by `(acc, cur) ↦ (acc * g cur, s.apply cur)`. It preserves finiteness, aperiodicity, and
monoid solvability. -/
structure ResetWreath (N M : Type*) where
  /-- Outer accumulator update as a function of the current inner state `cur : M`. -/
  update : M → N
  /-- Inner state transition (`shift` or `reset`). -/
  trans : ShiftReset M

namespace ResetWreath

variable {N M : Type*} [Monoid N] [Monoid M]

omit [Monoid N] [Monoid M] in
@[ext] theorem ext {a b : ResetWreath N M} (h1 : a.update = b.update) (h2 : a.trans = b.trans) :
    a = b :=
  match a, b, h1, h2 with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

instance : Monoid (ResetWreath N M) where
  one := ⟨fun _ => 1, 1⟩
  mul a b := ⟨fun cur => a.update cur * b.update (a.trans.apply cur), a.trans * b.trans⟩
  mul_assoc a b c := ext (funext fun cur => by
    change (a.update cur * b.update (a.trans.apply cur)) *
      c.update ((a.trans * b.trans).apply cur) = _
    rw [ShiftReset.apply_mul, mul_assoc]
    rfl) (mul_assoc _ _ _)
  one_mul a := ext (funext fun cur => by
    change 1 * a.update ((1 : ShiftReset M).apply cur) = _
    rw [ShiftReset.apply_one, one_mul]) (one_mul _)
  mul_one a := ext (funext fun _ => mul_one _) (mul_one _)

instance [Finite N] [Finite M] : Finite (ResetWreath N M) :=
  Finite.of_injective (f := fun a : ResetWreath N M => (a.update, a.trans)) fun _ _ h =>
    ext (congrArg Prod.fst h) (congrArg Prod.snd h)

@[simp] theorem one_update (cur : M) : (1 : ResetWreath N M).update cur = 1 := rfl
@[simp] theorem one_trans : (1 : ResetWreath N M).trans = 1 := rfl
@[simp] theorem mul_update (a b : ResetWreath N M) (cur : M) :
    (a * b).update cur = a.update cur * b.update (a.trans.apply cur) := rfl
@[simp] theorem mul_trans (a b : ResetWreath N M) : (a * b).trans = a.trans * b.trans := rfl

@[simp] theorem pow_trans (a : ResetWreath N M) (k : ℕ) : (a ^ k).trans = a.trans ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, mul_trans, ih]

theorem pow_succ_update (a : ResetWreath N M) (k : ℕ) (cur : M) :
    (a ^ (k + 1)).update cur = (a ^ k).update cur * a.update ((a.trans ^ k).apply cur) := by
  rw [pow_succ, mul_update, pow_trans]

/-- If `(a.trans ^ j).apply cur = c` for all `j ≥ t₀`, then for all `r : ℕ`,
`(a ^ (t₀ + r)).update cur = (a ^ t₀).update cur * (a.update c) ^ r`. -/
private theorem pow_add_update_eq_of_const (a : ResetWreath N M) {t₀ : ℕ} {cur c : M}
    (hconst : ∀ j, t₀ ≤ j → (a.trans ^ j).apply cur = c) :
    ∀ r : ℕ, (a ^ (t₀ + r)).update cur = (a ^ t₀).update cur * a.update c ^ r := by
  intro r
  induction r with
  | zero => rw [add_zero, pow_zero, mul_one]
  | succ r ih =>
    rw [← add_assoc, pow_succ_update, ih, hconst (t₀ + r) (Nat.le_add_right t₀ r),
      pow_succ, mul_assoc]

/-- Shared stabilization helper for `ResetWreath.isAperiodic` once `a.trans ^ j` stabilizes. -/
private theorem isAperiodic_of_trans_const [Finite M] (hN : IsAperiodicMonoid N)
    (a : ResetWreath N M) {t₀ : ℕ} (c : M → M)
    (hconst : ∀ cur j, t₀ ≤ j → (a.trans ^ j).apply cur = c cur)
    (htrans : ∀ j, t₀ ≤ j → a.trans ^ (j + 1) = a.trans ^ j) :
    ∃ t : ℕ, a ^ (t + 1) = a ^ t := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  choose tN htN using fun cur : M => hN (a.update (c cur))
  let T : ℕ := Finset.univ.sup tN
  refine ⟨t₀ + T, ext (funext fun cur => ?_) ?_⟩
  · have hT : tN cur ≤ T := Finset.le_sup (f := tN) (Finset.mem_univ cur)
    rw [show t₀ + T + 1 = t₀ + (T + 1) by omega,
      pow_add_update_eq_of_const a (hconst cur) (T + 1),
      pow_add_update_eq_of_const a (hconst cur) T,
      pow_eq_of_pow_succ_eq (htN cur) (T + 1) (by omega),
      pow_eq_of_pow_succ_eq (htN cur) T hT]
  · rw [pow_trans, pow_trans, htrans (t₀ + T) (Nat.le_add_right t₀ T)]

/-- `ResetWreath N M` is aperiodic whenever `N` and `M` are finite aperiodic monoids. -/
theorem isAperiodic [Finite M] (hN : IsAperiodicMonoid N) (hM : IsAperiodicMonoid M) :
    IsAperiodicMonoid (ResetWreath N M) := by
  intro a
  cases hs : a.trans with
  | reset m₀ =>
    refine isAperiodic_of_trans_const hN a (t₀ := 1) (fun _ => m₀) (fun _ j hj => ?_)
      (fun j hj => ?_)
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [hs, ShiftReset.reset_pow_succ]
      rfl
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [hs, ShiftReset.reset_pow_succ, ShiftReset.reset_pow_succ]
  | shift m =>
    obtain ⟨tM, htM⟩ := hM m
    refine isAperiodic_of_trans_const hN a (t₀ := tM) (fun cur => cur * m ^ tM) (fun cur j hj => ?_)
      (fun j hj => ?_)
    · rw [hs, ShiftReset.shift_pow, ShiftReset.apply, pow_eq_of_pow_succ_eq htM j hj]
    · rw [hs, ShiftReset.shift_pow, ShiftReset.shift_pow,
        pow_eq_of_pow_succ_eq htM (j + 1) (by omega), pow_eq_of_pow_succ_eq htM j hj]

/-- Finite Pi product of solvable groups is solvable. -/
private theorem isSolvable_pi_of_finite {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, Group (G i)] [hG : ∀ i, Group.IsSolvable (G i)] : Group.IsSolvable (∀ i, G i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose d hd using fun i => (Group.isSolvable_def (G i)).1 (hG i)
  let K : ℕ := Finset.univ.sup d
  refine (Group.isSolvable_def _).2 ⟨K, le_bot_iff.1 fun f hf => Subgroup.mem_bot.2 (funext fun i =>
    Subgroup.mem_bot.1 ?_)⟩
  have hmem : f i ∈ Subgroup.derivedSeries (G i) K :=
    Subgroup.map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom G i) K ⟨f, hf, rfl⟩
  exact hd i ▸ Subgroup.derivedSeries_antitone (G i)
    (Finset.le_sup (f := d) (Finset.mem_univ i)) hmem

/-- `ResetWreath N M` is solvable whenever `N` and `M` are finite solvable monoids. -/
theorem isSolvable [Finite M] (hN : IsSolvableMonoid N) (hM : IsSolvableMonoid M) :
    IsSolvableMonoid (ResetWreath N M) := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  intro e he
  have hs₀ : e.trans * e.trans = e.trans := congrArg ResetWreath.trans he
  have _ := ShiftReset.isSolvable hM e.trans hs₀
  let π : Units (LocalMonoid e he) →* Units (LocalMonoid e.trans hs₀) :=
    Units.map (LocalMonoid.map (he := he) ⟨ResetWreath.trans, fun _ _ => rfl⟩)
  let Fix := {y : M // e.trans.apply y = y}
  have hg₀_idem (y : Fix) : e.update y.val * e.update y.val = e.update y.val := by
    simpa [mul_update, y.property] using congrFun (congrArg ResetWreath.update he) y.val
  have _ (y : Fix) := hN (e.update y.val) (hg₀_idem y)
  have _ : Group.IsSolvable (∀ y : Fix, Units (LocalMonoid (e.update y.val) (hg₀_idem y))) :=
    isSolvable_pi_of_finite
  have htr (u : π.ker) : u.val.val.val.trans = e.trans :=
    congrArg (fun w : Units (LocalMonoid e.trans hs₀) => w.val.val) u.property
  let toLoc (y : Fix) : π.ker →* LocalMonoid (e.update y.val) (hg₀_idem y) :=
    { toFun := fun u =>
        ⟨u.val.val.val.update y.val,
          by simpa [mul_update, y.property] using
            congrFun (congrArg ResetWreath.update u.val.val.property.1) y.val,
          by simpa [mul_update, htr u, y.property] using
            congrFun (congrArg ResetWreath.update u.val.val.property.2) y.val⟩
      map_one' := LocalMonoid.ext rfl
      map_mul' := fun u v => LocalMonoid.ext <| by
        change (u.val.val.val * v.val.val.val).update y.val =
          u.val.val.val.update y.val * v.val.val.val.update y.val
        rw [mul_update, htr u, y.property] }
  have hψ_inj : Injective (MonoidHom.pi fun y => (toLoc y).toHomUnits) := fun u v huv =>
    Subtype.ext <| Units.ext <| LocalMonoid.ext <| ResetWreath.ext (funext fun cur => by
      let y : Fix := ⟨e.trans.apply cur, by rw [← ShiftReset.apply_mul, hs₀]⟩
      have hy_eq : u.val.val.val.update y.val = v.val.val.val.update y.val :=
        congrArg (fun w => w.val.val) (congrFun huv y)
      have hu := congrFun (congrArg ResetWreath.update u.val.val.property.1) cur
      have hv := congrFun (congrArg ResetWreath.update v.val.val.property.1) cur
      rw [mul_update] at hu hv
      rw [← hu, ← hv, hy_eq])
      ((htr u).trans (htr v).symm)
  have _ : Group.IsSolvable π.ker := Group.isSolvable_of_isSolvable_injective hψ_inj
  exact Group.isSolvable_of_ker_le_range π.ker.subtype π (by rw [Subgroup.range_subtype])

/-- Embed `M` into `ResetWreath N M` as pure inner shifts leaving the outer accumulator fixed. -/
@[expose] def embed : M →* ResetWreath N M where
  toFun m := ⟨fun _ => 1, .shift m⟩
  map_one' := rfl
  map_mul' _ _ := ext (funext fun _ => (one_mul 1).symm) rfl

/-- `embed` is injective. -/
theorem embed_injective : Injective (embed (N := N) (M := M)) := fun _ _ h =>
  ShiftReset.shift.inj (congrArg ResetWreath.trans h)

/-- Read the inner state `cur : M` into the outer accumulator via `f : M → N`, then reset the
inner state back to `1`. -/
@[expose] def readReset (f : M → N) : ResetWreath N M :=
  ⟨f, .reset 1⟩

/-- Evaluating a list of `(P_j.map embed) * const (readReset f_j)` gadgets accumulates the ordered
product of `f_j (P_j.eval x)` at `cur = 1` while keeping the inner state reset to `1`. -/
theorem eval_prod_embed_readReset {n : ℕ} (i₀ : Fin n)
    (items : List (MonoidProgram (Fin n) Bool M × (M → N))) (x : Fin n → Bool) :
    let prog : MonoidProgram (Fin n) Bool (ResetWreath N M) :=
      (items.map fun p => p.1.map embed * FreeMonoid.of (Instruction.const i₀ (readReset p.2))).prod
    (prog.eval x).update 1 = (items.map fun p => p.2 (p.1.eval x)).prod ∧
      (prog.eval x).trans.apply 1 = 1 := by
  induction items with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨ih_u, ih_t⟩ := ih
    simp only [List.map_cons, List.prod_cons, MonoidProgram.eval_mul, MonoidProgram.eval_map,
      MonoidProgram.eval_of, Instruction.eval_const]
    have hstep_u : ((embed (N := N) (hd.1.eval x)) * readReset hd.2).update 1 =
        hd.2 (hd.1.eval x) := by
      simp [embed, readReset, ShiftReset.apply]
    have hstep_t : ((embed (N := N) (hd.1.eval x)) * readReset hd.2).trans.apply 1 = 1 := rfl
    exact ⟨by rw [mul_update, hstep_u, hstep_t, ih_u],
      by rw [mul_trans, ShiftReset.apply_mul, hstep_t, ih_t]⟩

end ResetWreath

/-- The inductive finite aperiodic monoid `AperiodicResetMonoid d` for simulating depth-`d` `AC⁰`
circuits via sequential child evaluation with resets [BarringtonTherien1988]. -/
@[expose] def AperiodicResetMonoid : ℕ → Type
  | 0 => BoolAnd
  | d + 1 => ResetWreath BoolAnd (AperiodicResetMonoid d)

instance instMonoidAperiodicResetMonoid : (d : ℕ) → Monoid (AperiodicResetMonoid d)
  | 0 => inferInstanceAs (Monoid BoolAnd)
  | d + 1 =>
    let _ := instMonoidAperiodicResetMonoid d
    inferInstanceAs (Monoid (ResetWreath BoolAnd (AperiodicResetMonoid d)))

instance instFiniteAperiodicResetMonoid : (d : ℕ) → Finite (AperiodicResetMonoid d)
  | 0 => inferInstanceAs (Finite BoolAnd)
  | d + 1 =>
    let _ := instFiniteAperiodicResetMonoid d
    inferInstanceAs (Finite (ResetWreath BoolAnd (AperiodicResetMonoid d)))

/-- Every `AperiodicResetMonoid d` is aperiodic. -/
theorem isAperiodic_aperiodicResetMonoid : (d : ℕ) → IsAperiodicMonoid (AperiodicResetMonoid d)
  | 0 => BoolAnd.isAperiodic
  | d + 1 =>
    ResetWreath.isAperiodic BoolAnd.isAperiodic (isAperiodic_aperiodicResetMonoid d)

/-- The inductive finite solvable monoid `SolvableResetMonoid q d` for simulating depth-`d`
`AC⁰[q]` circuits via sequential child evaluation with `BoolAnd × ZMod (max q 1)` accumulators. -/
@[expose] def SolvableResetMonoid (q : ℕ) : ℕ → Type
  | 0 => BoolAnd
  | d + 1 => ResetWreath (BoolAnd × Multiplicative (ZMod (max q 1))) (SolvableResetMonoid q d)

instance instMonoidSolvableResetMonoid (q : ℕ) : (d : ℕ) → Monoid (SolvableResetMonoid q d)
  | 0 => inferInstanceAs (Monoid BoolAnd)
  | d + 1 =>
    let _ := instMonoidSolvableResetMonoid q d
    inferInstanceAs (Monoid (ResetWreath (BoolAnd × Multiplicative (ZMod (max q 1)))
      (SolvableResetMonoid q d)))

instance instFiniteSolvableResetMonoid (q : ℕ) : (d : ℕ) → Finite (SolvableResetMonoid q d)
  | 0 => inferInstanceAs (Finite BoolAnd)
  | d + 1 =>
    let _ := instFiniteSolvableResetMonoid q d
    have : NeZero (max q 1) := ⟨by omega⟩
    have : Finite (Multiplicative (ZMod (max q 1))) := inferInstanceAs (Finite (ZMod (max q 1)))
    inferInstanceAs (Finite (ResetWreath (BoolAnd × Multiplicative (ZMod (max q 1)))
      (SolvableResetMonoid q d)))

/-- Every `SolvableResetMonoid q d` is a solvable monoid. -/
theorem isSolvable_solvableResetMonoid (q : ℕ) :
    (d : ℕ) → IsSolvableMonoid (SolvableResetMonoid q d)
  | 0 => BoolAnd.isSolvable
  | d + 1 =>
    have hZ : IsSolvableMonoid (Multiplicative (ZMod (max q 1))) :=
      isSolvableMonoid_iff_isSolvable.2 inferInstance
    ResetWreath.isSolvable (isSolvableMonoid_prod BoolAnd.isSolvable hZ)
      (isSolvable_solvableResetMonoid q d)

end Cslib.BranchingPrograms
