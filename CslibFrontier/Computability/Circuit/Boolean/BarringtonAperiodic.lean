/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.PolyLength
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Foundations.Algebra.AperiodicMonoid
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Solvable
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Computability.Circuit.Boolean.ACC0
import CslibFrontier.Computability.Circuit.Boolean.Majority
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Barrington–Thérien characterization of `AC⁰` and solvable-monoid `ACC⁰` inclusion

This module formalizes the **Barrington–Thérien (1988)** algebraic characterization of nonuniform
`AC⁰` by finite aperiodic (group-free) monoids, together with the forward finite solvable-monoid
inclusion `ACC⁰ ⊆ ⋃_{M solvable} PolyLength Bool M` (only the `⊆` direction of the solvable-monoid
/ `ACC⁰` characterization is proved here; the converse `PolyLength Bool M ⊆ ACC⁰` for finite
solvable monoids `M` remains open) and the resulting unconditional lower bounds against all finite
aperiodic monoid programs [BarringtonTherien1988]:

1. **Aperiodic and solvable finite monoids** (`IsAperiodicMonoid`, `LocalMonoid`,
   `IsSolvableMonoid`):
   a monoid `M` is *aperiodic* when every element's powers eventually stabilize
   (`∀ m : M, ∃ t, m ^ (t + 1) = m ^ t`), and *solvable* when every maximal subgroup
   `H_e = Units (LocalMonoid e he)` at an idempotent `e * e = e` is a solvable group
   (`Group.IsSolvable`). Every aperiodic monoid is solvable (`isSolvableMonoid_of_isAperiodic`),
   a group is a solvable monoid iff it is a solvable group (`isSolvableMonoid_iff_isSolvable`), and
   every group embedding as a subsemigroup into a solvable monoid is solvable
   (`isSolvable_of_injective_mulHom`). Non-vacuity witnesses separate the classes:
   `Multiplicative (ZMod 2)` is solvable but not aperiodic (`not_isAperiodic_zmod_two`), and
   `Equiv.Perm (Fin 5)` is not a solvable monoid (`not_isSolvableMonoid_perm_five`).
2. **Reset-wreath extensions** (`BoolAnd`, `ShiftReset`, `ResetWreath`, `AperiodicResetMonoid`,
   `SolvableResetMonoid`):
   the wreath product `ResetWreath N M := (M → N) × ShiftReset M` preserves finiteness,
   aperiodicity (`ResetWreath.isAperiodic`), and monoid solvability (`ResetWreath.isSolvable`).
   Iterating `ResetWreath BoolAnd` builds the finite aperiodic monoid family
   `AperiodicResetMonoid d`, and iterating `ResetWreath (BoolAnd × Multiplicative (ZMod (max q 1)))`
   builds the finite solvable monoid family `SolvableResetMonoid q d`.
3. **Elementary finite semigroup structure** (`green_left_eq_of_ideal_eq_and_dvd`,
   `green_right_eq_of_ideal_eq_and_dvd`, `hClass_subsingleton_of_isAperiodic`):
   in any finite monoid, equal two-sided ideals plus one-sided divisibility force equal one-sided
   ideals; in any finite aperiodic monoid, Green's `H`-classes are singletons.
4. **Forward Barrington–Thérien (`PolyLength Bool M ⊆ AC0`)**
   (`exists_ac0_circuit_of_aperiodic_monoidProgram`, `polyLength_aperiodic_subset_AC0`):
   ideal-stratified prefix contraction compiles any length-`L` program over a finite aperiodic
   monoid `M` into an unbounded fan-in Boolean circuit of depth at most `6 * Nat.card M` and
   size at most `5 * (Nat.card M + 1) ^ 3 * (L + 1) ^ 3`, without Krohn–Rhodes decomposition.
5. **Converse Barrington–Thérien, `AC⁰[q]`/`ACC⁰` inclusion, and unconditional separations**:
   compiling depth-`≤ d` circuits with wire deduplication (and modulo-`q` multiplicity reduction
   for `MOD_q` gates) yields `exists_aperiodic_monoidProgram_of_ac0_circuit`, the exact equality
   `AC0_eq_iUnion_polyLength_aperiodic` (`AC0 = ⋃ M aperiodic, PolyLength Bool M`), the forward
   solvable-monoid inclusions `exists_solvableMonoid_polyLength_of_mem_AC0Mod`,
   `exists_solvableMonoid_polyLength_of_mem_ACC0`, and `ACC0_subset_iUnion_polyLength_solvable`
   (only the `⊆` direction of the solvable-monoid / `ACC⁰` characterization is proved here; the
   converse `PolyLength Bool M ⊆ ACC⁰` remains open), and the unconditional lower bounds
   `parity_notMem_polyLength_of_isAperiodic`, `majority_notMem_polyLength_of_isAperiodic`, and
   `exists_mem_P_notMem_polyLength_of_isAperiodic`.

## Main definitions

* `Cslib.BranchingPrograms.LocalMonoid`,
  `Cslib.BranchingPrograms.IsSolvableMonoid`: local submonoids and solvable monoids (reusing
  `Cslib.IsAperiodicMonoid` from `CslibFrontier.Foundations.Algebra.AperiodicMonoid`).
* `Cslib.BranchingPrograms.BoolAnd`, `Cslib.BranchingPrograms.ShiftReset`,
  `Cslib.BranchingPrograms.ResetWreath`, `Cslib.BranchingPrograms.AperiodicResetMonoid`,
  `Cslib.BranchingPrograms.SolvableResetMonoid`: inductive finite monoid constructions.

## Main results

* `Cslib.BranchingPrograms.green_left_eq_of_ideal_eq_and_dvd`,
  `Cslib.BranchingPrograms.green_right_eq_of_ideal_eq_and_dvd`,
  `Cslib.BranchingPrograms.hClass_subsingleton_of_isAperiodic`: Green's ideal lemmas and trivial
  `H`-classes for finite aperiodic monoids.
* `Cslib.Circuits.Boolean.exists_ac0_circuit_of_aperiodic_monoidProgram`,
  `Cslib.Circuits.Boolean.polyLength_aperiodic_subset_AC0`: `PolyLength Bool M ⊆ AC0` for every
  finite aperiodic monoid `M`.
* `Cslib.Circuits.Boolean.exists_aperiodic_monoidProgram_of_ac0_circuit`,
  `Cslib.Circuits.Boolean.mem_AC0_iff_exists_aperiodic_monoid`,
  `Cslib.Circuits.Boolean.AC0_eq_iUnion_polyLength_aperiodic`: exact Barrington–Thérien
  characterization `AC⁰ = ⋃_{M aperiodic} PolyLength Bool M`.
* `Cslib.Circuits.Boolean.exists_solvable_monoidProgram_of_ac0Mod_circuit`,
  `Cslib.Circuits.Boolean.exists_solvableMonoid_polyLength_of_mem_AC0Mod`,
  `Cslib.Circuits.Boolean.exists_solvableMonoid_polyLength_of_mem_ACC0`,
  `Cslib.Circuits.Boolean.ACC0_subset_iUnion_polyLength_solvable`: forward solvable-monoid
  inclusion for `AC⁰[q]` and `ACC⁰` (converse `PolyLength Bool M ⊆ ACC⁰` remains open).
* `Cslib.Circuits.Boolean.parity_notMem_polyLength_of_isAperiodic`,
  `Cslib.Circuits.Boolean.majority_notMem_polyLength_of_isAperiodic`,
  `Cslib.Circuits.Boolean.exists_mem_P_notMem_polyLength_of_isAperiodic`: unconditional lower
  bounds against all finite aperiodic monoid programs.

## References

* [D. A. Mix Barrington, D. Thérien, *Finite monoids and the fine structure of NC¹*,
  JACM 35(4):941–952, 1988][BarringtonTherien1988]
* [M. Furst, J. B. Saxe, M. Sipser, *Parity, circuits, and the polynomial-time hierarchy*,
  Math. Systems Theory 17(1):13–27, 1984][FurstSaxeSipser1984]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*, STOC 1986,
  pp. 6–20][Hastad1986]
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
  mul x y := ⟨x.val * y.val, by rw [← mul_assoc, x.property.left],
    by rw [mul_assoc, y.property.right]⟩
  mul_assoc x y z := ext (mul_assoc x.val y.val z.val)
  one_mul x := ext x.property.left
  mul_one x := ext x.property.right

instance [Finite M] : Finite (LocalMonoid e he) :=
  Subtype.finite

@[simp] theorem val_one : (1 : LocalMonoid e he).val = e := rfl

@[simp] theorem val_mul (x y : LocalMonoid e he) : (x * y).val = x.val * y.val := rfl

theorem val_pow (x : LocalMonoid e he) (k : ℕ) : (x ^ k).val = e * x.val ^ k := by
  induction k with
  | zero => simp only [pow_zero, val_one, mul_one]
  | succ k ih =>
    rw [pow_succ, val_mul, ih, pow_succ, mul_assoc]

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
  have hSolv : Group.IsSolvable (Units (LocalMonoid (φ 1) he)) := hM (φ 1) he
  let toLoc (g : G) : LocalMonoid (φ 1) he :=
    ⟨φ g, by rw [← map_mul, one_mul], by rw [← map_mul, mul_one]⟩
  let toUnit : G →* Units (LocalMonoid (φ 1) he) :=
    { toFun := fun g =>
        ⟨toLoc g, toLoc g⁻¹,
          LocalMonoid.ext (by change φ g * φ g⁻¹ = φ 1; rw [← map_mul, mul_inv_cancel]),
          LocalMonoid.ext (by change φ g⁻¹ * φ g = φ 1; rw [← map_mul, inv_mul_cancel])⟩
      map_one' := Units.ext (LocalMonoid.ext rfl)
      map_mul' := fun a b => Units.ext (LocalMonoid.ext (map_mul φ a b)) }
  have hinj : Injective toUnit := fun a b hab =>
    hφ (congrArg (fun u : Units (LocalMonoid (φ 1) he) => u.val.val) hab)
  exact Group.isSolvable_of_isSolvable_injective hinj

/-- Every aperiodic monoid is solvable: all of its maximal subgroups are trivial. -/
theorem isSolvableMonoid_of_isAperiodic {M : Type*} [Monoid M]
    (hM : IsAperiodicMonoid M) : IsSolvableMonoid M := by
  intro e he
  have hsub : Subsingleton (Units (LocalMonoid e he)) := by
    refine ⟨fun u v => ?_⟩
    suffices ∀ w : Units (LocalMonoid e he), w = 1 by rw [this u, this v]
    intro w
    obtain ⟨t, ht⟩ := hM w.val.val
    have hpow : w ^ (t + 1) = w ^ t := by
      apply Units.ext
      apply LocalMonoid.ext
      have h1 : (w ^ (t + 1)).val = w.val ^ (t + 1) := Units.val_pow_eq_pow_val w (t + 1)
      have h2 : (w ^ t).val = w.val ^ t := Units.val_pow_eq_pow_val w t
      change (w ^ (t + 1)).val.val = (w ^ t).val.val
      rw [h1, h2, LocalMonoid.val_pow, LocalMonoid.val_pow, ht]
    rw [pow_succ] at hpow
    exact mul_left_cancel (hpow.trans (mul_one (w ^ t)).symm)
  infer_instance

/-- A group is a solvable monoid if and only if it is a solvable group. -/
theorem isSolvableMonoid_iff_isSolvable {G : Type*} [Group G] :
    IsSolvableMonoid G ↔ Group.IsSolvable G := by
  constructor
  · intro hG
    exact isSolvable_of_injective_mulHom hG (φ := MulHom.id G) injective_id
  · intro hG e he
    have he1 : e = 1 := mul_left_cancel (he.trans (mul_one e).symm)
    subst he1
    let toG : Units (LocalMonoid (1 : G) he) →* G :=
      { toFun := fun u => u.val.val
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hinj : Injective toG := fun u v huv => Units.ext (LocalMonoid.ext huv)
    exact Group.isSolvable_of_isSolvable_injective hinj

/-- A direct product of two solvable monoids is solvable. -/
theorem isSolvableMonoid_prod {M N : Type*} [Monoid M] [Monoid N]
    (hM : IsSolvableMonoid M) (hN : IsSolvableMonoid N) : IsSolvableMonoid (M × N) := by
  intro e he
  have he1 : e.1 * e.1 = e.1 := congrArg Prod.fst he
  have he2 : e.2 * e.2 = e.2 := congrArg Prod.snd he
  have _ : Group.IsSolvable (Units (LocalMonoid e.1 he1)) := hM e.1 he1
  have _ : Group.IsSolvable (Units (LocalMonoid e.2 he2)) := hN e.2 he2
  let proj : Units (LocalMonoid e he) →*
      Units (LocalMonoid e.1 he1) × Units (LocalMonoid e.2 he2) :=
    { toFun := fun u =>
        (⟨⟨u.val.val.1, congrArg Prod.fst u.val.property.1, congrArg Prod.fst u.val.property.2⟩,
          ⟨u.inv.val.1, congrArg Prod.fst u.inv.property.1, congrArg Prod.fst u.inv.property.2⟩,
          LocalMonoid.ext (congrArg (fun p : LocalMonoid e he => p.val.1) u.val_inv),
          LocalMonoid.ext (congrArg (fun p : LocalMonoid e he => p.val.1) u.inv_val)⟩,
         ⟨⟨u.val.val.2, congrArg Prod.snd u.val.property.1, congrArg Prod.snd u.val.property.2⟩,
          ⟨u.inv.val.2, congrArg Prod.snd u.inv.property.1, congrArg Prod.snd u.inv.property.2⟩,
          LocalMonoid.ext (congrArg (fun p : LocalMonoid e he => p.val.2) u.val_inv),
          LocalMonoid.ext (congrArg (fun p : LocalMonoid e he => p.val.2) u.inv_val)⟩)
      map_one' := Prod.ext (Units.ext (LocalMonoid.ext rfl)) (Units.ext (LocalMonoid.ext rfl))
      map_mul' := fun _ _ =>
        Prod.ext (Units.ext (LocalMonoid.ext rfl)) (Units.ext (LocalMonoid.ext rfl)) }
  have hinj : Injective proj := fun u v huv => by
    apply Units.ext
    apply LocalMonoid.ext
    exact Prod.ext
      (congrArg (fun p => p.1.val.val) huv)
      (congrArg (fun p => p.2.val.val) huv)
  exact Group.isSolvable_of_isSolvable_injective hinj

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

@[ext] theorem ext {a b : BoolAnd} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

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
theorem isAperiodic : IsAperiodicMonoid BoolAnd := fun m => by
  refine ⟨1, ?_⟩
  rw [pow_succ, pow_one]
  apply ext
  cases m with
  | mk b => cases b <;> rfl

/-- `BoolAnd` is a solvable monoid. -/
theorem isSolvable : IsSolvableMonoid BoolAnd :=
  isSolvableMonoid_of_isAperiodic isAperiodic

/-- A list product in `BoolAnd` has value `true` iff every element has value `true`. -/
theorem list_prod_val_eq_true (l : List BoolAnd) :
    l.prod.val = true ↔ ∀ a ∈ l, a.val = true := by
  induction l with
  | nil => simp only [List.prod_nil, one_val, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  | cons a tl ih =>
    rw [List.prod_cons, mul_val, Bool.and_eq_true, ih]
    simp only [List.mem_cons, forall_eq_or_imp]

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
  one_mul a := by
    cases a
    · exact congrArg ShiftReset.shift (one_mul _)
    · rfl
  mul_one a := by
    cases a
    · exact congrArg ShiftReset.shift (mul_one _)
    · exact congrArg ShiftReset.reset (mul_one _)

instance [Finite M] : Finite (ShiftReset M) := by
  refine Finite.of_injective (f := fun s : ShiftReset M =>
    match s with | .shift m => Sum.inl m | .reset m => Sum.inr m) ?_
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

@[simp] theorem apply_one (cur : M) : (1 : ShiftReset M).apply cur = cur :=
  mul_one cur

@[simp] theorem apply_mul (a b : ShiftReset M) (cur : M) :
    (a * b).apply cur = b.apply (a.apply cur) := by
  cases a <;> cases b
  · exact (mul_assoc _ _ _).symm
  · rfl
  · rfl
  · rfl

@[simp] theorem shift_pow (m : M) (k : ℕ) :
    (ShiftReset.shift m) ^ k = ShiftReset.shift (m ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; rfl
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
      have h := x.property.2
      cases hxv : x.val <;> (rw [hxv] at h; exact h.symm)
    have : Subsingleton (Units (LocalMonoid (ShiftReset.reset m₀) he)) :=
      ⟨fun u v => Units.ext (LocalMonoid.ext ((hval u.val).trans (hval v.val).symm))⟩
    infer_instance
  | shift m₀ =>
    have hm₀ : m₀ * m₀ = m₀ := ShiftReset.shift.inj he
    have _ : Group.IsSolvable (Units (LocalMonoid m₀ hm₀)) := hM m₀ hm₀
    have hnot_reset (u : Units (LocalMonoid (ShiftReset.shift m₀) he)) :
        ∃ m : M, u.val.val = .shift m := by
      cases hu : u.val.val with
      | shift m => exact ⟨m, rfl⟩
      | reset r =>
        have hmul : u.val.val * u.inv.val = ShiftReset.shift m₀ := congrArg Subtype.val u.val_inv
        rw [hu] at hmul
        cases hv : u.inv.val <;> (rw [hv] at hmul; cases hmul)
    let toM (u : Units (LocalMonoid (ShiftReset.shift m₀) he)) : M :=
      match u.val.val with | .shift m => m | .reset m => m
    have hshift (u : Units (LocalMonoid (ShiftReset.shift m₀) he)) :
        u.val.val = .shift (toM u) := by
      obtain ⟨m, hm⟩ := hnot_reset u
      simp only [toM, hm]
    let toLoc (u : Units (LocalMonoid (ShiftReset.shift m₀) he)) : LocalMonoid m₀ hm₀ :=
      ⟨toM u,
        ShiftReset.shift.inj (by have h := u.val.property.1; rwa [hshift u] at h),
        ShiftReset.shift.inj (by have h := u.val.property.2; rwa [hshift u] at h)⟩
    have hmul_toM (u v : Units (LocalMonoid (ShiftReset.shift m₀) he)) :
        toM (u * v) = toM u * toM v := by
      have huv : (u * v).val.val = .shift (toM u * toM v) := by
        change u.val.val * v.val.val = _
        rw [hshift u, hshift v]
        rfl
      simp only [toM, huv]
    let φ : Units (LocalMonoid (ShiftReset.shift m₀) he) →* Units (LocalMonoid m₀ hm₀) :=
      { toFun := fun u =>
          ⟨toLoc u, toLoc u⁻¹,
            LocalMonoid.ext (by
              change toM u * toM u⁻¹ = m₀
              rw [← hmul_toM, mul_inv_cancel]),
            LocalMonoid.ext (by
              change toM u⁻¹ * toM u = m₀
              rw [← hmul_toM, inv_mul_cancel])⟩
        map_one' := Units.ext (LocalMonoid.ext rfl)
        map_mul' := fun u v => Units.ext (LocalMonoid.ext (hmul_toM u v)) }
    have hinj : Injective φ := fun u v huv => Units.ext (LocalMonoid.ext (by
      rw [hshift u, hshift v]
      exact congrArg ShiftReset.shift (congrArg (fun w => w.val.val) huv)))
    exact Group.isSolvable_of_isSolvable_injective hinj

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
    a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance : Monoid (ResetWreath N M) where
  one := ⟨fun _ => 1, 1⟩
  mul a b := ⟨fun cur => a.update cur * b.update (a.trans.apply cur), a.trans * b.trans⟩
  mul_assoc a b c := ext (funext fun cur => by
    change (a.update cur * b.update (a.trans.apply cur)) *
        c.update ((a.trans * b.trans).apply cur) =
      a.update cur *
        (b.update (a.trans.apply cur) * c.update (b.trans.apply (a.trans.apply cur)))
    rw [ShiftReset.apply_mul, mul_assoc]) (mul_assoc _ _ _)
  one_mul a := ext (funext fun cur => by
    change 1 * a.update ((1 : ShiftReset M).apply cur) = a.update cur
    rw [ShiftReset.apply_one, one_mul]) (one_mul _)
  mul_one a := ext (funext fun cur => by
    change a.update cur * 1 = a.update cur
    rw [mul_one]) (mul_one _)

instance [Finite N] [Finite M] : Finite (ResetWreath N M) := by
  refine Finite.of_injective (f := fun a : ResetWreath N M => (a.update, a.trans)) ?_
  intro a b h
  exact ext (congrArg Prod.fst h) (congrArg Prod.snd h)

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

/-- `ResetWreath N M` is aperiodic whenever `N` and `M` are finite aperiodic monoids. -/
theorem isAperiodic [Finite M] (hN : IsAperiodicMonoid N) (hM : IsAperiodicMonoid M) :
    IsAperiodicMonoid (ResetWreath N M) := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  intro a
  cases hs : a.trans with
  | reset m₀ =>
    obtain ⟨tN, htN⟩ := hN (a.update m₀)
    refine ⟨tN + 1, ext (funext fun cur => ?_) ?_⟩
    · have hconst : ∀ j, 1 ≤ j → (a.trans ^ j).apply cur = m₀ := fun j hj => by
        obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
        rw [hs, ShiftReset.reset_pow_succ]
        rfl
      have h1 := pow_add_update_eq_of_const a (t₀ := 1) hconst (tN + 1)
      have h2 := pow_add_update_eq_of_const a (t₀ := 1) hconst tN
      have hlhs : (a ^ (tN + 1 + 1)).update cur = (a ^ 1).update cur * a.update m₀ ^ (tN + 1) := by
        simpa only [show tN + 1 + 1 = 1 + (tN + 1) by omega] using h1
      have hrhs : (a ^ (tN + 1)).update cur = (a ^ 1).update cur * a.update m₀ ^ tN := by
        simpa only [show tN + 1 = 1 + tN by omega] using h2
      rw [hlhs, hrhs, htN]
    · rw [pow_trans, pow_trans, hs, ShiftReset.reset_pow_succ, ShiftReset.reset_pow_succ]
  | shift m =>
    obtain ⟨tM, htM⟩ := hM m
    have hconst : ∀ cur : M, ∀ j, tM ≤ j → (a.trans ^ j).apply cur = cur * m ^ tM :=
      fun cur j hj => by
        rw [hs, ShiftReset.shift_pow, ShiftReset.apply, pow_eq_of_pow_succ_eq htM j hj]
    choose tN htN using fun cur : M => hN (a.update (cur * m ^ tM))
    let T : ℕ := Finset.univ.sup tN
    refine ⟨tM + T, ext (funext fun cur => ?_) ?_⟩
    · have h1 := pow_add_update_eq_of_const a (t₀ := tM) (hconst cur) (T + 1)
      have h2 := pow_add_update_eq_of_const a (t₀ := tM) (hconst cur) T
      rw [show tM + T + 1 = tM + (T + 1) by omega, h1, h2]
      have hT : tN cur ≤ T := Finset.le_sup (f := tN) (Finset.mem_univ cur)
      rw [pow_eq_of_pow_succ_eq (htN cur) (T + 1) (by omega),
        pow_eq_of_pow_succ_eq (htN cur) T hT]
    · rw [pow_trans, pow_trans, hs, ShiftReset.shift_pow, ShiftReset.shift_pow,
        pow_eq_of_pow_succ_eq htM (tM + T + 1) (by omega),
        pow_eq_of_pow_succ_eq htM (tM + T) (by omega)]

/-- Finite Pi product of solvable groups is solvable. -/
private theorem isSolvable_pi_of_finite {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, Group (G i)] [hG : ∀ i, Group.IsSolvable (G i)] : Group.IsSolvable (∀ i, G i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose d hd using fun i => (Group.isSolvable_def (G i)).1 (hG i)
  let K : ℕ := Finset.univ.sup d
  refine (Group.isSolvable_def _).2 ⟨K, le_bot_iff.1 fun f hf => ?_⟩
  rw [Subgroup.mem_bot]
  funext i
  have hmem : f i ∈ Subgroup.derivedSeries (G i) K :=
    Subgroup.map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom G i) K ⟨f, hf, rfl⟩
  have hle : Subgroup.derivedSeries (G i) K ≤ Subgroup.derivedSeries (G i) (d i) :=
    Subgroup.derivedSeries_antitone (G i) (Finset.le_sup (f := d) (Finset.mem_univ i))
  exact Subgroup.mem_bot.1 (hd i ▸ hle hmem)

/-- `ResetWreath N M` is solvable whenever `N` and `M` are finite solvable monoids. -/
theorem isSolvable [Finite M] (hN : IsSolvableMonoid N) (hM : IsSolvableMonoid M) :
    IsSolvableMonoid (ResetWreath N M) := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  intro e he
  have hs₀ : e.trans * e.trans = e.trans := congrArg ResetWreath.trans he
  have _ : Group.IsSolvable (Units (LocalMonoid e.trans hs₀)) :=
    ShiftReset.isSolvable hM e.trans hs₀
  let π : Units (LocalMonoid e he) →* Units (LocalMonoid e.trans hs₀) :=
    { toFun := fun u =>
        ⟨⟨u.val.val.trans, congrArg ResetWreath.trans u.val.property.1,
            congrArg ResetWreath.trans u.val.property.2⟩,
         ⟨u.inv.val.trans, congrArg ResetWreath.trans u.inv.property.1,
             congrArg ResetWreath.trans u.inv.property.2⟩,
         LocalMonoid.ext (congrArg (fun p : LocalMonoid e he => p.val.trans) u.val_inv),
         LocalMonoid.ext (congrArg (fun p : LocalMonoid e he => p.val.trans) u.inv_val)⟩
      map_one' := Units.ext (LocalMonoid.ext rfl)
      map_mul' := fun _ _ => Units.ext (LocalMonoid.ext rfl) }
  let Fix : Type _ := {y : M // e.trans.apply y = y}
  have _ : Fintype Fix := inferInstanceAs (Fintype {y : M // e.trans.apply y = y})
  have hg₀_idem : ∀ y : Fix, e.update y.val * e.update y.val = e.update y.val := fun y => by
    have h := congrFun (congrArg ResetWreath.update he) y.val
    rwa [mul_update, y.property] at h
  have _ : ∀ y : Fix, Group.IsSolvable (Units (LocalMonoid (e.update y.val) (hg₀_idem y))) :=
    fun y => hN (e.update y.val) (hg₀_idem y)
  have _ : Group.IsSolvable (∀ y : Fix, Units (LocalMonoid (e.update y.val) (hg₀_idem y))) :=
    isSolvable_pi_of_finite
  have htr (u : π.ker) : u.val.val.val.trans = e.trans :=
    congrArg (fun w : Units (LocalMonoid e.trans hs₀) => w.val.val) u.property
  let toLoc (u : π.ker) (y : Fix) : LocalMonoid (e.update y.val) (hg₀_idem y) :=
    ⟨u.val.val.val.update y.val,
      by have h := congrFun (congrArg ResetWreath.update u.val.val.property.1) y.val
         rwa [mul_update, y.property] at h,
      by have h := congrFun (congrArg ResetWreath.update u.val.val.property.2) y.val
         rwa [mul_update, htr u, y.property] at h⟩
  have hmul_upd (u v : π.ker) (y : Fix) :
      (u * v).val.val.val.update y.val =
        u.val.val.val.update y.val * v.val.val.val.update y.val := by
    change (u.val.val.val * v.val.val.val).update y.val = _
    rw [mul_update, htr u, y.property]
  let ψ : π.ker →* (∀ y : Fix, Units (LocalMonoid (e.update y.val) (hg₀_idem y))) :=
    { toFun := fun u y =>
        ⟨toLoc u y, toLoc u⁻¹ y,
          LocalMonoid.ext (by
            change u.val.val.val.update y.val * u⁻¹.val.val.val.update y.val = e.update y.val
            rw [← hmul_upd, mul_inv_cancel]
            rfl),
          LocalMonoid.ext (by
            change u⁻¹.val.val.val.update y.val * u.val.val.val.update y.val = e.update y.val
            rw [← hmul_upd, inv_mul_cancel]
            rfl)⟩
      map_one' := funext fun _ => Units.ext (LocalMonoid.ext rfl)
      map_mul' := fun u v => funext fun y => Units.ext (LocalMonoid.ext (hmul_upd u v y)) }
  have hψ_inj : Injective ψ := fun u v huv => by
    apply Subtype.ext
    apply Units.ext
    apply LocalMonoid.ext
    apply ResetWreath.ext _ ((htr u).trans (htr v).symm)
    funext cur
    let y : Fix := ⟨e.trans.apply cur, by rw [← ShiftReset.apply_mul, hs₀]⟩
    have hy_eq : u.val.val.val.update y.val = v.val.val.val.update y.val :=
      congrArg (fun w => w.val.val) (congrFun huv y)
    have hu_cur := congrFun (congrArg ResetWreath.update u.val.val.property.1) cur
    have hv_cur := congrFun (congrArg ResetWreath.update v.val.val.property.1) cur
    rw [mul_update] at hu_cur hv_cur
    rw [← hu_cur, ← hv_cur, hy_eq]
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
  | nil =>
    simp only [List.map_nil, List.prod_nil, MonoidProgram.eval_one, one_update, one_trans,
      ShiftReset.apply_one, and_self]
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons, MonoidProgram.eval_mul, MonoidProgram.eval_map,
      MonoidProgram.eval_of, Instruction.eval_const]
    obtain ⟨ih_u, ih_t⟩ := ih
    have hstep_u : ((embed (N := N) (hd.1.eval x)) * readReset hd.2).update 1 =
        hd.2 (hd.1.eval x) := by
      simp only [embed, readReset, mul_update, MonoidHom.coe_mk, OneHom.coe_mk, ShiftReset.apply,
        one_mul]
    have hstep_t : ((embed (N := N) (hd.1.eval x)) * readReset hd.2).trans.apply 1 = 1 := by
      rfl
    constructor
    · rw [mul_update, hstep_u, hstep_t, ih_u]
    · rw [mul_trans, ShiftReset.apply_mul, hstep_t, ih_t]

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
    have : Finite (Multiplicative (ZMod (max q 1))) :=
      inferInstanceAs (Finite (ZMod (max q 1)))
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

/-! ### 3. Elementary finite semigroup structure (Green's relations and trivial `H`-classes) -/

section GreenStructure

variable {M : Type*} [Monoid M]

private theorem exists_idempotent_pow [Finite M] (b : M) :
    ∃ k : ℕ, 0 < k ∧ b ^ k * b ^ k = b ^ k := by
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => b ^ (n + 1))
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
  let p : ℕ := j - i
  have hp : 0 < p := by omega
  have hstep : ∀ n : ℕ, i + 1 ≤ n → b ^ (n + p) = b ^ n := fun n hn => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show i + 1 + r + p = j + 1 + r by omega, pow_add, ← hij, ← pow_add]
  have hmul : ∀ t n : ℕ, i + 1 ≤ n → b ^ (n + t * p) = b ^ n := fun t => by
    induction t with
    | zero => intro n _; simp only [zero_mul, add_zero]
    | succ t ih =>
      intro n hn
      rw [Nat.succ_mul, ← add_assoc, hstep (n + t * p) (by omega), ih n hn]
  let k : ℕ := (i + 1) * p
  have hk_pos : 0 < k := Nat.mul_pos (Nat.succ_pos i) hp
  have hk_ge : i + 1 ≤ k := Nat.le_mul_of_pos_right (i + 1) hp
  refine ⟨k, hk_pos, ?_⟩
  rw [← pow_add]
  exact hmul (i + 1) k hk_ge

/-- **Finite semigroup left-ideal stabilization (`J`-class + left divisibility ⇒ `L`-class)**:
if `x` is a left multiple of `y` and `x, y` generate the same two-sided ideal in a finite monoid,
then `x` and `y` generate the same principal left ideal. -/
theorem green_left_eq_of_ideal_eq_and_dvd [Finite M] {x y : M}
    (hleft : ∃ u : M, x = u * y)
    (hideal : ∀ m : M, (∃ a b : M, m = a * x * b) ↔ (∃ a b : M, m = a * y * b)) :
    ∀ m : M, (∃ u : M, m = u * x) ↔ (∃ u : M, m = u * y) := by
  obtain ⟨u, hux⟩ := hleft
  have hy_in : ∃ a b : M, y = a * x * b := (hideal y).2 ⟨1, 1, by simp only [one_mul, mul_one]⟩
  obtain ⟨a, b, hyab⟩ := hy_in
  let c : M := a * u
  have hcyb : c * y * b = y := by
    dsimp only [c]
    rw [mul_assoc a u y, ← hux, ← hyab]
  have hpow : ∀ k : ℕ, c ^ k * y * b ^ k = y := fun k => by
    induction k with
    | zero => simp only [pow_zero, one_mul, mul_one]
    | succ k ih =>
      rw [pow_succ, pow_succ', mul_assoc (c ^ k) c y, mul_assoc (c ^ k) (c * y) (b * b ^ k),
        ← mul_assoc (c * y) b (b ^ k), hcyb, ← mul_assoc, ih]
  obtain ⟨k, hk_pos, hbk⟩ := exists_idempotent_pow b
  have hyb : y * b ^ k = y := by
    calc y * b ^ k = (c ^ k * y * b ^ k) * b ^ k := by rw [hpow k]
      _ = c ^ k * y * (b ^ k * b ^ k) := by rw [mul_assoc]
      _ = c ^ k * y * b ^ k := by rw [hbk]
      _ = y := hpow k
  have hxb : x * b ^ k = x := by rw [hux, mul_assoc, hyb]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have hy_dvd : ∃ w : M, y = w * x := by
    refine ⟨c ^ k' * a, ?_⟩
    calc y = c ^ (k' + 1) * y * b ^ (k' + 1) := (hpow (k' + 1)).symm
      _ = (c ^ k' * a) * (u * y) * b ^ (k' + 1) := by
          rw [pow_succ]; dsimp only [c]; simp only [mul_assoc]
      _ = (c ^ k' * a) * (x * b ^ (k' + 1)) := by rw [← hux, mul_assoc]
      _ = (c ^ k' * a) * x := by rw [hxb]
  obtain ⟨w, hwy⟩ := hy_dvd
  intro m
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t * u, by rw [hux, mul_assoc]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t * w, by rw [hwy, mul_assoc]⟩

/-- **Finite semigroup right-ideal stabilization (`J`-class + right divisibility ⇒ `R`-class)**:
dual of `green_left_eq_of_ideal_eq_and_dvd`. -/
theorem green_right_eq_of_ideal_eq_and_dvd [Finite M] {x y : M}
    (hright : ∃ v : M, x = y * v)
    (hideal : ∀ m : M, (∃ a b : M, m = a * x * b) ↔ (∃ a b : M, m = a * y * b)) :
    ∀ m : M, (∃ v : M, m = x * v) ↔ (∃ v : M, m = y * v) := by
  have : Finite Mᵐᵒᵖ := Finite.of_equiv M MulOpposite.opEquiv
  have hL := green_left_eq_of_ideal_eq_and_dvd (M := Mᵐᵒᵖ)
    (x := MulOpposite.op x) (y := MulOpposite.op y)
    (let ⟨v, hv⟩ := hright; ⟨MulOpposite.op v, by rw [hv, MulOpposite.op_mul]⟩)
    (fun m => by
      have hm := hideal m.unop
      constructor <;> rintro ⟨a, b, hab⟩
      · obtain ⟨a', b', h'⟩ := hm.1 ⟨b.unop, a.unop, by
          have := congrArg MulOpposite.unop hab
          simpa [mul_assoc] using this⟩
        exact ⟨MulOpposite.op b', MulOpposite.op a',
          MulOpposite.unop_injective (by simpa [mul_assoc] using h')⟩
      · obtain ⟨a', b', h'⟩ := hm.2 ⟨b.unop, a.unop, by
          have := congrArg MulOpposite.unop hab
          simpa [mul_assoc] using this⟩
        exact ⟨MulOpposite.op b', MulOpposite.op a',
          MulOpposite.unop_injective (by simpa [mul_assoc] using h')⟩)
  intro m
  have hLm := hL (MulOpposite.op m)
  constructor <;> rintro ⟨v, hv⟩
  · obtain ⟨u, hu⟩ := hLm.1 ⟨MulOpposite.op v, by rw [hv, MulOpposite.op_mul]⟩
    exact ⟨u.unop, by simpa using congrArg MulOpposite.unop hu⟩
  · obtain ⟨u, hu⟩ := hLm.2 ⟨MulOpposite.op v, by rw [hv, MulOpposite.op_mul]⟩
    exact ⟨u.unop, by simpa using congrArg MulOpposite.unop hu⟩

/-- **`H`-class triviality for aperiodic monoids** [BarringtonTherien1988]:
in an aperiodic monoid, two elements generating the same principal left ideal and the same
principal right ideal are equal. -/
theorem hClass_subsingleton_of_isAperiodic (hM : IsAperiodicMonoid M) {x y : M}
    (hL : ∀ m : M, (∃ u : M, m = u * x) ↔ (∃ u : M, m = u * y))
    (hR : ∀ m : M, (∃ v : M, m = x * v) ↔ (∃ v : M, m = y * v)) :
    x = y := by
  obtain ⟨u, hux⟩ := (hL x).1 ⟨1, (one_mul x).symm⟩
  obtain ⟨u', hu'y⟩ := (hL y).2 ⟨1, (one_mul y).symm⟩
  obtain ⟨v', hv'x⟩ := (hR x).1 ⟨1, (mul_one x).symm⟩
  have hcomm : ∀ k : ℕ, u ^ k * y = y * v' ^ k := fun k => by
    induction k with
    | zero => simp only [pow_zero, one_mul, mul_one]
    | succ k ih =>
      calc u ^ (k + 1) * y = u * (u ^ k * y) := by rw [pow_succ', mul_assoc]
        _ = u * (y * v' ^ k) := by rw [ih]
        _ = (u * y) * v' ^ k := by rw [← mul_assoc]
        _ = (y * v') * v' ^ k := by rw [← hux, hv'x]
        _ = y * v' ^ (k + 1) := by rw [pow_succ', mul_assoc]
  have hstep : ∀ k : ℕ, u' * (u ^ (k + 1) * y) = u ^ k * y := fun k => by
    calc u' * (u ^ (k + 1) * y) = u' * (u * (u ^ k * y)) := by rw [pow_succ', mul_assoc]
      _ = u' * (u * (y * v' ^ k)) := by rw [hcomm k]
      _ = (u' * (u * y)) * v' ^ k := by simp only [mul_assoc]
      _ = (u' * x) * v' ^ k := by rw [← hux]
      _ = y * v' ^ k := by rw [← hu'y]
      _ = u ^ k * y := (hcomm k).symm
  have hcancel : ∀ t k : ℕ, u' ^ t * (u ^ (t + k) * y) = u ^ k * y := fun t => by
    induction t with
    | zero => intro k; simp only [pow_zero, zero_add, one_mul]
    | succ t ih =>
      intro k
      calc u' ^ (t + 1) * (u ^ (t + 1 + k) * y)
          = u' ^ t * (u' * (u ^ (t + k + 1) * y)) := by
            rw [pow_succ, mul_assoc, show t + 1 + k = t + k + 1 by omega]
        _ = u' ^ t * (u ^ (t + k) * y) := by rw [hstep (t + k)]
        _ = u ^ k * y := ih k
  obtain ⟨t, ht⟩ := hM u
  calc x = u ^ 1 * y := by rw [pow_one, ← hux]
    _ = u' ^ t * (u ^ (t + 1) * y) := (hcancel t 1).symm
    _ = u' ^ t * (u ^ (t + 0) * y) := by rw [ht, add_zero]
    _ = u ^ 0 * y := hcancel t 0
    _ = y := by rw [pow_zero, one_mul]

end GreenStructure

end Cslib.BranchingPrograms

namespace Cslib.Circuits.Boolean

open Cslib.BranchingPrograms Cslib.Complexity Turing.MultiTapeTM Finset Function

/-! ### 4. Forward Barrington–Thérien: `PolyLength Bool M ⊆ AC⁰` for finite aperiodic `M` -/

section ForwardAperiodic

variable {M : Type*} [Monoid M]

/-! #### 4a. Principal ideal finsets and interval products -/

section IdealStratification

variable [Fintype M] [DecidableEq M]

private def leftIdeal (x : M) : Finset M :=
  Finset.univ.image fun u : M => u * x

private def rightIdeal (x : M) : Finset M :=
  Finset.univ.image fun v : M => x * v

private def twoSidedIdeal (x : M) : Finset M :=
  (Finset.univ ×ˢ Finset.univ).image fun p : M × M => p.1 * x * p.2

private def idealRank (x : M) : ℕ :=
  (twoSidedIdeal x).card

private theorem mem_leftIdeal_iff {m x : M} : m ∈ leftIdeal x ↔ ∃ u : M, m = u * x := by
  simp only [leftIdeal, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

private theorem mem_rightIdeal_iff {m x : M} : m ∈ rightIdeal x ↔ ∃ v : M, m = x * v := by
  simp only [rightIdeal, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

private theorem mem_twoSidedIdeal_iff {m x : M} :
    m ∈ twoSidedIdeal x ↔ ∃ a b : M, m = a * x * b := by
  simp only [twoSidedIdeal, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Prod.exists, eq_comm]

private theorem self_mem_twoSidedIdeal (x : M) : x ∈ twoSidedIdeal x :=
  mem_twoSidedIdeal_iff.2 ⟨1, 1, by simp only [one_mul, mul_one]⟩

private theorem one_le_idealRank (x : M) : 1 ≤ idealRank x :=
  Finset.card_pos.2 ⟨x, self_mem_twoSidedIdeal x⟩

private theorem idealRank_le_card (x : M) : idealRank x ≤ Fintype.card M :=
  Finset.card_le_univ _

private theorem twoSidedIdeal_one : twoSidedIdeal (1 : M) = Finset.univ := by
  ext m
  simp only [mem_twoSidedIdeal_iff, Finset.mem_univ, iff_true]
  exact ⟨m, 1, by simp only [mul_one]⟩

private theorem idealRank_one : idealRank (1 : M) = Fintype.card M := by
  simp only [idealRank, twoSidedIdeal_one, Finset.card_univ]

private theorem twoSidedIdeal_mul_subset_left (a b : M) :
    twoSidedIdeal (a * b) ⊆ twoSidedIdeal a := by
  intro m hm
  obtain ⟨u, v, rfl⟩ := mem_twoSidedIdeal_iff.1 hm
  exact mem_twoSidedIdeal_iff.2 ⟨u, b * v, by simp only [mul_assoc]⟩

private theorem twoSidedIdeal_mul_subset_right (a b : M) :
    twoSidedIdeal (a * b) ⊆ twoSidedIdeal b := by
  intro m hm
  obtain ⟨u, v, rfl⟩ := mem_twoSidedIdeal_iff.1 hm
  exact mem_twoSidedIdeal_iff.2 ⟨u * a, v, by simp only [mul_assoc]⟩

private theorem idealRank_mul_le_left (a b : M) : idealRank (a * b) ≤ idealRank a :=
  Finset.card_le_card (twoSidedIdeal_mul_subset_left a b)

private theorem idealRank_mul_le_right (a b : M) : idealRank (a * b) ≤ idealRank b :=
  Finset.card_le_card (twoSidedIdeal_mul_subset_right a b)

private theorem mem_twoSidedIdeal_iff_of_subset_rank_eq {x y : M}
    (hsub : twoSidedIdeal x ⊆ twoSidedIdeal y) (hr : idealRank x = idealRank y) (z : M) :
    (∃ u v : M, z = u * x * v) ↔ (∃ u v : M, z = u * y * v) := by
  have heq : twoSidedIdeal x = twoSidedIdeal y := Finset.eq_of_subset_of_card_le hsub hr.ge
  rw [← mem_twoSidedIdeal_iff, ← mem_twoSidedIdeal_iff, heq]

private theorem leftIdeal_eq_of_mul_rank_eq {a b : M} (h : idealRank (a * b) = idealRank b) :
    leftIdeal (a * b) = leftIdeal b :=
  Finset.ext fun m => by
    rw [mem_leftIdeal_iff, mem_leftIdeal_iff]
    exact green_left_eq_of_ideal_eq_and_dvd ⟨a, rfl⟩
      (mem_twoSidedIdeal_iff_of_subset_rank_eq (twoSidedIdeal_mul_subset_right a b) h) m

private theorem rightIdeal_eq_of_mul_rank_eq {a b : M} (h : idealRank (a * b) = idealRank a) :
    rightIdeal (a * b) = rightIdeal a :=
  Finset.ext fun m => by
    rw [mem_rightIdeal_iff, mem_rightIdeal_iff]
    exact green_right_eq_of_ideal_eq_and_dvd ⟨b, rfl⟩
      (mem_twoSidedIdeal_iff_of_subset_rank_eq (twoSidedIdeal_mul_subset_left a b) h) m

private theorem idealRank_mul_eq_of_leftIdeal_eq {x y : M} (h : leftIdeal x = leftIdeal y)
    (a : M) : idealRank (x * a) = idealRank (y * a) := by
  obtain ⟨u, hux⟩ := mem_leftIdeal_iff.1 (h ▸ mem_leftIdeal_iff.2 ⟨1, (one_mul x).symm⟩)
  obtain ⟨w, hwy⟩ := mem_leftIdeal_iff.1 (h.symm ▸ mem_leftIdeal_iff.2 ⟨1, (one_mul y).symm⟩)
  have h1 : idealRank (x * a) ≤ idealRank (y * a) := by
    rw [hux, mul_assoc]
    exact idealRank_mul_le_right u (y * a)
  have h2 : idealRank (y * a) ≤ idealRank (x * a) := by
    rw [hwy, mul_assoc]
    exact idealRank_mul_le_right w (x * a)
  exact le_antisymm h1 h2

private theorem eq_of_leftIdeal_eq_rightIdeal_eq (hM : IsAperiodicMonoid M) {x y : M}
    (hL : leftIdeal x = leftIdeal y) (hR : rightIdeal x = rightIdeal y) : x = y :=
  hClass_subsingleton_of_isAperiodic hM
    (fun m => by rw [← mem_leftIdeal_iff, ← mem_leftIdeal_iff, hL])
    (fun m => by rw [← mem_rightIdeal_iff, ← mem_rightIdeal_iff, hR])

private theorem idealRank_eq_card_iff_eq_one (hM : IsAperiodicMonoid M) (x : M) :
    idealRank x = Fintype.card M ↔ x = 1 := by
  constructor
  · intro hrk
    have hL : leftIdeal x = leftIdeal (1 : M) := by
      have h := leftIdeal_eq_of_mul_rank_eq (a := x) (b := 1) (by rw [mul_one, hrk, idealRank_one])
      rwa [mul_one] at h
    have hR : rightIdeal x = rightIdeal (1 : M) := by
      have h := rightIdeal_eq_of_mul_rank_eq (a := 1) (b := x) (by rw [one_mul, hrk, idealRank_one])
      rwa [one_mul] at h
    exact eq_of_leftIdeal_eq_rightIdeal_eq hM hL hR
  · rintro rfl
    exact idealRank_one

private def segProd {L : ℕ} (a : Fin L → M) (i j : ℕ) : M :=
  (((List.ofFn a).take j).drop i).prod

omit [Fintype M] [DecidableEq M] in
private theorem segProd_self {L : ℕ} (a : Fin L → M) (i : ℕ) : segProd a i i = 1 := by
  simp only [segProd, List.drop_eq_nil_iff.2 (List.length_take_le i (List.ofFn a)), List.prod_nil]

omit [Fintype M] [DecidableEq M] in
private theorem segProd_full {L : ℕ} (a : Fin L → M) : segProd a 0 L = (List.ofFn a).prod := by
  dsimp only [segProd]
  rw [List.drop_zero, List.take_of_length_le (by rw [List.length_ofFn])]

omit [Fintype M] [DecidableEq M] in
private theorem segProd_mul_segProd {L : ℕ} (a : Fin L → M) {i k j : ℕ}
    (hik : i ≤ k) (hkj : k ≤ j) :
    segProd a i k * segProd a k j = segProd a i j := by
  dsimp only [segProd]
  rw [← List.prod_append]
  congr 1
  have h1 : ((List.ofFn a).take j).take k = (List.ofFn a).take k := by
    rw [List.take_take, Nat.min_eq_left hkj]
  have h2 : (((List.ofFn a).take j).drop i).take (k - i) = ((List.ofFn a).take k).drop i := by
    rw [List.take_drop, Nat.add_sub_of_le hik, h1]
  have h3 : (((List.ofFn a).take j).drop i).drop (k - i) = ((List.ofFn a).take j).drop k := by
    rw [List.drop_drop, Nat.add_sub_of_le hik]
  rw [← h2, ← h3, List.take_append_drop]

omit [Fintype M] [DecidableEq M] in
private theorem segProd_succ_right {L : ℕ} (a : Fin L → M) {i r : ℕ} (hir : i ≤ r) (hr : r < L) :
    segProd a i (r + 1) = segProd a i r * a ⟨r, hr⟩ := by
  rw [← segProd_mul_segProd a hir (Nat.le_succ r)]
  congr 1
  dsimp only [segProd]
  have htake : (List.ofFn a).take (r + 1) = (List.ofFn a).take r ++ [a ⟨r, hr⟩] := by
    have h := List.take_succ_eq_append_getElem (l := List.ofFn a) (i := r)
      (by simp only [List.length_ofFn]; exact hr)
    rwa [List.getElem_ofFn] at h
  have hlen : ((List.ofFn a).take r).length = r := by
    simp only [List.length_take, List.length_ofFn]
    omega
  rw [htake, List.drop_append_of_le_length hlen.ge, List.drop_eq_nil_iff.2 hlen.le,
    List.nil_append, List.prod_singleton]

omit [Fintype M] [DecidableEq M] in
private theorem segProd_succ_left {L : ℕ} (a : Fin L → M) {u j : ℕ} (huj : u < j) (hj : j ≤ L) :
    segProd a u j = a ⟨u, lt_of_lt_of_le huj hj⟩ * segProd a (u + 1) j := by
  rw [← segProd_mul_segProd a (Nat.le_succ u) huj,
    segProd_succ_right a le_rfl (lt_of_lt_of_le huj hj), segProd_self, one_mul]

private theorem idealRank_segProd_mono_sub {L : ℕ} (a : Fin L → M) {i i' j' j : ℕ}
    (h1 : i ≤ i') (h2 : i' ≤ j') (h3 : j' ≤ j) :
    idealRank (segProd a i j) ≤ idealRank (segProd a i' j') := by
  rw [← segProd_mul_segProd a h1 (h2.trans h3), ← segProd_mul_segProd a h2 h3]
  exact (idealRank_mul_le_right _ _).trans (idealRank_mul_le_left _ _)

private theorem leftIdeal_segProd_eq_of_rank_eq {L : ℕ} (a : Fin L → M) {i u j : ℕ}
    (hiu : i ≤ u) (huj : u ≤ j) (hrk : idealRank (segProd a i j) = idealRank (segProd a u j)) :
    leftIdeal (segProd a i j) = leftIdeal (segProd a u j) := by
  rw [← segProd_mul_segProd a hiu huj]
  exact leftIdeal_eq_of_mul_rank_eq (by rw [segProd_mul_segProd a hiu huj, hrk])

private theorem rightIdeal_segProd_eq_of_rank_eq {L : ℕ} (a : Fin L → M) {i r j : ℕ}
    (hir : i ≤ r) (hrj : r ≤ j) (hrk : idealRank (segProd a i j) = idealRank (segProd a i r)) :
    rightIdeal (segProd a i j) = rightIdeal (segProd a i r) := by
  rw [← segProd_mul_segProd a hir hrj]
  exact rightIdeal_eq_of_mul_rank_eq (by rw [segProd_mul_segProd a hir hrj, hrk])

omit [Fintype M] [DecidableEq M] in
private theorem segProd_eq_one_iff [Finite M] (hM : IsAperiodicMonoid M) {L : ℕ} (a : Fin L → M)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) :
    segProd a i j = 1 ↔ ∀ t : Fin L, i ≤ t.val → t.val < j → a t = 1 := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  constructor
  · intro h1 t hit htj
    have hrk : idealRank (a t) = Fintype.card M := by
      apply le_antisymm (idealRank_le_card _)
      have hsub := idealRank_segProd_mono_sub a hit (Nat.le_succ t.val) htj
      rw [h1, idealRank_one, segProd_succ_right a le_rfl t.isLt, segProd_self, one_mul] at hsub
      exact hsub
    exact (idealRank_eq_card_iff_eq_one hM _).1 hrk
  · intro hall
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    clear hij
    revert hj hall
    induction d with
    | zero => intro _ _; rw [add_zero]; exact segProd_self a i
    | succ d ih =>
      intro hj hall
      rw [← add_assoc, segProd_succ_right a (Nat.le_add_right i d) (by omega),
        ih (by omega) (fun t h1 h2 => hall t h1 (by omega)),
        hall ⟨i + d, by omega⟩ (Nat.le_add_right i d) (by dsimp only; omega), one_mul]

private theorem exists_first_drop {L : ℕ} (a : Fin L → M) {s i j : ℕ}
    (hs : s < Fintype.card M) (hij : i ≤ j) (hle : idealRank (segProd a i j) ≤ s) :
    ∃ r : ℕ, i ≤ r ∧ r < j ∧ s < idealRank (segProd a i r) ∧
      idealRank (segProd a i (r + 1)) ≤ s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero =>
    rw [add_zero, segProd_self, idealRank_one] at hle
    omega
  | succ d ih =>
    by_cases hprev : idealRank (segProd a i (i + d)) ≤ s
    · obtain ⟨r, h1, h2, h3, h4⟩ := ih hprev
      exact ⟨r, h1, by omega, h3, h4⟩
    · exact ⟨i + d, Nat.le_add_right i d, by omega, Nat.lt_of_not_le hprev,
        by rwa [← add_assoc] at hle⟩

private theorem exists_last_drop {L : ℕ} (a : Fin L → M) {s i j : ℕ}
    (hs : s < Fintype.card M) (hij : i ≤ j) (hle : idealRank (segProd a i j) ≤ s) :
    ∃ u : ℕ, i ≤ u ∧ u < j ∧ s < idealRank (segProd a (u + 1) j) ∧
      idealRank (segProd a u j) ≤ s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d generalizing i with
  | zero =>
    rw [add_zero, segProd_self, idealRank_one] at hle
    omega
  | succ d ih =>
    by_cases hnext : idealRank (segProd a (i + 1) (i + (d + 1))) ≤ s
    · have hnext' : idealRank (segProd a (i + 1) ((i + 1) + d)) ≤ s := by
        rwa [show (i + 1) + d = i + (d + 1) by omega]
      obtain ⟨u, h1, h2, h3, h4⟩ := ih (i := i + 1) hnext'
      exact ⟨u, by omega, by omega, by rwa [show i + (d + 1) = (i + 1) + d by omega],
        by rwa [show i + (d + 1) = (i + 1) + d by omega]⟩
    · exact ⟨i, le_rfl, by omega, Nat.lt_of_not_le hnext, hle⟩

private theorem segProd_eq_iff_stratum_mp {L : ℕ} (a : Fin L → M)
    {s : ℕ} (hs : s < Fintype.card M) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L)
    {m : M} (hm : idealRank m = s) (heq : segProd a i j = m) :
    ∃ r : Fin L, i ≤ r.val ∧ r.val < j ∧
      (∃ y : M, idealRank y = s ∧ rightIdeal y = rightIdeal m ∧
        s < idealRank (segProd a i r.val) ∧ segProd a i r.val * a r = y) ∧
      (∃ z : M, idealRank z = s ∧ leftIdeal z = leftIdeal m ∧
        ∃ l : Fin L, l.val < j ∧ s < idealRank (segProd a (l.val + 1) j) ∧
          a l * segProd a (l.val + 1) j = z) ∧
      (∀ t : Fin L, r.val < t.val → t.val < j →
        ∃ y : M, idealRank y ≤ s ∧ idealRank (y * a t) = s ∧
          ∃ u : Fin L, u.val < t.val ∧ s < idealRank (segProd a (u.val + 1) t.val) ∧
            a u * segProd a (u.val + 1) t.val = y) := by
  have hrk_ij : idealRank (segProd a i j) = s := heq ▸ hm
  obtain ⟨r, hir, hrj, hr_gt, hr_le⟩ := exists_first_drop a hs hij hrk_ij.le
  let rFin : Fin L := ⟨r, lt_of_lt_of_le hrj hj⟩
  have hy_rk : idealRank (segProd a i (r + 1)) = s :=
    le_antisymm hr_le (hrk_ij ▸ idealRank_segProd_mono_sub a le_rfl (hir.trans (Nat.le_succ r)) hrj)
  have hy_R : rightIdeal (segProd a i (r + 1)) = rightIdeal m :=
    (heq ▸ rightIdeal_segProd_eq_of_rank_eq a (hir.trans (Nat.le_succ r)) hrj
      (hrk_ij.trans hy_rk.symm)).symm
  obtain ⟨l, hil, hlj, hl_gt, hl_le⟩ := exists_last_drop a hs hij hrk_ij.le
  let lFin : Fin L := ⟨l, lt_of_lt_of_le hlj hj⟩
  have hz_rk : idealRank (segProd a l j) = s :=
    le_antisymm hl_le (hrk_ij ▸ idealRank_segProd_mono_sub a hil (Nat.le_of_lt hlj) le_rfl)
  have hz_L : leftIdeal (segProd a l j) = leftIdeal m :=
    (heq ▸ leftIdeal_segProd_eq_of_rank_eq a hil (Nat.le_of_lt hlj)
      (hrk_ij.trans hz_rk.symm)).symm
  refine ⟨rFin, hir, hrj,
    ⟨segProd a i (r + 1), hy_rk, hy_R, hr_gt, (segProd_succ_right a hir rFin.isLt).symm⟩,
    ⟨segProd a l j, hz_rk, hz_L, lFin, hlj, hl_gt, (segProd_succ_left a hlj hj).symm⟩,
    fun t hrt htj => ?_⟩
  have hrt' : r < t.val := hrt
  have ht_rk : idealRank (segProd a i t.val) = s :=
    le_antisymm
      (hy_rk ▸ idealRank_segProd_mono_sub a le_rfl (hir.trans (Nat.le_succ r)) hrt')
      (hrk_ij ▸ idealRank_segProd_mono_sub a le_rfl (by omega) (Nat.le_of_lt htj))
  have ht1_rk : idealRank (segProd a i (t.val + 1)) = s :=
    le_antisymm
      (ht_rk ▸ idealRank_segProd_mono_sub a le_rfl (by omega) (Nat.le_succ _))
      (hrk_ij ▸ idealRank_segProd_mono_sub a le_rfl (by omega) htj)
  obtain ⟨u, hiu, hut, hu_gt, hu_le⟩ := exists_last_drop a hs (by omega) ht_rk.le
  have hqt_rk : idealRank (segProd a u t.val) = s :=
    le_antisymm hu_le (ht_rk ▸ idealRank_segProd_mono_sub a hiu (Nat.le_of_lt hut) le_rfl)
  have hqt_L : leftIdeal (segProd a i t.val) = leftIdeal (segProd a u t.val) :=
    leftIdeal_segProd_eq_of_rank_eq a hiu (Nat.le_of_lt hut) (ht_rk.trans hqt_rk.symm)
  refine ⟨segProd a u t.val, hu_le, ?_, ⟨u, lt_of_lt_of_le hut (Nat.le_of_lt t.isLt)⟩, hut, hu_gt,
    (segProd_succ_left a hut (Nat.le_of_lt t.isLt)).symm⟩
  rw [← idealRank_mul_eq_of_leftIdeal_eq hqt_L (a t),
    ← segProd_succ_right a (by omega) t.isLt, ht1_rk]

private theorem segProd_eq_iff_stratum_mpr (hM : IsAperiodicMonoid M) {L : ℕ} (a : Fin L → M)
    {s : ℕ} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) {m : M}
    (h : ∃ r : Fin L, i ≤ r.val ∧ r.val < j ∧
      (∃ y : M, idealRank y = s ∧ rightIdeal y = rightIdeal m ∧
        s < idealRank (segProd a i r.val) ∧ segProd a i r.val * a r = y) ∧
      (∃ z : M, idealRank z = s ∧ leftIdeal z = leftIdeal m ∧
        ∃ l : Fin L, l.val < j ∧ s < idealRank (segProd a (l.val + 1) j) ∧
          a l * segProd a (l.val + 1) j = z) ∧
      (∀ t : Fin L, r.val < t.val → t.val < j →
        ∃ y : M, idealRank y ≤ s ∧ idealRank (y * a t) = s ∧
          ∃ u : Fin L, u.val < t.val ∧ s < idealRank (segProd a (u.val + 1) t.val) ∧
            a u * segProd a (u.val + 1) t.val = y)) :
    segProd a i j = m := by
  rcases h with ⟨r, hir, hrj, ⟨y, hy_rk, hy_R, -, hy_eq⟩,
    ⟨z, hz_rk, hz_L, l, hlj, hl_gt, hz_eq⟩, hsteps⟩
  have hprod_r1 : segProd a i (r.val + 1) = y := by rw [segProd_succ_right a hir r.isLt, hy_eq]
  have hrk_all : ∀ k : ℕ, r.val + 1 + k ≤ j → idealRank (segProd a i (r.val + 1 + k)) = s := by
    intro k
    induction k with
    | zero => intro _; rw [add_zero, hprod_r1, hy_rk]
    | succ k ih =>
      intro hk_le
      let tVal := r.val + 1 + k
      have hrt : r.val < tVal := by omega
      have htj : tVal < j := by omega
      let tFin : Fin L := ⟨tVal, lt_of_lt_of_le htj hj⟩
      have ht_rk : idealRank (segProd a i tVal) = s := ih (by omega)
      obtain ⟨q, hq_le, hqa_rk, u, hut, hu_gt, hq_eq⟩ := hsteps tFin hrt htj
      have hq_prod : segProd a u.val tVal = q := by
        rw [segProd_succ_left a hut (Nat.le_of_lt tFin.isLt), hq_eq]
      have hiu : i ≤ u.val := by
        by_contra hlt
        have hsub := idealRank_segProd_mono_sub a (by omega : u.val + 1 ≤ i)
          (hir.trans (Nat.le_of_lt hrt)) le_rfl
        change s < idealRank (segProd a (u.val + 1) tVal) at hu_gt
        omega
      have hq_rk : idealRank (segProd a u.val tVal) = s :=
        le_antisymm (hq_prod ▸ hq_le)
          (ht_rk ▸ idealRank_segProd_mono_sub a hiu (Nat.le_of_lt hut) le_rfl)
      have hL_eq := leftIdeal_segProd_eq_of_rank_eq a hiu (Nat.le_of_lt hut)
        (ht_rk.trans hq_rk.symm)
      rw [show r.val + 1 + (k + 1) = tVal + 1 by omega,
        segProd_succ_right a (hir.trans (Nat.le_of_lt hrt)) tFin.isLt,
        idealRank_mul_eq_of_leftIdeal_eq hL_eq (a tFin), hq_prod, hqa_rk]
  have hrk_ij : idealRank (segProd a i j) = s := by
    have h := hrk_all (j - (r.val + 1)) (by omega)
    rwa [Nat.add_sub_of_le hrj] at h
  have hR_ij : rightIdeal (segProd a i j) = rightIdeal m :=
    (rightIdeal_segProd_eq_of_rank_eq a (hir.trans (Nat.le_succ r.val)) hrj
      (by rw [hrk_ij, hprod_r1, hy_rk])).trans (hprod_r1.symm ▸ hy_R)
  have hil : i ≤ l.val := by
    by_contra hlt
    have hsub := idealRank_segProd_mono_sub a (by omega : l.val + 1 ≤ i) hij le_rfl
    omega
  have hprod_lj : segProd a l.val j = z := by rw [segProd_succ_left a hlj hj, hz_eq]
  have hL_ij : leftIdeal (segProd a i j) = leftIdeal m :=
    (leftIdeal_segProd_eq_of_rank_eq a hil (Nat.le_of_lt hlj)
      (by rw [hrk_ij, hprod_lj, hz_rk])).trans (hprod_lj.symm ▸ hz_L)
  exact eq_of_leftIdeal_eq_rightIdeal_eq hM hL_ij hR_ij

private theorem segProd_eq_iff_stratum (hM : IsAperiodicMonoid M) {L : ℕ} (a : Fin L → M)
    {s : ℕ} (hs : s < Fintype.card M) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L)
    {m : M} (hm : idealRank m = s) :
    segProd a i j = m ↔
      ∃ r : Fin L, i ≤ r.val ∧ r.val < j ∧
        (∃ y : M, idealRank y = s ∧ rightIdeal y = rightIdeal m ∧
          s < idealRank (segProd a i r.val) ∧ segProd a i r.val * a r = y) ∧
        (∃ z : M, idealRank z = s ∧ leftIdeal z = leftIdeal m ∧
          ∃ l : Fin L, l.val < j ∧ s < idealRank (segProd a (l.val + 1) j) ∧
            a l * segProd a (l.val + 1) j = z) ∧
        (∀ t : Fin L, r.val < t.val → t.val < j →
          ∃ y : M, idealRank y ≤ s ∧ idealRank (y * a t) = s ∧
            ∃ u : Fin L, u.val < t.val ∧ s < idealRank (segProd a (u.val + 1) t.val) ∧
              a u * segProd a (u.val + 1) t.val = y) :=
  ⟨segProd_eq_iff_stratum_mp a hs hij hj hm, segProd_eq_iff_stratum_mpr hM a hij hj⟩

end IdealStratification

/-! #### 4b. Unbounded fan-in `AC⁰` circuit combinators and ideal-stratified compiler -/

section UnboundedCombinators

/-- Single-gate `OR` over a `Finset` of wire indices. -/
private noncomputable def unbOrSet {B : ℕ} {α : Type*} (S : Finset α) (wire : α → Fin B) :
    Circuit Unbounded.signature B 1 :=
  Circuit.oneGate (σ := Unbounded.signature) (.or #S) fun k => wire (S.equivFin.symm k).val

private theorem eval_unbOrSet {B : ℕ} {α : Type*} (S : Finset α) (wire : α → Fin B)
    (x : BitString B) (o : Fin 1) :
    (unbOrSet S wire).eval Unbounded.interpretation x o =
      decide (∃ a ∈ S, x (wire a) = true) := by
  rw [unbOrSet, Circuit.eval_oneGate, Unbounded.interpretation_or, Bool.eq_iff_iff,
    decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(S.equivFin.symm k).val, (S.equivFin.symm k).property, hk⟩
  · rintro ⟨a, ha, hxa⟩
    refine ⟨S.equivFin ⟨a, ha⟩, ?_⟩
    simpa only [Equiv.symm_apply_apply] using hxa

private theorem size_unbOrSet {B : ℕ} {α : Type*} (S : Finset α) (wire : α → Fin B) :
    (unbOrSet S wire).size = 1 := rfl

private theorem depth_unbOrSet {B : ℕ} {α : Type*} (S : Finset α) (wire : α → Fin B) :
    (unbOrSet S wire).depth = 1 := Circuit.depth_oneGate _ _

/-- Single-gate `AND` over a `List` of wire indices. -/
private def unbAndList {B : ℕ} (ws : List (Fin B)) : Circuit Unbounded.signature B 1 :=
  Circuit.oneGate (σ := Unbounded.signature) (.and ws.length) fun k => ws[k.val]

private theorem eval_unbAndList {B : ℕ} (ws : List (Fin B)) (x : BitString B) (o : Fin 1) :
    (unbAndList ws).eval Unbounded.interpretation x o =
      decide (∀ w ∈ ws, x w = true) := by
  rw [unbAndList, Circuit.eval_oneGate, Unbounded.interpretation_and, Bool.eq_iff_iff,
    decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · intro h w hw
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    exact h ⟨k, hk⟩
  · intro h k
    exact h ws[k.val] (List.getElem_mem k.isLt)

private theorem size_unbAndList {B : ℕ} (ws : List (Fin B)) : (unbAndList ws).size = 1 := rfl

private theorem depth_unbAndList {B : ℕ} (ws : List (Fin B)) : (unbAndList ws).depth = 1 :=
  Circuit.depth_oneGate _ _

/-- Two-level `OR`-of-`AND`s over a `Finset` of clause indices `S`, each reading a list of wires.
Has depth `≤ 2` and size `#S + 1`. -/
private noncomputable def unbOrOfAnds {B : ℕ} {α : Type*} (S : Finset α)
    (clause : α → List (Fin B)) : Circuit Unbounded.signature B 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) (.or #S) id).comp
    (Circuit.pi fun k : Fin #S => unbAndList (clause (S.equivFin.symm k).val))

private theorem eval_unbOrOfAnds {B : ℕ} {α : Type*} (S : Finset α) (clause : α → List (Fin B))
    (x : BitString B) (o : Fin 1) :
    (unbOrOfAnds S clause).eval Unbounded.interpretation x o =
      decide (∃ a ∈ S, ∀ w ∈ clause a, x w = true) := by
  rw [unbOrOfAnds, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
    Unbounded.interpretation_or, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨k, hk⟩
    dsimp only at hk
    rw [eval_unbAndList, decide_eq_true_iff] at hk
    exact ⟨(S.equivFin.symm k).val, (S.equivFin.symm k).property, hk⟩
  · rintro ⟨a, ha, hall⟩
    refine ⟨S.equivFin ⟨a, ha⟩, ?_⟩
    dsimp only
    rw [eval_unbAndList, decide_eq_true_iff]
    simpa only [id_eq, Equiv.symm_apply_apply] using hall

private theorem size_unbOrOfAnds {B : ℕ} {α : Type*} (S : Finset α) (clause : α → List (Fin B)) :
    (unbOrOfAnds S clause).size = #S + 1 := by
  rw [unbOrOfAnds, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi]
  simp only [size_unbAndList, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]

private theorem depth_unbOrOfAnds_le {B : ℕ} {α : Type*} (S : Finset α)
    (clause : α → List (Fin B)) : (unbOrOfAnds S clause).depth ≤ 2 := by
  have h1 := Circuit.depth_comp_le
    (Circuit.oneGate (σ := Unbounded.signature) (.or #S) id)
    (Circuit.pi fun k : Fin #S => unbAndList (clause (S.equivFin.symm k).val))
  have h2 : (Circuit.oneGate (σ := Unbounded.signature) (.or #S) id).depth = 1 :=
    Circuit.depth_oneGate _ _
  have h3 : (Circuit.pi fun k : Fin #S => unbAndList (clause (S.equivFin.symm k).val)).depth ≤ 1 :=
    Circuit.depth_pi_le _ fun _ => (depth_unbAndList _).le
  change (unbOrOfAnds S clause).depth ≤ 2
  unfold unbOrOfAnds
  omega

/-- Indicator circuit on `n` input bits testing `I.eval x = m`, of depth `≤ 1` and size `≤ 1`. -/
private def instrEqCirc [DecidableEq M] {n : ℕ} (I : Instruction (Fin n) Bool M) (m : M) :
    Circuit Unbounded.signature n 1 :=
  if I.select true = m then
    if I.select false = m then Unbounded.constCircuit (Signature.Hom.id _) true
    else Circuit.wiring Unbounded.signature fun _ => I.var
  else
    if I.select false = m then
      Unbounded.notCircuit (Signature.Hom.id _) (Circuit.wiring Unbounded.signature fun _ => I.var)
    else Unbounded.constCircuit (Signature.Hom.id _) false

omit [Monoid M] in
private theorem eval_instrEqCirc [DecidableEq M] {n : ℕ} (I : Instruction (Fin n) Bool M) (m : M)
    (x : BitString n) (o : Fin 1) :
    (instrEqCirc I m).eval Unbounded.interpretation x o = decide (I.eval x = m) := by
  unfold instrEqCirc
  split_ifs with ht hf hf
  · rw [Unbounded.eval_constCircuit]
    cases hx : x I.var
    · exact (decide_eq_true (by simp only [Instruction.eval, hx, hf])).symm
    · exact (decide_eq_true (by simp only [Instruction.eval, hx, ht])).symm
  · change x I.var = decide (I.eval x = m)
    cases hx : x I.var
    · exact (decide_eq_false (by simp only [Instruction.eval, hx]; exact hf)).symm
    · exact (decide_eq_true (by simp only [Instruction.eval, hx, ht])).symm
  · rw [Unbounded.eval_notCircuit]
    change (!x I.var) = decide (I.eval x = m)
    cases hx : x I.var
    · exact (decide_eq_true (by simp only [Instruction.eval, hx, hf])).symm
    · exact (decide_eq_false (by simp only [Instruction.eval, hx]; exact ht)).symm
  · rw [Unbounded.eval_constCircuit]
    cases hx : x I.var
    · exact (decide_eq_false (by simp only [Instruction.eval, hx]; exact hf)).symm
    · exact (decide_eq_false (by simp only [Instruction.eval, hx]; exact ht)).symm

omit [Monoid M] in
private theorem size_instrEqCirc_le [DecidableEq M] {n : ℕ} (I : Instruction (Fin n) Bool M)
    (m : M) : (instrEqCirc I m).size ≤ 1 := by
  unfold instrEqCirc
  split_ifs <;> simp only [Unbounded.size_constCircuit, Circuit.size_wiring,
    Unbounded.size_notCircuit, Nat.zero_le, le_rfl, zero_add]

omit [Monoid M] in
private theorem depth_instrEqCirc_le [DecidableEq M] {n : ℕ} (I : Instruction (Fin n) Bool M)
    (m : M) : (instrEqCirc I m).depth ≤ 1 := by
  unfold instrEqCirc
  split_ifs
  · exact Unbounded.depth_constCircuit_le true
  · rw [Circuit.depth_wiring]; exact Nat.zero_le 1
  · exact (Unbounded.depth_notCircuit_le _).trans (by rw [Circuit.depth_wiring])
  · exact Unbounded.depth_constCircuit_le false

private theorem eval_pi_equiv {α : Type*} [Fintype α] {n : ℕ}
    (e : α ≃ Fin (Fintype.card α)) (f : α → Circuit Unbounded.signature n 1)
    (x : BitString n) (a : α) :
    (Circuit.pi fun idx => f (e.symm idx)).eval Unbounded.interpretation x (e a) =
      (f a).eval Unbounded.interpretation x 0 := by
  rw [Circuit.eval_pi]
  simp only [Equiv.symm_apply_apply]

private theorem size_pi_equiv {α : Type*} [Fintype α] {n : ℕ}
    (e : α ≃ Fin (Fintype.card α)) (f : α → Circuit Unbounded.signature n 1) :
    (Circuit.pi fun idx => f (e.symm idx)).size = ∑ a : α, (f a).size := by
  rw [Circuit.size_pi, Equiv.sum_comp e.symm (fun a => (f a).size)]

private theorem card_fiber_filter_sum_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (P : α → Prop) [DecidablePred P] :
    (∑ y : β, #(Finset.univ.filter fun p : α => P p ∧ f p = y)) ≤ Fintype.card α := by
  have hle : (∑ y : β, #(Finset.univ.filter fun p : α => P p ∧ f p = y)) ≤
      ∑ y : β, #(Finset.univ.filter fun p : α => f p = y) :=
    Finset.sum_le_sum fun y _ => Finset.card_le_card fun p hp =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2.2⟩
  refine hle.trans ?_
  rw [← Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), Finset.card_univ]

private theorem eval_unbOrOfAnds_two {α : Type*} {n : ℕ} (S : Finset α)
    (w₁ w₂ : α → Fin n) (v : BitString n) :
    (unbOrOfAnds S fun p => [w₁ p, w₂ p]).eval Unbounded.interpretation v 0 =
      decide (∃ p ∈ S, v (w₁ p) = true ∧ v (w₂ p) = true) := by
  rw [eval_unbOrOfAnds, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨p, hp, hall⟩
    exact ⟨p, hp, hall _ List.mem_cons_self, hall _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · rintro ⟨p, hp, h1, h2⟩
    refine ⟨p, hp, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact h1
    · exact h2

end UnboundedCombinators

/-- Shared wire bus type across ideal-rank strata for a length-`L` program over `M`. -/
private abbrev AperiodicBus (M : Type*) (L : ℕ) : Type _ :=
  (Fin L × M) ⊕ (Fin (L + 1) × Fin (L + 1) × M)

/-- Stratum invariant for a multi-output circuit on `AperiodicBus M L` at ideal-rank threshold
`thresh`. -/
private def GoodAtStratum {M : Type*} [Monoid M] [Fintype M] [DecidableEq M] {n L : ℕ}
    (e0 : AperiodicBus M L ≃ Fin (Fintype.card (AperiodicBus M L)))
    (aFn : BitString n → Fin L → M) (thresh : ℕ)
    (C : Circuit Unbounded.signature n (Fintype.card (AperiodicBus M L))) : Prop :=
  ∀ x : BitString n,
    (∀ (t : Fin L) (m : M),
      C.eval Unbounded.interpretation x (e0 (Sum.inl (t, m))) = decide (aFn x t = m)) ∧
    (∀ (i j : Fin (L + 1)) (m : M),
      C.eval Unbounded.interpretation x (e0 (Sum.inr (i, j, m))) =
        decide (i.val ≤ j.val ∧ thresh ≤ idealRank m ∧ segProd (aFn x) i.val j.val = m))

private theorem aperiodic_base_layer {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (hM : IsAperiodicMonoid M) {n : ℕ} (P : MonoidProgram (Fin n) Bool M)
    (e0 : AperiodicBus M P.toList.length ≃
      Fin (Fintype.card (AperiodicBus M P.toList.length))) :
    ∃ baseCirc : Circuit Unbounded.signature n (Fintype.card (AperiodicBus M P.toList.length)),
      GoodAtStratum e0 (fun x t => (P.toList[t.val]).eval x) (Fintype.card M) baseCirc ∧
      baseCirc.depth ≤ 2 ∧
      baseCirc.size ≤ P.toList.length * Fintype.card M +
        (P.toList.length + 1) * (P.toList.length + 1) * Fintype.card M := by
  classical
  let L : ℕ := P.toList.length
  let cM : ℕ := Fintype.card M
  let aFn : BitString n → Fin L → M := fun x t => (P.toList[t.val]).eval x
  let eEq : (Fin L × M) ≃ Fin (Fintype.card (Fin L × M)) := Fintype.equivFin (Fin L × M)
  let eqLayer : Circuit Unbounded.signature n (Fintype.card (Fin L × M)) :=
    Circuit.pi fun idx => instrEqCirc (P.toList[(eEq.symm idx).1.val]) (eEq.symm idx).2
  have heqLayer_eval (x : BitString n) (t : Fin L) (m : M) :
      eqLayer.eval Unbounded.interpretation x (eEq (t, m)) = decide (aFn x t = m) := by
    rw [eval_pi_equiv eEq (fun p => instrEqCirc (P.toList[p.1.val]) p.2)]
    exact eval_instrEqCirc (P.toList[t.val]) m x 0
  have heqLayer_depth : eqLayer.depth ≤ 1 := Circuit.depth_pi_le _ fun _ => depth_instrEqCirc_le _ _
  have heqLayer_size : eqLayer.size ≤ L * cM := by
    rw [size_pi_equiv eEq (fun p => instrEqCirc (P.toList[p.1.val]) p.2)]
    refine (Finset.sum_le_sum fun _ _ => size_instrEqCirc_le _ _).trans ?_
    simp [cM]
  let baseTopGate : AperiodicBus M L → Circuit Unbounded.signature (Fintype.card (Fin L × M)) 1
    | Sum.inl p => Circuit.wiring Unbounded.signature fun _ => eEq p
    | Sum.inr (i, j, m) =>
      if i.val ≤ j.val ∧ m = 1 then
        unbAndList (((List.finRange L).filter fun t => i.val ≤ t.val ∧ t.val < j.val).map
          fun t => eEq (t, 1))
      else Unbounded.constCircuit (Signature.Hom.id _) false
  let baseTop := Circuit.pi fun idx => baseTopGate (e0.symm idx)
  refine ⟨baseTop.comp eqLayer, fun x => ⟨fun t m => ?_, fun i j m => ?_⟩, ?_, ?_⟩
  · rw [Circuit.eval_comp, eval_pi_equiv e0 baseTopGate]
    exact heqLayer_eval x t m
  · rw [Circuit.eval_comp, eval_pi_equiv e0 baseTopGate]
    dsimp only [baseTopGate]
    split_ifs with hijm
    · obtain ⟨hij, rfl⟩ := hijm
      rw [eval_unbAndList, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
        segProd_eq_one_iff hM (aFn x) hij (Nat.le_of_lt_succ j.isLt)]
      constructor
      · intro hall
        refine ⟨hij, idealRank_one.ge, fun t hit htj => ?_⟩
        have hmem : eEq (t, 1) ∈ ((List.finRange L).filter
            fun t => i.val ≤ t.val ∧ t.val < j.val).map fun t => eEq (t, 1) :=
          List.mem_map.2
            ⟨t, List.mem_filter.2 ⟨List.mem_finRange t, decide_eq_true ⟨hit, htj⟩⟩, rfl⟩
        simpa only [heqLayer_eval, decide_eq_true_iff] using hall _ hmem
      · rintro ⟨-, -, hall⟩ w hw
        obtain ⟨t, ht_mem, rfl⟩ := List.mem_map.1 hw
        have hc := decide_eq_true_iff.1 (List.mem_filter.1 ht_mem).2
        simpa only [heqLayer_eval, decide_eq_true_iff] using hall t hc.1 hc.2
    · rw [Unbounded.eval_constCircuit]
      symm
      refine decide_eq_false fun ⟨hij, hrk, _⟩ => hijm ⟨hij, ?_⟩
      exact (idealRank_eq_card_iff_eq_one hM m).1 (le_antisymm (idealRank_le_card m) hrk)
  · refine (Circuit.depth_comp_le baseTop eqLayer).trans ?_
    have htop_d : baseTop.depth ≤ 1 := Circuit.depth_pi_le _ fun idx => by
      rcases e0.symm idx with _ | ⟨i, j, m⟩
      · dsimp only [baseTopGate]
        rw [Circuit.depth_wiring]
        exact Nat.zero_le 1
      · dsimp only [baseTopGate]
        split_ifs
        · exact (depth_unbAndList _).le
        · exact Unbounded.depth_constCircuit_le false
    omega
  · rw [Circuit.size_comp, size_pi_equiv e0 baseTopGate, Fintype.sum_sum_type]
    have hleft : (∑ p : Fin L × M, (baseTopGate (Sum.inl p)).size) = 0 := by
      simp [baseTopGate]
    have hright : (∑ p : Fin (L + 1) × Fin (L + 1) × M, (baseTopGate (Sum.inr p)).size) ≤
        (L + 1) * (L + 1) * cM :=
      calc ∑ p : Fin (L + 1) × Fin (L + 1) × M, (baseTopGate (Sum.inr p)).size
          ≤ ∑ _p : Fin (L + 1) × Fin (L + 1) × M, 1 := Finset.sum_le_sum fun p _ => by
            rcases p with ⟨i, j, m⟩
            dsimp only [baseTopGate]
            split_ifs <;> simp [size_unbAndList]
        _ = (L + 1) * (L + 1) * cM := by simp [cM, mul_assoc]
    rw [hleft, zero_add]
    exact Nat.add_le_add heqLayer_size hright

private abbrev AperiodicBus1 (M : Type*) (L : ℕ) : Type _ :=
  AperiodicBus M L ⊕ (Fin (L + 1) × M) ⊕ (Fin (L + 1) × Fin L × M)

private abbrev AperiodicBus2 (M : Type*) (L : ℕ) : Type _ :=
  AperiodicBus M L ⊕ Fin L ⊕ (Fin (L + 1) × Fin L × M) ⊕ (Fin (L + 1) × M)

private theorem aperiodic_step_sub1 {M : Type*} [Monoid M] [Fintype M] [DecidableEq M] {n L : ℕ}
    (e0 : AperiodicBus M L ≃ Fin (Fintype.card (AperiodicBus M L)))
    (e1 : AperiodicBus1 M L ≃ Fin (Fintype.card (AperiodicBus1 M L)))
    (aFn : BitString n → Fin L → M) (s : ℕ) :
    let cM := Fintype.card M
    ∃ sub1 : Circuit Unbounded.signature
        (Fintype.card (AperiodicBus M L)) (Fintype.card (AperiodicBus1 M L)),
      sub1.depth ≤ 2 ∧
      sub1.size ≤ (L + 1) * (L * cM ^ 2 + cM) + (L + 1) * L * (cM ^ 2 + cM) ∧
      ∀ (prev : Circuit Unbounded.signature n (Fintype.card (AperiodicBus M L))),
        GoodAtStratum e0 aFn (s + 1) prev →
        ∀ x : BitString n,
          (∀ b0, (sub1.comp prev).eval Unbounded.interpretation x (e1 (Sum.inl b0)) =
            prev.eval Unbounded.interpretation x (e0 b0)) ∧
          (∀ (t : Fin (L + 1)) (y : M),
            (sub1.comp prev).eval Unbounded.interpretation x (e1 (Sum.inr (Sum.inl (t, y)))) =
              decide (∃ u : Fin L, u.val < t.val ∧
                s < idealRank (segProd (aFn x) (u.val + 1) t.val) ∧
                aFn x u * segProd (aFn x) (u.val + 1) t.val = y)) ∧
          (∀ (i : Fin (L + 1)) (r : Fin L) (y : M), i.val ≤ r.val →
            (sub1.comp prev).eval Unbounded.interpretation x (e1 (Sum.inr (Sum.inr (i, r, y)))) =
              decide (s < idealRank (segProd (aFn x) i.val r.val) ∧
                segProd (aFn x) i.val r.val * aFn x r = y)) := by
  classical
  set cM := Fintype.card M
  let qFilt (t : Fin (L + 1)) (y : M) : Finset (Fin L × M × M) :=
    Finset.univ.filter fun p => (p.1.val < t.val ∧ s < idealRank p.2.1) ∧ p.2.2 * p.2.1 = y
  let pLFilt (y : M) : Finset (M × M) :=
    Finset.univ.filter fun p => s < idealRank p.1 ∧ p.1 * p.2 = y
  let sub1Gate : AperiodicBus1 M L →
      Circuit Unbounded.signature (Fintype.card (AperiodicBus M L)) 1
    | Sum.inl b0 => Circuit.wiring Unbounded.signature fun _ => e0 b0
    | Sum.inr (Sum.inl (t, y)) =>
      unbOrOfAnds (qFilt t y) fun p =>
        [e0 (Sum.inr (⟨p.1.val + 1, by omega⟩, t, p.2.1)), e0 (Sum.inl (p.1, p.2.2))]
    | Sum.inr (Sum.inr (i, r, y)) =>
      unbOrOfAnds (pLFilt y) fun p =>
        [e0 (Sum.inr (i, ⟨r.val, by omega⟩, p.1)), e0 (Sum.inl (r, p.2))]
  let sub1 := Circuit.pi fun idx => sub1Gate (e1.symm idx)
  refine ⟨sub1, ?_, ?_, fun prev hprev x => ?_⟩
  · refine Circuit.depth_pi_le _ fun idx => ?_
    rcases e1.symm idx with _ | ⟨_, _⟩ | ⟨_, _, _⟩
    · dsimp only [sub1Gate]
      rw [Circuit.depth_wiring]
      exact Nat.zero_le 2
    · exact depth_unbOrOfAnds_le _ _
    · exact depth_unbOrOfAnds_le _ _
  · have h0 : (∑ b0 : AperiodicBus M L, (sub1Gate (Sum.inl b0)).size) = 0 := by simp [sub1Gate]
    rw [size_pi_equiv e1 sub1Gate, Fintype.sum_sum_type, h0, zero_add, Fintype.sum_sum_type]
    have hq : (∑ p : Fin (L + 1) × M, (sub1Gate (Sum.inr (Sum.inl p))).size) ≤
        (L + 1) * (L * cM ^ 2 + cM) := by
      rw [Fintype.sum_prod_type]
      calc ∑ t : Fin (L + 1), ∑ y : M, (sub1Gate (Sum.inr (Sum.inl (t, y)))).size
          ≤ ∑ _t : Fin (L + 1), (L * cM ^ 2 + cM) := Finset.sum_le_sum fun t _ => by
            simp only [sub1Gate, size_unbOrOfAnds, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, smul_eq_mul, mul_one]
            have hfib := card_fiber_filter_sum_le (f := fun p : Fin L × M × M => p.2.2 * p.2.1)
              (P := fun p => p.1.val < t.val ∧ s < idealRank p.2.1)
            simp only [Fintype.card_prod, Fintype.card_fin] at hfib
            simpa only [sq] using Nat.add_le_add_right hfib cM
        _ = (L + 1) * (L * cM ^ 2 + cM) := by simp
    have hpL : (∑ p : Fin (L + 1) × Fin L × M, (sub1Gate (Sum.inr (Sum.inr p))).size) ≤
        (L + 1) * L * (cM ^ 2 + cM) := by
      rw [Fintype.sum_prod_type]
      calc ∑ i : Fin (L + 1), ∑ p : Fin L × M, (sub1Gate (Sum.inr (Sum.inr (i, p)))).size
          ≤ ∑ _i : Fin (L + 1), (L * (cM ^ 2 + cM)) := Finset.sum_le_sum fun i _ => by
            rw [Fintype.sum_prod_type]
            calc ∑ r : Fin L, ∑ y : M, (sub1Gate (Sum.inr (Sum.inr (i, r, y)))).size
                ≤ ∑ _r : Fin L, (cM ^ 2 + cM) := Finset.sum_le_sum fun r _ => by
                  simp only [sub1Gate, size_unbOrOfAnds, Finset.sum_add_distrib, Finset.sum_const,
                    Finset.card_univ, smul_eq_mul, mul_one]
                  have hfib := card_fiber_filter_sum_le (f := fun p : M × M => p.1 * p.2)
                    (P := fun p => s < idealRank p.1)
                  simp only [Fintype.card_prod] at hfib
                  simpa only [sq] using Nat.add_le_add_right hfib cM
              _ = L * (cM ^ 2 + cM) := by simp
        _ = (L + 1) * L * (cM ^ 2 + cM) := by simp [mul_assoc]
    exact Nat.add_le_add hq hpL
  · obtain ⟨hprev_eq, hprev_W⟩ := hprev x
    refine ⟨fun b0 => by rw [Circuit.eval_comp, eval_pi_equiv e1 sub1Gate]; rfl,
      fun t y => ?_, fun i r y hir => ?_⟩
    · rw [Circuit.eval_comp, eval_pi_equiv e1 sub1Gate]
      dsimp only [sub1Gate]
      rw [eval_unbOrOfAnds_two, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨⟨u, m₁, m₂⟩, hp_mem, h1, h2⟩
        have hp := (Finset.mem_filter.1 hp_mem).2
        rw [hprev_W, decide_eq_true_iff] at h1
        rw [hprev_eq, decide_eq_true_iff] at h2
        exact ⟨u, hp.1.1, h1.2.2 ▸ hp.1.2, by rw [h2, h1.2.2]; exact hp.2⟩
      · rintro ⟨u, hut, hgt, heq⟩
        refine ⟨(u, segProd (aFn x) (u.val + 1) t.val, aFn x u),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hut, hgt⟩, heq⟩, ?_, ?_⟩
        · rw [hprev_W, decide_eq_true_iff]
          exact ⟨hut, hgt, rfl⟩
        · rw [hprev_eq, decide_eq_true_iff]
    · rw [Circuit.eval_comp, eval_pi_equiv e1 sub1Gate]
      dsimp only [sub1Gate]
      rw [eval_unbOrOfAnds_two, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨⟨m₁, m₂⟩, hp_mem, h1, h2⟩
        have hp := (Finset.mem_filter.1 hp_mem).2
        rw [hprev_W, decide_eq_true_iff] at h1
        rw [hprev_eq, decide_eq_true_iff] at h2
        exact ⟨h1.2.2 ▸ hp.1, by rw [h1.2.2, h2]; exact hp.2⟩
      · rintro ⟨hgt, heq⟩
        refine ⟨(segProd (aFn x) i.val r.val, aFn x r),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt, heq⟩, ?_, ?_⟩
        · rw [hprev_W, decide_eq_true_iff]
          exact ⟨hir, hgt, rfl⟩
        · rw [hprev_eq, decide_eq_true_iff]

private theorem aperiodic_step_sub2 {M : Type*} [Monoid M] [Fintype M] [DecidableEq M] {n L : ℕ}
    (e1 : AperiodicBus1 M L ≃ Fin (Fintype.card (AperiodicBus1 M L)))
    (e2 : AperiodicBus2 M L ≃ Fin (Fintype.card (AperiodicBus2 M L)))
    (aFn : BitString n → Fin L → M) (s : ℕ) :
    let cM := Fintype.card M
    ∃ sub2 : Circuit Unbounded.signature
        (Fintype.card (AperiodicBus1 M L)) (Fintype.card (AperiodicBus2 M L)),
      sub2.depth ≤ 2 ∧
      sub2.size ≤ L * (cM ^ 2 + 1) + (L + 1) * L * cM + (L + 1) * cM ∧
      ∀ (x : BitString n) (v1 : BitString (Fintype.card (AperiodicBus1 M L))),
        (∀ t m, v1 (e1 (Sum.inl (Sum.inl (t, m)))) = decide (aFn x t = m)) →
        (∀ (t : Fin (L + 1)) (y : M),
          v1 (e1 (Sum.inr (Sum.inl (t, y)))) =
            decide (∃ u : Fin L, u.val < t.val ∧
              s < idealRank (segProd (aFn x) (u.val + 1) t.val) ∧
              aFn x u * segProd (aFn x) (u.val + 1) t.val = y)) →
        (∀ (i : Fin (L + 1)) (r : Fin L) (y : M), i.val ≤ r.val →
          v1 (e1 (Sum.inr (Sum.inr (i, r, y)))) =
            decide (s < idealRank (segProd (aFn x) i.val r.val) ∧
              segProd (aFn x) i.val r.val * aFn x r = y)) →
        let v2 := sub2.eval Unbounded.interpretation v1
        (∀ b0, v2 (e2 (Sum.inl b0)) = v1 (e1 (Sum.inl b0))) ∧
        (∀ t : Fin L, v2 (e2 (Sum.inr (Sum.inl t))) =
          decide (∃ y : M, idealRank y ≤ s ∧ idealRank (y * aFn x t) = s ∧
            ∃ u : Fin L, u.val < t.val ∧ s < idealRank (segProd (aFn x) (u.val + 1) t.val) ∧
              aFn x u * segProd (aFn x) (u.val + 1) t.val = y)) ∧
        (∀ (i : Fin (L + 1)) (r : Fin L) (m : M), i.val ≤ r.val →
          v2 (e2 (Sum.inr (Sum.inr (Sum.inl (i, r, m))))) =
            decide (∃ y : M, idealRank y = s ∧ rightIdeal y = rightIdeal m ∧
              s < idealRank (segProd (aFn x) i.val r.val) ∧
              segProd (aFn x) i.val r.val * aFn x r = y)) ∧
        (∀ (j : Fin (L + 1)) (m : M),
          v2 (e2 (Sum.inr (Sum.inr (Sum.inr (j, m))))) =
            decide (∃ z : M, idealRank z = s ∧ leftIdeal z = leftIdeal m ∧
              ∃ l : Fin L, l.val < j.val ∧ s < idealRank (segProd (aFn x) (l.val + 1) j.val) ∧
                aFn x l * segProd (aFn x) (l.val + 1) j.val = z)) := by
  classical
  set cM := Fintype.card M
  let okFilt : Finset (M × M) :=
    Finset.univ.filter fun p => idealRank p.1 ≤ s ∧ idealRank (p.1 * p.2) = s
  let rightFilt (m : M) : Finset M :=
    Finset.univ.filter fun y => idealRank y = s ∧ rightIdeal y = rightIdeal m
  let leftFilt (m : M) : Finset M :=
    Finset.univ.filter fun z => idealRank z = s ∧ leftIdeal z = leftIdeal m
  let sub2Gate : AperiodicBus2 M L →
      Circuit Unbounded.signature (Fintype.card (AperiodicBus1 M L)) 1
    | Sum.inl b0 => Circuit.wiring Unbounded.signature fun _ => e1 (Sum.inl b0)
    | Sum.inr (Sum.inl t) =>
      unbOrOfAnds okFilt fun p =>
        [e1 (Sum.inr (Sum.inl (⟨t.val, by omega⟩, p.1))), e1 (Sum.inl (Sum.inl (t, p.2)))]
    | Sum.inr (Sum.inr (Sum.inl (i, r, m))) =>
      unbOrSet (rightFilt m) fun y => e1 (Sum.inr (Sum.inr (i, r, y)))
    | Sum.inr (Sum.inr (Sum.inr (j, m))) =>
      unbOrSet (leftFilt m) fun z => e1 (Sum.inr (Sum.inl (j, z)))
  let sub2 := Circuit.pi fun idx => sub2Gate (e2.symm idx)
  refine ⟨sub2, ?_, ?_, fun x v1 hv1_eq hv1_qIs hv1_pLAt => ?_⟩
  · refine Circuit.depth_pi_le _ fun idx => ?_
    rcases e2.symm idx with _ | _ | ⟨_, _, _⟩ | ⟨_, _⟩
    · dsimp only [sub2Gate]
      rw [Circuit.depth_wiring]
      exact Nat.zero_le 2
    · exact depth_unbOrOfAnds_le _ _
    · dsimp only [sub2Gate]
      rw [depth_unbOrSet]
      omega
    · dsimp only [sub2Gate]
      rw [depth_unbOrSet]
      omega
  · have h0 : (∑ b0 : AperiodicBus M L, (sub2Gate (Sum.inl b0)).size) = 0 := by simp [sub2Gate]
    rw [size_pi_equiv e2 sub2Gate, Fintype.sum_sum_type, h0, zero_add, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    have hok : (∑ t : Fin L, (sub2Gate (Sum.inr (Sum.inl t))).size) ≤ L * (cM ^ 2 + 1) := by
      have hcard : #okFilt ≤ cM ^ 2 := by
        simpa [sq, cM] using Finset.card_le_univ okFilt
      simp only [sub2Gate, size_unbOrOfAnds, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      exact Nat.mul_le_mul_left L (Nat.add_le_add_right hcard 1)
    have hpLR : (∑ p : Fin (L + 1) × Fin L × M,
        (sub2Gate (Sum.inr (Sum.inr (Sum.inl p)))).size) = (L + 1) * L * cM := by
      simp [sub2Gate, size_unbOrSet, cM, mul_assoc]
    have hqL : (∑ p : Fin (L + 1) × M,
        (sub2Gate (Sum.inr (Sum.inr (Sum.inr p)))).size) = (L + 1) * cM := by
      simp [sub2Gate, size_unbOrSet, cM]
    rw [hpLR, hqL]
    omega
  · refine ⟨fun b0 => by rw [eval_pi_equiv e2 sub2Gate]; rfl, fun t => ?_,
      fun i r m hir => ?_, fun j m => ?_⟩
    · rw [eval_pi_equiv e2 sub2Gate]
      dsimp only [sub2Gate]
      rw [eval_unbOrOfAnds_two, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨⟨y, m₃⟩, hp_mem, h1, h2⟩
        have hp := (Finset.mem_filter.1 hp_mem).2
        rw [hv1_qIs, decide_eq_true_iff] at h1
        rw [hv1_eq, decide_eq_true_iff] at h2
        exact ⟨y, hp.1, h2 ▸ hp.2, h1⟩
      · rintro ⟨y, hy_le, hya_rk, hu⟩
        refine ⟨(y, aFn x t), Finset.mem_filter.2 ⟨Finset.mem_univ _, hy_le, hya_rk⟩, ?_, ?_⟩
        · rw [hv1_qIs, decide_eq_true_iff]
          exact hu
        · rw [hv1_eq, decide_eq_true_iff]
    · rw [eval_pi_equiv e2 sub2Gate]
      dsimp only [sub2Gate]
      rw [eval_unbOrSet, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨y, hy_mem, hy_val⟩
        have hy := (Finset.mem_filter.1 hy_mem).2
        rw [hv1_pLAt i r y hir, decide_eq_true_iff] at hy_val
        exact ⟨y, hy.1, hy.2, hy_val.1, hy_val.2⟩
      · rintro ⟨y, hy_rk, hy_R, hgt, heq⟩
        refine ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy_rk, hy_R⟩, ?_⟩
        rw [hv1_pLAt i r y hir, decide_eq_true_iff]
        exact ⟨hgt, heq⟩
    · rw [eval_pi_equiv e2 sub2Gate]
      dsimp only [sub2Gate]
      rw [eval_unbOrSet, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨z, hz_mem, hz_val⟩
        have hz := (Finset.mem_filter.1 hz_mem).2
        rw [hv1_qIs, decide_eq_true_iff] at hz_val
        exact ⟨z, hz.1, hz.2, hz_val⟩
      · rintro ⟨z, hz_rk, hz_L, hl⟩
        refine ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz_rk, hz_L⟩, ?_⟩
        rw [hv1_qIs, decide_eq_true_iff]
        exact hl

private theorem aperiodic_step_sub3 {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (hM : IsAperiodicMonoid M) {n L : ℕ}
    (e0 : AperiodicBus M L ≃ Fin (Fintype.card (AperiodicBus M L)))
    (e2 : AperiodicBus2 M L ≃ Fin (Fintype.card (AperiodicBus2 M L)))
    (aFn : BitString n → Fin L → M) {s : ℕ} (hs_lt : s < Fintype.card M) :
    ∃ sub3 : Circuit Unbounded.signature
        (Fintype.card (AperiodicBus2 M L)) (Fintype.card (AperiodicBus M L)),
      sub3.depth ≤ 2 ∧
      sub3.size ≤ (L + 1) * (L + 1) * Fintype.card M * (L + 1) ∧
      ∀ (x : BitString n) (v2 : BitString (Fintype.card (AperiodicBus2 M L))),
        (∀ t m, v2 (e2 (Sum.inl (Sum.inl (t, m)))) = decide (aFn x t = m)) →
        (∀ (i j : Fin (L + 1)) (m : M),
          v2 (e2 (Sum.inl (Sum.inr (i, j, m)))) =
            decide (i.val ≤ j.val ∧ s + 1 ≤ idealRank m ∧ segProd (aFn x) i.val j.val = m)) →
        (∀ t : Fin L, v2 (e2 (Sum.inr (Sum.inl t))) =
          decide (∃ y : M, idealRank y ≤ s ∧ idealRank (y * aFn x t) = s ∧
            ∃ u : Fin L, u.val < t.val ∧ s < idealRank (segProd (aFn x) (u.val + 1) t.val) ∧
              aFn x u * segProd (aFn x) (u.val + 1) t.val = y)) →
        (∀ (i : Fin (L + 1)) (r : Fin L) (m : M), i.val ≤ r.val →
          v2 (e2 (Sum.inr (Sum.inr (Sum.inl (i, r, m))))) =
            decide (∃ y : M, idealRank y = s ∧ rightIdeal y = rightIdeal m ∧
              s < idealRank (segProd (aFn x) i.val r.val) ∧
              segProd (aFn x) i.val r.val * aFn x r = y)) →
        (∀ (j : Fin (L + 1)) (m : M),
          v2 (e2 (Sum.inr (Sum.inr (Sum.inr (j, m))))) =
            decide (∃ z : M, idealRank z = s ∧ leftIdeal z = leftIdeal m ∧
              ∃ l : Fin L, l.val < j.val ∧ s < idealRank (segProd (aFn x) (l.val + 1) j.val) ∧
                aFn x l * segProd (aFn x) (l.val + 1) j.val = z)) →
        (∀ t m, sub3.eval Unbounded.interpretation v2 (e0 (Sum.inl (t, m))) =
          decide (aFn x t = m)) ∧
        (∀ (i j : Fin (L + 1)) (m : M),
          sub3.eval Unbounded.interpretation v2 (e0 (Sum.inr (i, j, m))) =
            decide (i.val ≤ j.val ∧ s ≤ idealRank m ∧ segProd (aFn x) i.val j.val = m)) := by
  classical
  let rFilt (i j : Fin (L + 1)) : Finset (Fin L) :=
    Finset.univ.filter fun r => i.val ≤ r.val ∧ r.val < j.val
  let sub3Gate : AperiodicBus M L →
      Circuit Unbounded.signature (Fintype.card (AperiodicBus2 M L)) 1
    | Sum.inl p => Circuit.wiring Unbounded.signature fun _ => e2 (Sum.inl (Sum.inl p))
    | Sum.inr (i, j, m) =>
      if s < idealRank m then
        Circuit.wiring Unbounded.signature fun _ => e2 (Sum.inl (Sum.inr (i, j, m)))
      else if idealRank m = s then
        unbOrOfAnds (rFilt i j) fun r =>
          e2 (Sum.inr (Sum.inr (Sum.inl (i, r, m)))) ::
          e2 (Sum.inr (Sum.inr (Sum.inr (j, m)))) ::
          (((List.finRange L).filter fun t => r.val < t.val ∧ t.val < j.val).map
            fun t => e2 (Sum.inr (Sum.inl t)))
      else Unbounded.constCircuit (Signature.Hom.id _) false
  let sub3 := Circuit.pi fun idx => sub3Gate (e0.symm idx)
  refine ⟨sub3, ?_, ?_, fun x v2 hv2_eq hv2_W hv2_ok hv2_pLR hv2_qL => ?_⟩
  · refine Circuit.depth_pi_le _ fun idx => ?_
    rcases e0.symm idx with _ | ⟨i, j, m⟩
    · dsimp only [sub3Gate]
      rw [Circuit.depth_wiring]
      exact Nat.zero_le 2
    · dsimp only [sub3Gate]
      split_ifs
      · rw [Circuit.depth_wiring]
        exact Nat.zero_le 2
      · exact depth_unbOrOfAnds_le _ _
      · exact (Unbounded.depth_constCircuit_le false).trans (by omega)
  · rw [size_pi_equiv e0 sub3Gate, Fintype.sum_sum_type]
    have h0 : (∑ p : Fin L × M, (sub3Gate (Sum.inl p)).size) = 0 := by simp [sub3Gate]
    rw [h0, zero_add]
    calc ∑ p : Fin (L + 1) × Fin (L + 1) × M, (sub3Gate (Sum.inr p)).size
        ≤ ∑ _p : Fin (L + 1) × Fin (L + 1) × M, (L + 1) := Finset.sum_le_sum fun p _ => by
          rcases p with ⟨i, j, m⟩
          dsimp only [sub3Gate]
          split_ifs
          · simp
          · rw [size_unbOrOfAnds]
            have hcard : #(rFilt i j) ≤ L := by simpa using Finset.card_le_univ (rFilt i j)
            omega
          · simp
      _ = (L + 1) * (L + 1) * Fintype.card M * (L + 1) := by simp [mul_assoc]
  · refine ⟨fun t m => by rw [eval_pi_equiv e0 sub3Gate]; exact hv2_eq t m, fun i j m => ?_⟩
    rw [eval_pi_equiv e0 sub3Gate]
    dsimp only [sub3Gate]
    split_ifs with hgt heq_s
    · change v2 (e2 (Sum.inl (Sum.inr (i, j, m)))) = _
      rw [hv2_W, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by omega, h3⟩, fun ⟨h1, _, h3⟩ => ⟨h1, hgt, h3⟩⟩
    · rw [eval_unbOrOfAnds, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      by_cases hij : i.val ≤ j.val
      · rw [segProd_eq_iff_stratum hM (aFn x) hs_lt hij (Nat.le_of_lt_succ j.isLt) heq_s]
        constructor
        · rintro ⟨r, hr_mem, hall⟩
          have hr := (Finset.mem_filter.1 hr_mem).2
          have h1 := hall _ List.mem_cons_self
          have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
          rw [hv2_pLR i r m hr.1, decide_eq_true_iff] at h1
          rw [hv2_qL j m, decide_eq_true_iff] at h2
          refine ⟨hij, by omega, r, hr.1, hr.2, h1, h2, fun t hrt htj => ?_⟩
          have ht_mem : e2 (Sum.inr (Sum.inl t)) ∈
              e2 (Sum.inr (Sum.inr (Sum.inl (i, r, m)))) ::
              e2 (Sum.inr (Sum.inr (Sum.inr (j, m)))) ::
              (((List.finRange L).filter fun t => r.val < t.val ∧ t.val < j.val).map
                fun t => e2 (Sum.inr (Sum.inl t))) :=
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2
              ⟨t, List.mem_filter.2 ⟨List.mem_finRange t, decide_eq_true ⟨hrt, htj⟩⟩, rfl⟩))
          simpa only [hv2_ok, decide_eq_true_iff] using hall _ ht_mem
        · rintro ⟨-, -, r, hir, hrj, h1, h2, hsteps⟩
          refine ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hir, hrj⟩, fun w hw => ?_⟩
          simp only [List.mem_cons] at hw
          rcases hw with rfl | rfl | hw_tail
          · rw [hv2_pLR i r m hir, decide_eq_true_iff]
            exact h1
          · rw [hv2_qL j m, decide_eq_true_iff]
            exact h2
          · obtain ⟨t, ht_mem, rfl⟩ := List.mem_map.1 hw_tail
            have hc := decide_eq_true_iff.1 (List.mem_filter.1 ht_mem).2
            rw [hv2_ok, decide_eq_true_iff]
            exact hsteps t hc.1 hc.2
      · exact ⟨fun ⟨r, hr_mem, _⟩ => by have := (Finset.mem_filter.1 hr_mem).2; omega,
          fun ⟨h1, _, _⟩ => absurd h1 hij⟩
    · rw [Unbounded.eval_constCircuit]
      symm
      exact decide_eq_false fun ⟨_, hrk, _⟩ => by omega

private theorem aperiodic_step_size_bound (cM L : ℕ) :
    ((L + 1) * (L * cM ^ 2 + cM) + (L + 1) * L * (cM ^ 2 + cM)) +
      (L * (cM ^ 2 + 1) + (L + 1) * L * cM + (L + 1) * cM) +
      (L + 1) * (L + 1) * cM * (L + 1) ≤ 5 * (cM + 1) ^ 2 * (L + 1) ^ 3 := by
  have hc_le : cM ≤ (cM + 1) ^ 2 := by rw [sq]; nlinarith
  have hc2_le : cM ^ 2 + cM ≤ (cM + 1) ^ 2 := by rw [sq, sq]; nlinarith
  have hc21_le : cM ^ 2 + 1 ≤ (cM + 1) ^ 2 := by rw [sq, sq]; nlinarith
  have hL_le_cube : L ≤ (L + 1) ^ 3 :=
    (Nat.le_succ L).trans (Nat.le_self_pow (by decide) (L + 1))
  have hLL_le_sq : (L + 1) * L ≤ (L + 1) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left (L + 1) (Nat.le_succ L)
  have hsq_le_cube : (L + 1) ^ 2 ≤ (L + 1) ^ 3 :=
    Nat.pow_le_pow_right (Nat.succ_pos L) (by decide)
  have h1a : (L + 1) * (L * cM ^ 2 + cM) ≤ (cM + 1) ^ 2 * (L + 1) ^ 3 := by
    have hinner : L * cM ^ 2 + cM ≤ (cM + 1) ^ 2 * (L + 1) ^ 2 :=
      calc L * cM ^ 2 + cM
          ≤ L * (cM + 1) ^ 2 + (cM + 1) ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul_left L (Nat.pow_le_pow_left (Nat.le_succ cM) 2)) hc_le
        _ = (L + 1) * (cM + 1) ^ 2 := by ring
        _ ≤ (L + 1) ^ 2 * (cM + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) (L + 1))
        _ = (cM + 1) ^ 2 * (L + 1) ^ 2 := mul_comm _ _
    exact (Nat.mul_le_mul_left (L + 1) hinner).trans_eq (by ring)
  have h1b : (L + 1) * L * (cM ^ 2 + cM) ≤ (cM + 1) ^ 2 * (L + 1) ^ 3 :=
    (Nat.mul_le_mul (hLL_le_sq.trans hsq_le_cube) hc2_le).trans_eq (mul_comm _ _)
  have h2a : L * (cM ^ 2 + 1) ≤ (cM + 1) ^ 2 * (L + 1) ^ 3 :=
    (Nat.mul_le_mul hL_le_cube hc21_le).trans_eq (mul_comm _ _)
  have h2b : (L + 1) * L * cM + (L + 1) * cM ≤ (cM + 1) ^ 2 * (L + 1) ^ 3 :=
    calc (L + 1) * L * cM + (L + 1) * cM
        = (L + 1) ^ 2 * cM := by ring
      _ ≤ (L + 1) ^ 3 * (cM + 1) ^ 2 := Nat.mul_le_mul hsq_le_cube hc_le
      _ = (cM + 1) ^ 2 * (L + 1) ^ 3 := mul_comm _ _
  have h3 : (L + 1) * (L + 1) * cM * (L + 1) ≤ (cM + 1) ^ 2 * (L + 1) ^ 3 :=
    (show (L + 1) * (L + 1) * cM * (L + 1) = cM * (L + 1) ^ 3 by ring) ▸
      Nat.mul_le_mul_right _ hc_le
  linarith

/-- Single ideal-rank stratum step (`s + 1 → s` for `1 ≤ s < |M|`), adding depth `≤ 6` and size
`≤ 5 * (|M| + 1) ^ 2 * (L + 1) ^ 3`. -/
private theorem aperiodic_step_layer {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (hM : IsAperiodicMonoid M) {n L : ℕ}
    (e0 : AperiodicBus M L ≃ Fin (Fintype.card (AperiodicBus M L)))
    (aFn : BitString n → Fin L → M) {s : ℕ} (hs_lt : s < Fintype.card M) :
    let B0 := Fintype.card (AperiodicBus M L)
    let cM := Fintype.card M
    ∃ stepCirc : Circuit Unbounded.signature B0 B0,
      stepCirc.depth ≤ 6 ∧
      stepCirc.size ≤ 5 * (cM + 1) ^ 2 * (L + 1) ^ 3 ∧
      ∀ prev : Circuit Unbounded.signature n B0,
        GoodAtStratum e0 aFn (s + 1) prev → GoodAtStratum e0 aFn s (stepCirc.comp prev) := by
  classical
  let e1 : AperiodicBus1 M L ≃ Fin (Fintype.card (AperiodicBus1 M L)) := Fintype.equivFin _
  let e2 : AperiodicBus2 M L ≃ Fin (Fintype.card (AperiodicBus2 M L)) := Fintype.equivFin _
  obtain ⟨sub1, hd1, hs1, he1⟩ := aperiodic_step_sub1 e0 e1 aFn s
  obtain ⟨sub2, hd2, hs2, he2⟩ := aperiodic_step_sub2 e1 e2 aFn s
  obtain ⟨sub3, hd3, hs3, he3⟩ := aperiodic_step_sub3 hM e0 e2 aFn hs_lt
  refine ⟨sub3.comp (sub2.comp sub1), ?_, ?_, fun prev hprev x => ?_⟩
  · have h1 := Circuit.depth_comp_le sub3 (sub2.comp sub1)
    have h2 := Circuit.depth_comp_le sub2 sub1
    omega
  · rw [Circuit.size_comp, Circuit.size_comp]
    exact (Nat.add_le_add (Nat.add_le_add hs1 hs2) hs3).trans
      (aperiodic_step_size_bound (Fintype.card M) L)
  · obtain ⟨hv1_0, hv1_q, hv1_p⟩ := he1 prev hprev x
    obtain ⟨hprev_eq, hprev_W⟩ := hprev x
    obtain ⟨hv2_0, hv2_ok, hv2_pLR, hv2_qL⟩ := he2 x
      ((sub1.comp prev).eval Unbounded.interpretation x)
      (fun t m => by rw [hv1_0, hprev_eq]) hv1_q hv1_p
    have hcomp : ((sub3.comp (sub2.comp sub1)).comp prev).eval Unbounded.interpretation x =
        sub3.eval Unbounded.interpretation (sub2.eval Unbounded.interpretation
          ((sub1.comp prev).eval Unbounded.interpretation x)) := by
      simp only [Circuit.eval_comp]
    rw [hcomp]
    exact he3 x _ (fun t m => by rw [hv2_0, hv1_0, hprev_eq])
      (fun i j m => by rw [hv2_0, hv1_0, hprev_W]) hv2_ok hv2_pLR hv2_qL

/-- **Barrington–Thérien forward simulation (`PolyLength(Aperiodic) ⊆ AC⁰`)**
[BarringtonTherien1988]: every program `P` of length `L` over a finite
aperiodic monoid `M` deciding a Boolean function `f` is computed by an unbounded fan-in Boolean
circuit of depth at most `6 * Nat.card M` and size at most `5 * (Nat.card M + 1) ^ 3 * (L + 1) ^ 3`
(proved directly via ideal-stratified prefix contraction rather than Krohn–Rhodes decomposition).
-/
theorem exists_ac0_circuit_of_aperiodic_monoidProgram {M : Type*} [Monoid M] [Finite M]
    (hM : IsAperiodicMonoid M) {n : ℕ} (P : MonoidProgram (Fin n) Bool M) (S : Set M)
    {f : BooleanFunction n} (hf : P.Decides S f) :
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single f) ∧
      C.depth ≤ 6 * Nat.card M ∧
      C.size ≤ 5 * (Nat.card M + 1) ^ 3 * (P.toList.length + 1) ^ 3 := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card]
  set cM : ℕ := Fintype.card M
  have hcM_pos : 1 ≤ cM := Fintype.card_pos
  set L : ℕ := P.toList.length
  let aFn (x : BitString n) (t : Fin L) : M := (P.toList[t.val]).eval x
  have hP_eval (x : BitString n) : segProd (aFn x) 0 L = P.eval x := by
    rw [segProd_full, MonoidProgram.eval_eq_prod]
    congr 1
    refine List.ext_getElem (by simp only [List.length_ofFn, List.length_map]; rfl) fun k hk _ => ?_
    simp only [List.getElem_ofFn, List.getElem_map, aFn]
  let e0 : AperiodicBus M L ≃ Fin (Fintype.card (AperiodicBus M L)) :=
    Fintype.equivFin (AperiodicBus M L)
  let B0 : ℕ := Fintype.card (AperiodicBus M L)
  obtain ⟨baseCirc, hbase_good, hbase_depth, hbase_size⟩ := aperiodic_base_layer hM P e0
  set stepBound : ℕ := 5 * (cM + 1) ^ 2 * (L + 1) ^ 3
  have hiter : ∀ k : ℕ, k < cM →
      ∃ C : Circuit Unbounded.signature n B0,
        GoodAtStratum e0 aFn (cM - k) C ∧
        C.depth ≤ 2 + 6 * k ∧
        C.size ≤ L * cM + (L + 1) * (L + 1) * cM + k * stepBound := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨baseCirc, by simpa only [Nat.sub_zero] using hbase_good, by omega, ?_⟩
      simpa only [Nat.zero_mul, add_zero] using hbase_size
    | succ k ih =>
      intro hk
      obtain ⟨prev, hprev_good, hprev_d, hprev_s⟩ := ih (by omega)
      set s := cM - (k + 1)
      have hs_lt : s < cM := by omega
      have hs_succ : s + 1 = cM - k := by omega
      obtain ⟨sc, hsc_d, hsc_s, hsc_good⟩ := aperiodic_step_layer hM e0 aFn hs_lt
      refine ⟨sc.comp prev, hsc_good prev (hs_succ ▸ hprev_good), ?_, ?_⟩
      · have hd := Circuit.depth_comp_le sc prev
        omega
      · rw [Circuit.size_comp, Nat.succ_mul]
        change sc.size ≤ stepBound at hsc_s
        linarith
  obtain ⟨allCirc, hall_good, hall_d, hall_s⟩ := hiter (cM - 1) (by omega)
  have hall_one : GoodAtStratum e0 aFn 1 allCirc := by
    rwa [show cM - (cM - 1) = 1 by omega] at hall_good
  let accFin : Finset M := Finset.univ.filter fun m => m ∈ S
  let finalOr : Circuit Unbounded.signature B0 1 :=
    unbOrSet accFin fun m => e0 (Sum.inr (⟨0, Nat.zero_lt_succ L⟩, ⟨L, Nat.lt_succ_self L⟩, m))
  let finalCirc : Circuit Unbounded.signature n 1 := finalOr.comp allCirc
  refine ⟨finalCirc, fun x => ?_, ?_, ?_⟩
  · funext o
    rw [Subsingleton.elim o 0, single_apply]
    dsimp only [finalCirc, finalOr]
    rw [Circuit.eval_comp, eval_unbOrSet, Bool.eq_iff_iff, decide_eq_true_iff, hf x]
    constructor
    · rintro ⟨m, hm_mem, hm_val⟩
      rw [(hall_one x).2, decide_eq_true_iff, hP_eval x] at hm_val
      rw [hm_val.2.2]
      exact (Finset.mem_filter.1 hm_mem).2
    · intro hmem
      refine ⟨P.eval x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩, ?_⟩
      rw [(hall_one x).2, decide_eq_true_iff, hP_eval x]
      exact ⟨Nat.zero_le L, one_le_idealRank _, rfl⟩
  · have hd := Circuit.depth_comp_le finalOr allCirc
    have hfor : finalOr.depth = 1 := depth_unbOrSet _ _
    dsimp only [finalCirc]
    omega
  · dsimp only [finalCirc]
    rw [Circuit.size_comp]
    have hfor : finalOr.size = 1 := size_unbOrSet _ _
    have hmul_le : (cM - 1) * stepBound ≤ cM * stepBound :=
      Nat.mul_le_mul_right stepBound (Nat.sub_le cM 1)
    have hbase_le : L * cM + (L + 1) * (L + 1) * cM + 1 ≤ stepBound := by
      have hc_le : cM ≤ (cM + 1) ^ 2 := by rw [sq]; nlinarith
      have hL_le : L ≤ (L + 1) ^ 3 :=
        (Nat.le_succ L).trans (Nat.le_self_pow (by decide) (L + 1))
      have hsq_le : (L + 1) * (L + 1) ≤ (L + 1) ^ 3 := by
        rw [← sq]; exact Nat.pow_le_pow_right (Nat.succ_pos L) (by decide)
      have h1 : L * cM ≤ (cM + 1) ^ 2 * (L + 1) ^ 3 :=
        (Nat.mul_le_mul hL_le hc_le).trans_eq (mul_comm _ _)
      have h2 : (L + 1) * (L + 1) * cM ≤ (cM + 1) ^ 2 * (L + 1) ^ 3 :=
        (Nat.mul_le_mul hsq_le hc_le).trans_eq (mul_comm _ _)
      have h3 : 1 ≤ (cM + 1) ^ 2 * (L + 1) ^ 3 :=
        Nat.mul_pos (Nat.pow_pos (Nat.succ_pos cM)) (Nat.pow_pos (Nat.succ_pos L))
      dsimp only [stepBound]
      linarith
    have hsum_eq : 5 * (cM + 1) ^ 3 * (L + 1) ^ 3 = stepBound + cM * stepBound := by
      dsimp only [stepBound]; ring
    omega

/-- **Barrington–Thérien forward inclusion**: every language decided by polynomial-length programs
over a finite aperiodic monoid belongs to `AC⁰` [BarringtonTherien1988]. -/
theorem polyLength_aperiodic_subset_AC0 {M : Type*} [Monoid M] [Finite M]
    (hM : IsAperiodicMonoid M) : PolyLength Bool M ⊆ AC0 := by
  rintro L ⟨s, hs, hP⟩
  refine ConstDepth.mem_iff.2 ⟨6 * Nat.card M,
    fun n => 5 * (Nat.card M + 1) ^ 3 * (s n + 1) ^ 3, by fun_prop, fun n => ?_⟩
  obtain ⟨P, S, hPS, hlen⟩ := hP n
  obtain ⟨C, hCc, hCd, hCs⟩ := exists_ac0_circuit_of_aperiodic_monoidProgram hM P S hPS
  refine ⟨C, hCc, hCd, hCs.trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) 3)

end ForwardAperiodic

/-! ### 5. Converse Barrington–Thérien (`AC⁰`, `AC⁰[q]`, `ACC⁰`) and separations -/

section ConverseAndSeparations

/-- Auxiliary length-sum lemma for list products in `MonoidProgram`. -/
private theorem length_list_prod_monoidProgram {ι α M : Type*}
    (l : List (MonoidProgram ι α M)) :
    l.prod.toList.length = (l.map fun P => P.toList.length).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.prod_cons, FreeMonoid.toList_mul, List.length_append, List.map_cons,
      List.sum_cons, ih]

/-- Unified length bound for concatenating `#ws ≤ n + g` child-reset blocks in `ResetWreath N M`. -/
private theorem length_prod_embed_readReset_le {N M : Type*} [Monoid N] [Monoid M]
    {n g d : ℕ} (i₀ : Fin n) (ws : Finset (Wire n g)) (hws_card : #ws ≤ n + g)
    (Pu : ws → MonoidProgram (Fin n) Bool M)
    (hlenu : ∀ u, (Pu u).toList.length ≤ (n + g + 2) ^ (d + 1))
    (fn : ws → M → N) :
    (((ws.attach.toList.map fun u => (Pu u, fn u)).map fun r =>
        r.1.map ResetWreath.embed *
          FreeMonoid.of (Instruction.const i₀ (ResetWreath.readReset r.2))).prod).toList.length ≤
      (n + g + 2) ^ (d + 2) := by
  set items := ws.attach.toList.map fun u => (Pu u, fn u)
  rw [length_list_prod_monoidProgram]
  have hle_sum :
      ((items.map fun r =>
        (r.1.map ResetWreath.embed *
          FreeMonoid.of (Instruction.const i₀ (ResetWreath.readReset r.2))).toList.length).sum) ≤
        items.length * ((n + g + 2) ^ (d + 1) + 1) := by
    calc _ ≤ (items.map fun _ => (n + g + 2) ^ (d + 1) + 1).sum :=
          List.sum_le_sum fun r hr => by
            obtain ⟨u, -, rfl⟩ := List.mem_map.1 hr
            simp only [FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_map,
              FreeMonoid.toList_of, List.length_singleton]
            exact Nat.add_le_add_right (hlenu u) 1
      _ = items.length * ((n + g + 2) ^ (d + 1) + 1) := by
          rw [List.map_const', List.sum_replicate, smul_eq_mul]
  have hlen_items : items.length = #ws := by
    simp only [items, List.length_map, Finset.length_toList, Finset.card_attach]
  have hpow_ge : n + g + 2 ≤ (n + g + 2) ^ (d + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero d) (n + g + 2)
  have hrew : ((items.map fun r =>
      r.1.map ResetWreath.embed *
        FreeMonoid.of (Instruction.const i₀ (ResetWreath.readReset r.2))).map
      fun P => P.toList.length).sum ≤ #ws * ((n + g + 2) ^ (d + 1) + 1) := by
    simpa only [List.map_map, Function.comp_def, hlen_items] using hle_sum
  rw [pow_succ']
  nlinarith

/-- Unified `ResetWreath` step compiling an `AND` (`isAnd = true`) or `OR` (`isAnd = false`) gate
from deduplicated child wire programs into any outer accumulator `N` equipped with a `BoolAnd`
retraction `(π, ιN)`. -/
private theorem exists_resetWreath_boolAnd_of_children {N M : Type*} [Monoid N] [Monoid M]
    {n g d : ℕ} (i₀ : Fin n) (π : N →* BoolAnd) (ιN : BoolAnd → N) (hπι : ∀ b, π (ιN b) = b)
    (m : ℕ) (wires : Fin m → Wire n g) (evalWire : BitString n → Wire n g → Bool)
    (Pu : {u // u ∈ (Finset.univ.image wires)} → MonoidProgram (Fin n) Bool M)
    (Su : {u // u ∈ (Finset.univ.image wires)} → Set M)
    (hPu : ∀ u, (Pu u).Decides (Su u) (fun x => evalWire x u.val))
    (hlenu : ∀ u, (Pu u).toList.length ≤ (n + g + 2) ^ (d + 1)) (isAnd : Bool) :
    ∃ (Q : MonoidProgram (Fin n) Bool (ResetWreath N M)) (S : Set (ResetWreath N M)),
      Q.Decides S (fun x =>
        if isAnd then decide (∀ a : Fin m, evalWire x (wires a) = true)
        else decide (∃ a : Fin m, evalWire x (wires a) = true)) ∧
      Q.toList.length ≤ (n + g + 2) ^ (d + 2) := by
  classical
  let ws : Finset (Wire n g) := Finset.univ.image wires
  have hws_card : #ws ≤ n + g := by
    calc #ws ≤ Fintype.card (Wire n g) := Finset.card_le_univ _
      _ = n + g := by simp only [Wire.card]
  let fn : ws → M → N := fun u s =>
    ιN ⟨if isAnd then decide (s ∈ Su u) else decide (s ∉ Su u)⟩
  let items := ws.attach.toList.map fun u => (Pu u, fn u)
  let Q : MonoidProgram (Fin n) Bool (ResetWreath N M) :=
    (items.map fun r =>
      r.1.map ResetWreath.embed *
        FreeMonoid.of (Instruction.const i₀ (ResetWreath.readReset r.2))).prod
  refine ⟨Q, {e | π (e.update 1) = ⟨isAnd⟩}, fun x => ?_,
    length_prod_embed_readReset_le i₀ ws hws_card Pu hlenu fn⟩
  have heval := (ResetWreath.eval_prod_embed_readReset (N := N) i₀ items x).1
  change _ ↔ π ((Q.eval x).update 1) = ⟨isAnd⟩
  rw [heval, map_list_prod]
  have hmap : (items.map fun p => p.2 (p.1.eval x)).map π =
      ws.attach.toList.map fun u =>
        ⟨if isAnd then decide ((Pu u).eval x ∈ Su u) else decide ((Pu u).eval x ∉ Su u)⟩ := by
    simp only [items, fn, List.map_map]
    refine List.map_congr_left fun u _ => ?_
    simp only [Function.comp_apply, hπι]
  have hprod (f : ws → BoolAnd) :
      ((ws.attach.toList.map f).prod).val = true ↔ ∀ u : ws, (f u).val = true := by
    simp [BoolAnd.list_prod_val_eq_true]
  rw [hmap]
  cases isAnd
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, BoolAnd.ext_iff,
      Bool.eq_false_iff, ne_eq, hprod]
    push Not
    constructor
    · rintro ⟨a, ha⟩
      have hmem : wires a ∈ ws := Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩
      exact ⟨⟨wires a, hmem⟩, (hPu ⟨wires a, hmem⟩ x).1 ha⟩
    · rintro ⟨u, hu⟩
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 u.property
      exact ⟨a, ha.symm ▸ (hPu u x).2 hu⟩
  · simp only [↓reduceIte, decide_eq_true_eq, BoolAnd.ext_iff, hprod]
    constructor
    · intro hall u
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 u.property
      exact (hPu u x).1 (ha ▸ hall a)
    · intro hall a
      have hmem : wires a ∈ ws := Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩
      exact (hPu ⟨wires a, hmem⟩ x).2 (hall ⟨wires a, hmem⟩)

private theorem exists_boolAnd_program_of_wire_zero {σ : Signature} {I : Interpretation σ Bool}
    {n g : ℕ} (p : Program σ n g) (w : Wire n g) (hw : p.wireDepths w ≤ 0) :
    ∃ (P : MonoidProgram (Fin n) Bool BoolAnd) (S : Set BoolAnd),
      P.Decides S (fun x => p.trace I x w) ∧ P.toList.length ≤ (n + g + 2) ^ 1 := by
  cases w with
  | input i =>
    refine ⟨FreeMonoid.of (Instruction.cond i ⟨true⟩ ⟨false⟩), {⟨true⟩}, fun x => ?_, ?_⟩
    · change x i = true ↔
        (bif x i then (⟨true⟩ : BoolAnd) else ⟨false⟩) ∈ ({⟨true⟩} : Set BoolAnd)
      cases x i <;> decide
    · change 1 ≤ (n + g + 2) ^ 1
      rw [pow_one]
      omega
  | gate k =>
    have hpos : 0 < p.depths k := p.depths_pos k
    rw [← Program.wireDepthsWith_one, Program.wireDepthsWith_gateWire, Program.depthsWith_one] at hw
    omega

private theorem embed_program_step {N M : Type*} [Monoid N] [Monoid M] {n g d : ℕ}
    {f : BitString n → Bool} {P : MonoidProgram (Fin n) Bool M} {S : Set M}
    (hPS : P.Decides S f) (hlen : P.toList.length ≤ (n + g + 2) ^ (d + 1)) :
    ∃ (P' : MonoidProgram (Fin n) Bool (ResetWreath N M)) (S' : Set (ResetWreath N M)),
      P'.Decides S' f ∧ P'.toList.length ≤ (n + g + 2) ^ (d + 2) := by
  refine ⟨P.map ResetWreath.embed, ResetWreath.embed '' S,
    hPS.map ResetWreath.embed_injective, ?_⟩
  rw [MonoidProgram.length_map]
  exact hlen.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))

private theorem compl_program_step {N M : Type*} [Monoid N] [Monoid M] {n g d : ℕ}
    {f : BitString n → Bool} {P : MonoidProgram (Fin n) Bool M} {S : Set M}
    (hPS : P.Decides S f) (hlen : P.toList.length ≤ (n + g + 2) ^ (d + 1)) :
    ∃ (P' : MonoidProgram (Fin n) Bool (ResetWreath N M)) (S' : Set (ResetWreath N M)),
      P'.Decides S' (fun x => !(f x)) ∧ P'.toList.length ≤ (n + g + 2) ^ (d + 2) := by
  refine ⟨P.map ResetWreath.embed, (ResetWreath.embed '' S)ᶜ, fun x => ?_, ?_⟩
  · dsimp only
    rw [Set.mem_compl_iff, ← (hPS.map (ResetWreath.embed_injective (N := N))) x]
    cases f x <;> decide
  · rw [MonoidProgram.length_map]
    exact hlen.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))

private theorem exists_resetWreath_program_of_wire_step
    {σ : Signature} {I : Interpretation σ Bool} {N M : Type} [Monoid N] [Monoid M]
    {n g d : ℕ} (p : Program σ n g)
    (ih : ∀ u : Wire n g, p.wireDepths u ≤ d →
      ∃ (P : MonoidProgram (Fin n) Bool M) (S : Set M),
        P.Decides S (fun x => p.trace I x u) ∧ P.toList.length ≤ (n + g + 2) ^ (d + 1))
    (hgate : ∀ (k : Fin g) (line : Line σ n g), line = p.lines k →
      (∀ a : Fin (σ.Arity line.op), p.wireDepths (line.wires a) ≤ d) →
      (∀ x : BitString n,
        p.trace I x (.gate k) = I line.op (fun a => p.trace I x (line.wires a))) →
      ∃ (P : MonoidProgram (Fin n) Bool (ResetWreath N M)) (S : Set (ResetWreath N M)),
        P.Decides S (fun x => p.trace I x (.gate k)) ∧ P.toList.length ≤ (n + g + 2) ^ (d + 2))
    (w : Wire n g) (hw : p.wireDepths w ≤ d + 1) :
    ∃ (P : MonoidProgram (Fin n) Bool (ResetWreath N M)) (S : Set (ResetWreath N M)),
      P.Decides S (fun x => p.trace I x w) ∧ P.toList.length ≤ (n + g + 2) ^ (d + 2) := by
  by_cases hle : p.wireDepths w ≤ d
  · obtain ⟨P, S, hPS, hlen⟩ := ih w hle
    exact embed_program_step hPS hlen
  · cases w with
    | input i =>
      rw [← Program.wireDepthsWith_one, Program.wireDepthsWith_input] at hle
      exact absurd (Nat.zero_le d) hle
    | gate k =>
      refine hgate k (p.lines k) rfl (fun a => ?_) (fun x => ?_)
      · have hlt := p.wireDepths_lines_lt k a
        rw [← Program.wireDepthsWith_one, Program.wireDepthsWith_gateWire,
          Program.depthsWith_one] at hw
        omega
      · change p.eval I x k = _
        rw [← p.lines_eval I x k]
        rfl

private theorem exists_children_programs
    {σ : Signature} {I : Interpretation σ Bool} {M : Type} [Monoid M]
    {n g d m : ℕ} (p : Program σ n g) (wires : Fin m → Wire n g)
    (hchild : ∀ a, p.wireDepths (wires a) ≤ d)
    (ih : ∀ u : Wire n g, p.wireDepths u ≤ d →
      ∃ (P : MonoidProgram (Fin n) Bool M) (S : Set M),
        P.Decides S (fun x => p.trace I x u) ∧ P.toList.length ≤ (n + g + 2) ^ (d + 1)) :
    let ws : Finset (Wire n g) := Finset.univ.image wires
    ∃ (Pu : ws → MonoidProgram (Fin n) Bool M) (Su : ws → Set M),
      (∀ u : ws, (Pu u).Decides (Su u) (fun x => p.trace I x u.val)) ∧
      (∀ u : ws, (Pu u).toList.length ≤ (n + g + 2) ^ (d + 1)) := by
  classical
  let ws : Finset (Wire n g) := Finset.univ.image wires
  have hws_dep : ∀ u ∈ ws, p.wireDepths u ≤ d := fun u hu => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hu
    exact hchild a
  choose Pu Su hPu hlenu using fun u : ws => ih u.val (hws_dep u.val u.property)
  exact ⟨Pu, Su, hPu, hlenu⟩

private theorem exists_resetWreath_boolGate_of_children
    {σ : Signature} {I : Interpretation σ Bool} {N M : Type} [Monoid N] [Monoid M]
    {n g d m : ℕ} (p : Program σ n g) (i₀ : Fin n)
    (proj : N →* BoolAnd) (lift : BoolAnd → N) (hproj : ∀ b, proj (lift b) = b)
    (wires : Fin m → Wire n g) (hchild : ∀ a, p.wireDepths (wires a) ≤ d)
    (ih : ∀ u : Wire n g, p.wireDepths u ≤ d →
      ∃ (P : MonoidProgram (Fin n) Bool M) (S : Set M),
        P.Decides S (fun x => p.trace I x u) ∧ P.toList.length ≤ (n + g + 2) ^ (d + 1))
    (isAnd : Bool) {f : BitString n → Bool}
    (hsem : ∀ x, f x =
      if isAnd then decide (∀ a, p.trace I x (wires a) = true)
      else decide (∃ a, p.trace I x (wires a) = true)) :
    ∃ (P : MonoidProgram (Fin n) Bool (ResetWreath N M)) (S : Set (ResetWreath N M)),
      P.Decides S f ∧ P.toList.length ≤ (n + g + 2) ^ (d + 2) := by
  obtain ⟨Pu, Su, hPu, hlenu⟩ := exists_children_programs p wires hchild ih
  obtain ⟨Q, S, hQ, hlen⟩ := exists_resetWreath_boolAnd_of_children i₀ proj lift hproj m wires
    (p.trace I) Pu Su hPu hlenu isAnd
  exact ⟨Q, S, fun x => by simpa only [hsem x] using hQ x, hlen⟩

private theorem exists_monoidProgram_of_circuit_of_wire
    {σ : Signature} {I : Interpretation σ Bool} {M : Type} [Monoid M] {d n : ℕ}
    (C : Circuit σ n 1) (hd : C.depth ≤ d)
    (hwire : 0 < n → ∀ w : Wire n C.size, C.program.wireDepths w ≤ d →
      ∃ (P : MonoidProgram (Fin n) Bool M) (S : Set M),
        P.Decides S (fun x => C.program.trace I x w) ∧
        P.toList.length ≤ (n + C.size + 2) ^ (d + 1)) :
    ∃ (P : MonoidProgram (Fin n) Bool M) (S : Set M),
      P.Decides S (fun x => C.eval I x 0) ∧
      P.toList.length ≤ (n + C.size + 2) ^ (d + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, _, MonoidProgram.decides_one _, Nat.zero_le _⟩
  · have hdep : C.program.wireDepths (C.outputs 0) ≤ d := by
      have h := C.wireDepthsWith_outputs_le_depthWith 1 0
      rw [Program.wireDepthsWith_one, Circuit.depthWith_one] at h
      exact h.trans hd
    exact hwire hn (C.outputs 0) hdep

/-- Every wire of depth `≤ d` in an `AC⁰` program on `n > 0` inputs is decided by a program over
`AperiodicResetMonoid d` of length at most `(n + g + 2) ^ (d + 1)`. -/
private theorem exists_aperiodic_program_of_wire {n g : ℕ} (hn : 0 < n)
    (p : Program Unbounded.signature n g) :
    ∀ (d : ℕ) (w : Wire n g), p.wireDepths w ≤ d →
      ∃ (P : MonoidProgram (Fin n) Bool (AperiodicResetMonoid d))
        (S : Set (AperiodicResetMonoid d)),
        P.Decides S (fun x => p.trace Unbounded.interpretation x w) ∧
        P.toList.length ≤ (n + g + 2) ^ (d + 1) := by
  let i₀ : Fin n := ⟨0, hn⟩
  intro d
  induction d with
  | zero => exact fun w hw => exists_boolAnd_program_of_wire_zero p w hw
  | succ d ih =>
    refine exists_resetWreath_program_of_wire_step p ih fun k line _ hchild htrace => ?_
    cases hop : line.op with
    | not =>
      let a₀ : Fin (Unbounded.signature.Arity line.op) := ⟨0, by rw [hop]; exact Nat.zero_lt_one⟩
      obtain ⟨P₀, S₀, hP₀, hlen₀⟩ := ih (line.wires a₀) (hchild a₀)
      obtain ⟨P', S', hP', hlen'⟩ := compl_program_step (N := BoolAnd) hP₀ hlen₀
      exact ⟨P', S', fun x => by
        simpa only [htrace x, Unbounded.interpretation_of_op_eq_not hop] using hP' x, hlen'⟩
    | and m =>
      exact exists_resetWreath_boolGate_of_children p i₀ (MonoidHom.id BoolAnd) id (fun _ => rfl)
        line.wires hchild ih true fun x => by
          rw [htrace x, Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_and hop]
          simp only [↓reduceIte, decide_eq_true_eq]
    | or m =>
      exact exists_resetWreath_boolGate_of_children p i₀ (MonoidHom.id BoolAnd) id (fun _ => rfl)
        line.wires hchild ih false fun x => by
          rw [htrace x, Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_or hop]
          simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]

/-- **Barrington–Thérien converse compiler (`AC⁰ → AperiodicResetMonoid d`)**
[BarringtonTherien1988]: any unbounded fan-in Boolean circuit `C` of depth
at most `d` on `n` inputs is decided by a program over the finite aperiodic monoid
`AperiodicResetMonoid d` of length at most `(n + C.size + 2) ^ (d + 1)`. -/
theorem exists_aperiodic_monoidProgram_of_ac0_circuit {d n : ℕ}
    (C : Circuit Unbounded.signature n 1) (hd : C.depth ≤ d) :
    ∃ (P : MonoidProgram (Fin n) Bool (AperiodicResetMonoid d))
      (S : Set (AperiodicResetMonoid d)),
      P.Decides S (fun x => C.eval Unbounded.interpretation x 0) ∧
      P.toList.length ≤ (n + C.size + 2) ^ (d + 1) :=
  exists_monoidProgram_of_circuit_of_wire C hd fun hn =>
    exists_aperiodic_program_of_wire hn C.program d

/-- **Barrington–Thérien characterization of `AC⁰` (existential form)**
[BarringtonTherien1988]: a language belongs to `AC⁰` if and only if it is
decided by polynomial-length programs over some finite aperiodic monoid. -/
theorem mem_AC0_iff_exists_aperiodic_monoid {L : Language Bool} :
    L ∈ AC0 ↔ ∃ (M : Type) (_ : Monoid M) (_ : Finite M),
      IsAperiodicMonoid M ∧ L ∈ PolyLength Bool M := by
  constructor
  · intro hL
    obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
    refine ⟨AperiodicResetMonoid d, inferInstance, inferInstance,
      isAperiodic_aperiodicResetMonoid d, fun n => (n + s n + 2) ^ (d + 1), by fun_prop,
      fun n => ?_⟩
    obtain ⟨C, hCc, hCd, hCs⟩ := hC n
    obtain ⟨P, S, hPS, hlen⟩ := exists_aperiodic_monoidProgram_of_ac0_circuit C hCd
    refine ⟨P, S, fun x => ?_, hlen.trans ?_⟩
    · have hx := congrFun (hCc x) 0
      simp only [single_apply] at hx
      rw [← hx]
      exact hPS x
    · exact Nat.pow_le_pow_left (by omega) (d + 1)
  · rintro ⟨M, _, _, hM, hL⟩
    exact polyLength_aperiodic_subset_AC0 hM hL

/-- **Barrington–Thérien theorem (`AC⁰ = ⋃_{M aperiodic} PolyLength Bool M`)**
[BarringtonTherien1988]: nonuniform `AC⁰` is exactly the union of
`PolyLength Bool M` over all finite aperiodic monoids `M`. -/
theorem AC0_eq_iUnion_polyLength_aperiodic :
    AC0 = ⋃ M : FiniteAperiodicMonoid, PolyLength Bool M.Carrier := by
  ext L
  rw [mem_AC0_iff_exists_aperiodic_monoid, Set.mem_iUnion]
  constructor
  · rintro ⟨M, hMon, hFin, hAp, hL⟩
    exact ⟨⟨M, hAp⟩, hL⟩
  · rintro ⟨M, hL⟩
    exact ⟨M.Carrier, M.monoid, M.finite, M.aperiodic, hL⟩

/-! #### 5b. Solvable-monoid simulation of `AC⁰[q]` and `ACC⁰` -/

private theorem prod_ofAdd_mult_eq {q m : ℕ} {α : Type*} [DecidableEq α]
    (wires : Fin m → α) (pred : α → Bool) :
    let ws : Finset α := Finset.univ.image wires
    let mult (u : α) : ℕ := (Finset.univ.filter fun a : Fin m => wires a = u).card
    ((ws.attach.toList.map fun u =>
      if pred u.val = true then Multiplicative.ofAdd ((mult u.val : ℕ) : ZMod (max q 1))
      else 1).prod) =
      Multiplicative.ofAdd
        (((Finset.univ.filter fun a : Fin m => pred (wires a) = true).card : ℕ) :
          ZMod (max q 1)) := by
  intro ws mult
  have hof : ∀ l : List (ZMod (max q 1)),
      (l.map Multiplicative.ofAdd).prod = Multiplicative.ofAdd l.sum := fun l => by
    induction l with
    | nil => rfl
    | cons a tl iht => rw [List.map_cons, List.prod_cons, List.sum_cons, iht, ofAdd_add]
  have hmap_eq : (ws.attach.toList.map fun u =>
      if pred u.val = true then Multiplicative.ofAdd ((mult u.val : ℕ) : ZMod (max q 1))
      else 1) =
      (ws.attach.toList.map fun u =>
        if pred u.val = true then ((mult u.val : ℕ) : ZMod (max q 1)) else 0).map
          Multiplicative.ofAdd := by
    rw [List.map_map]
    refine List.map_congr_left fun u _ => ?_
    dsimp only [Function.comp_apply]
    split_ifs <;> rfl
  rw [hmap_eq, hof]
  congr 1
  have htoList : (ws.attach.toList.map fun u =>
      if pred u.val = true then ((mult u.val : ℕ) : ZMod (max q 1)) else 0).sum =
      ((∑ u ∈ ws, if pred u = true then mult u else 0 : ℕ) : ZMod (max q 1)) := by
    have h1 : (ws.attach.toList.map fun u =>
        if pred u.val = true then ((mult u.val : ℕ) : ZMod (max q 1)) else 0).sum =
        ∑ u ∈ ws.attach,
          if pred u.val = true then ((mult u.val : ℕ) : ZMod (max q 1)) else 0 := by
      simp only [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe,
        Multiset.sum_coe]
    rw [h1, ← Finset.sum_attach ws (fun u => if pred u = true then mult u else 0), Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> simp only [Nat.cast_zero]
  rw [htoList]
  congr 1
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := wires) (t := ws)
    (fun a _ => Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩)]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · dsimp only [mult]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hu
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha
    have htr := (Finset.mem_filter.1 ha).2
    rintro rfl
    exact hu htr

private theorem exists_resetWreath_modGate_of_children {q n g d m : ℕ} (hq : 1 ≤ q) (i₀ : Fin n)
    (wires : Fin m → Wire n g) (evalWire : BitString n → Wire n g → Bool)
    (Pu : {u // u ∈ Finset.univ.image wires} →
      MonoidProgram (Fin n) Bool (SolvableResetMonoid q d))
    (Su : {u // u ∈ Finset.univ.image wires} → Set (SolvableResetMonoid q d))
    (hPu : ∀ u, (Pu u).Decides (Su u) (fun x => evalWire x u.val))
    (hlenu : ∀ u, (Pu u).toList.length ≤ (n + g + 2) ^ (d + 1)) :
    ∃ (Q : MonoidProgram (Fin n) Bool (SolvableResetMonoid q (d + 1)))
      (S : Set (SolvableResetMonoid q (d + 1))),
      Q.Decides S (fun x =>
        decide ((Finset.univ.filter fun a : Fin m => evalWire x (wires a) = true).card % q ≠ 0)) ∧
      Q.toList.length ≤ (n + g + 2) ^ (d + 2) := by
  classical
  have hmaxq : max q 1 = q := Nat.max_eq_left hq
  let Nq := BoolAnd × Multiplicative (ZMod (max q 1))
  let ws : Finset (Wire n g) := Finset.univ.image wires
  have hws_card : #ws ≤ n + g := by
    calc #ws ≤ Fintype.card (Wire n g) := Finset.card_le_univ _
      _ = n + g := by simp only [Wire.card]
  let mult (u : Wire n g) : ℕ := (Finset.univ.filter fun a : Fin m => wires a = u).card
  let fn : ws → SolvableResetMonoid q d → Nq := fun u s =>
    (1, if s ∈ Su u then Multiplicative.ofAdd ((mult u.val : ℕ) : ZMod (max q 1)) else 1)
  let items := ws.attach.toList.map fun u => (Pu u, fn u)
  let Q : MonoidProgram (Fin n) Bool (ResetWreath Nq (SolvableResetMonoid q d)) :=
    (items.map fun r =>
      r.1.map ResetWreath.embed *
        FreeMonoid.of (Instruction.const i₀ (ResetWreath.readReset r.2))).prod
  refine ⟨Q, {e | (e.update 1).2 ≠ 1}, fun x => ?_,
    length_prod_embed_readReset_le i₀ ws hws_card Pu hlenu fn⟩
  have heval := (ResetWreath.eval_prod_embed_readReset (N := Nq) i₀ items x).1
  change decide _ = true ↔ ((Q.eval x).update 1).2 ≠ 1
  rw [decide_eq_true_eq, heval]
  let vals : List Nq := items.map fun r => r.2 (r.1.eval x)
  have hsnd : vals.prod.2 = (vals.map Prod.snd).prod :=
    map_list_prod (MonoidHom.snd BoolAnd (Multiplicative (ZMod (max q 1)))) vals
  change _ ↔ vals.prod.2 ≠ 1
  rw [hsnd]
  have hcongr : vals.map Prod.snd = ws.attach.toList.map fun u =>
      if evalWire x u.val = true then Multiplicative.ofAdd ((mult u.val : ℕ) : ZMod (max q 1))
      else 1 := by
    simp only [vals, items, fn, List.map_map]
    refine List.map_congr_left fun u _ => ?_
    dsimp only [Function.comp_apply]
    by_cases hu : evalWire x u.val = true
    · simp only [hu, (hPu u x).1 hu, ↓reduceIte]
    · have hsu : (Pu u).eval x ∉ Su u := fun h => hu ((hPu u x).2 h)
      simp only [hu, hsu, Bool.false_eq_true, ↓reduceIte]
  rw [hcongr, prod_ofAdd_mult_eq wires (evalWire x), ← ofAdd_zero]
  simp only [ne_eq, Equiv.apply_eq_iff_eq, ZMod.natCast_eq_zero_iff, hmaxq,
    Nat.dvd_iff_mod_eq_zero]

/-- Every wire of depth `≤ d` in an `AC⁰[q]` program (`q ≥ 1`) on `n > 0` inputs is decided by a
program over `SolvableResetMonoid q d` of length at most `(n + g + 2) ^ (d + 1)`. -/
private theorem exists_solvable_program_of_wire {q n g : ℕ} (hq : 1 ≤ q) (hn : 0 < n)
    (p : Program Unbounded.extSignature n g) :
    ∀ (d : ℕ) (w : Wire n g), p.wireDepths w ≤ d →
      ∃ (P : MonoidProgram (Fin n) Bool (SolvableResetMonoid q d))
        (S : Set (SolvableResetMonoid q d)),
        P.Decides S (fun x => p.trace (Unbounded.extInterpretation (modGate q)) x w) ∧
        P.toList.length ≤ (n + g + 2) ^ (d + 1) := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  let Nq := BoolAnd × Multiplicative (ZMod (max q 1))
  intro d
  induction d with
  | zero => exact fun w hw => exists_boolAnd_program_of_wire_zero p w hw
  | succ d ih =>
    refine exists_resetWreath_program_of_wire_step (N := Nq) p ih fun k line _ hchild htrace => ?_
    rcases line with ⟨op', wires'⟩
    dsimp only at hchild htrace
    cases op' with
    | ac op0 =>
      cases op0 with
      | not =>
        obtain ⟨P₀, S₀, hP₀, hlen₀⟩ := ih (wires' 0) (hchild 0)
        obtain ⟨P', S', hP', hlen'⟩ := compl_program_step (N := Nq) hP₀ hlen₀
        exact ⟨P', S', fun x => by
          simpa only [htrace x, Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
            using hP' x, hlen'⟩
      | and m =>
        exact exists_resetWreath_boolGate_of_children p i₀
          (MonoidHom.fst BoolAnd (Multiplicative (ZMod (max q 1)))) (fun b => (b, 1))
          (fun _ => rfl) wires' hchild ih true fun x => by
            simp only [htrace x, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
              ↓reduceIte]
      | or m =>
        exact exists_resetWreath_boolGate_of_children p i₀
          (MonoidHom.fst BoolAnd (Multiplicative (ZMod (max q 1)))) (fun b => (b, 1))
          (fun _ => rfl) wires' hchild ih false fun x => by
            simp only [htrace x, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
              Bool.false_eq_true, ↓reduceIte]
    | gate m =>
      obtain ⟨Pu, Su, hPu, hlenu⟩ := exists_children_programs p wires' hchild ih
      obtain ⟨Q, S, hQ, hlen⟩ := exists_resetWreath_modGate_of_children hq i₀ wires'
        (p.trace (Unbounded.extInterpretation (modGate q))) Pu Su hPu hlenu
      dsimp only [SolvableResetMonoid] at Q S hQ hlen
      refine ⟨Q, S, fun x => ?_, hlen⟩
      dsimp only
      rw [htrace x, Unbounded.extInterpretation_gate, modGate]
      convert hQ x
      rfl

/-- **Solvable-monoid compiler for `AC⁰[q]` circuits** (forward `⊆` direction of the
Barrington–Thérien solvable-monoid / `ACC⁰` characterization [BarringtonTherien1988]; the
converse `PolyLength Bool M ⊆ ACC⁰` for finite solvable monoids `M` remains open): for any modulus
`q ≥ 1`, any `AC⁰[q]` circuit `C` of depth at most `d` on `n` inputs is decided by a program over
the finite solvable monoid `SolvableResetMonoid q d` of length at most
`(n + C.size + 2) ^ (d + 1)`. -/
theorem exists_solvable_monoidProgram_of_ac0Mod_circuit {q d n : ℕ} (hq : 1 ≤ q)
    (C : Circuit Unbounded.extSignature n 1) (hd : C.depth ≤ d) :
    ∃ (P : MonoidProgram (Fin n) Bool (SolvableResetMonoid q d))
      (S : Set (SolvableResetMonoid q d)),
      P.Decides S (fun x => C.eval (Unbounded.extInterpretation (modGate q)) x 0) ∧
      P.toList.length ≤ (n + C.size + 2) ^ (d + 1) :=
  exists_monoidProgram_of_circuit_of_wire C hd fun hn =>
    exists_solvable_program_of_wire hq hn C.program d

/-- Every language in `AC⁰[q]` (for any modulus `q : ℕ`, including `q = 0, 1`) is decided by
polynomial-length programs over some finite solvable monoid (forward `⊆` direction of the
Barrington–Thérien solvable-monoid / `ACC⁰` characterization [BarringtonTherien1988]; the
converse `PolyLength Bool M ⊆ ACC⁰` for finite solvable monoids `M` remains open). -/
theorem exists_solvableMonoid_polyLength_of_mem_AC0Mod {q : ℕ} {L : Language Bool}
    (hL : L ∈ AC0Mod q) :
    ∃ (M : Type) (_ : Monoid M) (_ : Finite M),
      IsSolvableMonoid M ∧ L ∈ PolyLength Bool M := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [AC0Mod_zero] at hL
    obtain ⟨M, hMon, hFin, hAp, hLM⟩ := mem_AC0_iff_exists_aperiodic_monoid.1 hL
    exact ⟨M, hMon, hFin, isSolvableMonoid_of_isAperiodic hAp, hLM⟩
  · obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
    refine ⟨SolvableResetMonoid q d, inferInstance, inferInstance,
      isSolvable_solvableResetMonoid q d, fun n => (n + s n + 2) ^ (d + 1), by fun_prop,
      fun n => ?_⟩
    obtain ⟨C, hCc, hCd, hCs⟩ := hC n
    obtain ⟨P, S, hPS, hlen⟩ := exists_solvable_monoidProgram_of_ac0Mod_circuit hq C hCd
    refine ⟨P, S, fun x => ?_, hlen.trans ?_⟩
    · have hx := congrFun (hCc x) 0
      simp only [single_apply] at hx
      rw [← hx]
      exact hPS x
    · exact Nat.pow_le_pow_left (by omega) (d + 1)

/-- Every language in `ACC⁰` is decided by polynomial-length programs over some finite solvable
monoid (forward `⊆` direction of the Barrington–Thérien solvable-monoid / `ACC⁰` characterization
[BarringtonTherien1988]; the converse `PolyLength Bool M ⊆ ACC⁰` for finite solvable monoids `M`
remains open). -/
theorem exists_solvableMonoid_polyLength_of_mem_ACC0 {L : Language Bool} (hL : L ∈ ACC0) :
    ∃ (M : Type) (_ : Monoid M) (_ : Finite M),
      IsSolvableMonoid M ∧ L ∈ PolyLength Bool M := by
  obtain ⟨q, -, hLq⟩ := mem_ACC0_iff.1 hL
  exact exists_solvableMonoid_polyLength_of_mem_AC0Mod hLq

/-- **`ACC⁰ ⊆ ⋃_{M solvable} PolyLength Bool M`** (over finite solvable monoids): proves only the
forward `⊆` direction of the Barrington–Thérien solvable-monoid / `ACC⁰` characterization
[BarringtonTherien1988]; the converse `PolyLength Bool M ⊆ ACC⁰` for finite solvable monoids `M`
remains open. -/
theorem ACC0_subset_iUnion_polyLength_solvable :
    ACC0 ⊆ ⋃ M : FiniteSolvableMonoid, PolyLength Bool M.Carrier := by
  intro L hL
  rw [Set.mem_iUnion]
  obtain ⟨M, hMon, hFin, hSolv, hLM⟩ := exists_solvableMonoid_polyLength_of_mem_ACC0 hL
  exact ⟨⟨M, hSolv⟩, hLM⟩

/-! #### 5c. Unconditional lower bounds against all finite aperiodic monoid programs -/

/-- **Parity is not decided by polynomial-length programs over any finite aperiodic monoid**
[BarringtonTherien1988], [Hastad1986, Section 4]. -/
theorem parity_notMem_polyLength_of_isAperiodic {M : Type*} [Monoid M] [Finite M]
    (hM : IsAperiodicMonoid M) : Language.ofSlices parity ∉ PolyLength Bool M :=
  fun h => parity_notMem_AC0 (polyLength_aperiodic_subset_AC0 hM h)

/-- **Majority is not decided by polynomial-length programs over any finite aperiodic monoid**
[BarringtonTherien1988], [FurstSaxeSipser1984]. -/
theorem majority_notMem_polyLength_of_isAperiodic {M : Type*} [Monoid M] [Finite M]
    (hM : IsAperiodicMonoid M) : Language.ofSlices majority ∉ PolyLength Bool M :=
  fun h => majority_notMem_AC0 (polyLength_aperiodic_subset_AC0 hM h)

/-- **Unconditional separation `P ⊄ ⋃_{M aperiodic} PolyLength Bool M`**: parity lies in `P` and
escapes polynomial-length programs over every finite aperiodic monoid simultaneously. -/
theorem exists_mem_P_notMem_polyLength_of_isAperiodic.{u} :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧
      ∀ (M : Type u) [Monoid M] [Finite M], IsAperiodicMonoid M → L ∉ PolyLength Bool M :=
  ⟨Language.ofSlices parity, parity_mem_P,
    fun _ _ _ hM => parity_notMem_polyLength_of_isAperiodic hM⟩

end ConverseAndSeparations

end Cslib.Circuits.Boolean
