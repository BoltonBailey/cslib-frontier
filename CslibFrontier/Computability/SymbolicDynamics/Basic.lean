/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.Language
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.DiscreteQuotient

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Sided Subshifts, Block Languages, and Sliding Block Codes

Core symbolic-dynamics definitions over two-sided sequences `ℤ → A` following
[Béal and Perrin, Chapter 10][BealPerrin1997] and [Lind and Marcus][LindMarcus1995].

A `Subshift A` is a shift-invariant subset of `ℤ → A` closed under matching all finite blocks
(equivalently, closed in the product of the discrete topology on `A`). We define its block
language, shifts of finite type (`Subshift.IsSFT`), topologically mixing subshifts
(`Subshift.IsMixing`), sliding block codes (`ShiftHom`), embeddings (`Subshift.Embeds`,
`Subshift.ProperlyEmbeds`), conjugacies (`ShiftEquiv`), and least-period point counts
(`Subshift.leastPeriodCount`), and establish the Curtis–Hedlund–Lyndon characterization of
sliding block codes for finite alphabets.

## Main definitions

* `Cslib.SymbolicDynamics.shift`, `Cslib.SymbolicDynamics.shiftBy`: left shift and integer shifts.
* `Cslib.SymbolicDynamics.block`, `Cslib.SymbolicDynamics.OccursIn`: finite blocks in `ℤ → A`.
* `Cslib.SymbolicDynamics.Subshift`: two-sided subshift over an alphabet `A`.
* `Cslib.SymbolicDynamics.Subshift.language`: the block language of a subshift.
* `Cslib.SymbolicDynamics.Subshift.ofForbidden`, `Cslib.SymbolicDynamics.Subshift.IsSFT`:
  subshifts defined by forbidden words and shifts of finite type.
* `Cslib.SymbolicDynamics.Subshift.IsMixing`: topologically mixing subshifts.
* `Cslib.SymbolicDynamics.IsSlidingBlockCode`, `Cslib.SymbolicDynamics.ShiftHom`,
  `Cslib.SymbolicDynamics.ShiftEquiv`: sliding block codes and topological conjugacies.
* `Cslib.SymbolicDynamics.Subshift.Embeds`, `Cslib.SymbolicDynamics.Subshift.ProperlyEmbeds`:
  embeddings and proper embeddings between subshifts (topological conjugacies onto a subshift or
  proper subshift of the target).
* `Cslib.SymbolicDynamics.IsPeriodic`, `Cslib.SymbolicDynamics.HasLeastPeriod`,
  `Cslib.SymbolicDynamics.Subshift.leastPeriodCount`: periodic points and least-period counts.

## Main results

* `Cslib.SymbolicDynamics.Subshift.isClosed`: every subshift is closed in the product of the
  discrete topology on `A`.
* `Cslib.SymbolicDynamics.isSlidingBlockCode_iff_continuous_shiftComm`: the
  Curtis–Hedlund–Lyndon theorem for finite alphabets.
* `Cslib.SymbolicDynamics.ShiftHom.exists_equiv_image_of_injective`: every injective sliding
  block code on a subshift over a finite alphabet induces a conjugacy onto its image subshift.
* `Cslib.SymbolicDynamics.Subshift.embeds_iff_exists_injective`,
  `Cslib.SymbolicDynamics.Subshift.properlyEmbeds_iff_exists_injective_not_surjective`: over
  finite alphabets, embeddings and proper embeddings are equivalent to injective (respectively,
  injective non-surjective) sliding block codes.
* `Cslib.SymbolicDynamics.ShiftHom.leastPeriodCount_le_of_injective`: injective sliding block
  codes bound least-period counts `q_p(X) ≤ q_p(Y)`.

## References

* [M.-P. Béal and D. Perrin, *Symbolic Dynamics and Finite Automata*][BealPerrin1997]
* [D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*][LindMarcus1995]
-/

public section

namespace Cslib.SymbolicDynamics

section Sequences

variable {A : Type*}

/-- The left shift map on two-sided sequences: `(shift x) i = x (i + 1)`. -/
@[expose] def shift (x : ℤ → A) : ℤ → A :=
  fun i => x (i + 1)

/-- Shift a two-sided sequence by an integer offset `k`: `(shiftBy k x) i = x (i + k)`. -/
@[expose] def shiftBy (k : ℤ) (x : ℤ → A) : ℤ → A :=
  fun i => x (i + k)

@[simp] theorem shift_apply (x : ℤ → A) (i : ℤ) : shift x i = x (i + 1) := rfl

@[simp] theorem shiftBy_apply (k : ℤ) (x : ℤ → A) (i : ℤ) : shiftBy k x i = x (i + k) := rfl

@[simp] theorem shiftBy_zero (x : ℤ → A) : shiftBy 0 x = x := by
  funext i; simp

@[simp] theorem shiftBy_one (x : ℤ → A) : shiftBy 1 x = shift x := rfl

theorem shiftBy_add (j k : ℤ) (x : ℤ → A) : shiftBy (j + k) x = shiftBy j (shiftBy k x) := by
  funext i
  simp only [shiftBy_apply]
  congr 1
  ring

theorem shiftBy_shiftBy (j k : ℤ) (x : ℤ → A) :
    shiftBy j (shiftBy k x) = shiftBy (j + k) x :=
  (shiftBy_add j k x).symm

theorem shift_iterate (n : ℕ) (x : ℤ → A) : shift^[n] x = shiftBy (n : ℤ) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    funext i
    simp only [shiftBy_apply, shift_apply, Nat.cast_add, Nat.cast_one]
    congr 1
    ring

/-- The finite length-`n` block of `x : ℤ → A` starting at position `i : ℤ`. -/
@[expose] def block (x : ℤ → A) (i : ℤ) (n : ℕ) : List A :=
  List.ofFn fun k : Fin n => x (i + k)

@[simp] theorem length_block (x : ℤ → A) (i : ℤ) (n : ℕ) : (block x i n).length = n := by
  simp [block]

@[simp] theorem getElem_block (x : ℤ → A) (i : ℤ) (n : ℕ) (k : ℕ)
    (hk : k < (block x i n).length) :
    (block x i n)[k] = x (i + k) := by
  simp [block]

@[simp] theorem block_zero (x : ℤ → A) (i : ℤ) : block x i 0 = [] := by
  simp [block]

theorem block_one (x : ℤ → A) (i : ℤ) : block x i 1 = [x i] := by
  simp [block]

theorem block_shiftBy (k : ℤ) (x : ℤ → A) (i : ℤ) (n : ℕ) :
    block (shiftBy k x) i n = block x (i + k) n := by
  apply List.ext_getElem
  · simp
  · intro j hj₁ _
    simp only [getElem_block, shiftBy_apply]
    congr 1
    ring

theorem block_shift (x : ℤ → A) (i : ℤ) (n : ℕ) :
    block (shift x) i n = block x (i + 1) n :=
  block_shiftBy 1 x i n

theorem block_add (x : ℤ → A) (i : ℤ) (m n : ℕ) :
    block x i (m + n) = block x i m ++ block x (i + m) n := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ _
    rw [getElem_block]
    by_cases hkm : k < m
    · rw [List.getElem_append_left (by simpa using hkm), getElem_block]
    · have hm : m ≤ k := Nat.le_of_not_lt hkm
      rw [List.getElem_append_right (by simpa using hm), getElem_block]
      simp only [length_block]
      congr 1
      omega

theorem block_take (x : ℤ → A) (i : ℤ) (n m : ℕ) :
    (block x i n).take m = block x i (min m n) := by
  apply List.ext_getElem <;> simp

theorem block_drop (x : ℤ → A) (i : ℤ) (n m : ℕ) :
    (block x i n).drop m = block x (i + m) (n - m) := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ _
    simp only [List.getElem_drop, getElem_block]
    congr 1
    omega

theorem block_eq_iff (x y : ℤ → A) (i j : ℤ) (n : ℕ) :
    block x i n = block y j n ↔ ∀ k : ℕ, k < n → x (i + k) = y (j + k) := by
  constructor
  · intro h k hk
    have := congrArg (fun l => l[k]?) h
    simpa [hk] using this
  · intro h
    apply List.ext_getElem
    · simp
    · intro k hk₁ _
      simp only [getElem_block]
      exact h k (by simpa using hk₁)

/-- A finite word `w` occurs in `x : ℤ → A` if it appears as a contiguous block of `x`. -/
@[expose] def OccursIn (w : List A) (x : ℤ → A) : Prop :=
  ∃ i : ℤ, block x i w.length = w

theorem occursIn_shiftBy_iff (k : ℤ) (w : List A) (x : ℤ → A) :
    OccursIn w (shiftBy k x) ↔ OccursIn w x := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i + k, by rwa [block_shiftBy] at hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i - k, by rw [block_shiftBy, sub_add_cancel]; exact hi⟩

theorem occursIn_of_infix {u w : List A} {x : ℤ → A} (hinf : u <:+: w) (hw : OccursIn w x) :
    OccursIn u x := by
  rcases hinf with ⟨p, s, rfl⟩
  rcases hw with ⟨i, hi⟩
  refine ⟨i + p.length, ?_⟩
  have h1 : (block x i (p ++ u ++ s).length).drop p.length = u ++ s := by
    rw [hi, List.append_assoc, List.drop_left]
  have h2 := congrArg (List.take u.length) h1
  rw [List.take_left, block_drop, block_take] at h2
  have hmin : min u.length ((p ++ u ++ s).length - p.length) = u.length := by
    simp
  rwa [hmin] at h2

/-- The bi-infinite periodic sequence obtained by repeating a nonempty word `w`. -/
@[expose] def periodicSeq (w : List A) (hw : 0 < w.length) : ℤ → A :=
  fun i => w[(i % (w.length : ℤ)).toNat]'(by
    have hpos : (0 : ℤ) < w.length := Int.natCast_pos.mpr hw
    have h0 : 0 ≤ i % (w.length : ℤ) := Int.emod_nonneg i (ne_of_gt hpos)
    have hlt : i % (w.length : ℤ) < w.length := Int.emod_lt_of_pos i hpos
    omega)

theorem periodicSeq_add_length (w : List A) (hw : 0 < w.length) (i : ℤ) :
    periodicSeq w hw (i + w.length) = periodicSeq w hw i := by
  simp [periodicSeq]

theorem block_periodicSeq_zero (w : List A) (hw : 0 < w.length) :
    block (periodicSeq w hw) 0 w.length = w := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ _
    have hk : k < w.length := by simpa using hk₁
    simp only [getElem_block, zero_add, periodicSeq]
    congr 1
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg k) (Int.ofNat_lt.mpr hk)]
    exact Int.toNat_natCast k

theorem periodicSeq_natCast {w : List A} (hw : 0 < w.length) {k : ℕ} (hk : k < w.length) :
    periodicSeq w hw k = w[k]'hk := by
  have h := congrArg (fun l => l[k]?) (block_periodicSeq_zero w hw)
  rw [List.getElem?_eq_getElem (by rw [length_block]; exact hk),
    List.getElem?_eq_getElem hk, getElem_block, zero_add] at h
  exact Option.some.inj h

/-- A two-sided sequence `x` is periodic with period `p` if `p > 0` and `x (i + p) = x i` for
all `i : ℤ`. -/
@[expose] def IsPeriodic (x : ℤ → A) (p : ℕ) : Prop :=
  0 < p ∧ ∀ i : ℤ, x (i + p) = x i

/-- A two-sided sequence `x` has least period `p` if `p` is the smallest positive period of `x`. -/
@[expose] def HasLeastPeriod (x : ℤ → A) (p : ℕ) : Prop :=
  IsPeriodic x p ∧ ∀ q : ℕ, 0 < q → q < p → ¬ IsPeriodic x q

theorem isPeriodic_iff_shiftBy {x : ℤ → A} {p : ℕ} :
    IsPeriodic x p ↔ 0 < p ∧ shiftBy (p : ℤ) x = x := by
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, funext h⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun i => congrFun h i⟩

theorem isPeriodic_shiftBy_iff (k : ℤ) (x : ℤ → A) (p : ℕ) :
    IsPeriodic (shiftBy k x) p ↔ IsPeriodic x p := by
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun i => ?_⟩
    have := h (i - k)
    simpa [shiftBy, sub_add_cancel, sub_add_eq_add_sub] using this
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun i => ?_⟩
    simpa [shiftBy, add_assoc, add_comm, add_left_comm] using h (i + k)

theorem hasLeastPeriod_shiftBy_iff (k : ℤ) (x : ℤ → A) (p : ℕ) :
    HasLeastPeriod (shiftBy k x) p ↔ HasLeastPeriod x p := by
  simp only [HasLeastPeriod, isPeriodic_shiftBy_iff]

theorem isPeriodic_periodicSeq (w : List A) (hw : 0 < w.length) :
    IsPeriodic (periodicSeq w hw) w.length :=
  ⟨hw, periodicSeq_add_length w hw⟩

theorem isPeriodic_add_mul {x : ℤ → A} {p : ℕ} (hx : IsPeriodic x p) (k : ℤ) (i : ℤ) :
    x (i + k * p) = x i := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h : i + ((n : ℤ) + 1) * p = (i + n * p) + p := by ring
    rw [h, hx.right, ih]
  | pred n ih =>
    have h : i + (-(n : ℤ) - 1) * p + p = i + (-(n : ℤ)) * p := by ring
    rw [← hx.right (i + (-(n : ℤ) - 1) * p), h, ih]

theorem isPeriodic_eq_of_block_eq {x y : ℤ → A} {p : ℕ}
    (hx : IsPeriodic x p) (hy : IsPeriodic y p) (i : ℤ)
    (hblk : block x i p = block y i p) : x = y := by
  funext j
  have hpos : (0 : ℤ) < p := Int.natCast_pos.mpr hx.left
  let r : ℤ := (j - i) % p
  let q : ℤ := (j - i) / p
  have hr0 : 0 ≤ r := Int.emod_nonneg (j - i) (ne_of_gt hpos)
  have hrlt : r < p := Int.emod_lt_of_pos (j - i) hpos
  have hj : j = (i + r.toNat) + q * p := by
    have hdiv : (p : ℤ) * q + r = j - i := Int.mul_ediv_add_emod (j - i) p
    have hrnat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    linarith
  rw [hj, isPeriodic_add_mul hx, isPeriodic_add_mul hy]
  exact (block_eq_iff x y i i p).mp hblk r.toNat (by omega)

theorem exists_hasLeastPeriod_of_isPeriodic {x : ℤ → A} {p : ℕ} (hx : IsPeriodic x p) :
    ∃ d : ℕ, d ∣ p ∧ HasLeastPeriod x d := by
  classical
  let d : ℕ := Nat.find (⟨p, hx⟩ : ∃ q, IsPeriodic x q)
  have hd : IsPeriodic x d := Nat.find_spec (⟨p, hx⟩ : ∃ q, IsPeriodic x q)
  have hmin : ∀ q, q < d → ¬ IsPeriodic x q := fun q hq => Nat.find_min _ hq
  refine ⟨d, ?_, hd, fun q _ hq => hmin q hq⟩
  by_contra hndiv
  have hrem_pos : 0 < p % d := Nat.pos_of_ne_zero fun h0 => hndiv (Nat.dvd_of_mod_eq_zero h0)
  have hrem_lt : p % d < d := Nat.mod_lt p hd.left
  have hrem_per : IsPeriodic x (p % d) := by
    refine ⟨hrem_pos, fun i => ?_⟩
    have hdiv : d * (p / d) + p % d = p := Nat.div_add_mod p d
    have h1 : i + (p : ℤ) = (i + (p % d : ℕ)) + ((p / d : ℕ) : ℤ) * d := by
      have hdivZ : (d : ℤ) * (p / d : ℕ) + (p % d : ℕ) = (p : ℤ) := by exact_mod_cast hdiv
      linarith
    have h2 := hx.right i
    rw [h1, isPeriodic_add_mul hd] at h2
    exact h2
  exact hmin (p % d) hrem_lt hrem_per

end Sequences

/-- A two-sided subshift over an alphabet `A`: a shift-invariant subset of `ℤ → A` closed under
matching every finite block (equivalently, closed in the product of the discrete topology on `A`).
-/
structure Subshift (A : Type*) where
  /-- The underlying set of bi-infinite sequences. -/
  carrier : Set (ℤ → A)
  /-- Shift invariance: `σ x ∈ X ↔ x ∈ X`. -/
  shift_mem_iff' : ∀ x, shift x ∈ carrier ↔ x ∈ carrier
  /-- Closure under finite blocks: if every finite block of `x` occurs in some element of `X` at
  the same coordinates, then `x ∈ X`. -/
  closed_of_blocks' : ∀ x : ℤ → A,
    (∀ (i : ℤ) (n : ℕ), ∃ y ∈ carrier, block y i n = block x i n) → x ∈ carrier

namespace Subshift

variable {A B : Type*}

instance : SetLike (Subshift A) (ℤ → A) where
  coe X := X.carrier
  coe_injective X Y h := by cases X; cases Y; congr

@[ext] theorem ext {X Y : Subshift A} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  SetLike.ext h

theorem shift_mem_iff (X : Subshift A) (x : ℤ → A) : shift x ∈ X ↔ x ∈ X :=
  X.shift_mem_iff' x

theorem shiftBy_mem_iff (X : Subshift A) (k : ℤ) (x : ℤ → A) :
    shiftBy k x ∈ X ↔ x ∈ X := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h : shiftBy (↑n + 1) x = shift (shiftBy (↑n) x) := by
      funext i; simp only [shiftBy_apply, shift_apply]; congr 1; ring
    rw [h, X.shift_mem_iff, ih]
  | pred n ih =>
    have h : shift (shiftBy (-(↑n : ℤ) - 1) x) = shiftBy (-(↑n : ℤ)) x := by
      funext i; simp only [shift_apply, shiftBy_apply]; congr 1; ring
    rw [← X.shift_mem_iff, h, ih]

theorem closed_of_blocks (X : Subshift A) {x : ℤ → A}
    (h : ∀ (i : ℤ) (n : ℕ), ∃ y ∈ X, block y i n = block x i n) : x ∈ X :=
  X.closed_of_blocks' x h

/-- The block language of a subshift `X`: all finite words occurring in some sequence of `X`. -/
@[expose] def language (X : Subshift A) : Language A :=
  {w : List A | ∃ x ∈ X, OccursIn w x}

theorem mem_language_iff {X : Subshift A} {w : List A} :
    w ∈ X.language ↔ ∃ x ∈ X, block x 0 w.length = w := by
  constructor
  · rintro ⟨x, hx, i, hi⟩
    refine ⟨shiftBy i x, (X.shiftBy_mem_iff i x).mpr hx, ?_⟩
    simpa [block_shiftBy] using hi
  · rintro ⟨x, hx, h0⟩
    exact ⟨x, hx, 0, h0⟩

theorem block_mem_language {X : Subshift A} {x : ℤ → A} (hx : x ∈ X) (i : ℤ) (n : ℕ) :
    block x i n ∈ X.language :=
  ⟨x, hx, i, by simp⟩

theorem mem_language_of_infix {X : Subshift A} {u w : List A}
    (hinf : u <:+: w) (hw : w ∈ X.language) : u ∈ X.language := by
  rcases hw with ⟨x, hx, hocc⟩
  exact ⟨x, hx, occursIn_of_infix hinf hocc⟩

theorem mem_iff_forall_block_mem_language (X : Subshift A) (x : ℤ → A) :
    x ∈ X ↔ ∀ (i : ℤ) (n : ℕ), block x i n ∈ X.language := by
  constructor
  · intro hx i n
    exact X.block_mem_language hx i n
  · intro h
    refine X.closed_of_blocks fun i n => ?_
    rcases (X.mem_language_iff).mp (h i n) with ⟨y, hy, hy0⟩
    refine ⟨shiftBy (-i) y, (X.shiftBy_mem_iff (-i) y).mpr hy, ?_⟩
    rw [block_shiftBy, add_neg_cancel]
    simpa using hy0

theorem eq_of_language_eq {X Y : Subshift A} (h : X.language = Y.language) : X = Y := by
  ext x
  rw [X.mem_iff_forall_block_mem_language, Y.mem_iff_forall_block_mem_language, h]

theorem language_ssubset_of_ssubset {X Y : Subshift A}
    (hsub : (X : Set (ℤ → A)) ⊂ (Y : Set (ℤ → A))) :
    ∃ w ∈ Y.language, w ∉ X.language := by
  by_contra hall
  push Not at hall
  have hXY : (Y : Set (ℤ → A)) ⊆ (X : Set (ℤ → A)) := by
    intro y hy
    change y ∈ X
    rw [X.mem_iff_forall_block_mem_language]
    intro i n
    exact hall _ (Y.block_mem_language hy i n)
  exact hsub.not_ge hXY

/-- The set of length-`n` blocks in the language of `X`. -/
@[expose] def blocks (X : Subshift A) (n : ℕ) : Set (List A) :=
  {w : List A | w ∈ X.language ∧ w.length = n}

theorem blocks_finite [Finite A] (X : Subshift A) (n : ℕ) : (X.blocks n).Finite := by
  have hsub : X.blocks n ⊆ Set.range (fun f : Fin n → A => List.ofFn f) := by
    intro w ⟨_, hlen⟩
    refine ⟨fun k => w[k.val]'(hlen.symm ▸ k.isLt), ?_⟩
    apply List.ext_getElem <;> simp [hlen]
  exact (Set.finite_range _).subset hsub

/-- The subshift defined by forbidding all words in `F`. -/
def ofForbidden (F : Set (List A)) : Subshift A where
  carrier := {x : ℤ → A | ∀ w ∈ F, ¬ OccursIn w x}
  shift_mem_iff' x := by
    constructor <;> intro hx w hw hocc
    · exact hx w hw ((occursIn_shiftBy_iff 1 w x).mpr hocc)
    · exact hx w hw ((occursIn_shiftBy_iff 1 w x).mp hocc)
  closed_of_blocks' x hx w hw hocc := by
    rcases hocc with ⟨i, hi⟩
    rcases hx i w.length with ⟨y, hy, hyx⟩
    exact hy w hw ⟨i, hyx.trans hi⟩

@[simp] theorem mem_ofForbidden {F : Set (List A)} {x : ℤ → A} :
    x ∈ ofForbidden F ↔ ∀ w ∈ F, ¬ OccursIn w x := Iff.rfl

/-- The full shift `A^ℤ`. -/
def fullShift (A : Type*) : Subshift A :=
  ofForbidden ∅

@[simp] theorem mem_fullShift (x : ℤ → A) : x ∈ fullShift A := by
  simp [fullShift]

private theorem union_closed_of_blocks (X Y : Subshift A) (x : ℤ → A)
    (hx : ∀ (i : ℤ) (n : ℕ),
      ∃ y ∈ (X : Set (ℤ → A)) ∪ (Y : Set (ℤ → A)), block y i n = block x i n) :
    x ∈ (X : Set (ℤ → A)) ∪ (Y : Set (ℤ → A)) := by
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  rcases hnot with ⟨hX, hY⟩
  change x ∉ X at hX
  change x ∉ Y at hY
  rw [X.mem_iff_forall_block_mem_language] at hX
  rw [Y.mem_iff_forall_block_mem_language] at hY
  push Not at hX hY
  rcases hX with ⟨i₁, n₁, h₁⟩
  rcases hY with ⟨i₂, n₂, h₂⟩
  let lo : ℤ := min i₁ i₂
  let hi : ℤ := max (i₁ + n₁) (i₂ + n₂)
  let len : ℕ := (hi - lo).toNat
  have hinf : ∀ (i : ℤ) (n : ℕ), lo ≤ i → i + n ≤ hi → block x i n <:+: block x lo len := by
    intro i n hlo hhi
    refine ⟨block x lo (i - lo).toNat, block x (i + n) (hi - (i + n)).toNat, ?_⟩
    have hsum : (i - lo).toNat + n + (hi - (i + n)).toNat = len := by dsimp [len]; omega
    rw [← hsum, block_add, block_add]
    have ha : lo + ((i - lo).toNat : ℤ) = i := by omega
    have hb : lo + (((i - lo).toNat + n : ℕ) : ℤ) = i + n := by omega
    rw [ha, hb]
  rcases hx lo len with ⟨y, hyX | hyY, hyx⟩
  · exact h₁ (X.mem_language_of_infix (hinf i₁ n₁ (min_le_left _ _) (le_max_left _ _))
      ⟨y, hyX, lo, by simpa using hyx⟩)
  · exact h₂ (Y.mem_language_of_infix (hinf i₂ n₂ (min_le_right _ _) (le_max_right _ _))
      ⟨y, hyY, lo, by simpa using hyx⟩)

/-- The union of two subshifts over the same alphabet. -/
def union (X Y : Subshift A) : Subshift A where
  carrier := (X : Set (ℤ → A)) ∪ (Y : Set (ℤ → A))
  shift_mem_iff' x := by
    simp [SetLike.mem_coe, X.shift_mem_iff, Y.shift_mem_iff]
  closed_of_blocks' := union_closed_of_blocks X Y

@[simp] theorem mem_union {X Y : Subshift A} {x : ℤ → A} :
    x ∈ X.union Y ↔ x ∈ X ∨ x ∈ Y := Iff.rfl

/-- The intersection of two subshifts over the same alphabet. -/
def inter (X Y : Subshift A) : Subshift A where
  carrier := (X : Set (ℤ → A)) ∩ (Y : Set (ℤ → A))
  shift_mem_iff' x := by
    simp only [Set.mem_inter_iff, SetLike.mem_coe, X.shift_mem_iff, Y.shift_mem_iff]
  closed_of_blocks' x hx := by
    refine ⟨X.closed_of_blocks fun i n => ?_, Y.closed_of_blocks fun i n => ?_⟩
    · obtain ⟨y, hy, h⟩ := hx i n
      exact ⟨y, hy.1, h⟩
    · obtain ⟨y, hy, h⟩ := hx i n
      exact ⟨y, hy.2, h⟩

@[simp] theorem mem_inter {X Y : Subshift A} {x : ℤ → A} :
    x ∈ X.inter Y ↔ x ∈ X ∧ x ∈ Y := Iff.rfl

theorem language_union (X Y : Subshift A) :
    (X.union Y).language = X.language + Y.language := by
  ext w
  constructor
  · rintro ⟨x, hxX | hxY, hocc⟩
    · exact Or.inl ⟨x, hxX, hocc⟩
    · exact Or.inr ⟨x, hxY, hocc⟩
  · rintro (⟨x, hx, hocc⟩ | ⟨x, hx, hocc⟩)
    · exact ⟨x, Or.inl hx, hocc⟩
    · exact ⟨x, Or.inr hx, hocc⟩

/-- A subshift is a shift of finite type (SFT) if it is defined by a finite set of forbidden
words. -/
@[expose] def IsSFT (X : Subshift A) : Prop :=
  ∃ F : Finset (List A), X = ofForbidden (F : Set (List A))

/-- A subshift `X` is topologically mixing if for any two blocks `u, v ∈ X.language` there is
`N` such that for every `k ≥ N` there exists a length-`k` block `w` with `u ++ w ++ v` in
`X.language`. -/
@[expose] def IsMixing (X : Subshift A) : Prop :=
  ∀ u ∈ X.language, ∀ v ∈ X.language,
    ∃ N : ℕ, ∀ k ≥ N, ∃ w : List A, w.length = k ∧ u ++ w ++ v ∈ X.language

/-- The number `q_p(X)` of periodic points in `X` of least period `p` (for a finite alphabet
`A`). -/
-- Finiteness restricts the public domain; `Nat.card` itself does not require it.
@[nolint unusedArguments]
noncomputable def leastPeriodCount [Finite A] (X : Subshift A) (p : ℕ) : ℕ :=
  Nat.card {x : ℤ → A // x ∈ X ∧ HasLeastPeriod x p}

theorem leastPeriodCount_eq_card [Finite A] (X : Subshift A) (p : ℕ) :
    X.leastPeriodCount p = Nat.card {x : ℤ → A // x ∈ X ∧ HasLeastPeriod x p} := by rfl

theorem finite_hasLeastPeriod [Finite A] (X : Subshift A) (p : ℕ) :
    Set.Finite {x : ℤ → A | x ∈ X ∧ HasLeastPeriod x p} := by
  by_cases hp : p = 0
  · subst hp
    have hempty : {x : ℤ → A | x ∈ X ∧ HasLeastPeriod x 0} = ∅ := by
      ext x; simp [HasLeastPeriod, IsPeriodic]
    rw [hempty]
    exact Set.finite_empty
  · have hinj : Set.InjOn (fun x : ℤ → A => fun k : Fin p => x k.val)
        {x : ℤ → A | x ∈ X ∧ HasLeastPeriod x p} := by
      intro x hx y hy hxy
      refine isPeriodic_eq_of_block_eq hx.right.left hy.right.left 0 ?_
      rw [block_eq_iff]
      intro k hk
      simpa using congrFun hxy ⟨k, hk⟩
    exact Set.Finite.of_finite_image (Set.toFinite _) hinj

section Topology

variable [TopologicalSpace A] [DiscreteTopology A]

/-- Every cylinder set fixing a finite block is open in the discrete product topology. -/
theorem isOpen_block_eq (i : ℤ) (n : ℕ) (w : List A) :
    IsOpen {y : ℤ → A | block y i n = w} := by
  by_cases hw : w.length = n
  · have heq : {y : ℤ → A | block y i n = w} =
        ⋂ k : Fin n, (fun y : ℤ → A => y (i + k)) ⁻¹' {w[k.val]'(hw.symm ▸ k.isLt)} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h k
        have hget := congrArg (fun l => l[k.val]?) h
        rw [List.getElem?_eq_getElem (by rw [length_block]; exact k.isLt),
          List.getElem?_eq_getElem (hw.symm ▸ k.isLt), getElem_block] at hget
        exact Option.some.inj hget
      · intro h
        apply List.ext_getElem (by simp [hw])
        intro k hk₁ _
        simp only [getElem_block]
        exact h ⟨k, by simpa using hk₁⟩
    rw [heq]
    exact isOpen_iInter_of_finite fun k => (isOpen_discrete _).preimage (continuous_apply _)
  · have hempty : {y : ℤ → A | block y i n = w} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hw (by rw [← h, length_block])
    rw [hempty]
    exact isOpen_empty

omit [DiscreteTopology A] in
private theorem exists_radius_subset_of_isOpen {U : Set (ℤ → A)} (hU : IsOpen U) {x : ℤ → A}
    (hxU : x ∈ U) :
    ∃ r : ℕ, ∀ y : ℤ → A,
      block y (-(r : ℤ)) (2 * r + 1) = block x (-(r : ℤ)) (2 * r + 1) → y ∈ U := by
  rw [isOpen_pi_iff] at hU
  rcases hU x hxU with ⟨I, u, hu, hIu⟩
  let r : ℕ := I.sup fun j => j.natAbs
  refine ⟨r, fun y hblk => hIu fun j hj => ?_⟩
  have hjr : j.natAbs ≤ r := Finset.le_sup (f := fun j : ℤ => j.natAbs) hj
  have hklt : (j + r).toNat < 2 * r + 1 := by omega
  have heq := (block_eq_iff y x (-(r : ℤ)) (-(r : ℤ)) (2 * r + 1)).mp hblk (j + r).toNat hklt
  have hj_eq : -(r : ℤ) + ((j + r).toNat : ℤ) = j := by omega
  rw [hj_eq] at heq
  rw [heq]
  exact (hu j hj).right

/-- Every subshift is closed in the product of the discrete topology on `A`. -/
theorem isClosed (X : Subshift A) : IsClosed (X : Set (ℤ → A)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hnot : ¬ ∀ (i : ℤ) (n : ℕ), ∃ y ∈ X, block y i n = block x i n := fun h =>
    hx (X.closed_of_blocks h)
  push Not at hnot
  rcases hnot with ⟨i, n, hne⟩
  exact ⟨{y : ℤ → A | block y i n = block x i n}, fun y hy hyX => hne y hyX hy,
    isOpen_block_eq i n (block x i n), rfl⟩

/-- Over a finite alphabet with the discrete topology, every subshift is compact. -/
theorem isCompact [Finite A] (X : Subshift A) : IsCompact (X : Set (ℤ → A)) :=
  X.isClosed.isCompact

/-- Construct a subshift from a shift-invariant closed set in the discrete product topology. -/
def ofIsClosed (S : Set (ℤ → A)) (hclosed : IsClosed S)
    (hshift : ∀ x, shift x ∈ S ↔ x ∈ S) : Subshift A where
  carrier := S
  shift_mem_iff' := hshift
  closed_of_blocks' x hx := by
    rw [← hclosed.closure_eq, mem_closure_iff]
    intro U hU hxU
    rcases exists_radius_subset_of_isOpen hU hxU with ⟨r, hr⟩
    rcases hx (-(r : ℤ)) (2 * r + 1) with ⟨y, hyS, hyblk⟩
    exact ⟨y, hr y hyblk, hyS⟩

omit [DiscreteTopology A] in
@[simp] theorem mem_ofIsClosed {S : Set (ℤ → A)} (hclosed : IsClosed S)
    (hshift : ∀ x, shift x ∈ S ↔ x ∈ S) {x : ℤ → A} :
    x ∈ ofIsClosed S hclosed hshift ↔ x ∈ S := Iff.rfl

end Topology

end Subshift

section SlidingBlockCode

variable {A B C : Type*}

/-- The restricted shift-by-`k` operation on elements of a subshift `X`. -/
@[expose] def Subshift.shiftBySub {X : Subshift A} (k : ℤ) (x : X) : X :=
  ⟨shiftBy k x.val, (X.shiftBy_mem_iff k x.val).mpr x.property⟩

/-- A map `φ : X → Y` between subshifts is a sliding block code if there exist memory `m` and
anticipation `a` such that the `i`-th output coordinate of `φ x` is determined solely by the
`(m + a + 1)`-block `block x (i - m) (m + a + 1)`. -/
@[expose] def IsSlidingBlockCode (X : Subshift A) (Y : Subshift B) (φ : X → Y) : Prop :=
  ∃ m a : ℕ, ∀ (x y : X) (i j : ℤ),
    block x.val (i - m) (m + a + 1) = block y.val (j - m) (m + a + 1) →
      (φ x).val i = (φ y).val j

theorem IsSlidingBlockCode.shiftBy {X : Subshift A} {Y : Subshift B} {φ : X → Y}
    (hφ : IsSlidingBlockCode X Y φ) (x : X) (k : ℤ) :
    (φ (X.shiftBySub k x)).val = shiftBy k (φ x).val := by
  rcases hφ with ⟨m, a, hrule⟩
  funext i
  rw [shiftBy_apply]
  apply hrule (X.shiftBySub k x) x i (i + k)
  rw [Subshift.shiftBySub, block_shiftBy]
  congr 1
  ring

theorem IsSlidingBlockCode.continuous [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B]
    {X : Subshift A} {Y : Subshift B} {φ : X → Y} (hφ : IsSlidingBlockCode X Y φ) :
    Continuous φ := by
  rcases hφ with ⟨m, a, hrule⟩
  rw [continuous_induced_rng, continuous_pi_iff]
  intro i
  rw [continuous_def]
  intro U _
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  let V : Set (ℤ → A) :=
    {y : ℤ → A | block y (i - m) (m + a + 1) = block x.val (i - m) (m + a + 1)}
  refine ⟨Subtype.val ⁻¹' V, ?_,
    (Subshift.isOpen_block_eq _ _ _).preimage continuous_subtypeVal, rfl⟩
  intro y hy
  have hval : (φ y).val i = (φ x).val i := hrule y x i i hy
  simpa [Set.mem_preimage, hval] using hx

/-- Compact-domain direction of Curtis–Hedlund–Lyndon: any continuous shift-commuting map out of a
compact subshift is a sliding block code. -/
private theorem isSlidingBlockCode_of_continuous_shiftComm_of_isCompact
    [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B]
    {X : Subshift A} {Y : Subshift B} {φ : X → Y}
    (hcomp : IsCompact (X : Set (ℤ → A))) (hcont : Continuous φ)
    (hcomm : ∀ x : X, (φ (X.shiftBySub 1 x)).val = shift (φ x).val) :
    IsSlidingBlockCode X Y φ := by
  have hcommBy : ∀ k : ℤ, ∀ x : X, (φ (X.shiftBySub k x)).val = shiftBy k (φ x).val := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp [Subshift.shiftBySub]
    | succ n ih =>
      intro x
      have h1 : X.shiftBySub ((n : ℤ) + 1) x = X.shiftBySub 1 (X.shiftBySub (n : ℤ) x) :=
        Subtype.ext (by
          simp only [Subshift.shiftBySub, shiftBy_shiftBy]
          rw [add_comm])
      rw [h1, hcomm, ih, ← shiftBy_one, shiftBy_shiftBy, add_comm]
    | pred n ih =>
      intro x
      have h1 : X.shiftBySub 1 (X.shiftBySub (-(n : ℤ) - 1) x) =
          X.shiftBySub (-(n : ℤ)) x :=
        Subtype.ext (by
          simp only [Subshift.shiftBySub, shiftBy_shiftBy]
          congr 1; ring)
      have h2 : shift (φ (X.shiftBySub (-(n : ℤ) - 1) x)).val =
          shift (shiftBy (-(n : ℤ) - 1) (φ x).val) := by
        rw [← hcomm, h1, ih, ← shiftBy_one, shiftBy_shiftBy]
        congr 1; ring
      funext i
      simpa [shift] using congrFun h2 (i - 1)
  have hcont0 : Continuous (fun x : X => (φ x).val 0) :=
    (continuous_apply 0).comp (continuous_subtypeVal.comp hcont)
  have hloc : ∀ x : X, ∃ r : ℕ, ∀ y : X,
      block y.val (-(r : ℤ)) (2 * r + 1) = block x.val (-(r : ℤ)) (2 * r + 1) →
        (φ y).val 0 = (φ x).val 0 := by
    intro x
    have hopenPre : IsOpen ((fun y : X => (φ y).val 0) ⁻¹' {(φ x).val 0}) :=
      (isOpen_discrete _).preimage hcont0
    rw [isOpen_induced_iff] at hopenPre
    rcases hopenPre with ⟨W, hWopen, hWeq⟩
    have hxW : x.val ∈ W := by
      have hxmem : x ∈ (fun y : X => (φ y).val 0) ⁻¹' {(φ x).val 0} := rfl
      rw [← hWeq] at hxmem
      exact hxmem
    rcases Subshift.exists_radius_subset_of_isOpen hWopen hxW with ⟨r, hr⟩
    refine ⟨r, fun y hblk => ?_⟩
    have hyPre : y ∈ (fun z : X => (φ z).val 0) ⁻¹' {(φ x).val 0} := by
      rw [← hWeq]
      exact hr y.val hblk
    exact hyPre
  choose rad hrad using hloc
  let openCov : X → Set X := fun x =>
    {y : X | block y.val (-(rad x : ℤ)) (2 * rad x + 1) =
      block x.val (-(rad x : ℤ)) (2 * rad x + 1)}
  have hopen : ∀ x : X, IsOpen (openCov x) := fun x =>
    (Subshift.isOpen_block_eq _ _ _).preimage continuous_subtypeVal
  have : CompactSpace X := isCompact_iff_compactSpace.mp hcomp
  rcases isCompact_univ.elim_finite_subcover openCov hopen
    (fun x _ => Set.mem_iUnion.mpr ⟨x, rfl⟩) with ⟨t, ht⟩
  let R : ℕ := t.sup rad
  refine ⟨R, R, fun x y i j hblk => ?_⟩
  have hlen : R + R + 1 = 2 * R + 1 := by omega
  rw [hlen] at hblk
  let x' : X := X.shiftBySub i x
  let y' : X := X.shiftBySub j y
  have hblk' : block x'.val (-(R : ℤ)) (2 * R + 1) = block y'.val (-(R : ℤ)) (2 * R + 1) := by
    dsimp only [x', y', Subshift.shiftBySub]
    rw [block_shiftBy, block_shiftBy]
    have hi : -(R : ℤ) + i = i - R := by omega
    have hj : -(R : ℤ) + j = j - R := by omega
    rwa [hi, hj]
  have hx' : x' ∈ ⋃ z ∈ t, openCov z := ht (Set.mem_univ x')
  rcases Set.mem_iUnion₂.mp hx' with ⟨z, hzt, hx'z⟩
  have hrz : rad z ≤ R := Finset.le_sup (f := rad) hzt
  have hy'z : block y'.val (-(rad z : ℤ)) (2 * rad z + 1) =
      block z.val (-(rad z : ℤ)) (2 * rad z + 1) := by
    rw [block_eq_iff]
    intro k hk
    have h1 := (block_eq_iff x'.val y'.val (-(R : ℤ)) (-(R : ℤ)) (2 * R + 1)).mp hblk'
      (k + (R - rad z)) (by omega)
    have h2 := (block_eq_iff x'.val z.val (-(rad z : ℤ)) (-(rad z : ℤ))
      (2 * rad z + 1)).mp hx'z k hk
    have hind : -(R : ℤ) + ((k + (R - rad z) : ℕ) : ℤ) = -(rad z : ℤ) + k := by omega
    rw [hind] at h1
    exact h1.symm.trans h2
  have h0 : (φ x').val 0 = (φ y').val 0 :=
    (hrad z x' hx'z).trans (hrad z y' hy'z).symm
  have hxi : (φ x).val i = (φ x').val 0 := by
    dsimp only [x']; rw [hcommBy i x]; simp
  have hyj : (φ y).val j = (φ y').val 0 := by
    dsimp only [y']; rw [hcommBy j y]; simp
  rw [hxi, hyj, h0]

/-- **Curtis–Hedlund–Lyndon Theorem** for finite alphabets: a map `φ : X → Y` between subshifts
is a sliding block code if and only if it is continuous (for the discrete product topologies) and
commutes with the shift. -/
theorem isSlidingBlockCode_iff_continuous_shiftComm [Finite A]
    [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B]
    (X : Subshift A) (Y : Subshift B) (φ : X → Y) :
    IsSlidingBlockCode X Y φ ↔
      Continuous φ ∧ ∀ x : X, (φ (X.shiftBySub 1 x)).val = shift (φ x).val :=
  ⟨fun h => ⟨h.continuous, fun x => h.shiftBy x 1⟩,
   fun ⟨hcont, hcomm⟩ => isSlidingBlockCode_of_continuous_shiftComm_of_isCompact
     X.isCompact hcont hcomm⟩

/-- A sliding-block-code morphism between two subshifts. -/
structure ShiftHom (X : Subshift A) (Y : Subshift B) where
  /-- The underlying map on sequences in `X`. -/
  toFun : X → Y
  /-- The map is given by a sliding block code. -/
  isSlidingBlockCode' : IsSlidingBlockCode X Y toFun

instance {X : Subshift A} {Y : Subshift B} : FunLike (ShiftHom X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace ShiftHom

@[ext] theorem ext {X : Subshift A} {Y : Subshift B} {f g : ShiftHom X Y}
    (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

theorem isSlidingBlockCode {X : Subshift A} {Y : Subshift B} (f : ShiftHom X Y) :
    IsSlidingBlockCode X Y f :=
  f.isSlidingBlockCode'

theorem map_shiftBy {X : Subshift A} {Y : Subshift B} (f : ShiftHom X Y) (x : X) (k : ℤ) :
    (f (X.shiftBySub k x)).val = shiftBy k (f x).val :=
  f.isSlidingBlockCode.shiftBy x k

/-- The identity sliding block code. -/
def id (X : Subshift A) : ShiftHom X X where
  toFun x := x
  isSlidingBlockCode' := ⟨0, 0, fun x y i j h => by
    have := (block_eq_iff x.val y.val (i - 0) (j - 0) 1).mp h 0 (by omega)
    simpa using this⟩

/-- Composition of sliding block codes. -/
def comp {X : Subshift A} {Y : Subshift B} {Z : Subshift C}
    (g : ShiftHom Y Z) (f : ShiftHom X Y) : ShiftHom X Z where
  toFun x := g (f x)
  isSlidingBlockCode' := by
    rcases f.isSlidingBlockCode with ⟨m₁, a₁, hf⟩
    rcases g.isSlidingBlockCode with ⟨m₂, a₂, hg⟩
    refine ⟨m₁ + m₂, a₁ + a₂, fun x y i j hblk => ?_⟩
    apply hg (f x) (f y) i j
    rw [block_eq_iff]
    intro k hk
    apply hf x y (i - m₂ + k) (j - m₂ + k)
    rw [block_eq_iff]
    intro r hr
    have hidx := (block_eq_iff x.val y.val (i - (m₁ + m₂ : ℕ)) (j - (m₁ + m₂ : ℕ))
      ((m₁ + m₂) + (a₁ + a₂) + 1)).mp hblk (k + r) (by omega)
    have h1 : i - ((m₁ + m₂ : ℕ) : ℤ) + ((k + r : ℕ) : ℤ) = i - m₂ + k - m₁ + r := by omega
    have h2 : j - ((m₁ + m₂ : ℕ) : ℤ) + ((k + r : ℕ) : ℤ) = j - m₂ + k - m₁ + r := by omega
    rwa [h1, h2] at hidx

@[simp] theorem id_apply {X : Subshift A} (x : X) : (ShiftHom.id X) x = x := by rfl

@[simp] theorem comp_apply {X : Subshift A} {Y : Subshift B} {Z : Subshift C}
    (g : ShiftHom Y Z) (f : ShiftHom X Y) (x : X) : (g.comp f) x = g (f x) := by rfl

/-- The 1-block sliding block code induced by a letter map `f : A → B`. -/
def ofOneBlock {X : Subshift A} {Y : Subshift B} (f : A → B)
    (h : ∀ x ∈ X, (f ∘ x) ∈ Y) : ShiftHom X Y where
  toFun x := ⟨f ∘ x.val, h x.val x.property⟩
  isSlidingBlockCode' := ⟨0, 0, fun x y i j hblk => by
    have h0 := (block_eq_iff x.val y.val (i - 0) (j - 0) 1).mp hblk 0 (by omega)
    simp only [Nat.cast_zero, sub_zero, add_zero] at h0
    exact congrArg f h0⟩

@[simp] theorem ofOneBlock_apply {X : Subshift A} {Y : Subshift B} (f : A → B)
    (h : ∀ x ∈ X, (f ∘ x) ∈ Y) (x : X) :
    (ofOneBlock f h x).val = f ∘ x.val := by rfl

/-- The image of a subshift over a finite alphabet under a sliding block code is a subshift. -/
def image [Finite A] {X : Subshift A} {Y : Subshift B} (f : ShiftHom X Y) : Subshift B :=
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  letI : TopologicalSpace B := ⊥
  letI : DiscreteTopology B := ⟨rfl⟩
  haveI : CompactSpace X := isCompact_iff_compactSpace.mp X.isCompact
  have hcomp : IsCompact (Set.range fun x : X => (f x).val) :=
    isCompact_range (continuous_subtypeVal.comp f.isSlidingBlockCode.continuous)
  Subshift.ofIsClosed (Set.range fun x : X => (f x).val) hcomp.isClosed fun y => by
    constructor
    · rintro ⟨x, hx⟩
      dsimp only at hx
      refine ⟨X.shiftBySub (-1) x, ?_⟩
      dsimp only
      rw [f.map_shiftBy x (-1), hx]
      funext i; simp [shift, shiftBy]
    · rintro ⟨x, hx⟩
      dsimp only at hx
      refine ⟨X.shiftBySub 1 x, ?_⟩
      dsimp only
      rw [f.map_shiftBy x 1, hx]
      rfl

@[simp] theorem mem_image [Finite A] {X : Subshift A} {Y : Subshift B} (f : ShiftHom X Y)
    {y : ℤ → B} : y ∈ f.image ↔ ∃ x : X, (f x).val = y := Iff.rfl

theorem image_subset [Finite A] {X : Subshift A} {Y : Subshift B} (f : ShiftHom X Y) :
    (f.image : Set (ℤ → B)) ⊆ (Y : Set (ℤ → B)) := by
  rintro y ⟨x, rfl⟩
  exact (f x).property

theorem hasLeastPeriod_iff_of_injective {X : Subshift A} {Y : Subshift B}
    {f : ShiftHom X Y} (hinj : Function.Injective f) (x : X) (p : ℕ) :
    HasLeastPeriod (f x).val p ↔ HasLeastPeriod x.val p := by
  have hper : ∀ q : ℕ, IsPeriodic (f x).val q ↔ IsPeriodic x.val q := fun q => by
    rw [isPeriodic_iff_shiftBy, isPeriodic_iff_shiftBy]
    constructor
    · rintro ⟨hq, h⟩
      refine ⟨hq, ?_⟩
      have hfx : f (X.shiftBySub (q : ℤ) x) = f x := Subtype.ext (by rw [f.map_shiftBy, h])
      exact congrArg Subtype.val (hinj hfx)
    · rintro ⟨hq, h⟩
      refine ⟨hq, ?_⟩
      have hsub : X.shiftBySub (q : ℤ) x = x := Subtype.ext h
      have := congrArg (fun z => (f z).val) hsub
      rwa [f.map_shiftBy] at this
  simp only [HasLeastPeriod, hper]

/-- An injective sliding block code bounds the count of periodic points of every least period. -/
theorem leastPeriodCount_le_of_injective [Finite A] [Finite B] {X : Subshift A} {Y : Subshift B}
    {f : ShiftHom X Y} (hinj : Function.Injective f) (p : ℕ) :
    X.leastPeriodCount p ≤ Y.leastPeriodCount p := by
  have : Finite {y : ℤ → B // y ∈ Y ∧ HasLeastPeriod y p} :=
    (Y.finite_hasLeastPeriod p).to_subtype
  let g : {x : ℤ → A // x ∈ X ∧ HasLeastPeriod x p} →
      {y : ℤ → B // y ∈ Y ∧ HasLeastPeriod y p} :=
    fun x => ⟨(f ⟨x.val, x.property.left⟩).val, (f ⟨x.val, x.property.left⟩).property,
      (hasLeastPeriod_iff_of_injective hinj ⟨x.val, x.property.left⟩ p).mpr x.property.right⟩
  have hg : Function.Injective g := by
    intro x₁ x₂ h
    have hval : f ⟨x₁.val, x₁.property.left⟩ = f ⟨x₂.val, x₂.property.left⟩ :=
      Subtype.ext (congrArg (fun z => z.val) h)
    exact Subtype.ext (congrArg (fun z => z.val) (hinj hval))
  exact Nat.card_le_card_of_injective g hg

end ShiftHom

/-- A topological conjugacy (isomorphism) between two subshifts: mutually inverse sliding block
codes. -/
structure ShiftEquiv (X : Subshift A) (Y : Subshift B) where
  /-- The forward sliding block code. -/
  toFun : ShiftHom X Y
  /-- The inverse sliding block code. -/
  invFun : ShiftHom Y X
  /-- Left inverse law. -/
  left_inv : ∀ x : X, invFun (toFun x) = x
  /-- Right inverse law. -/
  right_inv : ∀ y : Y, toFun (invFun y) = y

namespace ShiftEquiv

/-- The inverse conjugacy. -/
@[expose] def symm {X : Subshift A} {Y : Subshift B} (e : ShiftEquiv X Y) : ShiftEquiv Y X where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

@[simp] theorem symm_toFun {X : Subshift A} {Y : Subshift B} (e : ShiftEquiv X Y) :
    e.symm.toFun = e.invFun := rfl

@[simp] theorem symm_invFun {X : Subshift A} {Y : Subshift B} (e : ShiftEquiv X Y) :
    e.symm.invFun = e.toFun := rfl

theorem toFun_injective {X : Subshift A} {Y : Subshift B} (e : ShiftEquiv X Y) :
    Function.Injective e.toFun :=
  Function.LeftInverse.injective e.left_inv

theorem toFun_surjective {X : Subshift A} {Y : Subshift B} (e : ShiftEquiv X Y) :
    Function.Surjective e.toFun :=
  Function.RightInverse.surjective e.right_inv

theorem leastPeriodCount_eq [Finite A] [Finite B] {X : Subshift A} {Y : Subshift B}
    (e : ShiftEquiv X Y) (p : ℕ) : X.leastPeriodCount p = Y.leastPeriodCount p :=
  Nat.card_congr
    { toFun := fun x =>
        ⟨(e.toFun ⟨x.val, x.property.left⟩).val, (e.toFun ⟨x.val, x.property.left⟩).property,
          (e.toFun.hasLeastPeriod_iff_of_injective e.toFun_injective ⟨x.val, x.property.left⟩ p).mpr
            x.property.right⟩
      invFun := fun y =>
        ⟨(e.invFun ⟨y.val, y.property.left⟩).val, (e.invFun ⟨y.val, y.property.left⟩).property,
          (e.invFun.hasLeastPeriod_iff_of_injective e.symm.toFun_injective
            ⟨y.val, y.property.left⟩ p).mpr y.property.right⟩
      left_inv := fun x =>
        Subtype.ext (congrArg (fun z : X => z.val) (e.left_inv ⟨x.val, x.property.left⟩))
      right_inv := fun y =>
        Subtype.ext (congrArg (fun z : Y => z.val) (e.right_inv ⟨y.val, y.property.left⟩)) }

end ShiftEquiv

/-- An injective sliding block code on a subshift over a finite alphabet induces a conjugacy onto
its image subshift. -/
theorem ShiftHom.exists_equiv_image_of_injective [Finite A]
    {X : Subshift A} {Y : Subshift B} (f : ShiftHom X Y) (hinj : Function.Injective f) :
    Nonempty (ShiftEquiv X f.image) := by
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  let _ : TopologicalSpace B := ⊥
  have _ : DiscreteTopology B := ⟨rfl⟩
  let fwd : ShiftHom X f.image :=
    ⟨fun x => ⟨(f x).val, x, rfl⟩, by
      rcases f.isSlidingBlockCode with ⟨m, a, hf⟩
      exact ⟨m, a, hf⟩⟩
  have hbij : Function.Bijective fwd := by
    refine ⟨fun x₁ x₂ h => hinj (Subtype.ext (congrArg (fun z => z.val) h)), ?_⟩
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have : CompactSpace X := isCompact_iff_compactSpace.mp X.isCompact
  have hcomp_im : IsCompact (f.image : Set (ℤ → B)) :=
    isCompact_range (continuous_subtypeVal.comp f.isSlidingBlockCode.continuous)
  let he : X ≃ f.image := Equiv.ofBijective fwd hbij
  have hcont_inv : Continuous he.symm := by
    rw [continuous_iff_isClosed]
    intro s hs
    have hpre : he.symm ⁻¹' s = fwd '' s := by
      ext y
      constructor
      · intro hy
        refine ⟨he.symm y, hy, ?_⟩
        exact he.apply_symm_apply y
      · rintro ⟨x, hx, rfl⟩
        change he.symm (he x) ∈ s
        simpa [he.symm_apply_apply] using hx
    rw [hpre]
    exact (hs.isCompact.image fwd.isSlidingBlockCode.continuous).isClosed
  have hinv_sbc : IsSlidingBlockCode f.image X he.symm := by
    refine isSlidingBlockCode_of_continuous_shiftComm_of_isCompact hcomp_im hcont_inv fun y => ?_
    have hy : fwd (he.symm y) = y := he.apply_symm_apply y
    have hshift : fwd (X.shiftBySub 1 (he.symm y)) = f.image.shiftBySub 1 y := by
      apply Subtype.ext
      rw [fwd.map_shiftBy]
      have hval : (fwd (he.symm y)).val = y.val := congrArg (fun z => z.val) hy
      rw [hval]
      rfl
    have heq : he.symm (f.image.shiftBySub 1 y) = X.shiftBySub 1 (he.symm y) := by
      have := congrArg he.symm hshift
      change he.symm (he (X.shiftBySub 1 (he.symm y))) = he.symm (f.image.shiftBySub 1 y) at this
      rw [he.symm_apply_apply] at this
      exact this.symm
    exact congrArg (fun z => z.val) heq
  exact ⟨⟨fwd, ⟨he.symm, hinv_sbc⟩, fun x => he.symm_apply_apply x,
    fun y => he.apply_symm_apply y⟩⟩

/-- Subshift `X` embeds into `Y` if `X` is topologically conjugate (`ShiftEquiv`) to a subshift
`W` contained in `Y`. Over a finite alphabet `A`, this is equivalent to the existence of an
injective sliding block code `X → Y` (`Subshift.embeds_iff_exists_injective`); over infinite
alphabets, an injective sliding block code need not be a topological embedding or have a closed
image. -/
@[expose] def Subshift.Embeds (X : Subshift A) (Y : Subshift B) : Prop :=
  ∃ W : Subshift B, (W : Set (ℤ → B)) ⊆ (Y : Set (ℤ → B)) ∧ Nonempty (ShiftEquiv X W)

/-- Subshift `X` embeds properly into `Y` if `X` is topologically conjugate (`ShiftEquiv`) to a
proper subshift `W ⊂ Y`. Over a finite alphabet `A`, this is equivalent to the existence of an
injective, non-surjective sliding block code `X → Y`
(`Subshift.properlyEmbeds_iff_exists_injective_not_surjective`). -/
@[expose] def Subshift.ProperlyEmbeds (X : Subshift A) (Y : Subshift B) : Prop :=
  ∃ W : Subshift B, (W : Set (ℤ → B)) ⊂ (Y : Set (ℤ → B)) ∧ Nonempty (ShiftEquiv X W)

/-- Over a finite alphabet, `X` embeds into `Y` if and only if there is an injective sliding block
code `X → Y`. -/
theorem Subshift.embeds_iff_exists_injective [Finite A] {X : Subshift A} {Y : Subshift B} :
    X.Embeds Y ↔ ∃ f : ShiftHom X Y, Function.Injective f := by
  constructor
  · rintro ⟨W, hWY, ⟨e⟩⟩
    let incl : ShiftHom W Y := ShiftHom.ofOneBlock id fun _ hx => hWY hx
    refine ⟨incl.comp e.toFun, fun x₁ x₂ h =>
      e.toFun_injective (Subtype.ext (congrArg (fun u : Y => u.val) h))⟩
  · rintro ⟨f, hinj⟩
    exact ⟨f.image, f.image_subset, f.exists_equiv_image_of_injective hinj⟩

/-- Over a finite alphabet, `X` embeds properly into `Y` if and only if there is an injective,
non-surjective sliding block code `X → Y`. -/
theorem Subshift.properlyEmbeds_iff_exists_injective_not_surjective [Finite A]
    {X : Subshift A} {Y : Subshift B} :
    X.ProperlyEmbeds Y ↔ ∃ f : ShiftHom X Y, Function.Injective f ∧ ¬ Function.Surjective f := by
  constructor
  · rintro ⟨W, ⟨hWY, hnot⟩, ⟨e⟩⟩
    let incl : ShiftHom W Y := ShiftHom.ofOneBlock id fun _ hx => hWY hx
    refine ⟨incl.comp e.toFun,
      fun x₁ x₂ h => e.toFun_injective (Subtype.ext (congrArg (fun u : Y => u.val) h)),
      fun hsurj => hnot fun y hy => ?_⟩
    rcases hsurj ⟨y, hy⟩ with ⟨x, hx⟩
    have hval : (e.toFun x).val = y := congrArg (fun u : Y => u.val) hx
    exact hval ▸ (e.toFun x).property
  · rintro ⟨f, hinj, hnsurj⟩
    refine ⟨f.image, ⟨f.image_subset, fun hsup => hnsurj fun y => ?_⟩,
      f.exists_equiv_image_of_injective hinj⟩
    rcases f.mem_image.mp (hsup y.property) with ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩

private theorem Subshift.properlyEmbeds_of_equiv {X : Subshift A} {Y : Subshift B} {Z : Subshift C}
    (e : ShiftEquiv Y Z) (h : X.ProperlyEmbeds Y) : X.ProperlyEmbeds Z := by
  rcases h with ⟨W, ⟨hWY, hnot⟩, ⟨eW⟩⟩
  let W' : Subshift C :=
    { carrier := {z : ℤ → C | ∃ hz : z ∈ Z, (e.invFun ⟨z, hz⟩).val ∈ W}
      shift_mem_iff' z := by
        constructor
        · rintro ⟨hz, hW⟩
          have hz' : z ∈ Z := (Z.shift_mem_iff z).mp hz
          refine ⟨hz', (W.shift_mem_iff _).mp ?_⟩
          have hsub : Z.shiftBySub 1 ⟨z, hz'⟩ = ⟨shift z, hz⟩ := Subtype.ext rfl
          have hs := e.invFun.map_shiftBy ⟨z, hz'⟩ 1
          rw [hsub, shiftBy_one] at hs
          exact hs ▸ hW
        · rintro ⟨hz, hW⟩
          have hz' : shift z ∈ Z := (Z.shift_mem_iff z).mpr hz
          refine ⟨hz', ?_⟩
          have hsub : Z.shiftBySub 1 ⟨z, hz⟩ = ⟨shift z, hz'⟩ := Subtype.ext rfl
          have hs := e.invFun.map_shiftBy ⟨z, hz⟩ 1
          rw [hsub, shiftBy_one] at hs
          exact hs.symm ▸ (W.shift_mem_iff _).mpr hW
      closed_of_blocks' z hz := by
        have hzZ : z ∈ Z := Z.closed_of_blocks fun i n => by
          rcases hz i n with ⟨z', ⟨hz'Z, _⟩, hblk⟩
          exact ⟨z', hz'Z, hblk⟩
        refine ⟨hzZ, W.closed_of_blocks fun i n => ?_⟩
        rcases e.invFun.isSlidingBlockCode with ⟨m, a, hrule⟩
        rcases hz (i - m) (n + m + a) with ⟨z', ⟨hz'Z, hz'W⟩, hblk⟩
        refine ⟨(e.invFun ⟨z', hz'Z⟩).val, hz'W, (block_eq_iff _ _ _ _ _).mpr fun k hk => ?_⟩
        apply hrule ⟨z', hz'Z⟩ ⟨z, hzZ⟩ (i + k) (i + k)
        refine (block_eq_iff _ _ _ _ _).mpr fun r hr => ?_
        have hidx := (block_eq_iff _ _ _ _ _).mp hblk (k + r) (by omega)
        have heq : i - m + ((k + r : ℕ) : ℤ) = i + k - m + r := by omega
        rwa [heq] at hidx }
  have hW'strict : (W' : Set (ℤ → C)) ⊂ (Z : Set (ℤ → C)) := by
    refine ⟨fun _ ⟨hz, _⟩ => hz, fun hsup => hnot fun y hy => ?_⟩
    rcases hsup (e.toFun ⟨y, hy⟩).property with ⟨_, hW⟩
    simpa [e.left_inv ⟨y, hy⟩] using hW
  let toW' : ShiftHom W W' :=
    { toFun w := ⟨(e.toFun ⟨w.val, hWY w.property⟩).val, (e.toFun ⟨w.val, hWY w.property⟩).property,
        by simp [e.left_inv ⟨w.val, hWY w.property⟩]⟩
      isSlidingBlockCode' := by
        rcases e.toFun.isSlidingBlockCode with ⟨m, a, hrule⟩
        exact ⟨m, a, fun x y i j hblk =>
          hrule ⟨x.val, hWY x.property⟩ ⟨y.val, hWY y.property⟩ i j hblk⟩ }
  let invW' : ShiftHom W' W :=
    { toFun z := ⟨(e.invFun ⟨z.val, z.property.1⟩).val, z.property.2⟩
      isSlidingBlockCode' := by
        rcases e.invFun.isSlidingBlockCode with ⟨m, a, hrule⟩
        exact ⟨m, a, fun x y i j hblk =>
          hrule ⟨x.val, x.property.1⟩ ⟨y.val, y.property.1⟩ i j hblk⟩ }
  refine ⟨W', hW'strict, ⟨⟨toW'.comp eW.toFun, eW.invFun.comp invW', fun x => ?_, fun z => ?_⟩⟩⟩
  · have h1 : invW' (toW' (eW.toFun x)) = eW.toFun x :=
      Subtype.ext (congrArg (fun u : Y => u.val)
        (e.left_inv ⟨(eW.toFun x).val, hWY (eW.toFun x).property⟩))
    simp only [ShiftHom.comp_apply, h1, eW.left_inv]
  · simp only [ShiftHom.comp_apply, eW.right_inv]
    exact Subtype.ext (congrArg (fun u : Z => u.val) (e.right_inv ⟨z.val, z.property.1⟩))

/-- Proper embeddability is invariant under topological conjugacy of the target subshift. -/
theorem Subshift.properlyEmbeds_iff_of_equiv {X : Subshift A} {Y : Subshift B} {Z : Subshift C}
    (e : ShiftEquiv Y Z) : X.ProperlyEmbeds Y ↔ X.ProperlyEmbeds Z :=
  ⟨Subshift.properlyEmbeds_of_equiv e, Subshift.properlyEmbeds_of_equiv e.symm⟩

private def counterexamplePer (m : ℕ) (i : ℤ) : ℕ :=
  if ((m : ℤ) + 1) ∣ i then m + 1 else 0

private def counterexampleSubshift : Subshift ℕ :=
  Subshift.ofForbidden {w : List ℕ | ∃ (m c a b : ℕ),
    w[a]? = some (m + 1) ∧ w[b]? = some c ∧ c ≠ counterexamplePer m ((b : ℤ) - a)}

private theorem counterexamplePer_mem (m : ℕ) :
    counterexamplePer m ∈ counterexampleSubshift := by
  rintro w ⟨m', c, a, b, hwa, hwb, hne⟩ ⟨i, hi⟩
  rw [← hi, List.getElem?_eq_some_iff] at hwa hwb
  rcases hwa, hwb with ⟨⟨_, hwa⟩, ⟨_, hwb⟩⟩
  simp only [getElem_block, counterexamplePer] at hwa hwb hne
  split_ifs at hwa with hia
  obtain rfl : m = m' := by omega
  simp only [show i + b = ((b : ℤ) - a) + (i + a) by ring, Int.dvd_add_left hia] at hwb
  exact hne hwb.symm

private theorem counterexampleSubshift_eq_of_val {x : ℤ → ℕ}
    (hx : x ∈ counterexampleSubshift) {i₀ : ℤ} {m : ℕ} (hi₀ : x i₀ = m + 1) (j : ℤ) :
    x j = counterexamplePer m (j - i₀) := by
  by_contra hne
  let lo : ℤ := min i₀ j
  let a : ℕ := (i₀ - lo).toNat
  let b : ℕ := (j - lo).toNat
  refine hx (block x lo (max a b + 1)) ⟨m, x j, a, b, ?_, ?_, ?_⟩ ⟨lo, by simp⟩
  · simp [Nat.lt_succ_of_le (le_max_left a b), show lo + a = i₀ by omega, hi₀]
  · simp [Nat.lt_succ_of_le (le_max_right a b), show lo + b = j by omega]
  · simpa [show (b : ℤ) - a = j - i₀ by omega] using hne

private def counterexampleHom : ShiftHom counterexampleSubshift (Subshift.fullShift Bool) :=
  ShiftHom.ofOneBlock (fun c : ℕ => decide (c ≠ 0)) fun _ _ => Subshift.mem_fullShift _

private example :
    (∃ f : ShiftHom counterexampleSubshift (Subshift.fullShift Bool),
      Function.Injective f ∧ ¬ Function.Surjective f) ∧
    (¬ ∃ W : Subshift Bool, Nonempty (ShiftEquiv counterexampleSubshift W)) ∧
    ¬ counterexampleSubshift.Embeds (Subshift.fullShift Bool) := by
  have hf x i : (counterexampleHom x).val i = true ↔ x.val i ≠ 0 := by
    simp [counterexampleHom, ShiftHom.ofOneBlock_apply]
  have hinj : Function.Injective counterexampleHom := fun x₁ x₂ h => Subtype.ext <| by
    have hnz (i : ℤ) : x₁.val i ≠ 0 ↔ x₂.val i ≠ 0 := by rw [← hf, ← hf, h]
    rcases em (∃ i₀, x₁.val i₀ ≠ 0) with ⟨i₀, hi₀⟩ | h0
    · obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_succ_of_ne_zero hi₀
      obtain ⟨m₂, hm₂⟩ := Nat.exists_eq_succ_of_ne_zero ((hnz i₀).mp hi₀)
      have hx₁ := counterexampleSubshift_eq_of_val x₁.property hm₁
      have hx₂ := counterexampleSubshift_eq_of_val x₂.property hm₂
      have hm : (m₁ : ℤ) + 1 = (m₂ : ℤ) + 1 := Int.dvd_antisymm (by omega) (by omega)
        (by simpa [hx₁, hx₂, counterexamplePer] using (hnz (i₀ + (m₂ + 1))).mpr)
        (by simpa [hx₁, hx₂, counterexamplePer] using (hnz (i₀ + (m₁ + 1))).mp)
      exact funext fun j => (hx₁ j).trans ((by omega : m₁ = m₂) ▸ (hx₂ j).symm)
    · exact funext fun i => by grind
  have hnsurj : ¬ Function.Surjective counterexampleHom := fun hsurj => by
    rcases hsurj ⟨fun i => decide (i = 0), Subshift.mem_fullShift _⟩ with ⟨x, hx⟩
    have hv (i : ℤ) : x.val i ≠ 0 ↔ i = 0 := by simp [← hf, hx]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ((hv 0).mpr rfl)
    have h1 := counterexampleSubshift_eq_of_val x.property hm (m + 1)
    exact absurd ((hv (m + 1)).mp (by simp [h1, counterexamplePer])) (by omega)
  have hnoEquiv : ¬ ∃ W : Subshift Bool, Nonempty (ShiftEquiv counterexampleSubshift W) := by
    rintro ⟨W, ⟨e⟩⟩
    let _ : TopologicalSpace ℕ := ⊥
    have _ : DiscreteTopology ℕ := ⟨rfl⟩
    let _ : TopologicalSpace Bool := ⊥
    have _ : DiscreteTopology Bool := ⟨rfl⟩
    have _ : CompactSpace W := isCompact_iff_compactSpace.mp W.isCompact
    have hfin := (isCompact_range ((continuous_apply 0).comp
      (continuous_subtypeVal.comp e.invFun.isSlidingBlockCode.continuous))).finite_of_discrete
    exact Set.infinite_range_of_injective Nat.succ_injective <| hfin.subset fun _ ⟨m, hm⟩ =>
      ⟨e.toFun ⟨_, counterexamplePer_mem m⟩, by simp [← hm, e.left_inv, counterexamplePer]⟩
  exact ⟨⟨counterexampleHom, hinj, hnsurj⟩, hnoEquiv, fun ⟨W, _, hne⟩ => hnoEquiv ⟨W, hne⟩⟩

end SlidingBlockCode

end Cslib.SymbolicDynamics
