/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.SymbolicDynamics.Basic
public import CslibFrontier.Foundations.Combinatorics.Words.Primitive

import CslibFrontier.Foundations.Data.List.Period
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Tactic.Linarith

/-!
# Krieger's Marker Lemma, Lyndon Unbordered Words, and Periodic Uniqueness

Three general symbolic-dynamics ingredients used in Krieger's embedding theorem
([Krieger 1982][Krieger1982], [Lind and Marcus, §10.1][LindMarcus1995]):

1. **Krieger's Marker Lemma** (`exists_markerSet`): on any finite-window clopen subset `C` of a
   subshift `X` containing no periodic points of period `< n`, there exists a finite-window clopen
   marker set `F ⊆ C` whose hits are pairwise separated by at least `n` and which meets every
   point of `C` within distance `< n`.
2. **Lyndon Unbordered Rotations** (`exists_unbordered_rotation`): every primitive word
   (`Cslib.Combinatorics.Words.IsPrimitive`) has a cyclic rotation that is completely unbordered
   (hence non-self-overlapping).
3. **Fine–Wilf Periodic Uniqueness** (`isPeriodic_eq_of_block_eq_add`): lifting
   Mathlib's `List.HasPeriod.gcd` to bi-infinite sequences, two periodic
   sequences of periods `p` and `q` that agree on any block of length `p + q` are equal.

## Main definitions

* `Cslib.SymbolicDynamics.HasWindowRadius`: finite-window (clopen) predicate on `ℤ → A`.
* `Cslib.SymbolicDynamics.IsUnbordered`: a word has no nonempty proper prefix equal to a suffix.

## Main results

* `Cslib.SymbolicDynamics.exists_markerSet`: Krieger's Marker Lemma.
* `Cslib.SymbolicDynamics.exists_unbordered_rotation`: every primitive word has an unbordered
  cyclic rotation.
* `Cslib.SymbolicDynamics.isUnbordered_no_overlap`: occurrences of an unbordered word cannot
  overlap.
* `Cslib.SymbolicDynamics.isPeriodic_eq_of_block_eq_add`: two periodic sequences of periods `p`
  and `q` agreeing on a length-`(p + q)` block are equal.

## References

* [W. Krieger, *On the subsystems of topological Markov chains*][Krieger1982]
* [D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*][LindMarcus1995]
-/

public section

namespace Cslib.SymbolicDynamics

open Cslib.Combinatorics.Words (IsPrimitive)
open Cslib.ForMathlib.List (hasPeriod_iff_getElem append_lt_append_of_lt_of_length_eq)

section WindowPredicates

variable {A : Type*}

/-- A predicate `P : (ℤ → A) → Prop` has window radius `R` if `P x` depends only on the
length-`(2 * R + 1)` block `block x (-R) (2 * R + 1)`. -/
@[expose] def HasWindowRadius (R : ℕ) (P : (ℤ → A) → Prop) : Prop :=
  ∀ x y : ℤ → A,
    block x (-(R : ℤ)) (2 * R + 1) = block y (-(R : ℤ)) (2 * R + 1) → (P x ↔ P y)

theorem HasWindowRadius.mono {R₁ R₂ : ℕ} {P : (ℤ → A) → Prop} (hR : R₁ ≤ R₂)
    (hP : HasWindowRadius R₁ P) : HasWindowRadius R₂ P := by
  intro x y hblk
  apply hP x y
  rw [block_eq_iff]
  intro k hk
  have h1 := (block_eq_iff x y (-(R₂ : ℤ)) (-(R₂ : ℤ)) (2 * R₂ + 1)).mp hblk
    (k + (R₂ - R₁)) (by omega)
  have hidx : -(R₂ : ℤ) + ((k + (R₂ - R₁) : ℕ) : ℤ) = -(R₁ : ℤ) + k := by omega
  rwa [hidx] at h1

theorem HasWindowRadius.not {R : ℕ} {P : (ℤ → A) → Prop} (hP : HasWindowRadius R P) :
    HasWindowRadius R (fun x => ¬ P x) :=
  fun x y hblk => not_congr (hP x y hblk)

theorem HasWindowRadius.and {R₁ R₂ : ℕ} {P Q : (ℤ → A) → Prop}
    (hP : HasWindowRadius R₁ P) (hQ : HasWindowRadius R₂ Q) :
    HasWindowRadius (max R₁ R₂) (fun x => P x ∧ Q x) :=
  fun x y hblk => and_congr
    ((hP.mono (le_max_left _ _)) x y hblk)
    ((hQ.mono (le_max_right _ _)) x y hblk)

theorem HasWindowRadius.or {R₁ R₂ : ℕ} {P Q : (ℤ → A) → Prop}
    (hP : HasWindowRadius R₁ P) (hQ : HasWindowRadius R₂ Q) :
    HasWindowRadius (max R₁ R₂) (fun x => P x ∨ Q x) :=
  fun x y hblk => or_congr
    ((hP.mono (le_max_left _ _)) x y hblk)
    ((hQ.mono (le_max_right _ _)) x y hblk)

theorem HasWindowRadius.shiftBy {R : ℕ} {P : (ℤ → A) → Prop} (hP : HasWindowRadius R P) (k : ℤ) :
    HasWindowRadius (R + k.natAbs) (fun x => P (shiftBy k x)) := by
  intro x y hblk
  apply hP (Cslib.SymbolicDynamics.shiftBy k x) (Cslib.SymbolicDynamics.shiftBy k y)
  rw [block_eq_iff]
  intro j hj
  simp only [shiftBy_apply]
  let idx : ℕ := (j + (k + (k.natAbs : ℤ))).toNat
  have hidx_lt : idx < 2 * (R + k.natAbs) + 1 := by dsimp only [idx]; omega
  have h1 := (block_eq_iff x y (-((R + k.natAbs : ℕ) : ℤ)) (-((R + k.natAbs : ℕ) : ℤ))
    (2 * (R + k.natAbs) + 1)).mp hblk idx hidx_lt
  have hcoord : -((R + k.natAbs : ℕ) : ℤ) + (idx : ℤ) = -(R : ℤ) + j + k := by
    dsimp only [idx]; omega
  rwa [hcoord] at h1

theorem HasWindowRadius.isClosed [TopologicalSpace A] [DiscreteTopology A]
    {R : ℕ} {P : (ℤ → A) → Prop} (hP : HasWindowRadius R P) :
    IsClosed {x : ℤ → A | P x} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨{y : ℤ → A | block y (-(R : ℤ)) (2 * R + 1) = block x (-(R : ℤ)) (2 * R + 1)},
    fun y hy => by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx ⊢
      rwa [hP y x hy],
    Subshift.isOpen_block_eq _ _ _, rfl⟩

end WindowPredicates

section MarkerLemma

variable {A : Type*}

private theorem exists_uniform_aperiodic_radius [Finite A] {X : Subshift A} {n R_C : ℕ}
    {C : (ℤ → A) → Prop} (hC_win : HasWindowRadius R_C C)
    (hC_aper : ∀ x ∈ X, C x → ∀ q : ℕ, 0 < q → q < n → ¬ IsPeriodic x q) :
    ∃ R₀ : ℕ, R_C ≤ R₀ ∧ ∀ x ∈ X, C x → ∀ q : ℕ, 0 < q → q < n →
      ∃ i : ℤ, -(R₀ : ℤ) ≤ i ∧ i ≤ R₀ ∧ x (i + q) ≠ x i := by
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  let S : Set (ℤ → A) := (X : Set (ℤ → A)) ∩ {x | C x}
  have hScompact : IsCompact S := (X.isClosed.inter hC_win.isClosed).isCompact
  have hpoint : ∀ x ∈ S, ∃ r : ℕ, ∀ q : ℕ, 0 < q → q < n →
      ∃ i : ℤ, -(r : ℤ) ≤ i ∧ i ≤ r ∧ x (i + q) ≠ x i := by
    intro x ⟨hxX, hxC⟩
    have hq : ∀ q : Fin n, ∃ i : ℤ, 0 < q.val → x (i + q.val) ≠ x i := fun q => by
      by_cases hpos : 0 < q.val
      · have hnp := hC_aper x hxX hxC q.val hpos q.isLt
        have hne : ¬ ∀ i : ℤ, x (i + q.val) = x i := fun h => hnp ⟨hpos, h⟩
        push Not at hne
        rcases hne with ⟨i, hi⟩
        exact ⟨i, fun _ => hi⟩
      · exact ⟨0, fun h => (hpos h).elim⟩
    choose idx hidx using hq
    let r : ℕ := Finset.univ.sup fun q : Fin n => (idx q).natAbs
    refine ⟨r, fun q hq0 hqn => ⟨idx ⟨q, hqn⟩, ?_, ?_, hidx ⟨q, hqn⟩ hq0⟩⟩
    · have := Finset.le_sup (f := fun q : Fin n => (idx q).natAbs) (Finset.mem_univ ⟨q, hqn⟩)
      omega
    · have := Finset.le_sup (f := fun q : Fin n => (idx q).natAbs) (Finset.mem_univ ⟨q, hqn⟩)
      omega
  choose rad hrad using hpoint
  let U : ∀ x : S, Set (ℤ → A) := fun x =>
    {y : ℤ → A | block y (-(rad x.val x.property + n : ℤ)) (2 * (rad x.val x.property + n) + 1) =
      block x.val (-(rad x.val x.property + n : ℤ)) (2 * (rad x.val x.property + n) + 1)}
  have hUopen : ∀ x : S, IsOpen (U x) := fun x => Subshift.isOpen_block_eq _ _ _
  rcases hScompact.elim_finite_subcover U hUopen
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩) with ⟨t, ht⟩
  let R₀ : ℕ := max R_C (t.sup fun x : S => rad x.val x.property)
  refine ⟨R₀, le_max_left _ _, fun x hxX hxC q hq0 hqn => ?_⟩
  rcases Set.mem_iUnion₂.mp (ht ⟨hxX, hxC⟩) with ⟨z, hzt, hxz⟩
  have hrz : rad z.val z.property ≤ R₀ :=
    le_trans (Finset.le_sup (f := fun z : S => rad z.val z.property) hzt) (le_max_right _ _)
  rcases hrad z.val z.property q hq0 hqn with ⟨i, hi1, hi2, hneq⟩
  refine ⟨i, by omega, by omega, ?_⟩
  let R := rad z.val z.property + n
  have hk1 : (i + R).toNat < 2 * R + 1 := by dsimp only [R]; omega
  have hk2 : (i + q + R).toNat < 2 * R + 1 := by dsimp only [R]; omega
  have heq1 := (block_eq_iff x z.val (-(R : ℤ)) (-(R : ℤ)) (2 * R + 1)).mp
    (by simpa [U, R] using hxz) (i + R).toNat hk1
  have heq2 := (block_eq_iff x z.val (-(R : ℤ)) (-(R : ℤ)) (2 * R + 1)).mp
    (by simpa [U, R] using hxz) (i + q + R).toNat hk2
  have hc1 : -(R : ℤ) + ((i + R).toNat : ℤ) = i := by dsimp only [R]; omega
  have hc2 : -(R : ℤ) + ((i + q + R).toNat : ℤ) = i + q := by dsimp only [R]; omega
  rw [hc1] at heq1
  rw [hc2] at heq2
  rw [heq1, heq2]
  exact hneq

private def greedyMarker (R n : ℕ) : List (List A) → ((ℤ → A) → Prop)
  | [] => fun _ => False
  | w :: ws => fun y =>
      greedyMarker R n ws y ∨
        (block y (-(R : ℤ)) (2 * R + 1) = w ∧
          ∀ k : ℤ, -(n : ℤ) < k → k < n → ¬ greedyMarker R n ws (shiftBy k y))

private theorem greedyMarker_spec {X : Subshift A} {R n : ℕ} (hn : 1 ≤ n) {C : (ℤ → A) → Prop}
    (ws : List (List A))
    (hws_C : ∀ w ∈ ws, ∀ y ∈ X, block y (-(R : ℤ)) (2 * R + 1) = w → C y)
    (hws_sep : ∀ w ∈ ws, ∀ y ∈ X, block y (-(R : ℤ)) (2 * R + 1) = w →
      ∀ k : ℤ, 0 < k → k < n → block (shiftBy k y) (-(R : ℤ)) (2 * R + 1) ≠ w) :
    HasWindowRadius (R + ws.length * n) (greedyMarker R n ws) ∧
    (∀ y ∈ X, greedyMarker R n ws y → C y) ∧
    (∀ y ∈ X, greedyMarker R n ws y →
      ∀ k : ℤ, 0 < k → k < n → ¬ greedyMarker R n ws (shiftBy k y)) ∧
    (∀ w ∈ ws, ∀ y ∈ X, block y (-(R : ℤ)) (2 * R + 1) = w →
      ∃ k : ℤ, -(n : ℤ) < k ∧ k < n ∧ greedyMarker R n ws (shiftBy k y)) := by
  induction ws with
  | nil =>
    refine ⟨fun _ _ _ => Iff.rfl, fun _ _ h => h.elim, fun _ _ h => h.elim,
      fun _ hw => by simp at hw⟩
  | cons w ws ih =>
    have ih' := ih (fun u hu => hws_C u (List.mem_cons_of_mem w hu))
      (fun u hu => hws_sep u (List.mem_cons_of_mem w hu))
    rcases ih' with ⟨hwin, hsubC, hsep, hcov⟩
    have hwin_cons : HasWindowRadius (R + (w :: ws).length * n) (greedyMarker R n (w :: ws)) := by
      have hwin_ws : HasWindowRadius (R + (w :: ws).length * n) (greedyMarker R n ws) :=
        hwin.mono (by simp only [List.length_cons, Nat.add_mul, one_mul]; omega)
      have hwin_cyl : HasWindowRadius (R + (w :: ws).length * n)
          (fun y => block y (-(R : ℤ)) (2 * R + 1) = w) :=
        (show HasWindowRadius R (fun y => block y (-(R : ℤ)) (2 * R + 1) = w) from
          fun x y hblk => by dsimp only; rw [hblk]).mono (by omega)
      have hwin_excl : HasWindowRadius (R + (w :: ws).length * n)
          (fun y => ∀ k : ℤ, -(n : ℤ) < k → k < n → ¬ greedyMarker R n ws (shiftBy k y)) := by
        intro x y hblk
        refine forall_congr' fun k => imp_congr_right fun hk1 => imp_congr_right fun hk2 => ?_
        have hle : (R + ws.length * n) + k.natAbs ≤ R + (w :: ws).length * n := by
          simp only [List.length_cons, Nat.add_mul, one_mul]; omega
        exact not_congr (((hwin.shiftBy k).mono hle) x y hblk)
      intro x y hblk
      simp only [greedyMarker]
      exact or_congr (hwin_ws x y hblk) (and_congr (hwin_cyl x y hblk) (hwin_excl x y hblk))
    refine ⟨hwin_cons, ?_, ?_, ?_⟩
    · intro y hy hyM
      rcases hyM with h1 | ⟨h2, _⟩
      · exact hsubC y hy h1
      · exact hws_C w List.mem_cons_self y hy h2
    · intro y hy hyM k hk0 hkn hkM
      rcases hyM with hy1 | ⟨hy2, hyExcl⟩
      · rcases hkM with hk1 | ⟨_, hkExcl⟩
        · exact hsep y hy hy1 k hk0 hkn hk1
        · exact hkExcl (-k) (by omega) (by omega) (by simpa [shiftBy_shiftBy] using hy1)
      · rcases hkM with hk1 | ⟨hk2, _⟩
        · exact hyExcl k (by omega) hkn hk1
        · exact hws_sep w List.mem_cons_self y hy hy2 k hk0 hkn hk2
    · intro u hu y hy hyu
      rcases List.mem_cons.mp hu with rfl | hu'
      · by_cases hex : ∃ k : ℤ, -(n : ℤ) < k ∧ k < n ∧ greedyMarker R n ws (shiftBy k y)
        · rcases hex with ⟨k, hk1, hk2, hkm⟩
          exact ⟨k, hk1, hk2, Or.inl hkm⟩
        · push Not at hex
          exact ⟨0, by omega, by omega, Or.inr ⟨by simpa using hyu, by simpa using hex⟩⟩
      · rcases hcov u hu' y hy hyu with ⟨k, hk1, hk2, hkm⟩
        exact ⟨k, hk1, hk2, Or.inl hkm⟩

/-- **Krieger's Marker Lemma** ([Lind and Marcus, Lemma 10.1.8][LindMarcus1995]):
given `n ≥ 1` and a finite-window clopen subset `C` of a subshift `X` over a finite alphabet
containing no periodic points of period `< n`, there exists a finite-window clopen marker set
`F ⊆ C` that is `n`-separated and meets every point of `C` within distance `< n`. -/
theorem exists_markerSet [Finite A] {X : Subshift A} {n R_C : ℕ} (hn : 1 ≤ n)
    {C : (ℤ → A) → Prop} (hC_win : HasWindowRadius R_C C)
    (hC_aper : ∀ x ∈ X, C x → ∀ q : ℕ, 0 < q → q < n → ¬ IsPeriodic x q) :
    ∃ (R_F : ℕ) (F : (ℤ → A) → Prop),
      HasWindowRadius R_F F ∧
      (∀ x ∈ X, F x → C x) ∧
      (∀ x ∈ X, ∀ i j : ℤ, i < j → F (shiftBy i x) → F (shiftBy j x) → (n : ℤ) ≤ j - i) ∧
      (∀ x ∈ X, C x → ∃ k : ℤ, -(n : ℤ) < k ∧ k < n ∧ F (shiftBy k x)) := by
  classical
  rcases exists_uniform_aperiodic_radius hC_win hC_aper with ⟨R₀, hRC, hR₀⟩
  let R : ℕ := R₀ + n
  have hfin : (X.blocks (2 * R + 1)).Finite := X.blocks_finite (2 * R + 1)
  let Wfin : Finset (List A) :=
    hfin.toFinset.filter fun w => ∃ x ∈ X, C x ∧ block x (-(R : ℤ)) (2 * R + 1) = w
  let ws : List (List A) := Wfin.toList
  have hws_C : ∀ w ∈ ws, ∀ y ∈ X, block y (-(R : ℤ)) (2 * R + 1) = w → C y := by
    intro w hw y _ hyw
    have hw' : w ∈ Wfin := Finset.mem_toList.mp hw
    rcases (Finset.mem_filter.mp hw').right with ⟨x, _, hxC, hxw⟩
    exact ((hC_win.mono (by omega : R_C ≤ R)) y x (hyw.trans hxw.symm)).mpr hxC
  have hws_sep : ∀ w ∈ ws, ∀ y ∈ X, block y (-(R : ℤ)) (2 * R + 1) = w →
      ∀ k : ℤ, 0 < k → k < n → block (shiftBy k y) (-(R : ℤ)) (2 * R + 1) ≠ w := by
    intro w hw y hy hyw k hk0 hkn hky
    have hyC : C y := hws_C w hw y hy hyw
    rcases hR₀ y hy hyC k.toNat (by omega) (by omega) with ⟨i, hi1, hi2, hneq⟩
    have hblk : block (shiftBy k y) (-(R : ℤ)) (2 * R + 1) = block y (-(R : ℤ)) (2 * R + 1) :=
      hky.trans hyw.symm
    have hidx_lt : (i + R).toNat < 2 * R + 1 := by dsimp only [R]; omega
    have heq := (block_eq_iff (shiftBy k y) y (-(R : ℤ)) (-(R : ℤ)) (2 * R + 1)).mp
      hblk (i + R).toNat hidx_lt
    have hc : -(R : ℤ) + ((i + R).toNat : ℤ) = i := by dsimp only [R]; omega
    have hkcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    rw [hc, shiftBy_apply, ← hkcast] at heq
    exact hneq heq
  rcases greedyMarker_spec hn ws hws_C hws_sep with ⟨hwin, hsubC, hsep, hcov⟩
  refine ⟨R + ws.length * n, greedyMarker R n ws, hwin, hsubC, ?_, ?_⟩
  · intro x hx i j hij hi hj
    by_contra hlt
    push Not at hlt
    have hxi : shiftBy i x ∈ X := (X.shiftBy_mem_iff i x).mpr hx
    have hsh : shiftBy (j - i) (shiftBy i x) = shiftBy j x := by
      rw [shiftBy_shiftBy]; congr 1; omega
    exact hsep (shiftBy i x) hxi hi (j - i) (by omega) (by omega) (hsh.symm ▸ hj)
  · intro x hx hxC
    let w := block x (-(R : ℤ)) (2 * R + 1)
    have hwW : w ∈ Wfin := by
      refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hfin).mpr
        ⟨X.block_mem_language hx _ _, length_block _ _ _⟩, ⟨x, hx, hxC, rfl⟩⟩
    exact hcov w (Finset.mem_toList.mpr hwW) x hx rfl

end MarkerLemma

section UnborderedAndLyndon

variable {V : Type*}

/-- A finite word `w` is unbordered if no nonempty proper prefix of `w` equals a suffix of `w`. -/
@[expose] def IsUnbordered (w : List V) : Prop :=
  ∀ s : ℕ, 0 < s → s < w.length → w.take s ≠ w.drop (w.length - s)

/-- Occurrences of an unbordered word in a two-sided sequence cannot overlap. -/
theorem isUnbordered_no_overlap {m : List V} (hm : IsUnbordered m) {y : ℤ → V} {i j : ℤ}
    (hi : block y i m.length = m) (hj : block y j m.length = m) (hij : i < j) :
    i + m.length ≤ j := by
  by_contra hlt
  push Not at hlt
  let s : ℕ := (i + m.length - j).toNat
  have hs0 : 0 < s := by dsimp only [s]; omega
  have hslt : s < m.length := by dsimp only [s]; omega
  refine hm s hs0 hslt ?_
  apply List.ext_getElem
  · simp; omega
  · intro k hk₁ _
    have hk : k < s := by simpa [Nat.min_eq_left hslt.le] using hk₁
    rw [List.getElem_take, List.getElem_drop]
    have h1 : m[k]'(by omega) = y (j + k) := by
      have := congrArg (fun l => l[k]?) hj
      simpa [show k < m.length by omega] using this.symm
    have h2 : m[m.length - s + k]'(by omega) = y (i + (m.length - s + k : ℕ)) := by
      have := congrArg (fun l => l[m.length - s + k]?) hi
      simpa [show m.length - s + k < m.length by omega] using this.symm
    rw [h1, h2]
    congr 1
    dsimp only [s]
    omega

/-- Strict lexicographic comparison cancels a common prefix. -/
private theorem lex_of_append_left [LinearOrder V] {x y z : List V}
    (h : List.Lex (· < ·) (x ++ y) (x ++ z)) : List.Lex (· < ·) y z := by
  induction x with
  | nil => simpa using h
  | cons a xs ih =>
    simp only [List.cons_append] at h
    cases h with
    | rel hlt => exact (lt_irrefl a hlt).elim
    | cons htail => exact ih htail

/-- Every primitive word over a linearly ordered alphabet has an unbordered cyclic rotation
(its lexicographically minimal Lyndon rotation). -/
private theorem exists_unbordered_rotation_of_linearOrder [LinearOrder V] {w : List V}
    (hprim : IsPrimitive w) :
    ∃ k : ℕ, k < w.length ∧ IsUnbordered (w.rotate k) := by
  let rots : Finset (List V) := (Finset.range w.length).image fun k => w.rotate k
  have hne : rots.Nonempty := ⟨w.rotate 0, Finset.mem_image.mpr
    ⟨0, Finset.mem_range.mpr hprim.left, rfl⟩⟩
  let m : List V := rots.min' hne
  have hm_mem : m ∈ rots := Finset.min'_mem rots hne
  rcases Finset.mem_image.mp hm_mem with ⟨k₀, hk₀, hmk₀⟩
  have hk₀lt : k₀ < w.length := Finset.mem_range.mp hk₀
  have hmlen : m.length = w.length := by rw [← hmk₀, List.length_rotate]
  have hm_strict : ∀ r : ℕ, 0 < r → r < m.length → List.Lex (· < ·) m (m.rotate r) := by
    intro r hr0 hrm
    have hrot_mem : m.rotate r ∈ rots := by
      refine Finset.mem_image.mpr ⟨(k₀ + r) % w.length,
        Finset.mem_range.mpr (Nat.mod_lt _ hprim.left), ?_⟩
      rw [← hmk₀, List.rotate_rotate, List.rotate_mod]
    have hle : m ≤ m.rotate r := Finset.min'_le rots (m.rotate r) hrot_mem
    have hne_rot : m ≠ m.rotate r := by
      intro heq
      have h1 : w.rotate (k₀ + r) = w.rotate k₀ := by
        rw [← List.rotate_rotate, hmk₀]
        exact heq.symm
      have h2 : w.rotate r = w := by
        have := congrArg (fun l => l.rotate (w.length - k₀)) h1
        rw [List.rotate_rotate, List.rotate_rotate] at this
        have ha : k₀ + r + (w.length - k₀) = r + w.length := by omega
        have hb : k₀ + (w.length - k₀) = w.length := by omega
        have hlenr : (w.rotate r).length = w.length := List.length_rotate w r
        rw [ha, hb, List.rotate_length, ← List.rotate_rotate, ← hlenr, List.rotate_length] at this
        exact this
      exact hprim.right r hr0 (hmlen ▸ hrm) h2
    exact lt_of_le_of_ne hle hne_rot
  refine ⟨k₀, hk₀lt, fun s hs0 hslt hborder => ?_⟩
  rw [hmk₀] at hslt hborder
  let x := m.take s
  let y := m.drop s
  let z := m.take (m.length - s)
  have hxy : x ++ y = m := List.take_append_drop s m
  have hzx : z ++ x = m := by
    rw [← List.take_append_drop (m.length - s) m]
    exact congrArg (z ++ ·) hborder
  have hrot_ls : m.rotate (m.length - s) = x ++ z := by
    rw [List.rotate_eq_drop_append_take (by omega)]
    rw [← hborder]
  have hrot_s : m.rotate s = y ++ x :=
    List.rotate_eq_drop_append_take (by omega)
  have h1 : List.Lex (· < ·) (x ++ y) (x ++ z) := by
    rw [hxy, ← hrot_ls]
    exact hm_strict (m.length - s) (by omega) (by omega)
  have hyz : y < z := lex_of_append_left h1
  have hlen_yz : y.length = z.length := by
    simp [y, z]
  have h2 : y ++ x < z ++ x := append_lt_append_of_lt_of_length_eq hyz hlen_yz x x
  have h3 : z ++ x < y ++ x := by
    change List.Lex (· < ·) (z ++ x) (y ++ x)
    rw [hzx, ← hrot_s]
    exact hm_strict s hs0 hslt
  exact lt_asymm h2 h3

/-- Every primitive word has an unbordered cyclic rotation (its lexicographically minimal Lyndon
rotation after indexing its distinct letters in `ℕ`). -/
theorem exists_unbordered_rotation {w : List V} (hprim : IsPrimitive w) :
    ∃ k : ℕ, k < w.length ∧ IsUnbordered (w.rotate k) := by
  classical
  let f : V → ℕ := fun x => w.idxOf x
  let w' : List ℕ := w.map f
  have hmap_rot : ∀ k : ℕ, w'.rotate k = (w.rotate k).map f := fun k => by
    have hk : k % w.length ≤ w.length := (Nat.mod_lt k hprim.left).le
    rw [← List.rotate_mod w' k, ← List.rotate_mod w k, List.length_map,
      List.rotate_eq_drop_append_take (by simpa [w'] using hk),
      List.rotate_eq_drop_append_take hk, List.map_append, List.map_drop, List.map_take]
  have hf_inj : ∀ x ∈ w, ∀ y ∈ w, f x = f y → x = y := by
    intro x hx y hy hxy
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
    rw [← h1, ← h2]
    congr 1
  have hprim' : IsPrimitive w' := by
    refine ⟨by simpa [w'] using hprim.left, fun k hk0 hkl hrot => ?_⟩
    rw [hmap_rot] at hrot
    have heq : w.rotate k = w := by
      apply List.ext_getElem (List.length_rotate w k)
      intro i hi₁ hi₂
      have hget := congrArg (fun l => l[i]?) hrot
      simp only [w', List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
        Option.map_some, Option.some.injEq] at hget
      exact hf_inj _ ((List.mem_rotate.mp (List.getElem_mem hi₁))) _ (List.getElem_mem hi₂) hget
    exact hprim.right k hk0 (by simpa [w'] using hkl) heq
  rcases exists_unbordered_rotation_of_linearOrder hprim' with ⟨k, hk, hunb⟩
  refine ⟨k, by simpa [w'] using hk, fun s hs0 hslt hborder => ?_⟩
  refine hunb s hs0 (by rw [hmap_rot, List.length_map]; exact hslt) ?_
  rw [hmap_rot, List.length_map, ← List.map_take, ← List.map_drop]
  exact congrArg (List.map f) hborder

end UnborderedAndLyndon

section FineWilfPeriodic

variable {V : Type*}

/-- If a bi-infinite sequence has periods `p` and `q`, then it has period `Nat.gcd p q`. -/
theorem isPeriodic_gcd {x : ℤ → V} {p q : ℕ} (hp : IsPeriodic x p) (hq : IsPeriodic x q) :
    IsPeriodic x (Nat.gcd p q) := by
  refine ⟨Nat.gcd_pos_of_pos_left q hp.left, fun j => ?_⟩
  have hbez : ((Nat.gcd p q : ℕ) : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q :=
    Nat.gcd_eq_gcd_ab p q
  have hidx : j + (Nat.gcd p q : ℕ) = (j + Nat.gcdA p q * p) + Nat.gcdB p q * q := by
    linarith
  rw [hidx, isPeriodic_add_mul hq, isPeriodic_add_mul hp]

/-- Lifting `List.HasPeriod.gcd` to bi-infinite sequences:
if `x` has period `p` and `y` has period `q` and they agree on a block of length `p + q`,
then `x = y`. -/
theorem isPeriodic_eq_of_block_eq_add {x y : ℤ → V} {p q : ℕ}
    (hx : IsPeriodic x p) (hy : IsPeriodic y q) (i : ℤ)
    (hblk : block x i (p + q) = block y i (p + q)) : x = y := by
  let w := block x i (p + q)
  have hwp : w.HasPeriod p := hasPeriod_iff_getElem.mpr fun a ha => by
    simp only [w, getElem_block]
    have hidx : i + ((a + p : ℕ) : ℤ) = (i + a) + p := by omega
    rw [hidx, hx.right]
  have hwq : w.HasPeriod q := hasPeriod_iff_getElem.mpr fun a ha => by
    have hwy : w = block y i (p + q) := hblk
    simp only [hwy, getElem_block]
    have hidx : i + ((a + q : ℕ) : ℤ) = (i + a) + q := by omega
    rw [hidx, hy.right]
  have hlen : p + q - Nat.gcd p q ≤ w.length := by simp [w]
  have hwg := hasPeriod_iff_getElem.mp (hwp.gcd hwq hlen)
  let g := Nat.gcd p q
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left q hx.left
  have hgp : g ≤ p := Nat.le_of_dvd hx.left (Nat.gcd_dvd_left p q)
  have hgq : g ≤ q := Nat.le_of_dvd hy.left (Nat.gcd_dvd_right p q)
  have hper_g : ∀ {z : ℤ → V} {r : ℕ}, IsPeriodic z r → r + g ≤ p + q →
      block z i (p + q) = w → IsPeriodic z g := by
    intro z r hz hrg hzw
    refine ⟨hgpos, fun j => ?_⟩
    have hrpos : (0 : ℤ) < r := Int.natCast_pos.mpr hz.left
    let rem : ℤ := (j - i) % r
    let k : ℤ := (j - i) / r
    have hrem0 : 0 ≤ rem := Int.emod_nonneg (j - i) (ne_of_gt hrpos)
    have hremlt : rem < r := Int.emod_lt_of_pos (j - i) hrpos
    have hdiv : (r : ℤ) * k + rem = j - i := Int.mul_ediv_add_emod (j - i) r
    have hremnat : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem0
    have hj : j = (i + rem.toNat) + k * r := by linarith
    have hjg : j + g = (i + (rem.toNat + g : ℕ)) + k * r := by push_cast; linarith
    rw [hjg, isPeriodic_add_mul hz, hj, isPeriodic_add_mul hz]
    have hstep := hwg rem.toNat (by simp [w]; omega)
    simpa [← hzw, getElem_block] using hstep.symm
  have hxg : IsPeriodic x g := hper_g hx (by omega) rfl
  have hyg : IsPeriodic y g := hper_g hy (by omega) hblk.symm
  refine isPeriodic_eq_of_block_eq hxg hyg i ?_
  have htake := congrArg (List.take g) hblk
  rw [block_take, block_take, Nat.min_eq_left (by omega : g ≤ p + q)] at htake
  exact htake

end FineWilfPeriodic

end Cslib.SymbolicDynamics
