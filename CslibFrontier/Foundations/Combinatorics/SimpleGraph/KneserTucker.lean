/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Option

/-!
# Ky Fan's Parity Lemma, Octahedral Tucker's Lemma, and the Lovász–Kneser Theorem

A completely combinatorial, topology-free proof of **Lovász's theorem** [Lovasz1978] determining
the exact chromatic number of the Kneser graph `KG(n, k)` (`χ(KG(n, k)) = n - 2k + 2` for
`1 ≤ k` and `2k ≤ n`), following [Matousek2004, Lemma 1 and Section 2] and [FreundTodd1981].

Full flags of the sign-vector poset `{-1, 0, +1}ⁿ \ {0}` (represented as `Fin n → Option Bool`
with `none = 0`, `some true = +1`, `some false = -1`) are parameterized bijectively by pairs
`(π, s) : Equiv.Perm (Fin n) × (Fin n → Bool)`. Counting `(+)`-alternating ridges in the upper
hemisphere `s (Fin.last m) = true` in `ZMod 2` in two ways—once via an elementary inductive
sign-sequence parity lemma on each flag, and once via an explicit fixed-point-free involution
pairing all non-equatorial ridges while bijecting equatorial ridges onto `m`-dimensional flags—
yields **Ky Fan's parity theorem** (`Cslib.Combinatorics.kyFan_odd_alternating_flags`), immediately
implying the **octahedral Tucker lemma** (`Cslib.Combinatorics.octahedral_tucker`). Matoušek's
antipodal labeling of sign vectors then rules out `(n - 2k + 1)`-colorings of `KG(n, k)`
(`Cslib.ForMathlib.SimpleGraph.not_kneserGraph_colorable`), matching Kneser's explicit
`(n - 2k + 2)`-coloring (`Cslib.ForMathlib.SimpleGraph.kneserGraph_colorable`) to give
`Cslib.ForMathlib.SimpleGraph.kneserGraph_chromaticNumber`.

## Main definitions

* `Cslib.Combinatorics.flagVec`: the `r`-th sign vector in the full cross-polytope flag indexed by
  `(π, s)` (`Cslib.Combinatorics.flagVec_apply`).
* `Cslib.Combinatorics.IsAltSeq`: strict sign-alternation predicate on integer sequences
  (`Cslib.Combinatorics.isAltSeq_iff`).
* `Cslib.ForMathlib.SimpleGraph.kneserGraph`: the Kneser graph `KG(n, k)` on `k`-element subsets of
  `Fin n`, with `S` and `T` adjacent iff `S ≠ T ∧ Disjoint S.1 T.1`
  (`Cslib.ForMathlib.SimpleGraph.kneserGraph_adj`).

## Main results

* `Cslib.Combinatorics.kyFan_odd_alternating_flags`: every antipodal labeling of
  `{-1, 0, +1}ⁿ \ {0}` with no complementary pair (`x ≼ y → lam x + lam y ≠ 0`, which implies
  zero-freeness) has an odd number of `(+)`-alternating full flags.
* `Cslib.Combinatorics.octahedral_tucker`: octahedral Tucker's lemma ([FreundTodd1981],
  [Matousek2004, Lemma 1]): if `s < n`, every antipodal labeling of `{-1, 0, +1}ⁿ \ {0}` with
  `|lam x| ≤ s` has nonzero `x ≼ y` with `lam x + lam y = 0`.
* `Cslib.ForMathlib.SimpleGraph.kneserGraph_colorable`: Kneser's explicit `(n - 2k + 2)`-coloring
  of `KG(n, k)`.
* `Cslib.ForMathlib.SimpleGraph.not_kneserGraph_colorable`: Matoušek's combinatorial lower bound
  ruling out `(n - 2k + 1)`-colorings of `KG(n, k)` [Matousek2004, Section 2].
* `Cslib.ForMathlib.SimpleGraph.kneserGraph_chromaticNumber`: the Lovász–Kneser theorem
  `(kneserGraph n k).chromaticNumber = ((n - 2 * k + 2 : ℕ) : ℕ∞)` [Lovasz1978].

## Scope

This module proves Ky Fan's parity theorem on the cross-polytope flag complex, octahedral Tucker's
lemma, and the exact chromatic number of Kneser graphs `KG(n, k)` over `1 ≤ k` and `2 * k ≤ n`.
Schrijver's stable Kneser subgraphs, Kneser hypergraphs (`ℤ_p`-Tucker), and topological
Borsuk–Ulam formulations are outside the scope of this file.

## References

* [R. M. Freund and M. J. Todd, *A constructive proof of Tucker's combinatorial
  lemma*][FreundTodd1981]
* [L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*][Lovasz1978]
* [J. Matoušek, *A Combinatorial Proof of Kneser's Conjecture*][Matousek2004],
  Lemma 1 and Section 2
-/

public section

namespace Cslib.Combinatorics

section Helpers

/-- The `r`-th sign vector in the full flag determined by permutation `π` and signs `s`:
coordinates `i` with `(π.symm i).1 ≤ r.1` receive `some (s i)`, and all others receive `none`. -/
def flagVec {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → Bool) (r : Fin n) :
    Fin n → Option Bool :=
  fun i => if (π.symm i).val ≤ r.val then some (s i) else none

/-- Entrywise characterization of `flagVec`. -/
@[simp]
theorem flagVec_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → Bool) (r i : Fin n) :
    flagVec π s r i = if (π.symm i).val ≤ r.val then some (s i) else none := by
  unfold flagVec
  rfl

private theorem flagVec_ne_zero {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → Bool) (r : Fin n) :
    flagVec π s r ≠ fun _ => none := fun h => by
  simpa [flagVec] using congrFun h (π r)

private theorem flagVec_mono {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → Bool)
    {r₁ r₂ : Fin n} (hr : r₁ ≤ r₂) :
    ∀ i, flagVec π s r₁ i ≠ none → flagVec π s r₁ i = flagVec π s r₂ i := fun i hi => by
  by_cases h1 : (π.symm i).val ≤ r₁.val
  · simp [flagVec, h1, le_trans h1 hr]
  · simp [flagVec, h1] at hi

private theorem flagVec_neg {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → Bool) (r : Fin n) :
    (fun i => (flagVec π s r i).map (!·)) = flagVec π (fun i => !(s i)) r := by
  funext i
  simp only [flagVec]
  split_ifs <;> rfl

/-- A Boolean sequence `s : Fin k → Bool` strictly alternates starting at `b`. -/
private def altBool {k : ℕ} (b : Bool) (s : Fin k → Bool) : Prop :=
  ∀ i : Fin k, s i = if i.val % 2 = 0 then b else !b

private instance {k : ℕ} (b : Bool) (s : Fin k → Bool) : Decidable (altBool b s) :=
  inferInstanceAs (Decidable (∀ i : Fin k, s i = if i.val % 2 = 0 then b else !b))

private theorem altBool_not {k : ℕ} (b : Bool) (s : Fin k → Bool) :
    altBool (!b) (fun i => !(s i)) ↔ altBool b s := by
  simp only [altBool]
  exact forall_congr' fun i => by by_cases h : i.val % 2 = 0 <;> cases b <;> cases s i <;> simp [h]

private theorem altBool_succ_iff {k : ℕ} (b : Bool) (s : Fin (k + 1) → Bool) :
    altBool b s ↔ s 0 = b ∧ altBool (!b) (s ∘ Fin.succ) := by
  simp only [altBool, Fin.forall_fin_succ, Fin.val_zero, Nat.zero_mod, ↓reduceIte,
    Function.comp_apply, Fin.val_succ]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  by_cases h : i.val % 2 = 0 <;> simp [h, show (i.val + 1) % 2 = 0 ↔ i.val % 2 ≠ 0 by omega]

private theorem sum_succAbove_altBool :
    ∀ {m : ℕ} (s : Fin (m + 1) → Bool),
      (∑ a : Fin (m + 1), if altBool true (s ∘ a.succAbove) then (1 : ZMod 2) else 0) =
        (if altBool true s then 1 else 0) + (if altBool false s then 1 else 0)
  | 0, s => by
    rw [Fin.sum_univ_one]
    have h0 : altBool true (s ∘ (0 : Fin 1).succAbove) := fun i => i.elim0
    have h1 : ∀ b, altBool b (s ∘ Fin.succ) := fun _ i => i.elim0
    simp only [h0, ↓reduceIte, altBool_succ_iff, h1, and_true]
    cases s 0 <;> decide
  | m + 1, s => by
    rw [Fin.sum_univ_succ]
    have hsucc (b : Fin (m + 1)) :
        altBool true (s ∘ b.succ.succAbove) ↔
          s 0 = true ∧ altBool true ((fun i => !(s i.succ)) ∘ b.succAbove) := by
      have htail : (s ∘ b.succ.succAbove) ∘ Fin.succ = (s ∘ Fin.succ) ∘ b.succAbove :=
        funext fun _ => by simp
      rw [altBool_succ_iff, htail, Bool.not_true, ← altBool_not false (_ ∘ b.succAbove)]
      simp [Function.comp_def]
    rw [show s ∘ (0 : Fin (m + 2)).succAbove = s ∘ Fin.succ from funext fun _ => by simp]
    cases hs0 : s 0 with
    | false => simp [hsucc, hs0, altBool_succ_iff]
    | true =>
      simp only [hsucc, hs0, true_and]
      rw [sum_succAbove_altBool (fun i : Fin (m + 1) => !(s i.succ))]
      have hT : altBool true (fun i => !(s i.succ)) ↔ altBool false (s ∘ Fin.succ) :=
        altBool_not false (s ∘ Fin.succ)
      have hF : altBool false (fun i => !(s i.succ)) ↔ altBool true (s ∘ Fin.succ) :=
        altBool_not true (s ∘ Fin.succ)
      simp only [hT, hF, altBool_succ_iff, hs0, true_and, Bool.true_eq_false, false_and,
        ↓reduceIte, add_zero]
      exact (by decide : ∀ x y : ZMod 2, x + (y + x) = y) _ _

/-- A sequence `g : Fin k → ℤ` is `startPos`-alternating if its values are nonzero, have pairwise
distinct absolute values, and alternate signs starting with `startPos` when sorted by `natAbs`. -/
def IsAltSeq {k : ℕ} (startPos : Bool) (g : Fin k → ℤ) : Prop :=
  (∀ i, g i ≠ 0) ∧
  ∃ e : Fin k ≃ Fin k,
    (∀ a b : Fin k, a < b → (g (e a)).natAbs < (g (e b)).natAbs) ∧
    ∀ a : Fin k, decide (0 < g (e a)) = if a.val % 2 = 0 then startPos else !startPos

/-- Unfolding characterization of `IsAltSeq`. -/
theorem isAltSeq_iff {k : ℕ} (startPos : Bool) (g : Fin k → ℤ) :
    IsAltSeq startPos g ↔
      (∀ i, g i ≠ 0) ∧
      ∃ e : Fin k ≃ Fin k,
        (∀ a b : Fin k, a < b → (g (e a)).natAbs < (g (e b)).natAbs) ∧
        ∀ a : Fin k, decide (0 < g (e a)) = if a.val % 2 = 0 then startPos else !startPos := by
  unfold IsAltSeq
  rfl

private theorem IsAltSeq.injective_natAbs {k : ℕ} {b : Bool} {g : Fin k → ℤ}
    (h : IsAltSeq b g) : Function.Injective (fun i => (g i).natAbs) := by
  rcases h with ⟨_, e, hmono, _⟩
  exact fun i j hij => e.symm.injective ((StrictMono.injective hmono) (by simpa using hij))

/-- Negating every entry of a sequence flips the starting sign of `IsAltSeq`. -/
theorem IsAltSeq_neg {k : ℕ} (startPos : Bool) (g : Fin k → ℤ) :
    IsAltSeq (!startPos) (fun i => -g i) ↔ IsAltSeq startPos g := by
  have hmp (b : Bool) (h : Fin k → ℤ) : IsAltSeq b h → IsAltSeq (!b) (fun i => -h i) := by
    rintro ⟨hne, e, hmono, halt⟩
    refine ⟨fun i => neg_ne_zero.mpr (hne i), e, fun a c hac => by simpa using hmono a c hac,
      fun a => ?_⟩
    have ha := hne (e a)
    have hdec : decide (0 < -h (e a)) = !(decide (0 < h (e a))) := by
      rw [← decide_not]
      exact decide_eq_decide.mpr (by omega)
    rw [hdec, halt a]
    split_ifs <;> simp
  exact ⟨fun h => by simpa using hmp (!startPos) (fun i => -g i) h, hmp startPos g⟩

private theorem IsAltSeq_comp_equiv {k : ℕ} (b : Bool) (g : Fin k → ℤ) (σ : Fin k ≃ Fin k) :
    IsAltSeq b (g ∘ σ) ↔ IsAltSeq b g :=
  ⟨fun ⟨hne, e, hmono, halt⟩ => ⟨fun i => by simpa using hne (σ.symm i), e.trans σ, hmono, halt⟩,
   fun ⟨hne, e, hmono, halt⟩ => ⟨fun i => hne (σ i), e.trans σ.symm,
     fun a c hac => by simpa using hmono a c hac, fun a => by simpa using halt a⟩⟩

private theorem IsAltSeq_iff_altBool_of_sort {k : ℕ} (b : Bool) (g : Fin k → ℤ)
    (hne : ∀ i, g i ≠ 0) (e : Fin k ≃ Fin k)
    (hmono : StrictMono (fun a => (g (e a)).natAbs)) :
    IsAltSeq b g ↔ altBool b (fun a => decide (0 < g (e a))) := by
  refine ⟨fun ⟨_, e', hmono', halt'⟩ => ?_, fun halt => ⟨hne, e, fun _ _ h => hmono h, halt⟩⟩
  have hcomp : (fun i => (g i).natAbs) ∘ e' = (fun i => (g i).natAbs) ∘ e :=
    Tuple.unique_monotone (StrictMono.monotone hmono') hmono.monotone
  have heq : e' = e := Equiv.ext fun a => e.symm.injective <| hmono.injective <| by
    simpa [Equiv.apply_symm_apply] using congrFun hcomp a
  rwa [← heq]

/-- Given a bijection `σ₀ : Fin (m + 1) ≃ Fin (m + 1)` with `σ₀ a = r`, restricts `σ₀` to a
bijection `Fin m ≃ Fin m` intertwining `a.succAbove` and `r.succAbove`. -/
private def succAboveCompEquiv {m : ℕ} (σ₀ : Fin (m + 1) ≃ Fin (m + 1)) (a r : Fin (m + 1))
    (hσ₀ : σ₀ a = r) : Fin m ≃ Fin m :=
  (finSuccAboveEquiv a).trans
    ((Equiv.subtypeEquiv σ₀ fun _ => by simp [← hσ₀]).trans (finSuccAboveEquiv r).symm)

private theorem succAbove_succAboveCompEquiv {m : ℕ} (σ₀ : Fin (m + 1) ≃ Fin (m + 1))
    (a r : Fin (m + 1)) (hσ₀ : σ₀ a = r) (j : Fin m) :
    r.succAbove (succAboveCompEquiv σ₀ a r hσ₀ j) = σ₀ (a.succAbove j) :=
  congrArg Subtype.val ((finSuccAboveEquiv r).apply_symm_apply
    ⟨σ₀ (a.succAbove j), by simp [← hσ₀, Fin.succAbove_ne]⟩)

/-- **Flag alternating-ridge parity law.** For any `f : Fin (m + 1) → ℤ` with no complementary
pair (`f i + f j ≠ 0`, which implies `f i ≠ 0`), the number of `(+)`-alternating `m`-element
sub-sequences equals `1[f is (+)-alternating] + 1[f is (-)-alternating]` in `ZMod 2`. -/
theorem sum_succAbove_IsAltSeq {m : ℕ} (f : Fin (m + 1) → ℤ)
    (hnocomp : ∀ i j, f i + f j ≠ 0) :
    letI := Classical.decPred fun r : Fin (m + 1) => IsAltSeq true (f ∘ r.succAbove)
    letI := Classical.dec (IsAltSeq true f)
    letI := Classical.dec (IsAltSeq false f)
    (∑ r : Fin (m + 1), if IsAltSeq true (f ∘ r.succAbove) then (1 : ZMod 2) else 0) =
      (if IsAltSeq true f then 1 else 0) + (if IsAltSeq false f then 1 else 0) := by
  classical
  have hne : ∀ i, f i ≠ 0 := fun i h => hnocomp i i (by simp [h])
  by_cases hinj : Function.Injective (fun i => (f i).natAbs)
  · let e := Tuple.sort (fun i => (f i).natAbs)
    have hmono : StrictMono (fun a => (f (e a)).natAbs) :=
      (Tuple.monotone_sort (fun i => (f i).natAbs)).strictMono_of_injective (hinj.comp e.injective)
    rw [← Equiv.sum_comp e]
    have hiff (a : Fin (m + 1)) :
        IsAltSeq true (f ∘ (e a).succAbove) ↔
          altBool true ((fun x => decide (0 < f (e x))) ∘ a.succAbove) := by
      let eσ := succAboveCompEquiv e a (e a) rfl
      have hcomp : (f ∘ (e a).succAbove) ∘ eσ = (f ∘ e) ∘ a.succAbove :=
        funext fun j => congrArg f (succAbove_succAboveCompEquiv e a (e a) rfl j)
      rw [← IsAltSeq_comp_equiv true _ eσ, hcomp]
      exact IsAltSeq_iff_altBool_of_sort true _ (fun _ => hne _) (Equiv.refl _)
        (hmono.comp (Fin.strictMono_succAbove a))
    simp only [hiff, IsAltSeq_iff_altBool_of_sort _ f hne e hmono]
    exact sum_succAbove_altBool (fun a => decide (0 < f (e a)))
  · have hnot (b : Bool) : ¬ IsAltSeq b f := fun h => hinj h.injective_natAbs
    simp only [hnot, ↓reduceIte, add_zero]
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨u, v, habs, huv⟩ := hinj
    have hfeq : f u = f v := by
      have := Int.natAbs_eq_natAbs_iff.mp habs
      have := hnocomp u v
      omega
    have hzero (r : Fin (m + 1)) (hr : r ∉ ({u, v} : Finset _)) :
        ¬ IsAltSeq true (f ∘ r.succAbove) := fun halt => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      obtain ⟨iu, hiu⟩ := Fin.exists_succAbove_eq (Ne.symm hr.1)
      obtain ⟨iv, hiv⟩ := Fin.exists_succAbove_eq (Ne.symm hr.2)
      exact huv (by
        rw [← hiu, ← hiv, halt.injective_natAbs (a₁ := iu) (a₂ := iv) (by simp [hiu, hiv, habs])])
    have hsymm : IsAltSeq true (f ∘ u.succAbove) ↔ IsAltSeq true (f ∘ v.succAbove) := by
      let eσ := succAboveCompEquiv (Equiv.swap u v) v u (Equiv.swap_apply_right u v)
      have hcomp : (f ∘ u.succAbove) ∘ eσ = f ∘ v.succAbove := funext fun j => by
        simp only [Function.comp_apply, eσ, succAbove_succAboveCompEquiv]
        by_cases h1 : v.succAbove j = u
        · rw [h1, Equiv.swap_apply_left, hfeq]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 (Fin.succAbove_ne v j)]
      rw [← IsAltSeq_comp_equiv true _ eσ, hcomp]
    rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset _))
        (fun r _ hr => by simp [hzero r hr]), Finset.sum_pair huv, if_congr hsymm rfl rfl]
    exact (by decide : ∀ x : ZMod 2, x + x = 0) _

end Helpers

/-! ### Ky Fan's parity theorem and octahedral Tucker's lemma -/

private theorem sum_eq_zero_of_involution {α : Type*} [Fintype α] {f : α → α} {g : α → ZMod 2}
    (hf : Function.Involutive f) (hfpf : ∀ x, f x ≠ x) (hg : ∀ x, g (f x) = g x) :
    ∑ x : α, g x = 0 :=
  Finset.sum_involution (fun x _ => f x)
    (fun x _ => by
      rw [hg]
      exact (by decide : ∀ a : ZMod 2, a + a = 0) _)
    (fun x _ _ => hfpf x) (fun _ _ => Finset.mem_univ _) (fun x _ => hf x)

open scoped Classical in
private theorem kyFan_odd_alternating_flags_aux :
    ∀ {n : ℕ} (lam : (Fin n → Option Bool) → ℤ)
      (_hanti : ∀ x, x ≠ (fun _ => none) → lam (fun i => (x i).map (!·)) = -lam x)
      (_hnocomp : ∀ x y, x ≠ (fun _ => none) → y ≠ (fun _ => none) →
        (∀ i, x i ≠ none → x i = y i) → lam x + lam y ≠ 0),
      (∑ fs : Equiv.Perm (Fin n) × (Fin n → Bool),
        if IsAltSeq true (fun r : Fin n => lam (flagVec fs.1 fs.2 r)) then (1 : ZMod 2) else 0) = 1
  | 0, lam, _, _ => by
    simp [show ∀ fs : Equiv.Perm (Fin 0) × (Fin 0 → Bool),
      IsAltSeq true (fun r : Fin 0 => lam (flagVec fs.1 fs.2 r)) from fun _ =>
        ⟨fun i => i.elim0, Equiv.refl _, fun a => a.elim0, fun a => a.elim0⟩]
  | m + 1, lam, hanti, hnocomp => by
    let F π s r := lam (flagVec π s r)
    let w π s (r : Fin (m + 1)) : ZMod 2 :=
      if s (Fin.last m) = true ∧ IsAltSeq true (F π s ∘ r.succAbove) then 1 else 0
    -- Way 1: Sum `w` by `(π, s)` using `sum_succAbove_IsAltSeq` and antipodal negation.
    have hway1 : (∑ r, ∑ π, ∑ s, w π s r) =
        ∑ fs : Equiv.Perm (Fin (m + 1)) × (Fin (m + 1) → Bool),
          if IsAltSeq true (fun r => lam (flagVec fs.1 fs.2 r)) then (1 : ZMod 2) else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.sum_comm]
      have hflag (s : Fin (m + 1) → Bool) : (∑ r, w π s r) =
          (if s (Fin.last m) = true ∧ IsAltSeq true (F π s) then 1 else 0) +
          (if s (Fin.last m) = true ∧ IsAltSeq false (F π s) then 1 else 0) := by
        by_cases hs : s (Fin.last m) = true
        · simp only [w, hs, true_and]
          refine sum_succAbove_IsAltSeq (F π s) fun r₁ r₂ => ?_
          wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
          · exact add_comm (F π s r₁) (F π s r₂) ▸ this r₂ r₁ (le_of_not_ge hle)
          exact hnocomp _ _ (flagVec_ne_zero _ _ _) (flagVec_ne_zero _ _ _) (flagVec_mono π s hle)
        · simp [w, hs]
      simp_rw [hflag, Finset.sum_add_distrib]
      let neg : Equiv.Perm (Fin (m + 1) → Bool) :=
        Function.Involutive.toPerm (fun s i => !(s i)) fun _ => funext fun _ => Bool.not_not _
      rw [← Equiv.sum_comp neg (fun s => if s (Fin.last m) = true ∧
        IsAltSeq false (F π s) then (1 : ZMod 2) else 0), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hneg : neg s = fun i => !(s i) := rfl
      have hF : F π (neg s) = fun r => -F π s r := funext fun r => by
        simpa only [F, hneg, flagVec_neg] using hanti _ (flagVec_ne_zero π s r)
      rw [hF, show false = !true from rfl, IsAltSeq_neg]
      cases hs : s (Fin.last m) <;> simp [hneg, F, hs]
    -- Way 2: Split by omitted rank `r` (`Fin.castSucc` vs `Fin.last m`), then decompose `π`.
    have hcast (r₀ : Fin m) (s : Fin (m + 1) → Bool) : (∑ π, w π s r₀.castSucc) = 0 := by
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap r₀.castSucc r₀.succ
      refine sum_eq_zero_of_involution (f := (· * σ)) (fun π => by simp [σ, mul_assoc])
        (fun π h => Fin.ne_of_lt Fin.castSucc_lt_succ <| π.injective <| by
          simpa [σ] using (congrArg (· r₀.castSucc) h).symm) fun π => ?_
      have hfv (j : Fin m) : flagVec (π * σ) s (r₀.castSucc.succAbove j) =
          flagVec π s (r₀.castSucc.succAbove j) := funext fun i => by
        have hne := Fin.ext_iff.not.mp (Fin.succAbove_ne r₀.castSucc j)
        simp only [flagVec, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
          show σ.symm = σ from Equiv.symm_swap _ _]
        exact if_congr (by
          by_cases h1 : π.symm i = r₀.castSucc <;> by_cases h2 : π.symm i = r₀.succ <;>
            simp_all [σ, Equiv.swap_apply_of_ne_of_ne] <;> omega) rfl rfl
      simp only [w, F, Function.comp_def, hfv]
    let decomp := (Equiv.permCongr (finSuccEquivLast (n := m))).trans Equiv.Perm.decomposeOption
    have hlast_some (k : Fin m) (π₀ : Equiv.Perm (Fin m)) :
        (∑ s, w (decomp.symm (some k, π₀)) s (Fin.last m)) = 0 := by
      set π := decomp.symm (some k, π₀)
      refine sum_eq_zero_of_involution
        (f := fun s => Function.update s (π (Fin.last m)) (!(s (π (Fin.last m)))))
        (fun s => funext fun i => by by_cases h : i = π (Fin.last m) <;> simp [h])
        (fun s h => by simpa using congrFun h (π (Fin.last m))) fun s => ?_
      have hfv (j : Fin m) : flagVec π (Function.update s (π (Fin.last m)) (!(s (π (Fin.last m)))))
          ((Fin.last m).succAbove j) = flagVec π s ((Fin.last m).succAbove j) := funext fun i => by
        simp only [flagVec, Fin.succAbove_last]
        split_ifs with hi
        · exact congrArg some <| Function.update_of_ne (fun h =>
            Nat.not_lt_of_ge (by simpa only [h, Equiv.symm_apply_apply, Fin.val_last,
              Fin.val_castSucc] using hi) j.isLt) _ _
        · rfl
      simp only [w, F, Function.comp_def, hfv, Function.update_of_ne
        (show Fin.last m ≠ π (Fin.last m) by
          simp [π, decomp, Equiv.permCongr_def, Ne.symm (Fin.castSucc_lt_last k).ne])]
    have hne0 {x : Fin m → Option Bool} (hx : x ≠ fun _ => none) :
        Fin.snoc (α := fun _ => Option Bool) x none ≠ fun _ => none :=
      fun h => hx (funext fun i => by simpa using congrFun h i.castSucc)
    rw [← hway1, Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun r₀ _ =>
        Finset.sum_comm.trans <| Finset.sum_eq_zero fun s _ => hcast r₀ s),
      zero_add, ← Equiv.sum_comp decomp.symm, Fintype.sum_prod_type, Fintype.sum_option,
      Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero fun π₀ _ => hlast_some k π₀),
      add_zero, ← kyFan_odd_alternating_flags_aux (n := m) (fun x => lam (Fin.snoc x none))
        (fun x hx => by
          have hsnoc : Fin.snoc (α := fun _ => Option Bool) (fun i => (x i).map (!·)) none =
              fun i => (Fin.snoc (α := fun _ => Option Bool) x none i).map (!·) :=
            funext (Fin.lastCases (by simp) fun _ => by simp)
          simpa only [hsnoc] using hanti _ (hne0 hx))
        (fun x y hx hy hle => hnocomp _ _ (hne0 hx) (hne0 hy) (Fin.lastCases (by simp)
          fun j hj => by simpa using hle j (by simpa using hj))),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π₀ _ => ?_
    rw [← Equiv.sum_comp (Fin.snocEquiv fun _ => Bool), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [w, F, Function.comp_def, Fin.snocEquiv_apply, Fin.snoc_last,
      Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero, true_and]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    have hfv (j : Fin m) :
        flagVec (decomp.symm (none, π₀)) (Fin.snoc s₀ true) ((Fin.last m).succAbove j) =
          Fin.snoc (flagVec π₀ s₀ j) none := funext fun i => by
      refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [flagVec, decomp,
        Equiv.permCongr_def, Equiv.Perm.mul_def, ← Equiv.optionCongr_symm, Fin.succAbove_last]
    simp only [hfv]

/-- **Sign-vector Ky Fan parity theorem.** Let `lam : (Fin n → Option Bool) → ℤ` be antipodal
(`lam (map (!·) x) = -lam x`) on nonzero sign vectors and without any complementary pair
(`x ≼ y → lam x + lam y ≠ 0`, which implies `lam x ≠ 0`). Then the number of `(+)`-alternating
full flags `(π, s) : Equiv.Perm (Fin n) × (Fin n → Bool)` is **odd**. -/
theorem kyFan_odd_alternating_flags {n : ℕ} (lam : (Fin n → Option Bool) → ℤ)
    (hanti : ∀ x, x ≠ (fun _ => none) → lam (fun i => (x i).map (!·)) = -lam x)
    (hnocomp : ∀ x y, x ≠ (fun _ => none) → y ≠ (fun _ => none) →
      (∀ i, x i ≠ none → x i = y i) → lam x + lam y ≠ 0)
    [DecidablePred fun fs : Equiv.Perm (Fin n) × (Fin n → Bool) =>
      IsAltSeq true (fun r : Fin n => lam (flagVec fs.1 fs.2 r))] :
    (Finset.univ.filter fun fs : Equiv.Perm (Fin n) × (Fin n → Bool) =>
      IsAltSeq true (fun r : Fin n => lam (flagVec fs.1 fs.2 r))).card % 2 = 1 := by
  rw [← Nat.odd_iff, ← ZMod.natCast_eq_one_iff_odd, Finset.card_filter, Nat.cast_sum]
  convert kyFan_odd_alternating_flags_aux lam hanti hnocomp using 2 with fs
  split_ifs <;> simp

/-- **Octahedral Tucker's lemma** ([FreundTodd1981], [Matousek2004, Lemma 1]). If `s < n` and
`lam : (Fin n → Option Bool) → ℤ` is antipodal on nonzero sign vectors with `(lam x).natAbs ≤ s`,
then there exist nonzero `x, y` with `x ≼ y` and `lam x + lam y = 0` (when `lam` is zero-free,
this yields a complementary pair `x ≺ y` of opposite nonzero signs). -/
theorem octahedral_tucker {n s : ℕ} (hs : s < n)
    (lam : (Fin n → Option Bool) → ℤ)
    (hanti : ∀ x, x ≠ (fun _ => none) → lam (fun i => (x i).map (!·)) = -lam x)
    (hbound : ∀ x, x ≠ (fun _ => none) → (lam x).natAbs ≤ s) :
    ∃ x y : Fin n → Option Bool,
      x ≠ (fun _ => none) ∧ y ≠ (fun _ => none) ∧
      (∀ i, x i ≠ none → x i = y i) ∧
      lam x + lam y = 0 := by
  classical
  by_contra hno
  push Not at hno
  have hodd := kyFan_odd_alternating_flags lam hanti hno
  obtain ⟨⟨π, sg⟩, hmem⟩ := Finset.card_pos.mp
    (show 0 < (Finset.univ.filter fun fs : Equiv.Perm (Fin n) × (Fin n → Bool) =>
      IsAltSeq true (fun r => lam (flagVec fs.1 fs.2 r))).card by omega)
  have halt : IsAltSeq true (fun r => lam (flagVec π sg r)) := (Finset.mem_filter.mp hmem).2
  have hle : (Finset.univ : Finset (Fin n)).card ≤ (Finset.Icc 1 s).card :=
    Finset.card_le_card_of_injOn (fun r => (lam (flagVec π sg r)).natAbs)
      (fun r _ => Finset.mem_Icc.mpr
        ⟨Int.natAbs_pos.mpr (halt.1 r), hbound _ (flagVec_ne_zero _ _ _)⟩)
      (fun _ _ _ _ h => halt.injective_natAbs h)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.card_Icc] at hle
  omega

end Cslib.Combinatorics

/-! ### The Kneser graph and Lovász–Kneser theorem -/

namespace Cslib.ForMathlib.SimpleGraph

open _root_.SimpleGraph

/-- The **Kneser graph** `KG(n, k)` on `k`-element subsets of `Fin n`, where two distinct
`k`-subsets are adjacent iff they are disjoint (`S ≠ T ∧ Disjoint S.1 T.1`, irreflexive even at
`k = 0`). -/
def kneserGraph (n k : ℕ) : SimpleGraph {S : Finset (Fin n) // S.card = k} where
  Adj S T := S ≠ T ∧ Disjoint S.val T.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two vertices of `kneserGraph n k` are adjacent iff they are distinct and disjoint. -/
@[simp]
theorem kneserGraph_adj {n k : ℕ} (S T : {S : Finset (Fin n) // S.card = k}) :
    (kneserGraph n k).Adj S T ↔ S ≠ T ∧ Disjoint S.val T.val := by
  unfold kneserGraph
  exact Iff.rfl

/-- **Kneser's upper bound (1955).** For `2 * k ≤ n`, the Kneser graph `KG(n, k)` is
`(n - 2 * k + 2)`-colorable. -/
theorem kneserGraph_colorable {n k : ℕ} (hn : 2 * k ≤ n) :
    (kneserGraph n k).Colorable (n - 2 * k + 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨Coloring.mk (fun _ => ⟨0, by omega⟩) fun {S T} hAdj _ => hAdj.1 <|
      Subtype.ext ((Finset.card_eq_zero.mp S.property).trans
        (Finset.card_eq_zero.mp T.property).symm)⟩
  have hne (U : {S : Finset (Fin n) // S.card = k}) : U.val.Nonempty :=
    Finset.card_pos.mp (by rw [U.property]; omega)
  refine ⟨Coloring.mk (fun S =>
    ⟨min (S.val.min' (hne S)).val (n - 2 * k + 1), by omega⟩) fun {S T} hAdj heq => ?_⟩
  have hmin : min (S.val.min' (hne S)).val (n - 2 * k + 1) =
      min (T.val.min' (hne T)).val (n - 2 * k + 1) := congrArg Fin.val heq
  by_cases ha : (S.val.min' (hne S)).val < n - 2 * k + 1
  · have hab : S.val.min' (hne S) = T.val.min' (hne T) := Fin.ext (by omega)
    exact Finset.disjoint_left.mp hAdj.2 (Finset.min'_mem _ _) (hab.symm ▸ Finset.min'_mem _ _)
  · have hle : (S.val ∪ T.val).card ≤ (Finset.Ico (n - 2 * k + 1) n).card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun i hi => Finset.mem_Ico.mpr ⟨?_, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext h)
      rcases Finset.mem_union.mp hi with h | h
      · have := Finset.min'_le S.val i h
        omega
      · have := Finset.min'_le T.val i h
        omega
    rw [Finset.card_union_of_disjoint hAdj.2, S.property, T.property, Nat.card_Ico] at hle
    omega

/-- **Matoušek's combinatorial lower bound (2004)** [Matousek2004, Section 2]. For `1 ≤ k` and
`2 * k ≤ n`, the Kneser graph `KG(n, k)` is NOT `(n - 2 * k + 1)`-colorable. -/
theorem not_kneserGraph_colorable {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ¬ (kneserGraph n k).Colorable (n - 2 * k + 1) := by
  classical
  rintro ⟨c⟩
  let signSet (x : Fin n → Option Bool) (b : Bool) := Finset.univ.filter (x · = some b)
  let suppSet (x : Fin n → Option Bool) := Finset.univ.filter (x · ≠ none)
  have hdisj_sign (x b) : Disjoint (signSet x b) (signSet x (!b)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by cases b <;> simp_all
  have hsupp_eq (x) : suppSet x = signSet x true ∪ signSet x false := Finset.ext fun i => by
    rcases h : x i with _ | (_ | _) <;> simp [suppSet, signSet, h]
  have hneg_sign (x b) : signSet (fun i => (x i).map (!·)) b = signSet x (!b) :=
    Finset.ext fun i => by rcases h : x i with _ | (_ | _) <;> cases b <;> simp [signSet, h]
  have hneg_supp (x) : suppSet (fun i => (x i).map (!·)) = suppSet x := Finset.ext fun i => by
    cases h : x i <;> simp [suppSet, h]
  have hsupp_ne (x) (hx : x ≠ fun _ => none) : (suppSet x).Nonempty :=
    Finset.filter_nonempty_iff.mpr <| by_contra fun h => hx <| funext fun i =>
      by_contra fun hi => h ⟨i, Finset.mem_univ i, hi⟩
  let maxCol (A : Finset (Fin n)) := (Finset.univ.filter fun S : {S : Finset (Fin n) // S.card = k}
    => S.val ⊆ A).sup fun S => (c S).val + 1
  have hmaxCol_pos {A} (hle : k ≤ A.card) : 0 < maxCol A := by
    obtain ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq hle
    exact lt_of_lt_of_le (Nat.succ_pos _) (Finset.le_sup (f := fun T => (c T).val + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨S, hcard⟩, hsub⟩))
  have hmaxCol_le (A) : maxCol A ≤ n - 2 * k + 1 := Finset.sup_le fun S _ => (c S).isLt
  have hmaxCol_ne {A B} (hdisj : Disjoint A B) (hpos : 0 < maxCol A) : maxCol A ≠ maxCol B := by
    intro heq
    have hwit {X} (hX : 0 < maxCol X) := Finset.exists_mem_eq_sup
      (Finset.univ.filter fun S : {S : Finset (Fin n) // S.card = k} => S.val ⊆ X)
      (Finset.ne_empty_iff_nonempty.mp fun h => by simp [maxCol, h] at hX) (fun T => (c T).val + 1)
    obtain ⟨S, hSA, hSc⟩ := hwit hpos
    obtain ⟨T, hTB, hTc⟩ := hwit (heq ▸ hpos)
    have hST := Disjoint.mono (Finset.mem_filter.mp hSA).2 (Finset.mem_filter.mp hTB).2 hdisj
    exact c.valid (show (kneserGraph n k).Adj S T from ⟨fun h => (by omega : k ≠ 0)
      (S.property.symm.trans (Finset.card_eq_zero.mpr (disjoint_self.mp
        (congrArg Subtype.val h ▸ hST)))), hST⟩) (Fin.ext (by dsimp only [maxCol] at heq; omega))
  have hlarge (x) (hbig : ¬ (suppSet x).card ≤ 2 * k - 2) :
      0 < max (maxCol (signSet x true)) (maxCol (signSet x false)) ∧
      maxCol (signSet x true) ≠ maxCol (signSet x false) := by
    have hcard : (suppSet x).card = (signSet x true).card + (signSet x false).card := by
      rw [hsupp_eq, Finset.card_union_of_disjoint
        (show Disjoint _ (signSet x false) from hdisj_sign x true)]
    have hpos : 0 < max (maxCol (signSet x true)) (maxCol (signSet x false)) :=
      (le_or_gt k (signSet x true).card).elim
        (fun h => lt_of_lt_of_le (hmaxCol_pos h) (le_max_left _ _))
        (fun _ => lt_of_lt_of_le (hmaxCol_pos (by omega)) (le_max_right _ _))
    exact ⟨hpos, fun h => hmaxCol_ne (hdisj_sign x true) (by omega) h⟩
  let lam (x : Fin n → Option Bool) : ℤ :=
    if (suppSet x).card ≤ 2 * k - 2 then
      if h : (suppSet x).Nonempty then
        if x ((suppSet x).min' h) = some true then (suppSet x).card else -((suppSet x).card : ℤ)
      else 0
    else if maxCol (signSet x false) < maxCol (signSet x true) then
      (2 * k - 2 + maxCol (signSet x true) : ℕ)
    else -((2 * k - 2 + maxCol (signSet x false) : ℕ) : ℤ)
  have hanti (x) (hx : x ≠ fun _ => none) : lam (fun i => (x i).map (!·)) = -lam x := by
    simp only [lam, hneg_supp, hneg_sign, Bool.not_true, Bool.not_false]
    by_cases hle : (suppSet x).card ≤ 2 * k - 2
    · simp only [hle, hsupp_ne x hx, ↓reduceIte, ↓reduceDIte]
      have hmem := (Finset.mem_filter.mp (Finset.min'_mem (suppSet x) (hsupp_ne x hx))).2
      rcases hv : x ((suppSet x).min' (hsupp_ne x hx)) with _ | (_ | _) <;> simp_all
    · simp only [hle, ↓reduceIte]
      rcases lt_or_gt_of_ne (hlarge x hle).2 with h | h <;> simp [h, not_lt_of_gt h]
  have hbound (x) (_ : x ≠ fun _ => none) : (lam x).natAbs ≤ n - 1 := by
    have := hmaxCol_le (signSet x true)
    have := hmaxCol_le (signSet x false)
    dsimp only [lam]
    split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_zero] <;> omega
  obtain ⟨x, y, hx, hy, hxy, hcomp⟩ :=
    Cslib.Combinatorics.octahedral_tucker (n := n) (s := n - 1) (by omega) lam hanti hbound
  have hsupp_sub : suppSet x ⊆ suppSet y := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      by simpa only [← hxy i (Finset.mem_filter.mp hi).2] using (Finset.mem_filter.mp hi).2⟩
  by_cases hxle : (suppSet x).card ≤ 2 * k - 2
  · have hpx := Finset.card_pos.mpr (hsupp_ne x hx)
    have hyle : (suppSet y).card ≤ 2 * k - 2 := by_contra fun hbig => by
      have := (hlarge y hbig).1
      simp only [lam, hxle, hbig, hsupp_ne x hx, ↓reduceIte, ↓reduceDIte] at hcomp
      split_ifs at hcomp <;> omega
    simp only [lam, hxle, hyle, hsupp_ne x hx, hsupp_ne y hy, ↓reduceIte, ↓reduceDIte] at hcomp
    have hsupp_xy : suppSet x = suppSet y := by
      have := Finset.card_le_card hsupp_sub
      exact Finset.eq_of_subset_of_card_le hsupp_sub (by split_ifs at hcomp <;> omega)
    rw [hxy _ (Finset.mem_filter.mp (Finset.min'_mem (suppSet x) (hsupp_ne x hx))).2] at hcomp
    simp only [← hsupp_xy] at hcomp
    split_ifs at hcomp <;> omega
  · have hyle : ¬ (suppSet y).card ≤ 2 * k - 2 :=
      not_le.mpr (lt_of_lt_of_le (not_le.mp hxle) (Finset.card_le_card hsupp_sub))
    have hsub (b : Bool) : Disjoint (signSet x b) (signSet y (!b)) := Disjoint.mono_left
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
        rw [← hxy i (by simp [(Finset.mem_filter.mp hi).2]), (Finset.mem_filter.mp hi).2]⟩)
      (hdisj_sign y b)
    have := hlarge x hxle
    have := hlarge y hyle
    simp only [lam, hxle, hyle, ↓reduceIte] at hcomp
    split_ifs at hcomp <;> try omega
    · exact hmaxCol_ne (show Disjoint _ (signSet y false) from hsub true) (by omega) (by omega)
    · exact hmaxCol_ne (show Disjoint _ (signSet y true) from hsub false) (by omega) (by omega)

/-- **Lovász–Kneser theorem** ([Lovasz1978], [Matousek2004, Section 2]). For `1 ≤ k` and
`2 * k ≤ n`, the chromatic number of the Kneser graph `KG(n, k)` is exactly `n - 2 * k + 2`. -/
theorem kneserGraph_chromaticNumber {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (kneserGraph n k).chromaticNumber = ((n - 2 * k + 2 : ℕ) : ℕ∞) := by
  have heq : ((n - 2 * k + 2 : ℕ) : ℕ∞) = ((n - 2 * k + 1 : ℕ) : ℕ∞) + 1 := by
    exact_mod_cast (show n - 2 * k + 2 = (n - 2 * k + 1) + 1 by omega)
  rw [heq, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨kneserGraph_colorable hn, not_kneserGraph_colorable hk hn⟩

end Cslib.ForMathlib.SimpleGraph
