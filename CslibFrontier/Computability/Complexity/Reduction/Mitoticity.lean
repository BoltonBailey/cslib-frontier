/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction.Autoreducibility
public import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Paddable
import CslibFrontier.Computability.Complexity.Reduction.Mitoticity.ColeVishkin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Polynomial-time many-one autoreducibility equals mitoticity

Proves a native encoded-carrier equivalence between polynomial-time many-one autoreducibility and
polynomial-time many-one mitoticity (`polyTimeManyOneAutoreducible_iff_polyTimeManyOneMitotic`)
for every set `A : Set α` over an arbitrary carrier `α : Type` with injective bit-string encoding
`encA : α ↪ List Bool`, assuming `Aᶜ` has at least two distinct elements.

## Source and adaptations

This module is an independent native multitape / encoded-carrier formulation crediting the
three-region partition construction of
[Glaßer, Pavan, Selman and Zhang][GlasserPavanSelmanZhang2008]
(author manuscript, §3; journal pagination unchecked) for the forward implication, and
[Ambos-Spies][AmbosSpies1984] for the converse
(`PolyTimeManyOneMitotic.polyTimeManyOneAutoreducible` in
`CslibFrontier.Computability.Complexity.Reduction.Autoreducibility`). Exact endpoint
correspondence with the string-language edition of
[Glaßer, Pavan, Selman and Zhang][GlasserPavanSelmanZhang2008] is left open, with the following
material differences:

* **Encoded carriers and machine model:** instances range over an arbitrary `α : Type` with
  injective bit-string encoding `encA : α ↪ List Bool` rather than words over a fixed finite
  alphabet, and polynomial time is `Turing.MultiTapeTM.ComputableInPolyTime`.
* **One-nonmember forward sharpening:** `PolyTimeManyOneAutoreducible.polyTimeManyOneMitotic`
  requires only a nonempty complement (`Aᶜ.Nonempty`) for the constant fallback in the two reverse
  reductions, whereas the converse requires two distinct nonmembers to avoid fixed points. Sharpness
  over nonempty carriers (`not_polyTimeManyOneMitotic_univ`) and the singleton obstruction
  (`not_polyTimeManyOneMitotic_singleton`) are proved explicitly.
* **Shifted 9-color Cole–Vishkin partition:** given a polynomial-time fixed-point-free
  autoreduction `f` with super-doubling polynomial length bound `p`, `α` is partitioned into
  (1) length-increasing edges colored by parity of the `p`-tower interval, (2) equal-length edges
  colored with at most nine colors `0`–`8` in `2 * Nat.logStar (n + 1) + 1` rounds by
  `Cslib.Complexity.Mitoticity.cvColor` (`1`–`8` on active vertices satisfying
  `(encA (f a)).length = (encA a).length` and `(encA (f (f a))).length = (encA (f a)).length`, and
  `0` on equal-length sinks), and (3) length-decreasing edges colored by descent parity to the first
  non-decreasing vertex. The `P`-separator and membership-preserving flip map are built directly
  inside `PolyTimeManyOneAutoreducible.polyTimeManyOneMitotic`.
* **Paddability bridge:** `Paddable.polyTimeManyOneAutoreducible` and
  `Paddable.polyTimeManyOneMitotic` show that every `Paddable` set
  (`CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Paddable`) is polynomial-time
  many-one autoreducible and (when `Aᶜ.Nonempty`) polynomial-time many-one mitotic.

## Main results

* `Cslib.Complexity.PolyTimeManyOneAutoreducible.polyTimeManyOneMitotic`: native encoded-carrier
  forward implication under `Aᶜ.Nonempty`.
* `Cslib.Complexity.polyTimeManyOneAutoreducible_iff_polyTimeManyOneMitotic`: native
  encoded-carrier equivalence whenever `Aᶜ` has at least two distinct elements.
* `Cslib.Complexity.Paddable.polyTimeManyOneAutoreducible`,
  `Cslib.Complexity.Paddable.polyTimeManyOneMitotic`: paddable sets are `m`-autoreducible and
  (when `Aᶜ.Nonempty`) `m`-mitotic.
* `Cslib.Complexity.not_polyTimeManyOneMitotic_univ`: sharpness obstruction for `Aᶜ.Nonempty`
  (`Set.univ` is never `m`-mitotic over a nonempty carrier).
* `Cslib.Complexity.not_polyTimeManyOneMitotic_singleton`: boundary obstruction showing that
  singletons are never `m`-mitotic.

## References

* [K. Ambos-Spies, *P-mitotic sets*][AmbosSpies1984]
* [C. Gla{\ss}er, A. Pavan, A. L. Selman, L. Zhang, *Splitting NP-complete
  sets*][GlasserPavanSelmanZhang2008]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Mitoticity

variable {α : Type} {encA : α ↪ List Bool} {A : Set α}

/-! ### Polynomial-tower intervals -/

private def polyBound (c d n : ℕ) : ℕ := c * (n + 1) ^ d + 2 * n + 2

private theorem polyBound_mono (c d : ℕ) : Monotone (polyBound c d) := fun _ _ h => by
  unfold polyBound
  gcongr

private theorem two_mul_add_two_le_polyBound (c d n : ℕ) : 2 * n + 2 ≤ polyBound c d n := by
  unfold polyBound
  omega

private def polyTower (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => p (polyTower p k)

private theorem two_mul_le_polyTower {p : ℕ → ℕ} (hp : ∀ n, 2 * n + 2 ≤ p n) (k : ℕ) :
    2 * k ≤ polyTower p k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have := hp (polyTower p k)
    simp only [polyTower]
    omega

private theorem polyTower_strictMono {p : ℕ → ℕ} (hp : ∀ n, 2 * n + 2 ≤ p n) :
    StrictMono (polyTower p) :=
  strictMono_nat_of_lt_succ fun k => by
    have := hp (polyTower p k)
    simp only [polyTower]
    omega

private def polyIntervalStep (p : ℕ → ℕ) (n : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if st.1 ≤ n then (p st.1, st.2 + 1) else st

private def polyInterval (p : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((polyIntervalStep p n)^[n + 1] (0, 0)).2 - 1

private theorem polyIntervalStep_inv {p : ℕ → ℕ} (hmono : Monotone p) (n m : ℕ) :
    let st := (polyIntervalStep p n)^[m] (0, 0)
    st.1 = polyTower p st.2 ∧ st.2 ≤ m ∧
    (st.2 = 0 ∨ polyTower p (st.2 - 1) ≤ n) ∧
    (n < st.1 ∨ st.2 = m) ∧ st.1 ≤ p n := by
  induction m with
  | zero => exact ⟨rfl, le_rfl, Or.inl rfl, Or.inr rfl, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨ht, hle, hprev, hstop, hbound⟩ := ih
    rw [Function.iterate_succ_apply']
    dsimp only [polyIntervalStep]
    split_ifs with hle_n
    · refine ⟨congrArg p ht, by omega, Or.inr (by simpa [ht] using hle_n), ?_, hmono hle_n⟩
      rcases hstop with hlt | heq
      · omega
      · exact Or.inr (by omega)
    · exact ⟨ht, by omega, hprev, Or.inl (by omega), hbound⟩

private theorem polyTower_interval_bounds {p : ℕ → ℕ} (hmono : Monotone p)
    (hp : ∀ n, 2 * n + 2 ≤ p n) (n : ℕ) :
    polyTower p (polyInterval p n) ≤ n ∧ n < polyTower p (polyInterval p n + 1) := by
  have hinv := polyIntervalStep_inv hmono n (n + 1)
  set st := (polyIntervalStep p n)^[n + 1] (0, 0)
  obtain ⟨ht, -, hprev, hstop, -⟩ := hinv
  have hlt : n < st.1 := hstop.elim id fun heq => by
    have := two_mul_le_polyTower hp st.2
    omega
  have hkpos : 0 < st.2 := by
    by_contra h0
    have hz : st.2 = 0 := by omega
    rw [hz, polyTower] at ht
    omega
  refine ⟨by simpa only [polyInterval] using hprev.resolve_left (by omega), ?_⟩
  change n < polyTower p (st.2 - 1 + 1)
  rw [Nat.sub_add_cancel hkpos, ← ht]
  exact hlt

private theorem polyTower_interval_succ_le {p : ℕ → ℕ} (hmono : Monotone p)
    (hp : ∀ n, 2 * n + 2 ≤ p n) (n : ℕ) :
    polyTower p (polyInterval p n + 1) ≤ p n :=
  hmono (polyTower_interval_bounds hmono hp n).1

private theorem polyInterval_eq_of_bounds {p : ℕ → ℕ} (hmono : Monotone p)
    (hp : ∀ n, 2 * n + 2 ≤ p n) {n k : ℕ}
    (h1 : polyTower p k ≤ n) (h2 : n < polyTower p (k + 1)) :
    polyInterval p n = k := by
  have ⟨hb1, hb2⟩ := polyTower_interval_bounds hmono hp n
  have hsm := polyTower_strictMono hp
  have := hsm.lt_iff_lt.mp (lt_of_le_of_lt hb1 h2)
  have := hsm.lt_iff_lt.mp (lt_of_le_of_lt h1 hb2)
  omega

private theorem polyInterval_le_succ {p : ℕ → ℕ} (hmono : Monotone p)
    (hp : ∀ n, 2 * n + 2 ≤ p n) {n m : ℕ} (hm : m < p n) :
    polyInterval p m ≤ polyInterval p n + 1 := by
  have hlt : m < polyTower p (polyInterval p n + 2) :=
    lt_of_lt_of_le hm (hmono (polyTower_interval_bounds hmono hp n).2.le)
  have := (polyTower_strictMono hp).lt_iff_lt.mp
    (lt_of_le_of_lt (polyTower_interval_bounds hmono hp m).1 hlt)
  omega

private theorem computableInPolyTime_polyInterval (c d : ℕ) :
    ComputableInPolyTime (polyInterval (polyBound c d)) encUnary encUnary := by
  have hp : ComputableInPolyTime (polyBound c d) encUnary encUnary := by
    unfold polyBound
    fun_prop
  have hstep : ComputableInPolyTime
      (fun q : ℕ × (ℕ × ℕ) => polyIntervalStep (polyBound c d) q.1 q.2)
      (encProd encUnary (encProd encUnary encUnary)) (encProd encUnary encUnary) := by
    unfold polyIntervalStep
    fun_prop
  have hbound := (by fun_prop : ComputableInPolyTime
    (fun n : ℕ => 2 * polyBound c d n + 1 + (n + 1)) encUnary encUnary).polyBounded
  have hiter := ComputableInPolyTime.iterateWith .id' (by fun_prop :
      ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary) (.const (0, 0)) hstep hbound
    fun n i hi => by
      have hinv := polyIntervalStep_inv (polyBound_mono c d) n i
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      omega
  unfold polyInterval
  fun_prop

/-! ### Three-region separator and opposite-color witness -/

private def sepU (encA : α ↪ List Bool) (p : ℕ → ℕ) (a : α) : Bool :=
  decide (polyInterval p (encA a).length % 2 = 0)

private def sepE (encA : α ↪ List Bool) (p : ℕ → ℕ) (f : α → α) (a : α) : Bool :=
  if (encA (f a)).length = (encA a).length then
    if (encA (f (f a))).length = (encA (f a)).length then
      decide (cvColor encA f a < cvColor encA f (f a))
    else if (encA (f a)).length < (encA (f (f a))).length then
      !sepU encA p (f a)
    else false
  else sepU encA p a

private def downStep (encA : α ↪ List Bool) (f : α → α) (st : α × Bool) : α × Bool :=
  if (encA (f st.1)).length < (encA st.1).length then (f st.1, !st.2) else st

private def sep (encA : α ↪ List Bool) (p : ℕ → ℕ) (f : α → α) (a : α) : Bool :=
  let st := (downStep encA f)^[(encA a).length] (a, false)
  st.2 != sepE encA p f st.1

private theorem downStep_inv (encA : α ↪ List Bool) (f : α → α) (a : α) (b : Bool) (m : ℕ) :
    (encA ((downStep encA f)^[m] (a, b)).1).length ≤ (encA a).length ∧
    ((encA ((downStep encA f)^[m] (a, b)).1).length + m ≤ (encA a).length ∨
      (encA ((downStep encA f)^[m] (a, b)).1).length ≤
        (encA (f ((downStep encA f)^[m] (a, b)).1)).length) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hle, hprog⟩ := ih
    rw [Function.iterate_succ_apply']
    dsimp only [downStep]
    split_ifs with hlt
    · dsimp only
      exact ⟨by omega, Or.inl (by rcases hprog with h1 | h2 <;> omega)⟩
    · exact ⟨hle, Or.inr (by omega)⟩

private theorem downStep_fixed {f : α → α} {v : α} (hv : (encA v).length ≤ (encA (f v)).length)
    (b : Bool) (k : ℕ) : (downStep encA f)^[k] (v, b) = (v, b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [downStep, Nat.not_lt.mpr hv]

private theorem downStep_flip_bool (encA : α ↪ List Bool) (f : α → α) (a : α) (b : Bool) (m : ℕ) :
    ((downStep encA f)^[m] (a, !b)).1 = ((downStep encA f)^[m] (a, b)).1 ∧
    ((downStep encA f)^[m] (a, !b)).2 = !((downStep encA f)^[m] (a, b)).2 := by
  induction m generalizing a b with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    dsimp only [downStep]
    split_ifs
    · exact ih (f a) (!b)
    · exact ih a b

private theorem downStep_eq_of_ge (encA : α ↪ List Bool) (f : α → α) (a : α) (b : Bool)
    {m : ℕ} (hm : (encA a).length ≤ m) :
    (downStep encA f)^[m] (a, b) = (downStep encA f)^[(encA a).length] (a, b) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + (encA a).length := ⟨m - (encA a).length, by omega⟩
  rw [Function.iterate_add_apply]
  exact downStep_fixed
    ((downStep_inv encA f a b (encA a).length).2.elim (fun h1 => by omega) id) _ k

private theorem sep_of_le (encA : α ↪ List Bool) (p : ℕ → ℕ) (f : α → α) {a : α}
    (h : (encA a).length ≤ (encA (f a)).length) :
    sep encA p f a = sepE encA p f a := by
  simp [sep, downStep_fixed h]

private theorem sep_f_ne_of_lt (encA : α ↪ List Bool) (p : ℕ → ℕ) (f : α → α) {a : α}
    (h : (encA (f a)).length < (encA a).length) :
    sep encA p f (f a) ≠ sep encA p f a := by
  have hstep : (downStep encA f)^[(encA a).length] (a, false) =
      (downStep encA f)^[(encA a).length - 1] (f a, true) := by
    rw [show (encA a).length = ((encA a).length - 1) + 1 by omega, Function.iterate_succ_apply]
    simp [downStep, h]
  have heq := downStep_eq_of_ge encA f (f a) true (m := (encA a).length - 1) (by omega)
  have hflip := downStep_flip_bool encA f (f a) false (encA (f a)).length
  simp only [Bool.not_false] at hflip
  simp only [sep, hstep, heq, hflip.1, hflip.2]
  cases ((downStep encA f)^[(encA (f a)).length] (f a, false)).2 <;>
    cases sepE encA p f ((downStep encA f)^[(encA (f a)).length] (f a, false)).1 <;> decide

private def findFlipAux (s : α → Bool) (f : α → α) (a : α) : ℕ → α → α
  | 0, v => v
  | k + 1, v => if s v != s a then v else findFlipAux s f a k (f v)

private def findFlip10 (s : α → Bool) (f : α → α) (a : α) : α :=
  findFlipAux s f a 9 (f a)

private theorem findFlipAux_mem_iff {s : α → Bool} {f : α → α} (hA : ∀ x, x ∈ A ↔ f x ∈ A)
    (a : α) (k : ℕ) (v : α) : v ∈ A ↔ findFlipAux s f a k v ∈ A := by
  induction k generalizing v with
  | zero => exact Iff.rfl
  | succ k ih =>
    unfold findFlipAux
    split_ifs
    · exact Iff.rfl
    · exact (hA v).trans (ih (f v))

private theorem findFlip10_mem_iff {s : α → Bool} {f : α → α} (hA : ∀ x, x ∈ A ↔ f x ∈ A) (a : α) :
    a ∈ A ↔ findFlip10 s f a ∈ A :=
  (hA a).trans (findFlipAux_mem_iff hA a 9 (f a))

private theorem findFlipAux_sep_ne {s : α → Bool} {f : α → α} {a : α} :
    ∀ (k : ℕ) (v : α), (∃ j ≤ k, s (f^[j] v) ≠ s a) → s (findFlipAux s f a k v) ≠ s a
  | 0, v, ⟨j, hj, hne⟩ => by
    have hj0 : j = 0 := by omega
    simpa [findFlipAux, hj0] using hne
  | k + 1, v, ⟨j, hj, hne⟩ => by
    unfold findFlipAux
    split_ifs with h
    · exact bne_iff_ne.mp h
    · cases j with
      | zero => exact absurd (bne_iff_ne.mpr (by simpa using hne)) h
      | succ j =>
        exact findFlipAux_sep_ne k (f v)
          ⟨j, by omega, by simpa [Function.iterate_succ_apply] using hne⟩

private theorem findFlip10_sep_ne {s : α → Bool} {f : α → α} {a : α}
    (hex : ∃ k, 1 ≤ k ∧ k ≤ 10 ∧ s (f^[k] a) ≠ s a) :
    s (findFlip10 s f a) ≠ s a := by
  obtain ⟨k, hk1, hk10, hne⟩ := hex
  refine findFlipAux_sep_ne 9 (f a) ⟨k - 1, by omega, ?_⟩
  rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hk1]
  exact hne

private theorem exists_flip_all_eq_len {p : ℕ → ℕ} {f : α → α} (hne : ∀ x, f x ≠ x) {a : α}
    (hall : ∀ k ≤ 9, (encA (f (f^[k] a))).length = (encA (f^[k] a)).length) :
    ∃ k, 1 ≤ k ∧ k ≤ 9 ∧ sep encA p f (f^[k] a) ≠ sep encA p f a := by
  by_contra hno
  push Not at hno
  have hstep (k : ℕ) (hk : k ≤ 8) :
      sep encA p f a = decide (cvColor encA f (f^[k] a) < cvColor encA f (f^[k + 1] a)) ∧
      cvColor encA f (f^[k] a) ≠ cvColor encA f (f^[k + 1] a) := by
    have h1 := hall k (by omega)
    have h2 : (encA (f (f (f^[k] a)))).length = (encA (f (f^[k] a))).length := by
      simpa [Function.iterate_succ_apply'] using hall (k + 1) (by omega)
    have hse : sep encA p f (f^[k] a) = sep encA p f a := by
      cases k with
      | zero => rfl
      | succ k => exact hno (k + 1) (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · rw [← hse, sep_of_le encA p f h1.ge, sepE]
      simp only [h1, h2, ↓reduceIte, Function.iterate_succ_apply']
      rfl
    · simpa only [Function.iterate_succ_apply'] using cvColor_ne encA f (hne (f^[k] a)) h1 h2
  cases hsa : sep encA p f a
  · have hdec : ∀ k ≤ 9, cvColor encA f (f^[k] a) + k ≤ cvColor encA f a := fun k hk => by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        obtain ⟨h, hne'⟩ := hstep k (by omega)
        have hnot : ¬ cvColor encA f (f^[k] a) < cvColor encA f (f^[k + 1] a) := by
          simpa [hsa] using h
        have := ih (by omega)
        omega
    have := hdec 9 le_rfl
    have := cvColor_lt_nine encA f a
    omega
  · have hinc : ∀ k ≤ 9, cvColor encA f a + k ≤ cvColor encA f (f^[k] a) := fun k hk => by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have hlt : cvColor encA f (f^[k] a) < cvColor encA f (f^[k + 1] a) := by
          simpa [hsa] using (hstep k (by omega)).1
        have := ih (by omega)
        omega
    have := hinc 9 le_rfl
    have := cvColor_lt_nine encA f (f^[9] a)
    omega

private theorem exists_flip_of_eq_len {p : ℕ → ℕ} {f : α → α} (hne : ∀ x, f x ≠ x) {a : α}
    (heq : (encA (f a)).length = (encA a).length) :
    ∃ k, 1 ≤ k ∧ k ≤ 10 ∧ sep encA p f (f^[k] a) ≠ sep encA p f a := by
  by_cases hall : ∀ k ≤ 9, (encA (f (f^[k] a))).length = (encA (f^[k] a)).length
  · obtain ⟨k, h1, h2, h3⟩ := exists_flip_all_eq_len hne hall
    exact ⟨k, h1, by omega, h3⟩
  · push Not at hall
    classical
    let m := Nat.find hall
    have hm_le : m ≤ 9 := (Nat.find_spec hall).1
    have hm_notE : (encA (f (f^[m] a))).length ≠ (encA (f^[m] a)).length := (Nat.find_spec hall).2
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      exact hm_notE (hm0 ▸ heq)
    have hprevE : (encA (f (f^[m - 1] a))).length = (encA (f^[m - 1] a)).length := by
      by_contra hbad
      exact Nat.find_min hall (by omega : m - 1 < m) ⟨by omega, hbad⟩
    have hfx : f (f^[m - 1] a) = f^[m] a := by
      rw [← Function.iterate_succ_apply' f (m - 1) a, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hm_pos]
    rcases lt_or_gt_of_ne hm_notE with hlt | hgt
    · have hflip := sep_f_ne_of_lt encA p f hlt
      by_cases h1 : sep encA p f (f^[m] a) ≠ sep encA p f a
      · exact ⟨m, hm_pos, by omega, h1⟩
      · push Not at h1
        refine ⟨m + 1, by omega, by omega, ?_⟩
        rw [Function.iterate_succ_apply', ← h1]
        exact hflip
    · have hsep_prev : sep encA p f (f^[m - 1] a) = !sep encA p f (f^[m] a) := by
        have hne' : (encA (f (f^[m] a))).length ≠ (encA (f^[m] a)).length := ne_of_gt hgt
        rw [sep_of_le encA p f hprevE.ge, sepE, ite_eq_left hprevE, hfx,
          ite_eq_right hne', ite_eq_left hgt, sep_of_le encA p f hgt.le, sepE,
          ite_eq_right hne']
      by_cases h1 : sep encA p f (f^[m] a) ≠ sep encA p f a
      · exact ⟨m, hm_pos, by omega, h1⟩
      · push Not at h1
        have hprev_ne : sep encA p f (f^[m - 1] a) ≠ sep encA p f a := by
          rw [hsep_prev, h1]
          cases sep encA p f a <;> decide
        exact ⟨m - 1, by
          by_contra hm1
          exact hprev_ne (by simp [show m - 1 = 0 by omega]), by omega, hprev_ne⟩

private def upStep (encA : α ↪ List Bool) (p : ℕ → ℕ) (f : α → α) (k : ℕ) (v : α) : α :=
  if (encA v).length < (encA (f v)).length ∧ polyInterval p (encA v).length = k then f v else v

private def upIter (encA : α ↪ List Bool) (p : ℕ → ℕ) (f : α → α) (a : α) (m : ℕ) : α :=
  (upStep encA p f (polyInterval p (encA a).length))^[m] a

private def upExit (encA : α ↪ List Bool) (p : ℕ → ℕ) (f : α → α) (a : α) : α :=
  upIter encA p f a (p (encA a).length)

private theorem upStep_inv {p : ℕ → ℕ} {f : α → α} (hmono : Monotone p)
    (hp : ∀ n, 2 * n + 2 ≤ p n) (hf_len : ∀ x, (encA (f x)).length < p (encA x).length)
    (a : α) (m : ℕ) :
    (∃ t, upIter encA p f a m = f^[t] a) ∧
    (encA (upIter encA p f a m)).length ≤ p (p (encA a).length) ∧
    ((encA (upIter encA p f a m)).length < polyTower p (polyInterval p (encA a).length + 1) ∧
      (encA a).length + m ≤ (encA (upIter encA p f a m)).length ∨
      (¬ ((encA (upIter encA p f a m)).length < (encA (f (upIter encA p f a m))).length ∧
          polyInterval p (encA (upIter encA p f a m)).length =
            polyInterval p (encA a).length) ∧
        ((encA (upIter encA p f a m)).length < (encA (f (upIter encA p f a m))).length →
          polyInterval p (encA (upIter encA p f a m)).length =
            polyInterval p (encA a).length + 1))) := by
  induction m with
  | zero =>
    simp only [upIter, Function.iterate_zero, id_eq]
    refine ⟨⟨0, rfl⟩, ?_, Or.inl ⟨(polyTower_interval_bounds hmono hp _).2, by omega⟩⟩
    have := hp (encA a).length
    have := hp (p (encA a).length)
    omega
  | succ m ih =>
    obtain ⟨⟨t, ht⟩, hlen_le, hcase⟩ := ih
    simp only [upIter, Function.iterate_succ_apply'] at ht hlen_le hcase ⊢
    set k := polyInterval p (encA a).length
    set v := (upStep encA p f k)^[m] a
    dsimp only [upStep]
    split_ifs with hcond
    · have hv_lt_tk : (encA v).length < polyTower p (k + 1) := by
        simpa [hcond.2] using (polyTower_interval_bounds hmono hp (encA v).length).2
      have hfv_lt := (hf_len v).trans_le
        (hmono (hv_lt_tk.le.trans (polyTower_interval_succ_le hmono hp (encA a).length)))
      refine ⟨⟨t + 1, by rw [ht, Function.iterate_succ_apply']⟩, hfv_lt.le, ?_⟩
      by_cases hstay : (encA (f v)).length < polyTower p (k + 1)
      · rcases hcase with ⟨_, hprog⟩ | ⟨hnot, _⟩
        · exact Or.inl ⟨hstay, by omega⟩
        · exact absurd hcond hnot
      · have hle1 := polyInterval_le_succ hmono hp (hf_len v)
        rw [hcond.2] at hle1
        have hge1 := (polyTower_strictMono hp).lt_iff_lt.mp
          (lt_of_le_of_lt (Nat.not_lt.mp hstay) (polyTower_interval_bounds hmono hp _).2)
        exact Or.inr ⟨fun h => by omega, fun _ => by omega⟩
    · refine ⟨⟨t, ht⟩, hlen_le, Or.inr ⟨hcond, fun hlt => ?_⟩⟩
      rcases hcase with ⟨h1, hprog⟩ | ⟨_, hint⟩
      · have hge_a : polyTower p k ≤ (encA v).length :=
          (polyTower_interval_bounds hmono hp (encA a).length).1.trans (by omega)
        exact absurd (polyInterval_eq_of_bounds hmono hp hge_a h1) fun heq => hcond ⟨hlt, heq⟩
      · exact hint hlt

private def flip (encA : α ↪ List Bool) (p : ℕ → ℕ) (f : α → α) (a : α) : α :=
  if (encA (f a)).length < (encA a).length then f a
  else if (encA (f a)).length = (encA a).length then findFlip10 (sep encA p f) f a
  else
    let y := upExit encA p f a
    if sep encA p f y != sep encA p f a then y else findFlip10 (sep encA p f) f y

private theorem flip_mem_iff {p : ℕ → ℕ} {f : α → α} (hmono : Monotone p)
    (hp : ∀ n, 2 * n + 2 ≤ p n) (hf_len : ∀ x, (encA (f x)).length < p (encA x).length)
    (hA : ∀ x, x ∈ A ↔ f x ∈ A) (a : α) :
    a ∈ A ↔ flip encA p f a ∈ A := by
  have hiter : ∀ t, a ∈ A ↔ f^[t] a ∈ A := fun t => by
    induction t with
    | zero => exact Iff.rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hA _)
  unfold flip
  split_ifs with hlt heq
  · exact hA a
  · exact findFlip10_mem_iff hA a
  · dsimp only
    obtain ⟨⟨t, ht⟩, -, -⟩ := upStep_inv hmono hp hf_len a (p (encA a).length)
    have hmem : a ∈ A ↔ upExit encA p f a ∈ A := by simpa only [upExit, ht] using hiter t
    split_ifs
    · exact hmem
    · exact hmem.trans (findFlip10_mem_iff hA _)

private theorem flip_sep_ne {p : ℕ → ℕ} {f : α → α} (hmono : Monotone p)
    (hp : ∀ n, 2 * n + 2 ≤ p n) (hf_len : ∀ x, (encA (f x)).length < p (encA x).length)
    (hne : ∀ x, f x ≠ x) (a : α) :
    sep encA p f (flip encA p f a) ≠ sep encA p f a := by
  unfold flip
  split_ifs with hlt heq
  · exact sep_f_ne_of_lt encA p f hlt
  · exact findFlip10_sep_ne (exists_flip_of_eq_len hne heq)
  · dsimp only
    split_ifs with hsep
    · exact bne_iff_ne.mp hsep
    · set y := upExit encA p f a
      have hsy : sep encA p f y = sep encA p f a := by simpa only [bne_iff_ne, not_not] using hsep
      have hinv := upStep_inv hmono hp hf_len a (p (encA a).length)
      have htk := polyTower_interval_succ_le hmono hp (encA a).length
      have hexit : (encA y).length < (encA (f y)).length →
          polyInterval p (encA y).length = polyInterval p (encA a).length + 1 := by
        rcases hinv.2.2 with ⟨h1, h2⟩ | ⟨-, h2⟩
        · omega
        · exact h2
      have hnot_lt : ¬ (encA y).length < (encA (f y)).length := by
        intro hylt
        have hsa : sep encA p f a = sepU encA p a := by
          rw [sep_of_le encA p f (by omega), sepE, ite_eq_right (by omega)]
        have hsy' : sep encA p f y = sepU encA p y := by
          rw [sep_of_le encA p f hylt.le, sepE, ite_eq_right (ne_of_gt hylt)]
        rw [hsa, hsy', sepU, sepU, hexit hylt] at hsy
        by_cases hev : polyInterval p (encA a).length % 2 = 0
        · simp [hev, Nat.add_mod] at hsy
        · simp [hev, show (polyInterval p (encA a).length + 1) % 2 = 0 by omega] at hsy
      rw [← hsy]
      rcases lt_or_eq_of_le (Nat.not_lt.mp hnot_lt) with hylt' | hyeq
      · exact findFlip10_sep_ne ⟨1, le_rfl, by omega, sep_f_ne_of_lt encA p f hylt'⟩
      · exact findFlip10_sep_ne (exists_flip_of_eq_len hne hyeq)

/-! ### Polynomial-time certificates for `sep` and `flip` -/

private theorem computableInPolyTime_sep {c d : ℕ} {f : α → α}
    (hf : ComputableInPolyTime f encA encA) :
    ComputableInPolyTime (sep encA (polyBound c d) f) encA encBool := by
  have hlen : ComputableInPolyTime (fun a : α => (encA a).length) encA encUnary :=
    ComputableInPolyTime.encoding_length encA
  have hint := computableInPolyTime_polyInterval c d
  have hmod : ComputableInPolyTime
      (fun a : α => polyInterval (polyBound c d) (encA a).length % 2) encA encUnary :=
    ComputableInPolyTime.unary_mod' (hint.comp hlen) (.const 2)
  have hsepU : ComputableInPolyTime (sepU encA (polyBound c d)) encA encBool := by
    unfold sepU
    fun_prop
  have hcv := computableInPolyTime_cvColor encA f hf
  have hcv_lt : ComputableInPolyTime
      (fun a : α => decide (cvColor encA f a < cvColor encA f (f a))) encA encBool :=
    ComputableInPolyTime.binary_lt' hcv (hcv.comp hf)
  have hsepE : ComputableInPolyTime (sepE encA (polyBound c d) f) encA encBool := by
    unfold sepE
    fun_prop
  have hdownStep : ComputableInPolyTime (downStep encA f)
      (encProd encA encBool) (encProd encA encBool) := by
    unfold downStep
    fun_prop
  have hbound := (by fun_prop : ComputableInPolyTime (fun a : α => 2 * (encA a).length + 2)
    encA encUnary).polyBounded
  have hiter := ComputableInPolyTime.iterate hlen (ComputableInPolyTime.id'.prod (.const false))
    hdownStep hbound fun a i _ => by
      have hinv := downStep_inv encA f a false i
      simp only [length_encProd, encBool_apply, List.length_singleton]
      omega
  unfold sep
  fun_prop

private theorem computableInPolyTime_upExit {c d : ℕ} {f : α → α}
    (hf : ComputableInPolyTime f encA encA)
    (hf_len : ∀ x, (encA (f x)).length < polyBound c d (encA x).length) :
    ComputableInPolyTime (upExit encA (polyBound c d) f) encA encA := by
  have hlen : ComputableInPolyTime (fun a : α => (encA a).length) encA encUnary :=
    ComputableInPolyTime.encoding_length encA
  have hp : ComputableInPolyTime (polyBound c d) encUnary encUnary := by
    unfold polyBound
    fun_prop
  have hint := computableInPolyTime_polyInterval c d
  have hstep : ComputableInPolyTime
      (fun q : ℕ × α => upStep encA (polyBound c d) f q.1 q.2)
      (encProd encUnary encA) encA := by
    unfold upStep
    fun_prop
  have hbound := (by fun_prop : ComputableInPolyTime
    (fun a : α => polyBound c d (polyBound c d (encA a).length)) encA encUnary).polyBounded
  exact ComputableInPolyTime.iterateWith (hint.comp hlen) (hp.comp hlen) .id' hstep hbound
    fun a i _ =>
      (upStep_inv (polyBound_mono c d) (two_mul_add_two_le_polyBound c d) hf_len a i).2.1

private theorem computableInPolyTime_findFlip10 {s : α → Bool} {f : α → α}
    (hs : ComputableInPolyTime s encA encBool) (hf : ComputableInPolyTime f encA encA) :
    ComputableInPolyTime (findFlip10 s f) encA encA := by
  have haux : ∀ k, ComputableInPolyTime (fun p : α × α => findFlipAux s f p.1 k p.2)
      (encProd encA encA) encA := fun k => by
    induction k with
    | zero => exact .snd encA encA
    | succ k ih =>
      unfold findFlipAux
      fun_prop
  exact (haux 9).comp (.prod .id' hf)

private theorem computableInPolyTime_flip {c d : ℕ} {f : α → α}
    (hf : ComputableInPolyTime f encA encA)
    (hf_len : ∀ x, (encA (f x)).length < polyBound c d (encA x).length) :
    ComputableInPolyTime (flip encA (polyBound c d) f) encA encA := by
  have hlen : ComputableInPolyTime (fun a : α => (encA a).length) encA encUnary :=
    ComputableInPolyTime.encoding_length encA
  have hsep := computableInPolyTime_sep (c := c) (d := d) hf
  have hup := computableInPolyTime_upExit (c := c) (d := d) hf hf_len
  have hfind := computableInPolyTime_findFlip10 hsep hf
  unfold flip
  fun_prop

/-! ### Main equivalence theorems -/

/-- **Every polynomial-time many-one autoreducible set with nonempty complement is
polynomial-time many-one mitotic** (native encoded-carrier formulation crediting the three-region
construction of [Glaßer, Pavan, Selman and Zhang][GlasserPavanSelmanZhang2008], requiring only a
single nonmember `Aᶜ.Nonempty` in the forward direction). The nonemptiness of `Aᶜ` is sharp over
carriers with at least two elements (`Set.univ` is autoreducible yet not mitotic over such
carriers; `not_polyTimeManyOneMitotic_univ` holds over any nonempty carrier). -/
theorem PolyTimeManyOneAutoreducible.polyTimeManyOneMitotic
    (h : PolyTimeManyOneAutoreducible encA A) (hCompl : Aᶜ.Nonempty) :
    PolyTimeManyOneMitotic encA A := by
  obtain ⟨f, ⟨hf, hne⟩, hA⟩ := h
  obtain ⟨n₀, hn₀⟩ := hCompl
  have hn₀' : n₀ ∉ A := hn₀
  obtain ⟨c, d, hcd⟩ := hf.polyBounded_length.exists_le
  have hf_len : ∀ x, (encA (f x)).length < polyBound c d (encA x).length := fun x => by
    have := hcd x
    unfold polyBound
    omega
  let s := sep encA (polyBound c d) f
  let g := flip encA (polyBound c d) f
  have hs : ComputableInPolyTime s encA encBool := computableInPolyTime_sep hf
  have hg : ComputableInPolyTime g encA encA := computableInPolyTime_flip hf hf_len
  have hg_mem : ∀ a, a ∈ A ↔ g a ∈ A :=
    flip_mem_iff (polyBound_mono c d) (two_mul_add_two_le_polyBound c d) hf_len hA
  have hsg : ∀ a, s (g a) = !s a := fun a => by
    have h1 := flip_sep_ne (polyBound_mono c d) (two_mul_add_two_le_polyBound c d) hf_len hne a
    cases h2 : s a <;> cases h3 : s (g a) <;> first | rfl | exact absurd (h3.trans h2.symm) h1
  refine ⟨{a | s a = true}, ⟨s, hs, fun _ => Iff.rfl⟩,
    ⟨⟨fun a => if s a then a else g a, by fun_prop, fun a => ?_⟩,
     ⟨fun a => if s a then a else n₀, by fun_prop, fun a => ?_⟩⟩,
    ⟨⟨fun a => if s a then g a else a, by fun_prop, fun a => ?_⟩,
     ⟨fun a => if s a then n₀ else a, by fun_prop, fun a => ?_⟩⟩⟩
  · cases hsa : s a <;> simp [hsa, hsg a, hg_mem a]
  · cases hsa : s a <;> simp [hsa, hn₀']
  · cases hsa : s a <;> simp [hsa, hsg a, hg_mem a]
  · cases hsa : s a <;> simp [hsa, hn₀']

/-- **Equivalence of polynomial-time many-one autoreducibility and mitoticity** for every set whose
complement has at least two elements, in the native encoded-carrier multitape model (crediting the
constructions of [Glaßer, Pavan, Selman and Zhang][GlasserPavanSelmanZhang2008] and
[Ambos-Spies][AmbosSpies1984]). -/
theorem polyTimeManyOneAutoreducible_iff_polyTimeManyOneMitotic
    {n₀ n₁ : α} (hn₀ : n₀ ∉ A) (hn₁ : n₁ ∉ A) (hne : n₀ ≠ n₁) :
    PolyTimeManyOneAutoreducible encA A ↔ PolyTimeManyOneMitotic encA A := by
  refine ⟨fun h => h.polyTimeManyOneMitotic ⟨n₀, hn₀⟩, fun h => h.polyTimeManyOneAutoreducible ?_⟩
  intro a _
  by_cases ha : a = n₀
  · exact ⟨n₁, hn₁, ha ▸ hne.symm⟩
  · exact ⟨n₀, hn₀, Ne.symm ha⟩

/-! ### Paddable sets are many-one autoreducible and mitotic -/

/-- **Every paddable set is polynomial-time many-one autoreducible**: among `pad a [false]` and
`pad a [true]`, recoverability via `unpad` ensures the two images are distinct, so at least one
differs from `a`. -/
theorem Paddable.polyTimeManyOneAutoreducible (h : Paddable encA A) :
    PolyTimeManyOneAutoreducible encA A := by
  obtain ⟨pad, unpad, hpad, -, hdec, hmem⟩ := h
  let f₀ : α → α := fun a => pad a [false]
  let f₁ : α → α := fun a => pad a [true]
  have hf₀ : ComputableInPolyTime f₀ encA encA := hpad.comp (.prod .id' (.const [false]))
  have hf₁ : ComputableInPolyTime f₁ encA encA := hpad.comp (.prod .id' (.const [true]))
  have henc : ComputableInPolyTime (fun a : α => encA a) encA encBits := .of_eq fun _ => rfl
  let f : α → α := fun a => if encA (f₀ a) = encA a then f₁ a else f₀ a
  have hf : ComputableInPolyTime f encA encA := by
    unfold f
    fun_prop
  refine ⟨f, ⟨hf, fun a => ?_⟩, fun a => ?_⟩
  · dsimp only [f]
    split_ifs with heq
    · intro h1
      have h0 : f₀ a = a := encA.injective heq
      have hcontra := congrArg unpad (h0.trans h1.symm)
      rw [hdec, hdec] at hcontra
      exact absurd hcontra (by decide)
    · exact fun h0 => heq (congrArg encA h0)
  · dsimp only [f]
    split_ifs
    · exact (hmem a [true]).symm
    · exact (hmem a [false]).symm

/-- **Every paddable set with nonempty complement is polynomial-time many-one mitotic**
([Glaßer, Pavan, Selman and Zhang][GlasserPavanSelmanZhang2008]). -/
theorem Paddable.polyTimeManyOneMitotic (h : Paddable encA A) (hCompl : Aᶜ.Nonempty) :
    PolyTimeManyOneMitotic encA A :=
  h.polyTimeManyOneAutoreducible.polyTimeManyOneMitotic hCompl

/-- Over a nonempty carrier, `Set.univ` is never polynomial-time many-one mitotic: any split leaves
at least one side proper, which cannot many-one reduce to `Set.univ`. -/
theorem not_polyTimeManyOneMitotic_univ [Nonempty α] :
    ¬ PolyTimeManyOneMitotic encA Set.univ := by
  rintro ⟨S, -, ⟨-, ⟨f₁, -, hf₁⟩⟩, ⟨-, ⟨f₂, -, hf₂⟩⟩⟩
  obtain ⟨a₀⟩ := ‹Nonempty α›
  by_cases hS : a₀ ∈ S
  · exact ((hf₂ a₀).mpr trivial).2 hS
  · exact hS ((hf₁ a₀).mpr trivial).2

/-- A singleton is never polynomial-time many-one mitotic: one of the two halves of any split is
empty, so `{a₀}` cannot reduce to it. -/
theorem not_polyTimeManyOneMitotic_singleton (a₀ : α) :
    ¬ PolyTimeManyOneMitotic encA {a₀} := by
  rintro ⟨S, -, ⟨⟨f₁, -, hf₁⟩, -⟩, ⟨⟨f₂, -, hf₂⟩, -⟩⟩
  by_cases hS : a₀ ∈ S
  · obtain ⟨hmem, hnotS⟩ := (hf₂ a₀).mp rfl
    exact hnotS ((Set.mem_singleton_iff.mp hmem).symm ▸ hS)
  · obtain ⟨hmem, hmemS⟩ := (hf₁ a₀).mp rfl
    exact hS ((Set.mem_singleton_iff.mp hmem) ▸ hmemS)

end Cslib.Complexity
