/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Perm

import CslibFrontier.Foundations.Data.Finset.Involution
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Berge's Digraph-Complement Parity Theorem and Rédei's Odd-Path Theorem

Zero-`Real` formalization of tournament relations (`IsTournament`), directed Hamiltonian paths
(`IsDigraphHamPath`), Berge's universal digraph-complement Hamiltonian-path parity theorem, and
Rédei's (1934) odd-Hamiltonian-path theorem for finite tournaments.

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.IsTournament`: irreflexive complete oriented relation.
* `Cslib.Combinatorics.HamiltonianAndGallai.IsDigraphHamPath`: directed Hamiltonian path encoded
  as a permutation `Equiv.Perm (Fin n)`.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.digraph_hamPath_card_mod_two_eq_compl`: Berge's
  universal parity identity between the Hamiltonian path counts of a digraph and its complement.
* `Cslib.Combinatorics.HamiltonianAndGallai.redei_odd_tournament_hamPaths_fin`,
  `Cslib.Combinatorics.HamiltonianAndGallai.redei_exists_and_odd_tournament_hamPaths`: Rédei's
  theorem that every nonempty finite tournament has an odd number of directed Hamiltonian paths.

## Implementation notes

Berge's parity identity is proved over `ZMod 2` by expanding the indicator product
`∏ i, (1 + 1_E(p i, p (i + 1)))` over proper subsets `S ⊂ Fin (n - 1)` and pairing the
resulting configurations `(S, p)` via the fixed-point-free block-swap involution `bergePhi`, which
swaps the first two maximal contiguous runs of `S`. Rédei's theorem then follows by arc-flip
invariance (`tour_flip_parity`) and induction on the number of backward arcs relative to a fixed
linear order on `Fin n`, whose base case is the transitive tournament with unique Hamiltonian path
`1 : Equiv.Perm (Fin n)`.

## References

* L. Rédei, *Ein kombinatorischer Satz*, Acta Litt. Sci. Szeged **7** (1934), 39–43.
* C. Berge, *Graphs and Hypergraphs*, North-Holland, Amsterdam, 1973, Ch. 10, §2.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open scoped BigOperators

universe u

/-! ### Tournaments and directed Hamiltonian paths -/

/-- A tournament relation: irreflexive and oriented uniquely on every unordered pair of distinct
vertices. -/
structure IsTournament {V : Type u} (T : V → V → Prop) : Prop where
  /-- No vertex beats itself. -/
  irrefl : ∀ v : V, ¬ T v v
  /-- Between every pair of distinct vertices, exactly one directed arc is present. -/
  complete : ∀ u v : V, u ≠ v → (T u v ↔ ¬ T v u)

/-- A permutation `p : Equiv.Perm (Fin n)` is a directed Hamiltonian path of `D`. -/
@[expose] def IsDigraphHamPath {n : ℕ} (D : Fin n → Fin n → Prop) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin (n - 1), D (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)

instance instDecidablePredIsDigraphHamPath {n : ℕ} (D : Fin n → Fin n → Prop) [DecidableRel D] :
    DecidablePred (IsDigraphHamPath D) :=
  fun _ => by
    unfold IsDigraphHamPath
    infer_instance

/-! ### Berge's block-swap involution and complement parity theorem -/

private def bergeBlockSwapFun (n a b : ℕ) (hab : a + b ≤ n) (j : Fin n) : Fin n :=
  if h1 : j.val < b then ⟨j.val + a, by omega⟩
  else if h2 : j.val < a + b then ⟨j.val - b, by omega⟩
  else j

private lemma bergeBlockSwapFun_invol (n a b : ℕ) (hab : a + b ≤ n) (j : Fin n) :
    bergeBlockSwapFun n b a (by omega) (bergeBlockSwapFun n a b hab j) = j := by
  apply Fin.ext
  dsimp only [bergeBlockSwapFun]
  split_ifs <;> grind

private def bergeBlockSwap (n a b : ℕ) (hab : a + b ≤ n) : Equiv.Perm (Fin n) where
  toFun := bergeBlockSwapFun n a b hab
  invFun := bergeBlockSwapFun n b a (by omega)
  left_inv := bergeBlockSwapFun_invol n a b hab
  right_inv := bergeBlockSwapFun_invol n b a (by omega)

private def bergeFirstBreak (n : ℕ) (S : Finset (Fin (n - 1))) : ℕ :=
  if h : (Finset.univ \ S).Nonempty then ((Finset.univ \ S).min' h).val else n - 1

private def bergeSecondBreak (n : ℕ) (S : Finset (Fin (n - 1))) : ℕ :=
  if h1 : (Finset.univ \ S).Nonempty then
    let r := (Finset.univ \ S).min' h1
    if h2 : ((Finset.univ \ S).erase r).Nonempty then
      (((Finset.univ \ S).erase r).min' h2).val
    else n - 1
  else n - 1

private def bergePhi (n : ℕ) (x : Finset (Fin (n - 1)) × Equiv.Perm (Fin n)) :
    Finset (Fin (n - 1)) × Equiv.Perm (Fin n) :=
  if hlt : bergeFirstBreak n x.fst < bergeSecondBreak n x.fst ∧
      bergeSecondBreak n x.fst ≤ n - 1 then
    let r := bergeFirstBreak n x.fst
    let s := bergeSecondBreak n x.fst
    let a := r + 1
    let b := s - r
    let S' : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i : Fin (n - 1) => i.val ≠ b - 1 ∧ (i.val < s ∨ i ∈ x.fst)
    (S', (bergeBlockSwap n a b (by omega)).trans x.snd)
  else x

/-- Proper-subset expansion of `IsDigraphHamPath D` over `ZMod 2` in terms of the complement
digraph `E u v := u ≠ v ∧ ¬ D u v`. -/
private lemma hamPath_zmod2_expansion {n : ℕ}
    (D : Fin n → Fin n → Prop) [DecidableRel D] :
    let E : Fin n → Fin n → Prop := fun u v => u ≠ v ∧ ¬ D u v
    ((Finset.univ.filter (IsDigraphHamPath D)).card : ZMod 2) =
      ((Finset.univ.filter (IsDigraphHamPath E)).card : ZMod 2) +
        ((Finset.univ.filter fun x : Finset (Fin (n - 1)) × Equiv.Perm (Fin n) =>
          x.fst ≠ Finset.univ ∧
            ∀ i ∈ x.fst, E (x.snd ⟨i.val, by omega⟩) (x.snd ⟨i.val + 1, by omega⟩)).card :
          ZMod 2) := by
  intro E
  have hD_ind (p : Equiv.Perm (Fin n)) :
      (if IsDigraphHamPath D p then (1 : ZMod 2) else 0) =
        ∏ i : Fin (n - 1),
          (1 + if E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0) := by
    have hstep : ∀ i : Fin (n - 1),
        (1 + if E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0) =
          if D (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0 := by
      intro i
      have hne : p ⟨i.val, by omega⟩ ≠ p ⟨i.val + 1, by omega⟩ :=
        p.injective.ne (ne_of_lt (show (⟨i.val, by omega⟩ : Fin n) < ⟨i.val + 1, by omega⟩ from
          Nat.lt_succ_self i.val))
      by_cases hD : D (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)
      · simp [E, hD]
      · have hE : E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) := ⟨hne, hD⟩
        simp only [hD, hE, ↓reduceIte]
        decide
    simp only [hstep, Finset.prod_boole, Finset.mem_univ, forall_const, IsDigraphHamPath]
  rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_boole]
  simp_rw [hD_ind, Finset.prod_one_add, Finset.prod_boole]
  rw [Finset.sum_comm, show (Finset.univ : Finset (Fin (n - 1))).powerset = Finset.univ by
      ext S
      simp,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin (n - 1))))]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp [IsDigraphHamPath]
  · rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ)]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun p _ => ?_
    simp [(Finset.mem_erase.mp hS).1]

/-- Specification of the first two missing indices (`bergeFirstBreak`, `bergeSecondBreak`) of a
proper subset `S ⊂ Fin (n - 1)`. -/
private lemma bergeBreaks_spec {n : ℕ} {S : Finset (Fin (n - 1))} (hSne : S ≠ Finset.univ) :
    bergeFirstBreak n S < bergeSecondBreak n S ∧ bergeSecondBreak n S ≤ n - 1 ∧
    ∀ i : Fin (n - 1), i.val ≤ bergeSecondBreak n S →
      (i ∈ S ↔ i.val ≠ bergeFirstBreak n S ∧ i.val < bergeSecondBreak n S) := by
  have hne : (Finset.univ \ S).Nonempty := Finset.sdiff_nonempty.mpr fun h =>
    hSne (Finset.eq_univ_iff_forall.mpr fun i => h (Finset.mem_univ i))
  simp only [bergeFirstBreak, bergeSecondBreak, hne, ↓reduceDIte]
  set r0 := (Finset.univ \ S).min' hne
  have hr0 : r0 ∉ S := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
  split_ifs with h2
  · set s0 := ((Finset.univ \ S).erase r0).min' h2
    have hs0 := Finset.mem_erase.mp (Finset.min'_mem _ h2)
    have hrlt : r0.val < s0.val :=
      lt_of_le_of_ne (Finset.min'_le _ _ hs0.2) (fun h => hs0.1 (Fin.ext h.symm))
    refine ⟨hrlt, le_of_lt s0.isLt, fun i hi => ⟨fun hiS => ⟨fun h => hr0 (Fin.ext h ▸ hiS),
      lt_of_le_of_ne hi fun h =>
        (Finset.mem_sdiff.mp hs0.2).2 (by convert hiS; exact Fin.ext h.symm)⟩,
      ?_⟩⟩
    rintro ⟨hnr, hlt⟩
    by_contra hiS
    have hle := Finset.min'_le _ i (Finset.mem_erase.mpr
      ⟨fun h => hnr (congrArg Fin.val h), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩⟩)
    exact not_le_of_gt hlt hle
  · refine ⟨r0.isLt, le_rfl, fun i _ => ⟨fun hiS => ⟨fun h => hr0 (Fin.ext h ▸ hiS), i.isLt⟩, ?_⟩⟩
    rintro ⟨hnr, _⟩
    by_contra hiS
    exact h2 ⟨i, Finset.mem_erase.mpr
      ⟨fun h => hnr (congrArg Fin.val h), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩⟩⟩

/-- Uniqueness characterization of `(bergeFirstBreak n S, bergeSecondBreak n S)`. -/
private lemma bergeBreaks_eq_of {n : ℕ} {S : Finset (Fin (n - 1))} {r s : ℕ}
    (hrs : r < s) (hsn : s ≤ n - 1)
    (hmem : ∀ i : Fin (n - 1), i.val ≤ s → (i ∈ S ↔ i.val ≠ r ∧ i.val < s)) :
    S ≠ Finset.univ ∧ bergeFirstBreak n S = r ∧ bergeSecondBreak n S = s := by
  have hSne : S ≠ Finset.univ := fun heq =>
    ((hmem ⟨r, by omega⟩ (le_of_lt hrs)).mp (heq ▸ Finset.mem_univ _)).1 rfl
  obtain ⟨hrs', hsn', hmem'⟩ := bergeBreaks_spec hSne
  have hr : bergeFirstBreak n S = r := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmem ⟨bergeFirstBreak n S, by omega⟩ (le_of_lt (hlt.trans hrs))
      have := hmem' ⟨bergeFirstBreak n S, by omega⟩ (le_of_lt hrs')
      grind
    · have := hmem ⟨r, by omega⟩ (le_of_lt hrs)
      have := hmem' ⟨r, by omega⟩ (le_of_lt (hgt.trans hrs'))
      grind
  have hs : bergeSecondBreak n S = s := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmem ⟨bergeSecondBreak n S, by omega⟩ (le_of_lt hlt)
      have := hmem' ⟨bergeSecondBreak n S, by omega⟩ le_rfl
      grind
    · have := hmem ⟨s, by omega⟩ le_rfl
      have := hmem' ⟨s, by omega⟩ (le_of_lt hgt)
      grind
  exact ⟨hSne, hr, hs⟩

/-- `bergePhi n` is a fixed-point-free involution on the proper-subset configuration finset `Ω`,
establishing `Even Ω.card`. -/
private lemma even_card_bergeOmega {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E] :
    Even (Finset.univ.filter fun x : Finset (Fin (n - 1)) × Equiv.Perm (Fin n) =>
      x.fst ≠ Finset.univ ∧
        ∀ i ∈ x.fst, E (x.snd ⟨i.val, by omega⟩) (x.snd ⟨i.val + 1, by omega⟩)).card := by
  have hS'_breaks (S : Finset (Fin (n - 1))) (hSne : S ≠ Finset.univ) :
      let r := bergeFirstBreak n S
      let s := bergeSecondBreak n S
      let S' : Finset (Fin (n - 1)) :=
        Finset.univ.filter fun i : Fin (n - 1) => i.val ≠ s - r - 1 ∧ (i.val < s ∨ i ∈ S)
      S' ≠ Finset.univ ∧ bergeFirstBreak n S' = s - r - 1 ∧ bergeSecondBreak n S' = s := by
    obtain ⟨hrs, hsn, hmem⟩ := bergeBreaks_spec hSne
    refine bergeBreaks_eq_of (by omega) hsn fun i hi => ?_
    have := hmem i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    grind
  have hphi (S : Finset (Fin (n - 1))) (p : Equiv.Perm (Fin n)) (hSne : S ≠ Finset.univ)
      {r s : ℕ} (hr : bergeFirstBreak n S = r) (hs : bergeSecondBreak n S = s) :
      bergePhi n (S, p) =
        (Finset.univ.filter (fun i : Fin (n - 1) => i.val ≠ s - r - 1 ∧ (i.val < s ∨ i ∈ S)),
          (bergeBlockSwap n (r + 1) (s - r)
            (by have := bergeBreaks_spec hSne; omega)).trans p) := by
    subst hr hs
    obtain ⟨hrs, hsn, _⟩ := bergeBreaks_spec hSne
    simp only [bergePhi, hrs, hsn, and_self, ↓reduceDIte]
  refine Finset.even_card_of_involution (bergePhi n) ?_ ?_ ?_
  · rintro ⟨S, p⟩ hx
    obtain ⟨hSne, hpE⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hrs, hsn, hmem⟩ := bergeBreaks_spec hSne
    have hS'ne := (hS'_breaks S hSne).1
    generalize hr : bergeFirstBreak n S = r at hrs hmem hS'ne
    generalize hs : bergeSecondBreak n S = s at hrs hsn hmem hS'ne
    rw [hphi S p hSne hr hs, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hS'ne, fun i hi => ?_⟩
    obtain ⟨hne_b, hior⟩ := (Finset.mem_filter.mp hi).2
    have hilt := i.isLt
    by_cases h1 : i.val < s - r - 1
    · simp only [Equiv.trans_apply, bergeBlockSwap, Equiv.coe_fn_mk, bergeBlockSwapFun,
        show i.val < s - r by omega, show i.val + 1 < s - r by omega, ↓reduceDIte]
      have hE := hpE ⟨i.val + (r + 1), by omega⟩
        ((hmem ⟨i.val + (r + 1), by omega⟩ (by dsimp only; omega)).mpr (by dsimp only; omega))
      convert hE using 2
      exact Fin.ext (by dsimp only; omega)
    · by_cases h2 : i.val < s
      · simp only [Equiv.trans_apply, bergeBlockSwap, Equiv.coe_fn_mk, bergeBlockSwapFun,
          show ¬ i.val < s - r by omega, show i.val < r + 1 + (s - r) by omega,
          show ¬ i.val + 1 < s - r by omega, show i.val + 1 < r + 1 + (s - r) by omega, ↓reduceDIte]
        have hE := hpE ⟨i.val - (s - r), by omega⟩
          ((hmem ⟨i.val - (s - r), by omega⟩ (by dsimp only; omega)).mpr (by dsimp only; omega))
        convert hE using 2
        exact Fin.ext (by dsimp only; omega)
      · have hiS : i ∈ S := hior.resolve_left h2
        have hne_s : i.val ≠ s := fun h => by
          have := (hmem i (le_of_eq h)).mp hiS
          omega
        simp only [Equiv.trans_apply, bergeBlockSwap, Equiv.coe_fn_mk, bergeBlockSwapFun,
          show ¬ i.val < s - r by omega, show ¬ i.val < r + 1 + (s - r) by omega,
          show ¬ i.val + 1 < s - r by omega, show ¬ i.val + 1 < r + 1 + (s - r) by omega,
          ↓reduceDIte]
        exact hpE i hiS
  · rintro ⟨S, p⟩ hx
    have hSne : S ≠ Finset.univ := (Finset.mem_filter.mp hx).2.1
    obtain ⟨hrs, hsn, hmem⟩ := bergeBreaks_spec hSne
    obtain ⟨hS'ne, hr', hs'⟩ := hS'_breaks S hSne
    generalize hr : bergeFirstBreak n S = r at hrs hmem hS'ne hr' hs'
    generalize hs : bergeSecondBreak n S = s at hrs hsn hmem hS'ne hr' hs'
    rw [hphi S p hSne hr hs, hphi _ _ hS'ne hr' hs']
    ext1
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        show s - (s - r - 1) - 1 = r by omega]
      by_cases hi : i.val ≤ s
      · rw [hmem i hi]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.elim id fun h => h.2.elim id And.right⟩,
          fun ⟨h1, h2⟩ => ⟨h1, Or.inl h2⟩⟩
      · simp [show i.val ≠ r by omega, show ¬ i.val < s by omega,
          show i.val ≠ s - r - 1 by omega]
    · apply Equiv.ext
      intro j
      simp only [Equiv.trans_apply]
      apply congrArg p
      have hsub : ∀ {a' b' : ℕ} (_ : a' = s - r) (_ : b' = r + 1) (hab' : a' + b' ≤ n),
          bergeBlockSwap n (r + 1) (s - r) (by omega) (bergeBlockSwap n a' b' hab' j) = j := by
        rintro _ _ rfl rfl _
        exact bergeBlockSwapFun_invol n (s - r) (r + 1) (by omega) j
      exact hsub (by omega) (by omega) _
  · rintro ⟨S, p⟩ hx heq
    have hSne : S ≠ Finset.univ := (Finset.mem_filter.mp hx).2.1
    obtain ⟨hrs, hsn, _⟩ := bergeBreaks_spec hSne
    simp only [bergePhi, hrs, hsn, and_self, ↓reduceDIte] at heq
    have h0 := Equiv.congr_fun (Prod.mk.inj heq).2 ⟨0, by omega⟩
    simp only [Equiv.trans_apply, bergeBlockSwap, Equiv.coe_fn_mk, bergeBlockSwapFun,
      show 0 < bergeSecondBreak n S - bergeFirstBreak n S by omega, ↓reduceDIte] at h0
    have hinj := congrArg Fin.val (p.injective h0)
    dsimp only at hinj
    omega

/-- **Berge's digraph-complement parity theorem** (Berge 1973; exact locators not verified
offline): the number of directed Hamiltonian paths of `D` has the same parity as that of its
complement `fun u v => u ≠ v ∧ ¬ D u v`. -/
theorem digraph_hamPath_card_mod_two_eq_compl {n : ℕ}
    (D : Fin n → Fin n → Prop) [DecidableRel D] :
    (Finset.univ.filter (IsDigraphHamPath D)).card % 2 =
      (Finset.univ.filter (IsDigraphHamPath (fun u v => u ≠ v ∧ ¬ D u v))).card % 2 := by
  let E : Fin n → Fin n → Prop := fun u v => u ≠ v ∧ ¬ D u v
  suffices hZ : ((Finset.univ.filter (IsDigraphHamPath D)).card : ZMod 2) =
      ((Finset.univ.filter (IsDigraphHamPath E)).card : ZMod 2) by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hZ
  rw [hamPath_zmod2_expansion D, ZMod.natCast_eq_zero_iff_even.mpr (even_card_bergeOmega E),
    add_zero]

/-! ### Arc-flip parity invariance and Rédei's odd-path theorem -/

section Redei

/-- Tournament relation obtained from `T` by reversing the single arc `a → b` to `b → a`. -/
private def flipArc {n : ℕ} (T : Fin n → Fin n → Prop) (a b u v : Fin n) : Prop :=
  if u = a ∧ v = b then False else if u = b ∧ v = a then True else T u v

private instance instDecidableRelFlipArc {n : ℕ} (T : Fin n → Fin n → Prop) [DecidableRel T]
    (a b : Fin n) : DecidableRel (flipArc T a b) :=
  fun _ _ => by
    unfold flipArc
    infer_instance

/-- Reversing every arc of a digraph preserves its number of directed Hamiltonian paths via
`p ↦ Fin.revPerm.trans p`. -/
private lemma card_hamPath_rev {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] :
    (Finset.univ.filter (IsDigraphHamPath fun u v => R v u)).card =
      (Finset.univ.filter (IsDigraphHamPath R)).card := by
  have hrev_invol (p : Equiv.Perm (Fin n)) : Fin.revPerm.trans (Fin.revPerm.trans p) = p :=
    Equiv.ext fun i => by simp [Fin.rev_rev]
  have hmap {Q : Fin n → Fin n → Prop} {p : Equiv.Perm (Fin n)} (hp : IsDigraphHamPath Q p) :
      IsDigraphHamPath (fun u v => Q v u) (Fin.revPerm.trans p) := fun i => by
    have hi := i.isLt
    simp only [Equiv.trans_apply, Fin.revPerm_apply]
    convert hp ⟨n - 2 - i.val, by omega⟩ using 2 <;>
      exact Fin.ext (by simp only [Fin.val_rev]; omega)
  exact Finset.card_bij (fun p _ => Fin.revPerm.trans p)
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap (Finset.mem_filter.mp hp).2⟩)
    (fun p₁ _ p₂ _ h => by simpa [hrev_invol] using congrArg (Fin.revPerm.trans ·) h)
    (fun q hq => ⟨Fin.revPerm.trans q,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap (Finset.mem_filter.mp hq).2⟩, hrev_invol q⟩)

private lemma tour_flip_parity {n : ℕ}
    (T : Fin n → Fin n → Prop) [DecidableRel T] (hT : IsTournament T)
    {a b : Fin n} (hab : T a b) :
    (Finset.univ.filter (IsDigraphHamPath T)).card % 2 =
      (Finset.univ.filter (IsDigraphHamPath (flipArc T a b))).card % 2 := by
  have hne : a ≠ b := fun h => hT.irrefl a (h ▸ hab)
  have hnotba : ¬ T b a := (hT.complete a b hne).mp hab
  let D : Fin n → Fin n → Prop := fun u v => T u v ∧ ¬ (u = a ∧ v = b)
  let E : Fin n → Fin n → Prop := fun u v => u ≠ v ∧ ¬ D u v
  let Eop : Fin n → Fin n → Prop := fun u v => E v u
  have hT_and_T' (u v : Fin n) : (T u v ∧ flipArc T a b u v) ↔ D u v := by
    dsimp only [flipArc, D]
    split_ifs <;> grind
  have hEop_iff (u v : Fin n) : Eop u v ↔ T u v ∨ flipArc T a b u v := by
    dsimp only [Eop, E, D, flipArc]
    by_cases huv : u = v
    · subst huv
      have := hT.irrefl u
      split_ifs <;> grind
    · have := hT.complete u v huv
      split_ifs <;> grind
  have hunion : Finset.univ.filter (IsDigraphHamPath Eop) =
      Finset.univ.filter (IsDigraphHamPath T) ∪
        Finset.univ.filter (IsDigraphHamPath (flipArc T a b)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, IsDigraphHamPath]
    refine ⟨fun hp => ?_, fun hp i => (hEop_iff _ _).mpr (hp.imp (· i) (· i))⟩
    by_contra! hboth
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hboth
    have hi' := ((hEop_iff _ _).mp (hp i)).resolve_left hi
    have hj' := ((hEop_iff _ _).mp (hp j)).resolve_right hj
    dsimp only [flipArc] at hi' hj
    have hba : p ⟨i.val, by omega⟩ = b ∧ p ⟨i.val + 1, by omega⟩ = a := by
      split_ifs at hi' <;> grind
    have hab' : p ⟨j.val, by omega⟩ = a ∧ p ⟨j.val + 1, by omega⟩ = b := by
      split_ifs at hj <;> grind
    have h1 := congrArg Fin.val (p.injective (hba.1.trans hab'.2.symm))
    have h2 := congrArg Fin.val (p.injective (hba.2.trans hab'.1.symm))
    dsimp only at h1 h2
    omega
  have hinter : Finset.univ.filter (IsDigraphHamPath T) ∩
      Finset.univ.filter (IsDigraphHamPath (flipArc T a b)) =
      Finset.univ.filter (IsDigraphHamPath D) := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, IsDigraphHamPath,
      ← hT_and_T', forall_and]
  have hinc := Finset.card_union_add_card_inter (Finset.univ.filter (IsDigraphHamPath T))
    (Finset.univ.filter (IsDigraphHamPath (flipArc T a b)))
  rw [← hunion, hinter, card_hamPath_rev E] at hinc
  have hberge : (Finset.univ.filter (IsDigraphHamPath D)).card % 2 =
      (Finset.univ.filter (IsDigraphHamPath E)).card % 2 :=
    digraph_hamPath_card_mod_two_eq_compl D
  omega

/-- **Rédei's odd-Hamiltonian-path theorem on `Fin n`** (Rédei 1934; exact locators not verified
offline): every tournament on `Fin n` (`1 ≤ n`) has an odd number of directed Hamiltonian paths. -/
theorem redei_odd_tournament_hamPaths_fin {n : ℕ} (hn : 1 ≤ n)
    (T : Fin n → Fin n → Prop) [DecidableRel T] (hT : IsTournament T) :
    Odd (Finset.univ.filter (IsDigraphHamPath T)).card := by
  -- Induct on the number of backward arcs `(i < j with T j i)`.
  suffices h : ∀ m : ℕ, ∀ (T : Fin n → Fin n → Prop) [DecidableRel T], IsTournament T →
      ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
        x.fst < x.snd ∧ T x.snd x.fst).card = m →
      Odd (Finset.univ.filter (IsDigraphHamPath T)).card from
    h _ T hT rfl
  intro m
  induction m with
  | zero =>
    intro T _ hT hzero
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hzero
    have hlt_of_T : ∀ u v : Fin n, T u v → u < v := fun u v huv => by
      by_contra hge
      rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hlt
      · exact hT.irrefl v huv
      · exact hzero (v, u) (by simp [hlt, huv])
    have hfilter_eq : Finset.univ.filter (IsDigraphHamPath T) = {1} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        have hmono : StrictMono p := fun a b hab => by
          obtain ⟨k, hk⟩ := b
          induction k with
          | zero => exact absurd hab (Nat.not_lt_zero a.val)
          | succ k ih =>
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | heq
            · exact (ih (by omega) hlt).trans (hlt_of_T _ _ (hp ⟨k, by omega⟩))
            · exact (Fin.ext heq : a = ⟨k, by omega⟩) ▸ hlt_of_T _ _ (hp ⟨k, by omega⟩)
        have hle_id (q : Equiv.Perm (Fin n)) (hq : StrictMono q) :
            ∀ k (hk : k < n), k ≤ (q ⟨k, hk⟩).val := fun k => by
          induction k with
          | zero => intro _; exact Nat.zero_le _
          | succ k ih =>
            intro hk
            have := hq (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
            have := ih (by omega)
            omega
        have hsymm_mono : StrictMono p.symm := fun a b hab =>
          hmono.lt_iff_lt.mp (by simpa using hab)
        ext i
        have h1 := hle_id p hmono i.val i.isLt
        have h2 := hle_id p.symm hsymm_mono (p i).val (p i).isLt
        simp only [Fin.eta, Equiv.symm_apply_apply, Equiv.Perm.one_apply] at h1 h2 ⊢
        omega
      · rintro rfl i
        refine (hT.complete _ _ (ne_of_lt (show (⟨i.val, by omega⟩ : Fin n) < ⟨i.val + 1, by omega⟩
          from Nat.lt_succ_self i.val))).mpr fun h =>
            hzero (⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                Nat.lt_succ_self i.val, h⟩)
    rw [hfilter_eq, Finset.card_singleton]
    exact odd_one
  | succ m ih =>
    intro T _ hT hcard
    obtain ⟨⟨i0, j0⟩, hij0⟩ := Finset.card_pos.mp (hcard.symm ▸ (by omega : 0 < m + 1))
    obtain ⟨hij_lt, hTji⟩ := (Finset.mem_filter.mp hij0).2
    let T' := flipArc T j0 i0
    have hT' : IsTournament T' := by
      have hne : i0 ≠ j0 := ne_of_lt hij_lt
      refine ⟨fun v => ?_, fun u v huv => ?_⟩
      · dsimp only [T', flipArc]
        have := hT.irrefl v
        split_ifs <;> grind
      · dsimp only [T', flipArc]
        have := hT.complete u v huv
        split_ifs <;> grind
    have hinv_eq : ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
        x.fst < x.snd ∧ T' x.snd x.fst) =
        ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
          x.fst < x.snd ∧ T x.snd x.fst).erase (i0, j0) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_self, true_and, T', flipArc]
      have := lt_asymm hij_lt
      split_ifs <;> grind
    have hcard' : ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
        x.fst < x.snd ∧ T' x.snd x.fst).card = m := by
      rw [hinv_eq, Finset.card_erase_of_mem hij0, hcard, Nat.add_sub_cancel]
    rw [Nat.odd_iff, tour_flip_parity T hT hTji, ← Nat.odd_iff]
    exact ih T' hT' hcard'

/-- **Rédei's odd-Hamiltonian-path theorem on arbitrary finite types** (Rédei 1934; exact locators
not verified offline): every tournament on a nonempty finite type has a directed Hamiltonian path,
and under every enumeration `e : Fin (Fintype.card V) ≃ V` the number of directed Hamiltonian
paths is odd. -/
theorem redei_exists_and_odd_tournament_hamPaths {V : Type u} [Fintype V]
    [Nonempty V] (T : V → V → Prop) [DecidableRel T] (hT : IsTournament T) :
    (∃ l : List V, l.Nodup ∧ l.length = Fintype.card V ∧ l.IsChain T) ∧
      ∀ e : Fin (Fintype.card V) ≃ V,
        Odd (Finset.univ.filter (IsDigraphHamPath fun i j => T (e i) (e j))).card := by
  have hodd (e : Fin (Fintype.card V) ≃ V) :
      Odd (Finset.univ.filter (IsDigraphHamPath fun i j => T (e i) (e j))).card :=
    redei_odd_tournament_hamPaths_fin (Fintype.card_pos_iff.mpr ‹Nonempty V›) _
      ⟨fun i => hT.irrefl (e i), fun i j hij => hT.complete (e i) (e j) (e.injective.ne hij)⟩
  refine ⟨?_, hodd⟩
  let e' : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  obtain ⟨k, hk⟩ := hodd e'
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (hk.symm ▸ (by omega : 0 < 2 * k + 1))
  refine ⟨(List.finRange (Fintype.card V)).map fun i => e' (p i),
    (List.nodup_finRange _).map (e'.injective.comp p.injective), by simp, ?_⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map, List.length_finRange] at hi
  simpa only [List.getElem_map, List.getElem_finRange, Fin.cast_mk] using
    (Finset.mem_filter.mp hp).2 ⟨i, by omega⟩

end Redei

end Cslib.Combinatorics.HamiltonianAndGallai
