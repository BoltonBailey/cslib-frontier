/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.FiniteModel
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounding separated witnesses

A list of accepting witnesses for a test at a base `T` is *separated* when each witness
leaves the enablement of all other witnesses' addresses unchanged from `T`. Under the
reciprocal alphabet budget `m⁻⁶`, a single assignment `X` eliminates all separated lists
of `m⁴` witnesses simultaneously across every test and every small base.

## Main results

* `Cslib.Complexity.HiddenValues.Model.Separated`: separated witness lists (Definition 4.4).
* `Cslib.Complexity.HiddenValues.Model.exists_no_separated_witnesses`: existence of an
  assignment `X` with no separated list of `m⁴` witnesses at any rejecting base (Lemma 4.5).
-/

public section

namespace Cslib.Complexity.HiddenValues.Model

open Finset

variable {R P Top : Type*} {V : R ⊕ P → Type*} {d w : ℕ}

section SeparatedDef

variable [Fintype R] [Fintype P] [∀ a, Fintype (V a)]

/-- Definition 4.4: A list of `m^4` witnesses `(D_i, τ_i)` for test `g` at base `T` is
*separated* if each `τ_i ∈ expanded m g T` holds at `D_i ⊇ T`, and for `i ≠ j` every
address of `τ_i` has the same enablement at `D_j` as at `T`. -/
@[expose] def Separated (M : Model R P Top V d w) (m : ℕ) (X : ∀ a, V a)
    (g : P ⊕ Top) (T : Finset R) (list : Fin (m ^ 4) → Finset R × Term V) : Prop :=
  (∀ i, T ⊆ (list i).1 ∧ (list i).2 ∈ M.expanded m g T ∧
      (list i).2.Holds X (M.enabled X (list i).1)) ∧
    ∀ i j, i ≠ j → ∀ a ∈ (list i).2.addresses,
      M.enabled X (list j).1 a = M.enabled X T a

end SeparatedDef

section Lemma45

variable [Fintype R] [Fintype P] [∀ a, Fintype (V a)]

private theorem disabled_everywhere_of_shared_hit (M : Model R P Top V d w) {m : ℕ}
    {X : ∀ a, V a} {g : P ⊕ Top} {T : Finset R}
    {list : Fin (m ^ 4) → Finset R × Term V} (hsep : M.Separated m X g T list)
    {i j : Fin (m ^ 4)} (hij : i ≠ j) {a : R ⊕ P}
    (hi : a ∈ (list i).2.hits X) (hj : a ∈ (list j).2.hits X) :
    M.enabled X T a = false ∧ ∀ k, M.enabled X (list k).1 a = false := by
  have ha_i : a ∈ (list i).2.addresses :=
    Term.mem_addresses_of_mem_neg (Term.mem_hits.mp hi)
  have ha_j : a ∈ (list j).2.addresses :=
    Term.mem_addresses_of_mem_neg (Term.mem_hits.mp hj)
  have hdis_i : M.enabled X (list i).1 a = false :=
    (hsep.1 i).2.2.disabled_of_mem_hits hi
  have hT : M.enabled X T a = false := by
    rw [← hsep.2 j i hij.symm a ha_j, hdis_i]
  refine ⟨hT, fun k => ?_⟩
  by_cases hki : k = i
  · exact hki ▸ hdis_i
  · rw [hsep.2 i k (Ne.symm hki) a ha_i, hT]

private theorem separated_update_disabled [DecidableEq R] [DecidableEq P] (M : Model R P Top V d w)
    {m : ℕ} {X : ∀ a, V a} {g : P ⊕ Top} {T : Finset R}
    {list : Fin (m ^ 4) → Finset R × Term V} {a : R ⊕ P} (v : V a)
    (hT : M.enabled X T a = false) (hlist : ∀ k, M.enabled X (list k).1 a = false) :
    M.Separated m (Function.update X a v) g T list ↔ M.Separated m X g T list := by
  have heT : M.enabled (Function.update X a v) T = M.enabled X T :=
    M.enabled_update_disabled X T a v hT
  have heK (k) : M.enabled (Function.update X a v) (list k).1 = M.enabled X (list k).1 :=
    M.enabled_update_disabled X (list k).1 a v (hlist k)
  unfold Separated
  simp only [heT, heK]
  refine and_congr (forall_congr' fun k => and_congr_right fun _ => and_congr_right fun _ => ?_)
    Iff.rfl
  exact term_holds_update_disabled _ X _ a v (hlist k)

/-- Count arrays in `E` where two terms of the chosen separated list hit `a`. -/
private theorem card_shared_hit_le [DecidableEq R] [DecidableEq P] (M : Model R P Top V d w)
    {m : ℕ} (g : P ⊕ Top) (T : Finset R)
    (E : Finset (∀ a, V a))
    (hE : ∀ X, X ∈ E ↔ M.evalTest X T g = false ∧
      ∃ list : Fin (m ^ 4) → Finset R × Term V, M.Separated m X g T list)
    (first : (∀ a, V a) → Fin (m ^ 4) → Finset R × Term V)
    (hfirst_mem : ∀ X ∈ E, M.Separated m X g T (first X))
    (hfirst_min : ∀ X ∈ E, ∀ list, M.Separated m X g T list →
      ∀ Y ∈ E, M.Separated m Y g T (first X) →
        (M.Separated m X g T (first Y) → first X = first Y))
    (a : R ⊕ P) :
    ((E.filter fun X => ∃ i j : Fin (m ^ 4), i ≠ j ∧
        a ∈ (first X i).2.hits X ∧ a ∈ (first X j).2.hits X).card : ℝ) *
      (Fintype.card (V a) : ℝ) ≤ (m : ℝ) ^ 5 * (E.card : ℝ) := by
  classical
  let Ea := E.filter fun X => ∃ i j : Fin (m ^ 4), i ≠ j ∧
    a ∈ (first X i).2.hits X ∧ a ∈ (first X j).2.hits X
  -- Partition by values outside `a`.
  let proj (X : ∀ b, V b) : ∀ b : {b : R ⊕ P // b ≠ a}, V b.val := fun b => X b.val
  have hfiber (X₀ : ∀ a, V a) (hX₀ : X₀ ∈ Ea) :
      ((Ea.filter fun X => proj X = proj X₀).card : ℝ) * (Fintype.card (V a) : ℝ) ≤
        (m : ℝ) ^ 5 * ((E.filter fun X => proj X = proj X₀).card : ℝ) := by
    have hX₀E : X₀ ∈ E := (mem_filter.mp hX₀).1
    obtain ⟨i₀, j₀, hij₀, hi₀, hj₀⟩ := (mem_filter.mp hX₀).2
    have hsep₀ := hfirst_mem X₀ hX₀E
    obtain ⟨hTdis, hLdis⟩ := disabled_everywhere_of_shared_hit M hsep₀ hij₀ hi₀ hj₀
    have hrej₀ : M.evalTest X₀ T g = false := ((hE X₀).mp hX₀E).1
    -- Every completion `Function.update X₀ a v` belongs to `E` and has `proj = proj X₀`.
    have hupdate_mem (v : V a) :
        Function.update X₀ a v ∈ E.filter fun X => proj X = proj X₀ := by
      refine mem_filter.mpr ⟨(hE _).mpr ⟨?_, first X₀, ?_⟩, ?_⟩
      · rw [M.evalTest_update_disabled X₀ T a v hTdis g, hrej₀]
      · exact (separated_update_disabled M v hTdis hLdis).mpr hsep₀
      · funext ⟨b, hba⟩
        exact Function.update_of_ne hba v X₀
    have hEfiber : Fintype.card (V a) ≤ #(E.filter fun X => proj X = proj X₀) := by
      let f : V a → ↥(E.filter fun X => proj X = proj X₀) :=
        fun v => ⟨Function.update X₀ a v, hupdate_mem v⟩
      have hinj : Function.Injective f := by
        intro u v heq
        have := congrFun (congrArg Subtype.val heq) a
        simpa only [f, Function.update_self] using this
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
    -- Every `X ∈ Ea` in the same fiber has `first X = first X₀`, so `X a` is one of `≤ m^5`
    -- guesses.
    let guesses : Finset (V a) :=
      univ.biUnion fun k : Fin (m ^ 4) =>
        ((first X₀ k).2.neg.filter fun p => p.1 = a).image fun p =>
          if h : p.1 = a then h ▸ p.2 else X₀ a
    have hguesses_card : #guesses ≤ m ^ 5 := by
      calc
        #guesses ≤ ∑ k : Fin (m ^ 4),
            #(((first X₀ k).2.neg.filter fun p => p.1 = a).image fun p =>
              if h : p.1 = a then h ▸ p.2 else X₀ a) := card_biUnion_le
        _ ≤ ∑ _k : Fin (m ^ 4), m := by
            refine sum_le_sum fun k _ => card_image_le.trans ((card_filter_le _ _).trans ?_)
            have hw := M.width_le_of_mem_expanded (hsep₀.1 k).2.1
            omega
        _ = m ^ 5 := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← pow_succ]
    have hEa_le : #(Ea.filter fun X => proj X = proj X₀) ≤ #guesses := by
      have eq_upd {X Y : ∀ b, V b} (hp : proj X = proj Y) : X = Function.update Y a (X a) := by
        funext b
        by_cases hba : b = a
        · subst hba
          simp
        · rw [Function.update_of_ne hba]
          exact congrFun hp ⟨b, hba⟩
      have hmap : ∀ X ∈ Ea.filter fun X => proj X = proj X₀, X a ∈ guesses := by
        intro X hX
        obtain ⟨hXEa, hproj⟩ := mem_filter.mp hX
        obtain ⟨hXE, i, j, hij, hi, hj⟩ := mem_filter.mp hXEa
        have hsepX := hfirst_mem X hXE
        obtain ⟨hTXdis, hLXdis⟩ := disabled_everywhere_of_shared_hit M hsepX hij hi hj
        have hsepX_at_X₀ : M.Separated m X₀ g T (first X) :=
          eq_upd hproj.symm ▸ (separated_update_disabled M (X₀ a) hTXdis hLXdis).mpr hsepX
        have hsepX₀_at_X : M.Separated m X g T (first X₀) :=
          eq_upd hproj ▸ (separated_update_disabled M (X a) hTdis hLdis).mpr hsep₀
        have heq_first : first X = first X₀ :=
          (hfirst_min X₀ hX₀E (first X) hsepX_at_X₀ X hXE hsepX₀_at_X hsepX_at_X₀).symm
        rw [heq_first] at hi
        exact mem_biUnion.mpr ⟨i, mem_univ i, mem_image.mpr ⟨⟨a, X a⟩,
          mem_filter.mpr ⟨Term.mem_hits.mp hi, rfl⟩, by simp⟩⟩
      refine card_le_card_of_injOn (fun X => X a) hmap fun X hX Y hY hXa => ?_
      change X a = Y a at hXa
      rw [eq_upd ((mem_filter.mp hX).2.trans (mem_filter.mp hY).2.symm), hXa,
        Function.update_eq_self]
    have hnat : #(Ea.filter fun X => proj X = proj X₀) * Fintype.card (V a) ≤
        m ^ 5 * #(E.filter fun X => proj X = proj X₀) :=
      Nat.mul_le_mul (hEa_le.trans hguesses_card) hEfiber
    exact_mod_cast hnat
  -- Sum over fibers of `proj`.
  have hsum : ∑ c ∈ Ea.image proj,
      (((Ea.filter fun X => proj X = c).card : ℝ) * (Fintype.card (V a) : ℝ)) ≤
      ∑ c ∈ Ea.image proj, ((m : ℝ) ^ 5 * ((E.filter fun X => proj X = c).card : ℝ)) := by
    refine sum_le_sum fun c hc => ?_
    obtain ⟨X₀, hX₀, rfl⟩ := mem_image.mp hc
    exact hfiber X₀ hX₀
  rw [← sum_mul, ← mul_sum] at hsum
  have hL : (∑ c ∈ Ea.image proj, ((Ea.filter fun X => proj X = c).card : ℝ)) = (Ea.card : ℝ) := by
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter,
      filter_true_of_mem fun X hX => mem_image_of_mem proj hX]
  have hR : (∑ c ∈ Ea.image proj, ((E.filter fun X => proj X = c).card : ℝ)) ≤ (E.card : ℝ) := by
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    exact_mod_cast card_filter_le E _
  rw [hL] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left hR (by positivity))

open Classical in
/-- Bound the number of arrays `X` with a rejecting base `T` and a separated list of `m^4`
witnesses for a single `(g, T)`. -/
private theorem card_bad_pair_le [∀ a, Nonempty (V a)] (M : Model R P Top V d w) {m : ℕ}
    (hm : 4 ≤ m) (hsmall : ∑ a : R ⊕ P, (Fintype.card (V a) : ℝ)⁻¹ ≤ ((m : ℝ) ^ 6)⁻¹)
    (g : P ⊕ Top) (T : Finset R) :
    ((univ.filter fun X : ∀ a, V a => M.evalTest X T g = false ∧
        ∃ list : Fin (m ^ 4) → Finset R × Term V, M.Separated m X g T list).card : ℝ) ≤
      Fintype.card (∀ a, V a) * (2 * (1 / 2 : ℝ) ^ (m ^ 3)) := by
  classical
  let : Fintype (Term V) := Fintype.ofInjective (fun t : Term V => (t.pos, t.neg))
    (fun ⟨_, _⟩ ⟨_, _⟩ h => by
      cases h
      rfl)
  let LType := Fin (m ^ 4) → Finset R × Term V
  let ord := Fintype.equivFin LType
  let E := univ.filter fun X : ∀ a, V a => M.evalTest X T g = false ∧
    ∃ list : LType, M.Separated m X g T list
  have hE (X) : X ∈ E ↔ M.evalTest X T g = false ∧ ∃ list : LType, M.Separated m X g T list := by
    simp [E]
  -- Pick the first separated witness list in the fixed linear order `ord`.
  have hpick (X : ∀ a, V a) : ∃ list : LType,
      X ∈ E → M.Separated m X g T list ∧
        ∀ list', M.Separated m X g T list' → ord list ≤ ord list' := by
    by_cases hX : X ∈ E
    · let s := univ.filter fun list : LType => M.Separated m X g T list
      have hs : s.Nonempty := by
        obtain ⟨list, hlist⟩ := ((hE X).mp hX).2
        exact ⟨list, mem_filter.mpr ⟨mem_univ _, hlist⟩⟩
      obtain ⟨list, hlist, hmin⟩ := s.exists_min_image ord hs
      exact ⟨list, fun _ => ⟨(mem_filter.mp hlist).2,
        fun list' h' => hmin list' (mem_filter.mpr ⟨mem_univ _, h'⟩)⟩⟩
    · exact ⟨fun _ => (∅, ⟨∅, ∅⟩), fun h => (hX h).elim⟩
  choose first hfirst using hpick
  let Ea (a : R ⊕ P) := E.filter fun X => ∃ i j : Fin (m ^ 4), i ≠ j ∧
    a ∈ (first X i).2.hits X ∧ a ∈ (first X j).2.hits X
  let Eshared := univ.biUnion Ea
  let Edisj := E \ Eshared
  -- 1. Bound `Edisj` by Lemma 4.3 with `H = m^3`.
  have hdisj_bound : (Edisj.card : ℝ) ≤ Fintype.card (∀ a, V a) * (1 / 2 : ℝ) ^ (m ^ 3) := by
    refine card_disjoint_hits_le (F := M.expanded m g T) (m := m) (H := m ^ 3) (by omega) Edisj
      (fun t ht => M.width_le_of_mem_expanded ht)
      (fun t ht => M.disjoint_of_mem_expanded ht)
      (fun X hX t ht hact => M.hits_nonempty_of_evalTest_false
        ((hE X).mp (mem_sdiff.mp hX).1).1 ht hact)
      ?_ ?_
    · intro X hX
      have hXE := (mem_sdiff.mp hX).1
      have hXnot := (mem_sdiff.mp hX).2
      have hsep := (hfirst X hXE).1
      have hrej := ((hE X).mp hXE).1
      have hpair_idx : ∀ i j : Fin (m ^ 4), i ≠ j →
          Disjoint ((first X i).2.hits X) ((first X j).2.hits X) := by
        intro i j hij
        refine disjoint_left.mpr fun a hi hj => hXnot ?_
        exact mem_biUnion.mpr ⟨a, mem_univ a, mem_filter.mpr ⟨hXE, i, j, hij, hi, hj⟩⟩
      have hinj : Function.Injective (fun i : Fin (m ^ 4) => (first X i).2) := by
        intro i j heq
        change (first X i).2 = (first X j).2 at heq
        by_contra hij
        have hne : ((first X i).2.hits X).Nonempty :=
          M.hits_nonempty_of_evalTest_false hrej (hsep.1 i).2.1 (hsep.1 i).2.2.active
        obtain ⟨a, ha⟩ := hne
        exact disjoint_left.mp (hpair_idx i j hij) ha (heq ▸ ha)
      refine ⟨univ.image fun i : Fin (m ^ 4) => (first X i).2,
        image_subset_iff.mpr fun i _ => (hsep.1 i).2.1, ?_,
        fun t ht => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp ht
          exact (hsep.1 i).2.2.active,
        fun t ht u hu htu => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp ht
          obtain ⟨j, _, rfl⟩ := mem_image.mp hu
          exact hpair_idx i j fun hij => htu (congrArg (fun k => (first X k).2) hij)⟩
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, ← pow_succ']
    · refine (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg m)).trans ?_
      have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [mul_inv_le_iff₀ (by positivity)]
      have h1 : (4 : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := by nlinarith
      nlinarith
  -- 2. Bound `Eshared` by `(1 / 2) * E.card`.
  have hshared_bound : (Eshared.card : ℝ) ≤ (1 / 2 : ℝ) * (E.card : ℝ) := by
    have hEa_le (a : R ⊕ P) : ((Ea a).card : ℝ) ≤
        (m : ℝ) ^ 5 * (Fintype.card (V a) : ℝ)⁻¹ * (E.card : ℝ) := by
      have hpos : (0 : ℝ) < Fintype.card (V a) := Nat.cast_pos.mpr Fintype.card_pos
      have hc := card_shared_hit_le M g T E hE first
        (fun X hX => (hfirst X hX).1)
        (fun X hX _ _ Y hY hsepYX hsepXY =>
          ord.injective (le_antisymm ((hfirst X hX).2 (first Y) hsepXY)
            ((hfirst Y hY).2 (first X) hsepYX))) a
      rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hpos]
      exact hc
    calc
      (Eshared.card : ℝ) ≤ ∑ a : R ⊕ P, ((Ea a).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ a : R ⊕ P, ((m : ℝ) ^ 5 * (Fintype.card (V a) : ℝ)⁻¹ * (E.card : ℝ)) :=
        sum_le_sum fun a _ => hEa_le a
      _ = (m : ℝ) ^ 5 * (∑ a : R ⊕ P, (Fintype.card (V a) : ℝ)⁻¹) * (E.card : ℝ) := by
        rw [← sum_mul, ← mul_sum]
      _ ≤ (m : ℝ) ^ 5 * ((m : ℝ) ^ 6)⁻¹ * (E.card : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsmall (by positivity)) (Nat.cast_nonneg _)
      _ ≤ (1 / 2 : ℝ) * (E.card : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hpos : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
        rw [mul_inv_le_iff₀ hpos]
        have : (0 : ℝ) < (m : ℝ) ^ 5 := by positivity
        nlinarith [pow_succ (m : ℝ) 5]
  -- 3. Combine: `E.card ≤ Edisj.card + Eshared.card`.
  have hcomb : (E.card : ℝ) ≤ (Edisj.card : ℝ) + (Eshared.card : ℝ) := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card (s := E) (t := Eshared)
  convert (by linarith : (E.card : ℝ) ≤ Fintype.card (∀ a, V a) * (2 * (1 / 2 : ℝ) ^ (m ^ 3)))
    using 2
  congr 1
  ext X
  simp [E, LType]

/-- Lemma 4.5 (Few separated witnesses): Under the hypotheses of Lemma 4.2, there exists an
assignment `X` such that for every test `g` and every base `T` of size at most `m` where
`g` rejects, there is no separated list of `m^4` witnesses. -/
theorem exists_no_separated_witnesses [Fintype Top] [∀ a, Nonempty (V a)]
    (M : Model R P Top V d w) {m : ℕ} (hm : 4 ≤ m)
    (hsize : Fintype.card R + Fintype.card P + Fintype.card Top ≤ 2 ^ m)
    (hsmall : ∑ a : R ⊕ P, (Fintype.card (V a) : ℝ)⁻¹ ≤ ((m : ℝ) ^ 6)⁻¹) :
    ∃ X : ∀ a, V a, ∀ g : P ⊕ Top, ∀ T : Finset R, #T ≤ m → M.evalTest X T g = false →
      ¬ ∃ list : Fin (m ^ 4) → Finset R × Term V, M.Separated m X g T list := by
  classical
  let bases := (univ : Finset (Finset R)).filter fun T => #T ≤ m
  let bad (p : (P ⊕ Top) × Finset R) :=
    (univ : Finset (∀ a, V a)).filter fun X => M.evalTest X p.2 p.1 = false ∧
      ∃ list : Fin (m ^ 4) → Finset R × Term V, M.Separated m X p.1 p.2 list
  let allBad := ((univ : Finset (P ⊕ Top)) ×ˢ bases).biUnion bad
  have hlt : (allBad.card : ℝ) < (Fintype.card (∀ a, V a) : ℝ) := by
    have hpos : (0 : ℝ) < Fintype.card (∀ a, V a) := Nat.cast_pos.mpr Fintype.card_pos
    have hbi : (allBad.card : ℝ) ≤
        ((Fintype.card (P ⊕ Top) : ℝ) * (#bases : ℝ)) *
          ((Fintype.card (∀ a, V a) : ℝ) * (2 * (1 / 2 : ℝ) ^ (m ^ 3))) := by
      calc
        (allBad.card : ℝ) ≤ ∑ p ∈ (univ : Finset (P ⊕ Top)) ×ˢ bases, ((bad p).card : ℝ) := by
          exact_mod_cast card_biUnion_le
        _ ≤ ∑ _p ∈ (univ : Finset (P ⊕ Top)) ×ˢ bases,
            ((Fintype.card (∀ a, V a) : ℝ) * (2 * (1 / 2 : ℝ) ^ (m ^ 3))) :=
          sum_le_sum fun p _ => card_bad_pair_le M hm hsmall p.1 p.2
        _ = _ := by
          rw [sum_const, card_product, card_univ, nsmul_eq_mul, Nat.cast_mul]
    have htests : (Fintype.card (P ⊕ Top) : ℝ) ≤ (2 : ℝ) ^ m := by
      rw [Fintype.card_sum]
      exact_mod_cast (show Fintype.card P + Fintype.card Top ≤ 2 ^ m by omega)
    have hbases : (#bases : ℝ) ≤ ((2 : ℝ) ^ (m + 1)) ^ m := by
      have h1 : #bases ≤ (Fintype.card R + 1) ^ m := by
        simpa only [bases, Finset.card_filter_card_le_eq_sum_choose] using
          Cslib.sum_range_choose_le_add_one_pow (Fintype.card R) m
      have h2 : Fintype.card R + 1 ≤ 2 ^ (m + 1) := by
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        rw [pow_succ]
        omega
      exact_mod_cast h1.trans (Nat.pow_le_pow_left h2 m)
    have hfactor :
        (Fintype.card (P ⊕ Top) : ℝ) * (#bases : ℝ) * (2 * (1 / 2 : ℝ) ^ (m ^ 3)) < 1 := by
      have hexp : m + (m + 1) * m + 1 < m ^ 3 := by
        have h1 : 4 * (m * m) ≤ m ^ 3 := by
          rw [pow_succ', pow_two]
          exact Nat.mul_le_mul_right (m * m) hm
        nlinarith
      calc
        (Fintype.card (P ⊕ Top) : ℝ) * (#bases : ℝ) * (2 * (1 / 2 : ℝ) ^ (m ^ 3))
          ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ (m + 1)) ^ m * (2 * (1 / 2 : ℝ) ^ (m ^ 3)) := by
            gcongr
        _ = (2 : ℝ) ^ (m + (m + 1) * m + 1) / (2 : ℝ) ^ (m ^ 3) := by
            rw [← pow_mul, one_div_pow, mul_one_div, ← mul_div_assoc, ← pow_add, ← pow_succ]
        _ < 1 := by
            rw [div_lt_one (by positivity)]
            exact pow_lt_pow_right₀ (by norm_num) hexp
    have hbi' : (allBad.card : ℝ) ≤ (Fintype.card (∀ a, V a) : ℝ) *
        ((Fintype.card (P ⊕ Top) : ℝ) * (#bases : ℝ) * (2 * (1 / 2 : ℝ) ^ (m ^ 3))) := by
      have heq : (Fintype.card (P ⊕ Top) : ℝ) * (#bases : ℝ) *
          ((Fintype.card (∀ a, V a) : ℝ) * (2 * (1 / 2 : ℝ) ^ (m ^ 3))) =
          (Fintype.card (∀ a, V a) : ℝ) *
            ((Fintype.card (P ⊕ Top) : ℝ) * (#bases : ℝ) * (2 * (1 / 2 : ℝ) ^ (m ^ 3))) := by
        ac_rfl
      exact heq ▸ hbi
    calc
      (allBad.card : ℝ)
        ≤ (Fintype.card (∀ a, V a) : ℝ) *
            ((Fintype.card (P ⊕ Top) : ℝ) * (#bases : ℝ) * (2 * (1 / 2 : ℝ) ^ (m ^ 3))) := hbi'
      _ < (Fintype.card (∀ a, V a) : ℝ) * 1 := mul_lt_mul_of_pos_left hfactor hpos
      _ = Fintype.card (∀ a, V a) := mul_one _
  have hlt' : allBad.card < (univ : Finset (∀ a, V a)).card := by
    rw [card_univ]
    exact_mod_cast hlt
  obtain ⟨X, _, hXnot⟩ := exists_mem_notMem_of_card_lt_card hlt'
  refine ⟨X, fun g T hTm hrej hsep => hXnot ?_⟩
  exact mem_biUnion.mpr ⟨(g, T), mem_product.mpr ⟨mem_univ g, mem_filter.mpr ⟨mem_univ T, hTm⟩⟩,
    mem_filter.mpr ⟨mem_univ X, hrej, hsep⟩⟩

end Lemma45

end Cslib.Complexity.HiddenValues.Model
