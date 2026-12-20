/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Simultaneous Cross-Edge Existence for Perfect Matchings

Proves `exists_perfectMatching_crossEdges_ge`: for any list `feet` of disjoint pairs `(A, B)` of
cardinality `≥ s` in `Fin (2 * m)` (`1 ≤ s ≤ m`, `1 ≤ r ≤ (s + 1) / 2`) satisfying the pure-`ℕ`
Chernoff-style union bound `feet.length * 2 ^ (r - 1) * (8 * m - s) ^ ((s + 1) / 2) <
(8 * m) ^ ((s + 1) / 2)`, there exists a fixed-point-free involution `μ : Equiv.Perm (Fin (2 * m))`
having at least `r` cross-edges between `p.fst` and `p.snd` for every `p ∈ feet`.

## Main definitions

* `Cslib.BranchingPrograms.PerfMatch`: subtype of fixed-point-free involutions on `Fin (2 * m)`
  (perfect matchings).

## Main results

* `Cslib.BranchingPrograms.exists_perfectMatching_crossEdges_ge`: pure-`ℕ` probabilistic-method
  existence of a perfect matching with simultaneously many cross-edges across a list of balanced
  disjoint feet.

## Implementation notes

* Rather than using `Real` or `ENNReal` probabilities, the Chernoff moment bound is proved
  directly in `ℕ` by downward induction on the number of remaining greedy steps (`greedyCrossFrom`)
  over extension fibers `perfMatchExt V φ` (`greedyCross_exp_bound`).
* Swap conjugation (`card_perfMatch_ext_fiber_eq`) shows all partner fibers outside `V ∪ {a}` have
  equal cardinality, giving exact factor cancellation without division.
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Fixed-point-free involutions (`PerfMatch`) and greedy cross-edge moment bound -/

/-- Fixed-point-free involutions (perfect matchings) on `Fin (2 * m)`. -/
abbrev PerfMatch (m : ℕ) :=
  {μ : Equiv.Perm (Fin (2 * m)) // ∀ u, μ (μ u) = u ∧ μ u ≠ u}

private theorem perfMatch_nonempty (m : ℕ) : Nonempty (PerfMatch m) := by
  let f : Fin (2 * m) → Fin (2 * m) := fun u =>
    if h : u.val % 2 = 0 then ⟨u.val + 1, by omega⟩ else ⟨u.val - 1, by omega⟩
  have hinv : Function.Involutive f := fun u => by
    by_cases h : u.val % 2 = 0
    · simp only [f, h, ↓reduceDIte]
      rw [dite_eq_right (by omega)]
      exact Fin.ext (Nat.add_sub_cancel u.val 1)
    · simp only [f, h, ↓reduceDIte]
      rw [dite_eq_left (by omega)]
      exact Fin.ext (Nat.sub_add_cancel (by omega))
  have hne : ∀ u, f u ≠ u := fun u heq => by
    have hv := congrArg Fin.val heq
    dsimp only [f] at hv
    split_ifs at hv <;> simp only at hv <;> omega
  exact ⟨⟨hinv.toPerm f, fun u => ⟨hinv u, hne u⟩⟩⟩

section GreedyCross

variable {m : ℕ}

private noncomputable def perfMatchExt (V : Finset (Fin (2 * m)))
    (φ : Fin (2 * m) → Fin (2 * m)) : Finset (PerfMatch m) := by
  classical
  exact univ.filter fun μ : PerfMatch m => ∀ u ∈ V, μ.val u = φ u

private noncomputable def greedyCrossFrom (A B : Finset (Fin (2 * m))) :
    ℕ → Finset (Fin (2 * m)) → PerfMatch m → ℕ
  | 0, _, _ => 0
  | d + 1, V, μ =>
    if h : (A \ V).Nonempty then
      let a := (A \ V).min' h
      (if μ.val a ∈ B then 1 else 0) + greedyCrossFrom A B d (V ∪ {a, μ.val a}) μ
    else 0

private theorem greedyCrossFrom_le_steps (A B : Finset (Fin (2 * m))) :
    ∀ (d : ℕ) (V : Finset (Fin (2 * m))) (μ : PerfMatch m),
      greedyCrossFrom A B d V μ ≤ d
  | 0, _, _ => le_rfl
  | d + 1, V, μ => by
    dsimp only [greedyCrossFrom]
    split_ifs with h hB
    · have := greedyCrossFrom_le_steps A B d (V ∪ {(A \ V).min' h, μ.val ((A \ V).min' h)}) μ
      omega
    · have := greedyCrossFrom_le_steps A B d (V ∪ {(A \ V).min' h, μ.val ((A \ V).min' h)}) μ
      omega
    · exact Nat.zero_le _

private theorem greedyCrossFrom_le_cross_outside (A B : Finset (Fin (2 * m))) :
    ∀ (d : ℕ) (V : Finset (Fin (2 * m))) (μ : PerfMatch m),
      greedyCrossFrom A B d V μ ≤ #((A \ V).filter fun u => μ.val u ∈ B)
  | 0, _, _ => Nat.zero_le _
  | d + 1, V, μ => by
    dsimp only [greedyCrossFrom]
    by_cases h : (A \ V).Nonempty
    · rw [dite_eq_left h]
      set a := (A \ V).min' h
      have ih := greedyCrossFrom_le_cross_outside A B d (V ∪ {a, μ.val a}) μ
      have hsub : ((A \ (V ∪ {a, μ.val a})).filter fun u => μ.val u ∈ B) ⊆
          ((A \ V).filter fun u => μ.val u ∈ B).erase a := fun u hu => by
        simp only [mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, not_or, Finset.mem_erase] at hu ⊢
        tauto
      have hle1 := Finset.card_le_card hsub
      split_ifs with hB
      · have := Finset.card_erase_add_one (s := (A \ V).filter fun u => μ.val u ∈ B) (a := a)
          (mem_filter.mpr ⟨Finset.min'_mem (A \ V) h, hB⟩)
        omega
      · simp only [zero_add]
        exact ih.trans (hle1.trans Finset.card_erase_le)
    · rw [dite_eq_right h]
      exact Nat.zero_le _

/-- Swap conjugation preserves `PerfMatch m` and shows all partner fibers outside `V ∪ {a}` have
identical cardinality. -/
private theorem card_perfMatch_ext_fiber_eq (V : Finset (Fin (2 * m)))
    (φ : Fin (2 * m) → Fin (2 * m)) (hVclosed : ∀ u ∈ V, φ u ∈ V)
    (a : Fin (2 * m)) {v₁ v₂ : Fin (2 * m)} (hv₁ : v₁ ∉ V ∪ {a}) (hv₂ : v₂ ∉ V ∪ {a}) :
    #(univ.filter fun μ : PerfMatch m => (∀ u ∈ V, μ.val u = φ u) ∧ μ.val a = v₁) =
      #(univ.filter fun μ : PerfMatch m => (∀ u ∈ V, μ.val u = φ u) ∧ μ.val a = v₂) := by
  classical
  let τ : Equiv.Perm (Fin (2 * m)) := Equiv.swap v₁ v₂
  have hτ_fix : ∀ u ∈ V ∪ {a}, τ u = u := fun u hu =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hv₁ (h ▸ hu)) (fun h => hv₂ (h ▸ hu))
  let conj (μ : PerfMatch m) : PerfMatch m :=
    ⟨τ * μ.val * τ, fun u => by
      refine ⟨?_, fun heq => (μ.property (τ u)).right ?_⟩
      · change τ (μ.val (τ (τ (μ.val (τ u))))) = u
        simp [τ, (μ.property (τ u)).1]
      · simpa [τ] using congrArg τ heq⟩
  have hconj_invol : ∀ μ : PerfMatch m, conj (conj μ) = μ := fun μ =>
    Subtype.ext <| Equiv.ext fun u => by
      change τ (τ (μ.val (τ (τ u)))) = μ.val u
      simp [τ]
  have hconj_V : ∀ μ, (∀ u ∈ V, μ.val u = φ u) → ∀ u ∈ V, (conj μ).val u = φ u :=
    fun μ hV u hu => by
      change τ (μ.val (τ u)) = φ u
      rw [hτ_fix u (Finset.mem_union_left _ hu), hV u hu,
        hτ_fix (φ u) (Finset.mem_union_left _ (hVclosed u hu))]
  have hconj_a : ∀ μ, (conj μ).val a = τ (μ.val a) := fun μ => by
    change τ (μ.val (τ a)) = τ (μ.val a)
    rw [hτ_fix a (by simp)]
  refine Finset.card_bij (fun μ _ => conj μ) (fun μ hμ => ?_)
    (fun μ₁ _ μ₂ _ heq => by rw [← hconj_invol μ₁, ← hconj_invol μ₂, heq])
    (fun μ hμ => ⟨conj μ, ?_, hconj_invol μ⟩)
  · rcases (mem_filter.mp hμ).2 with ⟨hV, ha⟩
    exact mem_filter.mpr ⟨mem_univ _, hconj_V μ hV, by simp [hconj_a, ha, τ]⟩
  · rcases (mem_filter.mp hμ).2 with ⟨hV, ha⟩
    exact mem_filter.mpr ⟨mem_univ _, hconj_V μ hV, by simp [hconj_a, ha, τ]⟩

/-- Single-partner extension properties for `V' = V ∪ {a, v}` and `φ' = update (update φ a v) v a`
used inside the induction step of `greedyCross_exp_bound`. -/
private theorem perfMatchExt_insert_pair (B V : Finset (Fin (2 * m)))
    (φ : Fin (2 * m) → Fin (2 * m)) {a v : Fin (2 * m)} {t c : ℕ}
    (haV : a ∉ V) (haB : a ∉ B) (hvV : v ∉ V) (hva : v ≠ a)
    (hVcard : V.card = 2 * t) (hVcl : ∀ u ∈ V, φ u ∈ V) (hBVcard : (B ∩ V).card = c) :
    (V ∪ {a, v}).card = 2 * (t + 1) ∧
    (∀ u ∈ V ∪ {a, v}, Function.update (Function.update φ a v) v a u ∈ V ∪ {a, v}) ∧
    (B ∩ (V ∪ {a, v})).card = c + (if v ∈ B then 1 else 0) ∧
    (univ.filter fun μ : PerfMatch m => (∀ u ∈ V, μ.val u = φ u) ∧ μ.val a = v) =
      perfMatchExt (V ∪ {a, v}) (Function.update (Function.update φ a v) v a) := by
  classical
  have hdisj : Disjoint V ({a, v} : Finset (Fin (2 * m))) := by
    simp [Finset.disjoint_right, haV, hvV]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hVcard, Finset.card_pair hva.symm]
    omega
  · intro u hu
    rcases Finset.mem_union.mp hu with huV | huav
    · rw [Function.update_of_ne (fun (h : u = v) => hvV (h ▸ huV)),
        Function.update_of_ne (fun (h : u = a) => haV (h ▸ huV))]
      exact Finset.mem_union_left _ (hVcl u huV)
    · rcases Finset.mem_insert.mp huav with rfl | huv
      · simp [hva.symm]
      · simp [Finset.mem_singleton.mp huv]
  · have hdisjB : Disjoint (B ∩ V) (B ∩ {a, v}) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisjB, hBVcard]
    congr 1
    by_cases hvB : v ∈ B
    · have heq : B ∩ {a, v} = {v} := by
        ext u
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        grind
      rw [ite_eq_left hvB, heq, Finset.card_singleton]
    · have heq : B ∩ {a, v} = ∅ := by
        ext u
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, notMem_empty,
          iff_false]
        grind
      rw [ite_eq_right hvB, heq, Finset.card_empty]
  · ext μ
    simp only [perfMatchExt, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hV, hav⟩ u hu => ?_, fun hV' => ⟨fun u hu => ?_, ?_⟩⟩
    · rcases Finset.mem_union.mp hu with huV | huav
      · rw [Function.update_of_ne (fun (h : u = v) => hvV (h ▸ huV)),
          Function.update_of_ne (fun (h : u = a) => haV (h ▸ huV))]
        exact hV u huV
      · rcases Finset.mem_insert.mp huav with rfl | huv
        · simpa [hva.symm] using hav
        · rw [Finset.mem_singleton.mp huv, Function.update_self, ← hav]
          exact (μ.property a).1
    · have h1 := hV' u (Finset.mem_union_left _ hu)
      rwa [Function.update_of_ne (fun (h : u = v) => hvV (h ▸ hu)),
        Function.update_of_ne (fun (h : u = a) => haV (h ▸ hu))] at h1
    · have h1 := hV' a (by simp)
      rwa [Function.update_of_ne hva.symm, Function.update_self] at h1

/-- Pure-`ℕ` exponential moment bound for `greedyCrossFrom` on any partial-matching extension
fiber `perfMatchExt V φ`. -/
private theorem greedyCross_exp_bound {s : ℕ} (hsm : s ≤ m)
    (A B : Finset (Fin (2 * m))) (hAB : Disjoint A B) (hA : s ≤ A.card) (hB : s ≤ B.card) :
    ∀ (d t c : ℕ), t + d = (s + 1) / 2 →
      ∀ (V : Finset (Fin (2 * m))) (φ : Fin (2 * m) → Fin (2 * m)),
        V.card = 2 * t → (∀ u ∈ V, φ u ∈ V) → (B ∩ V).card = c → c ≤ t →
        (4 * m) ^ d * ∑ μ ∈ perfMatchExt V φ, 2 ^ (d - greedyCrossFrom A B d V μ) ≤
          (8 * m - s) ^ d * (perfMatchExt V φ).card
  | 0, _, _, _, _, _, _, _, _, _ => by simp [greedyCrossFrom]
  | d + 1, t, c, htd, V, φ, hVcard, hVcl, hBVcard, hct => by
    classical
    set Ext : Finset (PerfMatch m) := perfMatchExt V φ
    have hAV_ne : (A \ V).Nonempty := Finset.card_pos.mp (by
      have := Finset.le_card_sdiff V A
      omega)
    set a := (A \ V).min' hAV_ne
    obtain ⟨haA, haV⟩ := Finset.mem_sdiff.mp (show a ∈ A \ V from Finset.min'_mem _ hAV_ne)
    have haB : a ∉ B := Finset.disjoint_left.mp hAB haA
    set Rem : Finset (Fin (2 * m)) := (V ∪ {a})ᶜ
    have hRem_card : Rem.card = 2 * m - 2 * t - 1 := by
      rw [Finset.card_compl, Fintype.card_fin,
        Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr haV), hVcard,
        Finset.card_singleton]
      omega
    obtain ⟨v₀, hv₀⟩ : Rem.Nonempty := Finset.card_pos.mp (by omega)
    let Fib (v : Fin (2 * m)) : Finset (PerfMatch m) :=
      univ.filter fun μ : PerfMatch m => (∀ u ∈ V, μ.val u = φ u) ∧ μ.val a = v
    have hmap_mem : ∀ μ ∈ Ext, μ.val a ∈ Rem := fun μ hμ => by
      simp only [Rem, Finset.mem_compl, Finset.mem_union, Finset.mem_singleton, not_or]
      refine ⟨fun hmemV => haV ?_, (μ.property a).2⟩
      rw [← (μ.property a).1, (mem_filter.mp hμ).2 _ hmemV]
      exact hVcl _ hmemV
    have hFib_eq : ∀ v ∈ Rem, Fib v = Ext.filter fun μ => μ.val a = v := fun v _ => by
      ext μ
      simp [Fib, Ext, perfMatchExt]
    set K := (Fib v₀).card
    have hFib_card : ∀ v ∈ Rem, (Fib v).card = K := fun v hv =>
      card_perfMatch_ext_fiber_eq V φ hVcl a (Finset.mem_compl.mp hv) (Finset.mem_compl.mp hv₀)
    have hExt_card : Ext.card = Rem.card * K := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun μ : PerfMatch m => μ.val a) hmap_mem]
      simpa using Finset.sum_congr (s₁ := Rem) rfl fun v hv =>
        show #(Ext.filter fun μ => μ.val a = v) = K by rw [← hFib_eq v hv, hFib_card v hv]
    -- Apply the induction hypothesis to each partner fiber `Fib v`.
    have hstep_v : ∀ v ∈ Rem,
        (4 * m) ^ d * ∑ μ ∈ Fib v, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ) ≤
          (if v ∈ B then 1 else 2) * ((8 * m - s) ^ d * K) := by
      intro v hv
      have hv_not : v ∉ V ∪ {a} := Finset.mem_compl.mp hv
      let V' := V ∪ {a, v}
      obtain ⟨hV'_card, hV'_cl, hBV'_card, hFib_eq_Ext'⟩ := perfMatchExt_insert_pair B V φ haV haB
        (fun h => hv_not (Finset.mem_union_left _ h)) (fun h => hv_not (by simp [h]))
        hVcard hVcl hBVcard
      have hih := greedyCross_exp_bound hsm A B hAB hA hB d (t + 1)
        (c + if v ∈ B then 1 else 0) (by omega) V' (Function.update (Function.update φ a v) v a)
        hV'_card hV'_cl hBV'_card (by split_ifs <;> omega)
      rw [← hFib_eq_Ext', hFib_card v hv] at hih
      have hterm : ∀ μ ∈ Fib v,
          2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ) =
            (if v ∈ B then 1 else 2) * 2 ^ (d - greedyCrossFrom A B d V' μ) := fun μ hμ => by
        have hav : μ.val a = v := (mem_filter.mp hμ).2.2
        have := greedyCrossFrom_le_steps A B d V' μ
        dsimp only [greedyCrossFrom]
        rw [dite_eq_left hAV_ne]
        simp only [a, hav, V']
        split_ifs
        · rw [one_mul, show d + 1 - (1 + greedyCrossFrom A B d V' μ) =
            d - greedyCrossFrom A B d V' μ by omega]
        · rw [zero_add, show d + 1 - greedyCrossFrom A B d V' μ =
            (d - greedyCrossFrom A B d V' μ) + 1 by omega, pow_succ']
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_left_comm]
      exact Nat.mul_le_mul_left _ hih
    -- Sum over `v ∈ Rem` and combine with `h := #(Rem ∩ B) ≥ s - c ≥ s / 2`.
    have hsplit_sum : ∑ μ ∈ Ext, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ) =
        ∑ v ∈ Rem, ∑ μ ∈ Fib v, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap_mem]
      exact Finset.sum_congr rfl fun v hv => by rw [← hFib_eq v hv]
    set h := (Rem ∩ B).card
    have hh_ge : s - c ≤ h := by
      have := Finset.card_sdiff_add_card_inter B V
      have := Finset.card_le_card (s := B \ V) (t := Rem ∩ B) fun u hu => by
        simp only [Rem, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl, Finset.mem_union,
          Finset.mem_singleton] at hu ⊢
        grind
      omega
    have hwt_sum : ∑ v ∈ Rem, (if v ∈ B then (1 : ℕ) else 2) = 2 * Rem.card - h := by
      have h1 : ∑ v ∈ Rem, ((if v ∈ B then (1 : ℕ) else 2) + if v ∈ B then 1 else 0) =
          2 * Rem.card := by
        simpa [Nat.mul_comm] using Finset.sum_congr (s₁ := Rem) rfl fun v _ =>
          show ((if v ∈ B then (1 : ℕ) else 2) + if v ∈ B then 1 else 0) = 2 by split_ifs <;> rfl
      rw [Finset.sum_add_distrib] at h1
      have : (∑ v ∈ Rem, if v ∈ B then (1 : ℕ) else 0) = h := by simp [h]
      omega
    have hlin : 4 * m * (2 * Rem.card - h) ≤ (8 * m - s) * Rem.card := by
      have h1 : s * Rem.card ≤ 4 * m * h := by
        have := Nat.mul_le_mul (by omega : s ≤ 2 * h) (by simpa using Finset.card_le_univ Rem)
        rwa [show 2 * h * (2 * m) = 4 * m * h by ring] at this
      rw [Nat.mul_sub, Nat.sub_mul, show 4 * m * (2 * Rem.card) = 8 * m * Rem.card by ring]
      exact Nat.sub_le_sub_left h1 _
    calc (4 * m) ^ (d + 1) * ∑ μ ∈ Ext, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ)
        = 4 * m * ∑ v ∈ Rem,
            ((4 * m) ^ d * ∑ μ ∈ Fib v, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ)) := by
          rw [hsplit_sum, pow_succ', mul_assoc, Finset.mul_sum]
      _ ≤ 4 * m * ∑ v ∈ Rem, ((if v ∈ B then 1 else 2) * ((8 * m - s) ^ d * K)) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum hstep_v)
      _ = (4 * m * (2 * Rem.card - h)) * ((8 * m - s) ^ d * K) := by
          rw [← Finset.sum_mul, hwt_sum, ← mul_assoc]
      _ ≤ ((8 * m - s) * Rem.card) * ((8 * m - s) ^ d * K) := Nat.mul_le_mul_right _ hlin
      _ = (8 * m - s) ^ (d + 1) * Ext.card := by
          rw [hExt_card, pow_succ']
          ring

end GreedyCross

/-! ### Main simultaneous cross-edge existence theorem -/

/-- **Pure-`ℕ` simultaneous cross-edge existence for fixed-point-free involutions**: for any list
`feet` of disjoint pairs `(A, B)` of cardinality `≥ s` in `Fin (2 * m)` (`s ≤ m`, `1 ≤ r ≤
(s + 1) / 2`), if `feet.length * 2 ^ (r - 1) * (8 * m - s) ^ ((s + 1) / 2) <
(8 * m) ^ ((s + 1) / 2)`, there exists a fixed-point-free involution `μ : Equiv.Perm (Fin (2 * m))`
(`∀ u, μ (μ u) = u ∧ μ u ≠ u`) satisfying `r ≤ #{u ∈ p.fst | μ u ∈ p.snd}` for every
`p ∈ feet`. -/
theorem exists_perfectMatching_crossEdges_ge {m s r : ℕ}
    (hsm : s ≤ m) (hr1 : 1 ≤ r) (hrs : r ≤ (s + 1) / 2)
    (feet : List (Finset (Fin (2 * m)) × Finset (Fin (2 * m))))
    (hdisj : ∀ p ∈ feet, Disjoint p.fst p.snd)
    (hleft : ∀ p ∈ feet, s ≤ p.fst.card)
    (hright : ∀ p ∈ feet, s ≤ p.snd.card)
    (hlen : feet.length * 2 ^ (r - 1) * (8 * m - s) ^ ((s + 1) / 2) <
      (8 * m) ^ ((s + 1) / 2)) :
    ∃ μ : Equiv.Perm (Fin (2 * m)),
      (∀ u, μ (μ u) = u ∧ μ u ≠ u) ∧
      ∀ p ∈ feet, r ≤ #(p.fst.filter fun u => μ u ∈ p.snd) := by
  classical
  set T := (s + 1) / 2
  have hPM_pos : 0 < Fintype.card (PerfMatch m) :=
    haveI := perfMatch_nonempty m
    Fintype.card_pos
  let Bad (p : Finset (Fin (2 * m)) × Finset (Fin (2 * m))) : Finset (PerfMatch m) :=
    univ.filter fun μ => #(p.fst.filter fun u => μ.val u ∈ p.snd) < r
  -- Markov bound on each bad event `Bad p` using `greedyCross_exp_bound` at `V = ∅`.
  have hbad_bound : ∀ p ∈ feet,
      (8 * m) ^ T * #(Bad p) ≤ 2 ^ (r - 1) * (8 * m - s) ^ T * Fintype.card (PerfMatch m) := by
    intro p hp
    have hexp := greedyCross_exp_bound hsm p.fst p.snd (hdisj p hp) (hleft p hp) (hright p hp)
      T 0 0 (by omega) ∅ id rfl (by simp) (by simp) le_rfl
    have hExt_univ : perfMatchExt (m := m) ∅ id = univ := by
      ext μ
      simp [perfMatchExt]
    rw [hExt_univ, Finset.card_univ] at hexp
    have hbad_sum : 2 ^ (T - (r - 1)) * #(Bad p) ≤
        ∑ μ : PerfMatch m, 2 ^ (T - greedyCrossFrom p.fst p.snd T ∅ μ) := by
      calc 2 ^ (T - (r - 1)) * #(Bad p)
          = ∑ _μ ∈ Bad p, 2 ^ (T - (r - 1)) := by simp [Nat.mul_comm]
        _ ≤ ∑ μ ∈ Bad p, 2 ^ (T - greedyCrossFrom p.fst p.snd T ∅ μ) :=
            Finset.sum_le_sum fun μ hμ => Nat.pow_le_pow_right two_pos (by
              have := (mem_filter.mp hμ).2
              have := greedyCrossFrom_le_cross_outside p.fst p.snd T ∅ μ
              rw [Finset.sdiff_empty] at this
              omega)
        _ ≤ ∑ μ : PerfMatch m, 2 ^ (T - greedyCrossFrom p.fst p.snd T ∅ μ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h8pow : (8 * m) ^ T = 2 ^ (r - 1) * (2 ^ (T - (r - 1)) * (4 * m) ^ T) := by
      rw [show 8 * m = 2 * (4 * m) by ring, Nat.mul_pow, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le (by omega)]
    calc (8 * m) ^ T * #(Bad p)
        = 2 ^ (r - 1) * ((4 * m) ^ T * (2 ^ (T - (r - 1)) * #(Bad p))) := by
            rw [h8pow]
            ring
      _ ≤ 2 ^ (r - 1) * ((4 * m) ^ T * ∑ μ : PerfMatch m,
            2 ^ (T - greedyCrossFrom p.fst p.snd T ∅ μ)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbad_sum)
      _ ≤ 2 ^ (r - 1) * ((8 * m - s) ^ T * Fintype.card (PerfMatch m)) :=
          Nat.mul_le_mul_left _ hexp
      _ = 2 ^ (r - 1) * (8 * m - s) ^ T * Fintype.card (PerfMatch m) := by ring
  -- Union bound over `p ∈ feet` leaves at least one good perfect matching.
  let AllBad : Finset (PerfMatch m) := feet.toFinset.biUnion Bad
  have hAllBad_lt : AllBad.card < Fintype.card (PerfMatch m) := Nat.lt_of_mul_lt_mul_left <|
    calc (8 * m) ^ T * AllBad.card
        ≤ (8 * m) ^ T * ∑ p ∈ feet.toFinset, #(Bad p) :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ p ∈ feet.toFinset, (8 * m) ^ T * #(Bad p) := Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ feet.toFinset, (2 ^ (r - 1) * (8 * m - s) ^ T * Fintype.card (PerfMatch m)) :=
          Finset.sum_le_sum fun p hp => hbad_bound p (List.mem_toFinset.mp hp)
      _ = feet.toFinset.card * (2 ^ (r - 1) * (8 * m - s) ^ T * Fintype.card (PerfMatch m)) := by
          simp
      _ ≤ feet.length * (2 ^ (r - 1) * (8 * m - s) ^ T * Fintype.card (PerfMatch m)) :=
          Nat.mul_le_mul_right _ (List.toFinset_card_le feet)
      _ = (feet.length * 2 ^ (r - 1) * (8 * m - s) ^ T) * Fintype.card (PerfMatch m) := by ring
      _ < (8 * m) ^ T * Fintype.card (PerfMatch m) := Nat.mul_lt_mul_of_pos_right hlen hPM_pos
  obtain ⟨μ, _, hμ⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := AllBad) (t := univ) (by
    simpa using hAllBad_lt)
  refine ⟨μ.val, μ.property, fun p hp => ?_⟩
  by_contra hlt
  exact hμ (Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp,
    mem_filter.mpr ⟨mem_univ μ, Nat.lt_of_not_ge hlt⟩⟩)

end Cslib.BranchingPrograms
